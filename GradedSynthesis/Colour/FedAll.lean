import GradedSynthesis.Colour.FedSlot
import GradedSynthesis.Supply.PackedAll

/-!
# The packed parent supplying all colours of one invocation

The layout `PFWA … H`: the packed layout with `H` triples (`Supply.PCWA`) and the colours' own wires
(`Colour.XCW`). `pfCA … tr` places a colour on it as `Colour.pfC` does, except that its load and
erase resources go to the slots of the triples `tr false` and `tr true`. All colours share every
other wire: the label, the selector, the modes, the node's signals and data, the calls' scratch,
modes and indicators and the computed registers.
-/

open Matrix

set_option linter.unusedSectionVars false
set_option synthInstance.maxSize 16384

namespace Graded

namespace Supply

/-- The six compact pending states of the triples `tr false` (loads) and `tr true` (erasures), in
the order in which a colour consumes them. -/
noncomputable def Wires.sixT {ι : Type*} [Fintype ι] [DecidableEq ι] {L q H w : ℕ}
    (W : Wires ι L q H w) {A : ℕ} (gg : Bits (Fin A) → Matrix (Fin w) (Fin w) (ZMod 2))
    (b : Fin A → ι) (tr : Bool → Fin H) : Op ι :=
  W.pendC gg b (tr false, 0) * (W.pendC gg b (tr true, 0) * (W.pendC gg b (tr false, 1) *
    (W.pendC gg b (tr true, 1) * (W.pendC gg b (tr false, 2) * W.pendC gg b (tr true, 2)))))

end Supply

namespace Colour

open Prog SelLeaf Supply Bank Parity

/-! ### The layout -/

section Layout

variable (Lx g k M q bexp m K h j Rb nA H : ℕ) (tr : Bool → Fin H)

/-- **The wires of the packed parent feeding all colours of one invocation**: the packed layout
with `H` triples and the colours' own wires. -/
abbrev PFWA : Type := PCWA Lx g k M q bexp m K (hiA h j bexp) (loA h j bexp) Rb nA H ⊕ XCW m h j

/-- A wire shared by the calls. -/
def shFA (s : ShW bexp m K (hiA h j bexp) (loA h j bexp) (CcP Lx g k)) :
    PFWA Lx g k M q bexp m K h j Rb nA H := .inl (.inr (.inr (.inr (.inr (.inr (.inr (.inl s)))))))

/-- An own wire of call `d` of the packed layout. -/
def owFA (d : Fin 3) (o : OwnW (hiA h j bexp) (loA h j bexp)) :
    PFWA Lx g k M q bexp m K h j Rb nA H := .inl (.inr (.inr (.inr (.inr (.inr (.inr (.inr (d, o))))))))

/-- The placement of the persistent colour wires. -/
noncomputable def pfPA : PP bexp m (Lx + g + k) h j → PFWA Lx g k M q bexp m K h j Rb nA H
  | .inl (.inl i) => .inl (cLA Lx g k M q bexp m K (hiA h j bexp) (loA h j bexp) Rb nA H i)
  | .inl (.inr (.inl s)) => .inr (.inl (.inl s))
  | .inl (.inr (.inr i)) => .inr (.inl (.inr i))
  | .inr (.inl (.inl c)) => .inr (.inr (.inl (.inl (.inl c))))
  | .inr (.inl (.inr (.inl u))) => .inr (.inr (.inl (.inl (.inr (.inl u)))))
  | .inr (.inl (.inr (.inr (.inl (.inl e))))) => .inr (.inr (.inl (.inl (.inr (.inr e)))))
  | .inr (.inl (.inr (.inr (.inl (.inr u))))) =>
      owFA Lx g k M q bexp m K h j Rb nA H 0 (.inr (eA h j bexp (.inr u)))
  | .inr (.inl (.inr (.inr (.inr w)))) => shFA Lx g k M q bexp m K h j Rb nA H (.inr (.inl (.inl w)))
  | .inr (.inr (.inl u)) => .inr (.inr (.inl (.inr u)))
  | .inr (.inr (.inr (.inl v))) =>
      owFA Lx g k M q bexp m K h j Rb nA H 0 (.inr (eA h j bexp (.inl v)))
  | .inr (.inr (.inr (.inr x))) => shFA Lx g k M q bexp m K h j Rb nA H (.inr (.inl (.inr x)))

/-- The placement of the colour's ancillas. -/
noncomputable def pfAA :
    PA bexp m K h j (CcP Lx g k) 23 (2 * h) (nW h j m) → PFWA Lx g k M q bexp m K h j Rb nA H
  | .inl (.inl (.inl k')) => shFA Lx g k M q bexp m K h j Rb nA H (.inl k')
  | .inl (.inl (.inr τ)) => shFA Lx g k M q bexp m K h j Rb nA H (.inr (.inr (.inl τ)))
  | .inl (.inr (.inl c)) => shFA Lx g k M q bexp m K h j Rb nA H (.inr (.inr (.inr (.inl c))))
  | .inl (.inr (.inr (.inl t))) =>
      shFA Lx g k M q bexp m K h j Rb nA H (.inr (.inr (.inr (.inr (.inl t)))))
  | .inl (.inr (.inr (.inr (.inl t)))) =>
      shFA Lx g k M q bexp m K h j Rb nA H (.inr (.inr (.inr (.inr (.inr (.inl t))))))
  | .inl (.inr (.inr (.inr (.inr β)))) =>
      shFA Lx g k M q bexp m K h j Rb nA H (.inr (.inr (.inr (.inr (.inr (.inr β))))))
  | .inr (.inl i) => owFA Lx g k M q bexp m K h j Rb nA H 0 (.inl i)
  | .inr (.inr (.inl (d, b, β))) =>
      .inl ((pWA Lx g k M q bexp m K (hiA h j bexp) (loA h j bexp) Rb nA H).yW (tr b) d β)
  | .inr (.inr (.inr (.inl v))) => .inr (.inr (.inr (.inl v)))
  | .inr (.inr (.inr (.inr (.inl v)))) => .inr (.inr (.inr (.inr (.inl v))))
  | .inr (.inr (.inr (.inr (.inr v)))) => .inr (.inr (.inr (.inr (.inr v))))

/-- **The placement of the colour.** -/
noncomputable def pfCA : CWp Lx g k bexp m K h j → PFWA Lx g k M q bexp m K h j Rb nA H :=
  Sum.elim (pfPA Lx g k M q bexp m K h j Rb nA H) (pfAA Lx g k M q bexp m K h j Rb nA H tr)

end Layout

section Wiring

variable {Lx g k M q bexp m K h j Rb nA H : ℕ} {tr : Bool → Fin H}

set_option maxHeartbeats 1600000 in
lemma pfP_injectiveA : Function.Injective (pfPA Lx g k M q bexp m K h j Rb nA H) := by
  intro x y hxy
  rcases x with ((i | s | i) | ((c | u | (e | u) | w) | (u | v | x))) <;>
  rcases y with ((i' | s' | i') | ((c' | u' | (e' | u') | w') | (u' | v' | x'))) <;>
  simp_all [pfPA, cLA, shFA, owFA]

set_option maxHeartbeats 1600000 in
lemma pfA_injectiveA (htr : Function.Injective tr) :
    Function.Injective (pfAA Lx g k M q bexp m K h j Rb nA H tr) := by
  intro x y hxy
  rcases x with (((k' | τ) | (c | t | t | β)) | (i | ⟨d, b, β⟩ | v | v | v)) <;>
  rcases y with (((k'' | τ') | (c' | t' | t' | β')) | (i' | ⟨d', b', β'⟩ | v' | v' | v')) <;>
  simp_all [pfAA, shFA, owFA, Wires.yW, htr.eq_iff]

set_option maxHeartbeats 1600000 in
lemma pfP_ne_pfAA (x : PP bexp m (Lx + g + k) h j)
    (y : PA bexp m K h j (CcP Lx g k) 23 (2 * h) (nW h j m)) :
    pfPA Lx g k M q bexp m K h j Rb nA H x ≠ pfAA Lx g k M q bexp m K h j Rb nA H tr y := by
  intro hxy
  rcases x with ((i | s | i) | ((c | u | (e | u) | w) | (u | v | x))) <;>
  rcases y with (((k'' | τ') | (c' | t' | t' | β')) | (i' | ⟨d', b', β'⟩ | v' | v' | v')) <;>
  simp_all [pfPA, pfAA, cLA, shFA, owFA, Wires.yW]

lemma pfC_injectiveA (htr : Function.Injective tr) :
    Function.Injective (pfCA Lx g k M q bexp m K h j Rb nA H tr) := by
  rintro (x | x) (y | y) hxy
  · exact congrArg Sum.inl (pfP_injectiveA hxy)
  · exact absurd hxy (pfP_ne_pfAA x y)
  · exact absurd hxy.symm (pfP_ne_pfAA y x)
  · exact congrArg Sum.inr (pfA_injectiveA htr hxy)

lemma pfC_labA (d : Fin 3) (i : Fin (Lx + g + k)) :
    pfCA Lx g k M q bexp m K h j Rb nA H tr (callC (n1 := 23) (n2 := 2 * h) (n3 := nW h j m) d
      (labW i)) = .inl (cLA Lx g k M q bexp m K (hiA h j bexp) (loA h j bexp) Rb nA H i) := rfl

lemma pfC_resA (d : Fin 3) (b : Bool)
    (β : Fin (LeafCall.wd (hiA h j bexp) (loA h j bexp) K + LeafCall.wd (hiA h j bexp) (loA h j bexp) K)) :
    pfCA Lx g k M q bexp m K h j Rb nA H tr (callC (n1 := 23) (n2 := 2 * h) (n3 := nW h j m) d
      ((SelLeaf.W b).res β)) =
      .inl ((pWA Lx g k M q bexp m K (hiA h j bexp) (loA h j bexp) Rb nA H).yW (tr b) d β) := by
  cases b <;> rfl

/-- **The supply's pending state on slot `(tr (c = 1), d)` is the colour's placed pending
state.** -/
lemma pend_matchA (htr : Function.Injective tr)
    (tab : Bits (Fin (Lx + g + k)) → Bits (Fin (hiA h j bexp)) → Bits (Fin (loA h j bexp)) →
      Bits (Fin K)) (c : Fin 2) (d : Fin 3) :
    liftOp (pfCA Lx g k M q bexp m K h j Rb nA H tr)
        (pendC bexp m K (Lx + g + k) h j (CcP Lx g k) tab (c, d)) =
      liftOp Sum.inl ((pWA Lx g k M q bexp m K (hiA h j bexp) (loA h j bexp) Rb nA H).pendC
        (XorLk.Wires.lkF tab) (cLA Lx g k M q bexp m K (hiA h j bexp) (loA h j bexp) Rb nA H)
        (tr (decide (c = 1)), d)) := by
  unfold pendC Wires.pendC
  rw [← liftOp_comp (pfC_injectiveA htr) (callC_injective d),
    SelLeaf.liftOp_pend ((pfC_injectiveA htr).comp (callC_injective d)), liftOp_mul Sum.inl_injective,
    liftOp_selQ Sum.inl_injective, liftOp_hReg Sum.inl_injective]
  have el : (pfCA Lx g k M q bexp m K h j Rb nA H tr ∘ callC (n1 := 23) (n2 := 2 * h) (n3 := nW h j m)
      (c, d).2) ∘ (SelLeaf.W (decide ((c, d).1 = 1))).lab =
      Sum.inl ∘ cLA Lx g k M q bexp m K (hiA h j bexp) (loA h j bexp) Rb nA H :=
    funext fun i => pfC_labA (tr := tr) d i
  have er : (pfCA Lx g k M q bexp m K h j Rb nA H tr ∘ callC (n1 := 23) (n2 := 2 * h) (n3 := nW h j m)
      (c, d).2) ∘ (SelLeaf.W (decide ((c, d).1 = 1))).res =
      Sum.inl ∘ (pWA Lx g k M q bexp m K (hiA h j bexp) (loA h j bexp) Rb nA H).yW
        (tr (decide ((c, d).1 = 1))) (c, d).2 :=
    funext fun β => by
      rw [Function.comp_apply, Function.comp_apply, pfC_resA]
      rfl
  rw [el, er]
  rfl

/-- **The supply's six pending states of the triples `tr false` (loads) and `tr true`
(erasures) are the colour's six placed pending states.** -/
lemma six_matchA (htr : Function.Injective tr)
    (tab : Bits (Fin (Lx + g + k)) → Bits (Fin (hiA h j bexp)) → Bits (Fin (loA h j bexp)) →
      Bits (Fin K)) :
    liftOp (pfCA Lx g k M q bexp m K h j Rb nA H tr)
        (sixP bexp m K (Lx + g + k) h j (CcP Lx g k) tab) =
      liftOp Sum.inl ((pWA Lx g k M q bexp m K (hiA h j bexp) (loA h j bexp) Rb nA H).sixT
        (XorLk.Wires.lkF tab) (cLA Lx g k M q bexp m K (hiA h j bexp) (loA h j bexp) Rb nA H) tr) := by
  unfold sixP Wires.sixT
  simp only [liftOp_mul (pfC_injectiveA htr), liftOp_mul Sum.inl_injective, pend_matchA htr]
  rfl

end Wiring

/-! ### The decoder of the call label around the colour -/

section Dec

variable (Lx g k M q bexp m K h j Rb nA H : ℕ)

/-- **The decoder of the call label** into the colour's correction indicators (the calls' shared
indicator workspace). -/
def fDecA : List (Gate (PFWA Lx g k M q bexp m K h j Rb nA H)) :=
  Circ.decoder (Lx + g + k)
    (Sum.inl ∘ cLA Lx g k M q bexp m K (hiA h j bexp) (loA h j bexp) Rb nA H)
    (Sum.inl ∘ cEA Lx g k M q bexp m K (hiA h j bexp) (loA h j bexp) Rb nA H)

variable {Lx g k M q bexp m K h j Rb nA H} {tr : Bool → Fin H}

lemma fDec_classicalA : ∀ x ∈ fDecA Lx g k M q bexp m K h j Rb nA H, Circ.Classical x :=
  Circ.decoder_classical _ _ _

lemma inl_cE_eqA (a : Bits (Fin (Lx + g + k))) :
    (Sum.inl (cEA Lx g k M q bexp m K (hiA h j bexp) (loA h j bexp) Rb nA H a) :
      PFWA Lx g k M q bexp m K h j Rb nA H) =
      pfCA Lx g k M q bexp m K h j Rb nA H tr (.inr (.inl (.inr (.inl (.inl a))))) := rfl

lemma inl_cT_eqA :
    (Sum.inl (cTA Lx g k M q bexp m K (hiA h j bexp) (loA h j bexp) Rb nA H) :
      PFWA Lx g k M q bexp m K h j Rb nA H) =
      pfCA Lx g k M q bexp m K h j Rb nA H tr (.inr (.inl (.inr (.inl (.inr ()))))) := rfl

lemma inl_cL_eqA (i : Fin (Lx + g + k)) :
    (Sum.inl (cLA Lx g k M q bexp m K (hiA h j bexp) (loA h j bexp) Rb nA H i) :
      PFWA Lx g k M q bexp m K h j Rb nA H) =
      pfCA Lx g k M q bexp m K h j Rb nA H tr (.inl (.inl (.inl i))) := rfl

lemma cE_ne_pfPA (a : Bits (Fin (Lx + g + k))) (x : PP bexp m (Lx + g + k) h j) :
    (Sum.inl (cEA Lx g k M q bexp m K (hiA h j bexp) (loA h j bexp) Rb nA H a) :
      PFWA Lx g k M q bexp m K h j Rb nA H) ≠ pfPA Lx g k M q bexp m K h j Rb nA H x := by
  intro he
  rcases x with ((i | s | i) | ((c | u | (e | u) | w) | (u | v | x))) <;>
  simp_all [pfPA, cEA, cLA, shFA, owFA]

lemma cE_ne_cLA (a : Bits (Fin (Lx + g + k))) (i : Fin (Lx + g + k)) :
    (Sum.inl (cEA Lx g k M q bexp m K (hiA h j bexp) (loA h j bexp) Rb nA H a) :
      PFWA Lx g k M q bexp m K h j Rb nA H) ≠
      Sum.inl (cLA Lx g k M q bexp m K (hiA h j bexp) (loA h j bexp) Rb nA H i) := by
  simp [cEA, cLA]

lemma fDec_frameA : Circ.Frame (fDecA Lx g k M q bexp m K h j Rb nA H)
    (fun w => (∃ i, Sum.inl (cLA Lx g k M q bexp m K (hiA h j bexp) (loA h j bexp) Rb nA H i) = w) ∨
      ∃ a, Sum.inl (cEA Lx g k M q bexp m K (hiA h j bexp) (loA h j bexp) Rb nA H a) = w) :=
  Circ.decoder_frame _ _ _

lemma fDec_offA (z : Bits (PFWA Lx g k M q bexp m K h j Rb nA H)) (v : PFWA Lx g k M q bexp m K h j Rb nA H)
    (hv : ∀ a, Sum.inl (cEA Lx g k M q bexp m K (hiA h j bexp) (loA h j bexp) Rb nA H a) ≠ v) :
    Circ.listFn (fDecA Lx g k M q bexp m K h j Rb nA H) z v = z v :=
  listFn_decoder_of_not _ _ z v hv

lemma fDec_rev_offA (z : Bits (PFWA Lx g k M q bexp m K h j Rb nA H))
    (v : PFWA Lx g k M q bexp m K h j Rb nA H)
    (hv : ∀ a, Sum.inl (cEA Lx g k M q bexp m K (hiA h j bexp) (loA h j bexp) Rb nA H a) ≠ v) :
    Circ.listFn (fDecA Lx g k M q bexp m K h j Rb nA H).reverse z v = z v :=
  listFn_decoder_rev_of_not _ _ z v hv

/-- The decoder commutes with a pending state of the supply placed on the joint layout. -/
lemma comm_fDec_pendA {A : ℕ} (gg : Bits (Fin A) → Matrix (Fin (LeafCall.wd (hiA h j bexp)
    (loA h j bexp) K)) (Fin (LeafCall.wd (hiA h j bexp) (loA h j bexp) K)) (ZMod 2))
    (b : Fin A → PCWA Lx g k M q bexp m K (hiA h j bexp) (loA h j bexp) Rb nA H)
    (hb : ∀ i a, Sum.inl (cEA Lx g k M q bexp m K (hiA h j bexp) (loA h j bexp) Rb nA H a) ≠
      (Sum.inl (b i) : PFWA Lx g k M q bexp m K h j Rb nA H))
    (cd : Fin H × Fin 3) :
    Commute (Circ.listOp (fDecA Lx g k M q bexp m K h j Rb nA H))
      (liftOp Sum.inl ((pWA Lx g k M q bexp m K (hiA h j bexp) (loA h j bexp) Rb nA H).pendC gg b cd)) := by
  unfold Wires.pendC
  rw [liftOp_mul Sum.inl_injective, liftOp_selQ Sum.inl_injective, liftOp_hReg Sum.inl_injective]
  refine Commute.mul_right ?_ ?_
  · unfold selQ
    refine (comm_mono_id_classical fDec_classicalA ?_).symm
    intro z
    have e1 : Circ.listFn (fDecA Lx g k M q bexp m K h j Rb nA H) z ∘ (Sum.inl ∘ b) =
        z ∘ (Sum.inl ∘ b) := funext fun i => fDec_offA z _ fun a => hb i a
    have e2 : Circ.listFn (fDecA Lx g k M q bexp m K h j Rb nA H) z ∘
        (Sum.inl ∘ (pWA Lx g k M q bexp m K (hiA h j bexp) (loA h j bexp) Rb nA H).yW cd.1 cd.2) =
        z ∘ (Sum.inl ∘ (pWA Lx g k M q bexp m K (hiA h j bexp) (loA h j bexp) Rb nA H).yW cd.1 cd.2) :=
      funext fun β => fDec_offA z _ fun a => by simp [cEA, Wires.yW]
    simp only [e1, e2]
  · exact listOp_comm_of_disjoint fDec_frameA (frame_hReg _) fun v hv ⟨β, hβ⟩ => by
      subst hβ
      rcases hv with ⟨i, hi⟩ | ⟨a, ha⟩
      · simp [cLA, Wires.yW] at hi
      · simp [cEA, Wires.yW] at ha

/-- **The decoder commutes with the six pending states of the supply.** -/
lemma comm_fDec_sixA (htr : Function.Injective tr)
    (tab : Bits (Fin (Lx + g + k)) → Bits (Fin (hiA h j bexp)) → Bits (Fin (loA h j bexp)) →
      Bits (Fin K)) :
    Circ.listOp (fDecA Lx g k M q bexp m K h j Rb nA H) *
        liftOp (pfCA Lx g k M q bexp m K h j Rb nA H tr) (sixP bexp m K (Lx + g + k) h j (CcP Lx g k) tab) =
      liftOp (pfCA Lx g k M q bexp m K h j Rb nA H tr) (sixP bexp m K (Lx + g + k) h j (CcP Lx g k) tab) *
        Circ.listOp (fDecA Lx g k M q bexp m K h j Rb nA H) := by
  have hc : ∀ cd : Fin H × Fin 3, Commute (Circ.listOp (fDecA Lx g k M q bexp m K h j Rb nA H))
      (liftOp Sum.inl ((pWA Lx g k M q bexp m K (hiA h j bexp) (loA h j bexp) Rb nA H).pendC
        (XorLk.Wires.lkF tab) (cLA Lx g k M q bexp m K (hiA h j bexp) (loA h j bexp) Rb nA H) cd)) :=
    comm_fDec_pendA _ _ (fun i a => cE_ne_cLA a i)
  rw [six_matchA htr]
  unfold Wires.sixT
  simp only [liftOp_mul Sum.inl_injective]
  exact ((hc _).mul_right ((hc _).mul_right ((hc _).mul_right ((hc _).mul_right
    ((hc _).mul_right (hc _)))))).eq

/-- **The reversed decoder commutes with a placed selection over the colour's controls.** -/
lemma comm_fDec_selA (htr : Function.Injective tr) (F : Bits (Fin (Lx + g + k) ⊕ (Fin 4 ⊕ Fin 2)) →
      Op (WN h j (LW m) ⊕ DQ h j (Fin bexp))) :
    Circ.listOp (fDecA Lx g k M q bexp m K h j Rb nA H).reverse *
        liftOp (pfCA Lx g k M q bexp m K h j Rb nA H tr) (liftOp Sum.inl (selOpG F)) =
      liftOp (pfCA Lx g k M q bexp m K h j Rb nA H tr) (liftOp Sum.inl (selOpG F)) *
        Circ.listOp (fDecA Lx g k M q bexp m K h j Rb nA H).reverse := by
  classical
  rw [← liftOp_comp (pfC_injectiveA htr) Sum.inl_injective]
  have hinj : Function.Injective (pfCA Lx g k M q bexp m K h j Rb nA H tr ∘ Sum.inl) :=
    (pfC_injectiveA htr).comp Sum.inl_injective
  refine comm_classical_of_inv (Circ.classical_reverse fDec_classicalA) ?_
  refine inv_of_local (S := fun v => ∃ i, Sum.inl (cLA Lx g k M q bexp m K (hiA h j bexp)
      (loA h j bexp) Rb nA H i) = v)
    (T := fun v => ∃ a, Sum.inl (cEA Lx g k M q bexp m K (hiA h j bexp) (loA h j bexp) Rb nA H a) = v)
    (U := fun v => ∃ a, pfCA Lx g k M q bexp m K h j Rb nA H tr (.inl (.inr a)) = v)
    (fDec_frameA.reverse) (fun z v hv => fDec_rev_offA z v fun a h => hv ⟨a, h⟩) ?_ ?_
    (B := fun y x => F (y ∘ pfCA Lx g k M q bexp m K h j Rb nA H tr ∘ Sum.inl ∘ Sum.inl)
      (y ∘ pfCA Lx g k M q bexp m K h j Rb nA H tr ∘ Sum.inl ∘ Sum.inr)
      (x ∘ pfCA Lx g k M q bexp m K h j Rb nA H tr ∘ Sum.inl ∘ Sum.inr)) ?_ ?_
  · rintro v ⟨i, rfl⟩ ⟨a, ha⟩
    rw [inl_cL_eqA] at ha
    exact absurd (pfC_injectiveA htr ha) (by simp)
  · rintro v ⟨a, rfl⟩ ⟨a', ha'⟩
    exact cE_ne_pfPA a _ ha'.symm
  · intro y x
    rw [liftOp_apply hinj]
    unfold selOpG
    simp only [Matrix.of_apply]
    by_cases hU : ∀ v, ¬(∃ a, pfCA Lx g k M q bexp m K h j Rb nA H tr (.inl (.inr a)) = v) → y v = x v
    · have hA : AgreeOff (pfCA Lx g k M q bexp m K h j Rb nA H tr ∘ Sum.inl) y x :=
        fun v hv => hU v fun ⟨a, ha⟩ => hv ⟨_, ha⟩
      have hC : (y ∘ pfCA Lx g k M q bexp m K h j Rb nA H tr ∘ Sum.inl) ∘ Sum.inl =
          (x ∘ pfCA Lx g k M q bexp m K h j Rb nA H tr ∘ Sum.inl) ∘ Sum.inl := by
        funext c
        exact hU _ fun ⟨a, ha⟩ => absurd (hinj ha) (by simp)
      rw [if_pos hA, if_pos hC, if_pos hU]
      rfl
    · rw [if_neg hU]
      split_ifs with hA hC
      · exfalso
        apply hU
        intro v hv
        by_cases hr : ∃ a, (pfCA Lx g k M q bexp m K h j Rb nA H tr ∘ Sum.inl) a = v
        · obtain ⟨a, rfl⟩ := hr
          rcases a with c | a
          · exact congrFun hC c
          · exact absurd ⟨a, rfl⟩ hv
        · exact hA v hr
      · rfl
      · rfl
  · intro y x y' x' hy hx
    have ey : y ∘ pfCA Lx g k M q bexp m K h j Rb nA H tr ∘ Sum.inl =
        y' ∘ pfCA Lx g k M q bexp m K h j Rb nA H tr ∘ Sum.inl :=
      funext fun a => hy _ fun ⟨a', ha'⟩ => cE_ne_pfPA a' a ha'
    have ex : x ∘ pfCA Lx g k M q bexp m K h j Rb nA H tr ∘ Sum.inl =
        x' ∘ pfCA Lx g k M q bexp m K h j Rb nA H tr ∘ Sum.inl :=
      funext fun a => hx _ fun ⟨a', ha'⟩ => cE_ne_pfPA a' a ha'
    show F ((y ∘ pfCA Lx g k M q bexp m K h j Rb nA H tr ∘ Sum.inl) ∘ Sum.inl)
      ((y ∘ pfCA Lx g k M q bexp m K h j Rb nA H tr ∘ Sum.inl) ∘ Sum.inr)
      ((x ∘ pfCA Lx g k M q bexp m K h j Rb nA H tr ∘ Sum.inl) ∘ Sum.inr) =
      F ((y' ∘ pfCA Lx g k M q bexp m K h j Rb nA H tr ∘ Sum.inl) ∘ Sum.inl)
      ((y' ∘ pfCA Lx g k M q bexp m K h j Rb nA H tr ∘ Sum.inl) ∘ Sum.inr)
      ((x' ∘ pfCA Lx g k M q bexp m K h j Rb nA H tr ∘ Sum.inl) ∘ Sum.inr)
    rw [ey, ex]

end Dec

/-! ### The input conditions after the decoder -/

section Cond

variable {Lx g k M q bexp m K h j Rb nA H : ℕ} {tr : Bool → Fin H}

/-- **After the decoder of the call label, a clean colour input is admissible**: the computed
registers, the modes and the calls' scratch are unchanged, and the calls' workspace holds the
one-hot indicators of the call label with a clean load wire. -/
lemma cond_fDecA (htr : Function.Injective tr) (z : Bits (PFWA Lx g k M q bexp m K h j Rb nA H))
    (hcE : ∀ a, z (Sum.inl (cEA Lx g k M q bexp m K (hiA h j bexp) (loA h j bexp) Rb nA H a)) = false)
    (hcT : z (Sum.inl (cTA Lx g k M q bexp m K (hiA h j bexp) (loA h j bexp) Rb nA H)) = false)
    (hA : CleanA (z ∘ pfCA Lx g k M q bexp m K h j Rb nA H tr))
    (hG : ∀ d, Good (z ∘ pfCA Lx g k M q bexp m K h j Rb nA H tr ∘
      callC (n1 := 23) (n2 := 2 * h) (n3 := nW h j m) d)) :
    AdmC (GoodInd labW eInd tInd)
      (Circ.listFn (fDecA Lx g k M q bexp m K h j Rb nA H) z ∘ pfCA Lx g k M q bexp m K h j Rb nA H tr) := by
  have hdec := Circ.listFn_decoder (Lx + g + k)
    (Sum.inl ∘ cLA Lx g k M q bexp m K (hiA h j bexp) (loA h j bexp) Rb nA H)
    (Sum.inl ∘ cEA Lx g k M q bexp m K (hiA h j bexp) (loA h j bexp) Rb nA H)
    (Sum.inl_injective.comp cE_injectiveA) (fun i a => (cE_ne_cLA a i).symm) z hcE
  have hoff : ∀ v, (∀ a, (Sum.inl (cEA Lx g k M q bexp m K (hiA h j bexp) (loA h j bexp) Rb nA H a) :
      PFWA Lx g k M q bexp m K h j Rb nA H) ≠ v) →
      Circ.listFn (fDecA Lx g k M q bexp m K h j Rb nA H) z v = z v := fun v hv => hdec.2 v hv
  have hP : ∀ x, Circ.listFn (fDecA Lx g k M q bexp m K h j Rb nA H) z
      (pfCA Lx g k M q bexp m K h j Rb nA H tr (.inl x)) = z (pfCA Lx g k M q bexp m K h j Rb nA H tr (.inl x)) :=
    fun x => hoff _ fun a => cE_ne_pfPA a x
  obtain ⟨h1, h2, h3, h4⟩ := hA
  refine ⟨⟨fun v => ?_, fun v => ?_, fun v => ?_, fun i => ?_⟩, fun d => ⟨?_, ?_, ?_⟩⟩
  · rw [Function.comp_apply, hoff _ fun a => by simp [cEA, pfCA, pfAA, l1C]]
    exact h1 v
  · rw [Function.comp_apply, hoff _ fun a => by simp [cEA, pfCA, pfAA, l2C]]
    exact h2 v
  · rw [Function.comp_apply, hoff _ fun a => by simp [cEA, pfCA, pfAA, l3C]]
    exact h3 v
  · rw [Function.comp_apply, hoff _ fun a => by simp [cEA, pfCA, pfAA, muC, owFA]]
    exact h4 i
  · refine (good_congr_C fun v hv => ?_).1 (hG d)
    refine (hoff _ fun a ha => ?_).symm
    have e : (Sum.inl (cEA Lx g k M q bexp m K (hiA h j bexp) (loA h j bexp) Rb nA H a) :
        PFWA Lx g k M q bexp m K h j Rb nA H) = pfCA Lx g k M q bexp m K h j Rb nA H tr
          (callC (n1 := 23) (n2 := 2 * h) (n3 := nW h j m) d (cW (.inl a))) := rfl
    rw [e] at ha
    exact hv _ (callC_injective d (pfC_injectiveA htr ha))
  · intro a
    show Circ.listFn (fDecA Lx g k M q bexp m K h j Rb nA H) z
      (Sum.inl (cEA Lx g k M q bexp m K (hiA h j bexp) (loA h j bexp) Rb nA H a)) = _
    have hd : Circ.listFn (fDecA Lx g k M q bexp m K h j Rb nA H) z
        (Sum.inl (cEA Lx g k M q bexp m K (hiA h j bexp) (loA h j bexp) Rb nA H a)) =
        decide (z ∘ Sum.inl ∘ cLA Lx g k M q bexp m K (hiA h j bexp) (loA h j bexp) Rb nA H = a) :=
      hdec.1 a
    rw [hd]
    congr 2
    funext i
    exact (hP (.inl (.inl i))).symm
  · show Circ.listFn (fDecA Lx g k M q bexp m K h j Rb nA H) z
      (Sum.inl (cTA Lx g k M q bexp m K (hiA h j bexp) (loA h j bexp) Rb nA H)) = false
    rw [hoff _ fun a => by simp [cEA, cTA]]
    exact hcT

end Cond
end Colour

end Graded
