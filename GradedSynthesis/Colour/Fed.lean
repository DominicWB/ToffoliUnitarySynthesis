import GradedSynthesis.Colour.Leaf
import GradedSynthesis.Supply.PackedCalls

/-!
# The packed parent feeding one compact colour

The layout `PFW`: the wires of the packed parent with its calls (`Supply.PCW`, with the compact
address split as the calls' address split), and the colour's own wires `XCW` (selector, direction
and enable, coins, flag, the group bits of `r`, the grade and the three computed-bit registers).
`pfC` places the colour: its label on the call label, its call scratch and leaf data on the
calls' shared wires, its modes and its compact address `p, r_intra` on the own wires of call `0`,
its six resource registers on the six destination slots of the supply, and the rest on `XCW`.
-/

open Matrix

set_option linter.unusedSectionVars false
set_option synthInstance.maxSize 16384

namespace Graded

namespace Colour

open Prog SelLeaf Supply Bank Parity

/-! ### The layout -/

section Layout

variable (Lx g k M q bexp m K h j Rb nA : ℕ)

/-- **The colour's own wires** besides those shared with the packed layout: selector, direction
and enable, coins, flag, the group bits of `r`, the grade and the three computed-bit registers. -/
abbrev XCW : Type :=
  (Fin 4 ⊕ Fin 2) ⊕ (((Fin 2 ⊕ (Unit ⊕ Fin h)) ⊕ Unit) ⊕
    ((Fin 6 ⊕ Fin 23) ⊕ ((Fin 1 ⊕ Fin (2 * h)) ⊕ (Fin 1 ⊕ Fin (nW h j m)))))

/-- **The wires of the packed parent feeding one colour.** -/
abbrev PFW : Type := PCW Lx g k M q bexp m K (hiA h j bexp) (loA h j bexp) Rb nA ⊕ XCW m h j

/-- The colour wires on this layout (label `Lx + g + k`, workspace of the call label). -/
abbrev CWp : Type :=
  CWr bexp m K (Lx + g + k) h j (CcP Lx g k) 23 (2 * h) (nW h j m)

/-- A wire shared by the calls. -/
def shF (s : ShW bexp m K (hiA h j bexp) (loA h j bexp) (CcP Lx g k)) :
    PFW Lx g k M q bexp m K h j Rb nA := .inl (.inr (.inr (.inr (.inr (.inr (.inr (.inl s)))))))

/-- An own wire of call `d` of the packed layout. -/
def owF (d : Fin 3) (o : OwnW (hiA h j bexp) (loA h j bexp)) :
    PFW Lx g k M q bexp m K h j Rb nA := .inl (.inr (.inr (.inr (.inr (.inr (.inr (.inr (d, o))))))))

/-- The resource slot of a load (`false`) or erase (`true`) register. -/
def bF : Bool → Fin 2
  | false => 0
  | true => 1

/-- The placement of the persistent colour wires. -/
noncomputable def pfP : PP bexp m (Lx + g + k) h j → PFW Lx g k M q bexp m K h j Rb nA
  | .inl (.inl i) => .inl (cL Lx g k M q bexp m K (hiA h j bexp) (loA h j bexp) Rb nA i)
  | .inl (.inr (.inl s)) => .inr (.inl (.inl s))
  | .inl (.inr (.inr i)) => .inr (.inl (.inr i))
  | .inr (.inl (.inl c)) => .inr (.inr (.inl (.inl (.inl c))))
  | .inr (.inl (.inr (.inl u))) => .inr (.inr (.inl (.inl (.inr (.inl u)))))
  | .inr (.inl (.inr (.inr (.inl (.inl e))))) => .inr (.inr (.inl (.inl (.inr (.inr e)))))
  | .inr (.inl (.inr (.inr (.inl (.inr u))))) =>
      owF Lx g k M q bexp m K h j Rb nA 0 (.inr (eA h j bexp (.inr u)))
  | .inr (.inl (.inr (.inr (.inr w)))) => shF Lx g k M q bexp m K h j Rb nA (.inr (.inl (.inl w)))
  | .inr (.inr (.inl u)) => .inr (.inr (.inl (.inr u)))
  | .inr (.inr (.inr (.inl v))) =>
      owF Lx g k M q bexp m K h j Rb nA 0 (.inr (eA h j bexp (.inl v)))
  | .inr (.inr (.inr (.inr x))) => shF Lx g k M q bexp m K h j Rb nA (.inr (.inl (.inr x)))

/-- The placement of the colour's ancillas. -/
noncomputable def pfA :
    PA bexp m K h j (CcP Lx g k) 23 (2 * h) (nW h j m) → PFW Lx g k M q bexp m K h j Rb nA
  | .inl (.inl (.inl k')) => shF Lx g k M q bexp m K h j Rb nA (.inl k')
  | .inl (.inl (.inr τ)) => shF Lx g k M q bexp m K h j Rb nA (.inr (.inr (.inl τ)))
  | .inl (.inr (.inl c)) => shF Lx g k M q bexp m K h j Rb nA (.inr (.inr (.inr (.inl c))))
  | .inl (.inr (.inr (.inl t))) =>
      shF Lx g k M q bexp m K h j Rb nA (.inr (.inr (.inr (.inr (.inl t)))))
  | .inl (.inr (.inr (.inr (.inl t)))) =>
      shF Lx g k M q bexp m K h j Rb nA (.inr (.inr (.inr (.inr (.inr (.inl t))))))
  | .inl (.inr (.inr (.inr (.inr β)))) =>
      shF Lx g k M q bexp m K h j Rb nA (.inr (.inr (.inr (.inr (.inr (.inr β))))))
  | .inr (.inl i) => owF Lx g k M q bexp m K h j Rb nA 0 (.inl i)
  | .inr (.inr (.inl (d, b, β))) =>
      .inl ((pW Lx g k M q bexp m K (hiA h j bexp) (loA h j bexp) Rb nA).yW (bF b) d β)
  | .inr (.inr (.inr (.inl v))) => .inr (.inr (.inr (.inl v)))
  | .inr (.inr (.inr (.inr (.inl v)))) => .inr (.inr (.inr (.inr (.inl v))))
  | .inr (.inr (.inr (.inr (.inr v)))) => .inr (.inr (.inr (.inr (.inr v))))

/-- **The placement of the colour.** -/
noncomputable def pfC : CWp Lx g k bexp m K h j → PFW Lx g k M q bexp m K h j Rb nA :=
  Sum.elim (pfP Lx g k M q bexp m K h j Rb nA) (pfA Lx g k M q bexp m K h j Rb nA)

end Layout

section Wiring

variable {Lx g k M q bexp m K h j Rb nA : ℕ}

@[simp] lemma bF_inj (b b' : Bool) : bF b = bF b' ↔ b = b' := by
  cases b <;> cases b' <;> decide

set_option maxHeartbeats 1600000 in
lemma pfP_injective : Function.Injective (pfP Lx g k M q bexp m K h j Rb nA) := by
  intro x y hxy
  rcases x with ((i | s | i) | ((c | u | (e | u) | w) | (u | v | x))) <;>
  rcases y with ((i' | s' | i') | ((c' | u' | (e' | u') | w') | (u' | v' | x'))) <;>
  simp_all [pfP, cL, shF, owF]

set_option maxHeartbeats 1600000 in
lemma pfA_injective : Function.Injective (pfA Lx g k M q bexp m K h j Rb nA) := by
  intro x y hxy
  rcases x with (((k' | τ) | (c | t | t | β)) | (i | ⟨d, b, β⟩ | v | v | v)) <;>
  rcases y with (((k'' | τ') | (c' | t' | t' | β')) | (i' | ⟨d', b', β'⟩ | v' | v' | v')) <;>
  simp_all [pfA, shF, owF, Wires.yW]

set_option maxHeartbeats 1600000 in
lemma pfP_ne_pfA (x : PP bexp m (Lx + g + k) h j)
    (y : PA bexp m K h j (CcP Lx g k) 23 (2 * h) (nW h j m)) :
    pfP Lx g k M q bexp m K h j Rb nA x ≠ pfA Lx g k M q bexp m K h j Rb nA y := by
  intro hxy
  rcases x with ((i | s | i) | ((c | u | (e | u) | w) | (u | v | x))) <;>
  rcases y with (((k'' | τ') | (c' | t' | t' | β')) | (i' | ⟨d', b', β'⟩ | v' | v' | v')) <;>
  simp_all [pfP, pfA, cL, shF, owF, Wires.yW]

lemma pfC_injective : Function.Injective (pfC Lx g k M q bexp m K h j Rb nA) := by
  rintro (x | x) (y | y) hxy
  · exact congrArg Sum.inl (pfP_injective hxy)
  · exact absurd hxy (pfP_ne_pfA x y)
  · exact absurd hxy.symm (pfP_ne_pfA y x)
  · exact congrArg Sum.inr (pfA_injective hxy)

lemma pfC_lab (d : Fin 3) (i : Fin (Lx + g + k)) :
    pfC Lx g k M q bexp m K h j Rb nA (callC (n1 := 23) (n2 := 2 * h) (n3 := nW h j m) d
      (labW i)) = .inl (cL Lx g k M q bexp m K (hiA h j bexp) (loA h j bexp) Rb nA i) := rfl

lemma pfC_res (d : Fin 3) (b : Bool)
    (β : Fin (LeafCall.wd (hiA h j bexp) (loA h j bexp) K + LeafCall.wd (hiA h j bexp) (loA h j bexp) K)) :
    pfC Lx g k M q bexp m K h j Rb nA (callC (n1 := 23) (n2 := 2 * h) (n3 := nW h j m) d
      ((SelLeaf.W b).res β)) =
      .inl ((pW Lx g k M q bexp m K (hiA h j bexp) (loA h j bexp) Rb nA).yW (bF b) d β) := by
  cases b <;> rfl

lemma bF_decide (c : Fin 2) : bF (decide (c = 1)) = c := by
  fin_cases c <;> rfl

/-- **The supply's pending state on slot `(c, d)` is the colour's placed pending state.** -/
lemma pend_match
    (tab : Bits (Fin (Lx + g + k)) → Bits (Fin (hiA h j bexp)) → Bits (Fin (loA h j bexp)) →
      Bits (Fin K)) (c : Fin 2) (d : Fin 3) :
    liftOp (pfC Lx g k M q bexp m K h j Rb nA)
        (pendC bexp m K (Lx + g + k) h j (CcP Lx g k) tab (c, d)) =
      liftOp Sum.inl ((pW Lx g k M q bexp m K (hiA h j bexp) (loA h j bexp) Rb nA).pendC
        (XorLk.Wires.lkF tab) (cL Lx g k M q bexp m K (hiA h j bexp) (loA h j bexp) Rb nA) (c, d)) := by
  unfold pendC Wires.pendC
  rw [← liftOp_comp pfC_injective (callC_injective d),
    SelLeaf.liftOp_pend (pfC_injective.comp (callC_injective d)), liftOp_mul Sum.inl_injective,
    liftOp_selQ Sum.inl_injective, liftOp_hReg Sum.inl_injective]
  have el : (pfC Lx g k M q bexp m K h j Rb nA ∘ callC (n1 := 23) (n2 := 2 * h) (n3 := nW h j m)
      (c, d).2) ∘ (SelLeaf.W (decide ((c, d).1 = 1))).lab =
      Sum.inl ∘ cL Lx g k M q bexp m K (hiA h j bexp) (loA h j bexp) Rb nA :=
    funext fun i => pfC_lab d i
  have er : (pfC Lx g k M q bexp m K h j Rb nA ∘ callC (n1 := 23) (n2 := 2 * h) (n3 := nW h j m)
      (c, d).2) ∘ (SelLeaf.W (decide ((c, d).1 = 1))).res =
      Sum.inl ∘ (pW Lx g k M q bexp m K (hiA h j bexp) (loA h j bexp) Rb nA).yW (c, d).1 (c, d).2 :=
    funext fun β => by
      rw [Function.comp_apply, Function.comp_apply, pfC_res, bF_decide]
      rfl
  rw [el, er]
  rfl

/-- **The supply's six pending states are the colour's six placed pending states.** -/
lemma six_match
    (tab : Bits (Fin (Lx + g + k)) → Bits (Fin (hiA h j bexp)) → Bits (Fin (loA h j bexp)) →
      Bits (Fin K)) :
    liftOp (pfC Lx g k M q bexp m K h j Rb nA)
        (sixP bexp m K (Lx + g + k) h j (CcP Lx g k) tab) =
      liftOp Sum.inl ((pW Lx g k M q bexp m K (hiA h j bexp) (loA h j bexp) Rb nA).sixC
        (XorLk.Wires.lkF tab) (cL Lx g k M q bexp m K (hiA h j bexp) (loA h j bexp) Rb nA)) := by
  unfold sixP Wires.sixC
  simp only [liftOp_mul pfC_injective, liftOp_mul Sum.inl_injective, pend_match]

end Wiring

/-! ### The decoder of the call label around the colour -/

section Dec

variable (Lx g k M q bexp m K h j Rb nA : ℕ)

/-- **The decoder of the call label** into the colour's correction indicators (the calls' shared
indicator workspace). -/
def fDec : List (Gate (PFW Lx g k M q bexp m K h j Rb nA)) :=
  Circ.decoder (Lx + g + k)
    (Sum.inl ∘ cL Lx g k M q bexp m K (hiA h j bexp) (loA h j bexp) Rb nA)
    (Sum.inl ∘ cE Lx g k M q bexp m K (hiA h j bexp) (loA h j bexp) Rb nA)

variable {Lx g k M q bexp m K h j Rb nA}

lemma fDec_classical : ∀ x ∈ fDec Lx g k M q bexp m K h j Rb nA, Circ.Classical x :=
  Circ.decoder_classical _ _ _

lemma inl_cE_eq (a : Bits (Fin (Lx + g + k))) :
    (Sum.inl (cE Lx g k M q bexp m K (hiA h j bexp) (loA h j bexp) Rb nA a) :
      PFW Lx g k M q bexp m K h j Rb nA) =
      pfC Lx g k M q bexp m K h j Rb nA (.inr (.inl (.inr (.inl (.inl a))))) := rfl

lemma inl_cT_eq :
    (Sum.inl (cT Lx g k M q bexp m K (hiA h j bexp) (loA h j bexp) Rb nA) :
      PFW Lx g k M q bexp m K h j Rb nA) =
      pfC Lx g k M q bexp m K h j Rb nA (.inr (.inl (.inr (.inl (.inr ()))))) := rfl

lemma inl_cL_eq (i : Fin (Lx + g + k)) :
    (Sum.inl (cL Lx g k M q bexp m K (hiA h j bexp) (loA h j bexp) Rb nA i) :
      PFW Lx g k M q bexp m K h j Rb nA) =
      pfC Lx g k M q bexp m K h j Rb nA (.inl (.inl (.inl i))) := rfl

lemma cE_ne_pfP (a : Bits (Fin (Lx + g + k))) (x : PP bexp m (Lx + g + k) h j) :
    (Sum.inl (cE Lx g k M q bexp m K (hiA h j bexp) (loA h j bexp) Rb nA a) :
      PFW Lx g k M q bexp m K h j Rb nA) ≠ pfP Lx g k M q bexp m K h j Rb nA x :=
  fun he => pfP_ne_pfA x (.inl (.inr (.inl (.inl a)))) he.symm

lemma cE_ne_cL (a : Bits (Fin (Lx + g + k))) (i : Fin (Lx + g + k)) :
    (Sum.inl (cE Lx g k M q bexp m K (hiA h j bexp) (loA h j bexp) Rb nA a) :
      PFW Lx g k M q bexp m K h j Rb nA) ≠
      Sum.inl (cL Lx g k M q bexp m K (hiA h j bexp) (loA h j bexp) Rb nA i) := by
  simp [cE, cL]

lemma fDec_frame : Circ.Frame (fDec Lx g k M q bexp m K h j Rb nA)
    (fun w => (∃ i, Sum.inl (cL Lx g k M q bexp m K (hiA h j bexp) (loA h j bexp) Rb nA i) = w) ∨
      ∃ a, Sum.inl (cE Lx g k M q bexp m K (hiA h j bexp) (loA h j bexp) Rb nA a) = w) :=
  Circ.decoder_frame _ _ _

lemma fDec_off (z : Bits (PFW Lx g k M q bexp m K h j Rb nA)) (v : PFW Lx g k M q bexp m K h j Rb nA)
    (hv : ∀ a, Sum.inl (cE Lx g k M q bexp m K (hiA h j bexp) (loA h j bexp) Rb nA a) ≠ v) :
    Circ.listFn (fDec Lx g k M q bexp m K h j Rb nA) z v = z v :=
  listFn_decoder_of_not _ _ z v hv

lemma fDec_rev_off (z : Bits (PFW Lx g k M q bexp m K h j Rb nA))
    (v : PFW Lx g k M q bexp m K h j Rb nA)
    (hv : ∀ a, Sum.inl (cE Lx g k M q bexp m K (hiA h j bexp) (loA h j bexp) Rb nA a) ≠ v) :
    Circ.listFn (fDec Lx g k M q bexp m K h j Rb nA).reverse z v = z v :=
  listFn_decoder_rev_of_not _ _ z v hv

/-- The decoder commutes with a pending state of the supply placed on the joint layout. -/
lemma comm_fDec_pend {A : ℕ} (gg : Bits (Fin A) → Matrix (Fin (LeafCall.wd (hiA h j bexp)
    (loA h j bexp) K)) (Fin (LeafCall.wd (hiA h j bexp) (loA h j bexp) K)) (ZMod 2))
    (b : Fin A → PCW Lx g k M q bexp m K (hiA h j bexp) (loA h j bexp) Rb nA)
    (hb : ∀ i a, Sum.inl (cE Lx g k M q bexp m K (hiA h j bexp) (loA h j bexp) Rb nA a) ≠
      (Sum.inl (b i) : PFW Lx g k M q bexp m K h j Rb nA))
    (cd : Fin 2 × Fin 3) :
    Commute (Circ.listOp (fDec Lx g k M q bexp m K h j Rb nA))
      (liftOp Sum.inl ((pW Lx g k M q bexp m K (hiA h j bexp) (loA h j bexp) Rb nA).pendC gg b cd)) := by
  unfold Wires.pendC
  rw [liftOp_mul Sum.inl_injective, liftOp_selQ Sum.inl_injective, liftOp_hReg Sum.inl_injective]
  refine Commute.mul_right ?_ ?_
  · unfold selQ
    refine (comm_mono_id_classical fDec_classical ?_).symm
    intro z
    have e1 : Circ.listFn (fDec Lx g k M q bexp m K h j Rb nA) z ∘ (Sum.inl ∘ b) =
        z ∘ (Sum.inl ∘ b) := funext fun i => fDec_off z _ fun a => hb i a
    have e2 : Circ.listFn (fDec Lx g k M q bexp m K h j Rb nA) z ∘
        (Sum.inl ∘ (pW Lx g k M q bexp m K (hiA h j bexp) (loA h j bexp) Rb nA).yW cd.1 cd.2) =
        z ∘ (Sum.inl ∘ (pW Lx g k M q bexp m K (hiA h j bexp) (loA h j bexp) Rb nA).yW cd.1 cd.2) :=
      funext fun β => fDec_off z _ fun a => by simp [cE, Wires.yW]
    simp only [e1, e2]
  · exact listOp_comm_of_disjoint fDec_frame (frame_hReg _) fun v hv ⟨β, hβ⟩ => by
      subst hβ
      rcases hv with ⟨i, hi⟩ | ⟨a, ha⟩
      · simp [cL, Wires.yW] at hi
      · simp [cE, Wires.yW] at ha

/-- **The decoder commutes with the six pending states of the supply.** -/
lemma comm_fDec_six
    (tab : Bits (Fin (Lx + g + k)) → Bits (Fin (hiA h j bexp)) → Bits (Fin (loA h j bexp)) →
      Bits (Fin K)) :
    Circ.listOp (fDec Lx g k M q bexp m K h j Rb nA) *
        liftOp (pfC Lx g k M q bexp m K h j Rb nA) (sixP bexp m K (Lx + g + k) h j (CcP Lx g k) tab) =
      liftOp (pfC Lx g k M q bexp m K h j Rb nA) (sixP bexp m K (Lx + g + k) h j (CcP Lx g k) tab) *
        Circ.listOp (fDec Lx g k M q bexp m K h j Rb nA) := by
  have hc : ∀ cd : Fin 2 × Fin 3, Commute (Circ.listOp (fDec Lx g k M q bexp m K h j Rb nA))
      (liftOp Sum.inl ((pW Lx g k M q bexp m K (hiA h j bexp) (loA h j bexp) Rb nA).pendC
        (XorLk.Wires.lkF tab) (cL Lx g k M q bexp m K (hiA h j bexp) (loA h j bexp) Rb nA) cd)) :=
    comm_fDec_pend _ _ (fun i a => cE_ne_cL a i)
  rw [six_match]
  unfold Wires.sixC
  simp only [liftOp_mul Sum.inl_injective]
  exact ((hc _).mul_right ((hc _).mul_right ((hc _).mul_right ((hc _).mul_right
    ((hc _).mul_right (hc _)))))).eq

/-- **The reversed decoder commutes with a placed selection over the colour's controls.** -/
lemma comm_fDec_sel (F : Bits (Fin (Lx + g + k) ⊕ (Fin 4 ⊕ Fin 2)) →
      Op (WN h j (LW m) ⊕ DQ h j (Fin bexp))) :
    Circ.listOp (fDec Lx g k M q bexp m K h j Rb nA).reverse *
        liftOp (pfC Lx g k M q bexp m K h j Rb nA) (liftOp Sum.inl (selOpG F)) =
      liftOp (pfC Lx g k M q bexp m K h j Rb nA) (liftOp Sum.inl (selOpG F)) *
        Circ.listOp (fDec Lx g k M q bexp m K h j Rb nA).reverse := by
  classical
  rw [← liftOp_comp pfC_injective Sum.inl_injective]
  have hinj : Function.Injective (pfC Lx g k M q bexp m K h j Rb nA ∘ Sum.inl) :=
    pfC_injective.comp Sum.inl_injective
  refine comm_classical_of_inv (Circ.classical_reverse fDec_classical) ?_
  refine inv_of_local (S := fun v => ∃ i, Sum.inl (cL Lx g k M q bexp m K (hiA h j bexp)
      (loA h j bexp) Rb nA i) = v)
    (T := fun v => ∃ a, Sum.inl (cE Lx g k M q bexp m K (hiA h j bexp) (loA h j bexp) Rb nA a) = v)
    (U := fun v => ∃ a, pfC Lx g k M q bexp m K h j Rb nA (.inl (.inr a)) = v)
    (fDec_frame.reverse) (fun z v hv => fDec_rev_off z v fun a h => hv ⟨a, h⟩) ?_ ?_
    (B := fun y x => F (y ∘ pfC Lx g k M q bexp m K h j Rb nA ∘ Sum.inl ∘ Sum.inl)
      (y ∘ pfC Lx g k M q bexp m K h j Rb nA ∘ Sum.inl ∘ Sum.inr)
      (x ∘ pfC Lx g k M q bexp m K h j Rb nA ∘ Sum.inl ∘ Sum.inr)) ?_ ?_
  · rintro v ⟨i, rfl⟩ ⟨a, ha⟩
    rw [inl_cL_eq] at ha
    exact absurd (pfC_injective ha) (by simp)
  · rintro v ⟨a, rfl⟩ ⟨a', ha'⟩
    exact cE_ne_pfP a _ ha'.symm
  · intro y x
    rw [liftOp_apply hinj]
    unfold selOpG
    simp only [Matrix.of_apply]
    by_cases hU : ∀ v, ¬(∃ a, pfC Lx g k M q bexp m K h j Rb nA (.inl (.inr a)) = v) → y v = x v
    · have hA : AgreeOff (pfC Lx g k M q bexp m K h j Rb nA ∘ Sum.inl) y x :=
        fun v hv => hU v fun ⟨a, ha⟩ => hv ⟨_, ha⟩
      have hC : (y ∘ pfC Lx g k M q bexp m K h j Rb nA ∘ Sum.inl) ∘ Sum.inl =
          (x ∘ pfC Lx g k M q bexp m K h j Rb nA ∘ Sum.inl) ∘ Sum.inl := by
        funext c
        exact hU _ fun ⟨a, ha⟩ => absurd (hinj ha) (by simp)
      rw [if_pos hA, if_pos hC, if_pos hU]
      rfl
    · rw [if_neg hU]
      split_ifs with hA hC
      · exfalso
        apply hU
        intro v hv
        by_cases hr : ∃ a, (pfC Lx g k M q bexp m K h j Rb nA ∘ Sum.inl) a = v
        · obtain ⟨a, rfl⟩ := hr
          rcases a with c | a
          · exact congrFun hC c
          · exact absurd ⟨a, rfl⟩ hv
        · exact hA v hr
      · rfl
      · rfl
  · intro y x y' x' hy hx
    have ey : y ∘ pfC Lx g k M q bexp m K h j Rb nA ∘ Sum.inl =
        y' ∘ pfC Lx g k M q bexp m K h j Rb nA ∘ Sum.inl :=
      funext fun a => hy _ fun ⟨a', ha'⟩ => cE_ne_pfP a' a ha'
    have ex : x ∘ pfC Lx g k M q bexp m K h j Rb nA ∘ Sum.inl =
        x' ∘ pfC Lx g k M q bexp m K h j Rb nA ∘ Sum.inl :=
      funext fun a => hx _ fun ⟨a', ha'⟩ => cE_ne_pfP a' a ha'
    show F ((y ∘ pfC Lx g k M q bexp m K h j Rb nA ∘ Sum.inl) ∘ Sum.inl)
      ((y ∘ pfC Lx g k M q bexp m K h j Rb nA ∘ Sum.inl) ∘ Sum.inr)
      ((x ∘ pfC Lx g k M q bexp m K h j Rb nA ∘ Sum.inl) ∘ Sum.inr) =
      F ((y' ∘ pfC Lx g k M q bexp m K h j Rb nA ∘ Sum.inl) ∘ Sum.inl)
      ((y' ∘ pfC Lx g k M q bexp m K h j Rb nA ∘ Sum.inl) ∘ Sum.inr)
      ((x' ∘ pfC Lx g k M q bexp m K h j Rb nA ∘ Sum.inl) ∘ Sum.inr)
    rw [ey, ex]

end Dec

/-! ### The input conditions after the decoder -/

section Cond

variable {Lx g k M q bexp m K h j Rb nA : ℕ}

/-- **After the decoder of the call label, a clean colour input is admissible**: the computed
registers, the modes and the calls' scratch are unchanged, and the calls' workspace holds the
one-hot indicators of the call label with a clean load wire. -/
lemma cond_fDec (z : Bits (PFW Lx g k M q bexp m K h j Rb nA))
    (hcE : ∀ a, z (Sum.inl (cE Lx g k M q bexp m K (hiA h j bexp) (loA h j bexp) Rb nA a)) = false)
    (hcT : z (Sum.inl (cT Lx g k M q bexp m K (hiA h j bexp) (loA h j bexp) Rb nA)) = false)
    (hA : CleanA (z ∘ pfC Lx g k M q bexp m K h j Rb nA))
    (hG : ∀ d, Good (z ∘ pfC Lx g k M q bexp m K h j Rb nA ∘
      callC (n1 := 23) (n2 := 2 * h) (n3 := nW h j m) d)) :
    AdmC (GoodInd labW eInd tInd)
      (Circ.listFn (fDec Lx g k M q bexp m K h j Rb nA) z ∘ pfC Lx g k M q bexp m K h j Rb nA) := by
  have hdec := Circ.listFn_decoder (Lx + g + k)
    (Sum.inl ∘ cL Lx g k M q bexp m K (hiA h j bexp) (loA h j bexp) Rb nA)
    (Sum.inl ∘ cE Lx g k M q bexp m K (hiA h j bexp) (loA h j bexp) Rb nA)
    (Sum.inl_injective.comp cE_injective) (fun i a => (cE_ne_cL a i).symm) z hcE
  have hoff : ∀ v, (∀ a, (Sum.inl (cE Lx g k M q bexp m K (hiA h j bexp) (loA h j bexp) Rb nA a) :
      PFW Lx g k M q bexp m K h j Rb nA) ≠ v) →
      Circ.listFn (fDec Lx g k M q bexp m K h j Rb nA) z v = z v := fun v hv => hdec.2 v hv
  have hP : ∀ x, Circ.listFn (fDec Lx g k M q bexp m K h j Rb nA) z
      (pfC Lx g k M q bexp m K h j Rb nA (.inl x)) = z (pfC Lx g k M q bexp m K h j Rb nA (.inl x)) :=
    fun x => hoff _ fun a => cE_ne_pfP a x
  obtain ⟨h1, h2, h3, h4⟩ := hA
  refine ⟨⟨fun v => ?_, fun v => ?_, fun v => ?_, fun i => ?_⟩, fun d => ⟨?_, ?_, ?_⟩⟩
  · rw [Function.comp_apply, hoff _ fun a => by simp [cE, pfC, pfA, l1C]]
    exact h1 v
  · rw [Function.comp_apply, hoff _ fun a => by simp [cE, pfC, pfA, l2C]]
    exact h2 v
  · rw [Function.comp_apply, hoff _ fun a => by simp [cE, pfC, pfA, l3C]]
    exact h3 v
  · rw [Function.comp_apply, hoff _ fun a => by simp [cE, pfC, pfA, muC, owF]]
    exact h4 i
  · refine (good_congr_C fun v hv => ?_).1 (hG d)
    refine (hoff _ fun a ha => ?_).symm
    have e : (Sum.inl (cE Lx g k M q bexp m K (hiA h j bexp) (loA h j bexp) Rb nA a) :
        PFW Lx g k M q bexp m K h j Rb nA) = pfC Lx g k M q bexp m K h j Rb nA
          (callC (n1 := 23) (n2 := 2 * h) (n3 := nW h j m) d (cW (.inl a))) := rfl
    rw [e] at ha
    exact hv _ (callC_injective d (pfC_injective ha))
  · intro a
    show Circ.listFn (fDec Lx g k M q bexp m K h j Rb nA) z
      (Sum.inl (cE Lx g k M q bexp m K (hiA h j bexp) (loA h j bexp) Rb nA a)) = _
    have hd : Circ.listFn (fDec Lx g k M q bexp m K h j Rb nA) z
        (Sum.inl (cE Lx g k M q bexp m K (hiA h j bexp) (loA h j bexp) Rb nA a)) =
        decide (z ∘ Sum.inl ∘ cL Lx g k M q bexp m K (hiA h j bexp) (loA h j bexp) Rb nA = a) :=
      hdec.1 a
    rw [hd]
    congr 2
    funext i
    exact (hP (.inl (.inl i))).symm
  · show Circ.listFn (fDec Lx g k M q bexp m K h j Rb nA) z
      (Sum.inl (cT Lx g k M q bexp m K (hiA h j bexp) (loA h j bexp) Rb nA)) = false
    rw [hoff _ fun a => by simp [cE, cT]]
    exact hcT

end Cond

/-! ### The packed parent feeding one colour at the layout `l` -/

section Main

open Round Depth

variable {l Lx g k M q h j Rb : ℕ}

/-- **The packed parent feeding one compact colour**: the compact packed supply (decoders of the
outer label, the group and the entry, the packed parent with its indicator-loaded correction, the
decoders reversed), then the decoder of the call label into the calls' indicator workspace, the
colour's elementary circuit with its three interleaved calls on the six destination slots, and the
decoder reversed. -/
noncomputable def fedCirc
    (tab : Bits (Fin (Lx + g + k)) → Bits (Fin (hiA h j (bexp l))) → Bits (Fin (loA h j (bexp l))) →
      Bits (Fin (KL l)))
    (encG : Bits (Fin g) ≃ Fin M) (enc : Bits (Fin k) ≃ Fin q × Fin q)
    (m' : Fin M → Fin (nEv q 2) → Fin Rb × Fin Rb) (rt : Router Rb (nEv q 2))
    (t : Fin h → Bool) :
    Circ (PFW Lx g k M q (bexp l) (gridExp l) (KL l) h j Rb (BatchW.ancN rt.k Rb)) :=
  ((pSup tab encG enc m' rt).map Sum.inl).seq
    ((Circ.ofList (fDec Lx g k M q (bexp l) (gridExp l) (KL l) h j Rb (BatchW.ancN rt.k Rb))).seq
      (((colourL l (Lx + g + k) h j t tab).map
          (pfC Lx g k M q (bexp l) (gridExp l) (KL l) h j Rb (BatchW.ancN rt.k Rb))).seq
        (Circ.ofList (fDec Lx g k M q (bexp l) (gridExp l) (KL l) h j Rb
          (BatchW.ancN rt.k Rb)).reverse)))

/-- **The records of the packed parent feeding one compact colour.** On inputs with clean
routing work, stored registers, entry and group indicators, parent register, both correction
workspaces and bank scratch, clean colour registers and modes, good calls (clean program
register, temporaries, lookup scratch and the six slots), and otherwise arbitrary (coherent outer
labels, groups, entries, selectors, directions, enables, addresses, child data and spectators),
the circuit takes the parent's pending state to the colour operation of the compact table, with
the records `teleWeights (R w + 6w)`: the packed parent is charged once and the six slots once
each. -/
theorem records_fed (F : SeedFamily l) (hl : 4095 ≤ l)
    (tab : Bits (Fin (Lx + g + k)) → Bits (Fin (hiA h j (bexp l))) → Bits (Fin (loA h j (bexp l))) →
      Bits (Fin (KL l)))
    (encG : Bits (Fin g) ≃ Fin M) (enc : Bits (Fin k) ≃ Fin q × Fin q)
    (m' : Fin M → Fin (nEv q 2) → Fin Rb × Fin Rb) (hm : IsBank m') (rt : Router Rb (nEv q 2))
    (hrt : BatchW.Tests m' rt) (t : Fin h → Bool) {Kc : Type*} [Fintype Kc] [DecidableEq Kc]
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
    RecordsAre (fedCirc tab encG enc m' rt t)
      (liftOp Sum.inl (selQ (pW Lx g k M q (bexp l) (gridExp l) (KL l) (hiA h j (bexp l))
          (loA h j (bexp l)) Rb (BatchW.ancN rt.k Rb)).labX
          (pR Lx g k M q (bexp l) (gridExp l) (KL l) (hiA h j (bexp l)) (loA h j (bexp l)) Rb
            (BatchW.ancN rt.k Rb))
          (packedQ (wd_pos (hiA h j (bexp l)) (loA h j (bexp l)) (KL l)) (pGrp tab encG enc) m') *
        Circ.listOp (Circ.hReg (pR Lx g k M q (bexp l) (gridExp l) (KL l) (hiA h j (bexp l))
          (loA h j (bexp l)) Rb (BatchW.ancN rt.k Rb)))) * E₀)
      (liftOp (pfC Lx g k M q (bexp l) (gridExp l) (KL l) h j Rb (BatchW.ancN rt.k Rb))
        (colT (bexp l) (gridExp l) (KL l) (Lx + g + k) h j (CcP Lx g k)
          (famU (bexp l) (gridExp l) (KL l) (Lx + g + k) h j tab fun x => decU (F := F) hl 0 x) t) *
        E₀)
      1 (teleWeights (Rb * LeafCall.wd (hiA h j (bexp l)) (loA h j (bexp l)) (KL l) +
        6 * LeafCall.wd (hiA h j (bexp l)) (loA h j (bexp l)) (KL l))) := by
  have h1 := RecordsAre.map_of Sum.inl_injective
    (fun E' hE' => records_pSup (bexp := bexp l) (m := gridExp l) tab encG enc m' hm rt hrt (E := E')
      hE') E₀ (fun z k' hz => (hE z k' hz).1)
  have h2 := records_around fDec_classical
    ((colourL l (Lx + g + k) h j t tab).map
      (pfC Lx g k M q (bexp l) (gridExp l) (KL l) h j Rb (BatchW.ancN rt.k Rb)))
    (comm_fDec_six tab) (comm_fDec_sel _)
    (fun z hz => cond_fDec z hz.1.1 hz.1.2 hz.2.1 hz.2.2)
    (fun E hE' => colourL_records F hl t tab pfC_injective E hE')
    (fun z k' hz => (hE z k' hz).2)
  rw [six_match] at h2
  have h3 := h1.seq h2
  rw [teleWeights_seq, Matrix.one_mul] at h3
  exact h3

end Main

/-! ### The elementary circuit and its resources -/

section Elem

variable {Lx g k M q bexp m K ah al Rb : ℕ}

/-- **The elementary compact packed supply**: the decoders, the packed supply and the decoders
reversed, each legalised. -/
noncomputable def supE (tab : Bits (Fin (Lx + g + k)) → Bits (Fin ah) → Bits (Fin al) → Bits (Fin K))
    (encG : Bits (Fin g) ≃ Fin M) (enc : Bits (Fin k) ≃ Fin q × Fin q)
    (m' : Fin M → Fin (nEv q 2) → Fin Rb × Fin Rb) (rt : Router Rb (nEv q 2)) :
    Circ (PCW Lx g k M q bexp m K ah al Rb (BatchW.ancN rt.k Rb)) :=
  (Circ.legal (Circ.ofList (pDecS Lx g k M q bexp m K ah al Rb (BatchW.ancN rt.k Rb) encG enc))).seq
    ((Circ.legal (pCore tab encG enc m' rt)).seq
      (Circ.legal (Circ.ofList
        (pDecS Lx g k M q bexp m K ah al Rb (BatchW.ancN rt.k Rb) encG enc).reverse)))

lemma recs_supE (tab : Bits (Fin (Lx + g + k)) → Bits (Fin ah) → Bits (Fin al) → Bits (Fin K))
    (encG : Bits (Fin g) ≃ Fin M) (enc : Bits (Fin k) ≃ Fin q × Fin q)
    (m' : Fin M → Fin (nEv q 2) → Fin Rb × Fin Rb) (rt : Router Rb (nEv q 2)) :
    (supE (bexp := bexp) (m := m) tab encG enc m' rt).recs = (pSup tab encG enc m' rt).recs := by
  simp only [supE, pSup, Circ.recs_seq, Circ.recs_legal]

/-- **Resources of the elementary compact packed supply**: elementary, with the Toffoli and
operation counts of the decoders (`2^n - 1` Toffoli gates and `2^{n+1} - 1` gates each) and of the
packed supply with its parent (`Supply.Wires.counts_states_packed`, `H = 2`). -/
theorem counts_supE (tab : Bits (Fin (Lx + g + k)) → Bits (Fin ah) → Bits (Fin al) → Bits (Fin K))
    (encG : Bits (Fin g) ≃ Fin M) (enc : Bits (Fin k) ≃ Fin q × Fin q)
    (m' : Fin M → Fin (nEv q 2) → Fin Rb × Fin Rb) (rt : Router Rb (nEv q 2)) :
    (supE (bexp := bexp) (m := m) tab encG enc m' rt).Elem ∧
      (supE (bexp := bexp) (m := m) tab encG enc m' rt).tofCount ≤
        2 * ((2 ^ Lx - 1) + ((2 ^ g - 1) + (2 ^ k - 1))) +
          (2 * (2 * (LeafCall.wd ah al K + LeafCall.wd ah al K) * (3 * (q * q) + 2 * q)) +
            2 * (2 * (LeafCall.wd ah al K * (2 * (rt.k * 2 ^ rt.k) + 3 * Rb)))) ∧
      (supE (bexp := bexp) (m := m) tab encG enc m' rt).opCount ≤
        3 * (2 * ((2 ^ (Lx + 1) - 1) + ((2 ^ (g + 1) - 1) + (2 ^ (k + 1) - 1))) +
          (2 * 3 * (LeafCall.wd ah al K + LeafCall.wd ah al K) +
            2 * (6 * (q * q) + 2 * (LeafCall.wd ah al K + LeafCall.wd ah al K) *
              (3 * (q * q) + 2 * q)) +
            (2 * (2 * (nEv q 2 * LeafCall.wd ah al K) + 2 * (LeafCall.wd ah al K *
                (2 * nEv q 2 + 6 * (rt.k * 2 ^ rt.k) + 3 * Rb))) +
              2 * (BatchW.ancN rt.k Rb * M) +
              (3 * (Rb * LeafCall.wd ah al K + Rb * LeafCall.wd ah al K) +
                (Rb * LeafCall.wd ah al K + Rb * LeafCall.wd ah al K + 1) * (2 * 2 ^ Lx + 1))))) := by
  have hdSt : ((pDecS Lx g k M q bexp m K ah al Rb (BatchW.ancN rt.k Rb) encG enc).map
      Gate.tof).sum = (2 ^ Lx - 1) + ((2 ^ g - 1) + (2 ^ k - 1)) := by
    simp only [pDecS, List.map_append, List.sum_append, XorLk.tof_decoder]
  have hdSl : (pDecS Lx g k M q bexp m K ah al Rb (BatchW.ancN rt.k Rb) encG enc).length =
      (2 ^ (Lx + 1) - 1) + ((2 ^ (g + 1) - 1) + (2 ^ (k + 1) - 1)) := by
    simp only [pDecS, List.length_append, Circ.length_decoder]
  have hT0 : ∀ s, ((pCorr (bexp := bexp) (m := m) tab encG enc m' rt s).map Gate.tof).sum ≤ 0 := by
    intro s
    rw [Nat.le_zero]
    apply List.sum_eq_zero
    intro n hn
    obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hn
    exact feedCorr_noT s x hx
  obtain ⟨-, -, he, hpt, hpo⟩ := (pW Lx g k M q bexp m K ah al Rb (BatchW.ancN rt.k Rb)).counts_states_packed
    (oneTile (nEv q 2) (LeafCall.wd ah al K) (wd_pos ah al K)) m' rt
    (qF Lx g k M q bexp m K ah al Rb (BatchW.ancN rt.k Rb))
    (pR Lx g k M q bexp m K ah al Rb (BatchW.ancN rt.k Rb)) (pCorr tab encG enc m' rt)
    (fun s => length_feedCorr_le _ _ s) hT0 (fun s => Wires.feedCorr_noT' _ _ _ _ s)
  have hpt' : (Circ.legal (pCore (bexp := bexp) (m := m) tab encG enc m' rt)).tofCount ≤
      2 * (2 * (LeafCall.wd ah al K + LeafCall.wd ah al K) * (3 * (q * q) + 2 * q)) +
        (2 * (2 * (LeafCall.wd ah al K * (2 * (rt.k * 2 ^ rt.k) + 3 * Rb))) + 0) := hpt
  have hpo' : (Circ.legal (pCore (bexp := bexp) (m := m) tab encG enc m' rt)).opCount ≤
      3 * (2 * 3 * (LeafCall.wd ah al K + LeafCall.wd ah al K) +
        2 * (6 * (q * q) + 2 * (LeafCall.wd ah al K + LeafCall.wd ah al K) *
          (3 * (q * q) + 2 * q)) +
        (2 * (2 * (nEv q 2 * LeafCall.wd ah al K) + 2 * (LeafCall.wd ah al K *
            (2 * nEv q 2 + 6 * (rt.k * 2 ^ rt.k) + 3 * Rb))) +
          2 * (BatchW.ancN rt.k Rb * M) +
          (3 * (Rb * LeafCall.wd ah al K + Rb * LeafCall.wd ah al K) +
            (Rb * LeafCall.wd ah al K + Rb * LeafCall.wd ah al K + 1) * (2 * 2 ^ Lx + 1)))) := hpo
  have hSN : (Circ.ofList (pDecS Lx g k M q bexp m K ah al Rb (BatchW.ancN rt.k Rb) encG enc)).NoT ∧
      (Circ.ofList (pDecS Lx g k M q bexp m K ah al Rb (BatchW.ancN rt.k Rb) encG enc).reverse).NoT :=
    ⟨Circ.noT_ofList fun y hy => (pDecS_classical encG enc y hy).noT,
      Circ.noT_ofList fun y hy => (pDecS_classical encG enc y (List.mem_reverse.1 hy)).noT⟩
  have t1 := Circ.tofCount_legal_le
    (Circ.ofList (pDecS Lx g k M q bexp m K ah al Rb (BatchW.ancN rt.k Rb) encG enc))
  have t2 := Circ.tofCount_legal_le
    (Circ.ofList (pDecS Lx g k M q bexp m K ah al Rb (BatchW.ancN rt.k Rb) encG enc).reverse)
  have o1 := Circ.opCount_legal_le
    (Circ.ofList (pDecS Lx g k M q bexp m K ah al Rb (BatchW.ancN rt.k Rb) encG enc))
  have o2 := Circ.opCount_legal_le
    (Circ.ofList (pDecS Lx g k M q bexp m K ah al Rb (BatchW.ancN rt.k Rb) encG enc).reverse)
  simp only [Circ.tofCount_ofList, Circ.opCount_ofList, List.map_reverse, List.sum_reverse,
    List.length_reverse, hdSt, hdSl] at t1 t2 o1 o2
  refine ⟨?_, ?_, ?_⟩
  · unfold supE
    exact (Circ.elem_legal hSN.1).seq (he.seq (Circ.elem_legal hSN.2))
  · unfold supE
    simp only [Circ.tofCount_seq]
    omega
  · unfold supE
    simp only [Circ.opCount_seq]
    omega

end Elem

section ElemL

open Round Depth

variable {l Lx g k M q h j Rb : ℕ}

/-- **The elementary circuit of the packed parent feeding one compact colour.** -/
noncomputable def fedE
    (tab : Bits (Fin (Lx + g + k)) → Bits (Fin (hiA h j (bexp l))) → Bits (Fin (loA h j (bexp l))) →
      Bits (Fin (KL l)))
    (encG : Bits (Fin g) ≃ Fin M) (enc : Bits (Fin k) ≃ Fin q × Fin q)
    (m' : Fin M → Fin (nEv q 2) → Fin Rb × Fin Rb) (rt : Router Rb (nEv q 2))
    (t : Fin h → Bool) :
    Circ (PFW Lx g k M q (bexp l) (gridExp l) (KL l) h j Rb (BatchW.ancN rt.k Rb)) :=
  ((supE tab encG enc m' rt).map Sum.inl).seq
    ((Circ.legal (Circ.ofList (fDec Lx g k M q (bexp l) (gridExp l) (KL l) h j Rb
        (BatchW.ancN rt.k Rb)))).seq
      (((colourL l (Lx + g + k) h j t tab).map
          (pfC Lx g k M q (bexp l) (gridExp l) (KL l) h j Rb (BatchW.ancN rt.k Rb))).seq
        (Circ.legal (Circ.ofList (fDec Lx g k M q (bexp l) (gridExp l) (KL l) h j Rb
          (BatchW.ancN rt.k Rb)).reverse))))

lemma recs_fedE
    (tab : Bits (Fin (Lx + g + k)) → Bits (Fin (hiA h j (bexp l))) → Bits (Fin (loA h j (bexp l))) →
      Bits (Fin (KL l)))
    (encG : Bits (Fin g) ≃ Fin M) (enc : Bits (Fin k) ≃ Fin q × Fin q)
    (m' : Fin M → Fin (nEv q 2) → Fin Rb × Fin Rb) (rt : Router Rb (nEv q 2)) (t : Fin h → Bool) :
    (fedE tab encG enc m' rt t).recs = (fedCirc tab encG enc m' rt t).recs := by
  simp only [fedE, fedCirc, Circ.recs_seq, Circ.recs_legal, Circ.recs_map Sum.inl_injective,
    recs_supE]

/-- **The number of wires of the joint layout**: the packed layout with the calls' address split
of the compact colour, and the colour's own `41 + 3h + n_W` wires. -/
theorem card_PFW (Lx g k M q bexp m K h j Rb nA : ℕ) :
    Fintype.card (PFW Lx g k M q bexp m K h j Rb nA) =
      Fintype.card (PCW Lx g k M q bexp m K (hiA h j bexp) (loA h j bexp) Rb nA) +
        (41 + 3 * h + nW h j m) := by
  rw [Fintype.card_sum]
  congr 1
  simp only [XCW, Fintype.card_sum, Fintype.card_fin, Fintype.card_unit]
  ring

/-- **The packed parent feeding one compact colour at the layout `l`, as one elementary circuit.**
The compact packed supply (decoders of the outer label, the group and the entry; the packed parent,
charged once; the decoders reversed) leaves the six pending states of the indicated group and entry
on the six destination slots, read from the compact table at the call label; the call label is
decoded into the calls' indicator workspace, the colour's three interleaved calls consume the six
states, and the indicators are erased. For arbitrary coherent outer labels, groups, entries,
selectors, directions, enables, addresses, child data and spectators, the circuit applies the colour
operation of the compact table, with the records `teleWeights (R w + 6w)`. It is elementary, with
the stated worst-record Toffoli count and operation count, on the stated number of wires. -/
theorem fed_endpoint (F : SeedFamily l) (hl : 4095 ≤ l)
    (tab : Bits (Fin (Lx + g + k)) → Bits (Fin (hiA h j (bexp l))) → Bits (Fin (loA h j (bexp l))) →
      Bits (Fin (KL l)))
    (encG : Bits (Fin g) ≃ Fin M) (enc : Bits (Fin k) ≃ Fin q × Fin q)
    (m' : Fin M → Fin (nEv q 2) → Fin Rb × Fin Rb) (hm : IsBank m') (rt : Router Rb (nEv q 2))
    (hrt : BatchW.Tests m' rt) (t : Fin h → Bool) {Kc : Type*} [Fintype Kc] [DecidableEq Kc]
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
    RecordsAre (fedE tab encG enc m' rt t)
      (liftOp Sum.inl (selQ (pW Lx g k M q (bexp l) (gridExp l) (KL l) (hiA h j (bexp l))
          (loA h j (bexp l)) Rb (BatchW.ancN rt.k Rb)).labX
          (pR Lx g k M q (bexp l) (gridExp l) (KL l) (hiA h j (bexp l)) (loA h j (bexp l)) Rb
            (BatchW.ancN rt.k Rb))
          (packedQ (wd_pos (hiA h j (bexp l)) (loA h j (bexp l)) (KL l)) (pGrp tab encG enc) m') *
        Circ.listOp (Circ.hReg (pR Lx g k M q (bexp l) (gridExp l) (KL l) (hiA h j (bexp l))
          (loA h j (bexp l)) Rb (BatchW.ancN rt.k Rb)))) * E₀)
      (liftOp (pfC Lx g k M q (bexp l) (gridExp l) (KL l) h j Rb (BatchW.ancN rt.k Rb))
        (colT (bexp l) (gridExp l) (KL l) (Lx + g + k) h j (CcP Lx g k)
          (famU (bexp l) (gridExp l) (KL l) (Lx + g + k) h j tab fun x => decU (F := F) hl 0 x) t) *
        E₀)
      1 (teleWeights (Rb * LeafCall.wd (hiA h j (bexp l)) (loA h j (bexp l)) (KL l) +
        6 * LeafCall.wd (hiA h j (bexp l)) (loA h j (bexp l)) (KL l))) ∧
    (fedE tab encG enc m' rt t).Elem ∧
    (fedE tab encG enc m' rt t).tofCount ≤
      (2 * ((2 ^ Lx - 1) + ((2 ^ g - 1) + (2 ^ k - 1))) +
        (2 * (2 * (LeafCall.wd (hiA h j (bexp l)) (loA h j (bexp l)) (KL l) +
            LeafCall.wd (hiA h j (bexp l)) (loA h j (bexp l)) (KL l)) * (3 * (q * q) + 2 * q)) +
          2 * (2 * (LeafCall.wd (hiA h j (bexp l)) (loA h j (bexp l)) (KL l) *
            (2 * (rt.k * 2 ^ rt.k) + 3 * Rb))))) +
      2 * (2 ^ (Lx + g + k) - 1) +
      (3 * (12 * LeafCall.wd (hiA h j (bexp l)) (loA h j (bexp l)) (KL l) + leafT l) +
        gatesC h j (nW h j (gridExp l))) ∧
    (fedE tab encG enc m' rt t).opCount ≤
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
      (3 * (6 * (18 * LeafCall.wd (hiA h j (bexp l)) (loA h j (bexp l)) (KL l) +
          (LeafCall.wd (hiA h j (bexp l)) (loA h j (bexp l)) (KL l) +
            LeafCall.wd (hiA h j (bexp l)) (loA h j (bexp l)) (KL l) + 1) *
            (2 * 2 ^ (Lx + g + k) + 1)) + 3 * leafT l) + 3 * gatesC h j (nW h j (gridExp l))) ∧
    Fintype.card (PFW Lx g k M q (bexp l) (gridExp l) (KL l) h j Rb (BatchW.ancN rt.k Rb)) =
      Fintype.card (PCW Lx g k M q (bexp l) (gridExp l) (KL l) (hiA h j (bexp l)) (loA h j (bexp l))
        Rb (BatchW.ancN rt.k Rb)) + (41 + 3 * h + nW h j (gridExp l)) := by
  obtain ⟨se, st, so⟩ := counts_supE (bexp := bexp l) (m := gridExp l) tab encG enc m' rt
  obtain ⟨ce, ct, co, -⟩ := colourL_counts (l := l) (L := Lx + g + k) t tab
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
  · have hr := records_fed F hl tab encG enc m' hm rt hrt t hE
    unfold RecordsAre at hr ⊢
    rwa [recs_fedE]
  · unfold fedE
    exact (se.map Sum.inl_injective).seq ((Circ.elem_legal hN1).seq
      ((ce.map pfC_injective).seq (Circ.elem_legal hN2)))
  · unfold fedE
    simp only [Circ.tofCount_seq, Circ.tofCount_map]
    omega
  · unfold fedE
    simp only [Circ.opCount_seq, Circ.opCount_map]
    omega

end ElemL

end Colour

end Graded
