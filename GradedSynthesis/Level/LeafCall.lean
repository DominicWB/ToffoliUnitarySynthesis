import GradedSynthesis.Level.Call
import GradedSynthesis.Lookup.SelMap

/-!
# The selected leaf call as a call of the recursion

The selected leaf call of Section 7.1 (`SelLeaf.call`: the XOR lookup of the leaf string from a
phase state, the interpreter and the lookup again from a second phase state) is a call in the
sense of `Level.Call`, with `nb = 2` pending phase states of the lookup matrix `lkF f x` of the
outer label `x`. Its read-only region is the label and the correction workspace (`Good` asks for
valid corrections there), its inner label is the split leaf address, its persistent wires are the
leaf data.

* `leafW`: the placement of the call's wires on the canonical wires of a call;
* `leafCall`: the leaf call as a `Level.Call`.
-/

open Matrix

set_option linter.unusedSectionVars false
set_option synthInstance.maxSize 4096

namespace Graded

namespace Level

open SelLeaf LeafCall Colour

variable {bexp m K L ah al : ℕ} {C : Type} [Fintype C] [DecidableEq C]

/-- The scratch of the leaf call: program register, interpreter temporaries, the two ports and
the low indicators. -/
abbrev LScW (bexp m K ah al : ℕ) : Type :=
  (Fin K ⊕ Fin (Micro.tL bexp m K)) ⊕ (Fin (wd ah al K) ⊕ (Fin (wd ah al K) ⊕ Bits (Fin al)))

/-- The canonical wires of the leaf call. -/
abbrev LCW (bexp m K L ah al : ℕ) (C : Type) : Type :=
  CallW (Fin L ⊕ C) (ah + al) (Micro.QL bexp m) 2 (wd ah al K) (LScW bexp m K ah al)

/-- **The placement of the leaf call's wires** on the canonical wires of a call. -/
def leafW : SW bexp m K L ah al C → LCW bexp m K L ah al C
  | .inl (.inl (.inl (.inl μ))) => CallW.md μ
  | .inl (.inl (.inl (.inr (.inl p)))) => CallW.sc (.inl (.inl p))
  | .inl (.inl (.inl (.inr (.inr q)))) => CallW.per q
  | .inl (.inl (.inr τ)) => CallW.sc (.inl (.inr τ))
  | .inl (.inr c) => CallW.ro (.inr c)
  | .inr (.inl i) => CallW.ro (.inl i)
  | .inr (.inr (.inl a)) => CallW.li (Fin.castAdd al a)
  | .inr (.inr (.inr (.inl b))) => CallW.li (Fin.natAdd ah b)
  | .inr (.inr (.inr (.inr (.inl t)))) => CallW.sc (.inr (.inl t))
  | .inr (.inr (.inr (.inr (.inr (.inl t))))) => CallW.sc (.inr (.inr (.inl t)))
  | .inr (.inr (.inr (.inr (.inr (.inr (.inl β)))))) => CallW.sc (.inr (.inr (.inr β)))
  | .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl k))))))) => CallW.res 0 k
  | .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr k))))))) => CallW.res 1 k

lemma leafW_injective :
    Function.Injective (leafW : SW bexp m K L ah al C → LCW bexp m K L ah al C) := by
  intro x y h
  rcases x with (((μ | p | q) | τ) | c) | i | a | b | t | t | β | k | k <;>
  rcases y with (((μ' | p' | q') | τ') | c') | i' | a' | b' | t' | t' | β' | k' | k' <;>
  simp_all [leafW, CallW.md, CallW.sc, CallW.per, CallW.ro, CallW.li, CallW.res, Fin.ext_iff] <;>
  omega

/-- The leaf operator of the call on the canonical label: the string `f x a b` of the outer label
`x` and the split address `(a, b)`. -/
noncomputable def leafU (f : Bits (Fin L) → Bits (Fin ah) → Bits (Fin al) → Bits (Fin K))
    (V : Bits (Fin K) → Op (Micro.QL bexp m)) (y : Bits ((Fin L ⊕ C) ⊕ Fin (ah + al))) :
    Op (Micro.QL bexp m) :=
  V (f (fun i => y (.inl (.inl i))) (fun a => y (.inr (Fin.castAdd al a)))
    (fun b => y (.inr (Fin.natAdd ah b))))

/-- A state of the call's wires with given label and correction workspace, all else clean. -/
noncomputable def zOf (r : Bits (Fin L ⊕ C)) : Bits (SW bexp m K L ah al C) :=
  (Function.extend (CallW.ro : (Fin L ⊕ C) → LCW bexp m K L ah al C) r fun _ => false) ∘ leafW

lemma leafW_lab (b : Bool) :
    (leafW : SW bexp m K L ah al C → LCW bexp m K L ah al C) ∘ (W b).lab = CallW.ro ∘ Sum.inl := by
  funext i; cases b <;> rfl

lemma leafW_res_false :
    (leafW : SW bexp m K L ah al C → LCW bexp m K L ah al C) ∘ (W false).res = CallW.res 0 := by
  funext k; rfl

lemma leafW_res_true :
    (leafW : SW bexp m K L ah al C → LCW bexp m K L ah al C) ∘ (W true).res = CallW.res 1 := by
  funext k; rfl

/-- **The two placed pending states are the pending input of the canonical call.** -/
lemma liftOp_pend_pend (f : Bits (Fin L) → Bits (Fin ah) → Bits (Fin al) → Bits (Fin K)) :
    liftOp leafW (pend f false : Op (SW bexp m K L ah al C)) *
        liftOp leafW (pend f true : Op (SW bexp m K L ah al C)) =
      pendAll (CallW.ro ∘ (Sum.inl : Fin L → Fin L ⊕ C)) CallW.res
        (fun _ => XorLk.Wires.lkF f) := by
  rw [liftOp_pend leafW_injective, liftOp_pend leafW_injective, leafW_lab, leafW_lab,
    leafW_res_false, leafW_res_true]
  simp only [pendAll, List.finRange_succ, List.finRange_zero, List.map_cons, List.map_nil,
    List.prod_cons, List.prod_nil, Matrix.mul_one]
  rfl

/-- **The placed selected leaf operator is the selected operator of the canonical call.** -/
lemma liftOp_selOp_leaf (f : Bits (Fin L) → Bits (Fin ah) → Bits (Fin al) → Bits (Fin K))
    (V : Bits (Fin K) → Op (Micro.QL bexp m)) :
    liftOp leafW (selOp L ah al C f V : Op (SW bexp m K L ah al C)) =
      callOp (leafU (C := C) f V) := by
  have e : (selOp L ah al C f V : Op (SW bexp m K L ah al C)) =
      blk qW (fun z => modeOp (V (f (z ∘ (W false).lab) (z ∘ (W false).hi) (z ∘ (W false).lo)))
        (z ∘ modeW)) := rfl
  rw [e, liftOp_blk leafW_injective]
  rfl

section Inst

variable {P : BProg (Fin (K + m)) (Micro.nD bexp m K) (Micro.DecO bexp)}
  {Lk : Bits (Fin K) → Bits (Fin m) → Micro.LSt}

lemma ro_injective {Ro : Type} {Li : ℕ} {CX : Type} {nb w : ℕ} {Sc : Type} :
    Function.Injective (CallW.ro : Ro → CallW Ro Li CX nb w Sc) := by
  intro a b h; simpa [CallW.ro] using h

/-- **The selected leaf call as a call of the recursion**, with `nb = 2` pending phase states of
the lookup matrix of the outer label. -/
noncomputable def leafCall (hP : ∀ p a, P.eval (Micro.decIn m K p a) = Micro.decOut bexp (Lk p a))
    (f : Bits (Fin L) → Bits (Fin ah) → Bits (Fin al) → Bits (Fin K))
    {corr₁ corr₂ : Bits (Fin (wd ah al K + wd ah al K)) → List (Gate (SW bexp m K L ah al C))}
    {G : Bits (SW bexp m K L ah al C) → Prop}
    (hc₁ : CorrValid corr₁ (W false).lab (W false).port (XorLk.Wires.lkQ f) G)
    (hc₂ : CorrValid corr₂ (W true).lab (W true).port (XorLk.Wires.lkQ f) G)
    (hG : ReadsLC G) :
    Call (Fin L ⊕ C) (ah + al) (Micro.QL bexp m) (leafU (C := C) f fun p => Micro.csemG Lk p) where
  nb := 2
  w := wd ah al K
  Sc := LScW bexp m K ah al
  circ := (call P corr₁ corr₂).map leafW
  Lo := L
  labO := Sum.inl
  F := fun _ => XorLk.Wires.lkF f
  Good := fun r => G (zOf r)
  γ := teleWeights (wd ah al K + wd ah al K)
  weights := teleWeights_weights _
  records := by
    intro Kc _ _ E hE
    have hgood : ∀ z k, E z k ≠ 0 → Good (z ∘ leafW) ∧ G (z ∘ leafW) := by
      intro z k hz
      obtain ⟨hg, hres, hsc⟩ := hE z k hz
      refine ⟨⟨fun k' => hsc _, fun τ => hsc _, ⟨fun t => hsc _, fun t => hsc _, fun β => hsc _⟩,
        funext fun k' => hres 0 k', funext fun k' => hres 1 k'⟩, ?_⟩
      have := hG (z ∘ leafW) (zOf (z ∘ CallW.ro)) (fun i => ?_) (fun c => ?_)
      · rw [this]; exact hg
      · unfold zOf
        simp only [Function.comp_apply]
        exact (ro_injective.extend_apply (z ∘ CallW.ro) _ (Sum.inl i)).symm
      · unfold zOf
        simp only [Function.comp_apply]
        exact (ro_injective.extend_apply (z ∘ CallW.ro) _ (Sum.inr c)).symm
    have h := records_sel_map hP f hc₁ hc₂ hG leafW_injective hgood
    rw [← Matrix.mul_assoc, liftOp_pend_pend, liftOp_selOp_leaf] at h
    exact h

end Inst

end Level

end Graded
