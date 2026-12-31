import GradedSynthesis.Colour.SelSign

/-!
# The grade flip and the grade-zero phases of a node, coherent in the modes

In mode `(a, e)` (adjoint, enable) the node applies, around its basis words, the grade flip and
the phase `∓i` on grade zero (`Node.preW`, `Node.postW`): before the timestamped product the flip
forward and the phase `+i` in the adjoint; after it the phase `-i` forward and the flip in the
adjoint; nothing when disabled. `grPre` and `grPost` implement these steps for the direction wire
`wa` and the enable wire `we` themselves, with two clean ancillas, four Toffoli gates for each
phase and one Toffoli gate for each flip (`grPre_mul_clean`, `grPost_mul_clean`).
-/

open Matrix

set_option linter.unusedSectionVars false

namespace Graded

namespace Colour

section Grade

variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-- The phase gate `g` on `an 1` with `e ∧ a ∧ ¬grade` computed around it. -/
def grPh (wa we gw : ι) (an : Fin 2 → ι) (g : Gate ι) : List (Gate ι) :=
  [Gate.x gw, Gate.toffoli we wa (an 0), Gate.toffoli (an 0) gw (an 1), g,
    Gate.toffoli (an 0) gw (an 1), Gate.toffoli we wa (an 0), Gate.x gw]

/-- **Before the product**: the grade flip forward, the phase `+i` on grade zero in the adjoint. -/
def grPre (wa we gw : ι) (an : Fin 2 → ι) : List (Gate ι) :=
  [Gate.x wa, Gate.toffoli we wa gw, Gate.x wa] ++ grPh wa we gw an (Gate.s (an 1))

/-- **After the product**: the phase `-i` on grade zero forward, the grade flip in the adjoint. -/
def grPost (wa we gw : ι) (an : Fin 2 → ι) : List (Gate ι) :=
  [Gate.x wa] ++ grPh wa we gw an (Gate.sdg (an 1)) ++ [Gate.x wa, Gate.toffoli we wa gw]

/-- The wires are distinct: direction, enable, grade and two ancillas. -/
structure GrWires (wa we gw : ι) (an : Fin 2 → ι) : Prop where
  an01 : an 0 ≠ an 1
  wa_we : wa ≠ we
  wa_gw : wa ≠ gw
  we_gw : we ≠ gw
  an_wa : ∀ k, an k ≠ wa
  an_we : ∀ k, an k ≠ we
  an_gw : ∀ k, an k ≠ gw

variable {wa we gw : ι} {an : Fin 2 → ι}

/-- The phase step on clean ancillas: no change of the basis state. -/
lemma listFn_grPh (g : Gate ι) (hg : g.fn = id) (z : Bits ι) :
    Circ.listFn (grPh wa we gw an g) z = z := by
  have e1 : Circ.listFn (grPh wa we gw an g) =
      Circ.listFn [Gate.x gw, Gate.toffoli we wa (an 0), Gate.toffoli (an 0) gw (an 1)].reverse ∘
        (g.fn ∘ Circ.listFn [Gate.x gw, Gate.toffoli we wa (an 0),
          Gate.toffoli (an 0) gw (an 1)]) := by
    rfl
  rw [e1, hg, Function.id_comp, Circ.listFn_reverse_comp]
  rfl

/-- The phase of the phase step on clean ancillas. -/
lemma listPh_grPh (hw : GrWires wa we gw an) (ω : ℂ) (g : Gate ι)
    (hg : Circ.listPh [g] = fun y => phaseOn (an 1) ω y) (z : Bits ι)
    (hz : ∀ k, z (an k) = false) :
    Circ.listPh (grPh wa we gw an g) z = if z we && z wa && !z gw then ω else 1 := by
  have hcl : ∀ g' ∈ [Gate.x gw, Gate.toffoli we wa (an 0), Gate.toffoli (an 0) gw (an 1)],
      Circ.Classical g' := by
    intro g' hg'; simp only [List.mem_cons, List.not_mem_nil, or_false] at hg'
    rcases hg' with rfl | rfl | rfl <;> trivial
  have e1 : grPh wa we gw an g =
      [Gate.x gw, Gate.toffoli we wa (an 0), Gate.toffoli (an 0) gw (an 1)] ++ [g] ++
        [Gate.x gw, Gate.toffoli we wa (an 0), Gate.toffoli (an 0) gw (an 1)].reverse := rfl
  rw [e1, Circ.listPh_append, Circ.listPh_append, Circ.listPh_classical _ hcl,
    Circ.listPh_classical _ (Circ.classical_reverse hcl), hg, one_mul, mul_one]
  have hs : Circ.listFn [Gate.x gw, Gate.toffoli we wa (an 0), Gate.toffoli (an 0) gw (an 1)] z
      (an 1) = (z we && z wa && !z gw) := by
    simp only [Circ.listFn_cons, Circ.listFn_nil, Function.comp_apply, id, Gate.fn, xFun]
    rw [Colour.tof_apply' _ _ _ (hw.an_we 0).symm (hw.an_wa 0).symm,
      Colour.tof_apply' _ _ _ hw.an01 (hw.an_gw 1).symm]
    simp only [Function.update_self, Function.update_of_ne hw.an01.symm,
      Function.update_of_ne (hw.an_gw 0).symm, Function.update_of_ne hw.we_gw,
      Function.update_of_ne hw.wa_gw, Function.update_of_ne (hw.an_gw 0),
      Function.update_of_ne (hw.an_gw 1), hz, Bool.false_xor]
  simp only [phaseOn, hs]

/-- The basis map before the product: the grade flipped forward. -/
def grPreFn (wa we gw : ι) (z : Bits ι) : Bits ι :=
  if z we && !z wa then Function.update z gw (!z gw) else z

/-- The phase before the product: `+i` on grade zero in the adjoint. -/
noncomputable def grPrePh (wa we gw : ι) (z : Bits ι) : ℂ :=
  if z we && z wa && !z gw then Complex.I else 1

/-- The basis map after the product: the grade flipped in the adjoint. -/
def grPostFn (wa we gw : ι) (z : Bits ι) : Bits ι :=
  if z we && z wa then Function.update z gw (!z gw) else z

/-- The phase after the product: `-i` on grade zero forward. -/
noncomputable def grPostPh (wa we gw : ι) (z : Bits ι) : ℂ :=
  if z we && !z wa && !z gw then -Complex.I else 1

lemma noH_grPre (wa we gw : ι) (an : Fin 2 → ι) : Circ.NoH (grPre wa we gw an) := by
  intro g hg
  simp only [grPre, grPh, List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil,
    or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl

lemma noH_grPost (wa we gw : ι) (an : Fin 2 → ι) : Circ.NoH (grPost wa we gw an) := by
  intro g hg
  simp only [grPost, grPh, List.cons_append, List.nil_append, List.mem_cons,
    List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl

lemma listFn_flipPart (hw : GrWires wa we gw an) (z : Bits ι) :
    Circ.listFn [Gate.x wa, Gate.toffoli we wa gw, Gate.x wa] z = grPreFn wa we gw z := by
  simp only [Circ.listFn_cons, Circ.listFn_nil, Function.comp_apply, id, Gate.fn, xFun]
  rw [Colour.tof_apply' _ _ _ hw.we_gw hw.wa_gw]
  funext v
  unfold grPreFn
  simp only [Function.update_apply]
  by_cases hv : v = gw
  · subst hv
    simp only [if_true, if_neg hw.wa_gw.symm, if_neg hw.wa_gw, hw.wa_we.symm, if_false]
    cases z we <;> cases z wa <;> simp
  · by_cases hva : v = wa
    · subst hva
      simp only [if_true, hv, if_false]
      split_ifs <;> simp [Function.update_of_ne hv]
    · simp only [hv, hva, if_false]
      split_ifs <;> simp [hv]

/-- **Before the product**, on clean ancillas: the grade flip forward and the phase `+i` on grade
zero in the adjoint. -/
theorem grPre_mul_clean (hw : GrWires wa we gw an) {Kc : Type*} (E : Matrix (Bits ι) Kc ℂ)
    (hE : ∀ z k, E z k ≠ 0 → ∀ i, z (an i) = false) :
    Circ.listOp (grPre wa we gw an) * E = mono (grPreFn wa we gw) (grPrePh wa we gw) * E := by
  rw [Circ.listOp_eq_mono _ (noH_grPre wa we gw an)]
  refine mono_mul_congr_rows fun z k hz => ?_
  have hz' := hE z k hz
  have hcl : ∀ g ∈ [Gate.x wa, Gate.toffoli we wa gw, Gate.x wa], Circ.Classical g := by
    intro g hg; simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl <;> trivial
  have hy : ∀ k, grPreFn wa we gw z (an k) = false := by
    intro k; unfold grPreFn; split_ifs
    · rw [Function.update_of_ne (hw.an_gw k)]; exact hz' k
    · exact hz' k
  refine ⟨?_, ?_⟩
  · unfold grPre
    rw [Circ.listFn_append, Function.comp_apply, listFn_flipPart hw, listFn_grPh _ rfl]
  · unfold grPre
    rw [Circ.listPh_append, Circ.listPh_classical _ hcl, mul_one, listFn_flipPart hw,
      listPh_grPh hw Complex.I _ (by funext y; simp [Circ.listPh, Gate.ph]) _ hy]
    unfold grPreFn grPrePh
    cases h1 : z we <;> cases h2 : z wa <;> simp [h1, h2, Function.update_of_ne hw.we_gw,
      Function.update_of_ne hw.wa_gw]

/-- **After the product**, on clean ancillas: the phase `-i` on grade zero forward and the grade
flip in the adjoint. -/
theorem grPost_mul_clean (hw : GrWires wa we gw an) {Kc : Type*} (E : Matrix (Bits ι) Kc ℂ)
    (hE : ∀ z k, E z k ≠ 0 → ∀ i, z (an i) = false) :
    Circ.listOp (grPost wa we gw an) * E = mono (grPostFn wa we gw) (grPostPh wa we gw) * E := by
  rw [Circ.listOp_eq_mono _ (noH_grPost wa we gw an)]
  refine mono_mul_congr_rows fun z k hz => ?_
  have hz' := hE z k hz
  have hx : Circ.listFn [Gate.x wa] z = Function.update z wa (!z wa) := rfl
  have hy : ∀ k, Circ.listFn [Gate.x wa] z (an k) = false := by
    intro k; rw [hx, Function.update_of_ne (hw.an_wa k)]; exact hz' k
  refine ⟨?_, ?_⟩
  · unfold grPost
    simp only [Circ.listFn_append, Function.comp_apply]
    rw [listFn_grPh _ rfl, hx]
    simp only [Circ.listFn_cons, Circ.listFn_nil, Function.comp_apply, id, Gate.fn, xFun]
    rw [Colour.tof_apply' _ _ _ hw.we_gw hw.wa_gw]
    simp only [Function.update_self, Function.update_idem, Bool.not_not,
      Function.update_of_ne hw.wa_we.symm, Function.update_of_ne hw.wa_gw.symm]
    rw [Function.update_eq_self]
    unfold grPostFn
    cases z we <;> cases z wa <;> simp
  · unfold grPost
    have hcl : ∀ g ∈ [Gate.x wa, Gate.toffoli we wa gw], Circ.Classical g := by
      intro g hg; simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
      rcases hg with rfl | rfl <;> trivial
    have hcl1 : ∀ g ∈ [Gate.x wa], Circ.Classical g := by
      intro g hg; simp only [List.mem_cons, List.not_mem_nil, or_false] at hg; subst hg; trivial
    rw [Circ.listPh_append, Circ.listPh_classical _ hcl, one_mul, Circ.listPh_append,
      Circ.listPh_classical _ hcl1, mul_one,
      listPh_grPh hw (-Complex.I) _ (by funext y; simp [Circ.listPh, Gate.ph]) _ hy, hx]
    unfold grPostPh
    simp only [Function.update_self, Function.update_of_ne hw.wa_we.symm,
      Function.update_of_ne hw.wa_gw.symm]

lemma tof_grPre (wa we gw : ι) (an : Fin 2 → ι) : ((grPre wa we gw an).map Gate.tof).sum = 5 := rfl
lemma tof_grPost (wa we gw : ι) (an : Fin 2 → ι) :
    ((grPost wa we gw an).map Gate.tof).sum = 5 := rfl
lemma length_grPre (wa we gw : ι) (an : Fin 2 → ι) : (grPre wa we gw an).length = 10 := rfl
lemma length_grPost (wa we gw : ι) (an : Fin 2 → ι) : (grPost wa we gw an).length = 10 := rfl

lemma elem_grPre (hw : GrWires wa we gw an) : (Circ.ofList (grPre wa we gw an)).Elem := by
  apply Circ.elem_ofList
  intro g hg
  simp only [grPre, grPh, List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil,
    or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp only [Gate.Elem] <;>
    first
    | trivial
    | exact ⟨hw.wa_we.symm, hw.we_gw, hw.wa_gw⟩
    | exact ⟨hw.wa_we.symm, (hw.an_we 0).symm, (hw.an_wa 0).symm⟩
    | exact ⟨(hw.an_gw 0), hw.an01, (hw.an_gw 1).symm⟩

lemma elem_grPost (hw : GrWires wa we gw an) : (Circ.ofList (grPost wa we gw an)).Elem := by
  apply Circ.elem_ofList
  intro g hg
  simp only [grPost, grPh, List.cons_append, List.nil_append, List.mem_cons,
    List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp only [Gate.Elem] <;>
    first
    | trivial
    | exact ⟨hw.wa_we.symm, hw.we_gw, hw.wa_gw⟩
    | exact ⟨hw.wa_we.symm, (hw.an_we 0).symm, (hw.an_wa 0).symm⟩
    | exact ⟨(hw.an_gw 0), hw.an01, (hw.an_gw 1).symm⟩

end Grade

end Colour

end Graded
