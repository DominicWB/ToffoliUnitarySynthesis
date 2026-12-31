import GradedSynthesis.GNode.Node4
import GradedSynthesis.Precision.Coins

/-!
# The signs and the flag of the selector branches

The four-scale node selects, on the selector value `b`, the sign `(-1)^{negB b}` and the flip of
the separate flag on `flagB b` (`Node.selBr_eq`), both only when the node is enabled
(`Node.execOp_selBr`). `sfG` computes `b₀ b₁`, `b₂ b₃` and `flagB b` into clean ancillas, flips the
flag when the enable wire is set, computes `e ∧ negB b`, applies `Z` to it and uncomputes. On
every input with clean ancillas it acts as the sign and the flag flip (`sfG_mul_clean`); it has six
Toffoli gates on each side of the phase and one in the middle.
-/

open Matrix

set_option linter.unusedSectionVars false

namespace Graded

namespace Colour

open Node

section SF

variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-- The computation of `b₀ b₁`, `b₂ b₃` and `flagB b` into the ancillas `0, 1, 2`. -/
def sfPre (sel : Fin 4 → ι) (an : Fin 5 → ι) : List (Gate ι) :=
  [Gate.toffoli (sel 0) (sel 1) (an 0), Gate.toffoli (sel 2) (sel 3) (an 1),
    Gate.toffoli (an 0) (an 1) (an 2)]

/-- The computation of `¬(b₂ b₃)`, `negB b` and `e ∧ negB b` into the ancillas `1, 3, 4`. -/
def sfMid (_sel : Fin 4 → ι) (we : ι) (an : Fin 5 → ι) : List (Gate ι) :=
  [Gate.x (an 1), Gate.toffoli (an 0) (an 1) (an 3), Gate.toffoli we (an 3) (an 4)]

/-- **The signs and the flag of the selector branches.** -/
def sfG (sel : Fin 4 → ι) (we fl : ι) (an : Fin 5 → ι) : List (Gate ι) :=
  sfPre sel an ++ [Gate.toffoli we (an 2) fl] ++ sfMid sel we an ++ [Gate.z (an 4)] ++
    (sfMid sel we an).reverse ++ (sfPre sel an).reverse

/-- The basis map: the flag flipped on enabled flagged branches. -/
def sfFn (sel : Fin 4 → ι) (we fl : ι) (z : Bits ι) : Bits ι :=
  if z we && flagB (z ∘ sel) then Function.update z fl (!z fl) else z

/-- The phase: `-1` on enabled branches with a negative sign. -/
noncomputable def sfPh (sel : Fin 4 → ι) (we : ι) (z : Bits ι) : ℂ :=
  if z we && negB (z ∘ sel) then -1 else 1

/-- The wires are distinct: four selector wires, the enable wire, the flag and five ancillas. -/
structure SFWires (sel : Fin 4 → ι) (we fl : ι) (an : Fin 5 → ι) : Prop where
  sel_inj : Function.Injective sel
  an_inj : Function.Injective an
  sel_an : ∀ i k, sel i ≠ an k
  sel_we : ∀ i, sel i ≠ we
  sel_fl : ∀ i, sel i ≠ fl
  an_we : ∀ k, an k ≠ we
  an_fl : ∀ k, an k ≠ fl
  we_fl : we ≠ fl

variable {sel : Fin 4 → ι} {we fl : ι} {an : Fin 5 → ι}

lemma tof_apply' (c₁ c₂ t : ι) (h1 : c₁ ≠ t) (h2 : c₂ ≠ t) (z : Bits ι) :
    tofFun c₁ c₂ t z = Function.update z t (xor (z t) (z c₁ && z c₂)) := by
  unfold tofFun
  rw [if_neg (by rintro (h | h) <;> contradiction)]

lemma listFn_sfPre (hw : SFWires sel we fl an) (z : Bits ι) (hz : ∀ k, z (an k) = false) :
    Circ.listFn (sfPre sel an) z =
      Function.update (Function.update (Function.update z (an 0) (z (sel 0) && z (sel 1)))
        (an 1) (z (sel 2) && z (sel 3))) (an 2) (flagB (z ∘ sel)) := by
  have h01 : an 0 ≠ an 1 := fun e => by simpa using hw.an_inj e
  have h02 : an 0 ≠ an 2 := fun e => by simpa using hw.an_inj e
  have h12 : an 1 ≠ an 2 := fun e => by simpa using hw.an_inj e
  simp only [sfPre, Circ.listFn_cons, Circ.listFn_nil, Function.comp_apply, id, Gate.fn]
  rw [tof_apply' _ _ _ (hw.sel_an 0 0) (hw.sel_an 1 0)]
  rw [tof_apply' _ _ _ (hw.sel_an 2 1) (hw.sel_an 3 1)]
  rw [tof_apply' _ _ _ h02 h12]
  simp only [Function.update_self, Function.update_of_ne (hw.sel_an _ _),
    Function.update_of_ne h01.symm, Function.update_of_ne h01, hz, Bool.false_xor]
  congr 1
  simp [flagB, Function.update_of_ne h02.symm, Function.update_of_ne h12.symm, hz, Bool.and_assoc]

lemma classical_sfPre (sel : Fin 4 → ι) (an : Fin 5 → ι) :
    ∀ g ∈ sfPre sel an, Circ.Classical g := by
  intro g hg; simp only [sfPre, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl <;> trivial

lemma classical_sfMid (sel : Fin 4 → ι) (we : ι) (an : Fin 5 → ι) :
    ∀ g ∈ sfMid sel we an, Circ.Classical g := by
  intro g hg; simp only [sfMid, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl <;> trivial

lemma frame_sfPre_rev (hw : SFWires sel we fl an) :
    Circ.Frame (sfPre sel an).reverse (fun v => v ≠ fl) := by
  intro g hg w hw'
  simp only [sfPre, List.reverse_cons, List.reverse_nil, List.nil_append, List.cons_append,
    List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl <;>
    simp only [Gate.wires, List.mem_cons, List.not_mem_nil, or_false] at hw' <;>
    rcases hw' with rfl | rfl | rfl <;> first | exact hw.an_fl _ | exact hw.sel_fl _

/-- **The basis map of the template** on clean ancillas. -/
lemma listFn_sfG (hw : SFWires sel we fl an) (z : Bits ι) (hz : ∀ k, z (an k) = false) :
    Circ.listFn (sfG sel we fl an) z = sfFn sel we fl z := by
  have hZ : Circ.listFn [Gate.z (an 4)] = id := rfl
  have hM : Circ.listFn (sfMid sel we an).reverse ∘ Circ.listFn (sfMid sel we an) = id :=
    Circ.listFn_reverse_comp _
  unfold sfG
  simp only [Circ.listFn_append, hZ, Function.id_comp, Function.comp_apply,
    Circ.listFn_reverse_apply]
  have hF : Circ.listFn [Gate.toffoli we (an 2) fl] (Circ.listFn (sfPre sel an) z) =
      Function.update (Circ.listFn (sfPre sel an) z) fl
        (xor (z fl) (z we && flagB (z ∘ sel))) := by
    show tofFun we (an 2) fl _ = _
    rw [tof_apply' _ _ _ hw.we_fl (hw.an_fl 2), listFn_sfPre hw z hz]
    have h2 : an 2 ≠ fl := hw.an_fl 2
    simp only [Function.update_self, Function.update_of_ne (hw.an_fl _).symm,
      Function.update_of_ne (hw.an_we _).symm]
  rw [hF, Coins.listFn_update_of_frame (frame_sfPre_rev hw) (by simp), Circ.listFn_reverse_apply]
  unfold sfFn
  split_ifs with hc
  · rw [hc, Bool.xor_true]
  · simp only [Bool.not_eq_true] at hc
    rw [hc, Bool.xor_false, Function.update_eq_self]

/-- **The phase of the template** on clean ancillas. -/
lemma listPh_sfG (hw : SFWires sel we fl an) (z : Bits ι) (hz : ∀ k, z (an k) = false) :
    Circ.listPh (sfG sel we fl an) z = sfPh sel we z := by
  have hP := Circ.listPh_classical _ (classical_sfPre sel an)
  have hPr := Circ.listPh_classical _ (Circ.classical_reverse (classical_sfPre sel an))
  have hMi := Circ.listPh_classical _ (classical_sfMid sel we an)
  have hMr := Circ.listPh_classical _ (Circ.classical_reverse (classical_sfMid sel we an))
  have hFt : ∀ y, Circ.listPh [Gate.toffoli we (an 2) fl] y = 1 := fun y =>
    Circ.listPh_classical _ (by intro g hg; simp at hg; subst hg; trivial) y
  unfold sfG
  simp only [Circ.listPh_append, hP, hPr, hMi, hMr, hFt, mul_one, one_mul]
  -- the phase of the `Z` gate at the state before it
  simp only [Circ.listPh, one_mul, Gate.ph, phaseOn, Circ.listFn_append, Function.comp_apply]
  have h01 : an 0 ≠ an 1 := fun e => by simpa using hw.an_inj e
  have h03 : an 0 ≠ an 3 := fun e => by simpa using hw.an_inj e
  have h13 : an 1 ≠ an 3 := fun e => by simpa using hw.an_inj e
  have h14 : an 1 ≠ an 4 := fun e => by simpa using hw.an_inj e
  have h34 : an 3 ≠ an 4 := fun e => by simpa using hw.an_inj e
  have h24 : an 2 ≠ an 4 := fun e => by simpa using hw.an_inj e
  have h04 : an 0 ≠ an 4 := fun e => by simpa using hw.an_inj e
  have h12 : an 1 ≠ an 2 := fun e => by simpa using hw.an_inj e
  have h02 : an 0 ≠ an 2 := fun e => by simpa using hw.an_inj e
  have h23 : an 2 ≠ an 3 := fun e => by simpa using hw.an_inj e
  set y0 := Circ.listFn (sfPre sel an) z with hy0
  have e0 : ∀ k, k ≠ 0 → k ≠ 1 → k ≠ 2 → y0 (an k) = false := by
    intro k k0 k1 k2
    rw [hy0, listFn_sfPre hw z hz, Function.update_of_ne (fun e => k2 (hw.an_inj e)),
      Function.update_of_ne (fun e => k1 (hw.an_inj e)),
      Function.update_of_ne (fun e => k0 (hw.an_inj e)), hz]
  have ew : y0 we = z we := by
    rw [hy0, listFn_sfPre hw z hz, Function.update_of_ne (hw.an_we _).symm,
      Function.update_of_ne (hw.an_we _).symm, Function.update_of_ne (hw.an_we _).symm]
  have ea0 : y0 (an 0) = (z (sel 0) && z (sel 1)) := by
    rw [hy0, listFn_sfPre hw z hz, Function.update_of_ne h02, Function.update_of_ne h01,
      Function.update_self]
  have ea1 : y0 (an 1) = (z (sel 2) && z (sel 3)) := by
    rw [hy0, listFn_sfPre hw z hz, Function.update_of_ne h12, Function.update_self]
  have hs : Circ.listFn (sfMid sel we an) (Circ.listFn [Gate.toffoli we (an 2) fl] y0) (an 4) =
      (z we && negB (z ∘ sel)) := by
    simp only [sfMid, Circ.listFn_cons, Circ.listFn_nil, Function.comp_apply, id, Gate.fn]
    rw [tof_apply' _ _ _ (hw.an_we 4).symm h34, tof_apply' _ _ _ h03 h13, xFun,
      tof_apply' _ _ _ hw.we_fl (hw.an_fl 2)]
    simp only [Function.update_self, Function.update_of_ne h34.symm,
      Function.update_of_ne (hw.an_we 3).symm, Function.update_of_ne h14.symm,
      Function.update_of_ne (hw.an_we 1).symm, Function.update_of_ne h13.symm,
      Function.update_of_ne h01, Function.update_of_ne (hw.an_fl _), Function.update_of_ne hw.we_fl]
    rw [e0 4 (by decide) (by decide) (by decide), e0 3 (by decide) (by decide) (by decide), ew,
      ea0, ea1]
    simp only [negB, Function.comp_apply, Bool.false_xor]
  rw [hs]
  rfl

lemma mono_mul_congr_rows {Φ Φ' : Bits ι → Bits ι} {Θ Θ' : Bits ι → ℂ} {Kc : Type*}
    {E : Matrix (Bits ι) Kc ℂ} (h : ∀ z k, E z k ≠ 0 → Φ z = Φ' z ∧ Θ z = Θ' z) :
    mono Φ Θ * E = mono Φ' Θ' * E := by
  ext z' k
  rw [mono_mul_apply, mono_mul_apply]
  refine Finset.sum_congr rfl fun z _ => ?_
  by_cases hz : E z k = 0
  · simp [hz]
  · rw [(h z k hz).1, (h z k hz).2]

lemma noH_sfG (sel : Fin 4 → ι) (we fl : ι) (an : Fin 5 → ι) : Circ.NoH (sfG sel we fl an) := by
  intro g hg
  simp only [sfG, sfPre, sfMid, List.mem_append, List.mem_cons, List.mem_reverse,
    List.not_mem_nil, or_false] at hg
  rcases hg with ((((((rfl | rfl | rfl) | rfl) | (rfl | rfl | rfl)) | rfl) | (rfl | rfl | rfl)) |
    (rfl | rfl | rfl)) <;> rfl

/-- **The template acts as the signs and the flag flips** on every input with clean ancillas. -/
theorem sfG_mul_clean (hw : SFWires sel we fl an) {Kc : Type*} (E : Matrix (Bits ι) Kc ℂ)
    (hE : ∀ z k, E z k ≠ 0 → ∀ i, z (an i) = false) :
    Circ.listOp (sfG sel we fl an) * E = mono (sfFn sel we fl) (sfPh sel we) * E := by
  rw [Circ.listOp_eq_mono _ (noH_sfG sel we fl an)]
  exact mono_mul_congr_rows fun z k hz =>
    ⟨listFn_sfG hw z (hE z k hz), listPh_sfG hw z (hE z k hz)⟩

/-- The template's Toffoli count. -/
lemma tof_sfG (sel : Fin 4 → ι) (we fl : ι) (an : Fin 5 → ι) :
    ((sfG sel we fl an).map Gate.tof).sum = 11 := rfl

lemma length_sfG (sel : Fin 4 → ι) (we fl : ι) (an : Fin 5 → ι) :
    (sfG sel we fl an).length = 14 := rfl

lemma elem_sfG (hw : SFWires sel we fl an) : (Circ.ofList (sfG sel we fl an)).Elem := by
  have h01 : an 0 ≠ an 1 := fun e => by simpa using hw.an_inj e
  have h02 : an 0 ≠ an 2 := fun e => by simpa using hw.an_inj e
  have h12 : an 1 ≠ an 2 := fun e => by simpa using hw.an_inj e
  have h03 : an 0 ≠ an 3 := fun e => by simpa using hw.an_inj e
  have h13 : an 1 ≠ an 3 := fun e => by simpa using hw.an_inj e
  have h34 : an 3 ≠ an 4 := fun e => by simpa using hw.an_inj e
  have s01 : sel 0 ≠ sel 1 := fun e => by simpa using hw.sel_inj e
  have s23 : sel 2 ≠ sel 3 := fun e => by simpa using hw.sel_inj e
  apply Circ.elem_ofList
  intro g hg
  simp only [sfG, sfPre, sfMid, List.mem_append, List.mem_cons, List.mem_reverse,
    List.not_mem_nil, or_false] at hg
  rcases hg with ((((((rfl | rfl | rfl) | rfl) | (rfl | rfl | rfl)) | rfl) | (rfl | rfl | rfl)) |
    (rfl | rfl | rfl)) <;>
    simp only [Gate.Elem] <;>
    first
    | trivial
    | (refine ⟨?_, ?_, ?_⟩ <;>
        first
        | assumption
        | exact hw.sel_an _ _
        | exact (hw.an_we _).symm
        | exact hw.we_fl
        | exact hw.an_fl _)

end SF

end Colour

end Graded
