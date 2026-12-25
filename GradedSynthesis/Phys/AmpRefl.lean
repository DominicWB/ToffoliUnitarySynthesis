import GradedSynthesis.Phys.LabelFn
import GradedSynthesis.Sec11.Uni.ReflGadget
import GradedSynthesis.Analysis.Amplifier
import GradedSynthesis.Prog.Timestamp

/-!
# The signal reflection of the cubic amplifier, as a resource-free step

`AmpRefl.gates ts` reflects about the clean subspace of the list `ts` of persistent wires
(`ReflGadget.reflOp ts`). The gadget of `Sec11/Uni/ReflGadget.lean` needs at least two tested
wires; we test two extra clean ancillas in addition to `ts`, so `ts` may be empty. Cost
`≤ 4|ts| + 7` Toffolis, `|ts| + 3` ancillas.

For the amplifier the tested wires are the work wires of a level (`workList`), and the logical
operator is the uncontrolled `cleanRefl (Jw W Dw) = 1 - 2 J Jᴴ` on every label
(`reflOp_workList`).
-/

open Matrix

namespace Graded

namespace AmpRefl

variable {P : Type} [Fintype P] [DecidableEq P]

/-- The tested wires after the first extra ancilla. -/
def rest (ts : List P) : List (P ⊕ Fin 2) := Sum.inr 1 :: ts.map Sum.inl

lemma rest_ne_nil (ts : List P) : rest ts ≠ [] := List.cons_ne_nil _ _

lemma length_rest (ts : List P) : (rest ts).length = ts.length + 1 := by simp [rest]

/-- Ancillas of the reflection step: the two extra clean wires and the ladder ancillas. -/
abbrev RT (ts : List P) := Fin 2 ⊕ Fin (rest ts).length

lemma card_RT (ts : List P) : Fintype.card (RT ts) = ts.length + 3 := by
  simp [RT, length_rest]; ring

/-- The wire map of the gadget into `P ⊕ RT ts`. -/
def assoc (ts : List P) : (P ⊕ Fin 2) ⊕ Fin (rest ts).length ≃ P ⊕ RT ts :=
  Equiv.sumAssoc P (Fin 2) (Fin (rest ts).length)

/-- The reflection step. -/
def gates (ts : List P) : List (Gate (P ⊕ RT ts)) :=
  (ReflGadget.gadget (Sum.inr 0) (rest ts) (rest_ne_nil ts)).map (Gate.map (assoc ts))

lemma nodup_tested {ts : List P} (hnd : ts.Nodup) : ((Sum.inr 0 : P ⊕ Fin 2) :: rest ts).Nodup := by
  unfold rest
  refine List.nodup_cons.2 ⟨?_, List.nodup_cons.2 ⟨?_, hnd.map Sum.inl_injective⟩⟩
  · simp
  · simp

lemma clean_comp_assoc (ts : List P) (y : Bits P) :
    (Sum.elim y (fun _ => false) : Bits (P ⊕ RT ts)) ∘ (assoc ts) =
      zeroExt (Sum.inl : P ⊕ Fin 2 → (P ⊕ Fin 2) ⊕ Fin (rest ts).length)
        (Sum.elim y fun _ => false) := by
  rw [zeroExt_inl_eq]
  funext v
  rcases v with (p | j) | k <;> rfl

/-- **The reflection step** implements `reflOp ts` on clean ancillas. -/
theorem transfers (ts : List P) (hnd : ts.Nodup) :
    Transfers (Circ.ofList (gates ts)) (cleanEmb P (RT ts)) (cleanEmb P (RT ts))
      (ReflGadget.reflOp ts) := by
  apply transfers_ofList
  unfold gates
  rw [Circ.listOp_map (Equiv.injective _), ReflGadget.gadget_listOp,
    liftOp_mono_id' (Equiv.injective _)]
  unfold cleanEmb
  rw [mono_id_mul_bemb]
  congr 1
  unfold ReflGadget.reflOp
  congr 1
  funext y
  simp only [Function.comp_apply]
  rw [clean_comp_assoc, ReflGadget.fwd_apply_last _ _ _ (nodup_tested hnd)]
  simp [rest, List.all_map, Function.comp_def]

lemma tcount_gates (ts : List P) : (Circ.ofList (gates ts)).tcount ≤ 4 * ts.length + 7 := by
  have h := ReflGadget.tcount_gadget (Sum.inr 0 : P ⊕ Fin 2) (rest ts) (rest_ne_nil ts)
  have hl := length_rest ts
  unfold gates
  rw [← Circ.map_ofList, Circ.tcount_map]
  omega

end AmpRefl

/-! ### The work-wire reflection of a level -/

namespace AmpRefl

variable (Lw W Dw : Type) [Fintype W] [DecidableEq W] [Fintype Dw] [DecidableEq Dw]
  [Fintype Lw] [DecidableEq Lw]

/-- The work wires inside `Lw ⊕ (W ⊕ Dw)`. -/
noncomputable def workList : List (Lw ⊕ (W ⊕ Dw)) :=
  (Finset.univ.toList : List W).map fun w => Sum.inr (Sum.inl w)

variable {Lw W Dw}

lemma workList_nodup : (workList Lw W Dw).Nodup :=
  (Finset.nodup_toList _).map (fun a b h => by simpa using h)

lemma workList_length : (workList Lw W Dw).length = Fintype.card W := by
  simp [workList]

/-- The clean reflection of `Jw` is diagonal. -/
lemma cleanRefl_Jw :
    cleanRefl (Logical.Jw W Dw) = mono id fun y => if y ∘ Sum.inl = Logical.zb then -1 else 1 := by
  unfold cleanRefl
  rw [Logical.Jw_mul_conjTranspose]
  unfold Logical.workClean
  ext y y'
  simp only [Matrix.sub_apply, Matrix.one_apply, Matrix.smul_apply, mono_apply, id_eq,
    smul_eq_mul]
  by_cases h : y = y'
  · subst h
    split_ifs <;> norm_num
  · simp [h]

/-- The work-wire reflection is the uncontrolled `cleanRefl` on every label. -/
lemma reflOp_workList :
    ReflGadget.reflOp (workList Lw W Dw) = selOpG fun _ : Bits Lw => cleanRefl (Logical.Jw W Dw) := by
  rw [cleanRefl_Jw, selOpG_mono]
  unfold ReflGadget.reflOp
  congr 1
  funext y
  congr 1
  apply propext
  simp only [workList, List.all_map, List.all_eq_true, Finset.mem_toList, Finset.mem_univ,
    true_implies, Function.comp_apply, Bool.not_eq_true']
  constructor
  · intro h; funext w; exact h w
  · intro h w; exact congrFun h w

end AmpRefl

end Graded
