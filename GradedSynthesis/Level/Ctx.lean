import GradedSynthesis.Level.Call

/-!
# The read-only region of a call

Every call of the recursion reads its outer label and the indicators of that label, formed by
its caller (Sections 7.4 and 7.5). The canonical read-only region `RoC Lr Lc Li Kr` holds

* the outer label: the row part `yr` (`Lr` bits) and the column part `yc` (`Lc` bits) of the
  external label, and the internal part `yi` (`Li` bits: the cells chosen by the ancestors and
  their directions);
* the row indicators `iR a = [row = a]`, the column indicators `iC c = [column = c]` and the
  combined indicators `iG (a, b) = [row = a][internal = b]` of Eq. (220);
* a read scratch: one `Kr`-bit word per column value (`wd`), a `Kr`-bit target word (`tw`) and an
  auxiliary wire (`ax`), used by the table reads of the call (the corrections of its phase states)
  and restored by them.

`RoC.Good` states that the indicators are those of the label and that the read scratch is clean.
The outer label as one string is `RoC.lab = (row, column, internal)` (`RoC.labO`, `joinL`).
-/

open Matrix

set_option linter.unusedSectionVars false

namespace Graded

namespace Level

/-- **The read-only region of a call**: outer label, indicators, read scratch. -/
abbrev RoC (Lr Lc Li Kr : ℕ) : Type :=
  (Fin Lr ⊕ (Fin Lc ⊕ Fin Li)) ⊕
    ((Bits (Fin Lr) ⊕ (Bits (Fin Lc) ⊕ (Bits (Fin Lr) × Bits (Fin Li)))) ⊕
      ((Bits (Fin Lc) × Fin Kr) ⊕ (Fin Kr ⊕ Unit)))

namespace RoC

variable {Lr Lc Li Kr : ℕ}

/-- The row bits of the external label. -/
def yr (i : Fin Lr) : RoC Lr Lc Li Kr := .inl (.inl i)
/-- The column bits of the external label. -/
def yc (i : Fin Lc) : RoC Lr Lc Li Kr := .inl (.inr (.inl i))
/-- The internal bits of the outer label. -/
def yi (i : Fin Li) : RoC Lr Lc Li Kr := .inl (.inr (.inr i))
/-- The row indicators. -/
def iR (a : Bits (Fin Lr)) : RoC Lr Lc Li Kr := .inr (.inl (.inl a))
/-- The column indicators. -/
def iC (c : Bits (Fin Lc)) : RoC Lr Lc Li Kr := .inr (.inl (.inr (.inl c)))
/-- The combined indicators of rows and internal labels. -/
def iG (ab : Bits (Fin Lr) × Bits (Fin Li)) : RoC Lr Lc Li Kr := .inr (.inl (.inr (.inr ab)))
/-- The read scratch: one word per column value. -/
def wd (ck : Bits (Fin Lc) × Fin Kr) : RoC Lr Lc Li Kr := .inr (.inr (.inl ck))
/-- The target word of the reads. -/
def tw (k : Fin Kr) : RoC Lr Lc Li Kr := .inr (.inr (.inr (.inl k)))
/-- The auxiliary wire of the reads. -/
def ax : RoC Lr Lc Li Kr := .inr (.inr (.inr (.inr ())))

lemma yr_injective : Function.Injective (yr : Fin Lr → RoC Lr Lc Li Kr) := by
  intro a b h; simpa [yr] using h
lemma yc_injective : Function.Injective (yc : Fin Lc → RoC Lr Lc Li Kr) := by
  intro a b h; simpa [yc] using h
lemma yi_injective : Function.Injective (yi : Fin Li → RoC Lr Lc Li Kr) := by
  intro a b h; simpa [yi] using h
lemma iR_injective : Function.Injective (iR : Bits (Fin Lr) → RoC Lr Lc Li Kr) := by
  intro a b h; simpa [iR] using h
lemma iC_injective : Function.Injective (iC : Bits (Fin Lc) → RoC Lr Lc Li Kr) := by
  intro a b h; simpa [iC] using h
lemma iG_injective :
    Function.Injective (iG : Bits (Fin Lr) × Bits (Fin Li) → RoC Lr Lc Li Kr) := by
  intro a b h; simpa [iG] using h
lemma wd_injective : Function.Injective (wd : Bits (Fin Lc) × Fin Kr → RoC Lr Lc Li Kr) := by
  intro a b h; simpa [wd] using h
lemma tw_injective : Function.Injective (tw : Fin Kr → RoC Lr Lc Li Kr) := by
  intro a b h; simpa [tw] using h

/-- **The conditions of the read-only region**: the indicators are those of the outer label and
the read scratch (words, target, auxiliary wire) is clean. -/
def Good (z : Bits (RoC Lr Lc Li Kr)) : Prop :=
  (∀ a, z (iR a) = decide (z ∘ yr = a)) ∧ (∀ c, z (iC c) = decide (z ∘ yc = c)) ∧
    (∀ a b, z (iG (a, b)) = (decide (z ∘ yr = a) && decide (z ∘ yi = b))) ∧
    (∀ ck, z (wd ck) = false) ∧ (∀ k, z (tw k) = false) ∧ z ax = false

/-- The outer label as one string: row, column, internal. -/
def joinL (r : Bits (Fin Lr)) (c : Bits (Fin Lc)) (i : Bits (Fin Li)) : Bits (Fin (Lr + Lc + Li)) :=
  Fin.append (Fin.append r c) i

/-- The row part of a label. -/
def rowP (x : Bits (Fin (Lr + Lc + Li))) : Bits (Fin Lr) := fun k => x (Fin.castAdd Li (Fin.castAdd Lc k))
/-- The column part of a label. -/
def colP (x : Bits (Fin (Lr + Lc + Li))) : Bits (Fin Lc) := fun k => x (Fin.castAdd Li (Fin.natAdd Lr k))
/-- The internal part of a label. -/
def intP (x : Bits (Fin (Lr + Lc + Li))) : Bits (Fin Li) := fun k => x (Fin.natAdd (Lr + Lc) k)

@[simp] lemma rowP_joinL (r : Bits (Fin Lr)) (c : Bits (Fin Lc)) (i : Bits (Fin Li)) :
    rowP (joinL r c i) = r := by
  funext k; simp [rowP, joinL, Fin.append_left]
@[simp] lemma colP_joinL (r : Bits (Fin Lr)) (c : Bits (Fin Lc)) (i : Bits (Fin Li)) :
    colP (joinL r c i) = c := by
  funext k; simp [colP, joinL, Fin.append_left, Fin.append_right]
@[simp] lemma intP_joinL (r : Bits (Fin Lr)) (c : Bits (Fin Lc)) (i : Bits (Fin Li)) :
    intP (joinL r c i) = i := by
  funext k; simp [intP, joinL, Fin.append_right]

lemma joinL_parts (x : Bits (Fin (Lr + Lc + Li))) : joinL (rowP x) (colP x) (intP x) = x := by
  funext k
  unfold joinL
  refine Fin.addCases (fun k' => ?_) (fun k' => ?_) k
  · rw [Fin.append_left]
    refine Fin.addCases (fun k'' => ?_) (fun k'' => ?_) k'
    · rw [Fin.append_left]; rfl
    · rw [Fin.append_right]; rfl
  · rw [Fin.append_right]; rfl

/-- The positions of the outer label: row, column, internal. -/
def eLab : Fin (Lr + Lc + Li) ≃ Fin Lr ⊕ (Fin Lc ⊕ Fin Li) :=
  finSumFinEquiv.symm.trans ((Equiv.sumCongr finSumFinEquiv.symm (Equiv.refl _)).trans
    (Equiv.sumAssoc _ _ _))

/-- **The wires of the outer label**: row, column, internal. -/
def labO : Fin (Lr + Lc + Li) → RoC Lr Lc Li Kr := Sum.inl ∘ eLab

lemma labO_injective : Function.Injective (labO : Fin (Lr + Lc + Li) → RoC Lr Lc Li Kr) :=
  Sum.inl_injective.comp eLab.injective

lemma comp_labO (z : Bits (RoC Lr Lc Li Kr)) : z ∘ labO = joinL (z ∘ yr) (z ∘ yc) (z ∘ yi) := by
  funext k
  unfold labO joinL eLab
  refine Fin.addCases (fun k' => ?_) (fun k' => ?_) k
  · refine Fin.addCases (fun k'' => ?_) (fun k'' => ?_) k'
    · simp [Fin.append_left, yr]
    · simp [Fin.append_left, Fin.append_right, yc]
  · simp [Fin.append_right, yi]

end RoC

end Level

end Graded
