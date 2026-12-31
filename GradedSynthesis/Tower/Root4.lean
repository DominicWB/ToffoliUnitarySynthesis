import GradedSynthesis.Tower.Ident4
import GradedSynthesis.Root.Assemble

/-!
# The root of the four-scale tower: one circuit with its resources prepared

The root part of the construction for the four-scale tower (`Tower/Ident4.lean`): for a label of
`L` wires selecting, at every value `x`, a tree of bases, a target, a leaf draw and the two mode
bits (`xs x`), Bell pairs and one grid per root event prepare the coherently selected resources of
the top level (`FamilyG.famCirc`, as for the cubic tower in `Root.family_mode`), and the top
level's consumption circuit (`Tower.tower4_consume`) then executes the selected program.

* **`tower4_root`**: one circuit on the label, the data wires `D` and `wk` work wires
  (the tower's wires placed by an injection `ι`) with clean temporaries implements the selection
  `Σ_x |x⟩⟨x| ⊗ execOp (Round.progU4 …(xs x)) adj en` (forward, actual adjoint, or the identity
  when disabled), with the grids' non-Clifford gates and temporaries added to the cost functions
  of the top level. The hypotheses are those of `Tower.tower4_sem_progOf4`: gate words realising
  the bases and leaves that fit. The conclusion is `Implements`, a bound on `tcount`, a bound on
  the temporaries and a description of bounded size (`Describes`); it states neither `Circ.Elem`
  nor a bound on `opCount`.
-/

open Matrix

set_option linter.unusedSectionVars false
set_option synthInstance.maxSize 16384

namespace Graded

namespace Tower

open Node Call Prog LeafCall Root

section Root4

variable {bexp m : ℕ} {hc jc : ℕ → ℕ} {sh : Sec5.Shape}
variable (enc0 : Bits (Fin bexp) ≃ Fin sh.b) (encB : ∀ k, Bits (FW (hc k) (jc k)) ≃ Fin (sh.R k))
variable (nb : ℕ) (g : ℝ) (al : ℕ → ℝ) (mK : ℕ) (wv : Words4 bexp nb hc jc sh)

/-- **The root of the four-scale tower**: Bell pairs and one grid per root event, followed by the
top level's consumption circuit, form one circuit implementing the label-selected
four-scale program unitaries in the selected modes, with explicit bounds on its non-Clifford
count, its temporaries and its description size. -/
theorem tower4_root (D : Type) [Fintype D] [DecidableEq D] (wk : ℕ)
    {H T w : ℕ} (Dt : TD (KOf bexp mK) hc jc H T w)
    (ι : Round.WW4 m hc jc H ⊕ DW bexp hc jc H → D ⊕ Fin wk) (hι : Function.Injective ι)
    (L : ℕ)
    (xs : Bits (Fin L) → Round.Bases sh hc H × Sec5.Mat sh H × Round.Om sh H × Bool × Bool)
    (hW : ∀ x, WordsOK4 enc0 encB nb wv H (xs x).1)
    (hM : ∀ x, Round.MassOK4 (m := mK) enc0 g al H (xs x).1 (xs x).2.1 (xs x).2.2.1) :
    ∃ (t : ℕ) (c : Circ ((Fin L ⊕ (D ⊕ Fin wk)) ⊕ Fin t)),
      Implements c (cleanEmb (Fin L ⊕ (D ⊕ Fin wk)) (Fin t))
        (selOpG fun x => liftOp ι (execOp (Round.progU4 (m := m) (jc := jc) enc0 encB g al H
          (xs x).1 (xs x).2.1 (xs x).2.2.1) (xs x).2.2.2.1 (xs x).2.2.2.2)) ∧
      (c.tcount : ℝ) ≤ (∑ e, ((2 * (2 ^ ((L + 1) / 2) + 2 ^ (L / 2)) *
          (1 + (tower4 bexp m nb Dt).width e) : ℕ) : ℝ)) +
        (tower4 bexp m nb Dt).tcost (L / 2) ((L + 1) / 2) ∧
      (t : ℝ) ≤ (tower4 bexp m nb Dt).wcost (L / 2) ((L + 1) / 2) +
        ∑ e, (4 * (tower4 bexp m nb Dt).width e : ℝ) +
        ∑ e, ((L + 2 * (tower4 bexp m nb Dt).width e + (2 ^ ((L + 1) / 2) + 2 ^ (L / 2)) *
          (1 + (tower4 bexp m nb Dt).width e) : ℕ) : ℝ) ∧
      Nonempty (Describes c (prepSz L (tower4 bexp m nb Dt).width +
        (tower4 bexp m nb Dt).scost (L / 2) ((L + 1) / 2))) := by
  have hL := tower4_consume (m := m) enc0 encB nb g al mK wv Dt (Fin (L / 2)) (Fin ((L + 1) / 2))
    (fun y => xs (y ∘ (eLab L).symm)) (fun _ => hW _) (fun _ => hM _)
  have h2 := (hL.relabel (eLab L)).mapX ι hι
  obtain ⟨T', _, _, lay, c, hc, htc, hwc, hd⟩ := h2
  simp only [eLab_comp] at hc
  simp only [Fintype.card_fin] at htc hwc hd
  refine ⟨Fintype.card (T' ⊕ FamilyG.GT L (tower4 bexp m nb Dt).width), FamilyG.famCirc lay _ c,
    FamilyG.famCirc_implements lay _ hc, ?_, ?_, ?_⟩
  · have h1 := FamilyG.tcount_famCirc (D := D) (wk := wk) lay
      (fun x => (tower4 bexp m nb Dt).coeff
        (progOf4 (m := m) enc0 encB nb g al mK wv Dt (xs x).1 (xs x).2.1 (xs x).2.2.1)) c
    have h1' : ((FamilyG.famCirc lay (fun x => (tower4 bexp m nb Dt).coeff
        (progOf4 (m := m) enc0 encB nb g al mK wv Dt (xs x).1 (xs x).2.1 (xs x).2.2.1)) c).tcount : ℝ) ≤
        ((∑ e, 2 * (2 ^ ((L + 1) / 2) + 2 ^ (L / 2)) * (1 + (tower4 bexp m nb Dt).width e) :
          ℕ) : ℝ) + (c.tcount : ℝ) := by exact_mod_cast h1
    push_cast at h1' ⊢
    linarith
  · have h1 := FamilyG.card_GT (L := L) (w := (tower4 bexp m nb Dt).width)
    have h1' : (Fintype.card (FamilyG.GT L (tower4 bexp m nb Dt).width) : ℝ) ≤
        ((∑ e, (L + 2 * (tower4 bexp m nb Dt).width e + (2 ^ ((L + 1) / 2) + 2 ^ (L / 2)) *
          (1 + (tower4 bexp m nb Dt).width e)) : ℕ) : ℝ) := by exact_mod_cast h1
    rw [Fintype.card_sum]
    push_cast at h1' hwc ⊢
    linarith
  · unfold FamilyG.famCirc
    exact ⟨(((Describes.ofList _).seq (hd.map _)).map _).mono (by
      have := length_prep_le (D := D) (wk := wk) lay
        (fun x => (tower4 bexp m nb Dt).coeff
          (progOf4 (m := m) enc0 encB nb g al mK wv Dt (xs x).1 (xs x).2.1 (xs x).2.2.1))
      linarith)⟩

end Root4

end Tower

end Graded
