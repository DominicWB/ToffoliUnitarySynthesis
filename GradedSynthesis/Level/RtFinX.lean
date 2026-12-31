import GradedSynthesis.Level.RtFinS
import GradedSynthesis.Walsh.Balance

/-!
# Proposition 3.1 for the explicit interface (Theorem 2.2)

The finite core with the explicit interface, `Round.finCoreX` (`Round/IfaceS.lean`), relabels the
decoded programs to the interface's wires by the numberings `eDataX` (the ranking of the data
wires when the data type is `Fin q`) and `ωX`. This file gives its selection field from the
explicit selection circuits `RtSel.selS` of `Level/RtFinS.lean`:

* `RtSel.selS_selectWith`: the explicit circuits satisfy the conditions of `Round.SelectWith`
  for `finCoreX` with the constant of `selS_bounds`;
* **`selectWith_walshX`**: `SelectWith (finCoreX walshFam absSupply_walshFam) C_sel` for some
  `C_sel`;
* `CselX`, `KX`, `selectFor_KX`: that constant, the core `KX` with the constant
  `max 200 C_sel`, and its selection field `Round.SelectFor KX`.
-/

open Matrix

set_option synthInstance.maxSize 16384

namespace Graded

namespace Level

namespace RtSel

open Prog Round Colour Depth Pub

/-- **The explicit selection circuits satisfy the conditions of `SelectWith`** for the core with
the explicit interface, with the constant of `selS_bounds`. -/
theorem selS_selectWith {Csel : ℝ} (hC : ∀ (D : Type) [Fintype D] [DecidableEq D]
    (hl : 4095 ≤ Fintype.card D) (σ : DWL (Fintype.card D) ≃ D)
    (ω : WWL (Fintype.card D) ≃ Fin (concWork (Fintype.card D))) (L : ℕ)
    (xs : Bits (Fin L) → FDesc (walshFam (Fintype.card D)) (kk (Fintype.card D) + 1))
    (eT : TWRt (Fintype.card D) L ≃ Fin (Fintype.card (TWRt (Fintype.card D) L))),
    ((selS D hl σ ω L xs eT).tofCount : ℝ) ≤
        Csel * (2 ^ Fintype.card D * Real.sqrt (2 ^ L)) ∧
    (Fintype.card ((Fin 2 ⊕ (Fin L ⊕ (D ⊕ Fin (concWork (Fintype.card D))))) ⊕
        Fin (Fintype.card (TWRt (Fintype.card D) L))) : ℝ) ≤
        Csel * (2 ^ Fintype.card D * Real.sqrt (2 ^ L)) ∧
    ((Fintype.card (TWRt (Fintype.card D) L) + (selS D hl σ ω L xs eT).opCount : ℕ) : ℝ) ≤
        Csel * (((2 : ℝ) ^ Fintype.card D) ^ 2 * 2 ^ L /
          Real.logb 2 (2 + 2 ^ Fintype.card D * 2 ^ L))) :
    SelectWith (finCoreX walshFam absSupply_walshFam) Csel := by
  intro D _ _ hl L xs
  refine ⟨Fintype.card (TWRt (Fintype.card D) L),
    selS D hl (eDataX D hl) (ωX hl) L xs (Fintype.equivFin _), ?_⟩
  obtain ⟨hE, himp, -, -, -⟩ := selS_spec D hl (eDataX D hl) (ωX hl) L xs (Fintype.equivFin _)
  obtain ⟨h1, h2, h3⟩ := hC D hl (eDataX D hl) (ωX hl) L xs (Fintype.equivFin _)
  refine ⟨hE, ?_, h1, h2, h3⟩
  have hfam : (fun y => (finCoreX walshFam absSupply_walshFam).unit (xs y)) =
      fun y => liftOp (eIfaceS D (eDataX D hl) (ωX hl))
        (decU hl (kk (Fintype.card D) + 1) (xs y)) :=
    funext fun y => finCoreX_unit walshFam absSupply_walshFam D hl (xs y)
  rw [hfam]
  exact himp

end RtSel

open Prog Round Colour Depth Pub

/-- **Proposition 3.1's selection field for the explicit interface.** -/
theorem selectWith_walshX : ∃ Csel : ℝ, SelectWith (finCoreX walshFam absSupply_walshFam) Csel := by
  obtain ⟨Csel, hC⟩ := RtSel.selS_bounds
  exact ⟨Csel, RtSel.selS_selectWith hC⟩

/-- **The constant of the explicit selection circuits** (`RtSel.selS_bounds`), fixed once. -/
noncomputable def CselX : ℝ := Classical.choose RtSel.selS_bounds

lemma CselX_spec : ∀ (D : Type) [Fintype D] [DecidableEq D]
    (hl : 4095 ≤ Fintype.card D) (σ : DWL (Fintype.card D) ≃ D)
    (ω : WWL (Fintype.card D) ≃ Fin (concWork (Fintype.card D))) (L : ℕ)
    (xs : Bits (Fin L) → FDesc (walshFam (Fintype.card D)) (kk (Fintype.card D) + 1))
    (eT : RtSel.TWRt (Fintype.card D) L ≃ Fin (Fintype.card (RtSel.TWRt (Fintype.card D) L))),
    ((RtSel.selS D hl σ ω L xs eT).tofCount : ℝ) ≤
        CselX * (2 ^ Fintype.card D * Real.sqrt (2 ^ L)) ∧
    (Fintype.card ((Fin 2 ⊕ (Fin L ⊕ (D ⊕ Fin (concWork (Fintype.card D))))) ⊕
        Fin (Fintype.card (RtSel.TWRt (Fintype.card D) L))) : ℝ) ≤
        CselX * (2 ^ Fintype.card D * Real.sqrt (2 ^ L)) ∧
    ((Fintype.card (RtSel.TWRt (Fintype.card D) L) + (RtSel.selS D hl σ ω L xs eT).opCount :
        ℕ) : ℝ) ≤
        CselX * (((2 : ℝ) ^ Fintype.card D) ^ 2 * 2 ^ L /
          Real.logb 2 (2 + 2 ^ Fintype.card D * 2 ^ L)) :=
  Classical.choose_spec RtSel.selS_bounds

/-- **The core of the compiler with the explicit interface**: `finCoreX` with the constant
`max 200 C_sel`. -/
noncomputable def KX : SchemeCore :=
  (finCoreX walshFam absSupply_walshFam).raise (max (finCoreX walshFam absSupply_walshFam).C CselX)
    (le_max_left _ _)

/-- The selection field of `KX`. -/
theorem selectFor_KX : SelectFor KX :=
  selectFor_raise _ CselX (RtSel.selS_selectWith CselX_spec)

end Level

end Graded
