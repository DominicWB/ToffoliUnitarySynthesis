import GradedSynthesis.Level.Main
import GradedSynthesis.Level.AsymMain

/-!
# The recursion as an explicit circuit (Sections 7 and 8)

`Level.levelOKC_le` proves the existence, at every height, of call circuits with the resource
bounds of the cost recursion; at height `h + 1` its proof chooses circuits for the child calls.
Here the same construction is a **definition**: the circuit of a call is computed from the
programs of the call by recursion on the height, with the leaf call `Plan.leafC` at height zero
and, at height `h + 1`, the invocation `invC` around the recursively computed child calls and the
two basis words `wordI`.

* `ScX P h Lr Lc Li`: the scratch of a call at height `h` (the leaf scratch at height zero, the
  invocation's registers around the child calls' scratch above).
* `circX P hl htop h hh Lr Lc Li desc`: **the call circuit** for the programs `desc`, together
  with the proof that it has no `T` gate and the records of a call (`Plan.CallRec`); the proofs
  are not part of the data.
* `circX_counts_le`, `card_CWX_le`: the bounds `Tn`, `On`, `Wn` of the cost
  recursion, on this circuit.
* `RtSel.rootSelE`: the root wrapper `rootSel` with **any** numbering `e` of the temporaries in
  place of an arbitrary one, and `RtSel.rootSelE_spec`, the properties of `rootSel_spec` for it.
* `selX`: **the selection circuit** of Proposition 3.1 for programs `xs` of the finite core:
  the root wrapper around the root call `circX` at the top height, renamed onto the wires of the
  selection; `selX_spec`: it is elementary and implements the coherent selection with modes, with
  the counts of `RtSel.select_of_root` and the bounds of `Graded.Paper.SelectionCost.select_bounds`.
-/

open Matrix

set_option linter.unusedSectionVars false
set_option synthInstance.maxSize 65536

namespace Graded

namespace Level

open Prog Round Depth Supply Bank Colour

/-! ### The scratch of the calls -/

section Scratch

variable {l : ℕ} (P : Plan l)

/-- **The scratch of a call at height `h`.** -/
def ScX : (h Lr Lc Li : ℕ) → Type
  | 0, _, _, _ => P.LfSc
  | h + 1, Lr, Lc, Li => ScN P h Lr Lc Li (ScX h Lr Lc (Lch P h Li))

/-- The finite-type and decidable-equality structures of `ScX`, by recursion on the height. -/
noncomputable def ScX.inst : (h Lr Lc Li : ℕ) →
    Fintype (ScX P h Lr Lc Li) × DecidableEq (ScX P h Lr Lc Li)
  | 0, _, _, _ => (inferInstanceAs (Fintype P.LfSc), inferInstanceAs (DecidableEq P.LfSc))
  | h + 1, Lr, Lc, Li =>
    letI := (ScX.inst h Lr Lc (Lch P h Li)).1
    letI := (ScX.inst h Lr Lc (Lch P h Li)).2
    ((inferInstance : Fintype (ScN P h Lr Lc Li (ScX P h Lr Lc (Lch P h Li)))),
      (inferInstance : DecidableEq (ScN P h Lr Lc Li (ScX P h Lr Lc (Lch P h Li)))))

noncomputable instance ScX.instFintype (h Lr Lc Li : ℕ) : Fintype (ScX P h Lr Lc Li) :=
  (ScX.inst P h Lr Lc Li).1

noncomputable instance ScX.instDecEq (h Lr Lc Li : ℕ) : DecidableEq (ScX P h Lr Lc Li) :=
  (ScX.inst P h Lr Lc Li).2

/-- **The ranking of the scratch**, by recursion on the height: the explicit numbering of the
scratch wires of the call circuits. -/
@[reducible] noncomputable def ScX.instRk : (h Lr Lc Li : ℕ) → Rk (ScX P h Lr Lc Li)
  | 0, _, _, _ => inferInstanceAs (Rk P.LfSc)
  | h + 1, Lr, Lc, Li =>
    letI := ScX.instRk h Lr Lc (Lch P h Li)
    (inferInstance : Rk (ScN P h Lr Lc Li (ScX P h Lr Lc (Lch P h Li))))

noncomputable instance ScX.instRkI (h Lr Lc Li : ℕ) : Rk (ScX P h Lr Lc Li) := ScX.instRk P h Lr Lc Li

end Scratch

/-! ### The call circuits -/

section Calls

variable {l : ℕ} (P : Plan l) (hl : 4095 ≤ l) (htop : kk l ≤ P.top)

/-- **The call circuit at height `h`** for the programs `desc`: the leaf call at height zero,
and at height `h + 1` the invocation around the call circuits of the children and the two basis
words. It comes with its absence of `T` gates and its records. -/
noncomputable def circX : (h : ℕ) → h ≤ kk l + 1 → (Lr Lc Li : ℕ) →
    (desc : P.DescF (F := walshFam l) h Lr Lc Li) →
    {c : Circ (P.CW h Lr Lc Li (ScX P h Lr Lc Li)) //
      c.NoT ∧ P.CallRec hl desc c (teleWeights (P.A h))}
  | 0, _, _, _, _, desc => ⟨P.leafC desc, P.noT_leafC desc, P.callRec_leafC hl desc⟩
  | h + 1, hh, Lr, Lc, Li, desc =>
    have hhk : h ≤ kk l := Nat.le_of_succ_le_succ hh
    let cs : (i : Fin (2 ^ hcL l h)) → {c : Circ (P.CW h Lr Lc (Lch P h Li)
        (ScX P h Lr Lc (Lch P h Li))) //
        c.NoT ∧ P.CallRec hl (childDesc P hl h Lr Lc Li desc i) c (teleWeights (P.A h))} :=
      fun i => circX h (hhk.trans (Nat.le_succ _)) Lr Lc (Lch P h Li)
        (childDesc P hl h Lr Lc Li desc i)
    ⟨invC P hl h Lr Lc Li (ScX P h Lr Lc (Lch P h Li)) (hhk.trans htop) desc
        (fun i => (cs i).1) (fun i => (cs i).2.2)
        (wordI P hl h hhk Lr Lc Li (ScX P h Lr Lc (Lch P h Li)) desc 0)
        (wordI P hl h hhk Lr Lc Li (ScX P h Lr Lc (Lch P h Li)) desc 1),
      noT_invC P hl h Lr Lc Li (ScX P h Lr Lc (Lch P h Li)) (hhk.trans htop) desc
        (fun i => (cs i).1) (fun i => (cs i).2.2) _ _ (fun i => (cs i).2.1)
        (noT_wordI P hl h hhk Lr Lc Li _ desc 0) (noT_wordI P hl h hhk Lr Lc Li _ desc 1),
      callRec_invC P hl h Lr Lc Li (ScX P h Lr Lc (Lch P h Li)) (hhk.trans htop) hhk desc
        (fun i => (cs i).1) (fun i => (cs i).2.2)⟩

lemma circX_zero (hh : 0 ≤ kk l + 1) (Lr Lc Li : ℕ) (desc : P.DescF (F := walshFam l) 0 Lr Lc Li) :
    (circX P hl htop 0 hh Lr Lc Li desc).1 = P.leafC desc := rfl

lemma circX_succ (h : ℕ) (hh : h + 1 ≤ kk l + 1) (Lr Lc Li : ℕ)
    (desc : P.DescF (F := walshFam l) (h + 1) Lr Lc Li) :
    (circX P hl htop (h + 1) hh Lr Lc Li desc).1 =
      invC P hl h Lr Lc Li (ScX P h Lr Lc (Lch P h Li))
        ((Nat.le_of_succ_le_succ hh).trans htop) desc
        (fun i => (circX P hl htop h ((Nat.le_of_succ_le_succ hh).trans (Nat.le_succ _)) Lr Lc
          (Lch P h Li) (childDesc P hl h Lr Lc Li desc i)).1)
        (fun i => (circX P hl htop h ((Nat.le_of_succ_le_succ hh).trans (Nat.le_succ _)) Lr Lc
          (Lch P h Li) (childDesc P hl h Lr Lc Li desc i)).2.2)
        (wordI P hl h (Nat.le_of_succ_le_succ hh) Lr Lc Li (ScX P h Lr Lc (Lch P h Li)) desc 0)
        (wordI P hl h (Nat.le_of_succ_le_succ hh) Lr Lc Li (ScX P h Lr Lc (Lch P h Li)) desc 1) :=
  rfl

/-- **The Toffoli and operation counts of the call circuits** are within the bounds `Tn`, `On` of
the cost recursion. -/
theorem circX_counts_le : ∀ (h : ℕ) (hh : h ≤ kk l + 1) (Lr Lc Li : ℕ)
    (desc : P.DescF (F := walshFam l) h Lr Lc Li),
    (circX P hl htop h hh Lr Lc Li desc).1.tofCount ≤ Tn P h Lr Lc Li ∧
      (circX P hl htop h hh Lr Lc Li desc).1.opCount ≤ On P h Lr Lc Li
  | 0, _, _, _, _, desc => ⟨tofCount_leafC_le_Tn P desc, opCount_leafC_le_On P desc⟩
  | h + 1, hh, Lr, Lc, Li, desc => by
    have hhk : h ≤ kk l := Nat.le_of_succ_le_succ hh
    rw [circX_succ]
    exact ⟨tofCount_invC_le_Tn P hl h Lr Lc Li _ (hhk.trans htop) hhk desc _ _
        fun i => (circX_counts_le h _ Lr Lc (Lch P h Li) _).1,
      opCount_invC_le_On P hl h Lr Lc Li _ (hhk.trans htop) hhk desc _ _
        fun i => (circX_counts_le h _ Lr Lc (Lch P h Li) _).2⟩

/-- **The wires of a call at height `h`** are at most `Wn` of the cost recursion. -/
theorem card_CWX_le : ∀ (h Lr Lc Li : ℕ),
    Fintype.card (P.CW h Lr Lc Li (ScX P h Lr Lc Li)) ≤ Wn P h Lr Lc Li
  | 0, Lr, Lc, Li => (card_leafCW_eq_Wn P Lr Lc Li).le
  | h + 1, Lr, Lc, Li =>
    card_CW_succ_le_Wn P h Lr Lc Li (ScX P h Lr Lc (Lch P h Li)) (card_CWX_le h Lr Lc (Lch P h Li))

end Calls

/-! ### The root with a given numbering of its temporaries -/

namespace RtSel

section RootE

variable {l : ℕ} (P : Plan l) {F : SeedFamily l} (hl : 4095 ≤ l) (h Lr Lc : ℕ) (Sc : Type)
  [Fintype Sc] [DecidableEq Sc]

/-- **The root circuit, legalised, with its temporaries numbered by `e`.** `rootSel` is the case
of an arbitrary numbering. -/
noncomputable def rootSelE (e : TW P h Lr Lc Sc ≃ Fin (Fintype.card (TW P h Lr Lc Sc)))
    (desc : P.DescF (F := F) h Lr Lc 0) (c : Circ (P.CW h Lr Lc 0 Sc)) :
    Circ (PW l h (Lr + Lc) ⊕ Fin (Fintype.card (TW P h Lr Lc Sc))) :=
  (Circ.legal (rootCirc P hl h Lr Lc Sc desc c)).map (Sum.map id e)

lemma rootSel_eq_rootSelE (desc : P.DescF (F := F) h Lr Lc 0) (c : Circ (P.CW h Lr Lc 0 Sc)) :
    rootSel P hl h Lr Lc Sc desc c =
      rootSelE P hl h Lr Lc Sc (Fintype.equivFin (TW P h Lr Lc Sc)) desc c := rfl

/-- **The root of the recursion with a given numbering of the temporaries**: the conclusions of
`rootSel_spec` for every numbering `e`. -/
theorem rootSelE_spec (e : TW P h Lr Lc Sc ≃ Fin (Fintype.card (TW P h Lr Lc Sc)))
    (hnb : nbOf h = 1) (xs : Bits (Fin (Lr + Lc)) → FDesc F h)
    (c : Circ (P.CW h Lr Lc 0 Sc)) {γ : List ℝ} (hcT : c.NoT) (hγ : Weights γ 1)
    (hc : P.CallRec hl (rootDesc P h Lr Lc xs) c γ) :
    (rootSelE P hl h Lr Lc Sc e (rootDesc P h Lr Lc xs) c).Elem ∧
      Implements (rootSelE P hl h Lr Lc Sc e (rootDesc P h Lr Lc xs) c)
        (cleanEmb (PW l h (Lr + Lc)) (Fin (Fintype.card (TW P h Lr Lc Sc))))
        (modeSelect fun y => decU hl h (xs y)) ∧
      (rootSelE P hl h Lr Lc Sc e (rootDesc P h Lr Lc xs) c).tofCount ≤ c.tofCount +
        2 * ((2 ^ Lr - 1) + (2 ^ Lc - 1)) + 2 * (2 ^ Lr * P.wid h + 2 ^ Lc * P.wid h) ∧
      (rootSelE P hl h Lr Lc Sc e (rootDesc P h Lr Lc xs) c).opCount ≤ 3 * (c.opCount +
        2 * ((2 ^ (Lr + 1) - 1) + (2 ^ (Lc + 1) - 1) + 2 ^ Lr) +
          (Circ.ofList (prep P hl h Lr Lc Sc (rootDesc P h Lr Lc xs))).opCount) ∧
      Fintype.card (PW l h (Lr + Lc) ⊕ Fin (Fintype.card (TW P h Lr Lc Sc))) =
        Fintype.card (P.CW h Lr Lc 0 Sc) + (2 ^ Lr * P.wid h + 2 ^ Lc * P.wid h + 1) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · exact (Circ.elem_legal (noT_rootCirc P hl h Lr Lc Sc _ hcT)).map
      (Sum.map_injective.2 ⟨Function.injective_id, e.injective⟩)
  · exact implements_mapT _ (Circ.implements_legal
      (implements_rootCirc P hl h Lr Lc Sc hnb xs c hγ hc))
  · rw [rootSelE, Circ.tofCount_map, ← tofCount_rootCirc P hl h Lr Lc Sc]
    exact Circ.tofCount_legal_le _
  · rw [rootSelE, Circ.opCount_map, ← opCount_rootCirc P hl h Lr Lc Sc]
    exact Circ.opCount_legal_le _
  · rw [Fintype.card_sum, Fintype.card_fin, ← Fintype.card_sum]
    exact card_AW P h Lr Lc Sc

end RootE

end RtSel

end Level

end Graded
