import GradedSynthesis.Level.Explicit
import GradedSynthesis.Level.AsymMain
import GradedSynthesis.Level.SelectionCost.SelectionBounds
import GradedSynthesis.Round.IfaceS

/-!
# The selection circuit of Proposition 3.1 with given numberings (Theorem 2.2)

`RtSel.select_of_root` produces the selection of Proposition 3.1 from one root call, relabelled to
the interface's wires by the bijection `Round.eIface`, which is only required to exist. The circuit
returned by the compiler of Theorem 2.2 must be a specific one. This file states the selection for
**one explicit circuit**, built from

* the call circuits `circX` of the recursion at the root height (Section 7),
* the root circuit `RtSel.rootSelE` with a given numbering `eT` of its temporaries,
* the interface with given numberings `σ` of the data wires and `ω` of the work wires
  (`Round.eIfaceS`),

for every choice of the three numberings:

* `RtSel.ePWS D σ ω L`: the persistent wires of the root as the interface's wires;
* `RtSel.selS D hl σ ω L xs eT`: **the selection circuit**;
* `RtSel.selS_spec`: **it is elementary and implements the coherent selection with modes of the
  programs `liftOp (eIfaceS D σ ω) (decU (xs y))`, with the Toffoli, wire and operation counts
  of the root call plus the overheads of the root** (as `select_of_root`);
* **`RtSel.selS_bounds`**: there is a constant `C_sel` such that for every `D` with `|D| ≥ 4095`,
  all numberings, every label width `L` and all families `xs`, the circuit satisfies the bounds of
  Eqs. (42)–(43) with `C_sel`: at most `C_sel d √m` Toffolis and wires and at most
  `C_sel d² m / log₂ (2 + d m)` temporaries plus operations (`d = 2^{|D|}`, `m = 2^L`).
-/

open Matrix

set_option synthInstance.maxSize 16384

namespace Graded

namespace Level

namespace RtSel

open Prog Round Colour Depth Pub

/-- **The persistent wires of the root as the interface's wires**, with the numberings `σ` and
`ω`: the mode wires, the label (row part, then column part), and the persistent wires of the
program at the root height. -/
def ePWS (D : Type) [Fintype D] [DecidableEq D] (σ : DWL (Fintype.card D) ≃ D)
    (ω : WWL (Fintype.card D) ≃ Fin (concWork (Fintype.card D))) (L : ℕ) :
    PW (Fintype.card D) (kk (Fintype.card D) + 1) (L - L / 2 + L / 2) ≃
      Fin 2 ⊕ (Fin L ⊕ (D ⊕ Fin (concWork (Fintype.card D)))) :=
  Equiv.sumCongr (Equiv.refl _) (Equiv.sumCongr (finCongr (splitL L)) (eIfaceS D σ ω))

/-- The plan of the schedule reaches the root height. -/
lemma top_plan {l : ℕ} (hl : 4095 ≤ l) : kk l ≤ (plan l).top := (plan_top hl).ge

/-- The scratch of the root call. -/
abbrev ScRt (n L : ℕ) : Type := ScX (plan n) (kk n + 1) (L - L / 2) (L / 2) 0

/-- The temporaries of the root. -/
abbrev TWRt (n L : ℕ) : Type := TW (plan n) (kk n + 1) (L - L / 2) (L / 2) (ScRt n L)

/-- **The root call** for the programs `xs` (the call circuit `circX` at the root height). -/
noncomputable def rootCall {n : ℕ} (hl : 4095 ≤ n) (L : ℕ)
    (xs : Bits (Fin L) → FDesc (walshFam n) (kk n + 1)) :
    Circ ((plan n).CW (kk n + 1) (L - L / 2) (L / 2) 0 (ScRt n L)) :=
  (circX (plan n) hl (top_plan hl) (kk n + 1) le_rfl (L - L / 2) (L / 2) 0
    (rootDesc (plan n) (kk n + 1) (L - L / 2) (L / 2) (labRt L xs))).1

/-- **The selection circuit** of the programs `xs` on `D`, with the numbering `eT` of the
temporaries and the numberings `σ`, `ω` of the interface. -/
noncomputable def selS (D : Type) [Fintype D] [DecidableEq D] (hl : 4095 ≤ Fintype.card D)
    (σ : DWL (Fintype.card D) ≃ D) (ω : WWL (Fintype.card D) ≃ Fin (concWork (Fintype.card D)))
    (L : ℕ) (xs : Bits (Fin L) → FDesc (walshFam (Fintype.card D)) (kk (Fintype.card D) + 1))
    (eT : TWRt (Fintype.card D) L ≃ Fin (Fintype.card (TWRt (Fintype.card D) L))) :
    Circ ((Fin 2 ⊕ (Fin L ⊕ (D ⊕ Fin (concWork (Fintype.card D))))) ⊕
      Fin (Fintype.card (TWRt (Fintype.card D) L))) :=
  (rootSelE (plan (Fintype.card D)) hl (kk (Fintype.card D) + 1) (L - L / 2) (L / 2)
    (ScRt (Fintype.card D) L) eT
    (rootDesc (plan (Fintype.card D)) (kk (Fintype.card D) + 1) (L - L / 2) (L / 2) (labRt L xs))
    (rootCall hl L xs)).map (Sum.map (ePWS D σ ω L) id)

/-- **The selection circuit with given numberings** (Section 7.5): elementary, implementing the
coherent selection with modes of the programs `xs y` relabelled by `eIfaceS D σ ω`, with the
counts of the root call plus the overheads of the root. -/
theorem selS_spec (D : Type) [Fintype D] [DecidableEq D] (hl : 4095 ≤ Fintype.card D)
    (σ : DWL (Fintype.card D) ≃ D) (ω : WWL (Fintype.card D) ≃ Fin (concWork (Fintype.card D)))
    (L : ℕ) (xs : Bits (Fin L) → FDesc (walshFam (Fintype.card D)) (kk (Fintype.card D) + 1))
    (eT : TWRt (Fintype.card D) L ≃ Fin (Fintype.card (TWRt (Fintype.card D) L))) :
    (selS D hl σ ω L xs eT).Elem ∧
    Implements (selS D hl σ ω L xs eT)
      (cleanEmb (Fin 2 ⊕ (Fin L ⊕ (D ⊕ Fin (concWork (Fintype.card D)))))
        (Fin (Fintype.card (TWRt (Fintype.card D) L))))
      (modeSelect fun y => liftOp (eIfaceS D σ ω) (decU hl (kk (Fintype.card D) + 1) (xs y))) ∧
    (selS D hl σ ω L xs eT).tofCount ≤ (rootCall hl L xs).tofCount +
      ovT (L - L / 2) (L / 2) ((plan (Fintype.card D)).wid (kk (Fintype.card D) + 1)) ∧
    Fintype.card ((Fin 2 ⊕ (Fin L ⊕ (D ⊕ Fin (concWork (Fintype.card D))))) ⊕
        Fin (Fintype.card (TWRt (Fintype.card D) L))) =
      Fintype.card ((plan (Fintype.card D)).CW (kk (Fintype.card D) + 1) (L - L / 2) (L / 2) 0
        (ScRt (Fintype.card D) L)) +
        ovW (L - L / 2) (L / 2) ((plan (Fintype.card D)).wid (kk (Fintype.card D) + 1)) ∧
    ((Fintype.card (TWRt (Fintype.card D) L) + (selS D hl σ ω L xs eT).opCount : ℕ) : ℝ) ≤
      3 * (((Fintype.card ((plan (Fintype.card D)).CW (kk (Fintype.card D) + 1) (L - L / 2)
        (L / 2) 0 (ScRt (Fintype.card D) L)) + (rootCall hl L xs).opCount : ℕ) : ℝ) +
        ovO (L - L / 2) (L / 2) ((plan (Fintype.card D)).wid (kk (Fintype.card D) + 1))) := by
  -- `n = |D|`, `P = plan n`
  have hrc := (circX (plan (Fintype.card D)) hl (top_plan hl) (kk (Fintype.card D) + 1) le_rfl
    (L - L / 2) (L / 2) 0
    (rootDesc (plan (Fintype.card D)) (kk (Fintype.card D) + 1) (L - L / 2) (L / 2)
      (labRt L xs))).2
  obtain ⟨hE, himp, hT, hO, hW⟩ := rootSelE_spec (plan (Fintype.card D)) hl
    (kk (Fintype.card D) + 1) (L - L / 2) (L / 2) (ScRt (Fintype.card D) L) eT rfl (labRt L xs)
    (rootCall hl L xs) hrc.1 (teleWeights_weights _) hrc.2
  unfold selS
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · exact hE.map (Sum.map_injective.2 ⟨(ePWS D σ ω L).injective, Function.injective_id⟩)
  · have h1 := implements_mapP (ePWS D σ ω L) himp
    rw [ePWS, liftOp_modeSelect] at h1
    have hfam : (fun y => liftOp (eIfaceS D σ ω) (decU hl (kk (Fintype.card D) + 1) (xs y))) =
        fun y => liftOp (eIfaceS D σ ω) (decU hl (kk (Fintype.card D) + 1)
          (labRt L xs (y ∘ finCongr (splitL L)))) := by
      funext y
      rw [labRt_comp]
    rw [hfam]
    exact h1
  · rw [Circ.tofCount_map, ovT, ← Nat.add_assoc]
    exact hT
  · exact (Fintype.card_congr (Equiv.sumCongr (ePWS D σ ω L) (Equiv.refl _))).symm.trans hW
  · rw [Circ.opCount_map]
    have hO' := (Nat.cast_le (α := ℝ)).2 hO
    have hp := opCount_prep_le (plan (Fintype.card D)) hl (kk (Fintype.card D) + 1)
      (L - L / 2) (L / 2) (ScRt (Fintype.card D) L)
      (rootDesc (plan (Fintype.card D)) (kk (Fintype.card D) + 1) (L - L / 2) (L / 2)
        (labRt L xs))
    set cw := Fintype.card ((plan (Fintype.card D)).CW (kk (Fintype.card D) + 1) (L - L / 2)
      (L / 2) 0 (ScRt (Fintype.card D) L)) with hcw
    set ow := ovW (L - L / 2) (L / 2) ((plan (Fintype.card D)).wid (kk (Fintype.card D) + 1))
      with how
    have hW' : Fintype.card (TWRt (Fintype.card D) L) ≤ cw + ow := by
      rw [Fintype.card_sum, Fintype.card_fin] at hW
      have e : Fintype.card (TWRt (Fintype.card D) L) = Fintype.card (TW (plan (Fintype.card D))
          (kk (Fintype.card D) + 1) (L - L / 2) (L / 2) (ScRt (Fintype.card D) L)) := rfl
      rw [how]
      unfold ovW
      omega
    have hW'' := (Nat.cast_le (α := ℝ)).2 hW'
    unfold ovO
    rw [← how]
    push_cast at hO' hW'' hp ⊢
    have h0 : (0 : ℝ) ≤ (cw : ℝ) + (ow : ℝ) := by positivity
    linarith

/-- The counts of the root call are within the bounds `Troot`, `Wroot`, `Oroot` of the cost
recursion. -/
lemma rootCall_counts {n : ℕ} (hl : 4095 ≤ n) (L : ℕ)
    (xs : Bits (Fin L) → FDesc (walshFam n) (kk n + 1)) :
    ((rootCall hl L xs).tofCount : ℝ) ≤ Troot n L ∧
    (Fintype.card ((plan n).CW (kk n + 1) (L - L / 2) (L / 2) 0 (ScRt n L)) : ℝ) ≤ Wroot n L ∧
    ((Fintype.card ((plan n).CW (kk n + 1) (L - L / 2) (L / 2) 0 (ScRt n L)) +
      (rootCall hl L xs).opCount : ℕ) : ℝ) ≤ Oroot n L := by
  have hc := circX_counts_le (plan n) hl (top_plan hl) (kk n + 1) le_rfl (L - L / 2) (L / 2) 0
    (rootDesc (plan n) (kk n + 1) (L - L / 2) (L / 2) (labRt L xs))
  have hw := card_CWX_le (plan n) (kk n + 1) (L - L / 2) (L / 2) 0
  refine ⟨?_, ?_, ?_⟩
  · unfold Troot
    exact_mod_cast hc.1
  · unfold Wroot
    exact_mod_cast hw
  · unfold Oroot
    exact_mod_cast Nat.add_le_add hw hc.2

/-- **The bounds of Eqs. (42)–(43) for the selection circuit with given numberings**: one constant
`C_sel` for every `D` with `|D| ≥ 4095`, all numberings, every label width and all programs. -/
theorem selS_bounds : ∃ Csel : ℝ, ∀ (D : Type) [Fintype D] [DecidableEq D]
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
          Real.logb 2 (2 + 2 ^ Fintype.card D * 2 ^ L)) := by
  obtain ⟨Csel, hT, hW, hO⟩ := Graded.Paper.SelectionCost.select_bounds
  refine ⟨Csel, fun D _ _ hl σ ω L xs eT => ?_⟩
  obtain ⟨-, -, hT', hW', hO'⟩ := selS_spec D hl σ ω L xs eT
  obtain ⟨hcT, hcW, hcO⟩ := rootCall_counts hl L xs
  refine ⟨?_, ?_, ?_⟩
  · have := (Nat.cast_le (α := ℝ)).2 hT'
    push_cast at this
    linarith [hT (Fintype.card D) L hl]
  · rw [hW']
    push_cast
    linarith [hW (Fintype.card D) L hl]
  · have h3 : (3 : ℝ) * (((Fintype.card ((plan (Fintype.card D)).CW (kk (Fintype.card D) + 1)
        (L - L / 2) (L / 2) 0 (ScRt (Fintype.card D) L)) + (rootCall hl L xs).opCount : ℕ) : ℝ) +
        ovO (L - L / 2) (L / 2) ((plan (Fintype.card D)).wid (kk (Fintype.card D) + 1))) ≤
        3 * (Oroot (Fintype.card D) L + ovO (L - L / 2) (L / 2)
          ((plan (Fintype.card D)).wid (kk (Fintype.card D) + 1))) := by linarith
    exact hO'.trans (h3.trans (hO (Fintype.card D) L hl))

end RtSel

end Level

end Graded
