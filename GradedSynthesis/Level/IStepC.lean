import GradedSynthesis.Level.IStep
import GradedSynthesis.Level.RtFin
import GradedSynthesis.Level.LfCount

/-!
# The height induction with resource bounds

`Plan.LevelOKC T O W h`: for all sizes of the outer label there is a scratch type whose call wires
number at most `W h Lr Lc Li`, such that every selection of programs at height `h` has a call
circuit without `T` gates, with the records of a call, at most `T h Lr Lc Li` Toffoli gates and
at most `O h Lr Lc Li` operations on every record. The step from height `h` to `h + 1` holds
whenever the bounds dominate the counts of the invocation circuit (`levelOKC_succ`); with a leaf
level, every height up to the top follows (`levelOKC_le`), and the top height gives the root calls
of `RtSel.selectWith_of_root` (`root_of_levelOKC`).
-/

open Matrix

set_option linter.unusedSectionVars false
set_option synthInstance.maxSize 65536

namespace Graded

namespace Level

open Prog Round Depth Supply Bank Colour Node Logical TsCirc

namespace Plan

variable {l : ℕ} (P : Plan l) {F : SeedFamily l} (hl : 4095 ≤ l)

/-- **The invariant at height `h` with resource bounds.** -/
def LevelOKC (T O W : ℕ → ℕ → ℕ → ℕ → ℕ) (h : ℕ) : Prop :=
  ∀ Lr Lc Li : ℕ, ∃ (Sc : Type) (_ : Fintype Sc) (_ : DecidableEq Sc),
    Fintype.card (P.CW h Lr Lc Li Sc) ≤ W h Lr Lc Li ∧
    ∀ desc : P.DescF (F := F) h Lr Lc Li, ∃ c : Circ (P.CW h Lr Lc Li Sc),
      c.NoT ∧ P.CallRec hl desc c (teleWeights (P.A h)) ∧
        c.tofCount ≤ T h Lr Lc Li ∧ c.opCount ≤ O h Lr Lc Li

end Plan

variable {l : ℕ} (P : Plan l) (hl : 4095 ≤ l)

/-- **The induction step with resource bounds.** -/
theorem levelOKC_succ (T O W : ℕ → ℕ → ℕ → ℕ → ℕ) (h : ℕ) (hhk : h ≤ kk l) (hh : h ≤ P.top)
    (hN : InvNoT P hl h hhk hh)
    (hT : ∀ (Lr Lc Li : ℕ) (Scc : Type) [Fintype Scc] [DecidableEq Scc] [Rk Scc]
      (desc : P.DescF (F := walshFam l) (h + 1) Lr Lc Li)
      (cs : Fin (2 ^ hcL l h) → Circ (P.CW h Lr Lc (Lch P h Li) Scc))
      (hcs : ∀ i, P.CallRec hl (childDesc P hl h Lr Lc Li desc i) (cs i) (teleWeights (P.A h))),
      (∀ i, (cs i).tofCount ≤ T h Lr Lc (Lch P h Li)) →
      (∀ i, (cs i).opCount ≤ O h Lr Lc (Lch P h Li)) →
        (invC P hl h Lr Lc Li Scc hh desc cs hcs (wordI P hl h hhk Lr Lc Li Scc desc 0)
          (wordI P hl h hhk Lr Lc Li Scc desc 1)).tofCount ≤ T (h + 1) Lr Lc Li ∧
        (invC P hl h Lr Lc Li Scc hh desc cs hcs (wordI P hl h hhk Lr Lc Li Scc desc 0)
          (wordI P hl h hhk Lr Lc Li Scc desc 1)).opCount ≤ O (h + 1) Lr Lc Li)
    (hW : ∀ (Lr Lc Li : ℕ) (Scc : Type) [Fintype Scc] [DecidableEq Scc] [Rk Scc],
      Fintype.card (P.CW h Lr Lc (Lch P h Li) Scc) ≤ W h Lr Lc (Lch P h Li) →
        Fintype.card (IW P h Lr Lc Li Scc) ≤ W (h + 1) Lr Lc Li)
    (hK : P.LevelOKC (F := walshFam l) hl T O W h) :
    P.LevelOKC (F := walshFam l) hl T O W (h + 1) := by
  intro Lr Lc Li
  obtain ⟨Scc, i1, i2, hcard, hScc⟩ := hK Lr Lc (Lch P h Li)
  letI : Rk Scc := Rk.ofEquiv (Fintype.equivFin Scc)
  refine ⟨ScN P h Lr Lc Li Scc, inferInstance, inferInstance, hW Lr Lc Li Scc hcard, fun desc => ?_⟩
  choose cs hcs using fun i => hScc (childDesc P hl h Lr Lc Li desc i)
  obtain ⟨hT1, hO1⟩ := hT Lr Lc Li Scc desc cs (fun i => (hcs i).2.1) (fun i => (hcs i).2.2.1)
    (fun i => (hcs i).2.2.2)
  exact ⟨invC P hl h Lr Lc Li Scc hh desc cs (fun i => (hcs i).2.1)
      (wordI P hl h hhk Lr Lc Li Scc desc 0) (wordI P hl h hhk Lr Lc Li Scc desc 1),
    hN Lr Lc Li Scc desc cs (fun i => (hcs i).2.1) (fun i => (hcs i).1),
    callRec_invC P hl h Lr Lc Li Scc hh hhk desc cs (fun i => (hcs i).2.1), hT1, hO1⟩

/-- **The leaf level with resource bounds**, for bounds dominating the leaf counts. -/
theorem levelOKC_zero (T O W : ℕ → ℕ → ℕ → ℕ → ℕ)
    (hT : ∀ Lr Lc Li, 2 * (6 * P.wid 0 + 2 * (2 ^ Lc * P.kr 0)) +
      (50 + 2 * gridExp l + 16 * (2 + (17 + 7 * gridExp l + 8 * bexp l) * KL l) + 48 * bexp l) ≤
        T 0 Lr Lc Li)
    (hO : ∀ Lr Lc Li, 2 * (18 * P.wid 0 + Lf.corrLen Lr Lc Li (P.kr 0)) +
      3 * (50 + 2 * gridExp l + 16 * (2 + (17 + 7 * gridExp l + 8 * bexp l) * KL l) +
        48 * bexp l) ≤ O 0 Lr Lc Li)
    (hW : ∀ Lr Lc Li, Fintype.card (P.CW 0 Lr Lc Li P.LfSc) ≤ W 0 Lr Lc Li) :
    P.LevelOKC (F := walshFam l) hl T O W 0 := by
  intro Lr Lc Li
  refine ⟨P.LfSc, inferInstance, inferInstance, hW Lr Lc Li, fun desc => ?_⟩
  obtain ⟨t, o⟩ := P.counts_leafC (F := walshFam l) desc
  exact ⟨P.leafC desc, P.noT_leafC desc, P.callRec_leafC hl desc, t.trans (hT Lr Lc Li),
    o.trans (hO Lr Lc Li)⟩

/-- **Every height up to the top, with resource bounds.** -/
theorem levelOKC_le (T O W : ℕ → ℕ → ℕ → ℕ → ℕ) (htop : kk l ≤ P.top)
    (hN : ∀ h (hhk : h ≤ kk l), InvNoT P hl h hhk (hhk.trans htop))
    (hT : ∀ h (hhk : h ≤ kk l) (Lr Lc Li : ℕ) (Scc : Type) [Fintype Scc] [DecidableEq Scc] [Rk Scc]
      (desc : P.DescF (F := walshFam l) (h + 1) Lr Lc Li)
      (cs : Fin (2 ^ hcL l h) → Circ (P.CW h Lr Lc (Lch P h Li) Scc))
      (hcs : ∀ i, P.CallRec hl (childDesc P hl h Lr Lc Li desc i) (cs i) (teleWeights (P.A h))),
      (∀ i, (cs i).tofCount ≤ T h Lr Lc (Lch P h Li)) →
      (∀ i, (cs i).opCount ≤ O h Lr Lc (Lch P h Li)) →
        (invC P hl h Lr Lc Li Scc (hhk.trans htop) desc cs hcs
          (wordI P hl h hhk Lr Lc Li Scc desc 0)
          (wordI P hl h hhk Lr Lc Li Scc desc 1)).tofCount ≤ T (h + 1) Lr Lc Li ∧
        (invC P hl h Lr Lc Li Scc (hhk.trans htop) desc cs hcs
          (wordI P hl h hhk Lr Lc Li Scc desc 0)
          (wordI P hl h hhk Lr Lc Li Scc desc 1)).opCount ≤ O (h + 1) Lr Lc Li)
    (hW : ∀ h (_ : h ≤ kk l) (Lr Lc Li : ℕ) (Scc : Type) [Fintype Scc] [DecidableEq Scc] [Rk Scc],
      Fintype.card (P.CW h Lr Lc (Lch P h Li) Scc) ≤ W h Lr Lc (Lch P h Li) →
        Fintype.card (IW P h Lr Lc Li Scc) ≤ W (h + 1) Lr Lc Li)
    (h0 : P.LevelOKC (F := walshFam l) hl T O W 0) :
    ∀ h, h ≤ kk l + 1 → P.LevelOKC (F := walshFam l) hl T O W h
  | 0, _ => h0
  | h + 1, hle => levelOKC_succ P hl T O W h (by omega) ((show h ≤ kk l by omega).trans htop)
      (hN h (by omega)) (hT h (by omega)) (hW h (by omega))
      (levelOKC_le T O W htop hN hT hW h0 h (by omega))

/-- **The root calls from the top height.** For the split `Lr = L - L/2`, `Lc = L/2` of every label
length and every family of programs at the top height, a root call with the bounds of the
invariant (Toffoli gates, wires, wires plus operations), in the form of
`RtSel.selectWith_of_root`. -/
theorem root_of_levelOKC (T O W : ℕ → ℕ → ℕ → ℕ → ℕ)
    (hK : P.LevelOKC (F := walshFam l) hl T O W (kk l + 1)) (L : ℕ)
    (xs : Bits (Fin L) → FDesc (walshFam l) (kk l + 1)) :
    ∃ (Sc : Type) (_ : Fintype Sc) (_ : DecidableEq Sc)
      (c : Circ (P.CW (kk l + 1) (L - L / 2) (L / 2) 0 Sc)) (γ : List ℝ),
      c.NoT ∧ Weights γ 1 ∧
      P.CallRec hl (RtSel.rootDesc P (kk l + 1) (L - L / 2) (L / 2) (RtSel.labRt L xs)) c γ ∧
      (c.tofCount : ℝ) ≤ T (kk l + 1) (L - L / 2) (L / 2) 0 ∧
      (Fintype.card (P.CW (kk l + 1) (L - L / 2) (L / 2) 0 Sc) : ℝ) ≤
        W (kk l + 1) (L - L / 2) (L / 2) 0 ∧
      ((Fintype.card (P.CW (kk l + 1) (L - L / 2) (L / 2) 0 Sc) + c.opCount : ℕ) : ℝ) ≤
        ((W (kk l + 1) (L - L / 2) (L / 2) 0 + O (kk l + 1) (L - L / 2) (L / 2) 0 : ℕ) : ℝ) := by
  obtain ⟨Sc, i1, i2, hW, hc⟩ := hK (L - L / 2) (L / 2) 0
  obtain ⟨c, hN, hR, hT, hO⟩ := hc (RtSel.rootDesc P (kk l + 1) (L - L / 2) (L / 2) (RtSel.labRt L xs))
  refine ⟨Sc, i1, i2, c, teleWeights (P.A (kk l + 1)), hN, teleWeights_weights _, hR,
    by exact_mod_cast hT, by exact_mod_cast hW, by exact_mod_cast Nat.add_le_add hW hO⟩

end Level

end Graded
