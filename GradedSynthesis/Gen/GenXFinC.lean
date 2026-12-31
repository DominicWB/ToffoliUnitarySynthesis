import GradedSynthesis.Gen.GenXFinB

/-!
# The emitted description with the public data: cost, size and work (Theorem 2.2)

For the readers `RX N`, `plIX N` of the public data and any rank families `rkI` that compute the
ranks of the invocations' wires, the emitted description `GX.genX (RX N) rkI (plIX N) N p o` of
the returned programs `o` satisfies, at the bit length `Z = ZF N p`:

* **`genX_cost_le`**: its cost is at most `ECX N p …`;
* **`genX_size_le`**: its size is at most `ESX N p …`;
* **`genX_work_le`**: the work of the controller on it is at most `EWX wc N p …`;

where the bounds are explicit in the crude sizes, given per-label bounds `QAi`, `Qni`, `QSi` of
the cost, the numbering evaluations and the size of the descriptions of the invocations, the
size conditions `InvG.IFit`, and per-call costs `cR` of the rank families and `cr` of the
placements of the child calls.
-/

set_option linter.unusedSectionVars false

namespace Graded

namespace Gen

open Exec Graded.Level Graded.Level.Pub Graded.Depth Graded.Upper Graded.Round

namespace GX

/-- The row part of the label. -/
abbrev LrX (p : ℕ) : ℕ := (kOf p + 1) - (kOf p + 1) / 2

/-- The column part of the label. -/
abbrev LcX (p : ℕ) : ℕ := (kOf p + 1) / 2

/-- The plan data readers cost at most `cAt l Z` per evaluation (`InvG.IPl.Cost`). -/
theorem plIX_cost (N p : ℕ) (h : ℕ) (hh : h ≤ kk (Algo.X.lN N)) :
    (plIX N h).Cost (plan (Algo.X.lN N)) h (Plan.cAt (Algo.X.lN N) (ZF N p)) := by
  have hl : 4095 ≤ Algo.X.lN N := Algo.hlN N
  have hT := Plan.top_eq_kk (l := Algo.X.lN N) hl
  have H := Plan.planI_costAt (l := Algo.X.lN N) hl (Zpl_le_ZF N p) (h := h) (by rw [hT]; exact hh)
  exact ⟨fun a => H.encG _, fun a => H.enc _, fun a t ha ht => H.m' a t ha ht,
    fun r k hr _ => H.nbr r k hr⟩

/-! ### The bounds -/

/-- The cost per label of the descriptions of the calls. -/
noncomputable def QAX (N p QAi : ℕ) : ℕ := QAleaf N p (GFmax N p + 1) + QAi

/-- The numbering evaluations per label of the descriptions of the calls. -/
noncomputable def QnX (N p Qni : ℕ) : ℕ := QnLeaf N p + Qni

/-- The size per label of the descriptions of the calls. -/
noncomputable def QSX (N p QSi : ℕ) : ℕ := QSleaf N p + QSi

/-- The size bound of the description of the root call. -/
noncomputable def SzX (N p QSi : ℕ) : ℕ := 2 ^ 12 * QSX N p QSi * (2 ^ Algo.X.lN N) ^ 2

/-- The numbering evaluations of the description of the root call. -/
noncomputable def ncX (N p Qni : ℕ) : ℕ := 2 ^ 12 * QnX N p Qni * (2 ^ Algo.X.lN N) ^ 2

/-- The fixed cost of the description of the root call. -/
noncomputable def AcX (N p QAi Qni cr : ℕ) : ℕ :=
  2 ^ 12 * QAX N p QAi * (2 ^ Algo.X.lN N) ^ 2 + (kk (Algo.X.lN N) + 1) * cr * ncX N p Qni

/-- **The cost bound of the emitted description.** -/
noncomputable def ECX (N p QAi Qni QSi cr : ℕ) : ℕ :=
  (Bann N p + (kOf p + 1) * cB (kOf p + 2) + 2 ^ (kOf p + 1) * (Bann N p + 1)) +
    (AcX N p QAi Qni cr + ncX N p Qni * (33 * cB (ZF N p)) +
      (SzX N p QSi + SzX N p QSi + 1) * (3 * cB (ZF N p) + 8) +
      300 * ((2 ^ (SelX N p).rt.Lr + 1) * (2 ^ (SelX N p).rt.Lc + 1) *
        ((SelX N p).rt.w + 1) ^ 2) * ((ZF N p + 1) * (28 * cB (ZF N p) + cfX N p + 1)) +
      200 * (2 ^ kOf p * (kOf p + 1) + concWork (Algo.X.lN N) + kOf p + 5) * (cB (ZF N p) + 1))

/-- **The size bound of the emitted description.** -/
noncomputable def ESX (N p QSi : ℕ) : ℕ :=
  9 * (SzX N p QSi + Root.rtLen (SelX N p).rt + 4) + 228 * 2 ^ kOf p +
    8 * (concWork (Algo.X.lN N) + kOf p) + 45

/-- **The bound of the work of the controller on the emitted description.** -/
noncomputable def EWX (wc N p QSi : ℕ) : ℕ :=
  3217 * ((3 + Root.lExtra (SzX N p QSi + Root.rtLen (SelX N p).rt + 4)) *
    (SzX N p QSi * (3 * wc + CRule.cbound (SzX N p QSi) + 1) + wc * Root.rtLen (SelX N p).rt +
      4) + 1) +
  3217 * (wc * (76 * 2 ^ kOf p + 4 * (concWork (Algo.X.lN N) + kOf p) + 5) + 15)

section Bounds

variable {rkI : ℕ → ℕ → ℕ → ℕ → InvG.IRk}

/-- The hypotheses on the rank families and the invocations used by the bounds. -/
structure InvHyp (N p : ℕ) (rkI : ℕ → ℕ → ℕ → ℕ → InvG.IRk) (cR cr QAi Qni QSi : ℕ) : Prop where
  ok : ∀ (h : ℕ) (hh : h ≤ kk (Algo.X.lN N)) (Lr Lc Li : ℕ),
    (rkI h Lr Lc Li).OK (plan (Algo.X.lN N)) (Algo.hlN N) h hh Lr Lc Li
      (ScX (plan (Algo.X.lN N)) h Lr Lc (Lch (plan (Algo.X.lN N)) h Li))
  cost : ∀ (h Li : ℕ), h ≤ kk (Algo.X.lN N) → Li ≤ Algo.X.lN N + 1 →
    (rkI h (LrX p) (LcX p) Li).Cost (plan (Algo.X.lN N)) h (LrX p) (LcX p) Li
      (ScX (plan (Algo.X.lN N)) h (LrX p) (LcX p) (Lch (plan (Algo.X.lN N)) h Li)) cR
  fit : ∀ (h Li : ℕ), h ≤ kk (Algo.X.lN N) → Li ≤ Algo.X.lN N + 1 →
    InvG.IFit (InvG.ISz.of (plan (Algo.X.lN N)) h (LrX p) (LcX p) Li
      (ScX (plan (Algo.X.lN N)) h (LrX p) (LcX p) (Lch (plan (Algo.X.lN N)) h Li))) (ZF N p)
  place : ∀ (h Li : ℕ), h ≤ kk (Algo.X.lN N) → Li ≤ Algo.X.lN N + 1 →
    ∀ (i : Fin (2 ^ hcL (Algo.X.lN N) h)) (d : Fin 3) (x : ℕ),
    x < DW (Algo.X.lN N) h (LrX p) (LcX p) (Lch (plan (Algo.X.lN N)) h Li) →
    (Gen.Level.CWg.callGR (CWgO.ofN (InvG.ISz.of (plan (Algo.X.lN N)) h (LrX p) (LcX p) Li
        (ScX (plan (Algo.X.lN N)) h (LrX p) (LcX p) (Lch (plan (Algo.X.lN N)) h Li))).cw)
      (InvG.ISz.of (plan (Algo.X.lN N)) h (LrX p) (LcX p) Li
        (ScX (plan (Algo.X.lN N)) h (LrX p) (LcX p) (Lch (plan (Algo.X.lN N)) h Li))).nRc
      (InvG.ISz.of (plan (Algo.X.lN N)) h (LrX p) (LcX p) Li
        (ScX (plan (Algo.X.lN N)) h (LrX p) (LcX p) (Lch (plan (Algo.X.lN N)) h Li))).Lin0
      (rkI h (LrX p) (LcX p) Li).roV (plIX N h).eIn d x).cost +
    ((rkI h (LrX p) (LcX p) Li).chPl i
      (Gen.Level.CWg.callGR (CWgO.ofN (InvG.ISz.of (plan (Algo.X.lN N)) h (LrX p) (LcX p) Li
        (ScX (plan (Algo.X.lN N)) h (LrX p) (LcX p) (Lch (plan (Algo.X.lN N)) h Li))).cw)
      (InvG.ISz.of (plan (Algo.X.lN N)) h (LrX p) (LcX p) Li
        (ScX (plan (Algo.X.lN N)) h (LrX p) (LcX p) (Lch (plan (Algo.X.lN N)) h Li))).nRc
      (InvG.ISz.of (plan (Algo.X.lN N)) h (LrX p) (LcX p) Li
        (ScX (plan (Algo.X.lN N)) h (LrX p) (LcX p) (Lch (plan (Algo.X.lN N)) h Li))).Lin0
      (rkI h (LrX p) (LcX p) Li).roV (plIX N h).eIn d x).val).cost ≤ cr
  invA : ∀ (h L : ℕ), h ≤ kk (Algo.X.lN N) → L ≤ Algo.X.lN N + 1 →
    AIX (Algo.X.lN N) (GF N p) (Plan.cAt (Algo.X.lN N) (ZF N p)) cR
      (Plan.cAt (Algo.X.lN N) (ZF N p)) (ZF N p) h (LrX p) (LcX p) L ≤ QAi * 2 ^ L
  invN : ∀ (h L : ℕ), h ≤ kk (Algo.X.lN N) → L ≤ Algo.X.lN N + 1 →
    nIX (Algo.X.lN N) (GF N p) (Plan.cAt (Algo.X.lN N) (ZF N p))
      (Plan.cAt (Algo.X.lN N) (ZF N p)) (ZF N p) h (LrX p) (LcX p) L ≤ Qni * 2 ^ L
  invS : ∀ (h L : ℕ), h ≤ kk (Algo.X.lN N) → L ≤ Algo.X.lN N + 1 →
    InvG.sizeI (InvG.ISz.of (plan (Algo.X.lN N)) h (LrX p) (LcX p) L
      (ScX (plan (Algo.X.lN N)) h (LrX p) (LcX p) (Lch (plan (Algo.X.lN N)) h L))) (ZF N p) ≤
      QSi * 2 ^ L

end Bounds

section Main

variable {rkI : ℕ → ℕ → ℕ → ℕ → InvG.IRk}

lemma QAleaf_mono (N p : ℕ) {a b : ℕ} (h : a ≤ b) : QAleaf N p a ≤ QAleaf N p b := by
  unfold QAleaf; gcongr

/-- **The bounds of the description of the root call** at the public data. -/
theorem callGX_bounds (N p : ℕ) (o : Algo.Out N) {cR cr QAi Qni QSi : ℕ}
    (H : InvHyp N p rkI cR cr QAi Qni QSi) :
    CallRec.CostLED (ZF N p) (DW (Algo.X.lN N) (kk (Algo.X.lN N) + 1) (LrX p) (LcX p) 0)
        (callGX (RX N) rkI (plIX N) N p (famX p (annLX (RX N) N p o).val))
        (AcX N p QAi Qni cr) (ncX N p Qni) ∧
      CallRec.SizeLED (ZF N p) (DW (Algo.X.lN N) (kk (Algo.X.lN N) + 1) (LrX p) (LcX p) 0)
        (callGX (RX N) rkI (plIX N) N p (famX p (annLX (RX N) N p o).val)) (SzX N p QSi) ∧
      CallRec.ShapeOKD (ZF N p) (DW (Algo.X.lN N) (kk (Algo.X.lN N) + 1) (LrX p) (LcX p) 0)
        (callGX (RX N) rkI (plIX N) N p (famX p (annLX (RX N) N p o).val)) := by
  have hl : 4095 ≤ Algo.X.lN N := Algo.hlN N
  have hT := Plan.top_eq_kk (l := Algo.X.lN N) hl
  have hlin := lin_le_ZF N p
  have hroot := famCostOK_root (N := N) p (annLX (RX N) N p o).val (Z := ZF N p)
    (G := GF N p) (by omega) (by unfold GF; simp [Groot])
  have hC : CallRec.CostLED (ZF N p) _ _ _ _ := callGX_costLED_full N p
    (annLX (RX N) N p o).val (RX_OK N) H.ok (plIX_OK N) (Z := ZF N p)
    (c := Plan.cAt (Algo.X.lN N) (ZF N p)) (cR := cR) (cD := Plan.cAt (Algo.X.lN N) (ZF N p))
    (cr := cr) (G := GF N p) hroot (GF_step N p)
    (fun h hh => Plan.planR_costAt hl (Zpl_le_ZF N p) (by rw [hT]; exact hh))
    (fun h hh => Plan.planR_LinR_cost hl (Zpl_le_ZF N p) (by rw [hT]; omega))
    (fun h hh => lt_ZF_of_ZX (Crude.cellN_lt_ZX (l := Algo.X.lN N) hl (kOf p + 1) (by omega)))
    (fun h hh => lt_ZF_of_ZX (Crude.bankN_lt_ZX (l := Algo.X.lN N) hl (kOf p + 1) hh))
    (fun h Li hh hLi => by have := Crude.Lin_le (l := Algo.X.lN N) hl (h + 1); omega)
    (fun Li hLi => by omega) (fun Li hLi => lfZ_X N p Li hLi) H.cost
    (fun h hh => plIX_cost N p h hh) H.fit H.place
  have hA := CallRec.Acall_poly hl
    (fun Lr Lc Li => PrgLeaf.leafA 7 (bexp (Algo.X.lN N)) (gridExp (Algo.X.lN N))
      (KL (Algo.X.lN N)) Lr Lc Li (plan (Algo.X.lN N)).ah (plan (Algo.X.lN N)).al (ZF N p)
      (GF N p 0 + 1))
    (fun Lr Lc Li => PrgLeaf.leafN (bexp (Algo.X.lN N)) (gridExp (Algo.X.lN N))
      (KL (Algo.X.lN N)) Lr Lc Li (plan (Algo.X.lN N)).ah (plan (Algo.X.lN N)).al)
    (fun h Lr Lc Li => AIX (Algo.X.lN N) (GF N p) (Plan.cAt (Algo.X.lN N) (ZF N p)) cR
      (Plan.cAt (Algo.X.lN N) (ZF N p)) (ZF N p) h Lr Lc Li)
    (fun h Lr Lc Li => nIX (Algo.X.lN N) (GF N p) (Plan.cAt (Algo.X.lN N) (ZF N p))
      (Plan.cAt (Algo.X.lN N) (ZF N p)) (ZF N p) h Lr Lc Li)
    (LrX p) (LcX p) (QAX N p QAi) (QnX N p Qni) cr
    (fun h L hh hL => (H.invA h L hh hL).trans (Nat.mul_le_mul_right _ (by unfold QAX; omega)))
    (fun L hL => (leafA_le_X N p L (GF N p 0 + 1)).trans (Nat.mul_le_mul_right _
      ((QAleaf_mono N p (Nat.add_le_add_right (GF_le N p 0) 1)).trans (by unfold QAX; omega))))
    (fun h L hh hL => (H.invN h L hh hL).trans (Nat.mul_le_mul_right _ (by unfold QnX; omega)))
    (fun L hL => (leafN_le_X N p L).trans (Nat.mul_le_mul_right _ (by unfold QnX; omega)))
  have hn := CallRec.ncall_poly hl
    (fun Lr Lc Li => PrgLeaf.leafN (bexp (Algo.X.lN N)) (gridExp (Algo.X.lN N))
      (KL (Algo.X.lN N)) Lr Lc Li (plan (Algo.X.lN N)).ah (plan (Algo.X.lN N)).al)
    (fun h Lr Lc Li => nIX (Algo.X.lN N) (GF N p) (Plan.cAt (Algo.X.lN N) (ZF N p))
      (Plan.cAt (Algo.X.lN N) (ZF N p)) (ZF N p) h Lr Lc Li)
    (LrX p) (LcX p) (QnX N p Qni)
    (fun h L hh hL => (H.invN h L hh hL).trans (Nat.mul_le_mul_right _ (by unfold QnX; omega)))
    (fun L hL => (leafN_le_X N p L).trans (Nat.mul_le_mul_right _ (by unfold QnX; omega)))
  have hSz := CallRec.Scall_poly hl
    (fun Lr Lc Li => PrgLeaf.leafSize (bexp (Algo.X.lN N)) (gridExp (Algo.X.lN N))
      (KL (Algo.X.lN N)) Lr Lc Li (plan (Algo.X.lN N)).ah (plan (Algo.X.lN N)).al (ZF N p))
    (fun h Lr Lc Li => InvG.sizeI (InvG.ISz.of (plan (Algo.X.lN N)) h Lr Lc Li
      (ScX (plan (Algo.X.lN N)) h Lr Lc (Lch (plan (Algo.X.lN N)) h Li))) (ZF N p))
    (LrX p) (LcX p) (QSX N p QSi)
    (fun h L hh hL => (H.invS h L hh hL).trans (Nat.mul_le_mul_right _ (by unfold QSX; omega)))
    (fun L hL => (leafSize_le_X N p L).trans (Nat.mul_le_mul_right _ (by unfold QSX; omega)))
  refine ⟨hC.mono ?_ ?_, (callGX_sizeLED N p o (RX_OK N) H.ok (plIX_OK N)
    (fun Li hLi => lfZ_X N p Li hLi)).mono ?_,
    callGX_shapeOKD N p o (RX_OK N) H.ok (plIX_OK N) (ZF N p)⟩
  · unfold AcX ncX; exact hA
  · unfold ncX; exact hn
  · unfold SzX; exact hSz

/-- **The cost of the emitted description at the public data.** -/
theorem genX_cost_le (N p : ℕ) (o : Algo.Out N) {cR cr QAi Qni QSi : ℕ}
    (H : InvHyp N p rkI cR cr QAi Qni QSi) :
    (genX (RX N) rkI (plIX N) N p o).cost ≤ ECX N p QAi Qni QSi cr := by
  obtain ⟨hC, hS, hSh⟩ := callGX_bounds N p o H
  have hl : 4095 ≤ Algo.X.lN N := Algo.hlN N
  have hann := annLX_cost_le (RX N) N p o (B := Bann N p) (fun j => annX_cost_le N p o j)
  have he := emitX_cost_le (R := RX N) (rkI := rkI) (plI := plIX N) N p
    (annLX (RX N) N p o).val (Z := ZF N p) (cf := cfX N p)
    (lt_ZF_of_ZX (Crude.selN_sz_lt_ZX N p)) (lt_ZF_of_ZX (Crude.selN_sum_lt_ZX N p))
    (fun a b i j ha hb hi hj => rootFR_cost_le_cfX N p o a b i j ha hb hi hj) hC hS hSh
  have e : (genX (RX N) rkI (plIX N) N p o).cost =
      (annLX (RX N) N p o).cost + (emitX (RX N) rkI (plIX N) N p (annLX (RX N) N p o).val).cost :=
    cost_bind _ _
  rw [e]
  unfold ECX
  exact Nat.add_le_add hann he

/-- **The size of the emitted description at the public data.** -/
theorem genX_size_le (N p : ℕ) (o : Algo.Out N) {cR cr QAi Qni QSi : ℕ}
    (H : InvHyp N p rkI cR cr QAi Qni QSi) :
    Prg.size LRule.sem (genX (RX N) rkI (plIX N) N p o).val ≤ ESX N p QSi := by
  obtain ⟨-, hS, -⟩ := callGX_bounds N p o H
  have h := emitX_size_le (R := RX N) (rkI := rkI) (plI := plIX N) N p
    (annLX (RX N) N p o).val (Z := ZF N p) (lt_ZF_of_ZX (Crude.selN_sum_lt_ZX N p)) hS
  rw [show (genX (RX N) rkI (plIX N) N p o).val =
    (emitX (RX N) rkI (plIX N) N p (annLX (RX N) N p o).val).val from val_bind _ _]
  exact h

/-- **The work of the controller on the emitted description at the public data.** -/
theorem genX_work_le (wc N p : ℕ) (o : Algo.Out N) {cR cr QAi Qni QSi : ℕ}
    (H : InvHyp N p rkI cR cr QAi Qni QSi) :
    Prg.work LRule.sem wc (genX (RX N) rkI (plIX N) N p o).val ≤ EWX wc N p QSi := by
  obtain ⟨-, hS, hSh⟩ := callGX_bounds N p o H
  have h := emitX_work_le (R := RX N) (rkI := rkI) (plI := plIX N) wc N p
    (annLX (RX N) N p o).val (Z := ZF N p) (lt_ZF_of_ZX (Crude.selN_sum_lt_ZX N p)) hS hSh
  rw [show (genX (RX N) rkI (plIX N) N p o).val =
    (emitX (RX N) rkI (plIX N) N p (annLX (RX N) N p o).val).val from val_bind _ _]
  exact h

end Main

end GX

end Gen

end Graded
