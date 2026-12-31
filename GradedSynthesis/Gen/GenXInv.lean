import GradedSynthesis.Gen.GenXBound
import GradedSynthesis.Gen.InvCostI

/-!
# The cost of the description of the root call with the invocations (Theorem 2.2)

`GX.callGX_costLED` bounds the cost of the description of the root call from a cost bound of the
invocation generators on families with the cost invariant `GX.FamCostOK`. Here this hypothesis is
discharged by the cost of the invocation descriptions (`InvG.invR_costLED`): the seed tables and
the correction table of an invocation read the family of its call (`Dsc.idsOf_sd_cost_le`,
`Dsc.idsOf_Qt_cost_le`), whose evaluations cost at most `G (h + 1)` by the invariant.

* `cTX`, `cQX`: the cost bounds of the seed tables and of the correction table at height `h + 1`;
* `AIX`, `nIX`: the fixed cost and the number of numbering evaluations of an invocation;
* **`callGX_costLED_full`**: the cost bound `Acall`/`ncall` of the description of the root call
  on the ranks of its wires, from per-call cost bounds of the counted public data (`cR` for the
  ranks, `c` and `cD` for the plan data), the size conditions `InvG.IFit` and the placements of
  the child calls (`cr`).
-/

namespace Graded

namespace Gen

open Exec Graded.Level Graded.Level.Pub Graded.Depth Graded.Upper Graded.Round

namespace GX

/-- The cost bound of an entry of the seed tables of an invocation at height `h + 1`. -/
noncomputable def cTX (l : ℕ) (G : ℕ → ℕ) (c Z h Li : ℕ) : ℕ :=
  G (h + 1) + c + (Li + (plan l).Lin (h + 1) + 6) * cB Z + 1

/-- The cost bound of the correction table of an invocation at height `h + 1`. -/
noncomputable def cQX (l : ℕ) (G : ℕ → ℕ) (c Z h Lr Lc Li : ℕ) : ℕ :=
  Dsc.QItabB Lr Lc Li (hcL l h) ((plan l).gI h)
    (((plan l).sp h).Rb * (plan l).wid h + ((plan l).sp h).Rb * (plan l).wid h)
    (8 * cB Z + Dsc.bankB ((plan l).sp h).M (Supply.nEv ((plan l).sp h).q (Hn l h))
      ((plan l).sp h).q c (Dsc.supDB c (G (h + 1)) (cB Z) (Hn l h) ((plan l).wid h)) (cB Z))
    c (cB Z)

/-- The fixed cost of the description of an invocation at height `h + 1`. -/
noncomputable def AIX (l : ℕ) (G : ℕ → ℕ) (c cR cD Z h Lr Lc Li : ℕ) : ℕ :=
  InvG.invA (InvG.ISz.of (plan l) h Lr Lc Li (ScX (plan l) h Lr Lc (Lch (plan l) h Li))) Z cR cD
    (cTX l G c Z h Li) (cQX l G c Z h Lr Lc Li)

/-- The number of numbering evaluations of the description of an invocation at height `h + 1`. -/
noncomputable def nIX (l : ℕ) (G : ℕ → ℕ) (c cD Z h Lr Lc Li : ℕ) : ℕ :=
  InvG.invN (InvG.ISz.of (plan l) h Lr Lc Li (ScX (plan l) h Lr Lc (Lch (plan l) h Li))) Z cD
    (cTX l G c Z h Li) (cQX l G c Z h Lr Lc Li)

variable {R : Dsc.PlanR} {rkI : ℕ → ℕ → ℕ → ℕ → InvG.IRk} {plI : ℕ → InvG.IPl}

/-- **The cost of the description of the root call**, with the invocations. -/
theorem callGX_costLED_full (N p : ℕ) (A : ATrN N × List (ATrN N))
    (hR : R.OK (plan (Algo.X.lN N)))
    (hrk : ∀ (h : ℕ) (hh : h ≤ kk (Algo.X.lN N)) (Lr Lc Li : ℕ),
      (rkI h Lr Lc Li).OK (plan (Algo.X.lN N)) (Algo.hlN N) h hh Lr Lc Li
        (ScX (plan (Algo.X.lN N)) h Lr Lc (Lch (plan (Algo.X.lN N)) h Li)))
    (hpl : ∀ (h : ℕ) (hT : h ≤ (plan (Algo.X.lN N)).top), (plI h).OK (plan (Algo.X.lN N)) h hT)
    {Z c cR cD cr : ℕ} {G : ℕ → ℕ}
    (hfam : FamCostOK (walshFam (Algo.X.lN N)) ((kOf p + 1) - (kOf p + 1) / 2)
      ((kOf p + 1) / 2) G (kk (Algo.X.lN N) + 1) ((kOf p + 1) - (kOf p + 1) / 2)
      ((kOf p + 1) / 2) 0 (famX p A))
    (hG : ∀ h Li, h ≤ kk (Algo.X.lN N) → Li ≤ Algo.X.lN N + 1 →
      G (h + 1) + Dsc.childB Li ((plan (Algo.X.lN N)).Lin (h + 1)) (hcL (Algo.X.lN N) h)
        (hcL (Algo.X.lN N) h + jcL (Algo.X.lN N) h) c (cB Z) ≤ G h)
    (hC : ∀ h, h ≤ kk (Algo.X.lN N) → R.CostAt (plan (Algo.X.lN N)) c h)
    (hC1 : ∀ h, h ≤ kk (Algo.X.lN N) → (R.LinR (h + 1)).cost ≤ c)
    (hZc : ∀ h, h ≤ kk (Algo.X.lN N) → Dsc.cellN (plan (Algo.X.lN N)) h < 2 ^ Z)
    (hZb : ∀ h, h ≤ kk (Algo.X.lN N) → Dsc.bankN (plan (Algo.X.lN N)) h < 2 ^ Z)
    (hL : ∀ h Li, h ≤ kk (Algo.X.lN N) → Li ≤ Algo.X.lN N + 1 →
      Li + (plan (Algo.X.lN N)).Lin (h + 1) + 1 < Z)
    (hLZ : ∀ Li, Li ≤ Algo.X.lN N + 1 → (kOf p + 1) + Li + 1 < Z)
    (hLfZ : ∀ Li, Li ≤ Algo.X.lN N + 1 →
      PrgLeaf.LfZ 7 (bexp (Algo.X.lN N)) (gridExp (Algo.X.lN N)) (KL (Algo.X.lN N))
        ((kOf p + 1) - (kOf p + 1) / 2) ((kOf p + 1) / 2) Li (plan (Algo.X.lN N)).ah
        (plan (Algo.X.lN N)).al Z)
    (hRc : ∀ (h : ℕ) (Li : ℕ), h ≤ kk (Algo.X.lN N) → Li ≤ Algo.X.lN N + 1 →
      (rkI h ((kOf p + 1) - (kOf p + 1) / 2) ((kOf p + 1) / 2) Li).Cost (plan (Algo.X.lN N)) h
        ((kOf p + 1) - (kOf p + 1) / 2) ((kOf p + 1) / 2) Li
        (ScX (plan (Algo.X.lN N)) h ((kOf p + 1) - (kOf p + 1) / 2) ((kOf p + 1) / 2)
          (Lch (plan (Algo.X.lN N)) h Li)) cR)
    (hDc : ∀ h, h ≤ kk (Algo.X.lN N) → (plI h).Cost (plan (Algo.X.lN N)) h cD)
    (hfit : ∀ (h : ℕ) (Li : ℕ), h ≤ kk (Algo.X.lN N) → Li ≤ Algo.X.lN N + 1 →
      InvG.IFit (InvG.ISz.of (plan (Algo.X.lN N)) h ((kOf p + 1) - (kOf p + 1) / 2)
        ((kOf p + 1) / 2) Li (ScX (plan (Algo.X.lN N)) h ((kOf p + 1) - (kOf p + 1) / 2)
          ((kOf p + 1) / 2) (Lch (plan (Algo.X.lN N)) h Li))) Z)
    (hcr : ∀ (h : ℕ) (Li : ℕ), h ≤ kk (Algo.X.lN N) → Li ≤ Algo.X.lN N + 1 →
      ∀ (i : Fin (2 ^ hcL (Algo.X.lN N) h)) (d : Fin 3) (x : ℕ),
      x < DW (Algo.X.lN N) h ((kOf p + 1) - (kOf p + 1) / 2) ((kOf p + 1) / 2)
        (Lch (plan (Algo.X.lN N)) h Li) →
      (Gen.Level.CWg.callGR (CWgO.ofN (InvG.ISz.of (plan (Algo.X.lN N)) h
          ((kOf p + 1) - (kOf p + 1) / 2) ((kOf p + 1) / 2) Li
          (ScX (plan (Algo.X.lN N)) h ((kOf p + 1) - (kOf p + 1) / 2) ((kOf p + 1) / 2)
            (Lch (plan (Algo.X.lN N)) h Li))).cw)
        (InvG.ISz.of (plan (Algo.X.lN N)) h ((kOf p + 1) - (kOf p + 1) / 2) ((kOf p + 1) / 2) Li
          (ScX (plan (Algo.X.lN N)) h ((kOf p + 1) - (kOf p + 1) / 2) ((kOf p + 1) / 2)
            (Lch (plan (Algo.X.lN N)) h Li))).nRc
        (InvG.ISz.of (plan (Algo.X.lN N)) h ((kOf p + 1) - (kOf p + 1) / 2) ((kOf p + 1) / 2) Li
          (ScX (plan (Algo.X.lN N)) h ((kOf p + 1) - (kOf p + 1) / 2) ((kOf p + 1) / 2)
            (Lch (plan (Algo.X.lN N)) h Li))).Lin0
        (rkI h ((kOf p + 1) - (kOf p + 1) / 2) ((kOf p + 1) / 2) Li).roV (plI h).eIn d x).cost +
      ((rkI h ((kOf p + 1) - (kOf p + 1) / 2) ((kOf p + 1) / 2) Li).chPl i
        (Gen.Level.CWg.callGR (CWgO.ofN (InvG.ISz.of (plan (Algo.X.lN N)) h
          ((kOf p + 1) - (kOf p + 1) / 2) ((kOf p + 1) / 2) Li
          (ScX (plan (Algo.X.lN N)) h ((kOf p + 1) - (kOf p + 1) / 2) ((kOf p + 1) / 2)
            (Lch (plan (Algo.X.lN N)) h Li))).cw)
        (InvG.ISz.of (plan (Algo.X.lN N)) h ((kOf p + 1) - (kOf p + 1) / 2) ((kOf p + 1) / 2) Li
          (ScX (plan (Algo.X.lN N)) h ((kOf p + 1) - (kOf p + 1) / 2) ((kOf p + 1) / 2)
            (Lch (plan (Algo.X.lN N)) h Li))).nRc
        (InvG.ISz.of (plan (Algo.X.lN N)) h ((kOf p + 1) - (kOf p + 1) / 2) ((kOf p + 1) / 2) Li
          (ScX (plan (Algo.X.lN N)) h ((kOf p + 1) - (kOf p + 1) / 2) ((kOf p + 1) / 2)
            (Lch (plan (Algo.X.lN N)) h Li))).Lin0
        (rkI h ((kOf p + 1) - (kOf p + 1) / 2) ((kOf p + 1) / 2) Li).roV (plI h).eIn d
          x).val).cost ≤ cr) :
    CallRec.CostLED Z (DW (Algo.X.lN N) (kk (Algo.X.lN N) + 1) ((kOf p + 1) - (kOf p + 1) / 2)
        ((kOf p + 1) / 2) 0)
      (callGX R rkI plI N p (famX p A))
      (CallRec.Acall (plan (Algo.X.lN N))
        (fun Lr Lc Li => PrgLeaf.leafA 7 (bexp (Algo.X.lN N)) (gridExp (Algo.X.lN N))
          (KL (Algo.X.lN N)) Lr Lc Li (plan (Algo.X.lN N)).ah (plan (Algo.X.lN N)).al Z (G 0 + 1))
        (fun Lr Lc Li => PrgLeaf.leafN (bexp (Algo.X.lN N)) (gridExp (Algo.X.lN N))
          (KL (Algo.X.lN N)) Lr Lc Li (plan (Algo.X.lN N)).ah (plan (Algo.X.lN N)).al)
        (fun h Lr Lc Li => AIX (Algo.X.lN N) G c cR cD Z h Lr Lc Li)
        (fun h Lr Lc Li => nIX (Algo.X.lN N) G c cD Z h Lr Lc Li) cr
        (kk (Algo.X.lN N) + 1) ((kOf p + 1) - (kOf p + 1) / 2) ((kOf p + 1) / 2) 0)
      (CallRec.ncall (plan (Algo.X.lN N))
        (fun Lr Lc Li => PrgLeaf.leafN (bexp (Algo.X.lN N)) (gridExp (Algo.X.lN N))
          (KL (Algo.X.lN N)) Lr Lc Li (plan (Algo.X.lN N)).ah (plan (Algo.X.lN N)).al)
        (fun h Lr Lc Li => nIX (Algo.X.lN N) G c cD Z h Lr Lc Li)
        (kk (Algo.X.lN N) + 1) ((kOf p + 1) - (kOf p + 1) / 2) ((kOf p + 1) / 2) 0) := by
  refine callGX_costLED N p A hR _ _ hfam hG hC hC1 hZc hL hLfZ ?_
  intro h Lr Lc Li d chG Ac nc hd hch
  obtain ⟨e1, e2, hh1, hLi, hcost⟩ := hd
  subst e1 e2
  have hh : h ≤ kk (Algo.X.lN N) := by omega
  have hT : h ≤ (plan (Algo.X.lN N)).top := hh.trans (RtSel.top_plan (Algo.hlN N))
  have hLi' : Li ≤ Algo.X.lN N + 1 := hLi ▸ CallRec.unL_le (Algo.hlN N) (Nat.sub_le _ _)
  have hZ1 : 1 ≤ Z := by have := hLZ Li hLi'; omega
  have h2Z : (2 : ℕ) ≤ 2 ^ Z := by
    calc 2 = 2 ^ 1 := rfl
      _ ≤ 2 ^ Z := Nat.pow_le_pow_right (by norm_num) hZ1
  exact InvG.invR_costLED (plan (Algo.X.lN N)) (Algo.hlN N) h hh hT _ _ Li _
    (hrk h hh _ _ Li) (hpl h hT) (hRc h Li hh hLi') (hDc h hh)
    (fun i a l' b k hi ha hl' hb _ => Dsc.idsOf_sd_cost_le (walshFam (Algo.X.lN N)) hR h _ _ Li
      d i a l' b k (hC1 h hh) (hL h Li hh hLi') hb (by omega)
      (fun i' v' hi' hv' => hcost a l' i' v' ha hl' hi' hv'))
    (Dsc.idsOf_Qt_cost_le (walshFam (Algo.X.lN N)) hR h _ _ Li d (hC h hh) (hZb h hh)
      (by have := hLZ Li hLi'; omega)
      (fun r cc i v hr hc hi hv => hcost r cc i v hr hc hi hv))
    (hfit h Li hh hLi') (hcr h Li hh hLi') chG hch

end GX

end Gen

end Graded
