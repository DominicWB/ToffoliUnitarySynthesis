import GradedSynthesis.Gen.GenXCost
import GradedSynthesis.Gen.PrgLeafDom
import GradedSynthesis.Gen.InvDom

/-!
# The bounds of the description of the root call (Theorem 2.2)

The description of the root call `GX.callGX` is the recursion `CallX.genCallX` over the plan of
the schedule, on the family of the root call `GX.famX`. On the ranks of the wires of the calls
(`D h Lr Lc Li`, the number of wires of the call at height `h`, `CallRec.CostLED`):

* **`callGX_costLED`**: the cost bound `Acall`/`ncall` of the recursion, from the cost bounds of the
  leaf-level calls (`PrgLeaf.costLED_leafCR_leafC`, with the cost of the leaf data bounded by the
  invariant `GX.FamCostOK` of the families) and of the invocations (a hypothesis on families with
  the invariant);
* **`callGX_sizeLED`**: the size bound `Scall`, from the sizes of the leaf-level calls and of the
  invocations (`InvG.invR_sizeLED_I`);
* **`callGX_shapeOKD`**: no repetition node and all wires below `2^Z` (`InvG.invR_shapeOKD`);
* **`emitX_cost_le`**, **`emitX_size_le`**, **`emitX_work_le`**: the cost of the emission of the
  returned description from the annotated programs, its size and the work of the controller on
  it, from the bounds of the description of the root call and of the root matrices.
-/

namespace Graded

namespace Gen

open Exec Graded.Level Graded.Level.Pub Graded.Depth Graded.Upper Graded.Round

namespace GX

/-- The number of wires of the call at height `h` with the label widths `Lr`, `Lc`, `Li`. -/
noncomputable abbrev DW (l : ℕ) (h Lr Lc Li : ℕ) : ℕ :=
  Rk.card ((plan l).CW h Lr Lc Li (ScX (plan l) h Lr Lc Li))

section Cost

variable {R : Dsc.PlanR} {rkI : ℕ → ℕ → ℕ → ℕ → InvG.IRk} {plI : ℕ → InvG.IPl}

/-- **The cost of the description of the root call** on the ranks of its wires. -/
theorem callGX_costLED (N p : ℕ) (A : ATrN N × List (ATrN N))
    (hR : R.OK (plan (Algo.X.lN N))) {Z c cr : ℕ} {G : ℕ → ℕ} (AI nI : ℕ → ℕ → ℕ → ℕ → ℕ)
    (hfam : FamCostOK (walshFam (Algo.X.lN N)) ((kOf p + 1) - (kOf p + 1) / 2)
      ((kOf p + 1) / 2) G (kk (Algo.X.lN N) + 1) ((kOf p + 1) - (kOf p + 1) / 2)
      ((kOf p + 1) / 2) 0 (famX p A))
    (hG : ∀ h Li, h ≤ kk (Algo.X.lN N) → Li ≤ Algo.X.lN N + 1 →
      G (h + 1) + Dsc.childB Li ((plan (Algo.X.lN N)).Lin (h + 1)) (hcL (Algo.X.lN N) h)
        (hcL (Algo.X.lN N) h + jcL (Algo.X.lN N) h) c (cB Z) ≤ G h)
    (hC : ∀ h, h ≤ kk (Algo.X.lN N) → R.CostAt (plan (Algo.X.lN N)) c h)
    (hC1 : ∀ h, h ≤ kk (Algo.X.lN N) → (R.LinR (h + 1)).cost ≤ c)
    (hZc : ∀ h, h ≤ kk (Algo.X.lN N) → Dsc.cellN (plan (Algo.X.lN N)) h < 2 ^ Z)
    (hL : ∀ h Li, h ≤ kk (Algo.X.lN N) → Li ≤ Algo.X.lN N + 1 →
      Li + (plan (Algo.X.lN N)).Lin (h + 1) + 1 < Z)
    (hLfZ : ∀ Li, Li ≤ Algo.X.lN N + 1 →
      PrgLeaf.LfZ 7 (bexp (Algo.X.lN N)) (gridExp (Algo.X.lN N)) (KL (Algo.X.lN N))
        ((kOf p + 1) - (kOf p + 1) / 2) ((kOf p + 1) / 2) Li (plan (Algo.X.lN N)).ah
        (plan (Algo.X.lN N)).al Z)
    (hinv : ∀ h Lr Lc Li (d : FamN N (h + 1)) (chG : Fin (2 ^ hcL (Algo.X.lN N) h) → CallRec.NGen)
      (Ac nc : ℕ),
      FamCostOK (walshFam (Algo.X.lN N)) ((kOf p + 1) - (kOf p + 1) / 2) ((kOf p + 1) / 2) G
        (h + 1) Lr Lc Li d →
      (∀ i, CallRec.CostLED Z (DW (Algo.X.lN N) h Lr Lc (Lch (plan (Algo.X.lN N)) h Li))
        (chG i) Ac nc) →
      CallRec.CostLED Z (DW (Algo.X.lN N) (h + 1) Lr Lc Li)
        (CallX.invGX (plan (Algo.X.lN N)) (FamN N) rkI plI
          (fun h Lr Lc Li d => Dsc.idsOf (walshFam (Algo.X.lN N)) R h Lr Lc Li d) h Lr Lc Li d
          chG)
        (AI h Lr Lc Li + 3 * 2 ^ hcL (Algo.X.lN N) h * (Ac + nc * cr))
        (nI h Lr Lc Li + 3 * 2 ^ hcL (Algo.X.lN N) h * nc)) :
    CallRec.CostLED Z (DW (Algo.X.lN N) (kk (Algo.X.lN N) + 1) ((kOf p + 1) - (kOf p + 1) / 2)
        ((kOf p + 1) / 2) 0)
      (callGX R rkI plI N p (famX p A))
      (CallRec.Acall (plan (Algo.X.lN N))
        (fun Lr Lc Li => PrgLeaf.leafA 7 (bexp (Algo.X.lN N)) (gridExp (Algo.X.lN N))
          (KL (Algo.X.lN N)) Lr Lc Li (plan (Algo.X.lN N)).ah (plan (Algo.X.lN N)).al Z (G 0 + 1))
        (fun Lr Lc Li => PrgLeaf.leafN (bexp (Algo.X.lN N)) (gridExp (Algo.X.lN N))
          (KL (Algo.X.lN N)) Lr Lc Li (plan (Algo.X.lN N)).ah (plan (Algo.X.lN N)).al)
        AI nI cr (kk (Algo.X.lN N) + 1) ((kOf p + 1) - (kOf p + 1) / 2) ((kOf p + 1) / 2) 0)
      (CallRec.ncall (plan (Algo.X.lN N))
        (fun Lr Lc Li => PrgLeaf.leafN (bexp (Algo.X.lN N)) (gridExp (Algo.X.lN N))
          (KL (Algo.X.lN N)) Lr Lc Li (plan (Algo.X.lN N)).ah (plan (Algo.X.lN N)).al)
        nI (kk (Algo.X.lN N) + 1) ((kOf p + 1) - (kOf p + 1) / 2) ((kOf p + 1) / 2) 0) := by
  refine CallRec.costLED_genCall_inv (plan (Algo.X.lN N)) (FamN N) _ _
    (Dsc.childF (walshFam (Algo.X.lN N)) R) (DW (Algo.X.lN N)) Z _ _ AI nI cr
    (FamCostOK (walshFam (Algo.X.lN N)) ((kOf p + 1) - (kOf p + 1) / 2) ((kOf p + 1) / 2) G)
    (fun h Lr Lc Li d i hd => famCostOK_child (walshFam (Algo.X.lN N)) (Algo.hlN N) hR hG hC hC1
      hZc hL h Lr Lc Li d i hd)
    (fun Lr Lc Li d hd => ?_) hinv (kk (Algo.X.lN N) + 1) _ _ 0 (famX p A) hfam
  obtain ⟨e1, e2, -, hLi, hcost⟩ := hd
  subst e1 e2
  have hLi' : Li ≤ Algo.X.lN N + 1 := hLi ▸ CallRec.unL_le (Algo.hlN N) (Nat.sub_le _ _)
  exact PrgLeaf.costLED_leafCR_leafC (plan (Algo.X.lN N)) (hLfZ Li hLi') _ (G 0 + 1)
    (fun a b c' ad k ha hb hc hd _ => by
      rw [Dsc.leafDR_cost]
      exact Nat.add_le_add_right (hcost a b c' ad ha hb hc hd) 1)

end Cost

section Shape

variable {R : Dsc.PlanR} {rkI : ℕ → ℕ → ℕ → ℕ → InvG.IRk} {plI : ℕ → InvG.IPl}

/-- **The representation invariant of the families of the recursion**: at the height `h` the
label widths are the root's, the inner label width is `λ_{k+1-h}`, and the family computes the
programs of some description. -/
def FamRepOK (N : ℕ) (Lr Lc : ℕ) (h Lr' Lc' Li : ℕ) (d : FamN N h) : Prop :=
  Lr' = Lr ∧ Lc' = Lc ∧ h ≤ kk (Algo.X.lN N) + 1 ∧
    Li = unL (dLab (plan (Algo.X.lN N))) (kk (Algo.X.lN N)) 0 (kk (Algo.X.lN N) + 1 - h) ∧
    ∃ desc : (plan (Algo.X.lN N)).DescF (F := walshFam (Algo.X.lN N)) h Lr' Lc' Li,
      Dsc.Rep (walshFam (Algo.X.lN N)) (plan (Algo.X.lN N)) (Algo.hlN N) d desc

/-- The child families inherit the representation invariant. -/
theorem famRepOK_child (N : ℕ) (hR : R.OK (plan (Algo.X.lN N))) {Lr Lc : ℕ}
    (h Lr' Lc' Li : ℕ) (d : FamN N (h + 1)) (i : Fin (2 ^ hcL (Algo.X.lN N) h))
    (hd : FamRepOK N Lr Lc (h + 1) Lr' Lc' Li d) :
    FamRepOK N Lr Lc h Lr' Lc' (Lch (plan (Algo.X.lN N)) h Li)
      (Dsc.childF (walshFam (Algo.X.lN N)) R h Lr' Lc' Li d i) := by
  obtain ⟨e1, e2, hh, hLi, desc, hdesc⟩ := hd
  have hh' : h ≤ kk (Algo.X.lN N) := by omega
  refine ⟨e1, e2, by omega, ?_, _, Dsc.rep_childF (walshFam (Algo.X.lN N)) (Algo.hlN N) hR
    h Lr' Lc' Li d desc hdesc i⟩
  rw [unL_succ_level hh', hLi]

/-- The family of the root call has the representation invariant. -/
theorem famRepOK_root (N p : ℕ) (hR : R.OK (plan (Algo.X.lN N))) (o : Algo.Out N) :
    FamRepOK N ((kOf p + 1) - (kOf p + 1) / 2) ((kOf p + 1) / 2) (kk (Algo.X.lN N) + 1)
      ((kOf p + 1) - (kOf p + 1) / 2) ((kOf p + 1) / 2) 0 (famX p (annLX R N p o).val) :=
  ⟨rfl, rfl, le_rfl, by simp [unL], _, Dsc.rep_rootF (walshFam (Algo.X.lN N))
    (P := plan (Algo.X.lN N)) (Algo.hlN N) (kOf p + 1) (fun y => o (Block.progIdx y))
    (xsRX (annLX R N p o).val) (xsRX_spec N p hR o)⟩

/-- **The shape of the description of the root call**: no repetition node and all wires below
`2^Z`, for every numbering with values below `2^Z` on the ranks of the root call's wires. -/
theorem callGX_shapeOKD (N p : ℕ) (o : Algo.Out N) (hR : R.OK (plan (Algo.X.lN N)))
    (hrk : ∀ (h : ℕ) (hh : h ≤ kk (Algo.X.lN N)) (Lr Lc Li : ℕ),
      (rkI h Lr Lc Li).OK (plan (Algo.X.lN N)) (Algo.hlN N) h hh Lr Lc Li
        (ScX (plan (Algo.X.lN N)) h Lr Lc (Lch (plan (Algo.X.lN N)) h Li)))
    (hpl : ∀ (h : ℕ) (hT : h ≤ (plan (Algo.X.lN N)).top), (plI h).OK (plan (Algo.X.lN N)) h hT)
    (Z : ℕ) :
    CallRec.ShapeOKD Z (DW (Algo.X.lN N) (kk (Algo.X.lN N) + 1) ((kOf p + 1) - (kOf p + 1) / 2)
        ((kOf p + 1) / 2) 0)
      (callGX R rkI plI N p (famX p (annLX R N p o).val)) := by
  refine CallRec.shapeOKD_genCall_inv (plan (Algo.X.lN N)) (FamN N) _ _
    (Dsc.childF (walshFam (Algo.X.lN N)) R) (DW (Algo.X.lN N)) Z
    (FamRepOK N ((kOf p + 1) - (kOf p + 1) / 2) ((kOf p + 1) / 2))
    (fun h Lr Lc Li d i hd => famRepOK_child N hR h Lr Lc Li d i hd)
    (fun Lr Lc Li d _ => PrgLeaf.shapeOKD_leafCR_leafC (plan (Algo.X.lN N)) Z _)
    (fun h Lr Lc Li d chG hd hch => ?_) (kk (Algo.X.lN N) + 1) _ _ 0 _
    (famRepOK_root N p hR o)
  obtain ⟨-, -, hh, -, desc, hdesc⟩ := hd
  have hh' : h ≤ kk (Algo.X.lN N) := by omega
  have hT : h ≤ (plan (Algo.X.lN N)).top := hh'.trans (RtSel.top_plan (Algo.hlN N))
  exact InvG.invR_shapeOKD (plan (Algo.X.lN N)) (Algo.hlN N) h hh' hT Lr Lc Li _ desc
    (hrk h hh' Lr Lc Li) (hpl h hT)
    (Dsc.idsOf_OK (Algo.hlN N) hR h Lr Lc Li d desc hdesc) Z chG hch

/-- **The size of the description of the root call**: the bound `Scall` of the recursion with the
sizes of the leaf-level calls (`PrgLeaf.leafSize`) and of the invocations (`InvG.sizeI`). -/
theorem callGX_sizeLED (N p : ℕ) (o : Algo.Out N) (hR : R.OK (plan (Algo.X.lN N)))
    (hrk : ∀ (h : ℕ) (hh : h ≤ kk (Algo.X.lN N)) (Lr Lc Li : ℕ),
      (rkI h Lr Lc Li).OK (plan (Algo.X.lN N)) (Algo.hlN N) h hh Lr Lc Li
        (ScX (plan (Algo.X.lN N)) h Lr Lc (Lch (plan (Algo.X.lN N)) h Li)))
    (hpl : ∀ (h : ℕ) (hT : h ≤ (plan (Algo.X.lN N)).top), (plI h).OK (plan (Algo.X.lN N)) h hT)
    {Z : ℕ}
    (hLfZ : ∀ Li, Li ≤ Algo.X.lN N + 1 →
      PrgLeaf.LfZ 7 (bexp (Algo.X.lN N)) (gridExp (Algo.X.lN N)) (KL (Algo.X.lN N))
        ((kOf p + 1) - (kOf p + 1) / 2) ((kOf p + 1) / 2) Li (plan (Algo.X.lN N)).ah
        (plan (Algo.X.lN N)).al Z) :
    CallRec.SizeLED Z (DW (Algo.X.lN N) (kk (Algo.X.lN N) + 1) ((kOf p + 1) - (kOf p + 1) / 2)
        ((kOf p + 1) / 2) 0)
      (callGX R rkI plI N p (famX p (annLX R N p o).val))
      (CallRec.Scall (plan (Algo.X.lN N))
        (fun Lr Lc Li => PrgLeaf.leafSize (bexp (Algo.X.lN N)) (gridExp (Algo.X.lN N))
          (KL (Algo.X.lN N)) Lr Lc Li (plan (Algo.X.lN N)).ah (plan (Algo.X.lN N)).al Z)
        (fun h Lr Lc Li => InvG.sizeI (InvG.ISz.of (plan (Algo.X.lN N)) h Lr Lc Li
          (ScX (plan (Algo.X.lN N)) h Lr Lc (Lch (plan (Algo.X.lN N)) h Li))) Z)
        (kk (Algo.X.lN N) + 1) ((kOf p + 1) - (kOf p + 1) / 2) ((kOf p + 1) / 2) 0) := by
  refine CallRec.sizeLED_genCall_inv (plan (Algo.X.lN N)) (FamN N) _ _
    (Dsc.childF (walshFam (Algo.X.lN N)) R) (DW (Algo.X.lN N)) Z _ _
    (FamRepOK N ((kOf p + 1) - (kOf p + 1) / 2) ((kOf p + 1) / 2))
    (fun h Lr Lc Li d i hd => famRepOK_child N hR h Lr Lc Li d i hd)
    (fun Lr Lc Li d hd => ?_) (fun h Lr Lc Li d chG Sc hd hch => ?_) (kk (Algo.X.lN N) + 1)
    _ _ 0 _ (famRepOK_root N p hR o)
  · obtain ⟨e1, e2, -, hLi, -⟩ := hd
    subst e1 e2
    have hLi' : Li ≤ Algo.X.lN N + 1 := hLi ▸ CallRec.unL_le (Algo.hlN N) (Nat.sub_le _ _)
    exact PrgLeaf.sizeLED_leafCR_leafC (plan (Algo.X.lN N)) (hLfZ Li hLi') _
  · obtain ⟨-, -, hh, -, desc, hdesc⟩ := hd
    have hh' : h ≤ kk (Algo.X.lN N) := by omega
    have hT : h ≤ (plan (Algo.X.lN N)).top := hh'.trans (RtSel.top_plan (Algo.hlN N))
    exact InvG.invR_sizeLED_I (plan (Algo.X.lN N)) (Algo.hlN N) h hh' hT Lr Lc Li _ desc
      (hrk h hh' Lr Lc Li) (hpl h hT)
      (Dsc.idsOf_OK (Algo.hlN N) hR h Lr Lc Li d desc hdesc).Qt chG hch

end Shape

section Emit

variable {R : Dsc.PlanR} {rkI : ℕ → ℕ → ℕ → ℕ → InvG.IRk} {plI : ℕ → InvG.IPl}

/-- The sizes of the selection circuit at `N` and `p`. -/
noncomputable abbrev SelX (N p : ℕ) : Root.SelN := Root.SelN.of (qOf N) (kOf p)

/-- **The cost of the root matrices**: `Dsc.rootFR_cost_le` on the family of the root call. -/
theorem rootFR_famX_cost_le (N p : ℕ) (A : ATrN N × List (ATrN N))
    (hR : R.OK (plan (Algo.X.lN N))) {Z c cd : ℕ}
    (hC : R.CostAt (plan (Algo.X.lN N)) c (kk (Algo.X.lN N)))
    (hZ : Dsc.bankN (plan (Algo.X.lN N)) (kk (Algo.X.lN N)) < 2 ^ Z)
    (hd : ∀ r cc v, r < 2 ^ ((kOf p + 1) - (kOf p + 1) / 2) → cc < 2 ^ ((kOf p + 1) / 2) →
      v < 2 ^ (plan (Algo.X.lN N)).Lin (kk (Algo.X.lN N) + 1) → (famX p A r cc 0 v).cost ≤ cd)
    (r cc k k' : ℕ) (hr : r < 2 ^ ((kOf p + 1) - (kOf p + 1) / 2))
    (hc : cc < 2 ^ ((kOf p + 1) / 2)) (hk : k < (plan (Algo.X.lN N)).wid (kk (Algo.X.lN N) + 1))
    (hk' : k' < (plan (Algo.X.lN N)).wid (kk (Algo.X.lN N) + 1)) :
    (Dsc.rootFR (walshFam (Algo.X.lN N)) R (kk (Algo.X.lN N)) (famX p A) r cc k k').cost ≤
      3 * c + (hcL (Algo.X.lN N) (kk (Algo.X.lN N)) + 2) * cB Z + 4 * cB Z + c +
        (plan (Algo.X.lN N)).gI (kk (Algo.X.lN N)) * cB Z +
        Dsc.bankB ((plan (Algo.X.lN N)).sp (kk (Algo.X.lN N))).M
          (Supply.nEv ((plan (Algo.X.lN N)).sp (kk (Algo.X.lN N))).q
            (Hn (Algo.X.lN N) (kk (Algo.X.lN N))))
          ((plan (Algo.X.lN N)).sp (kk (Algo.X.lN N))).q c
          (Dsc.supDB c cd (cB Z) (Hn (Algo.X.lN N) (kk (Algo.X.lN N)))
            ((plan (Algo.X.lN N)).wid (kk (Algo.X.lN N))))
          (cB Z) :=
  Dsc.rootFR_cost_le (walshFam (Algo.X.lN N)) hR (kk (Algo.X.lN N)) (famX p A) r cc k k' hC hZ
    (fun v hv => hd r cc v hr hc hv) hk hk'

/-- **The cost of the emission of the returned description** from the annotated programs. -/
theorem emitX_cost_le (N p : ℕ) (A : ATrN N × List (ATrN N)) {Z cf Ac nc Sz : ℕ}
    (hZ : (SelX N p).rt.sz < 2 ^ Z)
    (hZ' : qOf N + 2 * concWork (Algo.X.lN N) + 3 * kOf p +
      Fintype.card (RtSel.TWRt (Algo.X.lN N) (kOf p + 1)) + 16 < 2 ^ Z)
    (hf : ∀ a b i j, a < 2 ^ (SelX N p).rt.Lr → b < 2 ^ (SelX N p).rt.Lc →
      i < (SelX N p).rt.w → j < (SelX N p).rt.w →
      (Dsc.rootFR (walshFam (Algo.X.lN N)) R (kk (Algo.X.lN N)) (famX p A) a b i j).cost ≤ cf)
    (hG : CallRec.CostLED Z (DW (Algo.X.lN N) (kk (Algo.X.lN N) + 1)
      ((kOf p + 1) - (kOf p + 1) / 2) ((kOf p + 1) / 2) 0) (callGX R rkI plI N p (famX p A)) Ac nc)
    (hS : CallRec.SizeLED Z (DW (Algo.X.lN N) (kk (Algo.X.lN N) + 1)
      ((kOf p + 1) - (kOf p + 1) / 2) ((kOf p + 1) / 2) 0) (callGX R rkI plI N p (famX p A)) Sz)
    (hSh : CallRec.ShapeOKD Z (DW (Algo.X.lN N) (kk (Algo.X.lN N) + 1)
      ((kOf p + 1) - (kOf p + 1) / 2) ((kOf p + 1) / 2) 0) (callGX R rkI plI N p (famX p A))) :
    (emitX R rkI plI N p A).cost ≤ Ac + nc * (33 * cB Z) + (Sz + Sz + 1) * (3 * cB Z + 8) +
      300 * ((2 ^ (SelX N p).rt.Lr + 1) * (2 ^ (SelX N p).rt.Lc + 1) *
        ((SelX N p).rt.w + 1) ^ 2) * ((Z + 1) * (28 * cB Z + cf + 1)) +
      200 * (2 ^ kOf p * (kOf p + 1) + concWork (Algo.X.lN N) + kOf p + 5) * (cB Z + 1) :=
  Root.selAmpR_cost_le_gen (qOf N) (Algo.hlN N) (kOf p) hZ hZ' _ hf hG hS hSh

/-- **The size of the returned description.** -/
theorem emitX_size_le (N p : ℕ) (A : ATrN N × List (ATrN N)) {Z Sz : ℕ}
    (hZ' : qOf N + 2 * concWork (Algo.X.lN N) + 3 * kOf p +
      Fintype.card (RtSel.TWRt (Algo.X.lN N) (kOf p + 1)) + 16 < 2 ^ Z)
    (hS : CallRec.SizeLED Z (DW (Algo.X.lN N) (kk (Algo.X.lN N) + 1)
      ((kOf p + 1) - (kOf p + 1) / 2) ((kOf p + 1) / 2) 0) (callGX R rkI plI N p (famX p A)) Sz) :
    Prg.size LRule.sem (emitX R rkI plI N p A).val ≤
      9 * (Sz + Root.rtLen (SelX N p).rt + 4) + 228 * 2 ^ kOf p +
        8 * (concWork (Algo.X.lN N) + kOf p) + 45 :=
  Root.selAmpR_size_le_gen (SelX N p) _ _ (Root.callP_size_le (qOf N) (Algo.hlN N) (kOf p) hZ' hS)

/-- **The work of the controller on the returned description.** -/
theorem emitX_work_le (wc N p : ℕ) (A : ATrN N × List (ATrN N)) {Z Sz : ℕ}
    (hZ' : qOf N + 2 * concWork (Algo.X.lN N) + 3 * kOf p +
      Fintype.card (RtSel.TWRt (Algo.X.lN N) (kOf p + 1)) + 16 < 2 ^ Z)
    (hS : CallRec.SizeLED Z (DW (Algo.X.lN N) (kk (Algo.X.lN N) + 1)
      ((kOf p + 1) - (kOf p + 1) / 2) ((kOf p + 1) / 2) 0) (callGX R rkI plI N p (famX p A)) Sz)
    (hSh : CallRec.ShapeOKD Z (DW (Algo.X.lN N) (kk (Algo.X.lN N) + 1)
      ((kOf p + 1) - (kOf p + 1) / 2) ((kOf p + 1) / 2) 0) (callGX R rkI plI N p (famX p A))) :
    Prg.work LRule.sem wc (emitX R rkI plI N p A).val ≤
      3217 * ((3 + Root.lExtra (Sz + Root.rtLen (SelX N p).rt + 4)) *
        (Sz * (3 * wc + CRule.cbound Sz + 1) + wc * Root.rtLen (SelX N p).rt + 4) + 1) +
      3217 * (wc * (76 * 2 ^ kOf p + 4 * (concWork (Algo.X.lN N) + kOf p) + 5) + 15) :=
  Root.selAmpR_work_le_gen wc (SelX N p) _ _
    (Root.callP_size_le (qOf N) (Algo.hlN N) (kOf p) hZ' hS)
    (Root.callP_shape (qOf N) (Algo.hlN N) (kOf p) hZ' hSh).1

end Emit

end GX

end Gen

end Graded
