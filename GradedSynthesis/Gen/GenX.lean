import GradedSynthesis.Gen.CallX
import GradedSynthesis.Gen.CallXBound
import GradedSynthesis.Gen.DscIDs
import GradedSynthesis.Gen.RootCost
import GradedSynthesis.Algo.TrialX

/-!
# The emitted description of the compiler (Theorem 2.2)

From the programs `o` returned by the executed compiler, the compiler emits the description
`genX … o : Prg LRule ℕ` of the circuit `Amp.cAmp (selX N p o)`:

1. the `2^{kOf p + 1}` programs are annotated once with the matrices of their phase states
   (`Dsc.annC`, memoised by subtree);
2. the family of the root call reads them through the label `y ↦ progIdx y` (`xsX`, `progIdxR`;
   `progIdx_eq_rk`: on the ranks, `progIdx` exchanges the parity of the rank);
3. the root call is described by the recursion `CallX.genCallX` at the root height, with the
   description data of the families `Dsc.childF`, `Dsc.idsOf`, `Dsc.leafDR`;
4. the root, the legalisation and the amplified word are added by `Root.selAmpR`, with the
   matrices of the root phase states computed by `Dsc.rootFR`.

The public data enter as counted families: `R : Dsc.PlanR` (the plan data of the description
data), `rkI` (the ranks of the invocations' wires, `InvG.IRk`) and `plI` (the plan data of the
invocations, `InvG.IPl`). **`genX_val`**: under their value hypotheses, the emitted description
expands to the amplified selection circuit `Amp.cAmp (selX N p o)` with its wires numbered by
their ranks.
-/

namespace Graded

namespace Gen

open Exec Graded.Level Graded.Level.Pub Graded.Level.RtSel Graded.Round Graded.Depth Graded.Prog
  Graded.Upper

namespace GX

/-- The index of the program selected by a label, on the rank of the label: the parity of the
rank exchanged (`Block.progIdx`). -/
def progIdxR (r : ℕ) : Cnt ℕ := do
  let b ← modC r 2
  let t ← divC r 2
  let t2 ← mulC 2 t
  let c ← eqN b 0
  if c then addN t2 1 else pure t2

lemma bitsVal_eq_rk {k : ℕ} (z : Bits (Fin k)) : Precision.bitsVal z = (Rk.rk z : ℕ) := by
  unfold Precision.bitsVal
  rw [Rk.rk_fun, finFunctionFinEquiv_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  cases z i <;> rfl

/-- **The program index of a label on its rank.** -/
lemma progIdx_eq_rk {k : ℕ} (y : Bits (Fin (k + 1))) :
    Block.progIdx y = 2 * ((Rk.rk y : ℕ) / 2) + (1 - (Rk.rk y : ℕ) % 2) := by
  have hy : y = Fin.cons (y 0) (fun i : Fin k => y i.succ) := by
    funext i; refine Fin.cases ?_ (fun j => ?_) i <;> rfl
  have hr := RkOrd.rk_cons (y 0) (fun i : Fin k => y i.succ)
  rw [← hy] at hr
  have hb : ((Rk.rk (y 0) : Fin (Rk.card Bool)) : ℕ) = if y 0 then 1 else 0 := by
    cases y 0 <;> rfl
  have hc : Rk.card Bool = 2 := rfl
  rw [hb, hc] at hr
  unfold Block.progIdx
  rw [bitsVal_eq_rk]
  set t := ((Rk.rk (fun i : Fin k => y i.succ) : Fin (Rk.card (Bits (Fin k)))) : ℕ)
  rw [hr]
  cases y 0 <;> simp; omega

lemma progIdxR_val (r : ℕ) : (progIdxR r).val = 2 * (r / 2) + (1 - r % 2) := by
  simp only [progIdxR, val_bind, modC_val, divC_val, mulC_val, eqN_val]
  by_cases h : r % 2 = 0
  · simp [h]
  · have : r % 2 = 1 := by omega
    simp [this]

section Gen

variable (R : Dsc.PlanR) (rkI : ℕ → ℕ → ℕ → ℕ → InvG.IRk) (plI : ℕ → InvG.IPl)

/-- The family type of the programs at the layout of `N`. -/
abbrev FamN (N : ℕ) : ℕ → Type := Dsc.Fam (walshFam (Algo.X.lN N))

/-- The annotated descriptions of the programs at the layout of `N`. -/
abbrev ATrN (N : ℕ) : Type := Dsc.ATr (walshFam (Algo.X.lN N)) (kk (Algo.X.lN N) + 1)

/-- The annotation of the program `o j`. -/
noncomputable def annX (N : ℕ) (o : Algo.Out N) (j : ℕ) : Cnt (ATrN N) :=
  Dsc.annC (walshFam (Algo.X.lN N)) R (kk (Algo.X.lN N) + 1) (o j)

/-- **The annotated programs**: the annotation of the program `o 0` (the default of the
lookups) and the list of the annotations of the programs `o j`, `j < 2^{kOf p + 1}`. -/
noncomputable def annLX (N p : ℕ) (o : Algo.Out N) : Cnt (ATrN N × List (ATrN N)) := do
  let a0 ← annX R N o 0
  let P2 ← pow2C (kOf p + 1)
  let annL ← mapC (annX R N o) (List.range P2)
  pure (a0, annL)

/-- The annotated program read by the label of rank `r`. -/
def xsRX {N : ℕ} (A : ATrN N × List (ATrN N)) (r : ℕ) : Cnt (ATrN N) := do
  let j ← progIdxR r
  Bank.nthC A.1 A.2 j

/-- The family of the root call, read from the annotated programs `A`. -/
noncomputable def famX {N : ℕ} (p : ℕ) (A : ATrN N × List (ATrN N)) :
    FamN N (kk (Algo.X.lN N) + 1) :=
  Dsc.rootF (walshFam (Algo.X.lN N)) (kOf p + 1) (xsRX A)

/-- **The description of the root call** of the programs read through the counted family
`d`: the recursion `CallX.genCallX` at the root height. -/
noncomputable def callGX (N p : ℕ) (d : FamN N (kk (Algo.X.lN N) + 1)) : CallRec.NGen :=
  CallX.genCallX (plan (Algo.X.lN N)) (FamN N) (fun _ _ _ d => Dsc.leafDR _ d) rkI plI
    (fun h Lr Lc Li d => Dsc.idsOf (walshFam (Algo.X.lN N)) R h Lr Lc Li d)
    (Dsc.childF (walshFam (Algo.X.lN N)) R) (kk (Algo.X.lN N) + 1)
    ((kOf p + 1) - (kOf p + 1) / 2) ((kOf p + 1) / 2) 0 d

/-- The emitted description from the annotated programs `A`. -/
noncomputable def emitX (N p : ℕ) (A : ATrN N × List (ATrN N)) : Cnt (Prg LRule ℕ) :=
  Root.selAmpR (Root.SelN.of (qOf N) (kOf p))
    (fun r c k k' => Dsc.rootFR (walshFam (Algo.X.lN N)) R (kk (Algo.X.lN N)) (famX p A) r c k k')
    (callGX R rkI plI N p (famX p A))

/-- **The emitted description** of the programs `o`. -/
noncomputable def genX (N p : ℕ) (o : Algo.Out N) : Cnt (Prg LRule ℕ) := do
  let A ← annLX R N p o
  emitX R rkI plI N p A

end Gen

section Val

variable {R : Dsc.PlanR} {rkI : ℕ → ℕ → ℕ → ℕ → InvG.IRk} {plI : ℕ → InvG.IPl}

lemma annLX_val (N p : ℕ) (o : Algo.Out N) :
    (annLX R N p o).val = ((annX R N o 0).val,
      (List.range (2 ^ (kOf p + 1))).map fun j => (annX R N o j).val) := by
  simp only [annLX, val_bind, pow2C_val, mapC_val, val_pure]

lemma xsRX_rk (N p : ℕ) (o : Algo.Out N) (y : Bits (Fin (kOf p + 1))) :
    (xsRX (annLX R N p o).val (Rk.rk y)).val = (annX R N o (Block.progIdx y)).val := by
  have hy : Block.progIdx y < 2 ^ (kOf p + 1) := by
    rw [progIdx_eq_rk]
    have h1 : ((Rk.rk y : Fin (Rk.card (Bits (Fin (kOf p + 1))))) : ℕ) < 2 ^ (kOf p + 1) :=
      (Rk.rk y).isLt
    generalize ((Rk.rk y : Fin (Rk.card (Bits (Fin (kOf p + 1))))) : ℕ) = t at h1 ⊢
    have h2 : 2 ≤ 2 ^ (kOf p + 1) := by
      calc 2 = 2 ^ 1 := rfl
        _ ≤ 2 ^ (kOf p + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
    have h3 : 2 ∣ 2 ^ (kOf p + 1) := dvd_pow_self 2 (by omega)
    omega
  rw [xsRX, val_bind, progIdxR_val, ← progIdx_eq_rk, Bank.nthC_val, annLX_val]
  simp only
  rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hy]
  rfl

/-- The annotated programs read by the labels are annotations of the programs. -/
lemma xsRX_spec (N p : ℕ) (hR : R.OK (plan (Algo.X.lN N))) (o : Algo.Out N)
    (y : Bits (Fin (kOf p + 1))) :
    Dsc.forgetA (walshFam (Algo.X.lN N)) (kk (Algo.X.lN N) + 1)
        (xsRX (annLX R N p o).val (Rk.rk y)).val = o (Block.progIdx y) ∧
      Dsc.AnnOK (walshFam (Algo.X.lN N)) (plan (Algo.X.lN N)) (Algo.hlN N)
        (kk (Algo.X.lN N) + 1) (xsRX (annLX R N p o).val (Rk.rk y)).val := by
  rw [xsRX_rk]
  exact Dsc.annC_spec (walshFam (Algo.X.lN N)) (Algo.hlN N) hR (kk (Algo.X.lN N) + 1) _

/-- **The emitted description expands to the amplified selection circuit** of the returned
programs, with its wires numbered by their ranks, under the value hypotheses of the counted
public data `R`, `rkI`, `plI`. -/
theorem genX_val (N p : ℕ) (o : Algo.Out N)
    (hR : R.OK (plan (Algo.X.lN N)))
    (hrk : ∀ (h : ℕ) (hh : h ≤ kk (Algo.X.lN N)) (Lr Lc Li : ℕ),
      (rkI h Lr Lc Li).OK (plan (Algo.X.lN N)) (Algo.hlN N) h hh Lr Lc Li
        (ScX (plan (Algo.X.lN N)) h Lr Lc (Lch (plan (Algo.X.lN N)) h Li)))
    (hpl : ∀ (h : ℕ) (hT : h ≤ (plan (Algo.X.lN N)).top), (plI h).OK (plan (Algo.X.lN N)) h hT) :
    Prg.circ LRule.sem (genX R rkI plI N p o).val =
      (Graded.Amp.cAmp (Algo.selX N p o)).map fun v => (Rk.rk v : ℕ) := by
  have hd := Dsc.rep_rootF (walshFam (Algo.X.lN N)) (P := plan (Algo.X.lN N)) (Algo.hlN N)
    (kOf p + 1) (fun y => o (Block.progIdx y)) (xsRX (annLX R N p o).val) (xsRX_spec N p hR o)
  have hcG := CallX.describes_genCallX (plan (Algo.X.lN N)) (Algo.hlN N)
    (top_plan (Algo.hlN N)) (FamN N)
    (fun d desc => Dsc.Rep (walshFam (Algo.X.lN N)) (plan (Algo.X.lN N)) (Algo.hlN N) d desc)
    (fun _ _ _ d => Dsc.leafDR _ d) rkI plI
    (fun h Lr Lc Li d => Dsc.idsOf (walshFam (Algo.X.lN N)) R h Lr Lc Li d)
    (Dsc.childF (walshFam (Algo.X.lN N)) R)
    (fun _ _ _ desc d hd' r c i a k => Dsc.leafDR_val _ (Algo.hlN N) d desc hd' r c i a k)
    hrk hpl
    (fun h Lr Lc Li desc d hd' => Dsc.idsOf_OK (Algo.hlN N) hR h Lr Lc Li d desc hd')
    (fun h Lr Lc Li desc d i hd' => Dsc.rep_childF _ (Algo.hlN N) hR h Lr Lc Li d desc hd' i)
    (kk (Algo.X.lN N) + 1) le_rfl _ _ 0 _ _ hd
  rw [show (genX R rkI plI N p o).val = (emitX R rkI plI N p (annLX R N p o).val).val from
    val_bind _ _]
  exact Root.selAmpR_val N p o _ rfl _
    (fun a b i j => Dsc.rootFR_val (Algo.hlN N) hR (kk (Algo.X.lN N)) _ _ _ _ hd a b i j) _ hcG

end Val

end GX

end Gen

end Graded
