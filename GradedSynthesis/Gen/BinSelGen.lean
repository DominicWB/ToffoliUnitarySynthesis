import GradedSynthesis.Gen.BinSelLk
import GradedSynthesis.Gen.GenX

/-!
# The generator of the binary selection circuit (Proposition 8.2(ii))

Proposition 8.2(ii): for any list of `m ≥ 1` programs (repetitions allowed) on the common
layout, the selection circuit of Proposition 3.1(ii) (Eq. (41)) is constructed deterministically,
and the classical computation during its execution is a controller on the measurement records.
The circuit is `Precision.Bin.binCirc (modeTab μ) cs`: the mode lookup of the mode table `μ` on
the `k` control qubits, one coherent selector `cs` with modes, and the mode lookup again. The
selector is the legalised root selection of the implemented layout (`Level.RtSel.selS`, as in the
compiler of Theorem 2.2) of the list padded by repetition to `2^L` labels.

This file generates its compact description (`Gen.Prg LRule ℕ`) with the wires numbered by an
explicit injective numbering:

* `binEqv`, **`numB`**: the wires of `Bin.BW` reordered as the selector's wires (mode wires,
  label, data and work, the selector's temporaries) followed by the control register and the
  lookup temporaries, and numbered by their ranks; on the selector's wires it is the selector's
  own ranking (`numB_selMap`), so the root's wires keep the numbers of the compiler's root;
* `gSel`, `gSel_injective`, `selPermR_val_gSel`: the numbering of the root's wires by the ranks
  of the selector's wires, computed by the rank map `Root.selPermR` of the interface;
* `binCircX`: **the binary selection circuit** `binCirc (modeTab μ) (selS …)` of a family of
  programs on the label width `l + 1`;
* `binR`, **`binR_val`**: from a generator of the root call, the counted matrices of the root
  phase states and a counted mode table: the mode lookup (`modeLkR`), the description of the
  root (`Root.rootGenR` with the numbering `Root.selPermR`), legalised (`Prg.legalPC`), and the
  mode lookup again; it expands to `binCircX` mapped by `numB`;
* `annLB`, `famB`, `callGB`, `fmB`, `emitB`, **`genB`**, **`genB_val`**: the generator from the
  annotated programs, as the compiler's `GX.genX` (`GX.annLX`, `GX.famX`, `GX.callGX` at the
  label width `L = l + 1`; for `L = kOf p + 1` these are the compiler's definitions, `annLB_kOf`,
  `famB_kOf`, `callGB_kOf`);
* `pidx`, `padN`, `binIn`, **`genBin`**, **`genBin_val`**: the generator for a list `xs` of `m`
  programs: the label `y` selects `xs (bitsVal y)` if `bitsVal y < m` and `xs 0` otherwise (the
  list padded by repetition, as `Precision.padArr`); the programs are annotated in the order
  `j ↦ padN m xs (pidx j)` in which the root family of the compiler reads them
  (`Block.progIdx`, the parity exchanged);
* `labL`, `labL_succ`, `le_two_pow_labL`: the label width `labL m + 1 = ⌈log₂ m⌉` of a list of
  `m ≥ 2` programs; a single program (`m = 1`) gets one label wire, its label `1` being a
  padded label on which the binary selection acts as the identity;
* **`binCircX_spec`**: the circuit is elementary and implements `Precision.binSel` of the
  programs' unitaries with the mode table `μ` (`Bin.implements_binCirc`), for every label
  width `l + 1`.

The cost, size and work of the generator are bounded in `Gen/BinSelCost.lean`,
`Gen/BinSelPoly.lean` and `Gen/BinSelMain.lean`.
-/

set_option synthInstance.maxSize 65536
set_option linter.unusedSectionVars false

namespace Graded

namespace Gen

namespace BinSel

open Exec Graded.Precision Graded.Level Graded.Level.Pub Graded.Level.RtSel Graded.Round
  Graded.Depth

/-! ### The numbering of the wires of the binary selection -/

/-- The wires of a coherent selector with modes: mode wires, label, target wires, temporaries. -/
abbrev SW (L : ℕ) (R : Type) (t : ℕ) : Type := (Fin 2 ⊕ (Fin L ⊕ R)) ⊕ Fin t

/-- **The reordering of the wires of the binary selection**: the selector's wires first (mode
wires, label and target wires, the selector's temporaries), then the control register and the
lookup temporaries. -/
def binEqv (k L : ℕ) (R : Type) (t : ℕ) :
    Bin.BW k L R t ≃ SW L R t ⊕ (Fin k ⊕ Bin.LkT (Bin.rL L) (Bin.cL L) k) where
  toFun
    | .inl (.inl i) => .inr (.inl i)
    | .inl (.inr p) => .inl (.inl (.inr p))
    | .inr (.inl i) => .inl (.inl (.inl i))
    | .inr (.inr (.inl u)) => .inr (.inr u)
    | .inr (.inr (.inr s)) => .inl (.inr s)
  invFun
    | .inl (.inl (.inl i)) => .inr (.inl i)
    | .inl (.inl (.inr p)) => .inl (.inr p)
    | .inl (.inr s) => .inr (.inr (.inr s))
    | .inr (.inl i) => .inl (.inl i)
    | .inr (.inr u) => .inr (.inr (.inl u))
  left_inv := by rintro ((i | p) | (i | u | s)) <;> rfl
  right_inv := by rintro (((i | p) | s) | (i | u)) <;> rfl

section Num

variable {k L : ℕ} {R : Type} [Rk R] {t : ℕ}

/-- **The numbering of the wires of the binary selection**: the rank of the reordered wire. -/
def numB (v : Bin.BW k L R t) : ℕ :=
  ((Rk.rk (binEqv k L R t v) :
    Fin (Rk.card (SW L R t ⊕ (Fin k ⊕ Bin.LkT (Bin.rL L) (Bin.cL L) k)))) : ℕ)

/-- **The numbering is injective.** -/
theorem numB_injective : Function.Injective (numB (k := k) (L := L) (R := R) (t := t)) := by
  intro v v' h
  exact (binEqv k L R t).injective (Rk.rk_injective (Fin.ext h))

/-- **On the selector's wires the numbering is the selector's ranking.** -/
lemma numB_selMap (u : SW L R t) :
    numB (Bin.selMap u : Bin.BW k L R t) = ((Rk.rk u : Fin (Rk.card (SW L R t))) : ℕ) := by
  rcases u with (i | p) | s <;> rfl

/-- The control bit `i` is numbered `|SW| + i`. -/
lemma numB_setB (i : Fin k) :
    numB (Bin.setB i : Bin.BW k L R t) = Rk.card (SW L R t) + i := rfl

/-- The label bit `i` is numbered `2 + i`. -/
lemma numB_labB (i : Fin L) : numB (Bin.labB i : Bin.BW k L R t) = 2 + i := rfl

/-- The mode wire `i` is numbered `i`. -/
lemma numB_mdW (i : Fin 2) : numB (Bin.mdW i : Bin.BW k L R t) = i := rfl

/-- The lookup temporary `u` is numbered `|SW| + k + rk u`. -/
lemma numB_tmpW (u : Bin.LkT (Bin.rL L) (Bin.cL L) k) :
    numB (Bin.tmpW u : Bin.BW k L R t) =
      Rk.card (SW L R t) + (k + ((Rk.rk u : Fin (Rk.card (Bin.LkT (Bin.rL L) (Bin.cL L) k))) :
        ℕ)) := rfl

/-- The number of the selector's wires. -/
lemma card_SW : Rk.card (SW L R t) = 2 + (L + Rk.card R) + t := rfl

/-- The counted families of the lookup on the numbering `numB`, for `nS = |SW|`: the control
bits at `nS + i`, the label bits at `2 + i`, the mode wires at `i`, the lookup temporaries at
`nS + k + r`. -/
lemma lkNum_numB {nS : ℕ} (hS : nS = Rk.card (SW L R t)) :
    LkNum (numB (k := k) (L := L) (R := R) (t := t)) (fun i => addN nS i) (fun j => addN 2 j)
      pure (fun r => addN (nS + k) r) := by
  subst hS
  refine ⟨fun i => ?_, fun i => ?_, fun i => ?_, fun u => ?_⟩
  · rfl
  · rfl
  · rfl
  · show _ + _ + _ = _
    rw [numB_tmpW]
    omega

end Num

/-! ### The binary selection from a generator of the root call -/

/-- **The description of the binary selection circuit** from the sizes `S` of the selection
circuit (label width `L = S.k + 1`), `k` control qubits, `m` labels with the counted mode table
`μR`, the counted matrices `fmR` of the root phase states and a generator `cG` of descriptions
of the root call: the mode lookup, the description of the root numbered by the rank map
`Root.selPermR` of the interface, legalised, and the mode lookup again. The selector's wires are
numbered by their ranks, then the control register and the lookup temporaries follow. -/
def binR (S : Root.SelN) (k m : ℕ) (μR : ℕ → ℕ → ℕ → Cnt Bool)
    (fmR : ℕ → ℕ → ℕ → ℕ → Cnt Bool) (cG : CallRec.NGen) : Cnt (Prg LRule ℕ) := do
  let L ← addN S.k 1
  let b ← addN 2 L
  let w ← addN S.q S.nW
  let x ← addN L w
  let y ← addN 2 x
  let nS ← addN y S.t
  let nK ← addN nS k
  let lk ← modeLkR L k m μR (fun i => addN nS i) (fun j => addN 2 j) pure (fun r => addN nK r)
  let d ← Root.rootGenR S.rt fmR cG (Root.selPermR b S.nW S.q)
  let dL ← Prg.legalPC d
  let g ← Amp.gatesN lk
  let s ← Amp.seqN dL g
  Amp.seqN g s

section Val

variable (q : ℕ) (hl : 4095 ≤ Fintype.card (Fin q)) (l : ℕ)

/-- The number of data wires of the layout. -/
local notation "nq" => Fintype.card (Fin q)

/-- The wires of the root of the selection circuit. -/
local notation "AWq" => AW (plan nq) (kk nq + 1) ((l + 1) - (l + 1) / 2) ((l + 1) / 2)
  (ScRt nq (l + 1))

/-- **The numbering of the root's wires** by the ranks of the selector's wires: the interface
`ePWS` with the explicit numberings and the numbering `eTX` of the temporaries. -/
noncomputable def gSel : AWq → ℕ := fun v =>
  ((Rk.rk (Sum.map (ePWS (Fin q) (eDataX _ hl) (ωX hl) (l + 1)) id
    (Sum.map id (Algo.eTX nq (l + 1)) v)) :
    Fin (Rk.card (SW (l + 1) (Fin q ⊕ Fin (concWork nq)) (Fintype.card (TWRt nq (l + 1)))))) :
    ℕ)

/-- The numbering of the root's wires is injective. -/
theorem gSel_injective : Function.Injective (gSel q hl l) := by
  intro v v' h
  have h1 := Rk.rk_injective (Fin.ext h)
  have h2 := (Sum.map_injective.2 ⟨(ePWS (Fin q) (eDataX _ hl) (ωX hl) (l + 1)).injective,
    Function.injective_id⟩) h1
  exact (Sum.map_injective.2 ⟨Function.injective_id, (Algo.eTX nq (l + 1)).injective⟩) h2

/-- **The counted numbering computes `gSel`** (the rank map of the interface). -/
theorem selPermR_val_gSel (v : AWq) :
    (Root.selPermR (2 + (l + 1)) (concWork nq) q (Rk.rk v)).val = gSel q hl l v :=
  Root.selPermR_val q hl l v

/-- **The binary selection circuit of the programs `xs`**: the mode lookup of `μ` around the
legalised root selection `selS` of the programs `xs` (label width `l + 1`). -/
noncomputable def binCircX (k m : ℕ) (μ : Fin m → Bits (Fin k) → Bits (Fin 2))
    (xs : Bits (Fin (l + 1)) → FDesc (walshFam nq) (kk nq + 1)) :
    Circ (Bin.BW k (l + 1) (Fin q ⊕ Fin (concWork nq)) (Fintype.card (TWRt nq (l + 1)))) :=
  Bin.binCirc (modeTab μ) (selS (Fin q) hl (eDataX _ hl) (ωX hl) (l + 1) xs (Algo.eTX nq (l + 1)))

/-- **The description of the binary selection circuit expands to the circuit**, with its wires
numbered by `numB`: if `cG` describes the root call of the programs `xs`, `fmR` computes the
matrices of the root phase states (Eq. (220)) and `μR` computes the mode table `μ`. -/
theorem binR_val (k m : ℕ) (μ : Fin m → Bits (Fin k) → Bits (Fin 2))
    (μR : ℕ → ℕ → ℕ → Cnt Bool)
    (hμ : ∀ (v : ℕ) (hv : v < m) (b : Bits (Fin k)) (j : Fin 2),
      (μR v (Rk.rk b) j).val = μ ⟨v, hv⟩ b j)
    (xs : Bits (Fin (l + 1)) → FDesc (walshFam nq) (kk nq + 1))
    (S : Root.SelN) (hS : S = Root.SelN.of q l) (fmR : ℕ → ℕ → ℕ → ℕ → Cnt Bool)
    (hfm : ∀ (a : Bits (Fin ((l + 1) - (l + 1) / 2))) (b : Bits (Fin ((l + 1) / 2)))
      (i j : Fin ((plan nq).wid (kk nq + 1))),
      (fmR (Rk.rk a) (Rk.rk b) i j).val = decide (Root.rootFmX q hl l xs a b i j = 1))
    (cG : CallRec.NGen) (hcG : CallRec.Describes cG (rootCall hl (l + 1) xs)) :
    Prg.circ LRule.sem (binR S k m μR fmR cG).val =
      (binCircX q hl l k m μ xs).map numB := by
  subst hS
  obtain ⟨h1, h2⟩ := Root.describes_rootGenR (plan nq) hl (kk nq + 1) ((l + 1) - (l + 1) / 2)
    ((l + 1) / 2) (ScRt nq (l + 1))
    (rootDesc (plan nq) (kk nq + 1) ((l + 1) - (l + 1) / 2) ((l + 1) / 2) (labRt (l + 1) xs))
    (rootCall hl (l + 1) xs) cG hcG fmR hfm (gSel q hl l) (gSel_injective q hl l)
    (Root.selPermR (2 + (l + 1)) (concWork nq) q) (selPermR_val_gSel q hl l)
  have h3 := (congrArg (Prg.circ LRule.sem) (Prg.legalPC_val _)).trans
    ((Prg.circ_legalP _ h2).trans
      ((congrArg Circ.legal h1).trans (Circ.legal_map (gSel_injective q hl l) _)))
  have h4 : ((selS (Fin q) hl (eDataX _ hl) (ωX hl) (l + 1) xs (Algo.eTX nq (l + 1))).map
      Bin.selMap).map (numB (k := k)) =
      (Circ.legal (rootCirc (plan nq) hl (kk nq + 1) ((l + 1) - (l + 1) / 2) ((l + 1) / 2)
        (ScRt nq (l + 1)) (rootDesc (plan nq) (kk nq + 1) ((l + 1) - (l + 1) / 2)
          ((l + 1) / 2) (labRt (l + 1) xs)) (rootCall hl (l + 1) xs))).map (gSel q hl l) := by
    unfold selS rootSelE
    rw [Circ.map_map, Circ.map_map, Circ.map_map]
    congr 1
    funext v
    exact numB_selMap _
  have hlk := modeLkR_val (numB (k := k) (L := l + 1) (R := Fin q ⊕ Fin (concWork nq))
    (t := Fintype.card (TWRt nq (l + 1)))) μ μR hμ
    (lkNum_numB (nS := 2 + ((l + 1) + (q + concWork nq)) + Fintype.card (TWRt nq (l + 1))) rfl)
  simp only [binR, val_bind, addN_val, Root.SelN.of_q, Root.SelN.of_k, Root.SelN.of_nW,
    Root.SelN.of_t, Root.SelN.of_rt, Amp.seqN_val, Amp.gatesN_val, Amp.circ_seq, Amp.circ_gates]
  rw [hlk, h3, binCircX, Bin.binCirc, Amp.circ_map_seq, Amp.circ_map_seq, Amp.circ_map_ofList, h4]

end Val

/-! ### The generator from the programs -/

section Gen

variable (R : Dsc.PlanR) (rkI : ℕ → ℕ → ℕ → ℕ → InvG.IRk) (plI : ℕ → InvG.IPl)

/-- **The annotated programs** for the label width `l + 1`: the annotation of `o 0` (the default
of the lookups) and the list of the annotations of `o j`, `j < 2^{l+1}` (`GX.annLX` at
`l = kOf p`). -/
noncomputable def annLB (N l : ℕ) (o : Algo.Out N) :
    Cnt (GX.ATrN N × List (GX.ATrN N)) := do
  let a0 ← GX.annX R N o 0
  let P2 ← pow2C (l + 1)
  let annL ← mapC (GX.annX R N o) (List.range P2)
  pure (a0, annL)

/-- The family of the root call at the label width `l + 1`, read from the annotated programs
`A` through the program index of the label (`GX.famX` at `l = kOf p`). -/
noncomputable def famB {N : ℕ} (l : ℕ) (A : GX.ATrN N × List (GX.ATrN N)) :
    GX.FamN N (kk (Algo.X.lN N) + 1) :=
  Dsc.rootF (walshFam (Algo.X.lN N)) (l + 1) (GX.xsRX A)

/-- The description of the root call at the label width `l + 1` (`GX.callGX` at `l = kOf p`). -/
noncomputable def callGB (N l : ℕ) (d : GX.FamN N (kk (Algo.X.lN N) + 1)) : CallRec.NGen :=
  CallX.genCallX (plan (Algo.X.lN N)) (GX.FamN N) (fun _ _ _ d => Dsc.leafDR _ d) rkI plI
    (fun h Lr Lc Li d => Dsc.idsOf (walshFam (Algo.X.lN N)) R h Lr Lc Li d)
    (Dsc.childF (walshFam (Algo.X.lN N)) R) (kk (Algo.X.lN N) + 1)
    ((l + 1) - (l + 1) / 2) ((l + 1) / 2) 0 d

/-- The counted matrices of the root phase states of the family `famB l A`. -/
noncomputable def fmB {N : ℕ} (l : ℕ) (A : GX.ATrN N × List (GX.ATrN N)) :
    ℕ → ℕ → ℕ → ℕ → Cnt Bool :=
  fun r c i j => Dsc.rootFR (walshFam (Algo.X.lN N)) R (kk (Algo.X.lN N)) (famB l A) r c i j

/-- **The emitted description of the binary selection** from the annotated programs `A`: the
label width `l + 1`, `k` control qubits and `m` labels with the counted mode table `μR`. -/
noncomputable def emitB (N l k m : ℕ) (μR : ℕ → ℕ → ℕ → Cnt Bool)
    (A : GX.ATrN N × List (GX.ATrN N)) : Cnt (Prg LRule ℕ) :=
  binR (Root.SelN.of (Upper.qOf N) l) k m μR (fmB R l A) (callGB R rkI plI N l (famB l A))

/-- **The generator of the description of the binary selection** of the programs `o` read
through the program index of the label (`Block.progIdx`), as in the compiler's `GX.genX`. -/
noncomputable def genB (N l k m : ℕ) (μR : ℕ → ℕ → ℕ → Cnt Bool) (o : Algo.Out N) :
    Cnt (Prg LRule ℕ) := do
  let A ← annLB R N l o
  emitB R rkI plI N l k m μR A

/-- At the label width `kOf p + 1` the annotation is the compiler's. -/
lemma annLB_kOf (N p : ℕ) (o : Algo.Out N) : annLB R N (Upper.kOf p) o = GX.annLX R N p o := rfl

/-- At the label width `kOf p + 1` the family of the root call is the compiler's. -/
lemma famB_kOf {N : ℕ} (p : ℕ) (A : GX.ATrN N × List (GX.ATrN N)) :
    famB (Upper.kOf p) A = GX.famX p A := rfl

/-- At the label width `kOf p + 1` the description of the root call is the compiler's. -/
lemma callGB_kOf (N p : ℕ) (d : GX.FamN N (kk (Algo.X.lN N) + 1)) :
    callGB R rkI plI N (Upper.kOf p) d = GX.callGX R rkI plI N p d := rfl

end Gen

section GenVal

variable {R : Dsc.PlanR} {rkI : ℕ → ℕ → ℕ → ℕ → InvG.IRk} {plI : ℕ → InvG.IPl}

/-- The annotated programs. -/
lemma annLB_val (N l : ℕ) (o : Algo.Out N) :
    (annLB R N l o).val = ((GX.annX R N o 0).val,
      (List.range (2 ^ (l + 1))).map fun j => (GX.annX R N o j).val) := by
  simp only [annLB, val_bind, pow2C_val, mapC_val, val_pure]

/-- The annotated program read by the label `y` is the annotation of `o (progIdx y)`. -/
lemma xsRX_annLB (N l : ℕ) (o : Algo.Out N) (y : Bits (Fin (l + 1))) :
    (GX.xsRX (annLB R N l o).val (Rk.rk y)).val = (GX.annX R N o (Block.progIdx y)).val := by
  have hy : Block.progIdx y < 2 ^ (l + 1) := by
    rw [GX.progIdx_eq_rk]
    have h1 : ((Rk.rk y : Fin (Rk.card (Bits (Fin (l + 1))))) : ℕ) < 2 ^ (l + 1) :=
      (Rk.rk y).isLt
    generalize ((Rk.rk y : Fin (Rk.card (Bits (Fin (l + 1))))) : ℕ) = t at h1 ⊢
    have h2 : 2 ≤ 2 ^ (l + 1) := by
      calc 2 = 2 ^ 1 := rfl
        _ ≤ 2 ^ (l + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
    have h3 : 2 ∣ 2 ^ (l + 1) := dvd_pow_self 2 (by omega)
    omega
  rw [GX.xsRX, val_bind, GX.progIdxR_val, ← GX.progIdx_eq_rk, Bank.nthC_val, annLB_val]
  simp only
  rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hy]
  rfl

/-- The annotated programs read by the labels are annotations of the programs. -/
lemma xsRX_annLB_spec (N l : ℕ) (hR : R.OK (plan (Algo.X.lN N))) (o : Algo.Out N)
    (y : Bits (Fin (l + 1))) :
    Dsc.forgetA (walshFam (Algo.X.lN N)) (kk (Algo.X.lN N) + 1)
        (GX.xsRX (annLB R N l o).val (Rk.rk y)).val = o (Block.progIdx y) ∧
      Dsc.AnnOK (walshFam (Algo.X.lN N)) (plan (Algo.X.lN N)) (Algo.hlN N)
        (kk (Algo.X.lN N) + 1) (GX.xsRX (annLB R N l o).val (Rk.rk y)).val := by
  rw [xsRX_annLB]
  exact Dsc.annC_spec (walshFam (Algo.X.lN N)) (Algo.hlN N) hR (kk (Algo.X.lN N) + 1) _

/-- **The generator of the binary selection expands to the binary selection circuit** of the
programs `o (progIdx y)` with its wires numbered by `numB`, under the value hypotheses of the
counted public data `R`, `rkI`, `plI` and of the counted mode table. -/
theorem genB_val (N l k m : ℕ) (o : Algo.Out N) (μ : Fin m → Bits (Fin k) → Bits (Fin 2))
    (μR : ℕ → ℕ → ℕ → Cnt Bool)
    (hμ : ∀ (v : ℕ) (hv : v < m) (b : Bits (Fin k)) (j : Fin 2),
      (μR v (Rk.rk b) j).val = μ ⟨v, hv⟩ b j)
    (hR : R.OK (plan (Algo.X.lN N)))
    (hrk : ∀ (h : ℕ) (hh : h ≤ kk (Algo.X.lN N)) (Lr Lc Li : ℕ),
      (rkI h Lr Lc Li).OK (plan (Algo.X.lN N)) (Algo.hlN N) h hh Lr Lc Li
        (ScX (plan (Algo.X.lN N)) h Lr Lc (Lch (plan (Algo.X.lN N)) h Li)))
    (hpl : ∀ (h : ℕ) (hT : h ≤ (plan (Algo.X.lN N)).top), (plI h).OK (plan (Algo.X.lN N)) h hT) :
    Prg.circ LRule.sem (genB R rkI plI N l k m μR o).val =
      (binCircX (Upper.qOf N) (Algo.hlN N) l k m μ (fun y => o (Block.progIdx y))).map numB := by
  have hd := Dsc.rep_rootF (walshFam (Algo.X.lN N)) (P := plan (Algo.X.lN N)) (Algo.hlN N)
    (l + 1) (fun y => o (Block.progIdx y)) (GX.xsRX (annLB R N l o).val)
    (xsRX_annLB_spec N l hR o)
  have hcG := CallX.describes_genCallX (plan (Algo.X.lN N)) (Algo.hlN N)
    (top_plan (Algo.hlN N)) (GX.FamN N)
    (fun d desc => Dsc.Rep (walshFam (Algo.X.lN N)) (plan (Algo.X.lN N)) (Algo.hlN N) d desc)
    (fun _ _ _ d => Dsc.leafDR _ d) rkI plI
    (fun h Lr Lc Li d => Dsc.idsOf (walshFam (Algo.X.lN N)) R h Lr Lc Li d)
    (Dsc.childF (walshFam (Algo.X.lN N)) R)
    (fun _ _ _ desc d hd' r c i a k => Dsc.leafDR_val _ (Algo.hlN N) d desc hd' r c i a k)
    hrk hpl
    (fun h Lr Lc Li desc d hd' => Dsc.idsOf_OK (Algo.hlN N) hR h Lr Lc Li d desc hd')
    (fun h Lr Lc Li desc d i hd' => Dsc.rep_childF _ (Algo.hlN N) hR h Lr Lc Li d desc hd' i)
    (kk (Algo.X.lN N) + 1) le_rfl _ _ 0 _ _ hd
  rw [show (genB R rkI plI N l k m μR o).val =
    (emitB R rkI plI N l k m μR (annLB R N l o).val).val from val_bind _ _]
  exact binR_val (Upper.qOf N) (Algo.hlN N) l k m μ μR hμ _ _ rfl _
    (fun a b i j => Dsc.rootFR_val (Algo.hlN N) hR (kk (Algo.X.lN N)) _ _ _ _ hd a b i j) _ hcG

end GenVal

/-! ### The binary selection of a list of programs -/

/-- **The parity exchange** of the program index of the compiler on ranks
(`GX.progIdx_eq_rk`): `2 ⌊j/2⌋ + (1 − j mod 2)`. -/
def pidx (j : ℕ) : ℕ := 2 * (j / 2) + (1 - j % 2)

/-- The parity exchange is an involution. -/
lemma pidx_pidx (j : ℕ) : pidx (pidx j) = j := by
  unfold pidx
  omega

/-- **The list padded by repetition**: the program `xs j` for `j < m`, the first program
`xs 0` otherwise (`Precision.padArr`). -/
def padN {α : Type*} (m : ℕ) (xs : ℕ → α) (j : ℕ) : α := if j < m then xs j else xs 0

/-- **The programs in the order of the annotation**: entry `j` is the padded program of
index `pidx j`, so that the root family of the compiler, which reads the label `y` at the
program index `progIdx y = pidx (rk y)`, reads the padded program of the label. -/
def binIn {α : Type*} (m : ℕ) (xs : ℕ → α) (j : ℕ) : α := padN m xs (pidx j)

/-- The label `y` reads the padded program of index `bitsVal y`. -/
lemma binIn_progIdx {α : Type*} (m : ℕ) (xs : ℕ → α) {l : ℕ} (y : Bits (Fin (l + 1))) :
    binIn m xs (Block.progIdx y) = padN m xs (Precision.bitsVal y) := by
  have h : Block.progIdx y = pidx ((Rk.rk y : Fin (Rk.card (Bits (Fin (l + 1))))) : ℕ) :=
    GX.progIdx_eq_rk y
  rw [binIn, h, pidx_pidx, bitsVal_eq_rk]

/-- **The label width of a list of `m` programs**, minus one: `⌈log₂ m⌉ − 1`. The label width
`labL m + 1` is `⌈log₂ m⌉` for `m ≥ 2`; a single program (`m = 1`) gets one label wire, its
label `1` being a padded label, on which the binary selection acts as the identity. -/
def labL (m : ℕ) : ℕ := Nat.clog 2 m - 1

/-- For `m ≥ 2` programs the label width is `⌈log₂ m⌉`. -/
lemma labL_succ {m : ℕ} (hm : 2 ≤ m) : labL m + 1 = Nat.clog 2 m := by
  have : 0 < Nat.clog 2 m := Nat.clog_pos (by norm_num) hm
  unfold labL
  omega

/-- Every program of the list has a label. -/
lemma le_two_pow_labL (m : ℕ) : m ≤ 2 ^ (labL m + 1) := by
  rcases Nat.lt_or_ge m 2 with hm | hm
  · have : 2 ^ 1 ≤ 2 ^ (labL m + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
    omega
  · rw [labL_succ hm]
    exact Nat.le_pow_clog (by norm_num) m

section ListGen

variable (R : Dsc.PlanR) (rkI : ℕ → ℕ → ℕ → ℕ → InvG.IRk) (plI : ℕ → InvG.IPl)

/-- **The generator of the description of the binary selection circuit** (Proposition 8.2(ii)) of
the list `xs` of `m` programs of the implemented layout, padded by repetition to the `2^{l+1}`
labels of the label width `l + 1` (for a list of `m` programs `l = labL m`), on `k` control
qubits with the counted mode table `μR`: `genB` on the programs in the order of the
annotation. -/
noncomputable def genBin (N l k m : ℕ) (μR : ℕ → ℕ → ℕ → Cnt Bool) (xs : Algo.Out N) :
    Cnt (Prg LRule ℕ) :=
  genB R rkI plI N l k m μR (binIn m xs)

end ListGen

section ListVal

variable {R : Dsc.PlanR} {rkI : ℕ → ℕ → ℕ → ℕ → InvG.IRk} {plI : ℕ → InvG.IPl}

/-- **The description of the binary selection circuit of a list of programs** (Proposition
8.2(ii)): under the value hypotheses of the counted public data and of the counted mode table,
the description expands to the binary selection circuit `binCirc (modeTab μ) (selS …)` of the
padded list `y ↦ padN m xs (bitsVal y)`, with its wires numbered by the injective numbering
`numB`. -/
theorem genBin_val (N l k m : ℕ) (xs : Algo.Out N) (μ : Fin m → Bits (Fin k) → Bits (Fin 2))
    (μR : ℕ → ℕ → ℕ → Cnt Bool)
    (hμ : ∀ (v : ℕ) (hv : v < m) (b : Bits (Fin k)) (j : Fin 2),
      (μR v (Rk.rk b) j).val = μ ⟨v, hv⟩ b j)
    (hR : R.OK (plan (Algo.X.lN N)))
    (hrk : ∀ (h : ℕ) (hh : h ≤ kk (Algo.X.lN N)) (Lr Lc Li : ℕ),
      (rkI h Lr Lc Li).OK (plan (Algo.X.lN N)) (Algo.hlN N) h hh Lr Lc Li
        (ScX (plan (Algo.X.lN N)) h Lr Lc (Lch (plan (Algo.X.lN N)) h Li)))
    (hpl : ∀ (h : ℕ) (hT : h ≤ (plan (Algo.X.lN N)).top), (plI h).OK (plan (Algo.X.lN N)) h hT) :
    Prg.circ LRule.sem (genBin R rkI plI N l k m μR xs).val =
      (binCircX (Upper.qOf N) (Algo.hlN N) l k m μ
        (fun y => padN m xs (Precision.bitsVal y))).map numB := by
  rw [genBin, genB_val N l k m (binIn m xs) μ μR hμ hR hrk hpl]
  congr 3
  funext y
  exact binIn_progIdx m xs y

/-- **The binary selection circuit of a list of programs implements the binary selection**
(Proposition 3.1(ii), Eq. (41)): it is elementary and implements `binSel` of the unitaries
`KX.unit (xs j)`, `j < m`, with the mode table `μ`, on the clean embedding of the mode wires,
the lookup temporaries and the selector's temporaries (every record applies the same nonnegative
scalar times the program of the label in its mode, and the identity on padded labels). -/
theorem binCircX_spec (N l k m : ℕ) (μ : Fin m → Bits (Fin k) → Bits (Fin 2))
    (xs : Algo.Out N) :
    (binCircX (Upper.qOf N) (Algo.hlN N) l k m μ (fun y => padN m xs (Precision.bitsVal y))).Elem ∧
    Implements (binCircX (Upper.qOf N) (Algo.hlN N) l k m μ
        (fun y => padN m xs (Precision.bitsVal y)))
      (cleanEmb (Fin k ⊕ (Fin (l + 1) ⊕ (Fin (Upper.qOf N) ⊕ Fin (concWork (Algo.X.lN N)))))
        (Fin 2 ⊕ (Bin.LkT (Bin.rL (l + 1)) (Bin.cL (l + 1)) k ⊕
          Fin (Fintype.card (TWRt (Algo.X.lN N) (l + 1))))))
      (binSel (fun j : Fin m => Level.KX.unit (xs j)) μ) := by
  obtain ⟨hE, himp, -⟩ := selS_spec (Fin (Upper.qOf N)) (Algo.hlN N)
    (eDataX _ (Algo.hlN N)) (ωX (Algo.hlN N)) (l + 1)
    (fun y => padN m xs (Precision.bitsVal y)) (Algo.eTX _ (l + 1))
  refine ⟨Bin.elem_binCirc _ hE, ?_⟩
  have h := Bin.implements_binCirc (modeTab μ) _ himp
  rw [binSel_eq_ctlSel _ μ _ (fun y hy => ?_)]
  · exact h
  · simp only [padN, if_pos hy]
    exact (finCoreX_unit walshFam absSupply_walshFam _ (Algo.hlN N) _).symm

end ListVal

end BinSel

end Gen

end Graded
