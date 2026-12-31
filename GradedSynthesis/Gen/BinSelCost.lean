import GradedSynthesis.Gen.BinSelGen
import GradedSynthesis.Gen.GenXRoot

/-!
# The cost, size and work of the generator of the binary selection (Proposition 8.2(ii))

Bounds for the generator `binR` of the description of the binary selection circuit
(`Gen/BinSelGen.lean`) in terms of the bounds of the generator `cG` of the root call on the ranks
of the root call's wires (`CallRec.CostLED`, `SizeLED`, `ShapeOKD`), as for the compiler's
`Root.selAmpR` (`Gen/GenXRoot.lean`):

* `selPB`, `callB`, `rootB`: the counted numbering of the root's wires (the rank map
  `Root.selPermR` of the interface), the description of the root call on the numbering of its
  placed wires, and the description of the root;
* `placedB_val`, `placedB_lt`, `placedB_cost_le`: the numbering of the root call's wires is
  `gSel ∘ place`, below the number `nSB` of the selector's wires, of cost at most `13 cB Z`;
* `callB_cost_le`, `callB_size_le`, `callB_shape`, `rootB_cost_le`, `rootB_wireBound`,
  `rootB_size_le`, `rootB_nGates_le`, `rootB_work_le`, `rootB_repFree`: the description of the
  root call and of the root;
* `binR_val_eq`, `binR_cost_eq`: the description `lookup ; legalised root ; lookup` and the
  decomposition of the cost;
* **`binR_cost_le`**: the arithmetic and the two lookups for operands below `2^{Z_b}`
  (`modeLkR_cost_le`), the root (`rtCost`) and the root call (`A + n · 13 cB Z`), and the
  legalisation;
* **`binR_size_le`**: `2 (30 · 2^L 2^k + 1) + 3 (Sz + rtLen + 4) + 3`;
* **`binR_work_le`**: the work of the controller, `2 (wc · 30 · 2^L 2^k + 1)` for the lookups and
  `(3 + lExtra (Sz + rtLen + 4)) (Sz (3 wc + cbound Sz + 1) + wc · rtLen + 4)` for the legalised
  root.
-/

set_option synthInstance.maxSize 65536
set_option linter.unusedSectionVars false

namespace Graded

namespace Gen

namespace BinSel


open Exec Graded.Precision Graded.Level Graded.Level.Pub Graded.Level.RtSel Graded.Round
  Graded.Depth

/-- The counted numbering of the root's wires inside `binR`. -/
def selPB (S : Root.SelN) : ℕ → Cnt ℕ := Root.selPermR (2 + (S.k + 1)) S.nW S.q

/-- The description of the root call inside `binR`. -/
def callB (S : Root.SelN) (cG : CallRec.NGen) : Cnt (Prg CRule ℕ) :=
  cG (Root.placedR (Root.rtOff S.rt) (selPB S))

/-- The description of the root inside `binR`. -/
def rootB (S : Root.SelN) (fmR : ℕ → ℕ → ℕ → ℕ → Cnt Bool) (cG : CallRec.NGen) :
    Cnt (Prg CRule ℕ) :=
  Root.rootGenR S.rt fmR cG (selPB S)

/-- The description of the root inside `binR` is `rootPrgR` on the description of the root call. -/
lemma rootB_eq (S : Root.SelN) (fmR : ℕ → ℕ → ℕ → ℕ → Cnt Bool) (cG : CallRec.NGen) :
    (rootB S fmR cG).val = (Root.rootPrgR S.rt (selPB S) fmR (callB S cG).val).val := rfl

section Root

variable (q : ℕ) (hl : 4095 ≤ Fintype.card (Fin q)) (l : ℕ)

local notation "nq" => Fintype.card (Fin q)

local notation "AWq" => AW (plan nq) (kk nq + 1) ((l + 1) - (l + 1) / 2) ((l + 1) / 2)
  (ScRt nq (l + 1))

local notation "CWq" => Plan.CW (plan nq) (kk nq + 1) ((l + 1) - (l + 1) / 2)
  ((l + 1) / 2) 0 (ScRt nq (l + 1))

include hl

/-- The numbers of the root's wires are below the number of the selector's wires. -/
lemma gSel_lt (v : AWq) :
    gSel q hl l v < 2 + ((l + 1) + (q + concWork nq)) + Fintype.card (TWRt nq (l + 1)) :=
  (Rk.rk (Sum.map (ePWS (Fin q) (eDataX _ hl) (ωX hl) (l + 1)) id
    (Sum.map id (Algo.eTX nq (l + 1)) v) :
      SW (l + 1) (Fin q ⊕ Fin (concWork nq)) (Fintype.card (TWRt nq (l + 1))))).isLt

/-- The numbering of the root call's wires inside `binR` is `gSel ∘ place` on their ranks. -/
lemma placedB_val (v : CWq) :
    (Root.placedR (Root.rtOff (Root.SelN.of q l).rt) (selPB (Root.SelN.of q l)) (Rk.rk v)).val =
      gSel q hl l (place (plan nq) (kk nq + 1) ((l + 1) - (l + 1) / 2) ((l + 1) / 2)
        (ScRt nq (l + 1)) v) :=
  Root.placedR_val (plan nq) (kk nq + 1) ((l + 1) - (l + 1) / 2) ((l + 1) / 2)
    (ScRt nq (l + 1)) (gSel q hl l) (selPB (Root.SelN.of q l)) (selPermR_val_gSel q hl l) v

/-- The numbers of the root call's wires are below the number of the selector's wires. -/
lemma placedB_lt {r : ℕ} (hr : r < Rk.card CWq) :
    (Root.placedR (Root.rtOff (Root.SelN.of q l).rt) (selPB (Root.SelN.of q l)) r).val <
      2 + ((l + 1) + (q + concWork nq)) + Fintype.card (TWRt nq (l + 1)) := by
  have e : r = ((Rk.rk (Rk.unrk ⟨r, hr⟩ : CWq) : Fin (Rk.card CWq)) : ℕ) := by
    rw [Rk.rk_unrk]
  rw [e, placedB_val]
  exact gSel_lt q hl l _

/-- The numbering of the root call's wires costs at most `13 cB Z` on their ranks. -/
lemma placedB_cost_le {Z : ℕ} (hZ : (Root.SelN.of q l).rt.sz < 2 ^ Z)
    (hZ' : 2 + ((l + 1) + (q + concWork nq)) + Fintype.card (TWRt nq (l + 1)) < 2 ^ Z) {r : ℕ}
    (hr : r < Rk.card CWq) :
    (Root.placedR (Root.rtOff (Root.SelN.of q l).rt) (selPB (Root.SelN.of q l)) r).cost ≤
      13 * cB Z := by
  have hcard := Root.card_AWq q hl l
  have h := Root.placedR_cost_le (plan nq) (kk nq + 1) ((l + 1) - (l + 1) / 2) ((l + 1) / 2)
    (ScRt nq (l + 1)) hZ (selPB (Root.SelN.of q l)) (7 * cB Z)
    (fun a ha => by
      simp only [selPB, Root.SelN.of_k, Root.SelN.of_nW, Root.SelN.of_q]
      exact Root.selPermR_cost_le (by omega) (by omega) (by omega)) hr
  exact le_trans (b := 6 * cB Z + 7 * cB Z) h (by omega)


/-- **The cost of the description of the root call** inside the binary selection. -/
theorem callB_cost_le {Z : ℕ} (hZ : (Root.SelN.of q l).rt.sz < 2 ^ Z)
    (hZ' : 2 + ((l + 1) + (q + concWork nq)) + Fintype.card (TWRt nq (l + 1)) < 2 ^ Z)
    {cG : CallRec.NGen} {A n : ℕ} (hG : CallRec.CostLED Z (Rk.card CWq) cG A n) :
    (callB (Root.SelN.of q l) cG).cost ≤ A + n * (13 * cB Z) :=
  hG _ _ (fun _ hr => lt_trans (placedB_lt q hl l hr) hZ')
    (fun _ hr => placedB_cost_le q hl l hZ hZ' hr)

/-- **The size of the description of the root call** inside the binary selection. -/
theorem callB_size_le {Z : ℕ}
    (hZ' : 2 + ((l + 1) + (q + concWork nq)) + Fintype.card (TWRt nq (l + 1)) < 2 ^ Z)
    {cG : CallRec.NGen} {Sz : ℕ} (hG : CallRec.SizeLED Z (Rk.card CWq) cG Sz) :
    Prg.size CRule.sem (callB (Root.SelN.of q l) cG).val ≤ Sz :=
  hG _ (fun _ hr => lt_trans (placedB_lt q hl l hr) hZ')

/-- **The shape of the description of the root call** inside the binary selection. -/
theorem callB_shape {Z : ℕ}
    (hZ' : 2 + ((l + 1) + (q + concWork nq)) + Fintype.card (TWRt nq (l + 1)) < 2 ^ Z)
    {cG : CallRec.NGen} (hG : CallRec.ShapeOKD Z (Rk.card CWq) cG) :
    Prg.RepFree (callB (Root.SelN.of q l) cG).val ∧
      Prg.WireBound (2 ^ Z) (callB (Root.SelN.of q l) cG).val :=
  hG _ (fun _ hr => lt_trans (placedB_lt q hl l hr) hZ')

/-- **The cost of the description of the root** inside the binary selection: the offsets, the
description of the root call and `rtCost` with the numbering of cost `7 cB Z`. -/
theorem rootB_cost_le {Z cf : ℕ} (hZ : (Root.SelN.of q l).rt.sz < 2 ^ Z)
    (hZ' : 2 + ((l + 1) + (q + concWork nq)) + Fintype.card (TWRt nq (l + 1)) < 2 ^ Z)
    (fmR : ℕ → ℕ → ℕ → ℕ → Cnt Bool)
    (hf : ∀ a b i j, a < 2 ^ (Root.SelN.of q l).rt.Lr → b < 2 ^ (Root.SelN.of q l).rt.Lc →
      i < (Root.SelN.of q l).rt.w → j < (Root.SelN.of q l).rt.w → (fmR a b i j).cost ≤ cf)
    (cG : CallRec.NGen) :
    (rootB (Root.SelN.of q l) fmR cG).cost ≤
      ((Root.SelN.of q l).rt.Lr + (Root.SelN.of q l).rt.Lc + 27) * cB Z +
        (callB (Root.SelN.of q l) cG).cost + Root.rtCost (Root.SelN.of q l).rt Z (7 * cB Z) cf := by
  have hcard := Root.card_AWq q hl l
  have hA := Root.card_AW_eq (plan nq) (kk nq + 1) ((l + 1) - (l + 1) / 2) ((l + 1) / 2)
    (ScRt nq (l + 1))
  exact Root.rootGenR_cost_le (Root.SelN.of q l).rt fmR cG (selPB (Root.SelN.of q l)) hZ
    (fun a ha => by
      simp only [selPB, Root.SelN.of_k, Root.SelN.of_nW, Root.SelN.of_q]
      have ha' : a < Rk.card AWq := by
        have : a ≤ (Root.rtOff (Root.SelN.of q l).rt).oAux := ha
        have e : (Root.rtOff (Root.SelN.of q l).rt).oAux + 1 = Rk.card AWq := hA.symm
        omega
      exact Root.selPermR_cost_le (by omega) (by omega) (by omega)) hf

/-- **The wires of the description of the root** inside the binary selection are below `2^Z`. -/
theorem rootB_wireBound {Z : ℕ}
    (hZ' : 2 + ((l + 1) + (q + concWork nq)) + Fintype.card (TWRt nq (l + 1)) < 2 ^ Z)
    (fmR : ℕ → ℕ → ℕ → ℕ → Cnt Bool) (cG : CallRec.NGen)
    (hw : Prg.WireBound (2 ^ Z) (callB (Root.SelN.of q l) cG).val) :
    Prg.WireBound (2 ^ Z) (rootB (Root.SelN.of q l) fmR cG).val := by
  rw [rootB_eq]
  exact Root.rootPrgR_wireBound (plan nq) (kk nq + 1) ((l + 1) - (l + 1) / 2) ((l + 1) / 2)
    (ScRt nq (l + 1)) (gSel q hl l) (selPB (Root.SelN.of q l)) (selPermR_val_gSel q hl l) fmR
    _ (2 ^ Z) (fun v => lt_trans (gSel_lt q hl l v) hZ') hw

end Root

/-- The description of the root has no repetition node when that of the root call has none. -/
lemma rootB_repFree (S : Root.SelN) (fmR : ℕ → ℕ → ℕ → ℕ → Cnt Bool) (cG : CallRec.NGen)
    (h : Prg.RepFree (callB S cG).val) : Prg.RepFree (rootB S fmR cG).val := by
  rw [rootB_eq]
  simp only [Root.rootPrgR, val_bind, Amp.gatesN_val, Amp.seqN_val]
  exact ⟨trivial, h, trivial⟩

/-- The size of the description of the root: that of the root call and `rtLen + 4`. -/
lemma rootB_size_le (S : Root.SelN) (fmR : ℕ → ℕ → ℕ → ℕ → Cnt Bool) (cG : CallRec.NGen) :
    Prg.size CRule.sem (rootB S fmR cG).val ≤
      Prg.size CRule.sem (callB S cG).val + Root.rtLen S.rt + 4 := by
  rw [rootB_eq]
  exact Root.rootPrgR_size_le S.rt (selPB S) fmR _

/-- The gates of the description of the root: those of the root call and `rtLen`. -/
lemma rootB_nGates_le (S : Root.SelN) (fmR : ℕ → ℕ → ℕ → ℕ → Cnt Bool) (cG : CallRec.NGen) :
    Prg.nGates (rootB S fmR cG).val ≤ Prg.nGates (callB S cG).val + Root.rtLen S.rt := by
  rw [rootB_eq]
  exact Root.rootPrgR_nGates_le S.rt (selPB S) fmR _

/-- The work of the controller on the description of the root. -/
lemma rootB_work_le (wc : ℕ) (S : Root.SelN) (fmR : ℕ → ℕ → ℕ → ℕ → Cnt Bool)
    (cG : CallRec.NGen) :
    Prg.work CRule.sem wc (rootB S fmR cG).val ≤
      Prg.work CRule.sem wc (callB S cG).val + wc * Root.rtLen S.rt + 4 := by
  rw [rootB_eq]
  exact Root.rootPrgR_work_le wc S.rt (selPB S) fmR _


/-! ### The binary selection -/

/-- The number of the selector's wires of `binR`. -/
def nSB (S : Root.SelN) : ℕ := 2 + ((S.k + 1) + (S.q + S.nW)) + S.t

/-- The mode lookup inside `binR`. -/
def lkB (S : Root.SelN) (k m : ℕ) (μR : ℕ → ℕ → ℕ → Cnt Bool) : Cnt (List (Gate ℕ)) :=
  modeLkR (S.k + 1) k m μR (fun i => addN (nSB S) i) (fun j => addN 2 j) pure
    (fun r => addN (nSB S + k) r)

/-- **The description of the binary selection**: lookup, legalised root, lookup. -/
lemma binR_val_eq (S : Root.SelN) (k m : ℕ) (μR : ℕ → ℕ → ℕ → Cnt Bool)
    (fmR : ℕ → ℕ → ℕ → ℕ → Cnt Bool) (cG : CallRec.NGen) :
    (binR S k m μR fmR cG).val = Prg.seq (Prg.gates (lkB S k m μR).val)
      (Prg.seq (Prg.legalP (rootB S fmR cG).val) (Prg.gates (lkB S k m μR).val)) := by
  simp only [binR, val_bind, addN_val, Amp.seqN_val, Amp.gatesN_val, Prg.legalPC_val, lkB, nSB,
    rootB, selPB]

/-- **The cost of the generator of the binary selection**, part by part. -/
lemma binR_cost_eq (S : Root.SelN) (k m : ℕ) (μR : ℕ → ℕ → ℕ → Cnt Bool)
    (fmR : ℕ → ℕ → ℕ → ℕ → Cnt Bool) (cG : CallRec.NGen) :
    (binR S k m μR fmR cG).cost = cN S.k 1 + cN 2 (S.k + 1) + cN S.q S.nW +
      cN (S.k + 1) (S.q + S.nW) + cN 2 ((S.k + 1) + (S.q + S.nW)) +
      cN (2 + ((S.k + 1) + (S.q + S.nW))) S.t + cN (nSB S) k + (lkB S k m μR).cost +
      (rootB S fmR cG).cost + (Prg.legalPC (rootB S fmR cG).val).cost + 3 := by
  simp only [binR, cost_bind, addN_cost, addN_val, Amp.seqN_cost, Amp.gatesN_cost, lkB, nSB,
    rootB, selPB]
  ring

section Bounds

variable (q : ℕ) (hl : 4095 ≤ Fintype.card (Fin q)) (l : ℕ)

local notation "nq" => Fintype.card (Fin q)

local notation "CWq" => Plan.CW (plan nq) (kk nq + 1) ((l + 1) - (l + 1) / 2)
  ((l + 1) / 2) 0 (ScRt nq (l + 1))

/-- The sizes of the binary selection at the label width `l + 1`. -/
local notation "SB" => Root.SelN.of q l

include hl

/-- **The cost of the generator of the binary selection** from the bounds of the generator `cG`
of the root call on the ranks of the root call's wires (`CallRec.CostLED`, `SizeLED`,
`ShapeOKD` at the bit length `Z`), for the lookup's operands below `2^{Z_b}`, the root matrices
of cost at most `c_f` and the mode table of cost at most `c_μ`. -/
theorem binR_cost_le {Z Zb cf cμ A n Sz : ℕ} (k m : ℕ) (μR : ℕ → ℕ → ℕ → Cnt Bool)
    (fmR : ℕ → ℕ → ℕ → ℕ → Cnt Bool) (cG : CallRec.NGen)
    (hZ : (SB).rt.sz < 2 ^ Z) (hZ' : nSB (SB) < 2 ^ Z) (hZb : (l + 1) + k + 2 ≤ Zb)
    (hZb' : nSB (SB) + k + Rk.card (Bin.LkT (Bin.rL (l + 1)) (Bin.cL (l + 1)) k) < 2 ^ Zb)
    (hm : m < 2 ^ Zb)
    (hf : ∀ a b i j, a < 2 ^ (SB).rt.Lr → b < 2 ^ (SB).rt.Lc → i < (SB).rt.w → j < (SB).rt.w →
      (fmR a b i j).cost ≤ cf)
    (hμ : ∀ v b j, v < m → b < 2 ^ k → j < 2 → (μR v b j).cost ≤ cμ)
    (hG : CallRec.CostLED Z (Rk.card CWq) cG A n) (hS : CallRec.SizeLED Z (Rk.card CWq) cG Sz)
    (hSh : CallRec.ShapeOKD Z (Rk.card CWq) cG) :
    (binR (SB) k m μR fmR cG).cost ≤
      7 * cB Zb + 2 ^ 12 * (2 ^ (l + 1) * 2 ^ k) * ((Zb + 1) * (cB Zb + (cB Zb + cμ) + 1)) +
      (((SB).rt.Lr + (SB).rt.Lc + 27) * cB Z + (A + n * (13 * cB Z)) +
        Root.rtCost (SB).rt Z (7 * cB Z) cf) +
      ((Sz + Root.rtLen (SB).rt) * (3 * cB Z + 8) + (Sz + Root.rtLen (SB).rt + 4)) + 3 := by
  have hnS : nSB (SB) = 2 + ((l + 1) + (q + concWork nq)) + Fintype.card (TWRt nq (l + 1)) := rfl
  have hcLk := card_LkT (Lr := Bin.rL (l + 1)) (Lc := Bin.cL (l + 1)) (k := k)
  have hlt : ∀ x, x ≤ nSB (SB) + k → x < 2 ^ Zb := fun x hx => by omega
  -- the arithmetic
  have a1 := cN_le_cB (Z := Zb) (a := (SB).k) (b := 1)
    (hlt _ (by simp only [Root.SelN.of_k]; omega))
    (hlt _ (by omega))
  have a2 := cN_le_cB (Z := Zb) (a := 2) (b := (SB).k + 1) (hlt _ (by omega))
    (hlt _ (by simp only [Root.SelN.of_k]; omega))
  have a3 := cN_le_cB (Z := Zb) (a := (SB).q) (b := (SB).nW)
    (hlt _ (by simp only [Root.SelN.of_q]; omega))
    (hlt _ (by simp only [Root.SelN.of_nW]; omega))
  have a4 := cN_le_cB (Z := Zb) (a := (SB).k + 1) (b := (SB).q + (SB).nW)
    (hlt _ (by simp only [Root.SelN.of_k]; omega))
    (hlt _ (by simp only [Root.SelN.of_q, Root.SelN.of_nW]; omega))
  have a5 := cN_le_cB (Z := Zb) (a := 2) (b := ((SB).k + 1) + ((SB).q + (SB).nW)) (hlt _ (by omega))
    (hlt _ (by simp only [Root.SelN.of_k, Root.SelN.of_q, Root.SelN.of_nW]; omega))
  have a6 := cN_le_cB (Z := Zb) (a := 2 + (((SB).k + 1) + ((SB).q + (SB).nW))) (b := (SB).t)
    (hlt _ (by simp only [Root.SelN.of_k, Root.SelN.of_q, Root.SelN.of_nW]; omega))
    (hlt _ (by simp only [Root.SelN.of_t]; omega))
  have a7 := cN_le_cB (Z := Zb) (a := nSB (SB)) (b := k) (hlt _ (by omega)) (hlt _ (by omega))
  -- the lookup
  have hlk : (lkB (SB) k m μR).cost ≤
      2 ^ 12 * (2 ^ (l + 1) * 2 ^ k) * ((Zb + 1) * (cB Zb + (cB Zb + cμ) + 1)) := by
    refine modeLkR_cost_le (Z := Zb) (c := cB Zb + cμ) (l + 1) k m μR _ _ _ _ hZb (by omega) hm
      (fun i hi => ?_) (fun i hi => ?_) (fun i _ => by simp) (fun r hr => ?_)
      (fun v b j hv hb hj => (hμ v b j hv hb hj).trans (by omega))
    · have := cN_le_cB (show nSB (SB) < 2 ^ Zb by omega) (show i < 2 ^ Zb by omega)
      simp only [addN_cost]; omega
    · have := cN_le_cB (show 2 < 2 ^ Zb by omega) (show i < 2 ^ Zb by omega)
      simp only [addN_cost]; omega
    · have := cN_le_cB (show nSB (SB) + k < 2 ^ Zb by omega) (show r < 2 ^ Zb by omega)
      simp only [addN_cost]; omega
  -- the root
  have hr := rootB_cost_le q hl l hZ hZ' fmR hf cG
  have hc := callB_cost_le q hl l hZ hZ' hG
  have hsz := callB_size_le q hl l hZ' hS
  obtain ⟨-, hwb⟩ := callB_shape q hl l hZ' hSh
  -- the legalisation
  have hlg := Prg.legalPC_cost_le _ (rootB_wireBound q hl l hZ' fmR cG hwb)
  have hn1 := rootB_nGates_le (SB) fmR cG
  have hn2 := Root.nGates_le_size CRule.sem (callB (SB) cG).val
  have hs1 := rootB_size_le (SB) fmR cG
  have hn3 : Prg.nGates (rootB (SB) fmR cG).val * (3 * cB Z + 8) ≤
      (Sz + Root.rtLen (SB).rt) * (3 * cB Z + 8) := Nat.mul_le_mul_right _ (by omega)
  rw [binR_cost_eq]
  omega

/-- **The size of the description of the binary selection**: the two lookups (at most
`30 · 2^L 2^k` gates each) and the legalised description of the root (at most three times the
size of the root, `Sz + rtLen + 4`). -/
theorem binR_size_le {Z Sz : ℕ} (k m : ℕ) (μR : ℕ → ℕ → ℕ → Cnt Bool)
    (fmR : ℕ → ℕ → ℕ → ℕ → Cnt Bool) (cG : CallRec.NGen) (hZ' : nSB (SB) < 2 ^ Z)
    (hS : CallRec.SizeLED Z (Rk.card CWq) cG Sz) :
    Prg.size LRule.sem (binR (SB) k m μR fmR cG).val ≤
      2 * (30 * (2 ^ (l + 1) * 2 ^ k) + 1) + 3 * (Sz + Root.rtLen (SB).rt + 4) + 3 := by
  have hsz := callB_size_le q hl l hZ' hS
  have hs1 := rootB_size_le (SB) fmR cG
  have hs2 := Prg.size_legalP_le (rootB (SB) fmR cG).val
  have hl1 := length_modeLkR_le ((SB).k + 1) k m μR
    (fun i => addN (nSB (SB)) i) (fun j => addN 2 j) pure
    (fun r => addN (nSB (SB) + k) r)
  simp only [Root.SelN.of_k] at hl1
  rw [binR_val_eq]
  simp only [Prg.size, lkB, Root.SelN.of_k]
  omega

/-- **The work of the controller on the description of the binary selection**: the two lookups
and the legalised description of the root (`Root.work_legalP_le`), whose work is at most
`Sz (3 wc + cbound Sz + 1) + wc · rtLen + 4` before the legalisation. -/
theorem binR_work_le (wc : ℕ) {Z Sz : ℕ} (k m : ℕ) (μR : ℕ → ℕ → ℕ → Cnt Bool)
    (fmR : ℕ → ℕ → ℕ → ℕ → Cnt Bool) (cG : CallRec.NGen) (hZ' : nSB (SB) < 2 ^ Z)
    (hS : CallRec.SizeLED Z (Rk.card CWq) cG Sz) (hSh : CallRec.ShapeOKD Z (Rk.card CWq) cG) :
    Prg.work LRule.sem wc (binR (SB) k m μR fmR cG).val ≤
      2 * (wc * (30 * (2 ^ (l + 1) * 2 ^ k)) + 1) +
        (3 + Root.lExtra (Sz + Root.rtLen (SB).rt + 4)) *
          (Sz * (3 * wc + CRule.cbound Sz + 1) + wc * Root.rtLen (SB).rt + 4) + 2 := by
  have hsz := callB_size_le q hl l hZ' hS
  obtain ⟨hrf, -⟩ := callB_shape q hl l hZ' hSh
  have hs1 := rootB_size_le (SB) fmR cG
  have hw1 := rootB_work_le wc (SB) fmR cG
  have hw2 := Prg.work_le_size CRule.sem (fun _ _ h => cbound_mono' h) wc
    (callB (SB) cG).val hrf
  have hw3 : Prg.size CRule.sem (callB (SB) cG).val *
      (3 * wc + CRule.sem.bound (Prg.size CRule.sem (callB (SB) cG).val) + 1) ≤
      Sz * (3 * wc + CRule.cbound Sz + 1) :=
    Nat.mul_le_mul hsz (Nat.add_le_add_right (Nat.add_le_add_left (cbound_mono' hsz) _) _)
  have hwl := Root.work_legalP_le wc (Sz + Root.rtLen (SB).rt + 4)
    (rootB (SB) fmR cG).val (by omega)
  have hw4 : Prg.work CRule.sem wc (rootB (SB) fmR cG).val ≤
      Sz * (3 * wc + CRule.cbound Sz + 1) + wc * Root.rtLen (SB).rt + 4 := by
    omega
  have hw5 := Nat.mul_le_mul_left (3 + Root.lExtra (Sz + Root.rtLen (SB).rt + 4)) hw4
  have hl1 := length_modeLkR_le ((SB).k + 1) k m μR
    (fun i => addN (nSB (SB)) i) (fun j => addN 2 j) pure
    (fun r => addN (nSB (SB) + k) r)
  simp only [Root.SelN.of_k] at hl1
  have hl2 := Nat.mul_le_mul_left wc hl1
  rw [binR_val_eq]
  simp only [Prg.work, lkB, Root.SelN.of_k]
  omega

end Bounds


end BinSel

end Gen

end Graded
