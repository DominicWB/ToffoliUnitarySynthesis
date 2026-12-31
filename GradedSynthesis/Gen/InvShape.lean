import GradedSynthesis.Gen.InvMain

/-!
# The shape of the description of an invocation (Theorem 2.2)

The description `invR` of an invocation (Gen/InvMain.lean) is built from gate blocks, one
consumption node and sequences around the descriptions of the child calls: it has no repetition
node (`Prg.RepFree`), and every wire it emits is a value of the numbering `gR` of the
invocation's wires (through the rank functions of the wire families), so all its wires are below
`2^Z` when the numbering is (`Prg.WireBound`).

* **`invR_shapeOK`**: `CallRec.ShapeOK Z (invR …)` when every child generator satisfies
  `CallRec.ShapeOK Z`.
-/

set_option linter.unusedSectionVars false
set_option synthInstance.maxSize 65536

namespace Graded

namespace Gen

namespace InvG

open Exec Graded.Level Graded.Round Graded.Depth Graded.Prog Graded.Supply Graded.Bank

/-! ### No repetition -/

lemma repFree_modeR (mdN : ℕ → Cnt ℕ) (enN : Cnt ℕ) (body : Cnt (Prg CRule ℕ))
    (hb : Prg.RepFree body.val) : Prg.RepFree (modeR mdN enN body).val := by
  simp only [modeR, val_bind, val_pure]
  exact ⟨trivial, hb, trivial⟩

lemma repFree_nodeR (h j nCW : ℕ) (q4N : ℕ → Cnt ℕ) (waN weN : Cnt ℕ) (anSN anGN : ℕ → Cnt ℕ)
    (w1 core w2 : Cnt (Prg CRule ℕ)) (h1 : Prg.RepFree w1.val) (hc : Prg.RepFree core.val)
    (h2 : Prg.RepFree w2.val) :
    Prg.RepFree (nodeR h j nCW q4N waN weN anSN anGN w1 core w2).val := by
  simp only [nodeR, val_bind, val_pure]
  exact ⟨trivial, h1, trivial, hc, trivial, h2, trivial⟩

lemma repFree_wordR (u β t : ℕ) (μN sdN datN scN : ℕ → Cnt ℕ) (weN : Cnt ℕ) (i : ℕ)
    (ldR : Cnt (List (Gate ℕ))) : Prg.RepFree (wordR u β t μN sdN datN scN weN i ldR).val := by
  simp only [wordR, val_bind, val_pure]
  trivial

lemma repFree_supR (N : SupN) (F : SupF) : Prg.RepFree (supR N F).val := by
  simp only [supR, feedR, val_bind, val_pure]
  exact ⟨⟨trivial, ⟨trivial, trivial, ⟨trivial, trivial, trivial⟩, trivial⟩, trivial⟩, trivial⟩

/-- **A numbering by values of `gR`**: every value of `gR'` is a value of `gR`. -/
def NumOf (gR gR' : ℕ → Cnt ℕ) : Prop := ∀ x, ∃ y, (gR' x).val = (gR y).val

lemma numOf_comp (gR : ℕ → Cnt ℕ) (a : ℕ → Cnt ℕ) (b : ℕ → Cnt ℕ) :
    NumOf gR (fun x => do let y ← a x; numC gR (b y)) :=
  fun x => ⟨(b (a x).val).val, rfl⟩

lemma repFree_slotG (S : ISz) (O : CWgO) (nS o6 wa we : ℕ) (R : IRk) (D : IPl)
    (chG : Fin (2 ^ S.hc) → CallRec.NGen) (gR : ℕ → Cnt ℕ)
    (hch : ∀ (i : Fin (2 ^ S.hc)) (gR' : ℕ → Cnt ℕ), NumOf gR gR' →
      Prg.RepFree (chG i gR').val)
    (r : ℕ) : Prg.RepFree (slotG S O nS o6 wa we R D chG gR r).val := by
  simp only [slotG, val_bind]
  refine repFree_tsR _ _ _ _ _ _ _ _ _ _ (repFree_slotR _ _ _ _ _ _ fun d => ?_)
  split
  · unfold chSel
    split
    · exact hch _ _ (numOf_comp gR _ _)
    · trivial
  · trivial

/-- **The description of an invocation has no repetition node** when the child descriptions have
none. -/
theorem repFree_invR (S : ISz) (R : IRk) (D : IPl) (T : IDs)
    (chG : Fin (2 ^ S.hc) → CallRec.NGen) (gR : ℕ → Cnt ℕ)
    (hch : ∀ (i : Fin (2 ^ S.hc)) (gR' : ℕ → Cnt ℕ), NumOf gR gR' →
      Prg.RepFree (chG i gR').val) :
    Prg.RepFree (invR S R D T chG gR).val := by
  simp only [invR, val_bind]
  exact repFree_modeR _ _ _ ⟨trivial, repFree_supR _ _, repFree_nodeR _ _ _ _ _ _ _ _ _ _ _
    (repFree_wordR _ _ _ _ _ _ _ _ _ _)
    (repFree_coreR _ _ fun i => repFree_slotG _ _ _ _ _ _ _ _ _ _ hch _)
    (repFree_wordR _ _ _ _ _ _ _ _ _ _), trivial⟩

/-! ### The wires -/

section WB

variable {l : ℕ} (P : Plan l) (hl : 4095 ≤ l) (h : ℕ) (hh : h ≤ kk l) (hT : h ≤ P.top)
  (Lr Lc Li : ℕ) (Scc : Type) [Fintype Scc] [DecidableEq Scc] [Rk Scc]
  (desc : P.DescF (F := walshFam l) (h + 1) Lr Lc Li)
  {R : IRk} (hR : R.OK P hl h hh Lr Lc Li Scc) {D : IPl} (hD : D.OK P h hT) {T : IDs}
  (hT' : T.OK P hl h Lr Lc Li desc)
  (f : IW P h Lr Lc Li Scc → ℕ) (gR : ℕ → Cnt ℕ) (hg : ∀ w, (gR (Rk.rk w)).val = f w)

include hR hg in
lemma wireBound_slotG (chG : Fin (2 ^ hcL l h) → CallRec.NGen) {B : ℕ} (hf : ∀ v, f v < B)
    (hch : ∀ (i : Fin (2 ^ hcL l h)) (gR' : ℕ → Cnt ℕ), NumOf gR gR' →
      Prg.WireBound B (chG i gR').val) (i : Fin (2 ^ hcL l h)) :
    Prg.WireBound B (slotG (ISz.of P h Lr Lc Li Scc) (CWgO.ofN (ISz.of P h Lr Lc Li Scc).cw)
      (2 ^ hcL l h) (hcL l h + 6) (f (waW P h Lr Lc Li Scc)) (f (enW P h Lr Lc Li Scc)) R D chG gR
      i).val := by
  have hc : decide ((i : ℕ) < 2 ^ hcL l h) = true := decide_eq_true i.isLt
  simp only [slotG, val_bind, addN_val, subC_val, ltC_val, hc, ↓reduceIte]
  refine wireBound_tsR f (qI P h Lr Lc Li Scc) (waW P h Lr Lc Li Scc) (enW P h Lr Lc Li Scc)
    (tsW P h Lr Lc Li Scc) (colF l h i) (colF l h i.rev) _ _ (nm gR R.ts)
    (Gen.Level.colFBitR i) (Gen.Level.colFBitR (2 ^ hcL l h - (i + 1)))
    (tsN_val P hl h hh Lr Lc Li Scc hR f gR hg) (wkN_val P hl h hh Lr Lc Li Scc hR f gR hg)
    (fun k => numC_val hg (hR.ts k)) (fun k => Gen.Level.colFBitR_val l h i k)
    (fun k => Gen.Level.colFBitR_val l h i.rev k) _ hf ?_
  rw [nRo_eq_rk P h Lr Lc Li Scc]
  exact wireBound_slotR' (h := hcL l h) Scc (nbOf h) (P.wid h) (f ∘ chPl P h Lr Lc Li Scc i) _
    (fun v => numC_val hg (hR.chPl i v)) (colF l h i) (Gen.Level.colFBitR i)
    (fun k => Gen.Level.colFBitR_val l h i k) _ (colF l h i.rev) _ _
    (gxR_val _ _ _ _ (fun k => Gen.Level.colFBitR_val l h i k)
      (fun k => Gen.Level.colFBitR_val l h i.rev k)) (fun v => hf _) fun d => by
    rw [chSel_fin]
    exact hch i _ (numOf_comp gR _ _)

include hR hD hT' hg in
/-- **The wires of the description of an invocation are below `B`** when the numbering is and the
child descriptions (for numberings by values of `gR`) are. -/
theorem wireBound_invR (chG : Fin (2 ^ hcL l h) → CallRec.NGen) {B : ℕ} (hf : ∀ v, f v < B)
    (hch : ∀ (i : Fin (2 ^ hcL l h)) (gR' : ℕ → Cnt ℕ), NumOf gR gR' →
      Prg.WireBound B (chG i gR').val) :
    Prg.WireBound B (invR (ISz.of P h Lr Lc Li Scc) R D T chG gR).val := by
  have hwa : (numC gR (R.md 1)).val = f (waW P h Lr Lc Li Scc) := numC_val hg (hR.md 1)
  have hwe : (numC gR R.en).val = f (enW P h Lr Lc Li Scc) := numC_val hg hR.en
  have hsx : (numC gR R.sax).val = f (sax P h Lr Lc Li Scc) := numC_val hg hR.sax
  have hprep := Ext.gPrepR_val f (yiCh P h Lr Lc Li Scc) (iRI P h Lr Lc Li Scc)
    (eW' P h Lr Lc Li Scc) (gW' P h Lr Lc Li Scc) (nm gR R.yi) (nm gR R.iR) (nm gR R.e)
    (nm gR R.g) (fun i => numC_val hg (hR.yi i)) (fun a => numC_val hg (hR.iR a))
    (fun b => numC_val hg (hR.e b)) (fun p => numC_val hg (hR.g p))
  have hsup := wireBound_supR (P.wid_pos h)
    (supOK_I P hl h hh hT Lr Lc Li Scc desc hR hD hT' f gR hg) (hHn h) hf
  have hword : ∀ i : Fin 2, Prg.WireBound B (wordR (uB l h) (bB l h) (tW l) (nm gR R.wmu)
      (nm gR R.wsd) (nm gR R.dat) (nm gR R.wsc) (pure (f (enW P h Lr Lc Li Scc))) i
      (Ext.extReadR Lr Lc (Lch P h Li) (Level.rS l h) (T.sd i) (nm gR R.g) (nm gR R.iC)
        (nm gR R.swd) (f (sax P h Lr Lc Li Scc)) (nm gR R.wsd))).val := fun i =>
    wireBound_wordR f (wLay P hl h hh Lr Lc Li Scc) (qW_ne_zero hl (Nat.lt_succ_of_le hh)) i
      (ldI P hl h Lr Lc Li Scc desc i) _ _ _ _ _ _ (fun k => numC_val hg (hR.wmu k))
      (fun k => numC_val hg (hR.wsd k)) (fun v => numC_val hg (hR.dat v))
      (fun v => numC_val hg (hR.wsc v)) rfl
      (Ext.extReadR_val f (sdT P hl h Lr Lc Li desc i) (gW' P h Lr Lc Li Scc)
        (fun c => CallW.ro (RoC.iC c)) (swd P h Lr Lc Li Scc) (sax P h Lr Lc Li Scc)
        (wsd P h Lr Lc Li Scc) (T.sd i) _ _ _ _ (fun a l b k => hT'.sd i a l b k)
        (fun p => numC_val hg (hR.g p)) (fun c => numC_val hg (hR.iC c))
        (fun q => numC_val hg (hR.swd q)) (fun k => numC_val hg (hR.wsd k))) hf
  have hcore : Prg.WireBound B (coreR (2 ^ hcL l h) (slotG (ISz.of P h Lr Lc Li Scc)
      (CWgO.ofN (ISz.of P h Lr Lc Li Scc).cw) (2 ^ hcL l h) (hcL l h + 6)
      (f (waW P h Lr Lc Li Scc)) (f (enW P h Lr Lc Li Scc)) R D chG gR)).val :=
    wireBound_coreR _ _ fun i => wireBound_slotG P hl h hh Lr Lc Li Scc hR f gR hg chG hf
      hch i
  have hnode := wireBound_nodeR f (nlI P h Lr Lc Li Scc) (nm gR R.q4)
    (pure (f (waW P h Lr Lc Li Scc))) (pure (f (enW P h Lr Lc Li Scc))) (nm gR R.anS)
    (nm gR R.anG) _ _ _ (fun v => numC_val hg (hR.q4 v)) rfl rfl (fun i => numC_val hg (hR.anS i))
    (fun i => numC_val hg (hR.anG i)) hf (hword 0) hcore (hword 1)
  simp only [invR, val_bind, addN_val, pow2C_val, Level.CWg.offC_val, hwa, hwe, hsx,
    reverseC_val, ISz.of]
  refine wireBound_modeR f CallW.md (enW P h Lr Lc Li Scc) (nm gR R.md) _ _
    (fun i => numC_val hg (hR.md i)) rfl hf ?_
  simp only [Fin.val_zero, Fin.val_one, ISz.of] at hnode
  simp only [val_pure, wireBound_seq]
  refine ⟨?_, hsup, hnode, ?_⟩
  · rw [hprep]
    exact wireBound_gates_map f hf _
  · rw [hprep, ← List.map_reverse]
    exact wireBound_gates_map f hf _

end WB

/-! ### The shape -/

section Shape

variable {l : ℕ} (P : Plan l) (hl : 4095 ≤ l) (h : ℕ) (hh : h ≤ kk l) (hT : h ≤ P.top)
  (Lr Lc Li : ℕ) (Scc : Type) [Fintype Scc] [DecidableEq Scc] [Rk Scc]
  (desc : P.DescF (F := walshFam l) (h + 1) Lr Lc Li)
  {R : IRk} (hR : R.OK P hl h hh Lr Lc Li Scc) {D : IPl} (hD : D.OK P h hT) {T : IDs}
  (hT' : T.OK P hl h Lr Lc Li desc)

include hR hD hT' in
/-- **The shape of the description of an invocation** (`CallRec.ShapeOK`): no repetition node and
all wires below `2^Z`, for every numbering with values below `2^Z`, when the child generators
have this shape. -/
theorem invR_shapeOK (Z : ℕ) (chG : Fin (2 ^ hcL l h) → CallRec.NGen)
    (hch : ∀ i, CallRec.ShapeOK Z (chG i)) :
    CallRec.ShapeOK Z (invR (ISz.of P h Lr Lc Li Scc) R D T chG) := by
  intro gR hgZ
  have hbd : ∀ gR', NumOf gR gR' → ∀ r, (gR' r).val < 2 ^ Z := fun gR' hn r => by
    obtain ⟨y, hy⟩ := hn r
    rw [hy]
    exact hgZ y
  refine ⟨repFree_invR _ _ _ _ _ _ fun i gR' hn => ((hch i) gR' (hbd gR' hn)).1, ?_⟩
  exact wireBound_invR P hl h hh hT Lr Lc Li Scc desc hR hD hT' (fun w => (gR (Rk.rk w)).val) gR
    (fun _ => rfl) chG (fun v => hgZ _) fun i gR' hn => ((hch i) gR' (hbd gR' hn)).2

end Shape

end InvG

end Gen

end Graded
