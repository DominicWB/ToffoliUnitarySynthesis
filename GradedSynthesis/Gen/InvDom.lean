import GradedSynthesis.Gen.InvSize

/-!
# The description of an invocation on the ranks of its wires (Theorem 2.2)

The recursion of the call circuits bounds the numbering of the wires of a call only on the ranks
of its wires (`CallRec.ShapeOKD`, `CallRec.SizeLED`, domain `D`). The description `invR` of an
invocation (Gen/InvMain.lean) evaluates its numbering `gR` only through the rank functions of
its wire families, and its child descriptions only through the child numberings `chNum`, which
send the ranks of the wires of a child call to ranks of wires of the invocation
(`chNum`, `child_ok`). Hence:

* `repFree_invR'`, `size_supR_le'`, `invR_sizeLE'`: the repetition-freeness and the size bound
  with the child descriptions and the counted families constrained only on the ranks they are
  evaluated at;
* **`invR_shapeOKD`**: `CallRec.ShapeOKD Z |IW|` of the description of the invocation of `P` at
  height `h + 1` when the child generators satisfy `CallRec.ShapeOKD Z |CW_child|`;
* **`invR_sizeLED_I`**: `CallRec.SizeLED Z |IW|` with the bound `sizeI` plus `3 · 2^{hc}` times
  the child bound.
-/

set_option linter.unusedSectionVars false
set_option synthInstance.maxSize 65536

namespace Graded

namespace Gen

namespace InvG

open Exec Graded.Level Graded.Round Graded.Depth Graded.Prog Graded.Supply Graded.Bank

/-! ### Child descriptions on the actual child numberings -/

/-- The numbering of the wires of the child call `d` of the time slot `i` (`chNum`) for the
offsets `O`. -/
abbrev chN (S : ISz) (O : CWgO) (R : IRk) (D : IPl) (gR : ℕ → Cnt ℕ) (i d : ℕ) (x : ℕ) :
    Cnt ℕ := do
  let y ← Gen.Level.CWg.callGR O S.nRc S.Lin0 R.roV D.eIn d x
  numC gR (R.chPl i y)

lemma repFree_slotG' (S : ISz) (O : CWgO) (nS o6 wa we : ℕ) (R : IRk) (D : IPl)
    (chG : Fin (2 ^ S.hc) → CallRec.NGen) (gR : ℕ → Cnt ℕ)
    (hch : ∀ (i : Fin (2 ^ S.hc)) (d : Fin 3), Prg.RepFree (chG i (chN S O R D gR i d)).val)
    (r : ℕ) : Prg.RepFree (slotG S O nS o6 wa we R D chG gR r).val := by
  simp only [slotG, val_bind]
  refine repFree_tsR _ _ _ _ _ _ _ _ _ _ (repFree_slotR _ _ _ _ _ _ fun d => ?_)
  split
  · unfold chSel
    split
    · rename_i hr
      exact hch ⟨r, hr⟩ d
    · trivial
  · trivial

/-- **No repetition node**, for child descriptions without repetition on the child
numberings. -/
theorem repFree_invR' (S : ISz) (R : IRk) (D : IPl) (T : IDs)
    (chG : Fin (2 ^ S.hc) → CallRec.NGen) (gR : ℕ → Cnt ℕ)
    (hch : ∀ (i : Fin (2 ^ S.hc)) (d : Fin 3),
      Prg.RepFree (chG i (chN S (CWgO.ofN S.cw) R D gR i d)).val) :
    Prg.RepFree (invR S R D T chG gR).val := by
  simp only [invR, val_bind, Gen.Level.CWg.offC_val]
  exact repFree_modeR _ _ _ ⟨trivial, repFree_supR _ _, repFree_nodeR _ _ _ _ _ _ _ _ _ _ _
    (repFree_wordR _ _ _ _ _ _ _ _ _ _)
    (repFree_coreR _ _ fun i => repFree_slotG' _ _ _ _ _ _ _ _ _ _ hch _)
    (repFree_wordR _ _ _ _ _ _ _ _ _ _), trivial⟩

/-! ### Sizes with constraints on the ranks used -/

lemma forC_val_lt' {Z m : ℕ} (xN : ℕ → Cnt ℕ) (hx : ∀ r, r < m → (xN r).val < 2 ^ Z) :
    ∀ v ∈ (forC m xN).val, v < 2 ^ Z := by
  intro v hv
  rw [forC_val] at hv
  obtain ⟨i, -, rfl⟩ := List.mem_map.1 hv
  exact hx i i.isLt

/-- The size of the counted correction rule, with the values of its wire families bounded on
the ranks used. -/
theorem size_ruleR_le' {Z : ℕ} (Lr Lc Li m : ℕ)
    (Q : Bits (Fin Lr) → Bits (Fin Lc) → Bits (Fin Li) → Matrix (Fin m) (Fin m) (ZMod 2))
    (QtR : Cnt (List (List (List (List (List Bool)))))) (gN CN wdN : ℕ → Cnt ℕ) (auxN : Cnt ℕ)
    (tgN : ℕ → Cnt ℕ) (t0N : Cnt ℕ) (oN : ℕ → Cnt ℕ) (hQ : QtR.val = qTab Q)
    (hg : ∀ r, r < 2 ^ Lr * 2 ^ Li → (gN r).val < 2 ^ Z)
    (hC : ∀ r, r < 2 ^ Lc → (CN r).val < 2 ^ Z)
    (hwd : ∀ r, r < 2 ^ Lc * (m + 1) → (wdN r).val < 2 ^ Z)
    (haux : auxN.val < 2 ^ Z) (htg : ∀ r, r < m → (tgN r).val < 2 ^ Z) (ht0 : t0N.val < 2 ^ Z)
    (ho : ∀ r, r < m → (oN r).val < 2 ^ Z) :
    CRule.size (ruleR Lr Lc Li m QtR gN CN wdN auxN tgN t0N oN).val ≤ ruleSz Lr Lc Li m Z := by
  have w1 := wlen_le _ (forC_val_lt' (m := 2 ^ Lr * 2 ^ Li) gN hg)
  have w2 := wlen_le _ (forC_val_lt' (m := 2 ^ Lc) CN hC)
  have w3 := wlen_le _ (forC_val_lt' (m := 2 ^ Lc * (m + 1)) wdN hwd)
  have w4 := wlen_le _ (forC_val_lt' (m := m) tgN htg)
  have w5 := wlen_le _ (forC_val_lt' (m := m) oN ho)
  have a1 := Nat.size_le.2 haux
  have a2 := Nat.size_le.2 ht0
  simp only [length_forC] at w1 w2 w3 w4 w5
  simp only [ruleR, val_bind, val_pure, pow2C_val, mulC_val, addN_val, CRule.size, CRule.tN,
    CRule.zR, hQ, sum_qTab, ruleSz]
  have e : (2 ^ Lr * 2 ^ Li + 2 ^ Lc + 2 ^ Lc * (m + 1) + m + m) * (Z + 1) =
      2 ^ Lr * 2 ^ Li * (Z + 1) + 2 ^ Lc * (Z + 1) + 2 ^ Lc * (m + 1) * (Z + 1) + m * (Z + 1) +
        m * (Z + 1) := by ring
  rw [e]
  omega

lemma size_feedR_le' {Z Lr Lc Li m : ℕ}
    (Q : Bits (Fin Lr) → Bits (Fin Lc) → Bits (Fin Li) → Matrix (Fin m) (Fin m) (ZMod 2))
    (rN oN : ℕ → Cnt ℕ) (QtR : Cnt (List (List (List (List (List Bool))))))
    (gN CN wdN : ℕ → Cnt ℕ) (auxN : Cnt ℕ) (tgN : ℕ → Cnt ℕ) (t0N : Cnt ℕ) (hQ : QtR.val = qTab Q)
    (hg : ∀ r, r < 2 ^ Lr * 2 ^ Li → (gN r).val < 2 ^ Z)
    (hC : ∀ r, r < 2 ^ Lc → (CN r).val < 2 ^ Z)
    (hwd : ∀ r, r < 2 ^ Lc * (m + 1) → (wdN r).val < 2 ^ Z)
    (haux : auxN.val < 2 ^ Z) (htg : ∀ r, r < m → (tgN r).val < 2 ^ Z) (ht0 : t0N.val < 2 ^ Z)
    (ho : ∀ r, r < m → (oN r).val < 2 ^ Z) :
    Prg.size CRule.sem (feedR m rN oN (ruleR Lr Lc Li m QtR gN CN wdN auxN tgN t0N oN)).val ≤
      m + m + ruleSz Lr Lc Li m Z + 1 := by
  have := size_ruleR_le' Lr Lc Li m Q QtR gN CN wdN auxN tgN t0N oN hQ hg hC hwd haux htg ht0 ho
  simp only [feedR, val_bind, val_pure, size_feed, length_forC]
  omega

/-- **The size of the counted supply stage**, with the values of the families bounded on the
ranks used: the wires of the correction rule and the bank register. -/
theorem size_supR_le' (N : SupN) (F : SupF) {Z : ℕ}
    (Q : Bits (Fin N.Lr) → Bits (Fin N.Lc) → Bits (Fin N.Li) → Matrix (Fin N.m) (Fin N.m) (ZMod 2))
    (hQ : F.Qt.val = qTab Q)
    (hiG : ∀ r, r < 2 ^ N.Lr * 2 ^ N.Li → (F.iG r).val < 2 ^ Z)
    (hiC : ∀ r, r < 2 ^ N.Lc → (F.iC r).val < 2 ^ Z)
    (hwd : ∀ r, r < 2 ^ N.Lc * (N.m + 1) → (F.wd r).val < 2 ^ Z) (hax : F.ax.val < 2 ^ Z)
    (htg : ∀ r, r < N.m → (F.tg r).val < 2 ^ Z) (ht0 : F.tg0.val < 2 ^ Z)
    (hbk : ∀ r, r < N.m → (bankRegR N.Rb N.w
      (bankPlL (N.Lr + N.Lc + N.Li) N.M N.q (N.B * N.s) N.w N.Rb F.e F.s) r).val < 2 ^ Z) :
    Prg.size CRule.sem (supR N F).val ≤ supSz N Z := by
  simp only [supR, val_bind, val_pure, reverseC_val, addN_val, mulC_val, Supply.nEvR_val]
  exact (size_supShape_le (length_decR _ _ _ _ _ _ _ _).le (length_hYR _ _ _ _ _).le
    (Supply.length_fwdR _ _ _ _ _).le (length_preR_le _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _)
    (Level.RRev.length_revGR_le _ _ _ _ _)
    (size_feedR_le' (Z := Z) Q _ _ _ _ _ _ _ _ _ hQ hiG hiC hwd hax htg ht0 hbk)).trans le_rfl

/-- The size of the counted elementary colour circuit, for the three calls. -/
lemma size_colourR_le' (O : CWgO) (wR : ℕ → Cnt ℕ) (tR : ℕ → Cnt Bool)
    (chP : ℕ → Cnt (Prg CRule ℕ)) {X : ℕ}
    (hX : ∀ d : Fin 3, Prg.size CRule.sem (chP d).val ≤ X) :
    Prg.size CRule.sem (colourR O wR tR chP).val ≤
      3 * X + (3 * (3 * pcB O + 3 * qcB O + 4) + 4) := by
  have h0 := size_callR_le O wR tR chP 0
  have h1 := size_callR_le O wR tR chP 1
  have h2 := size_callR_le O wR tR chP 2
  have e0 := hX 0
  have e1 := hX 1
  have e2 := hX 2
  simp only [Fin.val_zero, Fin.val_one, Fin.val_two] at e0 e1 e2
  simp only [colourR, val_bind, val_pure, size_seq, size_gates, List.length_nil]
  omega

lemma size_slotR_le' (O : CWgO) (wR : ℕ → Cnt ℕ) (kr : ℕ) (δR tR : ℕ → Cnt Bool)
    (chP : ℕ → Cnt (Prg CRule ℕ)) {X : ℕ}
    (hX : ∀ d : Fin 3, Prg.size CRule.sem (chP d).val ≤ X) :
    Prg.size CRule.sem (slotR O wR kr δR tR chP).val ≤
      3 * X + (3 * (3 * pcB O + 3 * qcB O + 4) + 4 + 2 * O.h + 4) := by
  have h1 := size_colourR_le' O wR tR chP hX
  have h2 := Gen.Level.CWg.length_shGR_le O wR kr δR
  simp only [slotR, val_bind, val_pure, size_seq, size_gates]
  omega

/-- The size of a counted time slot, for child descriptions of size at most `Sc` on the child
numberings. -/
lemma size_slotG_le' (S : ISz) (O : CWgO) (nS o6 wa we : ℕ) (R : IRk) (D : IPl)
    (chG : Fin (2 ^ S.hc) → CallRec.NGen) (gR : ℕ → Cnt ℕ) {Sc : ℕ}
    (hch : ∀ (i : Fin (2 ^ S.hc)) (d : Fin 3),
      Prg.size CRule.sem (chG i (chN S O R D gR i d)).val ≤ Sc) (r : ℕ) :
    Prg.size CRule.sem (slotG S O nS o6 wa we R D chG gR r).val ≤ 3 * Sc + slotSz S.hc S.nw O := by
  simp only [slotG, val_bind]
  refine (size_tsR_le _ _ _ _ _ _ _ _ _ _).trans ?_
  refine le_trans (Nat.add_le_add_right (Nat.add_le_add_right
    (size_slotR_le' _ _ _ _ _ _ (X := Sc + 1) fun d => ?_) _) _) ?_
  · split
    · unfold chSel
      split
      · rename_i hr
        exact (hch ⟨r, hr⟩ d).trans (Nat.le_succ _)
      · simp
    · simp
  · unfold slotSz
    omega

/-- **The size of the description of an invocation**, with the counted families constrained only
on the ranks used and the child descriptions of size at most `Sc` on the child numberings. -/
theorem invR_sizeLE' (S : ISz) (R : IRk) (D : IPl) (T : IDs)
    (chG : Fin (2 ^ S.hc) → CallRec.NGen) (gR : ℕ → Cnt ℕ) {Z Sc : ℕ}
    (Q : Bits (Fin S.Lr) → Bits (Fin S.Lc) → Bits (Fin S.Li) →
      Matrix (Fin (S.Rb * S.w + S.Rb * S.w)) (Fin (S.Rb * S.w + S.Rb * S.w)) (ZMod 2))
    (hQ : T.Qt.val = qTab Q)
    (hiG : ∀ r, r < 2 ^ S.Lr * 2 ^ S.Li → (nm gR R.iG r).val < 2 ^ Z)
    (hiC : ∀ r, r < 2 ^ S.Lc → (nm gR R.iC r).val < 2 ^ Z)
    (hwd : ∀ r, r < 2 ^ S.Lc * (S.Rb * S.w + S.Rb * S.w + 1) → (nm gR R.wd r).val < 2 ^ Z)
    (hax : (numC gR R.ax).val < 2 ^ Z)
    (htg : ∀ r, r < S.Rb * S.w + S.Rb * S.w → (nm gR R.tg r).val < 2 ^ Z)
    (ht0 : (numC gR R.tg0).val < 2 ^ Z)
    (hbk : ∀ r, r < S.Rb * S.w + S.Rb * S.w → (bankRegR S.Rb S.w
      (bankPlL (S.Lr + S.Lc + S.Li) S.M S.q (S.nb * 2 ^ S.hc) S.w S.Rb (nm gR R.reg)
        (nm gR R.pks)) r).val < 2 ^ Z)
    (hch : ∀ (i : Fin (2 ^ S.hc)) (d : Fin 3),
      Prg.size CRule.sem (chG i (chN S (CWgO.ofN S.cw) R D gR i d)).val ≤ Sc) :
    Prg.size CRule.sem (invR S R D T chG gR).val ≤ sizeI S Z + 3 * 2 ^ S.hc * Sc := by
  have hsup := size_supR_le' ⟨S.Lr, S.Lc, S.Li, S.M, S.q, S.nb, 2 ^ S.hc, S.w, S.Rb, S.rk, S.g,
    S.k⟩ (supFam R D T gR) Q hQ hiG hiC hwd hax htg ht0 hbk
  have hw0 := size_wordR_le S.u S.β S.t (nm gR R.wmu) (nm gR R.wsd) (nm gR R.dat) (nm gR R.wsc)
    (pure (numC gR R.en).val) 0 S.Lr S.Lc (S.Li + S.Lin1 + 1) S.rS (T.sd 0) (nm gR R.g)
    (nm gR R.iC) (nm gR R.swd) (numC gR R.sax).val (nm gR R.wsd)
  have hw1 := size_wordR_le S.u S.β S.t (nm gR R.wmu) (nm gR R.wsd) (nm gR R.dat) (nm gR R.wsc)
    (pure (numC gR R.en).val) 1 S.Lr S.Lc (S.Li + S.Lin1 + 1) S.rS (T.sd 1) (nm gR R.g)
    (nm gR R.iC) (nm gR R.swd) (numC gR R.sax).val (nm gR R.wsd)
  have hcore := size_coreR_le (2 ^ S.hc) (3 * Sc + slotSz S.hc S.nw (CWgO.ofN S.cw)) _
    (size_slotG_le' S (CWgO.ofN S.cw) (2 ^ S.hc) (S.hc + 6) (numC gR (R.md 1)).val
      (numC gR R.en).val R D chG gR hch)
  have e : 2 ^ S.hc * (3 * Sc + slotSz S.hc S.nw (CWgO.ofN S.cw)) =
      3 * 2 ^ S.hc * Sc + 2 ^ S.hc * slotSz S.hc S.nw (CWgO.ofN S.cw) := by ring
  simp only [invR, val_bind, val_pure, addN_val, pow2C_val, Gen.Level.CWg.offC_val, size_modeR,
    size_seq, size_gates, reverseC_val, List.length_reverse, length_gPrepR, size_nodeR]
  unfold sizeI
  omega

/-! ### The invocation of a plan -/

section Inst

variable {l : ℕ} (P : Plan l) (hl : 4095 ≤ l) (h : ℕ) (hh : h ≤ kk l) (hT : h ≤ P.top)
  (Lr Lc Li : ℕ) (Scc : Type) [Fintype Scc] [DecidableEq Scc] [Rk Scc]
  (desc : P.DescF (F := walshFam l) (h + 1) Lr Lc Li)
  {R : IRk} (hR : R.OK P hl h hh Lr Lc Li Scc) {D : IPl} (hD : D.OK P h hT) {T : IDs}
  (hT' : T.OK P hl h Lr Lc Li desc)
  (f : IW P h Lr Lc Li Scc → ℕ) (gR : ℕ → Cnt ℕ) (hg : ∀ w, (gR (Rk.rk w)).val = f w)

include hR hD hg in
/-- **The child numbering on the ranks of the wires of a child call** is the numbering of the
placed wire of the invocation. -/
lemma chN_val (i : Fin (2 ^ hcL l h)) (d : Fin 3) (x : P.CW h Lr Lc (Lch P h Li) Scc) :
    (chN (ISz.of P h Lr Lc Li Scc) (CWgO.ofN (ISz.of P h Lr Lc Li Scc).cw) R D gR i d
      (Rk.rk x)).val =
      f (chPl P h Lr Lc Li Scc i (CWg.callG (roV Lr Lc (Li + P.Lin (h + 1)) (P.kr h))
        (P.eIn h hT).toEmbedding d x)) := by
  have e := Gen.Level.CWg.callGR_val (RoV Lr Lc (Li + P.Lin (h + 1)) (Lch P h Li) (P.kr h))
    (hcL l h) (jcL l h) (CWt l h) (CDt l h) Scc (nbOf h) (P.wid h) 23 (2 * hcL l h)
    (nWg (hcL l h) (jcL l h) (CWt l h)) (roV Lr Lc (Li + P.Lin (h + 1)) (P.kr h))
    (P.eIn h hT).toEmbedding R.roV D.eIn hR.roV hD.eIn d x
  simp only [chN, val_bind, ISz.of]
  erw [e]
  exact numC_val hg (hR.chPl i _)

include hR hD hg in
/-- The child numbering is bounded on the ranks of the wires of the child call when the
numbering of the invocation is. -/
lemma chN_lt {B : ℕ} (hf : ∀ v, f v < B) (i : Fin (2 ^ hcL l h)) (d : Fin 3) (x : ℕ)
    (hx : x < Rk.card (P.CW h Lr Lc (Lch P h Li) Scc)) :
    (chN (ISz.of P h Lr Lc Li Scc) (CWgO.ofN (ISz.of P h Lr Lc Li Scc).cw) R D gR i d x).val
      < B := by
  have e : ((Rk.rk (Rk.unrk (⟨x, hx⟩ : Fin (Rk.card (P.CW h Lr Lc (Lch P h Li) Scc)))) :
      Fin _) : ℕ) = x := by rw [Rk.rk_unrk]
  have := chN_val P hl h hh hT Lr Lc Li Scc hR hD f gR hg i d (Rk.unrk ⟨x, hx⟩)
  rw [e] at this
  rw [this]
  exact hf _

include hR hD hg in
lemma wireBound_slotGD (chG : Fin (2 ^ hcL l h) → CallRec.NGen) {B : ℕ} (hf : ∀ v, f v < B)
    (hch : ∀ (i : Fin (2 ^ hcL l h)) (d : Fin 3), Prg.WireBound B
      (chG i (chN (ISz.of P h Lr Lc Li Scc) (CWgO.ofN (ISz.of P h Lr Lc Li Scc).cw) R D gR i
        d)).val) (i : Fin (2 ^ hcL l h)) :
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
    exact hch i d

include hR hD hT' hg in
/-- **The wires of the description of an invocation are below `B`** when the numbering is and the
child descriptions on the child numberings are. -/
theorem wireBound_invRD (chG : Fin (2 ^ hcL l h) → CallRec.NGen) {B : ℕ} (hf : ∀ v, f v < B)
    (hch : ∀ (i : Fin (2 ^ hcL l h)) (d : Fin 3), Prg.WireBound B
      (chG i (chN (ISz.of P h Lr Lc Li Scc) (CWgO.ofN (ISz.of P h Lr Lc Li Scc).cw) R D gR i
        d)).val) :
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
    wireBound_coreR _ _ fun i => wireBound_slotGD P hl h hh hT Lr Lc Li Scc hR hD f gR hg chG hf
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

include hR hD hT' in
/-- **The shape of the description of an invocation on the ranks of its wires**
(`CallRec.ShapeOKD`): no repetition node and all wires below `2^Z`, for every numbering with
values below `2^Z` on the ranks of the wires of the invocation, when the child generators have
this shape on the ranks of the wires of the child calls. -/
theorem invR_shapeOKD (Z : ℕ) (chG : Fin (2 ^ hcL l h) → CallRec.NGen)
    (hch : ∀ i, CallRec.ShapeOKD Z (Rk.card (P.CW h Lr Lc (Lch P h Li) Scc)) (chG i)) :
    CallRec.ShapeOKD Z (Rk.card (IW P h Lr Lc Li Scc))
      (invR (ISz.of P h Lr Lc Li Scc) R D T chG) := by
  intro gR hgZ
  have hf : ∀ w : IW P h Lr Lc Li Scc, (gR (Rk.rk w)).val < 2 ^ Z := fun w =>
    hgZ _ (Rk.rk w).isLt
  have hc : ∀ (i : Fin (2 ^ hcL l h)) (d : Fin 3) (x : ℕ),
      x < Rk.card (P.CW h Lr Lc (Lch P h Li) Scc) →
      (chN (ISz.of P h Lr Lc Li Scc) (CWgO.ofN (ISz.of P h Lr Lc Li Scc).cw) R D gR i d x).val
        < 2 ^ Z := fun i d x hx =>
    chN_lt P hl h hh hT Lr Lc Li Scc hR hD (fun w => (gR (Rk.rk w)).val) gR (fun _ => rfl) hf
      i d x hx
  refine ⟨repFree_invR' (ISz.of P h Lr Lc Li Scc) R D T chG gR fun i d => ((hch i) _ (hc i d)).1,
    ?_⟩
  exact wireBound_invRD P hl h hh hT Lr Lc Li Scc desc hR hD hT' (fun w => (gR (Rk.rk w)).val) gR
    (fun _ => rfl) chG hf fun i d => ((hch i) _ (hc i d)).2

include hR hg in
lemma nm_lt {B : ℕ} (hf : ∀ v, f v < B) {α : Type} [Rk α] (x : ℕ → Cnt ℕ)
    (F : α → IW P h Lr Lc Li Scc) (hx : ∀ a, (x (Rk.rk a)).val = (Rk.rk (F a) : ℕ)) (r : ℕ)
    (hr : r < Rk.card α) : (nm gR x r).val < B := by
  have e : ((Rk.rk (Rk.unrk (⟨r, hr⟩ : Fin (Rk.card α))) : Fin _) : ℕ) = r := by
    rw [Rk.rk_unrk]
  rw [← e]
  simp only [nm, numC, val_bind, hx]
  rw [hg]
  exact hf _

include hR hD in
/-- **The size of the description of the invocation of `P` at height `h + 1` on the ranks of its
wires** (`CallRec.SizeLED`), in the form of the recursion `CallRec.sizeLED_genCall`: at most
`sizeI (ISz.of …) Z` plus `3 · 2^{hc}` times the size bound of the child descriptions on the
ranks of the wires of the child calls. -/
theorem invR_sizeLED_I (hQ : T.Qt.val = qTab (QI P hl h Lr Lc Li desc))
    (chG : Fin (2 ^ hcL l h) → CallRec.NGen) {Z Sc : ℕ}
    (hch : ∀ i, CallRec.SizeLED Z (Rk.card (P.CW h Lr Lc (Lch P h Li) Scc)) (chG i) Sc) :
    CallRec.SizeLED Z (Rk.card (IW P h Lr Lc Li Scc)) (invR (ISz.of P h Lr Lc Li Scc) R D T chG)
      (sizeI (ISz.of P h Lr Lc Li Scc) Z + 3 * 2 ^ hcL l h * Sc) := by
  intro gR hgZ
  have hg : ∀ w : IW P h Lr Lc Li Scc, (gR (Rk.rk w)).val = (fun w => (gR (Rk.rk w)).val) w :=
    fun _ => rfl
  have hf : ∀ w : IW P h Lr Lc Li Scc, (fun w => (gR (Rk.rk w)).val) w < 2 ^ Z := fun w =>
    hgZ _ (Rk.rk w).isLt
  refine invR_sizeLE' (ISz.of P h Lr Lc Li Scc) R D T chG gR (QI P hl h Lr Lc Li desc) hQ
    (fun r hr => nm_lt P hl h hh Lr Lc Li Scc hR _ gR hg hf (α := Bits (Fin Lr) × Bits (Fin Li))
      R.iG _ hR.iG r hr)
    (fun r hr => nm_lt P hl h hh Lr Lc Li Scc hR _ gR hg hf (α := Bits (Fin Lc)) R.iC _ hR.iC r hr)
    (fun r hr => nm_lt P hl h hh Lr Lc Li Scc hR _ gR hg hf (α := Bits (Fin Lc) ×
      Fin ((P.sp h).Rb * P.wid h + (P.sp h).Rb * P.wid h + 1)) R.wd _ hR.wd r hr) ?_
    (fun r hr => nm_lt P hl h hh Lr Lc Li Scc hR _ gR hg hf
      (α := Fin ((P.sp h).Rb * P.wid h + (P.sp h).Rb * P.wid h)) R.tg _
      hR.tg r hr) ?_
    (fun r hr => ?_) fun i d => hch i _ fun x hx =>
      chN_lt P hl h hh hT Lr Lc Li Scc hR hD _ gR hg hf i d x hx
  · rw [numC_val hg hR.ax]
    exact hf _
  · rw [numC_val hg hR.tg0]
    exact hf _
  · have e := bankRegR_val (fun w => (gR (Rk.rk w)).val) (ulay P h Lr Lc Li Scc) (nm gR R.reg)
      (nm gR R.pks) (fun v => numC_val hg (hR.reg v)) (fun s => numC_val hg (hR.pks s)) ⟨r, hr⟩
    exact lt_of_eq_of_lt e (hf _)

end Inst

end InvG

end Gen

end Graded
