import GradedSynthesis.Gen.InvCostN
import GradedSynthesis.Gen.InvDom

/-!
# The cost of the time slots of an invocation (Theorem 2.2)

The cost of a counted time slot `slotG` (Gen/InvMain.lean): the slot arithmetic, the two
timestamp transpositions, the selected shift, the legalised gates around the three child calls
(`slotLoc`), and the three child descriptions; and the cost of the core (`coreR`), the chain of
the `2^{hc}` time slots.

* `preLegalR_cost_le'`, `postLegalR_cost_le'`: the legalised gates, for a numbering bounded on the
  ranks of the colour wires;
* `slotR_cost_le`, `tsR_cost_le`: the structure of a slot;
* **`slotLoc`**, **`slotG_cost_le`**, **`coreR_cost_le`**.
-/

set_option linter.unusedSectionVars false
set_option synthInstance.maxSize 65536

namespace Graded

namespace Gen

namespace InvG

open Exec Graded.Level Graded.Round Graded.Depth Graded.Prog Graded.Supply Graded.Bank

/-! ### Legalised gates with the numbering bounded on the ranks -/

section Legal

variable (Ro : Type) [Rk Ro] (h j : ℕ) (CW CD Sc : Type) [Rk CW] [Rk CD] [Rk Sc] (nb wr : ℕ)

theorem preLegalR_cost_le' [Fintype CW] [DecidableEq CW] {Z : ℕ} (wR : ℕ → Cnt ℕ)
    (hwv : ∀ v : Graded.Level.CWg Ro h j CW CD Sc nb wr 23 (2 * h) (Graded.Level.nWg h j CW),
      (wR (Rk.rk v)).val < 2 ^ Z) (tR : ℕ → Cnt Bool) (d : Fin 3) :
    (Gen.Level.CWg.preLegalR (CWgO.ofN (CWgN.of Ro h j CW CD Sc nb wr 23 (2 * h)
      (Graded.Level.nWg h j CW))) wR tR d).cost ≤
      (Gen.Level.CWg.preCR (CWgO.ofN (CWgN.of Ro h j CW CD Sc nb wr 23 (2 * h)
        (Graded.Level.nWg h j CW))) wR tR d).cost +
      (Gen.Level.CWg.preCR (CWgO.ofN (CWgN.of Ro h j CW CD Sc nb wr 23 (2 * h)
        (Graded.Level.nWg h j CW))) wR tR d).val.length * (3 * cB Z + 7) := by
  simp only [Gen.Level.CWg.preLegalR, cost_bind]
  have hv := Gen.Level.CWg.preCR_val Ro h j CW CD Sc nb wr (fun v => (wR (Rk.rk v)).val) wR
    (fun _ => rfl) (fun i => (tR i).val) tR (fun _ => rfl) d
  have := Gen.Level.CWg.legalListR_cost_le (Z := Z) (Gen.Level.CWg.preCR (CWgO.ofN (CWgN.of Ro h
    j CW CD Sc nb wr 23 (2 * h) (Graded.Level.nWg h j CW))) wR tR d).val
    (by rw [hv]; exact Gen.Level.CWg.wires_mem_of_map _ _ Z fun v => hwv v)
  omega

theorem postLegalR_cost_le' [Fintype CW] [DecidableEq CW] {Z : ℕ} (wR : ℕ → Cnt ℕ)
    (hwv : ∀ v : Graded.Level.CWg Ro h j CW CD Sc nb wr 23 (2 * h) (Graded.Level.nWg h j CW),
      (wR (Rk.rk v)).val < 2 ^ Z) (tR : ℕ → Cnt Bool) (d : Fin 3) :
    (Gen.Level.CWg.postLegalR (CWgO.ofN (CWgN.of Ro h j CW CD Sc nb wr 23 (2 * h)
      (Graded.Level.nWg h j CW))) wR tR d).cost ≤
      (Gen.Level.CWg.postCR (CWgO.ofN (CWgN.of Ro h j CW CD Sc nb wr 23 (2 * h)
        (Graded.Level.nWg h j CW))) wR tR d).cost +
      (Gen.Level.CWg.postCR (CWgO.ofN (CWgN.of Ro h j CW CD Sc nb wr 23 (2 * h)
        (Graded.Level.nWg h j CW))) wR tR d).val.length * (3 * cB Z + 7) := by
  simp only [Gen.Level.CWg.postLegalR, cost_bind]
  have hv := Gen.Level.CWg.postCR_val Ro h j CW CD Sc nb wr (fun v => (wR (Rk.rk v)).val) wR
    (fun _ => rfl) (fun i => (tR i).val) tR (fun _ => rfl) d
  have := Gen.Level.CWg.legalListR_cost_le (Z := Z) (Gen.Level.CWg.postCR (CWgO.ofN (CWgN.of Ro
    h j CW CD Sc nb wr 23 (2 * h) (Graded.Level.nWg h j CW))) wR tR d).val
    (by rw [hv]; exact Gen.Level.CWg.wires_mem_of_map _ _ Z fun v => hwv v)
  omega

end Legal

/-! ### The structure of a slot -/

lemma slotR_cost_le (O : CWgO) (wR : ℕ → Cnt ℕ) (kr : ℕ) (δR tR : ℕ → Cnt Bool)
    (chP : ℕ → Cnt (Prg CRule ℕ)) {A B1 B2 X : ℕ}
    (hsh : (Gen.Level.CWg.shGR O wR kr δR).cost ≤ A)
    (hpre : ∀ d : Fin 3, (Gen.Level.CWg.preLegalR O wR tR d).cost ≤ B1)
    (hpost : ∀ d : Fin 3, (Gen.Level.CWg.postLegalR O wR tR d).cost ≤ B2)
    (hch : ∀ d : Fin 3, (chP d).cost ≤ X) :
    (slotR O wR kr δR tR chP).cost ≤ A + 3 * (B1 + B2) + 3 * X := by
  have p0 := hpre 0
  have p1 := hpre 1
  have p2 := hpre 2
  have q0 := hpost 0
  have q1 := hpost 1
  have q2 := hpost 2
  have c0 := hch 0
  have c1 := hch 1
  have c2 := hch 2
  simp only [Fin.val_zero, Fin.val_one, Fin.val_two] at p0 p1 p2 q0 q1 q2 c0 c1 c2
  simp only [slotR, colourR, callR, cost_bind, cost_pure, Nat.add_zero]
  omega

lemma tsR_cost_le (n nw : ℕ) (tsN wkN : ℕ → Cnt ℕ) (wa we : ℕ) (ancN : ℕ → Cnt ℕ)
    (t0R t1R : ℕ → Cnt Bool) (body : Cnt (Prg CRule ℕ)) {A Bb : ℕ}
    (h1 : (TsCirc.tsCR n nw tsN wkN wa we ancN t0R t1R pAndR).cost ≤ A)
    (h2 : (TsCirc.tsCR n nw tsN wkN wa we ancN t0R t1R pAndNotR).cost ≤ A)
    (hb : body.cost ≤ Bb) :
    (tsR n nw tsN wkN wa we ancN t0R t1R body).cost ≤ 2 * A + Bb := by
  simp only [tsR, cost_bind, cost_pure, Nat.add_zero]
  omega

/-! ### The cost of a slot -/

/-- The cost bound of the gates before a placed call (`Gen.Level.CWg.preCR_cost_le`). -/
def preCRB (P : CWgN) (Z cw ct : ℕ) : ℕ :=
  (P.h + 1) * (100 * cB Z + 12 * cw + ct + 50) +
      (P.h + P.j + 1) * (40 * cB Z + 10 * cw + ct + 40) + 1208 * (cB Z + cw + 1) +
        (21 * P.h + 7 * P.j + 410) +
      ((P.wn + 1) * (100 * cB Z + 12 * cw + 50) + cB Z + cw + 3 * (8 * P.wn + 1) + 3 +
        (16 * P.wn + 4))

/-- The cost bound of the gates after a placed call (`Gen.Level.CWg.postCR_cost_le`). -/
def postCRB (P : CWgN) (Z cw ct : ℕ) : ℕ :=
  (P.h + 1) * (100 * cB Z + 12 * cw + ct + 50) +
      (P.h + P.j + 1) * (40 * cB Z + 10 * cw + ct + 40) + 1215 * (cB Z + cw + 1) +
        (121 * P.h + 37 * P.j + 1103)

/-- **The cost bound of a time slot without its child descriptions**: the slot arithmetic, the
two timestamp transpositions, the selected shift and the legalised gates of the three calls. -/
def slotLoc (n nw : ℕ) (P : CWgN) (Z cn : ℕ) : ℕ :=
  3 * cB Z +
  2 * ((n + nw + 1) * (9 * cB Z + 3 * (cB Z + cn) + (cB Z + cn) + 6 * cn +
    4 * ((n + 2) * cB Z) + 4 * (2 * cB Z) + 80)) +
  ((3 * cB Z + 2 * cn + P.h * (2 * cB Z + (2 * ((P.h + 2) * cB Z) + 1) + cn + 2)) +
    3 * ((preCRB P Z cn ((P.h + 2) * cB Z) + pcB (CWgO.ofN P) * (3 * cB Z + 7)) +
      (postCRB P Z cn ((P.h + 2) * cB Z) + qcB (CWgO.ofN P) * (3 * cB Z + 7))))

/-- The work wires of the colour circuits of an invocation are counted by `CWgN.wn`. -/
lemma cw_n3 {l : ℕ} (P : Plan l) (h Lr Lc Li : ℕ) (Scc : Type) [Fintype Scc] [DecidableEq Scc]
    [Rk Scc] : (ISz.of P h Lr Lc Li Scc).cw.n3 = (ISz.of P h Lr Lc Li Scc).cw.wn := by
  simp only [ISz.of, CWgN.of, CWgN.wn, CWgN.wq, Graded.Level.nWg, Prog.WN, Prog.WQ,
    Fintype.card_sum, Fintype.card_fin, Fintype.card_unit, Rk.card_eq_fintypeCard]
  omega

section Inst

variable {l : ℕ} (P : Plan l) (h Lr Lc Li : ℕ) (Scc : Type) [Fintype Scc] [DecidableEq Scc]
  [Rk Scc] (R : IRk) (D : IPl) (chG : Fin (2 ^ hcL l h) → CallRec.NGen) (gR : ℕ → Cnt ℕ)
  {Z cn X : ℕ}

/-- **The cost of a counted time slot** of the invocation of `P` at height `h + 1`: `slotLoc`
plus the three child descriptions, for numbered families of cost at most `cn` on the ranks
used and values below `2^Z` on the ranks of the colour wires. -/
theorem slotG_cost_le (wa we r : ℕ) (hr : r < 2 ^ hcL l h)
    (hsz : (ISz.of P h Lr Lc Li Scc).cw.sz < 2 ^ Z) (hZ2 : hcL l h + 2 ≤ Z)
    (hts : hcL l h + Fintype.card (WN (hcL l h) (jcL l h) (CWt l h)) + 2 < 2 ^ Z)
    (hq4Z : hcL l h + 6 + Fintype.card (WN (hcL l h) (jcL l h) (CWt l h)) < 2 ^ Z)
    (hq4 : ∀ x, x < hcL l h + 6 + Fintype.card (WN (hcL l h) (jcL l h) (CWt l h)) →
      (nm gR R.q4 x).cost ≤ cn)
    (hanc : ∀ k, k < hcL l h + Fintype.card (WN (hcL l h) (jcL l h) (CWt l h)) + 2 →
      (nm gR R.ts k).cost ≤ cn)
    (hwc : ∀ x, x < (ISz.of P h Lr Lc Li Scc).cw.card → (numC gR (R.chPl r x)).cost ≤ cn)
    (hwv : ∀ v : Graded.Level.CWg (RoV Lr Lc (Li + P.Lin (h + 1)) (Lch P h Li) (P.kr h)) (hcL l h)
      (jcL l h) (CWt l h) (CDt l h) Scc (nbOf h) (P.wid h) 23 (2 * hcL l h)
      (Graded.Level.nWg (hcL l h) (jcL l h) (CWt l h)),
      (numC gR (R.chPl r (Rk.rk v))).val < 2 ^ Z)
    (hch : ∀ d : Fin 3, (chG ⟨r, hr⟩ (chN (ISz.of P h Lr Lc Li Scc)
      (CWgO.ofN (ISz.of P h Lr Lc Li Scc).cw) R D gR r d)).cost ≤ X) :
    (slotG (ISz.of P h Lr Lc Li Scc) (CWgO.ofN (ISz.of P h Lr Lc Li Scc).cw) (2 ^ hcL l h)
      (hcL l h + 6) wa we R D chG gR r).cost ≤
      slotLoc (hcL l h) (Fintype.card (WN (hcL l h) (jcL l h) (CWt l h)))
        (ISz.of P h Lr Lc Li Scc).cw Z cn + 3 * X := by
  set Pc := (ISz.of P h Lr Lc Li Scc).cw with hPc
  have h2 : 2 ≤ Z := by omega
  have h8 : 8 ≤ Pc.sz := by unfold CWgN.sz; omega
  have hhZ : 2 ^ hcL l h < 2 ^ Z := Nat.pow_lt_pow_right (by norm_num) (by omega)
  have ehP : Pc.h = hcL l h := rfl
  -- the colour bits
  have hcol : ∀ s k, s < 2 ^ Z → k < hcL l h →
      (Gen.Level.colFBitR s k).cost ≤ (hcL l h + 2) * cB Z :=
    fun s k hs hk => (Gen.Level.colFBitR_cost_le s k hs (by omega)).trans
      (Nat.mul_le_mul_right _ (by omega))
  have hr' : 2 ^ hcL l h - (r + 1) < 2 ^ Z := by omega
  -- the timestamp transpositions
  have hT1 := TsCirc.tsCR_cost_le (Z := Z) (hcL l h)
    (Fintype.card (WN (hcL l h) (jcL l h) (CWt l h)))
    (fun i => do let x ← addN 5 i; numC gR (R.q4 x))
    (fun i => do let x ← addN (hcL l h + 6) i; numC gR (R.q4 x)) wa we (nm gR R.ts)
    (Gen.Level.colFBitR r) (Gen.Level.colFBitR (2 ^ hcL l h - (r + 1))) pAndR
    (cB Z + cn) (cB Z + cn) cn ((hcL l h + 2) * cB Z) (2 * cB Z) hts
    (fun i hi => by
      simp only [cost_bind, addN_cost, addN_val]
      have := cN_le_cB (Z := Z) (a := 5) (b := i) (by omega) (by omega)
      have := hq4 (5 + i) (by omega)
      simp only [nm, numC_cost] at this
      simp only [numC_cost]
      omega)
    (fun i hi => by
      simp only [cost_bind, addN_cost, addN_val]
      have := cN_le_cB (Z := Z) (a := hcL l h + 6) (b := i) (by omega) (by omega)
      have := hq4 (hcL l h + 6 + i) (by omega)
      simp only [nm, numC_cost] at this
      simp only [numC_cost]
      omega)
    hanc (fun i hi => hcol r i (by omega) hi) (fun i hi => hcol _ i hr' hi)
    (fun a e ha he => pAndR_cost_le ha he h2)
  have hT2 := TsCirc.tsCR_cost_le (Z := Z) (hcL l h)
    (Fintype.card (WN (hcL l h) (jcL l h) (CWt l h)))
    (fun i => do let x ← addN 5 i; numC gR (R.q4 x))
    (fun i => do let x ← addN (hcL l h + 6) i; numC gR (R.q4 x)) wa we (nm gR R.ts)
    (Gen.Level.colFBitR r) (Gen.Level.colFBitR (2 ^ hcL l h - (r + 1))) pAndNotR
    (cB Z + cn) (cB Z + cn) cn ((hcL l h + 2) * cB Z) (2 * cB Z) hts
    (fun i hi => by
      simp only [cost_bind, addN_cost, addN_val]
      have := cN_le_cB (Z := Z) (a := 5) (b := i) (by omega) (by omega)
      have := hq4 (5 + i) (by omega)
      simp only [nm, numC_cost] at this
      simp only [numC_cost]
      omega)
    (fun i hi => by
      simp only [cost_bind, addN_cost, addN_val]
      have := cN_le_cB (Z := Z) (a := hcL l h + 6) (b := i) (by omega) (by omega)
      have := hq4 (hcL l h + 6 + i) (by omega)
      simp only [nm, numC_cost] at this
      simp only [numC_cost]
      omega)
    hanc (fun i hi => hcol r i (by omega) hi) (fun i hi => hcol _ i hr' hi)
    (fun a e ha he => pAndNotR_cost_le ha he h2)
  -- the shift
  have hsh := Gen.Level.CWg.shGR_cost_le (CWgO.ofN Pc) (fun x => numC gR (R.chPl r x)) rfl hsz
    (cw := cn) (cd := 2 * ((Pc.h + 2) * cB Z) + 1) hwc (CWgO.ofN Pc).nRo (by
      show Pc.nRo < Pc.nRo + 2
      omega)
    (gxR (Gen.Level.colFBitR r) (Gen.Level.colFBitR (2 ^ hcL l h - (r + 1)))) (fun i hi => by
      simp only [gxR, cost_bind, bxorC_cost]
      have := hcol r i (by omega) (by rw [← ehP]; exact hi)
      have := hcol _ i hr' (by rw [← ehP]; exact hi)
      rw [ehP]
      omega)
  -- the legalised gates
  have hpre : ∀ d : Fin 3, (Gen.Level.CWg.preLegalR (CWgO.ofN Pc) (fun x => numC gR (R.chPl r x))
      (Gen.Level.colFBitR r) d).cost ≤
      preCRB Pc Z cn ((Pc.h + 2) * cB Z) + pcB (CWgO.ofN Pc) * (3 * cB Z + 7) := fun d => by
    have e1 := preLegalR_cost_le' (RoV Lr Lc (Li + P.Lin (h + 1)) (Lch P h Li) (P.kr h))
      (hcL l h) (jcL l h) (CWt l h) (CDt l h) Scc (nbOf h) (P.wid h) (Z := Z)
      (fun x => numC gR (R.chPl r x)) hwv (Gen.Level.colFBitR r) d
    have e2 := Gen.Level.CWg.preCR_cost_le rfl hsz rfl rfl (cw_n3 P h Lr Lc Li Scc) hwc
      (Gen.Level.colFBitR r)
      (ct := (Pc.h + 2) * cB Z)
      (fun i hi => hcol r i (by omega) (by rw [← ehP]; exact hi)) d
    have e3 := length_preCR_le (CWgO.ofN Pc) (fun x => numC gR (R.chPl r x))
      (Gen.Level.colFBitR r) d
    have e4 := Nat.mul_le_mul_right (3 * cB Z + 7) e3
    unfold preCRB
    exact e1.trans (Nat.add_le_add e2 e4)
  have hpost : ∀ d : Fin 3, (Gen.Level.CWg.postLegalR (CWgO.ofN Pc)
      (fun x => numC gR (R.chPl r x)) (Gen.Level.colFBitR r) d).cost ≤
      postCRB Pc Z cn ((Pc.h + 2) * cB Z) + qcB (CWgO.ofN Pc) * (3 * cB Z + 7) := fun d => by
    have e1 := postLegalR_cost_le' (RoV Lr Lc (Li + P.Lin (h + 1)) (Lch P h Li) (P.kr h))
      (hcL l h) (jcL l h) (CWt l h) (CDt l h) Scc (nbOf h) (P.wid h) (Z := Z)
      (fun x => numC gR (R.chPl r x)) hwv (Gen.Level.colFBitR r) d
    have e2 := Gen.Level.CWg.postCR_cost_le rfl hsz rfl rfl hwc (Gen.Level.colFBitR r)
      (ct := (Pc.h + 2) * cB Z)
      (fun i hi => hcol r i (by omega) (by rw [← ehP]; exact hi)) d
    have e3 := length_postCR_le (CWgO.ofN Pc) (fun x => numC gR (R.chPl r x))
      (Gen.Level.colFBitR r) d
    have e4 := Nat.mul_le_mul_right (3 * cB Z + 7) e3
    unfold postCRB
    exact e1.trans (Nat.add_le_add e2 e4)
  have hbody := slotR_cost_le (CWgO.ofN Pc) (fun x => numC gR (R.chPl r x)) (CWgO.ofN Pc).nRo
    (gxR (Gen.Level.colFBitR r) (Gen.Level.colFBitR (2 ^ hcL l h - (r + 1))))
    (Gen.Level.colFBitR r) (fun d => if decide (r < 2 ^ hcL l h) = true then chSel chG r fun x =>
      do
        let y ← Gen.Level.CWg.callGR (CWgO.ofN Pc) (ISz.of P h Lr Lc Li Scc).nRc
          (ISz.of P h Lr Lc Li Scc).Lin0 R.roV D.eIn d x
        numC gR (R.chPl r y)
      else pure (Prg.gates [])) hsh hpre hpost (X := X) (fun d => by
        simp only [decide_eq_true hr, ↓reduceIte, chSel, dif_pos hr]
        exact hch d)
  have hts' := tsR_cost_le (hcL l h) (Fintype.card (WN (hcL l h) (jcL l h) (CWt l h)))
    (fun i => do let x ← addN 5 i; numC gR (R.q4 x))
    (fun i => do let x ← addN (hcL l h + 6) i; numC gR (R.q4 x)) wa we (nm gR R.ts)
    (Gen.Level.colFBitR r) (Gen.Level.colFBitR (2 ^ hcL l h - (r + 1))) _ hT1 hT2 hbody
  have a1 := cN_le_cB (Z := Z) (a := r) (b := 1) (by omega) (by omega)
  have a2 := cN_le_cB (Z := Z) (a := 2 ^ hcL l h) (b := r + 1) hhZ (by omega)
  have a3 := cN_le_cB (Z := Z) (a := r) (b := 2 ^ hcL l h) (by omega) hhZ
  simp only [slotG, cost_bind, addN_cost, addN_val, subC_cost, subC_val, ltC_cost, ltC_val]
  simp only [ISz.of] at hts' ⊢
  unfold slotLoc
  generalize cB Z = C at *
  linarith

end Inst

end InvG

end Gen

end Graded
