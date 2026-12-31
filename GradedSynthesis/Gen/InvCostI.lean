import GradedSynthesis.Gen.InvCostS

/-!
# The cost of the description of an invocation (Theorem 2.2)

The cost of the counted description `invR` of the invocation of a plan at height `h + 1`
(Gen/InvMain.lean, Section 7) in the form of the recursion of the call circuits on the ranks of
their wires (`CallRec.CostLED`):

* `IRk.Cost`, `IPl.Cost`: per-call cost bounds of the counted rank functions and of the plan
  data on the ranks of their arguments; `IFit`: the size conditions on the numbers of the
  invocation for operands below `2^Z`;
* `invE S Z cn cD cT cQ`: the cost bound of the invocation without its child descriptions for
  numbered families of cost at most `cn`, affine in `cn` (`invE_aff`);
* **`invR_cost_le`**: the cost is at most `invE S Z (cR + cg) …` plus `3 · 2^{hc}` child
  descriptions, each with a numbering of cost at most `cr + cg`;
* **`invR_costLED`**: `CallRec.CostLED Z |IW| (invR …) (invA … + 3 · 2^{hc} (Ac + nc cr))
  (invN … + 3 · 2^{hc} nc)` when the child generators satisfy `CallRec.CostLED Z |CW_child| … Ac
  nc`, with the fixed part `invA = invE … cR …` and the number of numbering evaluations
  `invN = invE … 1 … − invE … 0 …`.
-/

set_option linter.unusedSectionVars false
set_option synthInstance.maxSize 65536

namespace Graded

namespace Gen

namespace InvG

open Exec Graded.Level Graded.Round Graded.Depth Graded.Prog Graded.Supply Graded.Bank

/-! ### The core -/

lemma coreR_cost_le' {Z X : ℕ} (n : ℕ) (G : ℕ → Cnt (Prg CRule ℕ)) (hn : n < 2 ^ Z)
    (hG : ∀ r, r < n → (G r).cost ≤ X) : (coreR n G).cost ≤ n * cB Z + (n * X + n + 1) := by
  simp only [coreR, cost_bind, rangeC_val', chainP_cost, List.length_range]
  have h1 := rangeC_cost_le' (Z := Z) hn
  have h2 := List.sum_le_card_nsmul ((List.range n).map fun r => (G r).cost) X (fun x hx => by
    obtain ⟨r, hr, rfl⟩ := List.mem_map.1 hx
    exact hG r (List.mem_range.1 hr))
  simp only [List.length_map, List.length_range, smul_eq_mul] at h2
  omega

/-! ### The cost bound -/

/-- **The size conditions of the invocation** with numbers `S` for operands below `2^Z`. -/
structure IFit (S : ISz) (Z : ℕ) : Prop where
  sup : SupFit ⟨S.Lr, S.Lc, S.Li, S.M, S.q, S.nb, 2 ^ S.hc, S.w, S.Rb, S.rk, S.g, S.k⟩ Z
  labZ : S.Li + S.Lin1 + 1 < 2 ^ Z
  lab : S.Li + S.Lin1 + 1 + 1 ≤ Z
  labG : 2 ^ S.Lr * 2 ^ (S.Li + S.Lin1 + 1) < 2 ^ Z
  hc : S.hc + 2 ≤ Z
  cw : S.cw.sz < 2 ^ Z
  read : 2 ^ S.Lc * S.rS < 2 ^ Z
  word : 16 * (S.t + 1) * (S.t + 1) * (S.u + S.β + 1) < 2 ^ Z
  wordZ : S.u + S.β + (S.u + S.β) ≤ Z
  uβ : S.u + S.β ≠ 0
  node : 2 * S.hc + S.jc + S.nCW + 10 < 2 ^ Z
  ts : S.hc + S.nw + 2 < 2 ^ Z
  q4 : S.hc + 6 + S.nw < 2 ^ Z

/-- **The cost bound of the description of an invocation without its child descriptions**, for
numbered families of cost at most `cn`, plan data of cost at most `cD`, seed tables of cost at
most `cT` and a correction table of cost at most `cQ`: the label arithmetic, the offsets of the
colour circuits, the label preparation, the supply stage, the two words, the node wrapper, the
core with its `2^{hc}` time slots, the enable gates. -/
def invE (S : ISz) (Z cn cD cT cQ : ℕ) : ℕ :=
  3 * cB Z + S.hc * cB Z + 26 * cB Z + 3 * cn +
  prepC S.Lr (S.Li + S.Lin1 + 1) Z cn +
  supCost ⟨S.Lr, S.Lc, S.Li, S.M, S.q, S.nb, 2 ^ S.hc, S.w, S.Rb, S.rk, S.g, S.k⟩ Z cn cD cQ +
  (2 * wordC S.u S.β S.t S.Lr S.Lc (S.Li + S.Lin1 + 1) S.rS Z cT cn + nodeLocC Z cn +
    (2 ^ S.hc * cB Z + (2 ^ S.hc * slotLoc S.hc S.nw S.cw Z cn + 2 ^ S.hc + 1))) +
  (2 * cn + 2)

/-- **The cost bound is affine in the cost `cn` of the numbered families.** -/
theorem invE_aff (S : ISz) (Z cD cT cQ : ℕ) : Aff fun cn => invE S Z cn cD cT cQ := by
  intro a b
  simp only [invE, prepC, supCost, wordC, readC, nodeLocC, slotLoc, preCRB, postCRB, ruleC, bkC,
    Gen.Bank.preB, Gen.Bank.loadsB, Gen.Bank.ancTabB, Gen.Bank.swSetB, Gen.Bank.enSetB,
    Gen.Bank.planeB]
  ring

lemma card_CWg (Ro : Type) [Rk Ro] (h j : ℕ) (CW CD Sc : Type) [Rk CW] [Rk CD] [Rk Sc]
    (nb wr n1 n2 n3 : ℕ) :
    Rk.card (Graded.Level.CWg Ro h j CW CD Sc nb wr n1 n2 n3) =
      (CWgN.of Ro h j CW CD Sc nb wr n1 n2 n3).card := by
  simp only [Graded.Level.CWg, Graded.Level.PPg, Graded.Level.PAg, Rk.card_sum, Rk.card_prod,
    Rk.card_fin, Rk.card_unit, CWgN.card, CWgN.of, CWgN.l1o, CWgN.pp, CWgN.wn, CWgN.wq, CWgN.dq]
  ring

lemma nw4_card (h j : ℕ) (CW CD : Type) [Rk CW] [Rk CD] [Fintype CW] :
    h + 6 + Fintype.card (WN h j CW) ≤ Rk.card (NW4 h j CW CD) ∧
      2 * h + j + Rk.card CW + 10 ≤ Rk.card (NW4 h j CW CD) := by
  simp only [NW4, WN, Prog.WQ, Rk.card_sum, Fintype.card_sum, Fintype.card_fin,
    Fintype.card_unit, Rk.card_eq_fintypeCard]
  omega

lemma cost_of_rk {α β : Type} [Rk α] (x : ℕ → Cnt β) {c : ℕ}
    (hxc : ∀ a : α, (x (Rk.rk a)).cost ≤ c) (r : ℕ) (hr : r < Rk.card α) : (x r).cost ≤ c := by
  have e : ((Rk.rk (Rk.unrk (⟨r, hr⟩ : Fin (Rk.card α))) : Fin _) : ℕ) = r := by
    rw [Rk.rk_unrk]
  rw [← e]
  exact hxc _

lemma val_of_rk {α γ : Type} [Rk α] [Rk γ] (x : ℕ → Cnt ℕ) (F : α → γ)
    (hx : ∀ a : α, (x (Rk.rk a)).val = (Rk.rk (F a) : ℕ)) (r : ℕ) (hr : r < Rk.card α) :
    (x r).val < Rk.card γ := by
  have e : ((Rk.rk (Rk.unrk (⟨r, hr⟩ : Fin (Rk.card α))) : Fin _) : ℕ) = r := by
    rw [Rk.rk_unrk]
  rw [← e, hx]
  exact (Rk.rk _).isLt

/-! ### The invocation of a plan -/

section Inst

variable {l : ℕ} (P : Plan l) (hl : 4095 ≤ l) (h : ℕ) (hh : h ≤ kk l) (hT : h ≤ P.top)
  (Lr Lc Li : ℕ) (Scc : Type) [Fintype Scc] [DecidableEq Scc] [Rk Scc]

/-- **Per-call cost bounds of the counted rank functions** of an invocation, on the ranks of
their arguments. -/
structure IRk.Cost (R : IRk) (c : ℕ) : Prop where
  md : ∀ i : Fin 2, (R.md i).cost ≤ c
  en : R.en.cost ≤ c
  yi : ∀ i : Fin (Lch P h Li), (R.yi i).cost ≤ c
  iR : ∀ a : Bits (Fin Lr), (R.iR (Rk.rk a)).cost ≤ c
  e : ∀ b : Bits (Fin (Lch P h Li)), (R.e (Rk.rk b)).cost ≤ c
  g : ∀ p : Bits (Fin Lr) × Bits (Fin (Lch P h Li)), (R.g (Rk.rk p)).cost ≤ c
  reg : ∀ v : Graded.Supply.Reg (Lr + Lc + Li + (P.sp h).M) (P.sp h).q (Hn l h) (P.wid h),
    (R.reg (Rk.rk v)).cost ≤ c
  pks : ∀ v : Graded.Supply.PkS (P.sp h).q (Hn l h) (P.wid h) (P.sp h).Rb
    (BatchW.ancN (P.sp h).rt.k (P.sp h).Rb), (R.pks (Rk.rk v)).cost ≤ c
  r : ∀ i : Fin ((P.sp h).Rb * P.wid h + (P.sp h).Rb * P.wid h), (R.r i).cost ≤ c
  gB : ∀ i : Fin (P.gI h), (R.gB i).cost ≤ c
  eB : ∀ i : Fin (P.kI h), (R.eB i).cost ≤ c
  iG : ∀ p : Bits (Fin Lr) × Bits (Fin Li), (R.iG (Rk.rk p)).cost ≤ c
  iC : ∀ x : Bits (Fin Lc), (R.iC (Rk.rk x)).cost ≤ c
  wd : ∀ ck : Bits (Fin Lc) × Fin ((P.sp h).Rb * P.wid h + (P.sp h).Rb * P.wid h + 1),
    (R.wd (Rk.rk ck)).cost ≤ c
  ax : R.ax.cost ≤ c
  tg : ∀ k : Fin ((P.sp h).Rb * P.wid h + (P.sp h).Rb * P.wid h), (R.tg k).cost ≤ c
  tg0 : R.tg0.cost ≤ c
  q4 : ∀ v : NW4 (hcL l h) (jcL l h) (CWt l h) (CDt l h), (R.q4 (Rk.rk v)).cost ≤ c
  anS : ∀ i : Fin 5, (R.anS i).cost ≤ c
  anG : ∀ i : Fin 2, (R.anG i).cost ≤ c
  wmu : ∀ i : Fin 2, (R.wmu i).cost ≤ c
  wsd : ∀ k : Fin (Level.rS l h), (R.wsd k).cost ≤ c
  wsc : ∀ x : SwT l h, (R.wsc (Rk.rk x)).cost ≤ c
  dat : ∀ v : Fin (uB l h) ⊕ Fin (bB l h), (R.dat (Rk.rk v)).cost ≤ c
  swd : ∀ ck : Bits (Fin Lc) × Fin (Level.rS l h), (R.swd (Rk.rk ck)).cost ≤ c
  sax : R.sax.cost ≤ c
  ts : ∀ k : TsA l h, (R.ts k).cost ≤ c
  chPl : ∀ (i : Fin (2 ^ hcL l h)) (v : CWs P h Lr Lc Li Scc), (R.chPl i (Rk.rk v)).cost ≤ c

/-- **Per-call cost bounds of the counted plan data** of an invocation on the arguments used. -/
structure IPl.Cost (D : IPl) (c : ℕ) : Prop where
  encG : ∀ a : Bits (Fin (P.gI h)), (D.encG (Rk.rk a)).cost ≤ c
  enc : ∀ a : Bits (Fin (P.kI h)), (D.enc (Rk.rk a)).cost ≤ c
  m' : ∀ a t, a < (P.sp h).M → t < nEv (P.sp h).q (Hn l h) → (D.m' a t).cost ≤ c
  nbr : ∀ r k, r < (P.sp h).Rb → k < 3 → (D.nbr r k).cost ≤ c

variable {R : IRk} (hR : R.OK P hl h hh Lr Lc Li Scc) {D : IPl} (hD : D.OK P h hT) {T : IDs}
  {Z cR cg : ℕ} (gR : ℕ → Cnt ℕ)
  (hgc : ∀ r, r < Rk.card (IW P h Lr Lc Li Scc) → (gR r).cost ≤ cg)

include hgc in
/-- A numbered family costs at most `cR + cg` on the ranks of its arguments. -/
lemma nm_cost_le {α : Type} [Rk α] (x : ℕ → Cnt ℕ) (F : α → IW P h Lr Lc Li Scc)
    (hx : ∀ a, (x (Rk.rk a)).val = (Rk.rk (F a) : ℕ)) (hxc : ∀ a : α, (x (Rk.rk a)).cost ≤ cR)
    (r : ℕ) (hr : r < Rk.card α) : (nm gR x r).cost ≤ cR + cg := by
  have e : ((Rk.rk (Rk.unrk (⟨r, hr⟩ : Fin (Rk.card α))) : Fin _) : ℕ) = r := by
    rw [Rk.rk_unrk]
  rw [← e]
  simp only [nm, numC_cost]
  have h1 := hxc (Rk.unrk ⟨r, hr⟩)
  have h2 := hgc (x (Rk.rk (Rk.unrk (⟨r, hr⟩ : Fin (Rk.card α))))).val
    (by rw [hx]; exact (Rk.rk _).isLt)
  omega

include hR hD hgc in
/-- The child numbering costs at most `cr + cg` on the ranks of the wires of a child call. -/
lemma chN_cost_le {cr : ℕ}
    (hcr : ∀ (i : Fin (2 ^ hcL l h)) (d : Fin 3) (x : ℕ),
      x < Rk.card (P.CW h Lr Lc (Lch P h Li) Scc) →
      (Gen.Level.CWg.callGR (CWgO.ofN (ISz.of P h Lr Lc Li Scc).cw) (ISz.of P h Lr Lc Li Scc).nRc
        (ISz.of P h Lr Lc Li Scc).Lin0 R.roV D.eIn d x).cost +
      (R.chPl i (Gen.Level.CWg.callGR (CWgO.ofN (ISz.of P h Lr Lc Li Scc).cw)
        (ISz.of P h Lr Lc Li Scc).nRc (ISz.of P h Lr Lc Li Scc).Lin0 R.roV D.eIn d x).val).cost
        ≤ cr)
    (i : Fin (2 ^ hcL l h)) (d : Fin 3) (x : ℕ)
    (hx : x < Rk.card (P.CW h Lr Lc (Lch P h Li) Scc)) :
    (chN (ISz.of P h Lr Lc Li Scc) (CWgO.ofN (ISz.of P h Lr Lc Li Scc).cw) R D gR i d x).cost ≤
      cr + cg := by
  have e : ((Rk.rk (Rk.unrk (⟨x, hx⟩ : Fin (Rk.card (P.CW h Lr Lc (Lch P h Li) Scc)))) :
      Fin _) : ℕ) = x := by rw [Rk.rk_unrk]
  have hc := hcr i d x hx
  have ev := Gen.Level.CWg.callGR_val (RoV Lr Lc (Li + P.Lin (h + 1)) (Lch P h Li) (P.kr h))
    (hcL l h) (jcL l h) (CWt l h) (CDt l h) Scc (nbOf h) (P.wid h) 23 (2 * hcL l h)
    (nWg (hcL l h) (jcL l h) (CWt l h)) (roV Lr Lc (Li + P.Lin (h + 1)) (P.kr h))
    (P.eIn h hT).toEmbedding R.roV D.eIn hR.roV hD.eIn d (Rk.unrk ⟨x, hx⟩)
  rw [e] at ev
  have hv : (R.chPl i (Gen.Level.CWg.callGR (CWgO.ofN (ISz.of P h Lr Lc Li Scc).cw)
      (ISz.of P h Lr Lc Li Scc).nRc (ISz.of P h Lr Lc Li Scc).Lin0 R.roV D.eIn d x).val).val <
      Rk.card (IW P h Lr Lc Li Scc) := by
    simp only [ISz.of]
    erw [ev, hR.chPl i _]
    exact (Rk.rk _).isLt
  have := hgc _ hv
  simp only [chN, cost_bind, numC_cost]
  omega

include hR hD hgc in
/-- **The cost of the description of the invocation of `P` at height `h + 1`**: at most
`invE (ISz.of …) Z (cR + cg) cD cT cQ` plus `3 · 2^{hc}` child descriptions of cost at most `X`
on the child numberings, for a numbering with values below `2^Z` and evaluations of cost at most
`cg` on the ranks of the wires of the invocation, rank functions and plan data of per-call cost
at most `cR` and `cD`, seed tables of cost at most `cT`, a correction table of cost at most
`cQ`, and child placements of cost at most `cr`. -/
theorem invR_cost_le (hRc : R.Cost P h Lr Lc Li Scc cR) {cD cT cQ cr X : ℕ}
    (hDc : D.Cost P h cD)
    (hsd : ∀ i a l' b k, i < 2 → a < 2 ^ Lr → l' < 2 ^ Lc → b < 2 ^ (Lch P h Li) →
      k < Level.rS l h → (T.sd i a l' b k).cost ≤ cT)
    (hQc : T.Qt.cost ≤ cQ) (hfit : IFit (ISz.of P h Lr Lc Li Scc) Z)
    (hgv : ∀ r, r < Rk.card (IW P h Lr Lc Li Scc) → (gR r).val < 2 ^ Z)
    (hcr : ∀ (i : Fin (2 ^ hcL l h)) (d : Fin 3) (x : ℕ),
      x < Rk.card (P.CW h Lr Lc (Lch P h Li) Scc) →
      (Gen.Level.CWg.callGR (CWgO.ofN (ISz.of P h Lr Lc Li Scc).cw) (ISz.of P h Lr Lc Li Scc).nRc
        (ISz.of P h Lr Lc Li Scc).Lin0 R.roV D.eIn d x).cost +
      (R.chPl i (Gen.Level.CWg.callGR (CWgO.ofN (ISz.of P h Lr Lc Li Scc).cw)
        (ISz.of P h Lr Lc Li Scc).nRc (ISz.of P h Lr Lc Li Scc).Lin0 R.roV D.eIn d x).val).cost
        ≤ cr)
    (chG : Fin (2 ^ hcL l h) → CallRec.NGen)
    (hch : ∀ (i : Fin (2 ^ hcL l h)) (gR' : ℕ → Cnt ℕ),
      (∀ r, r < Rk.card (P.CW h Lr Lc (Lch P h Li) Scc) → (gR' r).val < 2 ^ Z) →
      (∀ r, r < Rk.card (P.CW h Lr Lc (Lch P h Li) Scc) → (gR' r).cost ≤ cr + cg) →
      (chG i gR').cost ≤ X) :
    (invR (ISz.of P h Lr Lc Li Scc) R D T chG gR).cost ≤
      invE (ISz.of P h Lr Lc Li Scc) Z (cR + cg) cD cT cQ + 3 * 2 ^ hcL l h * X := by
  obtain ⟨hsup, hlabZ, hlab, hlabG, hhc, hcw, hread, hword, hwordZ, huβ, hnode, hts, hq4⟩ := hfit
  have hsup' := hsup
  obtain ⟨h2, -, -, -, hLr, hLc, hLi, -, -, -, -, -, -, -, -, -, -, -⟩ := hsup'
  have hhZ : 2 ^ hcL l h < 2 ^ Z := Nat.pow_lt_pow_right (by norm_num) (by
    show (ISz.of P h Lr Lc Li Scc).hc < Z
    omega)
  -- the numbering of the invocation and the child numberings
  have hg : ∀ w : IW P h Lr Lc Li Scc, (gR (Rk.rk w)).val = (fun w => (gR (Rk.rk w)).val) w :=
    fun _ => rfl
  have hf : ∀ w : IW P h Lr Lc Li Scc, (fun w => (gR (Rk.rk w)).val) w < 2 ^ Z := fun w =>
    hgv _ (Rk.rk w).isLt
  have hX : ∀ (i : Fin (2 ^ hcL l h)) (d : Fin 3), (chG i (chN (ISz.of P h Lr Lc Li Scc)
      (CWgO.ofN (ISz.of P h Lr Lc Li Scc).cw) R D gR i d)).cost ≤ X := fun i d =>
    hch i _ (fun x hx => chN_lt P hl h hh hT Lr Lc Li Scc hR hD _ gR hg hf i d x hx)
      (fun x hx => chN_cost_le P hl h hh hT Lr Lc Li Scc hR hD gR hgc hcr i d x hx)
  -- the numbered families
  have N1 : ∀ x : Cnt ℕ, ∀ a : IW P h Lr Lc Li Scc, x.val = (Rk.rk a : ℕ) → x.cost ≤ cR →
      (numC gR x).cost ≤ cR + cg := fun x a hxa hxc => by
    simp only [numC_cost]
    have := hgc x.val (by rw [hxa]; exact (Rk.rk a).isLt)
    omega
  -- the cost
  simp only [invR, cost_bind, addN_val, addN_cost, pow2C_val, Gen.Level.CWg.offC_val,
    reverseC_cost]
  have b1 : cN (ISz.of P h Lr Lc Li Scc).Li (ISz.of P h Lr Lc Li Scc).Lin1 ≤ cB Z :=
    cN_le_cB (by omega) (by omega)
  have b2 : cN ((ISz.of P h Lr Lc Li Scc).Li + (ISz.of P h Lr Lc Li Scc).Lin1) 1 ≤ cB Z :=
    cN_le_cB (by omega) (by omega)
  have b3 : (pow2C (ISz.of P h Lr Lc Li Scc).hc).cost ≤ (ISz.of P h Lr Lc Li Scc).hc * cB Z :=
    (pow2C_cost_le _).trans (Nat.mul_le_mul_left _ (cB_mono (by omega)))
  have b4 := Gen.Level.CWg.offC_cost_le (Z := Z) _ hcw
  have b5 : cN (ISz.of P h Lr Lc Li Scc).hc 6 ≤ cB Z := cN_le_cB (by omega) (by omega)
  have b6 := N1 (R.md 1) _ (hR.md 1) (hRc.md 1)
  have b7 := N1 R.en _ hR.en hRc.en
  have b8 := N1 R.sax _ hR.sax hRc.sax
  have b9 := Ext.gPrepR_cost_le (Z := Z) (ISz.of P h Lr Lc Li Scc).Lr
    ((ISz.of P h Lr Lc Li Scc).Li + (ISz.of P h Lr Lc Li Scc).Lin1 + 1) (nm gR R.yi) (nm gR R.iR)
    (nm gR R.e) (nm gR R.g) (cy := cR + cg) (cr := cR + cg) (ce := cR + cg) (cg := cR + cg) hLr
    hlab hlabG (fun i hi => nm_cost_le P h Lr Lc Li Scc gR hgc (α := Fin (Lch P h Li)) R.yi _ hR.yi
      hRc.yi i hi)
    (fun a ha => nm_cost_le P h Lr Lc Li Scc gR hgc (α := Bits (Fin Lr)) R.iR _ hR.iR hRc.iR a ha)
    (fun b hb => nm_cost_le P h Lr Lc Li Scc gR hgc (α := Bits (Fin (Lch P h Li))) R.e _ hR.e
      hRc.e b hb)
    (fun r hr => nm_cost_le P h Lr Lc Li Scc gR hgc (α := Bits (Fin Lr) × Bits (Fin (Lch P h Li)))
      R.g _ hR.g hRc.g r hr)
  have b10 := length_gPrepR (ISz.of P h Lr Lc Li Scc).Lr
    ((ISz.of P h Lr Lc Li Scc).Li + (ISz.of P h Lr Lc Li Scc).Lin1 + 1) (nm gR R.yi) (nm gR R.iR)
    (nm gR R.e) (nm gR R.g)
  have hencGv : ∀ r, r < 2 ^ P.gI h → (D.encG r).val < (P.sp h).M := fun r hr => by
    have e : ((Rk.rk (Rk.unrk (⟨r, hr⟩ : Fin (Rk.card (Bits (Fin (P.gI h)))))) : Fin _) : ℕ) =
        r := by rw [Rk.rk_unrk]
    rw [← e, hD.encG]
    exact Fin.isLt _
  have hencv : ∀ r, r < 2 ^ P.kI h → (D.enc r).val < (P.sp h).q * (P.sp h).q := fun r hr =>
    val_of_rk D.enc (P.sp h).enc hD.enc r hr
  have b11 := supR_cost_le ⟨(ISz.of P h Lr Lc Li Scc).Lr, (ISz.of P h Lr Lc Li Scc).Lc,
    (ISz.of P h Lr Lc Li Scc).Li, (ISz.of P h Lr Lc Li Scc).M, (ISz.of P h Lr Lc Li Scc).q,
    (ISz.of P h Lr Lc Li Scc).nb, 2 ^ (ISz.of P h Lr Lc Li Scc).hc, (ISz.of P h Lr Lc Li Scc).w,
    (ISz.of P h Lr Lc Li Scc).Rb, (ISz.of P h Lr Lc Li Scc).rk, (ISz.of P h Lr Lc Li Scc).g,
    (ISz.of P h Lr Lc Li Scc).k⟩ (supFam R D T gR) (cn := cR + cg) (cD := cD) (cQ := cQ) hsup
    (P.sp h).rt rfl (P.wid_pos h) (P.sp h).m' hD.m' hD.nbr hencGv hencv
    (fun r hr => nm_cost_le P h Lr Lc Li Scc gR hgc
      (α := Graded.Supply.Reg (Lr + Lc + Li + (P.sp h).M) (P.sp h).q (Hn l h) (P.wid h)) R.reg _
      hR.reg hRc.reg r hr)
    (fun r hr => nm_cost_le P h Lr Lc Li Scc gR hgc
      (α := Graded.Supply.PkS (P.sp h).q (Hn l h) (P.wid h) (P.sp h).Rb
        (BatchW.ancN (P.sp h).rt.k (P.sp h).Rb)) R.pks _ hR.pks hRc.pks r hr)
    (fun r hr => nm_cost_le P h Lr Lc Li Scc gR hgc
      (α := Fin ((P.sp h).Rb * P.wid h + (P.sp h).Rb * P.wid h)) R.r _ hR.r hRc.r r hr)
    (fun r hr => nm_cost_le P h Lr Lc Li Scc gR hgc (α := Fin (P.gI h)) R.gB _ hR.gB hRc.gB r hr)
    (fun r hr => nm_cost_le P h Lr Lc Li Scc gR hgc (α := Fin (P.kI h)) R.eB _ hR.eB hRc.eB r hr)
    (fun r hr => cost_of_rk (α := Bits (Fin (P.gI h))) D.encG hDc.encG r hr)
    (fun r hr => cost_of_rk (α := Bits (Fin (P.kI h))) D.enc hDc.enc r hr)
    hDc.m' hDc.nbr hQc
    (fun r hr => nm_cost_le P h Lr Lc Li Scc gR hgc (α := Bits (Fin Lr) × Bits (Fin Li)) R.iG _
      hR.iG hRc.iG r hr)
    (fun r hr => nm_cost_le P h Lr Lc Li Scc gR hgc (α := Bits (Fin Lc)) R.iC _ hR.iC hRc.iC r hr)
    (fun r hr => nm_cost_le P h Lr Lc Li Scc gR hgc
      (α := Bits (Fin Lc) × Fin ((P.sp h).Rb * P.wid h + (P.sp h).Rb * P.wid h + 1)) R.wd _ hR.wd
      hRc.wd r hr)
    (N1 R.ax _ hR.ax hRc.ax)
    (fun r hr => nm_cost_le P h Lr Lc Li Scc gR hgc
      (α := Fin ((P.sp h).Rb * P.wid h + (P.sp h).Rb * P.wid h)) R.tg _ hR.tg hRc.tg r hr)
    (N1 R.tg0 _ hR.tg0 hRc.tg0) b6
  -- the words
  have hw : ∀ i : ℕ, i < 2 → (wordR (ISz.of P h Lr Lc Li Scc).u (ISz.of P h Lr Lc Li Scc).β
      (ISz.of P h Lr Lc Li Scc).t (nm gR R.wmu) (nm gR R.wsd) (nm gR R.dat) (nm gR R.wsc)
      (pure (numC gR R.en).val) i (Ext.extReadR (ISz.of P h Lr Lc Li Scc).Lr
        (ISz.of P h Lr Lc Li Scc).Lc
        ((ISz.of P h Lr Lc Li Scc).Li + (ISz.of P h Lr Lc Li Scc).Lin1 + 1)
        (ISz.of P h Lr Lc Li Scc).rS (T.sd i) (nm gR R.g) (nm gR R.iC) (nm gR R.swd)
        (numC gR R.sax).val (nm gR R.wsd))).cost ≤
      wordC (ISz.of P h Lr Lc Li Scc).u (ISz.of P h Lr Lc Li Scc).β (ISz.of P h Lr Lc Li Scc).t
        (ISz.of P h Lr Lc Li Scc).Lr (ISz.of P h Lr Lc Li Scc).Lc
        ((ISz.of P h Lr Lc Li Scc).Li + (ISz.of P h Lr Lc Li Scc).Lin1 + 1)
        (ISz.of P h Lr Lc Li Scc).rS Z cT (cR + cg) := fun i hi =>
    wordR_cost_le _ _ _ _ _ _ _ _ i _ _ _ _ _ _ _ _ _ _ h2 hLr hLc hlab hlabG hread hword huβ
      hwordZ (fun a l' b k ha hl' hb hk => hsd i a l' b k hi ha hl' hb hk)
      (fun r hr => nm_cost_le P h Lr Lc Li Scc gR hgc
        (α := Bits (Fin Lr) × Bits (Fin (Lch P h Li))) R.g _ hR.g hRc.g r hr)
      (fun r hr => nm_cost_le P h Lr Lc Li Scc gR hgc (α := Bits (Fin Lc)) R.iC _ hR.iC hRc.iC r
        hr)
      (fun r hr => nm_cost_le P h Lr Lc Li Scc gR hgc
        (α := Bits (Fin Lc) × Fin (Level.rS l h)) R.swd _ hR.swd hRc.swd r hr)
      (fun r hr => nm_cost_le P h Lr Lc Li Scc gR hgc (α := Fin (Level.rS l h)) R.wsd _ hR.wsd
        hRc.wsd r hr)
      (fun r hr => nm_cost_le P h Lr Lc Li Scc gR hgc (α := Fin 2) R.wmu _ hR.wmu hRc.wmu r hr)
      (fun r hr => nm_cost_le P h Lr Lc Li Scc gR hgc (α := Fin (Level.rS l h)) R.wsd _ hR.wsd
        hRc.wsd r hr)
      (fun r hr => nm_cost_le P h Lr Lc Li Scc gR hgc (α := Fin (uB l h) ⊕ Fin (bB l h)) R.dat _
        hR.dat hRc.dat r hr)
      (fun r hr => nm_cost_le P h Lr Lc Li Scc gR hgc (α := SwT l h) R.wsc _ hR.wsc hRc.wsc r hr)
      hi
  -- the core
  have hN4 := nw4_card (hcL l h) (jcL l h) (CWt l h) (CDt l h)
  have hcore := coreR_cost_le' (Z := Z)
    (X := slotLoc (ISz.of P h Lr Lc Li Scc).hc (ISz.of P h Lr Lc Li Scc).nw
      (ISz.of P h Lr Lc Li Scc).cw Z (cR + cg) + 3 * X) (2 ^ (ISz.of P h Lr Lc Li Scc).hc)
    (slotG (ISz.of P h Lr Lc Li Scc) (CWgO.ofN (ISz.of P h Lr Lc Li Scc).cw)
      (2 ^ (ISz.of P h Lr Lc Li Scc).hc) ((ISz.of P h Lr Lc Li Scc).hc + 6)
      (numC gR (R.md 1)).val (numC gR R.en).val R D chG gR) hhZ (fun r hr =>
      slotG_cost_le P h Lr Lc Li Scc R D chG gR (numC gR (R.md 1)).val (numC gR R.en).val r hr hcw
        hhc hts hq4
        (fun x hx => nm_cost_le P h Lr Lc Li Scc gR hgc
          (α := NW4 (hcL l h) (jcL l h) (CWt l h) (CDt l h)) R.q4 _ hR.q4 hRc.q4 x
          (by have := hN4.1; omega))
        (fun k hk => nm_cost_le P h Lr Lc Li Scc gR hgc (α := TsA l h) R.ts _ hR.ts hRc.ts k hk)
        (fun x hx => nm_cost_le P h Lr Lc Li Scc gR hgc (α := CWs P h Lr Lc Li Scc) (R.chPl r) _
          (hR.chPl ⟨r, hr⟩) (hRc.chPl ⟨r, hr⟩) x (by rw [card_CWg]; exact hx))
        (fun v => by
          rw [numC_val hg (hR.chPl ⟨r, hr⟩ v)]
          exact hf _)
        (fun d => hX ⟨r, hr⟩ d))
  -- the node
  have hnodeB := nodeR_cost_le (Z := Z) (cn := cR + cg) (ISz.of P h Lr Lc Li Scc).hc
    (ISz.of P h Lr Lc Li Scc).jc (ISz.of P h Lr Lc Li Scc).nCW (nm gR R.q4)
    (numC gR (R.md 1)).val (numC gR R.en).val (nm gR R.anS) (nm gR R.anG)
    (wordR (ISz.of P h Lr Lc Li Scc).u (ISz.of P h Lr Lc Li Scc).β
      (ISz.of P h Lr Lc Li Scc).t (nm gR R.wmu) (nm gR R.wsd) (nm gR R.dat) (nm gR R.wsc)
      (pure (numC gR R.en).val) 0 (Ext.extReadR (ISz.of P h Lr Lc Li Scc).Lr
        (ISz.of P h Lr Lc Li Scc).Lc
        ((ISz.of P h Lr Lc Li Scc).Li + (ISz.of P h Lr Lc Li Scc).Lin1 + 1)
        (ISz.of P h Lr Lc Li Scc).rS (T.sd 0) (nm gR R.g) (nm gR R.iC) (nm gR R.swd)
        (numC gR R.sax).val (nm gR R.wsd)))
    (coreR (2 ^ (ISz.of P h Lr Lc Li Scc).hc)
      (slotG (ISz.of P h Lr Lc Li Scc) (CWgO.ofN (ISz.of P h Lr Lc Li Scc).cw)
        (2 ^ (ISz.of P h Lr Lc Li Scc).hc) ((ISz.of P h Lr Lc Li Scc).hc + 6)
        (numC gR (R.md 1)).val (numC gR R.en).val R D chG gR))
    (wordR (ISz.of P h Lr Lc Li Scc).u (ISz.of P h Lr Lc Li Scc).β
      (ISz.of P h Lr Lc Li Scc).t (nm gR R.wmu) (nm gR R.wsd) (nm gR R.dat) (nm gR R.wsc)
      (pure (numC gR R.en).val) 1 (Ext.extReadR (ISz.of P h Lr Lc Li Scc).Lr
        (ISz.of P h Lr Lc Li Scc).Lc
        ((ISz.of P h Lr Lc Li Scc).Li + (ISz.of P h Lr Lc Li Scc).Lin1 + 1)
        (ISz.of P h Lr Lc Li Scc).rS (T.sd 1) (nm gR R.g) (nm gR R.iC) (nm gR R.swd)
        (numC gR R.sax).val (nm gR R.wsd)))
    hnode (fun r hr => nm_cost_le P h Lr Lc Li Scc gR hgc
      (α := NW4 (hcL l h) (jcL l h) (CWt l h) (CDt l h)) R.q4 _ hR.q4 hRc.q4 r
      (by have := hN4.2; exact lt_of_lt_of_le hr this))
    (fun r hr => nm_cost_le P h Lr Lc Li Scc gR hgc (α := Fin 5) R.anS _ hR.anS hRc.anS r hr)
    (fun r hr => nm_cost_le P h Lr Lc Li Scc gR hgc (α := Fin 2) R.anG _ hR.anG hRc.anG r hr)
  have hw0 := hw 0 (by norm_num)
  have hw1 := hw 1 (by norm_num)
  -- the mode
  have b13 := modeR_cost_le (nm gR R.md) (numC gR R.en).val (cn := cR + cg)
    (Prg.seq (Prg.gates (Ext.gPrepR (ISz.of P h Lr Lc Li Scc).Lr
      ((ISz.of P h Lr Lc Li Scc).Li + (ISz.of P h Lr Lc Li Scc).Lin1 + 1) (nm gR R.yi)
      (nm gR R.iR) (nm gR R.e) (nm gR R.g)).val)
      (Prg.seq (supR ⟨(ISz.of P h Lr Lc Li Scc).Lr, (ISz.of P h Lr Lc Li Scc).Lc,
        (ISz.of P h Lr Lc Li Scc).Li, (ISz.of P h Lr Lc Li Scc).M, (ISz.of P h Lr Lc Li Scc).q,
        (ISz.of P h Lr Lc Li Scc).nb, 2 ^ (ISz.of P h Lr Lc Li Scc).hc,
        (ISz.of P h Lr Lc Li Scc).w, (ISz.of P h Lr Lc Li Scc).Rb, (ISz.of P h Lr Lc Li Scc).rk,
        (ISz.of P h Lr Lc Li Scc).g, (ISz.of P h Lr Lc Li Scc).k⟩ (supFam R D T gR)).val
        (Prg.seq (nodeR (ISz.of P h Lr Lc Li Scc).hc (ISz.of P h Lr Lc Li Scc).jc
          (ISz.of P h Lr Lc Li Scc).nCW (nm gR R.q4) (pure (numC gR (R.md 1)).val)
          (pure (numC gR R.en).val) (nm gR R.anS) (nm gR R.anG)
          (wordR (ISz.of P h Lr Lc Li Scc).u (ISz.of P h Lr Lc Li Scc).β
            (ISz.of P h Lr Lc Li Scc).t (nm gR R.wmu) (nm gR R.wsd) (nm gR R.dat) (nm gR R.wsc)
            (pure (numC gR R.en).val) 0 (Ext.extReadR (ISz.of P h Lr Lc Li Scc).Lr
              (ISz.of P h Lr Lc Li Scc).Lc
              ((ISz.of P h Lr Lc Li Scc).Li + (ISz.of P h Lr Lc Li Scc).Lin1 + 1)
              (ISz.of P h Lr Lc Li Scc).rS (T.sd 0) (nm gR R.g) (nm gR R.iC) (nm gR R.swd)
              (numC gR R.sax).val (nm gR R.wsd)))
          (coreR (2 ^ (ISz.of P h Lr Lc Li Scc).hc)
            (slotG (ISz.of P h Lr Lc Li Scc) (CWgO.ofN (ISz.of P h Lr Lc Li Scc).cw)
              (2 ^ (ISz.of P h Lr Lc Li Scc).hc) ((ISz.of P h Lr Lc Li Scc).hc + 6)
              (numC gR (R.md 1)).val (numC gR R.en).val R D chG gR))
          (wordR (ISz.of P h Lr Lc Li Scc).u (ISz.of P h Lr Lc Li Scc).β
            (ISz.of P h Lr Lc Li Scc).t (nm gR R.wmu) (nm gR R.wsd) (nm gR R.dat) (nm gR R.wsc)
            (pure (numC gR R.en).val) 1 (Ext.extReadR (ISz.of P h Lr Lc Li Scc).Lr
              (ISz.of P h Lr Lc Li Scc).Lc
              ((ISz.of P h Lr Lc Li Scc).Li + (ISz.of P h Lr Lc Li Scc).Lin1 + 1)
              (ISz.of P h Lr Lc Li Scc).rS (T.sd 1) (nm gR R.g) (nm gR R.iC) (nm gR R.swd)
              (numC gR R.sax).val (nm gR R.wsd)))).val
          (Prg.gates (reverseC (Ext.gPrepR (ISz.of P h Lr Lc Li Scc).Lr
            ((ISz.of P h Lr Lc Li Scc).Li + (ISz.of P h Lr Lc Li Scc).Lin1 + 1) (nm gR R.yi)
            (nm gR R.iR) (nm gR R.e) (nm gR R.g)).val).val))))
    (fun i hi => nm_cost_le P h Lr Lc Li Scc gR hgc (α := Fin 2) R.md _ hR.md hRc.md i hi)
  have e1 : 2 ^ (ISz.of P h Lr Lc Li Scc).hc * (slotLoc (ISz.of P h Lr Lc Li Scc).hc
      (ISz.of P h Lr Lc Li Scc).nw (ISz.of P h Lr Lc Li Scc).cw Z (cR + cg) + 3 * X) =
      2 ^ (ISz.of P h Lr Lc Li Scc).hc * slotLoc (ISz.of P h Lr Lc Li Scc).hc
        (ISz.of P h Lr Lc Li Scc).nw (ISz.of P h Lr Lc Li Scc).cw Z (cR + cg) +
      3 * 2 ^ (ISz.of P h Lr Lc Li Scc).hc * X := by ring
  have e2 : 3 * 2 ^ (ISz.of P h Lr Lc Li Scc).hc * X = 3 * 2 ^ hcL l h * X := rfl
  unfold invE prepC
  clear hX hw hch hcr hgv hgc hsd hRc hDc hencGv hencv N1 hg hf
  generalize cB Z = C at *
  linarith

/-- **The fixed part of the cost bound of an invocation** (`CallRec.costLED_genCall`). -/
def invA (S : ISz) (Z cR cD cT cQ : ℕ) : ℕ := invE S Z cR cD cT cQ

/-- **The number of evaluations of the numbering in the cost bound of an invocation**: the slope
of `invE` in the cost of the numbered families. -/
def invN (S : ISz) (Z cD cT cQ : ℕ) : ℕ := invE S Z 1 cD cT cQ - invE S Z 0 cD cT cQ

include hR hD in
/-- **The cost of the description of the invocation of `P` at height `h + 1` on the ranks of its
wires** (`CallRec.CostLED`), in the form of the recursion `CallRec.costLED_genCall`: the fixed
part `invA` and `invN` numbering evaluations, plus `3 · 2^{hc}` child descriptions with
numberings costing at most `cr` more than the numbering of the invocation. The hypotheses:
per-call costs of the rank functions (`IRk.Cost`, at most `cR`), of the plan data (`IPl.Cost`,
at most `cD`), of the seed tables (at most `cT` on the arguments read) and of the correction
table (at most `cQ`); the size conditions `IFit`; the placements of the child calls (`callGR`
and `chPl`) costing at most `cr` on the ranks of the child wires. -/
theorem invR_costLED (hRc : R.Cost P h Lr Lc Li Scc cR) {cD cT cQ cr : ℕ}
    (hDc : D.Cost P h cD)
    (hsd : ∀ i a l' b k, i < 2 → a < 2 ^ Lr → l' < 2 ^ Lc → b < 2 ^ (Lch P h Li) →
      k < Level.rS l h → (T.sd i a l' b k).cost ≤ cT)
    (hQc : T.Qt.cost ≤ cQ) (hfit : IFit (ISz.of P h Lr Lc Li Scc) Z)
    (hcr : ∀ (i : Fin (2 ^ hcL l h)) (d : Fin 3) (x : ℕ),
      x < Rk.card (P.CW h Lr Lc (Lch P h Li) Scc) →
      (Gen.Level.CWg.callGR (CWgO.ofN (ISz.of P h Lr Lc Li Scc).cw) (ISz.of P h Lr Lc Li Scc).nRc
        (ISz.of P h Lr Lc Li Scc).Lin0 R.roV D.eIn d x).cost +
      (R.chPl i (Gen.Level.CWg.callGR (CWgO.ofN (ISz.of P h Lr Lc Li Scc).cw)
        (ISz.of P h Lr Lc Li Scc).nRc (ISz.of P h Lr Lc Li Scc).Lin0 R.roV D.eIn d x).val).cost
        ≤ cr)
    (chG : Fin (2 ^ hcL l h) → CallRec.NGen) {Ac nc : ℕ}
    (hch : ∀ i, CallRec.CostLED Z (Rk.card (P.CW h Lr Lc (Lch P h Li) Scc)) (chG i) Ac nc) :
    CallRec.CostLED Z (Rk.card (IW P h Lr Lc Li Scc)) (invR (ISz.of P h Lr Lc Li Scc) R D T chG)
      (invA (ISz.of P h Lr Lc Li Scc) Z cR cD cT cQ + 3 * 2 ^ hcL l h * (Ac + nc * cr))
      (invN (ISz.of P h Lr Lc Li Scc) Z cD cT cQ + 3 * 2 ^ hcL l h * nc) := by
  intro cg gR hgv hgc
  have key := invR_cost_le P hl h hh hT Lr Lc Li Scc hR hD gR hgc hRc (X := Ac + nc * (cr + cg))
    hDc hsd hQc hfit hgv hcr chG (fun i gR' hv hc => hch i (cr + cg) gR' hv hc)
  rw [(invE_aff (ISz.of P h Lr Lc Li Scc) Z cD cT cQ).split cR cg] at key
  refine key.trans (le_of_eq ?_)
  unfold invA invN
  ring

end Inst

end InvG

end Gen

end Graded
