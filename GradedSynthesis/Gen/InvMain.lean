import GradedSynthesis.Gen.InvSup
import GradedSynthesis.Gen.InvSlot
import GradedSynthesis.Gen.InvNode

/-!
# The description of one invocation (Sections 7.2–7.5; Theorem 2.2)

The circuit of an invocation at height `h + 1` (`Level.invC`) is, in the mode of its direction
and enable (`modeC`), the preparation of the indicators of the full child label (`prepI`), the
supply stage (`supI`: the compact packed supply of its packed phase state, whose consumption is
one phase-state consumption with the correction of Eq. (161), and the conditional reversal of the
bundles), the node wrapper (`nodeC`) around the two basis words (`wordI`) and the timestamped
product of the time slots (`coreI`), each time slot running three calls of its child call
circuit, and the indicators erased.

This file assembles the counted description `invR` of an invocation from

* the numbers of the invocation (`ISz`, `ISz.of`: the widths of the labels, the numbers of the
  supply, the node and the words, the sizes of the colour wires);
* counted rank functions of the wire families of the invocation (`IRk`, with `IRk.OK`: each
  computes the rank `Rk.rk` in `Level.IW` of the wires of its family from the ranks of their
  arguments);
* counted families of the plan data (`IPl`: the encodings of the group and entry registers, the
  bank, the router, the compact addresses `P.eIn`) and of the description data (`IDs`: the seed
  tables `sdT` of the words and the table of the corrections `QI` in the layout of
  `CRule.ofAbs`);
* the generators of the child call circuits;

and a counted numbering `gR` of the invocation's wires on their ranks: every wire family is
numbered by `gR` composed with its rank function.

**`invR_describes`**: if the generators of the child calls describe the child call circuits, the
generator of the invocation describes the invocation circuit (`CallRec.Describes`: for every
injective numbering computed on the ranks, the description expands to the circuit relabelled,
and its consumptions are legalisable).
-/

set_option linter.unusedSectionVars false
set_option synthInstance.maxSize 65536

namespace Graded

namespace Gen

namespace InvG

open Exec Graded.Level Graded.Round Graded.Depth Graded.Prog Graded.Supply Graded.Bank

/-! ### The numbers of an invocation -/

/-- **The numbers of an invocation at height `h + 1`**: the label widths, the inner label widths
of the invocation and of its children, the group bits of the time slots and the address widths
of the node, the child work wires, the work wires of the node, the words of the node, the
supply's numbers (groups, entries, bundle size, width, bank registers, router address bits,
group and entry registers), the sizes of the colour wires and the rank count of the read-only
region of the child calls. -/
structure ISz where
  Lr : ℕ
  Lc : ℕ
  Li : ℕ
  Lin1 : ℕ
  Lin0 : ℕ
  hc : ℕ
  jc : ℕ
  nCW : ℕ
  nw : ℕ
  u : ℕ
  β : ℕ
  t : ℕ
  rS : ℕ
  M : ℕ
  q : ℕ
  nb : ℕ
  w : ℕ
  Rb : ℕ
  rk : ℕ
  g : ℕ
  k : ℕ
  cw : CWgN
  nRc : ℕ

/-- **The numbers of the invocation** of the plan `P` at height `h + 1`. -/
noncomputable def ISz.of {l : ℕ} (P : Plan l) (h Lr Lc Li : ℕ) (Scc : Type) [Rk Scc] : ISz where
  Lr := Lr
  Lc := Lc
  Li := Li
  Lin1 := P.Lin (h + 1)
  Lin0 := P.Lin h
  hc := hcL l h
  jc := jcL l h
  nCW := Rk.card (CWt l h)
  nw := Fintype.card (WN (hcL l h) (jcL l h) (CWt l h))
  u := uB l h
  β := bB l h
  t := tW l
  rS := Level.rS l h
  M := (P.sp h).M
  q := (P.sp h).q
  nb := nbOf h
  w := P.wid h
  Rb := (P.sp h).Rb
  rk := (P.sp h).rt.k
  g := P.gI h
  k := P.kI h
  cw := CWgN.of (RoV Lr Lc (Li + P.Lin (h + 1)) (Lch P h Li) (P.kr h)) (hcL l h) (jcL l h)
    (CWt l h) (CDt l h) Scc (nbOf h) (P.wid h) 23 (2 * hcL l h) (nWg (hcL l h) (jcL l h) (CWt l h))
  nRc := Rk.card (RoC Lr Lc (Lch P h Li) (P.kr h))

/-! ### The counted families -/

/-- **Counted rank functions of the wire families of an invocation**: each computes, from the
rank of the argument, the rank of the wire among the invocation's wires. -/
structure IRk where
  /-- The mode wires `CallW.md`. -/
  md : ℕ → Cnt ℕ
  /-- The enable wire `enW`. -/
  en : Cnt ℕ
  /-- The internal label bits of the child calls `yiCh`. -/
  yi : ℕ → Cnt ℕ
  /-- The row indicators `iRI`. -/
  iR : ℕ → Cnt ℕ
  /-- The internal indicators of the full label `eW'`. -/
  e : ℕ → Cnt ℕ
  /-- The combined indicators of the full label `gW'`. -/
  g : ℕ → Cnt ℕ
  /-- The supply's registers `(ulay …).W.e`. -/
  reg : ℕ → Cnt ℕ
  /-- The bank's scratch `(ulay …).f`. -/
  pks : ℕ → Cnt ℕ
  /-- The parent register `(ulay …).r`. -/
  r : ℕ → Cnt ℕ
  /-- The binary group register `(ulay …).gB`. -/
  gB : ℕ → Cnt ℕ
  /-- The binary entry register `(ulay …).eB`. -/
  eB : ℕ → Cnt ℕ
  /-- The combined indicators of the read-only region `CallW.ro (RoC.iG p)`. -/
  iG : ℕ → Cnt ℕ
  /-- The column indicators `CallW.ro (RoC.iC c)`. -/
  iC : ℕ → Cnt ℕ
  /-- The read words of the corrections `wdI`. -/
  wd : ℕ → Cnt ℕ
  /-- The auxiliary wire of the reads `CallW.ro RoC.ax`. -/
  ax : Cnt ℕ
  /-- The target word of the corrections `tgC`. -/
  tg : ℕ → Cnt ℕ
  /-- The scalar wire of the corrections `tgC₀`. -/
  tg0 : Cnt ℕ
  /-- The node's wires `q4W`. -/
  q4 : ℕ → Cnt ℕ
  /-- The ancillas of the sign and flag step `anSW`. -/
  anS : ℕ → Cnt ℕ
  /-- The ancillas of the grade steps `anGW`. -/
  anG : ℕ → Cnt ℕ
  /-- The mode wires of the basis words `wμ`. -/
  wmu : ℕ → Cnt ℕ
  /-- The seed register of the basis words `wsd`. -/
  wsd : ℕ → Cnt ℕ
  /-- The scratch of the basis words `wsc`. -/
  wsc : ℕ → Cnt ℕ
  /-- The data wires of the basis words `(wLay …).dat`. -/
  dat : ℕ → Cnt ℕ
  /-- The read scratch of the seed loads: words `swd`. -/
  swd : ℕ → Cnt ℕ
  /-- The read scratch of the seed loads: auxiliary wire `sax`. -/
  sax : Cnt ℕ
  /-- The ancillas of the timestamp transpositions `tsW`. -/
  ts : ℕ → Cnt ℕ
  /-- The placement of the colour wires of time slot `i`, `chPl i`. -/
  chPl : ℕ → ℕ → Cnt ℕ
  /-- The embedding of the child call's read-only region `roV` (ranks in `RoV ⊕ Fin 2`). -/
  roV : ℕ → Cnt ℕ

/-- **Counted families of the plan data of an invocation**: the encodings of the group register
(values) and of the entry register (ranks), the bank `m'` and the router `nbr` of the supply, and
the compact addresses `P.eIn` (ranks). -/
structure IPl where
  encG : ℕ → Cnt ℕ
  enc : ℕ → Cnt ℕ
  m' : ℕ → ℕ → Cnt (ℕ × ℕ)
  nbr : ℕ → ℕ → Cnt ℕ
  eIn : ℕ → Cnt ℕ

/-- **Counted families of the description data of an invocation**: the bits of the seed tables of
the two words (`sd i r c y k`, on the ranks of the row, the column and the full child label) and
the table of the corrections of the consumption in the layout of `CRule.ofAbs`. -/
structure IDs where
  sd : ℕ → ℕ → ℕ → ℕ → ℕ → Cnt Bool
  Qt : Cnt (List (List (List (List (List Bool)))))

/-! ### The generator -/

/-- The counted numbering of a wire family: the rank function, then the numbering `gR`. -/
abbrev nm (gR : ℕ → Cnt ℕ) (x : ℕ → Cnt ℕ) (r : ℕ) : Cnt ℕ := numC gR (x r)

/-- **The counted families of the supply stage** from the rank functions and the numbering. -/
def supFam (R : IRk) (D : IPl) (T : IDs) (gR : ℕ → Cnt ℕ) : SupF where
  e := nm gR R.reg
  s := nm gR R.pks
  r := nm gR R.r
  gB := nm gR R.gB
  eB := nm gR R.eB
  encG := D.encG
  enc := D.enc
  m' := D.m'
  nbr := D.nbr
  Qt := T.Qt
  iG := nm gR R.iG
  iC := nm gR R.iC
  wd := nm gR R.wd
  ax := numC gR R.ax
  tg := nm gR R.tg
  tg0 := numC gR R.tg0
  cw := numC gR (R.md 1)

/-- The child generator of the time slot of rank `r` (the empty description off the slots). -/
def chSel {n : ℕ} (chG : Fin n → CallRec.NGen) (r : ℕ) (gR : ℕ → Cnt ℕ) : Cnt (Prg CRule ℕ) :=
  if hr : r < n then chG ⟨r, hr⟩ gR else pure (.gates [])

/-- **The counted time slot of rank `r`**: the colour bits of the slot and of its reversal, the
numbering of the colour wires through the placement `chPl r`, the colour circuit with the three
child calls (numbered through `callGR` and the placement), inside the timestamp transpositions. -/
def slotG (S : ISz) (O : CWgO) (nS o6 wa we : ℕ) (R : IRk) (D : IPl)
    (chG : Fin (2 ^ S.hc) → CallRec.NGen) (gR : ℕ → Cnt ℕ) (r : ℕ) : Cnt (Prg CRule ℕ) := do
  let r₁ ← addN r 1
  let r' ← subC nS r₁
  let c ← ltC r nS
  let wR : ℕ → Cnt ℕ := fun x => numC gR (R.chPl r x)
  let chP : ℕ → Cnt (Prg CRule ℕ) := fun d =>
    if c then chSel chG r fun x => do
      let y ← Gen.Level.CWg.callGR O S.nRc S.Lin0 R.roV D.eIn d x
      wR y
    else pure (.gates [])
  tsR S.hc S.nw (fun i => do let x ← addN 5 i; numC gR (R.q4 x))
    (fun i => do let x ← addN o6 i; numC gR (R.q4 x)) wa we (nm gR R.ts)
    (Gen.Level.colFBitR r) (Gen.Level.colFBitR r')
    (slotR O wR O.nRo (gxR (Gen.Level.colFBitR r) (Gen.Level.colFBitR r'))
      (Gen.Level.colFBitR r) chP)

/-- **The counted description of an invocation** (`Level.invC`), from the numbers `S`, the rank
functions `R` of its wire families, the plan data `D`, the description data `T`, the generators
`chG` of the child call circuits and the counted numbering `gR` of its wires on their ranks. -/
def invR (S : ISz) (R : IRk) (D : IPl) (T : IDs) (chG : Fin (2 ^ S.hc) → CallRec.NGen)
    (gR : ℕ → Cnt ℕ) : Cnt (Prg CRule ℕ) := do
  let a ← addN S.Li S.Lin1
  let Lch ← addN a 1
  let nS ← pow2C S.hc
  let O ← Level.CWg.offC S.cw
  let o₁ ← addN S.hc 6
  let wa ← numC gR (R.md 1)
  let we ← numC gR R.en
  let sx ← numC gR R.sax
  let prep ← Ext.gPrepR S.Lr Lch (nm gR R.yi) (nm gR R.iR) (nm gR R.e) (nm gR R.g)
  let prepRev ← reverseC prep
  let sup ← supR ⟨S.Lr, S.Lc, S.Li, S.M, S.q, S.nb, nS, S.w, S.Rb, S.rk, S.g, S.k⟩
    (supFam R D T gR)
  let node ← nodeR S.hc S.jc S.nCW (nm gR R.q4) (pure wa) (pure we) (nm gR R.anS) (nm gR R.anG)
    (wordR S.u S.β S.t (nm gR R.wmu) (nm gR R.wsd) (nm gR R.dat) (nm gR R.wsc) (pure we) 0
      (Ext.extReadR S.Lr S.Lc Lch S.rS (T.sd 0) (nm gR R.g) (nm gR R.iC) (nm gR R.swd) sx
        (nm gR R.wsd)))
    (coreR nS (slotG S O nS o₁ wa we R D chG gR))
    (wordR S.u S.β S.t (nm gR R.wmu) (nm gR R.wsd) (nm gR R.dat) (nm gR R.wsc) (pure we) 1
      (Ext.extReadR S.Lr S.Lc Lch S.rS (T.sd 1) (nm gR R.g) (nm gR R.iC) (nm gR R.swd) sx
        (nm gR R.wsd)))
  modeR (nm gR R.md) (pure we) (pure (.seq (.gates prep) (.seq sup (.seq node (.gates prepRev)))))

/-! ### The hypotheses on the families -/

section OK

variable {l : ℕ} (P : Plan l) (hl : 4095 ≤ l) (h : ℕ) (hh : h ≤ kk l) (hT : h ≤ P.top)
  (Lr Lc Li : ℕ) (Scc : Type) [Fintype Scc] [DecidableEq Scc] [Rk Scc]

/-- **The rank functions compute the ranks of the wires of the invocation.** -/
structure IRk.OK (R : IRk) : Prop where
  md : ∀ i : Fin 2, (R.md i).val = (Rk.rk (CallW.md i : IW P h Lr Lc Li Scc) : ℕ)
  en : R.en.val = (Rk.rk (Level.enW P h Lr Lc Li Scc) : ℕ)
  yi : ∀ i : Fin (Lch P h Li), (R.yi i).val = (Rk.rk (Level.yiCh P h Lr Lc Li Scc i) : ℕ)
  iR : ∀ a, (R.iR (Rk.rk a)).val = (Rk.rk (Level.iRI P h Lr Lc Li Scc a) : ℕ)
  e : ∀ b, (R.e (Rk.rk b)).val = (Rk.rk (Level.eW' P h Lr Lc Li Scc b) : ℕ)
  g : ∀ p, (R.g (Rk.rk p)).val = (Rk.rk (Level.gW' P h Lr Lc Li Scc p) : ℕ)
  reg : ∀ v, (R.reg (Rk.rk v)).val = (Rk.rk ((Level.ulay P h Lr Lc Li Scc).W.e v) : ℕ)
  pks : ∀ v, (R.pks (Rk.rk v)).val = (Rk.rk ((Level.ulay P h Lr Lc Li Scc).f v) : ℕ)
  r : ∀ i : Fin ((P.sp h).Rb * P.wid h + (P.sp h).Rb * P.wid h),
    (R.r i).val = (Rk.rk ((Level.ulay P h Lr Lc Li Scc).r i) : ℕ)
  gB : ∀ i : Fin (P.gI h), (R.gB i).val = (Rk.rk ((Level.ulay P h Lr Lc Li Scc).gB i) : ℕ)
  eB : ∀ i : Fin (P.kI h), (R.eB i).val = (Rk.rk ((Level.ulay P h Lr Lc Li Scc).eB i) : ℕ)
  iG : ∀ p, (R.iG (Rk.rk p)).val = (Rk.rk (CallW.ro (RoC.iG p) : IW P h Lr Lc Li Scc) : ℕ)
  iC : ∀ c, (R.iC (Rk.rk c)).val = (Rk.rk (CallW.ro (RoC.iC c) : IW P h Lr Lc Li Scc) : ℕ)
  wd : ∀ ck, (R.wd (Rk.rk ck)).val = (Rk.rk (Level.wdI P h Lr Lc Li Scc ck) : ℕ)
  ax : R.ax.val = (Rk.rk (CallW.ro RoC.ax : IW P h Lr Lc Li Scc) : ℕ)
  tg : ∀ k : Fin ((P.sp h).Rb * P.wid h + (P.sp h).Rb * P.wid h),
    (R.tg k).val = (Rk.rk (Level.tgC P h Lr Lc Li Scc k) : ℕ)
  tg0 : R.tg0.val = (Rk.rk (Level.tgC₀ P h Lr Lc Li Scc) : ℕ)
  q4 : ∀ v, (R.q4 (Rk.rk v)).val = (Rk.rk (Level.q4W P h Lr Lc Li Scc v) : ℕ)
  anS : ∀ i : Fin 5, (R.anS i).val = (Rk.rk (Level.anSW P h Lr Lc Li Scc i) : ℕ)
  anG : ∀ i : Fin 2, (R.anG i).val = (Rk.rk (Level.anGW P h Lr Lc Li Scc i) : ℕ)
  wmu : ∀ i : Fin 2, (R.wmu i).val = (Rk.rk (Level.wμ P h Lr Lc Li Scc i) : ℕ)
  wsd : ∀ k : Fin (Level.rS l h), (R.wsd k).val = (Rk.rk (Level.wsd P h Lr Lc Li Scc k) : ℕ)
  wsc : ∀ x, (R.wsc (Rk.rk x)).val = (Rk.rk (Level.wsc P h Lr Lc Li Scc x) : ℕ)
  dat : ∀ v, (R.dat (Rk.rk v)).val = (Rk.rk ((Level.wLay P hl h hh Lr Lc Li Scc).dat v) : ℕ)
  swd : ∀ ck, (R.swd (Rk.rk ck)).val = (Rk.rk (Level.swd P h Lr Lc Li Scc ck) : ℕ)
  sax : R.sax.val = (Rk.rk (Level.sax P h Lr Lc Li Scc) : ℕ)
  ts : ∀ k : TsA l h, (R.ts k).val = (Rk.rk (Level.tsW P h Lr Lc Li Scc k) : ℕ)
  chPl : ∀ (i : Fin (2 ^ hcL l h)) v,
    (R.chPl i (Rk.rk v)).val = (Rk.rk (Level.chPl P h Lr Lc Li Scc i v) : ℕ)
  roV : ∀ x, (R.roV (Rk.rk x)).val = (Rk.rk (Level.roV Lr Lc (Li + P.Lin (h + 1)) (P.kr h) x) : ℕ)

/-- **The plan data families compute the plan data.** -/
structure IPl.OK (D : IPl) : Prop where
  encG : ∀ a : Bits (Fin (P.gI h)), (D.encG (Rk.rk a)).val = (P.sp h).encG a
  enc : ∀ a : Bits (Fin (P.kI h)), (D.enc (Rk.rk a)).val = Rk.rk ((P.sp h).enc a)
  m' : ∀ (a : Fin (P.sp h).M) (t : Fin (nEv (P.sp h).q (Hn l h))),
    (D.m' a t).val = ((((P.sp h).m' a t).1 : ℕ), (((P.sp h).m' a t).2 : ℕ))
  nbr : ∀ (r : Fin (P.sp h).Rb) (k : Fin 3), (D.nbr r k).val = Rk.rk ((P.sp h).rt.nbr r k)
  eIn : ∀ i : Fin (P.Lin h), (D.eIn i).val = (Rk.rk ((P.eIn h hT) i) : ℕ)

/-- **The description data families compute the seed tables and the correction table.** -/
structure IDs.OK (desc : P.DescF (F := walshFam l) (h + 1) Lr Lc Li) (T : IDs) : Prop where
  sd : ∀ (i : Fin 2) (r : Bits (Fin Lr)) (c : Bits (Fin Lc)) (y : Bits (Fin (Lch P h Li)))
    (k : Fin (Level.rS l h)),
    (T.sd i (Rk.rk r) (Rk.rk c) (Rk.rk y) k).val = sdT P hl h Lr Lc Li desc i r c y k
  Qt : T.Qt.val = qTab (QI P hl h Lr Lc Li desc)

end OK

/-! ### The supply stage of the invocation -/

section Val

variable {l : ℕ} (P : Plan l) (hl : 4095 ≤ l) (h : ℕ) (hh : h ≤ kk l) (hT : h ≤ P.top)
  (Lr Lc Li : ℕ) (Scc : Type) [Fintype Scc] [DecidableEq Scc] [Rk Scc]
  (desc : P.DescF (F := walshFam l) (h + 1) Lr Lc Li)
  {R : IRk} (hR : R.OK P hl h hh Lr Lc Li Scc) {D : IPl} (hD : D.OK P h hT) {T : IDs}
  (hT' : T.OK P hl h Lr Lc Li desc)
  (f : IW P h Lr Lc Li Scc → ℕ) (gR : ℕ → Cnt ℕ) (hg : ∀ w, (gR (Rk.rk w)).val = f w)

/-- The numbers of the supply stage of the invocation. -/
abbrev supN : SupN :=
  ⟨Lr, Lc, Li, (P.sp h).M, (P.sp h).q, nbOf h, 2 ^ hcL l h, P.wid h, (P.sp h).Rb, (P.sp h).rt.k,
    P.gI h, P.kI h⟩

include hR hD hT' hg in
lemma supOK_I :
    SupOK f (supN P h Lr Lc Li) (supFam R D T gR) (P.sp h).rt (ulay P h Lr Lc Li Scc)
      (P.sp h).encG (P.sp h).enc (P.sp h).m' (QI P hl h Lr Lc Li desc)
      (fun p => CallW.ro (RoC.iG p)) (fun c => CallW.ro (RoC.iC c)) (wdI P h Lr Lc Li Scc)
      (CallW.ro RoC.ax) (tgC P h Lr Lc Li Scc) (tgC₀ P h Lr Lc Li Scc) (waW P h Lr Lc Li Scc) where
  rk := rfl
  e v := numC_val hg (hR.reg v)
  s v := numC_val hg (hR.pks v)
  r i := numC_val hg (hR.r i)
  gB i := numC_val hg (hR.gB i)
  eB i := numC_val hg (hR.eB i)
  encG := hD.encG
  enc := hD.enc
  m' := hD.m'
  nbr := hD.nbr
  Qt := hT'.Qt
  iG p := numC_val hg (hR.iG p)
  iC c := numC_val hg (hR.iC c)
  wd ck := numC_val hg (hR.wd ck)
  ax := numC_val hg hR.ax
  tg k := numC_val hg (hR.tg k)
  tg0 := numC_val hg hR.tg0
  cw := numC_val hg (hR.md 1)

include hR hD hT' hg in
/-- **The counted supply stage of the invocation expands to `supI` relabelled.** -/
theorem supR_val_I :
    Prg.circ CRule.sem (supR (supN P h Lr Lc Li) (supFam R D T gR)).val =
      (supI P hl h Lr Lc Li Scc desc).map f :=
  supR_val (P.wid_pos h) (supOK_I P hl h hh hT Lr Lc Li Scc desc hR hD hT' f gR hg) (hHn h)

/-! ### The time slots of the invocation -/

include hR hg in
lemma tsN_val (j : Fin (hcL l h + 1)) :
    ((do let x ← addN 5 j; numC gR (R.q4 x)) : Cnt ℕ).val =
      f (qI P h Lr Lc Li Scc (Sum.inl j)) := by
  have e : 5 + (j : ℕ) = ((Rk.rk (Sum.inr (Sum.inr (Sum.inl j)) :
      NW4 (hcL l h) (jcL l h) (CWt l h) (CDt l h)) : Fin _) : ℕ) := by
    simp only [Rk.rk_inr, Rk.rk_inl, Rk.card_fin, Rk.card_unit, Rk.rk_fin]
    omega
  simp only [val_bind, addN_val]
  rw [e]
  exact numC_val hg (hR.q4 _)

include hR hg in
lemma wkN_val (w : WN (hcL l h) (jcL l h) (CWt l h)) :
    ((do let x ← addN (hcL l h + 6) (Rk.rk w); numC gR (R.q4 x)) : Cnt ℕ).val =
      f (qI P h Lr Lc Li Scc (Sum.inr (Sum.inl w))) := by
  have e : hcL l h + 6 + (Rk.rk w : ℕ) = ((Rk.rk (Sum.inr (Sum.inr (Sum.inr (Sum.inl w))) :
      NW4 (hcL l h) (jcL l h) (CWt l h) (CDt l h)) : Fin _) : ℕ) := by
    simp only [Rk.rk_inr, Rk.rk_inl, Rk.card_fin, Rk.card_unit, Rk.card_sum]
    omega
  simp only [val_bind, addN_val]
  rw [e]
  exact numC_val hg (hR.q4 _)

/-- The rank of the selecting wire of the colour circuits (the direction of the child label). -/
lemma nRo_eq_rk :
    (CWgO.ofN (ISz.of P h Lr Lc Li Scc).cw).nRo =
      ((Rk.rk (roV Lr Lc (Li + P.Lin (h + 1)) (P.kr h) (kcI P h Lr Lc Li)) : Fin _) : ℕ) := by
  rw [kcI, roV_kcD]
  simp only [Rk.rk_inr, Rk.rk_fin, Fin.val_zero, Nat.add_zero]
  rfl

/-- The counted numbering of the wires of the child call `d` of time slot `i`: the placement of
the call (`callGR`), the placement of the slot (`chPl i`) and the numbering `gR`. -/
abbrev chNum (S : ISz) (R : IRk) (D : IPl) (gR : ℕ → Cnt ℕ) (r d : ℕ) (x : ℕ) : Cnt ℕ := do
  let y ← Gen.Level.CWg.callGR (CWgO.ofN S.cw) S.nRc S.Lin0 R.roV D.eIn d x
  numC gR (R.chPl r y)

include hR hD hg in
/-- **The child generators describe the placed child calls**: the child call `d` of slot `i`,
numbered through the placement of the call and of the slot. -/
lemma child_ok (cs : Fin (2 ^ hcL l h) → Circ (P.CW h Lr Lc (Lch P h Li) Scc))
    (chG : Fin (2 ^ hcL l h) → CallRec.NGen) (hch : ∀ i, CallRec.Describes (chG i) (cs i))
    (hf : Function.Injective f) (i : Fin (2 ^ hcL l h)) (d : Fin 3) :
    Prg.circ CRule.sem (chG i (chNum (ISz.of P h Lr Lc Li Scc) R D gR i d)).val =
        (cs i).map ((f ∘ chPl P h Lr Lc Li Scc i) ∘
          CWg.callG (roV Lr Lc (Li + P.Lin (h + 1)) (P.kr h)) (P.eIn h hT).toEmbedding d) ∧
      Prg.FeedOK (chG i (chNum (ISz.of P h Lr Lc Li Scc) R D gR i d)).val := by
  refine (hch i) _ ((hf.comp (chPl_injective P h Lr Lc Li Scc i)).comp
    (CWg.callG_injective _ _ d)) _ fun w => ?_
  have e := Gen.Level.CWg.callGR_val (RoV Lr Lc (Li + P.Lin (h + 1)) (Lch P h Li) (P.kr h))
    (hcL l h) (jcL l h) (CWt l h) (CDt l h) Scc (nbOf h) (P.wid h) 23 (2 * hcL l h)
    (nWg (hcL l h) (jcL l h) (CWt l h)) (roV Lr Lc (Li + P.Lin (h + 1)) (P.kr h))
    (P.eIn h hT).toEmbedding R.roV D.eIn hR.roV hD.eIn d w
  simp only [chNum, val_bind, ISz.of]
  erw [e]
  exact numC_val hg (hR.chPl i _)

lemma chSel_fin {n : ℕ} (chG : Fin n → CallRec.NGen) (i : Fin n) : chSel chG (i : ℕ) = chG i := by
  funext gR'
  simp only [chSel, dif_pos i.isLt]

include hR hD hg in
/-- **The counted time slot `i` expands to the time slot relabelled** (`tsMember` around
`slotC i`), when the child generators describe the child call circuits. -/
theorem slotG_val (cs : Fin (2 ^ hcL l h) → Circ (P.CW h Lr Lc (Lch P h Li) Scc))
    (hcs : ∀ i, P.CallRec hl (childDesc P hl h Lr Lc Li desc i) (cs i) (teleWeights (P.A h)))
    (chG : Fin (2 ^ hcL l h) → CallRec.NGen) (hch : ∀ i, CallRec.Describes (chG i) (cs i))
    (hf : Function.Injective f) (i : Fin (2 ^ hcL l h)) :
    Prg.circ CRule.sem (slotG (ISz.of P h Lr Lc Li Scc) (CWgO.ofN (ISz.of P h Lr Lc Li Scc).cw)
      (2 ^ hcL l h) (hcL l h + 6) (f (waW P h Lr Lc Li Scc)) (f (enW P h Lr Lc Li Scc)) R D chG gR
      i).val =
    (tsMember (qI P h Lr Lc Li Scc) (waW P h Lr Lc Li Scc) (enW P h Lr Lc Li Scc)
      (tsW P h Lr Lc Li Scc) (colF l h i) (colF l h i.rev)
      (slotC P hl h Lr Lc Li Scc hT desc i (cs i) (hcs i))).map f := by
  have hc : decide ((i : ℕ) < 2 ^ hcL l h) = true := decide_eq_true i.isLt
  simp only [slotG, val_bind, addN_val, subC_val, ltC_val, hc, ↓reduceIte]
  -- the colour circuit of the slot
  set c := mkCallT P hl h Lr Lc Li Scc hT desc i (cs i) (hcs i) with hcdef
  have hbody : Prg.circ CRule.sem (slotR (CWgO.ofN (ISz.of P h Lr Lc Li Scc).cw)
      (fun x => numC gR (R.chPl i x)) (CWgO.ofN (ISz.of P h Lr Lc Li Scc).cw).nRo
      (gxR (Gen.Level.colFBitR i) (Gen.Level.colFBitR (2 ^ hcL l h - (i + 1))))
      (Gen.Level.colFBitR i) (fun d => chSel chG i fun x => do
        let y ← Gen.Level.CWg.callGR (CWgO.ofN (ISz.of P h Lr Lc Li Scc).cw)
          (ISz.of P h Lr Lc Li Scc).nRc (ISz.of P h Lr Lc Li Scc).Lin0 R.roV D.eIn d x
        numC gR (R.chPl i y))).val =
      (slotC P hl h Lr Lc Li Scc hT desc i (cs i) (hcs i)).map f := by
    rw [nRo_eq_rk P h Lr Lc Li Scc, slotC, Circ.map_map]
    refine slotR_val (roV Lr Lc (Li + P.Lin (h + 1)) (P.kr h)) (P.eIn h hT).toEmbedding c
      (iSc := (inferInstance : Rk Scc)) (f ∘ chPl P h Lr Lc Li Scc i)
      (hf.comp (chPl_injective P h Lr Lc Li Scc i)) (fun x => numC gR (R.chPl i x))
      (fun v => numC_val hg (hR.chPl i v)) (colF l h i) (Gen.Level.colFBitR i)
      (fun k => Gen.Level.colFBitR_val l h i k) _ (colF l h i.rev)
      (roV Lr Lc (Li + P.Lin (h + 1)) (P.kr h) (kcI P h Lr Lc Li)) _
      (gxR_val _ _ _ _ (fun k => Gen.Level.colFBitR_val l h i k)
        (fun k => Gen.Level.colFBitR_val l h i.rev k)) fun d => ?_
    rw [chSel_fin]
    exact (child_ok P hl h hh hT Lr Lc Li Scc hR hD f gR hg cs chG hch hf i d).1
  exact tsR_val f (qI P h Lr Lc Li Scc) (waW P h Lr Lc Li Scc) (enW P h Lr Lc Li Scc)
    (tsW P h Lr Lc Li Scc) (colF l h i) (colF l h i.rev) _ _ (nm gR R.ts)
    (Gen.Level.colFBitR i) (Gen.Level.colFBitR (2 ^ hcL l h - (i + 1)))
    (tsN_val P hl h hh Lr Lc Li Scc hR f gR hg) (wkN_val P hl h hh Lr Lc Li Scc hR f gR hg)
    (fun k => numC_val hg (hR.ts k)) (fun k => Gen.Level.colFBitR_val l h i k)
    (fun k => Gen.Level.colFBitR_val l h i.rev k) _ _ hbody

include hR hD hg in
/-- **The counted core expands to the core of the invocation relabelled** (`coreI`). -/
theorem coreR_val_I (cs : Fin (2 ^ hcL l h) → Circ (P.CW h Lr Lc (Lch P h Li) Scc))
    (hcs : ∀ i, P.CallRec hl (childDesc P hl h Lr Lc Li desc i) (cs i) (teleWeights (P.A h)))
    (chG : Fin (2 ^ hcL l h) → CallRec.NGen) (hch : ∀ i, CallRec.Describes (chG i) (cs i))
    (hf : Function.Injective f) :
    Prg.circ CRule.sem (coreR (2 ^ hcL l h) (slotG (ISz.of P h Lr Lc Li Scc)
      (CWgO.ofN (ISz.of P h Lr Lc Li Scc).cw) (2 ^ hcL l h) (hcL l h + 6)
      (f (waW P h Lr Lc Li Scc)) (f (enW P h Lr Lc Li Scc)) R D chG gR)).val =
      (coreI P hl h Lr Lc Li Scc hT desc cs hcs).map f :=
  coreR_val f (2 ^ hcL l h) _ _ fun i =>
    slotG_val P hl h hh hT Lr Lc Li Scc desc hR hD f gR hg cs hcs chG hch hf i

include hR hT' hg in
/-- **The counted basis word `i` expands to the word circuit relabelled** (`wordI`). -/
theorem wordR_val_I (i : Fin 2) :
    Prg.circ CRule.sem (wordR (uB l h) (bB l h) (tW l) (nm gR R.wmu) (nm gR R.wsd) (nm gR R.dat)
      (nm gR R.wsc) (pure (f (enW P h Lr Lc Li Scc))) i
      (Ext.extReadR Lr Lc (Lch P h Li) (Level.rS l h) (T.sd i) (nm gR R.g) (nm gR R.iC)
        (nm gR R.swd) (f (sax P h Lr Lc Li Scc)) (nm gR R.wsd))).val =
      (wordI P hl h hh Lr Lc Li Scc desc i).map f := by
  rw [wordI_eq]
  exact wordR_val f (wLay P hl h hh Lr Lc Li Scc) (qW_ne_zero hl (Nat.lt_succ_of_le hh)) i
    (ldI P hl h Lr Lc Li Scc desc i) _ _ _ _ _ _ (fun k => numC_val hg (hR.wmu k))
    (fun k => numC_val hg (hR.wsd k)) (fun v => numC_val hg (hR.dat v))
    (fun v => numC_val hg (hR.wsc v)) rfl
    (Ext.extReadR_val f (sdT P hl h Lr Lc Li desc i) (gW' P h Lr Lc Li Scc)
      (fun c => CallW.ro (RoC.iC c)) (swd P h Lr Lc Li Scc) (sax P h Lr Lc Li Scc)
      (wsd P h Lr Lc Li Scc) (T.sd i) _ _ _ _ (fun a l b k => hT'.sd i a l b k)
      (fun p => numC_val hg (hR.g p)) (fun c => numC_val hg (hR.iC c))
      (fun q => numC_val hg (hR.swd q)) (fun k => numC_val hg (hR.wsd k)))

include hR hD hT' hg in
/-- **The counted description of an invocation expands to the invocation relabelled**, when the
generators of the child calls describe the child call circuits. -/
theorem invR_val (cs : Fin (2 ^ hcL l h) → Circ (P.CW h Lr Lc (Lch P h Li) Scc))
    (hcs : ∀ i, P.CallRec hl (childDesc P hl h Lr Lc Li desc i) (cs i) (teleWeights (P.A h)))
    (chG : Fin (2 ^ hcL l h) → CallRec.NGen) (hch : ∀ i, CallRec.Describes (chG i) (cs i))
    (hf : Function.Injective f) :
    Prg.circ CRule.sem (invR (ISz.of P h Lr Lc Li Scc) R D T chG gR).val =
      (invC P hl h Lr Lc Li Scc hT desc cs hcs (wordI P hl h hh Lr Lc Li Scc desc 0)
        (wordI P hl h hh Lr Lc Li Scc desc 1)).map f := by
  have hwa : (numC gR (R.md 1)).val = f (waW P h Lr Lc Li Scc) := numC_val hg (hR.md 1)
  have hwe : (numC gR R.en).val = f (enW P h Lr Lc Li Scc) := numC_val hg hR.en
  have hsx : (numC gR R.sax).val = f (sax P h Lr Lc Li Scc) := numC_val hg hR.sax
  have hprep := Ext.gPrepR_val f (yiCh P h Lr Lc Li Scc) (iRI P h Lr Lc Li Scc)
    (eW' P h Lr Lc Li Scc) (gW' P h Lr Lc Li Scc) (nm gR R.yi) (nm gR R.iR) (nm gR R.e)
    (nm gR R.g) (fun i => numC_val hg (hR.yi i)) (fun a => numC_val hg (hR.iR a))
    (fun b => numC_val hg (hR.e b)) (fun p => numC_val hg (hR.g p))
  have hsup := supR_val_I P hl h hh hT Lr Lc Li Scc desc hR hD hT' f gR hg
  have hcore := coreR_val_I P hl h hh hT Lr Lc Li Scc desc hR hD f gR hg cs hcs chG hch hf
  have hw0 := wordR_val_I P hl h hh Lr Lc Li Scc desc hR hT' f gR hg 0
  have hw1 := wordR_val_I P hl h hh Lr Lc Li Scc desc hR hT' f gR hg 1
  have hnode := nodeR_val f (nlI P h Lr Lc Li Scc) (nm gR R.q4) (pure (f (waW P h Lr Lc Li Scc)))
    (pure (f (enW P h Lr Lc Li Scc))) (nm gR R.anS) (nm gR R.anG) _ _ _
    (fun v => numC_val hg (hR.q4 v)) rfl rfl (fun i => numC_val hg (hR.anS i))
    (fun i => numC_val hg (hR.anG i)) _ _ _ hw0 hcore hw1
  simp only [invR, val_bind, addN_val, pow2C_val, Level.CWg.offC_val, hwa, hwe, hsx,
    reverseC_val, ISz.of]
  rw [invC]
  refine modeR_val f CallW.md (enW P h Lr Lc Li Scc) (nm gR R.md) _ _
    (fun i => numC_val hg (hR.md i)) rfl _ ?_
  simp only [val_pure, circ_seq, circ_gates]
  simp only [Fin.val_zero, Fin.val_one, ISz.of] at hnode
  rw [hprep, hsup, hnode, bodyI, Circ.map_seq, Circ.map_seq, Circ.map_seq, Circ.map_ofList,
    Circ.map_ofList, List.map_reverse]
  rfl

/-! ### The consumptions of the description are legalisable -/

omit [Fintype Scc] [DecidableEq Scc] [Rk Scc] in
lemma feedOK_modeR' (mdN : ℕ → Cnt ℕ) (enN : Cnt ℕ) (body : Cnt (Prg CRule ℕ))
    (hb : Prg.FeedOK body.val) : Prg.FeedOK (modeR mdN enN body).val := by
  simp only [modeR, val_bind, val_pure]
  exact ⟨trivial, hb, trivial⟩

omit [Fintype Scc] [DecidableEq Scc] [Rk Scc] in
lemma feedOK_nodeR' (h j nCW : ℕ) (q4N : ℕ → Cnt ℕ) (waN weN : Cnt ℕ) (anSN anGN : ℕ → Cnt ℕ)
    (w1 core w2 : Cnt (Prg CRule ℕ)) (h1 : Prg.FeedOK w1.val) (hc : Prg.FeedOK core.val)
    (h2 : Prg.FeedOK w2.val) :
    Prg.FeedOK (nodeR h j nCW q4N waN weN anSN anGN w1 core w2).val := by
  simp only [nodeR, val_bind, val_pure]
  exact ⟨trivial, h1, trivial, hc, trivial, h2, trivial⟩

omit [Fintype Scc] [DecidableEq Scc] [Rk Scc] in
lemma feedOK_tsR' (n nw : ℕ) (tsN wkN : ℕ → Cnt ℕ) (wa we : ℕ) (ancN : ℕ → Cnt ℕ)
    (t0R t1R : ℕ → Cnt Bool) (body : Cnt (Prg CRule ℕ)) (hb : Prg.FeedOK body.val) :
    Prg.FeedOK (tsR n nw tsN wkN wa we ancN t0R t1R body).val := by
  simp only [tsR, val_bind, val_pure]
  exact ⟨trivial, hb, trivial⟩

include hR hD hg in
lemma feedOK_slotG (cs : Fin (2 ^ hcL l h) → Circ (P.CW h Lr Lc (Lch P h Li) Scc))
    (chG : Fin (2 ^ hcL l h) → CallRec.NGen) (hch : ∀ i, CallRec.Describes (chG i) (cs i))
    (hf : Function.Injective f) (wa we : ℕ) (i : Fin (2 ^ hcL l h)) :
    Prg.FeedOK (slotG (ISz.of P h Lr Lc Li Scc) (CWgO.ofN (ISz.of P h Lr Lc Li Scc).cw)
      (2 ^ hcL l h) (hcL l h + 6) wa we R D chG gR i).val := by
  have hc : decide ((i : ℕ) < 2 ^ hcL l h) = true := decide_eq_true i.isLt
  simp only [slotG, val_bind, addN_val, subC_val, ltC_val, hc, ↓reduceIte]
  refine feedOK_tsR' _ _ _ _ _ _ _ _ _ _ (feedOK_slotR _ _ _ _ _ _ fun d => ?_)
  rw [chSel_fin]
  exact (child_ok P hl h hh hT Lr Lc Li Scc hR hD f gR hg cs chG hch hf i d).2

include hR hD hT' hg in
/-- **The consumptions of the description of an invocation are legalisable** (`Prg.FeedOK`). -/
theorem invR_feedOK (cs : Fin (2 ^ hcL l h) → Circ (P.CW h Lr Lc (Lch P h Li) Scc))
    (chG : Fin (2 ^ hcL l h) → CallRec.NGen) (hch : ∀ i, CallRec.Describes (chG i) (cs i))
    (hf : Function.Injective f) :
    Prg.FeedOK (invR (ISz.of P h Lr Lc Li Scc) R D T chG gR).val := by
  have hsup := feedOK_supR (P.wid_pos h) (supOK_I P hl h hh hT Lr Lc Li Scc desc hR hD hT' f gR hg)
    (hHn h) hf
  simp only [invR, val_bind, addN_val, pow2C_val, Level.CWg.offC_val, reverseC_val]
  refine feedOK_modeR' _ _ _ ?_
  simp only [val_pure, feedOK_seq, feedOK_gates, true_and, and_true]
  refine ⟨hsup, feedOK_nodeR' _ _ _ _ _ _ _ _ _ _ _ (feedOK_wordR _ _ _ _ _ _ _ _ _ _)
    (feedOK_coreR _ _ fun i => ?_) (feedOK_wordR _ _ _ _ _ _ _ _ _ _)⟩
  exact feedOK_slotG P hl h hh hT Lr Lc Li Scc hR hD f gR hg cs chG hch hf _ _ i

end Val

/-! ### The description of an invocation -/

section Main

variable {l : ℕ} (P : Plan l) (hl : 4095 ≤ l) (h : ℕ) (hh : h ≤ kk l) (hT : h ≤ P.top)
  (Lr Lc Li : ℕ) (Scc : Type) [Fintype Scc] [DecidableEq Scc] [Rk Scc]
  (desc : P.DescF (F := walshFam l) (h + 1) Lr Lc Li)
  {R : IRk} (hR : R.OK P hl h hh Lr Lc Li Scc) {D : IPl} (hD : D.OK P h hT) {T : IDs}
  (hT' : T.OK P hl h Lr Lc Li desc)

include hR hD hT' in
/-- **The generator of an invocation describes the invocation** (Section 7, Theorem 2.2): if the
generators `chG i` of the child calls describe the child call circuits `cs i`, then for every
injective numbering `f` of the invocation's wires computed on their ranks by `gR`, the counted
description `invR (ISz.of …) R D T chG gR` expands to the invocation circuit
`invC … (wordI … 0) (wordI … 1)` relabelled by `f`, and its consumptions are legalisable. -/
theorem invR_describes (cs : Fin (2 ^ hcL l h) → Circ (P.CW h Lr Lc (Lch P h Li) Scc))
    (hcs : ∀ i, P.CallRec hl (childDesc P hl h Lr Lc Li desc i) (cs i) (teleWeights (P.A h)))
    (chG : Fin (2 ^ hcL l h) → CallRec.NGen) (hch : ∀ i, CallRec.Describes (chG i) (cs i)) :
    CallRec.Describes (invR (ISz.of P h Lr Lc Li Scc) R D T chG)
      (invC P hl h Lr Lc Li Scc hT desc cs hcs (wordI P hl h hh Lr Lc Li Scc desc 0)
        (wordI P hl h hh Lr Lc Li Scc desc 1)) :=
  fun f hf gR hg => ⟨invR_val P hl h hh hT Lr Lc Li Scc desc hR hD hT' f gR hg cs hcs chG hch hf,
    invR_feedOK P hl h hh hT Lr Lc Li Scc desc hR hD hT' f gR hg cs chG hch hf⟩

end Main

end InvG

end Gen

end Graded
