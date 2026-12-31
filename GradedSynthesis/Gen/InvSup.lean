import GradedSynthesis.Gen.InvBase
import GradedSynthesis.Gen.LvlSup
import GradedSynthesis.Gen.SupPacked

/-!
# The description of the supply stage of an invocation (Sections 6.3, 6.4, 7.1–7.3)

The supply stage of an invocation (`Level.supI`) is the compact packed supply `USup.pSupG` of its
packed phase state, followed by the conditional reversal of the bundles (`RRev.revG`):

`pSupG = dec ; (H_Y ; (fwd ; ((pre ; (feed ; pre⁻¹)) ; fwd⁻¹))) ; dec⁻¹`,

with the decoders `dec` of the group and entry registers, the Hadamards `H_Y` on the destination
pairs, the copies `fwd` of the supply (`Supply.Wires.circ`), the bank preparation `pre` placed by
`ULay.bk` and the consumption `feed` of the packed phase state on the parent register for the
bank register (`Supply.packedFeed`), whose correction is the word-register correction of
Eq. (161) with the reads of Eq. (222).

This file gives the description of the stage on an arbitrary layout `L : USup.ULay ι …` with an
arbitrary correction table `Q`, for a numbering `f` of the wires computed on the ranks of the
supply's registers (`eN`), of the bank's scratch (`sN`), and by families of the other wires:

* `pkOffR`, `bankPlR`: the counted placement of the wires of the packed bank (`ULay.bk`, through
  the counted numbering `pkbNum` and `USup.bkR`), and `bankRegR`, the counted bank register
  `BatchW.bankReg L.bk` (the data register of the consumption);
* `supR`, **`supR_val`**: the counted description of the stage, which expands to the stage
  relabelled by `f`; **`feedOK_supR`**: its consumption is legalisable when `f` is injective;
  `wireBound_supR`: its wires are below `B` when the numbering is.
-/

namespace Graded

namespace Gen

namespace InvG

open Exec Graded.Bank Graded.Bank.BatchW

/-! ### The placement of the packed bank -/

/-- The counted number `o + (i + w j)`. -/
def pkOffR (o w j i : ℕ) : Cnt ℕ := do
  let t ← mulC w j
  let x ← addN i t
  addN o x

@[simp] lemma pkOffR_val (o w j i : ℕ) : (pkOffR o w j i).val = o + (i + w * j) := rfl

/-- **The counted placement of the wires of the packed bank** by constructor (event ports `A`,
`B`, group indicators, tile ports `A`, `B`, banks `L`, `R`, ancillas), through the numbers
`pkbNum` and the counted placement `USup.bkR`: `E = nEv q H · w` ports of each event kind. -/
structure BankPl where
  /-- Event port `A`. -/
  pA : ℕ → ℕ → Cnt ℕ
  /-- Event port `B`. -/
  pB : ℕ → ℕ → Cnt ℕ
  /-- Group indicator. -/
  ind : ℕ → Cnt ℕ
  /-- Tile port `A`. -/
  tA : ℕ → ℕ → Cnt ℕ
  /-- Tile port `B`. -/
  tB : ℕ → ℕ → Cnt ℕ
  /-- Left bank. -/
  bL : ℕ → ℕ → Cnt ℕ
  /-- Right bank. -/
  bR : ℕ → ℕ → Cnt ℕ
  /-- Ancillas. -/
  anc : ℕ → Cnt ℕ

/-- The counted placement of the packed bank from the counted numbering `bk` of its wires at the
numbers `pkbNum`, with the offsets of the constructors: `oB = E` (ports `B`), `oI = 2E`
(indicators), `oA = 2E + M` (tile ports `A`), `oT = 3E + M` (tile ports `B`), `oL = 4E + M`
(left bank), `oR = oL + Rb w` (right bank), `oN = oR + Rb w` (ancillas). -/
def bankPl (oB oI oA oT oL oR oN w : ℕ) (bk : ℕ → Cnt ℕ) : BankPl where
  pA e i := pkOffR 0 w e i >>= bk
  pB e i := pkOffR oB w e i >>= bk
  ind a := addN oI a >>= bk
  tA t i := pkOffR oA w t i >>= bk
  tB t i := pkOffR oT w t i >>= bk
  bL j i := pkOffR oL w j i >>= bk
  bR j i := pkOffR oR w j i >>= bk
  anc n := addN oN n >>= bk

/-- **The counted bank register** `BatchW.bankReg` (the left bank, then the right bank, each
word-major). -/
def bankRegR (Rb w : ℕ) (B : BankPl) (i : ℕ) : Cnt ℕ := do
  let n ← mulC Rb w
  let c ← ltC i n
  if c then Gen.Bank.bankLR w B.bL i else do
    let j ← subC i n
    Gen.Bank.bankRR w B.bR j

section Bank

open Graded.Supply (nEv PkB PkS Reg)

variable {ι : Type} {Lx M q H w Rb nA g k : ℕ} (f : ι → ℕ)
  (L : Level.USup.ULay ι Lx M q H w Rb nA g k) (eN sN : ℕ → Cnt ℕ)
  (he : ∀ v : Reg (Lx + M) q H w, (eN (Rk.rk v)).val = f (L.W.e v))
  (hs : ∀ s : PkS q H w Rb nA, (sN (Rk.rk s)).val = f (L.f s))
include he hs

/-- The counted placement of the packed bank of a layout. -/
abbrev bankPlL (Lx M q H w Rb : ℕ) (eN sN : ℕ → Cnt ℕ) : BankPl :=
  bankPl (nEv q H * w) (nEv q H * w + nEv q H * w) (nEv q H * w + nEv q H * w + M)
    (nEv q H * w + nEv q H * w + M + nEv q H * w)
    (nEv q H * w + nEv q H * w + M + nEv q H * w + nEv q H * w)
    (nEv q H * w + nEv q H * w + M + nEv q H * w + nEv q H * w + Rb * w)
    (nEv q H * w + nEv q H * w + M + nEv q H * w + nEv q H * w + Rb * w + Rb * w) w
    (Level.USup.bkR Lx M q H w eN sN)

lemma bk_num (x : PkB M q H w Rb nA) (r : Cnt ℕ) (hr : r.val = Level.USup.pkbNum x) :
    (r >>= Level.USup.bkR Lx M q H w eN sN).val = f (L.bk x) := by
  rw [val_bind, hr]
  exact Level.USup.bkR_val f L eN sN he hs x

lemma bankPlL_pA (e : Fin (nEv q H)) (i : Fin w) :
    ((bankPlL Lx M q H w Rb eN sN).pA e i).val = f (L.bk (portA e i)) :=
  bk_num f L eN sN he hs _ _ (by simp [Level.USup.pkbNum])

lemma bankPlL_pB (e : Fin (nEv q H)) (i : Fin w) :
    ((bankPlL Lx M q H w Rb eN sN).pB e i).val = f (L.bk (portB e i)) :=
  bk_num f L eN sN he hs _ _ (by simp [Level.USup.pkbNum])

lemma bankPlL_ind (a : Fin M) :
    ((bankPlL Lx M q H w Rb eN sN).ind a).val = f (L.bk (ind a)) :=
  bk_num f L eN sN he hs _ _ (by simp [Level.USup.pkbNum]; omega)

lemma bankPlL_tA (t : Fin (nEv q H)) (i : Fin w) :
    ((bankPlL Lx M q H w Rb eN sN).tA t i).val = f (L.bk (tA t i)) :=
  bk_num f L eN sN he hs _ _ (by simp [Level.USup.pkbNum]; omega)

lemma bankPlL_tB (t : Fin (nEv q H)) (i : Fin w) :
    ((bankPlL Lx M q H w Rb eN sN).tB t i).val = f (L.bk (tB t i)) :=
  bk_num f L eN sN he hs _ _ (by simp [Level.USup.pkbNum]; omega)

lemma bankPlL_bL (j : Fin Rb) (i : Fin w) :
    ((bankPlL Lx M q H w Rb eN sN).bL j i).val = f (L.bk (bL j i)) :=
  bk_num f L eN sN he hs _ _ (by simp [Level.USup.pkbNum]; omega)

lemma bankPlL_bR (j : Fin Rb) (i : Fin w) :
    ((bankPlL Lx M q H w Rb eN sN).bR j i).val = f (L.bk (bR j i)) :=
  bk_num f L eN sN he hs _ _ (by simp [Level.USup.pkbNum]; omega)

lemma bankPlL_anc (n : Fin nA) :
    ((bankPlL Lx M q H w Rb eN sN).anc n).val = f (L.bk (anc n)) :=
  bk_num f L eN sN he hs _ _ (by simp [Level.USup.pkbNum]; omega)

/-- **The counted bank register is the bank register of the layout.** -/
lemma bankRegR_val (i : Fin (Rb * w + Rb * w)) :
    (bankRegR Rb w (bankPlL Lx M q H w Rb eN sN) i).val = f (BatchW.bankReg L.bk i) := by
  refine Fin.addCases (fun p => ?_) (fun p => ?_) i
  · have hp : ((Fin.castAdd (Rb * w) p : Fin (Rb * w + Rb * w)) : ℕ) < Rb * w := by simp
    simp only [bankRegR, val_bind, mulC_val, ltC_val, decide_eq_true hp, if_true]
    rw [show ((Fin.castAdd (Rb * w) p : Fin (Rb * w + Rb * w)) : ℕ) = (p : ℕ) by simp,
      Gen.Bank.bankLR_val (f ∘ L.bk) _ (fun j i => bankPlL_bL f L eN sN he hs j i) p]
    simp only [BatchW.bankReg, Fin.append_left, Function.comp_apply]
  · have hp : ¬ (((Fin.natAdd (Rb * w) p : Fin (Rb * w + Rb * w)) : ℕ) < Rb * w) := by simp
    simp only [bankRegR, val_bind, mulC_val, ltC_val, decide_eq_false hp, Bool.false_eq_true,
      if_false, subC_val]
    rw [show ((Fin.natAdd (Rb * w) p : Fin (Rb * w + Rb * w)) : ℕ) - Rb * w = (p : ℕ) by simp,
      Gen.Bank.bankRR_val (f ∘ L.bk) _ (fun j i => bankPlL_bR f L eN sN he hs j i) p]
    simp only [BatchW.bankReg, Fin.append_right, Function.comp_apply]

end Bank

/-! ### The supply stage -/

/-- The numbers of a supply stage: the outer label `Lx = Lr + Lc + Li` (in three parts for the
correction tables), the groups `M`, the entries `q × q`, the triples `H = B s` (bundles of `B`
triples for `s` time slots), the width `w`, the bank's registers `Rb`, the router's address bits
`k`, and the group and entry registers `g`, `k'`. -/
structure SupN where
  Lr : ℕ
  Lc : ℕ
  Li : ℕ
  M : ℕ
  q : ℕ
  B : ℕ
  s : ℕ
  w : ℕ
  Rb : ℕ
  rk : ℕ
  g : ℕ
  k : ℕ

namespace SupN

variable (N : SupN)

/-- The outer label. -/
abbrev Lx : ℕ := N.Lr + N.Lc + N.Li
/-- The triples. -/
abbrev H : ℕ := N.B * N.s
/-- The width of the parent register: twice `Rb w`. -/
abbrev m : ℕ := N.Rb * N.w + N.Rb * N.w

end SupN

/-- **The counted families of a supply stage**: the numbering of the supply's registers (`e`, on
the ranks of `Reg`) and of the bank's scratch (`s`, on the ranks of `PkS`), the parent register
`r`, the group and entry registers `gB`, `eB`, the plan's encodings `encG` (values) and `enc`
(ranks), the bank `m'` and the router `nbr`, the table of the corrections `Qt` and the wires of
the corrections (combined and column indicators, read words, auxiliary wire, target word and
scalar wire), and the control wire `cw` of the reversal. -/
structure SupF where
  e : ℕ → Cnt ℕ
  s : ℕ → Cnt ℕ
  r : ℕ → Cnt ℕ
  gB : ℕ → Cnt ℕ
  eB : ℕ → Cnt ℕ
  encG : ℕ → Cnt ℕ
  enc : ℕ → Cnt ℕ
  m' : ℕ → ℕ → Cnt (ℕ × ℕ)
  nbr : ℕ → ℕ → Cnt ℕ
  Qt : Cnt (List (List (List (List (List Bool)))))
  iG : ℕ → Cnt ℕ
  iC : ℕ → Cnt ℕ
  wd : ℕ → Cnt ℕ
  ax : Cnt ℕ
  tg : ℕ → Cnt ℕ
  tg0 : Cnt ℕ
  cw : Cnt ℕ

/-- **The counted supply stage**: the decoders, the Hadamards on the destination pairs, the
copies, the bank preparation, the consumption of the packed phase state, the preparation and
the copies undone, the decoders undone, and the conditional reversal of the bundles. -/
def supR (N : SupN) (F : SupF) : Cnt (Prg CRule ℕ) := do
  let Lx₁ ← addN N.Lr N.Lc
  let Lx ← addN Lx₁ N.Li
  let H ← mulC N.B N.s
  let L ← addN Lx N.M
  let dec ← Level.USup.ULay.decR N.g N.k F.gB F.eB (Supply.indGR Lx F.e)
    (Supply.pIR L F.e) F.encG F.enc
  let decRev ← reverseC dec
  let hY ← Supply.hYR L N.q H N.w F.e
  let fwd ← Supply.fwdR L N.q H N.w F.e
  let fwdRev ← reverseC fwd
  let nev ← Supply.nEvR N.q H
  let E ← mulC nev N.w
  let Rbw ← mulC N.Rb N.w
  let oI ← addN E E
  let oA ← addN oI N.M
  let oT ← addN oA E
  let oL ← addN oT E
  let oR ← addN oL Rbw
  let oN ← addN oR Rbw
  let B := bankPl E oI oA oT oL oR oN N.w (Level.USup.bkR Lx N.M N.q H N.w F.e F.s)
  let pre ← Gen.Bank.preR N.M N.Rb nev N.w N.rk Gen.Bank.oneTileR (fun _ => pure N.w) F.m'
    F.nbr B.pA B.pB B.tA B.tB B.bL B.bR B.ind B.anc
  let preRev ← reverseC pre
  let m ← addN Rbw Rbw
  let feed ← feedR m F.r (bankRegR N.Rb N.w B)
    (ruleR N.Lr N.Lc N.Li m F.Qt F.iG F.iC F.wd F.ax F.tg F.tg0 (bankRegR N.Rb N.w B))
  let cw ← F.cw
  let rev ← Level.RRev.revGR H N.w (Supply.yWR L N.q N.w F.e) (Level.RRev.revTGR N.B N.s) cw
  pure (.seq (.seq (.gates dec) (.seq (.seq (.gates hY) (.seq (.gates fwd)
    (.seq (.seq (.gates pre) (.seq feed (.gates preRev))) (.gates fwdRev)))) (.gates decRev)))
    (.gates rev))

section Val

open Graded.Supply (nEv PkB PkS Reg)

variable {ι : Type} [Fintype ι] [DecidableEq ι] (f : ι → ℕ) (N : SupN) (F : SupF)
  (rt : Router N.Rb (nEv N.q N.H))
  (L : Level.USup.ULay ι N.Lx N.M N.q N.H N.w N.Rb (ancN rt.k N.Rb) N.g N.k) (hw : 0 < N.w)
  (encG : Bits (Fin N.g) ≃ Fin N.M) (enc : Bits (Fin N.k) ≃ Fin N.q × Fin N.q)
  (m' : Fin N.M → Fin (nEv N.q N.H) → Fin N.Rb × Fin N.Rb)
  (Q : Bits (Fin N.Lr) → Bits (Fin N.Lc) → Bits (Fin N.Li) → Matrix (Fin N.m) (Fin N.m) (ZMod 2))
  (gI : Bits (Fin N.Lr) × Bits (Fin N.Li) → ι) (CI : Bits (Fin N.Lc) → ι)
  (wdI : Bits (Fin N.Lc) × Fin (N.m + 1) → ι) (aux : ι) (tg : Fin N.m → ι) (tg0 : ι) (cw : ι)

/-- **The hypotheses of the supply stage**: the families of `F` compute the numbering `f` of the
wires of the layout `L` and of the correction, and the plan data. -/
structure SupOK : Prop where
  rk : N.rk = rt.k
  e : ∀ v : Reg (N.Lx + N.M) N.q N.H N.w, (F.e (Rk.rk v)).val = f (L.W.e v)
  s : ∀ v : PkS N.q N.H N.w N.Rb (ancN rt.k N.Rb), (F.s (Rk.rk v)).val = f (L.f v)
  r : ∀ i : Fin N.m, (F.r i).val = f (L.r i)
  gB : ∀ i : Fin N.g, (F.gB i).val = f (L.gB i)
  eB : ∀ i : Fin N.k, (F.eB i).val = f (L.eB i)
  encG : ∀ a : Bits (Fin N.g), (F.encG (Rk.rk a)).val = encG a
  enc : ∀ a : Bits (Fin N.k), (F.enc (Rk.rk a)).val = Rk.rk (enc a)
  m' : ∀ (a : Fin N.M) (t : Fin (nEv N.q N.H)),
    (F.m' a t).val = (((m' a t).1 : ℕ), ((m' a t).2 : ℕ))
  nbr : ∀ (r : Fin N.Rb) (l : Fin 3), (F.nbr r l).val = Rk.rk (rt.nbr r l)
  Qt : F.Qt.val = qTab Q
  iG : ∀ p, (F.iG (Rk.rk p)).val = f (gI p)
  iC : ∀ l, (F.iC (Rk.rk l)).val = f (CI l)
  wd : ∀ q, (F.wd (Rk.rk q)).val = f (wdI q)
  ax : F.ax.val = f aux
  tg : ∀ i : Fin N.m, (F.tg i).val = f (tg i)
  tg0 : F.tg0.val = f tg0
  cw : F.cw.val = f cw

variable {f N F rt L encG enc m' Q gI CI wdI aux tg tg0 cw}

variable (hOK : SupOK f N F rt L encG enc m' Q gI CI wdI aux tg tg0 cw)
include hOK hw

omit [Fintype ι] [DecidableEq ι] hw in
lemma supR_feed_val :
    (feedR N.m F.r (bankRegR N.Rb N.w (bankPlL N.Lx N.M N.q N.H N.w N.Rb F.e F.s))
      (ruleR N.Lr N.Lc N.Li N.m F.Qt F.iG F.iC F.wd F.ax F.tg F.tg0
        (bankRegR N.Rb N.w (bankPlL N.Lx N.M N.q N.H N.w N.Rb F.e F.s)))).val =
      .feed (List.ofFn (f ∘ L.r)) (List.ofFn (f ∘ BatchW.bankReg L.bk))
        (CRule.ofAbs f N.Lr N.Lc N.Li N.m Q gI CI wdI aux tg tg0 (BatchW.bankReg L.bk)) :=
  feedR_val_eq f Q gI CI wdI aux tg tg0 (BatchW.bankReg L.bk) L.r (BatchW.bankReg L.bk) F.r _ _
    hOK.r (bankRegR_val f L F.e F.s hOK.e hOK.s)
    (ruleR_val f N.Lr N.Lc N.Li N.m Q gI CI wdI aux tg tg0 (BatchW.bankReg L.bk) F.Qt F.iG F.iC
      F.wd F.ax F.tg F.tg0 _ hOK.Qt hOK.iG hOK.iC hOK.wd hOK.ax hOK.tg hOK.tg0
      (bankRegR_val f L F.e F.s hOK.e hOK.s))

omit [Fintype ι] [DecidableEq ι] in
/-- **The value of the counted supply stage**: the gate blocks of the stage relabelled by `f`
around the consumption node of the packed phase state. -/
theorem supR_val_eq (hH : N.H = N.B * N.s) :
    (supR N F).val = .seq (.seq (.gates ((L.dec encG enc).map (Gate.map f)))
      (.seq (.seq (.gates (L.W.hY.map (Gate.map f))) (.seq (.gates (L.W.fwd.map (Gate.map f)))
        (.seq (.seq (.gates (((BatchW.pre (Graded.Bank.oneTile (nEv N.q N.H) N.w hw) m' rt).map
          (Gate.map L.bk)).map (Gate.map f)))
          (.seq (.feed (List.ofFn (f ∘ L.r)) (List.ofFn (f ∘ BatchW.bankReg L.bk))
            (CRule.ofAbs f N.Lr N.Lc N.Li N.m Q gI CI wdI aux tg tg0 (BatchW.bankReg L.bk)))
            (.gates (((BatchW.pre (Graded.Bank.oneTile (nEv N.q N.H) N.w hw) m' rt).reverse.map
              (Gate.map L.bk)).map (Gate.map f)))))
          (.gates (L.W.fwd.reverse.map (Gate.map f))))))
      (.gates ((L.dec encG enc).reverse.map (Gate.map f)))))
      (.gates ((Level.RRev.revG L.W.yW (Level.RRev.revTG hH) cw).map (Gate.map f))) := by
  have hrk := hOK.rk
  have hdec := Level.USup.ULay.decR_val f L encG enc F.gB F.eB (Supply.indGR N.Lx F.e)
    (Supply.pIR (N.Lx + N.M) F.e) F.encG F.enc hOK.gB hOK.eB
    (fun a => Supply.indGR_val L.W f F.e hOK.e a) (fun p => Supply.pIR_val L.W f F.e hOK.e p)
    hOK.encG hOK.enc
  have hhY := Supply.hYR_val L.W f F.e hOK.e
  have hfwd := Supply.fwdR_val L.W f F.e hOK.e
  have hpre := Supply.packedPre_val (K := 0) (Graded.Bank.oneTile (nEv N.q N.H) N.w hw) m' rt L.bk f
    Gen.Bank.oneTileR (fun _ => pure N.w) F.m' F.nbr
    (bankPlL N.Lx N.M N.q N.H N.w N.Rb F.e F.s).pA (bankPlL N.Lx N.M N.q N.H N.w N.Rb F.e F.s).pB
    (bankPlL N.Lx N.M N.q N.H N.w N.Rb F.e F.s).tA (bankPlL N.Lx N.M N.q N.H N.w N.Rb F.e F.s).tB
    (bankPlL N.Lx N.M N.q N.H N.w N.Rb F.e F.s).bL (bankPlL N.Lx N.M N.q N.H N.w N.Rb F.e F.s).bR
    (bankPlL N.Lx N.M N.q N.H N.w N.Rb F.e F.s).ind (bankPlL N.Lx N.M N.q N.H N.w N.Rb F.e F.s).anc
    (fun t => Gen.Bank.oneTileR_val _ N.w hw t) (fun _ => rfl) hOK.m' hOK.nbr
    (fun e i => bankPlL_pA f L F.e F.s hOK.e hOK.s e i)
    (fun e i => bankPlL_pB f L F.e F.s hOK.e hOK.s e i)
    (fun t i => bankPlL_tA f L F.e F.s hOK.e hOK.s t i)
    (fun t i => bankPlL_tB f L F.e F.s hOK.e hOK.s t i)
    (fun j i => bankPlL_bL f L F.e F.s hOK.e hOK.s j i)
    (fun j i => bankPlL_bR f L F.e F.s hOK.e hOK.s j i)
    (fun a => bankPlL_ind f L F.e F.s hOK.e hOK.s a)
    (fun n => bankPlL_anc f L F.e F.s hOK.e hOK.s n)
  have hrev := Level.RRev.revGR_val f L.W.yW (Level.RRev.revTG hH) cw
    (Supply.yWR (N.Lx + N.M) N.q N.w F.e) (Level.RRev.revTGR N.B N.s)
    (fun c d β => Supply.yWR_val L.W f F.e hOK.e c d β) (fun c => Level.RRev.revTGR_val hH c)
  have hfeed := supR_feed_val hOK
  simp only [supR, val_bind, val_pure, addN_val, mulC_val, Supply.nEvR_val, reverseC_val,
    List.map_reverse]
  rw [hrk, hdec, hhY, hfwd, hpre, hfeed, hOK.cw, hrev]

/-- **The counted supply stage expands to the supply stage relabelled by `f`**: the compact packed
supply with the correction of the table `Q` (Eq. (161) with the reads of Eq. (222)), then the
conditional reversal of the bundles controlled by `cw`. -/
theorem supR_val (hH : N.H = N.B * N.s) :
    Prg.circ CRule.sem (supR N F).val =
      ((Level.USup.pSupG rt L hw encG enc m'
        (Circ.wordCorr (Ext.corrLoad Q gI CI wdI aux tg tg0) tg tg0 (BatchW.bankReg L.bk))).seq
        (Circ.ofList (Level.RRev.revG L.W.yW (Level.RRev.revTG hH) cw))).map f := by
  rw [supR_val_eq hw hOK hH]
  simp only [Level.USup.pSupG, Level.USup.pCoreG, Supply.Wires.circ, Supply.packedFeed,
    circ_seq, Circ.map_seq, circ_gates_map]
  rw [CRule.circ_feed_ofAbs]

/-- **The consumption of the supply stage is legalisable** for an injective numbering. -/
theorem feedOK_supR (hH : N.H = N.B * N.s) (hf : Function.Injective f) :
    Prg.FeedOK (supR N F).val := by
  rw [supR_val_eq hw hOK hH]
  simp only [feedOK_seq, feedOK_gates, true_and, and_true]
  refine feedOK_feed f Q gI CI wdI aux tg tg0 _ L.r (BatchW.bankReg L.bk) fun i => hf.ne ?_
  obtain ⟨x, hx⟩ := Supply.bankReg_mem L.bk i
  rw [hx]
  exact L.bk_ne_r x i

omit [Fintype ι] [DecidableEq ι] in
/-- **The wires of the supply stage are below `B`** when the numbering is. -/
theorem wireBound_supR (hH : N.H = N.B * N.s) {B : ℕ} (hf : ∀ v, f v < B) :
    Prg.WireBound B (supR N F).val := by
  rw [supR_val_eq hw hOK hH]
  simp only [wireBound_seq]
  refine ⟨⟨wireBound_gates_map f hf _, ⟨wireBound_gates_map f hf _, wireBound_gates_map f hf _,
    ⟨wireBound_gates_map f hf _, wireBound_feed f Q gI CI wdI aux tg tg0 _ _ _ hf,
      wireBound_gates_map f hf _⟩, wireBound_gates_map f hf _⟩, wireBound_gates_map f hf _⟩,
    wireBound_gates_map f hf _⟩

end Val

end InvG

end Gen

end Graded
