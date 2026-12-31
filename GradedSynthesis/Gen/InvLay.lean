import GradedSynthesis.Gen.CallRec
import GradedSynthesis.Gen.LvlLay

/-!
# The counted ranks of the wires of an invocation (Theorem 2.2)

The wires of an invocation at height `h + 1`, `Level.IW P h Lr Lc Li Scc`, are numbered by their
ranks (`Rk.rk`, with the ranking `CallRec.instRkScN` of the scratch). The ranks of the named wire
families are computed by counted functions of natural numbers, from the sizes of the invocation
and the offsets of its blocks.

* `PlN`, `IWN`, **`IWN.of`**: the numbers of the plan at height `h` and the sizes of the wires of
  an invocation; the numbers that depend on the grid exponent (`nCW`, `nCD`) and the number of
  child scratch wires (`nSc`) are entries of the record;
* `IWO`, **`IWO.ofN`**: the offsets of the blocks of wires and the thresholds of the placements;
  **`offC`**, `offC_val`: their counted computation (five stages and a counted prefix sum,
  `psumC`); **`offC_cost_le`**: at most `(4 Z + 97) cB Z` when `IWN.sz N < 2 ^ Z`;
* the counted rank functions of the named wires of the invocation (the read-only region, the
  inner label, the modes, the persistent wires, the resource register and the registers of the
  scratch, the supply's registers `supPlR`, the stored registers `yIR`, the bank `oIR`, the child
  labels `yiChR` and `chLabR`), each with its value lemma (`…R_val`: the rank of the wire, e.g.
  `iRIR_val`, `supPlR_val`, `yiChR_val`) and its cost lemma (`…R_cost_le`: at most `cB Z`, and
  `5 cB Z` for `yIR` and `supPlR`, `6 cB Z` for `chLabR`).
-/

namespace Graded

namespace Gen

namespace IL

open Exec Graded.Level Graded.Round Graded.Prog Graded.Supply Graded.Bank

/-! ### The sizes -/

/-- **The numbers of the plan at height `h`** used by the wires of an invocation at height
`h + 1`: the group and entry bits `g`, `k` of its inner label, the width `w` of the child phase
states, the supply (`Rb` vertices, `M` groups, squares of side `q`, `H` triples, `nA` routing
ancillas), the schedule (`hc` group bits, `jc` intra-group bits, `nb` phase states per child
call), the numbers of child work and child data wires, and the seed bits and scratch wires of the
basis words. -/
structure PlN where
  g : ℕ
  k : ℕ
  w : ℕ
  Rb : ℕ
  M : ℕ
  q : ℕ
  H : ℕ
  nA : ℕ
  hc : ℕ
  jc : ℕ
  nb : ℕ
  nCW : ℕ
  nCD : ℕ
  nrS : ℕ
  nSw : ℕ

/-- The numbers of the plan `P` at height `h`. The numbers of child work wires `nCW` (and with
them the persistent wires of the invocation) depend on the grid exponent `gridExp l`, which is
not computable; a generator receives them as inputs. -/
noncomputable def PlN.of {l : ℕ} (P : Plan l) (h : ℕ) : PlN where
  g := P.gI h
  k := P.kI h
  w := P.wid h
  Rb := (P.sp h).Rb
  M := (P.sp h).M
  q := (P.sp h).q
  H := Hn l h
  nA := BatchW.ancN (P.sp h).rt.k (P.sp h).Rb
  hc := hcL l h
  jc := jcL l h
  nb := nbOf h
  nCW := Rk.card (CWt l h)
  nCD := Rk.card (CDt l h)
  nrS := Level.rS l h
  nSw := Rk.card (SwT l h)

namespace PlN

variable (p : PlN)

/-- The number of stored matrices of one triple, `q² + 2q`. -/
def nE : ℕ := p.q * p.q + (p.q + p.q)
/-- The entry indicators, the row and column flags and the entry flags of the supply. -/
def nR5 : ℕ := p.q * p.q + (p.q + (p.q + (p.q * p.q + p.q * p.q)))
/-- The destination pairs and the stored registers of the supply. -/
def nY : ℕ := p.H * (3 * (p.w + p.w)) + p.H * (p.nE * (p.w + p.w))
/-- The tile ports of one side of the bank. -/
def nEw : ℕ := p.H * p.nE * p.w
/-- The two banks and the routing ancillas. -/
def nB : ℕ := p.Rb * p.w + (p.Rb * p.w + p.nA)
/-- The registers of the packed supply kept in the scratch (`SupS`). -/
def nSup : ℕ := p.M + ((p.nR5 + p.nY) + (p.nEw + (p.nEw + p.nB)))
/-- The signal wires of the node (`WN`). -/
def nWN : ℕ := 3 + ((p.hc + p.jc) + p.nCW)
/-- The ancillas of the timestamp transpositions (`TsA`). -/
def nTs : ℕ := p.hc + p.nWN + 2
/-- The shared registers of the colour slots (`PieceR`). -/
def nPc : ℕ := 2 + (29 + ((1 + 2 * p.hc) + (1 + p.nWN)))
/-- The persistent wires of the invocation (`CXh l (h + 1)`). -/
def nCX : ℕ := 4 + (1 + ((p.hc + 1) + (p.nWN + 1))) + ((p.hc + p.jc) + p.nCD)
/-- The node's wires (`NW`). -/
def nNW : ℕ := (p.hc + 1) + (p.nWN + (1 + ((p.hc + p.jc) + p.nCD)))

end PlN

/-- **The sizes of the wires of an invocation** at height `h + 1`: the numbers of the plan at
height `h`, the sizes `Lr`, `Lc`, `Li` of the outer label and the number of child scratch wires. -/
structure IWN where
  pl : PlN
  Lr : ℕ
  Lc : ℕ
  Li : ℕ
  nSc : ℕ

/-- The sizes of the wires `IW P h Lr Lc Li Scc`. -/
noncomputable def IWN.of {l : ℕ} (P : Plan l) (h Lr Lc Li : ℕ) (Scc : Type) [Rk Scc] : IWN :=
  ⟨PlN.of P h, Lr, Lc, Li, Rk.card Scc⟩

/-! ### The offsets -/

/-- **The offsets of the blocks of wires of an invocation**, with the numbers used by the rank
functions: label sizes, widths, the offsets of the read-only region, of the inner label, the modes,
the persistent wires (selector, node wires, data wires), the resource register and the scratch (its
registers in order), and the thresholds of the placements of the supply and of the colour
circuits. -/
structure IWO where
  Lr : ℕ
  LrLc : ℕ
  Li : ℕ
  LiLin : ℕ
  nLab : ℕ
  ww : ℕ
  ww3 : ℕ
  ww1 : ℕ
  nb : ℕ
  iC : ℕ
  iG : ℕ
  wd : ℕ
  tw : ℕ
  ax : ℕ
  li : ℕ
  eB : ℕ
  md : ℕ
  wa : ℕ
  per : ℕ
  qN : ℕ
  nod : ℕ
  dat : ℕ
  res : ℕ
  sc : ℕ
  eE : ℕ
  gW : ℕ
  cwd : ℕ
  ctw : ℕ
  cax : ℕ
  swd : ℕ
  sax : ℕ
  wmu : ℕ
  wsd : ℕ
  wsc : ℕ
  sup : ℕ
  yI : ℕ
  pks : ℕ
  bnk : ℕ
  anS : ℕ
  anG : ℕ
  ts : ℕ
  pc : ℕ
  ch : ℕ
  card : ℕ
  nScN : ℕ
  nLabSup : ℕ
  nLabSupR : ℕ
  nLabV : ℕ
  nLabVI : ℕ
  nRoV : ℕ
  nWN : ℕ

/-- The offsets of the sizes `N` from the powers `pR = 2^Lr`, `pC = 2^Lc`, `pI = 2^Li` and
`pH = 2^Lh` (`Lh = Li + g + k + 1`, the internal bits of the child labels). -/
def IWO.ofP (N : IWN) (pR pC pI pH : ℕ) : IWO :=
  let Lin := N.pl.g + N.pl.k
  let LiLin := N.Li + Lin
  let w1 := N.pl.Rb * N.pl.w
  let ww1 := w1 + w1
  let kr1 := ww1 + 1
  let ww := N.pl.w + N.pl.w
  let kr := ww + 1
  let ww3 := 3 * ww
  let LrLc := N.Lr + N.Lc
  let nLab := N.Lr + (N.Lc + N.Li)
  let hj := N.pl.hc + N.pl.jc
  let nWN := 3 + (hj + N.pl.nCW)
  let pRH := pR * pH
  let pCk := pC * kr
  let qq := N.pl.q * N.pl.q
  let nE := qq + (N.pl.q + N.pl.q)
  let reg5 := qq + (N.pl.q + (N.pl.q + (qq + qq)))
  let nY := N.pl.H * ww3 + N.pl.H * (nE * ww)
  let nEw := N.pl.H * nE * N.pl.w
  let nB := w1 + (w1 + N.pl.nA)
  let iC := nLab + pR
  let iG := iC + pC
  let wd := iG + pR * pI
  let tw := wd + pC * kr1
  let ax := tw + kr1
  let li := ax + 1
  let md := li + Lin
  let per := md + 2
  let qN := per + 5
  let nod := qN + (N.pl.hc + 1)
  let dat := nod + (nWN + 1)
  let res := dat + (hj + N.pl.nCD)
  let sc := res + ww1
  let eE := sc + 1
  let gW := eE + pH
  let cwd := gW + pRH
  let ctw := cwd + pCk
  let cax := ctw + kr
  let swd := cax + 1
  let sax := swd + pC * N.pl.nrS
  let wmu := sax + 1
  let wsd := wmu + 2
  let wsc := wsd + N.pl.nrS
  let sup := wsc + N.pl.nSw
  let yI := sup + (N.pl.M + reg5)
  let pks := yI + nY
  let bnk := pks + (nEw + nEw)
  let anS := bnk + nB
  let ts := anS + 7
  let pc := ts + (N.pl.hc + nWN + 2)
  let ch := pc + (2 + (29 + ((1 + 2 * N.pl.hc) + (1 + nWN))))
  let card := ch + N.nSc
  let nLabSup := nLab + (anS - sup)
  let nLabV := N.Lr + (N.Lc + LiLin)
  let nLabVI := nLabV + (pR + pC)
  { Lr := N.Lr
    LrLc := LrLc
    Li := N.Li
    LiLin := LiLin
    nLab := nLab
    ww := ww
    ww3 := ww3
    ww1 := ww1
    nb := N.pl.nb
    iC := iC
    iG := iG
    wd := wd
    tw := tw
    ax := ax
    li := li
    eB := li + N.pl.g
    md := md
    wa := md + 1
    per := per
    qN := qN
    nod := nod
    dat := dat
    res := res
    sc := sc
    eE := eE
    gW := gW
    cwd := cwd
    ctw := ctw
    cax := cax
    swd := swd
    sax := sax
    wmu := wmu
    wsd := wsd
    wsc := wsc
    sup := sup
    yI := yI
    pks := pks
    bnk := bnk
    anS := anS
    anG := anS + 5
    ts := ts
    pc := pc
    ch := ch
    card := card
    nScN := card - sc
    nLabSup := nLabSup
    nLabSupR := nLabSup + ww1
    nLabV := nLabV
    nLabVI := nLabVI
    nRoV := nLabVI + pRH + pCk + kr + 1
    nWN := nWN }

/-- **The offsets of the sizes `N`.** -/
def IWO.ofN (N : IWN) : IWO :=
  IWO.ofP N (2 ^ N.Lr) (2 ^ N.Lc) (2 ^ N.Li) (2 ^ (N.Li + (N.pl.g + N.pl.k) + 1))

/-- The offsets with every field zero (the value of the counted offsets off their shape). -/
def IWO.zero : IWO :=
  ⟨0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩

/-! #### The counted offsets, in five stages -/

/-- The results of the first stage: `Lin`, `Li + Lin`, `Rb w`, `2 Rb w`, `2 Rb w + 1`, `2 w`,
`2 w + 1`, `3 (2 w)`, `Lr + Lc` and `Lr + Lc + Li`. -/
abbrev T₁ : Type := ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ

/-- The results of the second stage: the node's signal wires `nWN`, the products `pR pH`,
`pC kr`, `pR pI`, `pC kr₁`, the blocks `hc + 1`, `nWN + 1`, `hc + jc + nCD` and the product
`pC nrS`. -/
abbrev T₂ : Type := ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ

/-- The results of the third stage: the blocks of the supply's registers (`M + nR5`, `nY`,
`2 nEw`, `nB`) and of the local registers (`nTs`, `nPc`). -/
abbrev T₃ : Type := ℕ × ℕ × ℕ × ℕ × ℕ × ℕ

/-- **Stage 1**: the widths and the label sizes. -/
def offS₁ (N : IWN) : Cnt T₁ := do
  let Lin ← addN N.pl.g N.pl.k
  let LiLin ← addN N.Li Lin
  let w1 ← mulC N.pl.Rb N.pl.w
  let ww1 ← addN w1 w1
  let kr1 ← addN ww1 1
  let ww ← addN N.pl.w N.pl.w
  let kr ← addN ww 1
  let ww3 ← mulC 3 ww
  let LrLc ← addN N.Lr N.Lc
  let a ← addN N.Lc N.Li
  let nLab ← addN N.Lr a
  pure (Lin, LiLin, w1, ww1, kr1, ww, kr, ww3, LrLc, nLab)

/-- **Stage 2**: the sizes of the blocks of the read-only region, of the node's wires and of the
first registers of the scratch. -/
def offS₂ (N : IWN) (pR pC pI pH : ℕ) (t : T₁) : Cnt T₂ := do
  let (_, _, _, _, kr1, _, kr, _, _, _) := t
  let pRI ← mulC pR pI
  let pCk1 ← mulC pC kr1
  let hj ← addN N.pl.hc N.pl.jc
  let c ← addN hj N.pl.nCW
  let nWN ← addN 3 c
  let hc1 ← addN N.pl.hc 1
  let nWN1 ← addN nWN 1
  let dD ← addN hj N.pl.nCD
  let pRH ← mulC pR pH
  let pCk ← mulC pC kr
  let pCs ← mulC pC N.pl.nrS
  pure (nWN, pRH, pCk, pRI, pCk1, hc1, nWN1, dD, pCs)

/-- **Stage 3a**: the number `nE = q² + 2q` of stored matrices of a triple and the first block of
the supply's registers, `M + nR5`. -/
def offSa (N : IWN) : Cnt (ℕ × ℕ) := do
  let qq ← mulC N.pl.q N.pl.q
  let q2 ← addN N.pl.q N.pl.q
  let nE ← addN qq q2
  let r1 ← addN qq qq
  let r2 ← addN N.pl.q r1
  let r3 ← addN N.pl.q r2
  let reg5 ← addN qq r3
  let y1 ← addN N.pl.M reg5
  pure (nE, y1)

/-- **Stage 3b**: the destination pairs and stored registers `nY`, the tile ports `2 nEw` and the
banks with the routing ancillas `nB`. -/
def offSb (N : IWN) (nE w1 ww ww3 : ℕ) : Cnt (ℕ × ℕ × ℕ) := do
  let Hw3 ← mulC N.pl.H ww3
  let nEww ← mulC nE ww
  let HnEw ← mulC N.pl.H nEww
  let nY ← addN Hw3 HnEw
  let HnE ← mulC N.pl.H nE
  let nEw ← mulC HnE N.pl.w
  let e2 ← addN nEw nEw
  let p1 ← addN w1 N.pl.nA
  let nB ← addN w1 p1
  pure (nY, e2, nB)

/-- **Stage 3c**: the ancillas of the timestamp transpositions `nTs` and the shared registers of
the colour slots `nPc`. -/
def offSc (N : IWN) (nWN : ℕ) : Cnt (ℕ × ℕ) := do
  let t1 ← addN N.pl.hc nWN
  let nTs ← addN t1 2
  let hc2 ← mulC 2 N.pl.hc
  let u1 ← addN 1 nWN
  let u2 ← addN 1 hc2
  let u3 ← addN u2 u1
  let u4 ← addN 29 u3
  let nPc ← addN 2 u4
  pure (nTs, nPc)

/-- **Stage 3**: the sizes of the blocks of the supply's registers and of the local registers. -/
def offS₃ (N : IWN) (t : T₁) (u : T₂) : Cnt T₃ := do
  let (_, _, w1, _, _, ww, _, ww3, _, _) := t
  let (nWN, _, _, _, _, _, _, _, _) := u
  let (nE, y1) ← offSa N
  let (nY, e2, nB) ← offSb N nE w1 ww ww3
  let (nTs, nPc) ← offSc N nWN
  pure (y1, nY, e2, nB, nTs, nPc)

/-- **Counted prefix sums**: the running sums `a, a + s₀, a + s₀ + s₁, …` of the list `l` from
`a`, one addition per element. -/
def psumC : ℕ → List ℕ → Cnt (List ℕ)
  | a, [] => pure [a]
  | a, s :: l => do
    let b ← addN a s
    let r ← psumC b l
    pure (a :: r)

/-- **Stage 4: the offsets of the blocks**, the prefix sums of the block sizes `l` from the offset
`a` of the row indicators, stored in the offsets of `O` (from `nLab` to the number of wires). -/
def offB (O : IWO) (a : ℕ) (l : List ℕ) : Cnt IWO := do
  let r ← psumC a l
  pure { O with
    nLab := r.getD 0 0, iC := r.getD 1 0, iG := r.getD 2 0, wd := r.getD 3 0, tw := r.getD 4 0,
    ax := r.getD 5 0, li := r.getD 6 0, md := r.getD 7 0, per := r.getD 8 0, qN := r.getD 9 0,
    nod := r.getD 10 0, dat := r.getD 11 0, res := r.getD 12 0, sc := r.getD 13 0,
    eE := r.getD 14 0, gW := r.getD 15 0, cwd := r.getD 16 0, ctw := r.getD 17 0,
    cax := r.getD 18 0, swd := r.getD 19 0, sax := r.getD 20 0, wmu := r.getD 21 0,
    wsd := r.getD 22 0, wsc := r.getD 23 0, sup := r.getD 24 0, yI := r.getD 25 0,
    pks := r.getD 26 0, bnk := r.getD 27 0, anS := r.getD 28 0, ts := r.getD 29 0,
    pc := r.getD 30 0, ch := r.getD 31 0, card := r.getD 32 0 }

/-- **Stage 4**: the offsets of the blocks, as prefix sums of the block sizes. -/
def offS₄ (N : IWN) (pR pC pH : ℕ) (t : T₁) (u : T₂) (v : T₃) : Cnt IWO :=
  let (Lin, LiLin, _, ww1, kr1, ww, kr, ww3, LrLc, nLab) := t
  let (nWN, pRH, pCk, pRI, pCk1, hc1, nWN1, dD, pCs) := u
  let (y1, nY, e2, nB, nTs, nPc) := v
  let O₀ : IWO := { IWO.zero with
    Lr := N.Lr, LrLc := LrLc, Li := N.Li, LiLin := LiLin, ww := ww, ww3 := ww3, ww1 := ww1,
    nb := N.pl.nb, nWN := nWN }
  offB O₀ nLab [pR, pC, pRI, pCk1, kr1, 1, Lin, 2, 5, hc1, nWN1, dD, ww1, 1, pH, pRH, pCk, kr, 1,
    pCs, 1, 2, N.pl.nrS, N.pl.nSw, y1, nY, e2, nB, 7, nTs, nPc, N.nSc]

/-- **Stage 5a**: the offsets `eB`, `wa`, `anG`, the number of scratch wires of the inner call
and the thresholds of the supply's placement. -/
def offTa (N : IWN) (nLab ww1 : ℕ) (O : IWO) : Cnt (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := do
  let eB ← addN O.li N.pl.g
  let wa ← addN O.md 1
  let anG ← addN O.anS 5
  let nScN ← subC O.card O.sc
  let nSup ← subC O.anS O.sup
  let nLabSup ← addN nLab nSup
  let nLabSupR ← addN nLabSup ww1
  pure (eB, wa, anG, nScN, nLabSup, nLabSupR)

/-- **Stage 5b**: the thresholds of the read-only region of the colour circuits. -/
def offTb (N : IWN) (pR pC LiLin pRH pCk kr : ℕ) : Cnt (ℕ × ℕ × ℕ) := do
  let v1 ← addN N.Lc LiLin
  let nLabV ← addN N.Lr v1
  let pRC ← addN pR pC
  let nLabVI ← addN nLabV pRC
  let x1 ← addN nLabVI pRH
  let x2 ← addN x1 pCk
  let x3 ← addN x2 kr
  let nRoV ← addN x3 1
  pure (nLabV, nLabVI, nRoV)

/-- **Stage 5**: the remaining offsets and the thresholds of the placements. -/
def offS₅ (N : IWN) (pR pC : ℕ) (t : T₁) (u : T₂) (O : IWO) : Cnt IWO := do
  let (_, LiLin, _, ww1, _, _, kr, _, _, nLab) := t
  let (_, pRH, pCk, _, _, _, _, _, _) := u
  let (eB, wa, anG, nScN, nLabSup, nLabSupR) ← offTa N nLab ww1 O
  let (nLabV, nLabVI, nRoV) ← offTb N pR pC LiLin pRH pCk kr
  pure { O with
    eB := eB, wa := wa, anG := anG, nScN := nScN, nLabSup := nLabSup, nLabSupR := nLabSupR,
    nLabV := nLabV, nLabVI := nLabVI, nRoV := nRoV }

/-- The counted offsets from the four powers of two `pR`, `pC`, `pI`, `pH`: the block sizes
(stages 1 to 3), their prefix sums (stage 4) and the remaining offsets (stage 5). -/
def offA (N : IWN) (pR pC pI pH : ℕ) : Cnt IWO := do
  let t ← offS₁ N
  let u ← offS₂ N pR pC pI pH t
  let v ← offS₃ N t u
  let O ← offS₄ N pR pC pH t u v
  offS₅ N pR pC t u O

theorem offA_val (N : IWN) (pR pC pI pH : ℕ) : (offA N pR pC pI pH).val = IWO.ofP N pR pC pI pH :=
  rfl

/-- **The counted offsets** of the sizes `N`: the four powers of two (`pow2C`), then `offA`. -/
def offC (N : IWN) : Cnt IWO := do
  let pR ← pow2C N.Lr
  let pC ← pow2C N.Lc
  let pI ← pow2C N.Li
  let Lin ← addN N.pl.g N.pl.k
  let LiLin ← addN N.Li Lin
  let Lh ← addN LiLin 1
  let pH ← pow2C Lh
  offA N pR pC pI pH

/-- **The value of the counted offsets.** -/
theorem offC_val (N : IWN) : (offC N).val = IWO.ofN N := by
  show (offA N (pow2C N.Lr).val (pow2C N.Lc).val (pow2C N.Li).val
    (pow2C (N.Li + (N.pl.g + N.pl.k) + 1)).val).val = _
  rw [offA_val, pow2C_val, pow2C_val, pow2C_val, pow2C_val]
  rfl

/-- **A bound on every number used** by the offsets and the rank functions: the number of
wires of the invocation and the factors of its products. -/
def IWN.sz (N : IWN) : ℕ :=
  (IWO.ofN N).card + (2 ^ N.Li + (2 ^ N.pl.hc + (N.pl.H + (N.pl.Rb + (N.pl.nb +
    (3 * (N.pl.w + N.pl.w) + ((N.pl.q * N.pl.q + (N.pl.q + N.pl.q)) * (N.pl.w + N.pl.w) +
      (N.pl.H * (N.pl.q * N.pl.q + (N.pl.q + N.pl.q)) + 8))))))))

/-! ### The counted ranks of the named wires -/

section Ranks

variable (O : IWO)

/-- The row bits `CallW.ro (RoC.yr k)`. -/
def yrR (k : ℕ) : Cnt ℕ := pure k
/-- The column bits `CallW.ro (RoC.yc k)`. -/
def ycR (k : ℕ) : Cnt ℕ := addN O.Lr k
/-- The internal bits `CallW.ro (RoC.yi k)`. -/
def yiR (k : ℕ) : Cnt ℕ := addN O.LrLc k
/-- The outer label `CallW.ro (RoC.labO i)`. -/
def labOR (i : ℕ) : Cnt ℕ := pure i
/-- The row indicators `iRI a`. -/
def iRIR (a : ℕ) : Cnt ℕ := addN O.nLab a
/-- The column indicators `CallW.ro (RoC.iC c)`. -/
def iCR (c : ℕ) : Cnt ℕ := addN O.iC c
/-- The combined indicators `CallW.ro (RoC.iG p)`. -/
def iGR (p : ℕ) : Cnt ℕ := addN O.iG p
/-- The read scratch words `wdI ck`. -/
def wdIR (ck : ℕ) : Cnt ℕ := addN O.wd ck
/-- The correction word register `tgC k`. -/
def tgCR (k : ℕ) : Cnt ℕ := addN O.tw k
/-- The scalar wire of the correction `tgC₀`. -/
def tgC₀R : Cnt ℕ := addN O.tw O.ww1
/-- The auxiliary wire of the reads `CallW.ro RoC.ax`. -/
def axR : Cnt ℕ := pure O.ax
/-- The inner label `CallW.li i`. -/
def liR (i : ℕ) : Cnt ℕ := addN O.li i
/-- The mode wires `CallW.md i`. -/
def mdR (i : ℕ) : Cnt ℕ := addN O.md i
/-- The direction `waW`. -/
def waWR : Cnt ℕ := pure O.wa
/-- The persistent wires `CallW.per x`. -/
def perR (x : ℕ) : Cnt ℕ := addN O.per x
/-- The node's wires `q4W x` (the identification `eN4` preserves the ranks). -/
def q4WR (x : ℕ) : Cnt ℕ := addN O.per x
/-- The node's wires `qI v` (timestamp, signal, graded data). -/
def qIR (v : ℕ) : Cnt ℕ := addN O.qN v
/-- The resource register `rW i`. -/
def rWR (i : ℕ) : Cnt ℕ := addN O.res i
/-- The enable `enW`. -/
def enWR : Cnt ℕ := pure O.sc
/-- The internal indicators of the full label `eW' b`. -/
def eWR (b : ℕ) : Cnt ℕ := addN O.eE b
/-- The combined indicators of the full label `gW' p`. -/
def gWR (p : ℕ) : Cnt ℕ := addN O.gW p
/-- The read scratch of the child calls: words `cwd ck`. -/
def cwdR (ck : ℕ) : Cnt ℕ := addN O.cwd ck
/-- The read scratch of the child calls: target `ctw k`. -/
def ctwR (k : ℕ) : Cnt ℕ := addN O.ctw k
/-- The read scratch of the child calls: auxiliary wire `cax`. -/
def caxR : Cnt ℕ := pure O.cax
/-- The read scratch of the seed loads: words `swd ck`. -/
def swdR (ck : ℕ) : Cnt ℕ := addN O.swd ck
/-- The read scratch of the seed loads: auxiliary wire `sax`. -/
def saxR : Cnt ℕ := pure O.sax
/-- The mode wires of the basis words `wμ i`. -/
def wμR (i : ℕ) : Cnt ℕ := addN O.wmu i
/-- The seed register of the basis words `wsd k`. -/
def wsdR (k : ℕ) : Cnt ℕ := addN O.wsd k
/-- The scratch of the basis words `wsc x`. -/
def wscR (x : ℕ) : Cnt ℕ := addN O.wsc x
/-- The supply's registers kept in the scratch `sup x`. -/
def supR (x : ℕ) : Cnt ℕ := addN O.sup x
/-- The ancillas of the sign and flag step `anSW k`. -/
def anSWR (k : ℕ) : Cnt ℕ := addN O.anS k
/-- The ancillas of the grade step `anGW k`. -/
def anGWR (k : ℕ) : Cnt ℕ := addN O.anG k
/-- The ancillas of the timestamp transpositions `tsW k`. -/
def tsWR (k : ℕ) : Cnt ℕ := addN O.ts k
/-- The shared registers of the colour slots `pcW x`. -/
def pcWR (x : ℕ) : Cnt ℕ := addN O.pc x
/-- The scratch of the child calls `chW s`. -/
def chWR (s : ℕ) : Cnt ℕ := addN O.ch s
/-- **The destination bit `yI c d β`** of the supply: rank `β + 2w d + 6w c` among the destination
pairs. -/
def yIR (c d β : ℕ) : Cnt ℕ := do
  let a ← mulC O.ww d
  let b ← addN β a
  let e ← mulC O.ww3 c
  let s ← addN b e
  addN O.yI s
/-- The data register of the packed consumption `oI k` (the bank's two registers). -/
def oIR (k : ℕ) : Cnt ℕ := addN O.bnk k
/-- The node's data wires of the word layout, `(qN q4 ∘ dN) ∘ eWI` on the ranks of
`Fin u ⊕ Fin β` (the relabelling `eWI` preserves the ranks). -/
def datR (r : ℕ) : Cnt ℕ := addN O.dat r
/-- The bank's scratch of the supply's layout, `(ulay …).f s`. -/
def ulayFR (s : ℕ) : Cnt ℕ := addN O.pks s
/-- The binary group register of the supply's layout, `(ulay …).gB j`. -/
def ulayGBR (j : ℕ) : Cnt ℕ := addN O.li j
/-- The binary entry register of the supply's layout, `(ulay …).eB j`. -/
def ulayEBR (j : ℕ) : Cnt ℕ := addN O.eB j

/-- **The placement of the packed supply's registers** (`supPl`) on the ranks of
`USup.UReg (Lr + Lc + Li) M q H w Rb nA g k`: the outer label on the read-only region (rank `r`),
the group indicators, the other registers and the bank's scratch on the supply's registers in the
scratch, the parent register on the resource register, the group and entry registers on the
inner label. -/
def supPlR (r : ℕ) : Cnt ℕ := do
  let c₁ ← ltC r O.nLab
  if c₁ then pure r else do
    let c₂ ← ltC r O.nLabSup
    if c₂ then do
      let s ← subC r O.nLab
      addN O.sup s
    else do
      let c₃ ← ltC r O.nLabSupR
      if c₃ then do
        let s ← subC r O.nLabSup
        addN O.res s
      else do
        let s ← subC r O.nLabSupR
        addN O.li s

/-- **The supply's registers `(ulay …).W.e`** on the ranks of `Reg (Lr + Lc + Li + M) q H w`. -/
def ulayER (r : ℕ) : Cnt ℕ := supPlR O r

/-- **The internal label bits of the child calls** `yiCh k`: the invocation's internal label, its
inner label, its direction. -/
def yiChR (k : ℕ) : Cnt ℕ := do
  let c₁ ← ltC k O.Li
  if c₁ then addN O.LrLc k else do
    let c₂ ← ltC k O.LiLin
    if c₂ then do
      let s ← subC k O.Li
      addN O.li s
    else pure O.wa

/-- **The outer label of the child calls** `chLab k`: row and column bits, then `yiCh`. -/
def chLabR (k : ℕ) : Cnt ℕ := do
  let c ← ltC k O.LrLc
  if c then pure k else do
    let s ← subC k O.LrLc
    yiChR O s

/-! The branches of the placements, on the ranks. -/

lemma supPlR_lab {r : ℕ} (h₁ : r < O.nLab) : (supPlR O r).val = r := by
  simp [supPlR, h₁]

lemma supPlR_sup {r : ℕ} (h₁ : ¬ r < O.nLab) (h₂ : r < O.nLabSup) :
    (supPlR O r).val = O.sup + (r - O.nLab) := by
  simp [supPlR, h₁, h₂]

lemma supPlR_res {r : ℕ} (h₁ : ¬ r < O.nLab) (h₂ : ¬ r < O.nLabSup) (h₃ : r < O.nLabSupR) :
    (supPlR O r).val = O.res + (r - O.nLabSup) := by
  simp [supPlR, h₁, h₂, h₃]

lemma supPlR_li {r : ℕ} (h₁ : ¬ r < O.nLab) (h₂ : ¬ r < O.nLabSup) (h₃ : ¬ r < O.nLabSupR) :
    (supPlR O r).val = O.li + (r - O.nLabSupR) := by
  simp [supPlR, h₁, h₂, h₃]

lemma yiChR_int {k : ℕ} (h₁ : k < O.Li) : (yiChR O k).val = O.LrLc + k := by
  simp [yiChR, h₁]

lemma yiChR_inn {k : ℕ} (h₁ : ¬ k < O.Li) (h₂ : k < O.LiLin) :
    (yiChR O k).val = O.li + (k - O.Li) := by
  simp [yiChR, h₁, h₂]

lemma yiChR_dir {k : ℕ} (h₁ : ¬ k < O.Li) (h₂ : ¬ k < O.LiLin) : (yiChR O k).val = O.wa := by
  simp [yiChR, h₁, h₂]

lemma chLabR_rc {k : ℕ} (h₁ : k < O.LrLc) : (chLabR O k).val = k := by
  simp [chLabR, h₁]

lemma chLabR_int {k : ℕ} (h₁ : ¬ k < O.LrLc) : (chLabR O k).val = (yiChR O (k - O.LrLc)).val := by
  simp [chLabR, h₁]

end Ranks

section Val

variable {l : ℕ} (P : Plan l) (h Lr Lc Li : ℕ) (Scc : Type) [Rk Scc]

local notation "𝒪" => IWO.ofN (IWN.of P h Lr Lc Li Scc)

/-- The rank of a wire of the invocation, as a natural number. -/
local notation "ρ" x =>
  ((Rk.rk (x : IW P h Lr Lc Li Scc) : Fin (Rk.card (IW P h Lr Lc Li Scc))) : ℕ)

set_option quotPrecheck false in
/-- The registers of the packed supply. -/
local notation "𝒰" => USup.UReg (Lr + Lc + Li) (P.sp h).M (P.sp h).q (Hn l h) (P.wid h) (P.sp h).Rb
  (BatchW.ancN (P.sp h).rt.k (P.sp h).Rb) (P.gI h) (P.kI h)

/-! #### The blocks of the wires -/

lemma nWg_eq : nWg (hcL l h) (jcL l h) (CWt l h) =
    2 + (1 + ((hcL l h + jcL l h) + Rk.card (CWt l h))) :=
  (Rk.card_eq_fintypeCard (α := WN (hcL l h) (jcL l h) (CWt l h))).symm

lemma li_eq : (𝒪).li = Rk.card (RoC Lr Lc Li (P.kr (h + 1))) := by
  show _ = Lr + (Lc + Li) + ((2 ^ Lr + (2 ^ Lc + 2 ^ Lr * 2 ^ Li)) +
    (2 ^ Lc * ((P.sp h).Rb * P.wid h + (P.sp h).Rb * P.wid h + 1) +
      (((P.sp h).Rb * P.wid h + (P.sp h).Rb * P.wid h + 1) + 1)))
  simp only [IWO.ofN, IWO.ofP, IWN.of, PlN.of]
  omega

lemma md_eq : (𝒪).md = (𝒪).li + P.Lin (h + 1) := rfl

lemma per_eq : (𝒪).per = (𝒪).md + 2 := rfl

lemma res_eq : (𝒪).res = (𝒪).per + Rk.card (CXh l (h + 1)) := by
  show _ = _ + ((4 + (1 + ((hcL l h + 1) + ((2 + (1 + ((hcL l h + jcL l h) +
    Rk.card (CWt l h)))) + 1)))) + ((hcL l h + jcL l h) + Rk.card (CDt l h)))
  simp only [IWO.ofN, IWO.ofP, IWN.of, PlN.of]
  omega

lemma sc_eq : (𝒪).sc = (𝒪).res + (P.wid (h + 1) + P.wid (h + 1)) := rfl

lemma anS_eq : (𝒪).anS = (𝒪).sup + Rk.card (SupS P h) := by
  show _ = _ + ((P.sp h).M + (((P.sp h).q * (P.sp h).q + ((P.sp h).q + ((P.sp h).q +
    ((P.sp h).q * (P.sp h).q + ((P.sp h).q * (P.sp h).q + (Hn l h * (3 * (P.wid h + P.wid h)) +
      Hn l h * (((P.sp h).q * (P.sp h).q + ((P.sp h).q + (P.sp h).q)) *
        (P.wid h + P.wid h)))))))) +
    (Hn l h * ((P.sp h).q * (P.sp h).q + ((P.sp h).q + (P.sp h).q)) * P.wid h +
      (Hn l h * ((P.sp h).q * (P.sp h).q + ((P.sp h).q + (P.sp h).q)) * P.wid h +
        ((P.sp h).Rb * P.wid h + ((P.sp h).Rb * P.wid h +
          BatchW.ancN (P.sp h).rt.k (P.sp h).Rb))))))
  simp only [IWO.ofN, IWO.ofP, IWN.of, PlN.of]
  omega

lemma pc_eq : (𝒪).pc = (𝒪).ts + Rk.card (TsA l h) := by
  show _ = _ + (hcL l h + nWg (hcL l h) (jcL l h) (CWt l h) + 2)
  rw [nWg_eq]
  simp only [IWO.ofN, IWO.ofP, IWN.of, PlN.of]
  omega

lemma ch_eq : (𝒪).ch = (𝒪).pc + Rk.card (PieceR l h) := by
  show _ = _ + (2 + ((6 + 23) + ((1 + 2 * hcL l h) + (1 + nWg (hcL l h) (jcL l h) (CWt l h)))))
  rw [nWg_eq]
  simp only [IWO.ofN, IWO.ofP, IWN.of, PlN.of]
  omega

lemma pks_eq : (𝒪).pks = (𝒪).sup + ((P.sp h).M + Rk.card (RegR (P.sp h).q (Hn l h) (P.wid h))) := by
  show _ = _ + (_ + ((P.sp h).q * (P.sp h).q + ((P.sp h).q + ((P.sp h).q +
    ((P.sp h).q * (P.sp h).q + ((P.sp h).q * (P.sp h).q + (Hn l h * (3 * (P.wid h + P.wid h)) +
      Hn l h * (((P.sp h).q * (P.sp h).q + ((P.sp h).q + (P.sp h).q)) *
        (P.wid h + P.wid h)))))))))
  simp only [IWO.ofN, IWO.ofP, IWN.of, PlN.of]
  omega

lemma anS_pks : (𝒪).anS = (𝒪).pks + Rk.card (PkS (P.sp h).q (Hn l h) (P.wid h) (P.sp h).Rb
    (BatchW.ancN (P.sp h).rt.k (P.sp h).Rb)) := by
  show _ = _ + (Hn l h * ((P.sp h).q * (P.sp h).q + ((P.sp h).q + (P.sp h).q)) * P.wid h +
      (Hn l h * ((P.sp h).q * (P.sp h).q + ((P.sp h).q + (P.sp h).q)) * P.wid h +
        ((P.sp h).Rb * P.wid h + ((P.sp h).Rb * P.wid h +
          BatchW.ancN (P.sp h).rt.k (P.sp h).Rb))))
  simp only [IWO.ofN, IWO.ofP, IWN.of, PlN.of]
  omega

/-! The offsets of the scratch, one register after the other. -/

lemma eE_eq : (𝒪).eE = (𝒪).sc + 1 := rfl
lemma gW_eq : (𝒪).gW = (𝒪).sc + 1 + 2 ^ Lch P h Li := rfl
lemma cwd_eq : (𝒪).cwd = (𝒪).sc + 1 + 2 ^ Lch P h Li + 2 ^ Lr * 2 ^ Lch P h Li := rfl
lemma ctw_eq : (𝒪).ctw = (𝒪).cwd + 2 ^ Lc * P.kr h := rfl
lemma cax_eq : (𝒪).cax = (𝒪).cwd + 2 ^ Lc * P.kr h + P.kr h := rfl
lemma swd_eq : (𝒪).swd = (𝒪).cwd + 2 ^ Lc * P.kr h + P.kr h + 1 := rfl
lemma sax_eq : (𝒪).sax = (𝒪).swd + 2 ^ Lc * rS l h := rfl
lemma wmu_eq : (𝒪).wmu = (𝒪).swd + 2 ^ Lc * rS l h + 1 := rfl
lemma wsd_eq : (𝒪).wsd = (𝒪).wmu + 2 := rfl
lemma wsc_eq : (𝒪).wsc = (𝒪).wmu + 2 + rS l h := rfl
lemma sup_eq : (𝒪).sup = (𝒪).wmu + 2 + rS l h + Rk.card (SwT l h) := rfl
lemma anG_eq : (𝒪).anG = (𝒪).anS + 5 := rfl
lemma ts_eq : (𝒪).ts = (𝒪).anS + 7 := rfl
lemma cardI_eq : (𝒪).card = (𝒪).ch + Rk.card Scc := rfl
lemma yI_eq : (𝒪).yI = (𝒪).sup + ((P.sp h).M + ((P.sp h).q * (P.sp h).q + ((P.sp h).q +
    ((P.sp h).q + ((P.sp h).q * (P.sp h).q + (P.sp h).q * (P.sp h).q))))) := rfl
lemma bnk_eq : (𝒪).bnk = (𝒪).pks +
    (Hn l h * ((P.sp h).q * (P.sp h).q + ((P.sp h).q + (P.sp h).q)) * P.wid h +
      Hn l h * ((P.sp h).q * (P.sp h).q + ((P.sp h).q + (P.sp h).q)) * P.wid h) := rfl

/-! The offsets of the read-only region. -/

lemma nLab_eq : (𝒪).nLab = Lr + (Lc + Li) := rfl
lemma iC_eq : (𝒪).iC = Lr + (Lc + Li) + 2 ^ Lr := rfl
lemma iG_eq : (𝒪).iG = (𝒪).iC + 2 ^ Lc := rfl
lemma wd_eq : (𝒪).wd = (𝒪).iG + 2 ^ Lr * 2 ^ Li := rfl
lemma tw_eq : (𝒪).tw = (𝒪).wd + 2 ^ Lc * P.kr (h + 1) := rfl
lemma ax_eq : (𝒪).ax = (𝒪).wd + 2 ^ Lc * P.kr (h + 1) + P.kr (h + 1) := rfl
lemma ww1_eq : (𝒪).ww1 = P.wid (h + 1) + P.wid (h + 1) := rfl
lemma wa_eq : (𝒪).wa = (𝒪).md + 1 := rfl
lemma qN_eq : (𝒪).qN = (𝒪).per + 5 := rfl
lemma nod_eq : (𝒪).nod = (𝒪).per + 5 + (hcL l h + 1) := rfl
lemma dat_eq : (𝒪).dat = (𝒪).per + 5 + (hcL l h + 1) +
    ((3 + ((hcL l h + jcL l h) + Rk.card (CWt l h))) + 1) := rfl
lemma eB_eq : (𝒪).eB = (𝒪).li + P.gI h := rfl

/-! #### The blocks of the wires -/

theorem rk_ro (r : RoC Lr Lc Li (P.kr (h + 1))) : (ρ (CallW.ro r)) = Rk.rk r := rfl

theorem rk_li (i : Fin (P.Lin (h + 1))) : (ρ (CallW.li i)) = (𝒪).li + i := by
  show Rk.card (RoC Lr Lc Li (P.kr (h + 1))) + (i : ℕ) = _
  rw [li_eq]

theorem rk_md (i : Fin 2) : (ρ (CallW.md i)) = (𝒪).md + i := by
  show Rk.card (RoC Lr Lc Li (P.kr (h + 1))) + P.Lin (h + 1) + (i : ℕ) = _
  rw [md_eq, li_eq]

theorem rk_per (x : CXh l (h + 1)) : (ρ (CallW.per x)) = (𝒪).per + Rk.rk x := by
  show Rk.card (RoC Lr Lc Li (P.kr (h + 1))) + P.Lin (h + 1) + (2 + (Rk.rk x : ℕ)) = _
  rw [per_eq, md_eq, li_eq]
  omega

theorem rk_rW (i : Fin (P.wid (h + 1) + P.wid (h + 1))) :
    (ρ (rW P h Lr Lc Li Scc i)) = (𝒪).res + i := by
  show Rk.card (RoC Lr Lc Li (P.kr (h + 1))) + P.Lin (h + 1) +
    (2 + (Rk.card (CXh l (h + 1)) + ((i : ℕ) + (P.wid (h + 1) + P.wid (h + 1)) * 0))) = _
  rw [res_eq, per_eq, md_eq, li_eq]
  omega

theorem rk_sN (v : ScN P h Lr Lc Li Scc) : (ρ (sN P h Lr Lc Li Scc v)) = (𝒪).sc + Rk.rk v := by
  show Rk.card (RoC Lr Lc Li (P.kr (h + 1))) + P.Lin (h + 1) + (2 + (Rk.card (CXh l (h + 1)) +
    (1 * (P.wid (h + 1) + P.wid (h + 1)) + (Rk.rk v : ℕ)))) = _
  rw [sc_eq, res_eq, per_eq, md_eq, li_eq]
  omega

theorem rk_scR (v : ScR P h Lc Scc) :
    (ρ (sN P h Lr Lc Li Scc (.inr (.inr (.inr v))))) = (𝒪).cwd + Rk.rk v := by
  rw [rk_sN]
  show (𝒪).sc + (1 + (2 ^ Lch P h Li + (2 ^ Lr * 2 ^ Lch P h Li + (Rk.rk v : ℕ)))) = _
  rw [cwd_eq]
  omega

theorem rk_scW (v : ScW P h Scc) :
    (ρ (sN P h Lr Lc Li Scc (.inr (.inr (.inr (.inr (.inr v))))))) = (𝒪).wmu + Rk.rk v := by
  rw [rk_scR]
  show (𝒪).cwd + ((2 ^ Lc * P.kr h + (P.kr h + 1)) + ((2 ^ Lc * rS l h + 1) + (Rk.rk v : ℕ))) = _
  rw [wmu_eq, swd_eq]
  omega

theorem rk_scL (v : ScL l h Scc) :
    (ρ (sN P h Lr Lc Li Scc (.inr (.inr (.inr (.inr (.inr (.inr (.inr v))))))))) =
      (𝒪).anS + Rk.rk v := by
  rw [rk_scW]
  show (𝒪).wmu + ((2 + (rS l h + Rk.card (SwT l h))) + (Rk.card (SupS P h) + (Rk.rk v : ℕ))) = _
  rw [anS_eq, sup_eq]
  omega

theorem rk_sup (x : SupS P h) : (ρ (sup P h Lr Lc Li Scc x)) = (𝒪).sup + Rk.rk x := by
  rw [sup, rk_scW]
  show (𝒪).wmu + ((2 + (rS l h + Rk.card (SwT l h))) + (Rk.rk x : ℕ)) = _
  rw [sup_eq]
  omega

/-! #### The read-only region, the inner label, the modes and the persistent wires -/

theorem yrR_val (k : Fin Lr) : (yrR k).val = ρ (CallW.ro (RoC.yr k)) := rfl

theorem ycR_val (k : Fin Lc) : (ycR 𝒪 k).val = ρ (CallW.ro (RoC.yc k)) := rfl

theorem yiR_val (k : Fin Li) : (yiR 𝒪 k).val = ρ (CallW.ro (RoC.yi k)) := by
  show (𝒪).LrLc + (k : ℕ) = Lr + (Lc + k)
  have e : (𝒪).LrLc = Lr + Lc := rfl
  omega

/-- The positions of the outer label are its ranks. -/
lemma rk_labO (i : Fin (Lr + Lc + Li)) :
    ((Rk.rk (RoC.labO i : RoC Lr Lc Li (P.kr (h + 1))) : Fin _) : ℕ) = i := by
  induction i using Fin.addCases with
  | left i =>
    induction i using Fin.addCases with
    | left a =>
      simp [RoC.labO, RoC.eLab]
    | right c =>
      simp [RoC.labO, RoC.eLab]
  | right b =>
    simp [RoC.labO, RoC.eLab]
    omega

theorem labOR_val (i : Fin (Lr + Lc + Li)) : (labOR i).val = ρ (CallW.ro (RoC.labO i)) :=
  (rk_labO P h Lr Lc Li i).symm

theorem iRIR_val (a : Bits (Fin Lr)) : (iRIR 𝒪 (Rk.rk a)).val = ρ (iRI P h Lr Lc Li Scc a) :=
  rfl

theorem iCR_val (c : Bits (Fin Lc)) : (iCR 𝒪 (Rk.rk c)).val = ρ (CallW.ro (RoC.iC c)) := by
  show (𝒪).iC + (Rk.rk c : ℕ) = Lr + (Lc + Li) + (2 ^ Lr + (Rk.rk c : ℕ))
  rw [iC_eq]
  omega

theorem iGR_val (p : Bits (Fin Lr) × Bits (Fin Li)) :
    (iGR 𝒪 (Rk.rk p)).val = ρ (CallW.ro (RoC.iG p)) := by
  show (𝒪).iG + (Rk.rk p : ℕ) = Lr + (Lc + Li) + (2 ^ Lr + (2 ^ Lc + (Rk.rk p : ℕ)))
  rw [iG_eq, iC_eq]
  omega

theorem wdIR_val (ck : Bits (Fin Lc) × Fin ((P.sp h).Rb * P.wid h + (P.sp h).Rb * P.wid h + 1)) :
    (wdIR 𝒪 (Rk.rk ck)).val = ρ (wdI P h Lr Lc Li Scc ck) := by
  show (𝒪).wd + (Rk.rk ck : ℕ) =
    Lr + (Lc + Li) + ((2 ^ Lr + (2 ^ Lc + 2 ^ Lr * 2 ^ Li)) + (Rk.rk ck : ℕ))
  rw [wd_eq, iG_eq, iC_eq]
  omega

theorem tgCR_val (k : Fin ((P.sp h).Rb * P.wid h + (P.sp h).Rb * P.wid h)) :
    (tgCR 𝒪 k).val = ρ (tgC P h Lr Lc Li Scc k) := by
  show (𝒪).tw + (k : ℕ) =
    Lr + (Lc + Li) + ((2 ^ Lr + (2 ^ Lc + 2 ^ Lr * 2 ^ Li)) + (2 ^ Lc * P.kr (h + 1) + k))
  rw [tw_eq, wd_eq, iG_eq, iC_eq]
  omega

theorem tgC₀R_val : (tgC₀R 𝒪).val = ρ (tgC₀ P h Lr Lc Li Scc) := by
  show (𝒪).tw + (𝒪).ww1 = Lr + (Lc + Li) + ((2 ^ Lr + (2 ^ Lc + 2 ^ Lr * 2 ^ Li)) +
    (2 ^ Lc * P.kr (h + 1) + (P.wid (h + 1) + P.wid (h + 1))))
  rw [tw_eq, wd_eq, iG_eq, iC_eq, ww1_eq]
  omega

theorem axR_val : (axR 𝒪).val = ρ (CallW.ro RoC.ax) := by
  show (𝒪).ax = Lr + (Lc + Li) + ((2 ^ Lr + (2 ^ Lc + 2 ^ Lr * 2 ^ Li)) +
    (2 ^ Lc * P.kr (h + 1) + (P.kr (h + 1) + 0)))
  rw [ax_eq, wd_eq, iG_eq, iC_eq]
  omega

theorem liR_val (i : Fin (P.Lin (h + 1))) : (liR 𝒪 i).val = ρ (CallW.li i) :=
  (rk_li P h Lr Lc Li Scc i).symm

theorem mdR_val (i : Fin 2) : (mdR 𝒪 i).val = ρ (CallW.md i) :=
  (rk_md P h Lr Lc Li Scc i).symm

theorem waWR_val : (waWR 𝒪).val = ρ (waW P h Lr Lc Li Scc) :=
  (rk_md P h Lr Lc Li Scc 1).symm

theorem perR_val (x : CXh l (h + 1)) : (perR 𝒪 (Rk.rk x)).val = ρ (CallW.per x) :=
  (rk_per P h Lr Lc Li Scc x).symm

/-- **The node's wires** `q4W x`: the identification `eN4` of the node's wires with the persistent
wires preserves the ranks. -/
theorem q4WR_val (x : NW4 (hcL l h) (jcL l h) (CWt l h) (CDt l h)) :
    (q4WR 𝒪 (Rk.rk x)).val = ρ (q4W P h Lr Lc Li Scc x) := by
  rw [q4W, rk_per]
  show (𝒪).per + (Rk.rk x : ℕ) = _
  congr 1
  rcases x with s | (u | (τ | (w | (g | v))))
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · show 4 + (1 + ((hcL l h + 1) + (Rk.card (WN (hcL l h) (jcL l h) (CWt l h)) + (1 +
      (Rk.rk v : ℕ))))) = 4 + (1 + ((hcL l h + 1) + (Rk.card (WN (hcL l h) (jcL l h) (CWt l h)) +
        1))) + (Rk.rk v : ℕ)
    omega

/-- **The node's wires `qI v`** (timestamp, signal, graded data). -/
theorem qIR_val (v : NW (hcL l h) (jcL l h) (CWt l h) (CDt l h)) :
    (qIR 𝒪 (Rk.rk v)).val = ρ (qI P h Lr Lc Li Scc v) := by
  show _ = ρ (q4W P h Lr Lc Li Scc (.inr (.inr v)))
  rw [← q4WR_val]
  show (𝒪).qN + (Rk.rk v : ℕ) = (𝒪).per + (4 + (1 + (Rk.rk v : ℕ)))
  rw [qN_eq]
  omega

theorem rWR_val (i : Fin (P.wid (h + 1) + P.wid (h + 1))) :
    (rWR 𝒪 i).val = ρ (rW P h Lr Lc Li Scc i) :=
  (rk_rW P h Lr Lc Li Scc i).symm

/-! #### The scratch -/

theorem enWR_val : (enWR 𝒪).val = ρ (enW P h Lr Lc Li Scc) := by
  rw [enW, rk_sN]
  rfl

theorem eWR_val (b : Bits (Fin (Lch P h Li))) :
    (eWR 𝒪 (Rk.rk b)).val = ρ (eW' P h Lr Lc Li Scc b) := by
  rw [eW', rk_sN]
  show (𝒪).eE + (Rk.rk b : ℕ) = (𝒪).sc + (1 + (Rk.rk b : ℕ))
  rw [eE_eq]
  omega

theorem gWR_val (p : Bits (Fin Lr) × Bits (Fin (Lch P h Li))) :
    (gWR 𝒪 (Rk.rk p)).val = ρ (gW' P h Lr Lc Li Scc p) := by
  rw [gW', rk_sN]
  show (𝒪).gW + (Rk.rk p : ℕ) = (𝒪).sc + (1 + (2 ^ Lch P h Li + (Rk.rk p : ℕ)))
  rw [gW_eq]
  omega

theorem cwdR_val (ck : Bits (Fin Lc) × Fin (P.kr h)) :
    (cwdR 𝒪 (Rk.rk ck)).val = ρ (cwd P h Lr Lc Li Scc ck) := by
  rw [cwd, rk_scR]
  rfl

theorem ctwR_val (k : Fin (P.kr h)) : (ctwR 𝒪 k).val = ρ (ctw P h Lr Lc Li Scc k) := by
  rw [ctw, rk_scR]
  show (𝒪).ctw + (k : ℕ) = (𝒪).cwd + (2 ^ Lc * P.kr h + (k : ℕ))
  rw [ctw_eq]
  omega

theorem caxR_val : (caxR 𝒪).val = ρ (cax P h Lr Lc Li Scc) := by
  rw [cax, rk_scR]
  show (𝒪).cax = (𝒪).cwd + (2 ^ Lc * P.kr h + (P.kr h + 0))
  rw [cax_eq]
  omega

theorem swdR_val (ck : Bits (Fin Lc) × Fin (rS l h)) :
    (swdR 𝒪 (Rk.rk ck)).val = ρ (swd P h Lr Lc Li Scc ck) := by
  rw [swd, rk_scR]
  show (𝒪).swd + (Rk.rk ck : ℕ) = (𝒪).cwd + ((2 ^ Lc * P.kr h + (P.kr h + 1)) + (Rk.rk ck : ℕ))
  rw [swd_eq]
  omega

theorem saxR_val : (saxR 𝒪).val = ρ (sax P h Lr Lc Li Scc) := by
  rw [sax, rk_scR]
  show (𝒪).sax = (𝒪).cwd + ((2 ^ Lc * P.kr h + (P.kr h + 1)) + (2 ^ Lc * rS l h + 0))
  rw [sax_eq, swd_eq]
  omega

theorem wμR_val (i : Fin 2) : (wμR 𝒪 i).val = ρ (wμ P h Lr Lc Li Scc i) := by
  rw [wμ, rk_scW]
  rfl

theorem wsdR_val (k : Fin (rS l h)) : (wsdR 𝒪 k).val = ρ (wsd P h Lr Lc Li Scc k) := by
  rw [wsd, rk_scW]
  show (𝒪).wsd + (k : ℕ) = (𝒪).wmu + (2 + (k : ℕ))
  rw [wsd_eq]
  omega

theorem wscR_val (x : SwT l h) : (wscR 𝒪 (Rk.rk x)).val = ρ (wsc P h Lr Lc Li Scc x) := by
  rw [wsc, rk_scW]
  show (𝒪).wsc + (Rk.rk x : ℕ) = (𝒪).wmu + (2 + (rS l h + (Rk.rk x : ℕ)))
  rw [wsc_eq]
  omega

theorem supR_val (x : SupS P h) : (supR 𝒪 (Rk.rk x)).val = ρ (sup P h Lr Lc Li Scc x) :=
  (rk_sup P h Lr Lc Li Scc x).symm

theorem anSWR_val (k : Fin 5) : (anSWR 𝒪 k).val = ρ (anSW P h Lr Lc Li Scc k) := by
  rw [anSW, rk_scL]
  rfl

theorem anGWR_val (k : Fin 2) : (anGWR 𝒪 k).val = ρ (anGW P h Lr Lc Li Scc k) := by
  rw [anGW, rk_scL]
  show (𝒪).anG + (k : ℕ) = (𝒪).anS + (5 + (k : ℕ))
  rw [anG_eq]
  omega

theorem tsWR_val (k : TsA l h) : (tsWR 𝒪 (Rk.rk k)).val = ρ (tsW P h Lr Lc Li Scc k) := by
  rw [tsW, rk_scL]
  show (𝒪).ts + (Rk.rk k : ℕ) = (𝒪).anS + ((5 + 2) + (Rk.rk k : ℕ))
  rw [ts_eq]
  omega

theorem pcWR_val (x : PieceR l h) : (pcWR 𝒪 (Rk.rk x)).val = ρ (pcW P h Lr Lc Li Scc x) := by
  rw [pcW, rk_scL]
  show (𝒪).pc + (Rk.rk x : ℕ) = (𝒪).anS + ((5 + 2) + (Rk.card (TsA l h) + (Rk.rk x : ℕ)))
  rw [pc_eq, ts_eq]
  omega

theorem chWR_val (s : Scc) : (chWR 𝒪 (Rk.rk s)).val = ρ (chW P h Lr Lc Li Scc s) := by
  rw [chW, rk_scL]
  show (𝒪).ch + (Rk.rk s : ℕ) = (𝒪).anS + ((5 + 2) + (Rk.card (TsA l h) +
    (Rk.card (PieceR l h) + (Rk.rk s : ℕ))))
  rw [ch_eq, pc_eq, ts_eq]
  omega

/-- **The destination bit `yI c d β`** of the supply. -/
theorem yIR_val (c : Fin (Hn l h)) (d : Fin 3) (β : Fin (P.wid h + P.wid h)) :
    (yIR 𝒪 c d β).val = ρ (yI P h Lr Lc Li Scc c d β) := by
  rw [yI, rk_sup]
  show (𝒪).yI + (((β : ℕ) + (𝒪).ww * d) + (𝒪).ww3 * c) = (𝒪).sup + ((P.sp h).M +
    ((P.sp h).q * (P.sp h).q + ((P.sp h).q + ((P.sp h).q + ((P.sp h).q * (P.sp h).q +
      ((P.sp h).q * (P.sp h).q + (((β : ℕ) + (P.wid h + P.wid h) * d) +
        3 * (P.wid h + P.wid h) * c)))))))
  rw [yI_eq]
  have e1 : (𝒪).ww = P.wid h + P.wid h := rfl
  have e2 : (𝒪).ww3 = 3 * (P.wid h + P.wid h) := rfl
  rw [e1, e2]
  omega

/-- **The data register of the packed consumption `oI k`**: the left bank, then the right bank,
both word-major, on the bank's scratch of the supply. -/
theorem oIR_val (k : Fin ((P.sp h).Rb * P.wid h + (P.sp h).Rb * P.wid h)) :
    (oIR 𝒪 k).val = ρ (oI P h Lr Lc Li Scc k) := by
  have hp : ∀ p : Fin ((P.sp h).Rb * P.wid h),
      ((Rk.rk (finProdFinEquiv.symm p : Fin (P.sp h).Rb × Fin (P.wid h)) : Fin _) : ℕ) = p := by
    intro p
    show ((finProdFinEquiv (finProdFinEquiv.symm p) : Fin _) : ℕ) = p
    rw [Equiv.apply_symm_apply]
  induction k using Fin.addCases with
  | left p =>
    rw [oI, BatchW.bankReg, Fin.append_left]
    show _ = ρ (sup P h Lr Lc Li Scc (.inr (.inr (.inr (.inr (.inl (finProdFinEquiv.symm p)))))))
    rw [rk_sup]
    show (𝒪).bnk + (p : ℕ) = (𝒪).sup + ((P.sp h).M +
      (Rk.card (RegR (P.sp h).q (Hn l h) (P.wid h)) +
        (Hn l h * ((P.sp h).q * (P.sp h).q + ((P.sp h).q + (P.sp h).q)) * P.wid h +
          (Hn l h * ((P.sp h).q * (P.sp h).q + ((P.sp h).q + (P.sp h).q)) * P.wid h +
            ((Rk.rk (finProdFinEquiv.symm p : Fin (P.sp h).Rb × Fin (P.wid h)) : Fin _) : ℕ)))))
    rw [hp, bnk_eq, pks_eq]
    omega
  | right p =>
    rw [oI, BatchW.bankReg, Fin.append_right]
    show _ = ρ (sup P h Lr Lc Li Scc
      (.inr (.inr (.inr (.inr (.inr (.inl (finProdFinEquiv.symm p))))))))
    rw [rk_sup]
    show (𝒪).bnk + ((P.sp h).Rb * P.wid h + (p : ℕ)) = (𝒪).sup + ((P.sp h).M +
      (Rk.card (RegR (P.sp h).q (Hn l h) (P.wid h)) +
        (Hn l h * ((P.sp h).q * (P.sp h).q + ((P.sp h).q + (P.sp h).q)) * P.wid h +
          (Hn l h * ((P.sp h).q * (P.sp h).q + ((P.sp h).q + (P.sp h).q)) * P.wid h +
            ((P.sp h).Rb * P.wid h +
              ((Rk.rk (finProdFinEquiv.symm p : Fin (P.sp h).Rb × Fin (P.wid h)) : Fin _) :
                ℕ))))))
    rw [hp, bnk_eq, pks_eq]
    omega

/-! #### The supply's placement and layout -/

lemma nLabSup_eq : (𝒪).nLabSup = Lr + (Lc + Li) + Rk.card (SupS P h) := by
  have e := anS_eq P h Lr Lc Li Scc
  simp only [IWO.ofN, IWO.ofP, IWN.of, PlN.of] at e ⊢
  omega

lemma nLabSupR_eq : (𝒪).nLabSupR = (𝒪).nLabSup + (P.wid (h + 1) + P.wid (h + 1)) := rfl

/-- **The placement of the packed supply's registers on ranks.** -/
theorem supPlR_val (x : 𝒰) :
    (supPlR 𝒪 (Rk.rk x)).val = ρ (supPl P h Lr Lc Li Scc x) := by
  have hS := nLabSup_eq P h Lr Lc Li Scc
  have hR : (𝒪).nLabSupR = (𝒪).nLabSup + ((P.sp h).Rb * P.wid h + (P.sp h).Rb * P.wid h) := rfl
  have hN : (𝒪).nLab = Lr + (Lc + Li) := rfl
  have hC : Rk.card (SupS P h) = (P.sp h).M + (Rk.card (RegR (P.sp h).q (Hn l h) (P.wid h)) +
      Rk.card (PkS (P.sp h).q (Hn l h) (P.wid h) (P.sp h).Rb
        (BatchW.ancN (P.sp h).rt.k (P.sp h).Rb))) := rfl
  rcases x with ((i | x) | (s | (r | (j | j))))
  · induction i using Fin.addCases with
    | left i =>
      have e : ((Rk.rk (.inl (.inl (Fin.castAdd _ i)) : 𝒰) : Fin _) : ℕ) = i := rfl
      have hi := i.isLt
      rw [e, supPlR_lab _ (by omega), supPl_lab, rk_ro, rk_labO]
    | right a =>
      have e : ((Rk.rk (.inl (.inl (Fin.natAdd _ a)) : 𝒰) : Fin _) : ℕ) = Lr + Lc + Li + a := rfl
      have ha := a.isLt
      rw [e, supPlR_sup _ (by omega) (by omega), supPl_ind, rk_sup]
      show _ = (𝒪).sup + (a : ℕ)
      omega
  · have e : ((Rk.rk (.inl (.inr x) : 𝒰) : Fin _) : ℕ) = Lr + Lc + Li + (P.sp h).M + Rk.rk x := rfl
    have hx : (Rk.rk x : ℕ) < Rk.card (RegR (P.sp h).q (Hn l h) (P.wid h)) := (Rk.rk x).isLt
    rw [e, supPlR_sup _ (by omega) (by omega)]
    show _ = ρ (sup P h Lr Lc Li Scc (.inr (.inl x)))
    rw [rk_sup]
    show _ = (𝒪).sup + ((P.sp h).M + (Rk.rk x : ℕ))
    omega
  · have e : ((Rk.rk (.inr (.inl s) : 𝒰) : Fin _) : ℕ) = Lr + Lc + Li + (P.sp h).M +
          Rk.card (RegR (P.sp h).q (Hn l h) (P.wid h)) + Rk.rk s := rfl
    have hs : (Rk.rk s : ℕ) < Rk.card (PkS (P.sp h).q (Hn l h) (P.wid h) (P.sp h).Rb
        (BatchW.ancN (P.sp h).rt.k (P.sp h).Rb)) := (Rk.rk s).isLt
    rw [e, supPlR_sup _ (by omega) (by omega)]
    show _ = ρ (sup P h Lr Lc Li Scc (.inr (.inr s)))
    rw [rk_sup]
    show _ = (𝒪).sup + ((P.sp h).M + (Rk.card (RegR (P.sp h).q (Hn l h) (P.wid h)) +
      (Rk.rk s : ℕ)))
    omega
  · have e : ((Rk.rk (.inr (.inr (.inl r)) : 𝒰) : Fin _) : ℕ) = Lr + Lc + Li + (P.sp h).M +
          Rk.card (RegR (P.sp h).q (Hn l h) (P.wid h)) + (Rk.card (PkS (P.sp h).q (Hn l h)
            (P.wid h) (P.sp h).Rb (BatchW.ancN (P.sp h).rt.k (P.sp h).Rb)) + r) := rfl
    have hr := r.isLt
    rw [e, supPlR_res _ (by omega) (by omega) (by omega)]
    show _ = ρ (rW P h Lr Lc Li Scc r)
    rw [rk_rW]
    omega
  · have e : ((Rk.rk (.inr (.inr (.inr (.inl j))) : 𝒰) : Fin _) : ℕ) = Lr + Lc + Li + (P.sp h).M +
          Rk.card (RegR (P.sp h).q (Hn l h) (P.wid h)) + (Rk.card (PkS (P.sp h).q (Hn l h)
            (P.wid h) (P.sp h).Rb (BatchW.ancN (P.sp h).rt.k (P.sp h).Rb)) +
              (((P.sp h).Rb * P.wid h + (P.sp h).Rb * P.wid h) + j)) := rfl
    rw [e, supPlR_li _ (by omega) (by omega) (by omega)]
    show _ = ρ (CallW.li (Fin.castAdd (P.kI h) j))
    rw [rk_li]
    show _ = (𝒪).li + (j : ℕ)
    omega
  · have e : ((Rk.rk (.inr (.inr (.inr (.inr j))) : 𝒰) : Fin _) : ℕ) = Lr + Lc + Li + (P.sp h).M +
          Rk.card (RegR (P.sp h).q (Hn l h) (P.wid h)) + (Rk.card (PkS (P.sp h).q (Hn l h)
            (P.wid h) (P.sp h).Rb (BatchW.ancN (P.sp h).rt.k (P.sp h).Rb)) +
              (((P.sp h).Rb * P.wid h + (P.sp h).Rb * P.wid h) + (P.gI h + j))) := rfl
    rw [e, supPlR_li _ (by omega) (by omega) (by omega)]
    show _ = ρ (CallW.li (Fin.natAdd (P.gI h) j))
    rw [rk_li]
    show _ = (𝒪).li + (P.gI h + (j : ℕ))
    omega

/-- **The supply's registers** `(ulay …).W.e` on the ranks of `Reg (Lr + Lc + Li + M) q H w`. -/
theorem ulayER_val (x : Reg (Lr + Lc + Li + (P.sp h).M) (P.sp h).q (Hn l h) (P.wid h)) :
    (ulayER 𝒪 (Rk.rk x)).val = ρ ((ulay P h Lr Lc Li Scc).W.e x) :=
  supPlR_val P h Lr Lc Li Scc (.inl x)

/-- The bank's scratch of the supply's layout, `(ulay …).f`. -/
theorem ulayFR_val (s : PkS (P.sp h).q (Hn l h) (P.wid h) (P.sp h).Rb
    (BatchW.ancN (P.sp h).rt.k (P.sp h).Rb)) :
    (ulayFR 𝒪 (Rk.rk s)).val = ρ ((ulay P h Lr Lc Li Scc).f s) := by
  show _ = ρ (sup P h Lr Lc Li Scc (.inr (.inr s)))
  rw [rk_sup]
  show (𝒪).pks + (Rk.rk s : ℕ) = (𝒪).sup + ((P.sp h).M +
    (Rk.card (RegR (P.sp h).q (Hn l h) (P.wid h)) + (Rk.rk s : ℕ)))
  rw [pks_eq]
  omega

/-- The parent register of the supply's layout, `(ulay …).r`: the resource register. -/
theorem ulayRR_val (i : Fin ((P.sp h).Rb * P.wid h + (P.sp h).Rb * P.wid h)) :
    (rWR 𝒪 i).val = ρ ((ulay P h Lr Lc Li Scc).r i) :=
  rWR_val P h Lr Lc Li Scc i

/-- The binary group register of the supply's layout, `(ulay …).gB`. -/
theorem ulayGBR_val (j : Fin (P.gI h)) : (ulayGBR 𝒪 j).val = ρ ((ulay P h Lr Lc Li Scc).gB j) := by
  show _ = ρ (CallW.li (Fin.castAdd (P.kI h) j))
  rw [rk_li]
  rfl

/-- The binary entry register of the supply's layout, `(ulay …).eB`. -/
theorem ulayEBR_val (j : Fin (P.kI h)) : (ulayEBR 𝒪 j).val = ρ ((ulay P h Lr Lc Li Scc).eB j) := by
  show _ = ρ (CallW.li (Fin.natAdd (P.gI h) j))
  rw [rk_li]
  show (𝒪).eB + (j : ℕ) = (𝒪).li + (P.gI h + (j : ℕ))
  rw [eB_eq]
  omega

/-- The destination pairs of the supply's layout, `(ulay …).W.yW`. -/
theorem ulayYWR_val (c : Fin (Hn l h)) (d : Fin 3) (β : Fin (P.wid h + P.wid h)) :
    (yIR 𝒪 c d β).val = ρ ((ulay P h Lr Lc Li Scc).W.yW c d β) :=
  yIR_val P h Lr Lc Li Scc c d β

/-! #### The outer label of the child calls -/

/-- **The internal label bits of the child calls** `yiCh`. -/
theorem yiChR_val (k : Fin (Lch P h Li)) : (yiChR 𝒪 k).val = ρ (yiCh P h Lr Lc Li Scc k) := by
  have hL : (𝒪).Li = Li := rfl
  have hLL : (𝒪).LiLin = Li + P.Lin (h + 1) := rfl
  induction k using Fin.addCases with
  | left k =>
    induction k using Fin.addCases with
    | left a =>
      have ha := a.isLt
      rw [yiChR_int _ (by simp only [Fin.val_castAdd]; omega)]
      simp only [yiCh, Fin.addCases_left, Fin.val_castAdd]
      rw [← yiR_val]
      rfl
    | right b =>
      have hb := b.isLt
      rw [yiChR_inn _ (by simp only [Fin.val_castAdd, Fin.val_natAdd]; omega)
        (by simp only [Fin.val_castAdd, Fin.val_natAdd]; omega)]
      simp only [yiCh, Fin.addCases_left, Fin.addCases_right, Fin.val_castAdd, Fin.val_natAdd]
      rw [rk_li]
      omega
  | right u =>
    have hu : (u : ℕ) = 0 := by omega
    rw [yiChR_dir _ (by simp only [Fin.val_natAdd]; omega) (by simp only [Fin.val_natAdd]; omega)]
    simp only [yiCh, Fin.addCases_right]
    exact waWR_val P h Lr Lc Li Scc

/-- **The outer label of the child calls** `chLab`: row, column, then `yiCh`. -/
theorem chLabR_val (k : Fin (Lr + Lc + Lch P h Li)) :
    (chLabR 𝒪 k).val = ρ (chLab P h Lr Lc Li Scc k) := by
  have hRC : (𝒪).LrLc = Lr + Lc := rfl
  induction k using Fin.addCases with
  | left k =>
    have hk := k.isLt
    rw [chLabR_rc _ (by simp only [Fin.val_castAdd]; omega)]
    induction k using Fin.addCases with
    | left a =>
      simp only [chLab, Fin.append_left, Fin.val_castAdd]
      rfl
    | right c =>
      simp only [chLab, Fin.append_left, Fin.append_right, Fin.val_castAdd, Fin.val_natAdd]
      rfl
  | right m =>
    rw [chLabR_int _ (by simp only [Fin.val_natAdd]; omega)]
    simp only [chLab, Fin.append_right, Fin.val_natAdd]
    rw [show Lr + Lc + (m : ℕ) - (𝒪).LrLc = m by omega, ← yiChR_val]

/-! #### The node layout and the word layout -/

theorem nlI_q4R_val (x : NW4 (hcL l h) (jcL l h) (CWt l h) (CDt l h)) :
    (q4WR 𝒪 (Rk.rk x)).val = ρ ((nlI P h Lr Lc Li Scc).q4 x) :=
  q4WR_val P h Lr Lc Li Scc x

theorem nlI_waR_val : (waWR 𝒪).val = ρ ((nlI P h Lr Lc Li Scc).wa) :=
  waWR_val P h Lr Lc Li Scc

theorem nlI_weR_val : (enWR 𝒪).val = ρ ((nlI P h Lr Lc Li Scc).we) :=
  enWR_val P h Lr Lc Li Scc

theorem nlI_anSR_val (k : Fin 5) : (anSWR 𝒪 k).val = ρ ((nlI P h Lr Lc Li Scc).anS k) :=
  anSWR_val P h Lr Lc Li Scc k

theorem nlI_anGR_val (k : Fin 2) : (anGWR 𝒪 k).val = ρ ((nlI P h Lr Lc Li Scc).anG k) :=
  anGWR_val P h Lr Lc Li Scc k

/-- **The relabelling `eWI` of the qubits of Lemma 5.2 preserves the ranks**: `eU` and `eD` are
the inverses of the explicit rankings of the block wires and of the child data wires, and the
block wires have `hcL l h + jcL l h = uB l h` ranks. -/
lemma rk_eWI (hl : 4095 ≤ l) (hh : h ≤ Depth.kk l) (x : Fin (uB l h) ⊕ Fin (bB l h)) :
    ((Rk.rk (eWI hl h hh x) : Fin _) : ℕ) = Rk.rk x := by
  rcases x with i | i
  · exact rk_eqvOfCard_symm _ i
  · show hcL l h + jcL l h + ((Rk.rk (eD hl (Nat.lt_succ_of_le hh).le i) : Fin _) : ℕ) = uB l h + i
    rw [show ((Rk.rk (eD hl (Nat.lt_succ_of_le hh).le i) : Fin _) : ℕ) = i from
      rk_eqvOfCard_symm _ i, hc_add_jc hl h]

/-- **The node's data wires of the word layout** `(wLay …).dat` on the ranks of
`Fin (uB l h) ⊕ Fin (bB l h)`. -/
theorem wLay_datR_val (hl : 4095 ≤ l) (hh : h ≤ Depth.kk l) (x : Fin (uB l h) ⊕ Fin (bB l h)) :
    (datR 𝒪 (Rk.rk x)).val = ρ ((wLay P hl h hh Lr Lc Li Scc).dat x) := by
  show _ = ρ (q4W P h Lr Lc Li Scc (.inr (.inr (dN (eWI hl h hh x)))))
  rw [← q4WR_val]
  show (𝒪).dat + (Rk.rk x : ℕ) = (𝒪).per + (4 + (1 + ((hcL l h + 1) +
    ((2 + (1 + ((hcL l h + jcL l h) + Rk.card (CWt l h)))) +
      (1 + ((Rk.rk (eWI hl h hh x) : Fin _) : ℕ))))))
  rw [dat_eq, rk_eWI]
  omega

theorem wLay_μR_val (hl : 4095 ≤ l) (hh : h ≤ Depth.kk l) (i : Fin 2) :
    (wμR 𝒪 i).val = ρ ((wLay P hl h hh Lr Lc Li Scc).μ i) :=
  wμR_val P h Lr Lc Li Scc i

theorem wLay_sdR_val (hl : 4095 ≤ l) (hh : h ≤ Depth.kk l) (k : Fin (rS l h)) :
    (wsdR 𝒪 k).val = ρ ((wLay P hl h hh Lr Lc Li Scc).sd k) :=
  wsdR_val P h Lr Lc Li Scc k

theorem wLay_scR_val (hl : 4095 ≤ l) (hh : h ≤ Depth.kk l) (x : SwT l h) :
    (wscR 𝒪 (Rk.rk x)).val = ρ ((wLay P hl h hh Lr Lc Li Scc).sc x) :=
  wscR_val P h Lr Lc Li Scc x

theorem wLay_weR_val (hl : 4095 ≤ l) (hh : h ≤ Depth.kk l) :
    (enWR 𝒪).val = ρ ((wLay P hl h hh Lr Lc Li Scc).we) :=
  enWR_val P h Lr Lc Li Scc

end Val

/-! ### The offsets increase -/

section Chain

variable (N : IWN)

local notation "𝒬" => IWO.ofN N

lemma card_le_sz : (𝒬).card ≤ N.sz := Nat.le_add_right _ _

lemma le_ch : (𝒬).ch + N.nSc ≤ (𝒬).card := le_rfl
lemma le_pc : (𝒬).pc + N.pl.nPc ≤ (𝒬).card := (Nat.le_add_right _ _).trans (le_ch N)
lemma le_ts : (𝒬).ts + N.pl.nTs ≤ (𝒬).card := (Nat.le_add_right _ _).trans (le_pc N)
lemma le_anS : (𝒬).anS + 7 ≤ (𝒬).card := (Nat.le_add_right _ _).trans (le_ts N)
lemma le_bnk : (𝒬).bnk + N.pl.nB ≤ (𝒬).card := (Nat.le_add_right _ _).trans (le_anS N)
lemma le_pks : (𝒬).pks + (N.pl.nEw + N.pl.nEw) ≤ (𝒬).card :=
  (Nat.le_add_right _ _).trans (le_bnk N)
lemma le_yI : (𝒬).yI + N.pl.nY ≤ (𝒬).card := (Nat.le_add_right _ _).trans (le_pks N)
lemma le_sup : (𝒬).sup + (N.pl.M + N.pl.nR5) ≤ (𝒬).card := (Nat.le_add_right _ _).trans (le_yI N)
lemma le_wsc : (𝒬).wsc + N.pl.nSw ≤ (𝒬).card := (Nat.le_add_right _ _).trans (le_sup N)
lemma le_wsd : (𝒬).wsd + N.pl.nrS ≤ (𝒬).card := (Nat.le_add_right _ _).trans (le_wsc N)
lemma le_wmu : (𝒬).wmu + 2 ≤ (𝒬).card := (Nat.le_add_right _ _).trans (le_wsd N)
lemma le_sax : (𝒬).sax + 1 ≤ (𝒬).card := (Nat.le_add_right _ _).trans (le_wmu N)
lemma le_swd : (𝒬).swd + 2 ^ N.Lc * N.pl.nrS ≤ (𝒬).card :=
  (Nat.le_add_right _ _).trans (le_sax N)
lemma le_cax : (𝒬).cax + 1 ≤ (𝒬).card := (Nat.le_add_right _ _).trans (le_swd N)
lemma le_ctw : (𝒬).ctw + (N.pl.w + N.pl.w + 1) ≤ (𝒬).card :=
  (Nat.le_add_right _ _).trans (le_cax N)
lemma le_cwd : (𝒬).cwd + 2 ^ N.Lc * (N.pl.w + N.pl.w + 1) ≤ (𝒬).card :=
  (Nat.le_add_right _ _).trans (le_ctw N)
lemma le_gW : (𝒬).gW + 2 ^ N.Lr * 2 ^ (N.Li + (N.pl.g + N.pl.k) + 1) ≤ (𝒬).card :=
  (Nat.le_add_right _ _).trans (le_cwd N)
lemma le_eE : (𝒬).eE + 2 ^ (N.Li + (N.pl.g + N.pl.k) + 1) ≤ (𝒬).card :=
  (Nat.le_add_right _ _).trans (le_gW N)
lemma le_sc : (𝒬).sc + 1 ≤ (𝒬).card := (Nat.le_add_right _ _).trans (le_eE N)
lemma le_res : (𝒬).res + (N.pl.Rb * N.pl.w + N.pl.Rb * N.pl.w) ≤ (𝒬).card :=
  (Nat.le_add_right _ _).trans (le_sc N)
lemma le_dat : (𝒬).dat + ((N.pl.hc + N.pl.jc) + N.pl.nCD) ≤ (𝒬).card :=
  (Nat.le_add_right _ _).trans (le_res N)
lemma le_nod : (𝒬).nod + (N.pl.nWN + 1) ≤ (𝒬).card := (Nat.le_add_right _ _).trans (le_dat N)
lemma le_qN : (𝒬).qN + (N.pl.hc + 1) ≤ (𝒬).card := (Nat.le_add_right _ _).trans (le_nod N)
lemma le_per : (𝒬).per + 5 ≤ (𝒬).card := (Nat.le_add_right _ _).trans (le_qN N)
lemma le_md : (𝒬).md + 2 ≤ (𝒬).card := (Nat.le_add_right _ _).trans (le_per N)
lemma le_li : (𝒬).li + (N.pl.g + N.pl.k) ≤ (𝒬).card := (Nat.le_add_right _ _).trans (le_md N)
lemma le_ax : (𝒬).ax + 1 ≤ (𝒬).card := (Nat.le_add_right _ _).trans (le_li N)
lemma le_tw : (𝒬).tw + (N.pl.Rb * N.pl.w + N.pl.Rb * N.pl.w + 1) ≤ (𝒬).card :=
  (Nat.le_add_right _ _).trans (le_ax N)
lemma le_wd : (𝒬).wd + 2 ^ N.Lc * (N.pl.Rb * N.pl.w + N.pl.Rb * N.pl.w + 1) ≤ (𝒬).card :=
  (Nat.le_add_right _ _).trans (le_tw N)
lemma le_iG : (𝒬).iG + 2 ^ N.Lr * 2 ^ N.Li ≤ (𝒬).card := (Nat.le_add_right _ _).trans (le_wd N)
lemma le_iC : (𝒬).iC + 2 ^ N.Lc ≤ (𝒬).card := (Nat.le_add_right _ _).trans (le_iG N)
lemma le_nLab : (𝒬).nLab + 2 ^ N.Lr ≤ (𝒬).card := (Nat.le_add_right _ _).trans (le_iC N)

/-- The supply's registers in the scratch: the block `SupS`. -/
lemma le_supS : (𝒬).sup + N.pl.nSup ≤ (𝒬).card := by
  have h := le_anS N
  have e : (𝒬).anS = (𝒬).sup + (N.pl.M + N.pl.nR5) + N.pl.nY + (N.pl.nEw + N.pl.nEw) + N.pl.nB :=
    rfl
  have e' : N.pl.nSup = N.pl.M + ((N.pl.nR5 + N.pl.nY) + (N.pl.nEw + (N.pl.nEw + N.pl.nB))) := rfl
  omega

/-- The persistent wires: the block `CXh l (h + 1)`. -/
lemma le_perCX : (𝒬).per + N.pl.nCX ≤ (𝒬).card := by
  have h := le_dat N
  have e : (𝒬).dat = (𝒬).per + 5 + (N.pl.hc + 1) + (N.pl.nWN + 1) := rfl
  have e' : N.pl.nCX =
      4 + (1 + ((N.pl.hc + 1) + (N.pl.nWN + 1))) + ((N.pl.hc + N.pl.jc) + N.pl.nCD) := rfl
  omega

/-- The node's wires: the block `NW`. -/
lemma le_qNW : (𝒬).qN + N.pl.nNW ≤ (𝒬).card := by
  have h := le_dat N
  have e : (𝒬).dat = (𝒬).qN + (N.pl.hc + 1) + (N.pl.nWN + 1) := rfl
  have e' : N.pl.nNW = (N.pl.hc + 1) + (N.pl.nWN + (1 + ((N.pl.hc + N.pl.jc) + N.pl.nCD))) := rfl
  omega

/-- The thresholds of the supply's placement, the label of the colour circuits and the read-only
region of the colour circuits lie below the number of wires. -/
lemma le_thr : (𝒬).nLabSupR ≤ (𝒬).card ∧ (𝒬).nRoV ≤ (𝒬).card := by
  have p1 := Nat.two_pow_pos N.Lr
  have p2 := Nat.two_pow_pos N.Lc
  have p3 := Nat.two_pow_pos (N.Li + (N.pl.g + N.pl.k) + 1)
  have h1 := le_anS N
  have e0 : (𝒬).anS = (𝒬).sup + (N.pl.M + N.pl.nR5) + N.pl.nY + (N.pl.nEw + N.pl.nEw) +
      N.pl.nB := rfl
  have e1 : (𝒬).nLabSupR = (𝒬).nLab + ((𝒬).anS - (𝒬).sup) +
      (N.pl.Rb * N.pl.w + N.pl.Rb * N.pl.w) := rfl
  have e2 : (𝒬).sup = (𝒬).sc + 1 + 2 ^ (N.Li + (N.pl.g + N.pl.k) + 1) +
      2 ^ N.Lr * 2 ^ (N.Li + (N.pl.g + N.pl.k) + 1) + 2 ^ N.Lc * (N.pl.w + N.pl.w + 1) +
      (N.pl.w + N.pl.w + 1) + 1 + 2 ^ N.Lc * N.pl.nrS + 1 + 2 + N.pl.nrS + N.pl.nSw := rfl
  have e3 : (𝒬).sc = (𝒬).nLab + 2 ^ N.Lr + 2 ^ N.Lc + 2 ^ N.Lr * 2 ^ N.Li +
      2 ^ N.Lc * (N.pl.Rb * N.pl.w + N.pl.Rb * N.pl.w + 1) +
      (N.pl.Rb * N.pl.w + N.pl.Rb * N.pl.w + 1) + 1 + (N.pl.g + N.pl.k) + 2 + 5 +
      (N.pl.hc + 1) + (N.pl.nWN + 1) + ((N.pl.hc + N.pl.jc) + N.pl.nCD) +
      (N.pl.Rb * N.pl.w + N.pl.Rb * N.pl.w) := rfl
  have e4 : (𝒬).nRoV = N.Lr + (N.Lc + (N.Li + (N.pl.g + N.pl.k))) + (2 ^ N.Lr + 2 ^ N.Lc) +
      2 ^ N.Lr * 2 ^ (N.Li + (N.pl.g + N.pl.k) + 1) + 2 ^ N.Lc * (N.pl.w + N.pl.w + 1) +
      (N.pl.w + N.pl.w + 1) + 1 := rfl
  have e5 : (𝒬).nLab = N.Lr + (N.Lc + N.Li) := rfl
  constructor <;> omega

/-- An invocation has at least `31` wires (the shared registers of the colour slots). -/
lemma card_ge : 31 ≤ (𝒬).card := by
  have h := le_pc N
  have e : N.pl.nPc = 2 + (29 + ((1 + 2 * N.pl.hc) + (1 + N.pl.nWN))) := rfl
  omega

end Chain

/-! ### Cost lemmas -/

section Cost

variable {Z : ℕ} {N : IWN} {O : IWO}

/-- A counted sum of two numbers below `2^Z` costs at most `cB Z`. -/
lemma addN_cost_le {a b : ℕ} (h : a + b < 2 ^ Z) : (addN a b).cost ≤ cB Z :=
  cN_le_cB (by omega) (by omega)

@[simp] lemma yrR_cost (k : ℕ) : (yrR k).cost = 0 := rfl
@[simp] lemma labOR_cost (i : ℕ) : (labOR i).cost = 0 := rfl
@[simp] lemma axR_cost : (axR O).cost = 0 := rfl
@[simp] lemma waWR_cost : (waWR O).cost = 0 := rfl
@[simp] lemma enWR_cost : (enWR O).cost = 0 := rfl
@[simp] lemma caxR_cost : (caxR O).cost = 0 := rfl
@[simp] lemma saxR_cost : (saxR O).cost = 0 := rfl

theorem ycR_cost_le (hO : O = IWO.ofN N) (hP : N.sz < 2 ^ Z) (k : ℕ) (hk : k < N.Lc) :
    (ycR O k).cost ≤ cB Z := by
  have p0 := Nat.two_pow_pos N.Lr
  have h1 := le_nLab N
  have h2 := card_le_sz N
  have e : (IWO.ofN N).nLab = N.Lr + (N.Lc + N.Li) := rfl
  have e' : O.Lr = N.Lr := by rw [hO]; rfl
  rw [← hO] at h1 h2 e
  exact addN_cost_le (by omega)

theorem yiR_cost_le (hO : O = IWO.ofN N) (hP : N.sz < 2 ^ Z) (k : ℕ) (hk : k < N.Li) :
    (yiR O k).cost ≤ cB Z := by
  have p0 := Nat.two_pow_pos N.Lr
  have h1 := le_nLab N
  have h2 := card_le_sz N
  have e : (IWO.ofN N).nLab = N.Lr + (N.Lc + N.Li) := rfl
  have e' : O.LrLc = N.Lr + N.Lc := by rw [hO]; rfl
  rw [← hO] at h1 h2 e
  exact addN_cost_le (by omega)

theorem iRIR_cost_le (hO : O = IWO.ofN N) (hP : N.sz < 2 ^ Z) (a : ℕ) (ha : a < 2 ^ N.Lr) :
    (iRIR O a).cost ≤ cB Z := by
  have h1 := le_nLab N
  have h2 := card_le_sz N
  rw [← hO] at h1 h2
  exact addN_cost_le (by omega)

theorem iCR_cost_le (hO : O = IWO.ofN N) (hP : N.sz < 2 ^ Z) (c : ℕ) (hc : c < 2 ^ N.Lc) :
    (iCR O c).cost ≤ cB Z := by
  have h1 := le_iC N
  have h2 := card_le_sz N
  rw [← hO] at h1 h2
  exact addN_cost_le (by omega)

theorem iGR_cost_le (hO : O = IWO.ofN N) (hP : N.sz < 2 ^ Z) (p : ℕ)
    (hp : p < 2 ^ N.Lr * 2 ^ N.Li) : (iGR O p).cost ≤ cB Z := by
  have h1 := le_iG N
  have h2 := card_le_sz N
  rw [← hO] at h1 h2
  exact addN_cost_le (by omega)

theorem wdIR_cost_le (hO : O = IWO.ofN N) (hP : N.sz < 2 ^ Z) (ck : ℕ)
    (hck : ck < 2 ^ N.Lc * (N.pl.Rb * N.pl.w + N.pl.Rb * N.pl.w + 1)) :
    (wdIR O ck).cost ≤ cB Z := by
  have h1 := le_wd N
  have h2 := card_le_sz N
  rw [← hO] at h1 h2
  exact addN_cost_le (by omega)

theorem tgCR_cost_le (hO : O = IWO.ofN N) (hP : N.sz < 2 ^ Z) (k : ℕ)
    (hk : k < N.pl.Rb * N.pl.w + N.pl.Rb * N.pl.w + 1) : (tgCR O k).cost ≤ cB Z := by
  have h1 := le_tw N
  have h2 := card_le_sz N
  rw [← hO] at h1 h2
  exact addN_cost_le (by omega)

theorem tgC₀R_cost_le (hO : O = IWO.ofN N) (hP : N.sz < 2 ^ Z) : (tgC₀R O).cost ≤ cB Z := by
  have h1 := le_tw N
  have h2 := card_le_sz N
  have e : O.ww1 = N.pl.Rb * N.pl.w + N.pl.Rb * N.pl.w := by rw [hO]; rfl
  rw [← hO] at h1 h2
  exact addN_cost_le (by omega)

theorem liR_cost_le (hO : O = IWO.ofN N) (hP : N.sz < 2 ^ Z) (i : ℕ)
    (hi : i < N.pl.g + N.pl.k) : (liR O i).cost ≤ cB Z := by
  have h1 := le_li N
  have h2 := card_le_sz N
  rw [← hO] at h1 h2
  exact addN_cost_le (by omega)

theorem mdR_cost_le (hO : O = IWO.ofN N) (hP : N.sz < 2 ^ Z) (i : ℕ) (hi : i < 2) :
    (mdR O i).cost ≤ cB Z := by
  have h1 := le_md N
  have h2 := card_le_sz N
  rw [← hO] at h1 h2
  exact addN_cost_le (by omega)

theorem perR_cost_le (hO : O = IWO.ofN N) (hP : N.sz < 2 ^ Z) (x : ℕ) (hx : x < N.pl.nCX) :
    (perR O x).cost ≤ cB Z := by
  have h1 := le_perCX N
  have h2 := card_le_sz N
  rw [← hO] at h1 h2
  exact addN_cost_le (by omega)

theorem q4WR_cost_le (hO : O = IWO.ofN N) (hP : N.sz < 2 ^ Z) (x : ℕ) (hx : x < N.pl.nCX) :
    (q4WR O x).cost ≤ cB Z :=
  perR_cost_le hO hP x hx

theorem qIR_cost_le (hO : O = IWO.ofN N) (hP : N.sz < 2 ^ Z) (v : ℕ) (hv : v < N.pl.nNW) :
    (qIR O v).cost ≤ cB Z := by
  have h1 := le_qNW N
  have h2 := card_le_sz N
  rw [← hO] at h1 h2
  exact addN_cost_le (by omega)

theorem rWR_cost_le (hO : O = IWO.ofN N) (hP : N.sz < 2 ^ Z) (i : ℕ)
    (hi : i < N.pl.Rb * N.pl.w + N.pl.Rb * N.pl.w) : (rWR O i).cost ≤ cB Z := by
  have h1 := le_res N
  have h2 := card_le_sz N
  rw [← hO] at h1 h2
  exact addN_cost_le (by omega)

theorem eWR_cost_le (hO : O = IWO.ofN N) (hP : N.sz < 2 ^ Z) (b : ℕ)
    (hb : b < 2 ^ (N.Li + (N.pl.g + N.pl.k) + 1)) : (eWR O b).cost ≤ cB Z := by
  have h1 := le_eE N
  have h2 := card_le_sz N
  rw [← hO] at h1 h2
  exact addN_cost_le (by omega)

theorem gWR_cost_le (hO : O = IWO.ofN N) (hP : N.sz < 2 ^ Z) (p : ℕ)
    (hp : p < 2 ^ N.Lr * 2 ^ (N.Li + (N.pl.g + N.pl.k) + 1)) : (gWR O p).cost ≤ cB Z := by
  have h1 := le_gW N
  have h2 := card_le_sz N
  rw [← hO] at h1 h2
  exact addN_cost_le (by omega)

theorem cwdR_cost_le (hO : O = IWO.ofN N) (hP : N.sz < 2 ^ Z) (ck : ℕ)
    (hck : ck < 2 ^ N.Lc * (N.pl.w + N.pl.w + 1)) : (cwdR O ck).cost ≤ cB Z := by
  have h1 := le_cwd N
  have h2 := card_le_sz N
  rw [← hO] at h1 h2
  exact addN_cost_le (by omega)

theorem ctwR_cost_le (hO : O = IWO.ofN N) (hP : N.sz < 2 ^ Z) (k : ℕ)
    (hk : k < N.pl.w + N.pl.w + 1) : (ctwR O k).cost ≤ cB Z := by
  have h1 := le_ctw N
  have h2 := card_le_sz N
  rw [← hO] at h1 h2
  exact addN_cost_le (by omega)

theorem swdR_cost_le (hO : O = IWO.ofN N) (hP : N.sz < 2 ^ Z) (ck : ℕ)
    (hck : ck < 2 ^ N.Lc * N.pl.nrS) : (swdR O ck).cost ≤ cB Z := by
  have h1 := le_swd N
  have h2 := card_le_sz N
  rw [← hO] at h1 h2
  exact addN_cost_le (by omega)

theorem wμR_cost_le (hO : O = IWO.ofN N) (hP : N.sz < 2 ^ Z) (i : ℕ) (hi : i < 2) :
    (wμR O i).cost ≤ cB Z := by
  have h1 := le_wmu N
  have h2 := card_le_sz N
  rw [← hO] at h1 h2
  exact addN_cost_le (by omega)

theorem wsdR_cost_le (hO : O = IWO.ofN N) (hP : N.sz < 2 ^ Z) (k : ℕ) (hk : k < N.pl.nrS) :
    (wsdR O k).cost ≤ cB Z := by
  have h1 := le_wsd N
  have h2 := card_le_sz N
  rw [← hO] at h1 h2
  exact addN_cost_le (by omega)

theorem wscR_cost_le (hO : O = IWO.ofN N) (hP : N.sz < 2 ^ Z) (x : ℕ) (hx : x < N.pl.nSw) :
    (wscR O x).cost ≤ cB Z := by
  have h1 := le_wsc N
  have h2 := card_le_sz N
  rw [← hO] at h1 h2
  exact addN_cost_le (by omega)

theorem supR_cost_le (hO : O = IWO.ofN N) (hP : N.sz < 2 ^ Z) (x : ℕ) (hx : x < N.pl.nSup) :
    (supR O x).cost ≤ cB Z := by
  have h1 := le_supS N
  have h2 := card_le_sz N
  rw [← hO] at h1 h2
  exact addN_cost_le (by omega)

theorem anSWR_cost_le (hO : O = IWO.ofN N) (hP : N.sz < 2 ^ Z) (k : ℕ) (hk : k < 5) :
    (anSWR O k).cost ≤ cB Z := by
  have h1 := le_anS N
  have h2 := card_le_sz N
  rw [← hO] at h1 h2
  exact addN_cost_le (by omega)

theorem anGWR_cost_le (hO : O = IWO.ofN N) (hP : N.sz < 2 ^ Z) (k : ℕ) (hk : k < 2) :
    (anGWR O k).cost ≤ cB Z := by
  have h1 := le_anS N
  have h2 := card_le_sz N
  have e : (IWO.ofN N).anG = (IWO.ofN N).anS + 5 := rfl
  rw [← hO] at h1 h2 e
  exact addN_cost_le (by omega)

theorem tsWR_cost_le (hO : O = IWO.ofN N) (hP : N.sz < 2 ^ Z) (k : ℕ) (hk : k < N.pl.nTs) :
    (tsWR O k).cost ≤ cB Z := by
  have h1 := le_ts N
  have h2 := card_le_sz N
  rw [← hO] at h1 h2
  exact addN_cost_le (by omega)

theorem pcWR_cost_le (hO : O = IWO.ofN N) (hP : N.sz < 2 ^ Z) (x : ℕ) (hx : x < N.pl.nPc) :
    (pcWR O x).cost ≤ cB Z := by
  have h1 := le_pc N
  have h2 := card_le_sz N
  rw [← hO] at h1 h2
  exact addN_cost_le (by omega)

theorem chWR_cost_le (hO : O = IWO.ofN N) (hP : N.sz < 2 ^ Z) (s : ℕ) (hs : s < N.nSc) :
    (chWR O s).cost ≤ cB Z := by
  have h1 := le_ch N
  have h2 := card_le_sz N
  rw [← hO] at h1 h2
  exact addN_cost_le (by omega)

theorem oIR_cost_le (hO : O = IWO.ofN N) (hP : N.sz < 2 ^ Z) (k : ℕ)
    (hk : k < N.pl.Rb * N.pl.w + N.pl.Rb * N.pl.w) : (oIR O k).cost ≤ cB Z := by
  have h1 := le_bnk N
  have h2 := card_le_sz N
  have e : N.pl.nB = N.pl.Rb * N.pl.w + (N.pl.Rb * N.pl.w + N.pl.nA) := rfl
  rw [← hO] at h1 h2
  exact addN_cost_le (by omega)

theorem datR_cost_le (hO : O = IWO.ofN N) (hP : N.sz < 2 ^ Z) (r : ℕ)
    (hr : r < (N.pl.hc + N.pl.jc) + N.pl.nCD) : (datR O r).cost ≤ cB Z := by
  have h1 := le_dat N
  have h2 := card_le_sz N
  rw [← hO] at h1 h2
  exact addN_cost_le (by omega)

theorem ulayFR_cost_le (hO : O = IWO.ofN N) (hP : N.sz < 2 ^ Z) (s : ℕ)
    (hs : s < N.pl.nEw + (N.pl.nEw + N.pl.nB)) : (ulayFR O s).cost ≤ cB Z := by
  have h1 := le_bnk N
  have h2 := card_le_sz N
  have e : (IWO.ofN N).bnk = (IWO.ofN N).pks + (N.pl.nEw + N.pl.nEw) := rfl
  rw [← hO] at h1 h2 e
  exact addN_cost_le (by omega)

theorem ulayGBR_cost_le (hO : O = IWO.ofN N) (hP : N.sz < 2 ^ Z) (j : ℕ) (hj : j < N.pl.g) :
    (ulayGBR O j).cost ≤ cB Z := by
  have h1 := le_li N
  have h2 := card_le_sz N
  rw [← hO] at h1 h2
  exact addN_cost_le (by omega)

theorem ulayEBR_cost_le (hO : O = IWO.ofN N) (hP : N.sz < 2 ^ Z) (j : ℕ) (hj : j < N.pl.k) :
    (ulayEBR O j).cost ≤ cB Z := by
  have h1 := le_li N
  have h2 := card_le_sz N
  have e : (IWO.ofN N).eB = (IWO.ofN N).li + N.pl.g := rfl
  rw [← hO] at h1 h2 e
  exact addN_cost_le (by omega)

/-- The cost of the destination bit `yI c d β`: five operations. -/
theorem yIR_cost_le (hO : O = IWO.ofN N) (hP : N.sz < 2 ^ Z) (c d β : ℕ) (hc : c < N.pl.H)
    (hd : d < 3) (hβ : β < N.pl.w + N.pl.w) : (yIR O c d β).cost ≤ 5 * cB Z := by
  have h1 := le_yI N
  have h2 := card_le_sz N
  have h3 : N.sz = (IWO.ofN N).card + (2 ^ N.Li + (2 ^ N.pl.hc + (N.pl.H + (N.pl.Rb +
      (N.pl.nb + (3 * (N.pl.w + N.pl.w) + ((N.pl.q * N.pl.q + (N.pl.q + N.pl.q)) *
        (N.pl.w + N.pl.w) + (N.pl.H * (N.pl.q * N.pl.q + (N.pl.q + N.pl.q)) + 8)))))))) := rfl
  have h4 := le_ctw N
  have p1 := Nat.two_pow_pos N.Li
  have p2 := Nat.two_pow_pos N.pl.hc
  have e1 : O.ww = N.pl.w + N.pl.w := by rw [hO]; rfl
  have e2 : O.ww3 = 3 * (N.pl.w + N.pl.w) := by rw [hO]; rfl
  have e3 : N.pl.nY = N.pl.H * (3 * (N.pl.w + N.pl.w)) +
      N.pl.H * (N.pl.nE * (N.pl.w + N.pl.w)) := rfl
  rw [← hO] at h1 h2 h3 h4
  have m1 : (N.pl.w + N.pl.w) * d ≤ 2 * (N.pl.w + N.pl.w) := by
    calc (N.pl.w + N.pl.w) * d ≤ (N.pl.w + N.pl.w) * 2 := Nat.mul_le_mul_left _ (by omega)
      _ = 2 * (N.pl.w + N.pl.w) := Nat.mul_comm _ _
  have m2 : 3 * (N.pl.w + N.pl.w) * c + 3 * (N.pl.w + N.pl.w) ≤
      N.pl.H * (3 * (N.pl.w + N.pl.w)) := by
    calc 3 * (N.pl.w + N.pl.w) * c + 3 * (N.pl.w + N.pl.w) = 3 * (N.pl.w + N.pl.w) * (c + 1) := by
          ring
      _ ≤ 3 * (N.pl.w + N.pl.w) * N.pl.H := Nat.mul_le_mul_left _ hc
      _ = N.pl.H * (3 * (N.pl.w + N.pl.w)) := Nat.mul_comm _ _
  simp only [yIR, cost_bind, mulC_cost, mulC_val, addN_cost, addN_val]
  rw [e1, e2]
  cn_bounds
  omega

/-- The placement of the supply's registers: at most three comparisons, a difference and a sum. -/
theorem supPlR_cost_le (hO : O = IWO.ofN N) (hP : N.sz < 2 ^ Z) (r : ℕ) (hr : r < 2 ^ Z) :
    (supPlR O r).cost ≤ 5 * cB Z := by
  have h1 := (le_thr N).1
  have h2 := card_le_sz N
  have h3 := le_sup N
  have h4 := le_res N
  have h5 := le_li N
  have e1 : (IWO.ofN N).nLabSup ≤ (IWO.ofN N).nLabSupR := Nat.le_add_right _ _
  have e2 : (IWO.ofN N).nLab ≤ (IWO.ofN N).nLabSup := Nat.le_add_right _ _
  subst hO
  simp only [supPlR, cost_bind, ltC_cost, ltC_val, Level.CWg.cost_ite, subC_cost, subC_val,
    addN_cost, cost_pure, decide_eq_true_eq]
  split_ifs <;> cn_bounds <;> omega

theorem ulayER_cost_le (hO : O = IWO.ofN N) (hP : N.sz < 2 ^ Z) (r : ℕ) (hr : r < 2 ^ Z) :
    (ulayER O r).cost ≤ 5 * cB Z :=
  supPlR_cost_le hO hP r hr

/-- The internal label bits of the child calls: at most two comparisons, a difference and a
sum. -/
theorem yiChR_cost_le (hO : O = IWO.ofN N) (hP : N.sz < 2 ^ Z) (k : ℕ) (hk : k < 2 ^ Z) :
    (yiChR O k).cost ≤ 4 * cB Z := by
  have h1 := (le_thr N).2
  have h2 := card_le_sz N
  have h5 := le_li N
  have e4 : (IWO.ofN N).nRoV = N.Lr + (N.Lc + (N.Li + (N.pl.g + N.pl.k))) +
      (2 ^ N.Lr + 2 ^ N.Lc) + 2 ^ N.Lr * 2 ^ (N.Li + (N.pl.g + N.pl.k) + 1) +
      2 ^ N.Lc * (N.pl.w + N.pl.w + 1) + (N.pl.w + N.pl.w + 1) + 1 := rfl
  have e5 : (IWO.ofN N).LiLin = N.Li + (N.pl.g + N.pl.k) := rfl
  have e6 : (IWO.ofN N).Li = N.Li := rfl
  have e7 : (IWO.ofN N).LrLc = N.Lr + N.Lc := rfl
  have p0 := Nat.two_pow_pos N.Lr
  have p1 := Nat.two_pow_pos N.Lc
  have p3 := Nat.two_pow_pos (N.Li + (N.pl.g + N.pl.k))
  subst hO
  simp only [yiChR, cost_bind, ltC_cost, ltC_val, Level.CWg.cost_ite, subC_cost, subC_val,
    addN_cost, cost_pure, decide_eq_true_eq]
  split_ifs <;> cn_bounds <;> omega

/-- The outer label of the child calls: a comparison, a difference and `yiChR`. -/
theorem chLabR_cost_le (hO : O = IWO.ofN N) (hP : N.sz < 2 ^ Z) (k : ℕ) (hk : k < 2 ^ Z) :
    (chLabR O k).cost ≤ 6 * cB Z := by
  have hy := yiChR_cost_le hO hP (k - O.LrLc) (by omega)
  have p0 := Nat.two_pow_pos N.Lr
  have h1 := le_nLab N
  have h2 := card_le_sz N
  have e7 : (IWO.ofN N).LrLc = N.Lr + N.Lc := rfl
  have e8 : (IWO.ofN N).nLab = N.Lr + (N.Lc + N.Li) := rfl
  subst hO
  simp only [chLabR, cost_bind, ltC_cost, ltC_val, Level.CWg.cost_ite, subC_cost, subC_val,
    cost_pure, decide_eq_true_eq]
  split_ifs <;> cn_bounds <;> omega

end Cost

/-! ### The cost of the offsets -/

section OffCost

variable {Z : ℕ} {N : IWN}

/-- The facts on the sizes used by the cost bounds. -/
lemma szFacts (hP : N.sz < 2 ^ Z) :
    (IWO.ofN N).card < 2 ^ Z ∧ 2 ^ N.Li < 2 ^ Z ∧ 2 ^ N.pl.hc < 2 ^ Z ∧ N.pl.H < 2 ^ Z ∧
      N.pl.Rb < 2 ^ Z ∧ N.pl.nb < 2 ^ Z ∧ 3 * (N.pl.w + N.pl.w) < 2 ^ Z ∧
      N.pl.nE * (N.pl.w + N.pl.w) < 2 ^ Z ∧ N.pl.H * N.pl.nE < 2 ^ Z := by
  have e : N.sz = (IWO.ofN N).card + (2 ^ N.Li + (2 ^ N.pl.hc + (N.pl.H + (N.pl.Rb +
      (N.pl.nb + (3 * (N.pl.w + N.pl.w) + (N.pl.nE * (N.pl.w + N.pl.w) +
        (N.pl.H * N.pl.nE + 8)))))))) := rfl
  have p1 := Nat.two_pow_pos N.Li
  have p2 := Nat.two_pow_pos N.pl.hc
  omega

/-- The number of wires of an invocation, block by block. -/
lemma card_sum (N : IWN) : (IWO.ofN N).card = N.Lr + (N.Lc + N.Li) + 2 ^ N.Lr + 2 ^ N.Lc +
    2 ^ N.Lr * 2 ^ N.Li + 2 ^ N.Lc * (N.pl.Rb * N.pl.w + N.pl.Rb * N.pl.w + 1) +
    (N.pl.Rb * N.pl.w + N.pl.Rb * N.pl.w + 1) + 1 + (N.pl.g + N.pl.k) + 2 + 5 +
    (N.pl.hc + 1) + (N.pl.nWN + 1) + (N.pl.hc + N.pl.jc + N.pl.nCD) +
    (N.pl.Rb * N.pl.w + N.pl.Rb * N.pl.w) + 1 + 2 ^ (N.Li + (N.pl.g + N.pl.k) + 1) +
    2 ^ N.Lr * 2 ^ (N.Li + (N.pl.g + N.pl.k) + 1) + 2 ^ N.Lc * (N.pl.w + N.pl.w + 1) +
    (N.pl.w + N.pl.w + 1) + 1 + 2 ^ N.Lc * N.pl.nrS + 1 + 2 + N.pl.nrS + N.pl.nSw +
    (N.pl.M + N.pl.nR5) + N.pl.nY + (N.pl.nEw + N.pl.nEw) + N.pl.nB + 7 + N.pl.nTs +
    N.pl.nPc + N.nSc := rfl

lemma offS₁_val (N : IWN) : (offS₁ N).val = (N.pl.g + N.pl.k, N.Li + (N.pl.g + N.pl.k),
    N.pl.Rb * N.pl.w, N.pl.Rb * N.pl.w + N.pl.Rb * N.pl.w,
    N.pl.Rb * N.pl.w + N.pl.Rb * N.pl.w + 1, N.pl.w + N.pl.w, N.pl.w + N.pl.w + 1,
    3 * (N.pl.w + N.pl.w), N.Lr + N.Lc, N.Lr + (N.Lc + N.Li)) := rfl

lemma offS₂_val (N : IWN) (pR pC pI pH : ℕ) : (offS₂ N pR pC pI pH (offS₁ N).val).val =
    (3 + (N.pl.hc + N.pl.jc + N.pl.nCW), pR * pH, pC * (N.pl.w + N.pl.w + 1), pR * pI,
      pC * (N.pl.Rb * N.pl.w + N.pl.Rb * N.pl.w + 1), N.pl.hc + 1,
      3 + (N.pl.hc + N.pl.jc + N.pl.nCW) + 1, N.pl.hc + N.pl.jc + N.pl.nCD, pC * N.pl.nrS) :=
  rfl

lemma offSa_val (N : IWN) : (offSa N).val = (N.pl.q * N.pl.q + (N.pl.q + N.pl.q),
    N.pl.M + (N.pl.q * N.pl.q + (N.pl.q + (N.pl.q + (N.pl.q * N.pl.q + N.pl.q * N.pl.q))))) :=
  rfl

lemma offSb_val (N : IWN) (nE w1 ww ww3 : ℕ) : (offSb N nE w1 ww ww3).val =
    (N.pl.H * ww3 + N.pl.H * (nE * ww), N.pl.H * nE * N.pl.w + N.pl.H * nE * N.pl.w,
      w1 + (w1 + N.pl.nA)) := rfl

lemma offS₃_val (N : IWN) (pR pC pI pH : ℕ) :
    (offS₃ N (offS₁ N).val (offS₂ N pR pC pI pH (offS₁ N).val).val).val =
    (N.pl.M + (N.pl.q * N.pl.q + (N.pl.q + (N.pl.q + (N.pl.q * N.pl.q + N.pl.q * N.pl.q)))),
      N.pl.H * (3 * (N.pl.w + N.pl.w)) +
        N.pl.H * ((N.pl.q * N.pl.q + (N.pl.q + N.pl.q)) * (N.pl.w + N.pl.w)),
      N.pl.H * (N.pl.q * N.pl.q + (N.pl.q + N.pl.q)) * N.pl.w +
        N.pl.H * (N.pl.q * N.pl.q + (N.pl.q + N.pl.q)) * N.pl.w,
      N.pl.Rb * N.pl.w + (N.pl.Rb * N.pl.w + N.pl.nA),
      N.pl.hc + (3 + (N.pl.hc + N.pl.jc + N.pl.nCW)) + 2,
      2 + (29 + (1 + 2 * N.pl.hc + (1 + (3 + (N.pl.hc + N.pl.jc + N.pl.nCW)))))) := rfl

lemma offTa_val (N : IWN) (nLab ww1 : ℕ) (O : IWO) : (offTa N nLab ww1 O).val =
    (O.li + N.pl.g, O.md + 1, O.anS + 5, O.card - O.sc, nLab + (O.anS - O.sup),
      nLab + (O.anS - O.sup) + ww1) := rfl

/-! #### The costs of the stages -/

theorem offS₁_cost_le (hP : N.sz < 2 ^ Z) : (offS₁ N).cost ≤ 11 * cB Z := by
  have g31 := card_ge N
  obtain ⟨hc, -, -, -, hRb, -⟩ := szFacts hP
  have p0 := Nat.two_pow_pos N.Lr
  have c1 := le_li N
  have c2 := le_res N
  have c3 := le_ctw N
  have c4 := le_nLab N
  have d : (IWO.ofN N).nLab = N.Lr + (N.Lc + N.Li) := rfl
  generalize IWO.ofN N = O at *
  simp only [offS₁, cost_bind, addN_cost, mulC_cost, addN_val, mulC_val, cost_pure]
  cn_bounds
  omega

/-- The sizes of the blocks of the second stage lie below `2 ^ Z`. -/
lemma bnd₂ (hP : N.sz < 2 ^ Z) :
    2 ^ N.Lr + 2 ^ N.Lc + (N.pl.Rb * N.pl.w + N.pl.Rb * N.pl.w + 1) + (N.pl.hc + 1) +
      (N.pl.nWN + 1) + (N.pl.hc + N.pl.jc + N.pl.nCD) + 2 ^ (N.Li + (N.pl.g + N.pl.k) + 1) +
      (N.pl.w + N.pl.w + 1) + N.pl.nrS + 3 < 2 ^ Z := by
  have h := (szFacts hP).1
  have g31 := card_ge N
  have e := card_sum N
  omega

theorem offS₂_cost_le (hP : N.sz < 2 ^ Z) :
    (offS₂ N (2 ^ N.Lr) (2 ^ N.Lc) (2 ^ N.Li) (2 ^ (N.Li + (N.pl.g + N.pl.k) + 1))
      (offS₁ N).val).cost ≤ 11 * cB Z := by
  have hb := bnd₂ hP
  have hLi := (szFacts hP).2.1
  have d : N.pl.nWN = 3 + (N.pl.hc + N.pl.jc + N.pl.nCW) := rfl
  have p0 := Nat.two_pow_pos N.Lr
  have p1 := Nat.two_pow_pos N.Lc
  have p2 := Nat.two_pow_pos N.Li
  have p3 := Nat.two_pow_pos (N.Li + (N.pl.g + N.pl.k))
  clear hP
  rw [offS₁_val]
  simp only [offS₂, cost_bind, addN_cost, mulC_cost, addN_val, mulC_val, cost_pure]
  cn_bounds
  omega

/-- The sizes of the blocks of the third stage, and the factors of their products, lie below
`2 ^ Z`. -/
lemma bnd₃ (hP : N.sz < 2 ^ Z) :
    N.pl.M + (N.pl.q * N.pl.q + (N.pl.q + (N.pl.q + (N.pl.q * N.pl.q + N.pl.q * N.pl.q)))) +
      (N.pl.H * (3 * (N.pl.w + N.pl.w)) +
        N.pl.H * ((N.pl.q * N.pl.q + (N.pl.q + N.pl.q)) * (N.pl.w + N.pl.w))) +
      (N.pl.H * (N.pl.q * N.pl.q + (N.pl.q + N.pl.q)) * N.pl.w +
        N.pl.H * (N.pl.q * N.pl.q + (N.pl.q + N.pl.q)) * N.pl.w) +
      (N.pl.Rb * N.pl.w + (N.pl.Rb * N.pl.w + N.pl.nA)) +
      (N.pl.hc + (3 + (N.pl.hc + N.pl.jc + N.pl.nCW)) + 2) +
      (2 + (29 + (1 + 2 * N.pl.hc + (1 + (3 + (N.pl.hc + N.pl.jc + N.pl.nCW)))))) < 2 ^ Z ∧
    N.pl.H < 2 ^ Z ∧ 3 * (N.pl.w + N.pl.w) < 2 ^ Z ∧
    (N.pl.q * N.pl.q + (N.pl.q + N.pl.q)) * (N.pl.w + N.pl.w) < 2 ^ Z ∧
    N.pl.H * (N.pl.q * N.pl.q + (N.pl.q + N.pl.q)) < 2 ^ Z := by
  obtain ⟨h, -, -, hH, -, -, hw3, hnE, hHnE⟩ := szFacts hP
  have e := card_sum N
  have p0 := Nat.two_pow_pos N.Lr
  have p1 := Nat.two_pow_pos N.Lc
  have p3 := Nat.two_pow_pos (N.Li + (N.pl.g + N.pl.k))
  have d1 : N.pl.nWN = 3 + (N.pl.hc + N.pl.jc + N.pl.nCW) := rfl
  have d4 : N.pl.nR5 = N.pl.q * N.pl.q + (N.pl.q + (N.pl.q + (N.pl.q * N.pl.q +
      N.pl.q * N.pl.q))) := rfl
  have d5 : N.pl.nY = N.pl.H * (3 * (N.pl.w + N.pl.w)) +
      N.pl.H * ((N.pl.q * N.pl.q + (N.pl.q + N.pl.q)) * (N.pl.w + N.pl.w)) := rfl
  have d6 : N.pl.nEw = N.pl.H * (N.pl.q * N.pl.q + (N.pl.q + N.pl.q)) * N.pl.w := rfl
  have d7 : N.pl.nB = N.pl.Rb * N.pl.w + (N.pl.Rb * N.pl.w + N.pl.nA) := rfl
  have d8 : N.pl.nTs = N.pl.hc + N.pl.nWN + 2 := rfl
  have d9 : N.pl.nPc = 2 + (29 + ((1 + 2 * N.pl.hc) + (1 + N.pl.nWN))) := rfl
  exact ⟨by omega, hH, hw3, hnE, hHnE⟩

theorem offSa_cost_le (hP : N.sz < 2 ^ Z) : (offSa N).cost ≤ 8 * cB Z := by
  have hb := (bnd₃ hP).1
  clear hP
  simp only [offSa, cost_bind, addN_cost, mulC_cost, addN_val, mulC_val, cost_pure]
  cn_bounds
  omega

theorem offSb_cost_le (hP : N.sz < 2 ^ Z) :
    (offSb N (N.pl.q * N.pl.q + (N.pl.q + N.pl.q)) (N.pl.Rb * N.pl.w) (N.pl.w + N.pl.w)
      (3 * (N.pl.w + N.pl.w))).cost ≤ 9 * cB Z := by
  obtain ⟨hb, hH, hw3, hnE, hHnE⟩ := bnd₃ hP
  clear hP
  simp only [offSb, cost_bind, addN_cost, mulC_cost, addN_val, mulC_val, cost_pure]
  cn_bounds
  omega

theorem offSc_cost_le (hP : N.sz < 2 ^ Z) :
    (offSc N (3 + (N.pl.hc + N.pl.jc + N.pl.nCW))).cost ≤ 8 * cB Z := by
  have hb := (bnd₃ hP).1
  clear hP
  simp only [offSc, cost_bind, addN_cost, mulC_cost, addN_val, mulC_val, cost_pure]
  cn_bounds
  omega

-- The nested values of the stages, at the powers of two of `N`.
set_option quotPrecheck false in
local notation "𝔱" => (offS₁ N).val
set_option quotPrecheck false in
local notation "𝔲" => (offS₂ N (2 ^ N.Lr) (2 ^ N.Lc) (2 ^ N.Li)
  (2 ^ (N.Li + (N.pl.g + N.pl.k) + 1)) (offS₁ N).val).val
set_option quotPrecheck false in
local notation "𝔳" => (offS₃ N 𝔱 𝔲).val
set_option quotPrecheck false in
local notation "𝔬" => (offS₄ N (2 ^ N.Lr) (2 ^ N.Lc) (2 ^ (N.Li + (N.pl.g + N.pl.k) + 1)) 𝔱 𝔲
  𝔳).val

theorem offS₃_cost_le (hP : N.sz < 2 ^ Z) : (offS₃ N 𝔱 𝔲).cost ≤ 25 * cB Z := by
  have h1 := offSa_cost_le hP
  have h2 := offSb_cost_le hP
  have h3 := offSc_cost_le hP
  rw [offS₂_val, offS₁_val]
  simp only [offS₃, cost_bind, cost_pure, offSa_val, offSb_val]
  omega

/-- The running sums of the list `l` from `a`. -/
def psum : ℕ → List ℕ → List ℕ
  | a, [] => [a]
  | a, s :: l => a :: psum (a + s) l

lemma psumC_val : ∀ (a : ℕ) (l : List ℕ), (psumC a l).val = psum a l
  | _, [] => rfl
  | a, s :: l => by
    show a :: (psumC (a + s) l).val = a :: psum (a + s) l
    rw [psumC_val (a + s) l]

lemma le_foldl_add : ∀ (a : ℕ) (l : List ℕ), a ≤ l.foldl (· + ·) a
  | _, [] => le_rfl
  | a, s :: l => (Nat.le_add_right a s).trans (le_foldl_add (a + s) l)

/-- **The cost of the counted prefix sums**: one operation of size `Z` per element, when the total
lies below `2 ^ Z`. -/
lemma psumC_cost_le : ∀ (a : ℕ) (l : List ℕ), l.foldl (· + ·) a < 2 ^ Z →
    (psumC a l).cost ≤ l.length * cB Z
  | _, [], _ => by simp [psumC]
  | a, s :: l, h => by
    have h' : l.foldl (· + ·) (a + s) < 2 ^ Z := h
    have h0 := le_foldl_add (a + s) l
    simp only [psumC, cost_bind, addN_cost, addN_val, cost_pure, List.length_cons]
    have h1 := psumC_cost_le (a + s) l h'
    have h2 : cN a s ≤ cB Z := cN_le_cB (by omega) (by omega)
    rw [Nat.add_mul, Nat.one_mul]
    omega

lemma psumC_cost_le' {a n : ℕ} {l : List ℕ} (h : l.foldl (· + ·) a < 2 ^ Z)
    (hl : l.length = n) : (psumC a l).cost ≤ n * cB Z :=
  hl ▸ psumC_cost_le a l h

theorem offS₄_cost_le (hP : N.sz < 2 ^ Z) :
    (offS₄ N (2 ^ N.Lr) (2 ^ N.Lc) (2 ^ (N.Li + (N.pl.g + N.pl.k) + 1)) 𝔱 𝔲 𝔳).cost ≤
      32 * cB Z := by
  have h := (szFacts hP).1
  clear hP
  rw [offS₃_val, offS₂_val, offS₁_val]
  simp only [offS₄, offB, cost_bind, cost_pure, Nat.add_zero]
  exact psumC_cost_le' h rfl

theorem offTa_cost_le (O : IWO) (hP : N.sz < 2 ^ Z) (f1 : O.li = (IWO.ofN N).li)
    (f2 : O.md = (IWO.ofN N).md) (f3 : O.anS = (IWO.ofN N).anS) (f4 : O.card = (IWO.ofN N).card)
    (f5 : O.sc = (IWO.ofN N).sc) (f6 : O.sup = (IWO.ofN N).sup) :
    (offTa N (N.Lr + (N.Lc + N.Li)) (N.pl.Rb * N.pl.w + N.pl.Rb * N.pl.w) O).cost ≤
      7 * cB Z := by
  have hc := (szFacts hP).1
  have g31 := card_ge N
  have c1 := le_li N
  have c2 := le_md N
  have c3 := le_anS N
  have c4 := le_sc N
  have c5 := le_sup N
  have c6 := (le_thr N).1
  have e1 : (IWO.ofN N).nLabSupR = N.Lr + (N.Lc + N.Li) + ((IWO.ofN N).anS - (IWO.ofN N).sup) +
      (N.pl.Rb * N.pl.w + N.pl.Rb * N.pl.w) := rfl
  clear hP
  simp only [offTa, cost_bind, addN_cost, subC_cost, addN_val, subC_val, cost_pure]
  cn_bounds
  omega

/-- The read-only region of the colour circuits lies below `2 ^ Z`. -/
lemma bndTb (hP : N.sz < 2 ^ Z) : N.Lr + (N.Lc + (N.Li + (N.pl.g + N.pl.k))) +
    (2 ^ N.Lr + 2 ^ N.Lc) + 2 ^ N.Lr * 2 ^ (N.Li + (N.pl.g + N.pl.k) + 1) +
    2 ^ N.Lc * (N.pl.w + N.pl.w + 1) + (N.pl.w + N.pl.w + 1) + 1 < 2 ^ Z := by
  have hc := (szFacts hP).1
  have c := (le_thr N).2
  have e4 : (IWO.ofN N).nRoV = N.Lr + (N.Lc + (N.Li + (N.pl.g + N.pl.k))) +
      (2 ^ N.Lr + 2 ^ N.Lc) + 2 ^ N.Lr * 2 ^ (N.Li + (N.pl.g + N.pl.k) + 1) +
      2 ^ N.Lc * (N.pl.w + N.pl.w + 1) + (N.pl.w + N.pl.w + 1) + 1 := rfl
  omega

theorem offTb_cost_le (hP : N.sz < 2 ^ Z) :
    (offTb N (2 ^ N.Lr) (2 ^ N.Lc) (N.Li + (N.pl.g + N.pl.k))
      (2 ^ N.Lr * 2 ^ (N.Li + (N.pl.g + N.pl.k) + 1)) (2 ^ N.Lc * (N.pl.w + N.pl.w + 1))
      (N.pl.w + N.pl.w + 1)).cost ≤ 8 * cB Z := by
  have hb := bndTb hP
  have p0 := Nat.two_pow_pos N.Lr
  have p1 := Nat.two_pow_pos N.Lc
  have p3 := Nat.two_pow_pos (N.Li + (N.pl.g + N.pl.k))
  clear hP
  simp only [offTb, cost_bind, addN_cost, addN_val, cost_pure]
  cn_bounds
  omega

theorem offS₅_cost_le' (O : IWO) (hP : N.sz < 2 ^ Z) (f1 : O.li = (IWO.ofN N).li)
    (f2 : O.md = (IWO.ofN N).md) (f3 : O.anS = (IWO.ofN N).anS) (f4 : O.card = (IWO.ofN N).card)
    (f5 : O.sc = (IWO.ofN N).sc) (f6 : O.sup = (IWO.ofN N).sup) :
    (offS₅ N (2 ^ N.Lr) (2 ^ N.Lc) 𝔱 𝔲 O).cost ≤ 15 * cB Z := by
  have h1 := offTa_cost_le O hP f1 f2 f3 f4 f5 f6
  have h2 := offTb_cost_le hP
  rw [offS₂_val, offS₁_val]
  simp only [offS₅, cost_bind, cost_pure, offTa_val]
  omega

theorem offS₅_cost_le (hP : N.sz < 2 ^ Z) :
    (offS₅ N (2 ^ N.Lr) (2 ^ N.Lc) 𝔱 𝔲 𝔬).cost ≤ 15 * cB Z :=
  offS₅_cost_le' _ hP rfl rfl rfl rfl rfl rfl

/-- **The cost of the counted offsets from the powers of two.** -/
theorem offA_cost_le (hP : N.sz < 2 ^ Z) :
    (offA N (2 ^ N.Lr) (2 ^ N.Lc) (2 ^ N.Li) (2 ^ (N.Li + (N.pl.g + N.pl.k) + 1))).cost ≤
      94 * cB Z := by
  have h1 := offS₁_cost_le hP
  have h2 := offS₂_cost_le hP
  have h3 := offS₃_cost_le hP
  have h4 := offS₄_cost_le hP
  have h5 := offS₅_cost_le hP
  simp only [offA, cost_bind]
  omega

/-- A counted power of two below `2 ^ Z` costs at most `Z` operations of size `Z`. -/
lemma pow2C_cost_le' {k : ℕ} (h : 2 ^ k < 2 ^ Z) : (pow2C k).cost ≤ Z * cB Z := by
  have hk : k < Z := by
    by_contra hk
    exact absurd h (not_lt.2 (Nat.pow_le_pow_right (by norm_num) (not_lt.1 hk)))
  exact (pow2C_cost_le k).trans (Nat.mul_le_mul (by omega) (cB_mono (by omega)))

/-- **The cost of the counted offsets**: four powers of two and `97` operations, all on numbers
below `2 ^ Z`. -/
theorem offC_cost_le (hP : N.sz < 2 ^ Z) : (offC N).cost ≤ (4 * Z + 97) * cB Z := by
  have hA := offA_cost_le hP
  have hLi := (szFacts hP).2.1
  have hb := bndTb hP
  have p0 := Nat.two_pow_pos N.Lr
  have p1 := Nat.two_pow_pos N.Lc
  have p3 := Nat.two_pow_pos (N.Li + (N.pl.g + N.pl.k))
  have q1 := pow2C_cost_le' (k := N.Lr) (Z := Z) (by omega)
  have q2 := pow2C_cost_le' (k := N.Lc) (Z := Z) (by omega)
  have q3 := pow2C_cost_le' (k := N.Li) (Z := Z) hLi
  have q4 := pow2C_cost_le' (k := N.Li + (N.pl.g + N.pl.k) + 1) (Z := Z) (by
    have := Nat.le_mul_of_pos_left (2 ^ (N.Li + (N.pl.g + N.pl.k) + 1)) p0
    omega)
  clear hP
  simp only [offC, cost_bind, addN_cost, addN_val, pow2C_val]
  cn_bounds
  have e : (4 * Z + 97) * cB Z = 4 * (Z * cB Z) + 97 * cB Z := by ring
  rw [e]
  omega

end OffCost

end IL

end Gen

end Graded
