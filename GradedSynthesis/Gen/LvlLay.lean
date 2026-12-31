import GradedSynthesis.Gen.LvlMode
import GradedSynthesis.Level.PColour

/-!
# Counted ranks of the wires of one colour operation (Sections 4.2–4.4, Eqs. (58), (64), (68))

The wires of one colour operation with an abstract call are the type
`Level.CWg Ro h j CW CD Sc nb wr n1 n2 n3`, a sum of finite types; with explicit rankings of the
read-only region `Ro`, the child work `CW`, the child data `CD` and the scratch `Sc` it has the
explicit ranking of sums and products (`Rk`). Its sizes are the record `CWgN` (`CWgN.of` for the
sizes of the types; `CWgN.card` wires, `CWgN.sz` bounds every number used below). The offsets of
its blocks of wires are the record `CWgO` (`CWgO.ofN`), computed once by `offC`.

Every named wire of `Level/PLayout.lean` and of the colour steps (`Level/PChild.lean`,
`Level/PMid.lean`, `Level/PRefl.lean`, `Level/PExec.lean`) is given as a **counted rank
function** of the offsets and of the rank of its argument. Each value lemma (`*_val`) states that
the result is `Rk.rk` of the wire; each cost lemma (`*_cost_le`) bounds the cost by a small
multiple of `cB Z` for `CWgN.sz < 2^Z`.

* the read-only region, selector, direction and enable, node wires: `labCR`, `selCR`, `mdCR`,
  `nodCR`, `coinCR`, `flagCR`, `rCR`, `cwCR`, `gCR`, `pCR`, `cdCR`;
* the ancillas: `scCR`, `muCR`, `resCR`, `l1CR`, `l2CR`, `l3CR`;
* composite maps: `rmCR` (`CWg.rmC`), `qLR` (`CWg.qL`), `adNR` (`CWg.adN`, on the ranks of the
  node's wires `WN ⊕ DQ`), `adCR`, `qCR` (`CWg.qC`), `gNR` (`CWg.gN`; the relabelling `Prog.eP`
  preserves ranks), `callGR` (`CWg.callG`, from counted rank functions of the embeddings `ro`,
  `ad`);
* the inputs and registers of the computed bits: `enCR`, `qeCR`, `inpColR`, `l2WR`, `inpBR`,
  `l1WR`, `outCR`, `inpRR`, `l3WR`.

The tactic `cn_bounds` adds the bounds `cN a b ≤ cB Z` of the operations of a goal whose operands
`omega` shows to be below `2^Z`.
-/

namespace Graded

namespace Gen

open Exec Lean Elab Tactic Meta in
/-- Adds the hypotheses `cN a b ≤ cB Z` for the terms `cN a b` of the goal whose operands `omega`
shows to lie below `2 ^ Z` (`Z` read from a term `cB Z` of the goal). Each distinct operand is
bounded once, in the context of the goal. -/
elab "cn_bounds" : tactic => withMainContext do
  let t ← instantiateMVars (← getMainTarget)
  let r ← IO.mkRef (#[] : Array Expr)
  forEachExpr t fun s => do
    if s.isAppOfArity ``Graded.Exec.cB 1 || s.isAppOfArity ``Graded.Exec.cN 2 then
      r.modify (·.push s)
  let mut zs : Array Expr := #[]
  let mut ps : Array (Expr × Expr) := #[]
  for e in (← r.get) do
    if e.isAppOfArity ``Graded.Exec.cB 1 then
      if !(zs.contains e.appArg!) then zs := zs.push e.appArg!
    if e.isAppOfArity ``Graded.Exec.cN 2 then
      let p := (e.appFn!.appArg!, e.appArg!)
      if !(ps.contains p) then ps := ps.push p
  let some Z := zs[0]? | throwError "cn_bounds: no term cB Z in the goal"
  let pw ← mkAppM ``HPow.hPow #[mkNatLit 2, Z]
  -- bound every distinct operand once
  let mut ops : Array Expr := #[]
  for (a, b) in ps do
    if !(ops.contains a) then ops := ops.push a
    if !(ops.contains b) then ops := ops.push b
  let mut prf : Array (Expr × Expr) := #[]
  for x in ops do
    let gx ← mkFreshExprMVar (← mkAppM ``LT.lt #[x, pw])
    let ok ← (do
      let r1 ← Tactic.run gx.mvarId! (evalTactic (← `(tactic| omega)))
      pure r1.isEmpty) <|> pure false
    if ok then prf := prf.push (x, gx)
  for (a, b) in ps do
    match prf.find? (·.1 == a), prf.find? (·.1 == b) with
    | some (_, ga), some (_, gb) =>
      let pf ← mkAppM ``Graded.Exec.cN_le_cB #[ga, gb]
      let ty ← inferType pf
      liftMetaTactic fun g => do
        let g' ← g.assert `hcn ty pf
        let (_, g'') ← g'.intro1P
        pure [g'']
    | _, _ => pure ()

open Exec

/-! ### The sizes and the offsets -/

/-- **The sizes of the wires of one colour operation** (`Level.CWg`): the read-only region, the
address widths, the child work, the child data, the scratch, the resource registers and the work
wires of the three computed-bit registers. -/
structure CWgN where
  nRo : ℕ
  h : ℕ
  j : ℕ
  nCW : ℕ
  nCD : ℕ
  nSc : ℕ
  nb : ℕ
  wr : ℕ
  n1 : ℕ
  n2 : ℕ
  n3 : ℕ

namespace CWgN

/-- The sizes of `Level.CWg Ro h j CW CD Sc nb wr n1 n2 n3` from the explicit rankings. -/
def of (Ro : Type) [Rk Ro] (h j : ℕ) (CW CD Sc : Type) [Rk CW] [Rk CD] [Rk Sc]
    (nb wr n1 n2 n3 : ℕ) : CWgN :=
  ⟨Rk.card Ro, h, j, Rk.card CW, Rk.card CD, Rk.card Sc, nb, wr, n1, n2, n3⟩

variable (P : CWgN)

/-- The number of signal wires of the selected child (`WQ`). -/
def wq : ℕ := P.h + P.j + P.nCW
/-- The number of signal wires of the node (`WN`). -/
def wn : ℕ := 3 + P.wq
/-- The number of graded data wires (`DQ`). -/
def dq : ℕ := 1 + (P.h + P.j + P.nCD)
/-- The number of persistent wires (`PPg`). -/
def pp : ℕ := P.nRo + 6 + (P.wn + P.dq)
/-- The offset of the first computed-bit register. -/
def l1o : ℕ := P.pp + (P.nSc + (2 + 3 * (P.nb * (P.wr + P.wr))))
/-- **The number of wires** of `Level.CWg`. -/
def card : ℕ := P.l1o + ((6 + P.n1) + ((1 + P.n2) + (1 + P.n3)))
/-- A bound on every number used by the rank functions. -/
def sz : ℕ := P.card + P.nb + (P.wr + P.wr) + 8

end CWgN

/-- **The offsets of the blocks of wires** of `Level.CWg`. -/
structure CWgO where
  nRo : ℕ
  md4 : ℕ
  nd : ℕ
  rr : ℕ
  rrh : ℕ
  cw : ℕ
  g : ℕ
  p : ℕ
  cd : ℕ
  h : ℕ
  hj : ℕ
  wn : ℕ
  nCW : ℕ
  nCWD : ℕ
  pp : ℕ
  mu : ℕ
  rs : ℕ
  ww : ℕ
  blk : ℕ
  l1 : ℕ
  l2 : ℕ
  l3 : ℕ

namespace CWgO

/-- The offsets of the sizes `P`. -/
def ofN (P : CWgN) : CWgO where
  nRo := P.nRo
  md4 := P.nRo + 4
  nd := P.nRo + 6
  rr := P.nRo + 6 + 3
  rrh := P.nRo + 6 + 3 + P.h
  cw := P.nRo + 6 + 3 + (P.h + P.j)
  g := P.nRo + 6 + P.wn
  p := P.nRo + 6 + P.wn + 1
  cd := P.nRo + 6 + P.wn + 1 + (P.h + P.j)
  h := P.h
  hj := P.h + P.j
  wn := P.wn
  nCW := P.nCW
  nCWD := P.nCW + P.nCD
  pp := P.pp
  mu := P.pp + P.nSc
  rs := P.pp + P.nSc + 2
  ww := P.wr + P.wr
  blk := P.nb * (P.wr + P.wr)
  l1 := P.l1o
  l2 := P.l1o + (6 + P.n1)
  l3 := P.l1o + (6 + P.n1) + (1 + P.n2)

end CWgO

namespace Level

namespace CWg

/-- **The counted offsets** of the sizes `P`. -/
def offC (P : CWgN) : Cnt CWgO := do
  let md4 ← addN P.nRo 4
  let nd ← addN P.nRo 6
  let rr ← addN nd 3
  let rrh ← addN rr P.h
  let hj ← addN P.h P.j
  let cw ← addN rr hj
  let wq ← addN hj P.nCW
  let wn ← addN 3 wq
  let g ← addN nd wn
  let p ← addN g 1
  let cd ← addN p hj
  let nCWD ← addN P.nCW P.nCD
  let hjd ← addN hj P.nCD
  let dq ← addN 1 hjd
  let wd ← addN wn dq
  let pp ← addN nd wd
  let mu ← addN pp P.nSc
  let rs ← addN mu 2
  let ww ← addN P.wr P.wr
  let blk ← mulC P.nb ww
  let b3 ← mulC 3 blk
  let l1 ← addN rs b3
  let s1 ← addN 6 P.n1
  let l2 ← addN l1 s1
  let s2 ← addN 1 P.n2
  let l3 ← addN l2 s2
  pure ⟨P.nRo, md4, nd, rr, rrh, cw, g, p, cd, P.h, hj, wn, P.nCW, nCWD, pp, mu, rs, ww, blk, l1,
    l2, l3⟩

theorem offC_val (P : CWgN) : (offC P).val = CWgO.ofN P := by
  simp only [offC, val_bind, addN_val, mulC_val, val_pure, CWgO.ofN, CWgN.l1o, CWgN.pp, CWgN.wn,
    CWgN.wq, CWgN.dq]
  congr 1 <;> ring

theorem offC_cost_le {Z : ℕ} (P : CWgN) (hP : P.sz < 2 ^ Z) : (offC P).cost ≤ 26 * cB Z := by
  simp only [CWgN.sz, CWgN.card, CWgN.l1o, CWgN.pp, CWgN.wn, CWgN.wq, CWgN.dq] at hP
  simp only [offC, cost_bind, addN_cost, addN_val, mulC_cost, mulC_val, cost_pure]
  have hb : P.nb * (P.wr + P.wr) ≤ 3 * (P.nb * (P.wr + P.wr)) := by omega
  cn_bounds
  clear hP hb
  linarith

/-! ### The named wires -/

section Ranks

variable (O : CWgO)

/-- The read-only region `labC i`: rank `rk i`. -/
def labCR (r : ℕ) : Cnt ℕ := pure r
/-- The selector `selC s`. -/
def selCR (s : ℕ) : Cnt ℕ := addN O.nRo s
/-- The direction and the enable `mdC i`. -/
def mdCR (i : ℕ) : Cnt ℕ := addN O.md4 i
/-- The node's wire `nodC v` of rank `r` in `WN ⊕ DQ`. -/
def nodCR (r : ℕ) : Cnt ℕ := addN O.nd r
/-- The coin `coinC c`. -/
def coinCR (c : ℕ) : Cnt ℕ := addN O.nd c
/-- The flag `flagC`. -/
def flagCR : Cnt ℕ := addN O.nd 2
/-- The second address register `rC v`. -/
def rCR (r : ℕ) : Cnt ℕ := addN O.rr r
/-- The child work `cwC x`. -/
def cwCR (r : ℕ) : Cnt ℕ := addN O.cw r
/-- The grade `gC`. -/
def gCR : Cnt ℕ := pure O.g
/-- The first address register `pC v`. -/
def pCR (r : ℕ) : Cnt ℕ := addN O.p r
/-- The child data `cdC d`. -/
def cdCR (r : ℕ) : Cnt ℕ := addN O.cd r
/-- The scratch `scC v`. -/
def scCR (r : ℕ) : Cnt ℕ := addN O.pp r
/-- The calls' mode wire `muC i`. -/
def muCR (i : ℕ) : Cnt ℕ := addN O.mu i
/-- The resource bit `resC d b k`. -/
def resCR (d b k : ℕ) : Cnt ℕ := do
  let x ← mulC O.blk d
  let y ← mulC O.ww b
  let z ← addN k y
  let s ← addN z x
  addN O.rs s
/-- The first computed-bit register `l1C v`. -/
def l1CR (r : ℕ) : Cnt ℕ := addN O.l1 r
/-- The second computed-bit register `l2C v`. -/
def l2CR (r : ℕ) : Cnt ℕ := addN O.l2 r
/-- The third computed-bit register `l3C v`. -/
def l3CR (r : ℕ) : Cnt ℕ := addN O.l3 r
/-- The read-only region and the modes `rmC x`. -/
def rmCR (r : ℕ) : Cnt ℕ := do
  let c ← ltC r O.nRo
  if c then pure r else do
    let s ← subC r O.nRo
    addN O.md4 s
/-- The child wires `qL x` (child work, then child data). -/
def qLR (r : ℕ) : Cnt ℕ := do
  let c ← ltC r O.nCW
  if c then addN O.cw r else do
    let s ← subC r O.nCW
    addN O.cd s
/-- The compact address among the node's wires `adN x`, as a rank in `WN ⊕ DQ`. -/
def adNR (r : ℕ) : Cnt ℕ := do
  let c ← ltC r O.hj
  if c then do
    let a ← addN O.wn 1
    addN a r
  else do
    let s ← subC r O.hj
    let a ← addN 3 O.h
    addN a s
/-- The compact address wires `adC x`. -/
def adCR (r : ℕ) : Cnt ℕ := do
  let c ← ltC r O.hj
  if c then addN O.p r else do
    let s ← subC r O.hj
    addN O.rrh s
/-- The selected-child space `qC v`. -/
def qCR (r : ℕ) : Cnt ℕ := addN O.rr r
/-- The flag ⊕ coins ⊕ selected-child wires `gN v` (`Prog.eP` preserves ranks). -/
def gNR (r : ℕ) : Cnt ℕ := addN O.nd r
/-- The computed enable of the call `enC`. -/
def enCR : Cnt ℕ := pure O.l2
/-- The enable of the call of `Q_t`, `qeC`. -/
def qeCR : Cnt ℕ := pure O.l1
/-- The inputs of the colour test `inpCol k`. -/
def inpColR (k : ℕ) : Cnt ℕ := do
  let c ← ltC k 1
  if c then pure O.l1 else do
    let k₁ ← subC k 1
    let c₂ ← ltC k₁ O.h
    if c₂ then addN O.p k₁ else do
      let k₂ ← subC k₁ O.h
      addN O.rr k₂
/-- The register of the colour test `l2W t v`. -/
def l2WR (r : ℕ) : Cnt ℕ := addN O.l2 r
/-- The inputs of the branch controls `inpB k`. -/
def inpBR (k : ℕ) : Cnt ℕ := do
  let c ← ltC k 2
  if c then addN O.md4 k else do
    let k₁ ← subC k 2
    let c₂ ← ltC k₁ 2
    if c₂ then addN O.nd k₁ else do
      let k₂ ← subC k₁ 2
      addN O.nRo k₂
/-- The register of the branch controls `l1W df v`. -/
def l1WR (r : ℕ) : Cnt ℕ := addN O.l1 r
/-- An output of the branch controls `outC o`. -/
def outCR (o : ℕ) : Cnt ℕ := addN O.l1 o
/-- The inputs of the reflection test `inpR k`. -/
def inpRR (k : ℕ) : Cnt ℕ := do
  let c ← ltC k 1
  if c then addN O.md4 1 else do
    let k₁ ← subC k 1
    addN O.nd k₁
/-- The register of the reflection test `l3W v`. -/
def l3WR (r : ℕ) : Cnt ℕ := addN O.l3 r

/-- **The placement of call `d`** (`CWg.callG ro ad d`) on the ranks of the wires of a call
`CallW Rc Li (CW ⊕ CD) nb wr Sc`, from counted rank functions `roR`, `adR` of the embeddings. -/
def callGR (nRc Li : ℕ) (roR adR : ℕ → Cnt ℕ) (d r : ℕ) : Cnt ℕ := do
  let c₁ ← ltC r nRc
  if c₁ then do
    let x ← roR r
    rmCR O x
  else do
    let r₁ ← subC r nRc
    let c₂ ← ltC r₁ Li
    if c₂ then do
      let x ← adR r₁
      adCR O x
    else do
      let r₂ ← subC r₁ Li
      let c₃ ← ltC r₂ 2
      if c₃ then muCR O r₂ else do
        let r₃ ← subC r₂ 2
        let c₄ ← ltC r₃ O.nCWD
        if c₄ then qLR O r₃ else do
          let r₄ ← subC r₃ O.nCWD
          let c₅ ← ltC r₄ O.blk
          if c₅ then do
            let b ← divC r₄ O.ww
            let k ← modC r₄ O.ww
            resCR O d b k
          else do
            let r₅ ← subC r₄ O.blk
            scCR O r₅

end Ranks

/-! ### Value lemmas -/

section Val

variable (Ro : Type) [Rk Ro] (h j : ℕ) (CW CD Sc : Type) [Rk CW] [Rk CD] [Rk Sc]
  (nb wr n1 n2 n3 : ℕ)

local notation "𝒪" => CWgO.ofN (CWgN.of Ro h j CW CD Sc nb wr n1 n2 n3)
local notation "𝒲" => Graded.Level.CWg Ro h j CW CD Sc nb wr n1 n2 n3

/-- The rank of a wire of `CWg`, as a natural number. -/
local notation "ρ" x => ((Rk.rk (x : 𝒲) : Fin (Rk.card 𝒲)) : ℕ)

theorem labCR_val (i : Ro) :
    (labCR (Rk.rk i)).val = ρ (Graded.Level.CWg.labC Ro h j CW CD Sc nb wr n1 n2 n3 i) := rfl

theorem selCR_val (s : Fin 4) :
    (selCR 𝒪 s).val = ρ (Graded.Level.CWg.selC Ro h j CW CD Sc nb wr n1 n2 n3 s) := rfl

theorem mdCR_val (i : Fin 2) :
    (mdCR 𝒪 i).val = ρ (Graded.Level.CWg.mdC Ro h j CW CD Sc nb wr n1 n2 n3 i) := by
  show (𝒪).md4 + i = Rk.card Ro + (4 + i)
  simp only [CWgO.ofN, CWgN.of]
  omega

theorem nodCR_val (v : Prog.WN h j CW ⊕ Prog.DQ h j CD) :
    (nodCR 𝒪 (Rk.rk v)).val = ρ (Graded.Level.CWg.nodC Ro h j CW CD Sc nb wr n1 n2 n3 v) := by
  show (𝒪).nd + Rk.rk v = Rk.card Ro + (4 + 2) + Rk.rk v
  rfl

theorem coinCR_val (c : Fin 2) :
    (coinCR 𝒪 c).val = ρ (Graded.Level.CWg.coinC Ro h j CW CD Sc nb wr n1 n2 n3 c) := rfl

theorem flagCR_val :
    (flagCR 𝒪).val = ρ (Graded.Level.CWg.flagC Ro h j CW CD Sc nb wr n1 n2 n3) := rfl

theorem rCR_val (v : Prog.FW h j) :
    (rCR 𝒪 (Rk.rk v)).val = ρ (Graded.Level.CWg.rC Ro h j CW CD Sc nb wr n1 n2 n3 v) := by
  show (𝒪).rr + Rk.rk v = Rk.card Ro + (4 + 2) + (2 + (1 + Rk.rk v))
  simp only [CWgO.ofN, CWgN.of]
  omega

theorem cwCR_val (x : CW) :
    (cwCR 𝒪 (Rk.rk x)).val = ρ (Graded.Level.CWg.cwC Ro h j CW CD Sc nb wr n1 n2 n3 x) := by
  show (𝒪).cw + Rk.rk x = Rk.card Ro + (4 + 2) + (2 + (1 + ((h + j) + Rk.rk x)))
  simp only [CWgO.ofN, CWgN.of]
  omega

theorem gCR_val : (gCR 𝒪).val = ρ (Graded.Level.CWg.gC Ro h j CW CD Sc nb wr n1 n2 n3) := by
  show (𝒪).g = Rk.card Ro + (4 + 2) + ((2 + (1 + ((h + j) + Rk.card CW))) + 0)
  simp only [CWgO.ofN, CWgN.of, CWgN.wn, CWgN.wq]
  omega

theorem pCR_val (v : Prog.FW h j) :
    (pCR 𝒪 (Rk.rk v)).val = ρ (Graded.Level.CWg.pC Ro h j CW CD Sc nb wr n1 n2 n3 v) := by
  show (𝒪).p + Rk.rk v = Rk.card Ro + (4 + 2) + ((2 + (1 + ((h + j) + Rk.card CW))) +
    (1 + Rk.rk v))
  simp only [CWgO.ofN, CWgN.of, CWgN.wn, CWgN.wq]
  omega

theorem cdCR_val (d : CD) :
    (cdCR 𝒪 (Rk.rk d)).val = ρ (Graded.Level.CWg.cdC Ro h j CW CD Sc nb wr n1 n2 n3 d) := by
  show (𝒪).cd + Rk.rk d = Rk.card Ro + (4 + 2) + ((2 + (1 + ((h + j) + Rk.card CW))) +
    (1 + ((h + j) + Rk.rk d)))
  simp only [CWgO.ofN, CWgN.of, CWgN.wn, CWgN.wq]
  omega

lemma pp_eq : (CWgN.of Ro h j CW CD Sc nb wr n1 n2 n3).pp =
    Rk.card (Level.PPg Ro h j CW CD) := by
  show _ = Rk.card Ro + (4 + 2) + ((2 + (1 + ((h + j) + Rk.card CW))) +
    (1 + ((h + j) + Rk.card CD)))
  simp only [CWgN.pp, CWgN.of, CWgN.wn, CWgN.wq, CWgN.dq]
  omega

theorem scCR_val (v : Sc) :
    (scCR 𝒪 (Rk.rk v)).val = ρ (Graded.Level.CWg.scC Ro h j CW CD Sc nb wr n1 n2 n3 v) := by
  show (𝒪).pp + Rk.rk v = Rk.card (Level.PPg Ro h j CW CD) + Rk.rk v
  rw [← pp_eq Ro h j CW CD Sc nb wr n1 n2 n3]
  rfl

theorem muCR_val (i : Fin 2) :
    (muCR 𝒪 i).val = ρ (Graded.Level.CWg.muC Ro h j CW CD Sc nb wr n1 n2 n3 i) := by
  show (𝒪).mu + i = Rk.card (Level.PPg Ro h j CW CD) + (Rk.card Sc + i)
  rw [← pp_eq Ro h j CW CD Sc nb wr n1 n2 n3]
  simp only [CWgO.ofN, CWgN.of]
  omega

theorem resCR_val (d : Fin 3) (b : Fin nb) (k : Fin (wr + wr)) :
    (resCR 𝒪 d b k).val = ρ (Graded.Level.CWg.resC Ro h j CW CD Sc nb wr n1 n2 n3 d b k) := by
  show _ = Rk.card (Level.PPg Ro h j CW CD) + (Rk.card Sc + (2 +
    (Rk.rk ((d, b, k) : Fin 3 × (Fin nb × Fin (wr + wr))) : ℕ)))
  rw [← pp_eq Ro h j CW CD Sc nb wr n1 n2 n3, Rk.rk_pair, Rk.rk_pair]
  simp only [resCR, val_bind, mulC_val, addN_val, CWgO.ofN, CWgN.of, Rk.rk_fin, Rk.card_prod,
    Rk.card_fin]
  ring

theorem l1CR_val (v : Fin 6 ⊕ Fin n1) :
    (l1CR 𝒪 (Rk.rk v)).val = ρ (Graded.Level.CWg.l1C Ro h j CW CD Sc nb wr n1 n2 n3 v) := by
  show (𝒪).l1 + Rk.rk v = Rk.card (Level.PPg Ro h j CW CD) + (Rk.card Sc + (2 +
    (3 * (nb * (wr + wr)) + Rk.rk v)))
  rw [← pp_eq Ro h j CW CD Sc nb wr n1 n2 n3]
  simp only [CWgO.ofN, CWgN.of, CWgN.l1o]
  omega

theorem l2CR_val (v : Fin 1 ⊕ Fin n2) :
    (l2CR 𝒪 (Rk.rk v)).val = ρ (Graded.Level.CWg.l2C Ro h j CW CD Sc nb wr n1 n2 n3 v) := by
  show (𝒪).l2 + Rk.rk v = Rk.card (Level.PPg Ro h j CW CD) + (Rk.card Sc + (2 +
    (3 * (nb * (wr + wr)) + ((6 + n1) + Rk.rk v))))
  rw [← pp_eq Ro h j CW CD Sc nb wr n1 n2 n3]
  simp only [CWgO.ofN, CWgN.of, CWgN.l1o]
  omega

theorem l3CR_val (v : Fin 1 ⊕ Fin n3) :
    (l3CR 𝒪 (Rk.rk v)).val = ρ (Graded.Level.CWg.l3C Ro h j CW CD Sc nb wr n1 n2 n3 v) := by
  show (𝒪).l3 + Rk.rk v = Rk.card (Level.PPg Ro h j CW CD) + (Rk.card Sc + (2 +
    (3 * (nb * (wr + wr)) + ((6 + n1) + ((1 + n2) + Rk.rk v)))))
  rw [← pp_eq Ro h j CW CD Sc nb wr n1 n2 n3]
  simp only [CWgO.ofN, CWgN.of, CWgN.l1o]
  omega

theorem rmCR_val (x : Ro ⊕ Fin 2) :
    (rmCR 𝒪 (Rk.rk x)).val = ρ (Graded.Level.CWg.rmC Ro h j CW CD Sc nb wr n1 n2 n3 x) := by
  rcases x with i | i
  · have hi := (Rk.rk i).isLt
    have e : ((Rk.rk (Sum.inl i : Ro ⊕ Fin 2) : Fin _) : ℕ) = Rk.rk i := rfl
    simp only [rmCR, val_bind, ltC_val, e, CWgO.ofN, CWgN.of, hi, decide_true, if_true, val_pure]
    rfl
  · have e : ((Rk.rk (Sum.inr i : Ro ⊕ Fin 2) : Fin _) : ℕ) = Rk.card Ro + i := rfl
    have hne : ¬ (Rk.card Ro + (i : ℕ) < Rk.card Ro) := by omega
    simp only [rmCR, val_bind, ltC_val, e, CWgO.ofN, CWgN.of, hne, decide_false,
      Bool.false_eq_true, if_false, subC_val, addN_val]
    show Rk.card Ro + 4 + (Rk.card Ro + i - Rk.card Ro) = Rk.card Ro + (4 + i)
    omega

theorem qLR_val (x : CW ⊕ CD) :
    (qLR 𝒪 (Rk.rk x)).val = ρ (Graded.Level.CWg.qL Ro h j CW CD Sc nb wr n1 n2 n3 x) := by
  rcases x with a | a
  · have ha := (Rk.rk a).isLt
    have e : ((Rk.rk (Sum.inl a : CW ⊕ CD) : Fin _) : ℕ) = Rk.rk a := rfl
    simp only [qLR, val_bind, ltC_val, e, CWgO.ofN, CWgN.of, ha, decide_true, if_true]
    exact cwCR_val Ro h j CW CD Sc nb wr n1 n2 n3 a
  · have e : ((Rk.rk (Sum.inr a : CW ⊕ CD) : Fin _) : ℕ) = Rk.card CW + Rk.rk a := rfl
    have hne : ¬ (Rk.card CW + (Rk.rk a : ℕ) < Rk.card CW) := by omega
    simp only [qLR, val_bind, ltC_val, e, CWgO.ofN, CWgN.of, hne, decide_false,
      Bool.false_eq_true, if_false, subC_val]
    rw [show Rk.card CW + (Rk.rk a : ℕ) - Rk.card CW = Rk.rk a by omega]
    exact cdCR_val Ro h j CW CD Sc nb wr n1 n2 n3 a

theorem adNR_val (x : LeafCall.AdG h j) :
    (adNR 𝒪 (Rk.rk x)).val =
      ((Rk.rk (Graded.Level.CWg.adN (CW := CW) (CD := CD) x) : Fin _) : ℕ) := by
  rcases x with v | u
  · have hv := (Rk.rk v).isLt
    have e : ((Rk.rk (Sum.inl v : LeafCall.AdG h j) : Fin _) : ℕ) = Rk.rk v := rfl
    have hv' : (Rk.rk v : ℕ) < h + j := hv
    simp only [adNR, val_bind, ltC_val, e, CWgO.ofN, CWgN.of, hv', decide_true, if_true,
      addN_val]
    show (CWgN.of Ro h j CW CD Sc nb wr n1 n2 n3).wn + 1 + Rk.rk v =
      (2 + (1 + ((h + j) + Rk.card CW))) + (1 + Rk.rk v)
    simp only [CWgN.of, CWgN.wn, CWgN.wq]
    omega
  · have e : ((Rk.rk (Sum.inr u : LeafCall.AdG h j) : Fin _) : ℕ) = (h + j) + u := rfl
    have hne : ¬ (h + j + (u : ℕ) < h + j) := by omega
    simp only [adNR, val_bind, ltC_val, e, CWgO.ofN, CWgN.of, hne, decide_false,
      Bool.false_eq_true, if_false, subC_val, addN_val]
    show 3 + h + (h + j + u - (h + j)) = 2 + (1 + (h + u))
    omega

theorem adCR_val (x : LeafCall.AdG h j) :
    (adCR 𝒪 (Rk.rk x)).val = ρ (Graded.Level.CWg.adC (Ro := Ro) (CW := CW) (CD := CD)
      (Sc := Sc) (nb := nb) (wr := wr) (n1 := n1) (n2 := n2) (n3 := n3) x) := by
  rcases x with v | u
  · have hv := (Rk.rk v).isLt
    have e : ((Rk.rk (Sum.inl v : LeafCall.AdG h j) : Fin _) : ℕ) = Rk.rk v := rfl
    have hv' : (Rk.rk v : ℕ) < h + j := hv
    simp only [adCR, val_bind, ltC_val, e, CWgO.ofN, CWgN.of, hv', decide_true, if_true]
    exact pCR_val Ro h j CW CD Sc nb wr n1 n2 n3 v
  · have e : ((Rk.rk (Sum.inr u : LeafCall.AdG h j) : Fin _) : ℕ) = (h + j) + u := rfl
    have hne : ¬ (h + j + (u : ℕ) < h + j) := by omega
    simp only [adCR, val_bind, ltC_val, e, CWgO.ofN, CWgN.of, hne, decide_false,
      Bool.false_eq_true, if_false, subC_val, addN_val]
    show Rk.card Ro + 6 + 3 + h + (h + j + u - (h + j)) =
      Rk.card Ro + (4 + 2) + (2 + (1 + (h + u)))
    omega

theorem qCR_val (v : Prog.XQ h j CW CD) :
    (qCR 𝒪 (Rk.rk v)).val = ρ (Graded.Level.CWg.qC (Ro := Ro) (CW := CW) (CD := CD) (Sc := Sc)
      (nb := nb) (wr := wr) (n1 := n1) (n2 := n2) (n3 := n3) v) := by
  rcases v with w | x
  · show Rk.card Ro + 6 + 3 + Rk.rk w = Rk.card Ro + (4 + 2) + (2 + (1 + Rk.rk w))
    omega
  · show Rk.card Ro + 6 + 3 + (Rk.card (Prog.WQ h j CW) + Rk.rk x) =
      Rk.card Ro + (4 + 2) + ((2 + (1 + Rk.card (Prog.WQ h j CW))) + Rk.rk x)
    omega

theorem gNR_val (v : Fin 2 ⊕ (Unit ⊕ Prog.XQ h j CW CD)) :
    (gNR 𝒪 (Rk.rk v)).val = ρ (Graded.Level.CWg.gN Ro h j CW CD Sc nb wr n1 n2 n3 v) := by
  rcases v with b | (u | (w | x))
  · rfl
  · rfl
  · rfl
  · show Rk.card Ro + 6 + (2 + (1 + (Rk.card (Prog.WQ h j CW) + Rk.rk x))) =
      Rk.card Ro + (4 + 2) + ((2 + (1 + Rk.card (Prog.WQ h j CW))) + Rk.rk x)
    omega

/-! #### The inputs and registers of the computed bits -/

theorem enCR_val :
    (enCR (CWgO.ofN (CWgN.of Ro h j CW CD Sc nb wr n1 (2 * h) n3))).val =
      ((Rk.rk (Graded.Level.CWg.enC Ro h j CW CD Sc nb wr n1 n3) : Fin _) : ℕ) := by
  exact l2CR_val Ro h j CW CD Sc nb wr n1 (2 * h) n3 (.inl 0)

theorem qeCR_val :
    (qeCR (CWgO.ofN (CWgN.of Ro h j CW CD Sc nb wr n1 (2 * h) n3))).val =
      ((Rk.rk (Graded.Level.CWg.qeC Ro h j CW CD Sc nb wr n1 n3) : Fin _) : ℕ) := by
  exact l1CR_val Ro h j CW CD Sc nb wr n1 (2 * h) n3 (.inl 0)

theorem inpColR_val (k : Fin (2 * h + 1)) :
    (inpColR (CWgO.ofN (CWgN.of Ro h j CW CD Sc nb wr n1 (2 * h) n3)) k).val =
      ((Rk.rk (Graded.Level.CWg.inpCol Ro h j CW CD Sc nb wr n1 n3 k) : Fin _) : ℕ) := by
  obtain ⟨c, rfl⟩ : ∃ c, Colour.eIQ h c = k := ⟨(Colour.eIQ h).symm k, by simp⟩
  simp only [Graded.Level.CWg.inpCol, Function.comp_apply, Equiv.symm_apply_apply]
  rcases c with z | (i | i)
  · rw [show z = 0 from Subsingleton.elim _ _, Colour.val_eIQ_e]
    exact qeCR_val Ro h j CW CD Sc nb wr n1 n3
  · rw [Colour.val_eIQ_p]
    have hi : ¬ (1 + (i : ℕ) < 1) := by omega
    simp only [inpColR, val_bind, ltC_val, hi, decide_false, Bool.false_eq_true, if_false,
      subC_val, Nat.add_sub_cancel_left, CWgO.ofN, CWgN.of, i.isLt, decide_true, if_true,
      Sum.elim_inl, Sum.elim_inr]
    exact pCR_val Ro h j CW CD Sc nb wr n1 (2 * h) n3 (.inl i)
  · rw [Colour.val_eIQ_r]
    have hi : ¬ (1 + (h + (i : ℕ)) < 1) := by omega
    have hi' : ¬ (h + (i : ℕ) < h) := by omega
    simp only [inpColR, val_bind, ltC_val, hi, decide_false, Bool.false_eq_true, if_false,
      subC_val, Nat.add_sub_cancel_left, CWgO.ofN, CWgN.of, hi', Sum.elim_inr]
    exact rCR_val Ro h j CW CD Sc nb wr n1 (2 * h) n3 (.inl i)

theorem l2WR_val (t : Fin h → Bool) (v : Fin 1 ⊕ Fin (Colour.colQGates h t).length) :
    (l2WR (CWgO.ofN (CWgN.of Ro h j CW CD Sc nb wr n1 (2 * h) n3)) (Rk.rk v)).val =
      ((Rk.rk (Graded.Level.CWg.l2W Ro h j CW CD Sc nb wr n1 n3 t v) : Fin _) : ℕ) := by
  have := l2CR_val Ro h j CW CD Sc nb wr n1 (2 * h) n3
    (Sum.map id (finCongr (Colour.length_colQGates h t)) v)
  rw [show ((Rk.rk (Sum.map id (finCongr (Colour.length_colQGates h t)) v) : Fin _) : ℕ) =
    ((Rk.rk v : Fin _) : ℕ) by rcases v with v | v <;> rfl] at this
  exact this

theorem inpBR_val (k : Fin 8) :
    (inpBR (CWgO.ofN (CWgN.of Ro h j CW CD Sc nb wr 23 (2 * h) n3)) k).val =
      ((Rk.rk (Graded.Level.CWg.inpB Ro h j CW CD Sc nb wr n3 k) : Fin _) : ℕ) := by
  obtain ⟨c, rfl⟩ : ∃ c, Colour.eIB c = k := ⟨Colour.eIB.symm k, by simp⟩
  simp only [Graded.Level.CWg.inpB, Function.comp_apply, Equiv.symm_apply_apply]
  rcases c with i | (i | i)
  · have e : ((Colour.eIB (.inl i) : Fin 8) : ℕ) = i := rfl
    simp only [inpBR, e, val_bind, ltC_val, i.isLt, decide_true, if_true, Sum.elim_inl]
    exact mdCR_val Ro h j CW CD Sc nb wr 23 (2 * h) n3 i
  · have e : ((Colour.eIB (.inr (.inl i)) : Fin 8) : ℕ) = 2 + i := rfl
    have h1 : ¬ (2 + (i : ℕ) < 2) := by omega
    simp only [inpBR, e, val_bind, ltC_val, h1, decide_false, Bool.false_eq_true, if_false,
      subC_val, Nat.add_sub_cancel_left, i.isLt, decide_true, if_true, Sum.elim_inl,
      Sum.elim_inr]
    exact coinCR_val Ro h j CW CD Sc nb wr 23 (2 * h) n3 i
  · have e : ((Colour.eIB (.inr (.inr i)) : Fin 8) : ℕ) = 2 + (2 + i) := rfl
    have h1 : ¬ (2 + (2 + (i : ℕ)) < 2) := by omega
    have h2 : ¬ (2 + (i : ℕ) < 2) := by omega
    simp only [inpBR, e, val_bind, ltC_val, h1, h2, decide_false, Bool.false_eq_true, if_false,
      subC_val, Nat.add_sub_cancel_left, Sum.elim_inr]
    exact selCR_val Ro h j CW CD Sc nb wr 23 (2 * h) n3 i

theorem l1WR_val (df : Bool) (v : Fin 6 ⊕ Fin (Colour.brGates df).length) :
    (l1WR (CWgO.ofN (CWgN.of Ro h j CW CD Sc nb wr 23 (2 * h) n3)) (Rk.rk v)).val =
      ((Rk.rk (Graded.Level.CWg.l1W Ro h j CW CD Sc nb wr n3 df v) : Fin _) : ℕ) := by
  have := l1CR_val Ro h j CW CD Sc nb wr 23 (2 * h) n3
    (Sum.map id (finCongr (Colour.length_brGates df)) v)
  rw [show ((Rk.rk (Sum.map id (finCongr (Colour.length_brGates df)) v) : Fin _) : ℕ) =
    ((Rk.rk v : Fin _) : ℕ) by rcases v with v | v <;> rfl] at this
  exact this

theorem outCR_val (o : Fin 6) :
    (outCR (CWgO.ofN (CWgN.of Ro h j CW CD Sc nb wr 23 (2 * h) n3)) o).val =
      ((Rk.rk (Graded.Level.CWg.outC Ro h j CW CD Sc nb wr n3 o) : Fin _) : ℕ) :=
  l1CR_val Ro h j CW CD Sc nb wr 23 (2 * h) n3 (.inl o)

/-- **The signal wires enumerated by their ranks** (`Level.eWNg`): the wire of index `i` has
rank `i`. -/
theorem rk_eWNg [Fintype CW] [DecidableEq CW] (i : Fin (Level.nWg h j CW)) :
    ((Rk.rk (Level.eWNg i : Prog.WN h j CW) : Fin _) : ℕ) = i :=
  rk_eqvOfCard_symm _ i

theorem inpRR_val [Fintype CW] [DecidableEq CW] (k : Fin (1 + Level.nWg h j CW)) :
    (inpRR (CWgO.ofN (CWgN.of Ro h j CW CD Sc nb wr 23 (2 * h) (Level.nWg h j CW))) k).val =
      ((Rk.rk (Graded.Level.CWg.inpR Ro h j CW CD Sc nb wr k) : Fin _) : ℕ) := by
  obtain ⟨c, rfl⟩ : ∃ c, Colour.eIA (Level.nWg h j CW) c = k :=
    ⟨(Colour.eIA (Level.nWg h j CW)).symm k, by simp⟩
  simp only [Graded.Level.CWg.inpR, Function.comp_apply, Equiv.symm_apply_apply]
  rcases c with z | i
  · have e : ((Colour.eIA (Level.nWg h j CW) (.inl z) : Fin _) : ℕ) = 0 := by
      rw [show z = 0 from Subsingleton.elim _ _]; rfl
    simp only [inpRR, e, val_bind, ltC_val, Nat.zero_lt_one, decide_true, if_true,
      Sum.elim_inl]
    exact mdCR_val Ro h j CW CD Sc nb wr 23 (2 * h) (Level.nWg h j CW) 1
  · have e : ((Colour.eIA (Level.nWg h j CW) (.inr i) : Fin _) : ℕ) = 1 + i := rfl
    have h1 : ¬ (1 + (i : ℕ) < 1) := by omega
    simp only [inpRR, e, val_bind, ltC_val, h1, decide_false, Bool.false_eq_true, if_false,
      subC_val, Nat.add_sub_cancel_left, Sum.elim_inr]
    have := nodCR_val Ro h j CW CD Sc nb wr 23 (2 * h) (Level.nWg h j CW)
      (.inl (Level.eWNg i))
    rw [show ((Rk.rk (Sum.inl (Level.eWNg i) : Prog.WN h j CW ⊕ Prog.DQ h j CD) : Fin _) : ℕ) =
      i from rk_eWNg h j CW i] at this
    exact this

theorem l3WR_val [Fintype CW] (v : Fin 1 ⊕ Fin (Colour.andGates (Level.nWg h j CW)).length) :
    (l3WR (CWgO.ofN (CWgN.of Ro h j CW CD Sc nb wr 23 (2 * h) (Level.nWg h j CW)))
      (Rk.rk v)).val = ((Rk.rk (Graded.Level.CWg.l3W Ro h j CW CD Sc nb wr v) : Fin _) : ℕ) := by
  have := l3CR_val Ro h j CW CD Sc nb wr 23 (2 * h) (Level.nWg h j CW)
    (Sum.map id (finCongr (Colour.length_andGates (Level.nWg h j CW))) v)
  rw [show ((Rk.rk (Sum.map id (finCongr (Colour.length_andGates (Level.nWg h j CW))) v) :
    Fin _) : ℕ) = ((Rk.rk v : Fin _) : ℕ) by rcases v with v | v <;> rfl] at this
  exact this

/-- **The placement of a call on ranks.** -/
theorem callGR_val {Rc : Type} [Rk Rc] {Li : ℕ} (ro : Rc ↪ Ro ⊕ Fin 2)
    (ad : Fin Li ↪ LeafCall.AdG h j) (roR adR : ℕ → Cnt ℕ)
    (hro : ∀ i : Rc, (roR (Rk.rk i)).val = ((Rk.rk (ro i) : Fin _) : ℕ))
    (had : ∀ i : Fin Li, (adR i).val = ((Rk.rk (ad i) : Fin _) : ℕ)) (d : Fin 3)
    (x : Level.CallW Rc Li (CW ⊕ CD) nb wr Sc) :
    (callGR 𝒪 (Rk.card Rc) Li roR adR d (Rk.rk x)).val =
      ρ (Graded.Level.CWg.callG (n1 := n1) (n2 := n2) (n3 := n3) ro ad d x) := by
  have hww : ∀ (b : Fin nb) (k : Fin (wr + wr)),
      ((Rk.rk ((b, k) : Fin nb × Fin (wr + wr)) : Fin _) : ℕ) = k + (wr + wr) * b := by
    intro b k; rw [Rk.rk_pair]; rfl
  rcases x with (i | i) | (i | ((x | x) | (⟨b, k⟩ | s)))
  · have hi := (Rk.rk i).isLt
    have e : ((Rk.rk (Sum.inl (Sum.inl i) : Level.CallW Rc Li (CW ⊕ CD) nb wr Sc) : Fin _) : ℕ) =
        Rk.rk i := rfl
    simp only [callGR, e, val_bind, ltC_val, hi, decide_true, if_true, hro]
    exact rmCR_val Ro h j CW CD Sc nb wr n1 n2 n3 (ro i)
  · have e : ((Rk.rk (Sum.inl (Sum.inr i) : Level.CallW Rc Li (CW ⊕ CD) nb wr Sc) :
        Fin _) : ℕ) = Rk.card Rc + i := rfl
    have h1 : ¬ (Rk.card Rc + (i : ℕ) < Rk.card Rc) := by omega
    simp only [callGR, e, val_bind, ltC_val, h1, decide_false, Bool.false_eq_true, if_false,
      subC_val, Nat.add_sub_cancel_left, i.isLt, decide_true, if_true, had]
    exact adCR_val Ro h j CW CD Sc nb wr n1 n2 n3 (ad i)
  · have e : ((Rk.rk (Sum.inr (Sum.inl i) : Level.CallW Rc Li (CW ⊕ CD) nb wr Sc) :
        Fin _) : ℕ) = Rk.card Rc + (Li + i) := by
      rw [show ((Rk.rk (Sum.inr (Sum.inl i) : Level.CallW Rc Li (CW ⊕ CD) nb wr Sc) :
        Fin _) : ℕ) = Rk.card Rc + Li + i from rfl]; omega
    have h1 : ¬ (Rk.card Rc + (Li + (i : ℕ)) < Rk.card Rc) := by omega
    have h2 : ¬ (Li + (i : ℕ) < Li) := by omega
    simp only [callGR, e, val_bind, ltC_val, h1, h2, decide_false, Bool.false_eq_true, if_false,
      subC_val, Nat.add_sub_cancel_left, i.isLt, decide_true, if_true]
    exact muCR_val Ro h j CW CD Sc nb wr n1 n2 n3 i
  · have e : ((Rk.rk (Sum.inr (Sum.inr (Sum.inl (Sum.inl x))) :
        Level.CallW Rc Li (CW ⊕ CD) nb wr Sc) : Fin _) : ℕ) =
        Rk.card Rc + (Li + (2 + Rk.rk x)) := by
      rw [show ((Rk.rk (Sum.inr (Sum.inr (Sum.inl (Sum.inl x))) :
        Level.CallW Rc Li (CW ⊕ CD) nb wr Sc) : Fin _) : ℕ) =
        Rk.card Rc + Li + (2 + Rk.rk x) from rfl]; omega
    have h1 : ¬ (Rk.card Rc + (Li + (2 + (Rk.rk x : ℕ))) < Rk.card Rc) := by omega
    have h2 : ¬ (Li + (2 + (Rk.rk x : ℕ)) < Li) := by omega
    have h3 : ¬ (2 + (Rk.rk x : ℕ) < 2) := by omega
    have h4 : (Rk.rk x : ℕ) < Rk.card CW + Rk.card CD := by have := (Rk.rk x).isLt; omega
    simp only [callGR, e, val_bind, ltC_val, h1, h2, h3, decide_false, Bool.false_eq_true,
      if_false, subC_val, Nat.add_sub_cancel_left, CWgO.ofN, CWgN.of, h4, decide_true, if_true]
    exact qLR_val Ro h j CW CD Sc nb wr n1 n2 n3 (.inl x)
  · have e : ((Rk.rk (Sum.inr (Sum.inr (Sum.inl (Sum.inr x))) :
        Level.CallW Rc Li (CW ⊕ CD) nb wr Sc) : Fin _) : ℕ) =
        Rk.card Rc + (Li + (2 + (Rk.card CW + Rk.rk x))) := by
      rw [show ((Rk.rk (Sum.inr (Sum.inr (Sum.inl (Sum.inr x))) :
        Level.CallW Rc Li (CW ⊕ CD) nb wr Sc) : Fin _) : ℕ) =
        Rk.card Rc + Li + (2 + (Rk.card CW + Rk.rk x)) from rfl]; omega
    have h1 : ¬ (Rk.card Rc + (Li + (2 + (Rk.card CW + (Rk.rk x : ℕ)))) < Rk.card Rc) := by
      omega
    have h2 : ¬ (Li + (2 + (Rk.card CW + (Rk.rk x : ℕ))) < Li) := by omega
    have h3 : ¬ (2 + (Rk.card CW + (Rk.rk x : ℕ)) < 2) := by omega
    have h4 : Rk.card CW + (Rk.rk x : ℕ) < Rk.card CW + Rk.card CD := by
      have := (Rk.rk x).isLt; omega
    simp only [callGR, e, val_bind, ltC_val, h1, h2, h3, decide_false, Bool.false_eq_true,
      if_false, subC_val, Nat.add_sub_cancel_left, CWgO.ofN, CWgN.of, h4, decide_true, if_true]
    exact qLR_val Ro h j CW CD Sc nb wr n1 n2 n3 (.inr x)
  · have hb := b.isLt
    have hk := k.isLt
    have e : ((Rk.rk (Sum.inr (Sum.inr (Sum.inr (Sum.inl (b, k)))) :
        Level.CallW Rc Li (CW ⊕ CD) nb wr Sc) : Fin _) : ℕ) =
        Rk.card Rc + (Li + (2 + (Rk.card CW + Rk.card CD + (k + (wr + wr) * b)))) := by
      rw [show ((Rk.rk (Sum.inr (Sum.inr (Sum.inr (Sum.inl (b, k)))) :
        Level.CallW Rc Li (CW ⊕ CD) nb wr Sc) : Fin _) : ℕ) =
        Rk.card Rc + Li + (2 + ((Rk.card CW + Rk.card CD) +
          ((Rk.rk ((b, k) : Fin nb × Fin (wr + wr)) : Fin _) : ℕ))) from rfl, hww]; omega
    have hlt : (k : ℕ) + (wr + wr) * b < nb * (wr + wr) := by
      calc (k : ℕ) + (wr + wr) * b < (wr + wr) + (wr + wr) * b := by omega
        _ = (wr + wr) * (b + 1) := by ring
        _ ≤ (wr + wr) * nb := Nat.mul_le_mul_left _ hb
        _ = nb * (wr + wr) := Nat.mul_comm _ _
    have h1 : ¬ (Rk.card Rc + (Li + (2 + (Rk.card CW + Rk.card CD + ((k : ℕ) +
        (wr + wr) * b)))) < Rk.card Rc) := by omega
    have h2 : ¬ (Li + (2 + (Rk.card CW + Rk.card CD + ((k : ℕ) + (wr + wr) * b))) < Li) := by
      omega
    have h3 : ¬ (2 + (Rk.card CW + Rk.card CD + ((k : ℕ) + (wr + wr) * b)) < 2) := by omega
    have h4 : ¬ (Rk.card CW + Rk.card CD + ((k : ℕ) + (wr + wr) * b) <
        Rk.card CW + Rk.card CD) := by omega
    have hd : ((k : ℕ) + (wr + wr) * b) / (wr + wr) = b := by
      rw [Nat.add_mul_div_left _ _ (by omega), Nat.div_eq_of_lt hk, zero_add]
    have hm : ((k : ℕ) + (wr + wr) * b) % (wr + wr) = k := by
      rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hk]
    simp only [callGR, e, val_bind, ltC_val, h1, h2, h3, h4, decide_false, Bool.false_eq_true,
      if_false, subC_val, Nat.add_sub_cancel_left, CWgO.ofN, CWgN.of, hlt, decide_true, if_true,
      divC_val, modC_val, hd, hm]
    exact resCR_val Ro h j CW CD Sc nb wr n1 n2 n3 d b k
  · have e : ((Rk.rk (Sum.inr (Sum.inr (Sum.inr (Sum.inr s))) :
        Level.CallW Rc Li (CW ⊕ CD) nb wr Sc) : Fin _) : ℕ) =
        Rk.card Rc + (Li + (2 + (Rk.card CW + Rk.card CD + (nb * (wr + wr) + Rk.rk s)))) := by
      rw [show ((Rk.rk (Sum.inr (Sum.inr (Sum.inr (Sum.inr s))) :
        Level.CallW Rc Li (CW ⊕ CD) nb wr Sc) : Fin _) : ℕ) =
        Rk.card Rc + Li + (2 + ((Rk.card CW + Rk.card CD) + (nb * (wr + wr) + Rk.rk s)))
        from rfl]; omega
    have h1 : ¬ (Rk.card Rc + (Li + (2 + (Rk.card CW + Rk.card CD + (nb * (wr + wr) +
        (Rk.rk s : ℕ))))) < Rk.card Rc) := by omega
    have h2 : ¬ (Li + (2 + (Rk.card CW + Rk.card CD + (nb * (wr + wr) + (Rk.rk s : ℕ)))) <
        Li) := by omega
    have h3 : ¬ (2 + (Rk.card CW + Rk.card CD + (nb * (wr + wr) + (Rk.rk s : ℕ))) < 2) := by
      omega
    have h4 : ¬ (Rk.card CW + Rk.card CD + (nb * (wr + wr) + (Rk.rk s : ℕ)) <
        Rk.card CW + Rk.card CD) := by omega
    have h5 : ¬ (nb * (wr + wr) + (Rk.rk s : ℕ) < nb * (wr + wr)) := by omega
    simp only [callGR, e, val_bind, ltC_val, h1, h2, h3, h4, decide_false, Bool.false_eq_true,
      if_false, subC_val, Nat.add_sub_cancel_left, CWgO.ofN, CWgN.of, h5]
    exact scCR_val Ro h j CW CD Sc nb wr n1 n2 n3 s

end Val

/-! ### Cost lemmas -/

lemma cost_ite {α : Type} (c : Prop) [Decidable c] (A B : Cnt α) :
    (if c then A else B).cost = if c then A.cost else B.cost := apply_ite _ _ _ _

lemma val_ite {α : Type} (c : Prop) [Decidable c] (A B : Cnt α) :
    (if c then A else B).val = if c then A.val else B.val := apply_ite _ _ _ _

section Cost

variable {Z : ℕ} {P : CWgN} {O : CWgO}

theorem selCR_cost_le (hO : O = CWgO.ofN P) (hP : P.sz < 2 ^ Z) (s : ℕ) (hs : s < 4) :
    (selCR O s).cost ≤ cB Z := by
  subst hO
  simp only [selCR, addN_cost, CWgO.ofN]
  simp only [CWgN.sz, CWgN.card, CWgN.l1o, CWgN.pp, CWgN.wn, CWgN.wq, CWgN.dq] at hP hs ⊢
  cn_bounds
  omega

theorem mdCR_cost_le (hO : O = CWgO.ofN P) (hP : P.sz < 2 ^ Z) (i : ℕ) (hi : i < 2) :
    (mdCR O i).cost ≤ cB Z := by
  subst hO
  simp only [mdCR, addN_cost, CWgO.ofN]
  simp only [CWgN.sz, CWgN.card, CWgN.l1o, CWgN.pp, CWgN.wn, CWgN.wq, CWgN.dq] at hP hi ⊢
  cn_bounds
  omega

theorem nodCR_cost_le (hO : O = CWgO.ofN P) (hP : P.sz < 2 ^ Z) (r : ℕ) (hr : r < P.wn + P.dq) :
    (nodCR O r).cost ≤ cB Z := by
  subst hO
  simp only [nodCR, addN_cost, CWgO.ofN]
  simp only [CWgN.sz, CWgN.card, CWgN.l1o, CWgN.pp, CWgN.wn, CWgN.wq, CWgN.dq] at hP hr ⊢
  cn_bounds
  omega

theorem coinCR_cost_le (hO : O = CWgO.ofN P) (hP : P.sz < 2 ^ Z) (c : ℕ) (hc : c < 2) :
    (coinCR O c).cost ≤ cB Z := by
  subst hO
  simp only [coinCR, addN_cost, CWgO.ofN]
  simp only [CWgN.sz, CWgN.card, CWgN.l1o, CWgN.pp, CWgN.wn, CWgN.wq, CWgN.dq] at hP hc ⊢
  cn_bounds
  omega

theorem rCR_cost_le (hO : O = CWgO.ofN P) (hP : P.sz < 2 ^ Z) (r : ℕ) (hr : r < P.h + P.j) :
    (rCR O r).cost ≤ cB Z := by
  subst hO
  simp only [rCR, addN_cost, CWgO.ofN]
  simp only [CWgN.sz, CWgN.card, CWgN.l1o, CWgN.pp, CWgN.wn, CWgN.wq, CWgN.dq] at hP hr ⊢
  cn_bounds
  omega

theorem cwCR_cost_le (hO : O = CWgO.ofN P) (hP : P.sz < 2 ^ Z) (r : ℕ) (hr : r < P.nCW) :
    (cwCR O r).cost ≤ cB Z := by
  subst hO
  simp only [cwCR, addN_cost, CWgO.ofN]
  simp only [CWgN.sz, CWgN.card, CWgN.l1o, CWgN.pp, CWgN.wn, CWgN.wq, CWgN.dq] at hP hr ⊢
  cn_bounds
  omega

theorem pCR_cost_le (hO : O = CWgO.ofN P) (hP : P.sz < 2 ^ Z) (r : ℕ) (hr : r < P.h + P.j) :
    (pCR O r).cost ≤ cB Z := by
  subst hO
  simp only [pCR, addN_cost, CWgO.ofN]
  simp only [CWgN.sz, CWgN.card, CWgN.l1o, CWgN.pp, CWgN.wn, CWgN.wq, CWgN.dq] at hP hr ⊢
  cn_bounds
  omega

theorem cdCR_cost_le (hO : O = CWgO.ofN P) (hP : P.sz < 2 ^ Z) (r : ℕ) (hr : r < P.nCD) :
    (cdCR O r).cost ≤ cB Z := by
  subst hO
  simp only [cdCR, addN_cost, CWgO.ofN]
  simp only [CWgN.sz, CWgN.card, CWgN.l1o, CWgN.pp, CWgN.wn, CWgN.wq, CWgN.dq] at hP hr ⊢
  cn_bounds
  omega

theorem scCR_cost_le (hO : O = CWgO.ofN P) (hP : P.sz < 2 ^ Z) (r : ℕ) (hr : r < P.nSc) :
    (scCR O r).cost ≤ cB Z := by
  subst hO
  simp only [scCR, addN_cost, CWgO.ofN]
  simp only [CWgN.sz, CWgN.card, CWgN.l1o, CWgN.pp, CWgN.wn, CWgN.wq, CWgN.dq] at hP hr ⊢
  cn_bounds
  omega

theorem muCR_cost_le (hO : O = CWgO.ofN P) (hP : P.sz < 2 ^ Z) (i : ℕ) (hi : i < 2) :
    (muCR O i).cost ≤ cB Z := by
  subst hO
  simp only [muCR, addN_cost, CWgO.ofN]
  simp only [CWgN.sz, CWgN.card, CWgN.l1o, CWgN.pp, CWgN.wn, CWgN.wq, CWgN.dq] at hP hi ⊢
  cn_bounds
  omega

theorem l1CR_cost_le (hO : O = CWgO.ofN P) (hP : P.sz < 2 ^ Z) (r : ℕ) (hr : r < 6 + P.n1) :
    (l1CR O r).cost ≤ cB Z := by
  subst hO
  simp only [l1CR, addN_cost, CWgO.ofN]
  simp only [CWgN.sz, CWgN.card, CWgN.l1o, CWgN.pp, CWgN.wn, CWgN.wq, CWgN.dq] at hP hr ⊢
  cn_bounds
  omega

theorem l2CR_cost_le (hO : O = CWgO.ofN P) (hP : P.sz < 2 ^ Z) (r : ℕ) (hr : r < 1 + P.n2) :
    (l2CR O r).cost ≤ cB Z := by
  subst hO
  simp only [l2CR, addN_cost, CWgO.ofN]
  simp only [CWgN.sz, CWgN.card, CWgN.l1o, CWgN.pp, CWgN.wn, CWgN.wq, CWgN.dq] at hP hr ⊢
  cn_bounds
  omega

theorem l3CR_cost_le (hO : O = CWgO.ofN P) (hP : P.sz < 2 ^ Z) (r : ℕ) (hr : r < 1 + P.n3) :
    (l3CR O r).cost ≤ cB Z := by
  subst hO
  simp only [l3CR, addN_cost, CWgO.ofN]
  simp only [CWgN.sz, CWgN.card, CWgN.l1o, CWgN.pp, CWgN.wn, CWgN.wq, CWgN.dq] at hP hr ⊢
  cn_bounds
  omega

theorem qCR_cost_le (hO : O = CWgO.ofN P) (hP : P.sz < 2 ^ Z) (r : ℕ) (hr : r < P.wq + P.dq) :
    (qCR O r).cost ≤ cB Z := by
  subst hO
  simp only [qCR, addN_cost, CWgO.ofN]
  simp only [CWgN.sz, CWgN.card, CWgN.l1o, CWgN.pp, CWgN.wn, CWgN.wq, CWgN.dq] at hP hr ⊢
  cn_bounds
  omega

theorem gNR_cost_le (hO : O = CWgO.ofN P) (hP : P.sz < 2 ^ Z) (r : ℕ) (hr : r < P.wn + P.dq) :
    (gNR O r).cost ≤ cB Z := by
  subst hO
  simp only [gNR, addN_cost, CWgO.ofN]
  simp only [CWgN.sz, CWgN.card, CWgN.l1o, CWgN.pp, CWgN.wn, CWgN.wq, CWgN.dq] at hP hr ⊢
  cn_bounds
  omega

theorem l2WR_cost_le (hO : O = CWgO.ofN P) (hP : P.sz < 2 ^ Z) (r : ℕ) (hr : r < 1 + P.n2) :
    (l2WR O r).cost ≤ cB Z := by
  subst hO
  simp only [l2WR, addN_cost, CWgO.ofN]
  simp only [CWgN.sz, CWgN.card, CWgN.l1o, CWgN.pp, CWgN.wn, CWgN.wq, CWgN.dq] at hP hr ⊢
  cn_bounds
  omega

theorem l1WR_cost_le (hO : O = CWgO.ofN P) (hP : P.sz < 2 ^ Z) (r : ℕ) (hr : r < 6 + P.n1) :
    (l1WR O r).cost ≤ cB Z := by
  subst hO
  simp only [l1WR, addN_cost, CWgO.ofN]
  simp only [CWgN.sz, CWgN.card, CWgN.l1o, CWgN.pp, CWgN.wn, CWgN.wq, CWgN.dq] at hP hr ⊢
  cn_bounds
  omega

theorem l3WR_cost_le (hO : O = CWgO.ofN P) (hP : P.sz < 2 ^ Z) (r : ℕ) (hr : r < 1 + P.n3) :
    (l3WR O r).cost ≤ cB Z := by
  subst hO
  simp only [l3WR, addN_cost, CWgO.ofN]
  simp only [CWgN.sz, CWgN.card, CWgN.l1o, CWgN.pp, CWgN.wn, CWgN.wq, CWgN.dq] at hP hr ⊢
  cn_bounds
  omega

theorem outCR_cost_le (hO : O = CWgO.ofN P) (hP : P.sz < 2 ^ Z) (o : ℕ) (ho : o < 6) :
    (outCR O o).cost ≤ cB Z := by
  subst hO
  simp only [outCR, addN_cost, CWgO.ofN]
  simp only [CWgN.sz, CWgN.card, CWgN.l1o, CWgN.pp, CWgN.wn, CWgN.wq, CWgN.dq] at hP ho ⊢
  cn_bounds
  omega

theorem flagCR_cost_le (hO : O = CWgO.ofN P) (hP : P.sz < 2 ^ Z) :
    (flagCR O).cost ≤ cB Z := by
  subst hO
  simp only [flagCR, addN_cost, CWgO.ofN]
  simp only [CWgN.sz, CWgN.card, CWgN.l1o, CWgN.pp, CWgN.wn, CWgN.wq, CWgN.dq] at hP ⊢
  cn_bounds
  omega

theorem rmCR_cost_le (hO : O = CWgO.ofN P) (hP : P.sz < 2 ^ Z) (r : ℕ) (hr : r < P.nRo + 2) :
    (rmCR O r).cost ≤ 3 * cB Z := by
  subst hO
  simp only [rmCR, cost_bind, ltC_cost, ltC_val, cost_ite, subC_cost, subC_val, addN_cost,
    cost_pure, CWgO.ofN, decide_eq_true_eq]
  simp only [CWgN.sz, CWgN.card, CWgN.l1o, CWgN.pp, CWgN.wn, CWgN.wq, CWgN.dq] at hP hr ⊢
  split_ifs <;> cn_bounds <;> omega

theorem qLR_cost_le (hO : O = CWgO.ofN P) (hP : P.sz < 2 ^ Z) (r : ℕ) (hr : r < P.nCW + P.nCD) :
    (qLR O r).cost ≤ 3 * cB Z := by
  subst hO
  simp only [qLR, cost_bind, ltC_cost, ltC_val, cost_ite, subC_cost, subC_val, addN_cost,
    CWgO.ofN, decide_eq_true_eq]
  simp only [CWgN.sz, CWgN.card, CWgN.l1o, CWgN.pp, CWgN.wn, CWgN.wq, CWgN.dq] at hP hr ⊢
  split_ifs <;> cn_bounds <;> omega

theorem adNR_cost_le (hO : O = CWgO.ofN P) (hP : P.sz < 2 ^ Z) (r : ℕ) (hr : r < P.h + P.j + P.j) :
    (adNR O r).cost ≤ 4 * cB Z := by
  subst hO
  simp only [adNR, cost_bind, ltC_cost, ltC_val, cost_ite, subC_cost, subC_val, addN_cost,
    addN_val, CWgO.ofN, decide_eq_true_eq]
  simp only [CWgN.sz, CWgN.card, CWgN.l1o, CWgN.pp, CWgN.wn, CWgN.wq, CWgN.dq] at hP hr ⊢
  split_ifs <;> cn_bounds <;> omega

theorem adCR_cost_le (hO : O = CWgO.ofN P) (hP : P.sz < 2 ^ Z) (r : ℕ) (hr : r < P.h + P.j + P.j) :
    (adCR O r).cost ≤ 3 * cB Z := by
  subst hO
  simp only [adCR, cost_bind, ltC_cost, ltC_val, cost_ite, subC_cost, subC_val, addN_cost,
    CWgO.ofN, decide_eq_true_eq]
  simp only [CWgN.sz, CWgN.card, CWgN.l1o, CWgN.pp, CWgN.wn, CWgN.wq, CWgN.dq] at hP hr ⊢
  split_ifs <;> cn_bounds <;> omega

theorem inpColR_cost_le (hO : O = CWgO.ofN P) (hP : P.sz < 2 ^ Z) (k : ℕ) (hk : k < 2 * P.h + 1) :
    (inpColR O k).cost ≤ 5 * cB Z := by
  subst hO
  simp only [inpColR, cost_bind, ltC_cost, ltC_val, cost_ite, subC_cost, subC_val, addN_cost,
    cost_pure, CWgO.ofN, decide_eq_true_eq]
  simp only [CWgN.sz, CWgN.card, CWgN.l1o, CWgN.pp, CWgN.wn, CWgN.wq, CWgN.dq] at hP hk ⊢
  split_ifs <;> cn_bounds <;> omega

theorem inpBR_cost_le (hO : O = CWgO.ofN P) (hP : P.sz < 2 ^ Z) (k : ℕ) (hk : k < 8) :
    (inpBR O k).cost ≤ 5 * cB Z := by
  subst hO
  simp only [inpBR, cost_bind, ltC_cost, ltC_val, cost_ite, subC_cost, subC_val, addN_cost,
    CWgO.ofN, decide_eq_true_eq]
  simp only [CWgN.sz, CWgN.card, CWgN.l1o, CWgN.pp, CWgN.wn, CWgN.wq, CWgN.dq] at hP hk ⊢
  split_ifs <;> cn_bounds <;> omega

theorem inpRR_cost_le (hO : O = CWgO.ofN P) (hP : P.sz < 2 ^ Z) (k : ℕ) (hk : k < 1 + P.wn) :
    (inpRR O k).cost ≤ 3 * cB Z := by
  subst hO
  simp only [inpRR, cost_bind, ltC_cost, ltC_val, cost_ite, subC_cost, subC_val, addN_cost,
    CWgO.ofN, decide_eq_true_eq]
  simp only [CWgN.sz, CWgN.card, CWgN.l1o, CWgN.pp, CWgN.wn, CWgN.wq, CWgN.dq] at hP hk ⊢
  split_ifs <;> cn_bounds <;> omega

theorem resCR_cost_le (hO : O = CWgO.ofN P) (hP : P.sz < 2 ^ Z) (d b k : ℕ) (hd : d < 3)
    (hb : b < P.nb) (hk : k < P.wr + P.wr) : (resCR O d b k).cost ≤ 5 * cB Z := by
  subst hO
  simp only [resCR, cost_bind, mulC_cost, mulC_val, addN_cost, addN_val, CWgO.ofN]
  simp only [CWgN.sz, CWgN.card, CWgN.l1o, CWgN.pp, CWgN.wn, CWgN.wq, CWgN.dq] at hP ⊢
  have e1 : P.nb * (P.wr + P.wr) * d ≤ 2 * (P.nb * (P.wr + P.wr)) :=
    calc P.nb * (P.wr + P.wr) * d ≤ P.nb * (P.wr + P.wr) * 2 := Nat.mul_le_mul_left _ (by omega)
      _ = 2 * (P.nb * (P.wr + P.wr)) := Nat.mul_comm _ _
  have e2 : (P.wr + P.wr) * b + k < P.nb * (P.wr + P.wr) := by
    calc (P.wr + P.wr) * b + k < (P.wr + P.wr) * b + (P.wr + P.wr) := by omega
      _ = (P.wr + P.wr) * (b + 1) := by ring
      _ ≤ (P.wr + P.wr) * P.nb := Nat.mul_le_mul_left _ hb
      _ = P.nb * (P.wr + P.wr) := Nat.mul_comm _ _
  cn_bounds
  omega

/-- The cost of the placement of a call on ranks: at most `16 cB Z` and the costs of the rank
functions of the embeddings. -/
theorem callGR_cost_le (hO : O = CWgO.ofN P) (hP : P.sz < 2 ^ Z) (nRc Li : ℕ)
    (roR adR : ℕ → Cnt ℕ) (d r : ℕ) {cro cad : ℕ} (hd : d < 3)
    (hr : r < nRc + (Li + (2 + (P.nCW + P.nCD + (P.nb * (P.wr + P.wr) + P.nSc)))))
    (hN : nRc + (Li + (2 + (P.nCW + P.nCD + (P.nb * (P.wr + P.wr) + P.nSc)))) < 2 ^ Z)
    (hro : ∀ i, i < nRc → (roR i).cost ≤ cro ∧ (roR i).val < P.nRo + 2)
    (had : ∀ i, i < Li → (adR i).cost ≤ cad ∧ (adR i).val < P.h + P.j + P.j) :
    (callGR O nRc Li roR adR d r).cost ≤ 16 * cB Z + cro + cad := by
  have hP' := hP
  simp only [CWgN.sz, CWgN.card, CWgN.l1o, CWgN.pp, CWgN.wn, CWgN.wq, CWgN.dq] at hP'
  subst hO
  unfold callGR
  simp only [cost_bind, ltC_cost, ltC_val, cost_ite, subC_cost, subC_val, decide_eq_true_eq,
    divC_cost, divC_val, modC_cost, modC_val]
  have f1 : (CWgO.ofN P).nCWD = P.nCW + P.nCD := rfl
  have f2 : (CWgO.ofN P).blk = P.nb * (P.wr + P.wr) := rfl
  have f3 : (CWgO.ofN P).ww = P.wr + P.wr := rfl
  rw [f1, f2, f3]
  split_ifs with c1 c2 c3 c4 c5
  · obtain ⟨e1, e2⟩ := hro r c1
    have := rmCR_cost_le rfl hP _ e2
    cn_bounds
    omega
  · obtain ⟨e1, e2⟩ := had (r - nRc) c2
    have := adCR_cost_le rfl hP _ e2
    cn_bounds
    omega
  · have := muCR_cost_le rfl hP _ c3
    cn_bounds
    omega
  · have := qLR_cost_le rfl hP _ c4
    cn_bounds
    omega
  · have hw : 0 < P.wr + P.wr := by
      rcases Nat.eq_zero_or_pos (P.wr + P.wr) with h0 | h0
      · rw [h0, Nat.mul_zero] at c5; omega
      · exact h0
    have hb : (r - nRc - Li - 2 - (P.nCW + P.nCD)) / (P.wr + P.wr) < P.nb :=
      Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact c5)
    have hk : (r - nRc - Li - 2 - (P.nCW + P.nCD)) % (P.wr + P.wr) < P.wr + P.wr :=
      Nat.mod_lt _ hw
    have := resCR_cost_le rfl hP d _ _ hd hb hk
    cn_bounds
    omega
  · have := scCR_cost_le rfl hP (r - nRc - Li - 2 - (P.nCW + P.nCD) - P.nb * (P.wr + P.wr))
      (by omega)
    cn_bounds
    omega

end Cost

/-! ### The ranks lie below the number of wires -/

section Lt

variable {P : CWgN} {O : CWgO}

theorem selCR_lt (hO : O = CWgO.ofN P) (s : ℕ) (hs : s < 4) : (selCR O s).val < P.card := by
  subst hO
  simp only [selCR, addN_val, CWgO.ofN]
  simp only [CWgN.card, CWgN.l1o, CWgN.pp, CWgN.wn, CWgN.wq, CWgN.dq] at hs ⊢
  omega

theorem mdCR_lt (hO : O = CWgO.ofN P) (i : ℕ) (hi : i < 2) : (mdCR O i).val < P.card := by
  subst hO
  simp only [mdCR, addN_val, CWgO.ofN]
  simp only [CWgN.card, CWgN.l1o, CWgN.pp, CWgN.wn, CWgN.wq, CWgN.dq] at hi ⊢
  omega

theorem nodCR_lt (hO : O = CWgO.ofN P) (r : ℕ) (hr : r < P.wn + P.dq) :
    (nodCR O r).val < P.card := by
  subst hO
  simp only [nodCR, addN_val, CWgO.ofN]
  simp only [CWgN.card, CWgN.l1o, CWgN.pp, CWgN.wn, CWgN.wq, CWgN.dq] at hr ⊢
  omega

theorem coinCR_lt (hO : O = CWgO.ofN P) (c : ℕ) (hc : c < 2) : (coinCR O c).val < P.card := by
  subst hO
  simp only [coinCR, addN_val, CWgO.ofN]
  simp only [CWgN.card, CWgN.l1o, CWgN.pp, CWgN.wn, CWgN.wq, CWgN.dq] at hc ⊢
  omega

theorem rCR_lt (hO : O = CWgO.ofN P) (r : ℕ) (hr : r < P.h + P.j) : (rCR O r).val < P.card := by
  subst hO
  simp only [rCR, addN_val, CWgO.ofN]
  simp only [CWgN.card, CWgN.l1o, CWgN.pp, CWgN.wn, CWgN.wq, CWgN.dq] at hr ⊢
  omega

theorem cwCR_lt (hO : O = CWgO.ofN P) (r : ℕ) (hr : r < P.nCW) : (cwCR O r).val < P.card := by
  subst hO
  simp only [cwCR, addN_val, CWgO.ofN]
  simp only [CWgN.card, CWgN.l1o, CWgN.pp, CWgN.wn, CWgN.wq, CWgN.dq] at hr ⊢
  omega

theorem pCR_lt (hO : O = CWgO.ofN P) (r : ℕ) (hr : r < P.h + P.j) : (pCR O r).val < P.card := by
  subst hO
  simp only [pCR, addN_val, CWgO.ofN]
  simp only [CWgN.card, CWgN.l1o, CWgN.pp, CWgN.wn, CWgN.wq, CWgN.dq] at hr ⊢
  omega

theorem cdCR_lt (hO : O = CWgO.ofN P) (r : ℕ) (hr : r < P.nCD) : (cdCR O r).val < P.card := by
  subst hO
  simp only [cdCR, addN_val, CWgO.ofN]
  simp only [CWgN.card, CWgN.l1o, CWgN.pp, CWgN.wn, CWgN.wq, CWgN.dq] at hr ⊢
  omega

theorem scCR_lt (hO : O = CWgO.ofN P) (r : ℕ) (hr : r < P.nSc) : (scCR O r).val < P.card := by
  subst hO
  simp only [scCR, addN_val, CWgO.ofN]
  simp only [CWgN.card, CWgN.l1o, CWgN.pp, CWgN.wn, CWgN.wq, CWgN.dq] at hr ⊢
  omega

theorem muCR_lt (hO : O = CWgO.ofN P) (i : ℕ) (hi : i < 2) : (muCR O i).val < P.card := by
  subst hO
  simp only [muCR, addN_val, CWgO.ofN]
  simp only [CWgN.card, CWgN.l1o, CWgN.pp, CWgN.wn, CWgN.wq, CWgN.dq] at hi ⊢
  omega

theorem l1CR_lt (hO : O = CWgO.ofN P) (r : ℕ) (hr : r < 6 + P.n1) : (l1CR O r).val < P.card := by
  subst hO
  simp only [l1CR, addN_val, CWgO.ofN]
  simp only [CWgN.card, CWgN.l1o, CWgN.pp, CWgN.wn, CWgN.wq, CWgN.dq] at hr ⊢
  omega

theorem l2CR_lt (hO : O = CWgO.ofN P) (r : ℕ) (hr : r < 1 + P.n2) : (l2CR O r).val < P.card := by
  subst hO
  simp only [l2CR, addN_val, CWgO.ofN]
  simp only [CWgN.card, CWgN.l1o, CWgN.pp, CWgN.wn, CWgN.wq, CWgN.dq] at hr ⊢
  omega

theorem l3CR_lt (hO : O = CWgO.ofN P) (r : ℕ) (hr : r < 1 + P.n3) : (l3CR O r).val < P.card := by
  subst hO
  simp only [l3CR, addN_val, CWgO.ofN]
  simp only [CWgN.card, CWgN.l1o, CWgN.pp, CWgN.wn, CWgN.wq, CWgN.dq] at hr ⊢
  omega

theorem qCR_lt (hO : O = CWgO.ofN P) (r : ℕ) (hr : r < P.wq + P.dq) : (qCR O r).val < P.card := by
  subst hO
  simp only [qCR, addN_val, CWgO.ofN]
  simp only [CWgN.card, CWgN.l1o, CWgN.pp, CWgN.wn, CWgN.wq, CWgN.dq] at hr ⊢
  omega

theorem gNR_lt (hO : O = CWgO.ofN P) (r : ℕ) (hr : r < P.wn + P.dq) : (gNR O r).val < P.card := by
  subst hO
  simp only [gNR, addN_val, CWgO.ofN]
  simp only [CWgN.card, CWgN.l1o, CWgN.pp, CWgN.wn, CWgN.wq, CWgN.dq] at hr ⊢
  omega

theorem l2WR_lt (hO : O = CWgO.ofN P) (r : ℕ) (hr : r < 1 + P.n2) : (l2WR O r).val < P.card := by
  subst hO
  simp only [l2WR, addN_val, CWgO.ofN]
  simp only [CWgN.card, CWgN.l1o, CWgN.pp, CWgN.wn, CWgN.wq, CWgN.dq] at hr ⊢
  omega

theorem l1WR_lt (hO : O = CWgO.ofN P) (r : ℕ) (hr : r < 6 + P.n1) : (l1WR O r).val < P.card := by
  subst hO
  simp only [l1WR, addN_val, CWgO.ofN]
  simp only [CWgN.card, CWgN.l1o, CWgN.pp, CWgN.wn, CWgN.wq, CWgN.dq] at hr ⊢
  omega

theorem l3WR_lt (hO : O = CWgO.ofN P) (r : ℕ) (hr : r < 1 + P.n3) : (l3WR O r).val < P.card := by
  subst hO
  simp only [l3WR, addN_val, CWgO.ofN]
  simp only [CWgN.card, CWgN.l1o, CWgN.pp, CWgN.wn, CWgN.wq, CWgN.dq] at hr ⊢
  omega

theorem outCR_lt (hO : O = CWgO.ofN P) (o : ℕ) (ho : o < 6) : (outCR O o).val < P.card := by
  subst hO
  simp only [outCR, addN_val, CWgO.ofN]
  simp only [CWgN.card, CWgN.l1o, CWgN.pp, CWgN.wn, CWgN.wq, CWgN.dq] at ho ⊢
  omega

theorem flagCR_lt (hO : O = CWgO.ofN P) : (flagCR O).val < P.card := by
  subst hO
  simp only [flagCR, addN_val, CWgO.ofN]
  simp only [CWgN.card, CWgN.l1o, CWgN.pp, CWgN.wn, CWgN.wq, CWgN.dq]
  omega

theorem gCR_lt (hO : O = CWgO.ofN P) : (gCR O).val < P.card := by
  subst hO
  simp only [gCR, val_pure, CWgO.ofN]
  simp only [CWgN.card, CWgN.l1o, CWgN.pp, CWgN.wn, CWgN.wq, CWgN.dq]
  omega

theorem enCR_lt (hO : O = CWgO.ofN P) : (enCR O).val < P.card := by
  subst hO
  simp only [enCR, val_pure, CWgO.ofN]
  simp only [CWgN.card, CWgN.l1o, CWgN.pp, CWgN.wn, CWgN.wq, CWgN.dq]
  omega

theorem qeCR_lt (hO : O = CWgO.ofN P) : (qeCR O).val < P.card := by
  subst hO
  simp only [qeCR, val_pure, CWgO.ofN]
  simp only [CWgN.card, CWgN.l1o, CWgN.pp, CWgN.wn, CWgN.wq, CWgN.dq]
  omega

theorem rmCR_lt (hO : O = CWgO.ofN P) (r : ℕ) (hr : r < P.nRo + 2) : (rmCR O r).val < P.card := by
  subst hO
  simp only [rmCR, val_bind, ltC_val, val_ite, subC_val, addN_val, val_pure, CWgO.ofN,
    decide_eq_true_eq]
  simp only [CWgN.card, CWgN.l1o, CWgN.pp, CWgN.wn, CWgN.wq, CWgN.dq] at hr ⊢
  split_ifs <;> omega

theorem qLR_lt (hO : O = CWgO.ofN P) (r : ℕ) (hr : r < P.nCW + P.nCD) : (qLR O r).val < P.card := by
  subst hO
  simp only [qLR, val_bind, ltC_val, val_ite, subC_val, addN_val, CWgO.ofN,
    decide_eq_true_eq]
  simp only [CWgN.card, CWgN.l1o, CWgN.pp, CWgN.wn, CWgN.wq, CWgN.dq] at hr ⊢
  split_ifs <;> omega

theorem adCR_lt (hO : O = CWgO.ofN P) (r : ℕ) (hr : r < P.h + P.j + P.j) :
    (adCR O r).val < P.card := by
  subst hO
  simp only [adCR, val_bind, ltC_val, val_ite, subC_val, addN_val, CWgO.ofN,
    decide_eq_true_eq]
  simp only [CWgN.card, CWgN.l1o, CWgN.pp, CWgN.wn, CWgN.wq, CWgN.dq] at hr ⊢
  split_ifs <;> omega

theorem inpColR_lt (hO : O = CWgO.ofN P) (k : ℕ) (hk : k < 2 * P.h + 1) :
    (inpColR O k).val < P.card := by
  subst hO
  simp only [inpColR, val_bind, ltC_val, val_ite, subC_val, addN_val, val_pure, CWgO.ofN,
    decide_eq_true_eq]
  simp only [CWgN.card, CWgN.l1o, CWgN.pp, CWgN.wn, CWgN.wq, CWgN.dq] at hk ⊢
  split_ifs <;> omega

theorem inpBR_lt (hO : O = CWgO.ofN P) (k : ℕ) (hk : k < 8) : (inpBR O k).val < P.card := by
  subst hO
  simp only [inpBR, val_bind, ltC_val, val_ite, subC_val, addN_val, CWgO.ofN,
    decide_eq_true_eq]
  simp only [CWgN.card, CWgN.l1o, CWgN.pp, CWgN.wn, CWgN.wq, CWgN.dq] at hk ⊢
  split_ifs <;> omega

theorem inpRR_lt (hO : O = CWgO.ofN P) (k : ℕ) (hk : k < 1 + P.wn) : (inpRR O k).val < P.card := by
  subst hO
  simp only [inpRR, val_bind, ltC_val, val_ite, subC_val, addN_val, CWgO.ofN,
    decide_eq_true_eq]
  simp only [CWgN.card, CWgN.l1o, CWgN.pp, CWgN.wn, CWgN.wq, CWgN.dq] at hk ⊢
  split_ifs <;> omega

end Lt

end CWg

end Level

end Gen

end Graded
