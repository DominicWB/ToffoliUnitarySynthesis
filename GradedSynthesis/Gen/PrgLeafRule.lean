import GradedSynthesis.Level.LfCall
import GradedSynthesis.Gen.LeafLookupCost
import GradedSynthesis.Gen.CRule

/-!
# The correction rule of a leaf-level call (Eqs. (161), (187) and (222); Theorem 2.2)

A leaf-level call (`Level.Plan.leafC`, Section 7.1) consumes two phase states of the lookup
matrices of Eq. (187), each with the corrections `Lf.corr D b` of Eq. (161): the word-register
correction whose loader reads the correction word of the outer label `(row, column, internal)`
from the table of the matrices `Lf.lkQr D` under the indicators of the label (Eq. (222)). This
file computes the correction rule of these corrections (`Gen.CRule`) by a counted computation,
from a counted numbering `sR` of the wires `Lf.LfW` of the selected leaf call on their ranks and
a counted family `dR` of the bits of the leaf strings of the description `D` on ranks
(`(dR (rk r) (rk c) (rk i) (rk a) k).val = D r c i a k`):

* `LfOff`, `lfOffR`, `lfOff`: the offsets of the wires of a leaf-level call, among the ranks of
  the wires `Lf.LfW` of the selected leaf call and of the canonical wires `Lf.LfCW` of the call,
  computed by counted arithmetic from the widths and sizes (`LfBase`, `lfBaseR`, `lfRestR`),
  with their values (`lfOff_L`, …);
* the ranks of the read wires: `rk_iCW`, `rk_iGW`, `rk_wdW`, `rk_cR`, `rk_c0R`, `rk_axW`;
* `rk_append`: an address `Fin.append h β` of `ah + al` bits has rank `rk h + 2^ah rk β`;
* `entR`, `tabR`: the entries of the matrices `Lf.lkQr D` of all outer labels and the nested table
  of the rule in the order of the ranks of the labels (`entR_val`, `tabR_val`);
* `offListR`: the wires of consecutive ranks numbered by `sR`;
* **`lfRuleR`, `lfRuleR_val`**: the counted rule of the corrections of lookup `b` is the rule
  `CRule.ofAbs f … (Lf.lkQr D) …` of the corrections `Lf.corr D b`, wires numbered by `f`.
-/

set_option linter.unusedSectionVars false
set_option synthInstance.maxSize 4096

namespace Graded

namespace Gen

open Exec

namespace PrgLeaf

open _root_.Graded.LeafCall (wd)

/-! ### Offsets -/

/-- **The offsets of a leaf-level call.** Among the ranks of the wires `Lf.LfW` of the selected
leaf call: the interpreter's modes `0, 1`, its program register from `2`, its persistent wires
from `sPer`, its temporaries from `sTmp`; the read-only workspace from `np` (column indicators
from `oC`, combined indicators from `oG`, words from `oW`, target word from `oT` with the scalar
wire `oT0`, auxiliary wire `oA`); the label from `s0`, the address from `sLi`, the ports and low
indicators from `sLk`, the two resources from `sRes`. Among the ranks of the canonical wires
`Lf.LfCW`: the workspace from `L`, the inner label from `R`, the modes from `bMd`, the persistent
wires from `bPer`, the resources from `bRes`, the scratch from `bSc` (temporaries from `bTmp`,
ports and indicators from `bLk`). -/
structure LfOff where
  /-- The width `Lr + Lc + Li` of the outer label. -/
  L : ℕ
  /-- The width `ah + al` of the inner label. -/
  li : ℕ
  /-- The table width `w = wd ah al K`. -/
  w : ℕ
  /-- `2 w`, the number of measured bits of a consumption. -/
  ww : ℕ
  /-- `2 w + 1`, the read width. -/
  kr : ℕ
  /-- `2^Lr`. -/
  pr : ℕ
  /-- `2^Lc`. -/
  pc : ℕ
  /-- `2^Li`. -/
  pi : ℕ
  /-- `2^ah`. -/
  ph : ℕ
  /-- `2^al`. -/
  pl : ℕ
  /-- `2^al K`. -/
  plK : ℕ
  /-- `2^Lr 2^Li`, the number of combined indicators. -/
  nG : ℕ
  /-- `2^Lc (2 w + 1)`, the number of words of the read scratch. -/
  nW : ℕ
  /-- The number of leaf data wires. -/
  qL : ℕ
  /-- The number of the interpreter's wires. -/
  np : ℕ
  /-- The first column indicator. -/
  oC : ℕ
  /-- The first combined indicator. -/
  oG : ℕ
  /-- The first word of the read scratch. -/
  oW : ℕ
  /-- The first wire of the target word. -/
  oT : ℕ
  /-- The scalar wire of the target word. -/
  oT0 : ℕ
  /-- The auxiliary wire. -/
  oA : ℕ
  /-- The first label bit. -/
  s0 : ℕ
  /-- The first persistent wire of the interpreter. -/
  sPer : ℕ
  /-- The first temporary of the interpreter. -/
  sTmp : ℕ
  /-- The first address bit. -/
  sLi : ℕ
  /-- The first port wire. -/
  sLk : ℕ
  /-- The first resource wire. -/
  sRes : ℕ
  /-- The first inner label bit of the canonical wires. -/
  R : ℕ
  /-- The first mode wire of the canonical wires. -/
  bMd : ℕ
  /-- The first persistent wire of the canonical wires. -/
  bPer : ℕ
  /-- The first resource wire of the canonical wires. -/
  bRes : ℕ
  /-- The first scratch wire of the canonical wires. -/
  bSc : ℕ
  /-- The first temporary in the canonical scratch. -/
  bTmp : ℕ
  /-- The first port wire in the canonical scratch. -/
  bLk : ℕ

/-- **The widths and sizes of a leaf-level call**: the label widths, the table width `w` and its
multiples, the powers of two, the numbers of indicators and words, the number of leaf data
wires and the number of the interpreter's wires. -/
structure LfBase where
  /-- The width `Lr + Lc + Li` of the outer label. -/
  L : ℕ
  /-- The width `ah + al` of the inner label. -/
  li : ℕ
  /-- The table width `w = wd ah al K`. -/
  w : ℕ
  /-- `2 w`. -/
  ww : ℕ
  /-- `2 w + 1`. -/
  kr : ℕ
  /-- `2^Lr`. -/
  pr : ℕ
  /-- `2^Lc`. -/
  pc : ℕ
  /-- `2^Li`. -/
  pi : ℕ
  /-- `2^ah`. -/
  ph : ℕ
  /-- `2^al`. -/
  pl : ℕ
  /-- `2^al K`. -/
  plK : ℕ
  /-- `2^Lr 2^Li`. -/
  nG : ℕ
  /-- `2^Lc (2 w + 1)`. -/
  nW : ℕ
  /-- The number of leaf data wires. -/
  qL : ℕ
  /-- The number of the interpreter's wires. -/
  np : ℕ

/-- **The widths and sizes of a leaf-level call**, by counted arithmetic from the parameters. -/
def lfBaseR (bexp m K Lr Lc Li ah al : ℕ) : Cnt LfBase := do
  let L₁ ← addN Lr Lc
  let L ← addN L₁ Li
  let li ← addN ah al
  let w ← LeafCall.wdR ah al K
  let ww ← addN w w
  let kr ← addN ww 1
  let pr ← pow2C Lr
  let pc ← pow2C Lc
  let pi ← pow2C Li
  let ph ← pow2C ah
  let pl ← pow2C al
  let plK ← mulC pl K
  let nG ← mulC pr pi
  let nW ← mulC pc kr
  let q₁ ← addN m 1
  let qL ← addN q₁ bexp
  let nD ← Micro.nDR bexp m K
  let io ← Micro.iwOffR bexp m K nD
  let np ← addN io.card 5
  pure ⟨L, li, w, ww, kr, pr, pc, pi, ph, pl, plK, nG, nW, qL, np⟩

/-- **The offsets of a leaf-level call** from its widths and sizes `b` (`K` the width of the
program register), by counted sums and differences. -/
def lfRestR (K : ℕ) (b : LfBase) : Cnt LfOff := do
  let oC ← addN b.np b.pr
  let oG ← addN oC b.pc
  let oW ← addN oG b.nG
  let oT ← addN oW b.nW
  let oT0 ← addN oT b.ww
  let oA ← addN oT0 1
  let s0 ← addN oA 1
  let sPer ← addN 2 K
  let sTmp ← addN sPer b.qL
  let sLi ← addN s0 b.L
  let sLk ← addN sLi b.li
  let t₁ ← addN b.w b.pl
  let t₂ ← addN b.w t₁
  let sRes ← addN sLk t₂
  let rx ← subC s0 b.np
  let R ← addN b.L rx
  let bMd ← addN R b.li
  let bPer ← addN bMd 2
  let bRes ← addN bPer b.qL
  let w4 ← addN b.ww b.ww
  let bSc ← addN bRes w4
  let bTmp ← addN bSc K
  let tL ← subC b.np sTmp
  let bLk ← addN bTmp tL
  pure ⟨b.L, b.li, b.w, b.ww, b.kr, b.pr, b.pc, b.pi, b.ph, b.pl, b.plK, b.nG, b.nW, b.qL, b.np,
    oC, oG, oW, oT, oT0, oA, s0, sPer, sTmp, sLi, sLk, sRes, R, bMd, bPer, bRes, bSc, bTmp, bLk⟩

/-- **The offsets of a leaf-level call**, by counted arithmetic from the parameters. -/
def lfOffR (bexp m K Lr Lc Li ah al : ℕ) : Cnt LfOff := do
  let b ← lfBaseR bexp m K Lr Lc Li ah al
  lfRestR K b

/-- The offsets of a leaf-level call (the value of `lfOffR`). -/
def lfOff (bexp m K Lr Lc Li ah al : ℕ) : LfOff := (lfOffR bexp m K Lr Lc Li ah al).val

/-- Evaluates the offsets. -/
macro "lf_offsets" : tactic => `(tactic| simp only [lfOff, lfOffR, lfBaseR, lfRestR, val_bind,
  addN_val, mulC_val, subC_val, pow2C_val, val_pure, LeafCall.wdR_val, Micro.nDR_val,
  Micro.iwOffR_val])

section Fields

variable (bexp m K Lr Lc Li ah al : ℕ)

/-- The number of the interpreter's wires. -/
local notation "NP" =>
  Rk.card (_root_.Graded.Micro.PL bexp m K ⊕ Fin (_root_.Graded.Micro.tL bexp m K))

lemma lfOff_L : (lfOff bexp m K Lr Lc Li ah al).L = Lr + Lc + Li := by lf_offsets
lemma lfOff_li : (lfOff bexp m K Lr Lc Li ah al).li = ah + al := by lf_offsets
lemma lfOff_w : (lfOff bexp m K Lr Lc Li ah al).w = wd ah al K := by lf_offsets
lemma lfOff_ww : (lfOff bexp m K Lr Lc Li ah al).ww = wd ah al K + wd ah al K := by lf_offsets
lemma lfOff_kr : (lfOff bexp m K Lr Lc Li ah al).kr = wd ah al K + wd ah al K + 1 := by lf_offsets
lemma lfOff_pr : (lfOff bexp m K Lr Lc Li ah al).pr = 2 ^ Lr := by lf_offsets
lemma lfOff_pc : (lfOff bexp m K Lr Lc Li ah al).pc = 2 ^ Lc := by lf_offsets
lemma lfOff_pi : (lfOff bexp m K Lr Lc Li ah al).pi = 2 ^ Li := by lf_offsets
lemma lfOff_ph : (lfOff bexp m K Lr Lc Li ah al).ph = 2 ^ ah := by lf_offsets
lemma lfOff_pl : (lfOff bexp m K Lr Lc Li ah al).pl = 2 ^ al := by lf_offsets
lemma lfOff_plK : (lfOff bexp m K Lr Lc Li ah al).plK = 2 ^ al * K := by lf_offsets
lemma lfOff_nG : (lfOff bexp m K Lr Lc Li ah al).nG = 2 ^ Lr * 2 ^ Li := by lf_offsets
lemma lfOff_nW : (lfOff bexp m K Lr Lc Li ah al).nW =
    2 ^ Lc * (wd ah al K + wd ah al K + 1) := by lf_offsets
lemma lfOff_qL : (lfOff bexp m K Lr Lc Li ah al).qL = m + 1 + bexp := by lf_offsets
lemma lfOff_np : (lfOff bexp m K Lr Lc Li ah al).np = NP := by lf_offsets; rw [Micro.card_PLT]
lemma lfOff_oC : (lfOff bexp m K Lr Lc Li ah al).oC = NP + 2 ^ Lr := by
  lf_offsets; rw [Micro.card_PLT]
lemma lfOff_oG : (lfOff bexp m K Lr Lc Li ah al).oG = NP + 2 ^ Lr + 2 ^ Lc := by
  lf_offsets; rw [Micro.card_PLT]
lemma lfOff_oW : (lfOff bexp m K Lr Lc Li ah al).oW = NP + 2 ^ Lr + 2 ^ Lc + 2 ^ Lr * 2 ^ Li := by
  lf_offsets; rw [Micro.card_PLT]
lemma lfOff_oT : (lfOff bexp m K Lr Lc Li ah al).oT =
    NP + 2 ^ Lr + 2 ^ Lc + 2 ^ Lr * 2 ^ Li + 2 ^ Lc * (wd ah al K + wd ah al K + 1) := by
  lf_offsets; rw [Micro.card_PLT]
lemma lfOff_oT0 : (lfOff bexp m K Lr Lc Li ah al).oT0 =
    NP + 2 ^ Lr + 2 ^ Lc + 2 ^ Lr * 2 ^ Li + 2 ^ Lc * (wd ah al K + wd ah al K + 1) +
      (wd ah al K + wd ah al K) := by
  lf_offsets; rw [Micro.card_PLT]
lemma lfOff_oA : (lfOff bexp m K Lr Lc Li ah al).oA =
    NP + 2 ^ Lr + 2 ^ Lc + 2 ^ Lr * 2 ^ Li + 2 ^ Lc * (wd ah al K + wd ah al K + 1) +
      (wd ah al K + wd ah al K) + 1 := by
  lf_offsets; rw [Micro.card_PLT]

/-- The number of wires of the read-only workspace `Lf.RoX`. -/
lemma card_RoX : Rk.card (_root_.Graded.Level.Lf.RoX Lr Lc Li (_root_.Graded.Level.Lf.kw ah al K)) =
    2 ^ Lr + 2 ^ Lc + 2 ^ Lr * 2 ^ Li + 2 ^ Lc * (wd ah al K + wd ah al K + 1) +
      (wd ah al K + wd ah al K) + 1 + 1 := by
  show 2 ^ Lr + (2 ^ Lc + 2 ^ Lr * 2 ^ Li) +
    (2 ^ Lc * (wd ah al K + wd ah al K + 1) + ((wd ah al K + wd ah al K + 1) + 1)) = _
  omega

/-- The label starts after the interpreter's wires and the workspace. -/
lemma lfOff_s0 : (lfOff bexp m K Lr Lc Li ah al).s0 =
    Rk.card ((_root_.Graded.Micro.PL bexp m K ⊕ Fin (_root_.Graded.Micro.tL bexp m K)) ⊕
      _root_.Graded.Level.Lf.RoX Lr Lc Li (_root_.Graded.Level.Lf.kw ah al K)) := by
  rw [Rk.card_sum, card_RoX]
  lf_offsets
  rw [Micro.card_PLT]
  omega

end Fields

/-! ### The ranks of the read wires -/

section ReadRanks

variable {bexp m K Lr Lc Li ah al : ℕ}

/-- The wires of the selected leaf call of a leaf-level call. -/
local notation "LW" => _root_.Graded.Level.Lf.LfW bexp m K Lr Lc Li ah al

/-- The rank of a wire of the selected leaf call, as a number. -/
local notation "rkW" v => ((Rk.rk (v : LW) : Fin (Rk.card LW)) : ℕ)

/-- The number of the interpreter's wires. -/
local notation "NP" =>
  Rk.card (_root_.Graded.Micro.PL bexp m K ⊕ Fin (_root_.Graded.Micro.tL bexp m K))

/-- The column indicator `[column = c]` has rank `oC + rk c`. -/
lemma rk_iCW (c : Bits (Fin Lc)) :
    (rkW (_root_.Graded.Level.Lf.iCW c)) =
      (lfOff bexp m K Lr Lc Li ah al).oC + (Rk.rk c : Fin (Rk.card (Bits (Fin Lc)))) := by
  have e : (rkW (_root_.Graded.Level.Lf.iCW c)) =
      NP + (2 ^ Lr + (Rk.rk c : Fin (Rk.card (Bits (Fin Lc))))) := rfl
  rw [e, lfOff_oC]
  omega

/-- The combined indicator `[row = a][internal = b]` has rank `oG + rk (a, b)`. -/
lemma rk_iGW (p : Bits (Fin Lr) × Bits (Fin Li)) :
    (rkW (_root_.Graded.Level.Lf.iGW p)) =
      (lfOff bexp m K Lr Lc Li ah al).oG +
        (Rk.rk p : Fin (Rk.card (Bits (Fin Lr) × Bits (Fin Li)))) := by
  have e : (rkW (_root_.Graded.Level.Lf.iGW p)) =
      NP + (2 ^ Lr + (2 ^ Lc + (Rk.rk p : Fin (Rk.card (Bits (Fin Lr) × Bits (Fin Li)))))) :=
    rfl
  rw [e, lfOff_oG]
  omega

/-- The word wire `q = (column, bit)` of the read scratch has rank `oW + rk q`. -/
lemma rk_wdW (q : Bits (Fin Lc) × Fin (_root_.Graded.Level.Lf.kw ah al K)) :
    (rkW (_root_.Graded.Level.Lf.wdW q)) =
      (lfOff bexp m K Lr Lc Li ah al).oW +
        (Rk.rk q : Fin (Rk.card (Bits (Fin Lc) × Fin (_root_.Graded.Level.Lf.kw ah al K)))) := by
  have e : (rkW (_root_.Graded.Level.Lf.wdW q)) =
      NP + ((2 ^ Lr + (2 ^ Lc + 2 ^ Lr * 2 ^ Li)) +
        (Rk.rk q : Fin (Rk.card (Bits (Fin Lc) × Fin (_root_.Graded.Level.Lf.kw ah al K))))) :=
    rfl
  rw [e, lfOff_oW]
  omega

/-- The mask wire `k` of the target word has rank `oT + k`. -/
lemma rk_cR (k : Fin (wd ah al K + wd ah al K)) :
    (rkW (_root_.Graded.Level.Lf.cR k)) = (lfOff bexp m K Lr Lc Li ah al).oT + k := by
  have e : (rkW (_root_.Graded.Level.Lf.cR k)) =
      NP + ((2 ^ Lr + (2 ^ Lc + 2 ^ Lr * 2 ^ Li)) +
        (2 ^ Lc * (wd ah al K + wd ah al K + 1) + (k : ℕ))) := rfl
  rw [e, lfOff_oT]
  omega

/-- The scalar wire of the target word has rank `oT0`. -/
lemma rk_c0R :
    (rkW (_root_.Graded.Level.Lf.c0R)) = (lfOff bexp m K Lr Lc Li ah al).oT0 := by
  have e : (rkW (_root_.Graded.Level.Lf.c0R)) =
      NP + ((2 ^ Lr + (2 ^ Lc + 2 ^ Lr * 2 ^ Li)) +
        (2 ^ Lc * (wd ah al K + wd ah al K + 1) + (wd ah al K + wd ah al K + 0))) := rfl
  rw [e, lfOff_oT0]
  omega

/-- The auxiliary wire has rank `oA`. -/
lemma rk_axW :
    (rkW (_root_.Graded.Level.Lf.axW)) = (lfOff bexp m K Lr Lc Li ah al).oA := by
  have e : (rkW (_root_.Graded.Level.Lf.axW)) =
      NP + ((2 ^ Lr + (2 ^ Lc + 2 ^ Lr * 2 ^ Li)) +
        (2 ^ Lc * (wd ah al K + wd ah al K + 1) + ((wd ah al K + wd ah al K + 1) + 0))) := rfl
  rw [e, lfOff_oA]
  omega

end ReadRanks

/-! ### The table -/

/-- **The rank of an address**: `Fin.append h β` (low bits `h`, high bits `β`) has rank
`rk h + 2^p rk β`. -/
lemma rk_append {p q : ℕ} (h : Bits (Fin p)) (β : Bits (Fin q)) :
    ((Rk.rk (Fin.append h β : Bits (Fin (p + q))) : Fin (Rk.card (Bits (Fin (p + q))))) : ℕ) =
      ((Rk.rk h : Fin (Rk.card (Bits (Fin p)))) : ℕ) +
        2 ^ p * ((Rk.rk β : Fin (Rk.card (Bits (Fin q)))) : ℕ) := by
  rw [Rk.rk_fun, Rk.rk_fun, Rk.rk_fun, Fin.sum_univ_add, Finset.mul_sum]
  simp only [Fin.append_left, Fin.append_right, Rk.card_bool, Fin.val_castAdd, Fin.val_natAdd,
    pow_add]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  ring

/-- **The bits of the leaf strings on ranks** (`Lf.tab`): bit `k` of the leaf string of the outer
label of ranks `(a, l, b)` at the address of ranks `(h, β)`, whose rank is `h + 2^ah β`
(`rk_append`); the empty label of the lookup (`_x`) is not read. -/
def adR (dR : ℕ → ℕ → ℕ → ℕ → ℕ → Cnt Bool) (ph a l b : ℕ) (_x h β k : ℕ) : Cnt Bool := do
  let t ← mulC ph β
  let ad ← addN h t
  dR a l b ad k

/-- **An entry of the table of the rule**: entry `(i, j)` of the matrix `Lf.lkQr D` of the outer
label of ranks `(a, l, b)`, the block matrix of the lookup (`XorLk.lkQR`) on the empty label of
rank `0`. -/
def entR (o : LfOff) (K : ℕ) (dR : ℕ → ℕ → ℕ → ℕ → ℕ → Cnt Bool) (a l b i j : ℕ) : Cnt Bool :=
  XorLk.lkQR o.w o.ph o.plK K (adR dR o.ph a l b) 0 i j

/-- **The table of the rule** (`CRule.Q`): the entries of the matrices of all outer labels, by
counted loops over the ranks of the row, column and internal parts and the two indices. -/
def tabR (o : LfOff) (K : ℕ) (dR : ℕ → ℕ → ℕ → ℕ → ℕ → Cnt Bool) :
    Cnt (List (List (List (List (List Bool))))) := do
  let as ← rangeC o.pr
  let ls ← rangeC o.pc
  let bs ← rangeC o.pi
  let is ← rangeC o.ww
  mapC (fun a => mapC (fun l => mapC (fun b => mapC (fun i =>
    mapC (fun j => entR o K dR a l b i j) is) is) bs) ls) as

/-- A list of ranks mapped to a list `ofFn`. -/
lemma map_range_ofFn {α : Type*} {n : ℕ} (G : ℕ → α) (F : Fin n → α)
    (h : ∀ r : Fin n, G r = F r) : (List.range n).map G = List.ofFn F := by
  rw [List.ofFn_eq_map, ← RkOrd.map_val_finRange n, List.map_map]
  exact List.map_congr_left fun r _ => h r

/-- `false`, `true` are the values of `0`, `1` in `ZMod 2`. -/
lemma decide_bv (t : Bool) : decide (bv t = 1) = t := by
  cases t <;> decide

section Table

variable {bexp m K Lr Lc Li ah al : ℕ}

/-- **An entry of the table on ranks.** -/
theorem entR_val (D : _root_.Graded.Level.Lf.DescL Lr Lc Li ah al K)
    (dR : ℕ → ℕ → ℕ → ℕ → ℕ → Cnt Bool)
    (hd : ∀ (r : Bits (Fin Lr)) (c : Bits (Fin Lc)) (i : Bits (Fin Li)) (a : Bits (Fin (ah + al)))
      (k : Fin K), (dR (Rk.rk r : Fin (Rk.card (Bits (Fin Lr))))
        (Rk.rk c : Fin (Rk.card (Bits (Fin Lc)))) (Rk.rk i : Fin (Rk.card (Bits (Fin Li))))
        (Rk.rk a : Fin (Rk.card (Bits (Fin (ah + al))))) k).val = D r c i a k)
    (a : Fin (Rk.card (Bits (Fin Lr)))) (l : Fin (Rk.card (Bits (Fin Lc))))
    (b : Fin (Rk.card (Bits (Fin Li)))) (i j : Fin (wd ah al K + wd ah al K)) :
    (entR (lfOff bexp m K Lr Lc Li ah al) K dR a l b i j).val =
      decide (_root_.Graded.Level.Lf.lkQr D (Rk.unrk a) (Rk.unrk l) (Rk.unrk b) i j = 1) := by
  set fb : Bits (Fin 0) → Bits (Fin ah) → Bits (Fin al) → Bits (Fin K) :=
    fun _ h β => D (Rk.unrk a) (Rk.unrk l) (Rk.unrk b) (Fin.append h β) with hfb
  have hf : ∀ (x : Bits (Fin 0)) (h : Bits (Fin ah)) (β : Bits (Fin al)) (k : Fin K),
      (adR dR (2 ^ ah) a l b (Rk.rk x : Fin (Rk.card (Bits (Fin 0))))
        (Rk.rk h : Fin (Rk.card (Bits (Fin ah)))) (Rk.rk β : Fin (Rk.card (Bits (Fin al))))
        k).val = fb x h β k := by
    intro x h β k
    simp only [adR, val_bind, mulC_val, addN_val]
    rw [← rk_append h β]
    have := hd (Rk.unrk a) (Rk.unrk l) (Rk.unrk b) (Fin.append h β) k
    rwa [Rk.rk_unrk, Rk.rk_unrk, Rk.rk_unrk] at this
  have h0 := XorLk.lkQR_val fb (adR dR (2 ^ ah) a l b) hf (fun j => j.elim0) i j
  have hx : ((Rk.rk (fun j : Fin 0 => j.elim0 : Bits (Fin 0)) :
      Fin (Rk.card (Bits (Fin 0)))) : ℕ) = 0 := by
    have := (Rk.rk (fun j : Fin 0 => j.elim0 : Bits (Fin 0)) :
      Fin (Rk.card (Bits (Fin 0)))).isLt
    simp only [Rk.card_fun, Rk.card_bool, pow_zero] at this
    omega
  rw [hx] at h0
  have e : _root_.Graded.Level.Lf.lkQr D (Rk.unrk a) (Rk.unrk l) (Rk.unrk b) i j =
      _root_.Graded.XorLk.Wires.lkQ fb (fun j => j.elim0) i j := rfl
  rw [e, ← h0, entR, lfOff_w, lfOff_ph, lfOff_plK, decide_bv]

/-- **The table of the rule on ranks**: the nested table of `CRule.ofAbs` for the matrices
`Lf.lkQr D`. -/
theorem tabR_val (D : _root_.Graded.Level.Lf.DescL Lr Lc Li ah al K)
    (dR : ℕ → ℕ → ℕ → ℕ → ℕ → Cnt Bool)
    (hd : ∀ (r : Bits (Fin Lr)) (c : Bits (Fin Lc)) (i : Bits (Fin Li)) (a : Bits (Fin (ah + al)))
      (k : Fin K), (dR (Rk.rk r : Fin (Rk.card (Bits (Fin Lr))))
        (Rk.rk c : Fin (Rk.card (Bits (Fin Lc)))) (Rk.rk i : Fin (Rk.card (Bits (Fin Li))))
        (Rk.rk a : Fin (Rk.card (Bits (Fin (ah + al))))) k).val = D r c i a k) :
    (tabR (lfOff bexp m K Lr Lc Li ah al) K dR).val =
      List.ofFn fun a : Fin (Rk.card (Bits (Fin Lr))) => List.ofFn fun l : Fin (Rk.card
        (Bits (Fin Lc))) => List.ofFn fun b : Fin (Rk.card (Bits (Fin Li))) =>
      List.ofFn fun i : Fin (wd ah al K + wd ah al K) =>
      List.ofFn fun j : Fin (wd ah al K + wd ah al K) =>
        decide (_root_.Graded.Level.Lf.lkQr D (Rk.unrk a) (Rk.unrk l) (Rk.unrk b) i j = 1) := by
  simp only [tabR, val_bind, rangeC_val', mapC_val, lfOff_pr, lfOff_pc, lfOff_pi, lfOff_ww]
  refine map_range_ofFn (n := Rk.card (Bits (Fin Lr))) _ _ fun a => ?_
  refine map_range_ofFn (n := Rk.card (Bits (Fin Lc))) _ _ fun l => ?_
  refine map_range_ofFn (n := Rk.card (Bits (Fin Li))) _ _ fun b => ?_
  refine map_range_ofFn _ _ fun i => ?_
  refine map_range_ofFn _ _ fun j => ?_
  exact entR_val D dR hd a l b i j

end Table

/-! ### The rule -/

/-- **The wires of `n` consecutive ranks from `off`**, numbered by `sR`. -/
def offListR (sR : ℕ → Cnt ℕ) (off n : ℕ) : Cnt (List ℕ) := do
  let rs ← rangeC n
  mapC (fun r => do
    let t ← addN off r
    sR t) rs

lemma offListR_val (sR : ℕ → Cnt ℕ) (off n : ℕ) :
    (offListR sR off n).val = (List.range n).map fun r => (sR (off + r)).val := by
  simp only [offListR, val_bind, rangeC_val', mapC_val, addN_val]

/-- **The correction rule of lookup `b` of a leaf-level call** (`Lf.corr D b`): the label widths,
`2 w` measured bits, the table `tabR` of the matrices `Lf.lkQr D`, the combined indicators, the
column indicators, the words, the auxiliary wire, the target word, its scalar wire, and the port
of lookup `b` (the data register of the consumption), numbered by `sR` on the ranks of the wires
of the selected leaf call; `o` the offsets `lfOff`. -/
def lfRuleR (b : Bool) (Lr Lc Li ah al K : ℕ) (o : LfOff) (dR : ℕ → ℕ → ℕ → ℕ → ℕ → Cnt Bool)
    (sR : ℕ → Cnt ℕ) : Cnt CRule := do
  let Q ← tabR o K dR
  let g ← offListR sR o.oG o.nG
  let C ← offListR sR o.oC o.pc
  let wl ← offListR sR o.oW o.nW
  let aux ← sR o.oA
  let c ← offListR sR o.oT o.ww
  let c₀ ← sR o.oT0
  let lo ← XorLk.regOffR o.L ah al K
  let ol ← XorLk.portListR lo (Micro.thenR (SelLeaf.eLkR b lo K o.s0) sR)
  pure ⟨Lr, Lc, Li, o.ww, Q, g, C, wl, aux, c, c₀, ol⟩

section Rule

variable {bexp m K Lr Lc Li ah al : ℕ}

/-- The wires of the selected leaf call of a leaf-level call. -/
local notation "LW" => _root_.Graded.Level.Lf.LfW bexp m K Lr Lc Li ah al

/-- The rank of a wire of the selected leaf call, as a number. -/
local notation "rkW" v => ((Rk.rk (v : LW) : Fin (Rk.card LW)) : ℕ)

/-- **The counted rule of the corrections of lookup `b`** is the rule `CRule.ofAbs` of the
corrections `Lf.corr D b` (Eq. (161) with the reads of Eq. (222)), its wires numbered by `f`: the
table of the matrices `Lf.lkQr D` of the outer labels in the order of their ranks, the
indicators, words, auxiliary wire and target word of the read scratch, and the port of lookup
`b`. -/
theorem lfRuleR_val (b : Bool) (f : LW → ℕ) (sR : ℕ → Cnt ℕ)
    (hs : ∀ v : LW, (sR (rkW v)).val = f v)
    (D : _root_.Graded.Level.Lf.DescL Lr Lc Li ah al K) (dR : ℕ → ℕ → ℕ → ℕ → ℕ → Cnt Bool)
    (hd : ∀ (r : Bits (Fin Lr)) (c : Bits (Fin Lc)) (i : Bits (Fin Li)) (a : Bits (Fin (ah + al)))
      (k : Fin K), (dR (Rk.rk r : Fin (Rk.card (Bits (Fin Lr))))
        (Rk.rk c : Fin (Rk.card (Bits (Fin Lc)))) (Rk.rk i : Fin (Rk.card (Bits (Fin Li))))
        (Rk.rk a : Fin (Rk.card (Bits (Fin (ah + al))))) k).val = D r c i a k) :
    (lfRuleR b Lr Lc Li ah al K (lfOff bexp m K Lr Lc Li ah al) dR sR).val =
      CRule.ofAbs f Lr Lc Li (wd ah al K + wd ah al K) (_root_.Graded.Level.Lf.lkQr D)
        _root_.Graded.Level.Lf.iGW _root_.Graded.Level.Lf.iCW _root_.Graded.Level.Lf.wdW
        _root_.Graded.Level.Lf.axW _root_.Graded.Level.Lf.cR _root_.Graded.Level.Lf.c0R
        (_root_.Graded.SelLeaf.W b).port := by
  have hg : (offListR sR (lfOff bexp m K Lr Lc Li ah al).oG
      (lfOff bexp m K Lr Lc Li ah al).nG).val =
      List.ofFn fun r : Fin (Rk.card (Bits (Fin Lr) × Bits (Fin Li))) =>
        f (_root_.Graded.Level.Lf.iGW (Rk.unrk r)) := by
    rw [offListR_val, lfOff_nG]
    refine map_range_ofFn (n := Rk.card (Bits (Fin Lr) × Bits (Fin Li))) _ _ fun r => ?_
    rw [← hs, rk_iGW, Rk.rk_unrk]
  have hC : (offListR sR (lfOff bexp m K Lr Lc Li ah al).oC
      (lfOff bexp m K Lr Lc Li ah al).pc).val =
      List.ofFn fun r : Fin (Rk.card (Bits (Fin Lc))) =>
        f (_root_.Graded.Level.Lf.iCW (Rk.unrk r)) := by
    rw [offListR_val, lfOff_pc]
    refine map_range_ofFn (n := Rk.card (Bits (Fin Lc))) _ _ fun r => ?_
    rw [← hs, rk_iCW, Rk.rk_unrk]
  have hW : (offListR sR (lfOff bexp m K Lr Lc Li ah al).oW
      (lfOff bexp m K Lr Lc Li ah al).nW).val =
      List.ofFn fun r : Fin (Rk.card (Bits (Fin Lc) × Fin (wd ah al K + wd ah al K + 1))) =>
        f (_root_.Graded.Level.Lf.wdW (Rk.unrk r)) := by
    rw [offListR_val, lfOff_nW]
    refine map_range_ofFn
      (n := Rk.card (Bits (Fin Lc) × Fin (wd ah al K + wd ah al K + 1))) _ _ fun r => ?_
    rw [← hs, rk_wdW, Rk.rk_unrk]
  have hc : (offListR sR (lfOff bexp m K Lr Lc Li ah al).oT
      (lfOff bexp m K Lr Lc Li ah al).ww).val =
      List.ofFn fun i : Fin (wd ah al K + wd ah al K) => f (_root_.Graded.Level.Lf.cR i) := by
    rw [offListR_val, lfOff_ww]
    refine map_range_ofFn _ _ fun i => ?_
    rw [← hs, rk_cR]
  have ha : (sR (lfOff bexp m K Lr Lc Li ah al).oA).val = f _root_.Graded.Level.Lf.axW := by
    rw [← hs, rk_axW]
  have hc0 : (sR (lfOff bexp m K Lr Lc Li ah al).oT0).val = f _root_.Graded.Level.Lf.c0R := by
    rw [← hs, rk_c0R]
  have ho : (XorLk.portListR (XorLk.regOffR (lfOff bexp m K Lr Lc Li ah al).L ah al K).val
      (Micro.thenR (SelLeaf.eLkR b (XorLk.regOffR (lfOff bexp m K Lr Lc Li ah al).L ah al K).val K
        (lfOff bexp m K Lr Lc Li ah al).s0) sR)).val =
      List.ofFn fun i : Fin (wd ah al K + wd ah al K) =>
        f ((_root_.Graded.SelLeaf.W (bexp := bexp) (m := m)
          (C := _root_.Graded.Level.Lf.RoX Lr Lc Li (_root_.Graded.Level.Lf.kw ah al K))
          (L := Lr + Lc + Li) (K := K) (ah := ah) (al := al) b).port i) := by
    rw [lfOff_L, lfOff_s0, XorLk.regOffR_val,
      XorLk.portListR_val _ f _ (SelLeaf.heLk b f sR hs), List.map_ofFn]
    rfl
  simp only [lfRuleR, val_bind, val_pure]
  rw [tabR_val D dR hd, hg, hC, hW, ha, hc, hc0, ho, lfOff_ww]
  rfl

end Rule

end PrgLeaf

end Gen

end Graded
