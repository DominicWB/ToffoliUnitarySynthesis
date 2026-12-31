import GradedSynthesis.Gen.PlanProv
import GradedSynthesis.Gen.InvLay

/-!
# The counted sizes of the wires of an invocation (Theorem 2.2)

The rank functions of the wires of an invocation at height `h + 1` (`Gen/InvLay.lean`) read the
sizes `IWN.of P h Lr Lc Li Scc` of its wires: the numbers `PlN.of P h` of the plan at height `h`,
the label widths and the number of scratch wires of the child calls. The generator of the
description of Theorem 2.2 computes these sizes by counted operations from the public data of the
recursion, computed once (`Plan.planSetupC l`, Sections 5.3, 6.3, 7.1, 7.3), and from the grid
exponent `gridExp l` of Eq. (132), also computed once (`Algo.X.gridC`, a given number `gE` here).

* `cwdC`: the numbers of child work wires and of child data wires of a node (the cardinalities of
  `CWt l h` and `CDt l h`, by recursion on the height); `bBC`: the data bits `bB l h` of the
  basis words of Lemma 5.2;
* **`plnC`**, **`plnC_val`**: the numbers `PlN.of (plan l) h` of the plan at height `h`, from the
  tables of the public data, the schedule (`hcLC`, `jcLC`), the routing ancillas and the basis
  words;
* `lfScC`: the scratch wires of a leaf-level call (Section 7.1); `nScN_eq`: the scratch of an
  invocation (Section 8) has `(IWO.ofN (IWN.of P h Lr Lc Li Scc)).nScN` wires;
* **`scCardC`**, **`scCardC_val`**: the number of scratch wires `Rk.card (ScX (plan l) h Lr Lc Li)`
  of a call at height `h`, by recursion on the height: the leaf scratch at height zero, and at
  height `h + 1` the registers of the invocation around the scratch of the child calls, whose
  internal labels have `Lch (plan l) h Li` bits;
* **`iwnC`**, **`iwnC_val`**: the sizes `IWN.of (plan l) h Lr Lc Li (ScX (plan l) h Lr Lc
  (Lch (plan l) h Li))` of the wires of an invocation at height `h + 1`;
* the costs: `two_pow_rtk_le` (the router of the supply at height `h` has `2^k ≤ 3 R_b + 1`
  intermediate positions), `rtk_ancN_lt` (the routing ancillas lie below `2^Z`), and
  **`plnC_cost_le`**: for `h ≤ k` the numbers of the plan cost at most
  `7 cAt l Z + (110 h + 140) U l Z` when `Zpl ≤ Z` (`U l Z = ((l + 1)^5 + Z) cB Z`);
  `lfScC_cost_le`: the leaf scratch costs at most `cAt l Z + 30 U l Z`;
* `labGro l h = Σ_{g < h} (Lin (g + 1) + 1)`: the internal label bits added below height `h`, at
  most `l + 1` for `h ≤ k + 1` (`labGro_le`, from `1 + I_k`, Eq. (214));
* **`scCardC_cost_le`**: the scratch wires of a call at height `h ≤ H ≤ k + 1` cost at most
  `h (7 cAt l Z + (110 H + 150) U l Z) + cAt l Z + 30 U l Z`, and **`iwnC_cost_le`**: the sizes of
  an invocation at height `h + 1 ≤ k + 1` at most
  `(h + 1) (7 cAt l Z + (110 h + 150) U l Z) + cAt l Z + 30 U l Z`, when `Zpl ≤ Z` and the sizes
  of the invocations below, with the internal labels of the recursion, lie below `2^Z` (an
  explicit bit length for this is given in `Gen/InvLayNumSz.lean`).
-/

namespace Graded

namespace Gen

namespace IL

open Exec Graded.Level Graded.Round Graded.Prog Graded.Supply Graded.Bank

/-! ### The numbers of the schedule -/

/-- **The counted numbers of child work wires and of child data wires** of a node at height
`h + 1` (`Rk.card (CWt l h)`, `Rk.card (CDt l h)`), with the grid exponent `gE`: `gE + 1` and
`bexp l` at height zero, and at every level the selector, flag, timestamp and grade wires
`10 + 2 hcL + jcL`, respectively the `hcL + jcL` graded data wires. -/
def cwdC (gE l : ℕ) : ℕ → Cnt (ℕ × ℕ)
  | 0 => do
    let a ← addN gE 1
    let b ← Plan.bexpC l
    pure (a, b)
  | k + 1 => do
    let r ← cwdC gE l k
    let hc ← Plan.hcLC l k
    let jc ← Plan.jcLC l k
    let hc2 ← mulC 2 hc
    let s ← addN 10 hc2
    let s' ← addN s jc
    let a ← addN r.1 s'
    let d ← addN hc jc
    let b ← addN r.2 d
    pure (a, b)

/-- The counted numbers of child work and data wires are the cardinalities of `CWt l h` and
`CDt l h`. -/
lemma cwdC_val (l : ℕ) : ∀ h,
    (cwdC (gridExp l) l h).val = (Rk.card (CWt l h), Rk.card (CDt l h))
  | 0 => by
    simp only [cwdC, val_bind, addN_val, Plan.bexpC_val, val_pure]
    rw [Rk.card_eq_fintypeCard (α := CWt l 0), Rk.card_eq_fintypeCard (α := CDt l 0)]
    rw [show Fintype.card (CWt l 0) = gridExp l + 1 from card_WW4_zero _ _ _,
      show Fintype.card (CDt l 0) = Depth.bexp l from card_DW_zero _ _ _]
  | k + 1 => by
    have ih := cwdC_val l k
    simp only [cwdC, val_bind, ih, Plan.hcLC_val, Plan.jcLC_val, mulC_val, addN_val, val_pure]
    rw [Rk.card_eq_fintypeCard (α := CWt l k), Rk.card_eq_fintypeCard (α := CDt l k),
      Rk.card_eq_fintypeCard (α := CWt l (k + 1)), Rk.card_eq_fintypeCard (α := CDt l (k + 1))]
    rw [show Fintype.card (CWt l (k + 1)) = Fintype.card (CWt l k) + (10 + 2 * hcL l k + jcL l k)
      from card_WW4_succ _ _ _ _,
      show Fintype.card (CDt l (k + 1)) = Fintype.card (CDt l k) + (hcL l k + jcL l k)
      from card_DW_succ _ _ _ _]

/-- **The counted data bits of the basis words** at height `h + 1` (Lemma 5.2):
`bB l h = zexp l (k + 1 - h)`, with the top height `k` read in the public data `D`. -/
def bBC (D : Plan.PubData) (l h : ℕ) : Cnt ℕ := do
  let k1 ← addN D.top 1
  let j ← subC k1 h
  let c ← ltC D.top j
  if c then Plan.bexpC l else do
    let p ← Plan.preC l j
    subC l p

lemma bBC_val {l : ℕ} (hl : 4095 ≤ l) (h : ℕ) :
    (bBC (Plan.planSetupC l).val l h).val = bB l h := by
  have ht : (Plan.planSetupC l).val.top = Depth.kk l := by
    rw [Plan.planSetupC_top hl, Plan.top_eq_kk hl]
  simp only [bBC, val_bind, addN_val, subC_val, ltC_val, ht]
  show _ = Depth.zexp l (Depth.kk l + 1 - h)
  unfold Depth.zexp
  by_cases hc : Depth.kk l < Depth.kk l + 1 - h
  · simp [hc, show ¬ (Depth.kk l + 1 - h ≤ Depth.kk l) by omega]
  · simp [hc, show Depth.kk l + 1 - h ≤ Depth.kk l by omega]

/-! ### The numbers of the plan at a height -/

/-- **The counted numbers of the plan at height `h`** (`PlN.of`), from the public data `D` and
the grid exponent `gE`: the group and entry bits of the inner label, the width and the supply
(read in the tables of `D`), the triples `Hn`, the routing ancillas `ancN`, the numbers of the
schedule and of the basis words (seed bits `rW` and scratch `Sw` of Lemma 5.2 for
`u = hcL + jcL`, `β = bB l h`, `t = 2 (l + 1)`). -/
def plnC (D : Plan.PubData) (gE l h : ℕ) : Cnt PlN := do
  let g ← Plan.gIAtC D h
  let k ← Plan.kIAtC D h
  let w ← Plan.widAtC D h
  let Rb ← Plan.RbAtC D h
  let M ← Plan.MAtC D h
  let q ← Plan.qAtC D h
  let rk ← Plan.rkAtC D h
  let hc ← Plan.hcLC l h
  let jc ← Plan.jcLC l h
  let H ← Gen.Level.HnR h hc
  let nA ← Gen.Bank.ancNR rk Rb
  let nb ← Gen.Level.nbOfR h
  let cd ← cwdC gE l h
  let u ← addN hc jc
  let β ← bBC D l h
  let l1 ← addN l 1
  let t ← mulC 2 l1
  let nrS ← Gen.Walsh.WG.rWR u β t
  let nSw ← Gen.Walsh.WG.cardSR u β t
  pure ⟨g, k, w, Rb, M, q, H, nA, hc, jc, nb, cd.1, cd.2, nrS, nSw⟩

/-- **The counted numbers of the plan are `PlN.of (plan l) h`** (`l ≥ 4095`, every height), on
the public data computed by `Plan.planSetupC l` and the grid exponent `gridExp l`. -/
theorem plnC_val {l : ℕ} (hl : 4095 ≤ l) (h : ℕ) :
    (plnC (Plan.planSetupC l).val (gridExp l) l h).val = PlN.of (Level.Pub.plan l) h := by
  obtain ⟨hw, hg, hk, -, -, hM, hq, hR, hrk⟩ := Plan.planNum_val hl h
  simp only [plnC, val_bind, val_pure, hw, hg, hk, hM, hq, hR, hrk, Plan.hcLC_val,
    Plan.jcLC_val, Gen.Level.HnR_val, Gen.Bank.ancNR_val, Gen.Level.nbOfR_val, cwdC_val,
    addN_val, mulC_val, bBC_val hl, Gen.Walsh.WG.rWR_val, Gen.Walsh.WG.cardSR_val,
    hc_add_jc hl]
  rfl

/-! ### The scratch wires -/

/-- **The counted scratch wires of a leaf-level call** (`P.LfSc`, Section 7.1): the program
register `K`, the temporaries `tL` of the leaf circuit, the two ports of width `wid 0` and the
`2^{al}` low indicators. -/
def lfScC (D : Plan.PubData) (gE l : ℕ) : Cnt ℕ := do
  let b ← Plan.bexpC l
  let K ← Plan.KLC l
  let nD ← Gen.Micro.nDR b gE K
  let nF ← Gen.Micro.nFR b
  let b2 ← mulC 2 b
  let b3 ← addN b2 3
  let t1 ← addN nD b3
  let t2 ← addN t1 nF
  let tL ← addN t2 3
  let w ← Plan.widAtC D 0
  let pa ← pow2C D.al
  let x1 ← addN w pa
  let x2 ← addN w x1
  let x3 ← addN K tL
  addN x3 x2

/-- The scratch of a leaf-level call, block by block. -/
lemma card_ScX_zero_eq {l : ℕ} (P : Level.Plan l) (Lr Lc Li : ℕ) :
    Rk.card (ScX P 0 Lr Lc Li) = KL l + Graded.Micro.tL (Depth.bexp l) (gridExp l) (KL l) +
      (P.wid 0 + (P.wid 0 + 2 ^ P.al)) := rfl

lemma lfScC_val {l : ℕ} (hl : 4095 ≤ l) (Lr Lc Li : ℕ) :
    (lfScC (Plan.planSetupC l).val (gridExp l) l).val =
      Rk.card (ScX (Level.Pub.plan l) 0 Lr Lc Li) := by
  have hw := (Plan.planNum_val hl 0).1
  simp only [lfScC, val_bind, Plan.bexpC_val, Plan.KLC_val, Gen.Micro.nDR_val,
    Gen.Micro.nFR_val, mulC_val, addN_val, hw, pow2C_val, Plan.planSetupC_al hl]
  rw [card_ScX_zero_eq, Graded.Micro.tL_eq]

/-- **The number of scratch wires of an invocation from its sizes**: the offsets of the scratch
and of the end of the wires differ by the blocks of the scratch (Section 8). -/
lemma nScN_ofN (N : IWN) : (IWO.ofN N).nScN = 1 + 2 ^ (N.Li + (N.pl.g + N.pl.k) + 1) +
    2 ^ N.Lr * 2 ^ (N.Li + (N.pl.g + N.pl.k) + 1) + 2 ^ N.Lc * (N.pl.w + N.pl.w + 1) +
    (N.pl.w + N.pl.w + 1) + 1 + 2 ^ N.Lc * N.pl.nrS + 1 + 2 + N.pl.nrS + N.pl.nSw + N.pl.nSup +
    7 + N.pl.nTs + N.pl.nPc + N.nSc := by
  have e1 : (IWO.ofN N).nScN = (IWO.ofN N).card - (IWO.ofN N).sc := rfl
  have e2 : (IWO.ofN N).sup = (IWO.ofN N).sc + 1 + 2 ^ (N.Li + (N.pl.g + N.pl.k) + 1) +
      2 ^ N.Lr * 2 ^ (N.Li + (N.pl.g + N.pl.k) + 1) + 2 ^ N.Lc * (N.pl.w + N.pl.w + 1) +
      (N.pl.w + N.pl.w + 1) + 1 + 2 ^ N.Lc * N.pl.nrS + 1 + 2 + N.pl.nrS + N.pl.nSw := rfl
  have e3 : (IWO.ofN N).anS = (IWO.ofN N).sup + (N.pl.M + N.pl.nR5) + N.pl.nY +
      (N.pl.nEw + N.pl.nEw) + N.pl.nB := rfl
  have e4 : (IWO.ofN N).card = (IWO.ofN N).anS + 7 + N.pl.nTs + N.pl.nPc + N.nSc := rfl
  have e5 : N.pl.nSup = N.pl.M + ((N.pl.nR5 + N.pl.nY) + (N.pl.nEw + (N.pl.nEw + N.pl.nB))) :=
    rfl
  generalize 2 ^ (N.Li + (N.pl.g + N.pl.k) + 1) = X at e2 ⊢
  omega

section Cards

variable {l : ℕ} (P : Level.Plan l) (h Lr Lc Li : ℕ) (Scc : Type) [Rk Scc]

/-- The scratch of an invocation at height `h + 1`, block by block: the enable, the internal and
combined indicators of the full label, the read scratch of the child calls and of the seed loads,
the word registers, the supply's registers, the local registers and the child scratch. -/
lemma card_ScN_blocks : Rk.card (ScN P h Lr Lc Li Scc) = 1 + (2 ^ Lch P h Li +
    (2 ^ Lr * 2 ^ Lch P h Li + ((2 ^ Lc * P.kr h + (P.kr h + 1)) + ((2 ^ Lc * rS l h + 1) +
      ((2 + (rS l h + Rk.card (SwT l h))) + (Rk.card (SupS P h) + ((5 + 2) +
        (Rk.card (TsA l h) + (Rk.card (PieceR l h) + Rk.card Scc))))))))) := rfl

lemma card_SupS_eq : Rk.card (SupS P h) = (PlN.of P h).nSup := by
  show (P.sp h).M + (((P.sp h).q * (P.sp h).q + ((P.sp h).q + ((P.sp h).q +
    ((P.sp h).q * (P.sp h).q + ((P.sp h).q * (P.sp h).q + (Hn l h * (3 * (P.wid h + P.wid h)) +
      Hn l h * (((P.sp h).q * (P.sp h).q + ((P.sp h).q + (P.sp h).q)) *
        (P.wid h + P.wid h)))))))) +
    (Hn l h * ((P.sp h).q * (P.sp h).q + ((P.sp h).q + (P.sp h).q)) * P.wid h +
      (Hn l h * ((P.sp h).q * (P.sp h).q + ((P.sp h).q + (P.sp h).q)) * P.wid h +
        ((P.sp h).Rb * P.wid h + ((P.sp h).Rb * P.wid h +
          BatchW.ancN (P.sp h).rt.k (P.sp h).Rb))))) = _
  simp only [PlN.of, PlN.nSup, PlN.nR5, PlN.nY, PlN.nE, PlN.nEw, PlN.nB]
  omega

lemma card_TsA_eq : Rk.card (TsA l h) = (PlN.of P h).nTs := by
  show hcL l h + nWg (hcL l h) (jcL l h) (CWt l h) + 2 = _
  rw [nWg_eq]
  simp only [PlN.of, PlN.nTs, PlN.nWN]
  omega

lemma card_PieceR_eq : Rk.card (PieceR l h) = (PlN.of P h).nPc := by
  show 2 + ((6 + 23) + ((1 + 2 * hcL l h) + (1 + nWg (hcL l h) (jcL l h) (CWt l h)))) = _
  rw [nWg_eq]
  simp only [PlN.of, PlN.nPc, PlN.nWN]
  omega

/-- **The number of scratch wires of an invocation** computed from its sizes is the cardinality
of its scratch `ScN P h Lr Lc Li Scc` (Section 8). -/
lemma nScN_eq : (IWO.ofN (IWN.of P h Lr Lc Li Scc)).nScN = Rk.card (ScN P h Lr Lc Li Scc) := by
  rw [nScN_ofN, card_ScN_blocks, card_SupS_eq, card_TsA_eq P h, card_PieceR_eq P h]
  have e1 : Lch P h Li = Li + ((PlN.of P h).g + (PlN.of P h).k) + 1 := rfl
  have e2 : P.kr h = (PlN.of P h).w + (PlN.of P h).w + 1 := rfl
  have e3 : rS l h = (PlN.of P h).nrS := rfl
  have e4 : Rk.card (SwT l h) = (PlN.of P h).nSw := rfl
  rw [e1, e2, e3, e4]
  simp only [IWN.of]
  generalize 2 ^ (Li + ((PlN.of P h).g + (PlN.of P h).k) + 1) = X
  omega

end Cards

/-- **The counted scratch wires of a call at height `h`** with label widths `Lr`, `Lc`, `Li`
(`Rk.card (ScX (plan l) h Lr Lc Li)`, Section 8): the leaf scratch at height zero; at height
`h + 1` the numbers of the plan at height `h`, the scratch of the child calls (internal labels of
`Li + Lin (h + 1) + 1` bits) and the offsets of the invocation (`offC`), whose difference
`nScN` is the number of scratch wires of the invocation. -/
def scCardC (D : Plan.PubData) (gE l : ℕ) : ℕ → ℕ → ℕ → ℕ → Cnt ℕ
  | 0, _, _, _ => lfScC D gE l
  | h + 1, Lr, Lc, Li => do
    let p ← plnC D gE l h
    let a ← addN p.g p.k
    let b ← addN Li a
    let Lch ← addN b 1
    let nSc ← scCardC D gE l h Lr Lc Lch
    let O ← offC ⟨p, Lr, Lc, Li, nSc⟩
    pure O.nScN

/-- **The counted scratch wires are `Rk.card (ScX (plan l) h Lr Lc Li)`** (`l ≥ 4095`, every
height), with the ranking `ScX.instRkI` of the scratch. -/
theorem scCardC_val {l : ℕ} (hl : 4095 ≤ l) : ∀ h Lr Lc Li,
    (scCardC (Plan.planSetupC l).val (gridExp l) l h Lr Lc Li).val =
      Rk.card (ScX (Level.Pub.plan l) h Lr Lc Li)
  | 0, Lr, Lc, Li => lfScC_val hl Lr Lc Li
  | h + 1, Lr, Lc, Li => by
    simp only [scCardC, val_bind, val_pure, plnC_val hl h, addN_val]
    rw [scCardC_val hl h, offC_val]
    exact nScN_eq (Level.Pub.plan l) h Lr Lc Li _

/-! ### The sizes of an invocation -/

/-- **The counted sizes of the wires of an invocation** at height `h + 1` with label widths `Lr`,
`Lc`, `Li`: the numbers of the plan at height `h`, the label widths and the scratch wires of the
child calls (`scCardC` at height `h` with `Li + Lin (h + 1) + 1` internal bits). -/
def iwnC (D : Plan.PubData) (gE l h Lr Lc Li : ℕ) : Cnt IWN := do
  let p ← plnC D gE l h
  let a ← addN p.g p.k
  let b ← addN Li a
  let Lch ← addN b 1
  let nSc ← scCardC D gE l h Lr Lc Lch
  pure ⟨p, Lr, Lc, Li, nSc⟩

/-- **The counted sizes of an invocation are `IWN.of (plan l) h Lr Lc Li (ScX …)`** (`l ≥ 4095`,
every height), the sizes read by the rank functions of the wires of the invocation. -/
theorem iwnC_val {l : ℕ} (hl : 4095 ≤ l) (h Lr Lc Li : ℕ) :
    (iwnC (Plan.planSetupC l).val (gridExp l) l h Lr Lc Li).val =
      IWN.of (Level.Pub.plan l) h Lr Lc Li
        (ScX (Level.Pub.plan l) h Lr Lc (Lch (Level.Pub.plan l) h Li)) := by
  simp only [iwnC, val_bind, val_pure, plnC_val hl h, addN_val]
  rw [scCardC_val hl h]
  rfl

/-! ### The routers of the supplies -/

private lemma two_pow_clog_le (n : ℕ) : 2 ^ Nat.clog 2 n ≤ 2 * n + 1 := by
  rcases Nat.lt_or_ge n 2 with hn | hn
  · rw [Nat.clog_of_right_le_one (by omega) 2]
    omega
  · have h1 := Nat.pow_pred_clog_lt_self (b := 2) (by norm_num) (show 1 < n by omega)
    have hc : 0 < Nat.clog 2 n := Nat.clog_pos (by norm_num) (by omega)
    rw [Nat.pred_eq_sub_one] at h1
    have e : 2 ^ Nat.clog 2 n = 2 * 2 ^ (Nat.clog 2 n - 1) := by
      rw [← pow_succ', Nat.sub_add_cancel (by omega : 1 ≤ Nat.clog 2 n)]
    omega

/-- The elementary router of `n` events has `2^k ≤ 2 n + 1` intermediate positions. -/
lemma elemDataC_k_le (g n : ℕ) : 2 ^ (Plan.elemDataC g n).val.k ≤ 2 * n + 1 := by
  simp only [Plan.elemDataC, val_bind, val_pure, Plan.clogTwoC_val]
  exact two_pow_clog_le n

/-- The computed data of a packed call of `n` events: `2^k ≤ 2 n + R + 1`. -/
lemma levDataC_k_le (q₀ K₀ g n : ℕ) :
    2 ^ (Plan.levDataC q₀ K₀ g n).val.k ≤ 2 * n + (Plan.levDataC q₀ K₀ g n).val.R + 1 := by
  unfold Plan.levDataC
  simp only [val_bind]
  cases (Plan.sharpHypC K₀ g n).val
  · simp only [Bool.false_eq_true, if_false]
    have := elemDataC_k_le g n
    omega
  · simp only [if_true, val_bind]
    split
    · rename_i x _
      simp only [val_bind, Plan.binRtC_val, val_pure]
      have := Plan.two_pow_kB_le x.1
      omega
    · simp

/-- The computed supply at height `h`: `2^k ≤ 2 nE + R + 1`. -/
lemma planSpC_k_le (q₀ K₀ l h : ℕ) :
    2 ^ (Plan.planSpC q₀ K₀ l h).val.lev.k ≤
      2 * (Plan.planSpC q₀ K₀ l h).val.nE + (Plan.planSpC q₀ K₀ l h).val.lev.R + 1 := by
  unfold Plan.planSpC
  simp only [val_bind]
  split
  · simp only [val_bind, val_pure]
    exact levDataC_k_le _ _ _ _
  · simp only [val_bind, val_pure]
    have := elemDataC_k_le 0 (Plan.nEvC 1 (Plan.HnC l h).val).val
    omega

/-- **The routers of the plan** (Section 7.3): the router of the supply at height `h` has
`2^k ≤ 3 R_b + 1` intermediate positions (`l ≥ 4095`). -/
lemma two_pow_rtk_le {l : ℕ} (hl : 4095 ≤ l) (h : ℕ) :
    2 ^ ((Level.Pub.plan l).sp h).rt.k ≤ 3 * ((Level.Pub.plan l).sp h).Rb + 1 := by
  have hS := Plan.planSpC_spec hl h
  have e := planSpC_k_le Level.Pub.sc.q Level.Pub.sharpK l h
  rw [hS.k_eq, hS.nE_eq, hS.Rb_eq] at e
  have := nEv_le_Rb (Level.Pub.plan l) h
  omega

/-- The bank sides of the plan are at most `2 NL l + 2` (`l ≥ 4095`). -/
lemma Rb_le_NL {l : ℕ} (hl : 4095 ≤ l) (h : ℕ) :
    ((Level.Pub.plan l).sp h).Rb ≤ 2 * Plan.NL l + 2 := by
  have hS := Plan.planSpC_spec hl h
  have := (Plan.planSpC_bd (q₀ := Level.Pub.sc.q) (K₀ := Level.Pub.sharpK) hl h).R
  rw [hS.Rb_eq] at this
  exact this

/-! ### The costs of the numbers of the plan -/

private lemma sq_le_pow (l : ℕ) : 100 * (l + 2) ^ 2 ≤ 2 ^ (12 * l + 20) := by
  have h1 : (l + 2) ^ 2 ≤ (2 ^ (l + 2)) ^ 2 := Nat.pow_le_pow_left (Plan.self_le_two_pow _) 2
  have h2 : (2 ^ (l + 2)) ^ 2 * 2 ^ 7 = 2 ^ (2 * l + 11) := by
    rw [← pow_mul, ← pow_add]; ring_nf
  have h3 : 2 ^ (2 * l + 11) ≤ 2 ^ (12 * l + 20) := Nat.pow_le_pow_right (by norm_num) (by omega)
  have h4 : (2 : ℕ) ^ 7 = 128 := by norm_num
  nlinarith

private lemma quad_le_sq (l : ℕ) : (l + 2) * (3 * l + 28) + 3 * l + 30 ≤ 100 * (l + 2) ^ 2 := by
  nlinarith

private lemma cube_le_pow (l : ℕ) :
    16 * (2 * (l + 1) + 1) * (2 * (l + 1) + 1) * (3 * l + 11) ≤ 2 ^ (12 * l + 20) := by
  have hX : l + 2 ≤ 2 ^ (l + 2) := Plan.self_le_two_pow _
  have h1 : 2 * (l + 1) + 1 ≤ 2 * 2 ^ (l + 2) := by omega
  have h2 : 3 * l + 11 ≤ 4 * 2 ^ (l + 2) := by
    have h5 : l < 2 ^ l := Nat.lt_two_pow_self
    have h6 : 2 ^ (l + 2) = 4 * 2 ^ l := by rw [pow_add]; norm_num; ring
    omega
  have h3 : 16 * (2 * (l + 1) + 1) * (2 * (l + 1) + 1) * (3 * l + 11) ≤
      16 * (2 * 2 ^ (l + 2)) * (2 * 2 ^ (l + 2)) * (4 * 2 ^ (l + 2)) :=
    Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left _ h1) h1) h2
  have e : 16 * (2 * 2 ^ (l + 2)) * (2 * 2 ^ (l + 2)) * (4 * 2 ^ (l + 2)) = 2 ^ (3 * l + 14) := by
    rw [show 3 * l + 14 = 8 + (l + 2) + (l + 2) + (l + 2) by ring, pow_add, pow_add, pow_add]
    norm_num
    ring
  have h4 : 2 ^ (3 * l + 14) ≤ 2 ^ (12 * l + 20) := Nat.pow_le_pow_right (by norm_num) (by omega)
  omega

/-- The arithmetic of the cost bound of `plnC`. -/
private lemma plnC_arith {a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 n1 a14 n2 n3 a15 a16
    cA U cb lc kc h : ℕ}
    (h1 : a1 ≤ cA) (h2 : a2 ≤ cA) (h3 : a3 ≤ cA) (h4 : a4 ≤ cA) (h5 : a5 ≤ cA) (h6 : a6 ≤ cA)
    (h7 : a7 ≤ cA) (h8 : a8 ≤ 51 * U) (h9 : a9 ≤ 52 * U) (h10 : a10 ≤ lc + 11 * cb)
    (h11 : a11 ≤ kc * cb + 5 * cb) (hk : kc * cb ≤ 7 * lc + 15 * cb) (h12 : a12 ≤ cb)
    (h13 : a13 ≤ (110 * h + 11) * U) (hn1 : n1 ≤ cb) (h14 : a14 ≤ 18 * U) (hn2 : n2 ≤ cb)
    (hn3 : n3 ≤ cb) (h15 : a15 ≤ 6 * cb) (h16 : a16 ≤ 8 * cb) (hU : 8 * lc + 60 * cb ≤ U) :
    a1 + (a2 + (a3 + (a4 + (a5 + (a6 + (a7 + (a8 + (a9 + (a10 + (a11 + (a12 + (a13 + (n1 +
      (a14 + (n2 + (n3 + (a15 + (a16 + 0)))))))))))))))))) ≤
      7 * cA + (110 * h + 140) * U := by
  have e2 : (110 * h + 140) * U = 110 * (h * U) + 140 * U := by ring
  have e3 : (110 * h + 11) * U = 110 * (h * U) + 11 * U := by ring
  rw [e2]
  rw [e3] at h13
  linarith

section Cost

variable {l Z : ℕ} (hl : 4095 ≤ l) (hZ : Plan.Zpl Level.Pub.sc.q Level.Pub.sharpK l ≤ Z)
include hl hZ

private lemma lt_Z {x : ℕ} (hx : x ≤ 2 ^ (12 * l + 20)) : x < 2 ^ Z :=
  lt_of_le_of_lt hx (Nat.pow_lt_pow_right (by norm_num) (by have := Plan.Zpl_16 hl hZ; omega))

private lemma cN_le_sq {a b : ℕ} (ha : a ≤ 100 * (l + 2) ^ 2) (hb : b ≤ 100 * (l + 2) ^ 2) :
    cN a b ≤ cB Z :=
  cN_le_cB (lt_Z hl hZ (ha.trans (sq_le_pow l))) (lt_Z hl hZ (hb.trans (sq_le_pow l)))

/-- **The cost of the numbers of child work and data wires**: at most `(110 h + 11) U l Z`. -/
lemma cwdC_cost_le : ∀ h, h ≤ l + 2 →
    (cwdC (gridExp l) l h).cost ≤ (110 * h + 11) * Plan.U l Z
  | 0, _ => by
    have hZ16 := Plan.Zpl_16 hl hZ
    have hg := Algo.gridExp_le hl
    have hq := quad_le_sq l
    simp only [cwdC, cost_bind, addN_cost, cost_pure]
    have c1 := Plan.bexpC_cost_le hl hZ16
    have c0 : cN (gridExp l) 1 ≤ cB Z := cN_le_sq hl hZ (by omega) (by omega)
    have u := Plan.cB_le_U l Z
    omega
  | k + 1, hk => by
    have hZ16 := Plan.Zpl_16 hl hZ
    have ih := cwdC_cost_le k (by omega)
    have hv := cwdC_val l k
    simp only [cwdC, cost_bind, hv, Plan.hcLC_val, Plan.jcLC_val, mulC_cost, mulC_val, addN_cost,
      addN_val, cost_pure]
    have c1 := Plan.hcLC_cost_le hl hZ16 (h := k) (by omega)
    have c2 := Plan.jcLC_cost_le hl hZ16 (h := k) (by omega)
    have hc := hcL_le hl k
    have hj := jcL_le hl k
    have hW : Rk.card (CWt l k) ≤ gridExp l + 1 + k * (10 + 2 * (l + 9) + l) := by
      rw [Rk.card_eq_fintypeCard]
      exact card_WW4_le (gridExp l) (hcL l) (jcL l) (hcL_le hl) (jcL_le hl) k
    have hD : Rk.card (CDt l k) ≤ Depth.bexp l + k * (l + 9 + l) := by
      rw [Rk.card_eq_fintypeCard]
      exact card_DW_le (Depth.bexp l) (hcL l) (jcL l) (hcL_le hl) (jcL_le hl) k
    have hg := Algo.gridExp_le hl
    have hb := bexp_le_l hl
    have k1 : k * (10 + 2 * (l + 9) + l) ≤ (l + 2) * (3 * l + 28) := Nat.mul_le_mul (by omega)
      (by omega)
    have k2 : k * (l + 9 + l) ≤ (l + 2) * (3 * l + 28) := Nat.mul_le_mul (by omega) (by omega)
    have hq := quad_le_sq l
    have d1 : cN 2 (hcL l k) ≤ cB Z := cN_le_sq hl hZ (by omega) (by omega)
    have d2 : cN 10 (2 * hcL l k) ≤ cB Z := cN_le_sq hl hZ (by omega) (by omega)
    have d3 : cN (10 + 2 * hcL l k) (jcL l k) ≤ cB Z := cN_le_sq hl hZ (by omega) (by omega)
    have d4 : cN (Rk.card (CWt l k)) (10 + 2 * hcL l k + jcL l k) ≤ cB Z :=
      cN_le_sq hl hZ (by omega) (by omega)
    have d5 : cN (hcL l k) (jcL l k) ≤ cB Z := cN_le_sq hl hZ (by omega) (by omega)
    have d6 : cN (Rk.card (CDt l k)) (hcL l k + jcL l k) ≤ cB Z :=
      cN_le_sq hl hZ (by omega) (by omega)
    have u := Plan.cB_le_U l Z
    have e : (110 * (k + 1) + 11) * Plan.U l Z =
        (110 * k + 11) * Plan.U l Z + 110 * Plan.U l Z := by ring
    omega

/-- **The cost of the data bits of the basis words**: at most `18 U l Z`. -/
lemma bBC_cost_le (h : ℕ) (hh : h ≤ Depth.kk l) :
    (bBC (Plan.planSetupC l).val l h).cost ≤ 18 * Plan.U l Z := by
  have ht : (Plan.planSetupC l).val.top = Depth.kk l := by
    rw [Plan.planSetupC_top hl, Plan.top_eq_kk hl]
  have hZ16 := Plan.Zpl_16 hl hZ
  have hk := Algo.kk_le hl
  have hq := quad_le_sq l
  simp only [bBC, cost_bind, addN_cost, addN_val, subC_cost, subC_val, ltC_cost, ltC_val, ht]
  have c1 : cN (Depth.kk l) 1 ≤ cB Z := cN_le_sq hl hZ (by omega) (by omega)
  have c2 : cN (Depth.kk l + 1) h ≤ cB Z := cN_le_sq hl hZ (by omega) (by omega)
  have c3 : cN (Depth.kk l) (Depth.kk l + 1 - h) ≤ cB Z := cN_le_sq hl hZ (by omega) (by omega)
  have u := Plan.cB_le_U l Z
  split
  · have := Plan.bexpC_cost_le hl hZ16
    omega
  · rename_i hc
    simp only [decide_eq_true_eq] at hc
    simp only [cost_bind, Plan.preC_val, subC_cost]
    have c4 := Plan.preC_cost_le hl hZ16 (j := Depth.kk l + 1 - h) (by omega)
    have hp := Plan.pre_le_LL hl (j := Depth.kk l + 1 - h) (by omega)
    have hL := Plan.LL_le_self l
    have c5 : cN l (Depth.pre l (Depth.kk l + 1 - h)) ≤ cB Z :=
      cN_le_sq hl hZ (by omega) (by omega)
    omega

/-- **The router levels and the routing ancillas of the supply at height `h` lie below `2^Z`**
(`Z ≥ Zpl`): `k + 2 ≤ Z` and `ancN k R_b < 2^Z`. -/
lemma rtk_ancN_lt (h : ℕ) : ((Level.Pub.plan l).sp h).rt.k + 2 ≤ Z ∧
    BatchW.ancN ((Level.Pub.plan l).sp h).rt.k ((Level.Pub.plan l).sp h).Rb < 2 ^ Z := by
  have hZ16 := Plan.Zpl_16 hl hZ
  have h1 := two_pow_rtk_le hl h
  have h2 := Rb_le_NL hl h
  have h3 := Plan.NL_lt_B l
  set k := ((Level.Pub.plan l).sp h).rt.k
  set R := ((Level.Pub.plan l).sp h).Rb
  have h4 : 2 ^ k < 2 ^ (7 * l + 16) := by
    have : 2 ^ (7 * l + 16) = 4 * 2 ^ (7 * l + 14) := by
      rw [show 7 * l + 16 = 2 + (7 * l + 14) by ring, pow_add]; norm_num
    omega
  have hk : k < 7 * l + 16 := (Nat.pow_lt_pow_iff_right (by norm_num)).1 h4
  have hl1 : 7 * l + 16 ≤ 2 ^ (l + 4) := by
    have := Plan.self_le_two_pow l
    have : 2 ^ (l + 4) = 16 * 2 ^ l := by rw [pow_add]; norm_num; ring
    omega
  have h5 : k * 2 ^ k ≤ 2 ^ (l + 4) * 2 ^ (7 * l + 16) := Nat.mul_le_mul (by omega) h4.le
  have e5 : 2 ^ (l + 4) * 2 ^ (7 * l + 16) = 2 ^ (8 * l + 20) := by rw [← pow_add]; ring_nf
  have h6 : 2 ^ (7 * l + 16) ≤ 2 ^ (8 * l + 20) := Nat.pow_le_pow_right (by norm_num) (by omega)
  have h7 : 2 ^ (8 * l + 24) = 16 * 2 ^ (8 * l + 20) := by
    rw [show 8 * l + 24 = 4 + (8 * l + 20) by ring, pow_add]; norm_num
  have h8 : 2 ^ (8 * l + 24) < 2 ^ Z := Nat.pow_lt_pow_right (by norm_num) (by omega)
  have h9 : 2 ^ (7 * l + 14) ≤ 2 ^ (8 * l + 20) := Nat.pow_le_pow_right (by norm_num) (by omega)
  refine ⟨by omega, ?_⟩
  unfold BatchW.ancN
  omega

/-- **The cost of the numbers of the plan at a height `h ≤ k`**: seven reads of the public data
(`cAt l Z` each) and the numbers of the schedule and of the basis words, at most
`7 cAt l Z + (110 h + 140) U l Z` when `Z ≥ Zpl` (`U l Z = ((l + 1)^5 + Z) cB Z`). -/
theorem plnC_cost_le (h : ℕ) (hh : h ≤ Depth.kk l) :
    (plnC (Plan.planSetupC l).val (gridExp l) l h).cost ≤
      7 * Plan.cAt l Z + (110 * h + 140) * Plan.U l Z := by
  have hT : h ≤ (Level.Pub.plan l).top := by rw [Plan.top_eq_kk hl]; exact hh
  obtain ⟨cw, cg, ck, -, -, cM, cq, cR, crk⟩ := Plan.planNum_cost hl hZ hT
  obtain ⟨vw, vg, vk, -, -, vM, vq, vR, vrk⟩ := Plan.planNum_val hl h
  have hZ16 := Plan.Zpl_16 hl hZ
  have hk := Algo.kk_le hl
  have hq := quad_le_sq l
  simp only [plnC, cost_bind, cost_pure, vw, vg, vk, vM, vq, vR, vrk, Plan.hcLC_val,
    Plan.jcLC_val, Gen.Level.HnR_val, Gen.Bank.ancNR_val, Gen.Level.nbOfR_val, cwdC_val,
    addN_val, addN_cost, mulC_val, mulC_cost, bBC_val hl]
  have hc := hcL_le hl h
  have hj := jcL_le hl h
  have c8 := Plan.hcLC_cost_le hl hZ16 (h := h) (by omega)
  have c9 := Plan.jcLC_cost_le hl hZ16 (h := h) (by omega)
  have hp1 : 2 * 2 ^ hcL l h < 2 ^ Z := by
    have := Plan.Zpl_two_pow hl hZ (e := l + 10) (by omega)
    have e : 2 ^ (l + 10) = 2 * 2 ^ (l + 9) := by rw [pow_succ]; ring
    have : 2 ^ hcL l h ≤ 2 ^ (l + 9) := Nat.pow_le_pow_right (by norm_num) hc
    omega
  have hhZ : h < 2 ^ Z := Plan.Zpl_lt hl hZ (by omega)
  have c10 := Gen.Level.HnR_cost_le (Z := Z) h (hcL l h) hp1 hhZ (by omega)
  have c10' : (hcL l h + 2) * cB Z ≤ l * cB Z + 11 * cB Z := by
    have := Nat.mul_le_mul_right (cB Z) (show hcL l h + 2 ≤ l + 11 by omega)
    rw [show (l + 11) * cB Z = l * cB Z + 11 * cB Z by ring] at this
    exact this
  obtain ⟨hk2, hA⟩ := rtk_ancN_lt hl hZ h
  have c11 := Gen.Bank.ancNR_cost_le hk2 hA
  have hrk : ((Level.Pub.plan l).sp h).rt.k ≤ 7 * l + 15 := by
    have h1 := two_pow_rtk_le hl h
    have h2 := Rb_le_NL hl h
    have h3 := Plan.NL_lt_B l
    have h4 : 2 ^ ((Level.Pub.plan l).sp h).rt.k < 2 ^ (7 * l + 16) := by
      have : 2 ^ (7 * l + 16) = 4 * 2 ^ (7 * l + 14) := by
        rw [show 7 * l + 16 = 2 + (7 * l + 14) by ring, pow_add]; norm_num
      omega
    have := (Nat.pow_lt_pow_iff_right (by norm_num)).1 h4
    omega
  have c11' : ((Level.Pub.plan l).sp h).rt.k * cB Z ≤ 7 * (l * cB Z) + 15 * cB Z := by
    have := Nat.mul_le_mul_right (cB Z) hrk
    rw [show (7 * l + 15) * cB Z = 7 * (l * cB Z) + 15 * cB Z by ring] at this
    exact this
  have c12 := Gen.Level.nbOfR_cost_le h hhZ
  have c13 := cwdC_cost_le hl hZ h (by omega)
  have c14 : cN (hcL l h) (jcL l h) ≤ cB Z := cN_le_sq hl hZ (by omega) (by omega)
  have c15 := bBC_cost_le hl hZ h hh
  have c16 : cN l 1 ≤ cB Z := cN_le_sq hl hZ (by omega) (by omega)
  have c17 : cN 2 (l + 1) ≤ cB Z := cN_le_sq hl hZ (by omega) (by omega)
  have hb : bB l h ≤ l := Depth.zexp_le l _ hl
  have hW : 16 * (2 * (l + 1) + 1) * (2 * (l + 1) + 1) * (hcL l h + jcL l h + bB l h + 1) <
      2 ^ Z := by
    refine lt_Z hl hZ (le_trans ?_ (cube_le_pow l))
    exact Nat.mul_le_mul_left _ (by omega)
  have c18 := Gen.Walsh.WG.rWR_cost_le hW
  have c19 := Gen.Walsh.WG.cardSR_cost_le hW
  have hU : (8 * l + 60) * cB Z ≤ Plan.U l Z := Plan.le_U_of_le (by omega)
  have e1 : (8 * l + 60) * cB Z = 8 * (l * cB Z) + 60 * cB Z := by ring
  rw [e1] at hU
  exact plnC_arith cg ck cw cR cM cq crk c8 c9 (c10.trans c10') c11 c11' c12 c13 c14 c15 c16 c17
    c18 c19 hU

end Cost

/-! ### The costs of the scratch wires and of the sizes -/

private lemma pow11_le {l : ℕ} (hl : 4095 ≤ l) : 20000 * (l + 1) ^ 11 ≤ 2 ^ (3 * l + 15) := by
  have h1 := Algo.pow5_le hl
  have h2 : (l + 1) ^ 11 ≤ ((l + 1) ^ 5) ^ 3 := by
    rw [← pow_mul]; exact Nat.pow_le_pow_right (by omega) (by norm_num)
  have h3 : ((l + 1) ^ 5) ^ 3 ≤ (2 ^ l) ^ 3 := Nat.pow_le_pow_left h1 3
  have h4 : 2 ^ 15 * (2 ^ l) ^ 3 = 2 ^ (3 * l + 15) := by rw [← pow_mul, ← pow_add]; ring_nf
  have h5 : (20000 : ℕ) ≤ 2 ^ 15 := by norm_num
  calc 20000 * (l + 1) ^ 11 ≤ 2 ^ 15 * (2 ^ l) ^ 3 := Nat.mul_le_mul h5 (h2.trans h3)
    _ = 2 ^ (3 * l + 15) := h4

/-- The arithmetic of the cost bound of `lfScC`. -/
private lemma lfScC_arith {a1 a2 a3 n1 n2 n3 n4 n5 n6 a4 a5 n7 n8 n9 n10 cA U cb lc : ℕ}
    (h1 : a1 ≤ 9 * U) (h2 : a2 ≤ 12 * U) (h3 : a3 ≤ 8 * cb) (hn1 : n1 ≤ cb) (hn2 : n2 ≤ cb)
    (hn3 : n3 ≤ cb) (hn4 : n4 ≤ cb) (hn5 : n5 ≤ cb) (hn6 : n6 ≤ cb) (h4 : a4 ≤ cA)
    (h5 : a5 ≤ 2 * lc) (hn7 : n7 ≤ cb) (hn8 : n8 ≤ cb) (hn9 : n9 ≤ cb) (hn10 : n10 ≤ cb)
    (hU : 2 * lc + 20 * cb ≤ U) :
    a1 + (a2 + (a3 + (n1 + (n2 + (n3 + (n4 + (n5 + (n6 + (a4 + (a5 + (n7 + (n8 +
      (n9 + n10))))))))))))) ≤ cA + 30 * U := by
  linarith

section CostLeaf

variable {l Z : ℕ} (hl : 4095 ≤ l) (hZ : Plan.Zpl Level.Pub.sc.q Level.Pub.sharpK l ≤ Z)
include hl hZ

/-- **The cost of the scratch wires of a leaf-level call**: at most `cAt l Z + 30 U l Z`. -/
theorem lfScC_cost_le :
    (lfScC (Plan.planSetupC l).val (gridExp l) l).cost ≤ Plan.cAt l Z + 30 * Plan.U l Z := by
  have hw := (Plan.planNum_val hl 0).1
  have cw := (Plan.planNum_cost hl hZ (Nat.zero_le (Level.Pub.plan l).top)).1
  have hZ16 := Plan.Zpl_16 hl hZ
  simp only [lfScC, cost_bind, Plan.bexpC_val, Plan.KLC_val, Gen.Micro.nDR_val, Gen.Micro.nFR,
    mulC_val, mulC_cost, addN_val, addN_cost, hw, pow2C_val, Plan.planSetupC_al hl]
  have hb := bexp_le_l hl
  have hg := Algo.gridExp_le hl
  have htL : Graded.Micro.tL (Depth.bexp l) (gridExp l) (KL l) ≤ 2 ^ (3 * l + 15) :=
    (tL_le hl).trans (pow11_le hl)
  have etL := Graded.Micro.tL_eq (Depth.bexp l) (gridExp l) (KL l)
  have hnF : Graded.Micro.nF (Depth.bexp l) = 2 * Depth.bexp l := (Gen.Micro.nFR_val _).symm
  rw [hnF] at etL
  have hK := Plan.KL_le' l
  have hw0 : (Level.Pub.plan l).wid 0 ≤ 2 ^ (12 * l + 17) := by
    show LeafCall.wd (Level.Pub.plan l).ah (Level.Pub.plan l).al (KL l) ≤ _
    rw [Level.Pub.plan_ah hl, Level.Pub.plan_al hl]
    exact Plan.wd0_le hl
  have hal : (Level.Pub.plan l).al ≤ 2 * l := by
    rw [Level.Pub.plan_al hl]; exact Plan.alo_le' hl
  have hpa : 2 ^ (Level.Pub.plan l).al ≤ 2 ^ (2 * l) := Nat.pow_le_pow_right (by norm_num) hal
  have p1 : 2 ^ (3 * l + 15) ≤ 2 ^ (12 * l + 17) := Nat.pow_le_pow_right (by norm_num) (by omega)
  have p2 : 2 ^ (10 * l + 17) ≤ 2 ^ (12 * l + 17) := Nat.pow_le_pow_right (by norm_num) (by omega)
  have p3 : 2 ^ (2 * l) ≤ 2 ^ (12 * l + 17) := Nat.pow_le_pow_right (by norm_num) (by omega)
  have p4 : 2 ^ (12 * l + 20) = 8 * 2 ^ (12 * l + 17) := by
    rw [show 12 * l + 20 = 3 + (12 * l + 17) by ring, pow_add]; norm_num
  have hl17 : 32 * l + 200 ≤ 2 ^ (12 * l + 17) := by
    have h1 : l < 2 ^ l := Nat.lt_two_pow_self
    have h2 : 2 ^ (l + 8) ≤ 2 ^ (12 * l + 17) := Nat.pow_le_pow_right (by norm_num) (by omega)
    have h3 : 2 ^ (l + 8) = 256 * 2 ^ l := by rw [pow_add]; norm_num; ring
    omega
  have hsl : Graded.Micro.SLP.stepLen (k2 (Depth.bexp l)) (gridExp l) ≤ 22 * l + 129 := by
    unfold Graded.Micro.SLP.stepLen k2; omega
  have hnd := Gen.Micro.nD_eq_stepLen (Depth.bexp l) (gridExp l) (KL l)
  have c1 := Plan.bexpC_cost_le hl hZ16
  have c2 := Plan.KLC_cost_le hl hZ16
  have c3 := Gen.Micro.nDR_cost_le (Z := Z) (Depth.bexp l) (gridExp l) (KL l)
    (lt_Z hl hZ (by omega))
  have n1 : cN 2 (Depth.bexp l) ≤ cB Z := cN_le_cB (lt_Z hl hZ (by omega)) (lt_Z hl hZ (by omega))
  have n3 : cN (2 * Depth.bexp l) 3 ≤ cB Z :=
    cN_le_cB (lt_Z hl hZ (by omega)) (lt_Z hl hZ (by omega))
  have n4 : cN (Graded.Micro.nD (Depth.bexp l) (gridExp l) (KL l)) (2 * Depth.bexp l + 3) ≤ cB Z :=
    cN_le_cB (lt_Z hl hZ (by omega)) (lt_Z hl hZ (by omega))
  have n5 : cN (Graded.Micro.nD (Depth.bexp l) (gridExp l) (KL l) + (2 * Depth.bexp l + 3))
      (2 * Depth.bexp l) ≤ cB Z :=
    cN_le_cB (lt_Z hl hZ (by omega)) (lt_Z hl hZ (by omega))
  have n6 : cN (Graded.Micro.nD (Depth.bexp l) (gridExp l) (KL l) + (2 * Depth.bexp l + 3) +
      2 * Depth.bexp l) 3 ≤ cB Z :=
    cN_le_cB (lt_Z hl hZ (by omega)) (lt_Z hl hZ (by omega))
  have c5 : (pow2C (Level.Pub.plan l).al).cost ≤ 2 * (l * cB Z) := by
    refine (pow2C_cost_le _).trans ?_
    have := cB_mono (show (Level.Pub.plan l).al + 1 ≤ Z by omega)
    calc (Level.Pub.plan l).al * cB ((Level.Pub.plan l).al + 1) ≤ (2 * l) * cB Z :=
          Nat.mul_le_mul hal this
      _ = 2 * (l * cB Z) := by ring
  have n7 : cN ((Level.Pub.plan l).wid 0) (2 ^ (Level.Pub.plan l).al) ≤ cB Z :=
    cN_le_cB (lt_Z hl hZ (by omega)) (lt_Z hl hZ (by omega))
  have n8 : cN ((Level.Pub.plan l).wid 0) ((Level.Pub.plan l).wid 0 +
      2 ^ (Level.Pub.plan l).al) ≤ cB Z :=
    cN_le_cB (lt_Z hl hZ (by omega)) (lt_Z hl hZ (by omega))
  have n9 : cN (KL l) (Graded.Micro.nD (Depth.bexp l) (gridExp l) (KL l) +
      (2 * Depth.bexp l + 3) + 2 * Depth.bexp l + 3) ≤ cB Z :=
    cN_le_cB (lt_Z hl hZ (by omega)) (lt_Z hl hZ (by omega))
  have n10 : cN (KL l + (Graded.Micro.nD (Depth.bexp l) (gridExp l) (KL l) +
      (2 * Depth.bexp l + 3) + 2 * Depth.bexp l + 3))
      ((Level.Pub.plan l).wid 0 + ((Level.Pub.plan l).wid 0 + 2 ^ (Level.Pub.plan l).al)) ≤
        cB Z :=
    cN_le_cB (lt_Z hl hZ (by omega)) (lt_Z hl hZ (by omega))
  have hU : (2 * l + 20) * cB Z ≤ Plan.U l Z := Plan.le_U_of_le (by omega)
  rw [show (2 * l + 20) * cB Z = 2 * (l * cB Z) + 20 * cB Z by ring] at hU
  exact lfScC_arith c1 c2 c3 n1 n1 n3 n4 n5 n6 cw c5 n7 n8 n9 n10 hU

end CostLeaf

/-! ### The growth of the internal labels -/

/-- **The internal label bits added below height `h`**: `Σ_{g < h} (Lin (g + 1) + 1)`. The
scratch of a call at height `h` with `Li` internal label bits contains the scratch of calls at
every height `h' < h` with at most `Li + labGro l h` internal label bits. -/
noncomputable def labGro (l h : ℕ) : ℕ := ∑ g ∈ Finset.range h, dLab (Level.Pub.plan l) g

lemma labGro_succ (l h : ℕ) : labGro l (h + 1) = labGro l h + dLab (Level.Pub.plan l) h :=
  Finset.sum_range_succ _ _

private lemma unL_eq_sum (δ : ℕ → ℕ) (K L₀ : ℕ) :
    ∀ j, unL δ K L₀ j = L₀ + ∑ i ∈ Finset.range j, δ (K - i)
  | 0 => by simp [unL]
  | j + 1 => by
    rw [Finset.sum_range_succ, ← add_assoc, ← unL_eq_sum δ K L₀ j]
    rfl

/-- The label growth from the root is `1 + I_k` (Eq. (214)). -/
lemma labGro_top {l : ℕ} (hl : 4095 ≤ l) :
    labGro l (Depth.kk l + 1) = 1 + Level.Pub.II l (Depth.kk l) := by
  have h1 := unL_plan hl (Depth.kk l) le_rfl
  rw [unL_eq_sum, zero_add] at h1
  rw [← h1, labGro, ← Finset.sum_range_reflect]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [Nat.add_sub_cancel]

/-- **The label growth below a height `h ≤ k + 1` is at most `l + 1`.** -/
lemma labGro_le {l h : ℕ} (hl : 4095 ≤ l) (hh : h ≤ Depth.kk l + 1) : labGro l h ≤ l + 1 := by
  have h1 : labGro l h ≤ labGro l (Depth.kk l + 1) :=
    Finset.sum_le_sum_of_subset (Finset.range_mono hh)
  have h2 := two_pow_II_le_d hl (j := Depth.kk l) le_rfl
  have h3 : 2 ^ Level.Pub.II l (Depth.kk l) ≤ 2 ^ l :=
    le_trans (Nat.le_mul_of_pos_left _ (by omega)) h2
  have h4 := (Nat.pow_le_pow_iff_right (by norm_num : 1 < 2)).1 h3
  rw [labGro_top hl] at h1
  omega

/-- The label numbers of an invocation lie below `2^Z` when its size does. -/
lemma lab_lt_of_sz {N : IWN} {Z : ℕ} (hP : N.sz < 2 ^ Z) :
    N.pl.g + N.pl.k < 2 ^ Z ∧ N.Li + (N.pl.g + N.pl.k) + 1 < 2 ^ Z := by
  have h1 := (szFacts hP).1
  have h2 := card_sum N
  have h3 : N.Li + (N.pl.g + N.pl.k) + 1 < 2 ^ (N.Li + (N.pl.g + N.pl.k) + 1) :=
    Nat.lt_two_pow_self
  generalize 2 ^ (N.Li + (N.pl.g + N.pl.k) + 1) = X at h2 h3
  generalize 2 ^ N.Lr = A at h2
  generalize 2 ^ N.Lc = B at h2
  constructor <;> omega

/-- The arithmetic of one level of `scCardC`. -/
private lemma scC_arith {a n1 n2 n3 s o h Q B0 cA V cb W : ℕ}
    (ha : a ≤ 7 * cA + V) (hn1 : n1 ≤ cb) (hn2 : n2 ≤ cb) (hn3 : n3 ≤ cb)
    (hs : s ≤ h * Q + B0) (ho : o ≤ W) (hW : W + 3 * cb + (7 * cA + V) ≤ Q) :
    a + (n1 + (n2 + (n3 + (s + (o + 0))))) ≤ (h + 1) * Q + B0 := by
  have e : (h + 1) * Q = h * Q + Q := by ring
  rw [e]
  linarith

/-- The arithmetic of `iwnC`. -/
private lemma iwn_arith {a n1 n2 n3 s h Q B0 cb : ℕ}
    (hn1 : n1 ≤ cb) (hn2 : n2 ≤ cb) (hn3 : n3 ≤ cb)
    (hs : s ≤ h * Q + B0) (ha : a + 3 * cb ≤ Q) :
    a + (n1 + (n2 + (n3 + (s + 0)))) ≤ (h + 1) * Q + B0 := by
  have e : (h + 1) * Q = h * Q + Q := by ring
  rw [e]
  linarith

private lemma offC_U {l Z : ℕ} (hl : 4095 ≤ l) : (4 * Z + 100) * cB Z ≤ 10 * Plan.U l Z := by
  unfold Plan.U
  have h2 : 4 * Z + 100 ≤ 10 * ((l + 1) ^ 5 + Z) := by
    have : 4095 ≤ (l + 1) ^ 5 := le_trans (by omega) (Nat.le_self_pow (by norm_num) (l + 1))
    omega
  calc (4 * Z + 100) * cB Z ≤ (10 * ((l + 1) ^ 5 + Z)) * cB Z := Nat.mul_le_mul_right _ h2
    _ = 10 * (((l + 1) ^ 5 + Z) * cB Z) := by ring

section CostScratch

variable {l Z : ℕ} (hl : 4095 ≤ l) (hZ : Plan.Zpl Level.Pub.sc.q Level.Pub.sharpK l ≤ Z)
include hl hZ

/-- **The cost of the scratch wires of a call at height `h ≤ H ≤ k + 1`**: at most
`h (7 cAt l Z + (110 H + 150) U l Z) + cAt l Z + 30 U l Z`, when the sizes of the invocations at
the heights below `H` with at most `Lmax` internal label bits lie below `2^Z` and
`Li + labGro l h ≤ Lmax` (`Z ≥ Zpl`). -/
theorem scCardC_cost_le (Lr Lc H Lmax : ℕ) (hH : H ≤ Depth.kk l + 1)
    (hS : ∀ h' Li', h' < H → Li' ≤ Lmax →
      (IWN.of (Level.Pub.plan l) h' Lr Lc Li'
        (ScX (Level.Pub.plan l) h' Lr Lc (Lch (Level.Pub.plan l) h' Li'))).sz < 2 ^ Z) :
    ∀ h Li, h ≤ H → Li + labGro l h ≤ Lmax →
      (scCardC (Plan.planSetupC l).val (gridExp l) l h Lr Lc Li).cost ≤
        h * (7 * Plan.cAt l Z + (110 * H + 150) * Plan.U l Z) +
          (Plan.cAt l Z + 30 * Plan.U l Z)
  | 0, Li, _, _ => by
    simp only [scCardC, zero_mul, zero_add]
    exact lfScC_cost_le hl hZ
  | h + 1, Li, hh, hL => by
    have hhk : h ≤ Depth.kk l := by omega
    have hv := plnC_val hl h
    simp only [scCardC, cost_bind, cost_pure, hv, addN_val, addN_cost, scCardC_val hl]
    have hg := labGro_succ l h
    have hd : dLab (Level.Pub.plan l) h =
        (PlN.of (Level.Pub.plan l) h).g + (PlN.of (Level.Pub.plan l) h).k + 1 := rfl
    have hN := hS h Li (by omega) (by omega)
    obtain ⟨hgk, hLch⟩ := lab_lt_of_sz hN
    have hgk' : (PlN.of (Level.Pub.plan l) h).g + (PlN.of (Level.Pub.plan l) h).k < 2 ^ Z := hgk
    have hLch' : Li + ((PlN.of (Level.Pub.plan l) h).g + (PlN.of (Level.Pub.plan l) h).k) + 1 <
        2 ^ Z := hLch
    have n1 : cN (PlN.of (Level.Pub.plan l) h).g (PlN.of (Level.Pub.plan l) h).k ≤ cB Z :=
      cN_le_cB (by omega) (by omega)
    have n2 : cN Li ((PlN.of (Level.Pub.plan l) h).g + (PlN.of (Level.Pub.plan l) h).k) ≤ cB Z :=
      cN_le_cB (by omega) (by omega)
    have n3 : cN (Li + ((PlN.of (Level.Pub.plan l) h).g + (PlN.of (Level.Pub.plan l) h).k)) 1 ≤
        cB Z := cN_le_cB (by omega) (by omega)
    have ih := scCardC_cost_le Lr Lc H Lmax hH hS h
      (Li + ((PlN.of (Level.Pub.plan l) h).g + (PlN.of (Level.Pub.plan l) h).k) + 1)
      (by omega) (by omega)
    have ho : (offC ⟨PlN.of (Level.Pub.plan l) h, Lr, Lc, Li, Rk.card (ScX (Level.Pub.plan l) h
        Lr Lc (Li + ((PlN.of (Level.Pub.plan l) h).g + (PlN.of (Level.Pub.plan l) h).k) + 1))⟩
        ).cost ≤ (4 * Z + 97) * cB Z := offC_cost_le hN
    have hp := plnC_cost_le hl hZ h hhk
    have hp' : (110 * h + 140) * Plan.U l Z ≤ (110 * H + 140) * Plan.U l Z :=
      Nat.mul_le_mul_right _ (by omega)
    have hW := offC_U (Z := Z) hl
    have e1 : (110 * H + 150) * Plan.U l Z = (110 * H + 140) * Plan.U l Z + 10 * Plan.U l Z := by
      ring
    have e2 : (4 * Z + 100) * cB Z = (4 * Z + 97) * cB Z + 3 * cB Z := by ring
    exact scC_arith (cA := Plan.cAt l Z) (V := (110 * H + 140) * Plan.U l Z)
      (le_trans hp (by omega)) n1 n2 n3 ih ho (by omega)

/-- **The cost of the sizes of an invocation at height `h + 1`** (`h ≤ k`): at most
`(h + 1) (7 cAt l Z + (110 h + 150) U l Z) + cAt l Z + 30 U l Z`, when the sizes of the
invocations at the heights `h' ≤ h` with at most `Lmax ≥ Li + labGro l (h + 1)` internal label
bits lie below `2^Z` (`Z ≥ Zpl`). -/
theorem iwnC_cost_le (h Lr Lc Li Lmax : ℕ) (hh : h ≤ Depth.kk l)
    (hL : Li + labGro l (h + 1) ≤ Lmax)
    (hS : ∀ h' Li', h' ≤ h → Li' ≤ Lmax →
      (IWN.of (Level.Pub.plan l) h' Lr Lc Li'
        (ScX (Level.Pub.plan l) h' Lr Lc (Lch (Level.Pub.plan l) h' Li'))).sz < 2 ^ Z) :
    (iwnC (Plan.planSetupC l).val (gridExp l) l h Lr Lc Li).cost ≤
      (h + 1) * (7 * Plan.cAt l Z + (110 * h + 150) * Plan.U l Z) +
        (Plan.cAt l Z + 30 * Plan.U l Z) := by
  have hv := plnC_val hl h
  simp only [iwnC, cost_bind, cost_pure, hv, addN_val, addN_cost]
  have hg := labGro_succ l h
  have hd : dLab (Level.Pub.plan l) h =
      (PlN.of (Level.Pub.plan l) h).g + (PlN.of (Level.Pub.plan l) h).k + 1 := rfl
  have hN := hS h Li le_rfl (by omega)
  obtain ⟨hgk, hLch⟩ := lab_lt_of_sz hN
  have hgk' : (PlN.of (Level.Pub.plan l) h).g + (PlN.of (Level.Pub.plan l) h).k < 2 ^ Z := hgk
  have hLch' : Li + ((PlN.of (Level.Pub.plan l) h).g + (PlN.of (Level.Pub.plan l) h).k) + 1 <
      2 ^ Z := hLch
  have n1 : cN (PlN.of (Level.Pub.plan l) h).g (PlN.of (Level.Pub.plan l) h).k ≤ cB Z :=
    cN_le_cB (by omega) (by omega)
  have n2 : cN Li ((PlN.of (Level.Pub.plan l) h).g + (PlN.of (Level.Pub.plan l) h).k) ≤ cB Z :=
    cN_le_cB (by omega) (by omega)
  have n3 : cN (Li + ((PlN.of (Level.Pub.plan l) h).g + (PlN.of (Level.Pub.plan l) h).k)) 1 ≤
      cB Z := cN_le_cB (by omega) (by omega)
  have hs := scCardC_cost_le hl hZ Lr Lc h Lmax (by omega)
    (fun h' Li' hh' hL' => hS h' Li' hh'.le hL') h
    (Li + ((PlN.of (Level.Pub.plan l) h).g + (PlN.of (Level.Pub.plan l) h).k) + 1) le_rfl
    (by omega)
  have hp := plnC_cost_le hl hZ h hh
  have hW := offC_U (Z := Z) hl
  have e1 : (110 * h + 150) * Plan.U l Z = (110 * h + 140) * Plan.U l Z + 10 * Plan.U l Z := by
    ring
  have e2 : (4 * Z + 100) * cB Z = (4 * Z + 97) * cB Z + 3 * cB Z := by ring
  exact iwn_arith n1 n2 n3 hs (by omega)

end CostScratch

end IL

end Gen

end Graded
