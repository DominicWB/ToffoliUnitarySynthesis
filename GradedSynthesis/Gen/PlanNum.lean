import GradedSynthesis.Gen.PlanBankCost
import GradedSynthesis.Level.WPlan
import GradedSynthesis.Level.AsymPoly

/-!
# Counted exponents of the schedule (Section 5.3)

The exponents and counts of the schedule of Section 5.3 for `d = 2^l` (`Sec4/Dimensions.lean`,
`Level/WSched.lean`) as counted computations (Theorem 2.2): every number of the public data of the
recursion is computed by counted operations from `l`.

* `bexpC`, `LLC`, `kkC`, `preC`, `uuC`, `ffC`: `b = 2^{bexp l}`, `L`, `k`, the split points and the
  exponents `u_j` (`Depth.bexp`, `Depth.LL`, `Depth.kk`, `Depth.pre`, `Depth.uu`, `Depth.ff`);
* `fcC`, `aeC`, `ceC`, `qqC`, `eeC`, `geC`, `HHC`, `nEvC`, `hvC`, `KLC`, `aloC`, `ahiC`: the
  colour exponents `f_j`, the address bits `a_j`, the square sides `q_j = 2^{ce}`, the entry and
  group bits `e_j`, `g_j`, the triples `H_j`, the events `nEv q H`, `h_j`, the leaf string size
  `K` and the address split `a_k = ahi + alo` of Eqs. (185)–(186);
* `hcLC`, `jcLC`, `HnC`, `planGC`, `planKC`: the group and intra-group bits and the triples at
  height `h + 1`, and the inner label split `g_{k-h-1}`, `e_{k-h-1}` of the plan.

Every counted function has a value lemma; the cost lemmas (for `l ≥ 4095`) bound the cost by a
multiple of `U l Z = ((l + 1)^5 + Z) cB Z` when `16 (l + 16) ≤ Z`, all numbers then being below
`2^Z`.
-/

namespace Graded

namespace Gen

namespace Plan

open Exec Depth Level.Pub

/-! ### Definitions -/

/-- `bexp l = ⌈log₂ (l + 1)^5⌉`. -/
def bexpC (l : ℕ) : Cnt ℕ := do
  let l1 ← addN l 1
  let p ← powC l1 5
  clogTwoC p

/-- `L = ⌊49 l / 100⌋`. -/
def LLC (l : ℕ) : Cnt ℕ := do
  let t ← mulC 49 l
  divC t 100

/-- `k = ⌊log₂ (1 + L / 36)⌋`. -/
def kkC (l : ℕ) : Cnt ℕ := do
  let L ← LLC l
  let a ← divC L 36
  let b ← addN 1 a
  logTwoC b

/-- The split point `pre l j = ⌊L (2^j − 1) / (2^k − 1)⌋`. -/
def preC (l j : ℕ) : Cnt ℕ := do
  let L ← LLC l
  let k ← kkC l
  let pj ← pow2C j
  let a ← subC pj 1
  let n ← mulC L a
  let pk ← pow2C k
  let b ← subC pk 1
  divC n b

/-- The exponent `u_j`: `pre (j + 1) − pre j` for `j < k`, `l − L − bexp l` at and below. -/
def uuC (l j : ℕ) : Cnt ℕ := do
  let k ← kkC l
  let c ← ltC j k
  if c then do
    let j1 ← addN j 1
    let a ← preC l j1
    let b ← preC l j
    subC a b
  else do
    let L ← LLC l
    let e ← bexpC l
    let t ← subC l L
    subC t e

/-- `ff u = 8 + ⌈9 u / 14⌉`. -/
def ffC (u : ℕ) : Cnt ℕ := do
  let a ← mulC 9 u
  let b ← addN a 13
  let c ← divC b 14
  addN 8 c

/-- The colour exponent `f_j = ff u_j`. -/
def fcC (l j : ℕ) : Cnt ℕ := do
  let u ← uuC l j
  ffC u

/-- `a_j = 2 u_j − f_j`. -/
def aeC (l j : ℕ) : Cnt ℕ := do
  let u ← uuC l j
  let f ← ffC u
  let t ← mulC 2 u
  subC t f

/-- `⌈log₂ u_j²⌉`. -/
def ceC (l j : ℕ) : Cnt ℕ := do
  let u ← uuC l j
  let s ← mulC u u
  clogTwoC s

/-- The square side `q_j = 2^{⌈log₂ u_j²⌉}`. -/
def qqC (l j : ℕ) : Cnt ℕ := do
  let c ← ceC l j
  pow2C c

/-- The entry bits `e_j = 2 ⌈log₂ u_j²⌉`. -/
def eeC (l j : ℕ) : Cnt ℕ := do
  let c ← ceC l j
  mulC 2 c

/-- The group bits `g_j = a_j − e_j`. -/
def geC (l j : ℕ) : Cnt ℕ := do
  let a ← aeC l j
  let e ← eeC l j
  subC a e

/-- The triples `H_j`: `2^{f_j}` for `j < k`, `2 · 2^{f_k}` at `k`. -/
def HHC (l j : ℕ) : Cnt ℕ := do
  let k ← kkC l
  let f ← fcC l j
  let p ← pow2C f
  let c ← ltC j k
  if c then pure p else mulC 2 p

/-- The events `nEv q H = H (q² + 2q)`. -/
def nEvC (q H : ℕ) : Cnt ℕ := do
  let qq ← mulC q q
  let q2 ← addN q q
  let n ← addN qq q2
  mulC H n

/-- The phases of a call at depth `j`: `h_j = nEv q_j H_{j+1}`. -/
def hvC (l j : ℕ) : Cnt ℕ := do
  let q ← qqC l j
  let j1 ← addN j 1
  let H ← HHC l j1
  nEvC q H

/-- The leaf string size `K = 21 b²`. -/
def KLC (l : ℕ) : Cnt ℕ := do
  let e ← bexpC l
  let b ← pow2C e
  let s ← mulC b b
  mulC 21 s

/-- `alo = ⌊log₂ (2^{a_k + 1} / K)⌋ / 2` (Eqs. (185)–(186)). -/
def aloC (l : ℕ) : Cnt ℕ := do
  let k ← kkC l
  let a ← aeC l k
  let a1 ← addN a 1
  let p ← pow2C a1
  let K ← KLC l
  let x ← divC p K
  let g ← logTwoC x
  divC g 2

/-- `ahi = a_k − alo`. -/
def ahiC (l : ℕ) : Cnt ℕ := do
  let k ← kkC l
  let a ← aeC l k
  let b ← aloC l
  subC a b

/-- The group bits `log s_j` at height `h + 1` (`hcL`, depth `j = k − h`). -/
def hcLC (l h : ℕ) : Cnt ℕ := do
  let k ← kkC l
  let j ← subC k h
  let u ← uuC l j
  ffC u

/-- The intra-group bits `u_j − log s_j` at height `h + 1` (`jcL`). -/
def jcLC (l h : ℕ) : Cnt ℕ := do
  let k ← kkC l
  let j ← subC k h
  let u ← uuC l j
  let f ← ffC u
  subC u f

/-- The triples of a node at height `h + 1`: `nbOf h · 2^{hcL l h}` (`Hn`). -/
def HnC (l h : ℕ) : Cnt ℕ := do
  let c ← eqN h 0
  let s ← hcLC l h
  let p ← pow2C s
  if c then mulC 2 p else pure p

/-- The group bits of the inner label at height `h + 1` (`planG`). -/
def planGC (l h : ℕ) : Cnt ℕ := do
  let k ← kkC l
  let c ← ltC h k
  if c then do
    let a ← subC k h
    let j ← subC a 1
    geC l j
  else pure 0

/-- The entry bits of the inner label at height `h + 1` (`planK`). -/
def planKC (l h : ℕ) : Cnt ℕ := do
  let k ← kkC l
  let c ← ltC h k
  if c then do
    let a ← subC k h
    let j ← subC a 1
    eeC l j
  else pure 0

/-! ### Values -/

@[simp] lemma bexpC_val (l : ℕ) : (bexpC l).val = bexp l := by
  simp [bexpC, bexp]

@[simp] lemma LLC_val (l : ℕ) : (LLC l).val = LL l := by simp [LLC, LL]

@[simp] lemma kkC_val (l : ℕ) : (kkC l).val = kk l := by simp [kkC, kk]

@[simp] lemma preC_val (l j : ℕ) : (preC l j).val = pre l j := by simp [preC, pre, pow2C_val]

@[simp] lemma uuC_val (l j : ℕ) : (uuC l j).val = uu l j := by
  simp only [uuC, val_bind, kkC_val, ltC_val, uu]
  by_cases h : j < kk l
  · simp [h]
  · simp [h]

@[simp] lemma ffC_val (u : ℕ) : (ffC u).val = ff u := by
  simp only [ffC, val_bind, mulC_val, addN_val, divC_val, ff]

@[simp] lemma fcC_val (l j : ℕ) : (fcC l j).val = fc l j := by simp [fcC, fc]

@[simp] lemma aeC_val (l j : ℕ) : (aeC l j).val = ae l j := by simp [aeC, ae, fc]

@[simp] lemma ceC_val (l j : ℕ) : (ceC l j).val = ce l j := by simp [ceC, ce, sq]

@[simp] lemma qqC_val (l j : ℕ) : (qqC l j).val = qq l j := by simp [qqC, qq, pow2C_val]

@[simp] lemma eeC_val (l j : ℕ) : (eeC l j).val = ee l j := by simp [eeC, ee]

@[simp] lemma geC_val (l j : ℕ) : (geC l j).val = ge l j := by simp [geC, ge]

@[simp] lemma HHC_val (l j : ℕ) : (HHC l j).val = HH l j := by
  simp only [HHC, val_bind, kkC_val, fcC_val, pow2C_val, ltC_val, HH]
  by_cases h : j < kk l
  · simp [h]
  · simp [h]

@[simp] lemma nEvC_val (q H : ℕ) : (nEvC q H).val = Supply.nEv q H := by
  simp [nEvC, Supply.nEv]

@[simp] lemma hvC_val (l j : ℕ) : (hvC l j).val = hv l j := by simp [hvC, hv]

@[simp] lemma KLC_val (l : ℕ) : (KLC l).val = Round.KL l := by simp [KLC, Round.KL, sq, pow2C_val]

@[simp] lemma aloC_val (l : ℕ) : (aloC l).val = alo l := by simp [aloC, alo, pow2C_val]

@[simp] lemma ahiC_val (l : ℕ) : (ahiC l).val = ahi l := by simp [ahiC, ahi]

@[simp] lemma hcLC_val (l h : ℕ) : (hcLC l h).val = Round.hcL l h := by
  simp [hcLC, Round.hcL, Round.cbS]

@[simp] lemma jcLC_val (l h : ℕ) : (jcLC l h).val = Round.jcL l h := by
  simp [jcLC, Round.jcL]

@[simp] lemma HnC_val (l h : ℕ) : (HnC l h).val = Level.Hn l h := by
  simp only [HnC, val_bind, eqN_val, hcLC_val, pow2C_val, Level.Hn]
  rcases h with _ | h
  · simp [Level.nbOf]
  · simp [Level.nbOf]

@[simp] lemma planGC_val (l h : ℕ) : (planGC l h).val = planG l h := by
  simp only [planGC, val_bind, kkC_val, ltC_val, planG]
  by_cases hh : h < kk l
  · simp [hh]
  · simp [hh]

@[simp] lemma planKC_val (l h : ℕ) : (planKC l h).val = planK l h := by
  simp only [planKC, val_bind, kkC_val, ltC_val, planK]
  by_cases hh : h < kk l
  · simp [hh]
  · simp [hh]

/-! ### Size bounds -/

/-- The unit of the costs of the exponents: `((l + 1)^5 + Z) cB Z`. -/
def U (l Z : ℕ) : ℕ := ((l + 1) ^ 5 + Z) * cB Z

/-- The bound `2^{12 l + 20}` on the numbers of the exponents. -/
def NB (l : ℕ) : ℕ := 2 ^ (12 * l + 20)

lemma cN_le_U {l Z a b : ℕ} (hZ : 16 * (l + 16) ≤ Z) (ha : a ≤ NB l) (hb : b ≤ NB l) :
    cN a b ≤ cB Z := by
  have h : NB l < 2 ^ Z := Nat.pow_lt_pow_right (by norm_num) (by omega)
  exact cN_le_cB (by omega) (by omega)

lemma cB_le_U (l Z : ℕ) : cB Z ≤ U l Z := by
  unfold U
  have : 1 ≤ (l + 1) ^ 5 + Z := by have := Nat.one_le_pow 5 (l + 1) (by omega); omega
  nlinarith

lemma Z_le_U (l Z : ℕ) : Z * cB Z ≤ U l Z :=
  Nat.mul_le_mul_right _ (by omega)

lemma pow5_le_U (l Z : ℕ) : (l + 1) ^ 5 * cB Z ≤ U l Z :=
  Nat.mul_le_mul_right _ (by omega)

lemma le_NB_of {l n e : ℕ} (hn : n ≤ 2 ^ e) (he : e ≤ 12 * l + 20) : n ≤ NB l :=
  le_trans hn (Nat.pow_le_pow_right (by norm_num) he)

lemma self_le_two_pow (n : ℕ) : n ≤ 2 ^ n := Nat.lt_two_pow_self.le

lemma succ_pow5_le (l : ℕ) : (l + 1) ^ 5 ≤ 2 ^ (5 * l + 5) := by
  have h : l + 1 ≤ 2 ^ (l + 1) := self_le_two_pow _
  calc (l + 1) ^ 5 ≤ (2 ^ (l + 1)) ^ 5 := Nat.pow_le_pow_left h 5
    _ = 2 ^ (5 * l + 5) := by rw [← pow_mul]; ring_nf

lemma sq_le_two_pow (l : ℕ) : l ^ 2 ≤ 2 ^ (2 * l) := by
  calc l ^ 2 ≤ (2 ^ l) ^ 2 := Nat.pow_le_pow_left (self_le_two_pow l) 2
    _ = 2 ^ (2 * l) := by rw [← pow_mul]; ring_nf

lemma nb_small {l n : ℕ} (h : n ≤ 12 * l + 20) : n ≤ NB l :=
  le_NB_of (self_le_two_pow n) h

lemma nb_pow {l e : ℕ} (h : e ≤ 12 * l + 20) : 2 ^ e ≤ NB l := le_NB_of le_rfl h

lemma le_U_of_le {l Z c : ℕ} (hc : c ≤ (l + 1) ^ 5 + Z) : c * cB Z ≤ U l Z :=
  Nat.mul_le_mul_right _ hc

lemma LL_le_self (l : ℕ) : LL l ≤ l := by have := LL_le l; omega

lemma pre_le_LL {l j : ℕ} (hl : 4095 ≤ l) (hj : j ≤ kk l) : pre l j ≤ LL l := by
  rw [← pre_kk hl]; exact pre_mono l hj

lemma ce_le {l : ℕ} (hl : 4095 ≤ l) (j : ℕ) : ce l j ≤ 2 * l := by
  unfold ce
  rw [Nat.clog_le_iff_le_pow (by norm_num)]
  have := Level.uu_le_l hl j
  calc uu l j ^ 2 ≤ l ^ 2 := Nat.pow_le_pow_left this 2
    _ ≤ 2 ^ (2 * l) := sq_le_two_pow l

lemma fc_le' {l : ℕ} (hl : 4095 ≤ l) (j : ℕ) : fc l j ≤ l + 9 :=
  (Level.ff_le_add _).trans (by have := Level.uu_le_l hl j; omega)

lemma qq_le' {l : ℕ} (hl : 4095 ≤ l) (j : ℕ) : qq l j ≤ 2 ^ (2 * l) :=
  Nat.pow_le_pow_right (by norm_num) (ce_le hl j)

lemma HH_le' {l : ℕ} (hl : 4095 ≤ l) (j : ℕ) : HH l j ≤ 2 ^ (l + 10) := by
  have h1 := HH_le l j
  have h2 : 2 ^ fc l j ≤ 2 ^ (l + 9) := Nat.pow_le_pow_right (by norm_num) (fc_le' hl j)
  rw [pow_succ]; omega

lemma nEv_le {q H a b : ℕ} (hq : q ≤ 2 ^ a) (hH : H ≤ 2 ^ b) :
    Supply.nEv q H ≤ 2 ^ (b + 2 * a + 2) := by
  unfold Supply.nEv
  have h1 : q * q ≤ 2 ^ a * 2 ^ a := Nat.mul_le_mul hq hq
  have h2 : 1 ≤ 2 ^ a := Nat.one_le_two_pow
  have h3 : q * q + (q + q) ≤ 4 * (2 ^ a * 2 ^ a) := by nlinarith
  calc H * (q * q + (q + q)) ≤ 2 ^ b * (4 * (2 ^ a * 2 ^ a)) := Nat.mul_le_mul hH h3
    _ = 2 ^ (b + 2 * a + 2) := by
      rw [show b + 2 * a + 2 = b + (a + a) + 2 by ring, pow_add, pow_add, pow_add]; ring

lemma hv_le' {l : ℕ} (hl : 4095 ≤ l) (j : ℕ) : hv l j ≤ 2 ^ (5 * l + 12) := by
  have := nEv_le (qq_le' hl j) (HH_le' hl (j + 1))
  unfold hv
  exact le_trans this (Nat.pow_le_pow_right (by norm_num) (by omega))

lemma ae_le' {l : ℕ} (hl : 4095 ≤ l) (j : ℕ) : ae l j ≤ 2 * l := by
  have := Level.uu_le_l hl j; unfold ae; omega

lemma KL_le' (l : ℕ) : Round.KL l ≤ 2 ^ (10 * l + 17) := by
  have h1 := pow_bexp_le l
  have h2 := succ_pow5_le l
  unfold Round.KL
  calc 21 * (2 ^ bexp l) ^ 2 ≤ 32 * (2 * 2 ^ (5 * l + 5)) ^ 2 := by
        have : 2 ^ bexp l ≤ 2 * 2 ^ (5 * l + 5) := by omega
        have := Nat.pow_le_pow_left this 2
        omega
    _ = 2 ^ (10 * l + 17) := by
      rw [show 10 * l + 17 = 5 + 2 + ((5 * l + 5) + (5 * l + 5)) by ring, pow_add, pow_add,
        pow_add]; ring

/-! ### Costs -/

section Costs

variable {l Z : ℕ} (hl : 4095 ≤ l) (hZ : 16 * (l + 16) ≤ Z)
include hl hZ

lemma Z_two : 4 < 2 ^ Z :=
  lt_of_lt_of_le (by norm_num) (Nat.pow_le_pow_right (by norm_num) (show 3 ≤ Z by omega))

lemma bexpC_cost_le : (bexpC l).cost ≤ 9 * U l Z := by
  have h5 := succ_pow5_le l
  have hNZ : 2 ^ (5 * l + 7) < 2 ^ Z := Nat.pow_lt_pow_right (by norm_num) (by omega)
  have hN : (l + 1) ^ 5 < 2 ^ Z := by
    have : 2 ^ (5 * l + 5) ≤ 2 ^ (5 * l + 7) := Nat.pow_le_pow_right (by norm_num) (by omega)
    omega
  have hl1 : l + 1 < 2 ^ Z := by
    have : l + 1 ≤ (l + 1) ^ 5 := Nat.le_self_pow (by norm_num) _
    omega
  have h4 := Z_two hl hZ
  simp only [bexpC, cost_bind, addN_cost, addN_val, powC_val]
  have c1 := cN_le_U (a := l) (b := 1) hZ (le_NB_of (self_le_two_pow l) (by omega))
    (le_NB_of (show 1 ≤ 2 ^ 0 by norm_num) (by omega))
  have c2 := powC_cost_le (Z := Z) (l + 1) hl1 (by omega) 5 hN
  have e7 : 2 ^ (5 * l + 7) = 4 * 2 ^ (5 * l + 5) := by
    rw [show 5 * l + 7 = 2 + (5 * l + 5) by ring, pow_add]; norm_num
  have c3 := clogTwoC_cost_le (Z := Z) (n := (l + 1) ^ 5) (by omega)
  have u1 := cB_le_U l Z
  have u2 := pow5_le_U l Z
  nlinarith

lemma LLC_cost_le : (LLC l).cost ≤ 2 * U l Z := by
  simp only [LLC, cost_bind, mulC_cost, mulC_val, divC_cost]
  have c1 := cN_le_U (a := 49) (b := l) hZ (le_NB_of (show 49 ≤ 2 ^ 6 by norm_num) (by omega))
    (le_NB_of (self_le_two_pow l) (by omega))
  have c2 := cN_le_U (a := 49 * l) (b := 100) hZ
    (le_NB_of (show 49 * l ≤ 2 ^ (l + 6) by
      have := self_le_two_pow l; rw [pow_add]; omega) (by omega))
    (le_NB_of (show 100 ≤ 2 ^ 7 by norm_num) (by omega))
  have u1 := cB_le_U l Z
  omega

lemma kkC_cost_le : (kkC l).cost ≤ 6 * U l Z := by
  have h1 := LLC_cost_le hl hZ
  have hL := LL_le_self l
  simp only [kkC, cost_bind, LLC_val, divC_cost, divC_val, addN_cost, addN_val]
  have c1 := cN_le_U (a := LL l) (b := 36) hZ (le_NB_of (self_le_two_pow l |> le_trans hL)
    (by omega)) (le_NB_of (show 36 ≤ 2 ^ 6 by norm_num) (by omega))
  have c2 := cN_le_U (a := 1) (b := LL l / 36) hZ (le_NB_of (show 1 ≤ 2 ^ 0 by norm_num)
    (by omega))
    (le_NB_of ((Nat.div_le_self _ _).trans (hL.trans (self_le_two_pow l))) (by omega))
  have c3 := logTwoC_cost_le (Z := Z) (n := 1 + LL l / 36)
    (lt_of_lt_of_le (by norm_num) (Nat.pow_le_pow_right (by norm_num) (show 2 ≤ Z by omega)))
    (lt_of_le_of_lt (show 1 + LL l / 36 ≤ 2 ^ l by
      have := self_le_two_pow l; have := Nat.div_le_self (LL l) 36; omega)
      (Nat.pow_lt_pow_right (by norm_num) (by omega)))
  have u1 := cB_le_U l Z
  have u2 := Z_le_U l Z
  nlinarith

lemma preC_cost_le {j : ℕ} (hj : j ≤ l + 2) : (preC l j).cost ≤ 14 * U l Z := by
  have h1 := LLC_cost_le hl hZ
  have h2 := kkC_cost_le hl hZ
  have hL := LL_le_self l
  have hk := Level.Pub.kk_le l
  simp only [preC, cost_bind, LLC_val, kkC_val, pow2C_val, subC_cost, subC_val, mulC_cost,
    mulC_val, divC_cost]
  have hNZ : NB l < 2 ^ Z := Nat.pow_lt_pow_right (by norm_num) (by omega)
  have b1 : 2 ^ j ≤ NB l := nb_pow (by omega)
  have b2 : 2 ^ kk l ≤ NB l := nb_pow (by omega)
  have b3 : LL l * (2 ^ j - 1) ≤ NB l := by
    have a1 : LL l ≤ 2 ^ l := hL.trans (self_le_two_pow l)
    have a2 : 2 ^ j - 1 ≤ 2 ^ (l + 2) := le_trans (Nat.sub_le _ _)
      (Nat.pow_le_pow_right (by norm_num) hj)
    calc LL l * (2 ^ j - 1) ≤ 2 ^ l * 2 ^ (l + 2) := Nat.mul_le_mul a1 a2
      _ = 2 ^ (2 * l + 2) := by rw [← pow_add]; ring_nf
      _ ≤ NB l := nb_pow (by omega)
  have p1 := pow2C_cost_le' (Z := Z) j (by omega)
  have p2 := pow2C_cost_le' (Z := Z) (kk l) (by omega)
  have c1 := cN_le_U (a := 2 ^ j) (b := 1) hZ b1 (nb_small (by omega))
  have c2 := cN_le_U (a := LL l) (b := 2 ^ j - 1) hZ (nb_small (by omega)) (by omega)
  have c3 := cN_le_U (a := 2 ^ kk l) (b := 1) hZ b2 (nb_small (by omega))
  have c4 := cN_le_U (a := LL l * (2 ^ j - 1)) (b := 2 ^ kk l - 1) hZ b3 (by omega)
  have u1 := cB_le_U l Z
  have u2 : j * cB Z ≤ U l Z := le_U_of_le (by omega)
  have u3 : kk l * cB Z ≤ U l Z := le_U_of_le (by omega)
  omega

lemma uuC_cost_le {j : ℕ} (hj : j ≤ l + 2) : (uuC l j).cost ≤ 40 * U l Z := by
  have h2 := kkC_cost_le hl hZ
  have hk := Level.Pub.kk_le l
  have u1 := cB_le_U l Z
  simp only [uuC, cost_bind, kkC_val, ltC_cost, ltC_val]
  have c0 := cN_le_U (a := j) (b := kk l) hZ (nb_small (by omega)) (nb_small (by omega))
  split
  · rename_i hc
    have hjk : j < kk l := by simpa using hc
    simp only [cost_bind, addN_cost, addN_val, preC_val, subC_cost]
    have p1 := preC_cost_le hl hZ (j := j + 1) (by omega)
    have p2 := preC_cost_le hl hZ (j := j) (by omega)
    have c1 := cN_le_U (a := j) (b := 1) hZ (nb_small (by omega)) (nb_small (by omega))
    have q1 := pre_le_LL hl (show j + 1 ≤ kk l by omega)
    have q2 := pre_le_LL hl (show j ≤ kk l by omega)
    have hL := LL_le_self l
    have c2 := cN_le_U (a := pre l (j + 1)) (b := pre l j) hZ (nb_small (by omega))
      (nb_small (by omega))
    omega
  · simp only [cost_bind, LLC_val, bexpC_val, subC_cost, subC_val]
    have p1 := LLC_cost_le hl hZ
    have p2 := bexpC_cost_le hl hZ
    have hL := LL_le_self l
    have c1 := cN_le_U (a := l) (b := LL l) hZ (nb_small (by omega)) (nb_small (by omega))
    have c2 := cN_le_U (a := l - LL l) (b := bexp l) hZ (nb_small (by omega))
      (nb_small (by have := Level.bexp_le_l hl; omega))
    omega

lemma ffC_cost_le {u : ℕ} (hu : u ≤ l) : (ffC u).cost ≤ 4 * U l Z := by
  simp only [ffC, cost_bind, mulC_cost, mulC_val, addN_cost, addN_val, divC_cost, divC_val]
  have u1 := cB_le_U l Z
  have b0 : 9 * u + 13 ≤ NB l := le_NB_of (show 9 * u + 13 ≤ 2 ^ (l + 4) by
    have := self_le_two_pow l
    have : 2 ^ (l + 4) = 16 * 2 ^ l := by rw [pow_add]; ring
    omega) (by omega)
  have c1 := cN_le_U (a := 9) (b := u) hZ (nb_small (by omega)) (nb_small (by omega))
  have c2 := cN_le_U (a := 9 * u) (b := 13) hZ (by omega) (nb_small (by omega))
  have c3 := cN_le_U (a := 9 * u + 13) (b := 14) hZ b0 (nb_small (by omega))
  have c4 := cN_le_U (a := 8) (b := (9 * u + 13) / 14) hZ (nb_small (by omega))
    (le_trans (Nat.div_le_self _ _) b0)
  omega

lemma fcC_cost_le {j : ℕ} (hj : j ≤ l + 2) : (fcC l j).cost ≤ 44 * U l Z := by
  simp only [fcC, cost_bind, uuC_val]
  have := uuC_cost_le hl hZ hj
  have := ffC_cost_le hl hZ (Level.uu_le_l hl j)
  omega

lemma aeC_cost_le {j : ℕ} (hj : j ≤ l + 2) : (aeC l j).cost ≤ 46 * U l Z := by
  simp only [aeC, cost_bind, uuC_val, ffC_val, mulC_cost, mulC_val, subC_cost]
  have := uuC_cost_le hl hZ hj
  have hu := Level.uu_le_l hl j
  have := ffC_cost_le hl hZ hu
  have u1 := cB_le_U l Z
  have hf := Level.ff_le_add (uu l j)
  have c1 := cN_le_U (a := 2) (b := uu l j) hZ (nb_small (by omega)) (nb_small (by omega))
  have c2 := cN_le_U (a := 2 * uu l j) (b := ff (uu l j)) hZ (nb_small (by omega))
    (nb_small (by omega))
  omega

lemma ceC_cost_le {j : ℕ} (hj : j ≤ l + 2) : (ceC l j).cost ≤ 44 * U l Z := by
  simp only [ceC, cost_bind, uuC_val, mulC_cost, mulC_val]
  have := uuC_cost_le hl hZ hj
  have hu := Level.uu_le_l hl j
  have u1 := cB_le_U l Z
  have hsq : uu l j * uu l j ≤ l * l := Nat.mul_le_mul hu hu
  have hll : l * l ≤ 2 ^ (2 * l) := by rw [← sq]; exact sq_le_two_pow l
  have c1 := cN_le_U (a := uu l j) (b := uu l j) hZ (nb_small (by omega)) (nb_small (by omega))
  have e2 : 2 ^ (2 * l + 2) = 4 * 2 ^ (2 * l) := by rw [pow_add]; ring
  have c2 := clogTwoC_cost_le (Z := Z) (n := uu l j * uu l j)
    (lt_of_le_of_lt (show 2 * (uu l j * uu l j) + 1 ≤ 2 ^ (2 * l + 2) by
      have : 1 ≤ 2 ^ (2 * l) := Nat.one_le_two_pow
      omega) (Nat.pow_lt_pow_right (by norm_num) (by omega)))
  have h5 : l * l ≤ (l + 1) ^ 5 := by
    calc l * l ≤ (l + 1) * (l + 1) := Nat.mul_le_mul (by omega) (by omega)
      _ = (l + 1) ^ 2 := (sq _).symm
      _ ≤ (l + 1) ^ 5 := Nat.pow_le_pow_right (by omega) (by omega)
  have u2 : uu l j * uu l j * (3 * cB Z) ≤ 3 * U l Z := by
    have : uu l j * uu l j * cB Z ≤ U l Z := le_U_of_le (by omega)
    nlinarith
  omega

lemma qqC_cost_le {j : ℕ} (hj : j ≤ l + 2) : (qqC l j).cost ≤ 46 * U l Z := by
  simp only [qqC, cost_bind, ceC_val]
  have := ceC_cost_le hl hZ hj
  have hc := ce_le hl j
  have p1 := pow2C_cost_le' (Z := Z) (ce l j) (Nat.pow_lt_pow_right (by norm_num) (by omega))
  have u2 : ce l j * cB Z ≤ U l Z := le_U_of_le (by omega)
  omega

lemma eeC_cost_le {j : ℕ} (hj : j ≤ l + 2) : (eeC l j).cost ≤ 45 * U l Z := by
  simp only [eeC, cost_bind, ceC_val, mulC_cost]
  have := ceC_cost_le hl hZ hj
  have hc := ce_le hl j
  have u1 := cB_le_U l Z
  have c1 := cN_le_U (a := 2) (b := ce l j) hZ (nb_small (by omega)) (nb_small (by omega))
  omega

lemma geC_cost_le {j : ℕ} (hj : j ≤ l + 2) : (geC l j).cost ≤ 92 * U l Z := by
  simp only [geC, cost_bind, aeC_val, eeC_val, subC_cost]
  have := aeC_cost_le hl hZ hj
  have := eeC_cost_le hl hZ hj
  have u1 := cB_le_U l Z
  have h1 := ae_le' hl j
  have h2 := ce_le hl j
  have c1 := cN_le_U (a := ae l j) (b := ee l j) hZ (nb_small (by omega))
    (nb_small (by unfold ee; omega))
  omega

lemma HHC_cost_le {j : ℕ} (hj : j ≤ l + 2) : (HHC l j).cost ≤ 53 * U l Z := by
  have hk := Level.Pub.kk_le l
  have hf := fc_le' hl j
  simp only [HHC, cost_bind, kkC_val, fcC_val, pow2C_val, ltC_cost, ltC_val]
  have h1 := kkC_cost_le hl hZ
  have h2 := fcC_cost_le hl hZ hj
  have p1 := pow2C_cost_le' (Z := Z) (fc l j) (Nat.pow_lt_pow_right (by norm_num) (by omega))
  have u1 := cB_le_U l Z
  have u2 : fc l j * cB Z ≤ U l Z := le_U_of_le (by omega)
  have c1 := cN_le_U (a := j) (b := kk l) hZ (nb_small (by omega)) (nb_small (by omega))
  have c2 := cN_le_U (a := 2) (b := 2 ^ fc l j) hZ (nb_small (by omega)) (nb_pow (by omega))
  split
  · simp only [cost_pure]; omega
  · simp only [mulC_cost]; omega

lemma nEvC_cost_le {q H : ℕ} (hq : q ≤ 2 ^ (2 * l)) (hH : H ≤ 2 ^ (l + 10)) :
    (nEvC q H).cost ≤ 4 * U l Z := by
  simp only [nEvC, cost_bind, mulC_cost, mulC_val, addN_cost, addN_val]
  have u1 := cB_le_U l Z
  have b1 : q * q ≤ 2 ^ (4 * l) := by
    calc q * q ≤ 2 ^ (2 * l) * 2 ^ (2 * l) := Nat.mul_le_mul hq hq
      _ = 2 ^ (4 * l) := by rw [← pow_add]; ring_nf
  have b2 : q * q + (q + q) ≤ 2 ^ (4 * l + 2) := by
    have : q ≤ 2 ^ (4 * l) := le_trans hq (Nat.pow_le_pow_right (by norm_num) (by omega))
    have : 2 ^ (4 * l + 2) = 4 * 2 ^ (4 * l) := by rw [pow_add]; ring
    omega
  have c1 := cN_le_U (a := q) (b := q) hZ (le_NB_of hq (by omega)) (le_NB_of hq (by omega))
  have c2 := cN_le_U (a := q) (b := q) hZ (le_NB_of hq (by omega)) (le_NB_of hq (by omega))
  have c3 := cN_le_U (a := q * q) (b := q + q) hZ (le_NB_of b1 (by omega))
    (le_NB_of (show q + q ≤ 2 ^ (4 * l + 2) by omega) (by omega))
  have c4 := cN_le_U (a := H) (b := q * q + (q + q)) hZ (le_NB_of hH (by omega))
    (le_NB_of b2 (by omega))
  omega

lemma hvC_cost_le {j : ℕ} (hj : j ≤ l + 1) : (hvC l j).cost ≤ 104 * U l Z := by
  simp only [hvC, cost_bind, qqC_val, addN_cost, addN_val, HHC_val]
  have := qqC_cost_le hl hZ (j := j) (by omega)
  have := HHC_cost_le hl hZ (j := j + 1) (by omega)
  have := nEvC_cost_le hl hZ (qq_le' hl j) (HH_le' hl (j + 1))
  have u1 := cB_le_U l Z
  have c1 := cN_le_U (a := j) (b := 1) hZ (nb_small (by omega)) (nb_small (by omega))
  omega

lemma KLC_cost_le : (KLC l).cost ≤ 12 * U l Z := by
  have hb := Level.bexp_le_l hl
  have hpb := pow_bexp_le l
  have h5 := succ_pow5_le l
  simp only [KLC, cost_bind, bexpC_val, pow2C_val, mulC_cost, mulC_val]
  have := bexpC_cost_le hl hZ
  have p1 := pow2C_cost_le' (Z := Z) (bexp l) (Nat.pow_lt_pow_right (by norm_num) (by omega))
  have u1 := cB_le_U l Z
  have u2 : bexp l * cB Z ≤ U l Z := le_U_of_le (by omega)
  have b1 : 2 ^ bexp l ≤ 2 ^ (5 * l + 6) := by
    rw [pow_succ]; omega
  have b2 : 2 ^ bexp l * 2 ^ bexp l ≤ 2 ^ (10 * l + 12) := by
    calc 2 ^ bexp l * 2 ^ bexp l ≤ 2 ^ (5 * l + 6) * 2 ^ (5 * l + 6) := Nat.mul_le_mul b1 b1
      _ = 2 ^ (10 * l + 12) := by rw [← pow_add]; ring_nf
  have c1 := cN_le_U (a := 2 ^ bexp l) (b := 2 ^ bexp l) hZ (le_NB_of b1 (by omega))
    (le_NB_of b1 (by omega))
  have c2 := cN_le_U (a := 21) (b := 2 ^ bexp l * 2 ^ bexp l) hZ (nb_small (by omega))
    (le_NB_of b2 (by omega))
  omega

lemma aloC_cost_le : (aloC l).cost ≤ 71 * U l Z := by
  have hk := Level.Pub.kk_le l
  have ha := ae_le' hl (kk l)
  have hK := KL_le' l
  have hKpos := Level.Pub.KL_pos l
  simp only [aloC, cost_bind, kkC_val, aeC_val, addN_cost, addN_val, pow2C_val, KLC_val,
    divC_cost, divC_val, logTwoC_val]
  have h1 := kkC_cost_le hl hZ
  have h2 := aeC_cost_le hl hZ (j := kk l) (by omega)
  have h3 := KLC_cost_le hl hZ
  have p1 := pow2C_cost_le' (Z := Z) (ae l (kk l) + 1)
    (Nat.pow_lt_pow_right (by norm_num) (by omega))
  have u1 := cB_le_U l Z
  have u2 : (ae l (kk l) + 1) * cB Z ≤ U l Z := le_U_of_le (by omega)
  have u3 := Z_le_U l Z
  have bp : 2 ^ (ae l (kk l) + 1) ≤ NB l := nb_pow (by omega)
  have c1 := cN_le_U (a := ae l (kk l)) (b := 1) hZ (nb_small (by omega)) (nb_small (by omega))
  have c2 := cN_le_U (a := 2 ^ (ae l (kk l) + 1)) (b := Round.KL l) hZ bp
    (le_NB_of hK (by omega))
  have hx : 2 ^ (ae l (kk l) + 1) / Round.KL l < 2 ^ Z :=
    lt_of_le_of_lt (le_trans (Nat.div_le_self _ _) bp)
      (Nat.pow_lt_pow_right (by norm_num) (by omega))
  have c3 := logTwoC_cost_le (Z := Z) (n := 2 ^ (ae l (kk l) + 1) / Round.KL l)
    (Z_two hl hZ |> lt_trans (by norm_num)) hx
  have hlog : Nat.log 2 (2 ^ (ae l (kk l) + 1) / Round.KL l) ≤ ae l (kk l) + 1 := by
    have := Nat.log_le_self 2 (2 ^ (ae l (kk l) + 1) / Round.KL l)
    have h' : 2 ^ (ae l (kk l) + 1) / Round.KL l ≤ 2 ^ (ae l (kk l) + 1) := Nat.div_le_self _ _
    exact (Nat.log_mono_right h').trans (Nat.log_pow (by norm_num) _).le
  have c4 := cN_le_U (a := Nat.log 2 (2 ^ (ae l (kk l) + 1) / Round.KL l)) (b := 2) hZ
    (nb_small (by omega)) (nb_small (by omega))
  have u4 : Z * (3 * cB Z) = 3 * (Z * cB Z) := by ring
  omega

lemma ahiC_cost_le : (ahiC l).cost ≤ 124 * U l Z := by
  have hk := Level.Pub.kk_le l
  have ha := ae_le' hl (kk l)
  simp only [ahiC, cost_bind, kkC_val, aeC_val, aloC_val, subC_cost]
  have h1 := kkC_cost_le hl hZ
  have h2 := aeC_cost_le hl hZ (j := kk l) (by omega)
  have h3 := aloC_cost_le hl hZ
  have u1 := cB_le_U l Z
  have hal : alo l ≤ 2 * l + 1 := by
    unfold alo
    have h' : Nat.log 2 (2 ^ (ae l (kk l) + 1) / Round.KL l) ≤ ae l (kk l) + 1 :=
      (Nat.log_mono_right (Nat.div_le_self _ _)).trans (Nat.log_pow (by norm_num) _).le
    omega
  have c1 := cN_le_U (a := ae l (kk l)) (b := alo l) hZ (nb_small (by omega))
    (nb_small (by omega))
  omega

lemma hcLC_cost_le {h : ℕ} (hh : h ≤ l + 2) : (hcLC l h).cost ≤ 51 * U l Z := by
  have hk := Level.Pub.kk_le l
  simp only [hcLC, cost_bind, kkC_val, subC_cost, subC_val, uuC_val]
  have h1 := kkC_cost_le hl hZ
  have h2 := uuC_cost_le hl hZ (j := kk l - h) (by omega)
  have h3 := ffC_cost_le hl hZ (Level.uu_le_l hl (kk l - h))
  have u1 := cB_le_U l Z
  have c1 := cN_le_U (a := kk l) (b := h) hZ (nb_small (by omega)) (nb_small (by omega))
  omega

lemma jcLC_cost_le {h : ℕ} (hh : h ≤ l + 2) : (jcLC l h).cost ≤ 52 * U l Z := by
  have hk := Level.Pub.kk_le l
  simp only [jcLC, cost_bind, kkC_val, subC_cost, subC_val, uuC_val, ffC_val]
  have h1 := kkC_cost_le hl hZ
  have h2 := uuC_cost_le hl hZ (j := kk l - h) (by omega)
  have hu := Level.uu_le_l hl (kk l - h)
  have h3 := ffC_cost_le hl hZ hu
  have u1 := cB_le_U l Z
  have hf := Level.ff_le_add (uu l (kk l - h))
  have c1 := cN_le_U (a := kk l) (b := h) hZ (nb_small (by omega)) (nb_small (by omega))
  have c2 := cN_le_U (a := uu l (kk l - h)) (b := ff (uu l (kk l - h))) hZ (nb_small (by omega))
    (nb_small (by omega))
  omega

lemma HnC_cost_le {h : ℕ} (hh : h ≤ l + 2) : (HnC l h).cost ≤ 54 * U l Z := by
  have hc := Level.hcL_le hl h
  simp only [HnC, cost_bind, eqN_cost, eqN_val, hcLC_val, pow2C_val]
  have h1 := hcLC_cost_le hl hZ hh
  have p1 := pow2C_cost_le' (Z := Z) (Round.hcL l h)
    (Nat.pow_lt_pow_right (by norm_num) (by omega))
  have u1 := cB_le_U l Z
  have u2 : Round.hcL l h * cB Z ≤ U l Z := le_U_of_le (by omega)
  have c0 := cN_le_U (a := h) (b := 0) hZ (nb_small (by omega)) (nb_small (by omega))
  have c1 := cN_le_U (a := 2) (b := 2 ^ Round.hcL l h) hZ (nb_small (by omega))
    (nb_pow (by omega))
  split
  · simp only [mulC_cost]; omega
  · simp only [cost_pure]; omega

lemma planGC_cost_le {h : ℕ} (hh : h ≤ l + 2) : (planGC l h).cost ≤ 101 * U l Z := by
  have hk := Level.Pub.kk_le l
  simp only [planGC, cost_bind, kkC_val, ltC_cost, ltC_val]
  have h1 := kkC_cost_le hl hZ
  have u1 := cB_le_U l Z
  have c0 := cN_le_U (a := h) (b := kk l) hZ (nb_small (by omega)) (nb_small (by omega))
  split
  · simp only [cost_bind, subC_cost, subC_val]
    have h2 := geC_cost_le hl hZ (j := kk l - h - 1) (by omega)
    have c1 := cN_le_U (a := kk l) (b := h) hZ (nb_small (by omega)) (nb_small (by omega))
    have c2 := cN_le_U (a := kk l - h) (b := 1) hZ (nb_small (by omega)) (nb_small (by omega))
    omega
  · simp only [cost_pure]; omega

lemma planKC_cost_le {h : ℕ} (hh : h ≤ l + 2) : (planKC l h).cost ≤ 54 * U l Z := by
  have hk := Level.Pub.kk_le l
  simp only [planKC, cost_bind, kkC_val, ltC_cost, ltC_val]
  have h1 := kkC_cost_le hl hZ
  have u1 := cB_le_U l Z
  have c0 := cN_le_U (a := h) (b := kk l) hZ (nb_small (by omega)) (nb_small (by omega))
  split
  · simp only [cost_bind, subC_cost, subC_val]
    have h2 := eeC_cost_le hl hZ (j := kk l - h - 1) (by omega)
    have c1 := cN_le_U (a := kk l) (b := h) hZ (nb_small (by omega)) (nb_small (by omega))
    have c2 := cN_le_U (a := kk l - h) (b := 1) hZ (nb_small (by omega)) (nb_small (by omega))
    omega
  · simp only [cost_pure]; omega

end Costs

end Plan

end Gen

end Graded
