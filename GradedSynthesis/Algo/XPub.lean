import GradedSynthesis.Algo.Compile
import GradedSynthesis.Algo.XArith

/-!
# The public scalars of the compiler, executed (Section 5.3, Section 8)

The compiler of Theorem 2.2 uses public scalars that depend only on `N`, `p`, the input size `S`
and the number `l = q(N)` of data qubits: the dimensions and splits of the recursion
(Section 5.3), the exponents and widths of Eq. (246), the grid exponent of Eq. (132) and the root
exponent. Each is computed here in the counted monad `Exec.Cnt` by counted operations on natural
numbers (`Gen/Core.lean`), with a value lemma identifying it with its definition and a cost
lemma.

* `clogC`, `logC`: `⌈log₂ n⌉` and `⌊log₂ n⌋` by doublings (`clogC_val`, `logC_val`); for
  `n < 2^Z` they cost at most `3 (Z + 1) cB(Z + 2)`.
* `qOfC`, `kOfC`: `q(N) = max(4095, ⌈log₂ N⌉)` and `k(p) = ⌈log₂ (p + 3)⌉ − 1`.
* `bexpC`, `LLC`, `kkC`, `preC`, `uuC`, `ffC`, `cbC`, `jcC`: the leaf exponent, `L`, the depth
  `k`, the split prefixes, `u_j`, `f(u)` and the group and intra-group bits `hcL = cbS` and
  `jcL` of the layout.
* `EWC`, `EtC`, `dimEC`, `tgtWC`, `wTC`, `eStepC`, `wStepC`: the exponents and widths of
  Eq. (246). The dimensions are powers of two, `dim h = 2^{dimE l h}` (`dim_shp_pow`), so that
  `⌈log₂ dim h⌉ = dimE l h` (`clog_dim`).
* **`gridC`**, **`gridC_val`**: the grid exponent `gridExp l`, defined by choice in the window
  `X/2 < 2^{−g} ≤ X`, `X = λ_{k+1}/(64 √b)` (Eq. (132)). The window satisfies `X² = 2^{−y}` with
  `y = log₂ b + 32 + 2 ∑_{j ≤ k} f(u_j) − ∑_{j ≤ k} u_j − 4 (k + 1)` (`gridX_sq`); comparing
  squares, `g = ⌈y/2⌉` lies in the window (`gG_spec`), and at most one power of two does
  (`grid_unique`), so `gridExp l = ⌈y/2⌉` (`gridExp_eq`).
* `eBC`, `ewBC`, `wBC`, `E0C`, `ErC`: the exponents `eB` and widths `wB` of the actual blocks,
  the exponent `E₀ = 2p + 23 + S` of the initial target and the root exponent
  `E_r = max(E₀, eB (k + 1))`.

**Costs.** Every scalar of size polynomial in `l` is at most `(l + 9)⁵ < 2^{zS l}`,
`zS l = 6 l + 64` (`pow5_lt`), so one operation on such scalars costs at most
`cS l = cB(zS l + 2)`, a loop over their bits at most `wS l = (zS l + 2) cS l` and a loop over
the heights at most `vS l = (zS l + 2) wS l`. The exponents of the actual blocks grow by
`l + 14` bits per height (`eB_lt`: `eB l h < 2^{zE l h}`), the widths by `l + 20` bits
(`ewB_lt`). The cost lemmas (`qOfC_cost_le`, …, `ErC_cost_le`) are explicit polynomials in `l`,
`p`, `S`, the height and the bit length of `E_r`.
-/

open scoped BigOperators

namespace Graded

namespace Algo

namespace X

open Exec Round Depth Upper

/-! ### Counted logarithms -/

/-- `⌈log₂ n⌉` by doublings from `2^k`, with fuel `f`. -/
def clogAux : ℕ → ℕ → ℕ → ℕ → Cnt ℕ
  | 0, k, _, _ => pure k
  | f + 1, k, pw, n => do
    let c ← Gen.ltC pw n
    if c then do
      let pw' ← addN pw pw
      let k' ← addN k 1
      clogAux f k' pw' n
    else pure k

/-- **The counted ceiling logarithm** `⌈log₂ n⌉` (`Nat.clog 2 n`), by doublings. -/
def clogC (n : ℕ) : Cnt ℕ := clogAux n 0 1 n

/-- `⌊log₂ n⌋` by doublings from `2^k`, with fuel `f`. -/
def logAux : ℕ → ℕ → ℕ → ℕ → Cnt ℕ
  | 0, k, _, _ => pure k
  | f + 1, k, pw, n => do
    let pw' ← addN pw pw
    let c ← Gen.ltC n pw'
    if c then pure k else do
      let k' ← addN k 1
      logAux f k' pw' n

/-- **The counted floor logarithm** `⌊log₂ n⌋` (`Nat.log 2 n`), by doublings. -/
def logC (n : ℕ) : Cnt ℕ := logAux n 0 1 n

lemma clogAux_val : ∀ (f k n : ℕ), k ≤ Nat.clog 2 n → Nat.clog 2 n ≤ k + f →
    (clogAux f k (2 ^ k) n).val = Nat.clog 2 n
  | 0, k, n, h1, h2 => by simp only [clogAux, val_pure]; omega
  | f + 1, k, n, h1, h2 => by
    by_cases hc : 2 ^ k < n
    · have hk : k < Nat.clog 2 n := (Nat.lt_clog_iff_pow_lt (by norm_num)).2 hc
      have e : 2 ^ k + 2 ^ k = 2 ^ (k + 1) := by rw [pow_succ]; ring
      simp only [clogAux, val_bind, Gen.ltC_val, hc, decide_true, if_true, addN_val, e]
      exact clogAux_val f (k + 1) n (by omega) (by omega)
    · have hk : Nat.clog 2 n ≤ k := (Nat.clog_le_iff_le_pow (by norm_num)).2 (by omega)
      simp only [clogAux, val_bind, Gen.ltC_val, hc, decide_false, Bool.false_eq_true, if_false,
        val_pure]
      omega

lemma clog_le_self (n : ℕ) : Nat.clog 2 n ≤ n :=
  Nat.clog_le_of_le_pow Nat.lt_two_pow_self.le

/-- **The counted ceiling logarithm computes `⌈log₂ n⌉`.** -/
@[simp] lemma clogC_val (n : ℕ) : (clogC n).val = Nat.clog 2 n :=
  clogAux_val n 0 n (Nat.zero_le _) (by have := clog_le_self n; omega)

lemma logAux_val : ∀ (f k n : ℕ), k ≤ Nat.log 2 n → Nat.log 2 n ≤ k + f →
    (logAux f k (2 ^ k) n).val = Nat.log 2 n
  | 0, k, n, h1, h2 => by simp only [logAux, val_pure]; omega
  | f + 1, k, n, h1, h2 => by
    have e : 2 ^ k + 2 ^ k = 2 ^ (k + 1) := by rw [pow_succ]; ring
    by_cases hc : n < 2 ^ (k + 1)
    · have hk : Nat.log 2 n ≤ k := by
        rcases Nat.eq_zero_or_pos n with hn | hn
        · subst hn; simp
        · have := Nat.log_lt_of_lt_pow (b := 2) (by omega) hc; omega
      simp only [logAux, val_bind, addN_val, e, Gen.ltC_val, hc, decide_true, if_true, val_pure]
      omega
    · have hk : k + 1 ≤ Nat.log 2 n := Nat.le_log_of_pow_le (by norm_num) (by omega)
      simp only [logAux, val_bind, addN_val, e, Gen.ltC_val, hc, decide_false,
        Bool.false_eq_true, if_false]
      exact logAux_val f (k + 1) n hk (by omega)

/-- **The counted floor logarithm computes `⌊log₂ n⌋`.** -/
@[simp] lemma logC_val (n : ℕ) : (logC n).val = Nat.log 2 n :=
  logAux_val n 0 n (Nat.zero_le _) (by have := Nat.log_le_self 2 n; omega)

/-! ### The public scalars of the input and the precision -/

/-- **The counted number of data qubits** `q(N) = max(4095, ⌈log₂ N⌉)`. -/
def qOfC (N : ℕ) : Cnt ℕ := do
  let c ← clogC N
  let b ← Gen.ltC 4095 c
  pure (if b then c else 4095)

/-- **The counted `q(N)` is `qOf N`.** -/
@[simp] lemma qOfC_val (N : ℕ) : (qOfC N).val = qOf N := by
  simp only [qOfC, val_bind, clogC_val, Gen.ltC_val, val_pure, qOf]
  by_cases h : 4095 < Nat.clog 2 N
  · simp only [h, decide_true, if_true]; omega
  · simp only [h, decide_false, Bool.false_eq_true, if_false]; omega

/-- **The counted index width** `k(p) = ⌈log₂ (p + 3)⌉ − 1`. -/
def kOfC (p : ℕ) : Cnt ℕ := do
  let n ← addN p 3
  let c ← clogC n
  Gen.subC c 1

/-- **The counted `k(p)` is `kOf p`.** -/
@[simp] lemma kOfC_val (p : ℕ) : (kOfC p).val = kOf p := by
  simp [kOfC, kOf]

/-! ### The dimensions of the recursion (Section 5.3) -/

/-- **The counted leaf exponent** `bexp l = ⌈log₂ (l + 1)^5⌉`. -/
def bexpC (l : ℕ) : Cnt ℕ := do
  let n ← addN l 1
  let n2 ← Gen.mulC n n
  let n4 ← Gen.mulC n2 n2
  let n5 ← Gen.mulC n4 n
  clogC n5

/-- **The counted leaf exponent is `bexp l`.** -/
@[simp] lemma bexpC_val (l : ℕ) : (bexpC l).val = bexp l := by
  simp only [bexpC, val_bind, addN_val, Gen.mulC_val, clogC_val, bexp]
  congr 1; ring

/-- **The counted split total** `L = ⌊49 l / 100⌋`. -/
def LLC (l : ℕ) : Cnt ℕ := do
  let a ← Gen.mulC 49 l
  Gen.divC a 100

/-- **The counted split total is `LL l`.** -/
@[simp] lemma LLC_val (l : ℕ) : (LLC l).val = LL l := by simp [LLC, LL]

/-- **The counted depth** `k = ⌊log₂ (1 + L/36)⌋`. -/
def kkC (l : ℕ) : Cnt ℕ := do
  let L ← LLC l
  let a ← Gen.divC L 36
  let b ← addN 1 a
  logC b

/-- **The counted depth is `kk l`.** -/
@[simp] lemma kkC_val (l : ℕ) : (kkC l).val = kk l := by simp [kkC, kk]

/-- **The counted split prefix** `pre l j = ⌊L (2^j − 1)/(2^k − 1)⌋`. -/
def preC (l j : ℕ) : Cnt ℕ := do
  let L ← LLC l
  let k ← kkC l
  let pj ← Gen.pow2C j
  let a ← Gen.subC pj 1
  let pk ← Gen.pow2C k
  let b ← Gen.subC pk 1
  let c ← Gen.mulC L a
  Gen.divC c b

@[simp] lemma preC_val (l j : ℕ) : (preC l j).val = pre l j := by
  simp [preC, pre, Gen.pow2C_val]

/-- **The counted split exponent** `u_j = log₂ D_j`. -/
def uuC (l j : ℕ) : Cnt ℕ := do
  let k ← kkC l
  let c ← Gen.ltC j k
  if c then do
    let j1 ← addN j 1
    let a ← preC l j1
    let b ← preC l j
    Gen.subC a b
  else do
    let L ← LLC l
    let bx ← bexpC l
    let d ← Gen.subC l L
    Gen.subC d bx

/-- **The counted split exponent is `uu l j`.** -/
@[simp] lemma uuC_val (l j : ℕ) : (uuC l j).val = uu l j := by
  by_cases h : j < kk l
  · simp [uuC, uu, h]
  · simp [uuC, uu, h]

/-- **The counted colour exponent** `f(u) = 8 + ⌈9u/14⌉`. -/
def ffC (u : ℕ) : Cnt ℕ := do
  let a ← Gen.mulC 9 u
  let b ← addN a 13
  let c ← Gen.divC b 14
  addN 8 c

/-- **The counted colour exponent is `ff u`.** -/
@[simp] lemma ffC_val (u : ℕ) : (ffC u).val = ff u := by simp [ffC, ff]

/-- **The counted colour bits** `log s_j` at height `h + 1` (`hcL l h = cbS l h`). -/
def cbC (l h : ℕ) : Cnt ℕ := do
  let k ← kkC l
  let j ← Gen.subC k h
  let u ← uuC l j
  ffC u

/-- **The counted colour bits are `cbS l h`.** -/
@[simp] lemma cbC_val (l h : ℕ) : (cbC l h).val = cbS l h := by simp [cbC, cbS]

lemma cbC_val' (l h : ℕ) : (cbC l h).val = hcL l h := cbC_val l h

/-- **The counted intra-group bits** `u_j − log s_j` at height `h + 1` (`jcL`). -/
def jcC (l h : ℕ) : Cnt ℕ := do
  let k ← kkC l
  let j ← Gen.subC k h
  let u ← uuC l j
  let f ← ffC u
  Gen.subC u f

/-- **The counted intra-group bits are `jcL l h`.** -/
@[simp] lemma jcC_val (l h : ℕ) : (jcC l h).val = jcL l h := by simp [jcC, jcL]

/-! ### Exponents and widths of the compiler (Eq. (246)) -/

/-- **The counted word exponent** `EW = 8 (l + 1)²`. -/
def EWC (l : ℕ) : Cnt ℕ := do
  let n ← addN l 1
  let s ← Gen.mulC n n
  Gen.mulC 8 s

/-- **The counted word exponent is `EW l`.** -/
@[simp] lemma EWC_val (l : ℕ) : (EWC l).val = EW l := by simp [EWC, EW, sq]

/-- **The counted exponent of the targets at height `h`**: `Et = E_r + 2 EW (k + 1 − h)`. -/
def EtC (l Er h : ℕ) : Cnt ℕ := do
  let w ← EWC l
  let k ← kkC l
  let k1 ← addN k 1
  let d ← Gen.subC k1 h
  let a ← Gen.mulC 2 w
  let b ← Gen.mulC a d
  addN Er b

/-- **The counted target exponent is `Et l E_r h`.** -/
@[simp] lemma EtC_val (l Er h : ℕ) : (EtC l Er h).val = Et l Er h := by simp [EtC, Et]

/-- The dimension exponent at height `h`: `log₂ b + ∑_{i<h} log₂ R_i`. -/
def dimE (l : ℕ) : ℕ → ℕ
  | 0 => bexp l
  | h + 1 => uu l (kk l - h) + dimE l h

/-- **The dimensions are powers of two**: `dim h = 2^{dimE h}`. -/
lemma dim_shp_pow (l : ℕ) : ∀ h, (shp l).dim h = 2 ^ dimE l h
  | 0 => rfl
  | h + 1 => by
    rw [Sec5.Shape.dim, dim_shp_pow l h, dimE, pow_add]
    rfl

lemma clog_dim (l h : ℕ) : Nat.clog 2 ((shp l).dim h) = dimE l h := by
  rw [dim_shp_pow, Nat.clog_pow 2 _ (by norm_num)]

lemma clog_two_dim (l h : ℕ) : Nat.clog 2 (2 * (shp l).dim h) = dimE l h + 1 := by
  rw [dim_shp_pow, ← pow_succ', Nat.clog_pow 2 _ (by norm_num)]

/-- **The counted dimension exponent** `dimE l h = ⌈log₂ dim h⌉`. -/
def dimEC (l : ℕ) : ℕ → Cnt ℕ
  | 0 => bexpC l
  | h + 1 => do
    let d ← dimEC l h
    let k ← kkC l
    let j ← Gen.subC k h
    let u ← uuC l j
    addN u d

/-- **The counted dimension exponent is `dimE l h`.** -/
@[simp] lemma dimEC_val (l : ℕ) : ∀ h, (dimEC l h).val = dimE l h
  | 0 => bexpC_val l
  | h + 1 => by simp [dimEC, dimE, dimEC_val l h]

/-- **The counted target width** `tgtW = aI + 2 EW + 2 ⌈log₂ dim (h + 1)⌉ + 6`. -/
def tgtWC (l h : ℕ) : Cnt ℕ := do
  let jc ← jcC l h
  let a ← addN jc 2
  let w ← EWC l
  let h1 ← addN h 1
  let z ← dimEC l h1
  let w2 ← Gen.mulC 2 w
  let z2 ← Gen.mulC 2 z
  let s1 ← addN a w2
  let s2 ← addN s1 z2
  addN s2 6

/-- **The counted target width is `tgtW l h`.** -/
@[simp] lemma tgtWC_val (l h : ℕ) : (tgtWC l h).val = tgtW l h := by
  simp [tgtWC, tgtW, aI, clog_dim]

/-- **The counted width of the targets** `wT = Et (h + 1) + 1 + tgtW h`. -/
def wTC (l Er h : ℕ) : Cnt ℕ := do
  let h1 ← addN h 1
  let t ← EtC l Er h1
  let g ← tgtWC l h
  let a ← addN t 1
  addN a g

/-- **The counted width of the targets is `wT l E_r h`.** -/
@[simp] lemma wTC_val (l Er h : ℕ) : (wTC l Er h).val = wT l Er h := by simp [wTC, wT]

/-- **The counted exponent step of the actual blocks** (Eq. (246)). -/
def eStepC (l h e : ℕ) : Cnt ℕ := do
  let W ← EWC l
  let cb ← cbC l h
  let jc ← jcC l h
  let pw ← Gen.pow2C cb
  let j1 ← addN jc 1
  let s ← addN e j1
  let s3 ← Gen.mulC 3 s
  let s4 ← addN s3 1
  let m ← Gen.mulC pw s4
  let m4 ← addN m 4
  let W2 ← Gen.mulC 2 W
  addN W2 m4

/-- **The counted exponent step is `eStep l h e`.** -/
@[simp] lemma eStepC_val (l h e : ℕ) : (eStepC l h e).val = eStep l h e := by
  simp [eStepC, eStep, Gen.pow2C_val]

lemma max_eq_ite (w x : ℕ) : (if w < x then x else w) = max w x := by
  by_cases h : w < x
  · rw [if_pos h]; omega
  · rw [if_neg h]; omega

/-- A counted maximum: one comparison. -/
def maxC (a b : ℕ) : Cnt ℕ := do
  let c ← Gen.ltC a b
  pure (if c then b else a)

@[simp] lemma maxC_val (a b : ℕ) : (maxC a b).val = max a b := by
  simp only [maxC, val_bind, Gen.ltC_val, val_pure, decide_eq_true_eq, max_eq_ite]

@[simp] lemma maxC_cost (a b : ℕ) : (maxC a b).cost = cN a b := by
  simp [maxC]

/-- The arithmetic of the width step:
`2W + (2^{cb} (3 max(w, e + jc + 1) + 3 (z + 1) + 17) + 11) + 4 + 2z`, counted. -/
def wTailC (W cb jc z e w : ℕ) : Cnt ℕ := do
  let pw ← Gen.pow2C cb
  let j1 ← addN jc 1
  let x ← addN e j1
  let m ← maxC w x
  let m3 ← Gen.mulC 3 m
  let z1 ← addN z 1
  let z3 ← Gen.mulC 3 z1
  let s1 ← addN m3 z3
  let s2 ← addN s1 17
  let t ← Gen.mulC pw s2
  let t1 ← addN t 11
  let W2 ← Gen.mulC 2 W
  let a1 ← addN W2 t1
  let a2 ← addN a1 4
  let z2 ← Gen.mulC 2 z
  addN a2 z2

lemma wTailC_val (W cb jc z e w : ℕ) : (wTailC W cb jc z e w).val =
    2 * W + (2 ^ cb * (3 * max w (e + (jc + 1)) + 3 * (z + 1) + 17) + 11) + 4 + 2 * z := by
  simp [wTailC, Gen.pow2C_val]

/-- **The counted width step of the actual blocks** (Eq. (246)). -/
def wStepC (l h e w : ℕ) : Cnt ℕ := do
  let W ← EWC l
  let cb ← cbC l h
  let jc ← jcC l h
  let h1 ← addN h 1
  let z ← dimEC l h1
  wTailC W cb jc z e w

/-- **The counted width step is `wStep l h e w`.** -/
@[simp] lemma wStepC_val (l h e w : ℕ) : (wStepC l h e w).val = wStep l h e w := by
  simp only [wStepC, val_bind, EWC_val, cbC_val, jcC_val, addN_val, dimEC_val, wTailC_val, wStep,
    clog_dim, clog_two_dim]

/-! ### The grid exponent (Eq. (132)) -/

/-- `(∑_{j<n} u_j, ∑_{j<n} f(u_j))`, counted. -/
def sumUFC (l : ℕ) : ℕ → Cnt (ℕ × ℕ)
  | 0 => pure (0, 0)
  | n + 1 => do
    let s ← sumUFC l n
    let u ← uuC l n
    let f ← ffC u
    let a ← addN s.1 u
    let b ← addN s.2 f
    pure (a, b)

@[simp] lemma sumUFC_val (l : ℕ) : ∀ n, (sumUFC l n).val = (sumU l n, sumF l n)
  | 0 => by simp [sumUFC, sumU, sumF]
  | n + 1 => by
    simp [sumUFC, sumUFC_val l n, sumU, sumF, Finset.sum_range_succ]

/-- The exponent `y` of `X² = 2^{−y}`, `X = λ_{k+1}/(64 √b)` the grid window. -/
def gY (l : ℕ) : ℕ := bexp l + 32 + 2 * sumF l (kk l + 1) - (sumU l (kk l + 1) + 4 * (kk l + 1))

/-- The grid exponent `⌈y/2⌉`. -/
def gG (l : ℕ) : ℕ := (gY l + 1) / 2

/-- **The counted grid exponent** (Eq. (132)): `⌈y/2⌉` with
`y = log₂ b + 32 + 2 ∑ f(u_j) − ∑ u_j − 4 (k + 1)`. -/
def gridC (l : ℕ) : Cnt ℕ := do
  let k ← kkC l
  let J ← addN k 1
  let s ← sumUFC l J
  let b ← bexpC l
  let f2 ← Gen.mulC 2 s.2
  let a1 ← addN b 32
  let a ← addN a1 f2
  let J4 ← Gen.mulC 4 J
  let c ← addN s.1 J4
  let y ← Gen.subC a c
  let y1 ← addN y 1
  Gen.divC y1 2

lemma gridC_val' (l : ℕ) : (gridC l).val = gG l := by
  simp [gridC, gG, gY]

/-- `u + 4 ≤ 2 f(u)`. -/
lemma uu_add_le_ff (u : ℕ) : u + 4 ≤ 2 * ff u := by unfold ff; omega

lemma sumU_add_le (l : ℕ) : ∀ j, sumU l j + 4 * j ≤ 2 * sumF l j
  | 0 => by simp [sumU, sumF]
  | j + 1 => by
    have ih := sumU_add_le l j
    have := uu_add_le_ff (uu l j)
    simp only [sumU, sumF, Finset.sum_range_succ] at ih ⊢
    omega

/-- `λ_j² = 2^{4 j + Σ u_i} / 2^{20 + 2 Σ f(u_i)}`. -/
lemma lam_sq_pow (u : ℕ → ℕ) : ∀ j, Depth.lam u j ^ 2 =
    (2 : ℝ) ^ (4 * j + ∑ i ∈ Finset.range j, u i) /
      2 ^ (20 + 2 * ∑ i ∈ Finset.range j, ff (u i))
  | 0 => by simp [Depth.lam]; norm_num
  | j + 1 => by
    have ih := lam_sq_pow u j
    have hs := Depth.sg_sq u j
    have hs0 := Depth.sg_pos u j
    show (4 / Depth.sg u j * Depth.lam u j) ^ 2 = _
    rw [mul_pow, div_pow, ih, hs, Finset.sum_range_succ, Finset.sum_range_succ]
    rw [show 4 * (j + 1) + (∑ i ∈ Finset.range j, u i + u j) =
        (4 * j + ∑ i ∈ Finset.range j, u i) + u j + 4 by ring,
      show 20 + 2 * (∑ i ∈ Finset.range j, ff (u i) + ff (u j)) =
        (20 + 2 * ∑ i ∈ Finset.range j, ff (u i)) + 2 * ff (u j) by ring]
    simp only [pow_add]
    field_simp
    norm_num

/-- **The square of the grid window**: `X² · 2^y = 1`. -/
lemma gridX_sq (l : ℕ) : gridX l ^ 2 * 2 ^ gY l = 1 := by
  have hb : (((shp l).b : ℕ) : ℝ) = 2 ^ bexp l := by simp [shp]
  have hsq : Real.sqrt (((shp l).b : ℕ) : ℝ) ^ 2 = 2 ^ bexp l := by
    rw [Real.sq_sqrt (by positivity), hb]
  have key : 4 * (kk l + 1) + sumU l (kk l + 1) + gY l = bexp l + 32 + 2 * sumF l (kk l + 1) := by
    have := sumU_add_le l (kk l + 1)
    unfold gY
    omega
  unfold gridX lamS
  rw [Nat.sub_zero, div_pow, mul_pow, hsq, lam_sq_pow]
  have e1 : ((64 : ℝ)) ^ 2 = 2 ^ 12 := by norm_num
  rw [e1]
  have h2 : (2 : ℝ) ^ (4 * (kk l + 1) + ∑ i ∈ Finset.range (kk l + 1), uu l i) * 2 ^ gY l =
      2 ^ (bexp l + 32 + 2 * sumF l (kk l + 1)) := by
    rw [← pow_add]; exact congrArg _ key
  have e3 : 20 + 2 * ∑ i ∈ Finset.range (kk l + 1), ff (uu l i) + (12 + bexp l) =
      bexp l + 32 + 2 * sumF l (kk l + 1) := by
    unfold sumF; ring
  have h3 : (2 : ℝ) ^ (20 + 2 * ∑ i ∈ Finset.range (kk l + 1), ff (uu l i)) *
      (2 ^ 12 * 2 ^ bexp l) =
      2 ^ (bexp l + 32 + 2 * sumF l (kk l + 1)) := by
    rw [← pow_add, ← pow_add, e3]
  rw [div_div, div_mul_eq_mul_div, h2, h3, div_self (by positivity)]

lemma gG_bounds (l : ℕ) : gY l ≤ 2 * gG l ∧ 2 * gG l < gY l + 2 := by
  unfold gG; omega

/-- **The computed grid exponent lies in the window** `X/2 < 2^{−g} ≤ X` of Eq. (132). -/
lemma gG_spec (l : ℕ) :
    gridX l / 2 < (2⁻¹ : ℝ) ^ gG l ∧ (2⁻¹ : ℝ) ^ gG l ≤ gridX l := by
  have hX := gridX_pos l
  have hsq := gridX_sq l
  obtain ⟨hb1, hb2⟩ := gG_bounds l
  have hX2 : gridX l ^ 2 = (2⁻¹ : ℝ) ^ gY l := by
    rw [inv_pow]
    exact eq_inv_of_mul_eq_one_left hsq
  have hg2 : ((2⁻¹ : ℝ) ^ gG l) ^ 2 = (2⁻¹ : ℝ) ^ (2 * gG l) := by
    rw [← pow_mul, mul_comm]
  constructor
  · refine (pow_lt_pow_iff_left₀ (by positivity) (by positivity) (two_ne_zero)).1 ?_
    rw [hg2, div_pow, hX2]
    have e : (2⁻¹ : ℝ) ^ gY l / 2 ^ 2 = 2⁻¹ ^ (gY l + 2) := by
      rw [pow_add]; norm_num; ring
    rw [e]
    exact pow_lt_pow_right_of_lt_one₀ (by norm_num) (by norm_num) hb2
  · refine (pow_le_pow_iff_left₀ (by positivity) hX.le (two_ne_zero)).1 ?_
    rw [hg2, hX2]
    exact pow_le_pow_of_le_one (by norm_num) (by norm_num) hb1

/-- **Uniqueness of the grid exponent**: at most one power `2^{−g}` lies in a window
`(X/2, X]`. -/
lemma grid_unique {X : ℝ} {g g' : ℕ} (h1 : X / 2 < (2⁻¹ : ℝ) ^ g)
    (h2 : (2⁻¹ : ℝ) ^ g ≤ X)
    (h1' : X / 2 < (2⁻¹ : ℝ) ^ g') (h2' : (2⁻¹ : ℝ) ^ g' ≤ X) : g = g' := by
  have key : ∀ a b : ℕ, a < b → X / 2 < (2⁻¹ : ℝ) ^ b →
      (2⁻¹ : ℝ) ^ a ≤ X → False := by
    intro a b hab hb ha
    have h3 : (2⁻¹ : ℝ) ^ b ≤ 2⁻¹ ^ (a + 1) :=
      pow_le_pow_of_le_one (by norm_num) (by norm_num) hab
    have h4 : (2⁻¹ : ℝ) ^ (a + 1) = 2⁻¹ ^ a / 2 := by rw [pow_succ]; ring
    linarith
  rcases lt_trichotomy g g' with h | h | h
  · exact (key g g' h h1' h2).elim
  · exact h
  · exact (key g' g h h1 h2').elim

/-- **The grid exponent of the schedule is the computed one.** -/
theorem gridExp_eq (l : ℕ) : gridExp l = gG l :=
  grid_unique (grid_spec l).1 (grid_spec l).2 (gG_spec l).1 (gG_spec l).2

/-- **The counted grid exponent is the grid exponent** `gridExp l` of Eq. (132). -/
@[simp] theorem gridC_val (l : ℕ) : (gridC l).val = gridExp l := by
  rw [gridC_val', gridExp_eq]

/-! ### The exponents and widths of the actual blocks -/

/-- **The counted exponents of the actual blocks**: `eB 0 = G`, `eB (h + 1) = eStep (eB h)`. -/
def eBC (l : ℕ) : ℕ → Cnt ℕ
  | 0 => gridC l
  | h + 1 => do
    let e ← eBC l h
    eStepC l h e

/-- **The counted block exponent is `eB l h`.** -/
@[simp] lemma eBC_val (l : ℕ) : ∀ h, (eBC l h).val = eB l h
  | 0 => gridC_val l
  | h + 1 => by simp [eBC, eBC_val l h, eB]

/-- **The counted exponents and widths of the actual blocks**, together. -/
def ewBC (l Er : ℕ) : ℕ → Cnt (ℕ × ℕ)
  | 0 => do
    let g ← gridC l
    let t ← wTC l Er 0
    let s ← addN t g
    let w ← addN s 1
    pure (g, w)
  | h + 1 => do
    let p ← ewBC l Er h
    let e' ← eStepC l h p.1
    let w' ← wStepC l h p.1 p.2
    pure (e', w')

/-- **The counted block exponent and width are `(eB l h, wB l E_r h)`.** -/
@[simp] lemma ewBC_val (l Er : ℕ) : ∀ h, (ewBC l Er h).val = (eB l h, wB l Er h)
  | 0 => by simp [ewBC, eB, wB]
  | h + 1 => by simp [ewBC, ewBC_val l Er h, eB, wB]

/-- **The counted width of the actual blocks** `wB`. -/
def wBC (l Er h : ℕ) : Cnt ℕ := do
  let p ← ewBC l Er h
  pure p.2

/-- **The counted block width is `wB l E_r h`.** -/
@[simp] lemma wBC_val (l Er h : ℕ) : (wBC l Er h).val = wB l Er h := by simp [wBC]

/-- **The counted exponent of the initial target** `E₀ = 2p + 23 + S`. -/
def E0C (p S : ℕ) : Cnt ℕ := do
  let a ← Gen.mulC 2 p
  let b ← addN a 23
  addN b S

/-- **The counted initial exponent is `E0 p S`.** -/
@[simp] lemma E0C_val (p S : ℕ) : (E0C p S).val = E0 p S := by simp [E0C, E0]

/-- **The counted root exponent** `E_r = max(E₀, eB (k + 1))`. -/
def ErC (l p S : ℕ) : Cnt ℕ := do
  let a ← E0C p S
  let k ← kkC l
  let k1 ← addN k 1
  let b ← eBC l k1
  let c ← Gen.ltC a b
  pure (if c then b else a)

/-- **The counted root exponent is `Er l p S`.** -/
@[simp] lemma ErC_val (l p S : ℕ) : (ErC l p S).val = Er l p S := by
  simp only [ErC, val_bind, E0C_val, kkC_val, addN_val, eBC_val, Gen.ltC_val, val_pure,
    decide_eq_true_eq, max_eq_ite, Er]

/-! ### Sizes of the public scalars -/

lemma LL_le_self (l : ℕ) : LL l ≤ l := by have := LL_le l; omega

lemma kk_le_self (l : ℕ) : kk l ≤ l := by
  have h := Nat.log_lt_self 2 (show 1 + LL l / 36 ≠ 0 by omega)
  have := LL_le_self l
  unfold kk
  omega

lemma pre_le_LL {l j : ℕ} (hj : j ≤ kk l) : pre l j ≤ LL l := by
  unfold pre
  rcases Nat.eq_zero_or_pos (2 ^ kk l - 1) with h0 | hpos
  · rw [h0, Nat.div_zero]; exact Nat.zero_le _
  · apply Nat.div_le_of_le_mul
    have : 2 ^ j ≤ 2 ^ kk l := Nat.pow_le_pow_right (by norm_num) hj
    calc LL l * (2 ^ j - 1) ≤ LL l * (2 ^ kk l - 1) := Nat.mul_le_mul_left _ (by omega)
      _ = (2 ^ kk l - 1) * LL l := Nat.mul_comm _ _

lemma uu_le_self (l j : ℕ) : uu l j ≤ l := by
  unfold uu
  split_ifs with h
  · have := pre_le_LL (l := l) (j := j + 1) (by omega)
    have := LL_le_self l
    omega
  · omega

lemma ff_le_add (u : ℕ) : ff u ≤ u + 9 := by unfold ff; omega

lemma succ_le_two_pow (l : ℕ) : l + 1 ≤ 2 ^ l := Nat.lt_two_pow_self

lemma bexp_le (l : ℕ) : bexp l ≤ 5 * l := by
  unfold bexp
  apply Nat.clog_le_of_le_pow
  calc (l + 1) ^ 5 ≤ (2 ^ l) ^ 5 := Nat.pow_le_pow_left (succ_le_two_pow l) 5
    _ = 2 ^ (5 * l) := by rw [← pow_mul, mul_comm]

lemma cbS_le (l h : ℕ) : cbS l h ≤ l + 9 := by
  have := ff_le_add (uu l (kk l - h)); have := uu_le_self l (kk l - h)
  unfold cbS; omega

lemma jcL_le (l h : ℕ) : jcL l h ≤ l := by
  have := uu_le_self l (kk l - h); unfold jcL; omega

lemma dimE_le (l : ℕ) : ∀ h, dimE l h ≤ 5 * l + h * l
  | 0 => by simp only [dimE]; have := bexp_le l; omega
  | h + 1 => by
    have := dimE_le l h; have := uu_le_self l (kk l - h)
    simp only [dimE]
    rw [Nat.add_mul, one_mul]; omega

lemma sumU_le (l : ℕ) : ∀ n, sumU l n ≤ n * l
  | 0 => by simp [sumU]
  | n + 1 => by
    have ih := sumU_le l n; have := uu_le_self l n
    simp only [sumU, Finset.sum_range_succ] at ih ⊢
    rw [Nat.add_mul, one_mul]; omega

lemma sumF_le (l : ℕ) : ∀ n, sumF l n ≤ n * (l + 9)
  | 0 => by simp [sumF]
  | n + 1 => by
    have ih := sumF_le l n
    have := ff_le_add (uu l n); have := uu_le_self l n
    simp only [sumF, Finset.sum_range_succ] at ih ⊢
    rw [Nat.add_mul, one_mul]; omega

lemma gG_le (l : ℕ) : gG l ≤ (l + 9) ^ 2 := by
  have h1 := sumF_le l (kk l + 1)
  have h2 := bexp_le l
  have h3 := kk_le_self l
  have h4 : (kk l + 1) * (l + 9) ≤ (l + 1) * (l + 9) := Nat.mul_le_mul_right _ (by omega)
  have h5 : gY l ≤ 5 * l + 32 + 2 * ((l + 1) * (l + 9)) := by unfold gY; omega
  have e : (l + 9) ^ 2 = (l + 1) * (l + 9) + 8 * (l + 9) := by ring
  have h6 : gY l + 1 ≤ 2 * (l + 9) ^ 2 := by omega
  unfold gG
  exact Nat.div_le_of_le_mul (by linarith)

/-! ### Cost of the counted logarithms -/

lemma clogAux_cost_le {n Z : ℕ} (hn : n < 2 ^ Z) : ∀ (f k : ℕ), k ≤ Nat.clog 2 n →
    (clogAux f k (2 ^ k) n).cost ≤ (Nat.clog 2 n + 1 - k) * (3 * cB (Z + 1))
  | 0, k, _ => by simp [clogAux]
  | f + 1, k, hk => by
    have hc : Nat.clog 2 n ≤ Z := Nat.clog_le_of_le_pow hn.le
    have hpk : 2 ^ k ≤ 2 ^ Z := Nat.pow_le_pow_right (by norm_num) (by omega)
    have hZ : 2 ^ Z < 2 ^ (Z + 1) := Nat.pow_lt_pow_right (by norm_num) (by omega)
    have c1 : cN (2 ^ k) n ≤ cB (Z + 1) := cN_le_cB (by omega) (by omega)
    by_cases h : 2 ^ k < n
    · have hk' : k < Nat.clog 2 n := (Nat.lt_clog_iff_pow_lt (by norm_num)).2 h
      have e : 2 ^ k + 2 ^ k = 2 ^ (k + 1) := by rw [pow_succ]; ring
      have c2 : cN (2 ^ k) (2 ^ k) ≤ cB (Z + 1) := cN_le_cB (by omega) (by omega)
      have hkZ : k < 2 ^ (Z + 1) := lt_of_lt_of_le (Nat.lt_two_pow_self) (by
        have := Nat.pow_le_pow_right (show 0 < 2 by norm_num) (show k ≤ Z + 1 by omega)
        exact this)
      have c3 : cN k 1 ≤ cB (Z + 1) := cN_le_cB hkZ (by
        have := Nat.one_lt_two_pow (show Z + 1 ≠ 0 by omega); omega)
      have ih := clogAux_cost_le hn f (k + 1) hk'
      simp only [clogAux, cost_bind, Gen.ltC_cost, Gen.ltC_val, h, decide_true, if_true,
        addN_cost, addN_val, e]
      have e2 : Nat.clog 2 n + 1 - k = (Nat.clog 2 n + 1 - (k + 1)) + 1 := by omega
      rw [e2, add_mul]
      omega
    · simp only [clogAux, cost_bind, Gen.ltC_cost, Gen.ltC_val, h, decide_false,
        Bool.false_eq_true, if_false, cost_pure, add_zero]
      have e2 : Nat.clog 2 n + 1 - k = (Nat.clog 2 n - k) + 1 := by omega
      rw [e2, add_mul]
      omega

/-- **The cost of the counted ceiling logarithm** of `n < 2^Z`: at most `3 (Z + 1) cB(Z + 1)`. -/
lemma clogC_cost_le {n Z : ℕ} (hn : n < 2 ^ Z) :
    (clogC n).cost ≤ (Z + 1) * (3 * cB (Z + 1)) := by
  have h := clogAux_cost_le hn n 0 (Nat.zero_le _)
  have hc : Nat.clog 2 n ≤ Z := Nat.clog_le_of_le_pow hn.le
  unfold clogC
  refine h.trans (Nat.mul_le_mul_right _ (by omega))

lemma logAux_cost_le {n Z : ℕ} (hn : n < 2 ^ Z) : ∀ (f k : ℕ), k ≤ Nat.log 2 n →
    (logAux f k (2 ^ k) n).cost ≤ (Nat.log 2 n + 1 - k) * (3 * cB (Z + 2))
  | 0, k, _ => by simp [logAux]
  | f + 1, k, hk => by
    have hpk : 2 ^ k ≤ 2 ^ Z := by
      rcases Nat.eq_zero_or_pos n with h0 | hpos
      · subst h0; simp at hk; subst hk; exact Nat.one_le_two_pow
      · exact (Nat.pow_le_pow_right (by norm_num) hk).trans
          ((Nat.pow_log_le_self 2 (by omega)).trans hn.le)
    have e : 2 ^ k + 2 ^ k = 2 ^ (k + 1) := by rw [pow_succ]; ring
    have hZ1 : 2 ^ Z < 2 ^ (Z + 2) := Nat.pow_lt_pow_right (by norm_num) (by omega)
    have hZ2 : 2 ^ (k + 1) < 2 ^ (Z + 2) := Nat.pow_lt_pow_right (by norm_num) (by
      have := (Nat.pow_le_pow_iff_right (show 1 < 2 by norm_num)).1 hpk; omega)
    have c1 : cN (2 ^ k) (2 ^ k) ≤ cB (Z + 2) := cN_le_cB (by omega) (by omega)
    have c2 : cN n (2 ^ (k + 1)) ≤ cB (Z + 2) := cN_le_cB (by omega) hZ2
    by_cases h : n < 2 ^ (k + 1)
    · simp only [logAux, cost_bind, addN_cost, addN_val, e, Gen.ltC_cost, Gen.ltC_val, h,
        decide_true, if_true, cost_pure, add_zero]
      have e2 : Nat.log 2 n + 1 - k = (Nat.log 2 n - k) + 1 := by omega
      rw [e2, add_mul]
      omega
    · have hk' : k + 1 ≤ Nat.log 2 n := Nat.le_log_of_pow_le (by norm_num) (by omega)
      have hkZ : k < 2 ^ (Z + 2) := lt_of_lt_of_le (Nat.lt_two_pow_self) (by
        have := (Nat.pow_le_pow_iff_right (show 1 < 2 by norm_num)).1 hpk
        exact Nat.pow_le_pow_right (by norm_num) (by omega))
      have c3 : cN k 1 ≤ cB (Z + 2) := cN_le_cB hkZ (by
        have := Nat.one_lt_two_pow (show Z + 2 ≠ 0 by omega); omega)
      have ih := logAux_cost_le hn f (k + 1) hk'
      simp only [logAux, cost_bind, addN_cost, addN_val, e, Gen.ltC_cost, Gen.ltC_val, h,
        decide_false, Bool.false_eq_true, if_false]
      have e2 : Nat.log 2 n + 1 - k = (Nat.log 2 n + 1 - (k + 1)) + 1 := by omega
      rw [e2, add_mul]
      omega

/-- **The cost of the counted floor logarithm** of `n < 2^Z`: at most `3 (Z + 1) cB(Z + 2)`. -/
lemma logC_cost_le {n Z : ℕ} (hn : n < 2 ^ Z) : (logC n).cost ≤ (Z + 1) * (3 * cB (Z + 2)) := by
  have h := logAux_cost_le hn n 0 (Nat.zero_le _)
  have hc : Nat.log 2 n ≤ Z := by
    rcases Nat.eq_zero_or_pos n with h0 | hpos
    · subst h0; simp
    · exact (Nat.log_lt_of_lt_pow (by omega) hn).le
  unfold logC
  refine h.trans (Nat.mul_le_mul_right _ (by omega))

/-! ### Cost of the public scalars -/

/-- **The cost of `q(N)`**: at most `3 (N + 2) cB(N + 13)`. -/
lemma qOfC_cost_le (N : ℕ) : (qOfC N).cost ≤ 3 * (N + 2) * cB (N + 13) := by
  have h1 := clogC_cost_le (Nat.lt_two_pow_self (n := N))
  have h1' : (N + 1) * (3 * cB (N + 1)) ≤ (N + 1) * (3 * cB (N + 13)) :=
    Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (cB_mono (by omega)))
  have hc : Nat.clog 2 N ≤ N := clog_le_self N
  have hN : N < 2 ^ (N + 13) := lt_of_lt_of_le Nat.lt_two_pow_self
    (Nat.pow_le_pow_right (by norm_num) (by omega))
  have h4 : 4095 < 2 ^ (N + 13) := by
    have : 2 ^ 12 ≤ 2 ^ (N + 13) := Nat.pow_le_pow_right (by norm_num) (by omega)
    omega
  have h2 : cN 4095 (Nat.clog 2 N) ≤ cB (N + 13) := cN_le_cB h4 (by omega)
  have e : 3 * (N + 2) * cB (N + 13) = (N + 1) * (3 * cB (N + 13)) + 3 * cB (N + 13) := by ring
  simp only [qOfC, cost_bind, clogC_val, Gen.ltC_cost, cost_pure, add_zero]
  omega

/-- **The cost of `k(p)`**: at most `3 (p + 6) cB(p + 4)`. -/
lemma kOfC_cost_le (p : ℕ) : (kOfC p).cost ≤ 3 * (p + 6) * cB (p + 4) := by
  have hp : p + 3 < 2 ^ (p + 3) := Nat.lt_two_pow_self
  have h1 := clogC_cost_le hp
  have hlt : 2 ^ (p + 3) < 2 ^ (p + 4) := Nat.pow_lt_pow_right (by norm_num) (by omega)
  have c1 : cN p 3 ≤ cB (p + 4) := cN_le_cB (by omega) (by
    have : 2 ^ 2 ≤ 2 ^ (p + 4) := Nat.pow_le_pow_right (by norm_num) (by omega)
    omega)
  have hc : Nat.clog 2 (p + 3) ≤ p + 3 := clog_le_self _
  have c3 : cN (Nat.clog 2 (p + 3)) 1 ≤ cB (p + 4) := cN_le_cB (by omega) (by omega)
  rw [show p + 3 + 1 = p + 4 by ring] at h1
  have e : 3 * (p + 6) * cB (p + 4) = (p + 4) * (3 * cB (p + 4)) + 6 * cB (p + 4) := by ring
  simp only [kOfC, cost_bind, addN_cost, addN_val, clogC_val, Gen.subC_cost]
  omega

/-- The bit bound of the public scalars of polynomial size in `l`. -/
def zS (l : ℕ) : ℕ := 6 * l + 64

/-- The charge bound of one operation on public scalars of polynomial size. -/
def cS (l : ℕ) : ℕ := cB (zS l + 2)

/-- The charge bound of a loop over the bits of such a scalar. -/
def wS (l : ℕ) : ℕ := (zS l + 2) * cS l

/-- The charge bound of a loop over the heights. -/
def vS (l : ℕ) : ℕ := (zS l + 2) * wS l

lemma pow5_lt (l : ℕ) : (l + 9) ^ 5 < 2 ^ zS l := by
  calc (l + 9) ^ 5 < (2 ^ (l + 9)) ^ 5 :=
        Nat.pow_lt_pow_left Nat.lt_two_pow_self (by norm_num)
    _ = 2 ^ (5 * l + 45) := by rw [← pow_mul]; ring_nf
    _ ≤ 2 ^ zS l := Nat.pow_le_pow_right (by norm_num) (by unfold zS; omega)

lemma lt_zS {l v : ℕ} (h : v ≤ (l + 9) ^ 5) : v < 2 ^ (zS l + 2) :=
  lt_of_lt_of_le (lt_of_le_of_lt h (pow5_lt l)) (Nat.pow_le_pow_right (by norm_num) (by omega))

lemma cN_le_cS {l a b : ℕ} (ha : a ≤ (l + 9) ^ 5) (hb : b ≤ (l + 9) ^ 5) : cN a b ≤ cS l :=
  cN_le_cB (lt_zS ha) (lt_zS hb)

lemma one_le_cS (l : ℕ) : 1 ≤ cS l := one_le_cB _

lemma cS_le_wS (l : ℕ) : cS l ≤ wS l := Nat.le_mul_of_pos_left _ (by omega)

lemma wS_le_vS (l : ℕ) : wS l ≤ vS l := Nat.le_mul_of_pos_left _ (by omega)

lemma le_pow5 {l v : ℕ} (h : v ≤ (l + 9) ^ 2) : v ≤ (l + 9) ^ 5 :=
  h.trans (Nat.pow_le_pow_right (by omega) (by norm_num))

lemma le_pow5' {l v : ℕ} (h : v ≤ l + 9) : v ≤ (l + 9) ^ 5 :=
  le_pow5 (h.trans (Nat.le_self_pow (by norm_num) _))

lemma lin_le_sq (l : ℕ) : 9 * (l + 9) ≤ (l + 9) ^ 2 := by
  rw [sq]; exact Nat.mul_le_mul_right _ (by omega)

lemma mul_le_sq {l a b : ℕ} (ha : a ≤ l + 9) (hb : b ≤ l + 9) : a * b ≤ (l + 9) ^ 2 := by
  rw [sq]; exact Nat.mul_le_mul ha hb

lemma const_le {l c : ℕ} (h : c ≤ 59049) : c ≤ (l + 9) ^ 5 :=
  h.trans (by
    calc 59049 = 9 ^ 5 := by norm_num
      _ ≤ (l + 9) ^ 5 := Nat.pow_le_pow_left (by omega) 5)

lemma lin_le {l a b : ℕ} (ha : a ≤ 6561) (hb : b ≤ 59049) : a * l + b ≤ (l + 9) ^ 5 := by
  have h4 : 6561 ≤ (l + 9) ^ 4 := by
    calc 6561 = 9 ^ 4 := by norm_num
      _ ≤ (l + 9) ^ 4 := Nat.pow_le_pow_left (by omega) 4
  have e : (l + 9) ^ 5 = (l + 9) ^ 4 * (l + 9) := by ring
  rw [e]
  have : a * l ≤ 6561 * l := Nat.mul_le_mul_right _ ha
  have h5 := Nat.mul_le_mul_right (l + 9) h4
  omega

/-- A loop over the bits of a scalar of polynomial size. -/
lemma loop_le_wS (l : ℕ) : (zS l + 1) * (3 * cB (zS l + 2)) ≤ 3 * wS l := by
  unfold wS cS
  rw [show (zS l + 1) * (3 * cB (zS l + 2)) = 3 * ((zS l + 1) * cB (zS l + 2)) by ring]
  exact Nat.mul_le_mul_left 3 (Nat.mul_le_mul_right _ (by omega))

lemma pow2C_le_wS {l j : ℕ} (hj : j ≤ l + 9) : (Gen.pow2C j).cost ≤ wS l := by
  refine (Gen.pow2C_cost_le j).trans ?_
  unfold wS cS zS
  exact Nat.mul_le_mul (by omega) (cB_mono (by omega))

/-- The cost of `L`: two operations. -/
lemma LLC_cost_le (l : ℕ) : (LLC l).cost ≤ 2 * cS l := by
  have c1 : cN 49 l ≤ cS l := cN_le_cS (const_le (by norm_num)) (le_pow5' (by omega))
  have c2 : cN (49 * l) 100 ≤ cS l :=
    cN_le_cS (by simpa using lin_le (l := l) (a := 49) (b := 0) (by norm_num) (by norm_num))
      (const_le (by norm_num))
  simp only [LLC, cost_bind, Gen.mulC_cost, Gen.mulC_val, Gen.divC_cost]
  omega

/-- **The cost of the leaf exponent.** -/
lemma bexpC_cost_le (l : ℕ) : (bexpC l).cost ≤ 7 * wS l := by
  have hl1 : l + 1 ≤ (l + 9) ^ 5 := le_pow5' (by omega)
  have hl2 : (l + 1) * (l + 1) ≤ (l + 9) ^ 5 := le_pow5 (mul_le_sq (by omega) (by omega))
  have hl4 : (l + 1) * (l + 1) * ((l + 1) * (l + 1)) ≤ (l + 9) ^ 5 := by
    have : (l + 1) * (l + 1) * ((l + 1) * (l + 1)) ≤ (l + 9) ^ 4 := by
      calc (l + 1) * (l + 1) * ((l + 1) * (l + 1)) = (l + 1) ^ 4 := by ring
        _ ≤ (l + 9) ^ 4 := Nat.pow_le_pow_left (by omega) 4
    exact this.trans (Nat.pow_le_pow_right (by omega) (by norm_num))
  have hl5 : (l + 1) * (l + 1) * ((l + 1) * (l + 1)) * (l + 1) ≤ (l + 9) ^ 5 := by
    calc (l + 1) * (l + 1) * ((l + 1) * (l + 1)) * (l + 1) = (l + 1) ^ 5 := by ring
      _ ≤ (l + 9) ^ 5 := Nat.pow_le_pow_left (by omega) 5
  have c1 : cN l 1 ≤ cS l := cN_le_cS (le_pow5' (by omega)) (le_pow5' (by omega))
  have c2 := cN_le_cS hl1 hl1
  have c3 := cN_le_cS hl2 hl2
  have c4 := cN_le_cS hl4 hl1
  have c5 := clogC_cost_le (lt_of_le_of_lt hl5 (pow5_lt l))
  have c6 := loop_le_wS l
  have c7 : (zS l + 1) * (3 * cB (zS l + 1)) ≤ (zS l + 1) * (3 * cB (zS l + 2)) :=
    Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (cB_mono (by omega)))
  have c8 := cS_le_wS l
  simp only [bexpC, cost_bind, addN_cost, addN_val, Gen.mulC_cost, Gen.mulC_val]
  omega

/-- **The cost of the depth.** -/
lemma kkC_cost_le (l : ℕ) : (kkC l).cost ≤ 7 * wS l := by
  have hL := LL_le_self l
  have c0 := LLC_cost_le l
  have c1 : cN (LL l) 36 ≤ cS l := cN_le_cS (le_pow5' (by omega)) (const_le (by norm_num))
  have c2 : cN 1 (LL l / 36) ≤ cS l := cN_le_cS (le_pow5' (by omega)) (le_pow5' (by omega))
  have hb : 1 + LL l / 36 < 2 ^ zS l := lt_of_le_of_lt (le_pow5' (by omega)) (pow5_lt l)
  have c3 := logC_cost_le hb
  have c6 := loop_le_wS l
  have c8 := cS_le_wS l
  simp only [kkC, cost_bind, LLC_val, Gen.divC_cost, Gen.divC_val, addN_cost, addN_val]
  unfold cS at c8 c1 c2 c0
  omega

/-- The cost of a split prefix. -/
lemma preC_cost_le {l j : ℕ} (hj : j ≤ kk l) : (preC l j).cost ≤ 15 * wS l := by
  have hk := kk_le_self l
  have hL := LL_le_self l
  have h2k := Depth.two_pow_kk_le l
  have h2j : 2 ^ j ≤ 2 ^ kk l := Nat.pow_le_pow_right (by norm_num) hj
  have c0 := LLC_cost_le l
  have c1 := kkC_cost_le l
  have c2 := pow2C_le_wS (l := l) (j := j) (by omega)
  have c3 : cN (2 ^ j) 1 ≤ cS l := cN_le_cS (le_pow5' (by omega)) (le_pow5' (by omega))
  have c4 := pow2C_le_wS (l := l) (j := kk l) (by omega)
  have c5 : cN (2 ^ kk l) 1 ≤ cS l := cN_le_cS (le_pow5' (by omega)) (le_pow5' (by omega))
  have hm : LL l * (2 ^ j - 1) ≤ (l + 9) ^ 2 := mul_le_sq (by omega) (by omega)
  have c6 : cN (LL l) (2 ^ j - 1) ≤ cS l := cN_le_cS (le_pow5' (by omega)) (le_pow5' (by omega))
  have c7 : cN (LL l * (2 ^ j - 1)) (2 ^ kk l - 1) ≤ cS l :=
    cN_le_cS (le_pow5 hm) (le_pow5' (by omega))
  have c8 := cS_le_wS l
  simp only [preC, cost_bind, LLC_val, kkC_val, Gen.pow2C_val, Gen.subC_cost, Gen.subC_val,
    Gen.mulC_cost, Gen.mulC_val, Gen.divC_cost]
  omega

/-- **The cost of a split exponent** `u_j`, `j ≤ l`. -/
lemma uuC_cost_le {l j : ℕ} (hj : j ≤ l) : (uuC l j).cost ≤ 40 * wS l := by
  have hk := kk_le_self l
  have c1 := kkC_cost_le l
  have c2 : cN j (kk l) ≤ cS l := cN_le_cS (le_pow5' (by omega)) (le_pow5' (by omega))
  have c8 := cS_le_wS l
  by_cases h : j < kk l
  · have c3 : cN j 1 ≤ cS l := cN_le_cS (le_pow5' (by omega)) (le_pow5' (by omega))
    have c4 := preC_cost_le (l := l) (j := j + 1) (by omega)
    have c5 := preC_cost_le (l := l) (j := j) (by omega)
    have p1 := pre_le_LL (l := l) (j := j + 1) (by omega)
    have p2 := pre_le_LL (l := l) (j := j) (by omega)
    have hL := LL_le_self l
    have c6 : cN (pre l (j + 1)) (pre l j) ≤ cS l :=
      cN_le_cS (le_pow5' (by omega)) (le_pow5' (by omega))
    simp only [uuC, cost_bind, kkC_val, Gen.ltC_cost, Gen.ltC_val, h, decide_true, if_true,
      addN_cost, addN_val, preC_val, Gen.subC_cost]
    omega
  · have c3 := LLC_cost_le l
    have c4 := bexpC_cost_le l
    have hL := LL_le_self l
    have hb := bexp_le l
    have c5 : cN l (LL l) ≤ cS l := cN_le_cS (le_pow5' (by omega)) (le_pow5' (by omega))
    have c6 : cN (l - LL l) (bexp l) ≤ cS l :=
      cN_le_cS (le_pow5' (by omega))
        (by have := lin_le (l := l) (a := 5) (b := 0) (by norm_num) (by norm_num); omega)
    simp only [uuC, cost_bind, kkC_val, Gen.ltC_cost, Gen.ltC_val, h, decide_false,
      Bool.false_eq_true, if_false, LLC_val, bexpC_val, Gen.subC_cost, Gen.subC_val]
    omega

/-- The cost of a colour exponent `f(u)`, `u ≤ l`. -/
lemma ffC_cost_le {l u : ℕ} (hu : u ≤ l) : (ffC u).cost ≤ 4 * cS l := by
  have h9 : 9 * u + 13 ≤ (l + 9) ^ 5 := (Nat.add_le_add_right (Nat.mul_le_mul_left 9 hu) 13).trans
    (lin_le (by norm_num) (by norm_num))
  have c1 : cN 9 u ≤ cS l := cN_le_cS (const_le (by norm_num)) (le_pow5' (by omega))
  have c2 : cN (9 * u) 13 ≤ cS l := cN_le_cS (by omega) (const_le (by norm_num))
  have c3 : cN (9 * u + 13) 14 ≤ cS l := cN_le_cS h9 (const_le (by norm_num))
  have c4 : cN 8 ((9 * u + 13) / 14) ≤ cS l :=
    cN_le_cS (const_le (by norm_num)) ((Nat.div_le_self _ _).trans h9)
  simp only [ffC, cost_bind, Gen.mulC_cost, Gen.mulC_val, addN_cost, addN_val, Gen.divC_cost,
    Gen.divC_val]
  omega

/-- **The cost of the colour bits** at height `h + 1`, `h ≤ l + 9`. -/
lemma cbC_cost_le {l h : ℕ} (hh : h ≤ l + 9) : (cbC l h).cost ≤ 55 * wS l := by
  have hk := kk_le_self l
  have c1 := kkC_cost_le l
  have c2 : cN (kk l) h ≤ cS l := cN_le_cS (le_pow5' (by omega)) (le_pow5' (by omega))
  have c3 := uuC_cost_le (l := l) (j := kk l - h) (by omega)
  have c4 := ffC_cost_le (uu_le_self l (kk l - h))
  have c8 := cS_le_wS l
  simp only [cbC, cost_bind, kkC_val, Gen.subC_cost, Gen.subC_val, uuC_val]
  omega

/-- **The cost of the intra-group bits** at height `h + 1`, `h ≤ l + 9`. -/
lemma jcC_cost_le {l h : ℕ} (hh : h ≤ l + 9) : (jcC l h).cost ≤ 55 * wS l := by
  have hk := kk_le_self l
  have c1 := kkC_cost_le l
  have c2 : cN (kk l) h ≤ cS l := cN_le_cS (le_pow5' (by omega)) (le_pow5' (by omega))
  have c3 := uuC_cost_le (l := l) (j := kk l - h) (by omega)
  have hu := uu_le_self l (kk l - h)
  have c4 := ffC_cost_le hu
  have hf := ff_le_add (uu l (kk l - h))
  have c5 : cN (uu l (kk l - h)) (ff (uu l (kk l - h))) ≤ cS l :=
    cN_le_cS (le_pow5' (by omega)) (le_pow5' (by omega))
  have c8 := cS_le_wS l
  simp only [jcC, cost_bind, kkC_val, Gen.subC_cost, Gen.subC_val, uuC_val, ffC_val]
  omega

/-- The cost of the word exponent: three operations. -/
lemma EWC_cost_le (l : ℕ) : (EWC l).cost ≤ 3 * cS l := by
  have c1 : cN l 1 ≤ cS l := cN_le_cS (le_pow5' (by omega)) (le_pow5' (by omega))
  have c2 : cN (l + 1) (l + 1) ≤ cS l := cN_le_cS (le_pow5' (by omega)) (le_pow5' (by omega))
  have c3 : cN 8 ((l + 1) * (l + 1)) ≤ cS l :=
    cN_le_cS (le_pow5' (by omega)) (le_pow5 (mul_le_sq (by omega) (by omega)))
  simp only [EWC, cost_bind, addN_cost, addN_val, Gen.mulC_cost, Gen.mulC_val]
  omega

lemma EW_le (l : ℕ) : EW l ≤ 8 * (l + 9) ^ 2 := by
  unfold EW; exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) 2)

lemma mul_wS_le {l n : ℕ} (hn : n ≤ l + 66) : n * wS l ≤ vS l :=
  Nat.mul_le_mul_right _ (by unfold zS; omega)

lemma dimE_sq {l h : ℕ} (hh : h ≤ l + 13) : dimE l h ≤ (l + 9) ^ 2 := by
  have h1 := dimE_le l h
  have h2 : h * l ≤ (l + 13) * l := Nat.mul_le_mul_right _ hh
  have e : (l + 9) ^ 2 = (l + 13) * l + 5 * l + 81 := by ring
  omega

lemma mul50_le {l n : ℕ} (hn : n ≤ l + 66) : n * (50 * wS l) ≤ 50 * vS l := by
  rw [show n * (50 * wS l) = 50 * (n * wS l) by ring]
  exact Nat.mul_le_mul_left 50 (mul_wS_le hn)

/-- The cost of a dimension exponent. -/
lemma dimEC_cost_le (l : ℕ) : ∀ h, h ≤ l + 10 → (dimEC l h).cost ≤ (h + 1) * (50 * wS l)
  | 0, _ => by
    have := bexpC_cost_le l
    simp only [dimEC]; omega
  | h + 1, hh => by
    have ih := dimEC_cost_le l h (by omega)
    have hk := kk_le_self l
    have c1 := kkC_cost_le l
    have c2 : cN (kk l) h ≤ cS l := cN_le_cS (le_pow5' (by omega)) (le_pow5' (by omega))
    have c3 := uuC_cost_le (l := l) (j := kk l - h) (by omega)
    have hu := uu_le_self l (kk l - h)
    have hd := dimE_le l h
    have hd' : dimE l h ≤ (l + 9) ^ 2 := dimE_sq (by omega)
    have c4 : cN (uu l (kk l - h)) (dimE l h) ≤ cS l :=
      cN_le_cS (le_pow5' (by omega)) (le_pow5 hd')
    have c8 := cS_le_wS l
    simp only [dimEC, cost_bind, dimEC_val, kkC_val, Gen.subC_cost, Gen.subC_val, uuC_val,
      addN_cost]
    rw [add_one_mul (h + 1)]
    omega

/-! ### Cost of the exponents and widths -/

lemma add_lt_pow {a b x : ℕ} (ha : a < 2 ^ x) (hb : b < 2 ^ x) : a + b < 2 ^ (x + 1) := by
  rw [pow_succ]; omega

lemma mul_lt_pow {a b x y : ℕ} (ha : a ≤ 2 ^ x) (hb : b < 2 ^ y) : a * b < 2 ^ (x + y) := by
  rw [pow_add]
  calc a * b ≤ 2 ^ x * b := Nat.mul_le_mul_right _ ha
    _ < 2 ^ x * 2 ^ y := Nat.mul_lt_mul_of_pos_left hb (by positivity)

lemma three_mul_lt_pow {a Z : ℕ} (h : a < 2 ^ (Z + 1)) : 3 * a + 1 < 2 ^ (Z + 3) := by
  have e : 2 ^ (Z + 3) = 4 * 2 ^ (Z + 1) := by
    rw [show Z + 3 = (Z + 1) + 2 by omega, pow_add]; ring
  omega

lemma three_mul_lt_pow' {a Z : ℕ} (h : a < 2 ^ (Z + 1)) : 3 * a < 2 ^ (Z + 3) := by
  have := three_mul_lt_pow h; omega

lemma lt_pow_mono {a x y : ℕ} (ha : a < 2 ^ x) (h : x ≤ y) : a < 2 ^ y :=
  lt_of_lt_of_le ha (Nat.pow_le_pow_right (by norm_num) h)

lemma small_lt {l v Z : ℕ} (hv : v ≤ (l + 9) ^ 5) (hZ : zS l ≤ Z) : v < 2 ^ Z :=
  lt_pow_mono (lt_of_le_of_lt hv (pow5_lt l)) hZ

lemma sq_mul_le {l k : ℕ} (hk : k ≤ 729) : k * (l + 9) ^ 2 ≤ (l + 9) ^ 5 := by
  have h3 : 729 ≤ (l + 9) ^ 3 := by
    calc 729 = 9 ^ 3 := by norm_num
      _ ≤ (l + 9) ^ 3 := Nat.pow_le_pow_left (by omega) 3
  calc k * (l + 9) ^ 2 ≤ (l + 9) ^ 3 * (l + 9) ^ 2 := Nat.mul_le_mul_right _ (hk.trans h3)
    _ = (l + 9) ^ 5 := by ring


/-- The bit bound of the scalars that contain the root exponent `E_r`. -/
def zR (l Er : ℕ) : ℕ := zS l + Nat.size Er + 1

lemma er_add_lt {l Er v : ℕ} (hv : v ≤ (l + 9) ^ 5) : Er + v < 2 ^ zR l Er := by
  have h1 : Er < 2 ^ (zS l + Nat.size Er) :=
    lt_pow_mono (Nat.lt_size_self Er) (by omega)
  have h2 : v < 2 ^ (zS l + Nat.size Er) := small_lt hv (by omega)
  exact add_lt_pow h1 h2

lemma Et_small (l h : ℕ) : 2 * EW l * (kk l + 1 - h) ≤ 16 * (l + 9) ^ 3 := by
  have h1 := EW_le l
  have h2 := kk_le_self l
  have h3 : kk l + 1 - h ≤ l + 9 := by omega
  calc 2 * EW l * (kk l + 1 - h) ≤ 2 * (8 * (l + 9) ^ 2) * (l + 9) :=
        Nat.mul_le_mul (Nat.mul_le_mul_left _ h1) h3
    _ = 16 * (l + 9) ^ 3 := by ring

lemma pow3_le (l : ℕ) : 16 * (l + 9) ^ 3 + 200 * (l + 9) ^ 2 ≤ (l + 9) ^ 5 := by
  obtain ⟨x, hx⟩ : ∃ x, x = l + 9 := ⟨_, rfl⟩
  rw [← hx]
  have h9 : 9 ≤ x := by omega
  have h2 : 81 ≤ x ^ 2 := by
    calc 81 = 9 ^ 2 := by norm_num
      _ ≤ x ^ 2 := Nat.pow_le_pow_left h9 2
  have h3 : 81 * x ^ 3 ≤ x ^ 5 := by
    calc 81 * x ^ 3 ≤ x ^ 2 * x ^ 3 := Nat.mul_le_mul_right _ h2
      _ = x ^ 5 := by ring
  have h4 : 9 * x ^ 2 ≤ x ^ 3 := by
    calc 9 * x ^ 2 ≤ x * x ^ 2 := Nat.mul_le_mul_right _ h9
      _ = x ^ 3 := by ring
  omega

/-- **The cost of the target exponent** `Et l E_r h`, `h ≤ l + 9`. -/
lemma EtC_cost_le {l Er h : ℕ} (hh : h ≤ l + 9) :
    (EtC l Er h).cost ≤ 15 * wS l + cB (zR l Er) := by
  have hk := kk_le_self l
  have hE := EW_le l
  have hb := Et_small l h
  have hp := pow3_le l
  have c1 := EWC_cost_le l
  have c2 := kkC_cost_le l
  have c3 : cN (kk l) 1 ≤ cS l := cN_le_cS (le_pow5' (by omega)) (const_le (by norm_num))
  have c4 : cN (kk l + 1) h ≤ cS l := cN_le_cS (le_pow5' (by omega)) (le_pow5' (by omega))
  have c5 : cN 2 (EW l) ≤ cS l := cN_le_cS (const_le (by norm_num))
    ((hE.trans (sq_mul_le (by norm_num))))
  have c6 : cN (2 * EW l) (kk l + 1 - h) ≤ cS l :=
    cN_le_cS ((Nat.mul_le_mul_left 2 hE).trans (by
      have := sq_mul_le (l := l) (k := 16) (by norm_num); linarith))
      (le_pow5' (by omega))
  have c7 : cN Er (2 * EW l * (kk l + 1 - h)) ≤ cB (zR l Er) :=
    cN_le_cB (lt_of_le_of_lt (Nat.le_add_right Er 0) (er_add_lt (Nat.zero_le _)))
      (lt_pow_mono (lt_of_le_of_lt (by omega : 2 * EW l * (kk l + 1 - h) ≤ (l + 9) ^ 5)
        (pow5_lt l)) (by unfold zR; omega))
  have c8 := cS_le_wS l
  simp only [EtC, cost_bind, EWC_val, kkC_val, addN_cost, addN_val, Gen.subC_cost, Gen.subC_val,
    Gen.mulC_cost, Gen.mulC_val]
  omega

lemma tgtW_small {l h : ℕ} (hh : h ≤ l + 9) : tgtW l h ≤ 100 * (l + 9) ^ 2 := by
  have h1 := jcL_le l h
  have h2 := EW_le l
  have h3 := dimE_le l (h + 1)
  have h4 : (h + 1) * l ≤ (l + 10) * l := Nat.mul_le_mul_right _ (by omega)
  have h5 : dimE l (h + 1) ≤ (l + 9) ^ 2 := dimE_sq (by omega)
  have h6 := lin_le_sq l
  rw [← tgtWC_val]
  simp only [tgtWC, val_bind, jcC_val, addN_val, EWC_val, dimEC_val, Gen.mulC_val]
  omega

/-- The cost of the target width, `h ≤ l + 9`. -/
lemma tgtWC_cost_le {l h : ℕ} (hh : h ≤ l + 9) : (tgtWC l h).cost ≤ 120 * vS l := by
  have hj := jcL_le l h
  have hE := EW_le l
  have hd := dimE_le l (h + 1)
  have h4 : (h + 1) * l ≤ (l + 10) * l := Nat.mul_le_mul_right _ (by omega)
  have hd' : dimE l (h + 1) ≤ (l + 9) ^ 2 := dimE_sq (by omega)
  have hp := pow3_le l
  have c1 := jcC_cost_le (l := l) (h := h) hh
  have c2 : cN (jcL l h) 2 ≤ cS l := cN_le_cS (le_pow5' (by omega)) (const_le (by norm_num))
  have c3 := EWC_cost_le l
  have c4 : cN h 1 ≤ cS l := cN_le_cS (le_pow5' (by omega)) (const_le (by norm_num))
  have c5 := dimEC_cost_le l (h + 1) (by omega)
  have c5' : (h + 1 + 1) * (50 * wS l) ≤ 50 * vS l := mul50_le (by omega)
  have hE2 : 2 * EW l ≤ (l + 9) ^ 5 := by
    have := sq_mul_le (l := l) (k := 16) (by norm_num); omega
  have c6 : cN 2 (EW l) ≤ cS l := cN_le_cS (const_le (by norm_num)) (by omega)
  have c7 : cN 2 (dimE l (h + 1)) ≤ cS l := cN_le_cS (const_le (by norm_num)) (le_pow5 hd')
  have c8 : cN (jcL l h + 2) (2 * EW l) ≤ cS l := cN_le_cS (le_pow5' (by omega)) hE2
  have c9 : cN (jcL l h + 2 + 2 * EW l) (2 * dimE l (h + 1)) ≤ cS l :=
    cN_le_cS (by have := sq_mul_le (l := l) (k := 17) (by norm_num); have := lin_le_sq l; omega)
      (by have := sq_mul_le (l := l) (k := 2) (by norm_num); omega)
  have c10 : cN (jcL l h + 2 + 2 * EW l + 2 * dimE l (h + 1)) 6 ≤ cS l :=
    cN_le_cS (by have := sq_mul_le (l := l) (k := 19) (by norm_num); have := lin_le_sq l; omega)
      (const_le (by norm_num))
  have w1 := cS_le_wS l
  have w2 := wS_le_vS l
  simp only [tgtWC, cost_bind, jcC_val, addN_cost, addN_val, EWC_val, dimEC_val, Gen.mulC_cost,
    Gen.mulC_val]
  omega

/-- **The cost of the width of the targets** `wT l E_r h`, `h ≤ l + 8`. -/
lemma wTC_cost_le {l Er h : ℕ} (hh : h ≤ l + 8) :
    (wTC l Er h).cost ≤ 140 * vS l + 3 * cB (zR l Er) := by
  have hk := kk_le_self l
  have hb := Et_small l (h + 1)
  have ht := tgtW_small (l := l) (h := h) (by omega)
  have hp := pow3_le l
  have h1' : 1 ≤ (l + 9) ^ 2 := Nat.one_le_pow _ _ (by omega)
  have c1 : cN h 1 ≤ cS l := cN_le_cS (le_pow5' (by omega)) (const_le (by norm_num))
  have c2 := EtC_cost_le (l := l) (Er := Er) (h := h + 1) (by omega)
  have c3 := tgtWC_cost_le (l := l) (h := h) (by omega)
  have c4 : cN (Et l Er (h + 1)) 1 ≤ cB (zR l Er) :=
    cN_le_cB (er_add_lt (by omega))
      (small_lt (l := l) (const_le (by norm_num)) (by unfold zR; omega))
  have c5 : cN (Et l Er (h + 1) + 1) (tgtW l h) ≤ cB (zR l Er) := by
    refine cN_le_cB ?_ (small_lt (l := l) (by omega) (by unfold zR; omega))
    have := er_add_lt (l := l) (Er := Er) (v := 2 * EW l * (kk l + 1 - (h + 1)) + 1) (by omega)
    unfold Et; omega
  have w1 := cS_le_wS l
  have w2 := wS_le_vS l
  simp only [wTC, cost_bind, addN_cost, addN_val, EtC_val, tgtWC_val]
  omega

lemma sumUFC_cost_le (l : ℕ) : ∀ n, n ≤ l + 1 → (sumUFC l n).cost ≤ n * (50 * wS l)
  | 0, _ => by simp [sumUFC]
  | n + 1, hn => by
    have ih := sumUFC_cost_le l n (by omega)
    have hu := uu_le_self l n
    have hf := ff_le_add (uu l n)
    have hsu := sumU_le l n
    have hsf := sumF_le l n
    have h1 : n * l ≤ (l + 1) * l := Nat.mul_le_mul_right _ (by omega)
    have h2 : n * (l + 9) ≤ (l + 1) * (l + 9) := Nat.mul_le_mul_right _ (by omega)
    have c1 := uuC_cost_le (l := l) (j := n) (by omega)
    have c2 := ffC_cost_le hu
    have c3 : cN (sumU l n) (uu l n) ≤ cS l :=
      cN_le_cS (le_pow5 (hsu.trans (h1.trans (mul_le_sq (by omega) (by omega)))))
        (le_pow5' (by omega))
    have c4 : cN (sumF l n) (ff (uu l n)) ≤ cS l :=
      cN_le_cS (le_pow5 (hsf.trans (h2.trans (mul_le_sq (by omega) (by omega)))))
        (le_pow5' (by omega))
    have w1 := cS_le_wS l
    simp only [sumUFC, cost_bind, sumUFC_val, uuC_val, ffC_val, addN_cost, cost_pure, add_zero]
    rw [add_one_mul n]
    omega

/-- **The cost of the grid exponent.** -/
lemma gridC_cost_le (l : ℕ) : (gridC l).cost ≤ 80 * vS l := by
  have hk := kk_le_self l
  have hb := bexp_le l
  have hsu := sumU_le l (kk l + 1)
  have hsf := sumF_le l (kk l + 1)
  have h1 : (kk l + 1) * l ≤ (l + 1) * l := Nat.mul_le_mul_right _ (by omega)
  have h2 : (kk l + 1) * (l + 9) ≤ (l + 1) * (l + 9) := Nat.mul_le_mul_right _ (by omega)
  have hp := pow3_le l
  have hsf' : sumF l (kk l + 1) ≤ (l + 9) ^ 2 :=
    hsf.trans (h2.trans (mul_le_sq (by omega) le_rfl))
  have hsu' : sumU l (kk l + 1) ≤ (l + 9) ^ 2 :=
    hsu.trans (h1.trans (mul_le_sq (by omega) (by omega)))
  have hl9 := lin_le_sq l
  have c1 := kkC_cost_le l
  have c2 : cN (kk l) 1 ≤ cS l := cN_le_cS (le_pow5' (by omega)) (const_le (by norm_num))
  have c3 := sumUFC_cost_le l (kk l + 1) (by omega)
  have c3' : (kk l + 1) * (50 * wS l) ≤ 50 * vS l := mul50_le (by omega)
  have c4 := bexpC_cost_le l
  have c5 : cN 2 (sumF l (kk l + 1)) ≤ cS l := cN_le_cS (const_le (by norm_num)) (le_pow5 hsf')
  have hb5 := lin_le (l := l) (a := 5) (b := 32) (by norm_num) (by norm_num)
  have c6 : cN (bexp l) 32 ≤ cS l := cN_le_cS (by omega) (const_le (by norm_num))
  have c7 : cN (bexp l + 32) (2 * sumF l (kk l + 1)) ≤ cS l :=
    cN_le_cS (by omega) (by have := sq_mul_le (l := l) (k := 2) (by norm_num); omega)
  have c8 : cN 4 (kk l + 1) ≤ cS l := cN_le_cS (const_le (by norm_num)) (le_pow5' (by omega))
  have c9 : cN (sumU l (kk l + 1)) (4 * (kk l + 1)) ≤ cS l :=
    cN_le_cS (le_pow5 hsu') (le_pow5 (by omega))
  have hA : bexp l + 32 + 2 * sumF l (kk l + 1) ≤ (l + 9) ^ 5 := by
    have := sq_mul_le (l := l) (k := 7) (by norm_num); omega
  have hC : sumU l (kk l + 1) + 4 * (kk l + 1) ≤ (l + 9) ^ 5 := by
    have := sq_mul_le (l := l) (k := 5) (by norm_num); omega
  have c10 : cN (bexp l + 32 + 2 * sumF l (kk l + 1)) (sumU l (kk l + 1) + 4 * (kk l + 1)) ≤
      cS l := cN_le_cS hA hC
  have hy : gY l ≤ (l + 9) ^ 5 := by unfold gY; omega
  have c11 : cN (gY l) 1 ≤ cS l := cN_le_cS hy (const_le (by norm_num))
  have c12 : cN (gY l + 1) 2 ≤ cS l := cN_le_cS (by
    have := sq_mul_le (l := l) (k := 5) (by norm_num); unfold gY; omega) (const_le (by norm_num))
  have w1 := cS_le_wS l
  have w2 := wS_le_vS l
  simp only [gridC, cost_bind, kkC_val, addN_cost, addN_val, sumUFC_val, bexpC_val,
    Gen.mulC_cost, Gen.mulC_val, Gen.subC_cost, Gen.subC_val, Gen.divC_cost]
  have e : bexp l + 32 + 2 * sumF l (kk l + 1) - (sumU l (kk l + 1) + 4 * (kk l + 1)) = gY l :=
    rfl
  rw [e]
  omega

/-- **The bit growth of one step of the exponents** (Eq. (246)): `eStep < 2^{Z + l + 14}` for
`e < 2^Z`. -/
lemma eStep_lt {l h e Z : ℕ} (he : e < 2 ^ Z) (hZ : zS l ≤ Z) :
    eStep l h e < 2 ^ (Z + l + 14) := by
  have hj := jcL_le l h
  have hc := cbS_le l h
  have hE := EW_le l
  have hj1 : jcL l h + 1 < 2 ^ Z := small_lt (le_pow5' (by omega)) hZ
  have hs : e + (jcL l h + 1) < 2 ^ (Z + 1) := add_lt_pow he hj1
  have hs4 : 3 * (e + (jcL l h + 1)) + 1 < 2 ^ (Z + 3) := three_mul_lt_pow hs
  have hpw : 2 ^ cbS l h ≤ 2 ^ (l + 9) := Nat.pow_le_pow_right (by norm_num) hc
  have hm : 2 ^ cbS l h * (3 * (e + (jcL l h + 1)) + 1) < 2 ^ (Z + l + 12) :=
    lt_pow_mono (mul_lt_pow hpw hs4) (by omega)
  have h4 : 4 < 2 ^ (Z + l + 12) := small_lt (l := l) (const_le (by norm_num)) (by omega)
  have hm4 : 2 ^ cbS l h * (3 * (e + (jcL l h + 1)) + 1) + 4 < 2 ^ (Z + l + 13) :=
    lt_pow_mono (add_lt_pow hm h4) (by omega)
  have hW : 2 * EW l < 2 ^ (Z + l + 13) :=
    small_lt (l := l) (by have := sq_mul_le (l := l) (k := 16) (by norm_num); omega) (by omega)
  unfold eStep
  exact lt_pow_mono (add_lt_pow hW hm4) (by omega)

/-- The cost of an exponent step from an exponent below `2^Z`. -/
lemma eStepC_cost_le {l h e Z : ℕ} (hh : h ≤ l + 9) (he : e < 2 ^ Z) (hZ : zS l ≤ Z) :
    (eStepC l h e).cost ≤ 120 * wS l + 8 * cB (Z + l + 14) := by
  have hj := jcL_le l h
  have hc := cbS_le l h
  have hE := EW_le l
  set K := Z + l + 14 with hK
  have g : ∀ {a}, a < 2 ^ Z → a < 2 ^ K := fun ha => lt_pow_mono ha (by omega)
  have sm : ∀ {a}, a ≤ (l + 9) ^ 5 → a < 2 ^ K := fun ha => small_lt ha (by omega)
  have hj1 : jcL l h + 1 < 2 ^ Z := small_lt (le_pow5' (by omega)) hZ
  have hs : e + (jcL l h + 1) < 2 ^ (Z + 1) := add_lt_pow he hj1
  have hs3 : 3 * (e + (jcL l h + 1)) < 2 ^ (Z + 3) := three_mul_lt_pow' hs
  have hs4 : 3 * (e + (jcL l h + 1)) + 1 < 2 ^ (Z + 3) := three_mul_lt_pow hs
  have hpw : 2 ^ cbS l h ≤ 2 ^ (l + 9) := Nat.pow_le_pow_right (by norm_num) hc
  have hm : 2 ^ cbS l h * (3 * (e + (jcL l h + 1)) + 1) < 2 ^ (Z + l + 12) :=
    lt_pow_mono (mul_lt_pow hpw hs4) (by omega)
  have hm4 : 2 ^ cbS l h * (3 * (e + (jcL l h + 1)) + 1) + 4 < 2 ^ K :=
    lt_pow_mono (add_lt_pow hm (small_lt (l := l) (const_le (by norm_num)) (by omega) :
      4 < 2 ^ (Z + l + 12))) (by omega)
  have hW2s : 2 * EW l ≤ (l + 9) ^ 5 := by
    have := sq_mul_le (l := l) (k := 16) (by norm_num); omega
  have hWs : EW l ≤ (l + 9) ^ 5 := hE.trans (sq_mul_le (by norm_num))
  have hpw' : 2 ^ cbS l h < 2 ^ K :=
    lt_of_le_of_lt hpw (Nat.pow_lt_pow_right (by norm_num) (by omega))
  have c1 := EWC_cost_le l
  have c2 := cbC_cost_le (l := l) (h := h) hh
  have c3 := jcC_cost_le (l := l) (h := h) hh
  have c4 := pow2C_le_wS (l := l) (j := cbS l h) hc
  have c5 : cN (jcL l h) 1 ≤ cS l := cN_le_cS (le_pow5' (by omega)) (const_le (by norm_num))
  have c6 : cN e (jcL l h + 1) ≤ cB K := cN_le_cB (g he) (g hj1)
  have c7 : cN 3 (e + (jcL l h + 1)) ≤ cB K :=
    cN_le_cB (sm (const_le (by norm_num))) (lt_pow_mono hs (by omega))
  have c8 : cN (3 * (e + (jcL l h + 1))) 1 ≤ cB K :=
    cN_le_cB (lt_pow_mono hs3 (by omega)) (sm (const_le (by norm_num)))
  have c9 : cN (2 ^ cbS l h) (3 * (e + (jcL l h + 1)) + 1) ≤ cB K :=
    cN_le_cB hpw' (lt_pow_mono hs4 (by omega))
  have c10 : cN (2 ^ cbS l h * (3 * (e + (jcL l h + 1)) + 1)) 4 ≤ cB K :=
    cN_le_cB (lt_pow_mono hm (by omega)) (sm (const_le (by norm_num)))
  have c11 : cN 2 (EW l) ≤ cB K := cN_le_cB (sm (const_le (by norm_num))) (sm hWs)
  have c12 : cN (2 * EW l) (2 ^ cbS l h * (3 * (e + (jcL l h + 1)) + 1) + 4) ≤ cB K :=
    cN_le_cB (sm hW2s) hm4
  have w1 := cS_le_wS l
  simp only [eStepC, cost_bind, EWC_val, cbC_val, jcC_val, Gen.pow2C_val, addN_cost, addN_val,
    Gen.mulC_cost, Gen.mulC_val]
  omega

/-- The bit bound of the exponents of the actual blocks. -/
def zE (l h : ℕ) : ℕ := zS l + h * (l + 14)

/-- **The exponents of the actual blocks have at most `zE l h` bits.** -/
lemma eB_lt (l : ℕ) : ∀ h, eB l h < 2 ^ zE l h
  | 0 => by
    show gridExp l < 2 ^ (zS l + 0 * (l + 14))
    rw [gridExp_eq, zero_mul, add_zero]
    exact small_lt (le_pow5 (gG_le l)) le_rfl
  | h + 1 => by
    have := eStep_lt (h := h) (eB_lt l h) (show zS l ≤ zE l h by unfold zE; omega)
    show eStep l h (eB l h) < 2 ^ (zS l + (h + 1) * (l + 14))
    refine lt_pow_mono this (by unfold zE; rw [add_one_mul]; omega)

/-- **The cost of the counted exponents of the actual blocks**, `h ≤ l + 10`. -/
lemma eBC_cost_le (l : ℕ) : ∀ h, h ≤ l + 10 →
    (eBC l h).cost ≤ 80 * vS l + h * (120 * wS l + 8 * cB (zE l h))
  | 0, _ => by simp only [eBC, zero_mul, add_zero]; exact gridC_cost_le l
  | h + 1, hh => by
    have ih := eBC_cost_le l h (by omega)
    have c := eStepC_cost_le (l := l) (h := h) (by omega) (eB_lt l h)
      (show zS l ≤ zE l h by unfold zE; omega)
    have e1 : zE l h + l + 14 = zE l (h + 1) := by unfold zE; rw [add_one_mul]; omega
    rw [e1] at c
    have m : h * (120 * wS l + 8 * cB (zE l h)) ≤ h * (120 * wS l + 8 * cB (zE l (h + 1))) :=
      Nat.mul_le_mul_left _ (by have := cB_mono (show zE l h ≤ zE l (h + 1) by
        unfold zE; rw [add_one_mul]; omega); omega)
    simp only [eBC, cost_bind, eBC_val]
    rw [add_one_mul h]
    omega

/-- The bit bound of the exponents and widths of the actual blocks below the root exponent
`E_r`. -/
def zW (l Er h : ℕ) : ℕ := zR l Er + h * (l + 20)

lemma wTail_lt {W cb jc z e w Z s : ℕ} (hW : 2 * W < 2 ^ Z) (hj : jc + 1 < 2 ^ Z)
    (hz : 3 * (z + 1) < 2 ^ Z) (hz2 : 2 * z < 2 ^ Z) (h17 : 17 < 2 ^ Z) (hcb : cb < s)
    (he : e < 2 ^ Z) (hw : w < 2 ^ Z) :
    2 * W + (2 ^ cb * (3 * max w (e + (jc + 1)) + 3 * (z + 1) + 17) + 11) + 4 + 2 * z <
      2 ^ (Z + s + 9) := by
  have hx : e + (jc + 1) < 2 ^ (Z + 1) := add_lt_pow he hj
  have hm : max w (e + (jc + 1)) < 2 ^ (Z + 1) := max_lt (lt_pow_mono hw (by omega)) hx
  have hm3 : 3 * max w (e + (jc + 1)) < 2 ^ (Z + 3) := three_mul_lt_pow' hm
  have hs1 := add_lt_pow hm3 (lt_pow_mono hz (by omega) : 3 * (z + 1) < 2 ^ (Z + 3))
  have hs2 := add_lt_pow hs1 (lt_pow_mono h17 (by omega) : 17 < 2 ^ (Z + 3 + 1))
  have hpw : 2 ^ cb ≤ 2 ^ s := Nat.pow_le_pow_right (by norm_num) hcb.le
  have ht := mul_lt_pow hpw hs2
  have ht1 := add_lt_pow ht (lt_pow_mono (show 11 < 2 ^ Z by omega) (by omega) :
    11 < 2 ^ (s + (Z + 3 + 1 + 1)))
  have ha1 := add_lt_pow (lt_pow_mono hW (by omega) : 2 * W < 2 ^ (s + (Z + 3 + 1 + 1) + 1)) ht1
  have ha2 := add_lt_pow ha1 (lt_pow_mono (show 4 < 2 ^ Z by omega) (by omega) :
    4 < 2 ^ (s + (Z + 3 + 1 + 1) + 1 + 1))
  have hr := add_lt_pow ha2 (lt_pow_mono hz2 (by omega) :
    2 * z < 2 ^ (s + (Z + 3 + 1 + 1) + 1 + 1 + 1))
  exact lt_pow_mono hr (by omega)

lemma wTailC_cost_le {W cb jc z e w Z s : ℕ} (hW : 2 * W < 2 ^ Z) (hj : jc + 1 < 2 ^ Z)
    (hz : 3 * (z + 1) < 2 ^ Z) (hz2 : 2 * z < 2 ^ Z) (h17 : 17 < 2 ^ Z) (hcb : cb < s)
    (he : e < 2 ^ Z) (hw : w < 2 ^ Z) :
    (wTailC W cb jc z e w).cost ≤ cb * cB (cb + 1) + 15 * cB (Z + s + 9) := by
  set K := Z + s + 9 with hK
  have g : ∀ {a}, a < 2 ^ Z → a < 2 ^ K := fun ha => lt_pow_mono ha (by omega)
  have hx : e + (jc + 1) < 2 ^ (Z + 1) := add_lt_pow he hj
  have hm : max w (e + (jc + 1)) < 2 ^ (Z + 1) := max_lt (lt_pow_mono hw (by omega)) hx
  have hm3 : 3 * max w (e + (jc + 1)) < 2 ^ (Z + 3) := three_mul_lt_pow' hm
  have hs1 := add_lt_pow hm3 (lt_pow_mono hz (by omega) : 3 * (z + 1) < 2 ^ (Z + 3))
  have hs2 := add_lt_pow hs1 (lt_pow_mono h17 (by omega) : 17 < 2 ^ (Z + 3 + 1))
  have hpw : 2 ^ cb ≤ 2 ^ s := Nat.pow_le_pow_right (by norm_num) hcb.le
  have hpw' : 2 ^ cb < 2 ^ K := lt_of_le_of_lt hpw (Nat.pow_lt_pow_right (by norm_num) (by omega))
  have ht := mul_lt_pow hpw hs2
  have ht1 := add_lt_pow ht (lt_pow_mono (show 11 < 2 ^ Z by omega) (by omega) :
    11 < 2 ^ (s + (Z + 3 + 1 + 1)))
  have ha1 := add_lt_pow (lt_pow_mono hW (by omega) : 2 * W < 2 ^ (s + (Z + 3 + 1 + 1) + 1)) ht1
  have h1 : 1 < 2 ^ Z := by omega
  have hz' : z + 1 < 2 ^ Z := by omega
  have hz1 : z < 2 ^ Z := by omega
  have h2 : 2 < 2 ^ Z := by omega
  have h3 : 3 < 2 ^ Z := by omega
  have hW1 : W < 2 ^ Z := by omega
  have c1 : cN jc 1 ≤ cB K := cN_le_cB (g (by omega)) (g h1)
  have c2 : cN e (jc + 1) ≤ cB K := cN_le_cB (g he) (g hj)
  have c3 : cN w (e + (jc + 1)) ≤ cB K := cN_le_cB (g hw) (lt_pow_mono hx (by omega))
  have c4 : cN 3 (max w (e + (jc + 1))) ≤ cB K := cN_le_cB (g h3) (lt_pow_mono hm (by omega))
  have c5 : cN z 1 ≤ cB K := cN_le_cB (g hz1) (g h1)
  have c6 : cN 3 (z + 1) ≤ cB K := cN_le_cB (g h3) (g hz')
  have c7 : cN (3 * max w (e + (jc + 1))) (3 * (z + 1)) ≤ cB K :=
    cN_le_cB (lt_pow_mono hm3 (by omega)) (g (by omega))
  have c8 : cN (3 * max w (e + (jc + 1)) + 3 * (z + 1)) 17 ≤ cB K :=
    cN_le_cB (lt_pow_mono hs1 (by omega)) (g h17)
  have c9 : cN (2 ^ cb) (3 * max w (e + (jc + 1)) + 3 * (z + 1) + 17) ≤ cB K :=
    cN_le_cB hpw' (lt_pow_mono hs2 (by omega))
  have c10 : cN (2 ^ cb * (3 * max w (e + (jc + 1)) + 3 * (z + 1) + 17)) 11 ≤ cB K :=
    cN_le_cB (lt_pow_mono ht (by omega)) (g (by omega))
  have c11 : cN 2 W ≤ cB K := cN_le_cB (g h2) (g hW1)
  have c12 : cN (2 * W) (2 ^ cb * (3 * max w (e + (jc + 1)) + 3 * (z + 1) + 17) + 11) ≤ cB K :=
    cN_le_cB (g hW) (lt_pow_mono ht1 (by omega))
  have c13 : cN (2 * W + (2 ^ cb * (3 * max w (e + (jc + 1)) + 3 * (z + 1) + 17) + 11)) 4 ≤
      cB K := cN_le_cB (lt_pow_mono ha1 (by omega)) (g (by omega))
  have c14 : cN 2 z ≤ cB K := cN_le_cB (g h2) (g hz1)
  have hA2 : 2 * W + (2 ^ cb * (3 * max w (e + (jc + 1)) + 3 * (z + 1) + 17) + 11) + 4 < 2 ^ K :=
    lt_pow_mono (add_lt_pow ha1 (lt_pow_mono (show 4 < 2 ^ Z by omega) (by omega) :
      4 < 2 ^ (s + (Z + 3 + 1 + 1) + 1 + 1))) (by omega)
  have c15 : cN (2 * W + (2 ^ cb * (3 * max w (e + (jc + 1)) + 3 * (z + 1) + 17) + 11) + 4)
      (2 * z) ≤ cB K := cN_le_cB hA2 (g hz2)
  have c0 := Gen.pow2C_cost_le cb
  clear hx hm hm3 hs1 hs2 hpw hpw' ht ht1 ha1 hA2 h1 hz' hz1 h2 h3 hW1 he hw hW hj hz hz2 h17 hcb g
  simp only [wTailC, cost_bind, Gen.pow2C_val, addN_cost, addN_val, maxC_cost, maxC_val,
    Gen.mulC_cost, Gen.mulC_val]
  generalize max w (e + (jc + 1)) = M at *
  omega

lemma wStep_lt {l h e w Z : ℕ} (hh : h ≤ l + 9) (he : e < 2 ^ Z) (hw : w < 2 ^ Z)
    (hZ : zS l ≤ Z) : wStep l h e w < 2 ^ (Z + l + 20) := by
  have hj := jcL_le l h
  have hc := cbS_le l h
  have hE := EW_le l
  have hd := dimE_le l (h + 1)
  have h4 : (h + 1) * l ≤ (l + 10) * l := Nat.mul_le_mul_right _ (by omega)
  have hd' : dimE l (h + 1) ≤ (l + 9) ^ 2 := dimE_sq (by omega)
  rw [← wStepC_val]
  simp only [wStepC, val_bind, EWC_val, cbC_val, jcC_val, addN_val, dimEC_val, wTailC_val]
  have := wTail_lt (W := EW l) (cb := cbS l h) (jc := jcL l h) (z := dimE l (h + 1)) (e := e)
    (w := w) (Z := Z) (s := l + 10)
    (small_lt (l := l) (by have := sq_mul_le (l := l) (k := 16) (by norm_num); omega) hZ)
    (small_lt (le_pow5' (by omega)) hZ)
    (small_lt (l := l)
      (by have := sq_mul_le (l := l) (k := 6) (by norm_num); have := lin_le_sq l; omega) hZ)
    (small_lt (l := l) (by have := sq_mul_le (l := l) (k := 2) (by norm_num); omega) hZ)
    (small_lt (l := l) (const_le (by norm_num)) hZ) (by omega) he hw
  exact lt_pow_mono this (by omega)

/-- **The exponents and widths of the actual blocks have at most `zW l E_r h` bits.** -/
lemma ewB_lt (l Er : ℕ) :
    ∀ h, h ≤ l + 10 → eB l h < 2 ^ zW l Er h ∧ wB l Er h < 2 ^ zW l Er h
  | 0, _ => by
    have hg := gG_le l
    have hb := Et_small l (0 + 1)
    have ht := tgtW_small (l := l) (h := 0) (by omega)
    have hp := pow3_le l
    have h1' : 1 ≤ (l + 9) ^ 2 := Nat.one_le_pow _ _ (by omega)
    refine ⟨?_, ?_⟩
    · show gridExp l < 2 ^ (zR l Er + 0 * (l + 20))
      rw [gridExp_eq, zero_mul, add_zero]
      exact small_lt (le_pow5 hg) (by unfold zR; omega)
    · show wT l Er 0 + gridExp l + 1 < 2 ^ (zR l Er + 0 * (l + 20))
      rw [gridExp_eq, zero_mul, add_zero]
      have := er_add_lt (l := l) (Er := Er)
        (v := 2 * EW l * (kk l + 1 - (0 + 1)) + 1 + tgtW l 0 + gG l + 1) (by omega)
      unfold wT Et; omega
  | h + 1, hh => by
    obtain ⟨ih1, ih2⟩ := ewB_lt l Er h (by omega)
    have hZ : zS l ≤ zW l Er h := by unfold zW zR; omega
    have e1 : zW l Er h + l + 20 = zW l Er (h + 1) := by unfold zW; rw [add_one_mul]; omega
    refine ⟨?_, ?_⟩
    · show eStep l h (eB l h) < _
      exact lt_pow_mono (eStep_lt ih1 hZ) (by omega)
    · show wStep l h (eB l h) (wB l Er h) < _
      rw [← e1]
      exact wStep_lt (by omega) ih1 ih2 hZ

/-- The cost of a width step from an exponent and a width below `2^Z`. -/
lemma wStepC_cost_le {l h e w Z : ℕ} (hh : h ≤ l + 9) (he : e < 2 ^ Z) (hw : w < 2 ^ Z)
    (hZ : zS l ≤ Z) : (wStepC l h e w).cost ≤ 200 * vS l + 16 * cB (Z + l + 20) := by
  have hj := jcL_le l h
  have hc := cbS_le l h
  have hE := EW_le l
  have hd := dimE_le l (h + 1)
  have h4 : (h + 1) * l ≤ (l + 10) * l := Nat.mul_le_mul_right _ (by omega)
  have hd' : dimE l (h + 1) ≤ (l + 9) ^ 2 := dimE_sq (by omega)
  have c1 := EWC_cost_le l
  have c2 := cbC_cost_le (l := l) (h := h) (by omega)
  have c3 := jcC_cost_le (l := l) (h := h) (by omega)
  have c4 : cN h 1 ≤ cS l := cN_le_cS (le_pow5' (by omega)) (const_le (by norm_num))
  have c5 := dimEC_cost_le l (h + 1) (by omega)
  have c5' : (h + 1 + 1) * (50 * wS l) ≤ 50 * vS l := mul50_le (by omega)
  have c6 := wTailC_cost_le (W := EW l) (cb := cbS l h) (jc := jcL l h) (z := dimE l (h + 1))
    (e := e) (w := w) (Z := Z) (s := l + 10)
    (small_lt (l := l) (by have := sq_mul_le (l := l) (k := 16) (by norm_num); omega) hZ)
    (small_lt (le_pow5' (by omega)) hZ)
    (small_lt (l := l)
      (by have := sq_mul_le (l := l) (k := 6) (by norm_num); have := lin_le_sq l; omega) hZ)
    (small_lt (l := l) (by have := sq_mul_le (l := l) (k := 2) (by norm_num); omega) hZ)
    (small_lt (l := l) (const_le (by norm_num)) hZ) (by omega) he hw
  have c7 : cbS l h * cB (cbS l h + 1) ≤ wS l := by
    unfold wS cS zS; exact Nat.mul_le_mul (by omega) (cB_mono (by omega))
  have c8 : cB (Z + (l + 10) + 9) ≤ cB (Z + l + 20) := cB_mono (by omega)
  have w1 := cS_le_wS l
  have w2 := wS_le_vS l
  simp only [wStepC, cost_bind, EWC_val, cbC_val, jcC_val, addN_cost, addN_val, dimEC_val]
  omega

/-- **The cost of the counted exponents and widths of the actual blocks**, `h ≤ l + 10`. -/
lemma ewBC_cost_le (l Er : ℕ) : ∀ h, h ≤ l + 10 →
    (ewBC l Er h).cost ≤ 220 * vS l + 5 * cB (zR l Er) + h * (330 * vS l + 24 * cB (zW l Er h))
  | 0, _ => by
    have hg := gG_le l
    have hb := Et_small l (0 + 1)
    have ht := tgtW_small (l := l) (h := 0) (by omega)
    have hp := pow3_le l
    have h1' : 1 ≤ (l + 9) ^ 2 := Nat.one_le_pow _ _ (by omega)
    have c1 := gridC_cost_le l
    have c2 := wTC_cost_le (l := l) (Er := Er) (h := 0) (by omega)
    have hwT : wT l Er 0 < 2 ^ zR l Er := by
      have := er_add_lt (l := l) (Er := Er) (v := 2 * EW l * (kk l + 1 - (0 + 1)) + 1 + tgtW l 0)
        (by omega)
      unfold wT Et; omega
    have hwT' : wT l Er 0 + gridExp l < 2 ^ zR l Er := by
      have := er_add_lt (l := l) (Er := Er)
        (v := 2 * EW l * (kk l + 1 - (0 + 1)) + 1 + tgtW l 0 + gG l) (by omega)
      rw [gridExp_eq]; unfold wT Et; omega
    have hgz : gridExp l < 2 ^ zR l Er := by
      rw [gridExp_eq]; exact small_lt (le_pow5 hg) (by unfold zR; omega)
    have c3 : cN (wT l Er 0) (gridExp l) ≤ cB (zR l Er) := cN_le_cB hwT hgz
    have c4 : cN (wT l Er 0 + gridExp l) 1 ≤ cB (zR l Er) :=
      cN_le_cB hwT' (small_lt (l := l) (const_le (by norm_num)) (by unfold zR; omega))
    simp only [ewBC, cost_bind, gridC_val, wTC_val, addN_cost, addN_val, cost_pure, add_zero,
      zero_mul]
    omega
  | h + 1, hh => by
    have ih := ewBC_cost_le l Er h (by omega)
    obtain ⟨h1, h2⟩ := ewB_lt l Er h (by omega)
    have hZ : zS l ≤ zW l Er h := by unfold zW zR; omega
    have c1 := eStepC_cost_le (l := l) (h := h) (by omega) h1 hZ
    have c2 := wStepC_cost_le (l := l) (h := h) (by omega) h1 h2 hZ
    have e1 : zW l Er h + l + 20 = zW l Er (h + 1) := by unfold zW; rw [add_one_mul]; omega
    rw [e1] at c2
    have m1 : cB (zW l Er h + l + 14) ≤ cB (zW l Er (h + 1)) := cB_mono (by omega)
    have m2 : h * (330 * vS l + 24 * cB (zW l Er h)) ≤
        h * (330 * vS l + 24 * cB (zW l Er (h + 1))) :=
      Nat.mul_le_mul_left _
        (by have := cB_mono (show zW l Er h ≤ zW l Er (h + 1) by omega); omega)
    have w2 := wS_le_vS l
    simp only [ewBC, cost_bind, ewBC_val, cost_pure, add_zero]
    rw [add_one_mul h]
    omega

/-- **The cost of the counted width of the actual blocks**, `h ≤ l + 10`. -/
lemma wBC_cost_le {l Er h : ℕ} (hh : h ≤ l + 10) :
    (wBC l Er h).cost ≤
      220 * vS l + 5 * cB (zR l Er) + h * (330 * vS l + 24 * cB (zW l Er h)) := by
  simp only [wBC, cost_bind, cost_pure, add_zero]
  exact ewBC_cost_le l Er h hh

lemma E0_lt (p S : ℕ) : 2 * p + 23 + S < 2 ^ (p + S + 6) := by
  have hx : p + S < 2 ^ (p + S) := Nat.lt_two_pow_self
  have e6 : 2 ^ (p + S + 6) = 2 ^ (p + S) * 64 := by rw [pow_add]; norm_num
  rw [e6]; omega

/-- **The cost of `E₀`**: three operations on numbers below `2^{p + S + 6}`. -/
lemma E0C_cost_le (p S : ℕ) : (E0C p S).cost ≤ 3 * cB (p + S + 6) := by
  have hb : 2 * p + 23 + S < 2 ^ (p + S + 6) := E0_lt p S
  have c1 : cN 2 p ≤ cB (p + S + 6) := cN_le_cB (by omega) (by omega)
  have c2 : cN (2 * p) 23 ≤ cB (p + S + 6) := cN_le_cB (by omega) (by omega)
  have c3 : cN (2 * p + 23) S ≤ cB (p + S + 6) := cN_le_cB (by omega) (by omega)
  simp only [E0C, cost_bind, Gen.mulC_cost, Gen.mulC_val, addN_cost, addN_val]
  omega

/-- **The cost of the root exponent** `E_r`. -/
lemma ErC_cost_le (l p S : ℕ) : (ErC l p S).cost ≤
    3 * cB (p + S + 6) + 90 * vS l + (l + 1) * (120 * wS l + 8 * cB (zE l (l + 1))) +
      cB (p + S + 6 + zE l (l + 1)) := by
  have hk := kk_le_self l
  have c1 := E0C_cost_le p S
  have c2 := kkC_cost_le l
  have c3 : cN (kk l) 1 ≤ cS l := cN_le_cS (le_pow5' (by omega)) (const_le (by norm_num))
  have c4 := eBC_cost_le l (kk l + 1) (by omega)
  have m1 : (kk l + 1) * (120 * wS l + 8 * cB (zE l (kk l + 1))) ≤
      (l + 1) * (120 * wS l + 8 * cB (zE l (l + 1))) :=
    Nat.mul_le_mul (by omega) (by
      have := cB_mono (show zE l (kk l + 1) ≤ zE l (l + 1) by
        unfold zE; exact Nat.add_le_add_left (Nat.mul_le_mul_right _ (by omega)) _)
      omega)
  have hE0 : E0 p S < 2 ^ (p + S + 6 + zE l (l + 1)) :=
    lt_pow_mono (E0_lt p S) (by omega)
  have heB : eB l (kk l + 1) < 2 ^ (p + S + 6 + zE l (l + 1)) :=
    lt_pow_mono (eB_lt l (kk l + 1)) (by
      unfold zE; have := Nat.mul_le_mul_right (l + 14) (show kk l + 1 ≤ l + 1 by omega); omega)
  have c5 : cN (E0 p S) (eB l (kk l + 1)) ≤ cB (p + S + 6 + zE l (l + 1)) := cN_le_cB hE0 heB
  have w1 := cS_le_wS l
  have w2 := wS_le_vS l
  simp only [ErC, cost_bind, E0C_val, kkC_val, addN_cost, addN_val, eBC_val, Gen.ltC_cost,
    cost_pure, add_zero]
  omega

end X

end Algo

end Graded
