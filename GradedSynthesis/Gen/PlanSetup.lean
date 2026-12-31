import GradedSynthesis.Gen.PlanSup
import GradedSynthesis.Gen.PlanTrie

/-!
# The public data of the recursion, computed once (Theorem 2.2)

The public data of the recursion (`Level.plan l`: the schedule of Section 5.3, the supplies of
Sections 6.3, 7.1 and 7.3 with the data of Lemma 6.2) are computed once by a counted computation,
and the generators read them in tables. The constants `sc.q` and `sharpK` of Lemma 6.2 enter as
given numbers `q₀`, `K₀`.

* `levDataC_bd`, `SupBd`, `planSpC_bd`: the sizes of the computed supplies (at most
  `NL l = 2^{7 l + 12}` tiles, at most `2 NL l + 2` bank positions per side);
* `SupT`, `supTC`: a computed supply with its bank and its router stored as binary tries
  (`Gen/PlanTrie.lean`, keys of `7 l + 14` bits); `mTC`, `nTC`: their reads (`mTC_supT`,
  `nTC_supT`);
* `PubData`, **`planC q₀ K₀ l`**: the counted public data: the top height, the leaf address split
  and, at the heights `h ≤ top`, the inner label bits, the supplies with their tries and the
  widths; `planV`, `planC_val`: its value;
* the reads at a height `h`: `gIAtC`, `kIAtC`, `LinAtC`, `widAtC`, `krAtC`, `MAtC`, `qAtC`,
  `RbAtC`, `rkAtC`, `mAtC`, `nbrAtC` (table reads up to the top height, for the inner label bits,
  the widths and `kr` up to `top + 1`, computed above) and their values at every height; for
  `q₀ = sc.q`, `K₀ = sharpK` and `l ≥ 4095` these are the data of `plan l` (`linC_val`,
  `planV_wid`, `widAtC_val`, `krAtC_val`; the supplies by `planSpC_spec`);
* **the costs of the reads** at the heights `h ≤ top` (`h ≤ top + 1` for `LinAtC`, `widAtC`,
  `krAtC`): at most `cAt l Z = (7 l + 20)(2 cB Z + 2)` when `Z ≥ Zpl q₀ K₀ l` (`gIAtC_cost_le`,
  …, `mAtC_cost_le`, `nbrAtC_cost_le`);
* **`planC_cost_le`**: the computation costs at most `setupB q₀ l Z w` for `w ≥ cB Z + 1`.
-/

namespace Graded

namespace Gen

namespace Plan

open Exec Depth Level.Pub

/-! ### Sizes of the computed supplies -/

lemma elemDataC_R (g n : ℕ) : (elemDataC g n).val.R = 2 ^ ((g + 1) / 2) * n := by
  simp [elemDataC, pow2C_val]

lemma elemDataC_tab (g n : ℕ) : (elemDataC g n).val.tab.length = 2 ^ g * n := by
  have e : (elemDataC g n).val.tab = (elemTabC g n).val := by simp [elemDataC]
  rw [e, elemTabC_val, length_bankTab]

lemma elemDataC_nbr (g n : ℕ) : (elemDataC g n).val.nbr.length = (elemDataC g n).val.R := by
  simp [elemDataC, rangeC_val', pow2C_val]

/-- **Sizes of the computed data of a packed call**: at most `2 · 2^g h + 2` positions per side,
`2^g h` table entries and one neighbour per position. -/
lemma levDataC_bd (q₀ K₀ g n : ℕ) :
    (levDataC q₀ K₀ g n).val.R ≤ 2 * (2 ^ g * n) + 2 ∧
    (levDataC q₀ K₀ g n).val.tab.length ≤ 2 ^ g * n ∧
    (levDataC q₀ K₀ g n).val.nbr.length ≤ (levDataC q₀ K₀ g n).val.R := by
  unfold levDataC
  simp only [val_bind]
  cases hs : (sharpHypC K₀ g n).val
  · simp only [Bool.false_eq_true, if_false]
    refine ⟨?_, ?_, ?_⟩
    · rw [elemDataC_R]
      have : 2 ^ ((g + 1) / 2) ≤ 2 ^ g := Nat.pow_le_pow_right (by norm_num) (by omega)
      have := Nat.mul_le_mul_right n this
      omega
    · rw [elemDataC_tab]
    · rw [elemDataC_nbr]
  · simp only [if_true, val_bind, pow2C_val]
    split
    · rename_i x hx
      rw [searchBankC_val] at hx
      obtain ⟨y, hy, rfl⟩ := Option.map_eq_some_iff.1 hx
      have hb := (BankD.searchBank_spec hy).2.2.2
      have hc := BankD.ceilSqrt_le_succ (2 ^ g * n)
      simp only [val_bind, binRtC_val, val_pure, List.length_map, List.length_range,
        length_bankTab]
      refine ⟨by omega, le_rfl, le_rfl⟩
    · simp

/-- **Sizes of a computed supply** (`l ≥ 4095`): at most `NL l = 2^{7 l + 12}` tiles, at most
`2 NL l + 2` bank positions per side and router entries, square sides at most `2^{2 l}`. -/
structure SupBd (l : ℕ) (S : SupVal) : Prop where
  MnE : S.M * S.nE ≤ NL l
  M1 : 1 ≤ S.M
  nE1 : 1 ≤ S.nE
  R : S.lev.R ≤ 2 * NL l + 2
  tab : S.lev.tab.length ≤ NL l
  nbr : S.lev.nbr.length ≤ 2 * NL l + 2
  q : S.q ≤ 2 ^ (2 * l)

lemma three_pow_le_NL (l : ℕ) : 3 * 2 ^ (l + 10) ≤ NL l := by
  unfold NL
  have a1 : 2 ^ (l + 12) ≤ 2 ^ (7 * l + 12) := Nat.pow_le_pow_right (by norm_num) (by omega)
  have a3 : 2 ^ (l + 12) = 4 * 2 ^ (l + 10) := by
    rw [show l + 12 = 2 + (l + 10) by ring, pow_add]; norm_num
  omega

/-- **The sizes of the computed supplies** at every height (`l ≥ 4095`). -/
lemma planSpC_bd {q₀ K₀ l : ℕ} (hl : 4095 ≤ l) (h : ℕ) : SupBd l (planSpC q₀ K₀ l h).val := by
  have hH := Hn_le' hl h
  have hH1 := one_le_Hn l h
  unfold planSpC
  simp only [val_bind, kkC_val, HnC_val, ltC_val]
  split
  · simp only [val_bind, subC_val, geC_val, qqC_val, nEvC_val, pow2C_val, val_pure]
    set j := kk l - h - 1
    have hq := qq_le' hl j
    have hg : ge l j ≤ 2 * l := le_trans (Nat.sub_le _ _) (ae_le' hl j)
    set nE := Supply.nEv (qq l j) (Level.Hn l h) with hnE
    have hn : nE ≤ 2 ^ (5 * l + 12) :=
      le_trans (nEv_le hq hH) (Nat.pow_le_pow_right (by norm_num) (by omega))
    have hn1 : 1 ≤ nE := by
      rw [hnE]; unfold Supply.nEv
      have : 1 ≤ qq l j := qq_pos l j
      nlinarith
    have hgn := gn_le hg hn
    obtain ⟨b1, b2, b3⟩ := levDataC_bd q₀ K₀ (ge l j) nE
    refine ⟨hgn, Nat.one_le_two_pow, hn1, ?_, ?_, ?_, hq⟩ <;> dsimp only <;> omega
  · simp only [val_bind, nEvC_val, val_pure]
    set nE := Supply.nEv 1 (Level.Hn l h) with hnE
    have hn : nE ≤ 3 * 2 ^ (l + 10) := by rw [hnE]; unfold Supply.nEv; omega
    have hnNL := three_pow_le_NL l
    have hn1 : 1 ≤ nE := by rw [hnE]; unfold Supply.nEv; omega
    have r1 := elemDataC_R 0 nE
    have r2 := elemDataC_tab 0 nE
    have r3 := elemDataC_nbr 0 nE
    simp only [zero_add, Nat.reduceDiv, pow_zero, one_mul] at r1 r2
    refine ⟨?_, le_rfl, hn1, ?_, ?_, ?_, Nat.one_le_two_pow⟩ <;> dsimp only <;> omega

/-! ### Supplies with tries -/

/-- **A computed supply with its tables as tries**: the number of groups, the square side, the
number of events, the bank side, the router levels, the bank (the pair of positions of tile `t`
of group `a` at the index `a · nE + t`) and the neighbour ranks of the router. -/
structure SupT where
  /-- The number of groups. -/
  M : ℕ
  /-- The side of the squares. -/
  q : ℕ
  /-- The number of events. -/
  nE : ℕ
  /-- The number of positions on each side of the bank. -/
  R : ℕ
  /-- The number of levels of the router. -/
  k : ℕ
  /-- The bank. -/
  mT : Trie (ℕ × ℕ)
  /-- The neighbour ranks of the router. -/
  nT : Trie ℕ

/-- A default supply (for out-of-range reads). -/
def SupT.dflt : SupT := ⟨0, 0, 0, 0, 0, .leaf, .leaf⟩

/-- The supply `S` with its tables as tries (keys of `B` bits). -/
def supT (B : ℕ) (S : SupVal) : SupT :=
  ⟨S.M, S.q, S.nE, S.lev.R, S.lev.k, trieOf B .leaf 0 S.lev.tab, trieOf B .leaf 0 S.lev.nbr⟩

/-- **The counted tries of a computed supply.** -/
def supTC (B : ℕ) (S : SupVal) : Cnt SupT := do
  let mT ← trieOfC B .leaf 0 S.lev.tab
  let nT ← trieOfC B .leaf 0 S.lev.nbr
  pure ⟨S.M, S.q, S.nE, S.lev.R, S.lev.k, mT, nT⟩

@[simp] lemma supTC_val (B : ℕ) (S : SupVal) : (supTC B S).val = supT B S := by
  simp [supTC, supT]

/-- **The counted bank of a supply with tries**: the pair of positions of tile `t` of group
`a`. -/
def mTC (B : ℕ) (T : SupT) (a t : ℕ) : Cnt (ℕ × ℕ) := do
  let i ← mulC a T.nE
  let j ← addN i t
  getTC B (0, 0) T.mT j

/-- **The counted router of a supply with tries**: the rank of the neighbour of position `r`. -/
def nTC (B : ℕ) (T : SupT) (r _k : ℕ) : Cnt ℕ := getTC B 0 T.nT r

lemma mTC_supT {B : ℕ} {S : SupVal} (hS : S.lev.tab.length ≤ 2 ^ B) {a t : ℕ}
    (hi : a * S.nE + t < 2 ^ B) : (mTC B (supT B S) a t).val = (mR S a t).val := by
  simp only [mTC, val_bind, mulC_val, addN_val, supT, mR, mRC, Gen.Bank.nthC_val]
  exact getTC_trieOf (0, 0) hS hi

lemma nTC_supT {B : ℕ} {S : SupVal} (hS : S.lev.nbr.length ≤ 2 ^ B) {r : ℕ} (hr : r < 2 ^ B)
    (k : ℕ) : (nTC B (supT B S) r k).val = (nbrR S r k).val := by
  simp only [nTC, supT, nbrR, nbrRC, Gen.Bank.nthC_val]
  exact getTC_trieOf 0 hS hr

lemma supTC_cost_le {Z : ℕ} (B : ℕ) (S : SupVal) (hB : B < 2 ^ Z)
    (h1 : S.lev.tab.length < 2 ^ Z) (h2 : S.lev.nbr.length < 2 ^ Z) :
    (supTC B S).cost ≤ (S.lev.tab.length + S.lev.nbr.length) * ((B + 2) * (2 * cB Z + 2)) := by
  simp only [supTC, cost_bind, cost_pure]
  have c1 := trieOfC_cost_le B hB (Trie.leaf : Trie (ℕ × ℕ)) 0 S.lev.tab (by omega)
  have c2 := trieOfC_cost_le B hB (Trie.leaf : Trie ℕ) 0 S.lev.nbr (by omega)
  have e : (S.lev.tab.length + S.lev.nbr.length) * ((B + 2) * (2 * cB Z + 2)) =
      S.lev.tab.length * ((B + 2) * (2 * cB Z + 2)) +
        S.lev.nbr.length * ((B + 2) * (2 * cB Z + 2)) := by ring
  omega

/-! ### The computed public data -/

/-- **The computed public data of the recursion**: the constants `q₀`, `K₀` of Lemma 6.2, the
level `l`, the key bits `B` of the tries, the leaf address split, the top height and, at every
height `h ≤ top`, the group and entry bits of the inner labels and the supply with its tries, and
at every height `h ≤ top + 1` the inner label bits and the widths. -/
structure PubData where
  /-- The lattice parameter `q` of the bank search for Lemma 6.2 (`BankD.searchBank`). -/
  q₀ : ℕ
  /-- The threshold of Lemma 6.2. -/
  K₀ : ℕ
  /-- The level. -/
  l : ℕ
  /-- The key bits of the tries. -/
  B : ℕ
  /-- The high leaf address bits. -/
  ah : ℕ
  /-- The low leaf address bits. -/
  al : ℕ
  /-- The top height. -/
  top : ℕ
  /-- The group bits of the inner labels. -/
  gI : List ℕ
  /-- The entry bits of the inner labels. -/
  kI : List ℕ
  /-- The inner label bits (up to the height `top + 1`). -/
  Lin : List ℕ
  /-- The widths (up to the height `top + 1`). -/
  wid : List ℕ
  /-- The supplies. -/
  sp : List SupT

/-- **The counted leaf width** `max (2^{ah}) (2^{al} K)` (`LeafCall.wd`). -/
def wdC (ah al K : ℕ) : Cnt ℕ := do
  let a ← pow2C ah
  let b0 ← pow2C al
  let b ← mulC b0 K
  let c ← ltC a b
  pure (if c then b else a)

@[simp] lemma wdC_val (ah al K : ℕ) : (wdC ah al K).val = LeafCall.wd ah al K := by
  simp only [wdC, val_bind, pow2C_val, mulC_val, ltC_val, val_pure, LeafCall.wd]
  by_cases h : 2 ^ ah < 2 ^ al * K
  · simp [h, max_eq_right h.le]
  · simp [h, max_eq_left (not_lt.1 h)]

/-- **The counted inner label bits** at height `h` (`Plan.Lin`): `ah + al` at the leaves, the
group and entry bits `planG + planK` of the inner label of the height below at a node. -/
def linC (l ah al h : ℕ) : Cnt ℕ := do
  let c ← eqN h 0
  if c then addN ah al else do
    let h' ← subC h 1
    let g ← planGC l h'
    let k ← planKC l h'
    addN g k

/-- **The counted widths along a list of supplies**: `w, R₀ w, R₁ R₀ w, …` (`Plan.wid`). -/
def widsC : ℕ → List SupVal → Cnt (List ℕ)
  | w, [] => do
    tick 1
    pure [w]
  | w, S :: Ss => do
    let w' ← mulC S.lev.R w
    let r ← widsC w' Ss
    tick 1
    pure (w :: r)

/-- **The counted widths above the stored ones**: the width `w` at height `i`, multiplied by the
bank sides of the supplies at heights `i, …, i + n − 1` (computed). -/
def widFromC (q₀ K₀ l : ℕ) : ℕ → ℕ → ℕ → Cnt ℕ
  | w, _, 0 => pure w
  | w, i, n + 1 => do
    let S ← planSpC q₀ K₀ l i
    let w' ← mulC S.lev.R w
    let i' ← addN i 1
    widFromC q₀ K₀ l w' i' n

/-- **The counted public data of the recursion** (computed once), with the constants `q₀`, `K₀`
of Lemma 6.2: the top height `k`, the leaf address split, at the heights `h ≤ k` the group and
entry bits of the inner labels and the supplies (Lemma 6.2) with their tries (keys of `7 l + 14`
bits), and at the heights `h ≤ k + 1` the inner label bits and the widths
`w_0 = max (2^{ah}) (2^{al} K)`, `w_{h+1} = R_h w_h`. -/
def planC (q₀ K₀ l : ℕ) : Cnt PubData := do
  let k ← kkC l
  let ah ← ahiC l
  let al ← aloC l
  let l7 ← mulC 7 l
  let B ← addN l7 14
  let k1 ← addN k 1
  let hs ← Gen.rangeC k1
  let k2 ← addN k1 1
  let hs2 ← Gen.rangeC k2
  let gI ← mapC (planGC l) hs
  let kI ← mapC (planKC l) hs
  let Lin ← mapC (linC l ah al) hs2
  let sv ← mapC (planSpC q₀ K₀ l) hs
  let sp ← mapC (supTC B) sv
  let K ← KLC l
  let w0 ← wdC ah al K
  let wid ← widsC w0 sv
  pure ⟨q₀, K₀, l, B, ah, al, k, gI, kI, Lin, wid, sp⟩

/-- The computed supplies at the heights `h ≤ kk l`. -/
def svL (q₀ K₀ l : ℕ) : List SupVal := (List.range (kk l + 1)).map fun h => (planSpC q₀ K₀ l h).val

/-- **The value of the counted public data.** -/
def planV (q₀ K₀ l : ℕ) : PubData where
  q₀ := q₀
  K₀ := K₀
  l := l
  B := 7 * l + 14
  ah := ahi l
  al := alo l
  top := kk l
  gI := (List.range (kk l + 1)).map (planG l)
  kI := (List.range (kk l + 1)).map (planK l)
  Lin := (List.range (kk l + 1 + 1)).map fun h => (linC l (ahi l) (alo l) h).val
  wid := (widsC (LeafCall.wd (ahi l) (alo l) (Round.KL l)) (svL q₀ K₀ l)).val
  sp := (svL q₀ K₀ l).map (supT (7 * l + 14))

theorem planC_val (q₀ K₀ l : ℕ) : (planC q₀ K₀ l).val = planV q₀ K₀ l := by
  simp only [planC, val_bind, kkC_val, ahiC_val, aloC_val, mulC_val, addN_val, rangeC_val',
    mapC_val, planGC_val, planKC_val, supTC_val, KLC_val, wdC_val, val_pure, planV, svL,
    List.map_map, Function.comp_def]

/-! ### Reading the public data -/

section Read

variable {q₀ K₀ l : ℕ}

@[simp] lemma planV_q₀ : (planV q₀ K₀ l).q₀ = q₀ := rfl
@[simp] lemma planV_K₀ : (planV q₀ K₀ l).K₀ = K₀ := rfl
@[simp] lemma planV_l : (planV q₀ K₀ l).l = l := rfl
@[simp] lemma planV_B : (planV q₀ K₀ l).B = 7 * l + 14 := rfl
@[simp] lemma planV_ah : (planV q₀ K₀ l).ah = ahi l := rfl
@[simp] lemma planV_al : (planV q₀ K₀ l).al = alo l := rfl
@[simp] lemma planV_top : (planV q₀ K₀ l).top = kk l := rfl

lemma getD_range_map {α : Type} (f : ℕ → α) (d : α) {n h : ℕ} (hh : h < n) :
    ((List.range n).map f).getD h d = f h := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hh]
  rfl

@[simp] lemma length_svL : (svL q₀ K₀ l).length = kk l + 1 := by simp [svL]

lemma getD_svL {h : ℕ} (hh : h ≤ kk l) :
    (svL q₀ K₀ l).getD h SupVal.dflt = (planSpC q₀ K₀ l h).val :=
  getD_range_map _ _ (by omega)

lemma mem_svL {S : SupVal} (hS : S ∈ svL q₀ K₀ l) :
    ∃ h, h ≤ kk l ∧ (planSpC q₀ K₀ l h).val = S := by
  obtain ⟨h, hh, rfl⟩ := List.mem_map.1 hS
  exact ⟨h, by simp at hh; omega, rfl⟩

lemma getD_planV_sp {h : ℕ} (hh : h ≤ kk l) :
    (planV q₀ K₀ l).sp.getD h SupT.dflt = supT (7 * l + 14) (planSpC q₀ K₀ l h).val := by
  simp only [planV, svL, List.map_map]
  exact getD_range_map _ _ (by omega)

/-- **The supply at height `h`** with its tries: read in the table up to the top height, computed
above it. -/
def supAtC (D : PubData) (h : ℕ) : Cnt SupT := do
  let c ← ltC D.top h
  if c then do
    let S ← planSpC D.q₀ D.K₀ D.l h
    supTC D.B S
  else Gen.Bank.nthC SupT.dflt D.sp h

/-- **A number of the public data at height `h`**: read in the table `L` up to the top height,
computed by `f` above it. -/
def numAtC (D : PubData) (L : List ℕ) (f : ℕ → Cnt ℕ) (h : ℕ) : Cnt ℕ := do
  let c ← ltC D.top h
  if c then f h else Gen.Bank.nthC 0 L h

/-- **A number of the public data at height `h`, stored up to the height `top + 1`**: read in the
table `L` up to `top + 1`, computed by `f` above it. -/
def numAtC1 (D : PubData) (L : List ℕ) (f : ℕ → Cnt ℕ) (h : ℕ) : Cnt ℕ := do
  let t ← addN D.top 1
  let c ← ltC t h
  if c then f h else Gen.Bank.nthC 0 L h

/-- **The counted group bits of the inner label** at height `h + 1` (`Plan.gI`). -/
def gIAtC (D : PubData) : ℕ → Cnt ℕ := numAtC D D.gI (planGC D.l)

/-- **The counted entry bits of the inner label** at height `h + 1` (`Plan.kI`). -/
def kIAtC (D : PubData) : ℕ → Cnt ℕ := numAtC D D.kI (planKC D.l)

/-- **The counted inner label bits** at height `h` (`Plan.Lin`), stored up to `top + 1`. -/
def LinAtC (D : PubData) : ℕ → Cnt ℕ := numAtC1 D D.Lin (linC D.l D.ah D.al)

/-- **The counted width** at height `h` (`Plan.wid`), stored up to `top + 1`. -/
def widAtC (D : PubData) : ℕ → Cnt ℕ := numAtC1 D D.wid fun h => do
  let K ← KLC D.l
  let w0 ← wdC D.ah D.al K
  widFromC D.q₀ D.K₀ D.l w0 0 h

/-- **The counted register count** `wid h + wid h + 1` at height `h` (`Plan.kr`). -/
def krAtC (D : PubData) (h : ℕ) : Cnt ℕ := do
  let w ← widAtC D h
  let a ← addN w w
  addN a 1

/-- **The counted number of groups** of the supply at height `h`. -/
def MAtC (D : PubData) (h : ℕ) : Cnt ℕ := do
  let T ← supAtC D h
  pure T.M

/-- **The counted square side** of the supply at height `h`. -/
def qAtC (D : PubData) (h : ℕ) : Cnt ℕ := do
  let T ← supAtC D h
  pure T.q

/-- **The counted bank side** of the supply at height `h`. -/
def RbAtC (D : PubData) (h : ℕ) : Cnt ℕ := do
  let T ← supAtC D h
  pure T.R

/-- **The counted router levels** of the supply at height `h`. -/
def rkAtC (D : PubData) (h : ℕ) : Cnt ℕ := do
  let T ← supAtC D h
  pure T.k

/-- **The counted bank** of the supply at height `h`: the pair of positions of tile `t` of group
`a`. -/
def mAtC (D : PubData) (h a t : ℕ) : Cnt (ℕ × ℕ) := do
  let T ← supAtC D h
  mTC D.B T a t

/-- **The counted router** of the supply at height `h`: the rank of the neighbour of position
`r`. -/
def nbrAtC (D : PubData) (h r k : ℕ) : Cnt ℕ := do
  let T ← supAtC D h
  nTC D.B T r k

lemma numAtC_val (D : PubData) (L : List ℕ) (f : ℕ → Cnt ℕ) (h : ℕ) :
    (numAtC D L f h).val = if D.top < h then (f h).val else L.getD h 0 := by
  unfold numAtC
  by_cases hh : D.top < h
  · simp [hh]
  · simp [hh, Gen.Bank.nthC_val]

lemma numAtC1_val (D : PubData) (L : List ℕ) (f : ℕ → Cnt ℕ) (h : ℕ) :
    (numAtC1 D L f h).val = if D.top + 1 < h then (f h).val else L.getD h 0 := by
  unfold numAtC1
  by_cases hh : D.top + 1 < h
  · simp [hh]
  · simp [hh, Gen.Bank.nthC_val]

/-- **The supply read at height `h`** is the computed supply with its tries, at every height. -/
theorem supAtC_val (h : ℕ) :
    (supAtC (planV q₀ K₀ l) h).val = supT (7 * l + 14) (planSpC q₀ K₀ l h).val := by
  unfold supAtC
  by_cases hh : kk l < h
  · simp [hh]
  · simp only [val_bind, ltC_val, planV_top, hh, decide_false, Bool.false_eq_true, if_false,
      Gen.Bank.nthC_val]
    exact getD_planV_sp (by omega)

theorem gIAtC_val (h : ℕ) : (gIAtC (planV q₀ K₀ l) h).val = planG l h := by
  unfold gIAtC
  rw [numAtC_val]
  by_cases hh : kk l < h
  · simp [hh]
  · simp only [planV_top, hh, if_false]
    exact getD_range_map _ _ (by omega)

theorem kIAtC_val (h : ℕ) : (kIAtC (planV q₀ K₀ l) h).val = planK l h := by
  unfold kIAtC
  rw [numAtC_val]
  by_cases hh : kk l < h
  · simp [hh]
  · simp only [planV_top, hh, if_false]
    exact getD_range_map _ _ (by omega)

theorem LinAtC_val (h : ℕ) : (LinAtC (planV q₀ K₀ l) h).val = (linC l (ahi l) (alo l) h).val := by
  unfold LinAtC
  rw [numAtC1_val]
  by_cases hh : kk l + 1 < h
  · simp [hh]
  · simp only [planV_top, hh, if_false]
    exact getD_range_map _ _ (by omega)

@[simp] lemma MAtC_val (h : ℕ) : (MAtC (planV q₀ K₀ l) h).val = (planSpC q₀ K₀ l h).val.M := by
  simp [MAtC, supAtC_val, supT]

@[simp] lemma qAtC_val (h : ℕ) : (qAtC (planV q₀ K₀ l) h).val = (planSpC q₀ K₀ l h).val.q := by
  simp [qAtC, supAtC_val, supT]

@[simp] lemma RbAtC_val (h : ℕ) :
    (RbAtC (planV q₀ K₀ l) h).val = (planSpC q₀ K₀ l h).val.lev.R := by
  simp [RbAtC, supAtC_val, supT]

@[simp] lemma rkAtC_val (h : ℕ) :
    (rkAtC (planV q₀ K₀ l) h).val = (planSpC q₀ K₀ l h).val.lev.k := by
  simp [rkAtC, supAtC_val, supT]

lemma NL_lt_B (l : ℕ) : 2 * NL l + 2 < 2 ^ (7 * l + 14) := by
  unfold NL
  have : 2 ^ (7 * l + 14) = 4 * 2 ^ (7 * l + 12) := by
    rw [show 7 * l + 14 = 2 + (7 * l + 12) by ring, pow_add]; norm_num
  have : 1 < 2 ^ (7 * l + 12) := Nat.one_lt_two_pow (by omega)
  omega

/-- **The bank read at height `h`** is the bank of the computed supply (`l ≥ 4095`). -/
theorem mAtC_val (hl : 4095 ≤ l) (h : ℕ) {a t : ℕ} (ha : a < (planSpC q₀ K₀ l h).val.M)
    (ht : t < (planSpC q₀ K₀ l h).val.nE) :
    (mAtC (planV q₀ K₀ l) h a t).val = (mR (planSpC q₀ K₀ l h).val a t).val := by
  have hb := planSpC_bd (q₀ := q₀) (K₀ := K₀) hl h
  have hB := NL_lt_B l
  have hi : a * (planSpC q₀ K₀ l h).val.nE + t < (planSpC q₀ K₀ l h).val.M *
      (planSpC q₀ K₀ l h).val.nE := by
    have := Nat.mul_le_mul_right (planSpC q₀ K₀ l h).val.nE (show a + 1 ≤ _ from ha)
    rw [Nat.add_mul, one_mul] at this
    omega
  simp only [mAtC, val_bind, supAtC_val, planV_B]
  exact mTC_supT (by have := hb.tab; omega) (by have := hb.MnE; omega)

/-- **The router read at height `h`** is the router of the computed supply (`l ≥ 4095`). -/
theorem nbrAtC_val (hl : 4095 ≤ l) (h : ℕ) {r : ℕ} (hr : r < (planSpC q₀ K₀ l h).val.lev.R)
    (k : ℕ) : (nbrAtC (planV q₀ K₀ l) h r k).val = (nbrR (planSpC q₀ K₀ l h).val r k).val := by
  have hb := planSpC_bd (q₀ := q₀) (K₀ := K₀) hl h
  have hB := NL_lt_B l
  simp only [nbrAtC, val_bind, supAtC_val, planV_B]
  exact nTC_supT (by have := hb.nbr; omega) (by have := hb.R; omega) k

end Read

/-! ### The values for the plan -/

/-- The widths along a list of supplies are the widths of a plan whose supplies have the same
bank sides. -/
lemma widsC_getD {l : ℕ} {P : Level.Plan l} :
    ∀ (Ss : List SupVal) (h₀ w : ℕ), w = P.wid h₀ →
      (∀ j, j < Ss.length → (Ss.getD j SupVal.dflt).lev.R = (P.sp (h₀ + j)).Rb) →
      ∀ i, i ≤ Ss.length → (widsC w Ss).val.getD i 0 = P.wid (h₀ + i)
  | [], h₀, w, hw, _, i, hi => by
    have : i = 0 := by simpa using hi
    subst this
    simp [widsC, hw]
  | S :: Ss, h₀, w, hw, hR, i, hi => by
    rcases i with _ | i
    · simp [widsC, hw]
    · have hS : S.lev.R = (P.sp h₀).Rb := by simpa using hR 0 (by simp)
      have ih := widsC_getD Ss (h₀ + 1) (S.lev.R * w) (by rw [hS, hw]; rfl)
        (fun j hj => by
          have h1 := hR (j + 1) (by simp; omega)
          rw [List.getD_cons_succ, show h₀ + (j + 1) = h₀ + 1 + j by omega] at h1
          exact h1) i (by simpa using hi)
      simp only [widsC, val_bind, mulC_val, val_pure, List.getD_cons_succ]
      rw [ih]
      congr 1
      omega


section Plan

variable {l : ℕ} (hl : 4095 ≤ l)
include hl

/-- The counted inner label bits are those of the plan. -/
theorem linC_val (h : ℕ) : (linC l (ahi l) (alo l) h).val = (plan l).Lin h := by
  rw [plan_eq hl]
  rcases h with _ | h
  · simp [linC]
    rfl
  · simp [linC]
    rfl

/-- **The stored widths are the widths of the plan** up to the height `top + 1`. -/
theorem planV_wid {h : ℕ} (hh : h ≤ kk l + 1) :
    (planV sc.q sharpK l).wid.getD h 0 = (plan l).wid h := by
  have e := widsC_getD (l := l) (P := plan l) (svL sc.q sharpK l) 0
    (LeafCall.wd (ahi l) (alo l) (Round.KL l)) (by rw [plan_eq hl]; rfl)
    (fun j hj => by
      rw [length_svL] at hj
      rw [getD_svL (by omega), zero_add]
      exact (planSpC_spec hl j).Rb_eq) h (by rw [length_svL]; exact hh)
  rw [zero_add] at e
  exact e

/-- The widths above the stored ones are those of the plan. -/
theorem widFromC_val :
    ∀ (n i w : ℕ), w = (plan l).wid i → (widFromC sc.q sharpK l w i n).val = (plan l).wid (i + n)
  | 0, i, w, hw => by simp [widFromC, hw]
  | n + 1, i, w, hw => by
    have hS := planSpC_spec hl i
    simp only [widFromC, val_bind, mulC_val, addN_val]
    rw [widFromC_val n (i + 1) _ (by rw [hS.Rb_eq, hw]; rfl)]
    congr 1
    omega

/-- **The counted widths are the widths of the plan** at every height. -/
theorem widAtC_val (h : ℕ) : (widAtC (planV sc.q sharpK l) h).val = (plan l).wid h := by
  unfold widAtC
  rw [numAtC1_val]
  by_cases hh : kk l + 1 < h
  · simp only [planV_top, hh, if_true, val_bind, KLC_val, wdC_val, planV_l, planV_ah, planV_al,
      planV_q₀, planV_K₀]
    rw [widFromC_val hl h 0 _ (by rw [plan_eq hl]; rfl), zero_add]
  · simp only [planV_top, hh, if_false]
    exact planV_wid hl (by omega)

theorem krAtC_val (h : ℕ) : (krAtC (planV sc.q sharpK l) h).val = (plan l).kr h := by
  simp only [krAtC, val_bind, addN_val, widAtC_val hl]
  rfl

end Plan

/-! ### Sizes of the widths -/

/-- The exponent `7 l² + 40 l + 45` of the bound on the widths up to the height `top + 1`. -/
def WE (l : ℕ) : ℕ := 7 * (l * l) + 40 * l + 45

/-- **The size parameter of the public data**: `Zp` of the supplies and the widths. -/
def Zpl (q₀ K₀ l : ℕ) : ℕ := Zp q₀ K₀ l + 8 * (l * l) + 64 * l + 128

lemma widsC_getD_le {X : ℕ} : ∀ (Ss : List SupVal) (w A : ℕ), w ≤ A →
    (∀ S ∈ Ss, S.lev.R ≤ X) → ∀ j, j ≤ Ss.length → (widsC w Ss).val.getD j 0 ≤ A * X ^ j
  | [], w, A, hw, _, j, hj => by
    have : j = 0 := by simpa using hj
    subst this
    simpa [widsC] using hw
  | S :: Ss, w, A, hw, hR, j, hj => by
    rcases j with _ | j
    · simpa [widsC] using hw
    · have hS := hR S List.mem_cons_self
      have ih := widsC_getD_le Ss (S.lev.R * w) (X * A) (Nat.mul_le_mul hS hw)
        (fun S' hS' => hR S' (List.mem_cons_of_mem _ hS')) j (by simpa using hj)
      simp only [widsC, val_bind, mulC_val, val_pure, List.getD_cons_succ]
      calc _ ≤ X * A * X ^ j := ih
        _ = A * X ^ (j + 1) := by ring

lemma widsC_cost_le {Z X : ℕ} (hX : X < 2 ^ Z) : ∀ (Ss : List SupVal) (w A : ℕ), w ≤ A →
    (∀ S ∈ Ss, S.lev.R ≤ X) → (∀ j, j ≤ Ss.length → A * X ^ j < 2 ^ Z) →
    (widsC w Ss).cost ≤ Ss.length * (cB Z + 1) + 1
  | [], w, A, _, _, _ => by simp [widsC]
  | S :: Ss, w, A, hw, hR, hA => by
    have hS := hR S List.mem_cons_self
    have h0 := hA 0 (by simp)
    simp only [pow_zero, mul_one] at h0
    have ih := widsC_cost_le hX Ss (S.lev.R * w) (X * A) (Nat.mul_le_mul hS hw)
      (fun S' hS' => hR S' (List.mem_cons_of_mem _ hS'))
      (fun j hj => by
        have := hA (j + 1) (by simp; omega)
        calc X * A * X ^ j = A * X ^ (j + 1) := by ring
          _ < 2 ^ Z := this)
    simp only [widsC, cost_bind, mulC_cost, mulC_val, cost_tick, cost_pure, List.length_cons]
    have c1 : cN S.lev.R w ≤ cB Z := cN_le_cB (by omega) (by omega)
    have e : (Ss.length + 1) * (cB Z + 1) + 1 = Ss.length * (cB Z + 1) + 1 + (cB Z + 1) := by
      ring
    omega

lemma ahi_le {l : ℕ} (hl : 4095 ≤ l) : ahi l ≤ 2 * l := by
  have := ae_le' hl (kk l)
  unfold ahi
  omega

lemma alo_le' {l : ℕ} (hl : 4095 ≤ l) : alo l ≤ 2 * l :=
  le_trans (alo_le hl) (ae_le' hl (kk l))

lemma wd0_le {l : ℕ} (hl : 4095 ≤ l) :
    LeafCall.wd (ahi l) (alo l) (Round.KL l) ≤ 2 ^ (12 * l + 17) := by
  have h1 := alo_le' hl
  have h3 := ahi_le hl
  have hK := KL_le' l
  unfold LeafCall.wd
  apply max_le
  · exact Nat.pow_le_pow_right (by norm_num) (by omega)
  · calc 2 ^ alo l * Round.KL l ≤ 2 ^ (2 * l) * 2 ^ (10 * l + 17) :=
          Nat.mul_le_mul (Nat.pow_le_pow_right (by norm_num) (by omega)) hK
      _ = 2 ^ (12 * l + 17) := by rw [← pow_add]; congr 1; ring

lemma AX_le {l j : ℕ} (hj : j ≤ l + 2) :
    2 ^ (12 * l + 17) * (2 ^ (7 * l + 14)) ^ j ≤ 2 ^ WE l := by
  calc 2 ^ (12 * l + 17) * (2 ^ (7 * l + 14)) ^ j
      ≤ 2 ^ (12 * l + 17) * (2 ^ (7 * l + 14)) ^ (l + 2) :=
        Nat.mul_le_mul_left _ (Nat.pow_le_pow_right Nat.one_le_two_pow hj)
    _ = 2 ^ WE l := by rw [← pow_mul, ← pow_add]; congr 1; unfold WE; ring

lemma svL_R_le {q₀ K₀ l : ℕ} (hl : 4095 ≤ l) :
    ∀ S ∈ svL q₀ K₀ l, S.lev.R ≤ 2 ^ (7 * l + 14) := by
  intro S hS
  obtain ⟨h, -, rfl⟩ := mem_svL hS
  have := (planSpC_bd (q₀ := q₀) (K₀ := K₀) hl h).R
  have := NL_lt_B l
  omega

/-- **The stored widths are below `2^{7 l² + 40 l + 45}`** (`l ≥ 4095`). -/
lemma planV_wid_le {q₀ K₀ l h : ℕ} (hl : 4095 ≤ l) (hh : h ≤ kk l + 1) :
    (planV q₀ K₀ l).wid.getD h 0 ≤ 2 ^ WE l := by
  have hk := Level.Pub.kk_le l
  have e := widsC_getD_le (X := 2 ^ (7 * l + 14)) (svL q₀ K₀ l) _ _ (wd0_le hl) (svL_R_le hl) h
    (by rw [length_svL]; exact hh)
  exact le_trans e (AX_le (by omega))

/-! ### Costs of the reads -/

/-- **The cost of one read** of the public data at a height `h ≤ top`: `(7 l + 20)(2 cB Z + 2)`,
i.e. `O(l)` operations on numbers below `2^Z`. -/
def cAt (l Z : ℕ) : ℕ := (7 * l + 20) * (2 * cB Z + 2)

lemma numAtC_cost_le {Z : ℕ} (D : PubData) (L : List ℕ) (f : ℕ → Cnt ℕ) {h : ℕ}
    (hh : h ≤ D.top) (hT : D.top < 2 ^ Z) : (numAtC D L f h).cost ≤ cB Z + (h + 1) := by
  unfold numAtC
  have hn : ¬ D.top < h := by omega
  simp only [cost_bind, ltC_cost, ltC_val, hn, decide_false, Bool.false_eq_true, if_false]
  have c1 := cN_le_cB hT (show h < 2 ^ Z by omega)
  have c2 := Gen.Bank.nthC_cost_le 0 L h
  omega

lemma numAtC1_cost_le {Z : ℕ} (D : PubData) (L : List ℕ) (f : ℕ → Cnt ℕ) {h : ℕ}
    (hh : h ≤ D.top + 1) (hT : D.top + 1 < 2 ^ Z) :
    (numAtC1 D L f h).cost ≤ 2 * cB Z + (h + 1) := by
  unfold numAtC1
  have hn : ¬ D.top + 1 < h := by omega
  simp only [cost_bind, addN_cost, addN_val, ltC_cost, ltC_val, hn, decide_false,
    Bool.false_eq_true, if_false]
  have c0 := cN_le_cB (Z := Z) (a := D.top) (b := 1) (by omega) (by omega)
  have c1 := cN_le_cB hT (show h < 2 ^ Z by omega)
  have c2 := Gen.Bank.nthC_cost_le 0 L h
  omega

lemma supAtC_cost_le {Z : ℕ} (D : PubData) {h : ℕ} (hh : h ≤ D.top) (hT : D.top < 2 ^ Z) :
    (supAtC D h).cost ≤ cB Z + (h + 1) := by
  unfold supAtC
  have hn : ¬ D.top < h := by omega
  simp only [cost_bind, ltC_cost, ltC_val, hn, decide_false, Bool.false_eq_true, if_false]
  have c1 := cN_le_cB hT (show h < 2 ^ Z by omega)
  have c2 := Gen.Bank.nthC_cost_le SupT.dflt D.sp h
  omega

section Cost

variable {q₀ K₀ l Z : ℕ} (hl : 4095 ≤ l) (hZ : Zpl q₀ K₀ l ≤ Z)
include hl hZ

lemma Zpl_Zp : Zp q₀ K₀ l ≤ Z := by unfold Zpl at hZ; omega

lemma Zpl_16 : 16 * (l + 16) ≤ Z := by
  have := Zpl_Zp hl hZ
  unfold Zp at this
  omega

lemma Zpl_WE : WE l + 2 ≤ Z := by
  have := Zpl_Zp hl hZ
  unfold Zp at this
  unfold Zpl at hZ
  unfold WE
  omega

lemma Zpl_two_pow {e : ℕ} (he : e ≤ 7 * l + 14) : 2 ^ e < 2 ^ Z := by
  have := Zpl_16 hl hZ
  exact Nat.pow_lt_pow_right (by norm_num) (by omega)

lemma Zpl_lt {n : ℕ} (hn : n ≤ 7 * l + 14) : n < 2 ^ Z :=
  lt_of_le_of_lt (self_le_two_pow n) (Zpl_two_pow hl hZ hn)

lemma Zpl_cB : l + 2 ≤ cB Z := by
  have := Zpl_16 hl hZ
  unfold cB
  nlinarith

lemma top_lt_Z : kk l < 2 ^ Z := Zpl_lt hl hZ (by have := Level.Pub.kk_le l; omega)

lemma top1_lt_Z : kk l + 1 < 2 ^ Z := Zpl_lt hl hZ (by have := Level.Pub.kk_le l; omega)

lemma cAt_ge {h : ℕ} (hh : h ≤ kk l) : cB Z + (h + 1) + 2 * cB Z ≤ cAt l Z := by
  have := Zpl_cB hl hZ
  have := Level.Pub.kk_le l
  unfold cAt
  nlinarith

lemma cAt_ge1 {h : ℕ} (hh : h ≤ kk l + 1) : 2 * cB Z + (h + 1) + 2 * cB Z ≤ cAt l Z := by
  have := Zpl_cB hl hZ
  have := Level.Pub.kk_le l
  unfold cAt
  nlinarith

theorem gIAtC_cost_le {h : ℕ} (hh : h ≤ kk l) : (gIAtC (planV q₀ K₀ l) h).cost ≤ cAt l Z :=
  le_trans (numAtC_cost_le _ _ _ hh (top_lt_Z hl hZ)) (by have := cAt_ge hl hZ hh; omega)

theorem kIAtC_cost_le {h : ℕ} (hh : h ≤ kk l) : (kIAtC (planV q₀ K₀ l) h).cost ≤ cAt l Z :=
  le_trans (numAtC_cost_le _ _ _ hh (top_lt_Z hl hZ)) (by have := cAt_ge hl hZ hh; omega)

theorem LinAtC_cost_le {h : ℕ} (hh : h ≤ kk l + 1) :
    (LinAtC (planV q₀ K₀ l) h).cost ≤ cAt l Z :=
  le_trans (numAtC1_cost_le _ _ _ hh (top1_lt_Z hl hZ)) (by have := cAt_ge1 hl hZ hh; omega)

theorem widAtC_cost_le {h : ℕ} (hh : h ≤ kk l + 1) :
    (widAtC (planV q₀ K₀ l) h).cost ≤ cAt l Z :=
  le_trans (numAtC1_cost_le _ _ _ hh (top1_lt_Z hl hZ)) (by have := cAt_ge1 hl hZ hh; omega)

lemma supAtC_cost_le' {h : ℕ} (hh : h ≤ kk l) : (supAtC (planV q₀ K₀ l) h).cost ≤ cAt l Z :=
  le_trans (supAtC_cost_le _ hh (top_lt_Z hl hZ)) (by have := cAt_ge hl hZ hh; omega)

theorem MAtC_cost_le {h : ℕ} (hh : h ≤ kk l) : (MAtC (planV q₀ K₀ l) h).cost ≤ cAt l Z := by
  simp only [MAtC, cost_bind, cost_pure, Nat.add_zero]
  exact supAtC_cost_le' hl hZ hh

theorem qAtC_cost_le {h : ℕ} (hh : h ≤ kk l) : (qAtC (planV q₀ K₀ l) h).cost ≤ cAt l Z := by
  simp only [qAtC, cost_bind, cost_pure, Nat.add_zero]
  exact supAtC_cost_le' hl hZ hh

theorem RbAtC_cost_le {h : ℕ} (hh : h ≤ kk l) : (RbAtC (planV q₀ K₀ l) h).cost ≤ cAt l Z := by
  simp only [RbAtC, cost_bind, cost_pure, Nat.add_zero]
  exact supAtC_cost_le' hl hZ hh

theorem rkAtC_cost_le {h : ℕ} (hh : h ≤ kk l) : (rkAtC (planV q₀ K₀ l) h).cost ≤ cAt l Z := by
  simp only [rkAtC, cost_bind, cost_pure, Nat.add_zero]
  exact supAtC_cost_le' hl hZ hh

theorem krAtC_cost_le {h : ℕ} (hh : h ≤ kk l + 1) :
    (krAtC (planV q₀ K₀ l) h).cost ≤ cAt l Z := by
  have hw : (widAtC (planV q₀ K₀ l) h).val = (planV q₀ K₀ l).wid.getD h 0 := by
    unfold widAtC
    rw [numAtC1_val]
    simp only [planV_top, show ¬ kk l + 1 < h by omega, if_false]
  have hW := planV_wid_le (q₀ := q₀) (K₀ := K₀) hl (show h ≤ kk l + 1 by omega)
  have hWE := Zpl_WE hl hZ
  have hW2 : 2 ^ WE l + 2 ^ WE l < 2 ^ Z := by
    have : 2 ^ (WE l + 1) < 2 ^ Z := Nat.pow_lt_pow_right (by norm_num) (by omega)
    rw [pow_succ] at this
    omega
  have c0 : (widAtC (planV q₀ K₀ l) h).cost ≤ 2 * cB Z + (h + 1) := by
    unfold widAtC; exact numAtC1_cost_le _ _ _ hh (top1_lt_Z hl hZ)
  simp only [krAtC, cost_bind, addN_cost, addN_val, hw]
  have c1 := cN_le_cB (Z := Z) (a := (planV q₀ K₀ l).wid.getD h 0)
    (b := (planV q₀ K₀ l).wid.getD h 0) (by omega) (by omega)
  have h2Z : 1 < 2 ^ Z := Nat.one_lt_two_pow (by omega)
  have c2 := cN_le_cB (Z := Z) (a := (planV q₀ K₀ l).wid.getD h 0 + (planV q₀ K₀ l).wid.getD h 0)
    (b := 1) (by omega) h2Z
  have := cAt_ge1 hl hZ hh
  omega

theorem mAtC_cost_le {h a t : ℕ} (hh : h ≤ kk l) (ha : a < (planSpC q₀ K₀ l h).val.M)
    (ht : t < (planSpC q₀ K₀ l h).val.nE) : (mAtC (planV q₀ K₀ l) h a t).cost ≤ cAt l Z := by
  have hb := planSpC_bd (q₀ := q₀) (K₀ := K₀) hl h
  have hNL : NL l < 2 ^ Z := by
    have := Zpl_two_pow hl hZ (show 7 * l + 12 ≤ 7 * l + 14 by omega); unfold NL; exact this
  have hi : a * (planSpC q₀ K₀ l h).val.nE + t < (planSpC q₀ K₀ l h).val.M *
      (planSpC q₀ K₀ l h).val.nE := by
    have := Nat.mul_le_mul_right (planSpC q₀ K₀ l h).val.nE (show a + 1 ≤ _ from ha)
    rw [Nat.add_mul, one_mul] at this
    omega
  have hMn := hb.MnE
  have hM1 := hb.M1
  simp only [mAtC, cost_bind, supAtC_val, planV_B, mTC, mulC_cost, mulC_val, addN_cost,
    addN_val, supT]
  have c0 := supAtC_cost_le (planV q₀ K₀ l) (h := h) hh (top_lt_Z hl hZ)
  have hnE : (planSpC q₀ K₀ l h).val.nE ≤ NL l :=
    le_trans (Nat.le_mul_of_pos_left _ hM1) hMn
  have haM : a < NL l := lt_of_lt_of_le ha (le_trans (Nat.le_mul_of_pos_right _ hb.nE1) hMn)
  have c1 := cN_le_cB (Z := Z) (a := a) (b := (planSpC q₀ K₀ l h).val.nE) (by omega) (by omega)
  have c2 := cN_le_cB (Z := Z) (a := a * (planSpC q₀ K₀ l h).val.nE) (b := t) (by omega)
    (by omega)
  have c3 := getTC_cost_le (Z := Z) (7 * l + 14) ((0 : ℕ), (0 : ℕ))
    (trieOf (7 * l + 14) Trie.leaf 0 (planSpC q₀ K₀ l h).val.lev.tab)
    (a * (planSpC q₀ K₀ l h).val.nE + t) (Zpl_lt hl hZ le_rfl) (by omega)
  have := cAt_ge hl hZ hh
  have e : cAt l Z = (7 * l + 14 + 1) * (2 * cB Z + 2) + 5 * (2 * cB Z + 2) := by
    unfold cAt; ring
  have := Zpl_cB hl hZ
  have := Level.Pub.kk_le l
  omega

theorem nbrAtC_cost_le {h r : ℕ} (hh : h ≤ kk l) (hr : r < 2 ^ (7 * l + 14)) (k : ℕ) :
    (nbrAtC (planV q₀ K₀ l) h r k).cost ≤ cAt l Z := by
  simp only [nbrAtC, cost_bind, supAtC_val, planV_B, nTC, supT]
  have c0 := supAtC_cost_le (planV q₀ K₀ l) (h := h) hh (top_lt_Z hl hZ)
  have c3 := getTC_cost_le (Z := Z) (7 * l + 14) (0 : ℕ)
    (trieOf (7 * l + 14) Trie.leaf 0 (planSpC q₀ K₀ l h).val.lev.nbr) r (Zpl_lt hl hZ le_rfl)
    (lt_trans hr (Zpl_two_pow hl hZ le_rfl))
  have e : cAt l Z = (7 * l + 14 + 1) * (2 * cB Z + 2) + 5 * (2 * cB Z + 2) := by
    unfold cAt; ring
  have := Zpl_cB hl hZ
  have := Level.Pub.kk_le l
  omega

end Cost

/-! ### The cost of the computation of the public data -/

lemma planG_le {l : ℕ} (hl : 4095 ≤ l) (h : ℕ) : planG l h ≤ 2 * l := by
  unfold planG
  split_ifs
  · exact le_trans (Nat.sub_le _ _) (ae_le' hl _)
  · omega

lemma planK_le {l : ℕ} (hl : 4095 ≤ l) (h : ℕ) : planK l h ≤ 4 * l := by
  unfold planK
  split_ifs
  · unfold ee
    have := ce_le hl (kk l - h - 1)
    omega
  · omega

lemma linC_cost_le {l Z h : ℕ} (hl : 4095 ≤ l) (hZ : 16 * (l + 16) ≤ Z) (hh : h ≤ l + 2) :
    (linC l (ahi l) (alo l) h).cost ≤ 158 * U l Z := by
  have u1 := cB_le_U l Z
  have c0 := cN_le_U (a := h) (b := 0) hZ (nb_small (by omega)) (nb_small (by omega))
  unfold linC
  simp only [cost_bind, eqN_cost, eqN_val]
  split
  · have := cN_le_U (a := ahi l) (b := alo l) hZ (nb_small (by have := ahi_le hl; omega))
      (nb_small (by have := alo_le' hl; omega))
    simp only [addN_cost]
    omega
  · simp only [cost_bind, subC_cost, subC_val, planGC_val, planKC_val, addN_cost]
    have d1 := cN_le_U (a := h) (b := 1) hZ (nb_small (by omega)) (nb_small (by omega))
    have d2 := planGC_cost_le hl hZ (h := h - 1) (by omega)
    have d3 := planKC_cost_le hl hZ (h := h - 1) (by omega)
    have d4 := cN_le_U (a := planG l (h - 1)) (b := planK l (h - 1)) hZ
      (nb_small (by have := planG_le hl (h - 1); omega))
      (nb_small (by have := planK_le hl (h - 1); omega))
    omega

lemma wdC_cost_le {Z ah al K : ℕ} (hah : 2 ^ ah < 2 ^ Z) (hal : 2 ^ al < 2 ^ Z) (hK : K < 2 ^ Z)
    (hb : 2 ^ al * K < 2 ^ Z) : (wdC ah al K).cost ≤ (ah + al + 2) * cB Z := by
  simp only [wdC, cost_bind, pow2C_val, mulC_cost, mulC_val, ltC_cost, cost_pure]
  have c1 := pow2C_cost_le' (Z := Z) ah hah
  have c2 := pow2C_cost_le' (Z := Z) al hal
  have c3 := cN_le_cB hal hK
  have c4 := cN_le_cB hah hb
  have e : (ah + al + 2) * cB Z = ah * cB Z + al * cB Z + cB Z + cB Z := by ring
  omega

/-- The bound on the cost of the tries of one supply. -/
def trB (l Z : ℕ) : ℕ := (3 * NL l + 2) * ((7 * l + 16) * (2 * cB Z + 2))

/-- **The cost bound of the computation of the public data**: for each of the `kk l + 1 ≤ l + 2`
heights the supply (`spB`), its tries (`trB`) and the exponents of the schedule, and the leaf
data. -/
def setupB (q₀ l Z w : ℕ) : ℕ := (l + 3) * (spB q₀ l Z w + 400 * U l Z + trB l Z + 4 * w)

section SetupCost

variable {q₀ K₀ l Z : ℕ} (hl : 4095 ≤ l) (hZ : Zpl q₀ K₀ l ≤ Z)
include hl hZ

lemma supTC_cost_le' (h : ℕ) : (supTC (7 * l + 14) (planSpC q₀ K₀ l h).val).cost ≤ trB l Z := by
  have hb := planSpC_bd (q₀ := q₀) (K₀ := K₀) hl h
  have hB := NL_lt_B l
  have hNB := Zpl_two_pow hl hZ (show 7 * l + 14 ≤ 7 * l + 14 from le_rfl)
  have c := supTC_cost_le (Z := Z) (7 * l + 14) (planSpC q₀ K₀ l h).val (Zpl_lt hl hZ le_rfl)
    (by have := hb.tab; omega) (by have := hb.nbr; omega)
  rw [show 7 * l + 14 + 2 = 7 * l + 16 by ring] at c
  refine le_trans c (Nat.mul_le_mul_right _ ?_)
  have := hb.tab
  have := hb.nbr
  omega

/-- **The cost of the computation of the public data** (`l ≥ 4095`, `Z ≥ Zpl`,
`w ≥ cB Z + 1`). -/
theorem planC_cost_le {w : ℕ} (hw : cB Z + 1 ≤ w) : (planC q₀ K₀ l).cost ≤ setupB q₀ l Z w := by
  have hZp := Zpl_Zp hl hZ
  have hZ16 := Zpl_16 hl hZ
  have hWE := Zpl_WE hl hZ
  have hk := Level.Pub.kk_le l
  have u1 := cB_le_U l Z
  have c1 := kkC_cost_le hl hZ16
  have c2 := ahiC_cost_le hl hZ16
  have c3 := aloC_cost_le hl hZ16
  have c4 : cN 7 l ≤ cB Z := cN_le_U hZ16 (nb_small (by omega)) (nb_small (by omega))
  have c5 : cN (7 * l) 14 ≤ cB Z := cN_le_U hZ16 (nb_small (by omega)) (nb_small (by omega))
  have c6 : cN (kk l) 1 ≤ cB Z := cN_le_U hZ16 (nb_small (by omega)) (nb_small (by omega))
  have c7 : (Gen.rangeC (kk l + 1)).cost ≤ (kk l + 1) * cB Z :=
    rangeC_cost_le' (Zpl_lt hl hZ (by omega))
  have c6' : cN (kk l + 1) 1 ≤ cB Z := cN_le_U hZ16 (nb_small (by omega)) (nb_small (by omega))
  have c7' : (Gen.rangeC (kk l + 1 + 1)).cost ≤ (kk l + 1 + 1) * cB Z :=
    rangeC_cost_le' (Zpl_lt hl hZ (by omega))
  have c8 := mapC_cost_le (planGC l) (List.range (kk l + 1)) (B := 101 * U l Z)
    fun h hh => planGC_cost_le hl hZ16 (by simp at hh; omega)
  have c9 := mapC_cost_le (planKC l) (List.range (kk l + 1)) (B := 54 * U l Z)
    fun h hh => planKC_cost_le hl hZ16 (by simp at hh; omega)
  have c10 := mapC_cost_le (linC l (ahi l) (alo l)) (List.range (kk l + 1 + 1))
    (B := 158 * U l Z) fun h hh => linC_cost_le hl hZ16 (by simp at hh; omega)
  have c11 := mapC_cost_le (planSpC q₀ K₀ l) (List.range (kk l + 1)) (B := spB q₀ l Z w)
    fun h hh => planSpC_cost_le hl (by simp at hh; omega) hw hZp
  have c12 := mapC_cost_le (supTC (7 * l + 14)) (svL q₀ K₀ l) (B := trB l Z) fun S hS => by
    obtain ⟨h, -, rfl⟩ := mem_svL hS
    exact supTC_cost_le' hl hZ h
  have c13 := KLC_cost_le hl hZ16
  have ha := ahi_le hl
  have hb := alo_le' hl
  have hK := KL_le' l
  have p1 : 2 ^ ahi l < 2 ^ Z := Nat.pow_lt_pow_right (by norm_num) (by omega)
  have p2 : 2 ^ alo l < 2 ^ Z := Nat.pow_lt_pow_right (by norm_num) (by omega)
  have p3 : Round.KL l < 2 ^ Z :=
    lt_of_le_of_lt hK (Nat.pow_lt_pow_right (by norm_num) (by omega))
  have p4 : 2 ^ alo l * Round.KL l < 2 ^ Z := by
    have : 2 ^ alo l * Round.KL l ≤ 2 ^ (2 * l) * 2 ^ (10 * l + 17) :=
      Nat.mul_le_mul (Nat.pow_le_pow_right (by norm_num) hb) hK
    rw [← pow_add] at this
    exact lt_of_le_of_lt this (Nat.pow_lt_pow_right (by norm_num) (by omega))
  have c14 := wdC_cost_le p1 p2 p3 p4
  have c14' : (ahi l + alo l + 2) * cB Z ≤ U l Z := le_U_of_le (by omega)
  have c15 := widsC_cost_le (X := 2 ^ (7 * l + 14)) (Zpl_two_pow hl hZ le_rfl) (svL q₀ K₀ l) _ _
    (wd0_le hl) (svL_R_le hl) (fun j hj => by
      rw [length_svL] at hj
      exact lt_of_le_of_lt (AX_le (by omega)) (Nat.pow_lt_pow_right (by norm_num) (by omega)))
  simp only [List.length_range, length_svL] at c8 c9 c10 c11 c12 c15
  simp only [svL] at c12 c15
  unfold planC
  simp only [cost_bind, kkC_val, ahiC_val, aloC_val, mulC_val, addN_val, rangeC_val', mapC_val,
    KLC_val, wdC_val, cost_pure, mulC_cost, addN_cost, supTC_val]
  have hcB := four_le_cB Z
  have k1 : (kk l + 1) * cB Z + (kk l + 1 + 1) * cB Z + (kk l + 1) * (101 * U l Z + 1) +
      (kk l + 1) * (54 * U l Z + 1) + (kk l + 1 + 1) * (158 * U l Z + 1) +
      (kk l + 1) * (spB q₀ l Z w + 1) + (kk l + 1) * (trB l Z + 1) + (kk l + 1) * (cB Z + 1) =
      (kk l + 1) * (spB q₀ l Z w + 313 * U l Z + trB l Z + 3 * cB Z + 6) +
        (158 * U l Z + 1) + cB Z := by ring
  have k2 : (kk l + 1) * (spB q₀ l Z w + 313 * U l Z + trB l Z + 3 * cB Z + 6) ≤
      (kk l + 1) * (spB q₀ l Z w + 400 * U l Z + trB l Z + 4 * w) :=
    Nat.mul_le_mul_left _ (by omega)
  have k3 : (kk l + 1) * (spB q₀ l Z w + 400 * U l Z + trB l Z + 4 * w) ≤
      (l + 2) * (spB q₀ l Z w + 400 * U l Z + trB l Z + 4 * w) :=
    Nat.mul_le_mul_right _ (by omega)
  have k4 : setupB q₀ l Z w = (l + 2) * (spB q₀ l Z w + 400 * U l Z + trB l Z + 4 * w) +
      (spB q₀ l Z w + 400 * U l Z + trB l Z + 4 * w) := by unfold setupB; ring
  rw [k4]
  linarith

end SetupCost

end Plan

end Gen

end Graded
