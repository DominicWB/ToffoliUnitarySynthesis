import GradedSynthesis.Gen.Prg
import GradedSynthesis.Gen.PrgMap
import GradedSynthesis.Gen.BasicCtrl
import GradedSynthesis.Gen.LvlExt
import GradedSynthesis.Gen.BankBase

/-!
# The correction rules of the phase-state consumptions (Eqs. (161) and (222); Theorem 2.2)

Every consumption of a phase state in the circuits of Sections 6 and 7 corrects the outcome `s`
of its measurement by the word-register correction of Eq. (161), whose loader reads the
correction word `((Q + Qᵀ) s, sᵀ Q s)` of the outer label from the table `Q` of quadratic forms
through the indicators of the label (Eq. (222), `Ext.corrLoad`). A **correction rule** `CRule` is
the finite datum of one such correction: the label widths `Lr`, `Lc`, `Li`, the number `m` of
measured bits, the table `Q` as a list of bits, and the wires of the indicators, of the word
registers, of the auxiliary wire and of the data register, as natural numbers.

* `CRule.corrC x s`: **the counted correction gates** of the outcome `s`, by the generators of
  the word correction and of the loader (`Gen.wordCorrR`, `Gen.corrLoadR`), with table lookups;
* `CRule.corrC_val_eq`: they are the word-register correction `Circ.wordCorr` of the loader
  `Ext.corrLoad` of the table and the wires of the rule;
* `CRule.corrC_cost_le`: their cost is at most `cbound (size x)`, a fixed polynomial in the
  size of the rule (its nominal table size, its widths and its data);
* `CRule.sem`: the semantics of the rules (`RuleSem`) used by the descriptions and the controller.
-/

namespace Graded

namespace Gen

open Exec Gen.Ext Gen.Bank

/-- **A correction rule**: label widths, number of measured bits, table of quadratic forms
(entry `Q a l b i j` at the ranks of the labels) and the wires of the correction. -/
structure CRule where
  /-- Width of the row label. -/
  Lr : ℕ
  /-- Width of the column label. -/
  Lc : ℕ
  /-- Width of the internal label. -/
  Li : ℕ
  /-- Number of measured bits. -/
  m : ℕ
  /-- The table of quadratic forms: `Q a l b i j` at `Q[a][l][b][i][j]` (ranks of the labels). -/
  Q : List (List (List (List (List Bool))))
  /-- The combined indicators, by rank of `(a, b)`. -/
  g : List ℕ
  /-- The column indicators, by rank. -/
  C : List ℕ
  /-- The word registers of the read, by rank of `(l, k)`. -/
  wd : List ℕ
  /-- The auxiliary wire. -/
  aux : ℕ
  /-- The target word register. -/
  c : List ℕ
  /-- The scalar wire. -/
  c₀ : ℕ
  /-- The data register of the consumption. -/
  o : List ℕ

namespace CRule

variable (x : CRule)

/-- A table entry by the ranks of the labels. -/
def look (Q : List (List (List (List (List Bool))))) (a l b i j : ℕ) : Bool :=
  ((((Q.getD a []).getD l []).getD b []).getD i []).getD j false

/-- The quadratic forms of the table. -/
def Qf :
    Bits (Fin x.Lr) → Bits (Fin x.Lc) → Bits (Fin x.Li) → Matrix (Fin x.m) (Fin x.m) (ZMod 2) :=
  fun a l b i j => if look x.Q (Rk.rk a) (Rk.rk l) (Rk.rk b) i j then 1 else 0

/-- The combined indicators. -/
def gf : Bits (Fin x.Lr) × Bits (Fin x.Li) → ℕ := fun p => x.g.getD (Rk.rk p) 0
/-- The column indicators. -/
def Cf : Bits (Fin x.Lc) → ℕ := fun l => x.C.getD (Rk.rk l) 0
/-- The word registers of the read. -/
def wdf : Bits (Fin x.Lc) × Fin (x.m + 1) → ℕ := fun q => x.wd.getD (Rk.rk q) 0
/-- The target word register. -/
def cf : Fin x.m → ℕ := fun i => x.c.getD i 0
/-- The data register. -/
def of : Fin x.m → ℕ := fun i => x.o.getD i 0

/-! ### The counted lookups -/

/-- A table entry, counted. -/
def QR (a l b i j : ℕ) : Cnt Bool := do
  let q₁ ← nthC [] x.Q a
  let q₂ ← nthC [] q₁ l
  let q₃ ← nthC [] q₂ b
  let q₄ ← nthC [] q₃ i
  nthC false q₄ j

/-- The combined indicators, counted. -/
def gR (r : ℕ) : Cnt ℕ := nthC 0 x.g r
/-- The column indicators, counted. -/
def CR (r : ℕ) : Cnt ℕ := nthC 0 x.C r
/-- The word registers, counted. -/
def wdR (r : ℕ) : Cnt ℕ := nthC 0 x.wd r
/-- The target word, counted. -/
def cR (r : ℕ) : Cnt ℕ := nthC 0 x.c r
/-- The data register, counted. -/
def oR (r : ℕ) : Cnt ℕ := nthC 0 x.o r

/-- An observed bit, counted. -/
def sR (s : Bits (Fin x.m)) (j : ℕ) : Cnt Bool := do
  tick 1
  pure (if h : j < x.m then s ⟨j, h⟩ else false)

/-- **The counted correction gates of the outcome `s`.** -/
def corrC (s : Bits (Fin x.m)) : Cnt (List (Gate ℕ)) :=
  wordCorrR (fun s => corrLoadR x.Lr x.Lc x.Li x.m x.QR x.gR x.CR x.wdR x.aux x.cR x.c₀ (x.sR s))
    x.m x.cR x.c₀ x.oR s

/-! ### Values -/

lemma QR_val (a : Bits (Fin x.Lr)) (l : Bits (Fin x.Lc)) (b : Bits (Fin x.Li)) (i j : Fin x.m) :
    (x.QR (Rk.rk a) (Rk.rk l) (Rk.rk b) i j).val = decide (x.Qf a l b i j = 1) := by
  simp only [QR, val_bind, nthC_val, Qf, look]
  split_ifs <;> simp_all

/-- **The counted corrections are the word-register correction of the loader of the rule.** -/
theorem corrC_val_eq (s : Bits (Fin x.m)) :
    (x.corrC s).val = Circ.wordCorr (Ext.corrLoad x.Qf x.gf x.Cf x.wdf x.aux x.cf x.c₀)
      x.cf x.c₀ x.of s := by
  have hld : (corrLoadR x.Lr x.Lc x.Li x.m x.QR x.gR x.CR x.wdR (id x.aux) x.cR (id x.c₀)
      (x.sR s)).val = (Ext.corrLoad x.Qf x.gf x.Cf x.wdf x.aux x.cf x.c₀ s).map (Gate.map id) :=
    corrLoadR_val id x.Qf x.gf x.Cf x.wdf x.aux x.cf x.c₀ s x.QR x.gR x.CR x.wdR x.cR (x.sR s)
      (fun a l b i j => x.QR_val a l b i j)
      (fun j => by simp [sR, j.isLt])
      (fun p => by simp [gR, gf]) (fun l => by simp [CR, Cf]) (fun q => by simp [wdR, wdf])
      (fun i => by simp [cR, cf])
  have h := wordCorrR_val id (Ext.corrLoad x.Qf x.gf x.Cf x.wdf x.aux x.cf x.c₀) x.cf x.c₀ x.of s
    (fun s => corrLoadR x.Lr x.Lc x.Li x.m x.QR x.gR x.CR x.wdR x.aux x.cR x.c₀ (x.sR s))
    x.cR x.oR s hld (fun i => by simp [cR, cf]) (fun i => by simp [oR, of])
  have e : ∀ l : List (Gate ℕ), l.map (Gate.map id) = l := fun l => by
    have : Gate.map (id : ℕ → ℕ) = id := funext Gate.map_id'
    rw [this, List.map_id]
  rw [e] at h
  exact h

/-! ### Costs -/

/-- The cost expression of the loader (`corrLoadR_cost_le`) with `A = 2^{Lr} 2^{Li}` and
`B = 2^{Lc} (m + 1)`. -/
def eLoad (Z Lc m A B cq cs cg cc cw cc' : ℕ) : ℕ :=
  cB Z + ((6 * Z + 3) * cB Z +
    ((A + B) * cB Z + A * (2 * Z + 1) +
      A * (B * (Z * (2 * (4 * cB Z + (cB Z + m * (cB Z +
        m * (cB Z + cq + cs + 1) + cs + 2 * cq + cs + 1))) + 3) + cw + 2) +
        (2 * B + 4) * (cg + 5) + Z * (4 * B + 8) + 1)) +
    ((Lc + 1) * cB Z + B * (3 * cB Z + cc + cw + (cB Z + cc') + 1)) +
    (6 * (A * B) + B + 2))

lemma eLoad_mono {Z Lc m A B cq cs cg cc cw cc' Z' Lc' m' A' B' cq' cs' cg' cc₁ cw' cc'' : ℕ}
    (h1 : Z ≤ Z') (h2 : Lc ≤ Lc') (h3 : m ≤ m') (h4 : A ≤ A') (h5 : B ≤ B') (h6 : cq ≤ cq')
    (h7 : cs ≤ cs') (h8 : cg ≤ cg') (h9 : cc ≤ cc₁) (h10 : cw ≤ cw') (h11 : cc' ≤ cc'') :
    eLoad Z Lc m A B cq cs cg cc cw cc' ≤ eLoad Z' Lc' m' A' B' cq' cs' cg' cc₁ cw' cc'' := by
  have hc := cB_mono h1
  unfold eLoad
  gcongr

/-- The operand size of a rule: `Lr + Lc + Li + 2 m + 4`. -/
def zR : ℕ := x.Lr + x.Lc + x.Li + 2 * x.m + 4

/-- The nominal table size `2^{Lr} 2^{Li} · 2^{Lc} (m + 1) · (m + 1)`. -/
def tN : ℕ := 2 ^ x.Lr * 2 ^ x.Li * (2 ^ x.Lc * (x.m + 1)) * (x.m + 1)

/-- The data length of a list of wires: one symbol per bit, one separator per entry. -/
def wlen (l : List ℕ) : ℕ := (l.map fun w => Nat.size w + 1).sum

/-- **The size of a rule**: its nominal table size, its operand size and the lengths of its
data. -/
def size : ℕ :=
  x.tN + x.zR +
    (x.Q.map fun q => (q.map fun q => (q.map fun q => (q.map List.length).sum).sum).sum).sum +
    wlen x.g + wlen x.C + wlen x.wd + wlen x.c + wlen x.o +
    Nat.size x.aux + Nat.size x.c₀

/-- **The cost bound of the corrections** of a rule of size `n`. -/
def cbound (n : ℕ) : ℕ :=
  eLoad n n n n n (5 * n) 1 n n n n + 3 * (6 * (n * n) + n) +
    n * (cB n + n + n + 3) + 5

lemma tN_pos : 0 < x.tN := by unfold tN; positivity

lemma two_pow_lt_zR_aux : 2 ^ x.Lr * 2 ^ x.Li * (2 ^ x.Lc * (x.m + 1)) * (x.m + 1) <
    2 ^ x.zR := by
  have h1 : x.m + 1 ≤ 2 ^ x.m := Nat.lt_two_pow_self
  have h2 : (2 : ℕ) ^ x.zR = 2 ^ x.Lr * 2 ^ x.Li * (2 ^ x.Lc * 2 ^ x.m) * 2 ^ x.m * 16 := by
    unfold zR; rw [show x.Lr + x.Lc + x.Li + 2 * x.m + 4 = x.Lr + x.Li + (x.Lc + x.m) + x.m + 4
      by ring]; rw [pow_add, pow_add, pow_add, pow_add, pow_add]; norm_num
  rw [h2]
  have hA : 0 < 2 ^ x.Lr * 2 ^ x.Li := by positivity
  have hc : 0 < 2 ^ x.Lc := by positivity
  calc 2 ^ x.Lr * 2 ^ x.Li * (2 ^ x.Lc * (x.m + 1)) * (x.m + 1)
      ≤ 2 ^ x.Lr * 2 ^ x.Li * (2 ^ x.Lc * 2 ^ x.m) * 2 ^ x.m := by gcongr
    _ < _ := by
      have : 0 < 2 ^ x.Lr * 2 ^ x.Li * (2 ^ x.Lc * 2 ^ x.m) * 2 ^ x.m := by positivity
      omega

lemma tN_lt : x.tN < 2 ^ x.zR := x.two_pow_lt_zR_aux

lemma le_size_tN : x.tN ≤ x.size := by unfold size; omega
lemma le_size_zR : x.zR ≤ x.size := by unfold size; omega

lemma le_tN_A : 2 ^ x.Lr * 2 ^ x.Li ≤ x.tN := by
  unfold tN
  have h1 : 1 ≤ 2 ^ x.Lc * (x.m + 1) := Nat.one_le_iff_ne_zero.2 (by positivity)
  calc 2 ^ x.Lr * 2 ^ x.Li = 2 ^ x.Lr * 2 ^ x.Li * 1 * 1 := by ring
    _ ≤ _ := by gcongr; omega

lemma le_tN_B : 2 ^ x.Lc * (x.m + 1) ≤ x.tN := by
  unfold tN
  have h1 : 1 ≤ 2 ^ x.Lr * 2 ^ x.Li := Nat.one_le_iff_ne_zero.2 (by positivity)
  calc 2 ^ x.Lc * (x.m + 1) = 1 * (2 ^ x.Lc * (x.m + 1)) * 1 := by ring
    _ ≤ _ := by gcongr; omega

lemma le_tN_Lc : 2 ^ x.Lc ≤ x.tN :=
  (Nat.le_mul_of_pos_right _ (by omega)).trans x.le_tN_B

lemma le_tN_m : x.m + 1 ≤ x.tN :=
  (Nat.le_mul_of_pos_left _ (by positivity)).trans x.le_tN_B

lemma le_tN_Li : 2 ^ x.Li ≤ x.tN :=
  (Nat.le_mul_of_pos_left _ (by positivity)).trans x.le_tN_A

lemma le_tN_Lr : 2 ^ x.Lr ≤ x.tN :=
  (Nat.le_mul_of_pos_right _ (by positivity)).trans x.le_tN_A

lemma cN_le {a b : ℕ} (ha : a ≤ x.tN) (hb : b ≤ x.tN) : cN a b ≤ cB x.zR :=
  cN_le_cB (lt_of_le_of_lt ha x.tN_lt) (lt_of_le_of_lt hb x.tN_lt)

/-- The cost of a table entry. -/
lemma QR_cost_le {a l b i j : ℕ} (ha : a < 2 ^ x.Lr) (hl : l < 2 ^ x.Lc) (hb : b < 2 ^ x.Li)
    (hi : i < x.m) (hj : j < x.m) : (x.QR a l b i j).cost ≤ 5 * x.tN := by
  have h1 := nthC_cost_le [] x.Q a
  have h2 := nthC_cost_le [] (x.Q.getD a []) l
  have h3 := nthC_cost_le [] ((x.Q.getD a []).getD l []) b
  have h4 := nthC_cost_le [] (((x.Q.getD a []).getD l []).getD b []) i
  have h5 := nthC_cost_le false ((((x.Q.getD a []).getD l []).getD b []).getD i []) j
  have t1 := x.le_tN_Lr
  have t2 := x.le_tN_Lc
  have t3 := x.le_tN_Li
  have t4 := x.le_tN_m
  simp only [QR, cost_bind, nthC_val]
  omega

lemma corrLoadR_val_length (s : Bits (Fin x.m)) :
    (corrLoadR x.Lr x.Lc x.Li x.m x.QR x.gR x.CR x.wdR x.aux x.cR x.c₀ (x.sR s)).val.length ≤
      6 * (2 ^ x.Lr * 2 ^ x.Li * (2 ^ x.Lc * (x.m + 1))) + 2 ^ x.Lc * (x.m + 1) := by
  simp only [corrLoadR, val_bind, addN_val]
  exact length_extReadR_le _ _ _ _ _ _ _ _ _ _

/-- **The cost of the corrections of a rule** is at most `cbound (size x)`. -/
theorem corrC_cost_le (s : Bits (Fin x.m)) : (x.corrC s).cost ≤ cbound x.size := by
  have hZ := x.tN_lt
  have hA := x.le_tN_A
  have hB := x.le_tN_B
  have hLc := x.le_tN_Lc
  have hm := x.le_tN_m
  have hT := x.le_size_tN
  have hzs := x.le_size_zR
  have hz2 : 2 ≤ x.zR := by unfold zR; omega
  have hlr : x.Lr + 1 ≤ x.zR := by unfold zR; omega
  have hlc : x.Lc + 1 ≤ x.zR := by unfold zR; omega
  have hli : x.Li + 1 ≤ x.zR := by unfold zR; omega
  have hA' : 2 ^ x.Lr * 2 ^ x.Li < 2 ^ x.zR := lt_of_le_of_lt hA hZ
  have hB' : 2 ^ x.Lc * (x.m + 1) < 2 ^ x.zR := lt_of_le_of_lt hB hZ
  have hm' : x.m < 2 ^ x.zR := by omega
  have hload := corrLoadR_cost_le (Z := x.zR) x.Lr x.Lc x.Li x.m x.QR x.gR x.CR x.wdR x.aux x.cR
    x.c₀ (x.sR s) (cq := 5 * x.tN) (cs := 1)
    (cg := 2 ^ x.Lr * 2 ^ x.Li) (cc := 2 ^ x.Lc) (cw := 2 ^ x.Lc * (x.m + 1)) (cc' := x.m)
    hz2 hlr hlc hli hA' hB'
    (fun a l b i j ha hl hb hi hj => x.QR_cost_le ha hl hb hi hj)
    (fun j _ => by simp [sR])
    (fun r hr => (nthC_cost_le 0 x.g r).trans (by omega))
    (fun r hr => (nthC_cost_le 0 x.C r).trans (by omega))
    (fun r hr => (nthC_cost_le 0 x.wd r).trans (by omega))
    (fun r hr => (nthC_cost_le 0 x.c r).trans (by omega))
  have hload' : (corrLoadR x.Lr x.Lc x.Li x.m x.QR x.gR x.CR x.wdR x.aux x.cR x.c₀
      (x.sR s)).cost ≤ eLoad x.zR x.Lc x.m (2 ^ x.Lr * 2 ^ x.Li) (2 ^ x.Lc * (x.m + 1))
        (5 * x.tN) 1 (2 ^ x.Lr * 2 ^ x.Li) (2 ^ x.Lc)
        (2 ^ x.Lc * (x.m + 1)) x.m := by
    unfold eLoad; exact hload
  have h := wordCorrR_cost_le (Z := x.zR)
    (fun s => corrLoadR x.Lr x.Lc x.Li x.m x.QR x.gR x.CR x.wdR x.aux x.cR x.c₀ (x.sR s))
    x.m x.cR x.c₀ x.oR s _ _ x.m x.m hm' hload' (x.corrLoadR_val_length s)
    (fun i hi => (nthC_cost_le 0 x.c i).trans (by omega))
    (fun i hi => (nthC_cost_le 0 x.o i).trans (by omega))
  refine h.trans ?_
  unfold cbound
  have hcB := cB_mono hzs
  have e1 : eLoad x.zR x.Lc x.m (2 ^ x.Lr * 2 ^ x.Li) (2 ^ x.Lc * (x.m + 1))
      (5 * x.tN) 1 (2 ^ x.Lr * 2 ^ x.Li) (2 ^ x.Lc)
      (2 ^ x.Lc * (x.m + 1)) x.m ≤ eLoad x.size x.size x.size x.size x.size
      (5 * x.size) 1 x.size x.size x.size x.size :=
    eLoad_mono hzs (by omega) (by omega) (by omega) (by omega) (by omega) le_rfl (by omega)
      (by omega) (by omega) (by omega)
  have e2 : 3 * (6 * (2 ^ x.Lr * 2 ^ x.Li * (2 ^ x.Lc * (x.m + 1))) + 2 ^ x.Lc * (x.m + 1)) ≤
      3 * (6 * (x.size * x.size) + x.size) := by
    have := Nat.mul_le_mul (hA.trans hT) (hB.trans hT); omega
  have e3 : x.m * (cB x.zR + x.m + x.m + 3) ≤ x.size * (cB x.size + x.size + x.size + 3) :=
    Nat.mul_le_mul (by omega) (by omega)
  omega

/-- **The semantics of the correction rules.** -/
def sem : RuleSem CRule ℕ where
  m := CRule.m
  corr x s := (x.corrC s).val
  corrC x s := x.corrC s
  corrC_val _ _ := rfl
  size := CRule.size
  bound := cbound
  corrC_cost x s := x.corrC_cost_le s

/-! ### The rule of a consumption of the construction -/

section OfAbs

variable {ι : Type} (f : ι → ℕ) (Lr Lc Li m : ℕ)
  (Q : Bits (Fin Lr) → Bits (Fin Lc) → Bits (Fin Li) → Matrix (Fin m) (Fin m) (ZMod 2))
  (g : Bits (Fin Lr) × Bits (Fin Li) → ι) (C : Bits (Fin Lc) → ι)
  (wd : Bits (Fin Lc) × Fin (m + 1) → ι) (aux : ι) (c : Fin m → ι) (c₀ : ι) (o : Fin m → ι)

/-- **The rule of a correction of the construction**, with its wires numbered by `f`: the table
in the order of the ranks of the labels, the wire families in the order of the ranks. -/
noncomputable def ofAbs : CRule where
  Lr := Lr
  Lc := Lc
  Li := Li
  m := m
  Q := List.ofFn fun a : Fin (Rk.card (Bits (Fin Lr))) => List.ofFn fun l : Fin (Rk.card
    (Bits (Fin Lc))) => List.ofFn fun b : Fin (Rk.card (Bits (Fin Li))) =>
      List.ofFn fun i : Fin m => List.ofFn fun j : Fin m =>
        decide (Q (Rk.unrk a) (Rk.unrk l) (Rk.unrk b) i j = 1)
  g := List.ofFn fun r : Fin (Rk.card (Bits (Fin Lr) × Bits (Fin Li))) => f (g (Rk.unrk r))
  C := List.ofFn fun r : Fin (Rk.card (Bits (Fin Lc))) => f (C (Rk.unrk r))
  wd := List.ofFn fun r : Fin (Rk.card (Bits (Fin Lc) × Fin (m + 1))) => f (wd (Rk.unrk r))
  aux := f aux
  c := List.ofFn fun i => f (c i)
  c₀ := f c₀
  o := List.ofFn fun i => f (o i)

lemma getD_ofFn' {α : Type*} {n : ℕ} (F : Fin n → α) (i : Fin n) (d : α) :
    (List.ofFn F).getD i d = F i := by
  simp [List.getD_eq_getElem?_getD]

lemma look_ofAbs (a : Bits (Fin Lr)) (l : Bits (Fin Lc)) (b : Bits (Fin Li)) (i j : Fin m) :
    look (ofAbs f Lr Lc Li m Q g C wd aux c c₀ o).Q (Rk.rk a) (Rk.rk l) (Rk.rk b) i j =
      decide (Q a l b i j = 1) := by
  simp only [look, ofAbs, getD_ofFn', Rk.unrk_rk]

lemma zmod2_ite (z : ZMod 2) : (if decide (z = 1) then (1 : ZMod 2) else 0) = z := by
  fin_cases z <;> decide

lemma ofAbs_Qf : (ofAbs f Lr Lc Li m Q g C wd aux c c₀ o).Qf = Q := by
  funext (a : Bits (Fin Lr)) (l : Bits (Fin Lc)) (b : Bits (Fin Li)) (i : Fin m) (j : Fin m)
  show (if look (ofAbs f Lr Lc Li m Q g C wd aux c c₀ o).Q (Rk.rk a) (Rk.rk l) (Rk.rk b) i j
    then (1 : ZMod 2) else 0) = Q a l b i j
  rw [look_ofAbs, zmod2_ite]

lemma ofAbs_gf : (ofAbs f Lr Lc Li m Q g C wd aux c c₀ o).gf = f ∘ g := by
  funext (p : Bits (Fin Lr) × Bits (Fin Li))
  show (List.ofFn fun r : Fin (Rk.card (Bits (Fin Lr) × Bits (Fin Li))) => f (g (Rk.unrk r))).getD
    (Rk.rk p) 0 = f (g p)
  rw [getD_ofFn', Rk.unrk_rk]

lemma ofAbs_Cf : (ofAbs f Lr Lc Li m Q g C wd aux c c₀ o).Cf = f ∘ C := by
  funext (l : Bits (Fin Lc))
  show (List.ofFn fun r : Fin (Rk.card (Bits (Fin Lc))) => f (C (Rk.unrk r))).getD
    (Rk.rk l) 0 = f (C l)
  rw [getD_ofFn', Rk.unrk_rk]

lemma ofAbs_wdf : (ofAbs f Lr Lc Li m Q g C wd aux c c₀ o).wdf = f ∘ wd := by
  funext (q : Bits (Fin Lc) × Fin (m + 1))
  show (List.ofFn fun r : Fin (Rk.card (Bits (Fin Lc) × Fin (m + 1))) => f (wd (Rk.unrk r))).getD
    (Rk.rk q) 0 = f (wd q)
  rw [getD_ofFn', Rk.unrk_rk]

lemma ofAbs_cf : (ofAbs f Lr Lc Li m Q g C wd aux c c₀ o).cf = f ∘ c := by
  funext (i : Fin m)
  show (List.ofFn fun i : Fin m => f (c i)).getD i 0 = f (c i)
  rw [getD_ofFn']

lemma ofAbs_of : (ofAbs f Lr Lc Li m Q g C wd aux c c₀ o).of = f ∘ o := by
  funext (i : Fin m)
  show (List.ofFn fun i : Fin m => f (o i)).getD i 0 = f (o i)
  rw [getD_ofFn']

/-- **The counted corrections of the rule of a correction of the construction** are its gates
with the wires numbered by `f`. -/
theorem corrC_ofAbs (s : Bits (Fin m)) :
    ((ofAbs f Lr Lc Li m Q g C wd aux c c₀ o).corrC s).val =
      (Circ.wordCorr (Ext.corrLoad Q g C wd aux c c₀) c c₀ o s).map (Gate.map f) := by
  set x := ofAbs f Lr Lc Li m Q g C wd aux c c₀ o
  have hQ : ∀ (a : Bits (Fin Lr)) (l : Bits (Fin Lc)) (b : Bits (Fin Li)) (i j : Fin m),
      (x.QR (Rk.rk a) (Rk.rk l) (Rk.rk b) i j).val = decide (Q a l b i j = 1) := by
    intro a l b i j
    rw [show (x.QR (Rk.rk a) (Rk.rk l) (Rk.rk b) i j).val =
        look x.Q (Rk.rk a) (Rk.rk l) (Rk.rk b) i j by simp only [QR, val_bind, nthC_val]; rfl]
    exact look_ofAbs f Lr Lc Li m Q g C wd aux c c₀ o a l b i j
  have hg : ∀ p, (x.gR (Rk.rk p)).val = f (g p) := fun p => by
    rw [show (x.gR (Rk.rk p)).val = x.gf p by simp only [gR, nthC_val]; rfl]
    exact congrFun (ofAbs_gf f Lr Lc Li m Q g C wd aux c c₀ o) p
  have hC : ∀ l, (x.CR (Rk.rk l)).val = f (C l) := fun l => by
    rw [show (x.CR (Rk.rk l)).val = x.Cf l by simp only [CR, nthC_val]; rfl]
    exact congrFun (ofAbs_Cf f Lr Lc Li m Q g C wd aux c c₀ o) l
  have hwd : ∀ q, (x.wdR (Rk.rk q)).val = f (wd q) := fun q => by
    rw [show (x.wdR (Rk.rk q)).val = x.wdf q by simp only [wdR, nthC_val]; rfl]
    exact congrFun (ofAbs_wdf f Lr Lc Li m Q g C wd aux c c₀ o) q
  have hc : ∀ i : Fin m, (x.cR i).val = f (c i) := fun i => by
    rw [show (x.cR i).val = x.cf i by simp only [cR, nthC_val]; rfl]
    exact congrFun (ofAbs_cf f Lr Lc Li m Q g C wd aux c c₀ o) i
  have ho : ∀ i : Fin m, (x.oR i).val = f (o i) := fun i => by
    rw [show (x.oR i).val = x.of i by simp only [oR, nthC_val]; rfl]
    exact congrFun (ofAbs_of f Lr Lc Li m Q g C wd aux c c₀ o) i
  have hs : ∀ j : Fin m, (x.sR s j).val = s j := fun j => by
    have hj : (j : ℕ) < x.m := j.isLt
    simp only [sR, val_bind, val_pure, dif_pos hj]
    rfl
  have hld := corrLoadR_val f Q g C wd aux c c₀ s x.QR x.gR x.CR x.wdR x.cR (x.sR s) hQ hs hg hC
    hwd hc
  exact wordCorrR_val f (Ext.corrLoad Q g C wd aux c c₀) c c₀ o s
    (fun s => corrLoadR x.Lr x.Lc x.Li x.m x.QR x.gR x.CR x.wdR x.aux x.cR x.c₀ (x.sR s))
    x.cR x.oR s hld hc ho

/-- **A consumption of the construction as a description**: the consumption on the registers
`r`, `o'` with the correction of the table `Q` expands, through the rule `ofAbs`, to the
consumption with its wires numbered by `f`. -/
theorem circ_feed_ofAbs [DecidableEq ι] (r o' : Fin m → ι) :
    Prg.circ sem (Prg.feed (List.ofFn (f ∘ r)) (List.ofFn (f ∘ o'))
      (ofAbs f Lr Lc Li m Q g C wd aux c c₀ o)) =
      (Circ.feedWith r o' (Circ.wordCorr (Ext.corrLoad Q g C wd aux c c₀) c c₀ o)).map f := by
  have hl : (List.ofFn (f ∘ r)).length = sem.m (ofAbs f Lr Lc Li m Q g C wd aux c c₀ o) ∧
      (List.ofFn (f ∘ o')).length = sem.m (ofAbs f Lr Lc Li m Q g C wd aux c c₀ o) := by
    simp [sem, ofAbs]
  rw [Circ.map_feedWith]
  simp only [Prg.circ, dif_pos hl]
  have e1 : ∀ (l : Fin m → ι) (h : (List.ofFn (f ∘ l)).length = m),
      Prg.reg (List.ofFn (f ∘ l)) h = f ∘ l := fun l h => by
    funext i; simp [Prg.reg]
  congr 1
  · exact e1 r hl.1
  · exact e1 o' hl.2
  · funext s
    exact corrC_ofAbs f Lr Lc Li m Q g C wd aux c c₀ o s

end OfAbs

end CRule

end Gen

end Graded
