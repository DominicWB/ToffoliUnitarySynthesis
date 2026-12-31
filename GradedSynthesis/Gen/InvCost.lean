import GradedSynthesis.Gen.InvSize

/-!
# The cost of the supply stage of an invocation (Theorem 2.2)

The cost of the counted supply stage `supR` (Gen/InvSup.lean) of the description of an invocation
(Section 7, Proposition 6.3 and Eq. (221)), for counted families whose evaluations at arguments
below `2^Z` cost at most `cn` (the numbered wire families) or `cD` (the plan data), and a
correction table of cost at most `cQ`:

* `Aff`, `Aff.split`: bounds affine in the cost of the numbering, `E (a + b) = E a + b (E 1 − E 0)`;
* cost bounds with arguments restricted to the range used: `bkR_cost_le'` (the placement of the
  packed bank), `decR_cost_le'` (the decoders), `ruleR_cost_le` (the correction rule);
* `SupFit`: the size conditions; **`supCost`**, **`supR_cost_le`**: the supply stage.
-/

set_option linter.unusedSectionVars false

namespace Graded

namespace Gen

namespace InvG

open Exec Graded.Level Graded.Round Graded.Depth Graded.Prog Graded.Supply Graded.Bank

/-! ### Bounds affine in the cost of the numbering -/

/-- **A bound affine in its argument**: `E (a + b) + E 0 = E a + E b`. -/
def Aff (E : ℕ → ℕ) : Prop := ∀ a b, E (a + b) + E 0 = E a + E b

lemma Aff.add_mul_eq {E : ℕ → ℕ} (hE : Aff E) (a : ℕ) :
    ∀ b, E (a + b) + b * E 0 = E a + b * E 1
  | 0 => by simp
  | b + 1 => by
    have h1 := hE (a + b) 1
    have h2 := Aff.add_mul_eq hE a b
    show E (a + b + 1) + (b + 1) * E 0 = E a + (b + 1) * E 1
    rw [Nat.succ_mul, Nat.succ_mul]
    omega

lemma Aff.zero_le_one {E : ℕ → ℕ} (hE : Aff E) : E 0 ≤ E 1 := by
  by_contra hlt
  have hlt' : E 1 + 1 ≤ E 0 := by omega
  have h := hE.add_mul_eq 0 (E 0 + 1)
  rw [Nat.zero_add] at h
  have := Nat.mul_le_mul_left (E 0 + 1) hlt'
  rw [Nat.mul_add, Nat.mul_one] at this
  omega

/-- **An affine bound splits** into its value at `a` and `b` times its slope. -/
lemma Aff.split {E : ℕ → ℕ} (hE : Aff E) (a b : ℕ) : E (a + b) = E a + b * (E 1 - E 0) := by
  have h := hE.add_mul_eq a b
  have h01 := hE.zero_le_one
  have : b * (E 1 - E 0) + b * E 0 = b * E 1 := by
    rw [← Nat.mul_add, Nat.sub_add_cancel h01]
  omega

/-! ### Cost bounds with restricted arguments -/

/-- The cost of the placement of the packed bank, for numberings of cost at most `ce` on the
ranks of the registers and `cf` on the ranks of the scratch, at an argument placed in the
registers or the scratch. -/
theorem bkR_cost_le' {Z ce cf SB : ℕ} (Lx M q H w : ℕ) (eR fR : ℕ → Cnt ℕ) (r : ℕ)
    (hZ : Level.USup.bkBound (Lx + M) q H w + (r + r) < 2 ^ Z)
    (hv : (Level.USup.bankLocR Lx M q H w r).val < Rk.card (Graded.Supply.Reg (Lx + M) q H w) + SB)
    (he : ∀ v, v < Rk.card (Graded.Supply.Reg (Lx + M) q H w) → (eR v).cost ≤ ce)
    (hf : ∀ s, s < SB → (fR s).cost ≤ cf) :
    (Level.USup.bkR Lx M q H w eR fR r).cost ≤ 50 * cB Z + ce + cf := by
  have h1 := Level.USup.bankLocR_cost_le (Z := Z) Lx M q H w r hZ
  have h2 := Level.USup.bankLocR_val_le Lx M q H w r
  have h3 := Level.USup.regCardR_cost_le (Z := Z) (Lx + M) q H w (by omega)
  have h4 := Level.USup.regCardR_val (Lx + M) q H w
  simp only [Rk.card_sum, Rk.card_prod, Rk.card_fin] at h4 hv he
  dsimp only [Level.USup.bkBound] at hZ h2
  simp only [Level.USup.bkR, cost_bind, addN_cost, addN_val, ltC_cost, ltC_val, subC_cost,
    subC_val, Gen.Level.CWg.cost_ite, decide_eq_true_eq]
  generalize (Level.USup.bankLocR Lx M q H w r).val = v at *
  generalize (Level.USup.regCardR (Lx + M) q H w).val = cR at *
  split_ifs with hc
  · have h5 := he v (by omega)
    cn_bounds
    omega
  · have h6 := hf (v - cR) (by omega)
    cn_bounds
    omega

/-- The cost of the decoders, with the costs of the composite address functions bounded on the
addresses used. -/
theorem decR_cost_le' {Z : ℕ} (g k : ℕ) (gBR eBR indR pIR encGR encR : ℕ → Cnt ℕ)
    {cg ce c1 c2 : ℕ} (hg : g + 1 ≤ Z) (hk : k + 1 ≤ Z)
    (hgB : ∀ i, i < g → (gBR i).cost ≤ cg) (heB : ∀ i, i < k → (eBR i).cost ≤ ce)
    (h1 : ∀ r, r < 2 ^ g → (encGR r).cost + (indR (encGR r).val).cost ≤ c1)
    (h2 : ∀ r, r < 2 ^ k → (encR r).cost + (pIR (encR r).val).cost ≤ c2) :
    (Level.USup.ULay.decR g k gBR eBR indR pIR encGR encR).cost ≤
      2 ^ (g + 1) * (cg + c1 + (g + 1) * (8 * cB Z + 8)) +
        2 ^ (k + 1) * (ce + c2 + (k + 1) * (8 * cB Z + 8)) + 2 ^ (g + 1) := by
  simp only [Level.USup.ULay.decR, cost_bind, appendC_cost]
  have e1 := decoderR_cost_le (Z := Z) g gBR (fun r => do let m ← encGR r; indR m) cg c1 hg hgB
    (fun r hr => by
      simp only [cost_bind]
      exact h1 r hr)
  have e2 := decoderR_cost_le (Z := Z) k eBR (fun r => do let p ← encR r; pIR p) ce c2 hk heB
    (fun r hr => by
      simp only [cost_bind]
      exact h2 r hr)
  have hl : (decoderR g gBR fun r => do let m ← encGR r; indR m).val.length + 1 ≤ 2 ^ (g + 1) := by
    rw [length_decoderR']
    have := Nat.one_le_two_pow (n := g + 1)
    omega
  omega

/-- The cost bound of the counted correction rule. -/
def ruleC (Lr Lc Li m Z c co cQ : ℕ) : ℕ :=
  cQ + (Lr + Lc + Li) * cB Z + 3 * cB Z +
    2 ^ Lr * 2 ^ Li * (cB Z + c + 1) + 2 ^ Lc * (cB Z + c + 1) +
    2 ^ Lc * (m + 1) * (cB Z + c + 1) + c + m * (cB Z + c + 1) + c + m * (cB Z + co + 1)

/-- **The cost of the counted correction rule**: the table, the three powers, the loops over the
wires of the rule. -/
theorem ruleR_cost_le {Z : ℕ} (Lr Lc Li m : ℕ) (QtR : Cnt (List (List (List (List (List Bool))))))
    (gN CN wdN : ℕ → Cnt ℕ) (auxN : Cnt ℕ) (tgN : ℕ → Cnt ℕ) (t0N : Cnt ℕ) (oN : ℕ → Cnt ℕ)
    {c co cQ : ℕ} (hLr : Lr + 1 ≤ Z) (hLc : Lc + 1 ≤ Z) (hLi : Li + 1 ≤ Z)
    (hG : 2 ^ Lr * 2 ^ Li < 2 ^ Z) (hW : 2 ^ Lc * (m + 1) < 2 ^ Z)
    (hQ : QtR.cost ≤ cQ) (hg : ∀ r, r < 2 ^ Lr * 2 ^ Li → (gN r).cost ≤ c)
    (hC : ∀ r, r < 2 ^ Lc → (CN r).cost ≤ c) (hwd : ∀ r, r < 2 ^ Lc * (m + 1) → (wdN r).cost ≤ c)
    (haux : auxN.cost ≤ c) (htg : ∀ r, r < m → (tgN r).cost ≤ c) (ht0 : t0N.cost ≤ c)
    (ho : ∀ r, r < m → (oN r).cost ≤ co) :
    (ruleR Lr Lc Li m QtR gN CN wdN auxN tgN t0N oN).cost ≤ ruleC Lr Lc Li m Z c co cQ := by
  have p1 : 2 ^ Lr ≤ 2 ^ Lr * 2 ^ Li := Nat.le_mul_of_pos_right _ (Nat.two_pow_pos _)
  have p2 : 2 ^ Li ≤ 2 ^ Lr * 2 ^ Li := Nat.le_mul_of_pos_left _ (Nat.two_pow_pos _)
  have p3 : 2 ^ Lc ≤ 2 ^ Lc * (m + 1) := Nat.le_mul_of_pos_right _ (by omega)
  have p4 : m + 1 ≤ 2 ^ Lc * (m + 1) := Nat.le_mul_of_pos_left _ (Nat.two_pow_pos _)
  have c1 := pow2C_cost_le Lr
  have c2 := pow2C_cost_le Lc
  have c3 := pow2C_cost_le Li
  have d1 : Lr * cB (Lr + 1) ≤ Lr * cB Z := Nat.mul_le_mul_left _ (cB_mono hLr)
  have d2 : Lc * cB (Lc + 1) ≤ Lc * cB Z := Nat.mul_le_mul_left _ (cB_mono hLc)
  have d3 : Li * cB (Li + 1) ≤ Li * cB Z := Nat.mul_le_mul_left _ (cB_mono hLi)
  have f1 := forC_cost_le (Z := Z) (2 ^ Lr * 2 ^ Li) gN hG hg
  have f2 := forC_cost_le (Z := Z) (2 ^ Lc) CN (by omega) hC
  have f3 := forC_cost_le (Z := Z) (2 ^ Lc * (m + 1)) wdN hW hwd
  have f4 := forC_cost_le (Z := Z) m tgN (by omega) htg
  have f5 := forC_cost_le (Z := Z) m oN (by omega) ho
  have e1 : cN (2 ^ Lr) (2 ^ Li) ≤ cB Z := cN_le_cB (by omega) (by omega)
  have e2 : cN m 1 ≤ cB Z := cN_le_cB (by omega) (by omega)
  have e3 : cN (2 ^ Lc) (m + 1) ≤ cB Z := cN_le_cB (by omega) (by omega)
  simp only [ruleR, cost_bind, cost_pure, pow2C_val, mulC_cost, mulC_val, addN_cost, addN_val]
  unfold ruleC
  have : (Lr + Lc + Li) * cB Z = Lr * cB Z + Lc * cB Z + Li * cB Z := by ring
  have q1 := c1.trans d1
  have q2 := c2.trans d2
  have q3 := c3.trans d3
  clear p1 p2 p3 p4 c1 c2 c3 d1 d2 d3 hG hW hg hC hwd htg ho hLr hLc hLi
  omega

/-! ### The supply stage -/

/-- **The size conditions of the supply stage** of numbers `N` for operands below `2^Z`. -/
structure SupFit (N : SupN) (Z : ℕ) : Prop where
  two : 2 ≤ Z
  g : N.g + 1 ≤ Z
  k : N.k + 1 ≤ Z
  rk : 2 * N.rk + 2 ≤ Z
  Lr : N.Lr + 1 ≤ Z
  Lc : N.Lc + 1 ≤ Z
  Li : N.Li + 1 ≤ Z
  reg : Gen.Supply.regCard (N.Lr + N.Lc + N.Li + N.M) N.q (N.B * N.s) N.w < 2 ^ Z
  hw : N.B * N.s + (N.w + N.w) + 3 < 2 ^ Z
  ev : N.q * N.q + (N.q + N.q) + N.B * N.s < 2 ^ Z
  bk : Level.USup.bkBound (N.Lr + N.Lc + N.Li + N.M) N.q (N.B * N.s) N.w +
      2 * (4 * (nEv N.q (N.B * N.s) * N.w) + N.M + 2 * (N.Rb * N.w) +
        BatchW.ancN N.rk N.Rb + N.w) < 2 ^ Z
  ev1 : nEv N.q (N.B * N.s) + 1 < 2 ^ Z
  Rb : 3 * N.Rb + 3 < 2 ^ Z
  G : 2 ^ N.Lr * 2 ^ N.Li < 2 ^ Z
  W : 2 ^ N.Lc * (N.m + 1) < 2 ^ Z
  T : N.B * N.s * (3 * (N.w + N.w)) < 2 ^ Z
  w6 : 3 * (N.w + N.w) < 2 ^ Z
  Bs : N.B + N.s < 2 ^ Z

/-- The cost bound of an evaluation of a family of the placement of the packed bank. -/
def bkC (Z cn : ℕ) : ℕ := 53 * cB Z + cn + cn

lemma pkOff_bk_cost_le {Z c o w j i : ℕ} (bk : ℕ → Cnt ℕ) (hx : o + (i + w * j) < 2 ^ Z)
    (hw : w < 2 ^ Z) (hj : j < 2 ^ Z) (hbk : (bk (o + (i + w * j))).cost ≤ c) :
    (pkOffR o w j i >>= bk).cost ≤ 3 * cB Z + c := by
  have e : (pkOffR o w j i).cost = cN w j + (cN i (w * j) + cN o (i + w * j)) := by
    simp only [pkOffR, cost_bind, mulC_cost, mulC_val, addN_cost, addN_val]
  rw [cost_bind, pkOffR_val, e]
  have c1 : cN w j ≤ cB Z := cN_le_cB hw hj
  have c2 : cN i (w * j) ≤ cB Z := cN_le_cB (by omega) (by omega)
  have c3 : cN o (i + w * j) ≤ cB Z := cN_le_cB (by omega) (by omega)
  omega

lemma add_bk_cost_le {Z c o a : ℕ} (bk : ℕ → Cnt ℕ) (hx : o + a < 2 ^ Z)
    (hbk : (bk (o + a)).cost ≤ c) : (addN o a >>= bk).cost ≤ cB Z + c := by
  rw [cost_bind, addN_val, addN_cost]
  have := cN_le_cB (Z := Z) (a := o) (b := a) (by omega) (by omega)
  omega

lemma idx_lt {i w t n : ℕ} (hi : i < w) (ht : t < n) : i + w * t < n * w := by
  have : w * (t + 1) ≤ w * n := Nat.mul_le_mul_left _ ht
  rw [Nat.mul_succ, Nat.mul_comm w n] at this
  omega

/-! ### The families of the placement of the packed bank -/

section BankCost

open Graded.Supply (nEv PkB PkS Reg)

variable {Lx M q H w Rb nA : ℕ} (eN sN : ℕ → Cnt ℕ) {Z ce cf : ℕ}
  (hZ : Level.USup.bkBound (Lx + M) q H w +
    2 * (4 * (nEv q H * w) + M + 2 * (Rb * w) + nA + w) < 2 ^ Z)
  (he : ∀ v, v < Rk.card (Reg (Lx + M) q H w) → (eN v).cost ≤ ce)
  (hs : ∀ s, s < Rk.card (PkS q H w Rb nA) → (sN s).cost ≤ cf)
include hZ he hs

lemma bk_cost_le (x : PkB M q H w Rb nA)
    (hx : Level.USup.pkbNum x ≤ 4 * (nEv q H * w) + M + 2 * (Rb * w) + nA + w) :
    (Level.USup.bkR Lx M q H w eN sN (Level.USup.pkbNum x)).cost ≤ 50 * cB Z + ce + cf := by
  refine bkR_cost_le' (SB := Rk.card (PkS q H w Rb nA)) Lx M q H w eN sN _ (by omega) ?_ he hs
  rw [Level.USup.bankLocR_val]
  have := (Rk.rk (Graded.Level.USup.bankLoc Lx M q H w Rb nA x)).isLt
  simpa only [Rk.card_sum] using this

lemma fam_cost_le (x : PkB M q H w Rb nA) {o j i : ℕ}
    (hx : o + (i + w * j) = Level.USup.pkbNum x)
    (hb : o + (i + w * j) ≤ 4 * (nEv q H * w) + M + 2 * (Rb * w) + nA + w) (hj : j < 2 ^ Z) :
    (pkOffR o w j i >>= Level.USup.bkR Lx M q H w eN sN).cost ≤
      3 * cB Z + (50 * cB Z + ce + cf) := by
  have hw : w < 2 ^ Z := by dsimp only [Level.USup.bkBound] at hZ; omega
  refine pkOff_bk_cost_le _ (by omega) hw hj ?_
  rw [hx]
  exact bk_cost_le eN sN hZ he hs x (by omega)

lemma famA_cost_le (x : PkB M q H w Rb nA) {o a : ℕ} (hx : o + a = Level.USup.pkbNum x)
    (hb : o + a ≤ 4 * (nEv q H * w) + M + 2 * (Rb * w) + nA + w) :
    (addN o a >>= Level.USup.bkR Lx M q H w eN sN).cost ≤ cB Z + (50 * cB Z + ce + cf) := by
  refine add_bk_cost_le _ (by omega) ?_
  rw [hx]
  exact bk_cost_le eN sN hZ he hs x (by omega)

end BankCost

/-- The cost of an evaluation of the counted bank register. -/
lemma bankRegR_cost_le' {Z c Rb w i : ℕ} (Pl : BankPl) (hRb : Rb < 2 ^ Z) (hw : w < 2 ^ Z)
    (hRw : Rb * w + Rb * w < 2 ^ Z) (hi : i < Rb * w + Rb * w)
    (hL : ∀ r j, r < Rb → j < w → (Pl.bL r j).cost ≤ c)
    (hR : ∀ r j, r < Rb → j < w → (Pl.bR r j).cost ≤ c) :
    (bankRegR Rb w Pl i).cost ≤ 5 * cB Z + c := by
  have c1 : cN Rb w ≤ cB Z := cN_le_cB hRb hw
  have c2 : cN i (Rb * w) ≤ cB Z := cN_le_cB (by omega) (by omega)
  simp only [bankRegR, cost_bind, mulC_cost, mulC_val, ltC_cost, ltC_val]
  split
  · rename_i hc
    simp only [decide_eq_true_eq] at hc
    have := Gen.Bank.bankLR_cost_le (R := Rb) (q := w) (Z := Z) (c := c) (bLR := Pl.bL) (p := i)
      hc (by omega) hL
    omega
  · rename_i hc
    simp only [decide_eq_true_eq] at hc
    simp only [cost_bind, subC_cost, subC_val]
    have := Gen.Bank.bankRR_cost_le (R := Rb) (q := w) (Z := Z) (c := c) (bRR := Pl.bR)
      (p := i - Rb * w) (by omega) (by omega) hR
    omega

lemma feedR_cost (m : ℕ) (rN oN : ℕ → Cnt ℕ) (xR : Cnt CRule) :
    (feedR m rN oN xR).cost = (forC m rN).cost + ((forC m oN).cost + xR.cost) := by
  simp only [feedR, cost_bind, cost_pure, Nat.add_zero]

/-- **The cost bound of the supply stage**: the label sums, the decoders and their reversal, the
Hadamards, the copies and their reversal, the offsets of the bank, the bank preparation and its
reversal, the consumption (its two registers and its correction rule), the reversal of the
triples. -/
def supCost (N : SupN) (Z cn cD cQ : ℕ) : ℕ :=
  4 * cB Z +
  (2 ^ (N.g + 1) * (cn + (cD + (cB Z + cn)) + (N.g + 1) * (8 * cB Z + 8)) +
    2 ^ (N.k + 1) * (cn + (cD + (cB Z + cn)) + (N.k + 1) * (8 * cB Z + 8)) + 2 ^ (N.g + 1)) +
  ((2 ^ (N.g + 1) - 1) + (2 ^ (N.k + 1) - 1)) +
  (N.B * N.s + 1) * (N.w + N.w + 1) * (60 * cB Z + 3 * cn + 20) +
  (N.B * N.s + 1) * ((N.q + 1) * (N.q + 1)) * (N.w + N.w + 1) * (150 * cB Z + 15 * cn + 60) +
  (6 * (N.q * N.q) + N.B * N.s * (N.w + N.w) * (3 * (N.q * N.q) + 2 * N.q)) +
  12 * cB Z +
  Gen.Bank.preB N.M N.Rb (nEv N.q (N.B * N.s)) N.w N.rk Z (bkC Z cn + cD) +
  (2 * (nEv N.q (N.B * N.s) * N.w) + BatchW.ancN N.rk N.Rb * N.M +
      2 * (N.w * (2 * nEv N.q (N.B * N.s) + 6 * (N.rk * 2 ^ N.rk) + 3 * N.Rb))) +
  cB Z +
  (N.m * (cB Z + cn + 1) + (N.m * (cB Z + (5 * cB Z + bkC Z cn) + 1) +
    ruleC N.Lr N.Lc N.Li N.m Z cn (5 * cB Z + bkC Z cn) cQ)) +
  cn +
  (3 * cB Z + N.B * N.s * (3 * (N.w + N.w)) *
    (cB Z + (2 * cB Z + 6 * cB Z + 1) + (18 * cB Z + 2 * (13 * cB Z + cn) + 6 * cB Z + 1) + 7))

/-- The placement of the packed bank in the supply stage. -/
abbrev supBk (N : SupN) (F : SupF) : BankPl :=
  bankPlL (N.Lr + N.Lc + N.Li) N.M N.q (N.B * N.s) N.w N.Rb F.e F.s

section SupParts

variable (N : SupN) (F : SupF) {Z cn : ℕ}
  (hZb : Level.USup.bkBound (N.Lr + N.Lc + N.Li + N.M) N.q (N.B * N.s) N.w +
    2 * (4 * (nEv N.q (N.B * N.s) * N.w) + N.M + 2 * (N.Rb * N.w) + BatchW.ancN N.rk N.Rb +
      N.w) < 2 ^ Z) (hev1 : nEv N.q (N.B * N.s) + 1 < 2 ^ Z) (hRb : 3 * N.Rb + 3 < 2 ^ Z)
  (he : ∀ r, r < Rk.card (Graded.Supply.Reg (N.Lr + N.Lc + N.Li + N.M) N.q (N.B * N.s) N.w) →
    (F.e r).cost ≤ cn)
  (hs : ∀ r, r < Rk.card (Graded.Supply.PkS N.q (N.B * N.s) N.w N.Rb (BatchW.ancN N.rk N.Rb)) →
    (F.s r).cost ≤ cn)
include hZb hev1 hRb he hs

lemma supBk_pA (e : Fin (nEv N.q (N.B * N.s))) (i : Fin N.w) :
    ((supBk N F).pA e i).cost ≤ bkC Z cn := by
  have hx := idx_lt i.isLt e.isLt
  exact (fam_cost_le F.e F.s hZb he hs (.portA e i) (by simp only [Level.USup.pkbNum]; omega)
    (by omega) (by omega)).trans (by unfold bkC; omega)

lemma supBk_pB (e : Fin (nEv N.q (N.B * N.s))) (i : Fin N.w) :
    ((supBk N F).pB e i).cost ≤ bkC Z cn := by
  have hx := idx_lt i.isLt e.isLt
  exact (fam_cost_le F.e F.s hZb he hs (.portB e i) (by simp only [Level.USup.pkbNum])
    (by omega) (by omega)).trans (by unfold bkC; omega)

lemma supBk_tA (t i : ℕ) (ht : t < nEv N.q (N.B * N.s)) (hi : i < N.w) :
    ((supBk N F).tA t i).cost ≤ bkC Z cn := by
  have hx := idx_lt hi ht
  exact (fam_cost_le F.e F.s hZb he hs (.tA ⟨t, ht⟩ ⟨i, hi⟩)
    (by simp only [Level.USup.pkbNum]; omega) (by omega) (by omega)).trans (by unfold bkC; omega)

lemma supBk_tB (t i : ℕ) (ht : t < nEv N.q (N.B * N.s)) (hi : i < N.w) :
    ((supBk N F).tB t i).cost ≤ bkC Z cn := by
  have hx := idx_lt hi ht
  exact (fam_cost_le F.e F.s hZb he hs (.tB ⟨t, ht⟩ ⟨i, hi⟩)
    (by simp only [Level.USup.pkbNum]; omega) (by omega) (by omega)).trans (by unfold bkC; omega)

lemma supBk_bL (r i : ℕ) (hr : r < N.Rb) (hi : i < N.w) :
    ((supBk N F).bL r i).cost ≤ bkC Z cn := by
  have hx := idx_lt hi hr
  exact (fam_cost_le F.e F.s hZb he hs (.bL ⟨r, hr⟩ ⟨i, hi⟩)
    (by simp only [Level.USup.pkbNum]; omega) (by omega) (by omega)).trans (by unfold bkC; omega)

lemma supBk_bR (r i : ℕ) (hr : r < N.Rb) (hi : i < N.w) :
    ((supBk N F).bR r i).cost ≤ bkC Z cn := by
  have hx := idx_lt hi hr
  exact (fam_cost_le F.e F.s hZb he hs (.bR ⟨r, hr⟩ ⟨i, hi⟩)
    (by simp only [Level.USup.pkbNum]; omega) (by omega) (by omega)).trans (by unfold bkC; omega)

lemma supBk_ind (a : ℕ) (ha : a < N.M) : ((supBk N F).ind a).cost ≤ bkC Z cn :=
  (famA_cost_le F.e F.s hZb he hs (.ind ⟨a, ha⟩) (by simp only [Level.USup.pkbNum]; omega)
    (by omega)).trans (by unfold bkC; omega)

lemma supBk_anc (n : ℕ) (hn : n < BatchW.ancN N.rk N.Rb) : ((supBk N F).anc n).cost ≤ bkC Z cn :=
  (famA_cost_le F.e F.s hZb he hs (.anc ⟨n, hn⟩) (by simp only [Level.USup.pkbNum]; omega)
    (by omega)).trans (by unfold bkC; omega)

/-- **The cost of the bank preparation of the supply stage.** -/
lemma supPre_cost_le {cD : ℕ} (rt : Router N.Rb (nEv N.q (N.B * N.s))) (hrk : N.rk = rt.k)
    (hw : 0 < N.w) (hkZ : 2 * N.rk + 2 ≤ Z) (hwZ : N.w + N.w < 2 ^ Z)
    (m' : Fin N.M → Fin (nEv N.q (N.B * N.s)) → Fin N.Rb × Fin N.Rb)
    (hm' : ∀ (a : Fin N.M) (t : Fin (nEv N.q (N.B * N.s))),
      (F.m' a t).val = (((m' a t).1 : ℕ), ((m' a t).2 : ℕ)))
    (hnbr : ∀ (r : Fin N.Rb) (l : Fin 3), (F.nbr r l).val = Rk.rk (rt.nbr r l))
    (hm'c : ∀ a t, a < N.M → t < nEv N.q (N.B * N.s) → (F.m' a t).cost ≤ cD)
    (hnbrc : ∀ r l, r < N.Rb → l < 3 → (F.nbr r l).cost ≤ cD) :
    (Gen.Bank.preR N.M N.Rb (nEv N.q (N.B * N.s)) N.w N.rk Gen.Bank.oneTileR (fun _ => pure N.w)
      F.m' F.nbr (supBk N F).pA (supBk N F).pB (supBk N F).tA (supBk N F).tB (supBk N F).bL
      (supBk N F).bR (supBk N F).ind (supBk N F).anc).cost ≤
      Gen.Bank.preB N.M N.Rb (nEv N.q (N.B * N.s)) N.w N.rk Z (bkC Z cn + cD) := by
  have hZb' := hZb
  dsimp only [Level.USup.bkBound] at hZb'
  have b := Gen.Bank.preR_cost_le (Graded.Bank.oneTile (nEv N.q (N.B * N.s)) N.w hw) m' rt
    Gen.Bank.oneTileR (fun _ => pure N.w) F.m' F.nbr (supBk N F).pA (supBk N F).pB
    (supBk N F).tA (supBk N F).tB (supBk N F).bL (supBk N F).bR (supBk N F).ind (supBk N F).anc
    (fun t => Gen.Bank.oneTileR_val _ N.w hw t) (fun _ => rfl) hm' hnbr
    (fun _ => show N.w + N.w < 2 ^ Z from hwZ) (by omega) (by omega) (by omega)
    (by rw [← hrk]; exact hkZ) hRb (by rw [← hrk]; omega)
    (c := bkC Z cn + cD) (fun _ => by simp) (fun _ => by simp)
    (fun a t ha ht => (hm'c a t ha ht).trans (Nat.le_add_left _ _))
    (fun r l hr hl => (hnbrc r l hr hl).trans (Nat.le_add_left _ _))
    (fun e i => (supBk_pA N F hZb hev1 hRb he hs e i).trans (Nat.le_add_right _ _))
    (fun e i => (supBk_pB N F hZb hev1 hRb he hs e i).trans (Nat.le_add_right _ _))
    (fun t i ht hi => (supBk_tA N F hZb hev1 hRb he hs t i ht hi).trans (Nat.le_add_right _ _))
    (fun t i ht hi => (supBk_tB N F hZb hev1 hRb he hs t i ht hi).trans (Nat.le_add_right _ _))
    (fun r i hr hi => (supBk_bL N F hZb hev1 hRb he hs r i hr hi).trans (Nat.le_add_right _ _))
    (fun r i hr hi => (supBk_bR N F hZb hev1 hRb he hs r i hr hi).trans (Nat.le_add_right _ _))
    (fun a ha => (supBk_ind N F hZb hev1 hRb he hs a ha).trans (Nat.le_add_right _ _))
    (fun n hn => (supBk_anc N F hZb hev1 hRb he hs n (by rw [hrk]; exact hn)).trans
      (Nat.le_add_right _ _))
  rw [← hrk] at b
  exact b

/-- **The cost of the consumption node of the supply stage.** -/
lemma supFeed_cost_le {cQ : ℕ} (hLr : N.Lr + 1 ≤ Z) (hLc : N.Lc + 1 ≤ Z) (hLi : N.Li + 1 ≤ Z)
    (hG : 2 ^ N.Lr * 2 ^ N.Li < 2 ^ Z) (hW : 2 ^ N.Lc * (N.m + 1) < 2 ^ Z) (hw : 0 < N.w)
    (hr : ∀ r, r < N.m → (F.r r).cost ≤ cn) (hQ : F.Qt.cost ≤ cQ)
    (hiG : ∀ r, r < 2 ^ N.Lr * 2 ^ N.Li → (F.iG r).cost ≤ cn)
    (hiC : ∀ r, r < 2 ^ N.Lc → (F.iC r).cost ≤ cn)
    (hwd : ∀ r, r < 2 ^ N.Lc * (N.m + 1) → (F.wd r).cost ≤ cn) (hax : F.ax.cost ≤ cn)
    (htg : ∀ r, r < N.m → (F.tg r).cost ≤ cn) (ht0 : F.tg0.cost ≤ cn) :
    (feedR N.m F.r (bankRegR N.Rb N.w (supBk N F)) (ruleR N.Lr N.Lc N.Li N.m F.Qt F.iG F.iC F.wd
      F.ax F.tg F.tg0 (bankRegR N.Rb N.w (supBk N F)))).cost ≤
      N.m * (cB Z + cn + 1) + (N.m * (cB Z + (5 * cB Z + bkC Z cn) + 1) +
        ruleC N.Lr N.Lc N.Li N.m Z cn (5 * cB Z + bkC Z cn) cQ) := by
  have hm : N.m < 2 ^ Z := by
    have : N.m + 1 ≤ 2 ^ N.Lc * (N.m + 1) := Nat.le_mul_of_pos_left _ (Nat.two_pow_pos _)
    omega
  have hZb' := hZb
  dsimp only [Level.USup.bkBound] at hZb'
  have hbank : ∀ i, i < N.m → (bankRegR N.Rb N.w (supBk N F) i).cost ≤ 5 * cB Z + bkC Z cn :=
    fun i hi => bankRegR_cost_le' _ (by omega) (by omega) hm hi
      (fun r j hr hj => supBk_bL N F hZb hev1 hRb he hs r j hr hj)
      (fun r j hr hj => supBk_bR N F hZb hev1 hRb he hs r j hr hj)
  have b1 := forC_cost_le (Z := Z) N.m F.r hm hr
  have b2 := forC_cost_le (Z := Z) N.m _ hm hbank
  have b3 := ruleR_cost_le N.Lr N.Lc N.Li N.m F.Qt F.iG F.iC F.wd F.ax F.tg F.tg0 _ (c := cn) hLr
    hLc hLi hG hW hQ hiG hiC hwd hax htg ht0 hbank
  rw [feedR_cost]
  omega

end SupParts

/-- The placement of the packed bank with its offsets computed. -/
lemma bankPl_fold (Lx M q H w Rb : ℕ) (eN sN : ℕ → Cnt ℕ) :
    bankPl (nEv q H * w) (nEv q H * w + nEv q H * w) (nEv q H * w + nEv q H * w + M)
      (nEv q H * w + nEv q H * w + M + nEv q H * w)
      (nEv q H * w + nEv q H * w + M + nEv q H * w + nEv q H * w)
      (nEv q H * w + nEv q H * w + M + nEv q H * w + nEv q H * w + Rb * w)
      (nEv q H * w + nEv q H * w + M + nEv q H * w + nEv q H * w + Rb * w + Rb * w) w
      (Level.USup.bkR Lx M q H w eN sN) = bankPlL Lx M q H w Rb eN sN := rfl

/-- The arithmetic of the supply stage: the label sums and the offsets of the bank. -/
lemma supArith_le (N : SupN) {Z : ℕ} (hBs : N.B + N.s < 2 ^ Z)
    (hev1 : nEv N.q (N.B * N.s) + 1 < 2 ^ Z) (hRb : 3 * N.Rb + 3 < 2 ^ Z)
    (hL : N.Lr + N.Lc + N.Li + N.M < 2 ^ Z)
    (hbk : 4 * (nEv N.q (N.B * N.s) * N.w) + N.M + 2 * (N.Rb * N.w) + N.w < 2 ^ Z) :
    cN N.Lr N.Lc + cN (N.Lr + N.Lc) N.Li + cN N.B N.s + cN (N.Lr + N.Lc + N.Li) N.M +
      cN (nEv N.q (N.B * N.s)) N.w + cN N.Rb N.w +
      cN (nEv N.q (N.B * N.s) * N.w) (nEv N.q (N.B * N.s) * N.w) +
      cN (nEv N.q (N.B * N.s) * N.w + nEv N.q (N.B * N.s) * N.w) N.M +
      cN (nEv N.q (N.B * N.s) * N.w + nEv N.q (N.B * N.s) * N.w + N.M)
        (nEv N.q (N.B * N.s) * N.w) +
      cN (nEv N.q (N.B * N.s) * N.w + nEv N.q (N.B * N.s) * N.w + N.M +
        nEv N.q (N.B * N.s) * N.w) (nEv N.q (N.B * N.s) * N.w) +
      cN (nEv N.q (N.B * N.s) * N.w + nEv N.q (N.B * N.s) * N.w + N.M +
        nEv N.q (N.B * N.s) * N.w + nEv N.q (N.B * N.s) * N.w) (N.Rb * N.w) +
      cN (nEv N.q (N.B * N.s) * N.w + nEv N.q (N.B * N.s) * N.w + N.M +
        nEv N.q (N.B * N.s) * N.w + nEv N.q (N.B * N.s) * N.w + N.Rb * N.w) (N.Rb * N.w) +
      cN (N.Rb * N.w) (N.Rb * N.w) ≤ 13 * cB Z := by
  cn_bounds
  omega

/-- **The cost of the counted supply stage**, for families whose evaluations on the ranks used
cost at most `cn` (wire families) or `cD` (plan data), a correction table of cost at most `cQ`,
and the values of the plan data (group and entry encodings, bank, router). -/
theorem supR_cost_le (N : SupN) (F : SupF) {Z cn cD cQ : ℕ} (hN : SupFit N Z)
    (rt : Router N.Rb (nEv N.q (N.B * N.s))) (hrk : N.rk = rt.k) (hw : 0 < N.w)
    (m' : Fin N.M → Fin (nEv N.q (N.B * N.s)) → Fin N.Rb × Fin N.Rb)
    (hm' : ∀ (a : Fin N.M) (t : Fin (nEv N.q (N.B * N.s))),
      (F.m' a t).val = (((m' a t).1 : ℕ), ((m' a t).2 : ℕ)))
    (hnbr : ∀ (r : Fin N.Rb) (l : Fin 3), (F.nbr r l).val = Rk.rk (rt.nbr r l))
    (hencGv : ∀ r, r < 2 ^ N.g → (F.encG r).val < N.M)
    (hencv : ∀ r, r < 2 ^ N.k → (F.enc r).val < N.q * N.q)
    (he : ∀ r, r < Rk.card (Graded.Supply.Reg (N.Lr + N.Lc + N.Li + N.M) N.q (N.B * N.s) N.w) →
      (F.e r).cost ≤ cn)
    (hs : ∀ r, r < Rk.card (Graded.Supply.PkS N.q (N.B * N.s) N.w N.Rb (BatchW.ancN N.rk N.Rb)) →
      (F.s r).cost ≤ cn)
    (hr : ∀ r, r < N.m → (F.r r).cost ≤ cn)
    (hgB : ∀ r, r < N.g → (F.gB r).cost ≤ cn) (heB : ∀ r, r < N.k → (F.eB r).cost ≤ cn)
    (hencG : ∀ r, r < 2 ^ N.g → (F.encG r).cost ≤ cD)
    (henc : ∀ r, r < 2 ^ N.k → (F.enc r).cost ≤ cD)
    (hm'c : ∀ a t, a < N.M → t < nEv N.q (N.B * N.s) → (F.m' a t).cost ≤ cD)
    (hnbrc : ∀ r l, r < N.Rb → l < 3 → (F.nbr r l).cost ≤ cD) (hQ : F.Qt.cost ≤ cQ)
    (hiG : ∀ r, r < 2 ^ N.Lr * 2 ^ N.Li → (F.iG r).cost ≤ cn)
    (hiC : ∀ r, r < 2 ^ N.Lc → (F.iC r).cost ≤ cn)
    (hwd : ∀ r, r < 2 ^ N.Lc * (N.m + 1) → (F.wd r).cost ≤ cn) (hax : F.ax.cost ≤ cn)
    (htg : ∀ r, r < N.m → (F.tg r).cost ≤ cn) (ht0 : F.tg0.cost ≤ cn) (hcw : F.cw.cost ≤ cn) :
    (supR N F).cost ≤ supCost N Z cn cD cQ := by
  obtain ⟨h2, hg, hk, hrkZ, hLr, hLc, hLi, hreg, hHw, hev, hbk, hev1, hRb, hG, hW, hT, hw6, hBs⟩ :=
    hN
  have hcard := Gen.Supply.card_reg (N.Lr + N.Lc + N.Li + N.M) N.q (N.B * N.s) N.w
  have he' : ∀ r, r < Gen.Supply.regCard (N.Lr + N.Lc + N.Li + N.M) N.q (N.B * N.s) N.w →
      (F.e r).cost ≤ cn := fun r hr => he r (by rw [hcard]; exact hr)
  have hLreg : N.Lr + N.Lc + N.Li + N.M ≤
      Gen.Supply.regCard (N.Lr + N.Lc + N.Li + N.M) N.q (N.B * N.s) N.w := by
    unfold Gen.Supply.regCard; omega
  have b_dec := decR_cost_le' (Z := Z) N.g N.k F.gB F.eB (Supply.indGR (N.Lr + N.Lc + N.Li) F.e)
    (Supply.pIR (N.Lr + N.Lc + N.Li + N.M) F.e) F.encG F.enc (cg := cn) (ce := cn)
    (c1 := cD + (cB Z + cn)) (c2 := cD + (cB Z + cn)) hg hk hgB heB
    (fun r hr => Nat.add_le_add (hencG r hr) (Supply.indGR_cost_le F.e (hencGv r hr) (by omega)
      (fun r' hr' => he' r' (by omega))))
    (fun r hr => Nat.add_le_add (henc r hr) (Supply.pIR_cost_le F.e hreg he' (hencv r hr)))
  have b_hY := Supply.hYR_cost_le F.e hreg (by omega) he'
  have b_fwd := Supply.fwdR_cost_le F.e hreg (by omega) he'
  have b_nev := Supply.nEvR_cost_le (Z := Z) N.q (N.B * N.s) hev
  have b_pre := supPre_cost_le N F hbk hev1 hRb he hs (cD := cD) rt hrk hw hrkZ (by omega) m' hm'
    hnbr hm'c hnbrc
  have l_pre := length_preR_le N.M N.Rb (nEv N.q (N.B * N.s)) N.w N.rk Gen.Bank.oneTileR
    (fun _ => pure N.w) F.m' F.nbr (supBk N F).pA (supBk N F).pB (supBk N F).tA (supBk N F).tB
    (supBk N F).bL (supBk N F).bR (supBk N F).ind (supBk N F).anc
  have b_feed := supFeed_cost_le N F hbk hev1 hRb he hs (cQ := cQ) hLr hLc hLi hG hW hw hr hQ hiG
    hiC hwd hax htg ht0
  have b_rev := Level.RRev.revGR_cost_le (Z := Z) (N.B * N.s) N.w
    (Supply.yWR (N.Lr + N.Lc + N.Li + N.M) N.q N.w F.e) (Level.RRev.revTGR N.B N.s) F.cw.val
    (cy := 13 * cB Z + cn) (cr := 6 * cB Z) h2 (by omega) hw6 hT
    (fun c d β hc hd hβ => Supply.yWR_cost_le F.e hreg he' hc hd hβ)
    (fun c hc => Level.RRev.revTGR_cost_le rfl c hc (by omega))
    (fun c hc => by
      rw [Level.RRev.revTGR_val rfl ⟨c, hc⟩]
      exact (Level.RRev.revTG rfl ⟨c, hc⟩).isLt)
  have hbk' : 4 * (nEv N.q (N.B * N.s) * N.w) + N.M + 2 * (N.Rb * N.w) + N.w < 2 ^ Z := by
    dsimp only [Level.USup.bkBound] at hbk
    omega
  have b_ar := supArith_le N hBs hev1 hRb (by omega) hbk'
  clear he hs hr hgB heB hencG henc hm'c hnbrc hiG hiC hwd htg hencGv hencv hm' hnbr he' hbk
    hcard hLreg
  simp only [supBk] at b_pre l_pre b_feed
  simp only [supR, cost_bind, cost_pure, reverseC_cost, addN_cost, addN_val, mulC_cost, mulC_val,
    Supply.nEvR_val, length_decR, Supply.length_fwdR, Nat.add_zero]
  rw [bankPl_fold]
  unfold supCost
  generalize 2 ^ (N.g + 1) = G at *
  generalize 2 ^ (N.k + 1) = K at *
  generalize cB Z = C at *
  linarith

end InvG

end Gen

end Graded
