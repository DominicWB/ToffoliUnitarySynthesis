import GradedSynthesis.Gen.InvCost

/-!
# The cost of the node of an invocation (Theorem 2.2)

Cost bounds of the parts of the description of an invocation outside the supply stage and the
time slots, for counted families whose evaluations on the ranks used cost at most `cn`:

* `readC`, `wordC`, `wordR_cost_le`: a basis word around its seed load (Eq. (221));
* `gPreGR_cost_le'`, `gPostGR_cost_le'`, `nodeLocC`, `nodeR_cost_le`: the node wrapper without
  its words and its core;
* `modeR_cost_le`, `prepC`, `gPrepR_cost_le'`: the enable gates and the label preparation.
-/

set_option linter.unusedSectionVars false

namespace Graded

namespace Gen

namespace InvG

open Exec Graded.Level Graded.Round Graded.Depth Graded.Prog Graded.Supply Graded.Bank

/-! ### The basis words -/

/-- The cost bound of the counted seed load (`Ext.extReadR_cost_le`) with the tables costing at
most `ct` and the numbered families at most `cn`. -/
def readC (Lr Lc Li n Z ct cn : ℕ) : ℕ :=
  (6 * Z + 3) * cB Z +
    ((2 ^ Lr * 2 ^ Li + 2 ^ Lc * n) * cB Z + 2 ^ Lr * 2 ^ Li * (2 * Z + 1) +
      2 ^ Lr * 2 ^ Li * (2 ^ Lc * n * (Z * (2 * (4 * cB Z + ct) + 3) + cn + 2) +
        (2 * (2 ^ Lc * n) + 4) * (cn + 5) + Z * (4 * (2 ^ Lc * n) + 8) + 1)) +
    ((Lc + 1) * cB Z + 2 ^ Lc * n * (3 * cB Z + cn + cn + cn + 1)) +
    (6 * (2 ^ Lr * 2 ^ Li * (2 ^ Lc * n)) + 2 ^ Lc * n + 2)

/-- **The cost bound of a basis word** with its seed load. -/
def wordC (u β t Lr Lc Li n Z ct cn : ℕ) : ℕ :=
  readC Lr Lc Li n Z ct cn + (cn + 1 +
    (cB Z + 2 ^ (2 * (u + β) + 2) * 64 * (u + β + 3) ^ 3 +
      (8 * t + 1) * (2 * t + 1) * ((u + β + (u + β) + 1) * (Z + 1)) *
        (380 * cB (Z + 1) + 20 * (20 * cB Z + cn + cn + cn + cn) + 110)) +
    (4 * (6 * (2 ^ Lr * 2 ^ Li * (2 ^ Lc * n)) + 2 ^ Lc * n) +
      2 * ((8 * t + 1) * (2 * (2 * (2 * t * (3 * (u + β) * (u + β) + (u + β))) + 1) +
        (u + β)) + 8) + 8))

/-- **The cost of a counted basis word around its counted seed load.** -/
theorem wordR_cost_le {Z : ℕ} (u β t : ℕ) (μN sdN datN scN : ℕ → Cnt ℕ) (we i : ℕ)
    (Lr Lc Li n : ℕ) (TR : ℕ → ℕ → ℕ → ℕ → Cnt Bool) (gN CN wdN : ℕ → Cnt ℕ) (aux : ℕ)
    (tgN : ℕ → Cnt ℕ) {ct cn : ℕ} (hZ2 : 2 ≤ Z) (hLr : Lr + 1 ≤ Z) (hLc : Lc + 1 ≤ Z)
    (hLi : Li + 1 ≤ Z) (hA : 2 ^ Lr * 2 ^ Li < 2 ^ Z) (hB : 2 ^ Lc * n < 2 ^ Z)
    (hW : 16 * (t + 1) * (t + 1) * (u + β + 1) < 2 ^ Z) (hq : u + β ≠ 0)
    (hnZ : u + β + (u + β) ≤ Z)
    (hT : ∀ a l b k, a < 2 ^ Lr → l < 2 ^ Lc → b < 2 ^ Li → k < n → (TR a l b k).cost ≤ ct)
    (hg : ∀ r, r < 2 ^ Lr * 2 ^ Li → (gN r).cost ≤ cn) (hC : ∀ l, l < 2 ^ Lc → (CN l).cost ≤ cn)
    (hwd : ∀ r, r < 2 ^ Lc * n → (wdN r).cost ≤ cn) (htg : ∀ k, k < n → (tgN k).cost ≤ cn)
    (hμ : ∀ k, k < 2 → (μN k).cost ≤ cn)
    (hsd : ∀ k, k < Walsh.WG.rW u β t → (sdN k).cost ≤ cn)
    (hdat : ∀ k, k < u + β → (datN k).cost ≤ cn)
    (hsc : ∀ k, k < Rk.card (Walsh.WG.Sw u β t) → (scN k).cost ≤ cn) (hi : i < 2) :
    (wordR u β t μN sdN datN scN (pure we) i (Ext.extReadR Lr Lc Li n TR gN CN wdN aux tgN)).cost
      ≤ wordC u β t Lr Lc Li n Z ct cn := by
  have h1 := Ext.extReadR_cost_le Lr Lc Li n TR gN CN wdN aux tgN (ct := ct) (cg := cn) (cc := cn)
    (cw := cn) (ctg := cn) hZ2 hLr hLc hLi hA hB hT hg hC hwd htg
  have h2 := Gen.Level.WordLay.wordGR_cost_le u β t μN sdN datN scN we i
    (Ext.extReadR Lr Lc Li n TR gN CN wdN aux tgN).val (cμ := cn)
    (cpl := 20 * cB Z + cn + cn + cn + cn) hW hq hnZ (hμ i hi)
    (fun r hr => Gen.Level.WordLay.plR_cost_le u β t μN sdN datN scN r hW hr hμ hsd hdat hsc)
  have h3 := Ext.length_extReadR_le Lr Lc Li n TR gN CN wdN aux tgN
  simp only [wordR, cost_bind, cost_pure, val_pure, Nat.add_zero, Nat.zero_add]
  unfold wordC readC
  generalize cB Z = C at *
  generalize cB (Z + 1) = C' at *
  generalize (Ext.extReadR Lr Lc Li n TR gN CN wdN aux tgN).val.length = ℓ at *
  nlinarith

/-! ### The node wrapper -/

lemma gradeRkR_val' (h j nCW : ℕ) :
    (Gen.Level.NodeLay.gradeRkR h j nCW).val = 2 * h + j + nCW + 9 := by
  simp only [Gen.Level.NodeLay.gradeRkR, val_bind, addN_val]
  omega

theorem gPreGR_cost_le' {Z : ℕ} (h j nCW : ℕ) (q4R : ℕ → Cnt ℕ) (wa we : ℕ) (anGR : ℕ → Cnt ℕ)
    {cq ca : ℕ} (hZ : 2 * h + j + nCW + 10 < 2 ^ Z)
    (hq : ∀ r, r < 2 * h + j + nCW + 10 → (q4R r).cost ≤ cq)
    (ha : ∀ r, r < 2 → (anGR r).cost ≤ ca) :
    (Gen.Level.NodeLay.gPreGR h j nCW q4R wa we anGR).cost ≤ 6 * cB Z + cq + 2 * ca + 10 := by
  simp only [Gen.Level.NodeLay.gPreGR, cost_bind, numC_cost, litC_cost, Graded.Colour.grPre,
    Graded.Colour.grPh, List.length_append, List.length_cons, List.length_nil]
  have := Gen.Level.NodeLay.gradeRkR_cost_le h j nCW hZ
  have := hq (Gen.Level.NodeLay.gradeRkR h j nCW).val (by rw [gradeRkR_val']; omega)
  have := ha 0 (by norm_num)
  have := ha 1 (by norm_num)
  omega

theorem gPostGR_cost_le' {Z : ℕ} (h j nCW : ℕ) (q4R : ℕ → Cnt ℕ) (wa we : ℕ)
    (anGR : ℕ → Cnt ℕ) {cq ca : ℕ} (hZ : 2 * h + j + nCW + 10 < 2 ^ Z)
    (hq : ∀ r, r < 2 * h + j + nCW + 10 → (q4R r).cost ≤ cq)
    (ha : ∀ r, r < 2 → (anGR r).cost ≤ ca) :
    (Gen.Level.NodeLay.gPostGR h j nCW q4R wa we anGR).cost ≤ 6 * cB Z + cq + 2 * ca + 10 := by
  simp only [Gen.Level.NodeLay.gPostGR, cost_bind, numC_cost, litC_cost, Graded.Colour.grPost,
    Graded.Colour.grPh, List.length_append, List.length_cons, List.length_nil]
  have := Gen.Level.NodeLay.gradeRkR_cost_le h j nCW hZ
  have := hq (Gen.Level.NodeLay.gradeRkR h j nCW).val (by rw [gradeRkR_val']; omega)
  have := ha 0 (by norm_num)
  have := ha 1 (by norm_num)
  omega

/-- **The cost bound of the node wrapper** without its words and its core: the selector
Hadamards, the two grade steps, the signs and flag, the concatenation. -/
def nodeLocC (Z cn : ℕ) : ℕ :=
  4 * (cB Z + cn + 1) + 2 * (6 * cB Z + cn + 2 * cn + 10) + (5 * cn + 5 * cn + 14) + 15

/-- **The cost of the counted node wrapper**: its words, its core and `nodeLocC`. -/
theorem nodeR_cost_le {Z cn : ℕ} (h j nCW : ℕ) (q4N : ℕ → Cnt ℕ) (wa we : ℕ)
    (anSN anGN : ℕ → Cnt ℕ) (w1 core w2 : Cnt (Prg CRule ℕ))
    (hZ : 2 * h + j + nCW + 10 < 2 ^ Z)
    (hq : ∀ r, r < 2 * h + j + nCW + 10 → (q4N r).cost ≤ cn)
    (haS : ∀ r, r < 5 → (anSN r).cost ≤ cn) (haG : ∀ r, r < 2 → (anGN r).cost ≤ cn) :
    (nodeR h j nCW q4N (pure wa) (pure we) anSN anGN w1 core w2).cost ≤
      w1.cost + core.cost + w2.cost + nodeLocC Z cn := by
  have h4 : 4 < 2 ^ Z := by
    have : 5 ≤ 2 * h + j + nCW + 10 := by omega
    omega
  have c1 := Gen.Level.NodeLay.hSelR_cost_le q4N (cq := cn) h4 fun r hr => hq r (by omega)
  have c2 := gPreGR_cost_le' h j nCW q4N wa we anGN hZ hq haG
  have c3 := gPostGR_cost_le' h j nCW q4N wa we anGN hZ hq haG
  have c4 := Gen.Level.NodeLay.sfLR_cost_le q4N we anSN (cq := cn) (ca := cn)
    (fun r hr => hq r (by omega)) haS
  have l1 := length_sfLR q4N we anSN
  simp only [nodeR, cost_bind, cost_pure, val_pure, appendC_cost, Nat.add_zero, Nat.zero_add]
  unfold nodeLocC
  omega

/-! ### The mode and the label preparation -/

lemma modeR_cost_le (mdN : ℕ → Cnt ℕ) (en : ℕ) (body : Prg CRule ℕ) {cn : ℕ}
    (hmd : ∀ i, i < 2 → (mdN i).cost ≤ cn) :
    (modeR mdN (pure en) (pure body)).cost ≤ 2 * cn + 2 := by
  have := Gen.Level.enGR_cost_le mdN en hmd
  simp only [modeR, cost_bind, cost_pure, val_pure, Nat.add_zero, Nat.zero_add]
  exact this

/-- **The cost bound of the label preparation and its reversal** (`Ext.gPrepR_cost_le`). -/
def prepC (Lr Li Z cn : ℕ) : ℕ :=
  2 ^ (Li + 1) * (cn + cn + (Li + 1) * (8 * cB Z + 8)) + 2 ^ (Li + 1) +
    (Lr + Li + 1) * cB Z + 2 ^ Lr * 2 ^ Li * (3 * cB Z + cn + cn + cn + 1) +
    ((2 ^ (Li + 1) - 1) + 2 ^ Lr * 2 ^ Li)

lemma gPrepR_cost_le' {Z cn : ℕ} (Lr Li : ℕ) (yiR RR eR gR : ℕ → Cnt ℕ) (hLr : Lr + 1 ≤ Z)
    (hLi : Li + 1 ≤ Z) (hN : 2 ^ Lr * 2 ^ Li < 2 ^ Z)
    (hyi : ∀ i, i < Li → (yiR i).cost ≤ cn) (hR : ∀ a, a < 2 ^ Lr → (RR a).cost ≤ cn)
    (he : ∀ b, b < 2 ^ Li → (eR b).cost ≤ cn)
    (hg : ∀ r, r < 2 ^ Lr * 2 ^ Li → (gR r).cost ≤ cn) :
    (Ext.gPrepR Lr Li yiR RR eR gR).cost + (Ext.gPrepR Lr Li yiR RR eR gR).val.length ≤
      prepC Lr Li Z cn := by
  have := Ext.gPrepR_cost_le Lr Li yiR RR eR gR hLr hLi hN hyi hR he hg
  rw [length_gPrepR]
  unfold prepC
  omega

end InvG

end Gen

end Graded
