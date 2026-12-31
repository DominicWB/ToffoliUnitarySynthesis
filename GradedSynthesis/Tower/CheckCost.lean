import GradedSynthesis.Tower.Draws
import GradedSynthesis.Bank.Checker
import GradedSynthesis.Exact.Matrix

/-!
# The cost of the routing checks of a tower (the routing lemma and the compiler)

Every coded level of a tower description tests its drawn graphs with the bank checker
(`Bank.BatchW.checkBank`, bipartite matching on both destination lists of every alternative), and
the run accepts at every level the first draw that the checker accepts (`graphOK_iff_check`):

* `SpecW.checkBits S`: the bit cost of one check at the level of `S`; `checkCount n D d`: the bit
  cost of the checks of the draws `d`, up to the accepted draw at every level;
  `towerCheckBits D`: the cost of one check at every level;
* **`E_checkCount`**: the expected cost of the checks is at most `70/61 · towerCheckBits D`;
* `SpecW.graphLinks`: the links returned by the checker for an accepted graph (valid,
  `graphLinks_spec`);
* **`towerCheckBits_le`**: the cost of one check at every level is at most `W · Φ(W)`,
  `Φ(W) = 60 W (W + 1)^4 (2W + 2)`, for the width cost `W` of one invocation of the tower at
  any label sizes: every coded level contributes its bank side, its tiles, its shared ancillas
  (at least `2^k`) and its groups to the width (`wcost_node_ge`, `tower_wcost_nonneg`).

This module belongs to the construction with a cubic amplification step, described in
docs/CUBIC_CONSTRUCTION.md.
-/

open Matrix

set_option linter.unusedSectionVars false
set_option synthInstance.maxSize 4096

namespace Graded

namespace Tower

open Node Call Bank Prog

variable {K : ℕ} {hc jc : ℕ → ℕ}

/-! ### The checks of the draws -/

/-- The bit cost of one check of a graph at the level of `S` (the bank checker on the groups
of the spec's bank). -/
def SpecW.checkBits {Tc wc : ℕ} (S : SpecW Tc wc) : ℕ :=
  BatchW.checkBits (nGrp S.M S.q) S.h S.rt.k

/-- **The links of an accepted graph**: those returned by the bank checker. -/
def SpecW.graphLinks {Tc wc : ℕ} (S : SpecW Tc wc) (g : S.Graph) :
    Fin (nGrp S.M S.q) → (Fin S.h → Fin 3) × (Fin S.h → Fin 3) :=
  (BatchW.checkBank S.m (Router.ofGraph S.rt.hh g.1)).get
    ((BatchW.graphOK_iff_check S.m S.rt.hh g.1).1 g.2)

/-- The links returned by the checker for an accepted graph are valid for both lists of every
group. -/
theorem SpecW.graphLinks_spec {Tc wc : ℕ} (S : SpecW Tc wc) (g : S.Graph)
    (a : Fin (nGrp S.M S.q)) :
    Function.Injective (fun j => g.1 (BatchW.lstL S.m a j) ((S.graphLinks g a).1 j)) ∧
      Function.Injective (fun j => g.1 (BatchW.lstR S.m a j) ((S.graphLinks g a).2 j)) :=
  BatchW.checkBank_spec (m := S.m) (rt := Router.ofGraph S.rt.hh g.1) (asg := S.graphLinks g)
    (Option.some_get _).symm a

/-- **The bit cost of the checks of the draws**, up to the accepted draw at every coded level. -/
noncomputable def checkCount (n : ℕ) :
    {H T w : ℕ} → (D : TD K hc jc H T w) → Draws n D → ℝ
  | _, _, _, .leaf _ _ _, _ => 0
  | _, _, _, .node D S _, d =>
    checkCount n D d.1 +
      retryCost (fun _ => (S.checkBits : ℝ)) (BatchW.GraphOK S.m S.rt.hh) n d.2

/-- The cost of one check at every coded level. -/
def towerCheckBits : {H T w : ℕ} → TD K hc jc H T w → ℕ
  | _, _, _, .leaf _ _ _ => 0
  | _, _, _, .node D S _ => towerCheckBits D + S.checkBits

/-- **The expected bit cost of the checks** is at most `70/61` times the cost of one check at
every coded level. -/
theorem E_checkCount (n : ℕ) : ∀ {H T w : ℕ} (D : TD K hc jc H T w),
    (drawLaw n D).E (checkCount n D) ≤ 70 / 61 * towerCheckBits D
  | _, _, _, .leaf _ _ _ => by
    simp [checkCount, towerCheckBits, FinLaw.E]
  | _, _, _, .node D S hM => by
    have h1 := E_checkCount n D
    have h2 := BatchW.E_checkCost_le S.m S.hm S.hdraw S.rt.hh n
      (Nat.cast_nonneg (α := ℝ) S.checkBits)
    have e : (drawLaw n (TD.node D S hM)).E (checkCount n (TD.node D S hM)) =
        (drawLaw n D).E (checkCount n D) +
          (attLaw (graphLaw S.R S.rt.k) n).E
            (retryCost (fun _ => (S.checkBits : ℝ)) (BatchW.GraphOK S.m S.rt.hh) n) := by
      show ((drawLaw n D).prod (attLaw (graphLaw S.R S.rt.k) n)).E
          (fun d => checkCount n D d.1 +
            retryCost (fun _ => (S.checkBits : ℝ)) (BatchW.GraphOK S.m S.rt.hh) n d.2) = _
      rw [FinLaw.E_add', FinLaw.E_prod_fst, FinLaw.E_prod_snd]
    rw [e]
    simp only [towerCheckBits]
    push_cast
    linarith

/-! ### The checks are polynomial in the width of the tower -/

variable (bexp m nb : ℕ)

/-- The leaf's width cost is nonnegative. -/
lemma leaf_wcost_nonneg (ah al : ℕ) (eAd : LeafCall.AdG (hc 0) (jc 0) ≃ Fin ah ⊕ Fin al)
    (lz lw : ℕ) :
    0 ≤ (tower bexp m nb (TD.leaf (K := K) (hc := hc) (jc := jc) ah al eAd)).wcost lz lw := by
  show 0 ≤ LeafCall.leafWcost bexp m K (hc 0) (jc 0) (csOf (hc 0)) nb ah al lz lw
  unfold LeafCall.leafWcost gnodeWcost wcStepG wcWordG wcLam
  positivity

lemma le_wcStepG (h j : ℕ) (CW : Type) [Fintype CW] {wC : ℝ} (hw : 0 ≤ wC) :
    wC ≤ wcStepG h j CW wC := by
  unfold wcStepG wcLam
  have h1 := Nat.cast_nonneg (α := ℝ) (Fintype.card (WN h j CW))
  have h2 := Nat.cast_nonneg (α := ℝ) h
  have h3 : (0 : ℝ) ≤ 2 ^ (h + 1 + 3) := by positivity
  linarith

lemma le_gnodeWcost (h j : ℕ) (CW CD : Type) [Fintype CW] [DecidableEq CW] [Fintype CD]
    [DecidableEq CD] {n : ℕ} (hn : 1 ≤ n) {wC : ℝ} (hw : 0 ≤ wC) (nb lz lw : ℕ) :
    wC ≤ gnodeWcost h j CW CD n wC nb lz lw := by
  have hX := le_wcStepG h j CW hw
  have hS0 : 0 ≤ wcStepG h j CW wC := le_trans hw hX
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have h1 : wcStepG h j CW wC ≤ n * wcStepG h j CW wC := le_mul_of_one_le_left hS0 hn'
  have h2 : 0 ≤ 2 * wcWordG (DQ h j CD) (nb + 3) lz (lw + 2) := by unfold wcWordG; positivity
  have h3 : (0 : ℝ) ≤ 3 + 2 ^ lz + 2 ^ lw := by positivity
  unfold gnodeWcost
  linarith

/-- **Every coded level contributes its parameters to the width**: one invocation of a coded
level is at least as wide as one invocation of the level below (at larger label sizes) plus the
tiles, the shared ancillas and the groups of its spec. -/
lemma wcost_node_ge {H Tc wc : ℕ} (D : TD K hc jc H Tc wc) (S : SpecW Tc wc)
    (hM : S.M = Fintype.card (AltG (hc H) (jc H))) (lz lw : ℕ)
    (h0 : 0 ≤ (tower bexp m nb D).wcost lz (lw + 2 + Fintype.card (PSG (hc H) (jc H)))) :
    (tower bexp m nb D).wcost lz (lw + 2 + Fintype.card (PSG (hc H) (jc H))) +
        (S.h + BatchW.ancN S.rt.k S.R + nGrp S.M S.q + 1 : ℝ) ≤
      (tower bexp m nb (TD.node D S hM)).wcost lz lw := by
  rw [tower_node, gnodeLevelCoded, gnodeLevel_wcost]
  set wC := (CallProvider.ofCoded (tower bexp m nb D) (towerTriple bexp m nb D).toTriple
    (S.toCoded (towerTriple bexp m nb D))).wcostc lz (lw + 2) (Fintype.card (PSG (hc H) (jc H)))
    with hwC
  have hC : (tower bexp m nb D).wcost lz (lw + 2 + Fintype.card (PSG (hc H) (jc H))) +
      (S.h + BatchW.ancN S.rt.k S.R + nGrp S.M S.q + 1 : ℝ) ≤ wC := by
    rw [hwC]
    show _ ≤ codedWcost (tower bexp m nb D) (towerTriple bexp m nb D).toTriple
      (S.toCoded (towerTriple bexp m nb D)) lz (lw + 2) (Fintype.card (PSG (hc H) (jc H)))
    unfold codedWcost
    have hqt : (1 : ℝ) ≤ S.qt := by exact_mod_cast S.hqt
    have hsum : (0 : ℝ) ≤ ∑ e, (4 * (tower bexp m nb D).width e : ℝ) :=
      Finset.sum_nonneg fun _ _ => by positivity
    have hsum2 : (0 : ℝ) ≤ ∑ t, ((towerTriple bexp m nb D).toTriple.tw t : ℝ) :=
      Finset.sum_nonneg fun _ _ => by positivity
    have hh : (S.h : ℝ) ≤ 2 * S.h * (S.qt + Nat.clog 2 S.R) := by
      have : (0 : ℝ) ≤ Nat.clog 2 S.R := Nat.cast_nonneg _
      nlinarith [(Nat.cast_nonneg S.h : (0 : ℝ) ≤ S.h)]
    simp only [CodedSpec.ng] at *
    have : (0 : ℝ) ≤ 6 * S.R * S.qt := by positivity
    have : (0 : ℝ) ≤ (2 : ℝ) ^ (lw + 2) * 2 ^ Fintype.card (PSG (hc H) (jc H)) := by positivity
    have : (0 : ℝ) ≤ (4 * (S.q * S.q + 2 * S.q) + 2) *
        ∑ t, ((towerTriple bexp m nb D).toTriple.tw t : ℝ) := by positivity
    have : (0 : ℝ) ≤ 2 ^ lz := by positivity
    have : (0 : ℝ) ≤ 2 ^ Fintype.card (PSG (hc H) (jc H)) := by positivity
    have : (0 : ℝ) ≤ Fintype.card (PSG (hc H) (jc H)) := by positivity
    have e1 : lw + 2 + Fintype.card (PSG (hc H) (jc H)) =
        (lw + 2) + Fintype.card (PSG (hc H) (jc H)) := rfl
    linarith
  have hwC0 : 0 ≤ wC := le_trans (by positivity) hC
  have hn : 1 ≤ (csOf (hc H)).length := by
    rw [List.length_reverse, Exact.colList_length]
    exact Nat.one_le_two_pow
  exact hC.trans (le_gnodeWcost _ _ _ _ hn hwC0 nb lz lw)

/-- **The width cost of a tower is nonnegative.** -/
theorem tower_wcost_nonneg : ∀ {H T w : ℕ} (D : TD K hc jc H T w) (lz lw : ℕ),
    0 ≤ (tower bexp m nb D).wcost lz lw
  | _, _, _, .leaf ah al eAd, lz, lw => leaf_wcost_nonneg bexp m nb ah al eAd lz lw
  | _, _, _, .node (H := H) D S hM, lz, lw => by
    have h0 := tower_wcost_nonneg D lz (lw + 2 + Fintype.card (PSG (hc H) (jc H)))
    have := wcost_node_ge bexp m nb D S hM lz lw h0
    have : (0 : ℝ) ≤ (S.h + BatchW.ancN S.rt.k S.R + nGrp S.M S.q + 1 : ℝ) := by positivity
    linarith

/-- The polynomial of the checks: `Φ(W) = 60 W (W + 1)^4 (2W + 2)`. -/
noncomputable def checkPoly (W : ℝ) : ℝ := 60 * W * (W + 1) ^ 4 * (2 * W + 2)

lemma checkPoly_nonneg {W : ℝ} (hW : 0 ≤ W) : 0 ≤ checkPoly W := by
  unfold checkPoly; positivity

lemma checkPoly_mono {W W' : ℝ} (h0 : 0 ≤ W) (h : W ≤ W') : checkPoly W ≤ checkPoly W' := by
  unfold checkPoly
  have hW' : 0 ≤ W' := le_trans h0 h
  have h1 : (W + 1) ^ 4 ≤ (W' + 1) ^ 4 := pow_le_pow_left₀ (by linarith) (by linarith) 4
  have h2 : 60 * W ≤ 60 * W' := by linarith
  have h3 : 2 * W + 2 ≤ 2 * W' + 2 := by linarith
  have h5 : 0 ≤ (W + 1) ^ 4 := by positivity
  have h6 : 0 ≤ 60 * W' := by linarith
  have h4 : 60 * W * (W + 1) ^ 4 ≤ 60 * W' * (W' + 1) ^ 4 := mul_le_mul h2 h1 h5 h6
  have h7 : 0 ≤ 2 * W + 2 := by linarith
  have h8 : 0 ≤ 60 * W' * (W' + 1) ^ 4 := mul_nonneg h6 (by positivity)
  exact mul_le_mul h4 h3 h7 h8

/-- The cost of one check is at most `Φ` of any bound on the spec's groups, tiles and shared
ancillas. -/
lemma checkBits_le_poly {Tc wc : ℕ} (S : SpecW Tc wc) {W : ℝ}
    (hW : (S.h + BatchW.ancN S.rt.k S.R + nGrp S.M S.q : ℝ) ≤ W) :
    (S.checkBits : ℝ) ≤ checkPoly W := by
  have hb := BatchW.checkBits_le (nGrp S.M S.q) S.h S.rt.k
  have hk : (S.rt.k : ℝ) ≤ BatchW.ancN S.rt.k S.R := by
    unfold BatchW.ancN
    have : S.rt.k < 2 ^ S.rt.k := Nat.lt_two_pow_self
    push_cast
    have : (S.rt.k : ℝ) ≤ 2 ^ S.rt.k := by exact_mod_cast this.le
    have : (0 : ℝ) ≤ 2 * (S.rt.k * 2 ^ S.rt.k + 3 * S.R) := by positivity
    linarith
  have hh0 : (0 : ℝ) ≤ S.h := Nat.cast_nonneg _
  have hg0 : (0 : ℝ) ≤ nGrp S.M S.q := Nat.cast_nonneg _
  have ha0 : (0 : ℝ) ≤ BatchW.ancN S.rt.k S.R := Nat.cast_nonneg _
  have hgW : (nGrp S.M S.q : ℝ) ≤ W := by linarith
  have hhW : (S.h : ℝ) ≤ W := by linarith
  have hkW : (S.rt.k : ℝ) ≤ W := by linarith
  have hW0 : 0 ≤ W := by linarith
  have hb' : (S.checkBits : ℝ) ≤ 60 * nGrp S.M S.q * (S.h + 1) ^ 4 * (S.rt.k + S.h + 2) := by
    unfold SpecW.checkBits
    exact_mod_cast hb
  refine hb'.trans ?_
  unfold checkPoly
  have e1 : (S.h + 1 : ℝ) ^ 4 ≤ (W + 1) ^ 4 := pow_le_pow_left₀ (by linarith) (by linarith) 4
  have e2 : 60 * (nGrp S.M S.q : ℝ) * (S.h + 1) ^ 4 ≤ 60 * W * (W + 1) ^ 4 :=
    mul_le_mul (by linarith) e1 (by positivity) (by positivity)
  exact mul_le_mul e2 (by linarith) (by positivity) (by positivity)

/-- **The checks are polynomial in the width**: the cost of one check at every coded level is at
most `W · Φ(W)` for the width cost `W` of one invocation at any label sizes. -/
theorem towerCheckBits_le : ∀ {H T w : ℕ} (D : TD K hc jc H T w) (lz lw : ℕ),
    (towerCheckBits D : ℝ) ≤ (tower bexp m nb D).wcost lz lw *
      checkPoly ((tower bexp m nb D).wcost lz lw)
  | _, _, _, .leaf ah al eAd, lz, lw => by
    have h0 := leaf_wcost_nonneg (K := K) bexp m nb ah al eAd lz lw
    simp only [towerCheckBits, Nat.cast_zero]
    exact mul_nonneg h0 (checkPoly_nonneg h0)
  | _, _, _, .node (H := H) D S hM, lz, lw => by
    set W' := (tower bexp m nb D).wcost lz (lw + 2 + Fintype.card (PSG (hc H) (jc H))) with hW'
    set W := (tower bexp m nb (TD.node D S hM)).wcost lz lw with hW
    have h0 : 0 ≤ W' := tower_wcost_nonneg bexp m nb D _ _
    have hge := wcost_node_ge bexp m nb D S hM lz lw h0
    have ih := towerCheckBits_le D lz (lw + 2 + Fintype.card (PSG (hc H) (jc H)))
    rw [← hW'] at ih
    have hS : (S.checkBits : ℝ) ≤ checkPoly W :=
      checkBits_le_poly S (by linarith)
    have hWW : W' ≤ W - 1 := by
      have : (0 : ℝ) ≤ S.h + BatchW.ancN S.rt.k S.R + nGrp S.M S.q := by positivity
      linarith
    have hm : checkPoly W' ≤ checkPoly W := checkPoly_mono h0 (by linarith)
    have hp0 : 0 ≤ checkPoly W' := checkPoly_nonneg h0
    have h1 : W' * checkPoly W' ≤ (W - 1) * checkPoly W :=
      mul_le_mul hWW hm hp0 (by linarith)
    simp only [towerCheckBits]
    push_cast
    nlinarith

end Tower

end Graded
