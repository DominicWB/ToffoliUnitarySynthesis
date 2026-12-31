import GradedSynthesis.Gen.PrgLeafFeed
import GradedSynthesis.Level.Explicit

/-!
# The leaf generator on the ranks of the wires of its call (Theorem 2.2)

The generator `leafCR` of the description of a leaf-level call (`Gen/PrgLeaf.lean`, Section 7.1)
evaluates its numbering only at the ranks of the canonical wires of the call. Its bounds therefore
hold for numberings bounded only on these ranks (`CallRec.CostLED`, `CallRec.SizeLED`,
`CallRec.ShapeOKD`, with `D` the number of the canonical wires):

* **`costLED_leafCR`**: the cost, at most `leafA + leafN · cg`;
* **`sizeLED_leafCR`**: the size, at most `leafSize`;
* **`shapeOKD_leafCR`**: no repetition node and every wire below `2^Z`;
* `card_CW_leaf`: at the layout `l`, the canonical wires `Lf.LfCW` are as many as the wires
  `P.CW 0 Lr Lc Li (ScX P 0 Lr Lc Li)` of the call circuit `circX` at height zero;
* **`costLED_leafCR_leafC`**, **`sizeLED_leafCR_leafC`**, **`shapeOKD_leafCR_leafC`**: the three
  bounds at the layout `l`, on the ranks below this number.
-/

set_option linter.unusedSectionVars false
set_option synthInstance.maxSize 4096

namespace Graded

namespace Gen

open Exec

namespace PrgLeaf

open _root_.Graded.LeafCall (wd)

/-- **The wires of the interpreter on the call's wires are values of the numbering** on the
ranks of the interpreter's wires. -/
lemma cIR_wires_ltD {N : ℕ} (B bexp m K : ℕ) (sR : ℕ → Cnt ℕ)
    (hsv : ∀ r, r < Rk.card (_root_.Graded.Micro.PL bexp m K ⊕
      Fin (_root_.Graded.Micro.tL bexp m K)) → (sR r).val < N) :
    ∀ g ∈ (SelLeaf.cIR B bexp m K sR).val, ∀ v ∈ g.wires, v < N := by
  intro g hg v hv
  have hval := Micro.leafGR_val B (fun x => (sR (Rk.rk x : Fin (Rk.card
    (_root_.Graded.Micro.PL bexp m K ⊕ Fin (_root_.Graded.Micro.tL bexp m K))))).val) sR
    (fun x => rfl)
  change g ∈ (Leaf.legalListR (Micro.leafGR B bexp m K sR).val).val at hg
  rw [Leaf.legalListR, flatMapC_val, List.mem_flatMap] at hg
  obtain ⟨g₀, hg₀, hg'⟩ := hg
  have hv₀ := mem_wires_legalR hg' hv
  rw [hval] at hg₀
  obtain ⟨g₁, -, rfl⟩ := List.mem_map.1 hg₀
  rw [Micro.wires_map_eq] at hv₀
  obtain ⟨x, -, rfl⟩ := List.mem_map.1 hv₀
  exact hsv _ (Rk.rk (Micro.outX x)).isLt

section Dom

variable {B bexp m K Lr Lc Li ah al : ℕ}

/-- The wires of the selected leaf call of a leaf-level call. -/
local notation "LW" => _root_.Graded.Level.Lf.LfW bexp m K Lr Lc Li ah al

/-- The canonical wires of a leaf-level call. -/
local notation "LC" => _root_.Graded.Level.Lf.LfCW bexp m K Lr Lc Li ah al

/-- The rank of a wire of the selected leaf call, as a number. -/
local notation "rkW" v:max => ((Rk.rk (v : LW) : Fin (Rk.card LW)) : ℕ)

/-- The offsets. -/
local notation "𝒪" => lfOff bexp m K Lr Lc Li ah al

/-- **The cost of the description of a leaf-level call on the ranks of its wires**
(`CallRec.CostLED`): under the operand bound `LfZ` and with the bits `dR` of the leaf strings
costing at most `cd` on their ranks, at most `leafA + leafN · cg` for every numbering whose values
at the ranks of the canonical wires are below `2^Z` and whose evaluations there cost at most
`cg`. -/
theorem costLED_leafCR {Z : ℕ} (hZ : LfZ B bexp m K Lr Lc Li ah al Z)
    (dR : ℕ → ℕ → ℕ → ℕ → ℕ → Cnt Bool) (cd : ℕ)
    (hd : ∀ a l c ad k, a < 2 ^ Lr → l < 2 ^ Lc → c < 2 ^ Li → ad < 2 ^ (ah + al) → k < K →
      (dR a l c ad k).cost ≤ cd) :
    CallRec.CostLED Z (Rk.card LC) (fun wR => leafCR B bexp m K Lr Lc Li ah al dR wR)
      (leafA B bexp m K Lr Lc Li ah al Z cd) (leafN bexp m K Lr Lc Li ah al) := by
  intro cg gR hv hc
  have h := leafCR_cost_le hZ gR cg hc hv dR cd hd
  refine h.trans (le_of_eq ?_)
  rw [callCost_eq B bexp m K (Lr + Lc + Li) ah al Z (7 * cB Z + cg),
    ruleCost_eq Z Lr Lc Li ah al (wd ah al K) (7 * cB Z + cg) cd]
  unfold leafA leafN
  ring

/-- **The size of the description of a leaf-level call on the ranks of its wires**
(`CallRec.SizeLED`): under the operand bound `LfZ`, at most `leafSize` for every numbering whose
values at the ranks of the canonical wires are below `2^Z`. -/
theorem sizeLED_leafCR {Z : ℕ} (hZ : LfZ B bexp m K Lr Lc Li ah al Z)
    (dR : ℕ → ℕ → ℕ → ℕ → ℕ → Cnt Bool) :
    CallRec.SizeLED Z (Rk.card LC) (fun wR => leafCR B bexp m K Lr Lc Li ah al dR wR)
      (leafSize bexp m K Lr Lc Li ah al Z) :=
  fun gR hv => leafCR_size_le hZ gR hv dR

/-- **The shape of the description of a leaf-level call on the ranks of its wires**
(`CallRec.ShapeOKD`): for a numbering whose values at the ranks of the canonical wires are below
`2^Z`, the description has no repetition node and all its wires are below `2^Z`: it evaluates the
numbering only through the placement of the wires of the selected leaf call, at those ranks. -/
theorem shapeOKD_leafCR (Z B : ℕ) (dR : ℕ → ℕ → ℕ → ℕ → ℕ → Cnt Bool) :
    CallRec.ShapeOKD Z (Rk.card LC) (fun wR => leafCR B bexp m K Lr Lc Li ah al dR wR) := by
  intro gR hv
  have hsv : ∀ r, r < Rk.card LW → (Micro.thenR (placeR 𝒪) gR r).val < 2 ^ Z :=
    fun r hr => thenR_placeR_lt gR hv r hr
  have hs : ∀ v : LW, (Micro.thenR (placeR 𝒪) gR (rkW v)).val =
      (fun v : LW => (Micro.thenR (placeR 𝒪) gR (rkW v)).val) v := fun v => rfl
  have hf : ∀ v : LW, (fun v : LW => (Micro.thenR (placeR 𝒪) gR (rkW v)).val) v < 2 ^ Z :=
    fun v => hsv _ (Rk.rk v).isLt
  have hI : ∀ r, r < Rk.card (_root_.Graded.Micro.PL bexp m K ⊕
      Fin (_root_.Graded.Micro.tL bexp m K)) → (Micro.thenR (placeR 𝒪) gR r).val < 2 ^ Z :=
    fun r hr => hsv r (lt_of_lt_of_le hr (SelLeaf.card_PLT_le (L := Lr + Lc + Li) (ah := ah)
      (al := al) (C := _root_.Graded.Level.Lf.RoX Lr Lc Li (_root_.Graded.Level.Lf.kw ah al K))))
  show Prg.RepFree (leafCallR B bexp m K Lr Lc Li ah al 𝒪 dR (Micro.thenR (placeR 𝒪) gR)).val ∧
    Prg.WireBound (2 ^ Z) (leafCallR B bexp m K Lr Lc Li ah al 𝒪 dR
      (Micro.thenR (placeR 𝒪) gR)).val
  simp only [leafCallR, val_bind, val_pure]
  rw [lfOff_L, lfOff_s0, SelLeaf.callPreR_val _ _ hs, SelLeaf.callRegsR_val false _ _ hs,
    SelLeaf.callRegsR_val true _ _ hs, SelLeaf.callPostR_val _ _ hs]
  refine ⟨⟨trivial, trivial, trivial, trivial, trivial⟩, wires_map_lt _ _ hf,
    ⟨reg_map_lt _ _ hf, reg_map_lt _ _ hf⟩, ?_, ⟨reg_map_lt _ _ hf, reg_map_lt _ _ hf⟩,
    wires_map_lt _ _ hf⟩
  simp only [SelLeaf.callMidR, val_bind, XorLk.regOffR_val, appendC_val]
  rw [XorLk.postR_val _ _ _ (SelLeaf.heLk false _ _ hs),
    XorLk.preR_val _ _ _ (SelLeaf.heLk true _ _ hs)]
  intro g hg v hv
  rcases List.mem_append.1 hg with hg | hg
  · rcases List.mem_append.1 hg with hg | hg
    · exact wires_map_lt _ _ hf g hg v hv
    · exact cIR_wires_ltD B bexp m K _ hI g hg v hv
  · exact wires_map_lt _ _ hf g hg v hv

end Dom

/-! ### At the layout `l` -/

section Plan

variable {l : ℕ} (P : _root_.Graded.Level.Plan l)

/-- **The number of the canonical wires of a leaf-level call** at the layout `l`: the wires
`P.CW 0 Lr Lc Li (ScX P 0 Lr Lc Li)` of the call circuit `circX` at height zero. -/
lemma card_CW_leaf (Lr Lc Li : ℕ) :
    Rk.card (P.CW 0 Lr Lc Li (_root_.Graded.Level.ScX P 0 Lr Lc Li)) =
      Rk.card (_root_.Graded.Level.Lf.LfCW (_root_.Graded.Depth.bexp l)
        (_root_.Graded.Round.gridExp l) (_root_.Graded.Round.KL l) Lr Lc Li P.ah P.al) :=
  rfl

/-- **The cost of the leaf generator at the layout `l`** on the ranks of the wires of the leaf
call (`CallRec.CostLED`): `costLED_leafCR` with `B = 7`. -/
theorem costLED_leafCR_leafC {Lr Lc Li Z : ℕ}
    (hZ : LfZ 7 (_root_.Graded.Depth.bexp l) (_root_.Graded.Round.gridExp l)
      (_root_.Graded.Round.KL l) Lr Lc Li P.ah P.al Z)
    (dR : ℕ → ℕ → ℕ → ℕ → ℕ → Cnt Bool) (cd : ℕ)
    (hd : ∀ a b c ad k, a < 2 ^ Lr → b < 2 ^ Lc → c < 2 ^ Li → ad < 2 ^ (P.ah + P.al) →
      k < _root_.Graded.Round.KL l → (dR a b c ad k).cost ≤ cd) :
    CallRec.CostLED Z (Rk.card (P.CW 0 Lr Lc Li (_root_.Graded.Level.ScX P 0 Lr Lc Li)))
      (fun wR => leafCR 7 (_root_.Graded.Depth.bexp l) (_root_.Graded.Round.gridExp l)
        (_root_.Graded.Round.KL l) Lr Lc Li P.ah P.al dR wR)
      (leafA 7 (_root_.Graded.Depth.bexp l) (_root_.Graded.Round.gridExp l)
        (_root_.Graded.Round.KL l) Lr Lc Li P.ah P.al Z cd)
      (leafN (_root_.Graded.Depth.bexp l) (_root_.Graded.Round.gridExp l)
        (_root_.Graded.Round.KL l) Lr Lc Li P.ah P.al) := by
  rw [card_CW_leaf]
  exact costLED_leafCR hZ dR cd hd

/-- **The size of the leaf generator at the layout `l`** on the ranks of the wires of the leaf
call (`CallRec.SizeLED`). -/
theorem sizeLED_leafCR_leafC {Lr Lc Li Z : ℕ}
    (hZ : LfZ 7 (_root_.Graded.Depth.bexp l) (_root_.Graded.Round.gridExp l)
      (_root_.Graded.Round.KL l) Lr Lc Li P.ah P.al Z)
    (dR : ℕ → ℕ → ℕ → ℕ → ℕ → Cnt Bool) :
    CallRec.SizeLED Z (Rk.card (P.CW 0 Lr Lc Li (_root_.Graded.Level.ScX P 0 Lr Lc Li)))
      (fun wR => leafCR 7 (_root_.Graded.Depth.bexp l) (_root_.Graded.Round.gridExp l)
        (_root_.Graded.Round.KL l) Lr Lc Li P.ah P.al dR wR)
      (leafSize (_root_.Graded.Depth.bexp l) (_root_.Graded.Round.gridExp l)
        (_root_.Graded.Round.KL l) Lr Lc Li P.ah P.al Z) := by
  rw [card_CW_leaf]
  exact sizeLED_leafCR hZ dR

/-- **The shape of the leaf generator at the layout `l`** on the ranks of the wires of the leaf
call (`CallRec.ShapeOKD`). -/
theorem shapeOKD_leafCR_leafC (Z : ℕ) {Lr Lc Li : ℕ} (dR : ℕ → ℕ → ℕ → ℕ → ℕ → Cnt Bool) :
    CallRec.ShapeOKD Z (Rk.card (P.CW 0 Lr Lc Li (_root_.Graded.Level.ScX P 0 Lr Lc Li)))
      (fun wR => leafCR 7 (_root_.Graded.Depth.bexp l) (_root_.Graded.Round.gridExp l)
        (_root_.Graded.Round.KL l) Lr Lc Li P.ah P.al dR wR) := by
  rw [card_CW_leaf]
  exact shapeOKD_leafCR Z 7 dR

end Plan

end PrgLeaf

end Gen

end Graded
