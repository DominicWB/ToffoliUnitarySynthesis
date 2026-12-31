import GradedSynthesis.Gen.PrgLeafCost
import GradedSynthesis.Gen.CallRecCost

/-!
# The description of a leaf-level call in the recursion of the call circuits (Theorem 2.2)

The description `leafCR` of a leaf-level call (`Gen/PrgLeaf.lean`, Section 7.1) as a generator of
the recursive description of the call circuits (`Gen/CallRec.lean`, `Gen/CallRecCost.lean`):

* **`feedOK_leafCR`**: both consumptions of the description have registers of the length of their
  rule, the data register (the port of the lookup) and the resource disjoint wire by wire
  (`Prg.FeedOK`, the condition of the legalisation `Prg.legalP`), for every injective numbering of
  the canonical wires (`feedOK_leafCR_leafC` at the layout `l`);
* **`describes_leafCR`**: at the layout `l`, the generator describes the leaf-level call
  `Plan.leafC desc` (`CallRec.Describes`);
* **`costLE_leafCR`**: the cost of the generator is affine in the cost of the numbering
  (`CallRec.CostLE` with the fixed part `leafA` and the number `leafN` of numbering evaluations),
  since the bounds `callCost`, `ruleCost` are affine in it (`callCost_eq`, `ruleCost_eq`);
* **`sizeLE_leafCR`**: the size bound `leafSize` (`CallRec.SizeLE`);
* **`shapeOK_leafCR`**: the description has no repetition node and all its wires are values of the
  numbering (`CallRec.ShapeOK`).
-/

set_option linter.unusedSectionVars false
set_option synthInstance.maxSize 4096

namespace Graded

namespace Gen

open Exec

namespace PrgLeaf

open _root_.Graded.LeafCall (wd)

/-! ### Wires of relabelled and legalised gate lists -/

/-- The wires of a legalised gate are wires of the gate. -/
lemma mem_wires_legalR {g g' : Gate ℕ} (hg : g' ∈ (Leaf.legalR g).val) {v : ℕ}
    (hv : v ∈ g'.wires) : v ∈ g.wires := by
  cases g <;> simp only [Leaf.legalR, val_bind, val_pure, eqN_val] at hg <;>
    (try split_ifs at hg) <;>
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hg <;>
    (try rcases hg with rfl | rfl | rfl) <;>
    simp_all [Gate.wires]

/-- The wires of a relabelled gate list are values of the relabelling. -/
lemma wires_map_lt {ι : Type*} (f : ι → ℕ) (l : List (Gate ι)) {N : ℕ} (hf : ∀ x, f x < N) :
    ∀ g ∈ l.map (Gate.map f), ∀ v ∈ g.wires, v < N := by
  intro g hg v hv
  obtain ⟨g₀, -, rfl⟩ := List.mem_map.1 hg
  rw [Micro.wires_map_eq] at hv
  obtain ⟨x, -, rfl⟩ := List.mem_map.1 hv
  exact hf x

/-- The wires of a relabelled register are values of the relabelling. -/
lemma reg_map_lt {ι : Type*} {n : ℕ} (f : ι → ℕ) (r : Fin n → ι) {N : ℕ} (hf : ∀ x, f x < N) :
    ∀ v ∈ (List.ofFn r).map f, v < N := by
  intro v hv
  obtain ⟨x, -, rfl⟩ := List.mem_map.1 hv
  exact hf x

/-- **The wires of the interpreter on the call's wires** are values of the numbering. -/
lemma cIR_wires_lt {N : ℕ} (B bexp m K : ℕ) (sR : ℕ → Cnt ℕ) (hsv : ∀ r, (sR r).val < N) :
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
  exact hsv _

/-! ### Legalisable consumptions and the shape of the description -/

section Feed

variable {bexp m K Lr Lc Li ah al : ℕ}

/-- The wires of the selected leaf call of a leaf-level call. -/
local notation "LW" => _root_.Graded.Level.Lf.LfW bexp m K Lr Lc Li ah al

/-- The canonical wires of a leaf-level call. -/
local notation "LC" => _root_.Graded.Level.Lf.LfCW bexp m K Lr Lc Li ah al

/-- The rank of a wire of the selected leaf call, as a number. -/
local notation "rkW" v:max => ((Rk.rk (v : LW) : Fin (Rk.card LW)) : ℕ)

/-- The rank of a canonical wire, as a number. -/
local notation "rkC" v:max => ((Rk.rk (v : LC) : Fin (Rk.card LC)) : ℕ)

/-- The offsets. -/
local notation "𝒪" => lfOff bexp m K Lr Lc Li ah al

/-- The rules of a leaf-level call measure `2 w` bits. -/
lemma lfRuleR_m (b : Bool) (dR : ℕ → ℕ → ℕ → ℕ → ℕ → Cnt Bool) (sR : ℕ → Cnt ℕ) :
    (lfRuleR b Lr Lc Li ah al K 𝒪 dR sR).val.m = wd ah al K + wd ah al K := by
  simp only [lfRuleR, val_bind, val_pure]
  exact lfOff_ww bexp m K Lr Lc Li ah al

/-- **The consumptions of the description of a leaf-level call are legalisable**
(`Prg.FeedOK`): for an injective numbering `f` of the canonical wires computed by `wR` on their
ranks, both consumptions have a resource register and a data register (the port of the lookup)
of the length `2 w` of their rule, disjoint wire by wire. -/
theorem feedOK_leafCR (B : ℕ) (f : LC → ℕ) (hf : Function.Injective f) (wR : ℕ → Cnt ℕ)
    (hw : ∀ v : LC, (wR (rkC v)).val = f v) (dR : ℕ → ℕ → ℕ → ℕ → ℕ → Cnt Bool) :
    Prg.FeedOK (leafCR B bexp m K Lr Lc Li ah al dR wR).val := by
  have hs : ∀ v : LW, (Micro.thenR (placeR 𝒪) wR (rkW v)).val =
      (f ∘ _root_.Graded.Level.Lf.place) v := by
    intro v
    rw [Micro.thenR_val, placeR_val, hw]
    rfl
  have hf' : Function.Injective (f ∘ _root_.Graded.Level.Lf.place) :=
    hf.comp _root_.Graded.Level.Lf.place_injective
  show Prg.FeedOK (leafCallR B bexp m K Lr Lc Li ah al 𝒪 dR (Micro.thenR (placeR 𝒪) wR)).val
  simp only [leafCallR, val_bind, val_pure]
  rw [lfOff_L, lfOff_s0, SelLeaf.callRegsR_val false _ _ hs, SelLeaf.callRegsR_val true _ _ hs]
  refine ⟨trivial, ⟨?_, ?_, ?_⟩, trivial, ⟨?_, ?_, ?_⟩, trivial⟩
  · rw [lfRuleR_m, List.length_map, List.length_ofFn]
  · rw [lfRuleR_m, List.length_map, List.length_ofFn]
  · intro i
    rw [lfRuleR_m]
    by_cases hi : i < wd ah al K + wd ah al K
    · left
      rw [List.getD_eq_getElem _ _ (by simpa using hi),
        List.getD_eq_getElem _ _ (by simpa using hi)]
      simp only [List.getElem_map, List.getElem_ofFn]
      intro h
      exact _root_.Graded.XorLk.Wires.res_ne_port _ ⟨i, hi⟩ ⟨i, hi⟩ (hf' h).symm
    · right
      omega
  · rw [lfRuleR_m, List.length_map, List.length_ofFn]
  · rw [lfRuleR_m, List.length_map, List.length_ofFn]
  · intro i
    rw [lfRuleR_m]
    by_cases hi : i < wd ah al K + wd ah al K
    · left
      rw [List.getD_eq_getElem _ _ (by simpa using hi),
        List.getD_eq_getElem _ _ (by simpa using hi)]
      simp only [List.getElem_map, List.getElem_ofFn]
      intro h
      exact _root_.Graded.XorLk.Wires.res_ne_port _ ⟨i, hi⟩ ⟨i, hi⟩ (hf' h).symm
    · right
      omega

/-- **The description of a leaf-level call has no repetition node and all its wires are values of
the numbering**: for a numbering `wR` of the canonical wires with values below `2^Z` at every
argument, every wire of its gate lists and registers is below `2^Z` (`CallRec.ShapeOK`). -/
theorem shapeOK_leafCR (Z B : ℕ) (dR : ℕ → ℕ → ℕ → ℕ → ℕ → Cnt Bool) :
    CallRec.ShapeOK Z (fun wR => leafCR B bexp m K Lr Lc Li ah al dR wR) := by
  intro gR hv
  have hsv : ∀ r, (Micro.thenR (placeR 𝒪) gR r).val < 2 ^ Z := fun r => by
    rw [Micro.thenR_val]; exact hv _
  have hs : ∀ v : LW, (Micro.thenR (placeR 𝒪) gR (rkW v)).val =
      (fun v : LW => (Micro.thenR (placeR 𝒪) gR (rkW v)).val) v := fun v => rfl
  have hf : ∀ v : LW, (fun v : LW => (Micro.thenR (placeR 𝒪) gR (rkW v)).val) v < 2 ^ Z :=
    fun v => hsv _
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
    · exact cIR_wires_lt B bexp m K _ hsv g hg v hv
  · exact wires_map_lt _ _ hf g hg v hv

end Feed

/-- **The consumptions of the description of the leaf-level call `Plan.leafC` are
legalisable** (`Prg.FeedOK`), for every injective numbering `f` of the canonical wires
`P.CW 0 Lr Lc Li P.LfSc` computed by `wR` on their ranks. -/
theorem feedOK_leafCR_leafC {l : ℕ} (P : _root_.Graded.Level.Plan l) {Lr Lc Li : ℕ}
    (f : P.CW 0 Lr Lc Li P.LfSc → ℕ) (hf : Function.Injective f) (wR : ℕ → Cnt ℕ)
    (hw : ∀ v : P.CW 0 Lr Lc Li P.LfSc,
      (wR (Rk.rk v : Fin (Rk.card (P.CW 0 Lr Lc Li P.LfSc)))).val = f v)
    (dR : ℕ → ℕ → ℕ → ℕ → ℕ → Cnt Bool) :
    Prg.FeedOK (leafCR 7 (_root_.Graded.Depth.bexp l) (_root_.Graded.Round.gridExp l)
      (_root_.Graded.Round.KL l) Lr Lc Li P.ah P.al dR wR).val :=
  feedOK_leafCR 7 f hf wR hw dR

/-- **The leaf generator describes the leaf-level call** (`CallRec.Describes`): at the layout
`l`, for the bits `dR` of the leaf strings of `desc` on ranks, the description `leafCR 7 …`
expands, for every injective numbering of the canonical wires computed on their ranks, to the
leaf-level call `Plan.leafC desc` relabelled, with legalisable consumptions. -/
theorem describes_leafCR {l : ℕ} (P : _root_.Graded.Level.Plan l)
    {F : _root_.Graded.Round.SeedFamily l} {Lr Lc Li : ℕ}
    (desc : P.DescF (F := F) 0 Lr Lc Li) (dR : ℕ → ℕ → ℕ → ℕ → ℕ → Cnt Bool)
    (hd : ∀ (r : Bits (Fin Lr)) (c : Bits (Fin Lc)) (i : Bits (Fin Li))
      (a : Bits (Fin (P.Lin 0))) (k : Fin (_root_.Graded.Round.KL l)),
      (dR (Rk.rk r : Fin (Rk.card (Bits (Fin Lr)))) (Rk.rk c : Fin (Rk.card (Bits (Fin Lc))))
        (Rk.rk i : Fin (Rk.card (Bits (Fin Li))))
        (Rk.rk a : Fin (Rk.card (Bits (Fin (P.Lin 0))))) k).val = desc r c i a k) :
    CallRec.Describes (fun wR => leafCR 7 (_root_.Graded.Depth.bexp l)
      (_root_.Graded.Round.gridExp l) (_root_.Graded.Round.KL l) Lr Lc Li P.ah P.al dR wR)
      (P.leafC desc) :=
  fun g hg gR hgR => ⟨leafCR_val_leafC P desc g hg gR hgR dR hd, feedOK_leafCR 7 g hg gR hgR dR⟩

/-! ### The cost, affine in the cost of the numbering, and the size -/

/-- The number of evaluations of the numbering in the cost bound `ruleCost` of a rule. -/
def ruleN (Lr Lc Li w : ℕ) : ℕ :=
  2 ^ Lr * 2 ^ Li + 2 ^ Lc + 2 ^ Lc * (w + w + 1) + (w + w) + 2 + (w + w)

/-- The number of evaluations of the numbering in the cost bound `callCost`. -/
def callN (bexp m K L ah al : ℕ) : ℕ :=
  4 * K + 4 * (2 * 2 ^ (ah + 1) + 2 * 2 ^ (al + 1) + 3 * (2 ^ al * K)) +
    4 * (XorLk.regOff L ah al K).ww +
    3 * (_root_.Graded.Micro.nD bexp m K + (Prog.k2 bexp + 2) + 1) +
    1000 * (_root_.Graded.Micro.nD bexp m K + m + bexp + 1)

/-- **The cost bound of a rule is affine in the cost of the numbering.** -/
lemma ruleCost_eq (Z Lr Lc Li ah al w cs cd : ℕ) :
    ruleCost Z Lr Lc Li ah al w cs cd =
      ruleCost Z Lr Lc Li ah al w 0 cd + ruleN Lr Lc Li w * cs := by
  unfold ruleCost ruleN
  ring

/-- **The cost bound of the selected leaf call is affine in the cost of the numbering.** -/
lemma callCost_eq (B bexp m K L ah al Z cs : ℕ) :
    callCost B bexp m K L ah al Z cs =
      callCost B bexp m K L ah al Z 0 + callN bexp m K L ah al * cs := by
  unfold callCost callN XorLk.prepBound Micro.decBound
  ring

/-- The number of evaluations of the numbering of the canonical wires in the cost bound of a
leaf-level call. -/
def leafN (bexp m K Lr Lc Li ah al : ℕ) : ℕ :=
  callN bexp m K (Lr + Lc + Li) ah al + 2 * ruleN Lr Lc Li (wd ah al K)

/-- The fixed part of the cost bound of a leaf-level call: the offsets, the selected leaf call
and its rules with a numbering of cost `0`, and the placement (`7` operations per evaluation). -/
def leafA (B bexp m K Lr Lc Li ah al Z cd : ℕ) : ℕ :=
  (Lr + Lc + Li + 2 * ah + 2 * al + 64) * cB Z + callCost B bexp m K (Lr + Lc + Li) ah al Z 0 +
    2 * ruleCost Z Lr Lc Li ah al (wd ah al K) 0 cd + leafN bexp m K Lr Lc Li ah al * (7 * cB Z)

section Cost

variable {B bexp m K Lr Lc Li ah al : ℕ}

/-- **The cost of the description of a leaf-level call is affine in the cost of the numbering**
(`CallRec.CostLE`): under the operand bound `LfZ` and with the bits `dR` of the leaf strings
costing at most `cd` on their ranks, at most `leafA + leafN · cg` for every numbering of the
canonical wires with values below `2^Z` whose evaluations cost at most `cg`. -/
theorem costLE_leafCR {Z : ℕ} (hZ : LfZ B bexp m K Lr Lc Li ah al Z)
    (dR : ℕ → ℕ → ℕ → ℕ → ℕ → Cnt Bool) (cd : ℕ)
    (hd : ∀ a l c ad k, a < 2 ^ Lr → l < 2 ^ Lc → c < 2 ^ Li → ad < 2 ^ (ah + al) → k < K →
      (dR a l c ad k).cost ≤ cd) :
    CallRec.CostLE Z (fun wR => leafCR B bexp m K Lr Lc Li ah al dR wR)
      (leafA B bexp m K Lr Lc Li ah al Z cd) (leafN bexp m K Lr Lc Li ah al) := by
  intro cg gR hv hc
  have h := leafCR_cost_le hZ gR cg (fun r _ => hc r) (fun r _ => hv r) dR cd hd
  refine h.trans (le_of_eq ?_)
  rw [callCost_eq B bexp m K (Lr + Lc + Li) ah al Z (7 * cB Z + cg),
    ruleCost_eq Z Lr Lc Li ah al (wd ah al K) (7 * cB Z + cg) cd]
  unfold leafA leafN
  ring

/-- **The size of the description of a leaf-level call** (`CallRec.SizeLE`): under the operand
bound `LfZ`, at most `leafSize` for every numbering with values below `2^Z`. -/
theorem sizeLE_leafCR {Z : ℕ} (hZ : LfZ B bexp m K Lr Lc Li ah al Z)
    (dR : ℕ → ℕ → ℕ → ℕ → ℕ → Cnt Bool) :
    CallRec.SizeLE Z (fun wR => leafCR B bexp m K Lr Lc Li ah al dR wR)
      (leafSize bexp m K Lr Lc Li ah al Z) :=
  fun gR hv => leafCR_size_le hZ gR (fun r _ => hv r) dR

end Cost

end PrgLeaf

end Gen

end Graded
