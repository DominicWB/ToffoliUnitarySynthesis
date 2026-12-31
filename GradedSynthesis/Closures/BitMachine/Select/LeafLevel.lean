import GradedSynthesis.Closures.BitMachine.Select.ExtRead
import GradedSynthesis.Closures.BitMachine.Select.Weights
import GradedSynthesis.Closures.BitMachine.Select.SwapPend
import GradedSynthesis.Closures.BitMachine.Select.WalshWrap
import GradedSynthesis.Closures.BitMachine.Select.BankChoice
import GradedSynthesis.Closures.BitMachine.Select.ColourCore
import GradedSynthesis.Closures.BitMachine.Select.ElemLevel
import GradedSynthesis.Closures.BitMachine.Select.NodeAssemble
import GradedSynthesis.Lookup.SelLeaf

/-!
# Height-1 reduced-address leaf level (Section 7.1–7.2)

Constructs the height-1 reduced-address leaf level (`H = 1`, `h = 0`, depth `j = kk l`) by
instantiating `Round.selCall_records` and `Round.selCall_counts` with `extCorr` reading directly
from the node's shared retained-plus-`adj` indicators `gAdj`, mapped onto an arbitrary ambient
wire type `ι` via `RecordsAre.map_of`, wrapped by a 3-gate elementary mode bridge
`(chAdj, chEn) → Fin 2`, and plugged into `nodeAssemble`:

* `eLeafAddr hl`: explicit wire-level bijection
  `(Prog.FW (Round.hcL l 0) (Round.jcL l 0) ⊕ Fin (Round.jcL l 0)) ≃ Fin (ahK hl) ⊕ Fin (alK hl)`
  built from `finSumFinEquiv` and `finCongr`;
* `leafTableOfDesc`, `leafTable`, `leafMat`: reduced-address leaf lookup table and padded
  `wLeaf hl × wLeaf hl` matrix matching `Node.altsG` and `XorLk.Wires.lkQ`;
* `leafModeBridge`: 3-gate elementary mode bridge (`μ 0 := chEn ∧ ¬chAdj`, `μ 1 := chEn ∧ chAdj`,
  2 Toffolis, `chAdj`/`chEn` strictly read-only) with `modeOp U μ = Logical.execOp U chAdj chEn`;
* `leafSlotCall`: directly-`Elem` circuit satisfying `ColourCore.CallSpec` with exact record
  weights `teleWeights (wLeaf hl + wLeaf hl)`, consuming 2 pending phase states of width
  `wLeaf hl`, with explicit `tofCount`, `opCount`, and shared-scratch bounds;
* `leafLevelCost` and `elemLevel_one`: height-1 `ElemLevel CSF SB hl 1` matching
  `Round.decU hl 1` and `tauRec SB hl 1 = 6 * 2 ^ Depth.ff (Depth.uu l (Depth.kk l)) * wLeaf hl`.
-/

open Matrix

set_option linter.unusedSectionVars false
set_option synthInstance.maxSize 16384

namespace Graded

namespace Prop21

open Prog Node Logical Depth

/-! ### Part 1: Reduced-address split at height `1` (`h = 0`, `j = kk l`) -/

section LeafAddr

/-- At `h = 0`, `hcL l 0 + 2 * jcL l 0 = MkExp l`. -/
lemma hcL_zero_add_two_jcL_zero {l : ℕ} (hl : 4095 ≤ l) :
    Round.hcL l 0 + 2 * Round.jcL l 0 = Round.MkExp l := by
  have hf : Depth.ff (Depth.uu l (Depth.kk l)) ≤ Depth.uu l (Depth.kk l) :=
    Depth.ff_le (Round.uu_kk_ge hl)
  simp only [Round.hcL, Round.cbS, Round.jcL, Round.MkExp, Nat.sub_zero]
  omega

/-- Wire-count equality `(hcL l 0 + jcL l 0) + jcL l 0 = ahK hl + alK hl`. -/
lemma leafAddr_card_eq {l : ℕ} (hl : 4095 ≤ l) :
    (Round.hcL l 0 + Round.jcL l 0) + Round.jcL l 0 = ahK hl + alK hl := by
  rw [ahK_add_alK hl, ← hcL_zero_add_two_jcL_zero hl]
  omega

/-- Explicit wire-level equivalence from the reduced address wires
`Prog.FW (hcL l 0) (jcL l 0) ⊕ Fin (jcL l 0)` to the leaf-lookup split
`Fin (ahK hl) ⊕ Fin (alK hl)`. -/
noncomputable def eLeafAddr {l : ℕ} (hl : 4095 ≤ l) :
    (Prog.FW (Round.hcL l 0) (Round.jcL l 0) ⊕ Fin (Round.jcL l 0)) ≃
      Fin (ahK hl) ⊕ Fin (alK hl) :=
  ((Equiv.sumCongr finSumFinEquiv (Equiv.refl (Fin (Round.jcL l 0)))).trans
    finSumFinEquiv).trans <|
    (finCongr (leafAddr_card_eq hl)).trans finSumFinEquiv.symm

/-- Reconstruct a reduced cell address `Node.AltG (hcL l 0) (jcL l 0)` from `(hi, lo)` via
`eLeafAddr`. -/
noncomputable def altOfLeafAddr {l : ℕ} (hl : 4095 ≤ l)
    (hi : Bits (Fin (ahK hl))) (lo : Bits (Fin (alK hl))) :
    Node.AltG (Round.hcL l 0) (Round.jcL l 0) :=
  (fun w => Sum.elim hi lo (eLeafAddr hl (.inl w)),
   fun u => Sum.elim hi lo (eLeafAddr hl (.inr u)))

/-- Reading `(hi, lo)` through `(eLeafAddr hl).symm` on `(p, r ∘ Sum.inr)` recovers
`Node.altG (z ∘ p) (z ∘ r)`. -/
lemma altOfLeafAddr_comp {l : ℕ} (hl : 4095 ≤ l) {ι : Type*}
    (p r : Prog.FW (Round.hcL l 0) (Round.jcL l 0) → ι) (z : Bits ι) :
    altOfLeafAddr hl
        (fun i => z (Sum.elim p (fun u => r (.inr u)) ((eLeafAddr hl).symm (.inl i))))
        (fun j => z (Sum.elim p (fun u => r (.inr u)) ((eLeafAddr hl).symm (.inr j)))) =
      Node.altG (z ∘ p) (z ∘ r) := by
  have helim : ∀ y : Fin (ahK hl) ⊕ Fin (alK hl),
      Sum.elim
        (fun i => z (Sum.elim p (fun u => r (.inr u)) ((eLeafAddr hl).symm (.inl i))))
        (fun j => z (Sum.elim p (fun u => r (.inr u)) ((eLeafAddr hl).symm (.inr j)))) y =
      z (Sum.elim p (fun u => r (.inr u)) ((eLeafAddr hl).symm y)) := by
    rintro (i | j) <;> rfl
  refine Prod.ext (funext fun w => ?_) (funext fun u => ?_)
  · simp only [altOfLeafAddr, helim, Equiv.symm_apply_apply, Sum.elim_inl]
    rfl
  · simp only [altOfLeafAddr, helim, Equiv.symm_apply_apply, Sum.elim_inr]
    rfl

/-- Reduced-address leaf string table for a single height-1 finite description `desc` and a fixed
colour `c : Fin (Round.hcL l 0) → Bool`. -/
noncomputable def leafTableOfDesc {l : ℕ} {F : Round.SeedFamily l} (hl : 4095 ≤ l)
    (desc : Round.FDesc F 1) (c : Fin (Round.hcL l 0) → Bool)
    (hi : Bits (Fin (ahK hl))) (lo : Bits (Fin (alK hl))) : Bits (Fin (Round.KL l)) :=
  Node.altsG (fun p r => desc.2 (Round.encBL hl 0 p, Round.encBL hl 0 r)) c
    (altOfLeafAddr hl hi lo)

/-- Reduced-address leaf string table indexed by the extended label
`u : Bits (Fin (Lr + Lc + (Lin + 1)))`, whose last bit selects `cA (labIn u (Fin.last Lin))`. -/
noncomputable def leafTable {l : ℕ} {F : Round.SeedFamily l} (hl : 4095 ≤ l) {Lr Lc Lin : ℕ}
    (P : Bits (Fin Lr) → Bits (Fin Lc) → Bits (Fin Lin) → Round.FDesc F 1)
    (cA : Bool → Fin (Round.hcL l 0) → Bool)
    (u : Bits (Fin (Lr + Lc + (Lin + 1))))
    (hi : Bits (Fin (ahK hl))) (lo : Bits (Fin (alK hl))) : Bits (Fin (Round.KL l)) :=
  leafTableOfDesc hl (P (labR u) (labC u) (Fin.init (labIn u)))
    (cA (labIn u (Fin.last Lin))) hi lo

/-- Padded `wLeaf hl × wLeaf hl` lookup matrix for a single height-1 description and colour `c`. -/
noncomputable def leafMat {l : ℕ} {F : Round.SeedFamily l} (hl : 4095 ≤ l)
    (desc : Round.FDesc F 1) (c : Fin (Round.hcL l 0) → Bool) :
    Matrix (Fin (wLeaf hl)) (Fin (wLeaf hl)) (ZMod 2) :=
  LeafCall.tableMatF fun hi lo k => bv (leafTableOfDesc hl desc c hi lo k)

/-- `XorLk.Wires.lkQ (leafTable hl P cA) u` equals `Parity.blockQ (leafMat hl ...)` verbatim. -/
lemma lkQ_leafTable_eq_blockQ {l : ℕ} {F : Round.SeedFamily l} (hl : 4095 ≤ l) {Lr Lc Lin : ℕ}
    (P : Bits (Fin Lr) → Bits (Fin Lc) → Bits (Fin Lin) → Round.FDesc F 1)
    (cA : Bool → Fin (Round.hcL l 0) → Bool)
    (u : Bits (Fin (Lr + Lc + (Lin + 1)))) :
    XorLk.Wires.lkQ (leafTable hl P cA) u =
      Parity.blockQ
        (leafMat hl (P (labR u) (labC u) (Fin.init (labIn u))) (cA (labIn u (Fin.last Lin)))) :=
  rfl

/-- Helpers linking `labR`, `labC`, `labIn` on `Fin (Lr + Lc + (Lin + 1))` to `Fin.init` and
`Fin.last`. -/
lemma labR_eq_init {Lr Lc Lin : ℕ} (u : Bits (Fin (Lr + Lc + (Lin + 1)))) :
    labR (Lr := Lr) (Lc := Lc) (Lin := Lin + 1) u =
      labR (Lr := Lr) (Lc := Lc) (Lin := Lin) (Fin.init u) := by
  funext i
  exact congrArg u (Fin.ext rfl)

lemma labC_eq_init {Lr Lc Lin : ℕ} (u : Bits (Fin (Lr + Lc + (Lin + 1)))) :
    labC (Lr := Lr) (Lc := Lc) (Lin := Lin + 1) u =
      labC (Lr := Lr) (Lc := Lc) (Lin := Lin) (Fin.init u) := by
  funext j
  exact congrArg u (Fin.ext rfl)

lemma init_labIn_eq_init {Lr Lc Lin : ℕ} (u : Bits (Fin (Lr + Lc + (Lin + 1)))) :
    Fin.init (labIn (Lr := Lr) (Lc := Lc) (Lin := Lin + 1) u) =
      labIn (Lr := Lr) (Lc := Lc) (Lin := Lin) (Fin.init u) := by
  funext k
  exact congrArg u (Fin.ext rfl)

lemma labIn_last_eq_last {Lr Lc Lin : ℕ} (u : Bits (Fin (Lr + Lc + (Lin + 1)))) :
    labIn (Lr := Lr) (Lc := Lc) (Lin := Lin + 1) u (Fin.last Lin) =
      u (Fin.last (Lr + Lc + Lin)) :=
  congrArg u (Fin.ext rfl)

/-- `2 ^ alK hl ≤ wLeaf hl`. -/
lemma two_pow_alK_le_wLeaf {l : ℕ} (hl : 4095 ≤ l) : 2 ^ alK hl ≤ wLeaf hl := by
  have hK := Round.one_le_KL l
  calc 2 ^ alK hl = 2 ^ alK hl * 1 := (Nat.mul_one _).symm
    _ ≤ 2 ^ alK hl * Round.KL l := Nat.mul_le_mul_left _ hK
    _ ≤ max (2 ^ ahK hl) (2 ^ alK hl * Round.KL l) := le_max_right _ _

end LeafAddr

/-! ### Part 2: 3-gate elementary mode bridge `(chAdj, chEn) → Fin 2` -/

section ModeBridge

variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-- 3-gate elementary mode bridge computing `μ 0 := chEn ∧ ¬chAdj` and `μ 1 := chEn ∧ chAdj`
into clean `μ : Fin 2 → ι`, keeping `chAdj` and `chEn` strictly read-only. -/
def leafModeBridge (chAdj chEn : ι) (μ : Fin 2 → ι) : List (Gate ι) :=
  [Gate.cnot chEn (μ 0), Gate.toffoli chEn chAdj (μ 0), Gate.toffoli chEn chAdj (μ 1)]

/-- Pairwise distinctness of `(chAdj, chEn, μ 0, μ 1)`. -/
structure LeafModeWires (chAdj chEn : ι) (μ : Fin 2 → ι) : Prop where
  adj_ne_en : chAdj ≠ chEn
  adj_ne_m0 : chAdj ≠ μ 0
  adj_ne_m1 : chAdj ≠ μ 1
  en_ne_m0  : chEn ≠ μ 0
  en_ne_m1  : chEn ≠ μ 1
  m0_ne_m1  : μ 0 ≠ μ 1

lemma leafModeBridge_classical (chAdj chEn : ι) (μ : Fin 2 → ι) :
    ∀ g ∈ leafModeBridge chAdj chEn μ, Circ.Classical g := by
  intro g hg
  simp only [leafModeBridge, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl <;> trivial

lemma leafModeBridge_elem {chAdj chEn : ι} {μ : Fin 2 → ι} (hw : LeafModeWires chAdj chEn μ) :
    ∀ g ∈ leafModeBridge chAdj chEn μ, g.Elem := by
  intro g hg
  simp only [leafModeBridge, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl
  · exact hw.en_ne_m0
  · exact ⟨hw.adj_ne_en.symm, hw.en_ne_m0, hw.adj_ne_m0⟩
  · exact ⟨hw.adj_ne_en.symm, hw.en_ne_m1, hw.adj_ne_m1⟩

lemma leafModeBridge_frame (chAdj chEn : ι) (μ : Fin 2 → ι) :
    Circ.Frame (leafModeBridge chAdj chEn μ)
      (fun w => w = chAdj ∨ w = chEn ∨ w = μ 0 ∨ w = μ 1) := by
  intro g hg w hw
  simp only [leafModeBridge, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl <;>
    simp only [Gate.wires, List.mem_cons, List.not_mem_nil, or_false] at hw
  · rcases hw with rfl | rfl <;> simp
  · rcases hw with rfl | rfl | rfl <;> simp
  · rcases hw with rfl | rfl | rfl <;> simp

lemma length_leafModeBridge (chAdj chEn : ι) (μ : Fin 2 → ι) :
    (leafModeBridge chAdj chEn μ).length = 3 := rfl

lemma tof_leafModeBridge (chAdj chEn : ι) (μ : Fin 2 → ι) :
    ((leafModeBridge chAdj chEn μ).map Gate.tof).sum = 2 := rfl

lemma listFn_leafModeBridge_off {chAdj chEn : ι} {μ : Fin 2 → ι} (z : Bits ι)
    {v : ι} (hv0 : v ≠ μ 0) (hv1 : v ≠ μ 1) :
    Circ.listFn (leafModeBridge chAdj chEn μ) z v = z v := by
  change tofFun chEn chAdj (μ 1) (tofFun chEn chAdj (μ 0) (cnotFun chEn (μ 0) z)) v = z v
  rw [tofFun_apply_ne hv1, tofFun_apply_ne hv0, cnotFun_apply_ne hv0]

lemma listFn_leafModeBridge_m0 {chAdj chEn : ι} {μ : Fin 2 → ι}
    (hw : LeafModeWires chAdj chEn μ) (z : Bits ι) (hm0 : z (μ 0) = false) :
    Circ.listFn (leafModeBridge chAdj chEn μ) z (μ 0) = (z chEn && !z chAdj) := by
  change tofFun chEn chAdj (μ 1) (tofFun chEn chAdj (μ 0) (cnotFun chEn (μ 0) z)) (μ 0) = _
  rw [tofFun_apply_ne hw.m0_ne_m1,
    tofFun_apply_target hw.en_ne_m0 hw.adj_ne_m0,
    cnotFun_apply_target hw.en_ne_m0,
    cnotFun_apply_ne hw.en_ne_m0,
    cnotFun_apply_ne hw.adj_ne_m0,
    hm0]
  cases z chEn <;> cases z chAdj <;> rfl

lemma listFn_leafModeBridge_m1 {chAdj chEn : ι} {μ : Fin 2 → ι}
    (hw : LeafModeWires chAdj chEn μ) (z : Bits ι) (hm1 : z (μ 1) = false) :
    Circ.listFn (leafModeBridge chAdj chEn μ) z (μ 1) = (z chEn && z chAdj) := by
  change tofFun chEn chAdj (μ 1) (tofFun chEn chAdj (μ 0) (cnotFun chEn (μ 0) z)) (μ 1) = _
  rw [tofFun_apply_target hw.en_ne_m1 hw.adj_ne_m1,
    tofFun_apply_ne hw.m0_ne_m1.symm,
    tofFun_apply_ne hw.en_ne_m0,
    tofFun_apply_ne hw.adj_ne_m0,
    cnotFun_apply_ne hw.m0_ne_m1.symm,
    cnotFun_apply_ne hw.en_ne_m0,
    cnotFun_apply_ne hw.adj_ne_m0,
    hm1]
  cases z chEn <;> cases z chAdj <;> rfl

/-- Exact equality between `modeOp` on the bridged mode wires and `execOp`. -/
lemma modeOp_leafModeBridge {R : Type*} [Fintype R] [DecidableEq R] (U : Op R)
    (chAdj chEn : Bool) (μ : Bits (Fin 2))
    (h0 : μ 0 = (chEn && !chAdj)) (h1 : μ 1 = (chEn && chAdj)) :
    modeOp U μ = execOp U chAdj chEn := by
  unfold modeOp execOp
  rw [h0, h1]
  cases chEn <;> cases chAdj <;> simp

end ModeBridge

/-! ### Part 3: Instantiating `Round.selCall_records` with `extCorr` on `LeafSW` -/

section LeafCallRaw

/-- Clean `extCorr` scratch for one leaf call: `(ec, W, acc, c, c₀)`. -/
abbrev LeafExtScr {l : ℕ} (hl : 4095 ≤ l) (Lc : ℕ) : Type :=
  Bits (Fin Lc) ⊕
    (Bits (Fin Lc) × Fin (wLeaf hl + wLeaf hl + 1)) ⊕
      Unit ⊕ Fin (wLeaf hl + wLeaf hl) ⊕ Unit

/-- Correction workspace `C` inside `SelLeaf.SW`: shared read-only `gAdj` plus clean
`LeafExtScr hl Lc`. -/
abbrev LeafCorrC {l : ℕ} (hl : 4095 ≤ l) (Lr Lc Lin : ℕ) : Type :=
  (Bits (Fin Lr) × Bits (Fin (Lin + 1))) ⊕ LeafExtScr hl Lc

/-- Local wire type `SelLeaf.SW` instantiated at layout `l`, split `(ahK hl, alK hl)`, extended
label length `Lr + Lc + (Lin + 1)`, and correction workspace `LeafCorrC hl Lr Lc Lin`. -/
abbrev LeafSW {l : ℕ} (hl : 4095 ≤ l) (Lr Lc Lin : ℕ) : Type :=
  SelLeaf.SW (Depth.bexp l) (Round.gridExp l) (Round.KL l)
    (Lr + Lc + (Lin + 1)) (ahK hl) (alK hl) (LeafCorrC hl Lr Lc Lin)

section LeafSWDefs

variable {l : ℕ} (hl : 4095 ≤ l) (Lr Lc Lin : ℕ)

/-- Shared retained-plus-`adj` indicators inside `LeafSW`. -/
noncomputable def leafGAdj (p : Bits (Fin Lr) × Bits (Fin (Lin + 1))) : LeafSW hl Lr Lc Lin :=
  SelLeaf.cW (.inl p)

/-- Column indicators `ec` inside `LeafSW`. -/
noncomputable def leafEc (c : Bits (Fin Lc)) : LeafSW hl Lr Lc Lin :=
  SelLeaf.cW (.inr (.inl c))

/-- `extRead` workspace `W` inside `LeafSW`. -/
noncomputable def leafWorkW (q : Bits (Fin Lc) × Fin (wLeaf hl + wLeaf hl + 1)) :
    LeafSW hl Lr Lc Lin :=
  SelLeaf.cW (.inr (.inr (.inl q)))

/-- `dfsLinMap` accumulator `acc` inside `LeafSW`. -/
noncomputable def leafAcc : LeafSW hl Lr Lc Lin :=
  SelLeaf.cW (.inr (.inr (.inr (.inl ()))))

/-- Correction mask register `c` inside `LeafSW`. -/
noncomputable def leafCorrC (k : Fin (wLeaf hl + wLeaf hl)) : LeafSW hl Lr Lc Lin :=
  SelLeaf.cW (.inr (.inr (.inr (.inr (.inl k)))))

/-- Correction scalar bit `c₀` inside `LeafSW`. -/
noncomputable def leafCorrC0 : LeafSW hl Lr Lc Lin :=
  SelLeaf.cW (.inr (.inr (.inr (.inr (.inr ())))))

/-- `GoodExt` condition on `LeafSW`. -/
abbrev leafGoodExt : Bits (LeafSW hl Lr Lc Lin) → Prop :=
  GoodExt SelLeaf.labW (leafGAdj hl Lr Lc Lin) (leafEc hl Lr Lc Lin)
    (leafWorkW hl Lr Lc Lin) (leafAcc hl Lr Lc Lin)
    (leafCorrC hl Lr Lc Lin) (leafCorrC0 hl Lr Lc Lin)

lemma leafExtReadWires :
    ExtReadWires
      (leafGAdj hl Lr Lc Lin)
      (labColReg (SelLeaf.labW (bexp := Depth.bexp l) (m := Round.gridExp l) (K := Round.KL l)
        (L := Lr + Lc + (Lin + 1)) (ah := ahK hl) (al := alK hl) (C := LeafCorrC hl Lr Lc Lin)))
      (leafEc hl Lr Lc Lin)
      (leafWorkW hl Lr Lc Lin)
      (leafAcc hl Lr Lc Lin)
      (wordDst (leafCorrC hl Lr Lc Lin) (leafCorrC0 hl Lr Lc Lin)) where
  hec := fun a b h => by simpa [leafEc, SelLeaf.cW] using h
  hW := fun a b h => by simpa [leafWorkW, SelLeaf.cW] using h
  hdst := by
    intro a b
    refine Fin.cases ?_ (fun a' => ?_) a <;> refine Fin.cases ?_ (fun b' => ?_) b <;> intro h
    · rfl
    · simp [wordDst, leafCorrC, leafCorrC0, SelLeaf.cW] at h
    · simp [wordDst, leafCorrC, leafCorrC0, SelLeaf.cW] at h
    · simp only [wordDst, Fin.cons_succ, leafCorrC, SelLeaf.cW, Sum.inl.injEq, Sum.inr.injEq] at h
      exact congrArg Fin.succ h
  hlc_ec := fun _ _ => by simp [labColReg, SelLeaf.labW, leafEc, SelLeaf.cW]
  hg_ec := fun _ _ => by simp [leafGAdj, leafEc, SelLeaf.cW]
  hg_W := fun _ _ => by simp [leafGAdj, leafWorkW, SelLeaf.cW]
  hg_acc := fun _ => by simp [leafGAdj, leafAcc, SelLeaf.cW]
  hg_dst := fun _ k => by
    refine Fin.cases ?_ (fun _ => ?_) k <;>
      simp [wordDst, leafGAdj, leafCorrC, leafCorrC0, SelLeaf.cW]
  hlc_dst := fun _ k => by
    refine Fin.cases ?_ (fun _ => ?_) k <;>
      simp [wordDst, labColReg, SelLeaf.labW, leafCorrC, leafCorrC0, SelLeaf.cW]
  hec_W := fun _ _ => by simp [leafEc, leafWorkW, SelLeaf.cW]
  hec_acc := fun _ => by simp [leafEc, leafAcc, SelLeaf.cW]
  hec_dst := fun _ k => by
    refine Fin.cases ?_ (fun _ => ?_) k <;>
      simp [wordDst, leafEc, leafCorrC, leafCorrC0, SelLeaf.cW]
  hW_acc := fun _ => by simp [leafWorkW, leafAcc, SelLeaf.cW]
  hW_dst := fun _ k => by
    refine Fin.cases ?_ (fun _ => ?_) k <;>
      simp [wordDst, leafWorkW, leafCorrC, leafCorrC0, SelLeaf.cW]
  hacc_dst := fun k => by
    refine Fin.cases ?_ (fun _ => ?_) k <;>
      simp [wordDst, leafAcc, leafCorrC, leafCorrC0, SelLeaf.cW]

lemma leafCorrC_ne_port (b : Bool) (i j : Fin (wLeaf hl + wLeaf hl)) :
    leafCorrC hl Lr Lc Lin i ≠
      (SelLeaf.W (bexp := Depth.bexp l) (m := Round.gridExp l) (K := Round.KL l)
        (L := Lr + Lc + (Lin + 1)) (ah := ahK hl) (al := alK hl)
        (C := LeafCorrC hl Lr Lc Lin) b).port j := by
  rcases (SelLeaf.W (bexp := Depth.bexp l) (m := Round.gridExp l) (K := Round.KL l)
    (L := Lr + Lc + (Lin + 1)) (ah := ahK hl) (al := alK hl)
    (C := LeafCorrC hl Lr Lc Lin) b).port_cases j with ⟨t, ht⟩ | ⟨t, ht⟩ <;>
    rw [ht] <;> cases b <;>
    simp [leafCorrC, SelLeaf.cW, SelLeaf.W, SelLeaf.eLk, XorLk.Wires.pa, XorLk.Wires.pb]

lemma leafCorrC0_ne_port (b : Bool) (j : Fin (wLeaf hl + wLeaf hl)) :
    leafCorrC0 hl Lr Lc Lin ≠
      (SelLeaf.W (bexp := Depth.bexp l) (m := Round.gridExp l) (K := Round.KL l)
        (L := Lr + Lc + (Lin + 1)) (ah := ahK hl) (al := alK hl)
        (C := LeafCorrC hl Lr Lc Lin) b).port j := by
  rcases (SelLeaf.W (bexp := Depth.bexp l) (m := Round.gridExp l) (K := Round.KL l)
    (L := Lr + Lc + (Lin + 1)) (ah := ahK hl) (al := alK hl)
    (C := LeafCorrC hl Lr Lc Lin) b).port_cases j with ⟨t, ht⟩ | ⟨t, ht⟩ <;>
    rw [ht] <;> cases b <;>
    simp [leafCorrC0, SelLeaf.cW, SelLeaf.W, SelLeaf.eLk, XorLk.Wires.pa, XorLk.Wires.pb]

lemma readsLC_leafGoodExt : SelLeaf.ReadsLC (leafGoodExt hl Lr Lc Lin) := by
  intro z z' hl' hc'
  have h1 : z ∘ SelLeaf.labW = z' ∘ SelLeaf.labW := funext hl'
  simp only [leafGoodExt, GoodExt, leafGAdj, leafEc, leafWorkW, leafAcc, leafCorrC, leafCorrC0,
    h1, hc']

end LeafSWDefs

/-- External-grid `extCorr` correction for the leaf lookup on resource `b`. -/
noncomputable def leafExtCorr {l : ℕ} (hl : 4095 ≤ l) {Lr Lc Lin : ℕ}
    (f : Bits (Fin (Lr + Lc + (Lin + 1))) → Bits (Fin (ahK hl)) → Bits (Fin (alK hl)) →
      Bits (Fin (Round.KL l)))
    (b : Bool) :
    Bits (Fin (wLeaf hl + wLeaf hl)) → List (Gate (LeafSW hl Lr Lc Lin)) :=
  extCorr (leafGAdj hl Lr Lc Lin) (SelLeaf.W b).lab (leafEc hl Lr Lc Lin)
    (leafWorkW hl Lr Lc Lin) (leafAcc hl Lr Lc Lin) (leafCorrC hl Lr Lc Lin)
    (leafCorrC0 hl Lr Lc Lin) (SelLeaf.W b).port (XorLk.Wires.lkQ f)

lemma leafExtCorr_valid {l : ℕ} (hl : 4095 ≤ l) {Lr Lc Lin : ℕ}
    (f : Bits (Fin (Lr + Lc + (Lin + 1))) → Bits (Fin (ahK hl)) → Bits (Fin (alK hl)) →
      Bits (Fin (Round.KL l)))
    (b : Bool) :
    CorrValid (leafExtCorr hl f b) (SelLeaf.W b).lab (SelLeaf.W b).port (XorLk.Wires.lkQ f)
      (leafGoodExt hl Lr Lc Lin) := by
  unfold leafExtCorr leafGoodExt
  have hlab : (SelLeaf.W (bexp := Depth.bexp l) (m := Round.gridExp l) (K := Round.KL l)
      (L := Lr + Lc + (Lin + 1)) (ah := ahK hl) (al := alK hl)
      (C := LeafCorrC hl Lr Lc Lin) b).lab = SelLeaf.labW := rfl
  rw [hlab]
  exact extRead_corrValid (leafExtReadWires hl Lr Lc Lin)
    (leafCorrC_ne_port hl Lr Lc Lin b) (leafCorrC0_ne_port hl Lr Lc Lin b) (XorLk.Wires.lkQ f)

lemma leafExtCorr_noT {l : ℕ} (hl : 4095 ≤ l) {Lr Lc Lin : ℕ}
    (f : Bits (Fin (Lr + Lc + (Lin + 1))) → Bits (Fin (ahK hl)) → Bits (Fin (alK hl)) →
      Bits (Fin (Round.KL l)))
    (b : Bool) (s : Bits (Fin (wLeaf hl + wLeaf hl))) :
    ∀ g ∈ leafExtCorr hl f b s, g.NoT := by
  intro g hg
  have he : g.Elem := extCorr_elem _ (leafExtReadWires hl Lr Lc Lin) _ s g hg
  cases g <;> simp_all [Gate.Elem, Gate.NoT]

/-- Elementary selected leaf call on `LeafSW` using `extCorr` for both lookups. -/
@[irreducible] noncomputable def leafCallRaw {l : ℕ} (hl : 4095 ≤ l) {Lr Lc Lin : ℕ}
    (f : Bits (Fin (Lr + Lc + (Lin + 1))) → Bits (Fin (ahK hl)) → Bits (Fin (alK hl)) →
      Bits (Fin (Round.KL l))) : Circ (LeafSW hl Lr Lc Lin) :=
  SelLeaf.callE (Micro.decP7 (Depth.bexp l) (Round.gridExp l) (Round.KL l))
    (leafExtCorr hl f false) (leafExtCorr hl f true)

private lemma leafCallRaw_eq {l : ℕ} (hl : 4095 ≤ l) {Lr Lc Lin : ℕ}
    (f : Bits (Fin (Lr + Lc + (Lin + 1))) → Bits (Fin (ahK hl)) → Bits (Fin (alK hl)) →
      Bits (Fin (Round.KL l))) :
    leafCallRaw hl f =
      SelLeaf.callE (Micro.decP7 (Depth.bexp l) (Round.gridExp l) (Round.KL l))
        (leafExtCorr hl f false) (leafExtCorr hl f true) := by
  unfold leafCallRaw; rfl

/-- Base gate count of the leaf interpreter `Round.leafCircL l` (from `Round.selCall_counts`). -/
noncomputable abbrev leafInterpG (l : ℕ) : ℕ :=
  50 + 2 * Round.gridExp l +
    16 * (2 + (17 + 7 * Round.gridExp l + 8 * Depth.bexp l) * Round.KL l) + 48 * Depth.bexp l

/-- Real upper bound on the length of `leafExtCorr` for any outcome `s`. -/
noncomputable def leafExtCorrLenR {l : ℕ} (hl : 4095 ≤ l) (Lr Lc Lin : ℕ) : ℝ :=
  2 * (48 * (((2 : ℝ) ^ Lr * (2 : ℝ) ^ Lc) / Real.logb 2 (2 + (2 : ℝ) ^ Lc) *
    ((2 : ℝ) ^ (Lin + 1) * ((wLeaf hl + wLeaf hl + 1 : ℕ) : ℝ)) +
    (2 : ℝ) ^ Lc * ((wLeaf hl + wLeaf hl + 1 : ℕ) : ℝ)) +
    10 * (2 : ℝ) ^ Lc * (((wLeaf hl + wLeaf hl + 1 : ℕ) : ℝ) + 1)) +
  3 * ((wLeaf hl + wLeaf hl + 1 : ℕ) : ℝ)

lemma leafExtCorrLenR_nonneg {l : ℕ} (hl : 4095 ≤ l) (Lr Lc Lin : ℕ) :
    0 ≤ leafExtCorrLenR hl Lr Lc Lin := by
  unfold leafExtCorrLenR
  have hlog : 0 < Real.logb 2 (2 + (2 : ℝ) ^ Lc) :=
    Real.logb_pos (by norm_num) (by linarith [pow_pos (by norm_num : (0 : ℝ) < 2) Lc])
  positivity

/-- Record theorem for `leafCallRaw` on `LeafSW`. -/
theorem records_leafCallRaw {l : ℕ} (F : Round.SeedFamily l) (hl : 4095 ≤ l) {Lr Lc Lin : ℕ}
    (f : Bits (Fin (Lr + Lc + (Lin + 1))) → Bits (Fin (ahK hl)) → Bits (Fin (alK hl)) →
      Bits (Fin (Round.KL l)))
    {Kc : Type*} [Fintype Kc] [DecidableEq Kc]
    {E : Matrix (Bits (LeafSW hl Lr Lc Lin)) Kc ℂ}
    (hE : ∀ z k, E z k ≠ 0 → SelLeaf.Good z ∧ leafGoodExt hl Lr Lc Lin z) :
    RecordsAre (leafCallRaw hl f)
      ((SelLeaf.pend f false * SelLeaf.pend f true) * E)
      (SelLeaf.selOp (Lr + Lc + (Lin + 1)) (ahK hl) (alK hl) (LeafCorrC hl Lr Lc Lin) f
        (fun x => Round.decU (F := F) hl 0 x) * E)
      (1 : Matrix Kc Kc ℂ) (teleWeights (wLeaf hl + wLeaf hl)) := by
  rw [leafCallRaw_eq, Matrix.mul_assoc]
  exact SelLeaf.RecordsAre.of_callE
    (Round.selCall_records F hl f (leafExtCorr_valid hl f false)
      (leafExtCorr_valid hl f true) (readsLC_leafGoodExt hl Lr Lc Lin) hE)

private lemma counts_leafCallRaw_base {l : ℕ} (hl : 4095 ≤ l) {Lr Lc Lin : ℕ}
    (f : Bits (Fin (Lr + Lc + (Lin + 1))) → Bits (Fin (ahK hl)) → Bits (Fin (alK hl)) →
      Bits (Fin (Round.KL l))) (T B : ℕ)
    (hT : ∀ b s, ((leafExtCorr hl f b s).map Gate.tof).sum ≤ T)
    (hB : ∀ b s, (leafExtCorr hl f b s).length ≤ B) :
    (leafCallRaw hl f).Elem ∧
      (leafCallRaw hl f).tofCount ≤
        2 * (6 * wLeaf hl + T) +
          (Micro.leafCircB (Depth.bexp l) (Round.gridExp l) (Round.KL l)).tofCount ∧
      (leafCallRaw hl f).opCount ≤
        2 * (3 * (18 * wLeaf hl + B)) +
          (Micro.leafCircB (Depth.bexp l) (Round.gridExp l) (Round.KL l)).opCount := by
  rw [leafCallRaw_eq]
  exact SelLeaf.counts_callE (Round.one_le_KL l)
    (leafExtCorr hl f false) (leafExtCorr hl f true) T B
    (hT false) (hT true) (hB false) (hB true)
    (leafExtCorr_noT hl f false) (leafExtCorr_noT hl f true)

/-- Elementary status, Toffoli count, and operation count of `leafCallRaw`. -/
theorem counts_leafCallRaw {l : ℕ} (hl : 4095 ≤ l) {Lr Lc Lin : ℕ}
    (f : Bits (Fin (Lr + Lc + (Lin + 1))) → Bits (Fin (ahK hl)) → Bits (Fin (alK hl)) →
      Bits (Fin (Round.KL l))) :
    (leafCallRaw hl f).Elem ∧
      (leafCallRaw hl f).tofCount ≤
        (12 * wLeaf hl + leafInterpG l) + (8 * wLeaf hl + 12) * 2 ^ Lc ∧
      ((leafCallRaw hl f).opCount : ℝ) ≤
        ((108 * wLeaf hl + 3 * leafInterpG l : ℕ) : ℝ) +
          ((834 * (2 * wLeaf hl + 1) : ℕ) : ℝ) * (2 : ℝ) ^ Lc +
          ((1152 * (2 * wLeaf hl + 1) : ℕ) : ℝ) *
            (((2 : ℝ) ^ Lr * (2 : ℝ) ^ Lc) / Real.logb 2 (2 + (2 : ℝ) ^ Lc) *
              (2 : ℝ) ^ Lin) := by
  let T : ℕ := 2 * (2 ^ Lc * (wLeaf hl + wLeaf hl + 1) + 2 * 2 ^ Lc)
  let B : ℕ := Nat.floor (leafExtCorrLenR hl Lr Lc Lin)
  have hT : ∀ b s, ((leafExtCorr hl f b s).map Gate.tof).sum ≤ T := fun b s => by
    unfold leafExtCorr
    exact tof_extCorr_le (leafGAdj hl Lr Lc Lin) (SelLeaf.W b).lab (leafEc hl Lr Lc Lin)
      (leafWorkW hl Lr Lc Lin) (leafAcc hl Lr Lc Lin) (leafCorrC hl Lr Lc Lin)
      (leafCorrC0 hl Lr Lc Lin) (SelLeaf.W b).port (XorLk.Wires.lkQ f) s
  have hB : ∀ b s, (leafExtCorr hl f b s).length ≤ B := fun b s => by
    apply Nat.le_floor
    unfold leafExtCorr leafExtCorrLenR
    exact length_extCorr_le (leafGAdj hl Lr Lc Lin) (SelLeaf.W b).lab (leafEc hl Lr Lc Lin)
      (leafWorkW hl Lr Lc Lin) (leafAcc hl Lr Lc Lin) (leafCorrC hl Lr Lc Lin)
      (leafCorrC0 hl Lr Lc Lin) (SelLeaf.W b).port (XorLk.Wires.lkQ f) s
  obtain ⟨helem, htof0, hop0⟩ := counts_leafCallRaw_base hl f T B hT hB
  obtain ⟨hLt, hLo, -⟩ := Micro.counts_leafCircB (Depth.bexp l) (Round.gridExp l) (Round.KL l)
  have htof : (leafCallRaw hl f).tofCount ≤ 2 * (6 * wLeaf hl + T) + leafInterpG l :=
    htof0.trans (Nat.add_le_add_left hLt _)
  have hop : (leafCallRaw hl f).opCount ≤ 2 * (3 * (18 * wLeaf hl + B)) + 3 * leafInterpG l :=
    hop0.trans (Nat.add_le_add_left hLo _)
  refine ⟨helem, ?_, ?_⟩
  · have hT_eq : 2 * (6 * wLeaf hl + T) = 12 * wLeaf hl + (8 * wLeaf hl + 12) * 2 ^ Lc := by
      dsimp only [T]; ring
    exact htof.trans (by omega)
  · have hopR : ((leafCallRaw hl f).opCount : ℝ) ≤
        ((108 * wLeaf hl + 3 * leafInterpG l : ℕ) : ℝ) + 6 * (B : ℝ) := by
      have hnat : (leafCallRaw hl f).opCount ≤
          (108 * wLeaf hl + 3 * leafInterpG l) + 6 * B :=
        hop.trans (by omega)
      exact_mod_cast hnat
    have hBR : (B : ℝ) ≤ leafExtCorrLenR hl Lr Lc Lin :=
      Nat.floor_le (leafExtCorrLenR_nonneg hl Lr Lc Lin)
    have hpow1 : (1 : ℝ) ≤ (2 : ℝ) ^ Lc := one_le_pow₀ (by norm_num)
    have h2Lin : (2 : ℝ) ^ (Lin + 1) = 2 * (2 : ℝ) ^ Lin := by rw [pow_succ]; ring
    have hw : ((wLeaf hl + wLeaf hl + 1 : ℕ) : ℝ) = 2 * (wLeaf hl : ℝ) + 1 := by
      push_cast; ring
    set X : ℝ := ((2 : ℝ) ^ Lr * (2 : ℝ) ^ Lc) / Real.logb 2 (2 + (2 : ℝ) ^ Lc) * (2 : ℝ) ^ Lin
    set W : ℝ := 2 * (wLeaf hl : ℝ) + 1
    set C : ℝ := (2 : ℝ) ^ Lc
    have hW1 : (1 : ℝ) ≤ W := by
      have : (0 : ℝ) ≤ (wLeaf hl : ℝ) := Nat.cast_nonneg _
      linarith
    have hCW : C ≤ W * C := le_mul_of_one_le_left (by positivity) hW1
    have hWC : W ≤ W * C := le_mul_of_one_le_right (by positivity) hpow1
    have h6B : 6 * leafExtCorrLenR hl Lr Lc Lin ≤
        ((834 * (2 * wLeaf hl + 1) : ℕ) : ℝ) * C +
        ((1152 * (2 * wLeaf hl + 1) : ℕ) : ℝ) * X := by
      have hexp : 6 * leafExtCorrLenR hl Lr Lc Lin =
          1152 * W * X + 696 * W * C + 120 * C + 18 * W := by
        unfold leafExtCorrLenR
        rw [h2Lin, hw]
        dsimp only [X, W, C]
        ring
      have hrhs : ((834 * (2 * wLeaf hl + 1) : ℕ) : ℝ) * C +
          ((1152 * (2 * wLeaf hl + 1) : ℕ) : ℝ) * X =
          834 * W * C + 1152 * W * X := by
        dsimp only [W]
        push_cast
        ring
      rw [hexp, hrhs]
      linarith
    linarith

end LeafCallRaw

/-! ### Part 4: Ambient placement, `leafSlotCall`, and `ColourCore.CallSpec` -/

section LeafSlotCall

/-- Clean shared scratch wires for one reduced-address leaf slot call (shared across all
`3 * 2 ^ hcL l 0` calls in a height-1 node, restored to `false` on every branch). -/
abbrev LeafSlotScr {l : ℕ} (hl : 4095 ≤ l) (Lc : ℕ) : Type :=
  Fin 2 ⊕
    Fin (Round.KL l) ⊕
      Fin (Micro.tL (Depth.bexp l) (Round.gridExp l) (Round.KL l)) ⊕
        Fin (wLeaf hl) ⊕ Fin (wLeaf hl) ⊕ Bits (Fin (alK hl)) ⊕
          LeafExtScr hl Lc

lemma card_LeafSlotScr {l : ℕ} (hl : 4095 ≤ l) (Lc : ℕ) :
    Fintype.card (LeafSlotScr hl Lc) =
      2 + Round.KL l + Micro.tL (Depth.bexp l) (Round.gridExp l) (Round.KL l) +
        wLeaf hl + wLeaf hl + 2 ^ alK hl +
        (2 ^ Lc + 2 ^ Lc * (wLeaf hl + wLeaf hl + 1) + 1 + (wLeaf hl + wLeaf hl) + 1) := by
  simp only [LeafSlotScr, LeafExtScr, Fintype.card_sum, Fintype.card_prod, Fintype.card_fun,
    Fintype.card_fin, Fintype.card_bool, Fintype.card_unit]
  omega

lemma card_LeafSlotScr_le {l : ℕ} (hl : 4095 ≤ l) (Lc : ℕ) :
    Fintype.card (LeafSlotScr hl Lc) ≤
      (4 + Round.KL l + Micro.tL (Depth.bexp l) (Round.gridExp l) (Round.KL l) + 5 * wLeaf hl) +
        (2 * wLeaf hl + 2) * 2 ^ Lc := by
  rw [card_LeafSlotScr hl Lc]
  have hal := two_pow_alK_le_wLeaf hl
  nlinarith

/-- Wire placement for one reduced-address leaf slot call inside an arbitrary ambient type `ι`,
compatible with a four-scale colour placement `W`. -/
structure LeafCallWires {l : ℕ} (hl : 4095 ≤ l) (Lr Lc Lin : ℕ)
    {ColAnc : Type} [Fintype ColAnc] {ι : Type}
    (W : ColWires ι (Round.hcL l 0) (Round.jcL l 0)
      (Round.WW4 (Round.gridExp l) (Round.hcL l) (Round.jcL l) 0)
      (Prog.DW (Depth.bexp l) (Round.hcL l) (Round.jcL l) 0) ColAnc) where
  labAdj : Fin (Lr + Lc + (Lin + 1)) → ι
  gAdj   : Bits (Fin Lr) × Bits (Fin (Lin + 1)) → ι
  res0   : Fin (wLeaf hl + wLeaf hl) → ι
  res1   : Fin (wLeaf hl + wLeaf hl) → ι
  scr    : LeafSlotScr hl Lc → ι
  labAdj_last : labAdj (Fin.last (Lr + Lc + Lin)) = W.adj
  labAdj_inj  : Function.Injective labAdj
  gAdj_inj    : Function.Injective gAdj
  res0_inj    : Function.Injective res0
  res1_inj    : Function.Injective res1
  scr_inj     : Function.Injective scr
  labAdj_not_mut : ∀ i, ¬W.Mut (labAdj i)
  gAdj_not_touch : ∀ p, ¬W.Touch (gAdj p)
  res0_not_touch : ∀ k, ¬W.Touch (res0 k)
  res1_not_touch : ∀ k, ¬W.Touch (res1 k)
  scr_not_touch  : ∀ s, ¬W.Touch (scr s)
  labAdj_ne_gAdj : ∀ i p, labAdj i ≠ gAdj p
  labAdj_ne_res0 : ∀ i k, labAdj i ≠ res0 k
  labAdj_ne_res1 : ∀ i k, labAdj i ≠ res1 k
  labAdj_ne_scr  : ∀ i s, labAdj i ≠ scr s
  gAdj_ne_res0   : ∀ p k, gAdj p ≠ res0 k
  gAdj_ne_res1   : ∀ p k, gAdj p ≠ res1 k
  gAdj_ne_scr    : ∀ p s, gAdj p ≠ scr s
  res0_ne_res1   : ∀ k₁ k₂, res0 k₁ ≠ res1 k₂
  res0_ne_scr    : ∀ k s, res0 k ≠ scr s
  res1_ne_scr    : ∀ k s, res1 k ≠ scr s

namespace LeafCallWires

variable {l : ℕ} {hl : 4095 ≤ l} {Lr Lc Lin : ℕ}
variable {ColAnc : Type} [Fintype ColAnc] {ι : Type}
variable {W : ColWires ι (Round.hcL l 0) (Round.jcL l 0)
  (Round.WW4 (Round.gridExp l) (Round.hcL l) (Round.jcL l) 0)
  (Prog.DW (Depth.bexp l) (Round.hcL l) (Round.jcL l) 0) ColAnc}

variable (lw : LeafCallWires hl Lr Lc Lin W)

/-- The 2 bridged mode wires inside the shared scratch. -/
noncomputable def modeμ (i : Fin 2) : ι := lw.scr (.inl i)

/-- The reduced address wires `(p, r ∘ Sum.inr)` inside `W`. -/
noncomputable def leafRedAddr
    (W : ColWires ι (Round.hcL l 0) (Round.jcL l 0)
      (Round.WW4 (Round.gridExp l) (Round.hcL l) (Round.jcL l) 0)
      (Prog.DW (Depth.bexp l) (Round.hcL l) (Round.jcL l) 0) ColAnc) :
    Prog.FW (Round.hcL l 0) (Round.jcL l 0) ⊕ Fin (Round.jcL l 0) → ι :=
  Sum.elim W.p (fun u => W.r (.inr u))

/-- High address wires mapped via `(eLeafAddr hl).symm`. -/
noncomputable def hiW (i : Fin (ahK hl)) : ι :=
  leafRedAddr W ((eLeafAddr hl).symm (.inl i))

/-- Low address wires mapped via `(eLeafAddr hl).symm`. -/
noncomputable def loW (j : Fin (alK hl)) : ι :=
  leafRedAddr W ((eLeafAddr hl).symm (.inr j))

lemma leafRedAddr_injective
    (W : ColWires ι (Round.hcL l 0) (Round.jcL l 0)
      (Round.WW4 (Round.gridExp l) (Round.hcL l) (Round.jcL l) 0)
      (Prog.DW (Depth.bexp l) (Round.hcL l) (Round.jcL l) 0) ColAnc) :
    Function.Injective (leafRedAddr W) := by
  rintro (a | a) (b | b) hab
  · have h := W.inj hab
    simp_all [leafRedAddr, ColWires.p, ColWires.nod]
  · exact absurd hab (W.ne_of (by simp))
  · exact absurd hab (W.ne_of (by simp))
  · have h := W.inj hab
    simp_all [leafRedAddr, ColWires.r, ColWires.nod]

lemma leafRedAddr_mut
    (W : ColWires ι (Round.hcL l 0) (Round.jcL l 0)
      (Round.WW4 (Round.gridExp l) (Round.hcL l) (Round.jcL l) 0)
      (Prog.DW (Depth.bexp l) (Round.hcL l) (Round.jcL l) 0) ColAnc)
    (x : Prog.FW (Round.hcL l 0) (Round.jcL l 0) ⊕ Fin (Round.jcL l 0)) :
    W.Mut (leafRedAddr W x) := by
  rcases x with a | a <;> exact Or.inl ⟨_, rfl⟩

lemma leafRedAddr_touch
    (W : ColWires ι (Round.hcL l 0) (Round.jcL l 0)
      (Round.WW4 (Round.gridExp l) (Round.hcL l) (Round.jcL l) 0)
      (Prog.DW (Depth.bexp l) (Round.hcL l) (Round.jcL l) 0) ColAnc)
    (x : Prog.FW (Round.hcL l 0) (Round.jcL l 0) ⊕ Fin (Round.jcL l 0)) :
    W.Touch (leafRedAddr W x) :=
  W.mut_imp_touch (leafRedAddr_mut W x)

lemma qCh_ne_leafRedAddr
    (W : ColWires ι (Round.hcL l 0) (Round.jcL l 0)
      (Round.WW4 (Round.gridExp l) (Round.hcL l) (Round.jcL l) 0)
      (Prog.DW (Depth.bexp l) (Round.hcL l) (Round.jcL l) 0) ColAnc)
    (q : Micro.QL (Depth.bexp l) (Round.gridExp l))
    (x : Prog.FW (Round.hcL l 0) (Round.jcL l 0) ⊕ Fin (Round.jcL l 0)) :
    W.qCh q ≠ leafRedAddr W x := by
  rcases q with w | d <;> rcases x with a | a <;> exact W.ne_of (by simp)

/-- Injective embedding of `LeafSW hl Lr Lc Lin` into the ambient wire type `ι`. -/
noncomputable def embed : LeafSW hl Lr Lc Lin → ι
  | .inl (.inl (.inl (.inl i))) => lw.scr (.inl i)
  | .inl (.inl (.inl (.inr (.inl k)))) => lw.scr (.inr (.inl k))
  | .inl (.inl (.inl (.inr (.inr q)))) => W.qCh q
  | .inl (.inl (.inr τ)) => lw.scr (.inr (.inr (.inl τ)))
  | .inl (.inr (.inl p)) => lw.gAdj p
  | .inl (.inr (.inr s)) => lw.scr (.inr (.inr (.inr (.inr (.inr (.inr s))))))
  | .inr (.inl i) => lw.labAdj i
  | .inr (.inr (.inl i)) => hiW (W := W) i
  | .inr (.inr (.inr (.inl j))) => loW (W := W) j
  | .inr (.inr (.inr (.inr (.inl t)))) => lw.scr (.inr (.inr (.inr (.inl t))))
  | .inr (.inr (.inr (.inr (.inr (.inl t))))) => lw.scr (.inr (.inr (.inr (.inr (.inl t)))))
  | .inr (.inr (.inr (.inr (.inr (.inr (.inl β)))))) =>
      lw.scr (.inr (.inr (.inr (.inr (.inr (.inl β))))))
  | .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl k))))))) => lw.res0 k
  | .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr k))))))) => lw.res1 k

private inductive LeafGrp
  | qCh | red | lab | gAdj | res0 | res1 | scr
  deriving DecidableEq

private noncomputable def leafGrpOf : LeafSW hl Lr Lc Lin → LeafGrp
  | .inl (.inl (.inl (.inl _))) => .scr
  | .inl (.inl (.inl (.inr (.inl _)))) => .scr
  | .inl (.inl (.inl (.inr (.inr _)))) => .qCh
  | .inl (.inl (.inr _)) => .scr
  | .inl (.inr (.inl _)) => .gAdj
  | .inl (.inr (.inr _)) => .scr
  | .inr (.inl _) => .lab
  | .inr (.inr (.inl _)) => .red
  | .inr (.inr (.inr (.inl _))) => .red
  | .inr (.inr (.inr (.inr (.inl _)))) => .scr
  | .inr (.inr (.inr (.inr (.inr (.inl _))))) => .scr
  | .inr (.inr (.inr (.inr (.inr (.inr (.inl _)))))) => .scr
  | .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl _))))))) => .res0
  | .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr _))))))) => .res1

private def InLeafGrp (lw : LeafCallWires hl Lr Lc Lin W) : LeafGrp → ι → Prop
  | .qCh,  v => ∃ q, W.qCh q = v
  | .red,  v => ∃ r, leafRedAddr W r = v
  | .lab,  v => ∃ i, lw.labAdj i = v
  | .gAdj, v => ∃ p, lw.gAdj p = v
  | .res0, v => ∃ k, lw.res0 k = v
  | .res1, v => ∃ k, lw.res1 k = v
  | .scr,  v => ∃ s, lw.scr s = v

private lemma embed_inLeafGrp (x : LeafSW hl Lr Lc Lin) :
    InLeafGrp lw (leafGrpOf x) (lw.embed x) := by
  rcases x with (((i | (k | q)) | τ) | (p | s)) | (i | i | j | t | t | β | (k | k)) <;>
    exact ⟨_, rfl⟩

private lemma inLeafGrp_unique {g₁ g₂ : LeafGrp} {v : ι}
    (h₁ : InLeafGrp lw g₁ v) (h₂ : InLeafGrp lw g₂ v) : g₁ = g₂ := by
  cases g₁ <;> cases g₂
  all_goals first
    | rfl
    | (obtain ⟨a, rfl⟩ := h₁; obtain ⟨b, h⟩ := h₂;
       first
       | exact absurd h.symm (qCh_ne_leafRedAddr W _ _)
       | exact absurd h (qCh_ne_leafRedAddr W _ _)
       | exact absurd (by rw [h]; exact W.qCh_mut _) (lw.labAdj_not_mut _)
       | exact absurd (by rw [← h]; exact W.qCh_mut _) (lw.labAdj_not_mut _)
       | exact absurd (by rw [h]; exact leafRedAddr_mut W _) (lw.labAdj_not_mut _)
       | exact absurd (by rw [← h]; exact leafRedAddr_mut W _) (lw.labAdj_not_mut _)
       | exact absurd (by rw [h]; exact W.mut_imp_touch (W.qCh_mut _)) (lw.gAdj_not_touch _)
       | exact absurd (by rw [← h]; exact W.mut_imp_touch (W.qCh_mut _)) (lw.gAdj_not_touch _)
       | exact absurd (by rw [h]; exact W.mut_imp_touch (W.qCh_mut _)) (lw.res0_not_touch _)
       | exact absurd (by rw [← h]; exact W.mut_imp_touch (W.qCh_mut _)) (lw.res0_not_touch _)
       | exact absurd (by rw [h]; exact W.mut_imp_touch (W.qCh_mut _)) (lw.res1_not_touch _)
       | exact absurd (by rw [← h]; exact W.mut_imp_touch (W.qCh_mut _)) (lw.res1_not_touch _)
       | exact absurd (by rw [h]; exact W.mut_imp_touch (W.qCh_mut _)) (lw.scr_not_touch _)
       | exact absurd (by rw [← h]; exact W.mut_imp_touch (W.qCh_mut _)) (lw.scr_not_touch _)
       | exact absurd (by rw [h]; exact leafRedAddr_touch W _) (lw.gAdj_not_touch _)
       | exact absurd (by rw [← h]; exact leafRedAddr_touch W _) (lw.gAdj_not_touch _)
       | exact absurd (by rw [h]; exact leafRedAddr_touch W _) (lw.res0_not_touch _)
       | exact absurd (by rw [← h]; exact leafRedAddr_touch W _) (lw.res0_not_touch _)
       | exact absurd (by rw [h]; exact leafRedAddr_touch W _) (lw.res1_not_touch _)
       | exact absurd (by rw [← h]; exact leafRedAddr_touch W _) (lw.res1_not_touch _)
       | exact absurd (by rw [h]; exact leafRedAddr_touch W _) (lw.scr_not_touch _)
       | exact absurd (by rw [← h]; exact leafRedAddr_touch W _) (lw.scr_not_touch _)
       | exact absurd h (lw.labAdj_ne_gAdj _ _).symm
       | exact absurd h (lw.labAdj_ne_gAdj _ _)
       | exact absurd h (lw.labAdj_ne_res0 _ _).symm
       | exact absurd h (lw.labAdj_ne_res0 _ _)
       | exact absurd h (lw.labAdj_ne_res1 _ _).symm
       | exact absurd h (lw.labAdj_ne_res1 _ _)
       | exact absurd h (lw.labAdj_ne_scr _ _).symm
       | exact absurd h (lw.labAdj_ne_scr _ _)
       | exact absurd h (lw.gAdj_ne_res0 _ _).symm
       | exact absurd h (lw.gAdj_ne_res0 _ _)
       | exact absurd h (lw.gAdj_ne_res1 _ _).symm
       | exact absurd h (lw.gAdj_ne_res1 _ _)
       | exact absurd h (lw.gAdj_ne_scr _ _).symm
       | exact absurd h (lw.gAdj_ne_scr _ _)
       | exact absurd h (lw.res0_ne_res1 _ _).symm
       | exact absurd h (lw.res0_ne_res1 _ _)
       | exact absurd h (lw.res0_ne_scr _ _).symm
       | exact absurd h (lw.res0_ne_scr _ _)
       | exact absurd h (lw.res1_ne_scr _ _).symm
       | exact absurd h (lw.res1_ne_scr _ _))

private noncomputable def scrInv : LeafSlotScr hl Lc → LeafSW hl Lr Lc Lin
  | .inl i => .inl (.inl (.inl (.inl i)))
  | .inr (.inl k) => .inl (.inl (.inl (.inr (.inl k))))
  | .inr (.inr (.inl τ)) => .inl (.inl (.inr τ))
  | .inr (.inr (.inr (.inl t))) => .inr (.inr (.inr (.inr (.inl t))))
  | .inr (.inr (.inr (.inr (.inl t)))) => .inr (.inr (.inr (.inr (.inr (.inl t)))))
  | .inr (.inr (.inr (.inr (.inr (.inl β))))) => .inr (.inr (.inr (.inr (.inr (.inr (.inl β))))))
  | .inr (.inr (.inr (.inr (.inr (.inr s))))) => .inl (.inr (.inr s))

private lemma embed_scr_eq {x : LeafSW hl Lr Lc Lin} (hg : leafGrpOf x = .scr) :
    ∃ s, lw.embed x = lw.scr s ∧ scrInv s = x := by
  rcases x with (((i | (k | q)) | τ) | (p | s)) | (i | i | j | t | t | β | (k | k)) <;>
    simp [leafGrpOf] at hg
  · exact ⟨.inl i, rfl, rfl⟩
  · exact ⟨.inr (.inl k), rfl, rfl⟩
  · exact ⟨.inr (.inr (.inl τ)), rfl, rfl⟩
  · exact ⟨.inr (.inr (.inr (.inr (.inr (.inr s))))), rfl, rfl⟩
  · exact ⟨.inr (.inr (.inr (.inl t))), rfl, rfl⟩
  · exact ⟨.inr (.inr (.inr (.inr (.inl t)))), rfl, rfl⟩
  · exact ⟨.inr (.inr (.inr (.inr (.inr (.inl β))))), rfl, rfl⟩

lemma embed_injective : Function.Injective lw.embed := by
  intro x y h
  have hgx := lw.embed_inLeafGrp x
  have hgy : InLeafGrp lw (leafGrpOf y) (lw.embed x) := h ▸ lw.embed_inLeafGrp y
  have hg : leafGrpOf x = leafGrpOf y := lw.inLeafGrp_unique hgx hgy
  cases hgx_val : leafGrpOf x
  · rcases x with (((_ | (_ | q)) | _) | (_ | _)) | (_ | _ | _ | _ | _ | _ | (_ | _)) <;>
      simp [leafGrpOf] at hgx_val
    rcases y with (((_ | (_ | q')) | _) | (_ | _)) | (_ | _ | _ | _ | _ | _ | (_ | _)) <;>
      simp [leafGrpOf] at hg
    rw [W.qCh_injective h]
  · rcases x with (((_ | (_ | _)) | _) | (_ | _)) | (_ | a | a | _ | _ | _ | (_ | _)) <;>
      simp [leafGrpOf] at hgx_val <;>
      rcases y with (((_ | (_ | _)) | _) | (_ | _)) | (_ | b | b | _ | _ | _ | (_ | _)) <;>
      simp [leafGrpOf] at hg
    · have := (eLeafAddr hl).symm.injective (leafRedAddr_injective W h)
      simp_all
    · have := (eLeafAddr hl).symm.injective (leafRedAddr_injective W h)
      cases this
    · have := (eLeafAddr hl).symm.injective (leafRedAddr_injective W h)
      cases this
    · have := (eLeafAddr hl).symm.injective (leafRedAddr_injective W h)
      simp_all
  · rcases x with (((_ | (_ | _)) | _) | (_ | _)) | (i | _ | _ | _ | _ | _ | (_ | _)) <;>
      simp [leafGrpOf] at hgx_val
    rcases y with (((_ | (_ | _)) | _) | (_ | _)) | (i' | _ | _ | _ | _ | _ | (_ | _)) <;>
      simp [leafGrpOf] at hg
    rw [lw.labAdj_inj h]
  · rcases x with (((_ | (_ | _)) | _) | (p | _)) | (_ | _ | _ | _ | _ | _ | (_ | _)) <;>
      simp [leafGrpOf] at hgx_val
    rcases y with (((_ | (_ | _)) | _) | (p' | _)) | (_ | _ | _ | _ | _ | _ | (_ | _)) <;>
      simp [leafGrpOf] at hg
    rw [lw.gAdj_inj h]
  · rcases x with (((_ | (_ | _)) | _) | (_ | _)) | (_ | _ | _ | _ | _ | _ | (k | _)) <;>
      simp [leafGrpOf] at hgx_val
    rcases y with (((_ | (_ | _)) | _) | (_ | _)) | (_ | _ | _ | _ | _ | _ | (k' | _)) <;>
      simp [leafGrpOf] at hg
    rw [lw.res0_inj h]
  · rcases x with (((_ | (_ | _)) | _) | (_ | _)) | (_ | _ | _ | _ | _ | _ | (_ | k)) <;>
      simp [leafGrpOf] at hgx_val
    rcases y with (((_ | (_ | _)) | _) | (_ | _)) | (_ | _ | _ | _ | _ | _ | (_ | k')) <;>
      simp [leafGrpOf] at hg
    rw [lw.res1_inj h]
  · obtain ⟨sx, hsx1, hsx2⟩ := lw.embed_scr_eq hgx_val
    obtain ⟨sy, hsy1, hsy2⟩ := lw.embed_scr_eq (hg.symm.trans hgx_val)
    have hseq : sx = sy := lw.scr_inj (hsx1.symm.trans (h.trans hsy1))
    rw [← hsx2, ← hsy2, hseq]

lemma modeμ_not_touch (i : Fin 2) : ¬W.Touch (lw.modeμ i) := lw.scr_not_touch (.inl i)

lemma modeWires : LeafModeWires W.chAdj W.chEn lw.modeμ where
  adj_ne_en := W.ne_of (by simp)
  adj_ne_m0 := fun h => lw.modeμ_not_touch 0 (by rw [← h]; exact ⟨_, rfl⟩)
  adj_ne_m1 := fun h => lw.modeμ_not_touch 1 (by rw [← h]; exact ⟨_, rfl⟩)
  en_ne_m0  := fun h => lw.modeμ_not_touch 0 (by rw [← h]; exact ⟨_, rfl⟩)
  en_ne_m1  := fun h => lw.modeμ_not_touch 1 (by rw [← h]; exact ⟨_, rfl⟩)
  m0_ne_m1  := fun h => by have := lw.scr_inj h; simp at this

/-- Admissibility predicate for `leafSlotCall`: valid `gAdj` indicators, clean `res0`/`res1`,
and clean shared scratch `scr`. -/
def Adm (z : Bits ι) : Prop :=
  (∀ r a, z (lw.gAdj (r, a)) = decide (labR (z ∘ lw.labAdj) = r ∧ labIn (z ∘ lw.labAdj) = a)) ∧
  (∀ k, z (lw.res0 k) = false) ∧
  (∀ k, z (lw.res1 k) = false) ∧
  (∀ s, z (lw.scr s) = false)

lemma adm_indep_mut : Parity.Indep W.Mut lw.Adm := by
  intro z z' hzz
  have hlab : z ∘ lw.labAdj = z' ∘ lw.labAdj :=
    funext fun i => hzz _ (lw.labAdj_not_mut i)
  have hg : ∀ p, z (lw.gAdj p) = z' (lw.gAdj p) :=
    fun p => hzz _ (fun hm => lw.gAdj_not_touch p (W.mut_imp_touch hm))
  have hr0 : ∀ k, z (lw.res0 k) = z' (lw.res0 k) :=
    fun k => hzz _ (fun hm => lw.res0_not_touch k (W.mut_imp_touch hm))
  have hr1 : ∀ k, z (lw.res1 k) = z' (lw.res1 k) :=
    fun k => hzz _ (fun hm => lw.res1_not_touch k (W.mut_imp_touch hm))
  have hs : ∀ s, z (lw.scr s) = z' (lw.scr s) :=
    fun s => hzz _ (fun hm => lw.scr_not_touch s (W.mut_imp_touch hm))
  simp only [Adm, hlab, hg, hr0, hr1, hs]

end LeafCallWires

section LeafSlotCallMain

variable {l : ℕ} {hl : 4095 ≤ l} {Lr Lc Lin : ℕ}
variable {ColAnc : Type} [Fintype ColAnc] [DecidableEq ColAnc]
variable {ι : Type} [Fintype ι] [DecidableEq ι]
variable {W : ColWires ι (Round.hcL l 0) (Round.jcL l 0)
  (Round.WW4 (Round.gridExp l) (Round.hcL l) (Round.jcL l) 0)
  (Prog.DW (Depth.bexp l) (Round.hcL l) (Round.jcL l) 0) ColAnc}

/-- **Reduced-address leaf slot call** on an arbitrary ambient wire type `ι`:
wraps `(leafCallRaw hl (leafTable hl P cA)).map lw.embed` with the 3-gate elementary mode bridge
and its reverse. Directly `Circ.Elem`, consuming 2 pending phase states of width `wLeaf hl` with
exact weights `teleWeights (wLeaf hl + wLeaf hl)`. -/
noncomputable def leafSlotCall {F : Round.SeedFamily l}
    (lw : LeafCallWires hl Lr Lc Lin W)
    (P : Bits (Fin Lr) → Bits (Fin Lc) → Bits (Fin Lin) → Round.FDesc F 1)
    (cA : Bool → Fin (Round.hcL l 0) → Bool) : Circ ι :=
  let B := leafModeBridge W.chAdj W.chEn lw.modeμ
  (Circ.ofList B).seq
    (((leafCallRaw hl (leafTable hl P cA)).map lw.embed).seq (Circ.ofList B.reverse))

/-- The two pending phase states consumed by `leafSlotCall` (load `res0`, erase `res1`). -/
noncomputable def leafSlotPend {F : Round.SeedFamily l}
    (lw : LeafCallWires hl Lr Lc Lin W)
    (P : Bits (Fin Lr) → Bits (Fin Lc) → Bits (Fin Lin) → Round.FDesc F 1)
    (cA : Bool → Fin (Round.hcL l 0) → Bool) : Op ι :=
  pendOne lw.labAdj lw.res0 (XorLk.Wires.lkQ (leafTable hl P cA)) *
    pendOne lw.labAdj lw.res1 (XorLk.Wires.lkQ (leafTable hl P cA))

/-- The decoded height-0 child unitary family of `P` read through `lw.labAdj`. -/
noncomputable def leafChildU {F : Round.SeedFamily l}
    (lw : LeafCallWires hl Lr Lc Lin W)
    (P : Bits (Fin Lr) → Bits (Fin Lc) → Bits (Fin Lin) → Round.FDesc F 1) :
    Bits ι → Bits (FW (Round.hcL l 0) (Round.jcL l 0)) →
      Bits (FW (Round.hcL l 0) (Round.jcL l 0)) →
        Op (Round.WW4 (Round.gridExp l) (Round.hcL l) (Round.jcL l) 0 ⊕
          Prog.DW (Depth.bexp l) (Round.hcL l) (Round.jcL l) 0) :=
  fun z p r =>
    Round.decU (F := F) hl 0
      ((P (labR (z ∘ lw.labAdj)) (labC (z ∘ lw.labAdj))
        (Fin.init (labIn (z ∘ lw.labAdj)))).2 (Round.encBL hl 0 p, Round.encBL hl 0 r))

lemma liftOp_embed_pend {F : Round.SeedFamily l}
    (lw : LeafCallWires hl Lr Lc Lin W)
    (P : Bits (Fin Lr) → Bits (Fin Lc) → Bits (Fin Lin) → Round.FDesc F 1)
    (cA : Bool → Fin (Round.hcL l 0) → Bool) :
    liftOp lw.embed
        (SelLeaf.pend (bexp := Depth.bexp l) (m := Round.gridExp l)
          (C := LeafCorrC hl Lr Lc Lin) (leafTable hl P cA) false *
          SelLeaf.pend (bexp := Depth.bexp l) (m := Round.gridExp l)
            (C := LeafCorrC hl Lr Lc Lin) (leafTable hl P cA) true) =
      leafSlotPend lw P cA := by
  rw [liftOp_mul lw.embed_injective]
  unfold SelLeaf.pend leafSlotPend pendOne
  rw [liftOp_mul lw.embed_injective, liftOp_mul lw.embed_injective,
    liftOp_selQ lw.embed_injective, liftOp_selQ lw.embed_injective,
    liftOp_hReg lw.embed_injective, liftOp_hReg lw.embed_injective]
  rfl

private lemma comm_modeBridge_leafSlotPend {F : Round.SeedFamily l}
    (lw : LeafCallWires hl Lr Lc Lin W)
    (P : Bits (Fin Lr) → Bits (Fin Lc) → Bits (Fin Lin) → Round.FDesc F 1)
    (cA : Bool → Fin (Round.hcL l 0) → Bool) :
    Circ.listOp (leafModeBridge W.chAdj W.chEn lw.modeμ) * leafSlotPend lw P cA =
      leafSlotPend lw P cA * Circ.listOp (leafModeBridge W.chAdj W.chEn lw.modeμ) := by
  have hfr := leafModeBridge_frame W.chAdj W.chEn lw.modeμ
  have hlab_off : ∀ i, ¬(lw.labAdj i = W.chAdj ∨ lw.labAdj i = W.chEn ∨
      lw.labAdj i = lw.modeμ 0 ∨ lw.labAdj i = lw.modeμ 1) := fun i => by
    rintro (h | h | h | h)
    · exact lw.labAdj_not_mut i (by rw [h]; exact Or.inr ⟨_, rfl⟩)
    · exact lw.labAdj_not_mut i (by rw [h]; exact Or.inr ⟨_, rfl⟩)
    · exact lw.labAdj_ne_scr i (.inl 0) h
    · exact lw.labAdj_ne_scr i (.inl 1) h
  have hr0_off : ∀ k, ¬(lw.res0 k = W.chAdj ∨ lw.res0 k = W.chEn ∨
      lw.res0 k = lw.modeμ 0 ∨ lw.res0 k = lw.modeμ 1) := fun k => by
    rintro (h | h | h | h)
    · exact lw.res0_not_touch k (by rw [h]; exact ⟨_, rfl⟩)
    · exact lw.res0_not_touch k (by rw [h]; exact ⟨_, rfl⟩)
    · exact lw.res0_ne_scr k (.inl 0) h
    · exact lw.res0_ne_scr k (.inl 1) h
  have hr1_off : ∀ k, ¬(lw.res1 k = W.chAdj ∨ lw.res1 k = W.chEn ∨
      lw.res1 k = lw.modeμ 0 ∨ lw.res1 k = lw.modeμ 1) := fun k => by
    rintro (h | h | h | h)
    · exact lw.res1_not_touch k (by rw [h]; exact ⟨_, rfl⟩)
    · exact lw.res1_not_touch k (by rw [h]; exact ⟨_, rfl⟩)
    · exact lw.res1_ne_scr k (.inl 0) h
    · exact lw.res1_ne_scr k (.inl 1) h
  have hcomm_one : ∀ (r : Fin (wLeaf hl + wLeaf hl) → ι),
      (∀ k, ¬(r k = W.chAdj ∨ r k = W.chEn ∨ r k = lw.modeμ 0 ∨ r k = lw.modeμ 1)) →
      Commute (Circ.listOp (leafModeBridge W.chAdj W.chEn lw.modeμ))
        (pendOne lw.labAdj r (XorLk.Wires.lkQ (leafTable hl P cA))) := fun r hr_off => by
    unfold pendOne
    have h1 : Commute (Circ.listOp (leafModeBridge W.chAdj W.chEn lw.modeμ))
        (selQ lw.labAdj r (XorLk.Wires.lkQ (leafTable hl P cA))) := by
      unfold selQ
      refine (Parity.mono_id_comm_listOp hfr ?_).symm
      intro z z' hzz
      have hl' : z ∘ lw.labAdj = z' ∘ lw.labAdj := funext fun i => hzz _ (hlab_off i)
      have hr' : z ∘ r = z' ∘ r := funext fun k => hzz _ (hr_off k)
      simp only [hl', hr']
    have h2 : Commute (Circ.listOp (leafModeBridge W.chAdj W.chEn lw.modeμ))
        (Circ.listOp (Circ.hReg r)) :=
      Parity.listOp_comm_of_disjoint hfr (Parity.frame_hReg r)
        fun v hv ⟨k, hk⟩ => hr_off k (hk ▸ hv)
    exact h1.mul_right h2
  exact ((hcomm_one lw.res0 hr0_off).mul_right (hcomm_one lw.res1 hr1_off)).eq

private lemma liftOp_embed_selOp {F : Round.SeedFamily l}
    (lw : LeafCallWires hl Lr Lc Lin W)
    (P : Bits (Fin Lr) → Bits (Fin Lc) → Bits (Fin Lin) → Round.FDesc F 1)
    (cA : Bool → Fin (Round.hcL l 0) → Bool) :
    liftOp lw.embed
        (SelLeaf.selOp (bexp := Depth.bexp l) (m := Round.gridExp l)
          (Lr + Lc + (Lin + 1)) (ahK hl) (alK hl) (LeafCorrC hl Lr Lc Lin)
          (leafTable hl P cA) (fun x => Round.decU (F := F) hl 0 x)) =
      Colour.blk W.qCh (fun z =>
        modeOp
          (Node.altsG (leafChildU lw P z) (cA (z W.adj)) (Node.altG (z ∘ W.p) (z ∘ W.r)))
          (z ∘ lw.modeμ)) := by
  ext z' z
  rw [liftOp_apply lw.embed_injective, SelLeaf.selOp, Matrix.of_apply, Colour.blk_apply]
  have hAg : (AgreeOff lw.embed z' z ∧ AgreeOff SelLeaf.qW (z' ∘ lw.embed) (z ∘ lw.embed)) ↔
      AgreeOff W.qCh z' z := by
    have hq : W.qCh = lw.embed ∘ SelLeaf.qW := rfl
    rw [hq, agreeOff_comp_iff lw.embed_injective]
  by_cases h : AgreeOff W.qCh z' z
  · obtain ⟨h1, h2⟩ := hAg.2 h
    rw [if_pos h1, if_pos h2, if_pos h]
    have hval : Round.decU (F := F) hl 0
        (leafTable hl P cA ((z ∘ lw.embed) ∘ (SelLeaf.W false).lab)
          ((z ∘ lw.embed) ∘ (SelLeaf.W false).hi) ((z ∘ lw.embed) ∘ (SelLeaf.W false).lo)) =
        Node.altsG (leafChildU lw P z) (cA (z W.adj)) (Node.altG (z ∘ W.p) (z ∘ W.r)) := by
      have hlab : (z ∘ lw.embed) ∘ (SelLeaf.W false).lab = z ∘ lw.labAdj := rfl
      have hhi : (z ∘ lw.embed) ∘ (SelLeaf.W false).hi =
          fun i => z (Sum.elim W.p (fun u => W.r (.inr u)) ((eLeafAddr hl).symm (.inl i))) := rfl
      have hlo : (z ∘ lw.embed) ∘ (SelLeaf.W false).lo =
          fun j => z (Sum.elim W.p (fun u => W.r (.inr u)) ((eLeafAddr hl).symm (.inr j))) := rfl
      have hadj : labIn (z ∘ lw.labAdj) (Fin.last Lin) = z W.adj := by
        rw [labIn_last_eq_last, Function.comp_apply, lw.labAdj_last]
      rw [hlab, hhi, hlo]
      unfold leafTable leafTableOfDesc leafChildU
      rw [altOfLeafAddr_comp hl W.p W.r z, hadj]
      rfl
    rw [hval]
    rfl
  · rw [if_neg h]
    split_ifs with h1 h2
    · exact absurd (hAg.1 ⟨h1, h2⟩) h
    · rfl
    · rfl

private lemma agreeOff_listFn_modeBridge (lw : LeafCallWires hl Lr Lc Lin W) (z' z : Bits ι) :
    AgreeOff W.qCh (Circ.listFn (leafModeBridge W.chAdj W.chEn lw.modeμ) z')
      (Circ.listFn (leafModeBridge W.chAdj W.chEn lw.modeμ) z) ↔
    AgreeOff W.qCh z' z := by
  have hfr : Circ.Frame (leafModeBridge W.chAdj W.chEn lw.modeμ) (fun v => ∀ q, W.qCh q ≠ v) :=
    (leafModeBridge_frame W.chAdj W.chEn lw.modeμ).mono fun v hv q hq => by
      rcases hv with rfl | rfl | rfl | rfl
      · rcases q with w | d <;> exact W.ne_of (by simp) hq
      · rcases q with w | d <;> exact W.ne_of (by simp) hq
      · exact lw.modeμ_not_touch 0 (by rw [← hq]; exact W.mut_imp_touch (W.qCh_mut q))
      · exact lw.modeμ_not_touch 1 (by rw [← hq]; exact W.mut_imp_touch (W.qCh_mut q))
  have fwd : ∀ (gs : List (Gate ι)), Circ.Frame gs (fun v => ∀ q, W.qCh q ≠ v) →
      ∀ a b : Bits ι, AgreeOff W.qCh a b → AgreeOff W.qCh (Circ.listFn gs a) (Circ.listFn gs b) := by
    intro gs hgs a b hab v hv
    have hv' : ∀ q, W.qCh q ≠ v := fun q h => hv ⟨q, h⟩
    exact Circ.listFn_congr_of_frame hgs a b (fun w hw => hab w fun ⟨q, hq⟩ => hw q hq) v hv'
  constructor
  · intro h
    have h' := fwd _ hfr.reverse _ _ h
    rwa [Circ.listFn_reverse_apply, Circ.listFn_reverse_apply] at h'
  · exact fwd _ hfr z' z

/-- **Main `CallSpec` theorem for `leafSlotCall`**: elementary, consumes `leafSlotPend lw P cA`,
applies `childSelOp W (leafChildU lw P) cA`, with exact weights `teleWeights (wLeaf hl + wLeaf hl)`. -/
theorem leafSlotCall_spec {F : Round.SeedFamily l}
    (lw : LeafCallWires hl Lr Lc Lin W)
    (P : Bits (Fin Lr) → Bits (Fin Lc) → Bits (Fin Lin) → Round.FDesc F 1)
    (cA : Bool → Fin (Round.hcL l 0) → Bool)
    {Kc : Type*} [Fintype Kc] [DecidableEq Kc] :
    CallSpec W (leafChildU lw P) cA (leafSlotPend lw P cA) lw.Adm
      (teleWeights (wLeaf hl + wLeaf hl)) (leafSlotCall lw P cA) Kc := by
  let B := leafModeBridge W.chAdj W.chEn lw.modeμ
  have hBcl := leafModeBridge_classical W.chAdj W.chEn lw.modeμ
  have hBelem := leafModeBridge_elem lw.modeWires
  have hraw_elem := (counts_leafCallRaw hl (leafTable hl P cA)).1
  refine ⟨?_, ?_⟩
  · rw [leafSlotCall]
    exact Circ.Elem.seq (Circ.elem_ofList hBelem)
      (Circ.Elem.seq (hraw_elem.map lw.embed_injective)
        (Circ.elem_ofList (elem_reverse hBelem)))
  · intro X hX
    let Y : Matrix (Bits ι) Kc ℂ := Circ.listOp B * X
    -- Show `Y` is supported on `SelLeaf.Good (y ∘ lw.embed) ∧ leafGoodExt (y ∘ lw.embed)`.
    have hY : ∀ y k, Y y k ≠ 0 →
        SelLeaf.Good (y ∘ lw.embed) ∧ leafGoodExt hl Lr Lc Lin (y ∘ lw.embed) := by
      intro y k hyk
      have hYeq : Y = mono (Circ.listFn B) (fun _ => 1) * X := by
        dsimp only [Y]; rw [Circ.listOp_classical B hBcl]
      rw [hYeq] at hyk
      obtain ⟨z, rfl, hzk⟩ := Colour.support_mono_mul hyk
      obtain ⟨hg, hr0, hr1, hscr⟩ := hX z k hzk
      have hoff : ∀ v, v ≠ lw.modeμ 0 → v ≠ lw.modeμ 1 → Circ.listFn B z v = z v :=
        fun v h0 h1 => listFn_leafModeBridge_off z h0 h1
      have hlab : Circ.listFn B z ∘ lw.labAdj = z ∘ lw.labAdj :=
        funext fun i => hoff _ (lw.labAdj_ne_scr i (.inl 0)) (lw.labAdj_ne_scr i (.inl 1))
      have hscr_ne : ∀ s : LeafSlotScr hl Lc, s ≠ .inl 0 → s ≠ .inl 1 →
          Circ.listFn B z (lw.scr s) = false := fun s h0 h1 => by
        rw [hoff _ (fun h => h0 (lw.scr_inj h)) (fun h => h1 (lw.scr_inj h)), hscr s]
      refine ⟨⟨fun j => hscr_ne (.inr (.inl j)) (by simp) (by simp),
          fun τ => hscr_ne (.inr (.inr (.inl τ))) (by simp) (by simp),
          ⟨fun t => hscr_ne (.inr (.inr (.inr (.inl t)))) (by simp) (by simp),
           fun t => hscr_ne (.inr (.inr (.inr (.inr (.inl t))))) (by simp) (by simp),
           fun β => hscr_ne (.inr (.inr (.inr (.inr (.inr (.inl β)))))) (by simp) (by simp)⟩,
          funext fun j => by
            show Circ.listFn B z (lw.res0 j) = false
            rw [hoff _ (lw.res0_ne_scr j (.inl 0)) (lw.res0_ne_scr j (.inl 1)), hr0 j],
          funext fun j => by
            show Circ.listFn B z (lw.res1 j) = false
            rw [hoff _ (lw.res1_ne_scr j (.inl 0)) (lw.res1_ne_scr j (.inl 1)), hr1 j]⟩,
        ⟨fun r a => by
            show Circ.listFn B z (lw.gAdj (r, a)) = _
            rw [hoff _ (lw.gAdj_ne_scr _ (.inl 0)) (lw.gAdj_ne_scr _ (.inl 1)),
              show (Circ.listFn B z ∘ lw.embed) ∘ SelLeaf.labW = z ∘ lw.labAdj from hlab]
            exact hg r a,
         fun col => hscr_ne (.inr (.inr (.inr (.inr (.inr (.inr (.inl col))))))) (by simp) (by simp),
         fun q => hscr_ne (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl q)))))))) (by simp) (by simp),
         hscr_ne (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl ()))))))))) (by simp) (by simp),
         fun j => hscr_ne (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl j)))))))))) (by simp) (by simp),
         hscr_ne (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr ())))))))))) (by simp) (by simp)⟩⟩
    -- Map `records_leafCallRaw` onto `ι` via `RecordsAre.map_of`.
    have hmap := RecordsAre.map_of lw.embed_injective
      (fun E' hE' => records_leafCallRaw F hl (leafTable hl P cA) hE') Y hY
    rw [liftOp_embed_pend lw P cA, liftOp_embed_selOp lw P cA] at hmap
    -- Wrap with `B` before and `B.reverse` after.
    have hpost := Parity.RecordsAre.seq_ofList (gs := B.reverse) hmap
    have hfull : RecordsAre (leafSlotCall lw P cA) (leafSlotPend lw P cA * X)
        (Circ.listOp B.reverse *
          (Colour.blk W.qCh (fun z =>
            modeOp
              (Node.altsG (leafChildU lw P z) (cA (z W.adj)) (Node.altG (z ∘ W.p) (z ∘ W.r)))
              (z ∘ lw.modeμ)) * (Circ.listOp B * X)))
        (1 : Matrix Kc Kc ℂ) (teleWeights (wLeaf hl + wLeaf hl)) := by
      unfold leafSlotCall
      refine RecordsAre.ofList_seq ?_
      rw [← Matrix.mul_assoc, comm_modeBridge_leafSlotPend lw P cA, Matrix.mul_assoc]
      exact hpost
    refine hfull.congr_out ?_
    rw [Matrix.mul_one, Matrix.mul_one]
    -- Show `Circ.listOp B.reverse * blk W.qCh (...) * Circ.listOp B * X = childSelOp W ... * X`.
    rw [Circ.listOp_classical _ hBcl, Circ.listOp_classical _ (Circ.classical_reverse hBcl)]
    let eB : Bits ι ≃ Bits ι :=
      ⟨Circ.listFn B.reverse, Circ.listFn B,
        fun y => by
          have := Circ.listFn_reverse_apply B.reverse y
          rwa [List.reverse_reverse] at this,
        Circ.listFn_reverse_apply B⟩
    ext z' k
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, Matrix.mul_apply, Matrix.mul_apply]
    refine Finset.sum_congr rfl fun z _ => ?_
    by_cases hzk : X z k = 0
    · rw [hzk, mul_zero, mul_zero]
    congr 1
    have hlhs : (mono (Circ.listFn B.reverse) (fun _ => 1) *
        Colour.blk W.qCh (fun y =>
          modeOp
            (Node.altsG (leafChildU lw P y) (cA (y W.adj)) (Node.altG (y ∘ W.p) (y ∘ W.r)))
            (y ∘ lw.modeμ)) *
        mono (Circ.listFn B) (fun _ => 1)) z' z =
        Colour.blk W.qCh (fun y =>
          modeOp
            (Node.altsG (leafChildU lw P y) (cA (y W.adj)) (Node.altG (y ∘ W.p) (y ∘ W.r)))
            (y ∘ lw.modeμ)) (Circ.listFn B z') (Circ.listFn B z) := by
      rw [mul_mono_apply, mul_one]
      have := equiv_mono_mul_apply eB (fun _ => 1)
        (Colour.blk W.qCh (fun y =>
          modeOp
            (Node.altsG (leafChildU lw P y) (cA (y W.adj)) (Node.altG (y ∘ W.p) (y ∘ W.r)))
            (y ∘ lw.modeμ))) z' (Circ.listFn B z)
      simpa [eB] using this
    rw [hlhs, childSelOp, Colour.blk_apply, Colour.blk_apply]
    by_cases hq : AgreeOff W.qCh z' z
    · rw [if_pos ((agreeOff_listFn_modeBridge lw z' z).2 hq), if_pos hq]
      have hoff : ∀ v, v ≠ lw.modeμ 0 → v ≠ lw.modeμ 1 → Circ.listFn B z v = z v :=
        fun v h0 h1 => listFn_leafModeBridge_off z h0 h1
      have hoff' : ∀ v, v ≠ lw.modeμ 0 → v ≠ lw.modeμ 1 → Circ.listFn B z' v = z' v :=
        fun v h0 h1 => listFn_leafModeBridge_off z' h0 h1
      have hqCh_ne : ∀ q i, W.qCh q ≠ lw.modeμ i := fun q i h =>
        lw.modeμ_not_touch i (by rw [← h]; exact W.mut_imp_touch (W.qCh_mut q))
      have hq' : Circ.listFn B z' ∘ W.qCh = z' ∘ W.qCh :=
        funext fun q => hoff' _ (hqCh_ne q 0) (hqCh_ne q 1)
      have hq0 : Circ.listFn B z ∘ W.qCh = z ∘ W.qCh :=
        funext fun q => hoff _ (hqCh_ne q 0) (hqCh_ne q 1)
      have hlab : Circ.listFn B z ∘ lw.labAdj = z ∘ lw.labAdj :=
        funext fun i => hoff _ (lw.labAdj_ne_scr i (.inl 0)) (lw.labAdj_ne_scr i (.inl 1))
      have hadj : Circ.listFn B z W.adj = z W.adj :=
        hoff W.adj (fun h => lw.modeμ_not_touch 0 (by rw [← h]; exact W.adj_touch))
          (fun h => lw.modeμ_not_touch 1 (by rw [← h]; exact W.adj_touch))
      have hp : Circ.listFn B z ∘ W.p = z ∘ W.p :=
        funext fun w => hoff _
          (fun h => lw.modeμ_not_touch 0 (by rw [← h]; exact W.mut_imp_touch (Or.inl ⟨_, rfl⟩)))
          (fun h => lw.modeμ_not_touch 1 (by rw [← h]; exact W.mut_imp_touch (Or.inl ⟨_, rfl⟩)))
      have hr : Circ.listFn B z ∘ W.r = z ∘ W.r :=
        funext fun w => hoff _
          (fun h => lw.modeμ_not_touch 0 (by rw [← h]; exact W.mut_imp_touch (Or.inl ⟨_, rfl⟩)))
          (fun h => lw.modeμ_not_touch 1 (by rw [← h]; exact W.mut_imp_touch (Or.inl ⟨_, rfl⟩)))
      have hU : leafChildU lw P (Circ.listFn B z) = leafChildU lw P z := by
        unfold leafChildU; rw [hlab]
      obtain ⟨-, -, -, hscr⟩ := hX z k hzk
      have hm0 := listFn_leafModeBridge_m0 lw.modeWires z (hscr (.inl 0))
      have hm1 := listFn_leafModeBridge_m1 lw.modeWires z (hscr (.inl 1))
      rw [hq', hq0, hU, hadj, hp, hr,
        modeOp_leafModeBridge _ (z W.chAdj) (z W.chEn) (Circ.listFn B z ∘ lw.modeμ) hm0 hm1]
    · rw [if_neg (fun h => hq ((agreeOff_listFn_modeBridge lw z' z).1 h)), if_neg hq]

/-- **Elementary status and exact resource counts of `leafSlotCall`**:
directly `Circ.Elem` with exact Toffoli and operation bounds. -/
theorem counts_leafSlotCall {F : Round.SeedFamily l}
    (lw : LeafCallWires hl Lr Lc Lin W)
    (P : Bits (Fin Lr) → Bits (Fin Lc) → Bits (Fin Lin) → Round.FDesc F 1)
    (cA : Bool → Fin (Round.hcL l 0) → Bool) :
    (leafSlotCall lw P cA).Elem ∧
      (leafSlotCall lw P cA).tofCount ≤
        (12 * wLeaf hl + leafInterpG l + 4) + (8 * wLeaf hl + 12) * 2 ^ Lc ∧
      ((leafSlotCall lw P cA).opCount : ℝ) ≤
        ((108 * wLeaf hl + 3 * leafInterpG l + 6 : ℕ) : ℝ) +
          ((834 * (2 * wLeaf hl + 1) : ℕ) : ℝ) * (2 : ℝ) ^ Lc +
          ((1152 * (2 * wLeaf hl + 1) : ℕ) : ℝ) *
            (((2 : ℝ) ^ Lr * (2 : ℝ) ^ Lc) / Real.logb 2 (2 + (2 : ℝ) ^ Lc) *
              (2 : ℝ) ^ Lin) := by
  obtain ⟨helem, htof, hop⟩ := counts_leafCallRaw hl (leafTable hl P cA)
  have hBelem := leafModeBridge_elem lw.modeWires
  refine ⟨?_, ?_, ?_⟩
  · rw [leafSlotCall]
    exact Circ.Elem.seq (Circ.elem_ofList hBelem)
      (Circ.Elem.seq (helem.map lw.embed_injective)
        (Circ.elem_ofList (elem_reverse hBelem)))
  · simp only [leafSlotCall, Circ.tofCount_seq, Circ.tofCount_ofList, Circ.tofCount_map,
      tof_reverse, tof_leafModeBridge]
    omega
  · have hop_eq : (leafSlotCall lw P cA).opCount =
        (leafCallRaw hl (leafTable hl P cA)).opCount + 6 := by
      simp only [leafSlotCall, Circ.opCount_seq, Circ.opCount_ofList, Circ.opCount_map,
        List.length_reverse, length_leafModeBridge]
      omega
    rw [hop_eq, Nat.cast_add, Nat.cast_ofNat]
    have h6 : ((108 * wLeaf hl + 3 * leafInterpG l + 6 : ℕ) : ℝ) =
        ((108 * wLeaf hl + 3 * leafInterpG l : ℕ) : ℝ) + 6 := by push_cast; ring
    linarith

end LeafSlotCallMain

end LeafSlotCall

/-! ### Part 5: Height-1 `ElemLevel` via `nodeAssemble` -/

section HeightOneLevel

lemma hcL_zero_eq (l : ℕ) : Round.hcL l 0 = Depth.ff (Depth.uu l (Depth.kk l)) := by
  simp [Round.hcL, Round.cbS]

lemma nTrH_one_eq_mul_two {l : ℕ} (hl : 4095 ≤ l) :
    nTrH hl 1 = 2 ^ Round.hcL l 0 * 2 := by
  rw [nTrH_one hl, hcL_zero_eq, mul_comm]

/-- Explicit bijection splitting the `nTrH hl 1 = 2 * 2 ^ hcL l 0` height-1 pending-state
triples into `(τ, u) : Fin (2 ^ Round.hcL l 0) × Fin 2` (time slot and load/erase copy). -/
noncomputable def eLeafTr {l : ℕ} (hl : 4095 ≤ l) :
    Fin (nTrH hl 1) ≃ Fin (2 ^ Round.hcL l 0) × Fin 2 :=
  (finCongr (nTrH_one_eq_mul_two hl)).trans finProdFinEquiv.symm

/-- Reindexing bijection between node-level flattened pending slots
`Fin (2 ^ hcL l 0) × Fin (3 * 2)` and level-level slots `Fin (nTrH hl 1) × Fin 3`. -/
noncomputable def eLeafPendSlot {l : ℕ} (hl : 4095 ≤ l) :
    Fin (2 ^ Round.hcL l 0) × Fin (3 * 2) ≃ Fin (nTrH hl 1) × Fin 3 where
  toFun p := ((eLeafTr hl).symm (p.1, (finProdFinEquiv.symm p.2).2), (finProdFinEquiv.symm p.2).1)
  invFun q := ((eLeafTr hl q.1).1, finProdFinEquiv (q.2, (eLeafTr hl q.1).2))
  left_inv p := by
    rcases p with ⟨τ, k⟩
    simp only [Equiv.apply_symm_apply, Prod.mk.eta]
  right_inv q := by
    rcases q with ⟨i, d⟩
    simp only [Equiv.symm_apply_apply, Prod.mk.eta]

private lemma pendAll_cast_blockQ_symm {ι : Type} [Fintype ι] [DecidableEq ι] {L S K w₁ w₂ : ℕ}
    (hw : w₁ = w₂) (lab : Fin L → ι) (r : Fin S → Fin K → Fin (w₁ + w₁) → ι)
    (M : Bits (Fin L) → Fin S → Fin K → Matrix (Fin w₂) (Fin w₂) (ZMod 2)) :
    pendAll lab r (fun u i k => Parity.blockQ (hw.symm ▸ M u i k)) =
      pendAll lab (fun i k β => r i k (Fin.cast (by rw [hw]) β))
        (fun u i k => Parity.blockQ (M u i k)) := by
  subst hw
  rfl

private lemma colAtSlot_eq_false (l h : ℕ) (τ : Fin (2 ^ Round.hcL l h)) (a : Bool) :
    colAtSlot l h (if a then τ.rev else τ) false = colAtSlot l h τ a := by
  unfold colAtSlot Node.colAtG
  cases a
  · rfl
  · simp only [Bool.false_eq_true, ↓reduceIte]
    congr 1
    ext
    simp only [Fin.val_cast, Fin.val_rev, length_colList_rev]

private lemma labR_init {Lr Lc Lin : ℕ} (x : Bits (Fin (Lr + Lc + (Lin + 1)))) :
    labR (Fin.init x) = labR x :=
  funext fun i => congrArg x (by ext; simp [Fin.init])

private lemma labC_init {Lr Lc Lin : ℕ} (x : Bits (Fin (Lr + Lc + (Lin + 1)))) :
    labC (Fin.init x) = labC x :=
  funext fun j => congrArg x (by ext; simp [Fin.init])

private lemma labIn_init {Lr Lc Lin : ℕ} (x : Bits (Fin (Lr + Lc + (Lin + 1)))) :
    labIn (Fin.init x) = Fin.init (labIn x) :=
  funext fun k => congrArg x (by ext; simp [Fin.init])

private lemma labIn_last {Lr Lc Lin : ℕ} (x : Bits (Fin (Lr + Lc + (Lin + 1)))) :
    labIn x (Fin.last Lin) = x (Fin.last (Lr + Lc + Lin)) :=
  congrArg x (by ext; simp [Fin.last])

/-- Pending phase-state matrix table of the height-1 reduced-address leaf level.
For each triple index `i : Fin (nTrH hl 1)`, both load (`u = 0`) and erase (`u = 1`) copies
for time slot `τ = (eLeafTr hl i).1` carry the same reduced-address leaf matrix
`leafMat hl desc (colAtSlot l 0 τ false)`, transported to width `wLevH SB.bank hl 1`. -/
noncomputable def leafLevelMat (CSF : CoherentSeedFam) (SB : ScheduleBanks)
    {l : ℕ} (hl : 4095 ≤ l)
    (desc : Round.FDesc (CSF.fam l) 1) (i : Fin (nTrH hl 1)) :
    Matrix (Fin (wLevH SB.bank hl 1)) (Fin (wLevH SB.bank hl 1)) (ZMod 2) :=
  (wLevH_one SB.bank hl).symm ▸ leafMat hl desc (colAtSlot l 0 (eLeafTr hl i).1 false)

/-- Scratch wire count of the height-1 reduced-address leaf level (depends only on `(Lr, Lc, Lin)`). -/
noncomputable def leafLevelScrN (CSF : CoherentSeedFam) {l : ℕ} (hl : 4095 ≤ l)
    (Lr Lc Lin : ℕ) : ℕ :=
  nodeScrN CSF hl (Nat.zero_lt_succ _) Lr Lc Lin (Fintype.card (LeafSlotScr hl Lc))

/-- Exact six-counter cost profile of the height-1 reduced-address leaf level. -/
noncomputable def leafLevelCost (CSF : CoherentSeedFam) {l : ℕ} (hl : 4095 ≤ l) : LevelCost where
  T_loc :=
    2 ^ Round.hcL l 0 * (48 * wLeaf hl + 3 * leafInterpG l +
      50 * Round.hcL l 0 + 6 * Round.jcL l 0 +
      16 * Fintype.card (Prog.WN (Round.hcL l 0) (Round.jcL l 0)
        (Round.WW4 (Round.gridExp l) (Round.hcL l) (Round.jcL l) 0)) + 362) +
    2 * CSF.C_seed * (l + 1) ^ 4 + 28
  G_loc :=
    2 ^ Round.hcL l 0 * (360 * wLeaf hl + 9 * leafInterpG l +
      272 * Round.hcL l 0 + 24 * Round.jcL l 0 +
      48 * Fintype.card (Prog.WN (Round.hcL l 0) (Round.jcL l 0)
        (Round.WW4 (Round.gridExp l) (Round.hcL l) (Round.jcL l) 0)) + 1537) +
    2 * CSF.C_seed * (l + 1) ^ 4 + 88
  W_loc :=
    Round.KL l + Micro.tL (Depth.bexp l) (Round.gridExp l) (Round.KL l) + 5 * wLeaf hl +
    2 * Fintype.card (Prog.WN (Round.hcL l 0) (Round.jcL l 0)
      (Round.WW4 (Round.gridExp l) (Round.hcL l) (Round.jcL l) 0)) +
    4 * Round.hcL l 0 + 2 * CSF.C_seed * (l + 1) ^ 4 + 59
  indOps := 1
  readTot :=
    21 * 2 ^ Round.hcL l 0 * (2 * wLeaf hl + 1) + 2 * ((CSF.fam l).r 0 + 2)
  readProd :=
    36 * 2 ^ Round.hcL l 0 * (2 * wLeaf hl + 1) + 4 * (CSF.fam l).r 0

/-- Slot-indexed pending phase-state matrix table passed into `records_nodeAssemble` at height 1. -/
noncomputable def leafSlotQ (CSF : CoherentSeedFam) {l : ℕ} (hl : 4095 ≤ l) {Lr Lc Lin : ℕ}
    (P : Bits (Fin Lr) → Bits (Fin Lc) → Bits (Fin Lin) → Round.FDesc (CSF.fam l) 1)
    (u : Bits (Fin (Lr + Lc + Lin))) (τ : Fin (2 ^ Round.hcL l 0)) (_d : Fin 3) (_v : Fin 2) :
    Matrix (Fin (wLeaf hl + wLeaf hl)) (Fin (wLeaf hl + wLeaf hl)) (ZMod 2) :=
  Parity.blockQ (leafMat hl (P (labR u) (labC u) (labIn u)) (colAtSlot l 0 τ false))

section NodeBridge

variable (CSF : CoherentSeedFam) (SB : ScheduleBanks) {l : ℕ} (hl : 4095 ≤ l)
variable {Lr Lc Lin : ℕ} {ι : Type}

private noncomputable def nodeToLevDom :
    NodeDom CSF hl (Nat.zero_lt_succ _) Lr Lc Lin 2 (wLeaf hl)
      (Fintype.card (LeafSlotScr hl Lc)) →
    LevDom hl SB.bank 1 Lr Lc Lin (leafLevelScrN CSF hl Lr Lc Lin)
  | .inl x => .inl x
  | .inr (.inl v) => .inr (.inl v)
  | .inr (.inr (.inl (τ, d, u, β))) =>
      .inr (.inr (.inl ((eLeafTr hl).symm (τ, u), d,
        Fin.cast (by rw [wLevH_one SB.bank hl]) β)))
  | .inr (.inr (.inr s)) =>
      .inr (.inr (.inr (Fintype.equivFin _ s)))

private lemma nodeToLevDom_injective :
    Function.Injective (nodeToLevDom CSF SB hl (Lr := Lr) (Lc := Lc) (Lin := Lin)) := by
  intro a b h
  rcases a with x₁ | (v₁ | (⟨τ₁, d₁, u₁, β₁⟩ | s₁)) <;>
    rcases b with x₂ | (v₂ | (⟨τ₂, d₂, u₂, β₂⟩ | s₂)) <;>
    simp only [nodeToLevDom, Sum.inl.injEq, Sum.inr.injEq, Prod.mk.injEq, reduceCtorEq] at h
  · rw [h]
  · rw [h]
  · obtain ⟨h1, rfl, h3⟩ := h
    have htu := (eLeafTr hl).symm.injective h1
    have hτ : τ₁ = τ₂ := congrArg Prod.fst htu
    have hu : u₁ = u₂ := congrArg Prod.snd htu
    have hβ : β₁ = β₂ := Fin.cast_injective _ h3
    rw [hτ, hu, hβ]
  · rw [(Fintype.equivFin _).injective h]

/-- Embed a height-1 `LevWires` placement into a four-scale `NodeWires` placement with
`h = 0`, `Kper = 2`, `wP = wLeaf hl`, and shared slot scratch `Fintype.card (LeafSlotScr hl Lc)`. -/
noncomputable def nodeWiresOfLev
    (W : LevWires hl SB.bank 1 Lr Lc Lin (leafLevelScrN CSF hl Lr Lc Lin) ι) :
    NodeWires CSF hl (Nat.zero_lt_succ _) Lr Lc Lin 2 (wLeaf hl)
      (Fintype.card (LeafSlotScr hl Lc)) ι where
  e := W.e ∘ nodeToLevDom CSF SB hl
  inj := W.inj.comp (nodeToLevDom_injective CSF SB hl)

private lemma nodeWiresOfLev_good
    (W : LevWires hl SB.bank 1 Lr Lc Lin (leafLevelScrN CSF hl Lr Lc Lin) ι)
    {z : Bits ι} (hW : W.Good z) :
    (nodeWiresOfLev CSF SB hl W).Good z := by
  refine ⟨hW.1, fun τ d u β => ?_, fun s => ?_⟩
  · exact hW.2.1 ((eLeafTr hl).symm (τ, u)) d (Fin.cast (by rw [wLevH_one SB.bank hl]) β)
  · exact hW.2.2 (Fintype.equivFin _ s)

private lemma nodeWires_labAdj_injective
    (NW : NodeWires CSF hl (Nat.zero_lt_succ _) Lr Lc Lin 2 (wLeaf hl)
      (Fintype.card (LeafSlotScr hl Lc)) ι) :
    Function.Injective NW.labAdj := by
  have hlab_inj : Function.Injective NW.lab := by
    intro a b
    refine Fin.addCases (m := Lr + Lc) (n := Lin) (fun a1 => ?_) (fun ka => ?_) a <;>
      refine Fin.addCases (m := Lr + Lc) (n := Lin) (fun b1 => ?_) (fun kb => ?_) b
    · refine Fin.addCases (m := Lr) (n := Lc) (fun ia => ?_) (fun ja => ?_) a1 <;>
        refine Fin.addCases (m := Lr) (n := Lc) (fun ib => ?_) (fun jb => ?_) b1 <;>
        intro hab <;>
        simp only [NodeWires.lab, Fin.append_left, Fin.append_right] at hab
      · have := NW.inj hab; simp_all [NodeWires.labR]
      · exact absurd hab (NW.ne_of (by simp))
      · exact absurd hab (NW.ne_of (by simp))
      · have := NW.inj hab; simp_all [NodeWires.labC]
    · refine Fin.addCases (m := Lr) (n := Lc) (fun ia => ?_) (fun ja => ?_) a1 <;>
        intro hab <;>
        simp only [NodeWires.lab, Fin.append_left, Fin.append_right] at hab <;>
        exact absurd hab (NW.ne_of (by simp))
    · refine Fin.addCases (m := Lr) (n := Lc) (fun ib => ?_) (fun jb => ?_) b1 <;>
        intro hab <;>
        simp only [NodeWires.lab, Fin.append_left, Fin.append_right] at hab <;>
        exact absurd hab (NW.ne_of (by simp))
    · intro hab
      simp only [NodeWires.lab, Fin.append_right] at hab
      have := NW.inj hab; simp_all [NodeWires.labIn]
  intro a b
  refine Fin.lastCases ?_ (fun a' => ?_) a <;> refine Fin.lastCases ?_ (fun b' => ?_) b <;>
    intro hab <;> simp only [NodeWires.labAdj, Fin.snoc_last, Fin.snoc_castSucc] at hab
  · rfl
  · obtain ⟨x, hx⟩ := NW.lab_mem_inl b'
    rw [hx] at hab; exact absurd hab (NW.ne_of (by simp))
  · obtain ⟨x, hx⟩ := NW.lab_mem_inl a'
    rw [hx] at hab; exact absurd hab (NW.ne_of (by simp))
  · exact congrArg Fin.castSucc (hlab_inj hab)

private lemma nodeWires_colWires_touch_cases
    (NW : NodeWires CSF hl (Nat.zero_lt_succ _) Lr Lc Lin 2 (wLeaf hl)
      (Fintype.card (LeafSlotScr hl Lc)) ι)
    {v : ι} (hv : NW.colWires.Touch v) :
    (∃ s, NW.sel s = v) ∨ v = NW.adj ∨ v = NW.en ∨
      (∃ n, NW.nod n = v) ∨ (∃ a, NW.colAnc a = v) := by
  obtain ⟨x, rfl⟩ := hv
  rcases x with (((s | i) | n) | a)
  · exact Or.inl ⟨s, rfl⟩
  · fin_cases i
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr (Or.inl rfl))
  · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨n, rfl⟩)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨a, rfl⟩)))

/-- Extract `LeafCallWires` for time slot `τ` and direction step `d` from a height-1 `NodeWires`. -/
noncomputable def leafCallWiresOfNode
    (NW : NodeWires CSF hl (Nat.zero_lt_succ _) Lr Lc Lin 2 (wLeaf hl)
      (Fintype.card (LeafSlotScr hl Lc)) ι)
    (τ : Fin (2 ^ Round.hcL l 0)) (d : Fin 3) :
    LeafCallWires hl Lr Lc Lin NW.colWires where
  labAdj := NW.labAdj
  gAdj := NW.gAdj
  res0 := NW.res τ d 0
  res1 := NW.res τ d 1
  scr := fun s => NW.callScr (Fintype.equivFin (LeafSlotScr hl Lc) s)
  labAdj_last := by
    simp only [NodeWires.labAdj, Fin.snoc_last]
    rfl
  labAdj_inj := nodeWires_labAdj_injective CSF hl NW
  gAdj_inj := fun _ _ h => by have := NW.inj h; simpa using this
  res0_inj := fun _ _ h => (NW.res_injective _ _ _ _ _ _ _ _ h).2.2.2
  res1_inj := fun _ _ h => (NW.res_injective _ _ _ _ _ _ _ _ h).2.2.2
  scr_inj := fun _ _ h => (Fintype.equivFin _).injective (by have := NW.inj h; simpa using this)
  labAdj_not_mut := fun i hm => by
    obtain ⟨x, hx⟩ := NW.labAdj_mem_inl i
    rcases hm with ⟨n, hn⟩ | ⟨a, ha⟩
    · rcases n with w | c <;> exact NW.ne_of (by simp) (hn.trans hx)
    · exact NW.ne_of (by simp) (ha.trans hx)
  gAdj_not_touch := fun p ht => by
    rcases nodeWires_colWires_touch_cases CSF hl NW ht with ⟨_, h⟩ | h | h | ⟨n, h⟩ | ⟨_, h⟩
    · exact NW.ne_of (by simp) h
    · exact NW.ne_of (by simp) h
    · exact NW.ne_of (by simp) h
    · rcases n with w | c <;> exact NW.ne_of (by simp) h
    · exact NW.ne_of (by simp) h
  res0_not_touch := fun k ht => by
    rcases nodeWires_colWires_touch_cases CSF hl NW ht with ⟨_, h⟩ | h | h | ⟨n, h⟩ | ⟨_, h⟩
    · exact NW.ne_of (by simp) h
    · exact NW.ne_of (by simp) h
    · exact NW.ne_of (by simp) h
    · rcases n with w | c <;> exact NW.ne_of (by simp) h
    · exact NW.ne_of (by simp) h
  res1_not_touch := fun k ht => by
    rcases nodeWires_colWires_touch_cases CSF hl NW ht with ⟨_, h⟩ | h | h | ⟨n, h⟩ | ⟨_, h⟩
    · exact NW.ne_of (by simp) h
    · exact NW.ne_of (by simp) h
    · exact NW.ne_of (by simp) h
    · rcases n with w | c <;> exact NW.ne_of (by simp) h
    · exact NW.ne_of (by simp) h
  scr_not_touch := fun s ht => by
    rcases nodeWires_colWires_touch_cases CSF hl NW ht with ⟨_, h⟩ | h | h | ⟨n, h⟩ | ⟨_, h⟩
    · exact NW.ne_of (by simp) h
    · exact NW.ne_of (by simp) h
    · exact NW.ne_of (by simp) h
    · rcases n with w | c <;> exact NW.ne_of (by simp) h
    · exact NW.ne_of (by simp) h
  labAdj_ne_gAdj := fun i p => by
    obtain ⟨x, hx⟩ := NW.labAdj_mem_inl i; rw [hx]; exact NW.ne_of (by simp)
  labAdj_ne_res0 := fun i k => NW.labAdj_ne_res i τ d 0 k
  labAdj_ne_res1 := fun i k => NW.labAdj_ne_res i τ d 1 k
  labAdj_ne_scr := fun i s => by
    obtain ⟨x, hx⟩ := NW.labAdj_mem_inl i; rw [hx]; exact NW.ne_of (by simp)
  gAdj_ne_res0 := fun _ _ => NW.ne_of (by simp)
  gAdj_ne_res1 := fun _ _ => NW.ne_of (by simp)
  gAdj_ne_scr := fun _ _ => NW.ne_of (by simp)
  res0_ne_res1 := fun _ _ h => absurd (NW.res_injective _ _ _ _ _ _ _ _ h).2.2.1 (by decide)
  res0_ne_scr := fun _ _ => NW.ne_of (by simp)
  res1_ne_scr := fun _ _ => NW.ne_of (by simp)

private lemma labR_comp_node_labAdj
    (NW : NodeWires CSF hl (Nat.zero_lt_succ _) Lr Lc Lin 2 (wLeaf hl)
      (Fintype.card (LeafSlotScr hl Lc)) ι) (z : Bits ι) :
    labR (Lr := Lr) (Lc := Lc) (Lin := Lin + 1) (z ∘ NW.labAdj) = z ∘ NW.labR := by
  rw [NW.labAdj_eq_append]
  funext i
  simp [labR, Fin.append_left]

private lemma labC_comp_node_labAdj
    (NW : NodeWires CSF hl (Nat.zero_lt_succ _) Lr Lc Lin 2 (wLeaf hl)
      (Fintype.card (LeafSlotScr hl Lc)) ι) (z : Bits ι) :
    labC (Lr := Lr) (Lc := Lc) (Lin := Lin + 1) (z ∘ NW.labAdj) = z ∘ NW.labC := by
  rw [NW.labAdj_eq_append]
  funext j
  simp [labC, Fin.append_left, Fin.append_right]

private lemma labIn_comp_node_labAdj
    (NW : NodeWires CSF hl (Nat.zero_lt_succ _) Lr Lc Lin 2 (wLeaf hl)
      (Fintype.card (LeafSlotScr hl Lc)) ι) (z : Bits ι) :
    labIn (Lr := Lr) (Lc := Lc) (Lin := Lin + 1) (z ∘ NW.labAdj) =
      z ∘ Fin.snoc NW.labIn NW.adj := by
  rw [NW.labAdj_eq_append]
  funext k
  simp [labIn, Fin.append_right]

private lemma leafChildU_ofNode [Fintype ι] [DecidableEq ι]
    (NW : NodeWires CSF hl (Nat.zero_lt_succ _) Lr Lc Lin 2 (wLeaf hl)
      (Fintype.card (LeafSlotScr hl Lc)) ι)
    (P : Bits (Fin Lr) → Bits (Fin Lc) → Bits (Fin Lin) → Round.FDesc (CSF.fam l) 1)
    (τ : Fin (2 ^ Round.hcL l 0)) (d : Fin 3) :
    leafChildU (leafCallWiresOfNode CSF hl NW τ d) P = nodeChildU hl P NW := by
  funext z p r
  unfold leafChildU nodeChildU
  have hlab : (leafCallWiresOfNode CSF hl NW τ d).labAdj = NW.labAdj := rfl
  have hR : labR (Lr := Lr) (Lc := Lc) (Lin := Lin + 1)
      (z ∘ (leafCallWiresOfNode CSF hl NW τ d).labAdj) = z ∘ NW.labR := by
    rw [hlab]; exact labR_comp_node_labAdj CSF hl NW z
  have hC : labC (Lr := Lr) (Lc := Lc) (Lin := Lin + 1)
      (z ∘ (leafCallWiresOfNode CSF hl NW τ d).labAdj) = z ∘ NW.labC := by
    rw [hlab]; exact labC_comp_node_labAdj CSF hl NW z
  have hIn : Fin.init (labIn (Lr := Lr) (Lc := Lc) (Lin := Lin + 1)
      (z ∘ (leafCallWiresOfNode CSF hl NW τ d).labAdj)) = z ∘ NW.labIn := by
    rw [hlab, labIn_comp_node_labAdj CSF hl NW z]
    funext k; simp [Fin.init]
  rw [hR, hC, hIn]

private lemma leafSlotPend_ofNode [Fintype ι] [DecidableEq ι]
    (NW : NodeWires CSF hl (Nat.zero_lt_succ _) Lr Lc Lin 2 (wLeaf hl)
      (Fintype.card (LeafSlotScr hl Lc)) ι)
    (P : Bits (Fin Lr) → Bits (Fin Lc) → Bits (Fin Lin) → Round.FDesc (CSF.fam l) 1)
    (τ : Fin (2 ^ Round.hcL l 0)) (d : Fin 3) :
    leafSlotPend (leafCallWiresOfNode CSF hl NW τ d) P (colAtSlot l 0 τ) =
      slotPend NW (leafSlotQ CSF hl P) τ d := by
  have hfin2 : List.finRange 2 = [0, 1] := by decide
  have hQ : ∀ (v : Fin 2),
      XorLk.Wires.lkQ (leafTable hl P (colAtSlot l 0 τ)) =
        fun x : Bits (Fin (Lr + Lc + (Lin + 1))) =>
          leafSlotQ CSF hl P (Fin.init x)
            (if x (Fin.last (Lr + Lc + Lin)) then τ.rev else τ) d v := by
    intro v
    funext x
    rw [lkQ_leafTable_eq_blockQ]
    unfold leafSlotQ
    rw [labR_init (Lr := Lr) (Lc := Lc) (Lin := Lin) x,
      labC_init (Lr := Lr) (Lc := Lc) (Lin := Lin) x,
      labIn_init (Lr := Lr) (Lc := Lc) (Lin := Lin) x,
      ← labIn_last (Lr := Lr) (Lc := Lc) (Lin := Lin) x,
      colAtSlot_eq_false]
  unfold slotPend leafSlotPend
  rw [hfin2]
  simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, Matrix.mul_one]
  exact congrArg₂ (· * ·)
    (congrArg (pendOne NW.labAdj (NW.res τ d 0)) (hQ 0))
    (congrArg (pendOne NW.labAdj (NW.res τ d 1)) (hQ 1))

private lemma leafSlotCall_ofNode_spec [Fintype ι] [DecidableEq ι]
    (NW : NodeWires CSF hl (Nat.zero_lt_succ _) Lr Lc Lin 2 (wLeaf hl)
      (Fintype.card (LeafSlotScr hl Lc)) ι)
    (P : Bits (Fin Lr) → Bits (Fin Lc) → Bits (Fin Lin) → Round.FDesc (CSF.fam l) 1)
    (τ : Fin (2 ^ Round.hcL l 0)) (d : Fin 3)
    {Kc : Type} [Fintype Kc] [DecidableEq Kc] :
    CallSpec NW.colWires (nodeChildU hl P NW) (colAtSlot l 0 τ)
      (slotPend NW (leafSlotQ CSF hl P) τ d) (SlotAdm NW τ d)
      (teleWeights (wLeaf hl + wLeaf hl))
      (leafSlotCall (leafCallWiresOfNode CSF hl NW τ d) P (colAtSlot l 0 τ)) Kc := by
  have hspec := leafSlotCall_spec (leafCallWiresOfNode CSF hl NW τ d) P (colAtSlot l 0 τ) (Kc := Kc)
  rw [leafChildU_ofNode CSF hl NW P τ d, leafSlotPend_ofNode CSF hl NW P τ d] at hspec
  refine ⟨hspec.1, fun X hX => hspec.2 X fun z k hzk => ?_⟩
  obtain ⟨hg, hscr, hres⟩ := hX z k hzk
  refine ⟨fun r a => ?_, fun j => hres 0 j, fun j => hres 1 j, fun s => hscr _⟩
  change z (NW.gAdj (r, a)) = decide (labR (Lr := Lr) (Lc := Lc) (Lin := Lin + 1) (z ∘ NW.labAdj) = r ∧
    labIn (Lr := Lr) (Lc := Lc) (Lin := Lin + 1) (z ∘ NW.labAdj) = a)
  rw [labR_comp_node_labAdj CSF hl NW z, labIn_comp_node_labAdj CSF hl NW z]
  exact hg r a

private lemma pendAll_nodeWiresOfLev [Fintype ι] [DecidableEq ι]
    (W : LevWires hl SB.bank 1 Lr Lc Lin (leafLevelScrN CSF hl Lr Lc Lin) ι)
    (P : Bits (Fin Lr) → Bits (Fin Lc) → Bits (Fin Lin) → Round.FDesc (CSF.fam l) 1) :
    pendAll (nodeWiresOfLev CSF SB hl W).lab (nodeWiresOfLev CSF SB hl W).resFlat
      (fun u τ k => leafSlotQ CSF hl P u τ
        (finProdFinEquiv.symm k).1 (finProdFinEquiv.symm k).2) =
    pendAll W.lab W.res (fun u i _ =>
      Parity.blockQ (leafLevelMat CSF SB hl (P (labR u) (labC u) (labIn u)) i)) := by
  have hcast := pendAll_cast_blockQ_symm (wLevH_one SB.bank hl) W.lab W.res
    (fun u i (_ : Fin 3) =>
      leafMat hl (P (labR u) (labC u) (labIn u)) (colAtSlot l 0 (eLeafTr hl i).1 false))
  rw [show (fun u i (_ : Fin 3) =>
      Parity.blockQ (leafLevelMat CSF SB hl (P (labR u) (labC u) (labIn u)) i)) =
      (fun u i (_ : Fin 3) =>
      Parity.blockQ ((wLevH_one SB.bank hl).symm ▸
        leafMat hl (P (labR u) (labC u) (labIn u)) (colAtSlot l 0 (eLeafTr hl i).1 false))) from rfl]
  rw [hcast]
  have hre := pendAll_reindex W.lab
    (fun i d β => W.res i d (Fin.cast (by rw [wLevH_one SB.bank hl]) β))
    (fun i₁ d₁ β₁ i₂ d₂ β₂ h => by
      have h1 := W.res_injective _ _ _ _ _ _ h
      exact ⟨h1.1, h1.2.1, Fin.cast_injective _ h1.2.2⟩)
    (fun a i d β => W.lab_ne_res a i d _)
    (eLeafPendSlot hl)
    (fun u i _ => Parity.blockQ (leafMat hl (P (labR u) (labC u) (labIn u))
      (colAtSlot l 0 (eLeafTr hl i).1 false)))
  rw [← hre]
  have hlab : (nodeWiresOfLev CSF SB hl W).lab = W.lab := rfl
  have hres : (nodeWiresOfLev CSF SB hl W).resFlat =
      fun τ k β => W.res (eLeafPendSlot hl (τ, k)).1 (eLeafPendSlot hl (τ, k)).2
        (Fin.cast (by rw [wLevH_one SB.bank hl]) β) := rfl
  rw [hlab, hres]
  congr 1
  funext u τ k
  simp only [leafSlotQ, eLeafPendSlot, Equiv.coe_fn_mk, Equiv.apply_symm_apply]

/-- Height-1 reduced-address leaf circuit built by plugging `leafSlotCall` into `nodeAssemble`. -/
noncomputable def leafLevelBuild [Fintype ι] [DecidableEq ι]
    (P : Bits (Fin Lr) → Bits (Fin Lc) → Bits (Fin Lin) → Round.FDesc (CSF.fam l) 1)
    (W : LevWires hl SB.bank 1 Lr Lc Lin (leafLevelScrN CSF hl Lr Lc Lin) ι) : Circ ι :=
  let NW := nodeWiresOfLev CSF SB hl W
  nodeAssemble CSF hl (Nat.zero_lt_succ _) NW P fun τ d =>
    leafSlotCall (leafCallWiresOfNode CSF hl NW τ d) P (colAtSlot l 0 τ)

private lemma leafLevelBuild_bounds [Fintype ι] [DecidableEq ι]
    (P : Bits (Fin Lr) → Bits (Fin Lc) → Bits (Fin Lin) → Round.FDesc (CSF.fam l) 1)
    (W : LevWires hl SB.bank 1 Lr Lc Lin (leafLevelScrN CSF hl Lr Lc Lin) ι) :
    LevelBounds (leafLevelCost CSF hl) Lr Lc Lin (leafLevelScrN CSF hl Lr Lc Lin)
      (leafLevelBuild CSF SB hl P W) := by
  unfold leafLevelBuild leafLevelScrN LevelBounds
  have hCallSpec : ∀ (τ : Fin (2 ^ Round.hcL l 0)) (d : Fin 3),
      (leafSlotCall (leafCallWiresOfNode CSF hl (nodeWiresOfLev CSF SB hl W) τ d)
        P (colAtSlot l 0 τ)).Elem ∧
      (leafSlotCall (leafCallWiresOfNode CSF hl (nodeWiresOfLev CSF SB hl W) τ d)
        P (colAtSlot l 0 τ)).tofCount ≤
          (12 * wLeaf hl + leafInterpG l + 4) + (8 * wLeaf hl + 12) * 2 ^ Lc ∧
      ((leafSlotCall (leafCallWiresOfNode CSF hl (nodeWiresOfLev CSF SB hl W) τ d)
        P (colAtSlot l 0 τ)).opCount : ℝ) ≤
        ((108 * wLeaf hl + 3 * leafInterpG l + 6 : ℕ) : ℝ) +
          ((834 * (2 * wLeaf hl + 1) : ℕ) : ℝ) * (2 : ℝ) ^ Lc +
          ((1152 * (2 * wLeaf hl + 1) : ℕ) : ℝ) *
            (((2 : ℝ) ^ Lr * (2 : ℝ) ^ Lc) / Real.logb 2 (2 + (2 : ℝ) ^ Lc) * (2 : ℝ) ^ Lin) :=
    fun τ d => counts_leafSlotCall (leafCallWiresOfNode CSF hl (nodeWiresOfLev CSF SB hl W) τ d)
      P (colAtSlot l 0 τ)
  obtain ⟨_, hscrN, htofN, hopN⟩ := counts_nodeAssemble (nodeWiresOfLev CSF SB hl W) P
    (fun τ d => (hCallSpec τ d).1)
    (fun τ d => (hCallSpec τ d).2.1)
    (fun τ d => (hCallSpec τ d).2.2)
  clear hCallSpec
  dsimp only
  generalize nodeScrN CSF hl (Nat.zero_lt_succ _) Lr Lc Lin (Fintype.card (LeafSlotScr hl Lc)) =
    S_val at hscrN ⊢
  generalize (nodeAssemble CSF hl (Nat.zero_lt_succ _) (nodeWiresOfLev CSF SB hl W) P
    fun τ d => leafSlotCall (leafCallWiresOfNode CSF hl (nodeWiresOfLev CSF SB hl W) τ d)
      P (colAtSlot l 0 τ)).tofCount = T_val at htofN ⊢
  generalize (nodeAssemble CSF hl (Nat.zero_lt_succ _) (nodeWiresOfLev CSF SB hl W) P
    fun τ d => leafSlotCall (leafCallWiresOfNode CSF hl (nodeWiresOfLev CSF SB hl W) τ d)
      P (colAtSlot l 0 τ)).opCount = G_val at hopN ⊢
  have hsK_pos : 1 ≤ 2 ^ Round.hcL l 0 := Nat.one_le_two_pow
  refine ⟨?_, ?_, ?_⟩
  · -- Width bound
    clear htofN hopN
    have hscrCall := card_LeafSlotScr_le hl Lc
    have hcoeff : 2 * wLeaf hl + 2 + ((CSF.fam l).r 0 + 2) ≤
        4 * (leafLevelCost CSF hl).readTot := by
      dsimp only [leafLevelCost]
      have h1 : 2 * wLeaf hl + 1 ≤ 2 ^ Round.hcL l 0 * (2 * wLeaf hl + 1) :=
        Nat.le_mul_of_pos_left _ hsK_pos
      have h2 : 21 * 2 ^ Round.hcL l 0 * (2 * wLeaf hl + 1) =
          21 * (2 ^ Round.hcL l 0 * (2 * wLeaf hl + 1)) := by ring
      omega
    have hLc : (2 * wLeaf hl + 2) * 2 ^ Lc + ((CSF.fam l).r 0 + 2) * 2 ^ Lc ≤
        4 * (leafLevelCost CSF hl).readTot * 2 ^ Lc := by
      have hsum : (2 * wLeaf hl + 2) * 2 ^ Lc + ((CSF.fam l).r 0 + 2) * 2 ^ Lc =
          (2 * wLeaf hl + 2 + ((CSF.fam l).r 0 + 2)) * 2 ^ Lc := by ring
      rw [hsum]
      exact Nat.mul_le_mul_right _ hcoeff
    have hW_eq : (leafLevelCost CSF hl).W_loc =
        Round.KL l + Micro.tL (Depth.bexp l) (Round.gridExp l) (Round.KL l) + 5 * wLeaf hl +
        2 * Fintype.card (Prog.WN (Round.hcL l 0) (Round.jcL l 0)
          (Round.WW4 (Round.gridExp l) (Round.hcL l) (Round.jcL l) 0)) +
        4 * Round.hcL l 0 + 2 * CSF.C_seed * (l + 1) ^ 4 + 59 := rfl
    have hI_eq : (leafLevelCost CSF hl).indOps = 1 := rfl
    rw [hW_eq, hI_eq]
    omega
  · -- Toffoli bound
    clear hscrN hopN
    have hT_exp :
        3 * 2 ^ Round.hcL l 0 * ((12 * wLeaf hl + leafInterpG l + 4) + (8 * wLeaf hl + 12) * 2 ^ Lc) +
        2 ^ Round.hcL l 0 * (50 * Round.hcL l 0 + 6 * Round.jcL l 0 +
          16 * Fintype.card (Prog.WN (Round.hcL l 0) (Round.jcL l 0)
            (Round.WW4 (Round.gridExp l) (Round.hcL l) (Round.jcL l) 0)) + 350) +
        6 * 2 ^ Round.hcL l 0 * 2 * wLeaf hl +
        2 * CSF.C_seed * (l + 1) ^ 4 + 28 +
        2 * (2 ^ Lr * 2 ^ Lin) +
        4 * ((CSF.fam l).r 0 + 2) * 2 ^ Lc =
        (leafLevelCost CSF hl).T_loc + 2 * (2 ^ Lr * 2 ^ Lin) +
          (3 * 2 ^ Round.hcL l 0 * (8 * wLeaf hl + 12) + 4 * ((CSF.fam l).r 0 + 2)) * 2 ^ Lc := by
      dsimp only [leafLevelCost]
      ring
    have hLc : (3 * 2 ^ Round.hcL l 0 * (8 * wLeaf hl + 12) + 4 * ((CSF.fam l).r 0 + 2)) * 2 ^ Lc ≤
        4 * (leafLevelCost CSF hl).readTot * 2 ^ Lc := by
      refine Nat.mul_le_mul_right _ ?_
      dsimp only [leafLevelCost]
      have h1 : 3 * 2 ^ Round.hcL l 0 * (8 * wLeaf hl + 12) =
          24 * (2 ^ Round.hcL l 0 * wLeaf hl) + 36 * 2 ^ Round.hcL l 0 := by ring
      have h2 : 4 * (21 * 2 ^ Round.hcL l 0 * (2 * wLeaf hl + 1) + 2 * ((CSF.fam l).r 0 + 2)) =
          168 * (2 ^ Round.hcL l 0 * wLeaf hl) + 84 * 2 ^ Round.hcL l 0 +
            8 * ((CSF.fam l).r 0 + 2) := by ring
      omega
    have hI : 2 * (2 ^ Lr * 2 ^ Lin) ≤ 8 * (leafLevelCost CSF hl).indOps * (2 ^ Lr * 2 ^ Lin) := by
      dsimp only [leafLevelCost]; omega
    rw [hT_exp] at htofN
    omega
  · -- Operation count bound
    clear hscrN htofN
    set X : ℝ := ((2 : ℝ) ^ Lr * (2 : ℝ) ^ Lc) / Real.logb 2 (2 + (2 : ℝ) ^ Lc) * (2 : ℝ) ^ Lin
    set C : ℝ := (2 : ℝ) ^ Lc
    set I : ℝ := (2 : ℝ) ^ Lr * (2 : ℝ) ^ Lin
    set sK : ℝ := (2 ^ Round.hcL l 0 : ℝ)
    set wK : ℝ := (wLeaf hl : ℝ)
    have hC_nn : 0 ≤ C := by positivity
    have hI_nn : 0 ≤ I := by positivity
    have hsK_nn : 0 ≤ sK := by positivity
    have hwK_nn : 0 ≤ wK := Nat.cast_nonneg _
    have hlog_pos : 0 < Real.logb 2 (2 + (2 : ℝ) ^ Lc) :=
      Real.logb_pos (by norm_num) (by linarith [pow_pos (by norm_num : (0 : ℝ) < 2) Lc])
    have hX_nn : 0 ≤ X := by dsimp only [X]; positivity
    have hG_cast : ((leafLevelCost CSF hl).G_loc : ℝ) =
        3 * sK * ((108 * wLeaf hl + 3 * leafInterpG l + 6 : ℕ) : ℝ) +
        sK * (272 * (Round.hcL l 0 : ℝ) + 24 * (Round.jcL l 0 : ℝ) +
          48 * (Fintype.card (Prog.WN (Round.hcL l 0) (Round.jcL l 0)
            (Round.WW4 (Round.gridExp l) (Round.hcL l) (Round.jcL l) 0)) : ℝ) + 1519) +
        18 * sK * (2 : ℝ) * wK +
        2 * (CSF.C_seed : ℝ) * ((l : ℝ) + 1) ^ 4 + 88 := by
      dsimp only [leafLevelCost, sK, wK]
      push_cast
      ring
    have hI_cast : 32 * ((leafLevelCost CSF hl).indOps : ℝ) * I = 32 * I := by
      dsimp only [leafLevelCost]; push_cast; ring
    have hRT_le : 3 * sK * ((834 * (2 * wLeaf hl + 1) : ℕ) : ℝ) * C +
        120 * (2 * ((CSF.fam l).r 0 + 2 : ℕ) : ℝ) * C ≤
        120 * ((leafLevelCost CSF hl).readTot : ℝ) * C := by
      have hdiff : 120 * ((leafLevelCost CSF hl).readTot : ℝ) -
          (3 * sK * ((834 * (2 * wLeaf hl + 1) : ℕ) : ℝ) +
            120 * (2 * ((CSF.fam l).r 0 + 2 : ℕ) : ℝ)) =
          18 * sK * (2 * wK + 1) := by
        dsimp only [leafLevelCost, sK, wK]
        push_cast
        ring
      have hnonneg : 0 ≤ 18 * sK * (2 * wK + 1) := by positivity
      nlinarith
    have hRP_eq : 3 * sK * ((1152 * (2 * wLeaf hl + 1) : ℕ) : ℝ) * X +
        96 * (4 * ((CSF.fam l).r 0 : ℕ) : ℝ) * X =
        96 * ((leafLevelCost CSF hl).readProd : ℝ) * X := by
      dsimp only [leafLevelCost, sK, wK]
      push_cast
      ring
    have hDist :
        3 * sK * (((108 * wLeaf hl + 3 * leafInterpG l + 6 : ℕ) : ℝ) +
          ((834 * (2 * wLeaf hl + 1) : ℕ) : ℝ) * C +
          ((1152 * (2 * wLeaf hl + 1) : ℕ) : ℝ) * X) =
        3 * sK * ((108 * wLeaf hl + 3 * leafInterpG l + 6 : ℕ) : ℝ) +
        3 * sK * ((834 * (2 * wLeaf hl + 1) : ℕ) : ℝ) * C +
        3 * sK * ((1152 * (2 * wLeaf hl + 1) : ℕ) : ℝ) * X := by ring
    change (G_val : ℝ) ≤
      ((leafLevelCost CSF hl).G_loc : ℝ) +
      32 * ((leafLevelCost CSF hl).indOps : ℝ) * I +
      120 * ((leafLevelCost CSF hl).readTot : ℝ) * C +
      96 * ((leafLevelCost CSF hl).readProd : ℝ) * X
    rw [hG_cast, hI_cast, ← hRP_eq]
    have hopN' : (G_val : ℝ) ≤
        3 * sK * (((108 * wLeaf hl + 3 * leafInterpG l + 6 : ℕ) : ℝ) +
          ((834 * (2 * wLeaf hl + 1) : ℕ) : ℝ) * C +
          ((1152 * (2 * wLeaf hl + 1) : ℕ) : ℝ) * X) +
        sK * (272 * (Round.hcL l 0 : ℝ) + 24 * (Round.jcL l 0 : ℝ) +
          48 * (Fintype.card (Prog.WN (Round.hcL l 0) (Round.jcL l 0)
            (Round.WW4 (Round.gridExp l) (Round.hcL l) (Round.jcL l) 0)) : ℝ) + 1519) +
        18 * sK * (2 : ℝ) * wK +
        2 * (CSF.C_seed : ℝ) * ((l : ℝ) + 1) ^ 4 + 88 +
        6 * I +
        120 * (2 * ((CSF.fam l).r 0 + 2 : ℕ) : ℝ) * C +
        96 * (4 * ((CSF.fam l).r 0 : ℕ) : ℝ) * X := by
      simpa only [X, C, I, sK, wK, Nat.cast_ofNat] using hopN
    rw [hDist] at hopN'
    linarith

end NodeBridge

/-- **Height-1 elementary recursive level (`elemLevel_one`)**:
plugs `leafSlotCall` into `nodeAssemble` at height `H = 1` (`h = 0`, depth `j = kk l`), matching
`Round.decU hl 1` with exact record weights
`teleWeights (tauRec SB hl 1) = teleWeights (6 * 2 ^ ff (uu l (kk l)) * wLeaf hl)` and explicit
six-counter cost profile `leafLevelCost CSF hl`. -/
noncomputable def elemLevel_one (CSF : CoherentSeedFam) (SB : ScheduleBanks)
    {l : ℕ} (hl : 4095 ≤ l) :
    ElemLevel CSF SB hl 1 (by omega) (by omega) where
  mat := leafLevelMat CSF SB hl
  cost := leafLevelCost CSF hl
  scrN := leafLevelScrN CSF hl
  build := fun _ _ _ P {_} [_] [_] W => leafLevelBuild CSF SB hl P W
  build_elem := fun _ _ _ P {_} [_] [_] W => by
    unfold leafLevelBuild
    exact nodeAssemble_elem (nodeWiresOfLev CSF SB hl W) P fun τ d =>
      (counts_leafSlotCall (leafCallWiresOfNode CSF hl (nodeWiresOfLev CSF SB hl W) τ d)
        P (colAtSlot l 0 τ)).1
  build_bounds := fun _ _ _ P {_} [_] [_] W => leafLevelBuild_bounds CSF SB hl P W
  build_records := fun _ _ _ P {_} [_] [_] W {_} [_] [_] E hE => by
    unfold leafLevelBuild
    let NW := nodeWiresOfLev CSF SB hl W
    have hrec := records_nodeAssemble NW P (leafSlotQ CSF hl P)
      (fun τ d => leafSlotCall_ofNode_spec CSF hl NW P τ d) E
      (fun z k hzk => nodeWiresOfLev_good CSF SB hl W (hE z k hzk))
    rw [pendAll_nodeWiresOfLev CSF SB hl W P, ← tauRec_one_eq_hcL SB hl] at hrec
    exact hrec

@[simp] lemma elemLevel_one_cost (CSF : CoherentSeedFam) (SB : ScheduleBanks)
    {l : ℕ} (hl : 4095 ≤ l) :
    (elemLevel_one CSF SB hl).cost = leafLevelCost CSF hl := rfl

@[simp] lemma elemLevel_one_mat (CSF : CoherentSeedFam) (SB : ScheduleBanks)
    {l : ℕ} (hl : 4095 ≤ l) :
    (elemLevel_one CSF SB hl).mat = leafLevelMat CSF SB hl := rfl

@[simp] lemma elemLevel_one_scrN (CSF : CoherentSeedFam) (SB : ScheduleBanks)
    {l : ℕ} (hl : 4095 ≤ l) :
    (elemLevel_one CSF SB hl).scrN = leafLevelScrN CSF hl := rfl

lemma tL_le_leafInterpG (l : ℕ) :
    Micro.tL (Depth.bexp l) (Round.gridExp l) (Round.KL l) ≤ leafInterpG l := by
  have h := (Micro.counts_leafCircB (Depth.bexp l) (Round.gridExp l) (Round.KL l)).2.2
  unfold leafInterpG
  omega

end HeightOneLevel

end Prop21

end Graded
