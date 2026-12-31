import GradedSynthesis.Closures.BitMachine.Select.DfsLin
import GradedSynthesis.Closures.BitMachine.Select.ExtRead
import GradedSynthesis.Closures.BitMachine.Select.RootGrid
import GradedSynthesis.Closures.BitMachine.Select.Weights
import GradedSynthesis.Closures.BitMachine.Select.SwapPend
import GradedSynthesis.Closures.BitMachine.Select.WalshWrap
import GradedSynthesis.Closures.BitMachine.Select.BankChoice
import GradedSynthesis.Closures.BitMachine.Select.AreaBound
import GradedSynthesis.Closures.BitMachine.Select.WorkBounds
import GradedSynthesis.Closures.BitMachine.Select.Asymptotics
import GradedSynthesis.Closures.BitMachine.Select.TsSwap
import GradedSynthesis.Closures.BitMachine.Select.ColPrep
import GradedSynthesis.Closures.BitMachine.Select.ColourCore
import GradedSynthesis.Closures.BitMachine.Select.ElemLevel
import GradedSynthesis.Closures.BitMachine.Select.NodeAssemble
import GradedSynthesis.Closures.BitMachine.Select.LeafLevel
import GradedSynthesis.Closures.BitMachine.Select.PackedCall
import GradedSynthesis.Closures.BitMachine.Select.PackedLevel
import GradedSynthesis.Closures.BitMachine.Select.RootSelect
import GradedSynthesis.Closures.BitMachine.Compiler.PolyWalsh
import GradedSynthesis.Closures.BitMachine.Compiler.PolyWalshSel
import GradedSynthesis.Closures.BitMachine.Compiler.CircuitDesc
import GradedSynthesis.Closures.BitMachine.Compiler.CanonLayout
import GradedSynthesis.Closures.BitMachine.Compiler.CompiledSelectIface
import GradedSynthesis.Closures.BitMachine.BankDet.DistGraphMath
import GradedSynthesis.Closures.BitMachine.BankDet.BinRouteCirc
import GradedSynthesis.Closures.BitMachine.BankDet.BenesMach
import GradedSynthesis.Bank.Benes
import GradedSynthesis.Bank.Route
import GradedSynthesis.Bank.Batch
import GradedSynthesis.Bank.Fallback
import GradedSynthesis.Supply.Packed
import GradedSynthesis.Supply.SlotsAll
import GradedSynthesis.Lookup.Xor
import GradedSynthesis.Lookup.SelLeaf
import GradedSynthesis.Micro.LeafCirc

/-!
# Canonical Computable Selection Circuit Descriptions (`rootSelectDesc`)

Constructs the canonical, serialization-friendly `CircuitDesc` mirror `rootSelectDesc` of the
Proposition 3.1 selection circuit on `CompileV3.finUnitC`, eliminating all noncomputable
enumeration and choice dependencies (`Fintype.equivFinOfCardEq`, `Fintype.equivOfCardEq`,
`Finset.toList`, `Classical.choose`) from the emitted circuit description and its wire numbering
`selWireIdx`, while reusing the selection semantics and the global-mode bounds (43)–(44) for `2^L` programs under `Graded.CompileV3.rootSelectDesc_spec`.

Sections:
0. Shared public precomputed data types (`PublicLevelData`, `PublicLevelData.Valid`), linear wire
   index map `selWireIdx`, and computable interface/work equivalences (`eWW4C`, `eWorkComp`,
   `eIfaceComp`).
1. Bridge 1: Computable schedule width parameters (`alKC`, `ahKC`, `wLeafC`, `bankRC`, `bankKC`,
   `wDepthC`, `wLevHC`) and exact equality lemmas to `Prop21.{alK, ahK, wLeaf, wDepth, wLevH}`.
2. Bridge 2: Canonical computable-layout Walsh seed family `polyWalshCoherentSeedFamC` using
   `CompileV3.polyWalshFamC` and `CompileV3.eWC`.
3. Bridge 3: Commuting-block permutation lemma `listOp_flatMap_perm`, computable Beneš network
   `netComp`, computable `BProg.copyOutOf` / `BProg.compileOf`, and computable leaf interpreter
   `leafCircBComp`.
-/

open Matrix
open Graded.BitWhile

set_option linter.unusedSectionVars false
set_option synthInstance.maxSize 16384

namespace Graded.CompileV3

/-! ## Section 0: Computable Layout and Work-Wire Equivalences -/

section SharedTypes

/-! ### Computable work-wire types (`WW4C`, `WWLC`), `eWorkC'`, `eIfaceC'`, `toConcWork` -/

/-- Pure computable work-wire type using `gridExpC q` instead of noncomputable `Round.gridExp q`. -/
abbrev WW4C (q k : ℕ) : Type := Round.WW4 (gridExpC q) (Round.hcL q) (Round.jcL q) k

/-- Pure computable top-level work-wire type at qubit count `q`. -/
abbrev WWLC (q : ℕ) : Type := WW4C q (Depth.kk q + 1)

/-- Pure computable bijection `WWLC l ≃ Fin (concWorkC l)`. -/
def eWorkC' {l : ℕ} (hl : 4095 ≤ l) : WWLC l ≃ Fin (concWorkC l) :=
  (eWW4 (gridExpC l) (Round.hcL l) (Round.jcL l) (Depth.kk l + 1)).trans
    (finCongr (by simp [concWorkC, hl]))

/-- Pure computable interface bijection `WWLC l ⊕ Round.DWL l ≃ Fin l ⊕ Fin (concWorkC l)`. -/
def eIfaceC' {l : ℕ} (hl : 4095 ≤ l) :
    WWLC l ⊕ Round.DWL l ≃ Fin l ⊕ Fin (concWorkC l) :=
  (Equiv.sumComm _ _).trans (Equiv.sumCongr (eDataC hl) (eWorkC' hl))

/-- Pure computable index cast from `Fin (concWorkC l)` to `Fin (Round.concWork l)` (never
evaluates `Round.concWork l` at runtime). -/
def toConcWork (l : ℕ) (i : Fin (concWorkC l)) : Fin (Round.concWork l) :=
  ⟨i.1, (concWorkC_eq l) ▸ i.2⟩

lemma toConcWork_injective (l : ℕ) : Function.Injective (toConcWork l) := by
  intro a b h
  exact Fin.ext (congrArg (Fin.val : Fin (Round.concWork l) → ℕ) h)

/-- Proof-level transport between `WW4C l k` and `Round.WW4 (Round.gridExp l) ... k`. -/
noncomputable def eWW4Cast (l k : ℕ) :
    WW4C l k ≃ Round.WW4 (Round.gridExp l) (Round.hcL l) (Round.jcL l) k :=
  Equiv.cast (by rw [WW4C, gridExpC_eq l])

lemma toConcWork_eWorkC' {l : ℕ} (hl : 4095 ≤ l) (w : WWLC l) :
    toConcWork l (eWorkC' hl w) = eWorkC hl (eWW4Cast l (Depth.kk l + 1) w) := by
  have h1 : ww4Card (gridExpC l) (Round.hcL l) (Round.jcL l) (Depth.kk l + 1) = concWorkC l := by
    simp [concWorkC, hl]
  have h2 : ww4Card (Round.gridExp l) (Round.hcL l) (Round.jcL l) (Depth.kk l + 1) =
      Round.concWork l := by
    rw [← gridExpC_eq l, ← concWorkC_eq l]
    simp [concWorkC, hl]
  have key : ∀ (m₁ m₂ : ℕ) (hm : m₁ = m₂)
      (hc₁ : ww4Card m₁ (Round.hcL l) (Round.jcL l) (Depth.kk l + 1) = concWorkC l)
      (hc₂ : ww4Card m₂ (Round.hcL l) (Round.jcL l) (Depth.kk l + 1) = Round.concWork l)
      (w : Round.WW4 m₁ (Round.hcL l) (Round.jcL l) (Depth.kk l + 1)),
      toConcWork l ((finCongr hc₁) (eWW4 m₁ (Round.hcL l) (Round.jcL l) (Depth.kk l + 1) w)) =
        (finCongr hc₂) (eWW4 m₂ (Round.hcL l) (Round.jcL l) (Depth.kk l + 1)
          (Equiv.cast (by rw [hm]) w)) := by
    rintro m _ rfl hc₁ hc₂ w
    apply Fin.ext
    simp [toConcWork, finCongr]
  exact key (gridExpC l) (Round.gridExp l) (gridExpC_eq l) h1 h2 w

lemma sumMap_toConcWork_eIfaceC' {l : ℕ} (hl : 4095 ≤ l) (x : WWLC l ⊕ Round.DWL l) :
    Sum.map id (toConcWork l) (eIfaceC' hl x) =
      eIfaceC hl (Sum.map (eWW4Cast l (Depth.kk l + 1)) id x) := by
  rcases x with w | d
  · exact congrArg Sum.inr (toConcWork_eWorkC' hl w)
  · rfl

/-- Computable seed length at height `h` for `polyWalshFamC q`. -/
abbrev rSeedC (q h : ℕ) : ℕ :=
  Walsh.seedLen (8 * Round.tW q) (2 * Round.tW q) (Round.uB q h + Round.bB q h)

lemma rSeedC_eq {q : ℕ} (hq : 4095 ≤ q) (h : ℕ) :
    rSeedC q h = (polyWalshFamC q).r h :=
  (polyWalshFamC_r hq h).symm

/-- Computable scratch size of the coherent Walsh seed word circuit at height `h`. -/
abbrev tSeedC (q h : ℕ) : ℕ :=
  (6 * Round.tW q + 1) * (Round.uB q h + Round.bB q h) + 2

/-- Computable temporary wire count of `Micro.leafCircB` for arbitrary `(bexp, m, K)`. -/
def tLComp (bexp m K : ℕ) : ℕ :=
  Micro.nD bexp m K + (2 * bexp + 3) + Micro.nF bexp + 3

lemma tLComp_eq (bexp m K : ℕ) : tLComp bexp m K = Micro.tL bexp m K :=
  (Micro.tL_eq bexp m K).symm

/-- Computable temporary wire count of `Micro.leafCircB` at qubit count `q`. -/
def tLC (q : ℕ) : ℕ := tLComp (Depth.bexp q) (gridExpC q) (Round.KL q)

lemma tLC_eq (q : ℕ) :
    tLC q = Micro.tL (Depth.bexp q) (Round.gridExp q) (Round.KL q) := by
  rw [tLC, gridExpC_eq q, tLComp_eq]

/-- Computable cardinality of `Prog.WN h j CW` given `nCW = Fintype.card CW`. -/
def wnCard (h j nCW : ℕ) : ℕ := 2 + (1 + ((h + j) + nCW))

/-- Computable cardinality of `Prog.WN (hcL q h) (jcL q h) (WW4C q h)`. -/
def wnCardC (q h : ℕ) : ℕ :=
  wnCard (Round.hcL q h) (Round.jcL q h) (ww4Card (gridExpC q) (Round.hcL q) (Round.jcL q) h)

lemma wnCard_eq {CW : Type} [Fintype CW] {h j nCW : ℕ} (hCW : Fintype.card CW = nCW) :
    Fintype.card (Prog.WN h j CW) = wnCard h j nCW := by
  simp only [Prog.WN, Prog.WQ, Prog.FW, Fintype.card_sum, Fintype.card_fin, Fintype.card_unit,
    hCW, wnCard]

lemma wnCardC_eq (q h : ℕ) :
    wnCardC q h =
      Fintype.card (Prog.WN (Round.hcL q h) (Round.jcL q h)
        (Round.WW4 (Round.gridExp q) (Round.hcL q) (Round.jcL q) h)) := by
  rw [wnCardC, gridExpC_eq q,
    ← wnCard_eq (card_WW4_eq_ww4Card (Round.gridExp q) (Round.hcL q) (Round.jcL q) h)]

lemma wnCardC_eq_WW4C (q h : ℕ) :
    wnCardC q h = Fintype.card (Prog.WN (Round.hcL q h) (Round.jcL q h) (WW4C q h)) := by
  rw [wnCardC, ← wnCard_eq (card_WW4_eq_ww4Card (gridExpC q) (Round.hcL q) (Round.jcL q) h)]

end SharedTypes

/-! ## Section 1 (Bridge 1): Computable Schedule Width Parameters -/

section Bridge1

/-- Computable search for the least `a ≤ n` with `2 ^ n ≤ 2 * K * 4 ^ a` (starting at `cur`). -/
def alKSearch (n K : ℕ) : ℕ → ℕ → ℕ
  | 0, cur => cur
  | fuel + 1, cur =>
      if 2 ^ n ≤ 2 * K * 4 ^ cur then cur else alKSearch n K fuel (cur + 1)

private lemma alKSearch_spec (n K : ℕ) :
    ∀ (fuel cur : ℕ),
      (∃ a, cur ≤ a ∧ a ≤ cur + fuel ∧ 2 ^ n ≤ 2 * K * 4 ^ a) →
      (∀ a' < cur, 2 * K * 4 ^ a' < 2 ^ n) →
      let r := alKSearch n K fuel cur
      r ≤ cur + fuel ∧
      2 ^ n ≤ 2 * K * 4 ^ r ∧
      (∀ a' < r, 2 * K * 4 ^ a' < 2 ^ n)
  | 0, cur, hex, hlt => by
      obtain ⟨a, hle1, hle2, ha⟩ := hex
      have haeq : a = cur := by omega
      subst haeq
      exact ⟨le_rfl, ha, hlt⟩
  | fuel + 1, cur, hex, hlt => by
      dsimp only [alKSearch]
      split_ifs with hcur
      · exact ⟨by omega, hcur, hlt⟩
      · have hnext : ∃ a, cur + 1 ≤ a ∧ a ≤ (cur + 1) + fuel ∧ 2 ^ n ≤ 2 * K * 4 ^ a := by
          obtain ⟨a, hle1, hle2, ha⟩ := hex
          have hne : a ≠ cur := fun heq => hcur (heq ▸ ha)
          exact ⟨a, by omega, by omega, ha⟩
        have hlt' : ∀ a' < cur + 1, 2 * K * 4 ^ a' < 2 ^ n := by
          intro a' ha'
          rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ ha') with h | rfl
          · exact hlt a' h
          · omega
        have hrec := alKSearch_spec n K fuel (cur + 1) hnext hlt'
        exact ⟨by omega, hrec.2.1, hrec.2.2⟩

/-- Pure computable low-address bit count at depth `kk q` (least `a ≤ MkExp q` with
`2 ^ MkExp q ≤ 2 * KL q * 4 ^ a`). -/
def alKC (q : ℕ) : ℕ := alKSearch (Round.MkExp q) (Round.KL q) (Round.MkExp q) 0

/-- Pure computable high-address bit count `MkExp q - alKC q`. -/
def ahKC (q : ℕ) : ℕ := Round.MkExp q - alKC q

/-- Pure computable leaf lookup width `wd (ahKC q) (alKC q) (KL q)`. -/
def wLeafC (q : ℕ) : ℕ := LeafCall.wd (ahKC q) (alKC q) (Round.KL q)

theorem alKC_eq_alK {q : ℕ} (hq : 4095 ≤ q) : alKC q = Prop21.alK hq := by
  have hex : ∃ a, 0 ≤ a ∧ a ≤ 0 + Round.MkExp q ∧
      2 ^ Round.MkExp q ≤ 2 * Round.KL q * 4 ^ a :=
    ⟨Prop21.alK hq, Nat.zero_le _, by simpa using Prop21.alK_le_Mk hq, (Prop21.leafSplit hq).2.2.1⟩
  have hspec := alKSearch_spec (Round.MkExp q) (Round.KL q) (Round.MkExp q) 0 hex
    (fun a' ha' => absurd ha' (Nat.not_lt_zero a'))
  have hminK : ∀ a' < Prop21.alK hq, 2 * Round.KL q * 4 ^ a' < 2 ^ Round.MkExp q :=
    (Prop21.leafSplit hq).2.2.2.1
  have hsatK : 2 ^ Round.MkExp q ≤ 2 * Round.KL q * 4 ^ Prop21.alK hq :=
    (Prop21.leafSplit hq).2.2.1
  change alKSearch (Round.MkExp q) (Round.KL q) (Round.MkExp q) 0 = Prop21.alK hq
  rcases lt_trichotomy (alKSearch (Round.MkExp q) (Round.KL q) (Round.MkExp q) 0) (Prop21.alK hq) with
    hlt | heq | hgt
  · have := hminK _ hlt
    omega
  · exact heq
  · have := hspec.2.2 _ hgt
    omega

theorem ahKC_eq_ahK {q : ℕ} (hq : 4095 ≤ q) : ahKC q = Prop21.ahK hq := by
  unfold ahKC Prop21.ahK
  rw [alKC_eq_alK hq]

theorem wLeafC_eq_wLeaf {q : ℕ} (hq : 4095 ≤ q) : wLeafC q = Prop21.wLeaf hq := by
  unfold wLeafC Prop21.wLeaf
  rw [ahKC_eq_ahK hq, alKC_eq_alK hq]

lemma alKC_le_Mk {q : ℕ} (hq : 4095 ≤ q) : alKC q ≤ Round.MkExp q := by
  rw [alKC_eq_alK hq]; exact Prop21.alK_le_Mk hq

lemma ahKC_add_alKC {q : ℕ} (hq : 4095 ≤ q) : ahKC q + alKC q = Round.MkExp q := by
  rw [ahKC_eq_ahK hq, alKC_eq_alK hq]; exact Prop21.ahK_add_alK hq

lemma wLeafC_pos (q : ℕ) : 0 < wLeafC q :=
  lt_of_lt_of_le (by positivity) (le_max_left _ _)

/-- Pure computable deterministic bank width `Rb` at depth `j` for `detScheduleBanks`. -/
def bankRC (q j : ℕ) : ℕ :=
  if U0_det ≤ Depth.uu q j then
    BankDet.chooseR (BankDet.gammaDen (1 / 1000 : ℚ)) (Prop21.Mgrp q j) (Prop21.hEv q j)
  else
    detFallbackS q j * Prop21.hEv q j

/-- Pure computable deterministic routing bit count `rt.k` at depth `j` for `detScheduleBanks`. -/
def bankKC (q j : ℕ) : ℕ :=
  if U0_det ≤ Depth.uu q j then
    BankDet.chooseK (BankDet.xiNum (1 / 1000 : ℚ)) (BankDet.xiDen (1 / 1000 : ℚ))
      (BankDet.chooseR (BankDet.gammaDen (1 / 1000 : ℚ)) (Prop21.Mgrp q j) (Prop21.hEv q j))
  else
    Nat.log 2 (Prop21.hEv q j) + 1

theorem bankRC_def (q j : ℕ) :
    bankRC q j =
      if U0_det ≤ Depth.uu q j then
        BankDet.chooseR (BankDet.gammaDen (1 / 1000 : ℚ)) (Prop21.Mgrp q j) (Prop21.hEv q j)
      else
        detFallbackS q j * Prop21.hEv q j := rfl

theorem bankKC_def (q j : ℕ) :
    bankKC q j =
      if U0_det ≤ Depth.uu q j then
        BankDet.chooseK (BankDet.xiNum (1 / 1000 : ℚ)) (BankDet.xiDen (1 / 1000 : ℚ))
          (BankDet.chooseR (BankDet.gammaDen (1 / 1000 : ℚ)) (Prop21.Mgrp q j) (Prop21.hEv q j))
      else
        Nat.log 2 (Prop21.hEv q j) + 1 := rfl

theorem bankRC_eq_Rb {q : ℕ} (hq : 4095 ≤ q) (j : ℕ) (hj : j < Depth.kk q) :
    bankRC q j = (detScheduleBanks.bank hq j hj).Rb := by
  rw [bankRC_def]
  split_ifs with hu
  · exact (detScheduleBanks_Rb_of_ge hq j hj hu).symm
  · exact (detScheduleBanks_Rb_of_lt hq j hj (not_le.1 hu)).symm

theorem bankKC_eq_k {q : ℕ} (hq : 4095 ≤ q) (j : ℕ) (hj : j < Depth.kk q) :
    bankKC q j = (detScheduleBanks.bank hq j hj).rt.k := by
  rw [bankKC_def]
  split_ifs with hu
  · exact (detScheduleBanks_rt_k_of_ge hq j hj hu).symm
  · rw [detScheduleBanks_bank_of_lt hq j hj (not_le.1 hu)]
    rfl

attribute [irreducible] bankRC bankKC

/-- Auxiliary computable pending-state width recursion indexed by `m = kk q - j`. -/
def wDepthAuxC (q : ℕ) : ℕ → ℕ
  | 0 => wLeafC q
  | m + 1 =>
      if m < Depth.kk q then
        bankRC q (Depth.kk q - (m + 1)) * wDepthAuxC q m
      else
        wLeafC q

/-- Pure computable pending-state width at depth `j` matching `Prop21.wDepth detBankBundle hq j`. -/
def wDepthC (q : ℕ) (_hq : 4095 ≤ q) (j : ℕ) : ℕ :=
  wDepthAuxC q (Depth.kk q - j)

/-- Pure computable height-indexed pending-state width `wLevHC q H`. -/
def wLevHC (q H : ℕ) : ℕ :=
  wDepthAuxC q (Depth.kk q - (Depth.kk q + 1 - H))

lemma wDepthAuxC_eq {q : ℕ} (hq : 4095 ≤ q) :
    ∀ m : ℕ, wDepthAuxC q m = Prop21.wDepthAux detBankBundle hq m
  | 0 => wLeafC_eq_wLeaf hq
  | m + 1 => by
      simp only [wDepthAuxC, Prop21.wDepthAux]
      split_ifs with hm
      · rw [bankRC_eq_Rb hq (Depth.kk q - (m + 1)) (by omega), wDepthAuxC_eq hq m]
        rfl
      · exact wLeafC_eq_wLeaf hq

theorem wDepthC_eq_wDepth {q : ℕ} (hq : 4095 ≤ q) (j : ℕ) :
    wDepthC q hq j = Prop21.wDepth detBankBundle hq j :=
  wDepthAuxC_eq hq (Depth.kk q - j)

theorem wLevHC_eq_wLevH {q : ℕ} (hq : 4095 ≤ q) (H : ℕ) :
    wLevHC q H = Prop21.wLevH detScheduleBanks.bank hq H :=
  wDepthAuxC_eq hq _

lemma wLevHC_one (q : ℕ) : wLevHC q 1 = wLeafC q := by
  simp [wLevHC, wDepthAuxC]

lemma wLevHC_succ {q H : ℕ} (hH1 : 1 ≤ H) (hH : H ≤ Depth.kk q) :
    wLevHC q (H + 1) = bankRC q (Depth.kk q - H) * wLevHC q H := by
  have h1 : Depth.kk q - (Depth.kk q + 1 - (H + 1)) = (H - 1) + 1 := by omega
  have h2 : Depth.kk q - (Depth.kk q + 1 - H) = H - 1 := by omega
  have h3 : Depth.kk q - ((H - 1) + 1) = Depth.kk q - H := by omega
  have h4 : H - 1 < Depth.kk q := by omega
  unfold wLevHC
  rw [h1, h2, wDepthAuxC, if_pos h4, h3]

lemma wLevHC_pos {q : ℕ} (hq : 4095 ≤ q) (H : ℕ) : 0 < wLevHC q H := by
  rw [wLevHC_eq_wLevH hq H]
  exact Prop21.wDepth_pos detScheduleBanks.bank hq _

/-- Computable height-indexed triple count matching `Prop21.nTrH`. -/
def nTrHC (q H : ℕ) : ℕ := Prop21.nTrDepth q (Depth.kk q + 1 - H)

lemma nTrHC_eq {q : ℕ} (hq : 4095 ≤ q) (H : ℕ) : nTrHC q H = Prop21.nTrH hq H := rfl

/-- Computable height-1 reduced-address split bijection matching `Prop21.eLeafAddr`. -/
def eLeafAddrC {q : ℕ} (hq : 4095 ≤ q) :
    (Prog.FW (Round.hcL q 0) (Round.jcL q 0) ⊕ Fin (Round.jcL q 0)) ≃
      Fin (ahKC q) ⊕ Fin (alKC q) :=
  ((Equiv.sumCongr finSumFinEquiv (Equiv.refl (Fin (Round.jcL q 0)))).trans
    finSumFinEquiv).trans <|
    (finCongr (by
      have h1 := Prop21.hcL_zero_add_two_jcL_zero hq
      have h2 := ahKC_add_alKC hq
      omega)).trans finSumFinEquiv.symm

lemma eLeafAddrC_eq {q : ℕ} (hq : 4095 ≤ q) :
    eLeafAddrC hq =
      (Prop21.eLeafAddr hq).trans
        (Equiv.sumCongr (finCongr (ahKC_eq_ahK hq).symm) (finCongr (alKC_eq_alK hq).symm)) := by
  ext x
  have h1 : ahKC q = Prop21.ahK hq := ahKC_eq_ahK hq
  have h2 : alKC q = Prop21.alK hq := alKC_eq_alK hq
  have key : ∀ (a₁ a₂ b₁ b₂ : ℕ) (ha : a₁ = a₂) (hb : b₁ = b₂)
      (hsum1 : (Round.hcL q 0 + Round.jcL q 0) + Round.jcL q 0 = a₁ + b₁)
      (hsum2 : (Round.hcL q 0 + Round.jcL q 0) + Round.jcL q 0 = a₂ + b₂)
      (y : Fin ((Round.hcL q 0 + Round.jcL q 0) + Round.jcL q 0)),
      (finSumFinEquiv.symm (finCongr hsum1 y) : Fin a₁ ⊕ Fin b₁) =
        Equiv.sumCongr (finCongr ha.symm) (finCongr hb.symm)
          (finSumFinEquiv.symm (finCongr hsum2 y)) := by
    rintro a _ b _ rfl rfl hsum1 hsum2 y
    cases finSumFinEquiv.symm (finCongr hsum2 y) <;> simp [finCongr]
  exact key _ _ _ _ h1 h2 _ _ _

end Bridge1

/-! ## Section 3 (Bridge 2): `polyWalshCoherentSeedFamC` -/

section Bridge2

/-- Standalone pure computable gate list for the canonical-layout Walsh basis word at height `h`
on `Fin 2 ⊕ (Fin (rSeedC q h) ⊕ DW ... (h + 1)) ⊕ Fin (tSeedC q h)`. -/
def polyWalshGatesC (q : ℕ) (hq : 4095 ≤ q) (h : ℕ) (hh : h < Depth.kk q + 1) :
    List (Gate ((Fin 2 ⊕ (Fin (rSeedC q h) ⊕
        Prog.DW (Depth.bexp q) (Round.hcL q) (Round.jcL q) (h + 1))) ⊕ Fin (tSeedC q h))) :=
  let eP : Walsh.WG.Pw (Round.uB q h) (Round.bB q h) (Round.tW q) ≃
      (Fin 2 ⊕ (Fin (rSeedC q h) ⊕
        Prog.DW (Depth.bexp q) (Round.hcL q) (Round.jcL q) (h + 1))) :=
    Equiv.sumCongr (Equiv.refl (Fin 2)) (Equiv.sumCongr (Equiv.refl _) (eWC hq hh.le))
  (polyFullWFin (Round.uB q h) (Round.bB q h) (Round.tW q) (Round.qW_ne_zero hq hh)).map
    (Gate.map (Sum.map eP id))

private lemma liftOp_sumMap_cleanEmb' {P P' T T' : Type} [Fintype P] [DecidableEq P]
    [Fintype P'] [DecidableEq P'] [Fintype T] [DecidableEq T] [Fintype T'] [DecidableEq T']
    (eP : P ≃ P') (eT : T ≃ T') {R : Op (P ⊕ T)} {V : Op P}
    (hR : R * cleanEmb P T = cleanEmb P T * V) :
    liftOp (Sum.map eP eT) R * cleanEmb P' T' = cleanEmb P' T' * liftOp eP V := by
  have hw : WireCompat (Sum.map eP eT) (Sum.inl : P → P ⊕ T) (Sum.inl : P' → P' ⊕ T') eP :=
    { inj_f := Sum.map_injective.2 ⟨eP.injective, eT.injective⟩
      inj_i₁ := Sum.inl_injective
      inj_i₂ := Sum.inl_injective
      inj_h := eP.injective
      comm := fun _ => rfl
      temp := by
        rintro (p | t) hp
        · exact absurd ⟨p, rfl⟩ hp
        · rintro ⟨p', hp'⟩; cases hp' }
  rw [cleanEmb_eq] at hR ⊢
  exact liftOp_mul_bemb_of_compat hw hR

private lemma liftOp_modeSelect_equiv' {r r' : ℕ} {D D' : Type} [Fintype D] [DecidableEq D]
    [Fintype D'] [DecidableEq D'] (eR : Fin r ≃ Fin r') (eD : D ≃ D')
    (W : Bits (Fin r) → Op D) :
    liftOp (Equiv.sumCongr (Equiv.refl (Fin 2)) (Equiv.sumCongr eR eD)) (modeSelect W) =
      modeSelect (fun s : Bits (Fin r') => liftOp eD (W (s ∘ eR))) := by
  let e : (Fin 2 ⊕ (Fin r ⊕ D)) ≃ (Fin 2 ⊕ (Fin r' ⊕ D')) :=
    Equiv.sumCongr (Equiv.refl (Fin 2)) (Equiv.sumCongr eR eD)
  rw [Walsh.modeSelect_eq_msBlk, Walsh.modeSelect_eq_msBlk]
  ext z z'
  rw [liftOp_apply e.injective,
    if_pos (show AgreeOff e z z' from fun v hv => absurd ⟨e.symm v, e.apply_symm_apply v⟩ hv)]
  rw [Walsh.msBlk_apply, Walsh.msBlk_apply]
  have h1 : ((z ∘ e) ∘ Sum.inl = (z' ∘ e) ∘ Sum.inl) ↔ (z ∘ Sum.inl = z' ∘ Sum.inl) := Iff.rfl
  have h2 : (((z ∘ e) ∘ Sum.inr) ∘ Sum.inl = ((z' ∘ e) ∘ Sum.inr) ∘ Sum.inl) ↔
      ((z ∘ Sum.inr) ∘ Sum.inl = (z' ∘ Sum.inr) ∘ Sum.inl) := by
    constructor
    · intro h
      funext i
      have hi := congrFun h (eR.symm i)
      simpa [e] using hi
    · intro h
      funext i
      exact congrFun h (eR i)
  by_cases hc : z ∘ Sum.inl = z' ∘ Sum.inl ∧ (z ∘ Sum.inr) ∘ Sum.inl = (z' ∘ Sum.inr) ∘ Sum.inl
  · rw [if_pos ⟨h1.2 hc.1, h2.2 hc.2⟩, if_pos hc]
    show modeOp (W (((z ∘ e) ∘ Sum.inr) ∘ Sum.inl)) ((z ∘ e) ∘ Sum.inl)
        (((z ∘ e) ∘ Sum.inr) ∘ Sum.inr) (((z' ∘ e) ∘ Sum.inr) ∘ Sum.inr) =
      modeOp (liftOp eD (W (((z ∘ Sum.inr) ∘ Sum.inl) ∘ eR))) (z ∘ Sum.inl)
        ((z ∘ Sum.inr) ∘ Sum.inr) ((z' ∘ Sum.inr) ∘ Sum.inr)
    have hμ : (z ∘ e) ∘ Sum.inl = z ∘ Sum.inl := rfl
    have hs : ((z ∘ e) ∘ Sum.inr) ∘ Sum.inl = ((z ∘ Sum.inr) ∘ Sum.inl) ∘ eR := rfl
    have hd : ((z ∘ e) ∘ Sum.inr) ∘ Sum.inr = ((z ∘ Sum.inr) ∘ Sum.inr) ∘ eD := rfl
    have hd' : ((z' ∘ e) ∘ Sum.inr) ∘ Sum.inr = ((z' ∘ Sum.inr) ∘ Sum.inr) ∘ eD := rfl
    rw [hμ, hs, hd, hd']
    unfold modeOp
    split_ifs
    · rw [liftOp_apply eD.injective,
        if_pos (show AgreeOff eD _ _ from fun v hv => absurd ⟨eD.symm v, eD.apply_symm_apply v⟩ hv)]
    · rw [← liftOp_conjTranspose eD.injective, liftOp_apply eD.injective,
        if_pos (show AgreeOff eD _ _ from fun v hv => absurd ⟨eD.symm v, eD.apply_symm_apply v⟩ hv)]
    · rw [Matrix.one_apply, Matrix.one_apply]
      have hiff : ((z ∘ Sum.inr) ∘ Sum.inr) ∘ eD = ((z' ∘ Sum.inr) ∘ Sum.inr) ∘ eD ↔
          (z ∘ Sum.inr) ∘ Sum.inr = (z' ∘ Sum.inr) ∘ Sum.inr := by
        constructor
        · intro h; funext d; simpa using congrFun h (eD.symm d)
        · intro h; rw [h]
      simp only [hiff]
  · rw [if_neg (fun h => hc ⟨h1.1 h.1, h2.1 h.2⟩), if_neg hc]

private lemma polyWalshFamC_V_eq {q : ℕ} (hq : 4095 ≤ q) {h : ℕ} (hh : h < Depth.kk q + 1)
    (s : Bits (Fin ((polyWalshFamC q).r h))) :
    (polyWalshFamC q).V h s =
      liftOp (eWC hq hh.le)
        (CompilerMath.polyWalshUB (Round.uB q h) (Round.bB q h) (Round.qW_ne_zero hq hh)
          (Round.tW q)
          (s ∘ finCongr (congrArg (fun F : Round.SeedFamily q => F.r h)
            (polyWalshFamC_eq hq).symm))) := by
  have key : ∀ (F : Round.SeedFamily q) (hF : F = polyWalshFamilyC hq) (s : Bits (Fin (F.r h))),
      F.V h s =
        liftOp (eWC hq hh.le)
          (CompilerMath.polyWalshUB (Round.uB q h) (Round.bB q h) (Round.qW_ne_zero hq hh)
            (Round.tW q)
            (s ∘ finCongr (congrArg (fun G : Round.SeedFamily q => G.r h) hF.symm))) := by
    intro F hF
    subst hF
    intro s
    simp only [polyWalshFamilyC, dif_pos hh]
    rfl
  exact key (polyWalshFamC q) (polyWalshFamC_eq hq) s

lemma polyWalshGatesC_elem {q : ℕ} (hq : 4095 ≤ q) (h : ℕ) (hh : h < Depth.kk q + 1) :
    ∀ g ∈ polyWalshGatesC q hq h hh, g.Elem := by
  intro g hg
  simp only [polyWalshGatesC, List.mem_map] at hg
  obtain ⟨g₀, hg₀, rfl⟩ := hg
  have heP : Function.Injective (Equiv.sumCongr (Equiv.refl (Fin 2))
      (Equiv.sumCongr (Equiv.refl (Fin (rSeedC q h))) (eWC hq hh.le))) := Equiv.injective _
  exact (polyFullWFin_elem _ _ _ _ g₀ hg₀).map (Sum.map_injective.2 ⟨heP, Function.injective_id⟩)

lemma length_polyWalshGatesC_le {q : ℕ} (hq : 4095 ≤ q) (h : ℕ) (hh : h < Depth.kk q + 1) :
    (polyWalshGatesC q hq h hh).length ≤ 4096 * (q + 1) ^ 4 := by
  have hq' : Round.uB q h + Round.bB q h ≤ q + 1 := by
    have := (Round.bal_conds hq hh).2.2; omega
  unfold polyWalshGatesC
  rw [List.length_map]
  refine (length_polyFullWFin_le _ _ _ _).trans ?_
  unfold Round.tW
  exact Round.coherent_ops_le (by omega) hq'

lemma listOp_polyWalshGatesC_mul {q : ℕ} (hq : 4095 ≤ q) (h : ℕ) (hh : h < Depth.kk q + 1) :
    Circ.listOp (polyWalshGatesC q hq h hh) *
        cleanEmb (Fin 2 ⊕ (Fin (rSeedC q h) ⊕
          Prog.DW (Depth.bexp q) (Round.hcL q) (Round.jcL q) (h + 1))) (Fin (tSeedC q h)) =
      cleanEmb (Fin 2 ⊕ (Fin (rSeedC q h) ⊕
          Prog.DW (Depth.bexp q) (Round.hcL q) (Round.jcL q) (h + 1))) (Fin (tSeedC q h)) *
        modeSelect (fun s : Bits (Fin (rSeedC q h)) =>
          liftOp (eWC hq hh.le)
            (CompilerMath.polyWalshUB (Round.uB q h) (Round.bB q h) (Round.qW_ne_zero hq hh)
              (Round.tW q) s)) := by
  let eP : Walsh.WG.Pw (Round.uB q h) (Round.bB q h) (Round.tW q) ≃
      (Fin 2 ⊕ (Fin (rSeedC q h) ⊕
        Prog.DW (Depth.bexp q) (Round.hcL q) (Round.jcL q) (h + 1))) :=
    Equiv.sumCongr (Equiv.refl (Fin 2)) (Equiv.sumCongr (Equiv.refl _) (eWC hq hh.le))
  unfold polyWalshGatesC
  rw [Circ.listOp_map (Sum.map_injective.2 ⟨eP.injective, Function.injective_id⟩)]
  have hmul := liftOp_sumMap_cleanEmb' eP (Equiv.refl (Fin (tSeedC q h)))
    (listOp_polyFullWFin_mul (Round.uB q h) (Round.bB q h) (Round.tW q) (Round.qW_ne_zero hq hh))
  have hid : (id : Fin (tSeedC q h) → Fin (tSeedC q h)) = ⇑(Equiv.refl (Fin (tSeedC q h))) := rfl
  rw [hid, hmul, liftOp_modeSelect_equiv' (Equiv.refl (Fin (rSeedC q h))) (eWC hq hh.le)]
  rfl

/-- Direct `Prop21.CoherentSeedFam` instantiation for `CompileV3.polyWalshFamC`, using
`polyFullWFin` and `CompileV3.eWC` instead of `Round.eW`. -/
noncomputable def polyWalshCoherentSeedFamC : Prop21.CoherentSeedFam where
  fam := polyWalshFamC
  C_seed := 4096
  C_seed_pos := by norm_num
  r_le := fun {l} hl h hh => by
    rw [polyWalshFamC_r hl h]
    have hq : Round.uB l h + Round.bB l h ≤ l + 1 := by
      have := (Round.bal_conds hl hh).2.2; omega
    exact (Walsh.seedLen_le hq).trans (Nat.mul_le_mul_right _ (by norm_num))
  tSeed := fun {l} _ h _ => tSeedC l h
  gates := fun {l} hl h hh =>
    let eR : Fin (rSeedC l h) ≃ Fin ((polyWalshFamC l).r h) := finCongr (rSeedC_eq hl h)
    let eShift : (Fin 2 ⊕ (Fin (rSeedC l h) ⊕
        Prog.DW (Depth.bexp l) (Round.hcL l) (Round.jcL l) (h + 1))) ≃
      (Fin 2 ⊕ (Fin ((polyWalshFamC l).r h) ⊕
        Prog.DW (Depth.bexp l) (Round.hcL l) (Round.jcL l) (h + 1))) :=
      Equiv.sumCongr (Equiv.refl (Fin 2)) (Equiv.sumCongr eR (Equiv.refl _))
    (polyWalshGatesC l hl h hh).map (Gate.map (Sum.map eShift id))
  gates_elem := fun {l} hl h hh g hg => by
    simp only [List.mem_map] at hg
    obtain ⟨g₀, hg₀, rfl⟩ := hg
    have hinj : Function.Injective (Sum.map
        (Equiv.sumCongr (Equiv.refl (Fin 2))
          (Equiv.sumCongr (finCongr (rSeedC_eq hl h))
            (Equiv.refl (Prog.DW (Depth.bexp l) (Round.hcL l) (Round.jcL l) (h + 1)))))
        (id : Fin (tSeedC l h) → Fin (tSeedC l h))) :=
      Sum.map_injective.2 ⟨Equiv.injective _, Function.injective_id⟩
    exact (polyWalshGatesC_elem hl h hh g₀ hg₀).map hinj
  tSeed_le := fun {l} hl h hh => by
    have hq : Round.uB l h + Round.bB l h ≤ l + 1 := by
      have := (Round.bal_conds hl hh).2.2; omega
    unfold tSeedC Round.tW
    set n := l + 1
    have hn : 4096 ≤ n := by omega
    have h1 : (6 * (2 * n) + 1) * (Round.uB l h + Round.bB l h) + 2 ≤ 13 * (n * n) := by
      nlinarith
    have hnn : 1 ≤ n * n := by nlinarith
    have h2 : 13 * (n * n) ≤ 4096 * (n * n * (n * n)) := by
      calc 13 * (n * n) ≤ 4096 * (n * n) := by omega
        _ = 4096 * (n * n) * 1 := (mul_one _).symm
        _ ≤ 4096 * (n * n) * (n * n) := Nat.mul_le_mul_left _ hnn
        _ = 4096 * (n * n * (n * n)) := by ring
    have e4 : n ^ 4 = n * n * (n * n) := by ring
    rw [e4]
    omega
  gates_len_le := fun {l} hl h hh => by
    rw [List.length_map]
    exact length_polyWalshGatesC_le hl h hh
  gates_spec := fun {l} hl h hh => by
    let eR : Fin (rSeedC l h) ≃ Fin ((polyWalshFamC l).r h) := finCongr (rSeedC_eq hl h)
    let eShift : (Fin 2 ⊕ (Fin (rSeedC l h) ⊕
        Prog.DW (Depth.bexp l) (Round.hcL l) (Round.jcL l) (h + 1))) ≃
      (Fin 2 ⊕ (Fin ((polyWalshFamC l).r h) ⊕
        Prog.DW (Depth.bexp l) (Round.hcL l) (Round.jcL l) (h + 1))) :=
      Equiv.sumCongr (Equiv.refl (Fin 2)) (Equiv.sumCongr eR (Equiv.refl _))
    rw [Circ.listOp_map (Sum.map_injective.2 ⟨eShift.injective, Function.injective_id⟩)]
    have hmul := liftOp_sumMap_cleanEmb' eShift (Equiv.refl (Fin (tSeedC l h)))
      (listOp_polyWalshGatesC_mul hl h hh)
    have hid : (id : Fin (tSeedC l h) → Fin (tSeedC l h)) = ⇑(Equiv.refl (Fin (tSeedC l h))) := rfl
    rw [hid, hmul, liftOp_modeSelect_equiv' eR (Equiv.refl _)]
    congr 2
    funext s
    have hlift_id : ∀ (M : Op (Prog.DW (Depth.bexp l) (Round.hcL l) (Round.jcL l) (h + 1))),
        liftOp (Equiv.refl _) M = M := by
      intro M
      ext z z'
      rw [liftOp_apply (Equiv.refl _).injective,
        if_pos (show AgreeOff (Equiv.refl _) z z' from fun v hv => absurd ⟨v, rfl⟩ hv)]
      rfl
    rw [hlift_id, polyWalshFamC_V_eq hl hh s]
    rfl

private lemma gate_map_comp' {α β γ : Type*} (f : β → γ) (g : α → β) (gt : Gate α) :
    (gt.map g).map f = gt.map (f ∘ g) := by
  cases gt <;> rfl

/-- `polyWalshCoherentSeedFamC.gates` is obtained from the pure computable gate list `polyFullWFin`
by mapping only the persistent wires along `eP` (using `CompileV3.eWC`, leaving scratch wires
unchanged). -/
theorem polyWalshCoherentSeedFamC_gates_eq {l : ℕ} (hl : 4095 ≤ l) (h : ℕ)
    (hh : h < Depth.kk l + 1) :
    let eR : Fin (Walsh.WG.rW (Round.uB l h) (Round.bB l h) (Round.tW l)) ≃
        Fin ((polyWalshFamC l).r h) :=
      finCongr (rSeedC_eq hl h)
    let eP : Walsh.WG.Pw (Round.uB l h) (Round.bB l h) (Round.tW l) ≃
        (Fin 2 ⊕ (Fin ((polyWalshFamC l).r h) ⊕
          Prog.DW (Depth.bexp l) (Round.hcL l) (Round.jcL l) (h + 1))) :=
      Equiv.sumCongr (Equiv.refl (Fin 2)) (Equiv.sumCongr eR (eWC hl hh.le))
    polyWalshCoherentSeedFamC.gates hl h hh =
      (polyFullWFin (Round.uB l h) (Round.bB l h) (Round.tW l) (Round.qW_ne_zero hl hh)).map
        (Gate.map (Sum.map eP id)) := by
  intro eR eP
  simp only [polyWalshCoherentSeedFamC, polyWalshGatesC, List.map_map]
  refine List.map_congr_left fun g _ => ?_
  simp only [Function.comp_apply, gate_map_comp']
  congr 1
  funext x
  rcases x with (m | (s | d)) | t <;> rfl

end Bridge2

/-! ## Section 4 (Bridge 3): Computable `netComp`, `BProg.compileOf`, and `leafCircBComp` -/

section Bridge3

/-! ### Part 3.1: Commuting-block permutation lemma -/

/-- Reordering a list of pairwise commuting gate blocks preserves the circuit unitary. -/
lemma listOp_flatMap_perm {α ι : Type*} [Fintype ι] [DecidableEq ι]
    (blk : α → List (Gate ι))
    (hcomm : ∀ a b,
      Circ.listOp (blk a) * Circ.listOp (blk b) = Circ.listOp (blk b) * Circ.listOp (blk a))
    {l₁ l₂ : List α} (hp : l₁.Perm l₂) :
    Circ.listOp (l₁.flatMap blk) = Circ.listOp (l₂.flatMap blk) := by
  induction hp with
  | nil => rfl
  | cons x _ ih =>
    simp only [List.flatMap_cons, Circ.listOp_append, ih]
  | swap x y l =>
    simp only [List.flatMap_cons, Circ.listOp_append, Matrix.mul_assoc]
    rw [hcomm x y]
  | trans _ _ ih1 ih2 =>
    exact ih1.trans ih2

/-! ### Part 3.2: Computable Beneš network (`layerComp`, `netComp`) -/

/-- Pure computable length of `allBits k`. -/
lemma length_allBits : ∀ k : ℕ, (allBits k).length = 2 ^ k
  | 0 => rfl
  | k + 1 => by
      simp only [allBits, List.length_append, List.length_map, length_allBits k]
      ring

/-- Pure computable switch layer using `allBits k` instead of `Finset.univ.toList`. -/
def layerComp {κ : Type*} {k : ℕ} (sid : (Fin k → Bool) → κ) :
    List (κ × (Fin (k + 1) → Bool) × (Fin (k + 1) → Bool)) :=
  (allBits k).map fun v => (sid v, Bank.pr v false, Bank.pr v true)

/-- Pure computable rearrangeable switch network on `2^k` positions. -/
def netComp : (k : ℕ) → List (Bank.SwI k × (Fin k → Bool) × (Fin k → Bool))
  | 0 => []
  | k + 1 =>
    layerComp (k := k) Bank.SwI.inp ++
    ((netComp k).map fun s => (Bank.SwI.top s.1, Bank.pr s.2.1 false, Bank.pr s.2.2 false)) ++
    ((netComp k).map fun s => (Bank.SwI.bot s.1, Bank.pr s.2.1 true, Bank.pr s.2.2 true)) ++
    layerComp (k := k) Bank.SwI.out

lemma length_netComp : ∀ k : ℕ, (netComp k).length = k * 2 ^ k
  | 0 => rfl
  | k + 1 => by
      simp only [netComp, layerComp, List.length_append, List.length_map, length_allBits,
        length_netComp k]
      ring

lemma netComp_ne : ∀ (k : ℕ), ∀ s ∈ netComp k, s.2.1 ≠ s.2.2
  | 0 => by simp [netComp]
  | k + 1 => by
      intro s hs
      simp only [netComp, layerComp, List.mem_append, List.mem_map] at hs
      rcases hs with ((⟨v, _, rfl⟩ | ⟨s', hs', rfl⟩) | ⟨s', hs', rfl⟩) | ⟨v, _, rfl⟩
      · simp [Bank.pr_inj]
      · intro h; exact netComp_ne k s' hs' (Bank.pr_inj.1 h).1
      · intro h; exact netComp_ne k s' hs' (Bank.pr_inj.1 h).1
      · simp [Bank.pr_inj]

lemma runSw_layerComp {κ α : Type*} {k : ℕ} (c : κ → Bool) (sid : (Fin k → Bool) → κ)
    (u : (Fin (k + 1) → Bool) → α) :
    Bank.runSw c (layerComp sid) u =
      fun x => u (Bank.pr (Fin.tail x) (xor (x 0) (c (sid (Fin.tail x))))) := by
  have key : ∀ l : List (Fin k → Bool), l.Nodup → ∀ u : (Fin (k + 1) → Bool) → α,
      Bank.runSw c (l.map fun v => (sid v, Bank.pr v false, Bank.pr v true)) u =
        fun x : Fin (k + 1) → Bool =>
          if (Fin.tail x : Fin k → Bool) ∈ l ∧ c (sid (Fin.tail x)) = true then
            u (Bank.pr (Fin.tail x) (!x 0))
          else u x := by
    intro l
    induction l with
    | nil => intro _ u; funext x; simp
    | cons v l ih =>
      intro hnd u
      rw [List.nodup_cons] at hnd
      simp only [List.map_cons, Bank.runSw_cons]
      rw [ih hnd.2]
      funext x
      beta_reduce
      by_cases hxv : Fin.tail x = v
      · subst hxv
        have hnot := hnd.1
        simp only [hnot, false_and, if_false, List.mem_cons_self, true_and]
        split_ifs with hc
        · simp only [Function.comp_apply]
          rw [Bank.swap_pr_self]
        · rfl
      · have hmem : (Fin.tail x : Fin k → Bool) ∈ v :: l ↔ (Fin.tail x : Fin k → Bool) ∈ l := by
          simp [hxv]
        have hu' : ∀ y : Fin (k + 1) → Bool, Fin.tail y ≠ v →
            (if c (sid v) = true then u ∘ Equiv.swap (Bank.pr v false) (Bank.pr v true) else u) y =
              u y := by
          intro y hy
          split_ifs
          · simp only [Function.comp_apply]
            rw [Equiv.swap_apply_of_ne_of_ne]
            · intro h; apply hy; rw [h, Bank.tail_pr]
            · intro h; apply hy; rw [h, Bank.tail_pr]
          · rfl
        simp only [hmem]
        rw [hu' x hxv, hu' _ (by rw [Bank.tail_pr]; exact hxv)]
  rw [layerComp, key _ (nodup_allBits k) u]
  funext x
  simp only [mem_allBits, true_and]
  split_ifs with h
  · rw [h]; cases x 0 <;> rfl
  · have : c (sid (Fin.tail x)) = false := by simpa using h
    rw [this, Bool.xor_false, Bank.pr_tail]

lemma runSw_layerComp_eq_layer {κ α : Type*} {k : ℕ} (c : κ → Bool) (sid : (Fin k → Bool) → κ)
    (u : (Fin (k + 1) → Bool) → α) :
    Bank.runSw c (layerComp sid) u = Bank.runSw c (Bank.layer sid) u := by
  rw [runSw_layerComp, Bank.runSw_layer]

/-- `netComp k` executes identically to `Bank.net k` for all switch settings `c` and contents `u`. -/
theorem runSw_netComp_eq {α : Type*} :
    ∀ (k : ℕ) (c : Bank.SwI k → Bool) (u : (Fin k → Bool) → α),
      Bank.runSw c (netComp k) u = Bank.runSw c (Bank.net k) u
  | 0, _, _ => rfl
  | k + 1, c, u => by
      simp only [netComp, Bank.net, Bank.runSw_append, runSw_layerComp_eq_layer]
      congr 1
      have hhalf : ∀ (b : Bool) (g : Bank.SwI k → Bank.SwI (k + 1))
          (w : (Fin (k + 1) → Bool) → α),
          Bank.runSw c ((netComp k).map fun s => (g s.1, Bank.pr s.2.1 b, Bank.pr s.2.2 b)) w =
            Bank.runSw c ((Bank.net k).map fun s => (g s.1, Bank.pr s.2.1 b, Bank.pr s.2.2 b)) w := by
        intro b g w
        funext x
        by_cases hx : x 0 = b
        · have hx' : x = Bank.pr (Fin.tail x) b := by rw [← hx, Bank.pr_tail]
          rw [hx']
          have h1 := congrFun (Bank.runSw_map_comp c g (Bank.pr_injective (k := k) b)
            (netComp k) w) (Fin.tail x)
          have h2 := congrFun (Bank.runSw_map_comp c g (Bank.pr_injective (k := k) b)
            (Bank.net k) w) (Fin.tail x)
          simp only [Function.comp_apply] at h1 h2
          rw [h1, h2, runSw_netComp_eq k]
        · have hnot : ∀ p : Fin k → Bool, Bank.pr p b ≠ x := by
            intro p hp
            exact hx (by rw [← hp, Bank.pr_zero])
          rw [Bank.runSw_map_of_not_mem c g (fun p => Bank.pr p b) (netComp k) w x hnot,
            Bank.runSw_map_of_not_mem c g (fun p => Bank.pr p b) (Bank.net k) w x hnot]
      rw [hhalf false Bank.SwI.top, hhalf true Bank.SwI.bot]

/-! ### Part 3.3: Computable `BProg` compilation (`copyOutOf`, `compileOf`) -/

/-- Pure computable output-copy layer for a Boolean program over an explicit output list `outs`. -/
def copyOutOf {I O : Type*} {ng : ℕ} (P : BProg I ng O) (outs : List O) :
    List (Gate (BW I ng O)) :=
  outs.map fun o => Gate.cnot (BProg.sigW (P.out o)) (.inr (.inr o))

/-- Pure computable clean reversible compilation of a Boolean program using explicit `outs`. -/
def compileOf {I O : Type*} {ng : ℕ} (P : BProg I ng O) (outs : List O) :
    List (Gate (BW I ng O)) :=
  P.fwd ++ copyOutOf P outs ++ P.fwd.reverse

lemma copyOutOf_unique {I O : Type*} [Unique O] [Fintype O] [DecidableEq O] [Enum O] {ng : ℕ}
    (P : BProg I ng O) : copyOutOf P [default] = P.copyOut := by
  unfold copyOutOf BProg.copyOut
  have he : (Enum.elems : List O) = [default] := by
    have hlen : (Enum.elems : List O).length = 1 := by
      rw [Enum.length_elems, Fintype.card_unique]
    generalize (Enum.elems : List O) = l at hlen ⊢
    rcases l with _ | ⟨x, _ | ⟨y, t⟩⟩
    · simp at hlen
    · exact congrArg (fun a => [a]) (Unique.eq_default x)
    · simp at hlen
  rw [he]

lemma compileOf_unique {I O : Type*} [Unique O] [Fintype O] [DecidableEq O] [Enum O] {ng : ℕ}
    (P : BProg I ng O) : compileOf P [default] = P.compile := by
  unfold compileOf BProg.compile
  rw [copyOutOf_unique]

lemma classical_copyOutOf {I O : Type*} {ng : ℕ} (P : BProg I ng O) (outs : List O) :
    ∀ g ∈ copyOutOf P outs, Circ.Classical g := by
  intro g hg
  simp only [copyOutOf, List.mem_map] at hg
  obtain ⟨_, _, rfl⟩ := hg
  trivial

lemma classical_compileOf {I O : Type*} [Fintype I] [DecidableEq I] [Fintype O] [DecidableEq O]
    [Enum O] {ng : ℕ} (P : BProg I ng O) (outs : List O) :
    ∀ g ∈ compileOf P outs, Circ.Classical g := by
  intro g hg
  simp only [compileOf, List.mem_append, List.mem_reverse] at hg
  rcases hg with (h | h) | h
  · exact BProg.classical_fwd P g h
  · exact classical_copyOutOf P outs g h
  · exact BProg.classical_fwd P g h

lemma listFn_copyOutOf_eq {I O : Type*} [Fintype I] [DecidableEq I] [Fintype O] [DecidableEq O]
    [Enum O] {ng : ℕ} (P : BProg I ng O) (outs : List O) (hnd : outs.Nodup) (hall : ∀ o, o ∈ outs) :
    Circ.listFn (copyOutOf P outs) = Circ.listFn P.copyOut := by
  funext z
  rw [BProg.st_decomp z, copyOutOf, BProg.listFn_copyList P _ _ outs _ hnd, BProg.listFn_copyOut]
  simp [hall]

lemma listOp_copyOutOf_eq {I O : Type*} [Fintype I] [DecidableEq I] [Fintype O] [DecidableEq O]
    [Enum O] {ng : ℕ} (P : BProg I ng O) (outs : List O) (hnd : outs.Nodup) (hall : ∀ o, o ∈ outs) :
    Circ.listOp (copyOutOf P outs) = Circ.listOp P.copyOut := by
  rw [Circ.listOp_classical _ (classical_copyOutOf P outs),
    Circ.listOp_classical _ (BProg.classical_copyOut P),
    listFn_copyOutOf_eq P outs hnd hall]

lemma listFn_compileOf_eq {I O : Type*} [Fintype I] [DecidableEq I] [Fintype O] [DecidableEq O]
    [Enum O] {ng : ℕ} (P : BProg I ng O) (outs : List O) (hnd : outs.Nodup) (hall : ∀ o, o ∈ outs) :
    Circ.listFn (compileOf P outs) = Circ.listFn P.compile := by
  funext z
  unfold compileOf BProg.compile
  simp only [Circ.listFn_append, Function.comp_apply, listFn_copyOutOf_eq P outs hnd hall]

lemma listOp_compileOf_eq {I O : Type*} [Fintype I] [DecidableEq I] [Fintype O] [DecidableEq O]
    [Enum O] {ng : ℕ} (P : BProg I ng O) (outs : List O) (hnd : outs.Nodup) (hall : ∀ o, o ∈ outs) :
    Circ.listOp (compileOf P outs) = Circ.listOp P.compile := by
  unfold compileOf BProg.compile
  simp only [Circ.listOp_append, listOp_copyOutOf_eq P outs hnd hall]

lemma length_copyOutOf {I O : Type*} {ng : ℕ} (P : BProg I ng O) (outs : List O) :
    (copyOutOf P outs).length = outs.length :=
  List.length_map _

lemma tof_copyOutOf {I O : Type*} {ng : ℕ} (P : BProg I ng O) (outs : List O) :
    ((copyOutOf P outs).map Gate.tof).sum = 0 := by
  unfold copyOutOf
  simp [Function.comp_def, Gate.tof]

lemma length_compileOf_eq {I O : Type*} [Fintype I] [DecidableEq I] [Fintype O] [DecidableEq O]
    [Enum O] {ng : ℕ} (P : BProg I ng O) (outs : List O) (hnd : outs.Nodup) (hall : ∀ o, o ∈ outs) :
    (compileOf P outs).length = P.compile.length := by
  have hlen : outs.length = Fintype.card O := by
    have hp : outs.Perm (Finset.univ : Finset O).toList :=
      (List.perm_ext_iff_of_nodup hnd (Finset.nodup_toList _)).2 (fun o => by simp [hall o])
    simpa using hp.length_eq
  unfold compileOf BProg.compile
  simp only [List.length_append, List.length_reverse, length_copyOutOf, BProg.length_copyOut, hlen]

lemma tof_compileOf_eq {I O : Type*} [Fintype I] [DecidableEq I] [Fintype O] [DecidableEq O]
    [Enum O] {ng : ℕ} (P : BProg I ng O) (outs : List O) :
    ((compileOf P outs).map Gate.tof).sum = (P.compile.map Gate.tof).sum := by
  have hcopy : (P.copyOut.map Gate.tof).sum = 0 := by
    unfold BProg.copyOut
    rw [List.map_map]
    exact List.sum_eq_zero fun x hx => by
      obtain ⟨o, -, rfl⟩ := List.mem_map.1 hx
      rfl
  unfold compileOf BProg.compile
  simp only [List.map_append, List.sum_append, tof_copyOutOf, hcopy]

/-! ### Part 3.4: Computable leaf interpreter circuit (`leafGComp`, `eTC`, `leafCircBComp`) -/

/-- Explicit duplicate-free enumeration of `Micro.DecO bexp`. -/
def decOList (bexp : ℕ) : List (Micro.DecO bexp) :=
  [.inl ()] ++ ((List.finRange (Prog.k2 bexp)).map fun i => .inr (.inl i)) ++ [.inr (.inr ())]

lemma mem_decOList (bexp : ℕ) (o : Micro.DecO bexp) : o ∈ decOList bexp := by
  unfold decOList
  rcases o with ⟨⟩ | i | ⟨⟩ <;> simp

lemma nodup_decOList (bexp : ℕ) : (decOList bexp).Nodup := by
  unfold decOList
  rw [List.nodup_append, List.nodup_append]
  refine ⟨⟨by simp, (List.nodup_finRange _).map (fun a b h => by simpa using h), ?_⟩,
    by simp, ?_⟩
  · intro x hx y hy h
    simp only [List.mem_singleton] at hx
    simp only [List.mem_map] at hy
    obtain ⟨i, -, rfl⟩ := hy
    cases hx; cases h
  · intro x hx y hy h
    simp only [List.mem_singleton] at hy
    simp only [List.mem_append, List.mem_singleton, List.mem_map] at hx
    subst hy
    rcases hx with rfl | ⟨i, -, rfl⟩ <;> cases h

/-- Pure computable canonical bijection `Micro.DecO bexp ≃ Fin (2 * bexp + 3)`. -/
def eDecOC (bexp : ℕ) : Micro.DecO bexp ≃ Fin (2 * bexp + 3) :=
  let eU : Unit ≃ Fin 1 :=
    { toFun := fun _ => 0
      invFun := fun _ => ()
      left_inv := fun _ => rfl
      right_inv := fun i => Subsingleton.elim _ _ }
  let eR : Fin (Prog.k2 bexp) ⊕ Unit ≃ Fin (Prog.k2 bexp + 1) :=
    (Equiv.sumCongr (Equiv.refl _) eU).trans finSumFinEquiv
  let eAll : Micro.DecO bexp ≃ Fin (1 + (Prog.k2 bexp + 1)) :=
    (Equiv.sumCongr eU eR).trans finSumFinEquiv
  eAll.trans (finCongr (by unfold Prog.k2; omega))

/-- Pure computable canonical bijection on `Micro.ScrM bexp m K`. -/
def eScrMC (bexp m K : ℕ) :
    Micro.ScrM bexp m K ≃ Fin (Micro.nD bexp m K + (2 * bexp + 3) + Micro.nF bexp) :=
  let eR : Micro.DecO bexp ⊕ Fin (Micro.nF bexp) ≃ Fin ((2 * bexp + 3) + Micro.nF bexp) :=
    (Equiv.sumCongr (eDecOC bexp) (Equiv.refl _)).trans finSumFinEquiv
  let eAll : Micro.ScrM bexp m K ≃ Fin (Micro.nD bexp m K + ((2 * bexp + 3) + Micro.nF bexp)) :=
    (Equiv.sumCongr (Equiv.refl _) eR).trans finSumFinEquiv
  eAll.trans (finCongr (by omega))

/-- Pure computable canonical bijection `Micro.ScrM bexp m K ⊕ Fin 3 ≃ Fin (tLComp bexp m K)`. -/
def eTC (bexp m K : ℕ) : Micro.ScrM bexp m K ⊕ Fin 3 ≃ Fin (tLComp bexp m K) :=
  (Equiv.sumCongr (eScrMC bexp m K) (Equiv.refl (Fin 3))).trans finSumFinEquiv

/-- Pure computable Hadamard layer on the leaf address wires. -/
def hAComp (bexp m K : ℕ) : List (Gate (Micro.IWm bexp m K)) :=
  (Circ.hLayer (Logical.coinW m (Unit ⊕ Fin bexp))).map (Gate.map (Micro.qW ∘ Prog.eL))

lemma hAComp_eq (bexp m K : ℕ) : hAComp bexp m K = Micro.hA bexp m K := rfl

/-- Pure computable flag-test forward pass on the interpreter wires. -/
def fwdFComp (bexp m K : ℕ) : List (Gate (Micro.IWm bexp m K)) :=
  (Micro.flagP bexp).fwd.map (Gate.map Micro.φF)

lemma fwdFComp_eq (bexp m K : ℕ) : fwdFComp bexp m K = Micro.fwdF bexp m K := rfl

/-- Pure computable flag-test output copy on the interpreter wires. -/
def copyFComp (bexp m K : ℕ) : List (Gate (Micro.IWm bexp m K)) :=
  (copyOutOf (Micro.flagP bexp) [()]).map (Gate.map Micro.φF)

lemma copyFComp_eq (bexp m K : ℕ) : copyFComp bexp m K = Micro.copyF bexp m K := by
  unfold copyFComp Micro.copyF
  rw [copyOutOf_unique]

/-- Pure computable post-flag-test data operations on the interpreter wires. -/
def restOpComp (bexp m K : ℕ) : List (Gate (Micro.IWm bexp m K)) :=
  [Gate.x Micro.flagW] ++ Circ.cxReg Micro.kW Micro.dataW ++ Circ.cxReg Micro.iW Micro.dataW ++
    [Gate.s Micro.partW, Gate.z Micro.osW]

lemma restOpComp_eq (bexp m K : ℕ) : restOpComp bexp m K = Micro.restOp bexp m K := rfl

/-- Pure computable forward-controlled data operation. -/
def cFwdComp (bexp m K : ℕ) : List (Gate (Micro.IWE bexp m K)) :=
  Micro.liftL (fwdFComp bexp m K) ++
    ctrlList Micro.efE Micro.anE (Micro.liftL (copyFComp bexp m K)) ++
    Micro.liftL (fwdFComp bexp m K).reverse ++
    ctrlList Micro.efE Micro.anE (Micro.liftL (restOpComp bexp m K))

lemma cFwdComp_eq (bexp m K : ℕ) : cFwdComp bexp m K = Micro.cFwd bexp m K := by
  unfold cFwdComp Micro.cFwd
  rw [fwdFComp_eq, copyFComp_eq, restOpComp_eq]

/-- Pure computable adjoint-controlled data operation. -/
def cAdjComp (bexp m K : ℕ) : List (Gate (Micro.IWE bexp m K)) :=
  ctrlList Micro.eaE Micro.anE (Micro.liftL (S1.adjL (restOpComp bexp m K))) ++
    Micro.liftL (fwdFComp bexp m K) ++
    ctrlList Micro.eaE Micro.anE (Micro.liftL (copyFComp bexp m K)) ++
    Micro.liftL (fwdFComp bexp m K).reverse

lemma cAdjComp_eq (bexp m K : ℕ) : cAdjComp bexp m K = Micro.cAdj bexp m K := by
  unfold cAdjComp Micro.cAdj
  rw [fwdFComp_eq, copyFComp_eq, restOpComp_eq]

/-- Pure computable compiled decoder gates on the interpreter wires. -/
def decCPComp {bexp m K : ℕ}
    (P : BProg (Fin (K + m)) (Micro.nD bexp m K) (Micro.DecO bexp)) :
    List (Gate (Micro.IWm bexp m K)) :=
  (compileOf P (decOList bexp)).map (Gate.map Micro.φD)

lemma listOp_decCPComp_eq {bexp m K : ℕ}
    (P : BProg (Fin (K + m)) (Micro.nD bexp m K) (Micro.DecO bexp)) :
    Circ.listOp (decCPComp P) = Circ.listOp (Micro.decCP P) := by
  unfold decCPComp Micro.decCP
  rw [Circ.listOp_map Micro.φD_injective, Circ.listOp_map Micro.φD_injective,
    listOp_compileOf_eq P (decOList bexp) (nodup_decOList bexp) (mem_decOList bexp)]

lemma length_decCPComp_eq {bexp m K : ℕ}
    (P : BProg (Fin (K + m)) (Micro.nD bexp m K) (Micro.DecO bexp)) :
    (decCPComp P).length = (Micro.decCP P).length := by
  unfold decCPComp Micro.decCP
  rw [List.length_map, List.length_map,
    length_compileOf_eq P (decOList bexp) (nodup_decOList bexp) (mem_decOList bexp)]

lemma noT_decCPComp {bexp m K : ℕ}
    (P : BProg (Fin (K + m)) (Micro.nD bexp m K) (Micro.DecO bexp)) :
    ∀ g ∈ decCPComp P, g.NoT := by
  intro g hg
  simp only [decCPComp, List.mem_map] at hg
  obtain ⟨g₀, hg₀, rfl⟩ := hg
  exact (classical_compileOf P (decOList bexp) g₀ hg₀).noT.map _

/-- Pure computable controlled middle of the leaf interpreter. -/
def midEComp {bexp m K : ℕ}
    (P : BProg (Fin (K + m)) (Micro.nD bexp m K) (Micro.DecO bexp)) :
    List (Gate (Micro.IWE bexp m K)) :=
  Micro.liftL (hAComp bexp m K) ++ Micro.liftL (decCPComp P) ++
    cFwdComp bexp m K ++ cAdjComp bexp m K ++
    Micro.liftL (decCPComp P) ++ Micro.liftL (hAComp bexp m K)

lemma listOp_midEComp_eq {bexp m K : ℕ}
    (P : BProg (Fin (K + m)) (Micro.nD bexp m K) (Micro.DecO bexp)) :
    Circ.listOp (midEComp P) = Circ.listOp (Micro.midE P) := by
  unfold midEComp Micro.midE
  simp only [Circ.listOp_append, Micro.listOp_liftL, hAComp_eq, cFwdComp_eq, cAdjComp_eq,
    listOp_decCPComp_eq]

lemma length_midEComp_eq {bexp m K : ℕ}
    (P : BProg (Fin (K + m)) (Micro.nD bexp m K) (Micro.DecO bexp)) :
    (midEComp P).length = (Micro.midE P).length := by
  unfold midEComp Micro.midE Micro.liftL
  simp only [List.length_append, List.length_map, hAComp_eq, cFwdComp_eq, cAdjComp_eq,
    length_decCPComp_eq]

lemma noT_midEComp {bexp m K : ℕ}
    (P : BProg (Fin (K + m)) (Micro.nD bexp m K) (Micro.DecO bexp)) :
    ∀ g ∈ midEComp P, g.NoT := by
  have hmem : ∀ g ∈ Micro.midE P, g.NoT := Micro.noT_midE P
  intro g hg
  simp only [midEComp, List.mem_append, Micro.liftL, List.mem_map] at hg
  rcases hg with (((((⟨g₀, hg₀, rfl⟩ | ⟨g₀, hg₀, rfl⟩) | h) | h) | ⟨g₀, hg₀, rfl⟩) | ⟨g₀, hg₀, rfl⟩)
  · exact (Micro.noT_hA g₀ (hAComp_eq bexp m K ▸ hg₀)).map _
  · exact (noT_decCPComp P g₀ hg₀).map _
  · rw [cFwdComp_eq] at h
    exact hmem g (by unfold Micro.midE; simp [h])
  · rw [cAdjComp_eq] at h
    exact hmem g (by unfold Micro.midE; simp [h])
  · exact (noT_decCPComp P g₀ hg₀).map _
  · exact (Micro.noT_hA g₀ (hAComp_eq bexp m K ▸ hg₀)).map _

/-- Pure computable leaf gate list on `Micro.XW bexp m K`. -/
def leafGComp {bexp m K : ℕ}
    (P : BProg (Fin (K + m)) (Micro.nD bexp m K) (Micro.DecO bexp)) :
    List (Gate (Micro.XW bexp m K)) :=
  Micro.enG ++ (midEComp P).map (Gate.map Sum.inr) ++ Micro.enG

lemma listOp_leafGComp_eq {bexp m K : ℕ}
    (P : BProg (Fin (K + m)) (Micro.nD bexp m K) (Micro.DecO bexp)) :
    Circ.listOp (leafGComp P) = Circ.listOp (Micro.leafG P) := by
  unfold leafGComp Micro.leafG
  simp only [Circ.listOp_append, Circ.listOp_map Sum.inr_injective, listOp_midEComp_eq]

lemma length_leafGComp_eq {bexp m K : ℕ}
    (P : BProg (Fin (K + m)) (Micro.nD bexp m K) (Micro.DecO bexp)) :
    (leafGComp P).length = (Micro.leafG P).length := by
  unfold leafGComp Micro.leafG
  simp only [List.length_append, List.length_map, length_midEComp_eq]

lemma noT_leafGComp {bexp m K : ℕ}
    (P : BProg (Fin (K + m)) (Micro.nD bexp m K) (Micro.DecO bexp)) :
    ∀ g ∈ leafGComp P, g.NoT := by
  intro g hg
  simp only [leafGComp, List.mem_append, List.mem_map] at hg
  rcases hg with (h | ⟨g₀, hg₀, rfl⟩) | h
  · exact (Micro.classical_enG g h).noT
  · exact (noT_midEComp P g₀ hg₀).map _
  · exact (Micro.classical_enG g h).noT

/-- Pure computable wire map from `Micro.XW bexp m K` to `Micro.PL bexp m K ⊕ Fin (tLComp bexp m K)`. -/
def outXC {bexp m K : ℕ} : Micro.XW bexp m K → Micro.PL bexp m K ⊕ Fin (tLComp bexp m K)
  | .inl i => .inl (.inl i)
  | .inr (.inl (.inl j)) => .inl (.inr (.inl j))
  | .inr (.inl (.inr (.inl q))) => .inl (.inr (.inr q))
  | .inr (.inl (.inr (.inr s))) => .inr (eTC bexp m K (.inl s))
  | .inr (.inr k) => .inr (eTC bexp m K (.inr k))

lemma outXC_injective {bexp m K : ℕ} :
    Function.Injective (outXC : Micro.XW bexp m K → Micro.PL bexp m K ⊕ Fin (tLComp bexp m K)) := by
  rintro (i | (j | (q | s)) | k) (i' | (j' | (q' | s')) | k') h <;>
    simp only [outXC, Sum.inl.injEq, Sum.inr.injEq, reduceCtorEq, EmbeddingLike.apply_eq_iff_eq]
      at h <;> subst h <;> rfl

lemma wc_outXC {bexp m K : ℕ} :
    WireCompat (outXC : Micro.XW bexp m K → Micro.PL bexp m K ⊕ Fin (tLComp bexp m K))
      Micro.persX Sum.inl id where
  inj_f := outXC_injective
  inj_i₁ := Micro.persX_injective
  inj_i₂ := Sum.inl_injective
  inj_h := Function.injective_id
  comm := by rintro (i | j | q) <;> rfl
  temp := by
    rintro (i | (j | (q | s)) | k) ha
    · exact absurd ⟨.inl i, rfl⟩ ha
    · exact absurd ⟨.inr (.inl j), rfl⟩ ha
    · exact absurd ⟨.inr (.inr q), rfl⟩ ha
    · rintro ⟨u, hu⟩; cases hu
    · rintro ⟨u, hu⟩; cases hu

/-- Pure computable elementary gate list for the leaf interpreter of program `P`. -/
def leafGatesComp {bexp m K : ℕ}
    (P : BProg (Fin (K + m)) (Micro.nD bexp m K) (Micro.DecO bexp)) :
    List (Gate (Micro.PL bexp m K ⊕ Fin (tLComp bexp m K))) :=
  ((leafGComp P).map (Gate.map outXC)).flatMap Gate.legal

/-- Pure computable elementary gate list for the 7-remainder-bit leaf interpreter. -/
def leafGatesBComp (bexp m K : ℕ) :
    List (Gate (Micro.PL bexp m K ⊕ Fin (tLComp bexp m K))) :=
  leafGatesComp (Micro.decP7 bexp m K)

/-- Pure computable elementary circuit for the 7-remainder-bit leaf interpreter. -/
def leafCircBComp (bexp m K : ℕ) : Circ (Micro.PL bexp m K ⊕ Fin (tLComp bexp m K)) :=
  Circ.ofList (leafGatesBComp bexp m K)

lemma elem_leafGatesComp {bexp m K : ℕ}
    (P : BProg (Fin (K + m)) (Micro.nD bexp m K) (Micro.DecO bexp)) :
    ∀ g ∈ leafGatesComp P, g.Elem := by
  intro g hg
  simp only [leafGatesComp, List.mem_flatMap, List.mem_map] at hg
  obtain ⟨_, ⟨g₀, hg₀, rfl⟩, hmem⟩ := hg
  exact Gate.elem_of_mem_legal ((noT_leafGComp P g₀ hg₀).map _) hmem

theorem elem_leafGatesBComp (bexp m K : ℕ) : ∀ g ∈ leafGatesBComp bexp m K, g.Elem :=
  elem_leafGatesComp _

theorem elem_leafCircBComp (bexp m K : ℕ) : (leafCircBComp bexp m K).Elem :=
  Circ.elem_ofList (elem_leafGatesBComp bexp m K)

theorem listOp_leafGatesComp_mul {bexp m K : ℕ}
    {P : BProg (Fin (K + m)) (Micro.nD bexp m K) (Micro.DecO bexp)}
    {Lk : Bits (Fin K) → Bits (Fin m) → Micro.LSt}
    (hP : ∀ p a, P.eval (Micro.decIn m K p a) = Micro.decOut bexp (Lk p a)) :
    Circ.listOp (leafGatesComp P) * cleanEmb (Micro.PL bexp m K) (Fin (tLComp bexp m K)) =
      cleanEmb (Micro.PL bexp m K) (Fin (tLComp bexp m K)) *
        modeSelect (fun p => Micro.csemG Lk p) := by
  unfold leafGatesComp
  rw [Prop21.listOp_flatMap_legal, Circ.listOp_map outXC_injective, listOp_leafGComp_eq,
    cleanEmb_eq]
  have h := liftOp_mul_bemb_of_compat wc_outXC (Micro.listOp_leafG_mul_bemb hP)
  rwa [liftOp_id] at h

theorem listOp_leafGatesBComp_mul (bexp m K : ℕ) :
    Circ.listOp (leafGatesBComp bexp m K) * cleanEmb (Micro.PL bexp m K) (Fin (tLComp bexp m K)) =
      cleanEmb (Micro.PL bexp m K) (Fin (tLComp bexp m K)) *
        modeSelect (fun p => Micro.csemLB 7 bexp m K p) :=
  listOp_leafGatesComp_mul (Micro.decPB_eval 7 bexp m K)

theorem implements_leafCircBComp (bexp m K : ℕ) :
    Implements (leafCircBComp bexp m K) (cleanEmb (Micro.PL bexp m K) (Fin (tLComp bexp m K)))
      (modeSelect fun p => Micro.csemLB 7 bexp m K p) :=
  S1.implements_ofList (listOp_leafGatesBComp_mul bexp m K)

theorem counts_leafGatesBComp (bexp m K : ℕ) :
    ((leafGatesBComp bexp m K).map Gate.tof).sum ≤
        50 + 2 * m + 16 * (2 + (17 + 7 * m + 8 * bexp) * K) + 48 * bexp ∧
      (leafGatesBComp bexp m K).length ≤
        3 * (50 + 2 * m + 16 * (2 + (17 + 7 * m + 8 * bexp) * K) + 48 * bexp) ∧
      tLComp bexp m K = (2 + (17 + 7 * m + 8 * bexp) * K) + (2 * bexp + 3) + 2 * bexp + 3 := by
  have hL := Micro.length_leafG_le (Micro.decP7 bexp m K)
  have hnF : Micro.nF bexp = 2 * bexp := Micro.length_flagGates bexp
  rw [Micro.nD_eq, hnF] at hL
  have hlen : (leafGComp (Micro.decP7 bexp m K)).length = (Micro.leafG (Micro.decP7 bexp m K)).length :=
    length_leafGComp_eq _
  have htof_le : ((leafGatesBComp bexp m K).map Gate.tof).sum ≤
      (leafGComp (Micro.decP7 bexp m K)).length := by
    have h1 : ∀ gs : List (Gate (Micro.PL bexp m K ⊕ Fin (tLComp bexp m K))),
        ((gs.flatMap Gate.legal).map Gate.tof).sum ≤ (gs.map Gate.tof).sum := by
      intro gs
      induction gs with
      | nil => simp
      | cons g gs ih =>
        simp only [List.flatMap_cons, List.map_append, List.sum_append, List.map_cons,
          List.sum_cons]
        have := Gate.tof_legal_le g
        omega
    refine (h1 _).trans ?_
    rw [List.map_map]
    calc (((leafGComp (Micro.decP7 bexp m K)).map (Gate.tof ∘ Gate.map outXC)).sum)
        ≤ ((leafGComp (Micro.decP7 bexp m K)).map fun _ => 1).sum := by
            apply List.sum_le_sum
            intro g _
            simp only [Function.comp_apply, Gate.tof_map]
            exact Gate.tof_le_one g
      _ = (leafGComp (Micro.decP7 bexp m K)).length := by simp
  have hop_le : (leafGatesBComp bexp m K).length ≤
      3 * (leafGComp (Micro.decP7 bexp m K)).length := by
    refine (Prop21.length_flatMap_legal_le _).trans ?_
    rw [List.length_map]
  refine ⟨htof_le.trans (by omega), hop_le.trans (by omega), ?_⟩
  rw [tLComp, Micro.nD_eq, hnF]

theorem counts_leafCircBComp (bexp m K : ℕ) :
    (leafCircBComp bexp m K).tofCount ≤
        50 + 2 * m + 16 * (2 + (17 + 7 * m + 8 * bexp) * K) + 48 * bexp ∧
      (leafCircBComp bexp m K).opCount ≤
        3 * (50 + 2 * m + 16 * (2 + (17 + 7 * m + 8 * bexp) * K) + 48 * bexp) ∧
      tLComp bexp m K = (2 + (17 + 7 * m + 8 * bexp) * K) + (2 * bexp + 3) + 2 * bexp + 3 := by
  have ⟨h1, h2, h3⟩ := counts_leafGatesBComp bexp m K
  simpa [leafCircBComp, Circ.tofCount_ofList, Circ.opCount_ofList] using ⟨h1, h2, h3⟩

end Bridge3

/-! ## Section 5 (Bridge 4): Parameterized Computable Packed Supply and `levelSettings` -/

section Bridge4

/-! ### Part 4.1: Computable `eSwI`, `ancEC`, and `oneTileC` -/

/-- Pure computable linear bijection `Bank.SwI k ≃ Fin (k * 2 ^ k)`. -/
def eSwI : (k : ℕ) → Bank.SwI k ≃ Fin (k * 2 ^ k)
  | 0 =>
    { toFun := Empty.elim
      invFun := fun i => absurd i.2 (by simp)
      left_inv := fun e => Empty.elim e
      right_inv := fun i => absurd i.2 (by simp) }
  | k + 1 =>
    let eMid : Bank.SwI k ⊕ Bank.SwI k ≃ Fin (k * 2 ^ k + k * 2 ^ k) :=
      (Equiv.sumCongr (eSwI k) (eSwI k)).trans finSumFinEquiv
    let eR : (Bank.SwI k ⊕ Bank.SwI k) ⊕ (Fin k → Bool) ≃
        Fin ((k * 2 ^ k + k * 2 ^ k) + 2 ^ k) :=
      (Equiv.sumCongr eMid (Bank.posIdx k)).trans finSumFinEquiv
    ((Equiv.sumCongr (Bank.posIdx k) eR).trans finSumFinEquiv).trans (finCongr (by ring))

@[simp] lemma eSwI_inp_val (k : ℕ) (v : Fin k → Bool) :
    (eSwI (k + 1) (Bank.SwI.inp v)).1 = (Bank.posIdx k v).1 := rfl

@[simp] lemma eSwI_top_val (k : ℕ) (s : Bank.SwI k) :
    (eSwI (k + 1) (Bank.SwI.top s)).1 = 2 ^ k + (eSwI k s).1 := rfl

@[simp] lemma eSwI_bot_val (k : ℕ) (s : Bank.SwI k) :
    (eSwI (k + 1) (Bank.SwI.bot s)).1 = 2 ^ k + (k * 2 ^ k + (eSwI k s).1) := rfl

@[simp] lemma eSwI_out_val (k : ℕ) (v : Fin k → Bool) :
    (eSwI (k + 1) (Bank.SwI.out v)).1 =
      2 ^ k + ((k * 2 ^ k + k * 2 ^ k) + (Bank.posIdx k v).1) := rfl

/-- Pure computable bijection for one routing side's settings `SwI k ⊕ (Fin R × Fin 3)`. -/
def eSideAncC (k R : ℕ) : Bank.SwI k ⊕ Fin R × Fin 3 ≃ Fin (k * 2 ^ k + 3 * R) :=
  (Equiv.sumCongr (eSwI k) (finProdFinEquiv.trans (finCongr (by ring)))).trans finSumFinEquiv

/-- Pure computable bijection `Bank.BatchW.AncRole k R ≃ Fin (Bank.BatchW.ancN k R)`. -/
def ancEC (k R : ℕ) : Bank.BatchW.AncRole k R ≃ Fin (Bank.BatchW.ancN k R) :=
  let eSides : (Bank.SwI k ⊕ Fin R × Fin 3) ⊕ (Bank.SwI k ⊕ Fin R × Fin 3) ≃
      Fin ((k * 2 ^ k + 3 * R) + (k * 2 ^ k + 3 * R)) :=
    (Equiv.sumCongr (eSideAncC k R) (eSideAncC k R)).trans finSumFinEquiv
  ((Equiv.sumCongr (Bank.posIdx k) eSides).trans finSumFinEquiv).trans
    (finCongr (by unfold Bank.BatchW.ancN; ring))

@[simp] lemma ancEC_mid_val (k R : ℕ) (p : Fin k → Bool) :
    (ancEC k R (.inl p)).1 = (Bank.posIdx k p).1 := by
  simp [ancEC]

@[simp] lemma ancEC_swL_val (k R : ℕ) (s : Bank.SwI k) :
    (ancEC k R (.inr (.inl (.inl s)))).1 = 2 ^ k + (eSwI k s).1 := by
  simp [ancEC, eSideAncC]

@[simp] lemma ancEC_enL_val (k R : ℕ) (r : Fin R) (l : Fin 3) :
    (ancEC k R (.inr (.inl (.inr (r, l))))).1 =
      2 ^ k + (k * 2 ^ k + (r.1 * 3 + l.1)) := by
  simp [ancEC, eSideAncC, finProdFinEquiv_apply_val]; ring

@[simp] lemma ancEC_swR_val (k R : ℕ) (s : Bank.SwI k) :
    (ancEC k R (.inr (.inr (.inl s)))).1 =
      2 ^ k + ((k * 2 ^ k + 3 * R) + (eSwI k s).1) := by
  simp [ancEC, eSideAncC]; ring

@[simp] lemma ancEC_enR_val (k R : ℕ) (r : Fin R) (l : Fin 3) :
    (ancEC k R (.inr (.inr (.inr (r, l))))).1 =
      2 ^ k + ((k * 2 ^ k + 3 * R) + (k * 2 ^ k + (r.1 * 3 + l.1))) := by
  simp [ancEC, eSideAncC, finProdFinEquiv_apply_val]; ring

/-- Pure computable one-tile-per-event equivalence matching `Bank.oneTile`. -/
def oneTileC (H w : ℕ) (hw : 0 < w) : Fin H ≃ Bank.TileIdx (fun _ : Fin H => w) w where
  toFun e := ⟨e, (⟨0, by rw [Bank.nblk_self hw]; omega⟩, ⟨0, by rw [Bank.nblk_self hw]; omega⟩)⟩
  invFun x := x.1
  left_inv _ := rfl
  right_inv := by
    rintro ⟨e, i, j⟩
    have hn : Bank.nblk w w = 1 := Bank.nblk_self hw
    have hi : (i : ℕ) = 0 := by have := i.isLt; dsimp at this; omega
    have hj : (j : ℕ) = 0 := by have := j.isLt; dsimp at this; omega
    exact Sigma.ext rfl (heq_of_eq (Prod.ext (Fin.ext hi.symm) (Fin.ext hj.symm)))

lemma oneTileC_eq (H w : ℕ) (hw : 0 < w) : oneTileC H w hw = Bank.oneTile H w hw :=
  Equiv.ext fun _ => rfl

/-! ### Part 4.2: Computable routing scatter (`routeComp`) -/

section RouteComp

variable {R h q : ℕ} (rt : Bank.Router R h)

/-- Pure computable Beneš switch network on `RtW` using `netComp`. -/
def netGComp : List (Gate (Bank.RtW R h q rt.k)) :=
  (netComp rt.k).flatMap fun s => Bank.fred (.sw s.1) (.mid s.2.1) (.mid s.2.2)

/-- Pure computable source-copy layer on `RtW`. -/
def cpGComp (b : Fin q) : List (Gate (Bank.RtW R h q rt.k)) :=
  (List.finRange h).map fun j => Gate.cnot (.src j b) (.mid (rt.src0 j))

/-- Pure computable bit-plane routing gadget on `RtW`. -/
def planeGComp (b : Fin q) : List (Gate (Bank.RtW R h q rt.k)) :=
  cpGComp rt b ++ netGComp rt ++ (rt.lkT b).map Circ.tofOf ++ (netGComp rt).reverse ++ cpGComp rt b

/-- Pure computable full routing scatter on `RtW`. -/
def routeComp : List (Gate (Bank.RtW R h q rt.k)) :=
  (List.finRange q).flatMap (planeGComp rt)

lemma cpGComp_eq (b : Fin q) : cpGComp rt b = rt.cpG b := rfl

lemma netGComp_classical : ∀ g ∈ netGComp (q := q) rt, Circ.Classical g := by
  intro g hg
  simp only [netGComp, List.mem_flatMap] at hg
  obtain ⟨_, _, hg⟩ := hg
  exact Bank.fred_classical _ _ _ g hg

lemma netGComp_elem : ∀ g ∈ netGComp (q := q) rt, g.Elem := by
  intro g hg
  simp only [netGComp, List.mem_flatMap] at hg
  obtain ⟨s, hs, hg⟩ := hg
  have hne : s.2.1 ≠ s.2.2 := netComp_ne rt.k s hs
  simp only [Bank.fred, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl
  · simp [Gate.Elem, hne.symm]
  · simp [Gate.Elem, hne]
  · simp [Gate.Elem, hne.symm]

lemma cpGComp_elem (b : Fin q) : ∀ g ∈ cpGComp (q := q) rt b, g.Elem := by
  intro g hg
  simp only [cpGComp, List.mem_map] at hg
  obtain ⟨_, _, rfl⟩ := hg
  simp [Gate.Elem]

lemma lkT_elem (b : Fin q) : ∀ g ∈ (rt.lkT (q := q) b).map Circ.tofOf, g.Elem := by
  intro g hg
  simp only [Bank.Router.lkT, List.mem_map, List.mem_flatMap] at hg
  obtain ⟨_, ⟨r, _, l, _, rfl⟩, rfl⟩ := hg
  simp [Circ.tofOf, Gate.Elem]

lemma planeGComp_classical (b : Fin q) : ∀ g ∈ planeGComp (q := q) rt b, Circ.Classical g := by
  intro g hg
  simp only [planeGComp, List.mem_append, List.mem_reverse] at hg
  rcases hg with (((hg | hg) | hg) | hg) | hg
  · exact rt.cpG_classical b g hg
  · exact netGComp_classical rt g hg
  · exact rt.lkT_classical b g hg
  · exact netGComp_classical rt g hg
  · exact rt.cpG_classical b g hg

lemma planeGComp_elem (b : Fin q) : ∀ g ∈ planeGComp (q := q) rt b, g.Elem := by
  intro g hg
  simp only [planeGComp, List.mem_append, List.mem_reverse] at hg
  rcases hg with (((hg | hg) | hg) | hg) | hg
  · exact cpGComp_elem rt b g hg
  · exact netGComp_elem rt g hg
  · exact lkT_elem rt b g hg
  · exact netGComp_elem rt g hg
  · exact cpGComp_elem rt b g hg

lemma routeComp_classical : ∀ g ∈ routeComp (q := q) rt, Circ.Classical g := by
  intro g hg
  simp only [routeComp, List.mem_flatMap] at hg
  obtain ⟨b, _, hg⟩ := hg
  exact planeGComp_classical rt b g hg

lemma routeComp_elem : ∀ g ∈ routeComp (q := q) rt, g.Elem := by
  intro g hg
  simp only [routeComp, List.mem_flatMap] at hg
  obtain ⟨b, _, hg⟩ := hg
  exact planeGComp_elem rt b g hg

lemma listFn_netGComp_eq (z : Bits (Bank.RtW R h q rt.k)) :
    Circ.listFn (netGComp rt) z = Circ.listFn rt.netG z := by
  rw [netGComp, rt.listFn_switches (netComp rt.k) (netComp_ne rt.k) z,
    runSw_netComp_eq, rt.listFn_netG]

lemma listFn_netGComp_rev_eq (z : Bits (Bank.RtW R h q rt.k)) :
    Circ.listFn (netGComp rt).reverse z = Circ.listFn rt.netG.reverse z := by
  have h1 : Circ.listFn (netGComp rt) (Circ.listFn (netGComp rt).reverse z) = z := by
    have := Circ.listFn_reverse_apply (netGComp rt).reverse z
    rwa [List.reverse_reverse] at this
  calc Circ.listFn (netGComp rt).reverse z
      = Circ.listFn rt.netG.reverse (Circ.listFn rt.netG (Circ.listFn (netGComp rt).reverse z)) :=
        (Circ.listFn_reverse_apply rt.netG _).symm
    _ = Circ.listFn rt.netG.reverse
          (Circ.listFn (netGComp rt) (Circ.listFn (netGComp rt).reverse z)) := by
        rw [listFn_netGComp_eq]
    _ = Circ.listFn rt.netG.reverse z := by rw [h1]

lemma listFn_planeGComp_eq (b : Fin q) (z : Bits (Bank.RtW R h q rt.k)) :
    Circ.listFn (planeGComp rt b) z = Circ.listFn (rt.planeG b) z := by
  unfold planeGComp Bank.Router.planeG
  simp only [Circ.listFn_append, Function.comp_apply, cpGComp_eq, listFn_netGComp_eq,
    listFn_netGComp_rev_eq]

lemma listFn_routeComp_eq (z : Bits (Bank.RtW R h q rt.k)) :
    Circ.listFn (routeComp rt) z = Circ.listFn rt.route z := by
  have key : ∀ (l : List (Fin q)) (z : Bits (Bank.RtW R h q rt.k)),
      Circ.listFn (l.flatMap (planeGComp rt)) z = Circ.listFn (l.flatMap rt.planeG) z := by
    intro l
    induction l with
    | nil => intro _; rfl
    | cons b bs ih =>
      intro z
      simp only [List.flatMap_cons, Circ.listFn_append, Function.comp_apply,
        listFn_planeGComp_eq, ih]
  exact key (List.finRange q) z

lemma listOp_routeComp_eq :
    Circ.listOp (routeComp (q := q) rt) = Circ.listOp rt.route := by
  rw [Circ.listOp_classical _ (routeComp_classical rt),
    Circ.listOp_classical _ rt.route_classical]
  congr 1
  funext z
  exact listFn_routeComp_eq rt z

lemma length_netGComp : (netGComp (q := q) rt).length = 3 * (rt.k * 2 ^ rt.k) := by
  unfold netGComp
  rw [← length_netComp rt.k]
  generalize netComp rt.k = L
  induction L with
  | nil => rfl
  | cons s L ih => simp [List.flatMap_cons, Bank.fred, ih]; ring

lemma length_planeGComp (b : Fin q) :
    (planeGComp (q := q) rt b).length = 2 * h + 6 * (rt.k * 2 ^ rt.k) + 3 * R := by
  have hlk : ((rt.lkT (q := q) b).map Circ.tofOf).length = 3 * R := by
    simp only [List.length_map, Bank.Router.lkT, List.length_flatMap, List.length_cons,
      List.length_nil, List.map_const', List.sum_replicate, List.length_finRange, smul_eq_mul]
    ring
  simp only [planeGComp, List.length_append, List.length_reverse, cpGComp, List.length_map,
    List.length_finRange, length_netGComp, hlk]
  ring

lemma length_routeComp :
    (routeComp (q := q) rt).length = q * (2 * h + 6 * (rt.k * 2 ^ rt.k) + 3 * R) := by
  unfold routeComp
  rw [List.length_flatMap]
  simp only [length_planeGComp, List.map_const', List.sum_replicate, List.length_finRange,
    smul_eq_mul]

lemma tof_netGComp :
    ((netGComp (q := q) rt).map Gate.tof).sum = rt.k * 2 ^ rt.k := by
  unfold netGComp
  rw [← length_netComp rt.k]
  generalize netComp rt.k = L
  induction L with
  | nil => rfl
  | cons s L ih =>
    rw [List.flatMap_cons, List.map_append, List.sum_append, ih, List.length_cons]
    simp only [Bank.fred, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Gate.tof]
    omega

lemma tof_routeComp :
    ((routeComp (q := q) rt).map Gate.tof).sum = q * (2 * (rt.k * 2 ^ rt.k) + 3 * R) := by
  have hcp : ∀ b : Fin q, ((cpGComp (q := q) rt b).map Gate.tof).sum = 0 := by
    intro b; unfold cpGComp; simp [Function.comp_def, Gate.tof]
  have hlk : ∀ b : Fin q, (((rt.lkT (q := q) b).map Circ.tofOf).map Gate.tof).sum = 3 * R := by
    intro b
    have h1 : ((rt.lkT (q := q) b).map Circ.tofOf).map Gate.tof =
        (rt.lkT (q := q) b).map fun _ => 1 := by
      rw [List.map_map]; rfl
    rw [h1, List.map_const', List.sum_replicate, smul_eq_mul, mul_one, Bank.Router.lkT,
      List.length_flatMap]
    simp only [List.length_map, List.length_cons, List.length_nil, List.map_const',
      List.sum_replicate, List.length_finRange, smul_eq_mul]
    ring
  have hp : ∀ b : Fin q,
      ((planeGComp (q := q) rt b).map Gate.tof).sum = 2 * (rt.k * 2 ^ rt.k) + 3 * R := by
    intro b
    simp only [planeGComp, List.map_append, List.sum_append, List.map_reverse, List.sum_reverse,
      hcp, tof_netGComp, hlk]
    ring
  unfold routeComp
  rw [Bank.Router.sum_map_flatMap_nat]
  simp only [hp, List.map_const', List.sum_replicate, List.length_finRange, smul_eq_mul]

/-- Explicit validity of switch settings `sw` and enable flags `en` for one destination list `ℓ`. -/
def SideSettingsValid (ℓ : Fin h → Fin R) (sw : Bank.SwI rt.k → Bool)
    (en : Fin R → Fin 3 → Bool) : Prop :=
  ∃ (σ : Equiv.Perm (Fin rt.k → Bool)) (lk : Fin h → Fin 3),
    (∀ t, rt.nbr (ℓ t) (lk t) = σ (rt.src0 t)) ∧
    (∀ u : (Fin rt.k → Bool) → Bool, Bank.runSw sw (Bank.net rt.k) u = u ∘ σ.symm) ∧
    (∀ r l, en r l = decide (∃ t, ℓ t = r ∧ lk t = l))

/-- Generalized scatter semantics using explicit valid `(sw, en)` rather than `rt.swSet/enSet`. -/
theorem routeFn_bank_of_valid (z : Bits (Bank.RtW R h q rt.k)) (ℓ : Fin h → Fin R)
    (hℓ : Function.Injective ℓ) {sw : Bank.SwI rt.k → Bool} {en : Fin R → Fin 3 → Bool}
    (hval : SideSettingsValid rt ℓ sw en)
    (hsw : ∀ s, z (.sw s) = sw s) (hen : ∀ r l, z (.en r l) = en r l) (r : Fin R) (b : Fin q) :
    bv (rt.routeFn z (.bank r b)) =
      bv (z (.bank r b)) + ∑ j, if ℓ j = r then bv (z (.src j b)) else 0 := by
  obtain ⟨σ, lk, hnbr, hrun, henEq⟩ := hval
  simp only [Bank.Router.routeFn]
  rw [bv_xor]
  congr 1
  have hmid : ∀ p, rt.midAfter z b p = rt.cpv z b (σ.symm p) := by
    intro p
    unfold Bank.Router.midAfter
    have hc : (fun s => z (.sw s)) = sw := funext hsw
    rw [hc, hrun]
    rfl
  have hen' : ∀ l, z (.en r l) = decide (∃ j, ℓ j = r ∧ lk j = l) := fun l => by
    rw [hen, henEq]
  by_cases hr : ∃ j, ℓ j = r
  · obtain ⟨j, rfl⟩ := hr
    have hsum : (∑ j', if ℓ j' = ℓ j then bv (z (.src j' b)) else 0) = bv (z (.src j b)) := by
      rw [Finset.sum_eq_single j]
      · rw [if_pos rfl]
      · intro j' _ hj'
        rw [if_neg (fun h' => hj' (hℓ h'))]
      · simp
    rw [hsum]
    have hdec : ∀ l, decide (∃ j', ℓ j' = ℓ j ∧ lk j' = l) = decide (lk j = l) := by
      intro l
      congr 1
      apply propext
      constructor
      · rintro ⟨j', hj', hl⟩; rw [← hℓ hj']; exact hl
      · intro hl; exact ⟨j, rfl, hl⟩
    have hval' : rt.midAfter z b (rt.nbr (ℓ j) (lk j)) = z (.src j b) := by
      rw [hmid, hnbr, Equiv.symm_apply_apply, Bank.Router.cpv, rt.src0_injective.extend_apply]
    simp only [Bank.Router.linkVal, hen', hdec]
    rcases (show lk j = 0 ∨ lk j = 1 ∨ lk j = 2 by omega) with hl | hl | hl
    · rw [hl] at hval'; simp [hl, hval']
    · rw [hl] at hval'; simp [hl, hval']
    · rw [hl] at hval'; simp [hl, hval']
  · have hen0 : ∀ l, z (.en r l) = false := by
      intro l
      rw [hen' l]
      simp only [decide_eq_false_iff_not]
      rintro ⟨j, hj, _⟩
      exact hr ⟨j, hj⟩
    have hsum : (∑ j, if ℓ j = r then bv (z (.src j b)) else 0) = 0 :=
      Finset.sum_eq_zero fun j _ => if_neg fun h' => hr ⟨j, h'⟩
    rw [hsum]
    simp [Bank.Router.linkVal, hen0]

end RouteComp

/-! ### Part 4.3: Parameterized computable bank preparation (`preComp`) -/

section PreComp

variable {H : ℕ} {w : Fin H → ℕ} {M R q h K : ℕ}

/-- Pure computable left scatter wire embedding using `ancEC`. -/
def fLC (k : ℕ) : Bank.RtW R h q k → Bank.BatchW H w M R q h K (Bank.BatchW.ancN k R)
  | .bank r b => .bL r b
  | .src j b => .tA j b
  | .mid p => .anc (ancEC k R (.inl p))
  | .sw s => .anc (ancEC k R (.inr (.inl (.inl s))))
  | .en r l => .anc (ancEC k R (.inr (.inl (.inr (r, l)))))

/-- Pure computable right scatter wire embedding using `ancEC`. -/
def fRC (k : ℕ) : Bank.RtW R h q k → Bank.BatchW H w M R q h K (Bank.BatchW.ancN k R)
  | .bank r b => .bR r b
  | .src j b => .tB j b
  | .mid p => .anc (ancEC k R (.inl p))
  | .sw s => .anc (ancEC k R (.inr (.inr (.inl s))))
  | .en r l => .anc (ancEC k R (.inr (.inr (.inr (r, l)))))

lemma fLC_injective (k : ℕ) :
    Function.Injective (fLC (H := H) (w := w) (M := M) (R := R) (q := q) (h := h) (K := K) k) := by
  intro a b hab
  cases a <;> cases b <;> simp_all [fLC]

lemma fRC_injective (k : ℕ) :
    Function.Injective (fRC (H := H) (w := w) (M := M) (R := R) (q := q) (h := h) (K := K) k) := by
  intro a b hab
  cases a <;> cases b <;> simp_all [fRC]

/-- Validity of explicit settings `(swL, swR, enL, enR)` for bank `m` and router `rt`. -/
def ValidSettings (m : Fin M → Fin h → Fin R × Fin R) (rt : Bank.Router R h)
    (swL swR : Fin M → Bank.SwI rt.k → Bool)
    (enL enR : Fin M → Fin R → Fin 3 → Bool) : Prop :=
  ∀ a : Fin M,
    SideSettingsValid rt (Bank.BatchW.lstL m a) (swL a) (enL a) ∧
    SideSettingsValid rt (Bank.BatchW.lstR m a) (swR a) (enR a)

/-- Ancilla setting lookup from explicit `(swL, swR, enL, enR)`. -/
def ancSetOf {k : ℕ} (swL swR : Fin M → Bank.SwI k → Bool)
    (enL enR : Fin M → Fin R → Fin 3 → Bool) (a : Fin M) :
    Bank.BatchW.AncRole k R → Bool
  | .inl _ => false
  | .inr (.inl (.inl s)) => swL a s
  | .inr (.inl (.inr p)) => enL a p.1 p.2
  | .inr (.inr (.inl s)) => swR a s
  | .inr (.inr (.inr p)) => enR a p.1 p.2

/-- Indicators of alternatives whose explicit setting at shared ancilla `g` is `true`. -/
def srcAncOf {k : ℕ} (swL swR : Fin M → Bank.SwI k → Bool)
    (enL enR : Fin M → Fin R → Fin 3 → Bool) (g : Fin (Bank.BatchW.ancN k R)) :
    List (Bank.BatchW H w M R q h K (Bank.BatchW.ancN k R)) :=
  ((List.finRange M).filter fun a => ancSetOf swL swR enL enR a ((ancEC k R).symm g)).map
    Bank.BatchW.ind

/-- Explicit CNOT controls for every wire in `BatchW`. -/
def ctrlsOf {k : ℕ} (τ : Fin h ≃ Bank.TileIdx w q)
    (swL swR : Fin M → Bank.SwI k → Bool)
    (enL enR : Fin M → Fin R → Fin 3 → Bool) :
    Bank.BatchW H w M R q h K (Bank.BatchW.ancN k R) →
      List (Bank.BatchW H w M R q h K (Bank.BatchW.ancN k R))
  | .portA _ _ => []
  | .portB _ _ => []
  | .ind _ => []
  | .tA t i => Bank.BatchW.srcA τ t i
  | .tB t j => Bank.BatchW.srcB τ t j
  | .iL _ _ => []
  | .iR _ _ => []
  | .bL _ _ => []
  | .bR _ _ => []
  | .anc g => srcAncOf swL swR enL enR g

/-- Pure computable duplicate-free list of all active load target wires (`tA`, `tB`, `anc`). -/
def activeLoadTargets (H : ℕ) (w : Fin H → ℕ) (M R q h K ng : ℕ) :
    List (Bank.BatchW H w M R q h K ng) :=
  ((List.finRange h).flatMap fun t => (List.finRange q).map fun i => Bank.BatchW.tA t i) ++
  ((List.finRange h).flatMap fun t => (List.finRange q).map fun j => Bank.BatchW.tB t j) ++
  ((List.finRange ng).map fun g => Bank.BatchW.anc g)

lemma nodup_activeLoadTargets (H : ℕ) (w : Fin H → ℕ) (M R q h K ng : ℕ) :
    (activeLoadTargets H w M R q h K ng).Nodup := by
  have htA : ((List.finRange h).flatMap fun t =>
      (List.finRange q).map fun i => (Bank.BatchW.tA t i : Bank.BatchW H w M R q h K ng)).Nodup := by
    rw [List.nodup_flatMap]
    refine ⟨fun t _ => (List.nodup_finRange q).map (fun _ _ e => by cases e; rfl), ?_⟩
    refine (List.nodup_finRange h).pairwise_of_forall_ne fun t₁ _ t₂ _ hne => ?_
    rw [Function.onFun, List.disjoint_left]
    intro x hx₁ hx₂
    simp only [List.mem_map] at hx₁ hx₂
    obtain ⟨i₁, -, rfl⟩ := hx₁
    obtain ⟨i₂, -, he⟩ := hx₂
    exact hne (by cases he; rfl)
  have htB : ((List.finRange h).flatMap fun t =>
      (List.finRange q).map fun j => (Bank.BatchW.tB t j : Bank.BatchW H w M R q h K ng)).Nodup := by
    rw [List.nodup_flatMap]
    refine ⟨fun t _ => (List.nodup_finRange q).map (fun _ _ e => by cases e; rfl), ?_⟩
    refine (List.nodup_finRange h).pairwise_of_forall_ne fun t₁ _ t₂ _ hne => ?_
    rw [Function.onFun, List.disjoint_left]
    intro x hx₁ hx₂
    simp only [List.mem_map] at hx₁ hx₂
    obtain ⟨i₁, -, rfl⟩ := hx₁
    obtain ⟨i₂, -, he⟩ := hx₂
    exact hne (by cases he; rfl)
  have hanc : ((List.finRange ng).map fun g =>
      (Bank.BatchW.anc g : Bank.BatchW H w M R q h K ng)).Nodup :=
    (List.nodup_finRange ng).map (fun _ _ e => by cases e; rfl)
  unfold activeLoadTargets
  rw [List.nodup_append, List.nodup_append]
  refine ⟨⟨htA, htB, ?_⟩, hanc, ?_⟩
  · intro x hx y hy h
    simp only [List.mem_flatMap, List.mem_map] at hx hy
    obtain ⟨_, _, _, _, rfl⟩ := hx
    obtain ⟨_, _, _, _, rfl⟩ := hy
    cases h
  · intro x hx y hy h
    simp only [List.mem_append, List.mem_flatMap, List.mem_map] at hx
    simp only [List.mem_map] at hy
    obtain ⟨_, _, rfl⟩ := hy
    rcases hx with ⟨_, _, _, _, rfl⟩ | ⟨_, _, _, _, rfl⟩ <;> cases h

lemma mem_activeLoadTargets_of_ctrlsOf_ne_nil {k : ℕ} (τ : Fin h ≃ Bank.TileIdx w q)
    (swL swR : Fin M → Bank.SwI k → Bool) (enL enR : Fin M → Fin R → Fin 3 → Bool)
    (u : Bank.BatchW H w M R q h K (Bank.BatchW.ancN k R))
    (hu : ctrlsOf τ swL swR enL enR u ≠ []) :
    u ∈ activeLoadTargets H w M R q h K (Bank.BatchW.ancN k R) := by
  cases u with
  | tA t i =>
      unfold activeLoadTargets
      simp only [List.mem_append, List.mem_flatMap, List.mem_map, List.mem_finRange, true_and]
      exact Or.inl (Or.inl ⟨t, i, rfl⟩)
  | tB t j =>
      unfold activeLoadTargets
      simp only [List.mem_append, List.mem_flatMap, List.mem_map, List.mem_finRange, true_and]
      exact Or.inl (Or.inr ⟨t, j, rfl⟩)
  | anc g =>
      unfold activeLoadTargets
      simp only [List.mem_append, List.mem_map, List.mem_finRange, true_and]
      exact Or.inr ⟨g, rfl⟩
  | _ => exact absurd rfl hu

/-- Pure computable CNOT load layer using `activeLoadTargets` and explicit settings. -/
def loadsComp {k : ℕ} (τ : Fin h ≃ Bank.TileIdx w q)
    (swL swR : Fin M → Bank.SwI k → Bool)
    (enL enR : Fin M → Fin R → Fin 3 → Bool) :
    List (Gate (Bank.BatchW H w M R q h K (Bank.BatchW.ancN k R))) :=
  Circ.xorInto (activeLoadTargets H w M R q h K (Bank.BatchW.ancN k R))
    (ctrlsOf τ swL swR enL enR)

/-- Pure computable parameterized bank preparation: `loadsComp`, left scatter, right scatter. -/
def preComp (τ : Fin h ≃ Bank.TileIdx w q) (rt : Bank.Router R h)
    (swL swR : Fin M → Bank.SwI rt.k → Bool)
    (enL enR : Fin M → Fin R → Fin 3 → Bool) :
    List (Gate (Bank.BatchW H w M R q h K (Bank.BatchW.ancN rt.k R))) :=
  loadsComp (K := K) τ swL swR enL enR ++
    (routeComp rt).map (Gate.map (fLC rt.k)) ++
    (routeComp rt).map (Gate.map (fRC rt.k))

lemma ctrlsOf_ctrlsOf {k : ℕ} (τ : Fin h ≃ Bank.TileIdx w q)
    (swL swR : Fin M → Bank.SwI k → Bool) (enL enR : Fin M → Fin R → Fin 3 → Bool)
    (v : Bank.BatchW H w M R q h K (Bank.BatchW.ancN k R)) :
    ∀ c ∈ ctrlsOf τ swL swR enL enR v, ctrlsOf τ swL swR enL enR c = [] := by
  intro c hc
  cases v with
  | tA t i =>
      simp only [ctrlsOf, Bank.BatchW.srcA] at hc
      split_ifs at hc
      · simp only [List.mem_singleton] at hc; subst hc; rfl
      · simp at hc
  | tB t j =>
      simp only [ctrlsOf, Bank.BatchW.srcB] at hc
      split_ifs at hc
      · simp only [List.mem_singleton] at hc; subst hc; rfl
      · simp at hc
  | anc g =>
      simp only [ctrlsOf, srcAncOf, List.mem_map] at hc
      obtain ⟨_, _, rfl⟩ := hc
      rfl
  | _ => simp [ctrlsOf] at hc

lemma loadsComp_elem {k : ℕ} (τ : Fin h ≃ Bank.TileIdx w q)
    (swL swR : Fin M → Bank.SwI k → Bool) (enL enR : Fin M → Fin R → Fin 3 → Bool) :
    ∀ g ∈ loadsComp (K := K) τ swL swR enL enR, g.Elem := by
  intro g hg
  simp only [loadsComp, Circ.xorInto, List.mem_flatMap, List.mem_map] at hg
  obtain ⟨v, _, c, hc, rfl⟩ := hg
  show c ≠ v
  intro hcv
  subst hcv
  have h0 := ctrlsOf_ctrlsOf τ swL swR enL enR c c hc
  rw [h0] at hc
  simp at hc

lemma preComp_elem (τ : Fin h ≃ Bank.TileIdx w q) (rt : Bank.Router R h)
    (swL swR : Fin M → Bank.SwI rt.k → Bool) (enL enR : Fin M → Fin R → Fin 3 → Bool) :
    ∀ g ∈ preComp (K := K) τ rt swL swR enL enR, g.Elem := by
  intro g hg
  simp only [preComp, List.mem_append, List.mem_map] at hg
  rcases hg with (hg | ⟨g', hg', rfl⟩) | ⟨g', hg', rfl⟩
  · exact loadsComp_elem τ swL swR enL enR g hg
  · exact (routeComp_elem rt g' hg').map (fLC_injective rt.k)
  · exact (routeComp_elem rt g' hg').map (fRC_injective rt.k)

lemma preComp_classical (τ : Fin h ≃ Bank.TileIdx w q) (rt : Bank.Router R h)
    (swL swR : Fin M → Bank.SwI rt.k → Bool) (enL enR : Fin M → Fin R → Fin 3 → Bool) :
    ∀ g ∈ preComp (K := K) τ rt swL swR enL enR, Circ.Classical g := by
  intro g hg
  simp only [preComp, List.mem_append, List.mem_map] at hg
  rcases hg with (hg | ⟨g', hg', rfl⟩) | ⟨g', hg', rfl⟩
  · exact Circ.xorInto_classical _ _ g hg
  · have := routeComp_classical rt g' hg'; cases g' <;> trivial
  · have := routeComp_classical rt g' hg'; cases g' <;> trivial

lemma preComp_reverse_mul (τ : Fin h ≃ Bank.TileIdx w q) (rt : Bank.Router R h)
    (swL swR : Fin M → Bank.SwI rt.k → Bool) (enL enR : Fin M → Fin R → Fin 3 → Bool) :
    Circ.listOp (preComp (K := K) τ rt swL swR enL enR).reverse *
      Circ.listOp (preComp (K := K) τ rt swL swR enL enR) = 1 :=
  listOp_reverse_mul fun g hg => (preComp_classical τ rt swL swR enL enR g hg).op_mul_self

lemma length_loadsComp_le {k : ℕ} (τ : Fin h ≃ Bank.TileIdx w q)
    (swL swR : Fin M → Bank.SwI k → Bool) (enL enR : Fin M → Fin R → Fin 3 → Bool) :
    (loadsComp (K := K) τ swL swR enL enR).length ≤
      2 * (h * q) + Bank.BatchW.ancN k R * M := by
  unfold loadsComp Circ.xorInto activeLoadTargets
  simp only [List.flatMap_append, List.length_append, List.length_flatMap, List.length_map]
  have h1 : ((List.finRange h).map fun t =>
      ((List.finRange q).map fun i =>
        (ctrlsOf (K := K) τ swL swR enL enR (.tA t i)).length).sum).sum ≤ h * q := by
    calc _ ≤ ((List.finRange h).map fun _ => ((List.finRange q).map fun _ => 1).sum).sum := by
          apply List.sum_le_sum
          intro t _
          apply List.sum_le_sum
          intro i _
          simp only [ctrlsOf, Bank.BatchW.srcA]
          split_ifs <;> simp
      _ = h * q := by simp
  have h2 : ((List.finRange h).map fun t =>
      ((List.finRange q).map fun j =>
        (ctrlsOf (K := K) τ swL swR enL enR (.tB t j)).length).sum).sum ≤ h * q := by
    calc _ ≤ ((List.finRange h).map fun _ => ((List.finRange q).map fun _ => 1).sum).sum := by
          apply List.sum_le_sum
          intro t _
          apply List.sum_le_sum
          intro j _
          simp only [ctrlsOf, Bank.BatchW.srcB]
          split_ifs <;> simp
      _ = h * q := by simp
  have h3 : ((List.finRange (Bank.BatchW.ancN k R)).map fun g =>
      (ctrlsOf (K := K) τ swL swR enL enR (.anc g)).length).sum ≤ Bank.BatchW.ancN k R * M := by
    calc _ ≤ ((List.finRange (Bank.BatchW.ancN k R)).map fun _ => M).sum := by
          apply List.sum_le_sum
          intro g _
          simp only [ctrlsOf, srcAncOf, List.length_map]
          exact (List.length_filter_le _ _).trans (by simp)
      _ = Bank.BatchW.ancN k R * M := by simp
  have hA : (((List.finRange h).flatMap fun t =>
      (List.finRange q).map fun i => (Bank.BatchW.tA t i :
        Bank.BatchW H w M R q h K (Bank.BatchW.ancN k R))).map
      fun v => (ctrlsOf τ swL swR enL enR v).length).sum =
      ((List.finRange h).map fun t =>
        ((List.finRange q).map fun i =>
          (ctrlsOf (K := K) τ swL swR enL enR (.tA t i)).length).sum).sum := by
    rw [List.map_flatMap, Prop21.sum_flatMap_eq]
    congr 1
    refine List.map_congr_left fun t _ => ?_
    rw [List.map_map]; rfl
  have hB : (((List.finRange h).flatMap fun t =>
      (List.finRange q).map fun j => (Bank.BatchW.tB t j :
        Bank.BatchW H w M R q h K (Bank.BatchW.ancN k R))).map
      fun v => (ctrlsOf τ swL swR enL enR v).length).sum =
      ((List.finRange h).map fun t =>
        ((List.finRange q).map fun j =>
          (ctrlsOf (K := K) τ swL swR enL enR (.tB t j)).length).sum).sum := by
    rw [List.map_flatMap, Prop21.sum_flatMap_eq]
    congr 1
    refine List.map_congr_left fun t _ => ?_
    rw [List.map_map]; rfl
  have hC : (((List.finRange (Bank.BatchW.ancN k R)).map fun g =>
      (Bank.BatchW.anc g : Bank.BatchW H w M R q h K (Bank.BatchW.ancN k R))).map
      fun v => (ctrlsOf τ swL swR enL enR v).length).sum =
      ((List.finRange (Bank.BatchW.ancN k R)).map fun g =>
        (ctrlsOf (K := K) τ swL swR enL enR (.anc g)).length).sum := by
    rw [List.map_map]; rfl
  rw [hA, hB, hC]
  omega

lemma tof_loadsComp {k : ℕ} (τ : Fin h ≃ Bank.TileIdx w q)
    (swL swR : Fin M → Bank.SwI k → Bool) (enL enR : Fin M → Fin R → Fin 3 → Bool) :
    ((loadsComp (K := K) τ swL swR enL enR).map Gate.tof).sum = 0 := by
  apply List.sum_eq_zero
  intro x hx
  simp only [List.mem_map] at hx
  obtain ⟨g, hg, rfl⟩ := hx
  simp only [loadsComp, Circ.xorInto, List.mem_flatMap, List.mem_map] at hg
  obtain ⟨_, _, _, _, rfl⟩ := hg
  rfl

lemma length_preComp_le (τ : Fin h ≃ Bank.TileIdx w q) (rt : Bank.Router R h)
    (swL swR : Fin M → Bank.SwI rt.k → Bool) (enL enR : Fin M → Fin R → Fin 3 → Bool) :
    (preComp (K := K) τ rt swL swR enL enR).length ≤
      (2 * (h * q) + 2 * (q * (2 * h + 6 * (rt.k * 2 ^ rt.k) + 3 * R))) +
        Bank.BatchW.ancN rt.k R * M := by
  have hL := length_loadsComp_le (K := K) τ swL swR enL enR
  simp only [preComp, List.length_append, List.length_map, length_routeComp]
  omega

lemma tof_preComp (τ : Fin h ≃ Bank.TileIdx w q) (rt : Bank.Router R h)
    (swL swR : Fin M → Bank.SwI rt.k → Bool) (enL enR : Fin M → Fin R → Fin 3 → Bool) :
    ((preComp (K := K) τ rt swL swR enL enR).map Gate.tof).sum =
      2 * (q * (2 * (rt.k * 2 ^ rt.k) + 3 * R)) := by
  have hm : ∀ (f : Bank.RtW R h q rt.k → Bank.BatchW H w M R q h K (Bank.BatchW.ancN rt.k R)),
      (((routeComp rt).map (Gate.map f)).map Gate.tof).sum =
        q * (2 * (rt.k * 2 ^ rt.k) + 3 * R) := by
    intro f
    rw [List.map_map]
    have e : Gate.tof ∘ Gate.map f = Gate.tof := funext fun g => Gate.tof_map f g
    rw [e, tof_routeComp]
  simp only [preComp, List.map_append, List.sum_append, tof_loadsComp, hm]
  ring

/-! ### Part 4.4: Semantics of `preComp` and `bank_event_dep_comp` -/

lemma listFn_loadsComp {k : ℕ} (τ : Fin h ≃ Bank.TileIdx w q)
    (swL swR : Fin M → Bank.SwI k → Bool) (enL enR : Fin M → Fin R → Fin 3 → Bool)
    (z : Bits (Bank.BatchW H w M R q h K (Bank.BatchW.ancN k R)))
    (u : Bank.BatchW H w M R q h K (Bank.BatchW.ancN k R)) :
    Circ.listFn (loadsComp τ swL swR enL enR) z u =
      xor (z u) (Circ.xorList z (ctrlsOf τ swL swR enL enR u)) := by
  rw [loadsComp, Circ.listFn_xorInto _ (ctrlsOf_ctrlsOf τ swL swR enL enR) _
    (nodup_activeLoadTargets _ _ _ _ _ _ _ _)]
  by_cases hu : u ∈ activeLoadTargets H w M R q h K (Bank.BatchW.ancN k R)
  · rw [if_pos hu]
  · rw [if_neg hu]
    have hnil : ctrlsOf τ swL swR enL enR u = [] := by
      by_contra hne
      exact hu (mem_activeLoadTargets_of_ctrlsOf_ne_nil τ swL swR enL enR u hne)
    rw [hnil]; simp [Circ.xorList]

lemma loadsComp_of_ctrlsOf_nil {k : ℕ} (τ : Fin h ≃ Bank.TileIdx w q)
    (swL swR : Fin M → Bank.SwI k → Bool) (enL enR : Fin M → Fin R → Fin 3 → Bool)
    (z : Bits (Bank.BatchW H w M R q h K (Bank.BatchW.ancN k R)))
    (u : Bank.BatchW H w M R q h K (Bank.BatchW.ancN k R))
    (hu : ctrlsOf τ swL swR enL enR u = []) :
    Circ.listFn (loadsComp τ swL swR enL enR) z u = z u := by
  rw [listFn_loadsComp, hu]; simp [Circ.xorList]

lemma loadsComp_tA {k : ℕ} (τ : Fin h ≃ Bank.TileIdx w q)
    (swL swR : Fin M → Bank.SwI k → Bool) (enL enR : Fin M → Fin R → Fin 3 → Bool)
    {z : Bits (Bank.BatchW H w M R q h K (Bank.BatchW.ancN k R))}
    (hz : Bank.BatchW.Clean z) (t : Fin h) (i : Fin q) :
    Circ.listFn (loadsComp τ swL swR enL enR) z (.tA t i) =
      Bank.blockBits q (z ∘ Bank.BatchW.portA (τ t).1) (τ t).2.1 i := by
  rw [listFn_loadsComp, hz.1 t i]
  simp only [ctrlsOf, Bank.BatchW.srcA, Bank.blockBits]
  split_ifs <;> simp [Circ.xorList]

lemma loadsComp_tB {k : ℕ} (τ : Fin h ≃ Bank.TileIdx w q)
    (swL swR : Fin M → Bank.SwI k → Bool) (enL enR : Fin M → Fin R → Fin 3 → Bool)
    {z : Bits (Bank.BatchW H w M R q h K (Bank.BatchW.ancN k R))}
    (hz : Bank.BatchW.Clean z) (t : Fin h) (j : Fin q) :
    Circ.listFn (loadsComp τ swL swR enL enR) z (.tB t j) =
      Bank.blockBits q (z ∘ Bank.BatchW.portB (τ t).1) (τ t).2.2 j := by
  rw [listFn_loadsComp, hz.2.1 t j]
  simp only [ctrlsOf, Bank.BatchW.srcB, Bank.blockBits]
  split_ifs <;> simp [Circ.xorList]

lemma loadsComp_anc {k : ℕ} (τ : Fin h ≃ Bank.TileIdx w q)
    (swL swR : Fin M → Bank.SwI k → Bool) (enL enR : Fin M → Fin R → Fin 3 → Bool)
    {z : Bits (Bank.BatchW H w M R q h K (Bank.BatchW.ancN k R))}
    (hz : Bank.BatchW.Clean z) {a : Fin M} (ha : Bank.BatchW.OneHot z a)
    (x : Bank.BatchW.AncRole k R) :
    Circ.listFn (loadsComp τ swL swR enL enR) z (.anc (ancEC k R x)) =
      ancSetOf swL swR enL enR a x := by
  rw [listFn_loadsComp, hz.2.2.2.2.2.2 _]
  simp only [ctrlsOf, srcAncOf, Equiv.symm_apply_apply]
  rw [Circ.xorList_onehot_fin Bank.BatchW.ind z a ha _ ((List.nodup_finRange M).filter _)]
  simp [List.mem_filter]

/-- Basis map of the left scatter using `fLC`. -/
noncomputable def rtLFnC (rt : Bank.Router R h)
    (z : Bits (Bank.BatchW H w M R q h K (Bank.BatchW.ancN rt.k R))) :
    Bits (Bank.BatchW H w M R q h K (Bank.BatchW.ancN rt.k R)) :=
  Function.extend (fLC rt.k) (rt.routeFn (z ∘ fLC rt.k)) z

/-- Basis map of the right scatter using `fRC`. -/
noncomputable def rtRFnC (rt : Bank.Router R h)
    (z : Bits (Bank.BatchW H w M R q h K (Bank.BatchW.ancN rt.k R))) :
    Bits (Bank.BatchW H w M R q h K (Bank.BatchW.ancN rt.k R)) :=
  Function.extend (fRC rt.k) (rt.routeFn (z ∘ fRC rt.k)) z

lemma rtLFnC_of_ne (rt : Bank.Router R h)
    (z : Bits (Bank.BatchW H w M R q h K (Bank.BatchW.ancN rt.k R)))
    (v : Bank.BatchW H w M R q h K (Bank.BatchW.ancN rt.k R))
    (hv : ∀ r b, Bank.BatchW.bL r b ≠ v) : rtLFnC rt z v = z v := by
  by_cases hex : ∃ x, fLC rt.k x = v
  · obtain ⟨x, rfl⟩ := hex
    rw [rtLFnC, (fLC_injective rt.k).extend_apply]
    cases x with
    | bank r b => exact absurd rfl (hv r b)
    | _ => rfl
  · rw [rtLFnC, Function.extend_apply' _ _ _ hex]

lemma rtRFnC_of_ne (rt : Bank.Router R h)
    (z : Bits (Bank.BatchW H w M R q h K (Bank.BatchW.ancN rt.k R)))
    (v : Bank.BatchW H w M R q h K (Bank.BatchW.ancN rt.k R))
    (hv : ∀ r b, Bank.BatchW.bR r b ≠ v) : rtRFnC rt z v = z v := by
  by_cases hex : ∃ x, fRC rt.k x = v
  · obtain ⟨x, rfl⟩ := hex
    rw [rtRFnC, (fRC_injective rt.k).extend_apply]
    cases x with
    | bank r b => exact absurd rfl (hv r b)
    | _ => rfl
  · rw [rtRFnC, Function.extend_apply' _ _ _ hex]

lemma rtLFnC_bL (rt : Bank.Router R h)
    (z : Bits (Bank.BatchW H w M R q h K (Bank.BatchW.ancN rt.k R))) (r : Fin R) (i : Fin q) :
    rtLFnC rt z (.bL r i) = rt.routeFn (z ∘ fLC rt.k) (.bank r i) := by
  rw [show (Bank.BatchW.bL r i : Bank.BatchW H w M R q h K (Bank.BatchW.ancN rt.k R)) =
      fLC rt.k (.bank r i) from rfl, rtLFnC, (fLC_injective rt.k).extend_apply]

lemma rtRFnC_bR (rt : Bank.Router R h)
    (z : Bits (Bank.BatchW H w M R q h K (Bank.BatchW.ancN rt.k R))) (r : Fin R) (j : Fin q) :
    rtRFnC rt z (.bR r j) = rt.routeFn (z ∘ fRC rt.k) (.bank r j) := by
  rw [show (Bank.BatchW.bR r j : Bank.BatchW H w M R q h K (Bank.BatchW.ancN rt.k R)) =
      fRC rt.k (.bank r j) from rfl, rtRFnC, (fRC_injective rt.k).extend_apply]

lemma actsAs_routeComp (rt : Bank.Router R h) :
    Circ.ActsAs (routeComp (q := q) rt) rt.Clean rt.routeFn := by
  intro z hz z'
  rw [listOp_routeComp_eq]
  exact rt.actsAs_route (q := q) z hz z'

theorem actsAs_preComp (τ : Fin h ≃ Bank.TileIdx w q) (rt : Bank.Router R h)
    (swL swR : Fin M → Bank.SwI rt.k → Bool) (enL enR : Fin M → Fin R → Fin 3 → Bool) :
    Circ.ActsAs (preComp (K := K) τ rt swL swR enL enR) Bank.BatchW.Good
      (fun z => rtRFnC rt (rtLFnC rt (Circ.listFn (loadsComp τ swL swR enL enR) z))) := by
  have h1 : Circ.ActsAs (loadsComp (K := K) τ swL swR enL enR) Bank.BatchW.Good
      (Circ.listFn (loadsComp τ swL swR enL enR)) :=
    Circ.ActsAs.of_classical (Circ.xorInto_classical _ _) fun _ _ => rfl
  have h2 := Circ.ActsAs.map (fLC_injective (H := H) (w := w) (M := M) (K := K) rt.k)
    (actsAs_routeComp (q := q) rt)
  have h3 := Circ.ActsAs.map (fRC_injective (H := H) (w := w) (M := M) (K := K) rt.k)
    (actsAs_routeComp (q := q) rt)
  have hc1 : ∀ z, Bank.BatchW.Good z →
      rt.Clean (Circ.listFn (loadsComp (K := K) τ swL swR enL enR) z ∘ fLC rt.k) := by
    rintro z ⟨hc, a, ha⟩ p
    show Circ.listFn (loadsComp τ swL swR enL enR) z (.anc (ancEC rt.k R (.inl p))) = false
    rw [loadsComp_anc τ swL swR enL enR hc ha]; rfl
  have hc2 : ∀ z, Bank.BatchW.Good z →
      rt.Clean (rtLFnC rt (Circ.listFn (loadsComp (K := K) τ swL swR enL enR) z) ∘ fRC rt.k) := by
    rintro z ⟨hc, a, ha⟩ p
    show rtLFnC rt (Circ.listFn (loadsComp τ swL swR enL enR) z)
      (.anc (ancEC rt.k R (.inl p))) = false
    rw [rtLFnC_of_ne rt _ _ (fun _ _ => by simp), loadsComp_anc τ swL swR enL enR hc ha]; rfl
  exact ((h1.append h2 hc1).append h3 hc2).congr (fun _ hz => hz) (fun _ _ => rfl)

lemma final_bLC (τ : Fin h ≃ Bank.TileIdx w q) (m : Fin M → Fin h → Fin R × Fin R)
    (rt : Bank.Router R h) (swL swR : Fin M → Bank.SwI rt.k → Bool)
    (enL enR : Fin M → Fin R → Fin 3 → Bool)
    (hm : Bank.IsBank m) (hval : ValidSettings m rt swL swR enL enR)
    {z : Bits (Bank.BatchW H w M R q h K (Bank.BatchW.ancN rt.k R))}
    (hz : Bank.BatchW.Clean z) {a : Fin M} (ha : Bank.BatchW.OneHot z a) (r : Fin R) (i : Fin q) :
    bv (rtRFnC rt (rtLFnC rt (Circ.listFn (loadsComp τ swL swR enL enR) z)) (.bL r i)) =
      ∑ t, if (m a t).1 = r then bv (Bank.blockBits q (z ∘ Bank.BatchW.portA (τ t).1) (τ t).2.1 i)
        else 0 := by
  have hsw : ∀ s, (Circ.listFn (loadsComp τ swL swR enL enR) z ∘ fLC rt.k) (.sw s) = swL a s := by
    intro s
    show Circ.listFn (loadsComp τ swL swR enL enR) z
      (.anc (ancEC rt.k R (.inr (.inl (.inl s))))) = _
    rw [loadsComp_anc τ swL swR enL enR hz ha]; rfl
  have hen : ∀ r' l, (Circ.listFn (loadsComp τ swL swR enL enR) z ∘ fLC rt.k) (.en r' l) =
      enL a r' l := by
    intro r' l
    show Circ.listFn (loadsComp τ swL swR enL enR) z
      (.anc (ancEC rt.k R (.inr (.inl (.inr (r', l)))))) = _
    rw [loadsComp_anc τ swL swR enL enR hz ha]; rfl
  rw [rtRFnC_of_ne rt _ _ (fun _ _ => by simp), rtLFnC_bL,
    routeFn_bank_of_valid rt _ (Bank.BatchW.lstL m a) (hm.left_inj a) (hval a).1 hsw hen]
  have hb : (Circ.listFn (loadsComp τ swL swR enL enR) z ∘ fLC rt.k) (.bank r i) = false := by
    show Circ.listFn (loadsComp τ swL swR enL enR) z (.bL r i) = false
    rw [loadsComp_of_ctrlsOf_nil τ swL swR enL enR z _ rfl]
    exact hz.2.2.2.2.1 r i
  rw [hb, bv_false, zero_add]
  refine Finset.sum_congr rfl fun t _ => ?_
  have hs : (Circ.listFn (loadsComp τ swL swR enL enR) z ∘ fLC rt.k) (.src t i) =
      Bank.blockBits q (z ∘ Bank.BatchW.portA (τ t).1) (τ t).2.1 i :=
    loadsComp_tA τ swL swR enL enR hz t i
  rw [hs]; rfl

lemma final_bRC (τ : Fin h ≃ Bank.TileIdx w q) (m : Fin M → Fin h → Fin R × Fin R)
    (rt : Bank.Router R h) (swL swR : Fin M → Bank.SwI rt.k → Bool)
    (enL enR : Fin M → Fin R → Fin 3 → Bool)
    (hm : Bank.IsBank m) (hval : ValidSettings m rt swL swR enL enR)
    {z : Bits (Bank.BatchW H w M R q h K (Bank.BatchW.ancN rt.k R))}
    (hz : Bank.BatchW.Clean z) {a : Fin M} (ha : Bank.BatchW.OneHot z a) (r : Fin R) (j : Fin q) :
    bv (rtRFnC rt (rtLFnC rt (Circ.listFn (loadsComp τ swL swR enL enR) z)) (.bR r j)) =
      ∑ t, if (m a t).2 = r then bv (Bank.blockBits q (z ∘ Bank.BatchW.portB (τ t).1) (τ t).2.2 j)
        else 0 := by
  have hsw : ∀ s, (rtLFnC rt (Circ.listFn (loadsComp τ swL swR enL enR) z) ∘ fRC rt.k) (.sw s) =
      swR a s := by
    intro s
    show rtLFnC rt (Circ.listFn (loadsComp τ swL swR enL enR) z)
      (.anc (ancEC rt.k R (.inr (.inr (.inl s))))) = _
    rw [rtLFnC_of_ne rt _ _ (fun _ _ => by simp), loadsComp_anc τ swL swR enL enR hz ha]; rfl
  have hen : ∀ r' l,
      (rtLFnC rt (Circ.listFn (loadsComp τ swL swR enL enR) z) ∘ fRC rt.k) (.en r' l) =
      enR a r' l := by
    intro r' l
    show rtLFnC rt (Circ.listFn (loadsComp τ swL swR enL enR) z)
      (.anc (ancEC rt.k R (.inr (.inr (.inr (r', l)))))) = _
    rw [rtLFnC_of_ne rt _ _ (fun _ _ => by simp), loadsComp_anc τ swL swR enL enR hz ha]; rfl
  rw [rtRFnC_bR, routeFn_bank_of_valid rt _ (Bank.BatchW.lstR m a) (hm.right_inj a) (hval a).2
    hsw hen]
  have hb : (rtLFnC rt (Circ.listFn (loadsComp τ swL swR enL enR) z) ∘ fRC rt.k) (.bank r j) =
      false := by
    show rtLFnC rt (Circ.listFn (loadsComp τ swL swR enL enR) z) (.bR r j) = false
    rw [rtLFnC_of_ne rt _ _ (fun _ _ => by simp), loadsComp_of_ctrlsOf_nil τ swL swR enL enR z _ rfl]
    exact hz.2.2.2.2.2.1 r j
  rw [hb, bv_false, zero_add]
  refine Finset.sum_congr rfl fun t _ => ?_
  have hs : (rtLFnC rt (Circ.listFn (loadsComp τ swL swR enL enR) z) ∘ fRC rt.k) (.src t j) =
      Bank.blockBits q (z ∘ Bank.BatchW.portB (τ t).1) (τ t).2.2 j := by
    show rtLFnC rt (Circ.listFn (loadsComp τ swL swR enL enR) z) (.tB t j) = _
    rw [rtLFnC_of_ne rt _ _ (fun _ _ => by simp), loadsComp_tB τ swL swR enL enR hz t j]
  rw [hs]; rfl

theorem phase_final_comp (τ : Fin h ≃ Bank.TileIdx w q) (m : Fin M → Fin h → Fin R × Fin R)
    (rt : Bank.Router R h) (swL swR : Fin M → Bank.SwI rt.k → Bool)
    (enL enR : Fin M → Fin R → Fin 3 → Bool)
    (F : Fin M → (e : Fin H) → Matrix (Fin (w e)) (Fin (w e)) (ZMod 2))
    (hm : Bank.IsBank m) (hval : ValidSettings m rt swL swR enL enR) (hq : 0 < q)
    {z : Bits (Bank.BatchW H w M R q h K (Bank.BatchW.ancN rt.k R))}
    (hz : Bank.BatchW.Clean z) {a : Fin M} (ha : Bank.BatchW.OneHot z a) :
    Circ.zbil (Bank.BatchW.Fhat τ m F)
        (rtRFnC rt (rtLFnC rt (Circ.listFn (loadsComp τ swL swR enL enR) z)) ∘ Bank.BatchW.bankL)
        (rtRFnC rt (rtLFnC rt (Circ.listFn (loadsComp τ swL swR enL enR) z)) ∘ Bank.BatchW.bankR) =
      ∑ e, Circ.zbil (F a e) (z ∘ Bank.BatchW.portA e) (z ∘ Bank.BatchW.portB e) := by
  set zf := rtRFnC rt (rtLFnC rt (Circ.listFn (loadsComp τ swL swR enL enR) z)) with hzf
  have hre : Circ.zbil (Bank.BatchW.Fhat τ m F) (zf ∘ Bank.BatchW.bankL) (zf ∘ Bank.BatchW.bankR) =
      ∑ p : Fin R × Fin q, ∑ p' : Fin R × Fin q,
        Bank.BatchW.Fhat0 τ m F p p' * bv (zf (.bL p.1 p.2)) * bv (zf (.bR p'.1 p'.2)) := by
    unfold Circ.zbil
    rw [← Equiv.sum_comp finProdFinEquiv]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [← Equiv.sum_comp finProdFinEquiv]
    refine Finset.sum_congr rfl fun p' _ => ?_
    simp [Bank.BatchW.Fhat, Bank.BatchW.bankL, Bank.BatchW.bankR]
  rw [hre, Bank.BatchW.bank_phase τ m F hm a
    (fun p => bv (zf (.bL p.1 p.2))) (fun p => bv (zf (.bR p.1 p.2)))
    (fun t i => bv (Bank.blockBits q (z ∘ Bank.BatchW.portA (τ t).1) (τ t).2.1 i))
    (fun t j => bv (Bank.blockBits q (z ∘ Bank.BatchW.portB (τ t).1) (τ t).2.2 j))
    (fun p => final_bLC τ m rt swL swR enL enR hm hval hz ha p.1 p.2)
    (fun p => final_bRC τ m rt swL swR enL enR hm hval hz ha p.1 p.2)]
  calc ∑ t, ∑ i, ∑ j, Bank.BatchW.tileOf τ F a t i j *
          bv (Bank.blockBits q (z ∘ Bank.BatchW.portA (τ t).1) (τ t).2.1 i) *
          bv (Bank.blockBits q (z ∘ Bank.BatchW.portB (τ t).1) (τ t).2.2 j)
      = ∑ s : Bank.TileIdx w q, Circ.zbil (Bank.tileMat q (F a s.1) s.2.1 s.2.2)
          (Bank.blockBits q (z ∘ Bank.BatchW.portA s.1) s.2.1)
          (Bank.blockBits q (z ∘ Bank.BatchW.portB s.1) s.2.2) :=
        Equiv.sum_comp τ (fun s : Bank.TileIdx w q =>
          Circ.zbil (Bank.tileMat q (F a s.1) s.2.1 s.2.2)
            (Bank.blockBits q (z ∘ Bank.BatchW.portA s.1) s.2.1)
            (Bank.blockBits q (z ∘ Bank.BatchW.portB s.1) s.2.2))
    _ = ∑ e, ∑ I : Fin (Bank.nblk (w e) q), ∑ J : Fin (Bank.nblk (w e) q),
          Circ.zbil (Bank.tileMat q (F a e) I J)
            (Bank.blockBits q (z ∘ Bank.BatchW.portA e) I)
            (Bank.blockBits q (z ∘ Bank.BatchW.portB e) J) := by
        rw [Fintype.sum_sigma]
        refine Finset.sum_congr rfl fun e _ => Fintype.sum_prod_type _
    _ = ∑ e, Circ.zbil (F a e) (z ∘ Bank.BatchW.portA e) (z ∘ Bank.BatchW.portB e) := by
        refine Finset.sum_congr rfl fun e _ => Bank.zbil_tiles hq (F a e) _ _

/-- Parameterized analogue of `Bank.BatchW.bank_event_dep` for `preComp`. -/
theorem bank_event_dep_comp {ι : Type*} [Fintype ι] [DecidableEq ι]
    (τ : Fin h ≃ Bank.TileIdx w q) (m : Fin M → Fin h → Fin R × Fin R) (rt : Bank.Router R h)
    (swL swR : Fin M → Bank.SwI rt.k → Bool) (enL enR : Fin M → Fin R → Fin 3 → Bool)
    {f : Bank.BatchW H w M R q h K (Bank.BatchW.ancN rt.k R) → ι} (hf : Function.Injective f)
    (hq : 0 < q) (hm : Bank.IsBank m) (hval : ValidSettings m rt swL swR enL enR)
    (F : Bits ι → Fin M → (e : Fin H) → Matrix (Fin (w e)) (Fin (w e)) (ZMod 2))
    (hF : ∀ z u, F (Function.extend f u z) = F z)
    {κ : Type*} (E : Matrix (Bits ι) κ ℂ) (hE : ∀ z k, E z k ≠ 0 → Bank.BatchW.Good (z ∘ f)) :
    Circ.listOp ((preComp τ rt swL swR enL enR).reverse.map (Gate.map f)) *
        mono id (fun z => sgn (Circ.zbil (Bank.BatchW.Fhat τ m (F z))
          (z ∘ f ∘ Bank.BatchW.bankL) (z ∘ f ∘ Bank.BatchW.bankR))) *
        Circ.listOp ((preComp τ rt swL swR enL enR).map (Gate.map f)) * E =
      mono id (fun z => sgn (Bank.BatchW.selPhase (F z) (z ∘ f))) * E := by
  let θ : Bits ι → ℂ := fun z => sgn (Circ.zbil (Bank.BatchW.Fhat τ m (F z))
    (z ∘ f ∘ Bank.BatchW.bankL) (z ∘ f ∘ Bank.BatchW.bankR))
  have hActs := Circ.ActsAs.map hf (actsAs_preComp (K := K) τ rt swL swR enL enR)
  have hRev : Circ.listOp ((preComp (K := K) τ rt swL swR enL enR).map (Gate.map f)).reverse *
      Circ.listOp ((preComp (K := K) τ rt swL swR enL enR).map (Gate.map f)) = 1 := by
    rw [← List.map_reverse, Circ.listOp_map hf, Circ.listOp_map hf, ← liftOp_mul hf,
      preComp_reverse_mul τ rt swL swR enL enR, liftOp_one hf]
  change Circ.listOp ((preComp (K := K) τ rt swL swR enL enR).reverse.map (Gate.map f)) *
      mono id θ * Circ.listOp ((preComp (K := K) τ rt swL swR enL enR).map (Gate.map f)) * E = _
  rw [List.map_reverse, hActs.conj_diag hRev θ E hE]
  apply Circ.mono_id_mul_congr E
  intro z k hzk
  obtain ⟨hc, a, ha⟩ := hE z k hzk
  have hFz : F (Function.extend f
      (rtRFnC rt (rtLFnC rt (Circ.listFn (loadsComp τ swL swR enL enR) (z ∘ f)))) z) = F z :=
    hF z _
  have hcomp : Function.extend f
      (rtRFnC rt (rtLFnC rt (Circ.listFn (loadsComp τ swL swR enL enR) (z ∘ f)))) z ∘ f =
      rtRFnC rt (rtLFnC rt (Circ.listFn (loadsComp τ swL swR enL enR) (z ∘ f))) := by
    funext x; exact hf.extend_apply _ _ x
  change sgn (Circ.zbil (Bank.BatchW.Fhat τ m (F _)) _ _) =
    sgn (Bank.BatchW.selPhase (F z) (z ∘ f))
  rw [hFz, ← Function.comp_assoc, ← Function.comp_assoc, hcomp,
    Bank.BatchW.selPhase_of_oneHot (F z) ha,
    phase_final_comp τ m rt swL swR enL enR (F z) hm hval hq hc ha]

end PreComp

/-! ### Part 4.5: `packedFeedDesc` and `packedSupplyDesc` (`CircuitDesc`, `Elem`, records, counts) -/

section PackedDesc

open Parity

variable {ι : Type*} [DecidableEq ι]

/-- Pure computable `CircuitDesc` for one packed consumption using `preComp` and `FeedRule.extCorr`. -/
def packedFeedDesc {H' w M Rb qt hb Kb Lr Lc Lin : ℕ}
    (τ : Fin hb ≃ Bank.TileIdx (fun _ : Fin H' => w) qt)
    (rt : Bank.Router Rb hb)
    (swL swR : Fin M → Bank.SwI rt.k → Bool)
    (enL enR : Fin M → Fin Rb → Fin 3 → Bool)
    (f : Bank.BatchW H' (fun _ => w) M Rb qt hb Kb (Bank.BatchW.ancN rt.k Rb) → ι)
    (r : Fin (Rb * qt + Rb * qt) → ι)
    (g : Bits (Fin Lr) × Bits (Fin Lin) → ι)
    (lab : Fin (Lr + Lc + Lin) → ι)
    (ec : Bits (Fin Lc) → ι)
    (W : Bits (Fin Lc) × Fin (Rb * qt + Rb * qt + 1) → ι)
    (acc : ι)
    (c : Fin (Rb * qt + Rb * qt) → ι)
    (c₀ : ι)
    (Q : Bits (Fin (Lr + Lc + Lin)) →
      Matrix (Fin (Rb * qt + Rb * qt)) (Fin (Rb * qt + Rb * qt)) (ZMod 2)) :
    CircuitDesc ι :=
  .seq (.gates ((preComp τ rt swL swR enL enR).map (Gate.map f)))
    (.seq (.feed (Rb * qt + Rb * qt) r (Bank.BatchW.bankReg f)
        (FeedRule.extCorr Lr Lc Lin g lab ec W acc c c₀ (Bank.BatchW.bankReg f) Q none))
      (.gates ((preComp τ rt swL swR enL enR).reverse.map (Gate.map f))))

lemma packedFeedDesc_noCrossDep {H' w M Rb qt hb Kb Lr Lc Lin : ℕ}
    (τ : Fin hb ≃ Bank.TileIdx (fun _ : Fin H' => w) qt) (rt : Bank.Router Rb hb)
    (swL swR : Fin M → Bank.SwI rt.k → Bool) (enL enR : Fin M → Fin Rb → Fin 3 → Bool)
    (f : Bank.BatchW H' (fun _ => w) M Rb qt hb Kb (Bank.BatchW.ancN rt.k Rb) → ι)
    (r : Fin (Rb * qt + Rb * qt) → ι)
    (g : Bits (Fin Lr) × Bits (Fin Lin) → ι) (lab : Fin (Lr + Lc + Lin) → ι)
    (ec : Bits (Fin Lc) → ι) (W : Bits (Fin Lc) × Fin (Rb * qt + Rb * qt + 1) → ι)
    (acc : ι) (c : Fin (Rb * qt + Rb * qt) → ι) (c₀ : ι)
    (Q : Bits (Fin (Lr + Lc + Lin)) →
      Matrix (Fin (Rb * qt + Rb * qt)) (Fin (Rb * qt + Rb * qt)) (ZMod 2)) :
    (packedFeedDesc τ rt swL swR enL enR f r g lab ec W acc c c₀ Q).NoCrossDep :=
  ⟨trivial, rfl, trivial⟩

lemma packedFeedDesc_circ {H' w M Rb qt hb Kb Lr Lc Lin : ℕ}
    (τ : Fin hb ≃ Bank.TileIdx (fun _ : Fin H' => w) qt) (rt : Bank.Router Rb hb)
    (swL swR : Fin M → Bank.SwI rt.k → Bool) (enL enR : Fin M → Fin Rb → Fin 3 → Bool)
    (f : Bank.BatchW H' (fun _ => w) M Rb qt hb Kb (Bank.BatchW.ancN rt.k Rb) → ι)
    (r : Fin (Rb * qt + Rb * qt) → ι)
    (g : Bits (Fin Lr) × Bits (Fin Lin) → ι) (lab : Fin (Lr + Lc + Lin) → ι)
    (ec : Bits (Fin Lc) → ι) (W : Bits (Fin Lc) × Fin (Rb * qt + Rb * qt + 1) → ι)
    (acc : ι) (c : Fin (Rb * qt + Rb * qt) → ι) (c₀ : ι)
    (Q : Bits (Fin (Lr + Lc + Lin)) →
      Matrix (Fin (Rb * qt + Rb * qt)) (Fin (Rb * qt + Rb * qt)) (ZMod 2)) :
    (packedFeedDesc τ rt swL swR enL enR f r g lab ec W acc c c₀ Q).circ =
      (Circ.ofList ((preComp τ rt swL swR enL enR).map (Gate.map f))).seq
        ((Circ.feedWith r (Bank.BatchW.bankReg f)
            (Prop21.extCorr g lab ec W acc c c₀ (Bank.BatchW.bankReg f) Q)).seq
          (Circ.ofList ((preComp τ rt swL swR enL enR).reverse.map (Gate.map f)))) := by
  unfold packedFeedDesc
  rw [CircuitDesc.circ_seq _ _ (by simp [CircuitDesc.NoCrossDep, FeedRule.NoCrossDep]),
    CircuitDesc.circ_seq _ _ (by simp [CircuitDesc.NoCrossDep]),
    CircuitDesc.circ_gates, CircuitDesc.circ_feed_extCorr, CircuitDesc.circ_gates]

lemma elem_measRegReset {m : ℕ} (r : Fin m → ι) (k : Bits (Fin m) → Circ ι)
    (hk : ∀ s, (k s).Elem) : (Circ.measRegReset m r k).Elem := by
  induction m with
  | zero => exact hk _
  | succ m ih =>
      exact ⟨ih _ _ fun s => hk _, trivial, ih _ _ fun s => hk _⟩

lemma elem_feedWith {m : ℕ} {r o : Fin m → ι} {corr : Bits (Fin m) → List (Gate ι)}
    (hro : ∀ i j, r i ≠ o j) (hcorr : ∀ s, ∀ g ∈ corr s, g.Elem) :
    (Circ.feedWith r o corr).Elem := by
  unfold Circ.feedWith
  refine (Circ.elem_ofList ?_).seq (elem_measRegReset r _ fun s => Circ.elem_ofList (hcorr s))
  intro g hg
  simp only [Circ.cxReg, List.mem_map, List.mem_finRange, true_and] at hg
  obtain ⟨_, ⟨i, rfl⟩, rfl⟩ := hg
  exact (hro i i).symm

lemma packedFeedDesc_elem {H' w M Rb qt hb Kb Lr Lc Lin : ℕ}
    (τ : Fin hb ≃ Bank.TileIdx (fun _ : Fin H' => w) qt) (rt : Bank.Router Rb hb)
    (swL swR : Fin M → Bank.SwI rt.k → Bool) (enL enR : Fin M → Fin Rb → Fin 3 → Bool)
    {f : Bank.BatchW H' (fun _ => w) M Rb qt hb Kb (Bank.BatchW.ancN rt.k Rb) → ι}
    (hf : Function.Injective f)
    {r : Fin (Rb * qt + Rb * qt) → ι} (hfr : ∀ x i, f x ≠ r i)
    {g : Bits (Fin Lr) × Bits (Fin Lin) → ι} {lab : Fin (Lr + Lc + Lin) → ι}
    {ec : Bits (Fin Lc) → ι} {W : Bits (Fin Lc) × Fin (Rb * qt + Rb * qt + 1) → ι}
    {acc : ι} {c : Fin (Rb * qt + Rb * qt) → ι} {c₀ : ι}
    (hw : Prop21.ExtReadWires g (Prop21.labColReg lab) ec W acc (Prop21.wordDst c c₀))
    (Q : Bits (Fin (Lr + Lc + Lin)) →
      Matrix (Fin (Rb * qt + Rb * qt)) (Fin (Rb * qt + Rb * qt)) (ZMod 2)) :
    (packedFeedDesc τ rt swL swR enL enR f r g lab ec W acc c c₀ Q).circ.Elem := by
  rw [packedFeedDesc_circ]
  have hpre : ∀ x ∈ (preComp (K := Kb) τ rt swL swR enL enR).map (Gate.map f), x.Elem := by
    intro x hx
    obtain ⟨g', hg', rfl⟩ := List.mem_map.1 hx
    exact (preComp_elem τ rt swL swR enL enR g' hg').map hf
  have hrev : ∀ x ∈ (preComp (K := Kb) τ rt swL swR enL enR).reverse.map (Gate.map f), x.Elem := by
    intro x hx
    obtain ⟨g', hg', rfl⟩ := List.mem_map.1 hx
    exact (preComp_elem τ rt swL swR enL enR g' (List.mem_reverse.1 hg')).map hf
  have hro : ∀ i j, r i ≠ Bank.BatchW.bankReg f j := fun i j => by
    unfold Bank.BatchW.bankReg
    refine Fin.addCases (fun a => ?_) (fun a => ?_) j
    · simp only [Fin.append_left, Function.comp_apply]; exact (hfr _ i).symm
    · simp only [Fin.append_right, Function.comp_apply]; exact (hfr _ i).symm
  refine (Circ.elem_ofList hpre).seq ((elem_feedWith hro fun s =>
    Prop21.extCorr_elem (Bank.BatchW.bankReg f) hw Q s).seq (Circ.elem_ofList hrev))

/-- Pure computable `CircuitDesc` for the packed supply consuming one parent pending state. -/
def packedSupplyDesc {Lx M q H w H' Rb qt hb Kb Lr Lc Lin : ℕ}
    (W : Supply.Wires ι (Lx + M) q H w)
    (τ : Fin hb ≃ Bank.TileIdx (fun _ : Fin H' => w) qt) (rt : Bank.Router Rb hb)
    (swL swR : Fin M → Bank.SwI rt.k → Bool) (enL enR : Fin M → Fin Rb → Fin 3 → Bool)
    (f : Bank.BatchW H' (fun _ => w) M Rb qt hb Kb (Bank.BatchW.ancN rt.k Rb) → ι)
    (r : Fin (Rb * qt + Rb * qt) → ι)
    (g : Bits (Fin Lr) × Bits (Fin Lin) → ι) (lab : Fin (Lr + Lc + Lin) → ι)
    (ec : Bits (Fin Lc) → ι) (Wext : Bits (Fin Lc) × Fin (Rb * qt + Rb * qt + 1) → ι)
    (acc : ι) (c : Fin (Rb * qt + Rb * qt) → ι) (c₀ : ι)
    (Q : Bits (Fin (Lr + Lc + Lin)) →
      Matrix (Fin (Rb * qt + Rb * qt)) (Fin (Rb * qt + Rb * qt)) (ZMod 2)) :
    CircuitDesc ι :=
  .seq (.gates W.hY)
    (.seq (.gates W.fwd)
      (.seq (packedFeedDesc τ rt swL swR enL enR f r g lab ec Wext acc c c₀ Q)
        (.gates W.fwd.reverse)))

lemma packedSupplyDesc_noCrossDep {Lx M q H w H' Rb qt hb Kb Lr Lc Lin : ℕ}
    (W : Supply.Wires ι (Lx + M) q H w)
    (τ : Fin hb ≃ Bank.TileIdx (fun _ : Fin H' => w) qt) (rt : Bank.Router Rb hb)
    (swL swR : Fin M → Bank.SwI rt.k → Bool) (enL enR : Fin M → Fin Rb → Fin 3 → Bool)
    (f : Bank.BatchW H' (fun _ => w) M Rb qt hb Kb (Bank.BatchW.ancN rt.k Rb) → ι)
    (r : Fin (Rb * qt + Rb * qt) → ι)
    (g : Bits (Fin Lr) × Bits (Fin Lin) → ι) (lab : Fin (Lr + Lc + Lin) → ι)
    (ec : Bits (Fin Lc) → ι) (Wext : Bits (Fin Lc) × Fin (Rb * qt + Rb * qt + 1) → ι)
    (acc : ι) (c : Fin (Rb * qt + Rb * qt) → ι) (c₀ : ι)
    (Q : Bits (Fin (Lr + Lc + Lin)) →
      Matrix (Fin (Rb * qt + Rb * qt)) (Fin (Rb * qt + Rb * qt)) (ZMod 2)) :
    (packedSupplyDesc W τ rt swL swR enL enR f r g lab ec Wext acc c c₀ Q).NoCrossDep :=
  ⟨trivial, trivial, packedFeedDesc_noCrossDep .., trivial⟩

lemma packedSupplyDesc_circ {Lx M q H w H' Rb qt hb Kb Lr Lc Lin : ℕ}
    (W : Supply.Wires ι (Lx + M) q H w)
    (τ : Fin hb ≃ Bank.TileIdx (fun _ : Fin H' => w) qt) (rt : Bank.Router Rb hb)
    (swL swR : Fin M → Bank.SwI rt.k → Bool) (enL enR : Fin M → Fin Rb → Fin 3 → Bool)
    (f : Bank.BatchW H' (fun _ => w) M Rb qt hb Kb (Bank.BatchW.ancN rt.k Rb) → ι)
    (r : Fin (Rb * qt + Rb * qt) → ι)
    (g : Bits (Fin Lr) × Bits (Fin Lin) → ι) (lab : Fin (Lr + Lc + Lin) → ι)
    (ec : Bits (Fin Lc) → ι) (Wext : Bits (Fin Lc) × Fin (Rb * qt + Rb * qt + 1) → ι)
    (acc : ι) (c : Fin (Rb * qt + Rb * qt) → ι) (c₀ : ι)
    (Q : Bits (Fin (Lr + Lc + Lin)) →
      Matrix (Fin (Rb * qt + Rb * qt)) (Fin (Rb * qt + Rb * qt)) (ZMod 2)) :
    (packedSupplyDesc W τ rt swL swR enL enR f r g lab ec Wext acc c c₀ Q).circ =
      (Circ.ofList W.hY).seq
        (W.circ (packedFeedDesc τ rt swL swR enL enR f r g lab ec Wext acc c c₀ Q).circ) := by
  unfold packedSupplyDesc Supply.Wires.circ
  rw [CircuitDesc.circ_seq _ _ (by
      exact ⟨trivial, packedFeedDesc_noCrossDep .., trivial⟩),
    CircuitDesc.circ_seq _ _ (by
      exact ⟨packedFeedDesc_noCrossDep .., trivial⟩),
    CircuitDesc.circ_seq _ _ (by simp [CircuitDesc.NoCrossDep]),
    CircuitDesc.circ_gates, CircuitDesc.circ_gates, CircuitDesc.circ_gates]

lemma packedSupplyDesc_elem [Fintype ι] {Lx M q H w H' Rb qt hb Kb Lr Lc Lin : ℕ}
    (W : Supply.Wires ι (Lx + M) q H w)
    (τ : Fin hb ≃ Bank.TileIdx (fun _ : Fin H' => w) qt) (rt : Bank.Router Rb hb)
    (swL swR : Fin M → Bank.SwI rt.k → Bool) (enL enR : Fin M → Fin Rb → Fin 3 → Bool)
    {f : Bank.BatchW H' (fun _ => w) M Rb qt hb Kb (Bank.BatchW.ancN rt.k Rb) → ι}
    (hf : Function.Injective f)
    {r : Fin (Rb * qt + Rb * qt) → ι} (hfr : ∀ x i, f x ≠ r i)
    {g : Bits (Fin Lr) × Bits (Fin Lin) → ι} {lab : Fin (Lr + Lc + Lin) → ι}
    {ec : Bits (Fin Lc) → ι} {Wext : Bits (Fin Lc) × Fin (Rb * qt + Rb * qt + 1) → ι}
    {acc : ι} {c : Fin (Rb * qt + Rb * qt) → ι} {c₀ : ι}
    (hw : Prop21.ExtReadWires g (Prop21.labColReg lab) ec Wext acc (Prop21.wordDst c c₀))
    (Q : Bits (Fin (Lr + Lc + Lin)) →
      Matrix (Fin (Rb * qt + Rb * qt)) (Fin (Rb * qt + Rb * qt)) (ZMod 2)) :
    (packedSupplyDesc W τ rt swL swR enL enR f r g lab ec Wext acc c c₀ Q).circ.Elem := by
  rw [packedSupplyDesc_circ]
  have hhY : ∀ x ∈ W.hY, x.Elem := fun x hx => by
    obtain ⟨v, rfl⟩ := W.hY_gates x hx; trivial
  refine (Circ.elem_ofList hhY).seq ((Circ.elem_ofList W.fwd_elem).seq
    ((packedFeedDesc_elem τ rt swL swR enL enR hf hfr hw Q).seq
      (Circ.elem_ofList fun x hx => W.fwd_elem x (List.mem_reverse.1 hx))))

/-- **Records of `packedFeedDesc`** (parameterized analogue of `Bank.BatchW.bank_feed_records`). -/
theorem bank_feed_records_comp [Fintype ι] {H' w M Rb qt hb Kb Lr Lc Lin : ℕ}
    (τ : Fin hb ≃ Bank.TileIdx (fun _ : Fin H' => w) qt)
    (m : Fin M → Fin hb → Fin Rb × Fin Rb) (hm : Bank.IsBank m)
    (rt : Bank.Router Rb hb)
    (swL swR : Fin M → Bank.SwI rt.k → Bool) (enL enR : Fin M → Fin Rb → Fin 3 → Bool)
    (hval : ValidSettings m rt swL swR enL enR) (hqt : 0 < qt)
    {f : Bank.BatchW H' (fun _ => w) M Rb qt hb Kb (Bank.BatchW.ancN rt.k Rb) → ι}
    (hf : Function.Injective f)
    {r : Fin (Rb * qt + Rb * qt) → ι} {lab : Fin (Lr + Lc + Lin) → ι}
    (hfr : ∀ x i, f x ≠ r i) (hfl : ∀ x i, f x ≠ lab i)
    (hW : FeedWires r (Bank.BatchW.bankReg f) lab)
    (G : Bits (Fin (Lr + Lc + Lin)) → Fin M → (e : Fin H') →
      Matrix (Fin ((fun _ : Fin H' => w) e)) (Fin ((fun _ : Fin H' => w) e)) (ZMod 2))
    {g : Bits (Fin Lr) × Bits (Fin Lin) → ι} {ec : Bits (Fin Lc) → ι}
    {Wext : Bits (Fin Lc) × Fin (Rb * qt + Rb * qt + 1) → ι}
    {acc : ι} {c : Fin (Rb * qt + Rb * qt) → ι} {c₀ : ι} {P : Bits ι → Prop}
    (hc : CorrValid (Prop21.extCorr g lab ec Wext acc c c₀ (Bank.BatchW.bankReg f)
        (fun u => Parity.blockQ (Bank.BatchW.Fhat τ m (G u))))
      lab (Bank.BatchW.bankReg f) (fun u => Parity.blockQ (Bank.BatchW.Fhat τ m (G u))) P)
    (hP : Indep (fun v => ∃ x, f x = v) P)
    {Kc : Type*} [Fintype Kc] [DecidableEq Kc] {Y : Matrix (Bits ι) Kc ℂ}
    (hY : ∀ z k, Y z k ≠ 0 → (z ∘ r = bzero ∧ P z) ∧ Bank.BatchW.Good (z ∘ f)) :
    RecordsAre
      (packedFeedDesc τ rt swL swR enL enR f r g lab ec Wext acc c c₀
        (fun u => Parity.blockQ (Bank.BatchW.Fhat τ m (G u)))).circ
      (selQ lab r (fun u => Parity.blockQ (Bank.BatchW.Fhat τ m (G u))) *
        Circ.listOp (Circ.hReg r) * Y)
      (mono id (fun z => sgn (Bank.BatchW.selPhase (G (z ∘ lab)) (z ∘ f))) * Y)
      1 (teleWeights (Rb * qt)) := by
  rw [packedFeedDesc_circ]
  set Q : Bits (Fin (Lr + Lc + Lin)) →
      Matrix (Fin (Rb * qt + Rb * qt)) (Fin (Rb * qt + Rb * qt)) (ZMod 2) :=
    fun u => Parity.blockQ (Bank.BatchW.Fhat τ m (G u)) with hQ
  set gs := (preComp (K := Kb) τ rt swL swR enL enR).map (Gate.map f) with hgs
  have hFr : Circ.Frame gs (fun v => ∃ x, f x = v) := Circ.frame_map_range f _
  have hθ : Indep (fun v => ∃ x, f x = v)
      (fun z : Bits ι => sgn (zquad (Q (z ∘ lab)) (z ∘ r))) := by
    intro z z' hzz
    have e1 : z ∘ lab = z' ∘ lab :=
      funext fun i => hzz (lab i) (by rintro ⟨x, hx⟩; exact hfl x i hx)
    have e2 : z ∘ r = z' ∘ r :=
      funext fun i => hzz (r i) (by rintro ⟨x, hx⟩; exact hfr x i hx)
    simp only [e1, e2]
  have hc1 : Circ.listOp gs * selQ lab r Q = selQ lab r Q * Circ.listOp gs :=
    (mono_id_comm_listOp hFr hθ).symm
  have hc2 : Circ.listOp gs * Circ.listOp (Circ.hReg r) =
      Circ.listOp (Circ.hReg r) * Circ.listOp gs := by
    apply listOp_comm_of_disjoint hFr (Parity.frame_hReg r)
    rintro v ⟨x, rfl⟩ ⟨i, hi⟩
    exact hfr x i hi.symm
  have hin : selQ lab r Q * Circ.listOp (Circ.hReg r) * (Circ.listOp gs * Y) =
      Circ.listOp gs * (selQ lab r Q * Circ.listOp (Circ.hReg r) * Y) := by
    rw [← Matrix.mul_assoc (Circ.listOp gs), ← Matrix.mul_assoc (Circ.listOp gs), hc1,
      Matrix.mul_assoc (selQ lab r Q) (Circ.listOp gs), hc2]
    simp only [Matrix.mul_assoc]
  have hInd : Indep (fun v => ∃ x, f x = v) (fun z : Bits ι => z ∘ r = bzero ∧ P z) := by
    intro z z' hzz
    have e1 : z ∘ r = z' ∘ r :=
      funext fun i => hzz (r i) (by rintro ⟨x, hx⟩; exact hfr x i hx)
    simp only [e1, hP z z' hzz]
  have hY' : ∀ z k, (Circ.listOp gs * Y) z k ≠ 0 → z ∘ r = bzero ∧ P z :=
    supp_listOp_mul hFr hInd (fun z k hz => (hY z k hz).1)
  have hmid := RecordsAre.feedWith hW Q hc hY'
  have hpost := RecordsAre.seq_ofList
    (gs := (preComp (K := Kb) τ rt swL swR enL enR).reverse.map (Gate.map f)) hmid
  have hall := RecordsAre.ofList_seq (gs := gs) (hpost.congr_in hin)
  have hsel : selQ lab (Bank.BatchW.bankReg f) Q =
      mono id (fun z => sgn (Circ.zbil (Bank.BatchW.Fhat τ m (G (z ∘ lab)))
        (z ∘ f ∘ Bank.BatchW.bankL) (z ∘ f ∘ Bank.BatchW.bankR))) := by
    unfold selQ
    congr 1
    funext z
    rw [hQ]
    dsimp only
    rw [Parity.zquad_blockQ, Bank.BatchW.bankReg_castAdd, Bank.BatchW.bankReg_natAdd]
  have hFz : ∀ (z : Bits ι)
      (u : Bits (Bank.BatchW H' (fun _ => w) M Rb qt hb Kb (Bank.BatchW.ancN rt.k Rb))),
      (fun z : Bits ι => G (z ∘ lab)) (Function.extend f u z) = G (z ∘ lab) := by
    intro z u
    dsimp only
    congr 1
    funext i
    exact Function.extend_apply' _ _ _ (by rintro ⟨x, hx⟩; exact hfl x i hx)
  refine hall.congr_out ?_
  rw [Matrix.mul_one, Matrix.mul_one, hsel, ← Matrix.mul_assoc, ← Matrix.mul_assoc]
  exact bank_event_dep_comp τ m rt swL swR enL enR hf hqt hm hval (fun z => G (z ∘ lab)) hFz Y
    (fun z k hz => (hY z k hz).2)

/-- **Records of `packedSupplyDesc` ending in all `3H` compact pending states**
(parameterized computable analogue of `Supply.Wires.records_packed_slots`). -/
theorem records_packed_slots_of_settings [Fintype ι]
    {Lr Lc Lin M q H w H' Rb qt hb Kb : ℕ}
    (W : Supply.Wires ι ((Lr + Lc + Lin) + M) q H w)
    (evE : Fin H' ≃ Fin H × Parity.Enc q)
    (G : Bits (Fin (Lr + Lc + Lin)) → Fin M → Fin q × Fin q → Fin H →
      Matrix (Fin w) (Fin w) (ZMod 2))
    (τ : Fin hb ≃ Bank.TileIdx (fun _ : Fin H' => w) qt)
    (m : Fin M → Fin hb → Fin Rb × Fin Rb) (hm : Bank.IsBank m)
    (rt : Bank.Router Rb hb)
    (swL swR : Fin M → Bank.SwI rt.k → Bool) (enL enR : Fin M → Fin Rb → Fin 3 → Bool)
    (hval : ValidSettings m rt swL swR enL enR) (hqt : 0 < qt)
    {f : Bank.BatchW H' (fun _ => w) M Rb qt hb Kb (Bank.BatchW.ancN rt.k Rb) → ι}
    (hf : Function.Injective f)
    (hA : ∀ e i, f (.portA e i) = W.sW (evE e).1 (evE e).2 (Fin.castAdd w i))
    (hB : ∀ e i, f (.portB e i) = W.sW (evE e).1 (evE e).2 (Fin.natAdd w i))
    (hind : ∀ a, f (.ind a) = W.indG a)
    (hscr : ∀ b, (∀ e i, b ≠ .portA e i) → (∀ e i, b ≠ .portB e i) → (∀ a, b ≠ .ind a) →
      ∀ x, f b ≠ W.e x)
    {r : Fin (Rb * qt + Rb * qt) → ι} (hfr : ∀ x i, f x ≠ r i) (hr : W.Outside r)
    (hW : FeedWires r (Bank.BatchW.bankReg f) W.labX)
    {gExt : Bits (Fin Lr) × Bits (Fin Lin) → ι} {ec : Bits (Fin Lc) → ι}
    {Wext : Bits (Fin Lc) × Fin (Rb * qt + Rb * qt + 1) → ι}
    {acc : ι} {c : Fin (Rb * qt + Rb * qt) → ι} {c₀ : ι} {P : Bits ι → Prop}
    (hc : CorrValid (Prop21.extCorr gExt W.labX ec Wext acc c c₀ (Bank.BatchW.bankReg f)
        (fun u => Parity.blockQ (Bank.BatchW.Fhat τ m (Supply.bankData evE G u))))
      W.labX (Bank.BatchW.bankReg f)
      (fun u => Parity.blockQ (Bank.BatchW.Fhat τ m (Supply.bankData evE G u))) P)
    (hP : Indep (fun v => ∃ x, f x = v) P) (hPown : Indep W.Own P)
    {A : ℕ} (g : Fin H → Bits (Fin A) → Matrix (Fin w) (Fin w) (ZMod 2)) (b : Fin H → Fin A → ι)
    (hb : ∀ c i c' d β, b c i ≠ W.yW c' d β) {l : List (Fin H × Fin 3)}
    (hl : l.Perm (Supply.Wires.allSlots H))
    {Kc : Type*} [Fintype Kc] [DecidableEq Kc] {E : Matrix (Bits ι) Kc ℂ}
    (hE : ∀ z k, E z k ≠ 0 →
      ((W.Clean z ∧ ∃ s, ∀ p, z (W.pI p) = decide (p = s)) ∧ z ∘ r = bzero ∧ P z ∧
        Bank.BatchW.Good (z ∘ f)) ∧
      ∃ (a : Fin M) (s : Fin q × Fin q),
        (∀ i, z (W.indG i) = decide (i = a)) ∧ (∀ p, z (W.pI p) = decide (p = s)) ∧
        ∀ c, G (z ∘ W.labX) a s c = g c (z ∘ b c)) :
    RecordsAre
      (packedSupplyDesc W τ rt swL swR enL enR f r gExt W.labX ec Wext acc c c₀
        (fun u => Parity.blockQ (Bank.BatchW.Fhat τ m (Supply.bankData evE G u)))).circ
      (selQ W.labX r (fun u => Parity.blockQ (Bank.BatchW.Fhat τ m (Supply.bankData evE G u))) *
        Circ.listOp (Circ.hReg r) * E)
      ((l.map fun cd => W.pendC (g cd.1) (b cd.1) cd).prod * E) 1 (teleWeights (Rb * qt)) := by
  rw [packedSupplyDesc_circ]
  set Q : Bits (Fin (Lr + Lc + Lin)) →
      Matrix (Fin (Rb * qt + Rb * qt)) (Fin (Rb * qt + Rb * qt)) (ZMod 2) :=
    fun u => Parity.blockQ (Bank.BatchW.Fhat τ m (Supply.bankData evE G u)) with hQ
  have hlabX : ∀ i a, W.labX i ≠ W.e (Sum.inr a) := fun i a h => by
    have := W.inj h; simp at this
  have hfl : ∀ x i, f x ≠ W.labX i := by
    intro x i h
    by_cases hxA : ∃ e j, x = .portA e j
    · obtain ⟨e, j, rfl⟩ := hxA; rw [hA] at h; have := W.inj h; simp at this
    by_cases hxB : ∃ e j, x = .portB e j
    · obtain ⟨e, j, rfl⟩ := hxB; rw [hB] at h; have := W.inj h; simp at this
    by_cases hxI : ∃ a, x = .ind a
    · obtain ⟨a, rfl⟩ := hxI
      rw [hind] at h
      have := W.inj h
      simp only [Sum.inl.injEq] at this
      exact absurd this (by intro h'; have := congrArg Fin.val h'; simp at this; omega)
    · push Not at hxA hxB hxI
      exact hscr x (fun e j => hxA e j) (fun e j => hxB e j) hxI _ h
  have hY : ∀ z k, (Circ.listOp W.fwd * (Circ.listOp W.hY * E)) z k ≠ 0 →
      (z ∘ r = bzero ∧ P z) ∧ Bank.BatchW.Good (z ∘ f) := by
    have hInd : Indep W.Own (fun z : Bits ι => (z ∘ r = bzero ∧ P z) ∧ Bank.BatchW.Good (z ∘ f)) := by
      intro z z' hzz
      have h1 : (z ∘ r = bzero) = (z' ∘ r = bzero) := W.indep_outside hr (fun _ h => h) z z' hzz
      have h2 : P z = P z' := hPown z z' hzz
      have h3 : Bank.BatchW.Good (z ∘ f) = Bank.BatchW.Good (z' ∘ f) := by
        apply propext
        apply Bank.BatchW.good_congr
        intro b hbA hbB
        show z (f b) = z' (f b)
        apply hzz
        rintro ⟨a, ha⟩
        by_cases hbI : ∃ a', b = .ind a'
        · obtain ⟨a', rfl⟩ := hbI; rw [hind] at ha; have := W.inj ha; simp at this
        · push Not at hbI; exact hscr b hbA hbB hbI _ ha.symm
      show ((z ∘ r = bzero ∧ P z) ∧ Bank.BatchW.Good (z ∘ f)) =
        ((z' ∘ r = bzero ∧ P z') ∧ Bank.BatchW.Good (z' ∘ f))
      rw [h1, h2, h3]
    have h0 : ∀ z k, E z k ≠ 0 → (z ∘ r = bzero ∧ P z) ∧ Bank.BatchW.Good (z ∘ f) :=
      fun z k hz => ⟨⟨(hE z k hz).1.2.1, (hE z k hz).1.2.2.1⟩, (hE z k hz).1.2.2.2⟩
    exact supp_listOp_mul W.fwd_frame hInd (supp_listOp_mul W.hY_frame hInd h0)
  have hbank := bank_feed_records_comp τ m hm rt swL swR enL enR hval hqt hf hfr hfl hW
    (Supply.bankData evE G) hc hP hY
  have hsel : (mono id fun z => sgn (Bank.BatchW.selPhase (Supply.bankData evE G (z ∘ W.labX))
      (z ∘ f))) = phOp (W.jointPh (Supply.grpData G)) := by
    unfold phOp
    congr 1; funext z
    rw [W.selPhase_bankData evE G hA hB hind z]
  rw [hsel] at hbank
  have hstates : RecordsAre
      ((Circ.ofList W.hY).seq
        (W.circ (packedFeedDesc τ rt swL swR enL enR f r gExt W.labX ec Wext acc c c₀ Q).circ))
      (selQ W.labX r Q * Circ.listOp (Circ.hReg r) * E)
      (phOp (W.destPh (Supply.grpData G)) * (Circ.listOp W.hY * E)) 1 (teleWeights (Rb * qt)) := by
    refine W.records_states_change (Supply.grpData G) (fun z k hz => (hE z k hz).1.1) ?_
    have hin : Circ.listOp W.fwd * (Circ.listOp W.hY *
        (selQ W.labX r Q * Circ.listOp (Circ.hReg r) * E)) =
        selQ W.labX r Q * Circ.listOp (Circ.hReg r) *
          (Circ.listOp W.fwd * (Circ.listOp W.hY * E)) := by
      rw [← Matrix.mul_assoc (Circ.listOp W.hY), W.comm_pending_lab W.hY_frame hlabX hr,
        Matrix.mul_assoc, ← Matrix.mul_assoc (Circ.listOp W.fwd),
        W.comm_pending_lab W.fwd_frame hlabX hr, Matrix.mul_assoc]
    rw [hin]
    exact hbank
  refine hstates.congr_out ?_
  rw [Matrix.mul_one, Matrix.mul_one]
  exact W.packed_slots_on G g b hb hl E fun z k hz => (hE z k hz).2

/-- **Counts of `packedSupplyDesc`** (matches `Supply.Wires.counts_states_packed`, directly
elementary without any `Circ.legal` blowup). -/
theorem counts_packed_slots_of_settings [Fintype ι] {Lx M q H w H' Rb qt hb Kb Lr Lc Lin : ℕ}
    (W : Supply.Wires ι (Lx + M) q H w)
    (τ : Fin hb ≃ Bank.TileIdx (fun _ : Fin H' => w) qt) (rt : Bank.Router Rb hb)
    (swL swR : Fin M → Bank.SwI rt.k → Bool) (enL enR : Fin M → Fin Rb → Fin 3 → Bool)
    (f : Bank.BatchW H' (fun _ => w) M Rb qt hb Kb (Bank.BatchW.ancN rt.k Rb) → ι)
    (r : Fin (Rb * qt + Rb * qt) → ι)
    (gExt : Bits (Fin Lr) × Bits (Fin Lin) → ι) (lab : Fin (Lr + Lc + Lin) → ι)
    (ec : Bits (Fin Lc) → ι) (Wext : Bits (Fin Lc) × Fin (Rb * qt + Rb * qt + 1) → ι)
    (acc : ι) (c : Fin (Rb * qt + Rb * qt) → ι) (c₀ : ι)
    (Q : Bits (Fin (Lr + Lc + Lin)) →
      Matrix (Fin (Rb * qt + Rb * qt)) (Fin (Rb * qt + Rb * qt)) (ZMod 2))
    {B T : ℕ}
    (hB : ∀ s, (Prop21.extCorr gExt lab ec Wext acc c c₀ (Bank.BatchW.bankReg f) Q s).length ≤ B)
    (hT : ∀ s, ((Prop21.extCorr gExt lab ec Wext acc c c₀ (Bank.BatchW.bankReg f) Q s).map
      Gate.tof).sum ≤ T) :
    let D := packedSupplyDesc W τ rt swL swR enL enR f r gExt lab ec Wext acc c c₀ Q
    D.circ.tofCount ≤
        2 * (H * (w + w) * (3 * (q * q) + 2 * q)) +
          (2 * (2 * (qt * (2 * (rt.k * 2 ^ rt.k) + 3 * Rb))) + T) ∧
      D.circ.opCount ≤
        H * 3 * (w + w) + 2 * (6 * (q * q) + H * (w + w) * (3 * (q * q) + 2 * q)) +
          (2 * (2 * (hb * qt) + 2 * (qt * (2 * hb + 6 * (rt.k * 2 ^ rt.k) + 3 * Rb))) +
            2 * (Bank.BatchW.ancN rt.k Rb * M) + (3 * (Rb * qt + Rb * qt) + B)) := by
  intro D
  have hft := tofCount_feedWith_le r (Bank.BatchW.bankReg f)
    (Prop21.extCorr gExt lab ec Wext acc c c₀ (Bank.BatchW.bankReg f) Q) T hT
  have hfo := opCount_feedWith_le r (Bank.BatchW.bankReg f)
    (Prop21.extCorr gExt lab ec Wext acc c c₀ (Bank.BatchW.bankReg f) Q) B hB
  have hpreL := length_preComp_le (K := Kb) τ rt swL swR enL enR
  have hpreT := tof_preComp (K := Kb) τ rt swL swR enL enR
  have hpfT : (packedFeedDesc τ rt swL swR enL enR f r gExt lab ec Wext acc c c₀ Q).circ.tofCount ≤
      2 * (2 * (qt * (2 * (rt.k * 2 ^ rt.k) + 3 * Rb))) + T := by
    rw [packedFeedDesc_circ]
    simp only [Circ.tofCount_seq, Circ.tofCount_ofList, List.map_map, List.map_reverse,
      List.sum_reverse]
    have he : Gate.tof ∘ Gate.map f = Gate.tof := funext fun g => Gate.tof_map f g
    rw [he, hpreT]; omega
  have hpfO : (packedFeedDesc τ rt swL swR enL enR f r gExt lab ec Wext acc c c₀ Q).circ.opCount ≤
      2 * (2 * (hb * qt) + 2 * (qt * (2 * hb + 6 * (rt.k * 2 ^ rt.k) + 3 * Rb))) +
        2 * (Bank.BatchW.ancN rt.k Rb * M) + (3 * (Rb * qt + Rb * qt) + B) := by
    rw [packedFeedDesc_circ]
    simp only [Circ.opCount_seq, Circ.opCount_ofList, List.length_map, List.length_reverse]
    omega
  obtain ⟨ht, ho, -⟩ := W.counts
    (packedFeedDesc τ rt swL swR enL enR f r gExt lab ec Wext acc c c₀ Q).circ
  change (packedSupplyDesc W τ rt swL swR enL enR f r gExt lab ec Wext acc c c₀ Q).circ.tofCount ≤ _ ∧
    (packedSupplyDesc W τ rt swL swR enL enR f r gExt lab ec Wext acc c c₀ Q).circ.opCount ≤ _
  rw [packedSupplyDesc_circ, Circ.tofCount_seq, Circ.opCount_seq, Circ.tofCount_ofList,
    Circ.opCount_ofList, W.tof_hY, W.length_hY]
  constructor <;> omega

end PackedDesc

/-! ### Part 4.6: Computable per-level router, bank, and routing settings (`levelSettings`) -/

section LevelSettings

lemma bankRC_pos {q : ℕ} (hq : 4095 ≤ q) (j : ℕ) (hj : j < Depth.kk q) : 0 < bankRC q j := by
  rw [bankRC_eq_Rb hq j hj]
  have h1 := (detScheduleBanks.bank hq j hj).h_le_Rb
  have h2 := Prop21.hEv_pos q j
  omega

lemma hEv_le_two_pow_bankKC {q : ℕ} (hq : 4095 ≤ q) (j : ℕ) (hj : j < Depth.kk q) :
    Prop21.hEv q j ≤ 2 ^ bankKC q j := by
  rw [bankKC_eq_k hq j hj]
  exact (detScheduleBanks.bank hq j hj).rt.hh

/-- Convert a flattened switch-setting table `Fin (k * 2^k) → Bool` to `Bank.SwI k → Bool` via
`eSwI k`. Parameterized by a plain `k : ℕ` so `Bank.SwI` is never instantiated on a complex term
in LCNF type lowering. -/
def swOfIdx (k : ℕ) (f : Fin (k * 2 ^ k) → Bool) : Bank.SwI k → Bool :=
  fun s => f (eSwI k s)

/-- `ValidSettings` specialized to flattened switch-setting tables `Fin (rt.k * 2 ^ rt.k) → Bool`. -/
def ValidSettingsIdx {R M h : ℕ} (m : Fin M → Fin h → Fin R × Fin R) (rt : Bank.Router R h)
    (swLIdx swRIdx : Fin M → Fin (rt.k * 2 ^ rt.k) → Bool)
    (enL enR : Fin M → Fin R → Fin 3 → Bool) : Prop :=
  ValidSettings m rt (fun a => swOfIdx rt.k (swLIdx a)) (fun a => swOfIdx rt.k (swRIdx a)) enL enR

/-- `ValidSettingsIdx` parameterized by an explicit `k : ℕ` with `hk : rt.k = k` so callers never
unify `rt.k` against `bankKC` inside `2 ^ _` or `Bank.BatchW.ancN`. -/
def ValidSettingsIdxK {R M h k : ℕ} (m : Fin M → Fin h → Fin R × Fin R) (rt : Bank.Router R h)
    (hk : rt.k = k) (swLIdx swRIdx : Fin M → Fin (k * 2 ^ k) → Bool)
    (enL enR : Fin M → Fin R → Fin 3 → Bool) : Prop :=
  match k, hk with
  | _, rfl => ValidSettingsIdx m rt swLIdx swRIdx enL enR

lemma validSettingsIdxK_of_rfl {R M h : ℕ} {m : Fin M → Fin h → Fin R × Fin R}
    {rt : Bank.Router R h} {swLIdx swRIdx : Fin M → Fin (rt.k * 2 ^ rt.k) → Bool}
    {enL enR : Fin M → Fin R → Fin 3 → Bool}
    (h : ValidSettingsIdx m rt swLIdx swRIdx enL enR) :
    ValidSettingsIdxK m rt rfl swLIdx swRIdx enL enR := h

/-- Computable `packedSupplyDesc` wrapper taking flattened switch-setting tables
`Fin (k * 2 ^ k) → Bool` with `hk : rt.k = k` so callers at concrete schedule depths never
mention `Bank.SwI (bankKC q j)` or unfold `bankKC` inside `ancN`. -/
@[noinline] def packedSupplyDescIdx {ι : Type*} [DecidableEq ι] {Lx M q H w H' Rb qt hb Kb Lr Lc Lin : ℕ}
    (W : Supply.Wires ι (Lx + M) q H w)
    (τ : Fin hb ≃ Bank.TileIdx (fun _ : Fin H' => w) qt) (rt : Bank.Router Rb hb)
    {k : ℕ} (hk : rt.k = k)
    (swLIdx swRIdx : Fin M → Fin (k * 2 ^ k) → Bool)
    (enL enR : Fin M → Fin Rb → Fin 3 → Bool)
    (f : Bank.BatchW H' (fun _ => w) M Rb qt hb Kb (Bank.BatchW.ancN k Rb) → ι)
    (r : Fin (Rb * qt + Rb * qt) → ι)
    (gExt : Bits (Fin Lr) × Bits (Fin Lin) → ι) (lab : Fin (Lr + Lc + Lin) → ι)
    (ec : Bits (Fin Lc) → ι) (Wext : Bits (Fin Lc) × Fin (Rb * qt + Rb * qt + 1) → ι)
    (acc : ι) (c : Fin (Rb * qt + Rb * qt) → ι) (c₀ : ι)
    (Q : Bits (Fin (Lr + Lc + Lin)) →
      Matrix (Fin (Rb * qt + Rb * qt)) (Fin (Rb * qt + Rb * qt)) (ZMod 2)) :
    CircuitDesc ι := by
  subst hk
  exact packedSupplyDesc W τ rt (fun a => swOfIdx rt.k (swLIdx a)) (fun a => swOfIdx rt.k (swRIdx a))
    enL enR f r gExt lab ec Wext acc c c₀ Q

lemma packedSupplyDescIdx_noCrossDep {ι : Type*} [DecidableEq ι]
    {Lx M q H w H' Rb qt hb Kb Lr Lc Lin : ℕ}
    (W : Supply.Wires ι (Lx + M) q H w)
    (τ : Fin hb ≃ Bank.TileIdx (fun _ : Fin H' => w) qt) (rt : Bank.Router Rb hb)
    {k : ℕ} (hk : rt.k = k)
    (swLIdx swRIdx : Fin M → Fin (k * 2 ^ k) → Bool)
    (enL enR : Fin M → Fin Rb → Fin 3 → Bool)
    (f : Bank.BatchW H' (fun _ => w) M Rb qt hb Kb (Bank.BatchW.ancN k Rb) → ι)
    (r : Fin (Rb * qt + Rb * qt) → ι)
    (gExt : Bits (Fin Lr) × Bits (Fin Lin) → ι) (lab : Fin (Lr + Lc + Lin) → ι)
    (ec : Bits (Fin Lc) → ι) (Wext : Bits (Fin Lc) × Fin (Rb * qt + Rb * qt + 1) → ι)
    (acc : ι) (c : Fin (Rb * qt + Rb * qt) → ι) (c₀ : ι)
    (Q : Bits (Fin (Lr + Lc + Lin)) →
      Matrix (Fin (Rb * qt + Rb * qt)) (Fin (Rb * qt + Rb * qt)) (ZMod 2)) :
    (packedSupplyDescIdx W τ rt hk swLIdx swRIdx enL enR f r gExt lab ec Wext acc c c₀ Q).NoCrossDep := by
  subst hk
  exact packedSupplyDesc_noCrossDep ..

lemma packedSupplyDescIdx_elem {ι : Type*} [Fintype ι] [DecidableEq ι]
    {Lx M q H w H' Rb qt hb Kb Lr Lc Lin : ℕ}
    (W : Supply.Wires ι (Lx + M) q H w)
    (τ : Fin hb ≃ Bank.TileIdx (fun _ : Fin H' => w) qt) (rt : Bank.Router Rb hb)
    {k : ℕ} (hk : rt.k = k)
    (swLIdx swRIdx : Fin M → Fin (k * 2 ^ k) → Bool)
    (enL enR : Fin M → Fin Rb → Fin 3 → Bool)
    {f : Bank.BatchW H' (fun _ => w) M Rb qt hb Kb (Bank.BatchW.ancN k Rb) → ι}
    (hf : Function.Injective f)
    {r : Fin (Rb * qt + Rb * qt) → ι} (hfr : ∀ x i, f x ≠ r i)
    {gExt : Bits (Fin Lr) × Bits (Fin Lin) → ι} {lab : Fin (Lr + Lc + Lin) → ι}
    {ec : Bits (Fin Lc) → ι} {Wext : Bits (Fin Lc) × Fin (Rb * qt + Rb * qt + 1) → ι}
    {acc : ι} {c : Fin (Rb * qt + Rb * qt) → ι} {c₀ : ι}
    (hw : Prop21.ExtReadWires gExt (Prop21.labColReg lab) ec Wext acc (Prop21.wordDst c c₀))
    (Q : Bits (Fin (Lr + Lc + Lin)) →
      Matrix (Fin (Rb * qt + Rb * qt)) (Fin (Rb * qt + Rb * qt)) (ZMod 2)) :
    (packedSupplyDescIdx W τ rt hk swLIdx swRIdx enL enR f r gExt lab ec Wext acc c c₀ Q).circ.Elem := by
  subst hk
  exact packedSupplyDesc_elem W τ rt _ _ enL enR hf hfr hw Q

theorem counts_packed_slots_idx {ι : Type*} [Fintype ι] [DecidableEq ι]
    {Lx M q H w H' Rb qt hb Kb Lr Lc Lin : ℕ}
    (W : Supply.Wires ι (Lx + M) q H w)
    (τ : Fin hb ≃ Bank.TileIdx (fun _ : Fin H' => w) qt) (rt : Bank.Router Rb hb)
    {k : ℕ} (hk : rt.k = k)
    (swLIdx swRIdx : Fin M → Fin (k * 2 ^ k) → Bool)
    (enL enR : Fin M → Fin Rb → Fin 3 → Bool)
    (f : Bank.BatchW H' (fun _ => w) M Rb qt hb Kb (Bank.BatchW.ancN k Rb) → ι)
    (r : Fin (Rb * qt + Rb * qt) → ι)
    (gExt : Bits (Fin Lr) × Bits (Fin Lin) → ι) (lab : Fin (Lr + Lc + Lin) → ι)
    (ec : Bits (Fin Lc) → ι) (Wext : Bits (Fin Lc) × Fin (Rb * qt + Rb * qt + 1) → ι)
    (acc : ι) (c : Fin (Rb * qt + Rb * qt) → ι) (c₀ : ι)
    (Q : Bits (Fin (Lr + Lc + Lin)) →
      Matrix (Fin (Rb * qt + Rb * qt)) (Fin (Rb * qt + Rb * qt)) (ZMod 2))
    {B T : ℕ}
    (hB : ∀ s, (Prop21.extCorr gExt lab ec Wext acc c c₀ (Bank.BatchW.bankReg f) Q s).length ≤ B)
    (hT : ∀ s, ((Prop21.extCorr gExt lab ec Wext acc c c₀ (Bank.BatchW.bankReg f) Q s).map
      Gate.tof).sum ≤ T) :
    let D := packedSupplyDescIdx W τ rt hk swLIdx swRIdx enL enR f r gExt lab ec Wext acc c c₀ Q
    D.circ.tofCount ≤
        2 * (H * (w + w) * (3 * (q * q) + 2 * q)) +
          (2 * (2 * (qt * (2 * (k * 2 ^ k) + 3 * Rb))) + T) ∧
      D.circ.opCount ≤
        H * 3 * (w + w) + 2 * (6 * (q * q) + H * (w + w) * (3 * (q * q) + 2 * q)) +
          (2 * (2 * (hb * qt) + 2 * (qt * (2 * hb + 6 * (k * 2 ^ k) + 3 * Rb))) +
            2 * (Bank.BatchW.ancN k Rb * M) + (3 * (Rb * qt + Rb * qt) + B)) := by
  subst hk
  exact counts_packed_slots_of_settings W τ rt _ _ enL enR f r gExt lab ec Wext acc c c₀ Q hB hT

theorem records_packed_slots_idx {ι : Type*} [Fintype ι] [DecidableEq ι]
    {Lr Lc Lin M q H w H' Rb qt hb Kb : ℕ}
    (W : Supply.Wires ι ((Lr + Lc + Lin) + M) q H w)
    (evE : Fin H' ≃ Fin H × Parity.Enc q)
    (G : Bits (Fin (Lr + Lc + Lin)) → Fin M → Fin q × Fin q → Fin H →
      Matrix (Fin w) (Fin w) (ZMod 2))
    (τ : Fin hb ≃ Bank.TileIdx (fun _ : Fin H' => w) qt)
    (m : Fin M → Fin hb → Fin Rb × Fin Rb) (hm : Bank.IsBank m)
    (rt : Bank.Router Rb hb) {k : ℕ} (hk : rt.k = k)
    (swLIdx swRIdx : Fin M → Fin (k * 2 ^ k) → Bool)
    (enL enR : Fin M → Fin Rb → Fin 3 → Bool)
    (hval : ValidSettingsIdxK m rt hk swLIdx swRIdx enL enR) (hqt : 0 < qt)
    {f : Bank.BatchW H' (fun _ => w) M Rb qt hb Kb (Bank.BatchW.ancN k Rb) → ι}
    (hf : Function.Injective f)
    (hA : ∀ e i, f (.portA e i) = W.sW (evE e).1 (evE e).2 (Fin.castAdd w i))
    (hB : ∀ e i, f (.portB e i) = W.sW (evE e).1 (evE e).2 (Fin.natAdd w i))
    (hind : ∀ a, f (.ind a) = W.indG a)
    (hscr : ∀ b, (∀ e i, b ≠ .portA e i) → (∀ e i, b ≠ .portB e i) → (∀ a, b ≠ .ind a) →
      ∀ x, f b ≠ W.e x)
    (r : Fin (Rb * qt + Rb * qt) → ι) (hfr : ∀ x i, f x ≠ r i) (hr : W.Outside r)
    (hW : FeedWires r (Bank.BatchW.bankReg f) W.labX)
    {gExt : Bits (Fin Lr) × Bits (Fin Lin) → ι} {ec : Bits (Fin Lc) → ι}
    {Wext : Bits (Fin Lc) × Fin (Rb * qt + Rb * qt + 1) → ι}
    {acc : ι} {c : Fin (Rb * qt + Rb * qt) → ι} {c₀ : ι} {P : Bits ι → Prop}
    (hc : CorrValid (Prop21.extCorr gExt W.labX ec Wext acc c c₀ (Bank.BatchW.bankReg f)
        (fun u => Parity.blockQ (Bank.BatchW.Fhat τ m (Supply.bankData evE G u))))
      W.labX (Bank.BatchW.bankReg f)
      (fun u => Parity.blockQ (Bank.BatchW.Fhat τ m (Supply.bankData evE G u))) P)
    (hP : Parity.Indep (fun v => ∃ x, f x = v) P) (hPown : Parity.Indep W.Own P)
    {A : ℕ} (g : Fin H → Bits (Fin A) → Matrix (Fin w) (Fin w) (ZMod 2)) (b : Fin H → Fin A → ι)
    (hb : ∀ c i c' d β, b c i ≠ W.yW c' d β) {l : List (Fin H × Fin 3)}
    (hl : l.Perm (Supply.Wires.allSlots H))
    {Kc : Type*} [Fintype Kc] [DecidableEq Kc] {E : Matrix (Bits ι) Kc ℂ}
    (hE : ∀ z k, E z k ≠ 0 →
      ((W.Clean z ∧ ∃ s, ∀ p, z (W.pI p) = decide (p = s)) ∧ z ∘ r = bzero ∧ P z ∧
        Bank.BatchW.Good (z ∘ f)) ∧
      ∃ (a : Fin M) (s : Fin q × Fin q),
        (∀ i, z (W.indG i) = decide (i = a)) ∧ (∀ p, z (W.pI p) = decide (p = s)) ∧
        ∀ c, G (z ∘ W.labX) a s c = g c (z ∘ b c)) :
    RecordsAre
      (packedSupplyDescIdx W τ rt hk swLIdx swRIdx enL enR f r gExt W.labX ec Wext acc c c₀
        (fun u => Parity.blockQ (Bank.BatchW.Fhat τ m (Supply.bankData evE G u)))).circ
      (selQ W.labX r (fun u => Parity.blockQ (Bank.BatchW.Fhat τ m (Supply.bankData evE G u))) *
        Circ.listOp (Circ.hReg r) * E)
      ((l.map fun cd => W.pendC (g cd.1) (b cd.1) cd).prod * E) 1 (teleWeights (Rb * qt)) := by
  subst hk
  exact records_packed_slots_of_settings W evE G τ m hm rt _ _ enL enR hval hqt hf hA hB hind hscr
    hfr hr hW hc hP hPown g b hb hl hE

/-- Pure computable router at depth `j < kk q` matching `(detScheduleBanks.bank hq j hj).rt`,
with `k = bankKC q j` definitionally. -/
def levelRouterC (q : ℕ) (hq : 4095 ≤ q) (j : ℕ) (hj : j < Depth.kk q) :
    Bank.Router (bankRC q j) (Prop21.hEv q j) where
  k := bankKC q j
  nbr :=
    if U0_det ≤ Depth.uu q j then
      fun r _ => BankDet.binPos (bankKC q j) r.1
    else
      fun r _ => (Bank.posIdx (bankKC q j)).symm
        ⟨r.1 % Prop21.hEv q j,
          lt_of_lt_of_le (Nat.mod_lt _ (Prop21.hEv_pos q j)) (hEv_le_two_pow_bankKC hq j hj)⟩
  hh := hEv_le_two_pow_bankKC hq j hj

lemma levelRouterC_k (q : ℕ) (hq : 4095 ≤ q) (j : ℕ) (hj : j < Depth.kk q) :
    (levelRouterC q hq j hj).k = bankKC q j := rfl

/-- Pure computable bank matching `m` at depth `j < kk q`:
above `U0_det`, read from `pub.banks j hj`; below `U0_det`, `Bank.binBank`. -/
def levelBankMC (q : ℕ) (hq : 4095 ≤ q) (pub : PublicLevelData q) (j : ℕ) (hj : j < Depth.kk q) :
    Fin (Prop21.Mgrp q j) → Fin (Prop21.hEv q j) → Fin (bankRC q j) × Fin (bankRC q j) :=
  if hu : U0_det ≤ Depth.uu q j then
    match pub.banks j hj with
    | some b =>
        if hR : b.R = bankRC q j then
          fun a e => (finCongr hR (b.m a e).1, finCongr hR (b.m a e).2)
        else
          fun _ _ => (⟨0, bankRC_pos hq j hj⟩, ⟨0, bankRC_pos hq j hj⟩)
    | none => fun _ _ => (⟨0, bankRC_pos hq j hj⟩, ⟨0, bankRC_pos hq j hj⟩)
  else
    have hR : detFallbackS q j * Prop21.hEv q j = bankRC q j := by
      rw [bankRC_def, if_neg hu]
    fun a e =>
      let p := Bank.binBank (Prop21.Mgrp q j) (Prop21.hEv q j) (detFallbackS q j)
        (Mgrp_le_detFallbackS_sq q j) a e
      (finCongr hR p.1, finCongr hR p.2)

/-- Pure computable flattened left Beneš switch settings at depth `j < kk q`
(indexed by `Fin (bankKC q j * 2 ^ bankKC q j)` via `eSwI`). -/
def levelSwLIdxC (q : ℕ) (hq : 4095 ≤ q) (pub : PublicLevelData q) (j : ℕ) (hj : j < Depth.kk q) :
    Fin (Prop21.Mgrp q j) → Fin (bankKC q j * 2 ^ bankKC q j) → Bool :=
  if _hu : U0_det ≤ Depth.uu q j then
    match pub.banks j hj with
    | some b =>
        if hk : b.k = bankKC q j then
          fun a idx =>
            b.swL a ((eSwI b.k).symm (finCongr (by rw [hk]) idx))
        else fun _ _ => false
    | none => fun _ _ => false
  else fun _ _ => false

/-- Pure computable flattened right Beneš switch settings at depth `j < kk q`
(indexed by `Fin (bankKC q j * 2 ^ bankKC q j)` via `eSwI`). -/
def levelSwRIdxC (q : ℕ) (hq : 4095 ≤ q) (pub : PublicLevelData q) (j : ℕ) (hj : j < Depth.kk q) :
    Fin (Prop21.Mgrp q j) → Fin (bankKC q j * 2 ^ bankKC q j) → Bool :=
  if _hu : U0_det ≤ Depth.uu q j then
    match pub.banks j hj with
    | some b =>
        if hk : b.k = bankKC q j then
          fun a idx =>
            b.swR a ((eSwI b.k).symm (finCongr (by rw [hk]) idx))
        else fun _ _ => false
    | none => fun _ _ => false
  else fun _ _ => false

/-- Pure computable left link enables at depth `j < kk q`. -/
def levelEnLC (q : ℕ) (hq : 4095 ≤ q) (pub : PublicLevelData q) (j : ℕ) (hj : j < Depth.kk q) :
    Fin (Prop21.Mgrp q j) → Fin (bankRC q j) → Fin 3 → Bool :=
  if _hu : U0_det ≤ Depth.uu q j then
    match pub.banks j hj with
    | some b =>
        if hR : b.R = bankRC q j then
          fun a r l => decide (l = 0) && b.enL a ((finCongr hR).symm r)
        else fun _ _ _ => false
    | none => fun _ _ _ => false
  else
    fun a r l => decide (l = 0 ∧ r.1 / Prop21.hEv q j = a.1 / detFallbackS q j)

/-- Pure computable right link enables at depth `j < kk q`. -/
def levelEnRC (q : ℕ) (hq : 4095 ≤ q) (pub : PublicLevelData q) (j : ℕ) (hj : j < Depth.kk q) :
    Fin (Prop21.Mgrp q j) → Fin (bankRC q j) → Fin 3 → Bool :=
  if _hu : U0_det ≤ Depth.uu q j then
    match pub.banks j hj with
    | some b =>
        if hR : b.R = bankRC q j then
          fun a r l => decide (l = 0) && b.enR a ((finCongr hR).symm r)
        else fun _ _ _ => false
    | none => fun _ _ _ => false
  else
    fun a r l => decide (l = 0 ∧ r.1 / Prop21.hEv q j = a.1 % detFallbackS q j)

private lemma runSw_false {κ Q α : Type*} [DecidableEq Q] :
    ∀ (L : List (κ × Q × Q)) (u : Q → α), Bank.runSw (fun _ => false) L u = u
  | [], _ => rfl
  | _ :: L, u => by simp [Bank.runSw_cons, runSw_false L u]

lemma levelBankMC_val_eq_det {q : ℕ} (hq : 4095 ≤ q) {pub : PublicLevelData q}
    (hpub : pub.Valid hq) (j : ℕ) (hj : j < Depth.kk q)
    (a : Fin (Prop21.Mgrp q j)) (e : Fin (Prop21.hEv q j)) :
    (levelBankMC q hq pub j hj a e).1.1 = ((detScheduleBanks.bank hq j hj).m a e).1.1 ∧
    (levelBankMC q hq pub j hj a e).2.1 = ((detScheduleBanks.bank hq j hj).m a e).2.1 := by
  by_cases hu : U0_det ≤ Depth.uu q j
  · obtain ⟨b, hh, hbank, hR, hk, hm, -, -, -, -⟩ := hpub.2 j hj hu
    have hR' : b.R = bankRC q j := hR.trans (bankRC_eq_Rb hq j hj).symm
    simp only [levelBankMC, dif_pos hu, hbank, dif_pos hR', finCongr_apply, Fin.val_cast]
    exact hm a e
  · have hlt : Depth.uu q j < U0_det := not_le.1 hu
    have hbd := detScheduleBanks_bank_of_lt hq j hj hlt
    have hR : detFallbackS q j * Prop21.hEv q j = bankRC q j := by
      rw [bankRC_def, if_neg hu]
    simp only [levelBankMC, dif_neg hu, finCongr_apply, Fin.val_cast]
    rw [hbd]
    exact ⟨rfl, rfl⟩

theorem levelBankMC_isBank {q : ℕ} (hq : 4095 ≤ q) {pub : PublicLevelData q}
    (hpub : pub.Valid hq) (j : ℕ) (hj : j < Depth.kk q) :
    Bank.IsBank (levelBankMC q hq pub j hj) := by
  have his := (detScheduleBanks.bank hq j hj).hm
  have hval := levelBankMC_val_eq_det hq hpub j hj
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro a t t' h
    have h1 : ((detScheduleBanks.bank hq j hj).m a t).1 =
        ((detScheduleBanks.bank hq j hj).m a t').1 :=
      Fin.ext (by rw [← (hval a t).1, ← (hval a t').1]; exact congrArg Fin.val h)
    exact his.left_inj a h1
  · intro a t t' h
    have h1 : ((detScheduleBanks.bank hq j hj).m a t).2 =
        ((detScheduleBanks.bank hq j hj).m a t').2 :=
      Fin.ext (by rw [← (hval a t).2, ← (hval a t').2]; exact congrArg Fin.val h)
    exact his.right_inj a h1
  · intro a t a' t' h
    have h1 : (detScheduleBanks.bank hq j hj).m a t =
        (detScheduleBanks.bank hq j hj).m a' t' :=
      Prod.ext
        (Fin.ext (by rw [← (hval a t).1, ← (hval a' t').1]; exact congrArg (fun p => p.1.1) h))
        (Fin.ext (by rw [← (hval a t).2, ← (hval a' t').2]; exact congrArg (fun p => p.2.1) h))
    exact his.disjoint a t a' t' h1
  · intro a t t' a' t'' htt h
    have h1 : (detScheduleBanks.bank hq j hj).m a' t'' =
        (((detScheduleBanks.bank hq j hj).m a t).1, ((detScheduleBanks.bank hq j hj).m a t').2) :=
      Prod.ext
        (Fin.ext (by rw [← (hval a' t'').1, ← (hval a t).1]; exact congrArg (fun p => p.1.1) h))
        (Fin.ext (by rw [← (hval a' t'').2, ← (hval a t').2]; exact congrArg (fun p => p.2.1) h))
    exact his.induced a t t' a' t'' htt h1

private lemma levelSettings_valid_ge {q : ℕ} (hq : 4095 ≤ q) {pub : PublicLevelData q}
    (j : ℕ) (hj : j < Depth.kk q) (hu : U0_det ≤ Depth.uu q j)
    (b : BankDet.PackedBank (Prop21.Mgrp q j) (Prop21.hEv q j))
    (hh : Prop21.hEv q j ≤ 2 ^ b.k)
    (hbank : pub.banks j hj = some b)
    (hR : b.R = (detScheduleBanks.bank hq j hj).Rb)
    (hk : b.k = (detScheduleBanks.bank hq j hj).rt.k)
    (hσL : ∀ a, ∃ σL : Equiv.Perm (Fin b.k → Bool),
      (∀ e, σL (BankDet.binSrc0 hh e) = BankDet.binPos b.k (b.m a e).1.1) ∧
      ∀ u : (Fin b.k → Bool) → Bool, Bank.runSw (b.swL a) (Bank.net b.k) u = u ∘ σL.symm)
    (hσR : ∀ a, ∃ σR : Equiv.Perm (Fin b.k → Bool),
      (∀ e, σR (BankDet.binSrc0 hh e) = BankDet.binPos b.k (b.m a e).2.1) ∧
      ∀ u : (Fin b.k → Bool) → Bool, Bank.runSw (b.swR a) (Bank.net b.k) u = u ∘ σR.symm)
    (henL : ∀ a r, b.enL a r = decide (∃ e, (b.m a e).1 = r))
    (henR : ∀ a r, b.enR a r = decide (∃ e, (b.m a e).2 = r)) :
    ValidSettingsIdx (levelBankMC q hq pub j hj) (levelRouterC q hq j hj)
      (levelSwLIdxC q hq pub j hj) (levelSwRIdxC q hq pub j hj)
      (levelEnLC q hq pub j hj) (levelEnRC q hq pub j hj) := by
  have hR' : b.R = bankRC q j := hR.trans (bankRC_eq_Rb hq j hj).symm
  have hk' : b.k = bankKC q j := hk.trans (bankKC_eq_k hq j hj).symm
  intro a
  refine Exists.elim (hσL a) fun σL hL => Exists.elim (hσR a) fun σR hR0 => ?_
  have hσL1 := hL.1
  have hσL2 := hL.2
  have hσR1 := hR0.1
  have hσR2 := hR0.2
  have hside : ∀ (σ : Equiv.Perm (Fin b.k → Bool))
      (sw : Bank.SwI b.k → Bool) (en : Fin b.R → Bool)
      (dest : Fin (Prop21.hEv q j) → Fin b.R)
      (hσ1 : ∀ e, σ (BankDet.binSrc0 hh e) = BankDet.binPos b.k (dest e).1)
      (hσ2 : ∀ u : (Fin b.k → Bool) → Bool, Bank.runSw sw (Bank.net b.k) u = u ∘ σ.symm)
      (hen : ∀ r, en r = decide (∃ e, dest e = r)),
      SideSettingsValid (levelRouterC q hq j hj) (fun e => finCongr hR' (dest e))
        (swOfIdx (levelRouterC q hq j hj).k
          (fun idx => sw ((eSwI b.k).symm (finCongr (by rw [levelRouterC_k, hk']) idx))))
        (fun r l => decide (l = 0) && en ((finCongr hR').symm r)) := by
    intro σ sw en dest hσ1 hσ2 hen
    have key : ∀ (k' : ℕ) (hkEq : b.k = k') (hh' : Prop21.hEv q j ≤ 2 ^ k')
        (rt : Bank.Router (bankRC q j) (Prop21.hEv q j))
        (hrt : rt = ⟨k', fun r _ => BankDet.binPos k' r.1, hh'⟩),
        SideSettingsValid rt
          (fun e => finCongr hR' (dest e))
          (swOfIdx rt.k (fun idx =>
            sw ((eSwI b.k).symm (finCongr (by rw [hkEq, hrt]) idx))))
          (fun r l => decide (l = 0) && en ((finCongr hR').symm r)) := by
      rintro k' rfl hh' _ rfl
      refine ⟨σ, fun _ => 0, fun e => ?_, fun u => ?_, fun r l => ?_⟩
      · show BankDet.binPos b.k (finCongr hR' (dest e)).1 = σ (BankDet.binSrc0 hh' e)
        simp only [finCongr_apply, Fin.val_cast]
        exact (hσ1 e).symm
      · have hsw : swOfIdx b.k (fun idx => sw ((eSwI b.k).symm (finCongr rfl idx))) = sw := by
          funext s
          simp [swOfIdx]
        rw [hsw]
        exact hσ2 u
      · dsimp only
        rw [hen]
        apply Bool.eq_iff_iff.2
        simp only [Bool.and_eq_true, decide_eq_true_eq]
        constructor
        · rintro ⟨hl, e, he⟩
          exact ⟨e, by rw [he, Equiv.apply_symm_apply], hl.symm⟩
        · rintro ⟨e, he, hl⟩
          exact ⟨hl.symm, e, by rw [← he, Equiv.symm_apply_apply]⟩
    have hrt : levelRouterC q hq j hj =
        ⟨bankKC q j, fun r _ => BankDet.binPos (bankKC q j) r.1,
          hEv_le_two_pow_bankKC hq j hj⟩ := by
      unfold levelRouterC
      congr 1
      exact if_pos hu
    exact key (bankKC q j) hk' (hEv_le_two_pow_bankKC hq j hj) (levelRouterC q hq j hj) hrt
  refine ⟨?_, ?_⟩
  · simp only [Bank.BatchW.lstL, levelBankMC, levelSwLIdxC, levelEnLC, dif_pos hu, hbank,
      dif_pos hR', dif_pos hk']
    exact hside σL (b.swL a) (b.enL a) (fun e => (b.m a e).1) hσL1 hσL2 (henL a)
  · simp only [Bank.BatchW.lstR, levelBankMC, levelSwRIdxC, levelEnRC, dif_pos hu, hbank,
      dif_pos hR', dif_pos hk']
    exact hside σR (b.swR a) (b.enR a) (fun e => (b.m a e).2) hσR1 hσR2 (henR a)

theorem levelSettings_valid {q : ℕ} (hq : 4095 ≤ q) {pub : PublicLevelData q}
    (hpub : pub.Valid hq) (j : ℕ) (hj : j < Depth.kk q) :
    ValidSettingsIdx (levelBankMC q hq pub j hj) (levelRouterC q hq j hj)
      (levelSwLIdxC q hq pub j hj) (levelSwRIdxC q hq pub j hj)
      (levelEnLC q hq pub j hj) (levelEnRC q hq pub j hj) := by
  by_cases hu : U0_det ≤ Depth.uu q j
  · exact Exists.elim (hpub.2 j hj hu) fun b hb =>
      Exists.elim hb fun hh h =>
        levelSettings_valid_ge hq j hj hu b hh h.1 h.2.1 h.2.2.1
          h.2.2.2.2.1 h.2.2.2.2.2.1 h.2.2.2.2.2.2.1 h.2.2.2.2.2.2.2
  · intro a
    have hhpos : 0 < Prop21.hEv q j := Prop21.hEv_pos q j
    have hR : detFallbackS q j * Prop21.hEv q j = bankRC q j := by
      rw [bankRC_def, if_neg hu]
    have hside : ∀ (bin : ℕ) (hbin : bin < detFallbackS q j),
        SideSettingsValid (levelRouterC q hq j hj)
          (fun e => finCongr hR ⟨bin * Prop21.hEv q j + e.1, Bank.bin_lt hbin e.2⟩)
          (swOfIdx (levelRouterC q hq j hj).k (fun _ => false))
          (fun r l => decide (l = 0 ∧ r.1 / Prop21.hEv q j = bin)) := by
      intro bin hbin
      refine ⟨Equiv.refl _, fun _ => 0, fun e => ?_, fun u => runSw_false _ u, fun r l => ?_⟩
      · simp only [levelRouterC, if_neg hu, Bank.Router.src0, Bank.Router.posE,
          Equiv.refl_apply, finCongr_apply, Fin.val_cast]
        change (Bank.posIdx (bankKC q j)).symm _ = (Bank.posIdx (bankKC q j)).symm _
        congr 1
        apply Fin.ext
        simp only [Fin.val_mk]
        rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt e.2]
      · dsimp only
        congr 1
        apply propext
        constructor
        · rintro ⟨rfl, hdiv⟩
          refine ⟨⟨r.1 % Prop21.hEv q j, Nat.mod_lt _ hhpos⟩, ?_, rfl⟩
          apply Fin.ext
          simp only [finCongr_apply, Fin.val_cast, Fin.val_mk]
          rw [← hdiv, mul_comm]
          exact Nat.div_add_mod r.1 (Prop21.hEv q j)
        · rintro ⟨e, he, rfl⟩
          refine ⟨rfl, ?_⟩
          have hev : bin * Prop21.hEv q j + e.1 = r.1 := by
            have := congrArg Fin.val he
            simpa [finCongr_apply] using this
          rw [← hev, Nat.add_comm, Nat.add_mul_div_right _ _ hhpos, Nat.div_eq_of_lt e.2, zero_add]
    have haLt : a.1 < detFallbackS q j * detFallbackS q j :=
      lt_of_lt_of_le a.2 (Mgrp_le_detFallbackS_sq q j)
    refine ⟨?_, ?_⟩
    · simp only [Bank.BatchW.lstL, levelBankMC, levelSwLIdxC, levelEnLC, dif_neg hu, Bank.binBank]
      exact hside (a.1 / detFallbackS q j) (Bank.div_lt_of_lt_mul haLt)
    · simp only [Bank.BatchW.lstR, levelBankMC, levelSwRIdxC, levelEnRC, dif_neg hu, Bank.binBank]
      exact hside (a.1 % detFallbackS q j) (Bank.mod_lt_of_lt_mul haLt)

end LevelSettings

end Bridge4

/-! ## Section 6 (Bridge 5): Computable Colour-Step and Time-Slot Descriptions -/

section Bridge5

/-! ### Part 5.1: Computable `bloadIOf`, `ploadCOf`, and `colQGComp` -/

section PloadColQ

lemma toList_univ_finOne : (Finset.univ : Finset (Fin 1)).toList = [0] := by
  have hlen : (Finset.univ : Finset (Fin 1)).toList.length = 1 := by
    rw [Finset.length_toList, Finset.card_univ, Fintype.card_fin]
  generalize (Finset.univ : Finset (Fin 1)).toList = l at hlen ⊢
  rcases l with _ | ⟨x, _ | ⟨y, t⟩⟩
  · simp at hlen
  · exact congrArg (fun a => [a]) (Fin.eq_zero x)
  · simp at hlen

lemma copyOutOf_finOne {I : Type*} {ng : ℕ} (P : BProg I ng (Fin 1)) :
    copyOutOf P [0] = P.copyOut := by
  unfold copyOutOf BProg.copyOut
  have he : (Enum.elems : List (Fin 1)) = [0] := by rw [Enum.elems_eq]; rfl
  rw [he]

lemma compileOf_finOne {I : Type*} {ng : ℕ} (P : BProg I ng (Fin 1)) :
    compileOf P [0] = P.compile := by
  unfold compileOf BProg.compile
  rw [copyOutOf_finOne]

/-- Computable compiled Boolean program on persistent wires `inp` with explicit output order. -/
def bloadIOf {I P K : Type} {ng : ℕ} (inp : I → P) (B : BProg I ng K) (outs : List K) :
    List (Gate (P ⊕ (K ⊕ Fin ng))) :=
  (compileOf B outs).map (Gate.map (Node.φB inp))

/-- Computable placed Boolean program on ambient wires `ι` with explicit output order. -/
def ploadCOf {ι I K' : Type} {ng : ℕ} (inp : I → ι) (outw : K' ⊕ Fin ng → ι)
    (B : BProg I ng K') (outs : List K') : List (Gate ι) :=
  (bloadIOf (id : I → I) B outs).map (Gate.map (Sum.elim inp outw))

lemma bloadIOf_finOne {I P : Type} {ng : ℕ} (inp : I → P) (B : BProg I ng (Fin 1)) :
    bloadIOf inp B [0] = Node.bloadI inp B := by
  unfold bloadIOf Node.bloadI
  rw [compileOf_finOne]

lemma ploadCOf_finOne {ι I : Type} {ng : ℕ} (inp : I → ι) (outw : Fin 1 ⊕ Fin ng → ι)
    (B : BProg I ng (Fin 1)) :
    ploadCOf inp outw B [0] = Colour.ploadC inp outw B := by
  unfold ploadCOf Colour.ploadC
  rw [bloadIOf_finOne]

lemma ploadCOf_classical {ι I K' : Type} [Fintype I] [DecidableEq I] [Fintype K'] [DecidableEq K']
    [Enum K'] {ng : ℕ} (inp : I → ι) (outw : K' ⊕ Fin ng → ι) (B : BProg I ng K') (outs : List K') :
    ∀ g ∈ ploadCOf inp outw B outs, Circ.Classical g := by
  intro g hg
  simp only [ploadCOf, bloadIOf, List.mem_map] at hg
  obtain ⟨_, ⟨g₀, hg₀, rfl⟩, rfl⟩ := hg
  have hcl := classical_compileOf B outs g₀ hg₀
  cases g₀ <;> first | trivial | exact hcl.elim

lemma noT_ploadCOf {ι I K' : Type} [Fintype I] [DecidableEq I] [Fintype K'] [DecidableEq K']
    [Enum K'] {ng : ℕ} (inp : I → ι) (outw : K' ⊕ Fin ng → ι) (B : BProg I ng K') (outs : List K') :
    ∀ g ∈ ploadCOf inp outw B outs, g.NoT := fun g hg =>
  (ploadCOf_classical inp outw B outs g hg).noT

lemma ploadCOf_frame {ι I K' : Type} {ng : ℕ} (inp : I → ι) (outw : K' ⊕ Fin ng → ι)
    (B : BProg I ng K') (outs : List K') :
    Circ.Frame (ploadCOf inp outw B outs) (fun w => ∃ u, Sum.elim inp outw u = w) := by
  intro g hg w hw
  simp only [ploadCOf, bloadIOf, List.mem_map] at hg
  obtain ⟨_, ⟨g₀, -, rfl⟩, rfl⟩ := hg
  rw [Gate.wires_map, List.mem_map] at hw
  obtain ⟨u, -, rfl⟩ := hw
  exact ⟨u, rfl⟩

lemma length_ploadCOf_eq {ι I K' : Type} [Fintype I] [DecidableEq I] [Fintype K'] [DecidableEq K']
    [Enum K'] {ng : ℕ} (inp : I → ι) (outw : K' ⊕ Fin ng → ι) (B : BProg I ng K') (outs : List K')
    (hnd : outs.Nodup) (hall : ∀ o, o ∈ outs) :
    (ploadCOf inp outw B outs).length = (Colour.ploadC inp outw B).length := by
  simp only [ploadCOf, bloadIOf, Colour.ploadC, Node.bloadI, List.length_map]
  exact length_compileOf_eq B outs hnd hall

lemma tof_ploadCOf_eq {ι I K' : Type} [Fintype I] [DecidableEq I] [Fintype K'] [DecidableEq K']
    [Enum K'] {ng : ℕ} (inp : I → ι) (outw : K' ⊕ Fin ng → ι) (B : BProg I ng K') (outs : List K') :
    ((ploadCOf inp outw B outs).map Gate.tof).sum =
      ((Colour.ploadC inp outw B).map Gate.tof).sum := by
  have he1 : ∀ {α β : Type} (f : α → β), Gate.tof ∘ Gate.map f = Gate.tof := fun f =>
    funext fun g => Gate.tof_map f g
  unfold ploadCOf bloadIOf Colour.ploadC Node.bloadI
  rw [List.map_map, he1, List.map_map, he1, List.map_map, he1, List.map_map, he1]
  exact tof_compileOf_eq B outs

lemma listFn_ploadCOf_eq {ι I K' : Type} [Fintype ι] [DecidableEq ι]
    [Fintype I] [DecidableEq I] [Fintype K'] [DecidableEq K'] [Enum K']
    {ng : ℕ} {inp : I → ι} {outw : K' ⊕ Fin ng → ι}
    (hg : Function.Injective (Sum.elim inp outw))
    (B : BProg I ng K') (outs : List K') (hnd : outs.Nodup) (hall : ∀ o, o ∈ outs) :
    Circ.listFn (ploadCOf inp outw B outs) = Circ.listFn (Colour.ploadC inp outw B) := by
  funext z
  unfold ploadCOf bloadIOf Colour.ploadC Node.bloadI
  rw [Node.listFn_map hg, Node.listFn_map hg]
  congr 1
  rw [Node.listFn_map (Node.φB_injective Function.injective_id),
    Node.listFn_map (Node.φB_injective Function.injective_id),
    listFn_compileOf_eq B outs hnd hall]

lemma listOp_ploadCOf_eq {ι I K' : Type} [Fintype ι] [DecidableEq ι]
    [Fintype I] [DecidableEq I] [Fintype K'] [DecidableEq K'] [Enum K']
    {ng : ℕ} {inp : I → ι} {outw : K' ⊕ Fin ng → ι}
    (hg : Function.Injective (Sum.elim inp outw))
    (B : BProg I ng K') (outs : List K') (hnd : outs.Nodup) (hall : ∀ o, o ∈ outs) :
    Circ.listOp (ploadCOf inp outw B outs) = Circ.listOp (Colour.ploadC inp outw B) := by
  rw [Circ.listOp_classical _ (ploadCOf_classical inp outw B outs),
    Circ.listOp_classical _ (Colour.ploadC_classical inp outw B),
    listFn_ploadCOf_eq hg B outs hnd hall]

/-- Computable raw coherent colour-test gate list (identical to `Prop21.colQGRaw`). -/
def colQGRawComp {ι : Type} {h : ℕ} (cA : Bool → Fin h → Bool) (adj qEn : ι)
    (pG rG : Fin h → ι) (out : ι) (anc : Prop21.ColAnc h → ι) : List (Gate ι) :=
  [Gate.x (anc (.inl 0))] ++
    (compileOf (Node.colP h cA) [0]).map (Gate.map (Prop21.colQPlace cA adj qEn pG rG out anc)) ++
    [Gate.x (anc (.inl 0))]

/-- Computable elementary coherent colour test (literally equal to `Prop21.colQG`). -/
def colQGComp {ι : Type} [DecidableEq ι] {h : ℕ} (cA : Bool → Fin h → Bool) (adj qEn : ι)
    (pG rG : Fin h → ι) (out : ι) (anc : Prop21.ColAnc h → ι) : List (Gate ι) :=
  Prop21.legalClass (colQGRawComp cA adj qEn pG rG out anc)

lemma colQGComp_eq {ι : Type} [Fintype ι] [DecidableEq ι] {h : ℕ}
    (cA : Bool → Fin h → Bool) (adj qEn : ι)
    (pG rG : Fin h → ι) (out : ι) (anc : Prop21.ColAnc h → ι) :
    colQGComp cA adj qEn pG rG out anc = Prop21.colQG cA adj qEn pG rG out anc := by
  unfold colQGComp Prop21.colQG colQGRawComp Prop21.colQGRaw
  rw [compileOf_finOne]

end PloadColQ

/-! ### Part 5.2: Computable `eWNComp`, `ColWiresC`, and `colourStepDesc` -/

section ColourStepDesc

/-- Canonical computable bijection `Unit ≃ Fin 1`. -/
def unitEquivFinOneC : Unit ≃ Fin 1 where
  toFun _ := 0
  invFun _ := ()
  left_inv _ := rfl
  right_inv i := (Fin.eq_zero i).symm

/-- Canonical computable linear enumeration `Fin (wnCard h j nCW) ≃ Prog.WN h j CW`. -/
def eWNComp (h j nCW : ℕ) {CW : Type} (eCW : CW ≃ Fin nCW) :
    Fin (wnCard h j nCW) ≃ Prog.WN h j CW :=
  ((Equiv.sumCongr (Equiv.refl (Fin 2))
    (Equiv.sumCongr unitEquivFinOneC
      ((Equiv.sumCongr finSumFinEquiv eCW).trans finSumFinEquiv))).trans
    ((Equiv.sumCongr (Equiv.refl (Fin 2)) finSumFinEquiv).trans finSumFinEquiv)).symm

/-- Canonical computable enumeration of `Prog.WN (hcL q h) (jcL q h) (WW4C q h)`. -/
def eWNCompL (q h : ℕ) :
    Fin (wnCardC q h) ≃ Prog.WN (Round.hcL q h) (Round.jcL q h) (WW4C q h) :=
  eWNComp (Round.hcL q h) (Round.jcL q h)
    (ww4Card (gridExpC q) (Round.hcL q) (Round.jcL q) h)
    (eWW4 (gridExpC q) (Round.hcL q) (Round.jcL q) h)

/-- Computable local-ancilla domain of one colour step using explicit `nW : ℕ` (no
`Fintype.card`). -/
abbrev ColAncDomC (nW : ℕ) (ColAnc : Type) : Type :=
  (Fin 6 ⊕ Fin 23) ⊕ ((Unit ⊕ ColAnc) ⊕ (Fin 2 ⊕ (Unit ⊕ Fin nW)))

/-- Computable full wire domain of one colour step using explicit `nW : ℕ`. -/
abbrev ColDomC (h j nW : ℕ) (CW CD ColAnc : Type) : Type :=
  Prop21.ColPers h j CW CD ⊕ ColAncDomC nW ColAnc

/-- Computable injective wire placement of one colour step with explicit `nW : ℕ`. -/
structure ColWiresC (ι : Type) (h j nW : ℕ) (CW CD ColAnc : Type) where
  e : ColDomC h j nW CW CD ColAnc → ι
  inj : Function.Injective e

namespace ColWiresC

variable {ι : Type} {h j nW : ℕ} {CW CD ColAnc : Type}

def map {κ : Type} (W : ColWiresC ι h j nW CW CD ColAnc) (f : ι → κ)
    (hf : Function.Injective f) : ColWiresC κ h j nW CW CD ColAnc :=
  ⟨f ∘ W.e, hf.comp W.inj⟩

variable (W : ColWiresC ι h j nW CW CD ColAnc)

lemma ne_of {a b : ColDomC h j nW CW CD ColAnc} (hab : a ≠ b) : W.e a ≠ W.e b :=
  fun h' => hab (W.inj h')

def sel (s : Fin 4) : ι := W.e (.inl (.inl (.inl s)))
def md (i : Fin 2) : ι := W.e (.inl (.inl (.inr i)))
def adj : ι := W.md 0
def en : ι := W.md 1
def nod (v : Prog.WN h j CW ⊕ Prog.DQ h j CD) : ι := W.e (.inl (.inr v))
def coin (c : Fin 2) : ι := W.nod (.inl (.inl c))
def flag : ι := W.nod (.inl (.inr (.inl ())))
def r (v : Prog.FW h j) : ι := W.nod (.inl (.inr (.inr (.inl v))))
def cw (w : CW) : ι := W.nod (.inl (.inr (.inr (.inr w))))
def g : ι := W.nod (.inr (.inl ()))
def p (v : Prog.FW h j) : ι := W.nod (.inr (.inr (.inl v)))
def cd (d : CD) : ι := W.nod (.inr (.inr (.inr d)))
def qCh : CW ⊕ CD → ι := Sum.elim W.cw W.cd
def qX (v : Prog.XQ h j CW CD) : ι := W.nod (Prog.eP (.inr (.inr v)))
def anc (a : ColAncDomC nW ColAnc) : ι := W.e (.inr a)
def brOut (o : Fin 6) : ι := W.anc (.inl (.inl o))
def brAnc (a : Fin 23) : ι := W.anc (.inl (.inr a))
def brReg (v : Fin 6 ⊕ Fin 23) : ι := W.anc (.inl v)
def colOut : ι := W.anc (.inr (.inl (.inl ())))
def colAnc (a : ColAnc) : ι := W.anc (.inr (.inl (.inr a)))
def chMd (i : Fin 2) : ι := W.anc (.inr (.inr (.inl i)))
def chAdj : ι := W.chMd 0
def chEn : ι := W.chMd 1
def reflOut : ι := W.anc (.inr (.inr (.inr (.inl ()))))
def reflAnc (a : Fin nW) : ι := W.anc (.inr (.inr (.inr (.inr a))))
def reflReg : Fin 1 ⊕ Fin nW → ι
  | .inl _ => W.reflOut
  | .inr a => W.reflAnc a

/-- Transport `ColAncDom` to `ColAncDomC` along `hnW : nW = Fintype.card (Prog.WN h j CW)`
(proof-level only). -/
def ancCast [Fintype CW] (hnW : nW = Fintype.card (Prog.WN h j CW)) :
    Prop21.ColAncDom h j CW ColAnc ≃ ColAncDomC nW ColAnc :=
  Equiv.sumCongr (Equiv.refl _)
    (Equiv.sumCongr (Equiv.refl _)
      (Equiv.sumCongr (Equiv.refl _)
        (Equiv.sumCongr (Equiv.refl _) (finCongr hnW.symm))))

/-- Proof-level conversion from `ColWiresC` to `Prop21.ColWires`, keeping every persistent and
non-reflection ancilla accessor definitionally equal. -/
def toColWires [Fintype CW] (hnW : nW = Fintype.card (Prog.WN h j CW)) :
    Prop21.ColWires ι h j CW CD ColAnc where
  e := W.e ∘ Equiv.sumCongr (Equiv.refl _) (ancCast hnW)
  inj := W.inj.comp (Equiv.sumCongr (Equiv.refl _) (ancCast hnW)).injective

@[simp] lemma toColWires_sel [Fintype CW] (hnW : nW = Fintype.card (Prog.WN h j CW)) (s : Fin 4) :
    (W.toColWires hnW).sel s = W.sel s := rfl
@[simp] lemma toColWires_md [Fintype CW] (hnW : nW = Fintype.card (Prog.WN h j CW)) (i : Fin 2) :
    (W.toColWires hnW).md i = W.md i := rfl
@[simp] lemma toColWires_adj [Fintype CW] (hnW : nW = Fintype.card (Prog.WN h j CW)) :
    (W.toColWires hnW).adj = W.adj := rfl
@[simp] lemma toColWires_en [Fintype CW] (hnW : nW = Fintype.card (Prog.WN h j CW)) :
    (W.toColWires hnW).en = W.en := rfl
@[simp] lemma toColWires_nod [Fintype CW] (hnW : nW = Fintype.card (Prog.WN h j CW)) (v) :
    (W.toColWires hnW).nod v = W.nod v := rfl
@[simp] lemma toColWires_coin [Fintype CW] (hnW : nW = Fintype.card (Prog.WN h j CW)) (c) :
    (W.toColWires hnW).coin c = W.coin c := rfl
@[simp] lemma toColWires_flag [Fintype CW] (hnW : nW = Fintype.card (Prog.WN h j CW)) :
    (W.toColWires hnW).flag = W.flag := rfl
@[simp] lemma toColWires_g [Fintype CW] (hnW : nW = Fintype.card (Prog.WN h j CW)) :
    (W.toColWires hnW).g = W.g := rfl
@[simp] lemma toColWires_p [Fintype CW] (hnW : nW = Fintype.card (Prog.WN h j CW)) (v) :
    (W.toColWires hnW).p v = W.p v := rfl
@[simp] lemma toColWires_r [Fintype CW] (hnW : nW = Fintype.card (Prog.WN h j CW)) (v) :
    (W.toColWires hnW).r v = W.r v := rfl
@[simp] lemma toColWires_qCh [Fintype CW] (hnW : nW = Fintype.card (Prog.WN h j CW)) (x) :
    (W.toColWires hnW).qCh x = W.qCh x := by rcases x with w | d <;> rfl
@[simp] lemma toColWires_qX [Fintype CW] (hnW : nW = Fintype.card (Prog.WN h j CW)) (v) :
    (W.toColWires hnW).qX v = W.qX v := rfl
@[simp] lemma toColWires_brOut [Fintype CW] (hnW : nW = Fintype.card (Prog.WN h j CW)) (o) :
    (W.toColWires hnW).brOut o = W.brOut o := rfl
@[simp] lemma toColWires_brReg [Fintype CW] (hnW : nW = Fintype.card (Prog.WN h j CW)) (v) :
    (W.toColWires hnW).brReg v = W.brReg v := rfl
@[simp] lemma toColWires_colOut [Fintype CW] (hnW : nW = Fintype.card (Prog.WN h j CW)) :
    (W.toColWires hnW).colOut = W.colOut := rfl
@[simp] lemma toColWires_colAnc [Fintype CW] (hnW : nW = Fintype.card (Prog.WN h j CW)) (a) :
    (W.toColWires hnW).colAnc a = W.colAnc a := rfl
@[simp] lemma toColWires_chAdj [Fintype CW] (hnW : nW = Fintype.card (Prog.WN h j CW)) :
    (W.toColWires hnW).chAdj = W.chAdj := rfl
@[simp] lemma toColWires_chEn [Fintype CW] (hnW : nW = Fintype.card (Prog.WN h j CW)) :
    (W.toColWires hnW).chEn = W.chEn := rfl
@[simp] lemma toColWires_reflOut [Fintype CW] (hnW : nW = Fintype.card (Prog.WN h j CW)) :
    (W.toColWires hnW).reflOut = W.reflOut := rfl
@[simp] lemma toColWires_reflAnc [Fintype CW] (hnW : nW = Fintype.card (Prog.WN h j CW)) (a) :
    (W.toColWires hnW).reflAnc a = W.reflAnc (finCongr hnW.symm a) := rfl

end ColWiresC

section ColourGates

variable {ι : Type} [DecidableEq ι]
variable {h j nW : ℕ} {CW CD ColAnc : Type}

def coinHComp (W : ColWiresC ι h j nW CW CD ColAnc) : List (Gate ι) :=
  [Gate.h (W.coin 0), Gate.h (W.coin 1)]

def inpBComp (W : ColWiresC ι h j nW CW CD ColAnc) : Fin 8 → ι :=
  (Sum.elim W.md (Sum.elim W.coin W.sel)) ∘ Colour.eIB.symm

def l1WComp (W : ColWiresC ι h j nW CW CD ColAnc) (df : Bool) :
    Fin 6 ⊕ Fin (Colour.brGates df).length → ι :=
  fun v => W.brReg (Sum.map id (finCongr (Colour.length_brGates df)) v)

def L1RawComp (W : ColWiresC ι h j nW CW CD ColAnc) (df : Bool) : List (Gate ι) :=
  ploadCOf (inpBComp W) (l1WComp W df) (Colour.brQ df) (List.finRange 6)

def L1Comp (W : ColWiresC ι h j nW CW CD ColAnc) (df : Bool) : List (Gate ι) :=
  Prop21.colLegalList (L1RawComp W df)

def czAComp (W : ColWiresC ι h j nW CW CD ColAnc) : List (Gate ι) :=
  Prop21.colLegalList [Gate.cz (W.brOut 1) W.g]

def flipGComp (W : ColWiresC ι h j nW CW CD ColAnc) : List (Gate ι) :=
  [Gate.cnot W.colOut W.g]

def tailGComp (W : ColWiresC ι h j nW CW CD ColAnc) : List (Gate ι) :=
  Prop21.colLegalList
    [Gate.cz (W.brOut 2) W.g, Gate.cnot (W.brOut 3) W.flag, Gate.s (W.brOut 4), Gate.z (W.brOut 5)]

def signLComp (W : ColWiresC ι h j nW CW CD ColAnc) : List (Gate ι) :=
  [Gate.z W.en]

def inpRComp (W : ColWiresC ι h j nW CW CD ColAnc) (eW : Fin nW ≃ Prog.WN h j CW) :
    Fin (1 + nW) → ι :=
  (Sum.elim (fun _ => W.en) (fun i => W.nod (.inl (eW i)))) ∘ (Colour.eIA nW).symm

def l3WComp (W : ColWiresC ι h j nW CW CD ColAnc) :
    Fin 1 ⊕ Fin (Colour.andGates nW).length → ι :=
  fun v => W.reflReg (Sum.map id (finCongr (Colour.length_andGates nW)) v)

def L3RawComp (W : ColWiresC ι h j nW CW CD ColAnc) (eW : Fin nW ≃ Prog.WN h j CW) :
    List (Gate ι) :=
  ploadCOf (inpRComp W eW) (l3WComp W) (Colour.andQ nW) [0]

def L3Comp (W : ColWiresC ι h j nW CW CD ColAnc) (eW : Fin nW ≃ Prog.WN h j CW) :
    List (Gate ι) :=
  Prop21.colLegalList (L3RawComp W eW)

def reflLComp (W : ColWiresC ι h j nW CW CD ColAnc) (eW : Fin nW ≃ Prog.WN h j CW) :
    List (Gate ι) :=
  L3Comp W eW ++ [Gate.z W.reflOut] ++ (L3Comp W eW).reverse

def preMidComp (W : ColWiresC ι h j nW CW CD ColAnc) (colQ chMd : List (Gate ι)) (df : Bool) :
    List (Gate ι) :=
  L1Comp W df ++ czAComp W ++ (colQ ++ chMd)

def postMidComp (W : ColWiresC ι h j nW CW CD ColAnc) (colQ chMd : List (Gate ι)) (df : Bool) :
    List (Gate ι) :=
  (chMd.reverse ++ flipGComp W ++ colQ.reverse) ++ tailGComp W ++ (L1Comp W df).reverse

def execPreComp (W : ColWiresC ι h j nW CW CD ColAnc) (prep colQ chMd : List (Gate ι))
    (df : Bool) : List (Gate ι) :=
  coinHComp W ++ prep ++ preMidComp W colQ chMd df

def execPostComp (W : ColWiresC ι h j nW CW CD ColAnc) (prep colQ chMd : List (Gate ι))
    (df : Bool) : List (Gate ι) :=
  postMidComp W colQ chMd df ++ prep.reverse ++ coinHComp W

def preCComp (W : ColWiresC ι h j nW CW CD ColAnc) (eW : Fin nW ≃ Prog.WN h j CW)
    (prep colQ chMd : List (Gate ι)) : Fin 3 → List (Gate ι)
  | 0 => execPreComp W prep colQ chMd false
  | 1 => reflLComp W eW ++ execPreComp W prep colQ chMd true
  | 2 => reflLComp W eW ++ execPreComp W prep colQ chMd false

def postCComp (W : ColWiresC ι h j nW CW CD ColAnc) (prep colQ chMd : List (Gate ι)) :
    Fin 3 → List (Gate ι)
  | 0 => execPostComp W prep colQ chMd false
  | 1 => execPostComp W prep colQ chMd true
  | 2 => execPostComp W prep colQ chMd false ++ signLComp W

/-- Pure computable `CircuitDesc` for one wrapped colour child call `d : Fin 3`. -/
def callStepDesc (W : ColWiresC ι h j nW CW CD ColAnc) (eW : Fin nW ≃ Prog.WN h j CW)
    (prep colQ chMd : List (Gate ι)) (dCall : Fin 3 → CircuitDesc ι) (d : Fin 3) :
    CircuitDesc ι :=
  .seq (.seq (.gates (preCComp W eW prep colQ chMd d)) (dCall d))
    (.gates (postCComp W prep colQ chMd d))

/-- Pure computable `CircuitDesc` for the generalized 3-call colour step (mirroring
`Prop21.colourStepG`). -/
def colourStepDesc (W : ColWiresC ι h j nW CW CD ColAnc) (eW : Fin nW ≃ Prog.WN h j CW)
    (prep colQ chMd : List (Gate ι)) (dCall : Fin 3 → CircuitDesc ι) : CircuitDesc ι :=
  .seq (.seq (callStepDesc W eW prep colQ chMd dCall 0)
    (callStepDesc W eW prep colQ chMd dCall 1))
    (callStepDesc W eW prep colQ chMd dCall 2)

lemma callStepDesc_noCrossDep (W : ColWiresC ι h j nW CW CD ColAnc) (eW : Fin nW ≃ Prog.WN h j CW)
    (prep colQ chMd : List (Gate ι)) {dCall : Fin 3 → CircuitDesc ι}
    (hnc : ∀ d, (dCall d).NoCrossDep) (d : Fin 3) :
    (callStepDesc W eW prep colQ chMd dCall d).NoCrossDep :=
  ⟨⟨trivial, hnc d⟩, trivial⟩

lemma colourStepDesc_noCrossDep (W : ColWiresC ι h j nW CW CD ColAnc) (eW : Fin nW ≃ Prog.WN h j CW)
    (prep colQ chMd : List (Gate ι)) {dCall : Fin 3 → CircuitDesc ι}
    (hnc : ∀ d, (dCall d).NoCrossDep) :
    (colourStepDesc W eW prep colQ chMd dCall).NoCrossDep :=
  ⟨⟨callStepDesc_noCrossDep W eW prep colQ chMd hnc 0,
    callStepDesc_noCrossDep W eW prep colQ chMd hnc 1⟩,
    callStepDesc_noCrossDep W eW prep colQ chMd hnc 2⟩

lemma callStepDesc_circ (W : ColWiresC ι h j nW CW CD ColAnc) (eW : Fin nW ≃ Prog.WN h j CW)
    (prep colQ chMd : List (Gate ι)) {dCall : Fin 3 → CircuitDesc ι}
    (hnc : ∀ d, (dCall d).NoCrossDep) (d : Fin 3) :
    (callStepDesc W eW prep colQ chMd dCall d).circ =
      ((Circ.ofList (preCComp W eW prep colQ chMd d)).seq (dCall d).circ).seq
        (Circ.ofList (postCComp W prep colQ chMd d)) := by
  unfold callStepDesc
  rw [CircuitDesc.circ_seq _ _ (by simp [CircuitDesc.NoCrossDep]),
    CircuitDesc.circ_seq _ _ (hnc d), CircuitDesc.circ_gates, CircuitDesc.circ_gates]

lemma colourStepDesc_circ (W : ColWiresC ι h j nW CW CD ColAnc) (eW : Fin nW ≃ Prog.WN h j CW)
    (prep colQ chMd : List (Gate ι)) {dCall : Fin 3 → CircuitDesc ι}
    (hnc : ∀ d, (dCall d).NoCrossDep) :
    (colourStepDesc W eW prep colQ chMd dCall).circ =
      ((callStepDesc W eW prep colQ chMd dCall 0).circ.seq
        (callStepDesc W eW prep colQ chMd dCall 1).circ).seq
        (callStepDesc W eW prep colQ chMd dCall 2).circ := by
  unfold colourStepDesc
  rw [CircuitDesc.circ_seq _ _ (callStepDesc_noCrossDep W eW prep colQ chMd hnc 2),
    CircuitDesc.circ_seq _ _ (callStepDesc_noCrossDep W eW prep colQ chMd hnc 1)]

section ColourProofs

variable [Fintype ι] [Fintype CW] [DecidableEq CW] [Fintype CD] [DecidableEq CD]
  [Fintype ColAnc] [DecidableEq ColAnc]

lemma L3RawComp_eq (W : ColWiresC ι h j nW CW CD ColAnc) (eW : Fin nW ≃ Prog.WN h j CW) :
    L3RawComp W eW = Colour.ploadC (inpRComp W eW) (l3WComp W) (Colour.andQ nW) :=
  ploadCOf_finOne _ _ _

lemma inpRComp_l3_injective (W : ColWiresC ι h j nW CW CD ColAnc) (eW : Fin nW ≃ Prog.WN h j CW) :
    Function.Injective (Sum.elim (inpRComp W eW) (l3WComp W)) := by
  have hin : Function.Injective (inpRComp W eW) := by
    unfold inpRComp
    refine Function.Injective.comp ?_ (Colour.eIA nW).symm.injective
    rintro (u | u) (v | v) hab
    · exact congrArg Sum.inl (Subsingleton.elim u v)
    · exact absurd hab (W.ne_of (by simp))
    · exact absurd hab (W.ne_of (by simp))
    · have h' := W.inj hab
      simp only [ColWiresC.nod, Sum.inl.injEq, Sum.inr.injEq] at h'
      exact congrArg Sum.inr (eW.injective h')
  rintro (a | a) (b | b) hab
  · rw [hin hab]
  · exfalso
    simp only [Sum.elim_inl, Sum.elim_inr, inpRComp, Function.comp_apply] at hab
    generalize (Colour.eIA nW).symm a = u at hab
    rcases u with u | u <;> rcases b with b | b <;> exact W.ne_of (by simp) hab
  · exfalso
    simp only [Sum.elim_inl, Sum.elim_inr, inpRComp, Function.comp_apply] at hab
    generalize (Colour.eIA nW).symm b = u at hab
    rcases u with u | u <;> rcases a with a | a <;> exact W.ne_of (by simp) hab.symm
  · simp only [Sum.elim_inr] at hab
    rcases a with a | a <;> rcases b with b | b
    · exact congrArg (Sum.inr ∘ Sum.inl) (Subsingleton.elim a b)
    · exact absurd hab (W.ne_of (by simp))
    · exact absurd hab (W.ne_of (by simp))
    · have h' := W.inj hab
      simp_all [l3WComp, ColWiresC.reflReg, ColWiresC.reflAnc, ColWiresC.anc]

lemma listFn_L1Comp_eq (W : ColWiresC ι h j nW CW CD ColAnc)
    (hnW : nW = Fintype.card (Prog.WN h j CW)) (df : Bool) :
    Circ.listFn (L1Comp W df) = Circ.listFn (Prop21.L1 (W.toColWires hnW) df) := by
  unfold L1Comp Prop21.L1 L1RawComp Prop21.L1Raw
  rw [Prop21.listFn_colLegalList_classical (ploadCOf_classical _ _ _ _),
    Prop21.listFn_colLegalList_classical (Colour.ploadC_classical _ _ _)]
  have hinj : Function.Injective (Sum.elim (inpBComp W) (l1WComp W df)) :=
    Prop21.inpB_l1_injective (W := W.toColWires hnW) df
  exact listFn_ploadCOf_eq hinj (Colour.brQ df) (List.finRange 6)
    (List.nodup_finRange 6) (fun o => List.mem_finRange o)

lemma classical_L1Comp (W : ColWiresC ι h j nW CW CD ColAnc) (df : Bool) :
    ∀ g ∈ L1Comp W df, Circ.Classical g :=
  Prop21.classical_colLegalList (ploadCOf_classical _ _ _ _)

lemma listOp_L1Comp_eq (W : ColWiresC ι h j nW CW CD ColAnc)
    (hnW : nW = Fintype.card (Prog.WN h j CW)) (df : Bool) :
    Circ.listOp (L1Comp W df) = Circ.listOp (Prop21.L1 (W.toColWires hnW) df) := by
  rw [Circ.listOp_classical _ (classical_L1Comp W df),
    Circ.listOp_classical _ (Prop21.classical_L1 (W := W.toColWires hnW) df),
    listFn_L1Comp_eq W hnW df]

lemma listOp_execPreComp_eq (W : ColWiresC ι h j nW CW CD ColAnc)
    (hnW : nW = Fintype.card (Prog.WN h j CW)) (prep colQ chMd : List (Gate ι)) (df : Bool) :
    Circ.listOp (execPreComp W prep colQ chMd df) =
      Circ.listOp (Prop21.execPre (W.toColWires hnW) prep colQ chMd df) := by
  have hcoin : coinHComp W = Prop21.coinH (W.toColWires hnW) := rfl
  have hcz : czAComp W = Prop21.czA (W.toColWires hnW) := rfl
  unfold execPreComp preMidComp Prop21.execPre Prop21.preMid Prop21.childPre
  simp only [Circ.listOp_append]
  rw [listOp_L1Comp_eq W hnW df, hcoin, hcz]

lemma listOp_execPostComp_eq (W : ColWiresC ι h j nW CW CD ColAnc)
    (hnW : nW = Fintype.card (Prog.WN h j CW)) (prep colQ chMd : List (Gate ι)) (df : Bool) :
    Circ.listOp (execPostComp W prep colQ chMd df) =
      Circ.listOp (Prop21.execPost (W.toColWires hnW) prep colQ chMd df) := by
  have hrev : Circ.listOp (L1Comp W df).reverse =
      Circ.listOp (Prop21.L1 (W.toColWires hnW) df).reverse := by
    rw [Circ.listOp_classical _ (Circ.classical_reverse (classical_L1Comp W df)),
      Circ.listOp_classical _ (Circ.classical_reverse (Prop21.classical_L1 (W := W.toColWires hnW) df))]
    refine congrArg (fun f => mono f (fun _ => 1)) ?_
    funext z
    have h1 := congrFun (listFn_L1Comp_eq W hnW df)
      (Circ.listFn (Prop21.L1 (W.toColWires hnW) df).reverse z)
    have h2 : Circ.listFn (Prop21.L1 (W.toColWires hnW) df)
        (Circ.listFn (Prop21.L1 (W.toColWires hnW) df).reverse z) = z := by
      have := Circ.listFn_reverse_apply (Prop21.L1 (W.toColWires hnW) df).reverse z
      rwa [List.reverse_reverse] at this
    rw [h2] at h1
    calc Circ.listFn (L1Comp W df).reverse z
        = Circ.listFn (L1Comp W df).reverse
            (Circ.listFn (L1Comp W df)
              (Circ.listFn (Prop21.L1 (W.toColWires hnW) df).reverse z)) :=
          congrArg _ h1.symm
      _ = Circ.listFn (Prop21.L1 (W.toColWires hnW) df).reverse z :=
          Circ.listFn_reverse_apply _ _
  have hcoin : coinHComp W = Prop21.coinH (W.toColWires hnW) := rfl
  have hflip : flipGComp W = Prop21.flipG (W.toColWires hnW) := rfl
  have htail : tailGComp W = Prop21.tailG (W.toColWires hnW) := rfl
  unfold execPostComp postMidComp Prop21.execPost Prop21.postMid Prop21.childPost
  simp only [Circ.listOp_append]
  rw [hrev, hcoin, hflip, htail]

lemma elem_L1Comp (W : ColWiresC ι h j nW CW CD ColAnc) (df : Bool) :
    ∀ g ∈ L1Comp W df, g.Elem :=
  Prop21.elem_colLegalList (noT_ploadCOf _ _ _ _)

lemma elem_L3Comp (W : ColWiresC ι h j nW CW CD ColAnc) (eW : Fin nW ≃ Prog.WN h j CW) :
    ∀ g ∈ L3Comp W eW, g.Elem :=
  Prop21.elem_colLegalList (by rw [L3RawComp_eq]; exact Colour.noT_ploadC _ _ _)

lemma classical_L3Comp (W : ColWiresC ι h j nW CW CD ColAnc) (eW : Fin nW ≃ Prog.WN h j CW) :
    ∀ g ∈ L3Comp W eW, Circ.Classical g :=
  Prop21.classical_colLegalList (by rw [L3RawComp_eq]; exact Colour.ploadC_classical _ _ _)

lemma elem_reflLComp (W : ColWiresC ι h j nW CW CD ColAnc) (eW : Fin nW ≃ Prog.WN h j CW) :
    ∀ g ∈ reflLComp W eW, g.Elem :=
  Prop21.elem_append
    (Prop21.elem_append (elem_L3Comp W eW) (fun g hg => by simp at hg; subst hg; trivial))
    (Prop21.elem_reverse (elem_L3Comp W eW))

lemma frame_reflLComp_touch (W : ColWiresC ι h j nW CW CD ColAnc)
    (eW : Fin nW ≃ Prog.WN h j CW) (hnW : nW = Fintype.card (Prog.WN h j CW)) :
    Circ.Frame (reflLComp W eW) (W.toColWires hnW).Touch := by
  have hL3 : Circ.Frame (L3Comp W eW) (W.toColWires hnW).Touch := by
    refine (Prop21.frame_colLegalList (by
      rw [L3RawComp_eq]; exact Colour.ploadC_frame _ _ _)).mono ?_
    rintro w ⟨u, rfl⟩
    rcases u with a | b
    · simp only [Sum.elim_inl, inpRComp, Function.comp_apply]
      rcases (Colour.eIA nW).symm a with _ | i
      · exact ⟨.inl (.inl (.inr 1)), rfl⟩
      · exact ⟨.inl (.inr (.inl (eW i))), rfl⟩
    · rcases b with _ | k
      · exact ⟨.inr (.inr (.inr (.inr (.inl ())))), rfl⟩
      · refine ⟨.inr (.inr (.inr (.inr (.inr (finCongr hnW (finCongr (Colour.length_andGates nW) k)))))), ?_⟩
        simp [ColWiresC.toColWires, ColWiresC.ancCast, l3WComp, ColWiresC.reflReg, ColWiresC.reflAnc,
          ColWiresC.anc]
  have hz : Circ.Frame [Gate.z W.reflOut] (W.toColWires hnW).Touch := by
    intro g hg w hw
    simp only [List.mem_singleton] at hg; subst hg
    simp only [Gate.wires, List.mem_singleton] at hw; subst hw
    exact ⟨.inr (.inr (.inr (.inr (.inl ())))), rfl⟩
  exact (hL3.append hz).append hL3.reverse

lemma pres_reflLComp_mut (W : ColWiresC ι h j nW CW CD ColAnc)
    (eW : Fin nW ≃ Prog.WN h j CW) (hnW : nW = Fintype.card (Prog.WN h j CW)) :
    Supply.Pres (Circ.listOp (reflLComp W eW)) (W.toColWires hnW).Mut := by
  have hL3_pres : ∀ z v, ¬(W.toColWires hnW).Mut v → Circ.listFn (L3Comp W eW) z v = z v := by
    intro z v hv
    rw [L3Comp, L3RawComp_eq, Prop21.listFn_colLegalList_classical (Colour.ploadC_classical _ _ _)]
    refine Prop21.ploadC_pres_off (inpRComp_l3_injective W eW) (Colour.andQ nW) z fun u hu => hv ?_
    rcases u with _ | k
    · exact Or.inr ⟨.inr (.inr (.inr (.inl ()))), hu⟩
    · refine Or.inr ⟨.inr (.inr (.inr (.inr (finCongr hnW (finCongr (Colour.length_andGates nW) k))))), ?_⟩
      simpa [Prop21.ColWires.anc, ColWiresC.toColWires, ColWiresC.ancCast, l3WComp,
        ColWiresC.reflReg, ColWiresC.reflAnc, ColWiresC.anc] using hu
  have hNoH_of_cl : ∀ {g : Gate ι}, Circ.Classical g → g.isH = false := fun {g} hg => by
    cases g <;> first | rfl | exact hg.elim
  have hL3_op : Supply.Pres (Circ.listOp (L3Comp W eW)) (W.toColWires hnW).Mut :=
    Prop21.pres_of_listFn_pres (fun g hg => hNoH_of_cl (classical_L3Comp W eW g hg)) hL3_pres
  have hL3_rev : Supply.Pres (Circ.listOp (L3Comp W eW).reverse) (W.toColWires hnW).Mut :=
    Prop21.pres_of_listFn_pres
      (fun g hg => hNoH_of_cl (classical_L3Comp W eW g (List.mem_reverse.1 hg)))
      (fun z v hv => Prop21.listFn_reverse_pres (fun z' => hL3_pres z' v hv) z)
  have hz_op : Supply.Pres (Circ.listOp [Gate.z W.reflOut]) (W.toColWires hnW).Mut :=
    Prop21.pres_of_listFn_pres (fun g hg => by simp at hg; subst hg; rfl) (fun z v _ => by
      simp [Circ.listFn, Gate.fn])
  rw [reflLComp, Circ.listOp_append, Circ.listOp_append]
  exact Colour.pres_mul' hL3_rev (Colour.pres_mul' hz_op hL3_op)

/-- **Controlled clean reflection identity for `reflLComp`** (matching `Prop21.refl_eqG`). -/
theorem reflComp_eqG (W : ColWiresC ι h j nW CW CD ColAnc) (eW : Fin nW ≃ Prog.WN h j CW)
    (hnW : nW = Fintype.card (Prog.WN h j CW)) {Kc : Type*} (X : Matrix (Bits ι) Kc ℂ)
    (hX : ∀ z k, X z k ≠ 0 →
      z (W.toColWires hnW).reflOut = false ∧ ∀ a, z ((W.toColWires hnW).reflAnc a) = false) :
    Circ.listOp (reflLComp W eW) * X = Prop21.reflSelOp (W.toColWires hnW) * X := by
  have hz_op : Circ.listOp [Gate.z W.reflOut] = mono id (phaseOn W.reflOut (-1)) := by
    rw [Circ.listOp_eq_mono _ (fun g hg => by simp at hg; subst hg; rfl)]
    congr 1; funext z; simp [Circ.listPh, Gate.ph]
  rw [reflLComp, Circ.listOp_append, Circ.listOp_append, hz_op, ← Matrix.mul_assoc,
    Parity.listOp_conj_mono_id (classical_L3Comp W eW), Prop21.reflSelOp_mono]
  refine Circ.mono_id_mul_congr X fun z k hz => ?_
  obtain ⟨hro, hra⟩ := hX z k hz
  show (if Circ.listFn (L3Comp W eW) z W.reflOut then (-1 : ℂ) else 1) = _
  rw [L3Comp, L3RawComp_eq, Prop21.listFn_colLegalList_classical (Colour.ploadC_classical _ _ _)]
  have hclean : ∀ v, z (l3WComp W v) = false := by
    rintro (o | a)
    · exact hro
    · have := hra (finCongr hnW (finCongr (Colour.length_andGates nW) a))
      simpa [ColWiresC.toColWires_reflAnc, l3WComp, ColWiresC.reflReg] using this
  have e := Colour.ploadC_apply_out (inpRComp_l3_injective W eW) (Colour.andQ nW) z hclean 0
  have e2 : z ∘ inpRComp W eW =
      (z ∘ Sum.elim (fun _ => W.en) (fun i => W.nod (.inl (eW i)))) ∘ (Colour.eIA nW).symm := rfl
  rw [e2, Colour.andQ_eval_inp] at e
  have hdec : decide (∀ i : Fin nW,
      (z ∘ Sum.elim (fun _ : Fin 1 => W.en) (fun i => W.nod (.inl (eW i)))) (.inr i) = false) =
      decide (∀ w : Prog.WN h j CW, z ((W.toColWires hnW).nod (.inl w)) = false) := by
    apply decide_eq_decide.2
    constructor
    · intro hh w
      have := hh (eW.symm w)
      simp only [Function.comp_apply, Sum.elim_inr, Equiv.apply_symm_apply] at this
      exact this
    · intro hh i; exact hh (eW i)
  rw [hdec] at e
  exact congrArg (fun b => if b then (-1 : ℂ) else 1) e

private lemma tof_L1Comp_le (W : ColWiresC ι h j nW CW CD ColAnc) (df : Bool) :
    ((L1Comp W df).map Gate.tof).sum ≤ 46 := by
  refine (Prop21.tof_colLegalList_le _).trans ?_
  rw [L1RawComp, tof_ploadCOf_eq]
  have h1 := Prop21.tof_ploadC_le (inpBComp W) (l1WComp W df) (Colour.brQ df)
  have h2 := Colour.length_brGates df
  exact h1.trans (by omega)

private lemma length_L1Comp_le (W : ColWiresC ι h j nW CW CD ColAnc) (df : Bool) :
    (L1Comp W df).length ≤ 190 := by
  refine (Prop21.length_colLegalList_classical_le (ploadCOf_classical _ _ _ _)).trans ?_
  rw [length_ploadCOf_eq _ _ _ _ (List.nodup_finRange 6) (fun o => List.mem_finRange o)]
  have h1 := Colour.length_ploadC_le (inpBComp W) (l1WComp W df) (Colour.brQ df)
  have h2 := Colour.length_brGates df
  simp only [Fintype.card_fin] at h1
  exact h1.trans (by omega)

private lemma tof_L3Comp_le (W : ColWiresC ι h j nW CW CD ColAnc) (eW : Fin nW ≃ Prog.WN h j CW) :
    ((L3Comp W eW).map Gate.tof).sum ≤ 2 * nW := by
  refine (Prop21.tof_colLegalList_le _).trans ?_
  rw [L3RawComp_eq]
  have h1 := Prop21.tof_ploadC_le (inpRComp W eW) (l3WComp W) (Colour.andQ nW)
  have h2 := Colour.length_andGates nW
  exact h1.trans (by omega)

private lemma length_L3Comp_le (W : ColWiresC ι h j nW CW CD ColAnc) (eW : Fin nW ≃ Prog.WN h j CW) :
    (L3Comp W eW).length ≤ 8 * nW + 1 := by
  refine (Prop21.length_colLegalList_classical_le
    (by rw [L3RawComp_eq]; exact Colour.ploadC_classical _ _ _)).trans ?_
  rw [L3RawComp_eq]
  have h1 := Colour.length_ploadC_le (inpRComp W eW) (l3WComp W) (Colour.andQ nW)
  have h2 := Colour.length_andGates nW
  simp only [Fintype.card_fin] at h1
  exact h1.trans (by omega)

private lemma elem_execPreComp (W : ColWiresC ι h j nW CW CD ColAnc)
    {prep colQ chMd : List (Gate ι)}
    (hPrep : ∀ g ∈ prep, g.Elem) (hCol : ∀ g ∈ colQ, g.Elem) (hChMd : ∀ g ∈ chMd, g.Elem)
    (df : Bool) : ∀ g ∈ execPreComp W prep colQ chMd df, g.Elem := by
  have hcoinE : ∀ g ∈ coinHComp W, g.Elem := fun g hg => by
    simp only [coinHComp, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl <;> trivial
  have hczE : ∀ g ∈ czAComp W, g.Elem :=
    Prop21.elem_colLegalList fun g hg => by simp at hg; subst hg; trivial
  exact Prop21.elem_append (Prop21.elem_append hcoinE hPrep)
    (Prop21.elem_append (Prop21.elem_append (elem_L1Comp W df) hczE)
      (Prop21.elem_append hCol hChMd))

private lemma elem_execPostComp (W : ColWiresC ι h j nW CW CD ColAnc)
    {prep colQ chMd : List (Gate ι)}
    (hPrep : ∀ g ∈ prep, g.Elem) (hCol : ∀ g ∈ colQ, g.Elem) (hChMd : ∀ g ∈ chMd, g.Elem)
    (df : Bool) : ∀ g ∈ execPostComp W prep colQ chMd df, g.Elem := by
  have hcoinE : ∀ g ∈ coinHComp W, g.Elem := fun g hg => by
    simp only [coinHComp, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl <;> trivial
  have hflipE : ∀ g ∈ flipGComp W, g.Elem := fun g hg => by
    simp only [flipGComp, List.mem_singleton] at hg; subst hg; exact W.ne_of (by simp)
  have htailE : ∀ g ∈ tailGComp W, g.Elem :=
    Prop21.elem_colLegalList fun g hg => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
      rcases hg with rfl | rfl | rfl | rfl <;> trivial
  exact Prop21.elem_append
    (Prop21.elem_append
      (Prop21.elem_append
        (Prop21.elem_append
          (Prop21.elem_append (Prop21.elem_append (Prop21.elem_reverse hChMd) hflipE)
            (Prop21.elem_reverse hCol))
          htailE)
        (Prop21.elem_reverse (elem_L1Comp W df)))
      (Prop21.elem_reverse hPrep))
    hcoinE

private lemma elem_preCComp (W : ColWiresC ι h j nW CW CD ColAnc)
    (eW : Fin nW ≃ Prog.WN h j CW) {prep colQ chMd : List (Gate ι)}
    (hPrep : ∀ g ∈ prep, g.Elem) (hCol : ∀ g ∈ colQ, g.Elem) (hChMd : ∀ g ∈ chMd, g.Elem) :
    ∀ d, ∀ g ∈ preCComp W eW prep colQ chMd d, g.Elem
  | ⟨0, _⟩ => elem_execPreComp W hPrep hCol hChMd false
  | ⟨1, _⟩ => Prop21.elem_append (elem_reflLComp W eW) (elem_execPreComp W hPrep hCol hChMd true)
  | ⟨2, _⟩ => Prop21.elem_append (elem_reflLComp W eW) (elem_execPreComp W hPrep hCol hChMd false)

private lemma elem_postCComp (W : ColWiresC ι h j nW CW CD ColAnc)
    {prep colQ chMd : List (Gate ι)}
    (hPrep : ∀ g ∈ prep, g.Elem) (hCol : ∀ g ∈ colQ, g.Elem) (hChMd : ∀ g ∈ chMd, g.Elem) :
    ∀ d, ∀ g ∈ postCComp W prep colQ chMd d, g.Elem
  | ⟨0, _⟩ => elem_execPostComp W hPrep hCol hChMd false
  | ⟨1, _⟩ => elem_execPostComp W hPrep hCol hChMd true
  | ⟨2, _⟩ => Prop21.elem_append (elem_execPostComp W hPrep hCol hChMd false)
      (fun g hg => by simp only [signLComp, List.mem_singleton] at hg; subst hg; trivial)

private lemma elem_colourStepDesc (W : ColWiresC ι h j nW CW CD ColAnc)
    (eW : Fin nW ≃ Prog.WN h j CW) (hnW : nW = Fintype.card (Prog.WN h j CW))
    {cA : Bool → Fin h → Bool} {prep colQ chMd : List (Gate ι)}
    (hPrep : Prop21.PrepSpec (W.toColWires hnW) cA prep)
    (hCol : Prop21.ColQSpec (W.toColWires hnW) cA colQ)
    (hChMd : Prop21.ChMdSpec (W.toColWires hnW) chMd)
    {dCall : Fin 3 → CircuitDesc ι} (hnc : ∀ d, (dCall d).NoCrossDep)
    (hElem : ∀ d, (dCall d).circ.Elem) :
    (colourStepDesc W eW prep colQ chMd dCall).circ.Elem := by
  have hcallE : ∀ d, (callStepDesc W eW prep colQ chMd dCall d).circ.Elem := fun d => by
    rw [callStepDesc_circ W eW prep colQ chMd hnc d]
    have hpre := Circ.elem_ofList (elem_preCComp W eW hPrep.elem hCol.elem hChMd.elem d)
    have hpost := Circ.elem_ofList (elem_postCComp W hPrep.elem hCol.elem hChMd.elem d)
    have hc := hElem d
    generalize Circ.ofList (preCComp W eW prep colQ chMd d) = a at hpre ⊢
    generalize (dCall d).circ = b at hc ⊢
    generalize Circ.ofList (postCComp W prep colQ chMd d) = c at hpost ⊢
    exact (hpre.seq hc).seq hpost
  rw [colourStepDesc_circ W eW prep colQ chMd hnc]
  generalize (fun d => (callStepDesc W eW prep colQ chMd dCall d).circ) = f at hcallE ⊢
  exact ((hcallE 0).seq (hcallE 1)).seq (hcallE 2)

private lemma tofCount_colourStepDesc_le (W : ColWiresC ι h j nW CW CD ColAnc)
    (eW : Fin nW ≃ Prog.WN h j CW) (prep colQ chMd : List (Gate ι))
    {dCall : Fin 3 → CircuitDesc ι} (hnc : ∀ d, (dCall d).NoCrossDep) :
    (colourStepDesc W eW prep colQ chMd dCall).circ.tofCount ≤
      (∑ d : Fin 3, (dCall d).circ.tofCount) +
        6 * (prep.map Gate.tof).sum + 6 * (colQ.map Gate.tof).sum +
        6 * (chMd.map Gate.tof).sum + 8 * nW + 276 := by
  have hL1T := tof_L1Comp_le W
  have hL3T := tof_L3Comp_le W eW
  have hreflT : ((reflLComp W eW).map Gate.tof).sum ≤ 4 * nW := by
    simp only [reflLComp, List.map_append, List.sum_append, Prop21.tof_reverse, List.map_cons,
      List.map_nil, List.sum_cons, List.sum_nil, Gate.tof]
    omega
  have hczT : ((czAComp W).map Gate.tof).sum = 0 :=
    Nat.eq_zero_of_le_zero ((Prop21.tof_colLegalList_le _).trans (by simp [Gate.tof]))
  have htailT : ((tailGComp W).map Gate.tof).sum = 0 :=
    Nat.eq_zero_of_le_zero ((Prop21.tof_colLegalList_le _).trans (by simp [Gate.tof]))
  have hexPreT : ∀ df, ((execPreComp W prep colQ chMd df).map Gate.tof).sum ≤
      (prep.map Gate.tof).sum + (colQ.map Gate.tof).sum + (chMd.map Gate.tof).sum + 46 := fun df => by
    have hcoin : ((coinHComp W).map Gate.tof).sum = 0 := by simp [coinHComp, Gate.tof]
    simp only [execPreComp, preMidComp, List.map_append, List.sum_append, hcoin, hczT]
    have := hL1T df; omega
  have hexPostT : ∀ df, ((execPostComp W prep colQ chMd df).map Gate.tof).sum ≤
      (prep.map Gate.tof).sum + (colQ.map Gate.tof).sum + (chMd.map Gate.tof).sum + 46 := fun df => by
    have hcoin : ((coinHComp W).map Gate.tof).sum = 0 := by simp [coinHComp, Gate.tof]
    have hflip : ((flipGComp W).map Gate.tof).sum = 0 := by simp [flipGComp, Gate.tof]
    simp only [execPostComp, postMidComp, List.map_append, List.sum_append, Prop21.tof_reverse,
      hcoin, hflip, htailT]
    have := hL1T df; omega
  have hsignT : ((signLComp W).map Gate.tof).sum = 0 := by simp [signLComp, Gate.tof]
  rw [colourStepDesc_circ W eW prep colQ chMd hnc,
    callStepDesc_circ W eW prep colQ chMd hnc 0,
    callStepDesc_circ W eW prep colQ chMd hnc 1,
    callStepDesc_circ W eW prep colQ chMd hnc 2]
  simp only [Circ.tofCount_seq, Circ.tofCount_ofList, Fin.sum_univ_three,
    preCComp, postCComp, List.map_append, List.sum_append, hsignT]
  have := hexPreT false; have := hexPreT true; have := hexPostT false; have := hexPostT true
  omega

private lemma opCount_colourStepDesc_le (W : ColWiresC ι h j nW CW CD ColAnc)
    (eW : Fin nW ≃ Prog.WN h j CW) (prep colQ chMd : List (Gate ι))
    {dCall : Fin 3 → CircuitDesc ι} (hnc : ∀ d, (dCall d).NoCrossDep) :
    (colourStepDesc W eW prep colQ chMd dCall).circ.opCount ≤
      (∑ d : Fin 3, (dCall d).circ.opCount) +
        6 * prep.length + 6 * colQ.length + 6 * chMd.length +
        32 * nW + 1189 := by
  have hL1L := length_L1Comp_le W
  have hL3L := length_L3Comp_le W eW
  have hreflL : (reflLComp W eW).length ≤ 16 * nW + 3 := by
    simp only [reflLComp, List.length_append, List.length_reverse, List.length_cons, List.length_nil]
    omega
  have hczL : (czAComp W).length ≤ 3 := by
    simp only [czAComp, Prop21.colLegalList, List.flatMap_cons, List.flatMap_nil, List.append_nil]
    exact Gate.length_legal_le _
  have htailL : (tailGComp W).length ≤ 6 := by
    simp only [tailGComp, Prop21.colLegalList, List.flatMap_cons, List.flatMap_nil, List.append_nil,
      List.length_append]
    have h1 : (Gate.cz (W.brOut 2) W.g).legal.length ≤ 3 := Gate.length_legal_le _
    have h2 : (Gate.cnot (W.brOut 3) W.flag).legal.length ≤ 1 :=
      Prop21.length_legal_classical_le (by trivial)
    have h3 : (Gate.s (W.brOut 4)).legal.length = 1 := rfl
    have h4 : (Gate.z (W.brOut 5)).legal.length = 1 := rfl
    omega
  have hexPreL : ∀ df, (execPreComp W prep colQ chMd df).length ≤
      prep.length + colQ.length + chMd.length + 195 := fun df => by
    have hcoin : (coinHComp W).length = 2 := rfl
    simp only [execPreComp, preMidComp, List.length_append, hcoin]
    have := hL1L df; omega
  have hexPostL : ∀ df, (execPostComp W prep colQ chMd df).length ≤
      prep.length + colQ.length + chMd.length + 199 := fun df => by
    have hcoin : (coinHComp W).length = 2 := rfl
    have hflip : (flipGComp W).length = 1 := rfl
    simp only [execPostComp, postMidComp, List.length_append, List.length_reverse, hcoin, hflip]
    have := hL1L df; omega
  have hsignL : (signLComp W).length = 1 := rfl
  rw [colourStepDesc_circ W eW prep colQ chMd hnc,
    callStepDesc_circ W eW prep colQ chMd hnc 0,
    callStepDesc_circ W eW prep colQ chMd hnc 1,
    callStepDesc_circ W eW prep colQ chMd hnc 2]
  simp only [Circ.opCount_seq, Circ.opCount_ofList, Fin.sum_univ_three,
    preCComp, postCComp, List.length_append, hsignL]
  have := hexPreL false; have := hexPreL true; have := hexPostL false; have := hexPostL true
  omega

/-- **Elementarity and exact linear gate counts of `colourStepDesc`** (matching
`Prop21.counts_colourStepG`). -/
theorem counts_colourStepDesc (W : ColWiresC ι h j nW CW CD ColAnc)
    (eW : Fin nW ≃ Prog.WN h j CW) (hnW : nW = Fintype.card (Prog.WN h j CW))
    {cA : Bool → Fin h → Bool} {prep colQ chMd : List (Gate ι)}
    (hPrep : Prop21.PrepSpec (W.toColWires hnW) cA prep)
    (hCol : Prop21.ColQSpec (W.toColWires hnW) cA colQ)
    (hChMd : Prop21.ChMdSpec (W.toColWires hnW) chMd)
    {dCall : Fin 3 → CircuitDesc ι} (hnc : ∀ d, (dCall d).NoCrossDep)
    (hElem : ∀ d, (dCall d).circ.Elem) :
    let D := colourStepDesc W eW prep colQ chMd dCall
    D.circ.Elem ∧
      D.circ.tofCount ≤
        (∑ d : Fin 3, (dCall d).circ.tofCount) +
          6 * (prep.map Gate.tof).sum + 6 * (colQ.map Gate.tof).sum +
          6 * (chMd.map Gate.tof).sum + 8 * nW + 276 ∧
      D.circ.opCount ≤
        (∑ d : Fin 3, (dCall d).circ.opCount) +
          6 * prep.length + 6 * colQ.length + 6 * chMd.length +
          32 * nW + 1189 :=
  ⟨elem_colourStepDesc W eW hnW hPrep hCol hChMd hnc hElem,
   tofCount_colourStepDesc_le W eW prep colQ chMd hnc,
   opCount_colourStepDesc_le W eW prep colQ chMd hnc⟩

/-- **Main record theorem for `colourStepDesc` with `teleWeights`** (matching
`Prop21.records_colourStepG_teleWeights`). -/
theorem records_colourStepDesc_teleWeights (W : ColWiresC ι h j nW CW CD ColAnc)
    (eW : Fin nW ≃ Prog.WN h j CW) (hnW : nW = Fintype.card (Prog.WN h j CW))
    {U : Bits ι → Bits (Prog.FW h j) → Bits (Prog.FW h j) → Op (CW ⊕ CD)}
    (hU_mut : Parity.Indep (W.toColWires hnW).Mut U)
    (hU_uni : ∀ z p r, U z p r ∈ Matrix.unitaryGroup (Bits (CW ⊕ CD)) ℂ)
    {cA : Bool → Fin h → Bool} {prep colQ chMd : List (Gate ι)}
    (hPrep : Prop21.PrepSpec (W.toColWires hnW) cA prep)
    (hCol : Prop21.ColQSpec (W.toColWires hnW) cA colQ)
    (hChMd : Prop21.ChMdSpec (W.toColWires hnW) chMd)
    {Res : Fin 3 → ι → Prop} [∀ d, DecidablePred (Res d)]
    (hRes_disj : ∀ d v, Res d v → ¬(W.toColWires hnW).Touch v)
    (hU_res : ∀ d : Fin 3, Parity.Indep (Res d) U)
    {P : Fin 3 → Op ι} (hP : ∀ d, Prop21.IsPendingOp (W.toColWires hnW) (Res d) (P d))
    {Adm : Fin 3 → Bits ι → Prop}
    (hAdm_mut : ∀ d, Parity.Indep (W.toColWires hnW).Mut (Adm d))
    (hAdm_res : ∀ d d' : Fin 3, d < d' → Parity.Indep (Res d') (Adm d))
    {m : Fin 3 → ℕ} {dCall : Fin 3 → CircuitDesc ι} (hnc : ∀ d, (dCall d).NoCrossDep)
    {Kc : Type*} [Fintype Kc] [DecidableEq Kc]
    (hCall : ∀ d : Fin 3, Prop21.CallSpec (W.toColWires hnW) U cA (P d) (Adm d)
      (teleWeights (m d)) (dCall d).circ Kc)
    (E : Matrix (Bits ι) Kc ℂ)
    (hE : ∀ z k, E z k ≠ 0 → (W.toColWires hnW).CleanLocal z ∧ ∀ d : Fin 3, Adm d z) :
    RecordsAre (colourStepDesc W eW prep colQ chMd dCall).circ
      (P 0 * (P 1 * (P 2 * E)))
      (Prop21.pieceSelOp (W.toColWires hnW) U cA * E)
      (1 : Matrix Kc Kc ℂ)
      (teleWeights (m 0 + m 1 + m 2)) := by
  let W' := W.toColWires hnW
  let sOpC : Fin 3 → Op ι := fun d =>
    Circ.listOp (postCComp W prep colQ chMd d) * Prop21.childSelOp W' U cA *
      Circ.listOp (preCComp W eW prep colQ chMd d)
  have hpre_mut : ∀ d, Supply.Pres (Circ.listOp (preCComp W eW prep colQ chMd d)) W'.Mut := by
    intro d
    fin_cases d
    · dsimp only [preCComp]; rw [listOp_execPreComp_eq W hnW]
      exact Prop21.pres_execPre_mut hPrep hCol hChMd false
    · dsimp only [preCComp]; rw [Circ.listOp_append, listOp_execPreComp_eq W hnW]
      exact Colour.pres_mul' (Prop21.pres_execPre_mut hPrep hCol hChMd true)
        (pres_reflLComp_mut W eW hnW)
    · dsimp only [preCComp]; rw [Circ.listOp_append, listOp_execPreComp_eq W hnW]
      exact Colour.pres_mul' (Prop21.pres_execPre_mut hPrep hCol hChMd false)
        (pres_reflLComp_mut W eW hnW)
  have hpost_eq : ∀ d, Circ.listOp (postCComp W prep colQ chMd d) =
      Circ.listOp (Prop21.postC W' prep colQ chMd d) := by
    intro d
    fin_cases d
    · exact listOp_execPostComp_eq W hnW prep colQ chMd false
    · exact listOp_execPostComp_eq W hnW prep colQ chMd true
    · dsimp only [postCComp, Prop21.postC]
      rw [Circ.listOp_append, Circ.listOp_append, listOp_execPostComp_eq W hnW]
      rfl
  have hpost_mut : ∀ d, Supply.Pres (Circ.listOp (postCComp W prep colQ chMd d)) W'.Mut := fun d => by
    rw [hpost_eq d]
    exact Prop21.pres_postC_mut hPrep hCol hChMd d
  have hsOpC_mut : ∀ d, Supply.Pres (sOpC d) W'.Mut := fun d =>
    Colour.pres_mul' (Colour.pres_mul' (hpost_mut d)
      (Colour.pres_mono' (Colour.pres_blk _ _) fun v ⟨x, hx⟩ => hx ▸ W'.qCh_mut x))
      (hpre_mut d)
  have hcomm_pre : ∀ {Res0 : ι → Prop} [DecidablePred Res0],
      (∀ v, Res0 v → ¬W'.Touch v) → ∀ {P0 : Op ι}, Prop21.IsPendingOp W' Res0 P0 →
      ∀ d, Commute (Circ.listOp (preCComp W eW prep colQ chMd d)) P0 := by
    intro Res0 _ hRes0 P0 hP0 d
    have hrefl : Commute (Circ.listOp (reflLComp W eW)) P0 :=
      hP0.comm_of_frame_pres hRes0 (frame_reflLComp_touch W eW hnW) (pres_reflLComp_mut W eW hnW)
    have hprep : Commute (Circ.listOp prep) P0 := by
      rw [hPrep.op_eq]
      refine hP0.comm_blk hRes0 W'.qX_injective W'.qX_mut fun z w => ?_
      show Prog.prepT (cA (Function.extend (Subtype.val : {v // Res0 v} → ι) w z W'.adj)) =
        Prog.prepT (cA (z W'.adj))
      rw [Colour.extend_apply_off fun ⟨a, ha⟩ => hRes0 a.1 a.2 (ha ▸ W'.adj_touch)]
    have hpreMid : ∀ df, Commute (Circ.listOp (Prop21.preMid W' colQ chMd df)) P0 := fun df =>
      hP0.comm_of_frame_pres hRes0
        (((Prop21.frame_L1_touch (W := W') df).append (Prop21.frame_czA_touch (W := W'))).append
          ((hCol.frame.mono fun _ => Prop21.colQWire_imp_touch).append
            (hChMd.frame.mono fun _ => Prop21.chMdWire_imp_touch)))
        (Prop21.pres_preMid_mut hCol hChMd df)
    have hcoin : Commute (Circ.listOp (Prop21.coinH W')) P0 :=
      hP0.comm_of_frame_pres hRes0 (Prop21.frame_coinH_touch (W := W'))
        (Colour.pres_of_frame (Prop21.frame_coinH_mut (W := W')))
    have hex : ∀ df, Commute (Circ.listOp (execPreComp W prep colQ chMd df)) P0 := fun df => by
      rw [listOp_execPreComp_eq W hnW]
      unfold Prop21.execPre; simp only [Circ.listOp_append]
      exact (hpreMid df).mul_left (hprep.mul_left hcoin)
    fin_cases d
    · exact hex false
    · dsimp only [preCComp]; rw [Circ.listOp_append]; exact (hex true).mul_left hrefl
    · dsimp only [preCComp]; rw [Circ.listOp_append]; exact (hex false).mul_left hrefl
  have hcomm_sOpC : ∀ {Res0 : ι → Prop} [DecidablePred Res0],
      (∀ v, Res0 v → ¬W'.Touch v) → Parity.Indep Res0 U →
      ∀ {P0 : Op ι}, Prop21.IsPendingOp W' Res0 P0 → ∀ d, Commute (sOpC d) P0 := by
    intro Res0 _ hRes0 hU0 P0 hP0 d
    have hpost : Commute (Circ.listOp (postCComp W prep colQ chMd d)) P0 := by
      rw [hpost_eq d]
      exact Prop21.comm_postC_pending hPrep hCol hChMd hRes0 hP0 d
    exact (hpost.mul_left (Prop21.comm_childSelOp_pending hRes0 hU0 hP0)).mul_left
      (hcomm_pre hRes0 hP0 d)
  have hcall_rec : ∀ (d : Fin 3) (X : Matrix (Bits ι) Kc ℂ),
      (∀ z k, X z k ≠ 0 → Adm d z) →
      RecordsAre (callStepDesc W eW prep colQ chMd dCall d).circ (P d * X) (sOpC d * X)
        (1 : Matrix Kc Kc ℂ) (teleWeights (m d)) := by
    intro d X hX
    have hc := hcomm_pre (hRes_disj d) (hP d) d
    have hY : ∀ z k, (Circ.listOp (preCComp W eW prep colQ chMd d) * X) z k ≠ 0 → Adm d z :=
      Supply.supp_mul_of_pres (hpre_mut d) (hAdm_mut d) hX
    have h1 := (hCall d).records (Circ.listOp (preCComp W eW prep colQ chMd d) * X) hY
    have h2 := Parity.RecordsAre.seq_ofList (gs := postCComp W prep colQ chMd d) h1
    rw [callStepDesc_circ W eW prep colQ chMd hnc d, Circ.seq_assoc]
    refine RecordsAre.ofList_seq ?_
    rw [← Matrix.mul_assoc, hc.eq, Matrix.mul_assoc]
    refine h2.congr_out ?_
    simp only [sOpC, W', Matrix.mul_assoc, Matrix.mul_one]
  have hEAdm : ∀ d, ∀ z k, E z k ≠ 0 → Adm d z := fun d z k hz => (hE z k hz).2 d
  have hA0 : ∀ z k, (P 1 * (P 2 * E)) z k ≠ 0 → Adm 0 z :=
    Supply.supp_mul_of_pres (hP 1).pres (hAdm_res 0 1 (by decide))
      (Supply.supp_mul_of_pres (hP 2).pres (hAdm_res 0 2 (by decide)) (hEAdm 0))
  have hA1 : ∀ z k, (P 2 * (sOpC 0 * E)) z k ≠ 0 → Adm 1 z :=
    Supply.supp_mul_of_pres (hP 2).pres (hAdm_res 1 2 (by decide))
      (Supply.supp_mul_of_pres (hsOpC_mut 0) (hAdm_mut 1) (hEAdm 1))
  have hA2 : ∀ z k, (sOpC 1 * (sOpC 0 * E)) z k ≠ 0 → Adm 2 z :=
    Supply.supp_mul_of_pres (hsOpC_mut 1) (hAdm_mut 2)
      (Supply.supp_mul_of_pres (hsOpC_mut 0) (hAdm_mut 2) (hEAdm 2))
  have hc01 := hcomm_sOpC (hRes_disj 1) (hU_res 1) (hP 1) 0
  have hc02 := hcomm_sOpC (hRes_disj 2) (hU_res 2) (hP 2) 0
  have hc12 := hcomm_sOpC (hRes_disj 2) (hU_res 2) (hP 2) 1
  have h0 := hcall_rec 0 (P 1 * (P 2 * E)) hA0
  have h0' : RecordsAre (callStepDesc W eW prep colQ chMd dCall 0).circ
      (P 0 * (P 1 * (P 2 * E))) (P 1 * (P 2 * (sOpC 0 * E))) (1 : Matrix Kc Kc ℂ)
      (teleWeights (m 0)) := by
    refine h0.congr_out ?_
    simp only [Matrix.mul_one]
    calc sOpC 0 * (P 1 * (P 2 * E))
        = (sOpC 0 * P 1) * (P 2 * E) := by simp only [Matrix.mul_assoc]
      _ = (P 1 * sOpC 0) * (P 2 * E) := by rw [hc01.eq]
      _ = P 1 * ((sOpC 0 * P 2) * E) := by simp only [Matrix.mul_assoc]
      _ = P 1 * ((P 2 * sOpC 0) * E) := by rw [hc02.eq]
      _ = P 1 * (P 2 * (sOpC 0 * E)) := by simp only [Matrix.mul_assoc]
  have h1 := h0'.seq (hcall_rec 1 (P 2 * (sOpC 0 * E)) hA1)
  have h1' : RecordsAre
      ((callStepDesc W eW prep colQ chMd dCall 0).circ.seq
        (callStepDesc W eW prep colQ chMd dCall 1).circ)
      (P 0 * (P 1 * (P 2 * E))) (P 2 * (sOpC 1 * (sOpC 0 * E))) (1 : Matrix Kc Kc ℂ)
      (teleWeights (m 0 + m 1)) := by
    rw [teleWeights_seq] at h1
    refine h1.congr_out ?_
    simp only [Matrix.mul_one]
    calc sOpC 1 * (P 2 * (sOpC 0 * E))
        = (sOpC 1 * P 2) * (sOpC 0 * E) := by simp only [Matrix.mul_assoc]
      _ = (P 2 * sOpC 1) * (sOpC 0 * E) := by rw [hc12.eq]
      _ = P 2 * (sOpC 1 * (sOpC 0 * E)) := by simp only [Matrix.mul_assoc]
  have h2 := h1'.seq (hcall_rec 2 (sOpC 1 * (sOpC 0 * E)) hA2)
  rw [teleWeights_seq] at h2
  rw [colourStepDesc_circ W eW prep colQ chMd hnc]
  refine h2.congr_out ?_
  rw [Matrix.mul_one, Matrix.mul_one, Matrix.mul_one]
  -- Evaluate `sOpC 2 * (sOpC 1 * (sOpC 0 * E)) = Prop21.pieceSelOp W' U cA * E`
  have hcl_nod : ∀ {M : Op ι} {Y : Matrix (Bits ι) Kc ℂ},
      Supply.Pres M (fun v => ∃ x, W'.nod x = v) →
      (∀ z k, Y z k ≠ 0 → W'.CleanLocal z) →
      ∀ z k, (M * Y) z k ≠ 0 → W'.CleanLocal z := fun hP0 hY =>
    Supply.supp_mul_of_pres hP0 (fun z z' hzz => by
      have hall : ∀ a : Prop21.ColAncDom h j CW ColAnc, z (W'.anc a) = z' (W'.anc a) := fun a =>
        hzz _ fun ⟨x, hx⟩ => W'.ne_of (by simp) hx
      show (∀ a, z (W'.anc a) = false) = (∀ a, z' (W'.anc a) = false)
      simp only [hall]) hY
  have hE_cl : ∀ z k, E z k ≠ 0 → W'.CleanLocal z := fun z k hz => (hE z k hz).1
  have hclean_ex : ∀ (z : Bits ι), W'.CleanLocal z →
      (∀ v, z (W'.brReg v) = false) ∧ z W'.colOut = false ∧
      (∀ a, z (W'.colAnc a) = false) ∧ z W'.chAdj = false ∧ z W'.chEn = false := fun z hz => by
    rw [W'.cleanLocal_iff] at hz
    refine ⟨fun v => ?_, hz.2.2.1, hz.2.2.2.1, hz.2.2.2.2.1, hz.2.2.2.2.2.1⟩
    rcases v with o | a
    · exact hz.1 o
    · exact hz.2.1 a
  have hclean_refl : ∀ (z : Bits ι), W'.CleanLocal z →
      z W'.reflOut = false ∧ ∀ a, z (W'.reflAnc a) = false := fun z hz => by
    rw [W'.cleanLocal_iff] at hz
    exact ⟨hz.2.2.2.2.2.2.1, hz.2.2.2.2.2.2.2⟩
  have hS0 : sOpC 0 * E = Prop21.exSelOp W' U cA false * E := by
    simp only [sOpC, preCComp, postCComp, Matrix.mul_assoc]
    rw [listOp_execPreComp_eq W hnW, listOp_execPostComp_eq W hnW]
    exact Prop21.exec_eqG hU_mut hPrep hCol hChMd false E (fun z k hz => hclean_ex z (hE_cl z k hz))
  have hcl0 : ∀ z k, (Prop21.exSelOp W' U cA false * E) z k ≠ 0 → W'.CleanLocal z :=
    hcl_nod (Colour.pres_blk _ _) hE_cl
  have hR1 : Circ.listOp (reflLComp W eW) * (Prop21.exSelOp W' U cA false * E) =
      Prop21.reflSelOp W' * (Prop21.exSelOp W' U cA false * E) :=
    reflComp_eqG W eW hnW _ (fun z k hz => hclean_refl z (hcl0 z k hz))
  have hclR1 : ∀ z k, (Prop21.reflSelOp W' * (Prop21.exSelOp W' U cA false * E)) z k ≠ 0 →
      W'.CleanLocal z :=
    hcl_nod (Colour.pres_blk _ _) hcl0
  have hS1 : sOpC 1 * (sOpC 0 * E) =
      Prop21.exSelOp W' U cA true * (Prop21.reflSelOp W' * (Prop21.exSelOp W' U cA false * E)) := by
    rw [hS0]
    simp only [sOpC, preCComp, postCComp, Circ.listOp_append, Matrix.mul_assoc]
    rw [hR1, listOp_execPreComp_eq W hnW, listOp_execPostComp_eq W hnW]
    exact Prop21.exec_eqG hU_mut hPrep hCol hChMd true _ (fun z k hz => hclean_ex z (hclR1 z k hz))
  have hcl1 : ∀ z k, (Prop21.exSelOp W' U cA true *
      (Prop21.reflSelOp W' * (Prop21.exSelOp W' U cA false * E))) z k ≠ 0 → W'.CleanLocal z :=
    hcl_nod (Colour.pres_blk _ _) hclR1
  have hR2 : Circ.listOp (reflLComp W eW) *
      (Prop21.exSelOp W' U cA true * (Prop21.reflSelOp W' * (Prop21.exSelOp W' U cA false * E))) =
      Prop21.reflSelOp W' *
        (Prop21.exSelOp W' U cA true *
          (Prop21.reflSelOp W' * (Prop21.exSelOp W' U cA false * E))) :=
    reflComp_eqG W eW hnW _ (fun z k hz => hclean_refl z (hcl1 z k hz))
  have hclR2 : ∀ z k, (Prop21.reflSelOp W' *
      (Prop21.exSelOp W' U cA true *
        (Prop21.reflSelOp W' * (Prop21.exSelOp W' U cA false * E)))) z k ≠ 0 → W'.CleanLocal z :=
    hcl_nod (Colour.pres_blk _ _) hcl1
  rw [hS1]
  simp only [sOpC, preCComp, postCComp, Circ.listOp_append, Matrix.mul_assoc]
  rw [hR2, listOp_execPreComp_eq W hnW, listOp_execPostComp_eq W hnW,
    Prop21.exec_eqG hU_mut hPrep hCol hChMd false _ (fun z k hz => hclean_ex z (hclR2 z k hz))]
  have hsign : signLComp W = Prop21.signL W' := rfl
  rw [hsign, Prop21.sign_eqG, Prop21.pieceSelOp_eq W' U hU_mut hU_uni cA]
  simp only [Matrix.mul_assoc]
  rfl

end ColourProofs

end ColourGates

end ColourStepDesc

/-! ### Part 5.3: Computable `timeSlotDesc` (zero `Finset.univ.toList`) -/

section TimeSlotDesc

variable {ι : Type} [DecidableEq ι]

/-- Wire map placing `Node.zt (List.finRange nW)` on `sig ∘ eW` and `anc (.inl _)`.
Uses `List.finRange nW` so no `Fintype W` or `Finset.univ.toList` is ever needed. -/
def ztSigMapComp {h nW : ℕ} {W : Type} (eW : Fin nW ≃ W)
    (sig : W → ι) (anc : Prop21.TsAnc h nW → ι) :
    Fin nW ⊕ (Fin 1 ⊕ Node.ZS (List.finRange nW)) → ι
  | .inl i => sig (eW i)
  | .inr (.inl o) => anc (.inl (.inl o))
  | .inr (.inr (.inl j)) => anc (.inl (.inr (.inl j)))
  | .inr (.inr (.inr k)) => anc (.inl (.inr (.inr (finCongr (Prop21.length_rest_finRange nW) k))))

/-- Wire map placing `Node.zt (List.finRange h)` on `ts ∘ Fin.succ` and `anc (.inr (.inl _))`
for explicit `nW : ℕ`. -/
def ztTailMapComp {h nW : ℕ} (ts : Fin (h + 1) → ι) (anc : Prop21.TsAnc h nW → ι) :
    Fin h ⊕ (Fin 1 ⊕ Node.ZS (List.finRange h)) → ι
  | .inl i => ts i.succ
  | .inr (.inl o) => anc (.inr (.inl (.inl o)))
  | .inr (.inr (.inl j)) => anc (.inr (.inl (.inr (.inl j))))
  | .inr (.inr (.inr k)) => anc (.inr (.inl (.inr (.inr (finCongr (Prop21.length_rest_finRange h) k)))))

def ztSigComp {h nW : ℕ} {W : Type} (eW : Fin nW ≃ W)
    (sig : W → ι) (anc : Prop21.TsAnc h nW → ι) : List (Gate ι) :=
  (Node.zt (List.finRange nW)).map (Gate.map (ztSigMapComp eW sig anc))

def ztTailComp {h nW : ℕ} (ts : Fin (h + 1) → ι) (anc : Prop21.TsAnc h nW → ι) : List (Gate ι) :=
  (Node.zt (List.finRange h)).map (Gate.map (ztTailMapComp ts anc))

def tsSwapComputeComp {h nW : ℕ} {W : Type} (eW : Fin nW ≃ W)
    (ts : Fin (h + 1) → ι) (sig : W → ι) (anc : Prop21.TsAnc h nW → ι) : List (Gate ι) :=
  ztSigComp eW sig anc ++ [Gate.x (anc Prop21.tsNzAnc)] ++ ztTailComp ts anc

def tsSwapMidComp {h nW : ℕ} (e_ts : ι) (ts : Fin (h + 1) → ι) (anc : Prop21.TsAnc h nW → ι) :
    List (Gate ι) :=
  [Gate.toffoli e_ts (anc Prop21.tsNzAnc) (anc Prop21.tsTmpAnc),
   Gate.toffoli (anc Prop21.tsTmpAnc) (anc Prop21.tsZTailAnc) (ts 0),
   Gate.toffoli e_ts (anc Prop21.tsNzAnc) (anc Prop21.tsTmpAnc)]

def tsSwapElemComp {h nW : ℕ} {W : Type} (eW : Fin nW ≃ W)
    (t : Fin h → Bool) (e_ts : ι) (ts : Fin (h + 1) → ι)
    (sig : W → ι) (anc : Prop21.TsAnc h nW → ι) : List (Gate ι) :=
  Prop21.fanout t ts ++ tsSwapComputeComp eW ts sig anc ++ tsSwapMidComp e_ts ts anc ++
    (tsSwapComputeComp eW ts sig anc).reverse ++ (Prop21.fanout t ts).reverse

def preTsGatesComp {h nW : ℕ} {W : Type} (eW : Fin nW ≃ W)
    (adj en eAnc : ι) (tAdj : Fin h → Bool)
    (ts : Fin (h + 1) → ι) (sig : W → ι) (anc : Prop21.TsAnc h nW → ι) : List (Gate ι) :=
  [Gate.toffoli en adj eAnc] ++ tsSwapElemComp eW tAdj eAnc ts sig anc ++ [Gate.toffoli en adj eAnc]

def postTsGatesComp {h nW : ℕ} {W : Type} (eW : Fin nW ≃ W)
    (adj en eAnc : ι) (tFwd : Fin h → Bool)
    (ts : Fin (h + 1) → ι) (sig : W → ι) (anc : Prop21.TsAnc h nW → ι) : List (Gate ι) :=
  [Gate.cnot en eAnc, Gate.toffoli en adj eAnc] ++
    tsSwapElemComp eW tFwd eAnc ts sig anc ++
    [Gate.toffoli en adj eAnc, Gate.cnot en eAnc]

/-- Pure computable `CircuitDesc` time-slot wrapper (mirroring `Prop21.timeSlotG`). -/
def timeSlotDesc {h nW : ℕ} {W : Type} (eW : Fin nW ≃ W)
    (adj en eAnc : ι) (cA : Bool → Fin h → Bool)
    (ts : Fin (h + 1) → ι) (sig : W → ι) (anc : Prop21.TsAnc h nW → ι)
    (dMid : CircuitDesc ι) : CircuitDesc ι :=
  .seq (.seq (.gates (preTsGatesComp eW adj en eAnc (cA true) ts sig anc)) dMid)
    (.gates (postTsGatesComp eW adj en eAnc (cA false) ts sig anc))

lemma timeSlotDesc_noCrossDep {h nW : ℕ} {W : Type} (eW : Fin nW ≃ W)
    (adj en eAnc : ι) (cA : Bool → Fin h → Bool)
    (ts : Fin (h + 1) → ι) (sig : W → ι) (anc : Prop21.TsAnc h nW → ι)
    {dMid : CircuitDesc ι} (hnc : dMid.NoCrossDep) :
    (timeSlotDesc eW adj en eAnc cA ts sig anc dMid).NoCrossDep :=
  ⟨⟨trivial, hnc⟩, trivial⟩

lemma timeSlotDesc_circ {h nW : ℕ} {W : Type} (eW : Fin nW ≃ W)
    (adj en eAnc : ι) (cA : Bool → Fin h → Bool)
    (ts : Fin (h + 1) → ι) (sig : W → ι) (anc : Prop21.TsAnc h nW → ι)
    {dMid : CircuitDesc ι} (hnc : dMid.NoCrossDep) :
    (timeSlotDesc eW adj en eAnc cA ts sig anc dMid).circ =
      ((Circ.ofList (preTsGatesComp eW adj en eAnc (cA true) ts sig anc)).seq dMid.circ).seq
        (Circ.ofList (postTsGatesComp eW adj en eAnc (cA false) ts sig anc)) := by
  unfold timeSlotDesc
  rw [CircuitDesc.circ_seq _ _ (by simp [CircuitDesc.NoCrossDep]),
    CircuitDesc.circ_seq _ _ hnc, CircuitDesc.circ_gates, CircuitDesc.circ_gates]

/-- Wire disjointness specification for `timeSlotDesc` with explicit `nW : ℕ`. -/
structure TimeSlotDisjC {h nW : ℕ} {W D : Type} (adj en eAnc : ι)
    (ts : Fin (h + 1) → ι) (sig : W → ι) (dat : D → ι) (anc : Prop21.TsAnc h nW → ι) : Prop where
  adj_ne_en : adj ≠ en
  adj_ne_eAnc : adj ≠ eAnc
  en_ne_eAnc : en ≠ eAnc
  inj_φ : Function.Injective (Sum.elim ts (Sum.elim sig dat) : Node.ZT (h + 1) W D → ι)
  inj_anc : Function.Injective anc
  adj_ne_φ : ∀ x, adj ≠ Sum.elim ts (Sum.elim sig dat) x
  en_ne_φ : ∀ x, en ≠ Sum.elim ts (Sum.elim sig dat) x
  eAnc_ne_φ : ∀ x, eAnc ≠ Sum.elim ts (Sum.elim sig dat) x
  adj_ne_anc : ∀ a, adj ≠ anc a
  en_ne_anc : ∀ a, en ≠ anc a
  eAnc_ne_anc : ∀ a, eAnc ≠ anc a
  φ_ne_anc : ∀ x a, Sum.elim ts (Sum.elim sig dat) x ≠ anc a

/-- Proof-level cast between `Prop21.TsAnc h (Fintype.card W)` and `Prop21.TsAnc h nW`. -/
def eTsAncCast {h nW : ℕ} {W : Type} [Fintype W] (hnW : nW = Fintype.card W) :
    Prop21.TsAnc h (Fintype.card W) ≃ Prop21.TsAnc h nW :=
  Equiv.sumCongr
    (Equiv.sumCongr (Equiv.refl _) (Equiv.sumCongr (Equiv.refl _) (finCongr (by rw [hnW]))))
    (Equiv.refl _)

lemma TimeSlotDisjC.toTimeSlotDisj {h nW : ℕ} {W D : Type} [Fintype W] [Fintype D]
    {adj en eAnc : ι} {ts : Fin (h + 1) → ι} {sig : W → ι} {dat : D → ι}
    {anc : Prop21.TsAnc h nW → ι} (hT : TimeSlotDisjC adj en eAnc ts sig dat anc)
    (hnW : nW = Fintype.card W) :
    Prop21.TimeSlotDisj adj en eAnc ts sig dat (anc ∘ eTsAncCast hnW) where
  adj_ne_en := hT.adj_ne_en
  adj_ne_eAnc := hT.adj_ne_eAnc
  en_ne_eAnc := hT.en_ne_eAnc
  inj_φ := hT.inj_φ
  inj_anc := hT.inj_anc.comp (eTsAncCast hnW).injective
  adj_ne_φ := hT.adj_ne_φ
  en_ne_φ := hT.en_ne_φ
  eAnc_ne_φ := hT.eAnc_ne_φ
  adj_ne_anc := fun a => hT.adj_ne_anc _
  en_ne_anc := fun a => hT.en_ne_anc _
  eAnc_ne_anc := fun a => hT.eAnc_ne_anc _
  φ_ne_anc := fun x a => hT.φ_ne_anc x _

section TimeSlotProofs

variable [Fintype ι] {h nW : ℕ} {W D : Type} [Fintype W] [DecidableEq W] [Fintype D] [DecidableEq D]

private lemma ztSigMapComp_inj {eW : Fin nW ≃ W} {adj en eAnc : ι} {ts : Fin (h + 1) → ι}
    {sig : W → ι} {dat : D → ι} {anc : Prop21.TsAnc h nW → ι}
    (hT : TimeSlotDisjC adj en eAnc ts sig dat anc) :
    Function.Injective (ztSigMapComp eW sig anc) := by
  have hsig : Function.Injective sig := fun a b hab =>
    Sum.inl_injective (Sum.inr_injective (hT.inj_φ hab))
  rintro (a | (a | (a | a))) (b | (b | (b | b))) hab <;>
    simp only [ztSigMapComp] at hab
  · exact congrArg Sum.inl (eW.injective (hsig hab))
  · exact absurd hab (hT.φ_ne_anc (.inr (.inl _)) _)
  · exact absurd hab (hT.φ_ne_anc (.inr (.inl _)) _)
  · exact absurd hab (hT.φ_ne_anc (.inr (.inl _)) _)
  · exact absurd hab.symm (hT.φ_ne_anc (.inr (.inl _)) _)
  · have := hT.inj_anc hab; simp_all
  · have := hT.inj_anc hab; simp at this
  · have := hT.inj_anc hab; simp at this
  · exact absurd hab.symm (hT.φ_ne_anc (.inr (.inl _)) _)
  · have := hT.inj_anc hab; simp at this
  · have := hT.inj_anc hab; simp_all
  · have := hT.inj_anc hab; simp at this
  · exact absurd hab.symm (hT.φ_ne_anc (.inr (.inl _)) _)
  · have := hT.inj_anc hab; simp at this
  · have := hT.inj_anc hab; simp at this
  · have := hT.inj_anc hab
    simp only [Sum.inl.injEq, Sum.inr.injEq] at this
    rw [(finCongr (Prop21.length_rest_finRange nW)).injective this]

private lemma ztTailMapComp_inj {adj en eAnc : ι} {ts : Fin (h + 1) → ι}
    {sig : W → ι} {dat : D → ι} {anc : Prop21.TsAnc h nW → ι}
    (hT : TimeSlotDisjC adj en eAnc ts sig dat anc) :
    Function.Injective (ztTailMapComp ts anc) := by
  have hts : Function.Injective ts := fun a b hab => Sum.inl_injective (hT.inj_φ hab)
  rintro (a | (a | (a | a))) (b | (b | (b | b))) hab <;>
    simp only [ztTailMapComp] at hab
  · rw [Fin.succ_injective _ (hts hab)]
  · exact absurd hab (hT.φ_ne_anc (.inl _) _)
  · exact absurd hab (hT.φ_ne_anc (.inl _) _)
  · exact absurd hab (hT.φ_ne_anc (.inl _) _)
  · exact absurd hab.symm (hT.φ_ne_anc (.inl _) _)
  · have := hT.inj_anc hab; simp_all
  · have := hT.inj_anc hab; simp at this
  · have := hT.inj_anc hab; simp at this
  · exact absurd hab.symm (hT.φ_ne_anc (.inl _) _)
  · have := hT.inj_anc hab; simp at this
  · have := hT.inj_anc hab; simp_all
  · have := hT.inj_anc hab; simp at this
  · exact absurd hab.symm (hT.φ_ne_anc (.inl _) _)
  · have := hT.inj_anc hab; simp at this
  · have := hT.inj_anc hab; simp at this
  · have := hT.inj_anc hab
    simp only [Sum.inr.injEq, Sum.inl.injEq] at this
    rw [(finCongr (Prop21.length_rest_finRange h)).injective this]

lemma tsSwapElemComp_classical (eW : Fin nW ≃ W) (t : Fin h → Bool) (e_ts : ι)
    (ts : Fin (h + 1) → ι) (sig : W → ι) (anc : Prop21.TsAnc h nW → ι) :
    ∀ g ∈ tsSwapElemComp eW t e_ts ts sig anc, Circ.Classical g := by
  have hS : ∀ g ∈ ztSigComp eW sig anc, Circ.Classical g := fun g hg => by
    simp only [ztSigComp, List.mem_map] at hg
    obtain ⟨g₀, hg₀, rfl⟩ := hg
    have := Node.zt_classical _ g₀ hg₀
    cases g₀ <;> first | trivial | exact this.elim
  have hT : ∀ g ∈ ztTailComp ts anc, Circ.Classical g := fun g hg => by
    simp only [ztTailComp, List.mem_map] at hg
    obtain ⟨g₀, hg₀, rfl⟩ := hg
    have := Node.zt_classical _ g₀ hg₀
    cases g₀ <;> first | trivial | exact this.elim
  have hC : ∀ g ∈ tsSwapComputeComp eW ts sig anc, Circ.Classical g := fun g hg => by
    simp only [tsSwapComputeComp, List.mem_append, List.mem_singleton] at hg
    rcases hg with (hg | rfl) | hg
    · exact hS g hg
    · trivial
    · exact hT g hg
  have hM : ∀ g ∈ tsSwapMidComp e_ts ts anc, Circ.Classical g := fun g hg => by
    simp only [tsSwapMidComp, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl <;> trivial
  intro g hg
  simp only [tsSwapElemComp, List.mem_append, List.mem_reverse] at hg
  rcases hg with (((hg | hg) | hg) | hg) | hg
  · exact Prop21.fanout_classical t ts g hg
  · exact hC g hg
  · exact hM g hg
  · exact hC g hg
  · exact Prop21.fanout_classical t ts g hg

lemma preTsGatesComp_classical (eW : Fin nW ≃ W) (adj en eAnc : ι) (tAdj : Fin h → Bool)
    (ts : Fin (h + 1) → ι) (sig : W → ι) (anc : Prop21.TsAnc h nW → ι) :
    ∀ g ∈ preTsGatesComp eW adj en eAnc tAdj ts sig anc, Circ.Classical g := fun g hg => by
  simp only [preTsGatesComp, List.mem_append, List.mem_singleton] at hg
  rcases hg with (rfl | hg) | rfl
  · trivial
  · exact tsSwapElemComp_classical eW tAdj eAnc ts sig anc g hg
  · trivial

lemma postTsGatesComp_classical (eW : Fin nW ≃ W) (adj en eAnc : ι) (tFwd : Fin h → Bool)
    (ts : Fin (h + 1) → ι) (sig : W → ι) (anc : Prop21.TsAnc h nW → ι) :
    ∀ g ∈ postTsGatesComp eW adj en eAnc tFwd ts sig anc, Circ.Classical g := fun g hg => by
  simp only [postTsGatesComp, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with ((rfl | rfl) | hg) | (rfl | rfl) <;>
    first | trivial | exact tsSwapElemComp_classical eW tFwd eAnc ts sig anc g hg

lemma tsSwapElemComp_elem {eW : Fin nW ≃ W} {t : Fin h → Bool} {adj en eAnc : ι}
    {ts : Fin (h + 1) → ι} {sig : W → ι} {dat : D → ι} {anc : Prop21.TsAnc h nW → ι}
    (hT : TimeSlotDisjC adj en eAnc ts sig dat anc) :
    ∀ g ∈ tsSwapElemComp eW t eAnc ts sig anc, g.Elem := by
  have hts : Function.Injective ts := fun a b hab => Sum.inl_injective (hT.inj_φ hab)
  have hS : ∀ g ∈ ztSigComp eW sig anc, g.Elem := fun g hg => by
    simp only [ztSigComp, List.mem_map] at hg
    obtain ⟨g₀, hg₀, rfl⟩ := hg
    exact (Prop21.zt_elem _ g₀ hg₀).map (ztSigMapComp_inj hT)
  have hTl : ∀ g ∈ ztTailComp ts anc, g.Elem := fun g hg => by
    simp only [ztTailComp, List.mem_map] at hg
    obtain ⟨g₀, hg₀, rfl⟩ := hg
    exact (Prop21.zt_elem _ g₀ hg₀).map (ztTailMapComp_inj hT)
  have hC : ∀ g ∈ tsSwapComputeComp eW ts sig anc, g.Elem := fun g hg => by
    simp only [tsSwapComputeComp, List.mem_append, List.mem_singleton] at hg
    rcases hg with (hg | rfl) | hg
    · exact hS g hg
    · trivial
    · exact hTl g hg
  have hM : ∀ g ∈ tsSwapMidComp eAnc ts anc, g.Elem := fun g hg => by
    simp only [tsSwapMidComp, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl
    · exact ⟨hT.eAnc_ne_anc _, hT.eAnc_ne_anc _,
        fun heq => by have := hT.inj_anc heq; simp [Prop21.tsNzAnc, Prop21.tsTmpAnc] at this⟩
    · exact ⟨fun heq => by have := hT.inj_anc heq; simp [Prop21.tsTmpAnc, Prop21.tsZTailAnc] at this,
        Ne.symm (hT.φ_ne_anc (.inl 0) _), Ne.symm (hT.φ_ne_anc (.inl 0) _)⟩
    · exact ⟨hT.eAnc_ne_anc _, hT.eAnc_ne_anc _,
        fun heq => by have := hT.inj_anc heq; simp [Prop21.tsNzAnc, Prop21.tsTmpAnc] at this⟩
  intro g hg
  simp only [tsSwapElemComp, List.mem_append, List.mem_reverse] at hg
  rcases hg with (((hg | hg) | hg) | hg) | hg
  · exact Prop21.fanout_elem t hts g hg
  · exact hC g hg
  · exact hM g hg
  · exact hC g hg
  · exact Prop21.fanout_elem t hts g hg

theorem timeSlotDesc_elem {eW : Fin nW ≃ W} {adj en eAnc : ι} {cA : Bool → Fin h → Bool}
    {ts : Fin (h + 1) → ι} {sig : W → ι} {dat : D → ι} {anc : Prop21.TsAnc h nW → ι}
    (hT : TimeSlotDisjC adj en eAnc ts sig dat anc)
    {dMid : CircuitDesc ι} (hnc : dMid.NoCrossDep) (hcMid : dMid.circ.Elem) :
    (timeSlotDesc eW adj en eAnc cA ts sig anc dMid).circ.Elem := by
  rw [timeSlotDesc_circ eW adj en eAnc cA ts sig anc hnc]
  have hpre : ∀ g ∈ preTsGatesComp eW adj en eAnc (cA true) ts sig anc, g.Elem := fun g hg => by
    simp only [preTsGatesComp, List.mem_append, List.mem_singleton] at hg
    rcases hg with (rfl | hg) | rfl
    · exact ⟨Ne.symm hT.adj_ne_en, hT.en_ne_eAnc, hT.adj_ne_eAnc⟩
    · exact tsSwapElemComp_elem hT g hg
    · exact ⟨Ne.symm hT.adj_ne_en, hT.en_ne_eAnc, hT.adj_ne_eAnc⟩
  have hpost : ∀ g ∈ postTsGatesComp eW adj en eAnc (cA false) ts sig anc, g.Elem := fun g hg => by
    simp only [postTsGatesComp, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with ((rfl | rfl) | hg) | (rfl | rfl)
    · exact hT.en_ne_eAnc
    · exact ⟨Ne.symm hT.adj_ne_en, hT.en_ne_eAnc, hT.adj_ne_eAnc⟩
    · exact tsSwapElemComp_elem hT g hg
    · exact ⟨Ne.symm hT.adj_ne_en, hT.en_ne_eAnc, hT.adj_ne_eAnc⟩
    · exact hT.en_ne_eAnc
  exact Circ.Elem.seq (Circ.Elem.seq (Circ.elem_ofList hpre) hcMid) (Circ.elem_ofList hpost)

lemma tof_tsSwapElemComp_eq (eW : Fin nW ≃ W) (t : Fin h → Bool) (e_ts : ι)
    (ts : Fin (h + 1) → ι) (sig : W → ι) (anc : Prop21.TsAnc h nW → ι) :
    ((tsSwapElemComp eW t e_ts ts sig anc).map Gate.tof).sum = 4 * (h + nW) + 11 := by
  have hS : ((ztSigComp eW sig anc).map Gate.tof).sum = 2 * nW + 2 := by
    unfold ztSigComp
    rw [List.map_map]
    have e : Gate.tof ∘ Gate.map (ztSigMapComp eW sig anc) = Gate.tof :=
      funext fun g => Gate.tof_map _ g
    rw [e, Prop21.tof_zt, List.length_finRange]
  have hTl : ((ztTailComp ts anc).map Gate.tof).sum = 2 * h + 2 := by
    unfold ztTailComp
    rw [List.map_map]
    have e : Gate.tof ∘ Gate.map (ztTailMapComp ts anc) = Gate.tof :=
      funext fun g => Gate.tof_map _ g
    rw [e, Prop21.tof_zt, List.length_finRange]
  have hC : ((tsSwapComputeComp eW ts sig anc).map Gate.tof).sum = 2 * (h + nW) + 4 := by
    simp only [tsSwapComputeComp, List.map_append, List.sum_append, List.map_cons, List.map_nil,
      List.sum_cons, List.sum_nil, Gate.tof, hS, hTl]
    omega
  have hM : ((tsSwapMidComp e_ts ts anc).map Gate.tof).sum = 3 := by
    simp [tsSwapMidComp, Gate.tof]
  simp only [tsSwapElemComp, List.map_append, List.sum_append, List.map_reverse, List.sum_reverse,
    Prop21.tof_fanout, hC, hM]
  omega

lemma length_tsSwapElemComp_tight (eW : Fin nW ≃ W) (t : Fin h → Bool) (e_ts : ι)
    (ts : Fin (h + 1) → ι) (sig : W → ι) (anc : Prop21.TsAnc h nW → ι) :
    (tsSwapElemComp eW t e_ts ts sig anc).length ≤ 10 * h + 8 * nW + 33 := by
  have hS : (ztSigComp eW sig anc).length ≤ 4 * nW + 7 := by
    unfold ztSigComp
    rw [List.length_map]
    have := Node.length_zt_le (List.finRange nW)
    rwa [List.length_finRange] at this
  have hTl : (ztTailComp ts anc).length ≤ 4 * h + 7 := by
    unfold ztTailComp
    rw [List.length_map]
    have := Node.length_zt_le (List.finRange h)
    rwa [List.length_finRange] at this
  have hF := Prop21.length_fanout_le t ts
  simp only [tsSwapElemComp, tsSwapComputeComp, tsSwapMidComp, List.length_append,
    List.length_reverse, List.length_cons, List.length_nil]
  omega

theorem tofCount_timeSlotDesc (eW : Fin nW ≃ W) (adj en eAnc : ι) (cA : Bool → Fin h → Bool)
    (ts : Fin (h + 1) → ι) (sig : W → ι) (anc : Prop21.TsAnc h nW → ι)
    {dMid : CircuitDesc ι} (hnc : dMid.NoCrossDep) :
    (timeSlotDesc eW adj en eAnc cA ts sig anc dMid).circ.tofCount =
      dMid.circ.tofCount + 8 * (h + nW) + 26 := by
  rw [timeSlotDesc_circ eW adj en eAnc cA ts sig anc hnc, Circ.tofCount_seq, Circ.tofCount_seq,
    Circ.tofCount_ofList, Circ.tofCount_ofList]
  have hpre : ((preTsGatesComp eW adj en eAnc (cA true) ts sig anc).map Gate.tof).sum =
      4 * (h + nW) + 13 := by
    simp only [preTsGatesComp, List.map_append, List.sum_append, List.map_cons, List.map_nil,
      List.sum_cons, List.sum_nil, Gate.tof, tof_tsSwapElemComp_eq]
    omega
  have hpost : ((postTsGatesComp eW adj en eAnc (cA false) ts sig anc).map Gate.tof).sum =
      4 * (h + nW) + 13 := by
    simp only [postTsGatesComp, List.map_append, List.sum_append, List.map_cons, List.map_nil,
      List.sum_cons, List.sum_nil, Gate.tof, tof_tsSwapElemComp_eq]
    omega
  omega

theorem opCount_timeSlotDesc_le (eW : Fin nW ≃ W) (adj en eAnc : ι) (cA : Bool → Fin h → Bool)
    (ts : Fin (h + 1) → ι) (sig : W → ι) (anc : Prop21.TsAnc h nW → ι)
    {dMid : CircuitDesc ι} (hnc : dMid.NoCrossDep) :
    (timeSlotDesc eW adj en eAnc cA ts sig anc dMid).circ.opCount ≤
      dMid.circ.opCount + 20 * h + 16 * nW + 72 := by
  rw [timeSlotDesc_circ eW adj en eAnc cA ts sig anc hnc, Circ.opCount_seq, Circ.opCount_seq,
    Circ.opCount_ofList, Circ.opCount_ofList]
  have hpre : (preTsGatesComp eW adj en eAnc (cA true) ts sig anc).length ≤
      10 * h + 8 * nW + 35 := by
    have := length_tsSwapElemComp_tight eW (cA true) eAnc ts sig anc
    simp only [preTsGatesComp, List.length_append, List.length_cons, List.length_nil]
    omega
  have hpost : (postTsGatesComp eW adj en eAnc (cA false) ts sig anc).length ≤
      10 * h + 8 * nW + 37 := by
    have := length_tsSwapElemComp_tight eW (cA false) eAnc ts sig anc
    simp only [postTsGatesComp, List.length_append, List.length_cons, List.length_nil]
    omega
  omega

private lemma listFn_ztSigComp_clean {eW : Fin nW ≃ W} {adj en eAnc : ι}
    {ts : Fin (h + 1) → ι} {sig : W → ι} {dat : D → ι} {anc : Prop21.TsAnc h nW → ι}
    (hT : TimeSlotDisjC adj en eAnc ts sig dat anc)
    (z : Bits ι) (hz : ∀ a, z (anc (.inl a)) = false) :
    Circ.listFn (ztSigComp eW sig anc) z =
      Function.update z (anc Prop21.tsNzAnc) (decide (z ∘ sig = Logical.zb)) := by
  unfold ztSigComp
  rw [Node.listFn_map (ztSigMapComp_inj hT)]
  have hcomp : z ∘ ztSigMapComp eW sig anc = Sum.elim (z ∘ sig ∘ eW) (fun _ => false) := by
    funext u
    rcases u with i | (o | (j | k))
    · rfl
    · exact hz (.inl o)
    · exact hz (.inr (.inl j))
    · exact hz (.inr (.inr _))
  rw [hcomp, Node.zt_clean _ (List.nodup_finRange nW)]
  have hall : ((List.finRange nW).all fun i => !(z ∘ sig ∘ eW) i) =
      decide (z ∘ sig = Logical.zb) := by
    apply Bool.eq_iff_iff.2
    simp only [List.all_eq_true, List.mem_finRange, true_implies, Bool.not_eq_true',
      decide_eq_true_eq, Function.comp_apply]
    constructor
    · intro H; funext w
      have := H (eW.symm w)
      rwa [eW.apply_symm_apply] at this
    · intro H i; exact congrFun H (eW i)
  funext v
  by_cases hv : ∃ u, ztSigMapComp eW sig anc u = v
  · obtain ⟨u, rfl⟩ := hv
    rw [(ztSigMapComp_inj hT).extend_apply]
    rcases u with i | (o | (j | k))
    · simp only [Sum.elim_inl, Function.comp_apply, ztSigMapComp]
      exact (Function.update_of_ne
        (show sig (eW i) ≠ anc Prop21.tsNzAnc from hT.φ_ne_anc (.inr (.inl (eW i))) Prop21.tsNzAnc)
        _ _).symm
    · have ho : o = 0 := Subsingleton.elim o 0
      subst ho
      simp only [Sum.elim_inr, Sum.elim_inl, ztSigMapComp, Prop21.tsNzAnc, Function.update_self,
        hall]
    · simp only [Sum.elim_inr, ztSigMapComp]
      rw [Function.update_of_ne
        (fun heq => by have := hT.inj_anc heq; simp [Prop21.tsNzAnc] at this), hz (.inr (.inl j))]
    · simp only [Sum.elim_inr, ztSigMapComp]
      rw [Function.update_of_ne
        (fun heq => by have := hT.inj_anc heq; simp [Prop21.tsNzAnc] at this), hz (.inr (.inr _))]
  · rw [Function.extend_apply' _ _ _ hv, Function.update_of_ne]
    rintro rfl
    exact hv ⟨.inr (.inl 0), rfl⟩

private lemma listFn_tsSwapElemComp {eW : Fin nW ≃ W} {t : Fin h → Bool} {adj en eAnc : ι}
    {ts : Fin (h + 1) → ι} {sig : W → ι} {dat : D → ι} {anc : Prop21.TsAnc h nW → ι}
    (hT : TimeSlotDisjC adj en eAnc ts sig dat anc)
    (z : Bits ι) (hanc : ∀ a, z (anc a) = false) :
    Circ.listFn (tsSwapElemComp eW t eAnc ts sig anc) z =
      Prop21.tsSwapLocalFn t eAnc ts sig z := by
  have hnW : nW = Fintype.card W := by
    have := Fintype.card_congr eW
    simpa using this
  let anc' : Prop21.TsAnc h (Fintype.card W) → ι := anc ∘ eTsAncCast hnW
  have hT' : Prop21.TimeSlotDisj adj en eAnc ts sig dat anc' := hT.toTimeSlotDisj hnW
  have hW' : Prop21.TsDisj eAnc ts sig anc' := hT'.toTsDisj
  have hts : Function.Injective ts := hW'.inj_ts
  have hztT_eq : ztTailComp ts anc = Prop21.ztTail ts anc' := rfl
  have hmid_eq : tsSwapMidComp eAnc ts anc = Prop21.tsSwapMid eAnc ts anc' := rfl
  have hcomp_not0 : Circ.Frame (tsSwapComputeComp eW ts sig anc) (fun w => w ≠ ts 0) := by
    have hS : Circ.Frame (ztSigComp eW sig anc)
        (fun w => (∃ u, sig u = w) ∨ ∃ a, anc (.inl a) = w) := by
      intro g hg w hw
      simp only [ztSigComp, List.mem_map] at hg
      obtain ⟨g₀, -, rfl⟩ := hg
      rw [Gate.wires_map, List.mem_map] at hw
      obtain ⟨u, -, rfl⟩ := hw
      rcases u with i | (o | (j | k))
      · exact Or.inl ⟨eW i, rfl⟩
      · exact Or.inr ⟨.inl o, rfl⟩
      · exact Or.inr ⟨.inr (.inl j), rfl⟩
      · exact Or.inr ⟨.inr (.inr _), rfl⟩
    have hTl : Circ.Frame (ztTailComp ts anc)
        (fun w => (∃ i : Fin h, ts i.succ = w) ∨ ∃ a, anc (.inr (.inl a)) = w) := by
      rw [hztT_eq]; exact Prop21.ztTail_frame ts anc'
    unfold tsSwapComputeComp
    refine ((hS.mono ?_).append ?_).append (hTl.mono ?_)
    · rintro w (⟨u, rfl⟩ | ⟨a, rfl⟩)
      · exact fun heq => absurd (hT.inj_φ (show (Sum.elim ts (Sum.elim sig dat) :
          Node.ZT (h + 1) W D → ι) (.inr (.inl u)) = Sum.elim ts (Sum.elim sig dat) (.inl 0)
          from heq)) (by simp)
      · exact Ne.symm (hT.φ_ne_anc (.inl 0) (.inl a))
    · intro g hg w hw
      simp only [List.mem_singleton] at hg; subst hg
      simp only [Gate.wires, List.mem_singleton] at hw; subst hw
      exact Ne.symm (hT.φ_ne_anc (.inl 0) Prop21.tsNzAnc)
    · rintro w (⟨i, rfl⟩ | ⟨a, rfl⟩)
      · intro heq; exact Fin.succ_ne_zero i (hts heq)
      · exact Ne.symm (hT.φ_ne_anc (.inl 0) (.inr (.inl a)))
  have htsSwap_eq : Circ.listFn (tsSwapElemComp eW t eAnc ts sig anc) z =
      Circ.listFn (Prop21.tsSwapElem t eAnc ts sig anc') z := by
    unfold tsSwapElemComp Prop21.tsSwapElem
    simp only [Circ.listFn_append, Function.comp_apply]
    set z1 := Circ.listFn (Prop21.fanout t ts) z with hz1
    have hz1_anc : ∀ a, z1 (anc a) = false := fun a => by
      rw [hz1, Prop21.listFn_fanout_other t hts z (fun i heq => hT.φ_ne_anc (.inl i.succ) a heq),
        hanc a]
    have hz1_anc' : ∀ a, z1 (anc' a) = false := fun a => hz1_anc _
    have hz3_eq : Circ.listFn (tsSwapComputeComp eW ts sig anc) z1 =
        Circ.listFn (Prop21.tsSwapCompute ts sig anc') z1 := by
      unfold tsSwapComputeComp Prop21.tsSwapCompute
      simp only [Circ.listFn_append, Circ.listFn_cons, Circ.listFn_nil, Function.comp_apply, id,
        hztT_eq]
      rw [listFn_ztSigComp_clean hT z1 (fun a => hz1_anc (.inl a)),
        Prop21.listFn_ztSig_clean hW' z1 (fun a => hz1_anc' (.inl a))]
      rfl
    have htmp : Circ.listFn (Prop21.tsSwapCompute ts sig anc') z1 (anc' Prop21.tsTmpAnc) = false := by
      unfold Prop21.tsSwapCompute
      simp only [Circ.listFn_append, Circ.listFn_cons, Circ.listFn_nil, Function.comp_apply, id]
      rw [Prop21.listFn_ztSig_clean hW' z1 (fun a => hz1_anc' (.inl a))]
      have hx : (Gate.x (anc' Prop21.tsNzAnc)).fn
          (Function.update z1 (anc' Prop21.tsNzAnc) (decide (z1 ∘ sig = Logical.zb))) =
          Function.update z1 (anc' Prop21.tsNzAnc) (!decide (z1 ∘ sig = Logical.zb)) := by
        simp [Gate.fn, xFun, Function.update_idem]
      rw [hx, Prop21.listFn_ztTail_clean hW' _ (fun a => by
        rw [Function.update_of_ne (fun heq => by
          have := hW'.inj_anc heq; simp [Prop21.tsNzAnc] at this)]
        exact hz1_anc' (.inr (.inl a)))]
      rw [Function.update_of_ne (fun heq => by
          have := hW'.inj_anc heq; simp [Prop21.tsTmpAnc, Prop21.tsZTailAnc] at this),
        Function.update_of_ne (fun heq => by
          have := hW'.inj_anc heq; simp [Prop21.tsTmpAnc, Prop21.tsNzAnc] at this),
        hz1_anc' Prop21.tsTmpAnc]
    rw [hmid_eq, hz3_eq, Prop21.listFn_tsSwapMid hW' _ htmp]
    rw [Prop21.listFn_condX_comm' hcomp_not0.reverse (fun h => h rfl),
      Prop21.listFn_condX_comm' (Prop21.tsSwapCompute_frame_not_zero hW').reverse (fun h => h rfl)]
    rw [← hz3_eq, Circ.listFn_reverse_apply, hz3_eq, Circ.listFn_reverse_apply]
  rw [htsSwap_eq]
  exact Prop21.listFn_tsSwapElem hW' z (fun a => hanc _)

private lemma listFn_preTsGatesComp {eW : Fin nW ≃ W} {adj en eAnc : ι} {tAdj : Fin h → Bool}
    {ts : Fin (h + 1) → ι} {sig : W → ι} {dat : D → ι} {anc : Prop21.TsAnc h nW → ι}
    (hT : TimeSlotDisjC adj en eAnc ts sig dat anc)
    (z : Bits ι) (he : z eAnc = false) (hanc : ∀ a, z (anc a) = false) :
    Circ.listFn (preTsGatesComp eW adj en eAnc tAdj ts sig anc) z =
      if z en && z adj then Prop21.tsSwapPureFn tAdj ts sig z else z := by
  unfold preTsGatesComp
  simp only [Circ.listFn_append, Circ.listFn_cons, Circ.listFn_nil, Function.comp_apply, id, Gate.fn]
  have hstep1 : tofFun en adj eAnc z = Function.update z eAnc (z en && z adj) := by
    funext w
    rw [Node.tofFun_apply _ _ _ hT.en_ne_eAnc hT.adj_ne_eAnc, he, Bool.false_xor]
    by_cases hw : w = eAnc
    · subst hw; simp
    · simp [hw, Function.update_of_ne hw]
  rw [hstep1]
  set z1 := Function.update z eAnc (z en && z adj) with hz1
  have hz1_anc : ∀ a, z1 (anc a) = false := fun a => by
    rw [hz1, Function.update_of_ne (Ne.symm (hT.eAnc_ne_anc a)), hanc a]
  rw [listFn_tsSwapElemComp hT z1 hz1_anc]
  set z2 := Prop21.tsSwapLocalFn tAdj eAnc ts sig z1 with hz2
  have hz2_en : z2 en = z en := by
    rw [hz2]; unfold Prop21.tsSwapLocalFn
    split_ifs
    · rw [Prop21.tsSwapPureFn_apply_of_not_ts tAdj ts sig z1 (fun k hk => hT.en_ne_φ (.inl k) hk.symm),
        hz1, Function.update_of_ne hT.en_ne_eAnc]
    · rw [hz1, Function.update_of_ne hT.en_ne_eAnc]
  have hz2_adj : z2 adj = z adj := by
    rw [hz2]; unfold Prop21.tsSwapLocalFn
    split_ifs
    · rw [Prop21.tsSwapPureFn_apply_of_not_ts tAdj ts sig z1 (fun k hk => hT.adj_ne_φ (.inl k) hk.symm),
        hz1, Function.update_of_ne hT.adj_ne_eAnc]
    · rw [hz1, Function.update_of_ne hT.adj_ne_eAnc]
  have hz2_eAnc : z2 eAnc = (z en && z adj) := by
    rw [hz2]; unfold Prop21.tsSwapLocalFn
    split_ifs
    · rw [Prop21.tsSwapPureFn_apply_of_not_ts tAdj ts sig z1 (fun k hk => hT.eAnc_ne_φ (.inl k) hk.symm),
        hz1, Function.update_self]
    · rw [hz1, Function.update_self]
  have hstep3 : tofFun en adj eAnc z2 = Function.update z2 eAnc (z eAnc) := by
    funext w
    rw [Node.tofFun_apply _ _ _ hT.en_ne_eAnc hT.adj_ne_eAnc, hz2_en, hz2_adj, hz2_eAnc,
      Bool.xor_self, he]
    by_cases hw : w = eAnc
    · subst hw; simp
    · simp [hw, Function.update_of_ne hw]
  rw [hstep3, hz2]
  unfold Prop21.tsSwapLocalFn
  have hz1e : z1 eAnc = (z en && z adj) := by rw [hz1, Function.update_self]
  rw [hz1e]
  by_cases hcond : (z en && z adj) = true
  · rw [if_pos hcond, if_pos hcond, hz1, hcond]
    exact Prop21.tsSwapPureFn_update_off tAdj (fun k hk => hT.eAnc_ne_φ (.inl k) hk.symm)
      (fun w hw => hT.eAnc_ne_φ (.inr (.inl w)) hw.symm) z true
  · rw [if_neg hcond, if_neg hcond, hz1, Function.update_idem, Function.update_eq_self]

private lemma listFn_postTsGatesComp {eW : Fin nW ≃ W} {adj en eAnc : ι} {tFwd : Fin h → Bool}
    {ts : Fin (h + 1) → ι} {sig : W → ι} {dat : D → ι} {anc : Prop21.TsAnc h nW → ι}
    (hT : TimeSlotDisjC adj en eAnc ts sig dat anc)
    (z : Bits ι) (he : z eAnc = false) (hanc : ∀ a, z (anc a) = false) :
    Circ.listFn (postTsGatesComp eW adj en eAnc tFwd ts sig anc) z =
      if z en && !z adj then Prop21.tsSwapPureFn tFwd ts sig z else z := by
  unfold postTsGatesComp
  simp only [Circ.listFn_append, Circ.listFn_cons, Circ.listFn_nil, Function.comp_apply, id, Gate.fn]
  have hstep1 : tofFun en adj eAnc (cnotFun en eAnc z) =
      Function.update z eAnc (z en && !z adj) := by
    funext w
    rw [Node.tofFun_apply _ _ _ hT.en_ne_eAnc hT.adj_ne_eAnc,
      Node.cnotFun_apply en eAnc hT.en_ne_eAnc, Node.cnotFun_apply en eAnc hT.en_ne_eAnc,
      Node.cnotFun_apply en eAnc hT.en_ne_eAnc]
    simp only [if_neg hT.en_ne_eAnc, if_neg hT.adj_ne_eAnc, if_true, he, Bool.false_xor]
    by_cases hw : w = eAnc
    · subst hw
      simp only [if_true, Function.update_self]
      cases z en <;> cases z adj <;> rfl
    · simp [Node.cnotFun_apply en eAnc hT.en_ne_eAnc, hw, Function.update_of_ne hw]
  rw [hstep1]
  set z1 := Function.update z eAnc (z en && !z adj) with hz1
  have hz1_anc : ∀ a, z1 (anc a) = false := fun a => by
    rw [hz1, Function.update_of_ne (Ne.symm (hT.eAnc_ne_anc a)), hanc a]
  rw [listFn_tsSwapElemComp hT z1 hz1_anc]
  set z2 := Prop21.tsSwapLocalFn tFwd eAnc ts sig z1 with hz2
  have hz2_en : z2 en = z en := by
    rw [hz2]; unfold Prop21.tsSwapLocalFn
    split_ifs
    · rw [Prop21.tsSwapPureFn_apply_of_not_ts tFwd ts sig z1 (fun k hk => hT.en_ne_φ (.inl k) hk.symm),
        hz1, Function.update_of_ne hT.en_ne_eAnc]
    · rw [hz1, Function.update_of_ne hT.en_ne_eAnc]
  have hz2_adj : z2 adj = z adj := by
    rw [hz2]; unfold Prop21.tsSwapLocalFn
    split_ifs
    · rw [Prop21.tsSwapPureFn_apply_of_not_ts tFwd ts sig z1 (fun k hk => hT.adj_ne_φ (.inl k) hk.symm),
        hz1, Function.update_of_ne hT.adj_ne_eAnc]
    · rw [hz1, Function.update_of_ne hT.adj_ne_eAnc]
  have hz2_eAnc : z2 eAnc = (z en && !z adj) := by
    rw [hz2]; unfold Prop21.tsSwapLocalFn
    split_ifs
    · rw [Prop21.tsSwapPureFn_apply_of_not_ts tFwd ts sig z1 (fun k hk => hT.eAnc_ne_φ (.inl k) hk.symm),
        hz1, Function.update_self]
    · rw [hz1, Function.update_self]
  have hstep3 : cnotFun en eAnc (tofFun en adj eAnc z2) = Function.update z2 eAnc (z eAnc) := by
    funext w
    rw [Node.cnotFun_apply en eAnc hT.en_ne_eAnc,
      Node.tofFun_apply _ _ _ hT.en_ne_eAnc hT.adj_ne_eAnc,
      Node.tofFun_apply _ _ _ hT.en_ne_eAnc hT.adj_ne_eAnc,
      Node.tofFun_apply _ _ _ hT.en_ne_eAnc hT.adj_ne_eAnc]
    simp only [if_true, if_neg hT.en_ne_eAnc, hz2_en, hz2_adj, hz2_eAnc, he]
    by_cases hw : w = eAnc
    · subst hw
      simp only [if_true, Function.update_self]
      cases z en <;> cases z adj <;> rfl
    · simp [Node.cnotFun_apply en eAnc hT.en_ne_eAnc, hw, Function.update_of_ne hw]
  rw [hstep3, hz2]
  unfold Prop21.tsSwapLocalFn
  have hz1e : z1 eAnc = (z en && !z adj) := by rw [hz1, Function.update_self]
  rw [hz1e]
  by_cases hcond : (z en && !z adj) = true
  · rw [if_pos hcond, if_pos hcond, hz1, hcond]
    exact Prop21.tsSwapPureFn_update_off tFwd (fun k hk => hT.eAnc_ne_φ (.inl k) hk.symm)
      (fun w hw => hT.eAnc_ne_φ (.inr (.inl w)) hw.symm) z true
  · rw [if_neg hcond, if_neg hcond, hz1, Function.update_idem, Function.update_eq_self]

lemma listOp_preTsGatesComp_mul {eW : Fin nW ≃ W} {adj en eAnc : ι} {cA : Bool → Fin h → Bool}
    {ts : Fin (h + 1) → ι} {sig : W → ι} {dat : D → ι} {anc : Prop21.TsAnc h nW → ι}
    (hT : TimeSlotDisjC adj en eAnc ts sig dat anc)
    {K : Type*} (E : Matrix (Bits ι) K ℂ)
    (hE : ∀ z k, E z k ≠ 0 → z eAnc = false ∧ ∀ a, z (anc a) = false) :
    Circ.listOp (preTsGatesComp eW adj en eAnc (cA true) ts sig anc) * E =
      Prop21.preTsOp adj en cA ts sig dat * E := by
  rw [Circ.listOp_classical _ (preTsGatesComp_classical eW adj en eAnc (cA true) ts sig anc),
    Prop21.preTsOp_eq_mono adj en cA hT.inj_φ]
  exact Prop21.mono_mul_eq_of_supp E hE (fun z hz => listFn_preTsGatesComp hT z hz.1 hz.2)

lemma listOp_postTsGatesComp_mul {eW : Fin nW ≃ W} {adj en eAnc : ι} {cA : Bool → Fin h → Bool}
    {ts : Fin (h + 1) → ι} {sig : W → ι} {dat : D → ι} {anc : Prop21.TsAnc h nW → ι}
    (hT : TimeSlotDisjC adj en eAnc ts sig dat anc)
    {K : Type*} (E : Matrix (Bits ι) K ℂ)
    (hE : ∀ z k, E z k ≠ 0 → z eAnc = false ∧ ∀ a, z (anc a) = false) :
    Circ.listOp (postTsGatesComp eW adj en eAnc (cA false) ts sig anc) * E =
      Prop21.postTsOp adj en cA ts sig dat * E := by
  rw [Circ.listOp_classical _ (postTsGatesComp_classical eW adj en eAnc (cA false) ts sig anc),
    Prop21.postTsOp_eq_mono adj en cA hT.inj_φ]
  exact Prop21.mono_mul_eq_of_supp E hE (fun z hz => listFn_postTsGatesComp hT z hz.1 hz.2)

/-- **Record theorem for `timeSlotDesc`** on four-scale colour pieces `Prog.pieceW4` (matching
`Prop21.records_timeSlotG_pieceW4`). -/
theorem records_timeSlotDesc_pieceW4 {j : ℕ} {CW CD : Type}
    [Fintype CW] [DecidableEq CW] [Fintype CD] [DecidableEq CD]
    {eW : Fin nW ≃ Prog.WN h j CW} {adj en eAnc : ι} {cA : Bool → Fin h → Bool}
    {ts : Fin (h + 1) → ι} {sig : Prog.WN h j CW → ι} {dat : Prog.DQ h j CD → ι}
    {anc : Prop21.TsAnc h nW → ι}
    (hT : TimeSlotDisjC adj en eAnc ts sig dat anc)
    (U : Bits ι → Bits (Prog.FW h j) → Bits (Prog.FW h j) → Op (CW ⊕ CD))
    (σ : Bits ι → Fin 4)
    (hU : Colour.ReadsOff (Sum.elim ts (Sum.elim sig dat) :
      Node.ZT (h + 1) (Prog.WN h j CW) (Prog.DQ h j CD) → ι) U)
    (hσ : Colour.ReadsOff (Sum.elim ts (Sum.elim sig dat) :
      Node.ZT (h + 1) (Prog.WN h j CW) (Prog.DQ h j CD) → ι) σ)
    {dMid : CircuitDesc ι} (hnc : dMid.NoCrossDep)
    {K : Type*} [Fintype K] [DecidableEq K]
    {E_in E_out : Matrix (Bits ι) K ℂ} {γ : List ℝ}
    (hE_in : ∀ z k, E_in z k ≠ 0 → z eAnc = false ∧ ∀ a, z (anc a) = false)
    (hE_out : ∀ z k, E_out z k ≠ 0 → z eAnc = false ∧ ∀ a, z (anc a) = false)
    (hMid : RecordsAre dMid.circ
      (Prop21.preTsOp adj en cA ts sig dat * E_in)
      (Colour.blk (Sum.elim sig dat)
        (fun z => execOp (Prog.pieceW4 (U z) (cA (z adj)) (σ z)) (z adj) (z en)) *
        (Prop21.preTsOp adj en cA ts sig dat * E_out))
      (1 : Matrix K K ℂ) γ) :
    RecordsAre (timeSlotDesc eW adj en eAnc cA ts sig anc dMid).circ
      E_in
      (Prop21.stepOpG adj en cA (fun z => Prog.pieceW4 (U z) (cA (z adj)) (σ z)) ts sig dat *
        E_out)
      (1 : Matrix K K ℂ) γ := by
  set φ : Node.ZT (h + 1) (Prog.WN h j CW) (Prog.DQ h j CD) → ι :=
    Sum.elim ts (Sum.elim sig dat) with hφ_def
  let B : Bits ι → Op (Prog.WN h j CW ⊕ Prog.DQ h j CD) :=
    fun z => Prog.pieceW4 (U z) (cA (z adj)) (σ z)
  have hR_adj : ∀ (z : Bits ι) (v : Bits (Node.ZT (h + 1) (Prog.WN h j CW) (Prog.DQ h j CD))),
      Function.extend φ v z adj = z adj := fun z v =>
    Function.extend_apply' _ _ _ (by rintro ⟨x, hx⟩; exact hT.adj_ne_φ x hx.symm)
  have hR_en : ∀ (z : Bits ι) (v : Bits (Node.ZT (h + 1) (Prog.WN h j CW) (Prog.DQ h j CD))),
      Function.extend φ v z en = z en := fun z v =>
    Function.extend_apply' _ _ _ (by rintro ⟨x, hx⟩; exact hT.en_ne_φ x hx.symm)
  have hB : Colour.ReadsOff φ B := fun z v => by
    show Prog.pieceW4 (U (Function.extend φ v z)) (cA (Function.extend φ v z adj))
      (σ (Function.extend φ v z)) = _
    rw [hU z v, hR_adj z v, hσ z v]
  rw [← Prop21.midSysOp_eq_blk_sys (adj := adj) (en := en) B hT.inj_φ] at hMid
  have hclean_pres : ∀ z z', AgreeOff φ z z' →
      (z' eAnc = false ∧ ∀ a, z' (anc a) = false) →
      (z eAnc = false ∧ ∀ a, z (anc a) = false) := by
    intro z z' hag ⟨he, ha⟩
    refine ⟨?_, fun a => ?_⟩
    · rw [hag eAnc (by rintro ⟨x, hx⟩; exact hT.eAnc_ne_φ x hx.symm), he]
    · rw [hag (anc a) (by rintro ⟨x, hx⟩; exact hT.φ_ne_anc x a hx), ha a]
  have hSupp : ∀ z k, (Prop21.midSysOp adj en B ts sig dat *
      (Prop21.preTsOp adj en cA ts sig dat * E_out)) z k ≠ 0 →
      z eAnc = false ∧ ∀ a, z (anc a) = false :=
    Prop21.supp_blk_mul hclean_pres (Prop21.supp_blk_mul hclean_pres hE_out)
  have hR_post : Colour.ReadsOff φ
      (fun z => if z en && !z adj then
        (Logical.tsSwap (Prog.kap (cA (z adj))) :
          Op (Node.ZT (h + 1) (Prog.WN h j CW) (Prog.DQ h j CD)))
        else 1) := fun z v => by
    show (if (Function.extend φ v z) en && !(Function.extend φ v z) adj then _ else _) = _
    rw [hR_en z v, hR_adj z v]
  rw [timeSlotDesc_circ eW adj en eAnc cA ts sig anc hnc, Circ.seq_assoc]
  apply RecordsAre.ofList_seq
  rw [listOp_preTsGatesComp_mul hT E_in hE_in]
  have h1 := Parity.RecordsAre.seq_ofList
    (gs := postTsGatesComp eW adj en eAnc (cA false) ts sig anc) hMid
  refine h1.congr_out ?_
  rw [Matrix.mul_one, Matrix.mul_one, listOp_postTsGatesComp_mul hT _ hSupp]
  rw [← Matrix.mul_assoc, ← Matrix.mul_assoc]
  unfold Prop21.postTsOp Prop21.midSysOp Prop21.preTsOp Prop21.stepOpG
  rw [Prop21.blk_mul_blk hT.inj_φ hR_post, Prop21.blk_mul_blk hT.inj_φ (fun z v => by
    show (if (Function.extend φ v z) en && !(Function.extend φ v z) adj then _ else _) *
      Logical.onSys (execOp (B (Function.extend φ v z))
        ((Function.extend φ v z) adj) ((Function.extend φ v z) en)) = _
    rw [hR_en z v, hR_adj z v, hB z v])]
  rfl

end TimeSlotProofs

end TimeSlotDesc

end Bridge5

/-! ## Section 7 (Bridge 6): Computable Leaf Lookup (`tableMatFComp`, `xorLkDesc`, `leafSlotCallDesc`) -/

section Bridge6

/-! ### Part 6.0: Canonical-layout decoded unitaries on computable `WW4C` (`decUCC`) -/

section DecUCC

/-- Parameterized canonical-layout decoded unitary at arbitrary leaf work width `m : ℕ`.
At `m = gridExpC q` this gives `decUCC`; at `m = Round.gridExp q` this equals `CompileV3.decUC`
definitionally. -/
noncomputable def decUCM {q : ℕ} {F : Round.SeedFamily q} (hq : 4095 ≤ q) (m : ℕ) :
    (h : ℕ) → Round.FDesc F h →
      Op (Round.WW4 m (Round.hcL q) (Round.jcL q) h ⊕
        Prog.DW (Depth.bexp q) (Round.hcL q) (Round.jcL q) h)
  | 0, x => Micro.csemLB 7 (Depth.bexp q) m (Round.KL q) x
  | h + 1, x => liftOp (Round.eN4 (m := m) h) (Prog.nodeG4
      (fun p r => decUCM hq m h (x.2 (encBLC hq h p, encBLC hq h r)))
      (F.V h x.1.1) (F.V h x.1.2))

/-- Canonical-layout decoded unitary directly on computable work wires `WW4C q h`. -/
noncomputable abbrev decUCC {q : ℕ} {F : Round.SeedFamily q} (hq : 4095 ≤ q) (h : ℕ)
    (x : Round.FDesc F h) :
    Op (WW4C q h ⊕ Prog.DW (Depth.bexp q) (Round.hcL q) (Round.jcL q) h) :=
  decUCM hq (gridExpC q) h x

lemma decUCM_gridExp {q : ℕ} {F : Round.SeedFamily q} (hq : 4095 ≤ q) :
    ∀ (h : ℕ) (x : Round.FDesc F h), decUCM hq (Round.gridExp q) h x = decUC hq h x
  | 0, _ => rfl
  | h + 1, x => by
    unfold decUCM decUC
    simp only [decUCM_gridExp hq h]

theorem decUCC_mem_unitaryGroup {q : ℕ} {F : Round.SeedFamily q} (hq : 4095 ≤ q) :
    ∀ (h : ℕ) (x : Round.FDesc F h), decUCC hq h x ∈ Matrix.unitaryGroup _ ℂ
  | 0, x => Micro.csemLB_mem_unitaryGroup 7 (Depth.bexp q) (gridExpC q) (Round.KL q) x
  | h + 1, x => by
    unfold decUCC decUCM
    apply liftOp_mem_unitaryGroup (Round.eN4 (m := gridExpC q) h).injective
    exact Prog.nodeG4_mem_unitaryGroup (fun p r => decUCC_mem_unitaryGroup hq h _)
      (F.V_mem h _) (F.V_mem h _)

/-- Transport between `decUCC` at `H = Depth.kk q + 1` (via `eIfaceC'` + `toConcWork`) and
`CompileV3.finUnitC`. -/
theorem liftOp_eIfaceC'_decUCC_eq_finUnitC {q : ℕ} (hq : 4095 ≤ q)
    (x : Round.FDesc (polyWalshFamC q) (Depth.kk q + 1)) :
    liftOp (Sum.map id (toConcWork q) ∘ eIfaceC' hq) (decUCC hq (Depth.kk q + 1) x) =
      finUnitC x := by
  have hge : gridExpC q = Round.gridExp q := gridExpC_eq q
  have key : ∀ (m₁ m₂ : ℕ) (hm : m₁ = m₂)
      (e₁ : Round.WW4 m₁ (Round.hcL q) (Round.jcL q) (Depth.kk q + 1) ⊕ Round.DWL q ≃
        Fin q ⊕ Fin (Round.concWork q))
      (e₂ : Round.WW4 m₂ (Round.hcL q) (Round.jcL q) (Depth.kk q + 1) ⊕ Round.DWL q ≃
        Fin q ⊕ Fin (Round.concWork q)),
      (∀ (he : m₁ = m₂), ∀ u,
        e₁ u = e₂ (Sum.map (Equiv.cast (by rw [he])) id u)) →
      liftOp e₁ (decUCM hq m₁ (Depth.kk q + 1) x) =
        liftOp e₂ (decUCM hq m₂ (Depth.kk q + 1) x) := by
    rintro m _ rfl e₁ e₂ heq
    have hfun : (e₁ : _ → _) = (e₂ : _ → _) := funext fun u => by
      have h := heq rfl u
      rcases u with w | d
      · exact h
      · exact h
    rw [hfun]
  have heI : Function.Bijective (Sum.map id (toConcWork q) ∘ eIfaceC' hq) := by
    have htc : Function.Bijective (toConcWork q) := by
      refine ⟨toConcWork_injective q, fun y => ?_⟩
      refine ⟨⟨y.1, (concWorkC_eq q).symm ▸ y.2⟩, Fin.ext rfl⟩
    exact (Equiv.sumCongr (Equiv.refl (Fin q)) (Equiv.ofBijective (toConcWork q) htc)).bijective.comp
      (eIfaceC' hq).bijective
  let e₁ := Equiv.ofBijective (Sum.map id (toConcWork q) ∘ eIfaceC' hq) heI
  have h1 := key (gridExpC q) (Round.gridExp q) hge e₁ (eIfaceC hq) (fun _ u => by
    change (Sum.map id (toConcWork q) (eIfaceC' hq u)) = _
    exact sumMap_toConcWork_eIfaceC' hq u)
  rw [decUCM_gridExp hq] at h1
  unfold finUnitC
  rw [dif_pos hq]
  exact h1

end DecUCC

/-! ### Part 6.1: Computable table matrix `tableMatFComp` -/

section TableMatComp

/-- Computable bijection `Fin (2^al * K) ≃ Bits (Fin al) × Fin K` via `finProdFinEquiv` and
`Prop21.bitsEquivFin`. -/
def eOutC (al K : ℕ) : Fin (2 ^ al * K) ≃ Bits (Fin al) × Fin K :=
  finProdFinEquiv.symm.trans (Equiv.prodCongr (Prop21.bitsEquivFin al) (Equiv.refl (Fin K)))

/-- Pure computable zero-padded square matrix of a table function `tf` (mirroring
`LeafCall.tableMatF` with `Prop21.bitsEquivFin` and `eOutC`). -/
def tableMatFComp {ah al K : ℕ} (tf : Bits (Fin ah) → Bits (Fin al) → Fin K → ZMod 2) :
    Matrix (Fin (LeafCall.wd ah al K)) (Fin (LeafCall.wd ah al K)) (ZMod 2) :=
  Matrix.of fun i j => if h : i.val < 2 ^ ah ∧ j.val < 2 ^ al * K then
    tf (Prop21.bitsEquivFin ah ⟨i, h.1⟩) (eOutC al K ⟨j, h.2⟩).1 (eOutC al K ⟨j, h.2⟩).2 else 0

@[simp] lemma tableMatFComp_hiIx_loIx {ah al K : ℕ}
    (tf : Bits (Fin ah) → Bits (Fin al) → Fin K → ZMod 2)
    (i : Fin (2 ^ ah)) (j : Fin (2 ^ al * K)) :
    tableMatFComp tf (LeafCall.hiIx ah al K i) (LeafCall.loIx ah al K j) =
      tf (Prop21.bitsEquivFin ah i) (eOutC al K j).1 (eOutC al K j).2 := by
  rw [tableMatFComp, Matrix.of_apply, dif_pos ⟨i.isLt, j.isLt⟩]; rfl

lemma tableMatFComp_eq_zero {ah al K : ℕ}
    (tf : Bits (Fin ah) → Bits (Fin al) → Fin K → ZMod 2)
    (i j : Fin (LeafCall.wd ah al K)) (h : ¬(i.val < 2 ^ ah ∧ j.val < 2 ^ al * K)) :
    tableMatFComp tf i j = 0 := by
  rw [tableMatFComp, Matrix.of_apply, dif_neg h]

lemma mvBits_tableMatFComp_loIx {ah al K : ℕ}
    (tf : Bits (Fin ah) → Bits (Fin al) → Fin K → ZMod 2)
    (u : Bits (Fin (LeafCall.wd ah al K))) (j : Fin (2 ^ al * K)) :
    mvBits (tableMatFComp tf)ᵀ u (LeafCall.loIx ah al K j) =
      decide (∑ ie : Fin (2 ^ ah),
        tf (Prop21.bitsEquivFin ah ie) (eOutC al K j).1 (eOutC al K j).2 *
          bv (u (LeafCall.hiIx ah al K ie)) = 1) := by
  unfold mvBits
  congr 2
  have hinj : Function.Injective (LeafCall.hiIx ah al K) := fun a b h =>
    Fin.ext (by simpa using congrArg Fin.val h)
  calc ∑ i, (tableMatFComp tf)ᵀ (LeafCall.loIx ah al K j) i * bv (u i)
      = ∑ i ∈ Finset.univ.map ⟨LeafCall.hiIx ah al K, hinj⟩,
          (tableMatFComp tf)ᵀ (LeafCall.loIx ah al K j) i * bv (u i) := by
        symm
        apply Finset.sum_subset (Finset.subset_univ _)
        intro i _ hi
        have : ¬ i.val < 2 ^ ah := fun h =>
          hi (Finset.mem_map.2 ⟨⟨i, h⟩, Finset.mem_univ _, Fin.ext rfl⟩)
        rw [Matrix.transpose_apply, tableMatFComp_eq_zero _ _ _ (fun h => this h.1), zero_mul]
    _ = _ := by
        rw [Finset.sum_map]
        simp

lemma sum_tf_onehot_comp {ah al K : ℕ}
    (tf : Bits (Fin ah) → Bits (Fin al) → Fin K → ZMod 2)
    (h₀ : Bits (Fin ah)) (β : Bits (Fin al)) (j : Fin K) :
    ∑ ie : Fin (2 ^ ah),
        tf (Prop21.bitsEquivFin ah ie) β j * bv (decide (h₀ = Prop21.bitsEquivFin ah ie)) =
      tf h₀ β j := by
  rw [(Prop21.bitsEquivFin ah).sum_comp
    (fun h => tf h β j * bv (decide (h₀ = h))), Finset.sum_eq_single h₀]
  · simp [bv]
  · intro h _ hh; rw [decide_eq_false (Ne.symm hh)]; simp [bv]
  · simp

end TableMatComp

/-! ### Part 6.2: Computable XOR lookup `xorLkDesc` (directly `Elem`, zero `Circ.legal`) -/

section XorLkComp

variable {ι : Type*} [DecidableEq ι] {L ah al K : ℕ}

def paHiC (W : XorLk.Wires ι L ah al K) (h : Bits (Fin ah)) : ι :=
  W.pa (LeafCall.hiIx ah al K ((Prop21.bitsEquivFin ah).symm h))

def pbLoC (W : XorLk.Wires ι L ah al K) (p : Bits (Fin al) × Fin K) : ι :=
  W.pb (LeafCall.loIx ah al K ((eOutC al K).symm p))

def decHiComp (W : XorLk.Wires ι L ah al K) : List (Gate ι) :=
  Circ.decoder ah W.hi (paHiC W)

def copiesComp (W : XorLk.Wires ι L ah al K) : List (Gate ι) :=
  (XorLk.Wires.copyIdx al K).flatMap fun p => [Gate.toffoli (W.ind p.1) (W.dst p.2) (pbLoC W p)]

def prepRComp (W : XorLk.Wires ι L ah al K) : List (Gate ι) :=
  decHiComp W ++ W.decLo ++ copiesComp W

def preXorComp (W : XorLk.Wires ι L ah al K) : List (Gate ι) :=
  Circ.hReg W.dst ++ prepRComp W

def postXorComp (W : XorLk.Wires ι L ah al K) : List (Gate ι) :=
  (prepRComp W).reverse ++ Circ.hReg W.dst

def lkFC (f : Bits (Fin L) → Bits (Fin ah) → Bits (Fin al) → Bits (Fin K)) (x : Bits (Fin L)) :
    Matrix (Fin (LeafCall.wd ah al K)) (Fin (LeafCall.wd ah al K)) (ZMod 2) :=
  tableMatFComp (XorLk.Wires.tabZ f x)

def lkQC (f : Bits (Fin L) → Bits (Fin ah) → Bits (Fin al) → Bits (Fin K)) (x : Bits (Fin L)) :
    Matrix (Fin (LeafCall.wd ah al K + LeafCall.wd ah al K))
      (Fin (LeafCall.wd ah al K + LeafCall.wd ah al K)) (ZMod 2) :=
  Parity.blockQ (lkFC f x)

/-- Pure computable `CircuitDesc` for one XOR lookup with `FeedRule.extCorr ... none`
(directly elementary without `Circ.legal`). -/
def xorLkDesc {Lr Lc Lin : ℕ} (W : XorLk.Wires ι (Lr + Lc + Lin) ah al K)
    (gExt : Bits (Fin Lr) × Bits (Fin Lin) → ι) (ec : Bits (Fin Lc) → ι)
    (Wext : Bits (Fin Lc) × Fin (LeafCall.wd ah al K + LeafCall.wd ah al K + 1) → ι)
    (acc : ι) (c : Fin (LeafCall.wd ah al K + LeafCall.wd ah al K) → ι) (c₀ : ι)
    (f : Bits (Fin (Lr + Lc + Lin)) → Bits (Fin ah) → Bits (Fin al) → Bits (Fin K)) :
    CircuitDesc ι :=
  .seq (.gates (preXorComp W))
    (.seq (.feed (LeafCall.wd ah al K + LeafCall.wd ah al K) W.res W.port
      (.extCorr Lr Lc Lin gExt W.lab ec Wext acc c c₀ W.port (lkQC f) none))
      (.gates (postXorComp W)))

lemma xorLkDesc_noCrossDep {Lr Lc Lin : ℕ} (W : XorLk.Wires ι (Lr + Lc + Lin) ah al K)
    (gExt ec Wext acc c c₀ f) :
    (xorLkDesc W gExt ec Wext acc c c₀ f).NoCrossDep := by
  simp [xorLkDesc, CircuitDesc.NoCrossDep, FeedRule.NoCrossDep]

lemma xorLkDesc_circ {Lr Lc Lin : ℕ} (W : XorLk.Wires ι (Lr + Lc + Lin) ah al K)
    (gExt ec Wext acc c c₀ f) :
    (xorLkDesc W gExt ec Wext acc c c₀ f).circ =
      (Circ.ofList (preXorComp W)).seq
        ((Circ.feedWith W.res W.port
            (Prop21.extCorr gExt W.lab ec Wext acc c c₀ W.port (lkQC f))).seq
          (Circ.ofList (postXorComp W))) := by
  unfold xorLkDesc
  rw [CircuitDesc.circ_seq _ _ (by simp [CircuitDesc.NoCrossDep, FeedRule.NoCrossDep]),
    CircuitDesc.circ_seq _ _ (by simp [CircuitDesc.NoCrossDep]),
    CircuitDesc.circ_gates, CircuitDesc.circ_gates, CircuitDesc.circ_feed_extCorr]

section XorLkProofs

variable [Fintype ι]

lemma paHiC_inj (W : XorLk.Wires ι L ah al K) : Function.Injective (paHiC W) := fun a b h => by
  have h1 := W.pa_inj h
  have h2 : (Prop21.bitsEquivFin ah).symm a = (Prop21.bitsEquivFin ah).symm b :=
    Fin.ext (by simpa using congrArg Fin.val h1)
  exact (Prop21.bitsEquivFin ah).symm.injective h2

lemma pbLoC_inj (W : XorLk.Wires ι L ah al K) : Function.Injective (pbLoC W) := fun a b h => by
  have h1 := W.pb_inj h
  have h2 : (eOutC al K).symm a = (eOutC al K).symm b :=
    Fin.ext (by simpa using congrArg Fin.val h1)
  exact (eOutC al K).symm.injective h2

lemma paHiC_eq (W : XorLk.Wires ι L ah al K) (i : Fin (2 ^ ah)) :
    paHiC W (Prop21.bitsEquivFin ah i) = W.pa (LeafCall.hiIx ah al K i) := by
  simp [paHiC]

lemma pbLoC_eq (W : XorLk.Wires ι L ah al K) (j : Fin (2 ^ al * K)) :
    pbLoC W (eOutC al K j) = W.pb (LeafCall.loIx ah al K j) := by
  simp [pbLoC]

lemma prepRComp_classical (W : XorLk.Wires ι L ah al K) :
    ∀ g ∈ prepRComp W, Circ.Classical g := by
  intro g hg
  simp only [prepRComp, decHiComp, XorLk.Wires.decLo, copiesComp, List.mem_append,
    List.mem_flatMap, List.mem_singleton] at hg
  rcases hg with (hg | hg) | ⟨_, -, rfl⟩
  · exact Circ.decoder_classical _ _ _ g hg
  · exact Circ.decoder_classical _ _ _ g hg
  · trivial

lemma prepRComp_elem (W : XorLk.Wires ι L ah al K) : ∀ g ∈ prepRComp W, g.Elem := by
  intro g hg
  simp only [prepRComp, decHiComp, XorLk.Wires.decLo, copiesComp, List.mem_append,
    List.mem_flatMap, List.mem_singleton] at hg
  rcases hg with (hg | hg) | ⟨p, -, rfl⟩
  · exact Prop21.decoder_elem ah W.hi (paHiC W) (paHiC_inj W) (fun _ _ => W.ne_of (by simp)) g hg
  · exact Prop21.decoder_elem al W.lo W.ind W.ind_inj (fun _ _ => W.ne_of (by simp)) g hg
  · exact ⟨W.ne_of (by simp), W.ne_of (by simp), W.ne_of (by simp)⟩

lemma preXorComp_elem (W : XorLk.Wires ι L ah al K) : ∀ g ∈ preXorComp W, g.Elem := by
  intro g hg
  simp only [preXorComp, List.mem_append] at hg
  rcases hg with hg | hg
  · simp only [Circ.hReg, Circ.hLayer, List.mem_map] at hg
    obtain ⟨_, -, rfl⟩ := hg; trivial
  · exact prepRComp_elem W g hg

lemma postXorComp_elem (W : XorLk.Wires ι L ah al K) : ∀ g ∈ postXorComp W, g.Elem := by
  intro g hg
  simp only [postXorComp, List.mem_append, List.mem_reverse] at hg
  rcases hg with hg | hg
  · exact prepRComp_elem W g hg
  · simp only [Circ.hReg, Circ.hLayer, List.mem_map] at hg
    obtain ⟨_, -, rfl⟩ := hg; trivial

lemma frame_prepRComp (W : XorLk.Wires ι L ah al K) : Circ.Frame (prepRComp W) W.Work := by
  intro g hg v hv
  simp only [prepRComp, decHiComp, XorLk.Wires.decLo, copiesComp, List.mem_append,
    List.mem_flatMap, List.mem_singleton] at hg
  rcases hg with (hg | hg) | ⟨p, -, rfl⟩
  · rcases Circ.decoder_frame _ _ _ g hg v hv with ⟨i, rfl⟩ | ⟨a, rfl⟩
    · exact W.work_hi i
    · exact W.work_pa _
  · rcases Circ.decoder_frame _ _ _ g hg v hv with ⟨i, rfl⟩ | ⟨a, rfl⟩
    · exact W.work_lo i
    · exact W.work_ind a
  · simp only [Gate.wires, List.mem_cons, List.not_mem_nil, or_false] at hv
    rcases hv with rfl | rfl | rfl
    · exact W.work_ind _
    · exact W.work_dst _
    · exact W.work_pb _

lemma frame_preXorComp (W : XorLk.Wires ι L ah al K) : Circ.Frame (preXorComp W) W.Work := by
  intro g hg
  simp only [preXorComp, List.mem_append] at hg
  rcases hg with hg | hg
  · exact W.frame_hReg_dst g hg
  · exact frame_prepRComp W g hg

lemma frame_postXorComp (W : XorLk.Wires ι L ah al K) : Circ.Frame (postXorComp W) W.Work := by
  intro g hg
  simp only [postXorComp, List.mem_append, List.mem_reverse] at hg
  rcases hg with hg | hg
  · exact frame_prepRComp W g hg
  · exact W.frame_hReg_dst g hg

theorem xorLkDesc_elem {Lr Lc Lin : ℕ} (W : XorLk.Wires ι (Lr + Lc + Lin) ah al K)
    {gExt ec Wext acc c c₀}
    (hw : Prop21.ExtReadWires gExt (Prop21.labColReg W.lab) ec Wext acc (Prop21.wordDst c c₀)) (f) :
    (xorLkDesc W gExt ec Wext acc c c₀ f).circ.Elem := by
  rw [xorLkDesc_circ]
  exact (Circ.elem_ofList (preXorComp_elem W)).seq
    ((elem_feedWith W.res_ne_port
        fun s => Prop21.extCorr_elem W.port hw (lkQC f) s).seq
      (Circ.elem_ofList (postXorComp_elem W)))

theorem listFn_prepRComp (W : XorLk.Wires ι L ah al K) (z : Bits ι) (hz : W.Clean z) :
    (∀ h, Circ.listFn (prepRComp W) z (paHiC W h) = decide (z ∘ W.hi = h)) ∧
    (∀ t : Fin (LeafCall.wd ah al K), ¬ t.val < 2 ^ ah →
      Circ.listFn (prepRComp W) z (W.pa t) = false) ∧
    (∀ p, Circ.listFn (prepRComp W) z (pbLoC W p) =
      (decide (z ∘ W.lo = p.1) && z (W.dst p.2))) ∧
    (∀ t : Fin (LeafCall.wd ah al K), ¬ t.val < 2 ^ al * K →
      Circ.listFn (prepRComp W) z (W.pb t) = false) ∧
    (∀ v, (∀ t, W.pa t ≠ v) → (∀ t, W.pb t ≠ v) → (∀ β, W.ind β ≠ v) →
      Circ.listFn (prepRComp W) z v = z v) := by
  obtain ⟨hpa, hpb, hind⟩ := hz
  obtain ⟨h1a, h1b⟩ := Circ.listFn_decoder ah W.hi (paHiC W) (paHiC_inj W)
    (fun i a => W.ne_of (by simp)) z (fun a => hpa _)
  set z₁ := Circ.listFn (Circ.decoder ah W.hi (paHiC W)) z with hz₁
  have off1 : ∀ v, (∀ a, paHiC W a ≠ v) → z₁ v = z v := h1b
  have z₁_ind : ∀ β, z₁ (W.ind β) = false := fun β => by
    rw [off1 (W.ind β) (fun a => W.ne_of (by simp)), hind]
  have z₁_lo : z₁ ∘ W.lo = z ∘ W.lo :=
    funext fun i => off1 (W.lo i) (fun a => W.ne_of (by simp))
  obtain ⟨h2a, h2b⟩ := Circ.listFn_decoder al W.lo W.ind W.ind_inj
    (fun i a => W.ne_of (by simp)) z₁ z₁_ind
  set z₂ := Circ.listFn (Circ.decoder al W.lo W.ind) z₁ with hz₂
  have off2 : ∀ v, (∀ β, W.ind β ≠ v) → z₂ v = z₁ v := h2b
  have hcp := Circ.listFn_flatMap_disjoint (XorLk.Wires.copyIdx al K)
    (XorLk.Wires.nodup_copyIdx al K)
    (fun p => [Gate.toffoli (W.ind p.1) (W.dst p.2) (pbLoC W p)])
    (fun p v => v = pbLoC W p) (fun v => (∃ β, W.ind β = v) ∨ ∃ k, W.dst k = v)
    (fun p _ g hg v hv => by
      simp only [List.mem_singleton] at hg; subst hg
      simp only [Gate.wires, List.mem_cons, List.not_mem_nil, or_false] at hv
      rcases hv with rfl | rfl | rfl
      · exact Or.inr (Or.inl ⟨_, rfl⟩)
      · exact Or.inr (Or.inr ⟨_, rfl⟩)
      · exact Or.inl rfl)
    (fun p _ g hg v hv => by
      simp only [List.mem_singleton] at hg; subst hg
      simp only [Gate.targets, List.mem_singleton] at hv
      exact hv)
    (fun p _ q _ hpq v hp hq => hpq (pbLoC_inj W (hp.symm.trans hq)))
    (fun p _ v hp hS => by
      subst hp
      rcases hS with ⟨β, hβ⟩ | ⟨k, hk⟩
      · exact W.ne_of (a := .inr (.inr (.inr (.inr (.inr (.inr (.inl β)))))))
          (b := .inr (.inr (.inr (.inr (.inr (.inl _)))))) (by simp) hβ
      · exact W.ne_of (a := .inr (.inr (.inr (.inl k))))
          (b := .inr (.inr (.inr (.inr (.inr (.inl _)))))) (by simp) hk)
    z₂
  have hR : Circ.listFn (prepRComp W) z =
      Circ.listFn ((XorLk.Wires.copyIdx al K).flatMap
        fun p => [Gate.toffoli (W.ind p.1) (W.dst p.2) (pbLoC W p)]) z₂ := by
    simp only [prepRComp, decHiComp, XorLk.Wires.decLo, copiesComp, Circ.listFn_append,
      Function.comp_apply, hz₁, hz₂]
  rw [hR]
  have off3 : ∀ v, (∀ p, pbLoC W p ≠ v) →
      Circ.listFn ((XorLk.Wires.copyIdx al K).flatMap
        fun p => [Gate.toffoli (W.ind p.1) (W.dst p.2) (pbLoC W p)]) z₂ v = z₂ v :=
    fun v hv => hcp.2 v fun p _ h => hv p h.symm
  refine ⟨fun h => ?_, fun t ht => ?_, fun p => ?_, fun t ht => ?_, fun v hpa' hpb' hind' => ?_⟩
  · rw [off3 (paHiC W h) (fun p => W.ne_of (by simp)),
      off2 (paHiC W h) (fun β => W.ne_of (by simp)), h1a]
  · have hne : ∀ a, paHiC W a ≠ W.pa t := fun a h => by
      have := congrArg Fin.val (W.pa_inj h)
      simp only [LeafCall.hiIx_val] at this
      exact ht (this ▸ Fin.isLt _)
    rw [off3 (W.pa t) (fun p => W.ne_of (by simp)), off2 (W.pa t) (fun β => W.ne_of (by simp)),
      off1 (W.pa t) hne, hpa]
  · rw [hcp.1 p (XorLk.Wires.mem_copyIdx p) (pbLoC W p) rfl]
    have h1 : W.ind p.1 ≠ pbLoC W p := W.ne_of (by simp)
    have h2 : W.dst p.2 ≠ pbLoC W p := W.ne_of (by simp)
    simp only [Circ.listFn_cons, Circ.listFn_nil, Function.comp_apply, id, Gate.fn,
      tofFun, h1, h2, false_or, if_false, Function.update_self]
    rw [off2 (pbLoC W p) (fun β => W.ne_of (by simp)),
      off1 (pbLoC W p) (fun a => W.ne_of (by simp)), h2a,
      off2 (W.dst p.2) (fun β => W.ne_of (by simp)),
      off1 (W.dst p.2) (fun a => W.ne_of (by simp)), z₁_lo]
    have h0 : z (pbLoC W p) = false := hpb _
    rw [h0]; simp
  · have hne : ∀ p, pbLoC W p ≠ W.pb t := fun p h => by
      have := congrArg Fin.val (W.pb_inj h)
      simp only [LeafCall.loIx_val] at this
      exact ht (this ▸ Fin.isLt _)
    rw [off3 (W.pb t) hne, off2 (W.pb t) (fun β => W.ne_of (by simp)),
      off1 (W.pb t) (fun a => W.ne_of (by simp)), hpb]
  · rw [off3 v (fun p h => hpb' _ h), off2 v hind', off1 v (fun a h => hpa' _ h)]

theorem phase_prepRComp (W : XorLk.Wires ι L ah al K)
    (f : Bits (Fin L) → Bits (Fin ah) → Bits (Fin al) → Bits (Fin K))
    (z : Bits ι) (hz : W.Clean z) :
    zquad (lkQC f (z ∘ W.lab)) (Circ.listFn (prepRComp W) z ∘ W.port) =
      zdot (z ∘ W.dst) (f (z ∘ W.lab) (z ∘ W.hi) (z ∘ W.lo)) := by
  obtain ⟨hA, -, hC, hD, hE⟩ := listFn_prepRComp W z hz
  set z₃ := Circ.listFn (prepRComp W) z with hz₃
  set x := z ∘ W.lab with hx
  set i₀ := z ∘ W.hi with hi₀
  set j₀ := z ∘ W.lo with hj₀
  rw [lkQC, Parity.zquad_blockQ,
    show (z₃ ∘ W.port) ∘ Fin.castAdd (LeafCall.wd ah al K) = z₃ ∘ W.pa from funext fun t => by
      simp only [Function.comp_apply, XorLk.Wires.port, Fin.append_left],
    show (z₃ ∘ W.port) ∘ Fin.natAdd (LeafCall.wd ah al K) = z₃ ∘ W.pb from funext fun t => by
      simp only [Function.comp_apply, XorLk.Wires.port, Fin.append_right],
    LeafCall.zbil_eq_zdot_mvBits]
  have hinj : Function.Injective (LeafCall.loIx ah al K) := fun a b h =>
    Fin.ext (by simpa using congrArg Fin.val h)
  have hcols : zdot (z₃ ∘ W.pb) (mvBits (lkFC f x)ᵀ (z₃ ∘ W.pa)) =
      ∑ j : Fin (2 ^ al * K), bv (z₃ (W.pb (LeafCall.loIx ah al K j))) *
        bv (mvBits (lkFC f x)ᵀ (z₃ ∘ W.pa) (LeafCall.loIx ah al K j)) := by
    unfold zdot
    calc ∑ c, bv ((z₃ ∘ W.pb) c) * bv (mvBits (lkFC f x)ᵀ (z₃ ∘ W.pa) c)
        = ∑ c ∈ Finset.univ.map ⟨LeafCall.loIx ah al K, hinj⟩,
            bv ((z₃ ∘ W.pb) c) * bv (mvBits (lkFC f x)ᵀ (z₃ ∘ W.pa) c) := by
          symm
          apply Finset.sum_subset (Finset.subset_univ _)
          intro c _ hc
          have : ¬ c.val < 2 ^ al * K := fun h =>
            hc (Finset.mem_map.2 ⟨⟨c, h⟩, Finset.mem_univ _, Fin.ext rfl⟩)
          simp [hD c this, bv]
      _ = _ := by rw [Finset.sum_map]; rfl
  rw [hcols]
  have hcol : ∀ j : Fin (2 ^ al * K),
      bv (z₃ (W.pb (LeafCall.loIx ah al K j))) *
        bv (mvBits (lkFC f x)ᵀ (z₃ ∘ W.pa) (LeafCall.loIx ah al K j)) =
      bv (decide (j₀ = (eOutC al K j).1) && z (W.dst (eOutC al K j).2)) *
        bv (f x i₀ (eOutC al K j).1 (eOutC al K j).2) := by
    intro j
    rw [← pbLoC_eq W j, hC, lkFC, mvBits_tableMatFComp_loIx]
    have hpa : ∀ ie : Fin (2 ^ ah),
        (z₃ ∘ W.pa) (LeafCall.hiIx ah al K ie) = decide (i₀ = Prop21.bitsEquivFin ah ie) := by
      intro ie
      simp only [Function.comp_apply]
      rw [← paHiC_eq W ie, hA]
    simp_rw [hpa]
    rw [sum_tf_onehot_comp (XorLk.Wires.tabZ f x) i₀ _ _, XorLk.Wires.tabZ,
      LeafCall.decide_bv_eq_one]
  simp_rw [hcol]
  rw [(eOutC al K).sum_comp
      (fun p => bv (decide (j₀ = p.1) && z (W.dst p.2)) * bv (f x i₀ p.1 p.2)),
    Fintype.sum_prod_type, Finset.sum_eq_single j₀]
  · unfold zdot
    apply Finset.sum_congr rfl
    intro k _; simp
  · intro β _ hβ
    apply Finset.sum_eq_zero
    intro k _
    rw [decide_eq_false (Ne.symm hβ)]; simp [bv]
  · simp

theorem post_selQ_pre_comp (W : XorLk.Wires ι L ah al K)
    (f : Bits (Fin L) → Bits (Fin ah) → Bits (Fin al) → Bits (Fin K))
    {Kc : Type*} (Y : Matrix (Bits ι) Kc ℂ) (hY : ∀ z k, Y z k ≠ 0 → W.Clean z) :
    Circ.listOp (postXorComp W) *
        (selQ W.lab W.port (lkQC f) * (Circ.listOp (preXorComp W) * Y)) =
      W.xorOp f * Y := by
  have hcl : ∀ z k, (Circ.listOp (Circ.hReg W.dst) * Y) z k ≠ 0 → W.Clean z :=
    Parity.supp_listOp_mul (Parity.frame_hReg W.dst) W.indep_clean hY
  have hR_lab : ∀ z, W.Clean z → Circ.listFn (prepRComp W) z ∘ W.lab = z ∘ W.lab := fun z hz =>
    funext fun i => (listFn_prepRComp W z hz).2.2.2.2 _
      (fun t => W.ne_of (by simp)) (fun t => W.ne_of (by simp)) (fun β => W.ne_of (by simp))
  have hconj : Circ.listOp (prepRComp W).reverse * selQ W.lab W.port (lkQC f) *
      Circ.listOp (prepRComp W) * (Circ.listOp (Circ.hReg W.dst) * Y) =
      mono id (fun z => sgn (zdot (z ∘ W.dst) (f (z ∘ W.lab) (z ∘ W.hi) (z ∘ W.lo)))) *
        (Circ.listOp (Circ.hReg W.dst) * Y) := by
    dsimp only [selQ]
    rw [Parity.listOp_conj_mono_id (prepRComp_classical W)]
    refine Circ.mono_id_mul_congr _ fun z k hz => ?_
    have hz' := hcl z k hz
    rw [hR_lab z hz', phase_prepRComp W f z hz']
  have hm : ∀ z v,
      f (regSet W.dst v z ∘ W.lab) (regSet W.dst v z ∘ W.hi) (regSet W.dst v z ∘ W.lo) =
      f (z ∘ W.lab) (z ∘ W.hi) (z ∘ W.lo) := by
    intro z v
    have h1 : regSet W.dst v z ∘ W.lab = z ∘ W.lab :=
      funext fun i => regSet_apply_of_not_mem _ _ _ fun ⟨k, hk⟩ => W.ne_of (by simp) hk
    have h2 : regSet W.dst v z ∘ W.hi = z ∘ W.hi :=
      funext fun i => regSet_apply_of_not_mem _ _ _ fun ⟨k, hk⟩ => W.ne_of (by simp) hk
    have h3 : regSet W.dst v z ∘ W.lo = z ∘ W.lo :=
      funext fun i => regSet_apply_of_not_mem _ _ _ fun ⟨k, hk⟩ => W.ne_of (by simp) hk
    rw [h1, h2, h3]
  unfold postXorComp preXorComp
  simp only [Circ.listOp_append]
  calc Circ.listOp (Circ.hReg W.dst) * Circ.listOp (prepRComp W).reverse *
        (selQ W.lab W.port (lkQC f) *
          (Circ.listOp (prepRComp W) * Circ.listOp (Circ.hReg W.dst) * Y))
      = Circ.listOp (Circ.hReg W.dst) *
          (Circ.listOp (prepRComp W).reverse * selQ W.lab W.port (lkQC f) *
            Circ.listOp (prepRComp W) * (Circ.listOp (Circ.hReg W.dst) * Y)) := by
          simp only [Matrix.mul_assoc]
    _ = Circ.listOp (Circ.hReg W.dst) *
          (mono id (fun z => sgn (zdot (z ∘ W.dst) (f (z ∘ W.lab) (z ∘ W.hi) (z ∘ W.lo)))) *
            (Circ.listOp (Circ.hReg W.dst) * Y)) := by rw [hconj]
    _ = (Circ.listOp (Circ.hReg W.dst) *
          mono id (fun z => sgn (zdot (z ∘ W.dst) (f (z ∘ W.lab) (z ∘ W.hi) (z ∘ W.lo)))) *
          Circ.listOp (Circ.hReg W.dst)) * Y := by simp only [Matrix.mul_assoc]
    _ = W.xorOp f * Y := by
          rw [XorLk.hReg_conj_mask W.dst_inj
            (fun z => f (z ∘ W.lab) (z ∘ W.hi) (z ∘ W.lo)) hm]
          rfl

/-- **Records of `xorLkDesc`**: consumes one `lkQC f` pending state on `W.res` and applies
`W.xorOp f` with exact weights `teleWeights (wd ah al K)`. -/
theorem records_xorLkDesc {Lr Lc Lin : ℕ} (W : XorLk.Wires ι (Lr + Lc + Lin) ah al K)
    {gExt ec Wext acc c c₀}
    (hw : Prop21.ExtReadWires gExt (Prop21.labColReg W.lab) ec Wext acc (Prop21.wordDst c c₀))
    (hc : ∀ i j, c i ≠ W.port j) (hc₀ : ∀ j, c₀ ≠ W.port j)
    (f : Bits (Fin (Lr + Lc + Lin)) → Bits (Fin ah) → Bits (Fin al) → Bits (Fin K))
    {P : Bits ι → Prop}
    (hP_ext : ∀ z, P z → Prop21.GoodExt W.lab gExt ec Wext acc c c₀ z)
    (hP_work : Parity.Indep W.Work P)
    {Kc : Type*} [Fintype Kc] [DecidableEq Kc]
    {E : Matrix (Bits ι) Kc ℂ}
    (hE : ∀ z k, E z k ≠ 0 → z ∘ W.res = bzero ∧ W.Clean z ∧ P z) :
    RecordsAre (xorLkDesc W gExt ec Wext acc c c₀ f).circ
      (selQ W.lab W.res (lkQC f) * Circ.listOp (Circ.hReg W.res) * E)
      (W.xorOp f * E) (1 : Matrix Kc Kc ℂ) (teleWeights (LeafCall.wd ah al K)) := by
  have hcorr : CorrValid (Prop21.extCorr gExt W.lab ec Wext acc c c₀ W.port (lkQC f))
      W.lab W.port (lkQC f) P := fun s =>
    let ⟨θ, h1, h2⟩ := Prop21.extRead_corrValid hw hc hc₀ (lkQC f) s
    ⟨θ, h1, fun z hz => h2 z (hP_ext z hz)⟩
  have hpre_pend : Circ.listOp (preXorComp W) *
      (selQ W.lab W.res (lkQC f) * Circ.listOp (Circ.hReg W.res) * E) =
      selQ W.lab W.res (lkQC f) * Circ.listOp (Circ.hReg W.res) *
        (Circ.listOp (preXorComp W) * E) := by
    have hS : Circ.listOp (preXorComp W) * selQ W.lab W.res (lkQC f) =
        selQ W.lab W.res (lkQC f) * Circ.listOp (preXorComp W) := by
      refine (Parity.mono_id_comm_listOp (frame_preXorComp W) ?_).symm
      intro z z' hz
      have h1 : z ∘ W.lab = z' ∘ W.lab := funext fun i => hz _ (W.not_work_lab i)
      have h2 : z ∘ W.res = z' ∘ W.res := funext fun k => hz _ (W.not_work_res k)
      simp only [h1, h2]
    have hH : Circ.listOp (preXorComp W) * Circ.listOp (Circ.hReg W.res) =
        Circ.listOp (Circ.hReg W.res) * Circ.listOp (preXorComp W) :=
      Parity.listOp_comm_of_disjoint (frame_preXorComp W) (Parity.frame_hReg W.res)
        (fun v hv ⟨k, hk⟩ => W.not_work_res k (hk ▸ hv))
    calc Circ.listOp (preXorComp W) * (selQ W.lab W.res (lkQC f) * Circ.listOp (Circ.hReg W.res) * E)
        = (Circ.listOp (preXorComp W) * selQ W.lab W.res (lkQC f)) *
            Circ.listOp (Circ.hReg W.res) * E := by simp only [Matrix.mul_assoc]
      _ = selQ W.lab W.res (lkQC f) * (Circ.listOp (preXorComp W) *
            Circ.listOp (Circ.hReg W.res)) * E := by rw [hS]; simp only [Matrix.mul_assoc]
      _ = selQ W.lab W.res (lkQC f) * Circ.listOp (Circ.hReg W.res) *
            (Circ.listOp (preXorComp W) * E) := by rw [hH]; simp only [Matrix.mul_assoc]
  have hY : ∀ z k, (Circ.listOp (preXorComp W) * E) z k ≠ 0 → z ∘ W.res = bzero ∧ P z := by
    refine Parity.supp_listOp_mul (frame_preXorComp W) ?_
      (fun z k h => ⟨(hE z k h).1, (hE z k h).2.2⟩)
    intro z z' hz
    have h1 : z ∘ W.res = z' ∘ W.res := funext fun k => hz _ (W.not_work_res k)
    show (z ∘ W.res = bzero ∧ P z) = (z' ∘ W.res = bzero ∧ P z')
    rw [h1, hP_work z z' hz]
  have hfeed := RecordsAre.feedWith W.feedWires (lkQC f) hcorr hY
  have hpost := Parity.RecordsAre.seq_ofList (gs := postXorComp W) hfeed
  rw [xorLkDesc_circ]
  refine RecordsAre.ofList_seq ?_
  rw [hpre_pend]
  refine hpost.congr_out ?_
  rw [Matrix.mul_one, Matrix.mul_one]
  exact post_selQ_pre_comp W f E (fun z k h => (hE z k h).2.1)

/-- **Unused pending states survive `W.xorOp f` with `lkQC`**. -/
lemma xorOp_comm_pending_comp (W : XorLk.Wires ι L ah al K)
    (f : Bits (Fin L) → Bits (Fin ah) → Bits (Fin al) → Bits (Fin K))
    {n L' : ℕ} {lab' : Fin L' → ι} {r' : Fin n → ι}
    (Q' : Bits (Fin L') → Matrix (Fin n) (Fin n) (ZMod 2))
    (hl' : ∀ i, ¬W.Work (lab' i)) (hrw : ∀ k, ¬W.Work (r' k)) (hrl : ∀ k i, r' k ≠ W.lab i)
    {Kc : Type*} (Y : Matrix (Bits ι) Kc ℂ) (hY : ∀ z k, Y z k ≠ 0 → W.Clean z) :
    W.xorOp f * (selQ lab' r' Q' * Circ.listOp (Circ.hReg r') * Y) =
      selQ lab' r' Q' * Circ.listOp (Circ.hReg r') * (W.xorOp f * Y) :=
  W.xorOp_comm_pending f Q' hl' hrw hrl Y hY

/-- **Exact resource bounds of `xorLkDesc`** (directly elementary, no `Circ.legal` 3× blowup). -/
theorem counts_xorLkDesc {Lr Lc Lin : ℕ} (hK : 1 ≤ K)
    (W : XorLk.Wires ι (Lr + Lc + Lin) ah al K) (gExt ec Wext acc c c₀ f) (T B : ℕ)
    (hT : ∀ s, ((Prop21.extCorr gExt W.lab ec Wext acc c c₀ W.port (lkQC f) s).map Gate.tof).sum ≤ T)
    (hB : ∀ s, (Prop21.extCorr gExt W.lab ec Wext acc c c₀ W.port (lkQC f) s).length ≤ B) :
    (xorLkDesc W gExt ec Wext acc c c₀ f).circ.tofCount ≤ 6 * LeafCall.wd ah al K + T ∧
      (xorLkDesc W gExt ec Wext acc c c₀ f).circ.opCount ≤ 18 * LeafCall.wd ah al K + B := by
  have hlen_cp : (copiesComp W).length = 2 ^ al * K := by
    simp only [copiesComp, List.length_flatMap, List.length_singleton, List.map_const',
      List.sum_replicate, XorLk.length_copyIdx, smul_eq_mul, mul_one]
  have htof_cp : ((copiesComp W).map Gate.tof).sum = 2 ^ al * K := by
    have : (copiesComp W).map Gate.tof = List.replicate (copiesComp W).length 1 := by
      rw [List.eq_replicate_iff]
      refine ⟨by simp, fun n hn => ?_⟩
      simp only [List.mem_map, copiesComp, List.mem_flatMap, List.mem_singleton] at hn
      obtain ⟨g, ⟨p, -, rfl⟩, rfl⟩ := hn
      rfl
    rw [this, List.sum_replicate, smul_eq_mul, mul_one, hlen_cp]
  have hlenR : (prepRComp W).length = (2 ^ (ah + 1) - 1) + (2 ^ (al + 1) - 1) + 2 ^ al * K := by
    simp only [prepRComp, decHiComp, XorLk.Wires.decLo, List.length_append, XorLk.length_decoder,
      hlen_cp]
  have htofR : ((prepRComp W).map Gate.tof).sum = (2 ^ ah - 1) + (2 ^ al - 1) + 2 ^ al * K := by
    simp only [prepRComp, decHiComp, XorLk.Wires.decLo, List.map_append, List.sum_append,
      XorLk.tof_decoder, htof_cp]
  have hft := tofCount_feedWith_le W.res W.port _ T hT
  have hfo := opCount_feedWith_le W.res W.port _ B hB
  have hh : 2 ^ ah ≤ LeafCall.wd ah al K := le_max_left _ _
  have hl : 2 ^ al * K ≤ LeafCall.wd ah al K := le_max_right _ _
  have hμ : 2 ^ al ≤ 2 ^ al * K := Nat.le_mul_of_pos_right _ hK
  have hk : K ≤ 2 ^ al * K := Nat.le_mul_of_pos_left _ (Nat.two_pow_pos al)
  have e1 : 2 ^ (ah + 1) = 2 * 2 ^ ah := by rw [pow_succ]; ring
  have e2 : 2 ^ (al + 1) = 2 * 2 ^ al := by rw [pow_succ]; ring
  rw [xorLkDesc_circ]
  simp only [Circ.tofCount_seq, Circ.tofCount_ofList, Circ.opCount_seq, Circ.opCount_ofList]
  have ht1 : ((preXorComp W).map Gate.tof).sum = (2 ^ ah - 1) + (2 ^ al - 1) + 2 ^ al * K := by
    simp only [preXorComp, List.map_append, List.sum_append, XorLk.tof_hReg, htofR, zero_add]
  have ht2 : ((postXorComp W).map Gate.tof).sum = (2 ^ ah - 1) + (2 ^ al - 1) + 2 ^ al * K := by
    simp only [postXorComp, List.map_append, List.sum_append, XorLk.tof_hReg, List.map_reverse,
      List.sum_reverse, htofR, add_zero]
  have ho1 : (preXorComp W).length = K + ((2 ^ (ah + 1) - 1) + (2 ^ (al + 1) - 1) + 2 ^ al * K) := by
    simp only [preXorComp, List.length_append, XorLk.length_hReg, hlenR]
  have ho2 : (postXorComp W).length = K + ((2 ^ (ah + 1) - 1) + (2 ^ (al + 1) - 1) + 2 ^ al * K) := by
    simp only [postXorComp, List.length_append, List.length_reverse, XorLk.length_hReg, hlenR]
    omega
  constructor <;> omega

end XorLkProofs

end XorLkComp

/-! ### Part 6.3: Computable leaf tables (`leafMatComp`), scratch layout (`eLeafSlotScrC`), and `leafSlotCallDesc` -/

section LeafSlotDesc

/-- Computable reduced cell address reconstructed from `(hi, lo)` via `eLeafAddrC`. -/
def altOfLeafAddrC {q : ℕ} (hq : 4095 ≤ q)
    (hi : Bits (Fin (ahKC q))) (lo : Bits (Fin (alKC q))) :
    Node.AltG (Round.hcL q 0) (Round.jcL q 0) :=
  (fun w => Sum.elim hi lo (eLeafAddrC hq (.inl w)),
   fun u => Sum.elim hi lo (eLeafAddrC hq (.inr u)))

lemma altOfLeafAddrC_comp {q : ℕ} (hq : 4095 ≤ q) {ι : Type*}
    (p r : Prog.FW (Round.hcL q 0) (Round.jcL q 0) → ι) (z : Bits ι) :
    altOfLeafAddrC hq
        (fun i => z (Sum.elim p (fun u => r (.inr u)) ((eLeafAddrC hq).symm (.inl i))))
        (fun j => z (Sum.elim p (fun u => r (.inr u)) ((eLeafAddrC hq).symm (.inr j)))) =
      Node.altG (z ∘ p) (z ∘ r) := by
  have helim : ∀ y : Fin (ahKC q) ⊕ Fin (alKC q),
      Sum.elim
        (fun i => z (Sum.elim p (fun u => r (.inr u)) ((eLeafAddrC hq).symm (.inl i))))
        (fun j => z (Sum.elim p (fun u => r (.inr u)) ((eLeafAddrC hq).symm (.inr j)))) y =
      z (Sum.elim p (fun u => r (.inr u)) ((eLeafAddrC hq).symm y)) := by
    rintro (i | j) <;> rfl
  refine Prod.ext (funext fun w => ?_) (funext fun u => ?_)
  · simp only [altOfLeafAddrC, helim, Equiv.symm_apply_apply, Sum.elim_inl]; rfl
  · simp only [altOfLeafAddrC, helim, Equiv.symm_apply_apply, Sum.elim_inr]; rfl

/-- Pure computable reduced-address leaf string table for a height-1 description and colour `c`
using `CompileV3.encBLC` directly. -/
def leafTableOfDescC {q : ℕ} (hq : 4095 ≤ q)
    (desc : Round.FDesc (polyWalshFamC q) 1) (c : Fin (Round.hcL q 0) → Bool)
    (hi : Bits (Fin (ahKC q))) (lo : Bits (Fin (alKC q))) : Bits (Fin (Round.KL q)) :=
  Node.altsG (fun p r => desc.2 (encBLC hq 0 p, encBLC hq 0 r)) c (altOfLeafAddrC hq hi lo)

/-- Pure computable extended-label leaf string table. -/
def leafTableC {q : ℕ} (hq : 4095 ≤ q) {Lr Lc Lin : ℕ}
    (P : Bits (Fin Lr) → Bits (Fin Lc) → Bits (Fin Lin) → Round.FDesc (polyWalshFamC q) 1)
    (cA : Bool → Fin (Round.hcL q 0) → Bool)
    (u : Bits (Fin (Lr + Lc + (Lin + 1))))
    (hi : Bits (Fin (ahKC q))) (lo : Bits (Fin (alKC q))) : Bits (Fin (Round.KL q)) :=
  leafTableOfDescC hq (P (Prop21.labR u) (Prop21.labC u) (Fin.init (Prop21.labIn u)))
    (cA (Prop21.labIn u (Fin.last Lin))) hi lo

/-- Pure computable padded `wLeafC q × wLeafC q` leaf lookup matrix using `tableMatFComp` and
`CompileV3.encBLC`. -/
def leafMatComp {q : ℕ} (hq : 4095 ≤ q)
    (desc : Round.FDesc (polyWalshFamC q) 1) (c : Fin (Round.hcL q 0) → Bool) :
    Matrix (Fin (wLeafC q)) (Fin (wLeafC q)) (ZMod 2) :=
  tableMatFComp fun hi lo k => bv (leafTableOfDescC hq desc c hi lo k)

lemma lkQC_leafTableC_eq_blockQ {q : ℕ} (hq : 4095 ≤ q) {Lr Lc Lin : ℕ}
    (P : Bits (Fin Lr) → Bits (Fin Lc) → Bits (Fin Lin) → Round.FDesc (polyWalshFamC q) 1)
    (cA : Bool → Fin (Round.hcL q 0) → Bool)
    (u : Bits (Fin (Lr + Lc + (Lin + 1)))) :
    lkQC (leafTableC hq P cA) u =
      Parity.blockQ
        (leafMatComp hq (P (Prop21.labR u) (Prop21.labC u) (Fin.init (Prop21.labIn u)))
          (cA (Prop21.labIn u (Fin.last Lin)))) :=
  rfl

/-- Computable `extCorr` scratch type for one leaf slot call. -/
abbrev LeafExtScrC (q Lc : ℕ) : Type :=
  Bits (Fin Lc) ⊕
    (Bits (Fin Lc) × Fin (wLeafC q + wLeafC q + 1)) ⊕
      Unit ⊕ Fin (wLeafC q + wLeafC q) ⊕ Unit

/-- Computable shared scratch type for one leaf slot call (using `tLC q`, `wLeafC q`, `alKC q`). -/
abbrev LeafSlotScrC (q Lc : ℕ) : Type :=
  Fin 2 ⊕ Fin (Round.KL q) ⊕ Fin (tLC q) ⊕
    Fin (wLeafC q) ⊕ Fin (wLeafC q) ⊕ Bits (Fin (alKC q)) ⊕ LeafExtScrC q Lc

/-- Exact computable scratch width of `LeafExtScrC q Lc`. -/
def leafExtScrNC (q Lc : ℕ) : ℕ :=
  2 ^ Lc + (2 ^ Lc * (wLeafC q + wLeafC q + 1) + (1 + ((wLeafC q + wLeafC q) + 1)))

/-- Exact computable scratch width of `LeafSlotScrC q Lc`. -/
def leafSlotScrNC (q Lc : ℕ) : ℕ :=
  2 + (Round.KL q + (tLC q + (wLeafC q + (wLeafC q + (2 ^ alKC q + leafExtScrNC q Lc)))))

/-- Canonical computable linear equivalence `LeafExtScrC q Lc ≃ Fin (leafExtScrNC q Lc)`. -/
def eLeafExtScrC (q Lc : ℕ) : LeafExtScrC q Lc ≃ Fin (leafExtScrNC q Lc) :=
  let e1 : Bits (Fin Lc) ≃ Fin (2 ^ Lc) := (Prop21.bitsEquivFin Lc).symm
  let e2 : Bits (Fin Lc) × Fin (wLeafC q + wLeafC q + 1) ≃ Fin (2 ^ Lc * (wLeafC q + wLeafC q + 1)) :=
    (Equiv.prodCongr e1 (Equiv.refl _)).trans finProdFinEquiv
  let e45 : Fin (wLeafC q + wLeafC q) ⊕ Unit ≃ Fin ((wLeafC q + wLeafC q) + 1) :=
    (Equiv.sumCongr (Equiv.refl _) unitEquivFinOneC).trans finSumFinEquiv
  let e345 : Unit ⊕ (Fin (wLeafC q + wLeafC q) ⊕ Unit) ≃ Fin (1 + ((wLeafC q + wLeafC q) + 1)) :=
    (Equiv.sumCongr unitEquivFinOneC e45).trans finSumFinEquiv
  let e2345 := (Equiv.sumCongr e2 e345).trans finSumFinEquiv
  (Equiv.sumCongr e1 e2345).trans finSumFinEquiv

/-- Canonical computable linear equivalence `LeafSlotScrC q Lc ≃ Fin (leafSlotScrNC q Lc)`. -/
def eLeafSlotScrC (q Lc : ℕ) : LeafSlotScrC q Lc ≃ Fin (leafSlotScrNC q Lc) :=
  let eAl : Bits (Fin (alKC q)) ≃ Fin (2 ^ alKC q) := (Prop21.bitsEquivFin (alKC q)).symm
  let e67 := (Equiv.sumCongr eAl (eLeafExtScrC q Lc)).trans finSumFinEquiv
  let e567 := (Equiv.sumCongr (Equiv.refl (Fin (wLeafC q))) e67).trans finSumFinEquiv
  let e4567 := (Equiv.sumCongr (Equiv.refl (Fin (wLeafC q))) e567).trans finSumFinEquiv
  let e34567 := (Equiv.sumCongr (Equiv.refl (Fin (tLC q))) e4567).trans finSumFinEquiv
  let e234567 := (Equiv.sumCongr (Equiv.refl (Fin (Round.KL q))) e34567).trans finSumFinEquiv
  (Equiv.sumCongr (Equiv.refl (Fin 2)) e234567).trans finSumFinEquiv

lemma leafSlotScrNC_eq_card {q : ℕ} (hq : 4095 ≤ q) (Lc : ℕ) :
    leafSlotScrNC q Lc = Fintype.card (Prop21.LeafSlotScr hq Lc) := by
  rw [Prop21.card_LeafSlotScr hq Lc]
  unfold leafSlotScrNC leafExtScrNC
  rw [tLC_eq q, wLeafC_eq_wLeaf hq, alKC_eq_alK hq]
  omega

/-- Computable wire placement for one height-1 leaf slot call inside ambient `ι`. -/
structure LeafCallWiresC (q : ℕ) (hq : 4095 ≤ q) (Lr Lc Lin : ℕ)
    {ColAnc : Type} {ι : Type}
    (W : ColWiresC ι (Round.hcL q 0) (Round.jcL q 0) (wnCardC q 0)
      (WW4C q 0) (Prog.DW (Depth.bexp q) (Round.hcL q 0) (Round.jcL q 0) 0) ColAnc) where
  labAdj : Fin (Lr + Lc + (Lin + 1)) → ι
  gAdj   : Bits (Fin Lr) × Bits (Fin (Lin + 1)) → ι
  res0   : Fin (wLeafC q + wLeafC q) → ι
  res1   : Fin (wLeafC q + wLeafC q) → ι
  scr    : LeafSlotScrC q Lc → ι
  labAdj_last : labAdj (Fin.last (Lr + Lc + Lin)) = W.adj
  labAdj_inj  : Function.Injective labAdj
  gAdj_inj    : Function.Injective gAdj
  res0_inj    : Function.Injective res0
  res1_inj    : Function.Injective res1
  scr_inj     : Function.Injective scr
  labAdj_ne_nod : ∀ i v, labAdj i ≠ W.nod v
  labAdj_ne_anc : ∀ i a, labAdj i ≠ W.anc a
  gAdj_ne_e : ∀ p x, gAdj p ≠ W.e x
  res0_ne_e : ∀ k x, res0 k ≠ W.e x
  res1_ne_e : ∀ k x, res1 k ≠ W.e x
  scr_ne_e  : ∀ s x, scr s ≠ W.e x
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

namespace LeafCallWiresC

variable {q : ℕ} {hq : 4095 ≤ q} {Lr Lc Lin : ℕ} {ColAnc ι : Type}
variable {W : ColWiresC ι (Round.hcL q 0) (Round.jcL q 0) (wnCardC q 0)
  (WW4C q 0) (Prog.DW (Depth.bexp q) (Round.hcL q 0) (Round.jcL q 0) 0) ColAnc}
variable (lw : LeafCallWiresC q hq Lr Lc Lin W)

def modeμ (i : Fin 2) : ι := lw.scr (.inl i)
def progK (k : Fin (Round.KL q)) : ι := lw.scr (.inr (.inl k))
def tmpL (τ : Fin (tLC q)) : ι := lw.scr (.inr (.inr (.inl τ)))
def paW (t : Fin (wLeafC q)) : ι := lw.scr (.inr (.inr (.inr (.inl t))))
def pbW (t : Fin (wLeafC q)) : ι := lw.scr (.inr (.inr (.inr (.inr (.inl t)))))
def indW (β : Bits (Fin (alKC q))) : ι := lw.scr (.inr (.inr (.inr (.inr (.inr (.inl β))))))
def ecW (c : Bits (Fin Lc)) : ι := lw.scr (.inr (.inr (.inr (.inr (.inr (.inr (.inl c)))))))
def workW (p : Bits (Fin Lc) × Fin (wLeafC q + wLeafC q + 1)) : ι :=
  lw.scr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl p))))))))
def accW : ι := lw.scr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl ())))))))))
def corrCW (k : Fin (wLeafC q + wLeafC q)) : ι :=
  lw.scr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl k))))))))))
def corrC0W : ι :=
  lw.scr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr ()))))))))))

def leafRedAddrC (_lw : LeafCallWiresC q hq Lr Lc Lin W) :
    Prog.FW (Round.hcL q 0) (Round.jcL q 0) ⊕ Fin (Round.jcL q 0) → ι :=
  Sum.elim W.p (fun u => W.r (.inr u))

def hiW (lw : LeafCallWiresC q hq Lr Lc Lin W) (i : Fin (ahKC q)) : ι :=
  lw.leafRedAddrC ((eLeafAddrC hq).symm (.inl i))
def loW (lw : LeafCallWiresC q hq Lr Lc Lin W) (j : Fin (alKC q)) : ι :=
  lw.leafRedAddrC ((eLeafAddrC hq).symm (.inr j))

lemma leafRedAddrC_inj (lw : LeafCallWiresC q hq Lr Lc Lin W) :
    Function.Injective lw.leafRedAddrC := by
  rintro (a | a) (b | b) hab
  · have := W.inj hab; simp_all [leafRedAddrC, ColWiresC.p, ColWiresC.nod]
  · exact absurd hab (W.ne_of (by simp))
  · exact absurd hab (W.ne_of (by simp))
  · have := W.inj hab; simp_all [leafRedAddrC, ColWiresC.r, ColWiresC.nod]

private def lkWireBucket {q : ℕ} (hq : 4095 ≤ q) {Lr Lc Lin : ℕ}
    (x : Fin (Lr + Lc + (Lin + 1)) ⊕ Fin (ahKC q) ⊕ Fin (alKC q) ⊕ Fin (Round.KL q) ⊕
      Fin (wLeafC q) ⊕ Fin (wLeafC q) ⊕ Bits (Fin (alKC q)) ⊕
      Fin (wLeafC q + wLeafC q)) :
    (Fin (Lr + Lc + (Lin + 1))) ⊕
    (Prog.FW (Round.hcL q 0) (Round.jcL q 0) ⊕ Fin (Round.jcL q 0)) ⊕
    LeafSlotScrC q Lc ⊕
    Fin (wLeafC q + wLeafC q) :=
  match x with
  | .inl i => .inl i
  | .inr (.inl i) => .inr (.inl ((eLeafAddrC hq).symm (.inl i)))
  | .inr (.inr (.inl j)) => .inr (.inl ((eLeafAddrC hq).symm (.inr j)))
  | .inr (.inr (.inr (.inl k))) => .inr (.inr (.inl (.inr (.inl k))))
  | .inr (.inr (.inr (.inr (.inl t)))) => .inr (.inr (.inl (.inr (.inr (.inr (.inl t))))))
  | .inr (.inr (.inr (.inr (.inr (.inl t))))) => .inr (.inr (.inl (.inr (.inr (.inr (.inr (.inl t)))))))
  | .inr (.inr (.inr (.inr (.inr (.inr (.inl β)))))) =>
      .inr (.inr (.inl (.inr (.inr (.inr (.inr (.inr (.inl β))))))))
  | .inr (.inr (.inr (.inr (.inr (.inr (.inr k)))))) => .inr (.inr (.inr k))

private lemma lkWireBucket_inj {q : ℕ} (hq : 4095 ≤ q) {Lr Lc Lin : ℕ} :
    Function.Injective (lkWireBucket hq (Lr := Lr) (Lc := Lc) (Lin := Lin)) := by
  intro x y h
  rcases x with i | i | j | k | t | t | β | k <;>
    rcases y with i' | i' | j' | k' | t' | t' | β' | k' <;>
    simp only [lkWireBucket, reduceCtorEq, Sum.inl.injEq, Sum.inr.injEq] at h
  · rw [h]
  · have := (eLeafAddrC hq).symm.injective h; simp at this; rw [this]
  · have := (eLeafAddrC hq).symm.injective h; simp at this
  · have := (eLeafAddrC hq).symm.injective h; simp at this
  · have := (eLeafAddrC hq).symm.injective h; simp at this; rw [this]
  · rw [h]
  · rw [h]
  · rw [h]
  · rw [h]
  · rw [h]

/-- Direct `XorLk.Wires` inside ambient `ι` for lookup `b ∈ {false, true}`. -/
def lkWiresC (b : Bool) :
    XorLk.Wires ι (Lr + Lc + (Lin + 1)) (ahKC q) (alKC q) (Round.KL q) where
  e
    | .inl i => lw.labAdj i
    | .inr (.inl i) => lw.hiW i
    | .inr (.inr (.inl j)) => lw.loW j
    | .inr (.inr (.inr (.inl k))) => lw.progK k
    | .inr (.inr (.inr (.inr (.inl t)))) => lw.paW t
    | .inr (.inr (.inr (.inr (.inr (.inl t))))) => lw.pbW t
    | .inr (.inr (.inr (.inr (.inr (.inr (.inl β)))))) => lw.indW β
    | .inr (.inr (.inr (.inr (.inr (.inr (.inr k)))))) => if b then lw.res1 k else lw.res0 k
  inj := by
    let g : (Fin (Lr + Lc + (Lin + 1))) ⊕
        (Prog.FW (Round.hcL q 0) (Round.jcL q 0) ⊕ Fin (Round.jcL q 0)) ⊕
        LeafSlotScrC q Lc ⊕ Fin (wLeafC q + wLeafC q) → ι
      | .inl i => lw.labAdj i
      | .inr (.inl x) => lw.leafRedAddrC x
      | .inr (.inr (.inl s)) => lw.scr s
      | .inr (.inr (.inr k)) => if b then lw.res1 k else lw.res0 k
    have hg : Function.Injective g := by
      rintro (a | a | a | a) (c | c | c | c) h <;> dsimp only [g] at h
      · exact congrArg Sum.inl (lw.labAdj_inj h)
      · exfalso; rcases c with u | u <;> exact lw.labAdj_ne_nod a _ h
      · exact absurd h (lw.labAdj_ne_scr a c)
      · exfalso; cases b; exact lw.labAdj_ne_res0 a c h; exact lw.labAdj_ne_res1 a c h
      · exfalso; rcases a with u | u <;> exact lw.labAdj_ne_nod c _ h.symm
      · exact congrArg (Sum.inr ∘ Sum.inl) (lw.leafRedAddrC_inj h)
      · exfalso; rcases a with u | u <;> exact lw.scr_ne_e c _ h.symm
      · exfalso; cases b <;> rcases a with u | u
        · exact lw.res0_ne_e c _ h.symm
        · exact lw.res0_ne_e c _ h.symm
        · exact lw.res1_ne_e c _ h.symm
        · exact lw.res1_ne_e c _ h.symm
      · exact absurd h.symm (lw.labAdj_ne_scr c a)
      · exfalso; rcases c with u | u <;> exact lw.scr_ne_e a _ h
      · exact congrArg (Sum.inr ∘ Sum.inr ∘ Sum.inl) (lw.scr_inj h)
      · exfalso; cases b; exact lw.res0_ne_scr c a h.symm; exact lw.res1_ne_scr c a h.symm
      · exfalso; cases b; exact lw.labAdj_ne_res0 c a h.symm; exact lw.labAdj_ne_res1 c a h.symm
      · exfalso; cases b <;> rcases c with u | u
        · exact lw.res0_ne_e a _ h
        · exact lw.res0_ne_e a _ h
        · exact lw.res1_ne_e a _ h
        · exact lw.res1_ne_e a _ h
      · exfalso; cases b; exact lw.res0_ne_scr a c h; exact lw.res1_ne_scr a c h
      · cases b
        · exact congrArg (Sum.inr ∘ Sum.inr ∘ Sum.inr) (lw.res0_inj h)
        · exact congrArg (Sum.inr ∘ Sum.inr ∘ Sum.inr) (lw.res1_inj h)
    intro x y hxy
    have hcomp : ∀ u : Fin (Lr + Lc + (Lin + 1)) ⊕ Fin (ahKC q) ⊕ Fin (alKC q) ⊕ Fin (Round.KL q) ⊕
        Fin (wLeafC q) ⊕ Fin (wLeafC q) ⊕ Bits (Fin (alKC q)) ⊕ Fin (wLeafC q + wLeafC q),
        (match u with
          | .inl i => lw.labAdj i
          | .inr (.inl i) => lw.hiW i
          | .inr (.inr (.inl j)) => lw.loW j
          | .inr (.inr (.inr (.inl k))) => lw.progK k
          | .inr (.inr (.inr (.inr (.inl t)))) => lw.paW t
          | .inr (.inr (.inr (.inr (.inr (.inl t))))) => lw.pbW t
          | .inr (.inr (.inr (.inr (.inr (.inr (.inl β)))))) => lw.indW β
          | .inr (.inr (.inr (.inr (.inr (.inr (.inr k)))))) => if b then lw.res1 k else lw.res0 k) =
        g (lkWireBucket hq u) := by
      intro u; rcases u with i | i | j | k | t | t | β | k <;> rfl
    exact lkWireBucket_inj hq (hg ((hcomp x).symm.trans (hxy.trans (hcomp y))))

/-- Persistent wire placement for the leaf interpreter `Micro.PL` inside ambient `ι`. -/
def leafPersMap : Micro.PL (Depth.bexp q) (gridExpC q) (Round.KL q) → ι
  | .inl i => lw.modeμ i
  | .inr (.inl k) => lw.progK k
  | .inr (.inr q0) => W.qCh q0

/-- Full wire placement for `leafGatesBComp` inside ambient `ι`. -/
def leafInterpMap : Micro.PL (Depth.bexp q) (gridExpC q) (Round.KL q) ⊕ Fin (tLC q) → ι
  | .inl p => lw.leafPersMap p
  | .inr τ => lw.tmpL τ

lemma leafInterpMap_inj : Function.Injective lw.leafInterpMap := by
  have hqCh_inj : Function.Injective W.qCh := by
    rintro (a | a) (b | b) hab <;> have := W.inj hab <;>
      simp_all [ColWiresC.qCh, ColWiresC.cw, ColWiresC.cd, ColWiresC.nod]
  have hqCh_ne_scr : ∀ x s, W.qCh x ≠ lw.scr s := fun x s h => by
    rcases x with w | d <;> exact lw.scr_ne_e s _ h.symm
  rintro ((a | (a | a)) | a) ((b | (b | b)) | b) h <;>
    simp only [leafInterpMap, leafPersMap] at h
  all_goals first
    | (have := lw.scr_inj h; simp_all [modeμ, progK, tmpL])
    | (exact congrArg (fun x => Sum.inl (Sum.inr (Sum.inr x))) (hqCh_inj h))
    | (exact absurd h (hqCh_ne_scr _ _))
    | (exact absurd h.symm (hqCh_ne_scr _ _))

/-- Pure computable placed elementary gate list for the leaf interpreter. -/
def leafInterpGatesC : List (Gate ι) :=
  (leafGatesBComp (Depth.bexp q) (gridExpC q) (Round.KL q)).map (Gate.map lw.leafInterpMap)

/-- Pure computable `CircuitDesc` for one reduced-address leaf slot call (mirroring
`Prop21.leafSlotCall`, directly elementary without `Circ.legal`). -/
def leafSlotCallDesc [DecidableEq ι]
    (P : Bits (Fin Lr) → Bits (Fin Lc) → Bits (Fin Lin) → Round.FDesc (polyWalshFamC q) 1)
    (cA : Bool → Fin (Round.hcL q 0) → Bool) : CircuitDesc ι :=
  let B := Prop21.leafModeBridge W.chAdj W.chEn lw.modeμ
  let f := leafTableC hq P cA
  .seq (.gates B)
    (.seq (xorLkDesc (lw.lkWiresC false) lw.gAdj lw.ecW lw.workW lw.accW lw.corrCW lw.corrC0W f)
      (.seq (.gates lw.leafInterpGatesC)
        (.seq (xorLkDesc (lw.lkWiresC true) lw.gAdj lw.ecW lw.workW lw.accW lw.corrCW lw.corrC0W f)
          (.gates B.reverse))))

lemma leafSlotCallDesc_noCrossDep [DecidableEq ι]
    (P : Bits (Fin Lr) → Bits (Fin Lc) → Bits (Fin Lin) → Round.FDesc (polyWalshFamC q) 1)
    (cA : Bool → Fin (Round.hcL q 0) → Bool) :
    (lw.leafSlotCallDesc P cA).NoCrossDep := by
  simp [leafSlotCallDesc, CircuitDesc.NoCrossDep, xorLkDesc_noCrossDep]

lemma leafSlotCallDesc_circ [DecidableEq ι]
    (P : Bits (Fin Lr) → Bits (Fin Lc) → Bits (Fin Lin) → Round.FDesc (polyWalshFamC q) 1)
    (cA : Bool → Fin (Round.hcL q 0) → Bool) :
    (lw.leafSlotCallDesc P cA).circ =
      (Circ.ofList (Prop21.leafModeBridge W.chAdj W.chEn lw.modeμ)).seq
        ((xorLkDesc (lw.lkWiresC false) lw.gAdj lw.ecW lw.workW lw.accW lw.corrCW lw.corrC0W
            (leafTableC hq P cA)).circ.seq
          ((Circ.ofList lw.leafInterpGatesC).seq
            ((xorLkDesc (lw.lkWiresC true) lw.gAdj lw.ecW lw.workW lw.accW lw.corrCW lw.corrC0W
                (leafTableC hq P cA)).circ.seq
              (Circ.ofList (Prop21.leafModeBridge W.chAdj W.chEn lw.modeμ).reverse)))) := by
  unfold leafSlotCallDesc
  rw [CircuitDesc.circ_seq _ _ (by simp [CircuitDesc.NoCrossDep, xorLkDesc_noCrossDep]),
    CircuitDesc.circ_seq _ _ (by simp [CircuitDesc.NoCrossDep, xorLkDesc_noCrossDep]),
    CircuitDesc.circ_seq _ _ (by simp [CircuitDesc.NoCrossDep, xorLkDesc_noCrossDep]),
    CircuitDesc.circ_seq _ _ (by simp [CircuitDesc.NoCrossDep]),
    CircuitDesc.circ_gates, CircuitDesc.circ_gates, CircuitDesc.circ_gates]

lemma extReadWiresC :
    Prop21.ExtReadWires lw.gAdj (Prop21.labColReg lw.labAdj) lw.ecW lw.workW lw.accW
      (Prop21.wordDst lw.corrCW lw.corrC0W) where
  hec := fun a b h => by have := lw.scr_inj h; simp_all [ecW]
  hW := fun a b h => by have := lw.scr_inj h; simp_all [workW]
  hdst := fun a b => by
    refine Fin.cases ?_ (fun a' => ?_) a <;> refine Fin.cases ?_ (fun b' => ?_) b <;> intro h
    · rfl
    · have := lw.scr_inj h; simp [Prop21.wordDst, corrCW, corrC0W] at this
    · have := lw.scr_inj h; simp [Prop21.wordDst, corrCW, corrC0W] at this
    · have := lw.scr_inj h; simp only [Prop21.wordDst, Fin.cons_succ, corrCW, Sum.inr.injEq,
        Sum.inl.injEq] at this; exact congrArg Fin.succ this
  hlc_ec := fun i c => lw.labAdj_ne_scr _ _
  hg_ec := fun p c => lw.gAdj_ne_scr p _
  hg_W := fun p q => lw.gAdj_ne_scr p _
  hg_acc := fun p => lw.gAdj_ne_scr p _
  hg_dst := fun p k => by
    refine Fin.cases ?_ (fun _ => ?_) k <;> exact lw.gAdj_ne_scr p _
  hlc_dst := fun i k => by
    refine Fin.cases ?_ (fun _ => ?_) k <;> exact lw.labAdj_ne_scr _ _
  hec_W := fun c q h => by have := lw.scr_inj h; simp [ecW, workW] at this
  hec_acc := fun c h => by have := lw.scr_inj h; simp [ecW, accW] at this
  hec_dst := fun c k => by
    refine Fin.cases (fun h => ?_) (fun _ h => ?_) k <;>
      · have := lw.scr_inj h; simp [Prop21.wordDst, ecW, corrCW, corrC0W] at this
  hW_acc := fun q h => by have := lw.scr_inj h; simp [workW, accW] at this
  hW_dst := fun q k => by
    refine Fin.cases (fun h => ?_) (fun _ h => ?_) k <;>
      · have := lw.scr_inj h; simp [Prop21.wordDst, workW, corrCW, corrC0W] at this
  hacc_dst := fun k => by
    refine Fin.cases (fun h => ?_) (fun _ h => ?_) k <;>
      · have := lw.scr_inj h; simp [Prop21.wordDst, accW, corrCW, corrC0W] at this

lemma modeWiresC : Prop21.LeafModeWires W.chAdj W.chEn lw.modeμ where
  adj_ne_en := W.ne_of (by simp)
  adj_ne_m0 := fun h => lw.scr_ne_e _ _ h.symm
  adj_ne_m1 := fun h => lw.scr_ne_e _ _ h.symm
  en_ne_m0 := fun h => lw.scr_ne_e _ _ h.symm
  en_ne_m1 := fun h => lw.scr_ne_e _ _ h.symm
  m0_ne_m1 := fun h => by have := lw.scr_inj h; simp [modeμ] at this

/-- Admissibility predicate for `leafSlotCallDesc`. -/
def Adm (z : Bits ι) : Prop :=
  (∀ r a, z (lw.gAdj (r, a)) =
    decide (Prop21.labR (z ∘ lw.labAdj) = r ∧ Prop21.labIn (z ∘ lw.labAdj) = a)) ∧
  (∀ k, z (lw.res0 k) = false) ∧
  (∀ k, z (lw.res1 k) = false) ∧
  (∀ s, z (lw.scr s) = false)

/-- Child leaf operator family decoded from `P` via `CompileV3.encBLC` and `decUCC hq 0`. -/
noncomputable def leafChildUC
    (P : Bits (Fin Lr) → Bits (Fin Lc) → Bits (Fin Lin) → Round.FDesc (polyWalshFamC q) 1) :
    Bits ι → Bits (Prog.FW (Round.hcL q 0) (Round.jcL q 0)) →
      Bits (Prog.FW (Round.hcL q 0) (Round.jcL q 0)) →
      Op (WW4C q 0 ⊕ Prog.DW (Depth.bexp q) (Round.hcL q 0) (Round.jcL q 0) 0) :=
  fun z p r =>
    decUCC hq 0
      ((P (Prop21.labR (z ∘ lw.labAdj)) (Prop21.labC (z ∘ lw.labAdj))
        (Fin.init (Prop21.labIn (z ∘ lw.labAdj)))).2 (encBLC hq 0 p, encBLC hq 0 r))

/-- Pending phase-state product consumed by `leafSlotCallDesc` (using `lkQC`). -/
noncomputable def leafSlotPendC [Fintype ι] [DecidableEq ι]
    (P : Bits (Fin Lr) → Bits (Fin Lc) → Bits (Fin Lin) → Round.FDesc (polyWalshFamC q) 1)
    (cA : Bool → Fin (Round.hcL q 0) → Bool) : Op ι :=
  (selQ lw.labAdj lw.res0 (lkQC (leafTableC hq P cA)) * Circ.listOp (Circ.hReg lw.res0)) *
  (selQ lw.labAdj lw.res1 (lkQC (leafTableC hq P cA)) * Circ.listOp (Circ.hReg lw.res1))

/-- **Elementarity and exact resource counts of `leafSlotCallDesc`** (matching
`Prop21.counts_leafSlotCall`). -/
theorem counts_leafSlotCallDesc [Fintype ι] [DecidableEq ι]
    (P : Bits (Fin Lr) → Bits (Fin Lc) → Bits (Fin Lin) → Round.FDesc (polyWalshFamC q) 1)
    (cA : Bool → Fin (Round.hcL q 0) → Bool) :
    (lw.leafSlotCallDesc P cA).circ.Elem ∧
      (lw.leafSlotCallDesc P cA).circ.tofCount ≤
        (12 * Prop21.wLeaf hq + Prop21.leafInterpG q + 4) +
          (8 * Prop21.wLeaf hq + 12) * 2 ^ Lc ∧
      ((lw.leafSlotCallDesc P cA).circ.opCount : ℝ) ≤
        ((108 * Prop21.wLeaf hq + 3 * Prop21.leafInterpG q + 6 : ℕ) : ℝ) +
          ((834 * (2 * Prop21.wLeaf hq + 1) : ℕ) : ℝ) * (2 : ℝ) ^ Lc +
          ((1152 * (2 * Prop21.wLeaf hq + 1) : ℕ) : ℝ) *
            (((2 : ℝ) ^ Lr * (2 : ℝ) ^ Lc) / Real.logb 2 (2 + (2 : ℝ) ^ Lc) *
              (2 : ℝ) ^ Lin) := by
  let T : ℕ := 2 * (2 ^ Lc * (wLeafC q + wLeafC q + 1) + 2 * 2 ^ Lc)
  let B : ℕ := Nat.floor (Prop21.leafExtCorrLenR hq Lr Lc Lin)
  have hwEq : wLeafC q = Prop21.wLeaf hq := wLeafC_eq_wLeaf hq
  have hgeEq : gridExpC q = Round.gridExp q := gridExpC_eq q
  have hT : ∀ b s, ((Prop21.extCorr lw.gAdj (lw.lkWiresC b).lab lw.ecW lw.workW lw.accW lw.corrCW
      lw.corrC0W (lw.lkWiresC b).port (lkQC (leafTableC hq P cA)) s).map Gate.tof).sum ≤ T :=
    fun b s => Prop21.tof_extCorr_le ..
  have hB : ∀ b s, (Prop21.extCorr lw.gAdj (lw.lkWiresC b).lab lw.ecW lw.workW lw.accW lw.corrCW
      lw.corrC0W (lw.lkWiresC b).port (lkQC (leafTableC hq P cA)) s).length ≤ B := fun b s => by
    apply Nat.le_floor
    have h := Prop21.length_extCorr_le lw.gAdj (lw.lkWiresC b).lab lw.ecW lw.workW lw.accW
      lw.corrCW lw.corrC0W (lw.lkWiresC b).port (lkQC (leafTableC hq P cA)) s
    simpa only [Prop21.leafExtCorrLenR, hwEq] using h
  have hc0 := counts_xorLkDesc (Round.one_le_KL q) (lw.lkWiresC false)
    lw.gAdj lw.ecW lw.workW lw.accW lw.corrCW lw.corrC0W (leafTableC hq P cA) T B (hT false) (hB false)
  have hc1 := counts_xorLkDesc (Round.one_le_KL q) (lw.lkWiresC true)
    lw.gAdj lw.ecW lw.workW lw.accW lw.corrCW lw.corrC0W (leafTableC hq P cA) T B (hT true) (hB true)
  obtain ⟨hLt, hLo, -⟩ := counts_leafGatesBComp (Depth.bexp q) (gridExpC q) (Round.KL q)
  have hBelem := Prop21.leafModeBridge_elem lw.modeWiresC
  have hIelem : ∀ g ∈ lw.leafInterpGatesC, g.Elem := fun g hg => by
    simp only [leafInterpGatesC, List.mem_map] at hg
    obtain ⟨g₀, hg₀, rfl⟩ := hg
    exact (elem_leafGatesBComp _ _ _ g₀ hg₀).map lw.leafInterpMap_inj
  have hIt : (lw.leafInterpGatesC.map Gate.tof).sum ≤ Prop21.leafInterpG q := by
    unfold leafInterpGatesC
    rw [List.map_map]
    have e : Gate.tof ∘ Gate.map lw.leafInterpMap = Gate.tof := funext fun g => Gate.tof_map _ g
    rw [e]
    refine hLt.trans_eq ?_
    simp only [Prop21.leafInterpG, hgeEq]
  have hIo : lw.leafInterpGatesC.length ≤ 3 * Prop21.leafInterpG q := by
    unfold leafInterpGatesC
    rw [List.length_map]
    refine hLo.trans_eq ?_
    simp only [Prop21.leafInterpG, hgeEq]
  refine ⟨?_, ?_, ?_⟩
  · rw [lw.leafSlotCallDesc_circ]
    have h0 := Circ.elem_ofList hBelem
    have h1 := xorLkDesc_elem (lw.lkWiresC false) lw.extReadWiresC (leafTableC hq P cA)
    have h2 := Circ.elem_ofList hIelem
    have h3 := xorLkDesc_elem (lw.lkWiresC true) lw.extReadWiresC (leafTableC hq P cA)
    have h4 := Circ.elem_ofList (Prop21.elem_reverse hBelem)
    generalize Circ.ofList (Prop21.leafModeBridge W.chAdj W.chEn lw.modeμ) = c0 at h0 ⊢
    generalize (xorLkDesc (lw.lkWiresC false) lw.gAdj lw.ecW lw.workW lw.accW lw.corrCW lw.corrC0W
      (leafTableC hq P cA)).circ = c1 at h1 ⊢
    generalize Circ.ofList lw.leafInterpGatesC = c2 at h2 ⊢
    generalize (xorLkDesc (lw.lkWiresC true) lw.gAdj lw.ecW lw.workW lw.accW lw.corrCW lw.corrC0W
      (leafTableC hq P cA)).circ = c3 at h3 ⊢
    generalize Circ.ofList (Prop21.leafModeBridge W.chAdj W.chEn lw.modeμ).reverse = c4 at h4 ⊢
    exact h0.seq (h1.seq (h2.seq (h3.seq h4)))
  · rw [lw.leafSlotCallDesc_circ]
    simp only [Circ.tofCount_seq, Circ.tofCount_ofList, Prop21.tof_reverse,
      Prop21.tof_leafModeBridge]
    have hT_eq : 2 * (6 * Prop21.wLeaf hq + T) =
        12 * Prop21.wLeaf hq + (8 * Prop21.wLeaf hq + 12) * 2 ^ Lc := by
      dsimp only [T]; rw [hwEq]; ring
    have h0 := hc0.1; have h1 := hc1.1
    change _ ≤ 6 * wLeafC q + T at h0 h1
    rw [hwEq] at h0 h1
    omega
  · have hop_nat : (lw.leafSlotCallDesc P cA).circ.opCount ≤
        (108 * Prop21.wLeaf hq + 3 * Prop21.leafInterpG q + 6) + 6 * B := by
      rw [lw.leafSlotCallDesc_circ]
      simp only [Circ.opCount_seq, Circ.opCount_ofList, List.length_reverse,
        Prop21.length_leafModeBridge]
      have h0 := hc0.2; have h1 := hc1.2
      change _ ≤ 18 * wLeafC q + B at h0 h1
      rw [hwEq] at h0 h1
      omega
    have hopR : ((lw.leafSlotCallDesc P cA).circ.opCount : ℝ) ≤
        ((108 * Prop21.wLeaf hq + 3 * Prop21.leafInterpG q + 6 : ℕ) : ℝ) + 6 * (B : ℝ) := by
      exact_mod_cast hop_nat
    have hBR : (B : ℝ) ≤ Prop21.leafExtCorrLenR hq Lr Lc Lin :=
      Nat.floor_le (Prop21.leafExtCorrLenR_nonneg hq Lr Lc Lin)
    have hpow1 : (1 : ℝ) ≤ (2 : ℝ) ^ Lc := one_le_pow₀ (by norm_num)
    have h2Lin : (2 : ℝ) ^ (Lin + 1) = 2 * (2 : ℝ) ^ Lin := by rw [pow_succ]; ring
    have hw : ((Prop21.wLeaf hq + Prop21.wLeaf hq + 1 : ℕ) : ℝ) =
        2 * (Prop21.wLeaf hq : ℝ) + 1 := by push_cast; ring
    set X : ℝ := ((2 : ℝ) ^ Lr * (2 : ℝ) ^ Lc) / Real.logb 2 (2 + (2 : ℝ) ^ Lc) * (2 : ℝ) ^ Lin
    set Wv : ℝ := 2 * (Prop21.wLeaf hq : ℝ) + 1
    set C : ℝ := (2 : ℝ) ^ Lc
    have hW1 : (1 : ℝ) ≤ Wv := by
      have : (0 : ℝ) ≤ (Prop21.wLeaf hq : ℝ) := Nat.cast_nonneg _
      linarith
    have hCW : C ≤ Wv * C := le_mul_of_one_le_left (by positivity) hW1
    have hWC : Wv ≤ Wv * C := le_mul_of_one_le_right (by positivity) hpow1
    have h6B : 6 * Prop21.leafExtCorrLenR hq Lr Lc Lin ≤
        ((834 * (2 * Prop21.wLeaf hq + 1) : ℕ) : ℝ) * C +
        ((1152 * (2 * Prop21.wLeaf hq + 1) : ℕ) : ℝ) * X := by
      have hexp : 6 * Prop21.leafExtCorrLenR hq Lr Lc Lin =
          1152 * Wv * X + 696 * Wv * C + 120 * C + 18 * Wv := by
        unfold Prop21.leafExtCorrLenR
        rw [h2Lin, hw]
        dsimp only [X, Wv, C]
        ring
      have hrhs : ((834 * (2 * Prop21.wLeaf hq + 1) : ℕ) : ℝ) * C +
          ((1152 * (2 * Prop21.wLeaf hq + 1) : ℕ) : ℝ) * X =
          834 * Wv * C + 1152 * Wv * X := by
        dsimp only [Wv]; push_cast; ring
      rw [hexp, hrhs]; linarith
    linarith

/-- **Main `CallSpec` theorem for `leafSlotCallDesc`**: consumes `leafSlotPendC lw P cA` and
applies `Prop21.childSelOp` for `leafChildUC lw P` (`decUCC hq 0`) with exact weights
`teleWeights (wLeafC q + wLeafC q)`. -/
theorem leafSlotCallDesc_spec [Fintype ι] [DecidableEq ι] [Fintype ColAnc] [DecidableEq ColAnc]
    (hnW : wnCardC q 0 = Fintype.card (Prog.WN (Round.hcL q 0) (Round.jcL q 0) (WW4C q 0)))
    (P : Bits (Fin Lr) → Bits (Fin Lc) → Bits (Fin Lin) → Round.FDesc (polyWalshFamC q) 1)
    (cA : Bool → Fin (Round.hcL q 0) → Bool)
    {Kc : Type*} [Fintype Kc] [DecidableEq Kc] :
    Prop21.CallSpec (W.toColWires hnW) (lw.leafChildUC P) cA (lw.leafSlotPendC P cA) lw.Adm
      (teleWeights (wLeafC q + wLeafC q)) (lw.leafSlotCallDesc P cA).circ Kc := by
  let W' := W.toColWires hnW
  let B := Prop21.leafModeBridge W.chAdj W.chEn lw.modeμ
  let f := leafTableC hq P cA
  let W0 := lw.lkWiresC false
  let W1 := lw.lkWiresC true
  have hBcl := Prop21.leafModeBridge_classical W.chAdj W.chEn lw.modeμ
  have hBelem := Prop21.leafModeBridge_elem lw.modeWiresC
  have hElem := (lw.counts_leafSlotCallDesc P cA).1
  refine ⟨hElem, fun X hX => ?_⟩
  let Y : Matrix (Bits ι) Kc ℂ := Circ.listOp B * X
  -- Helper: `leafExtGood` predicate (does not read the work wires of either lookup).
  let Gext : Bits ι → Prop :=
    Prop21.GoodExt lw.labAdj lw.gAdj lw.ecW lw.workW lw.accW lw.corrCW lw.corrC0W
  have hGext_work : ∀ b, Parity.Indep (lw.lkWiresC b).Work Gext := by
    intro b z z' hz
    have hnot_work : ∀ v, (∀ k, lw.progK k ≠ v) → (∀ t, lw.paW t ≠ v) → (∀ t, lw.pbW t ≠ v) →
        (∀ β, lw.indW β ≠ v) → (∀ x, lw.leafRedAddrC x ≠ v) → ¬(lw.lkWiresC b).Work v := by
      rintro v hp hpa hpb hind hred ⟨r, hr, rfl⟩
      rcases r with i | i | j | k | t | t | β | k
      · exact hr
      · exact hred _ rfl
      · exact hred _ rfl
      · exact hp k rfl
      · exact hpa t rfl
      · exact hpb t rfl
      · exact hind β rfl
      · exact hr
    have hred_ne_scr : ∀ x s, lw.leafRedAddrC x ≠ lw.scr s := fun x s h => by
      rcases x with a | a <;> exact lw.scr_ne_e s _ h.symm
    have hred_ne_gAdj : ∀ x p, lw.leafRedAddrC x ≠ lw.gAdj p := fun x p h => by
      rcases x with a | a <;> exact lw.gAdj_ne_e p _ h.symm
    have hlab : z ∘ lw.labAdj = z' ∘ lw.labAdj :=
      funext fun i => hz _ ((lw.lkWiresC b).not_work_lab i)
    have hg : ∀ p, z (lw.gAdj p) = z' (lw.gAdj p) := fun p => hz _ <|
      hnot_work _ (fun _ h => lw.gAdj_ne_scr p _ h.symm) (fun _ h => lw.gAdj_ne_scr p _ h.symm)
        (fun _ h => lw.gAdj_ne_scr p _ h.symm) (fun _ h => lw.gAdj_ne_scr p _ h.symm)
        (fun x => hred_ne_gAdj x p)
    have hscr_ext : ∀ s : LeafExtScrC q Lc,
        z (lw.scr (.inr (.inr (.inr (.inr (.inr (.inr s))))))) =
        z' (lw.scr (.inr (.inr (.inr (.inr (.inr (.inr s))))))) := fun s => hz _ <|
      hnot_work _ (fun _ h => by have := lw.scr_inj h; simp [progK] at this)
        (fun _ h => by have := lw.scr_inj h; simp [paW] at this)
        (fun _ h => by have := lw.scr_inj h; simp [pbW] at this)
        (fun _ h => by have := lw.scr_inj h; simp [indW] at this)
        (fun x => hred_ne_scr x _)
    simp only [Gext, Prop21.GoodExt, ecW, workW, accW, corrCW, corrC0W, hlab, hg, hscr_ext]
  have hhc : ∀ b i j, lw.corrCW i ≠ (lw.lkWiresC b).port j := fun b i j => by
    rcases (lw.lkWiresC b).port_cases j with ⟨t, ht⟩ | ⟨t, ht⟩ <;> rw [ht] <;> intro h
    · have := lw.scr_inj h; simp [corrCW, paW, XorLk.Wires.pa, lkWiresC] at this
    · have := lw.scr_inj h; simp [corrCW, pbW, XorLk.Wires.pb, lkWiresC] at this
  have hhc₀ : ∀ b j, lw.corrC0W ≠ (lw.lkWiresC b).port j := fun b j => by
    rcases (lw.lkWiresC b).port_cases j with ⟨t, ht⟩ | ⟨t, ht⟩ <;> rw [ht] <;> intro h
    · have := lw.scr_inj h; simp [corrC0W, paW, XorLk.Wires.pa, lkWiresC] at this
    · have := lw.scr_inj h; simp [corrC0W, pbW, XorLk.Wires.pb, lkWiresC] at this
  -- `Y = listOp B * X` has clean lookup/interpreter scratch and valid `Gext`.
  have hY : ∀ y k, Y y k ≠ 0 →
      (∀ j, y (lw.progK j) = false) ∧ (∀ τ, y (lw.tmpL τ) = false) ∧
      W0.Clean y ∧ y ∘ lw.res0 = bzero ∧ y ∘ lw.res1 = bzero ∧ Gext y := by
    intro y k hyk
    have hYeq : Y = mono (Circ.listFn B) (fun _ => 1) * X := by
      dsimp only [Y]; rw [Circ.listOp_classical B hBcl]
    rw [hYeq] at hyk
    obtain ⟨z, rfl, hzk⟩ := Colour.support_mono_mul hyk
    obtain ⟨hg, hr0, hr1, hscr⟩ := hX z k hzk
    have hoff : ∀ v, v ≠ lw.modeμ 0 → v ≠ lw.modeμ 1 → Circ.listFn B z v = z v :=
      fun v h0 h1 => Prop21.listFn_leafModeBridge_off z h0 h1
    have hlab : Circ.listFn B z ∘ lw.labAdj = z ∘ lw.labAdj :=
      funext fun i => hoff _ (lw.labAdj_ne_scr i (.inl 0)) (lw.labAdj_ne_scr i (.inl 1))
    have hscr_ne : ∀ s : LeafSlotScrC q Lc, s ≠ .inl 0 → s ≠ .inl 1 →
        Circ.listFn B z (lw.scr s) = false := fun s h0 h1 => by
      rw [hoff _ (fun h => h0 (lw.scr_inj h)) (fun h => h1 (lw.scr_inj h)), hscr s]
    refine ⟨fun j => hscr_ne (.inr (.inl j)) (by simp) (by simp),
      fun τ => hscr_ne (.inr (.inr (.inl τ))) (by simp) (by simp),
      ⟨fun t => hscr_ne (.inr (.inr (.inr (.inl t)))) (by simp) (by simp),
       fun t => hscr_ne (.inr (.inr (.inr (.inr (.inl t))))) (by simp) (by simp),
       fun β => hscr_ne (.inr (.inr (.inr (.inr (.inr (.inl β)))))) (by simp) (by simp)⟩,
      funext fun j => by
        show Circ.listFn B z (lw.res0 j) = false
        rw [hoff _ (lw.res0_ne_scr j (.inl 0)) (lw.res0_ne_scr j (.inl 1)), hr0 j],
      funext fun j => by
        show Circ.listFn B z (lw.res1 j) = false
        rw [hoff _ (lw.res1_ne_scr j (.inl 0)) (lw.res1_ne_scr j (.inl 1)), hr1 j],
      ⟨fun r a => by
          rw [hoff _ (lw.gAdj_ne_scr _ (.inl 0)) (lw.gAdj_ne_scr _ (.inl 1)), hlab]; exact hg r a,
       fun c => hscr_ne (.inr (.inr (.inr (.inr (.inr (.inr (.inl c))))))) (by simp) (by simp),
       fun p => hscr_ne (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl p)))))))) (by simp) (by simp),
       hscr_ne (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl ()))))))))) (by simp) (by simp),
       fun j => hscr_ne (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl j))))))))))
         (by simp) (by simp),
       hscr_ne (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr ()))))))))))
         (by simp) (by simp)⟩⟩
  -- Step 1: First XOR lookup on `res0` (with `res1` pending).
  set R0 : Op ι := selQ lw.labAdj lw.res0 (lkQC f) * Circ.listOp (Circ.hReg lw.res0)
  set R1 : Op ι := selQ lw.labAdj lw.res1 (lkQC f) * Circ.listOp (Circ.hReg lw.res1)
  have hres1_off : ∀ v, (∃ k, lw.res1 k = v) → ¬W0.Work v := by
    rintro v ⟨k, rfl⟩ ⟨r, hr, h⟩
    rcases r with i | i | j | j | t | t | β | j
    · exact hr
    · dsimp only [W0, lkWiresC, hiW] at h
      generalize (eLeafAddrC hq).symm (.inl i) = x at h
      rcases x with a | a <;> exact lw.res1_ne_e k _ h.symm
    · dsimp only [W0, lkWiresC, loW] at h
      generalize (eLeafAddrC hq).symm (.inr j) = x at h
      rcases x with a | a <;> exact lw.res1_ne_e k _ h.symm
    · exact lw.res1_ne_scr k _ h.symm
    · exact lw.res1_ne_scr k _ h.symm
    · exact lw.res1_ne_scr k _ h.symm
    · exact lw.res1_ne_scr k _ h.symm
    · exact hr
  have hs1 : ∀ y k, (R1 * Y) y k ≠ 0 → y ∘ W0.res = bzero ∧ W0.Clean y ∧ Gext y := by
    intro y k hyk
    rw [Matrix.mul_assoc] at hyk
    refine Parity.supp_mono_id_mul (Parity.supp_listOp_mul (Parity.frame_hReg lw.res1)
      (P := fun z => z ∘ W0.res = bzero ∧ W0.Clean z ∧ Gext z) ?_
      (fun z k h => ⟨(hY z k h).2.2.2.1, (hY z k h).2.2.1, (hY z k h).2.2.2.2.2⟩)) y k hyk
    intro z z' hz
    have hr0 : z ∘ W0.res = z' ∘ W0.res := funext fun j =>
      hz _ (by rintro ⟨i, hi⟩; exact lw.res0_ne_res1 j i hi.symm)
    have hcl : W0.Clean z = W0.Clean z' := by
      have hpa : ∀ t, z (W0.pa t) = z' (W0.pa t) := fun t =>
        hz _ (by rintro ⟨i, hi⟩; exact lw.res1_ne_scr i _ hi)
      have hpb : ∀ t, z (W0.pb t) = z' (W0.pb t) := fun t =>
        hz _ (by rintro ⟨i, hi⟩; exact lw.res1_ne_scr i _ hi)
      have hind : ∀ β, z (W0.ind β) = z' (W0.ind β) := fun β =>
        hz _ (by rintro ⟨i, hi⟩; exact lw.res1_ne_scr i _ hi)
      simp only [XorLk.Wires.Clean, hpa, hpb, hind]
    have hge : Gext z = Gext z' := by
      have hlab : z ∘ lw.labAdj = z' ∘ lw.labAdj := funext fun i =>
        hz _ (by rintro ⟨j, hj⟩; exact lw.labAdj_ne_res1 i j hj.symm)
      have hg : ∀ p, z (lw.gAdj p) = z' (lw.gAdj p) := fun p =>
        hz _ (by rintro ⟨j, hj⟩; exact lw.gAdj_ne_res1 p j hj.symm)
      have hs : ∀ s, z (lw.scr s) = z' (lw.scr s) := fun s =>
        hz _ (by rintro ⟨j, hj⟩; exact lw.res1_ne_scr j s hj)
      simp only [Gext, Prop21.GoodExt, ecW, workW, accW, corrCW, corrC0W, hlab, hg, hs]
    show (z ∘ W0.res = bzero ∧ W0.Clean z ∧ Gext z) =
      (z' ∘ W0.res = bzero ∧ W0.Clean z' ∧ Gext z')
    rw [hr0, hcl, hge]
  have h1 := records_xorLkDesc W0 lw.extReadWiresC (hhc false) (hhc₀ false) f
    (fun _ h => h) (hGext_work false) hs1
  have hcomm1 : W0.xorOp f * (R1 * Y) = R1 * (W0.xorOp f * Y) :=
    xorOp_comm_pending_comp W0 f (lkQC f) (fun i => W0.not_work_lab i)
      (fun k => hres1_off _ ⟨k, rfl⟩) (fun k i => (lw.labAdj_ne_res1 i k).symm) Y
      (fun z k h => (hY z k h).2.2.1)
  have h1' : RecordsAre (xorLkDesc W0 lw.gAdj lw.ecW lw.workW lw.accW lw.corrCW lw.corrC0W f).circ
      (selQ W0.lab W0.res (lkQC f) * Circ.listOp (Circ.hReg W0.res) * (R1 * Y))
      (R1 * (W0.xorOp f * Y)) (1 : Matrix Kc Kc ℂ)
      (teleWeights (LeafCall.wd (ahKC q) (alKC q) (Round.KL q))) :=
    h1.congr_out (by rw [Matrix.mul_one, Matrix.mul_one, hcomm1])
  -- Step 2: Leaf interpreter on `lw.leafInterpGatesC`, commuting the second resource operator.
  set U_int : Op ι := liftOp lw.leafPersMap
    (modeSelect (fun p => Micro.csemLB 7 (Depth.bexp q) (gridExpC q) (Round.KL q) p))
  have hXtmp : ∀ z k, (W0.xorOp f * Y) z k ≠ 0 → ∀ τ, z (lw.tmpL τ) = false := by
    refine W0.supp_xorOp_mul f ?_ (fun z k h => (hY z k h).2.1)
    intro z z' hz
    have htmp : ∀ τ, z (lw.tmpL τ) = z' (lw.tmpL τ) := fun τ =>
      hz _ (by rintro ⟨k, hk⟩; have := lw.scr_inj hk; simp [XorLk.Wires.dst, lkWiresC, progK, tmpL] at this)
    simp only [htmp]
  have hI_op : Circ.listOp lw.leafInterpGatesC * (W0.xorOp f * Y) = U_int * (W0.xorOp f * Y) := by
    unfold leafInterpGatesC
    rw [Circ.listOp_map lw.leafInterpMap_inj]
    exact SelLeaf.liftOp_mul_of_cleanEmb lw.leafInterpMap_inj
      (listOp_leafGatesBComp_mul (Depth.bexp q) (gridExpC q) (Round.KL q)) _ hXtmp
  have hI_fr : Circ.Frame lw.leafInterpGatesC (fun v => ∃ u, lw.leafInterpMap u = v) := by
    intro g hg v hv
    simp only [leafInterpGatesC, List.mem_map] at hg
    obtain ⟨g₀, -, rfl⟩ := hg
    rw [Gate.wires_map, List.mem_map] at hv
    obtain ⟨u, -, rfl⟩ := hv
    exact ⟨u, rfl⟩
  have hI_ne_lab : ∀ u i, lw.leafInterpMap u ≠ lw.labAdj i := by
    rintro ((a | (a | a)) | a) i h
    · exact lw.labAdj_ne_scr i _ h.symm
    · exact lw.labAdj_ne_scr i _ h.symm
    · rcases a with w | d <;> exact lw.labAdj_ne_nod i _ h.symm
    · exact lw.labAdj_ne_scr i _ h.symm
  have hI_ne_res1 : ∀ u k, lw.leafInterpMap u ≠ lw.res1 k := by
    rintro ((a | (a | a)) | a) k h
    · exact lw.res1_ne_scr k _ h.symm
    · exact lw.res1_ne_scr k _ h.symm
    · rcases a with w | d <;> exact lw.res1_ne_e k _ h.symm
    · exact lw.res1_ne_scr k _ h.symm
  have h2 : RecordsAre (Circ.ofList lw.leafInterpGatesC) (R1 * (W0.xorOp f * Y))
      (R1 * (U_int * (W0.xorOp f * Y))) (1 : Matrix Kc Kc ℂ) [1] := by
    have hcommI : Circ.listOp lw.leafInterpGatesC * R1 = R1 * Circ.listOp lw.leafInterpGatesC := by
      have hS : selQ lw.labAdj lw.res1 (lkQC f) * Circ.listOp lw.leafInterpGatesC =
          Circ.listOp lw.leafInterpGatesC * selQ lw.labAdj lw.res1 (lkQC f) := by
        refine Parity.mono_id_comm_listOp hI_fr ?_
        intro z z' hz
        have h1 : z ∘ lw.labAdj = z' ∘ lw.labAdj := funext fun i =>
          hz _ (by rintro ⟨u, hu⟩; exact hI_ne_lab u i hu)
        have h2 : z ∘ lw.res1 = z' ∘ lw.res1 := funext fun k =>
          hz _ (by rintro ⟨u, hu⟩; exact hI_ne_res1 u k hu)
        simp only [h1, h2]
      have hH : Circ.listOp lw.leafInterpGatesC * Circ.listOp (Circ.hReg lw.res1) =
          Circ.listOp (Circ.hReg lw.res1) * Circ.listOp lw.leafInterpGatesC :=
        Parity.listOp_comm_of_disjoint hI_fr (Parity.frame_hReg lw.res1)
          (fun v ⟨u, hu⟩ ⟨k, hk⟩ => hI_ne_res1 u k (hu.trans hk.symm))
      dsimp only [R1]
      calc Circ.listOp lw.leafInterpGatesC *
              (selQ lw.labAdj lw.res1 (lkQC f) * Circ.listOp (Circ.hReg lw.res1))
          = (selQ lw.labAdj lw.res1 (lkQC f) * Circ.listOp lw.leafInterpGatesC) *
              Circ.listOp (Circ.hReg lw.res1) := by rw [← Matrix.mul_assoc, hS]
        _ = selQ lw.labAdj lw.res1 (lkQC f) * Circ.listOp (Circ.hReg lw.res1) *
              Circ.listOp lw.leafInterpGatesC := by rw [Matrix.mul_assoc, hH, Matrix.mul_assoc]
    exact RecordsAre.ofList_iff.2 (by
      rw [Complex.ofReal_one, one_smul, Matrix.mul_one, ← Matrix.mul_assoc, hcommI,
        Matrix.mul_assoc, hI_op])
  -- Step 3: Second XOR lookup on `res1`.
  have hs3 : ∀ z k, (U_int * (W0.xorOp f * Y)) z k ≠ 0 →
      z ∘ W1.res = bzero ∧ W1.Clean z ∧ Gext z := by
    have hpers_ne : ∀ p v, lw.leafPersMap p = v →
        (∀ j, lw.res1 j ≠ v) ∧ (∀ t, lw.paW t ≠ v) ∧ (∀ t, lw.pbW t ≠ v) ∧
        (∀ β, lw.indW β ≠ v) ∧ (∀ i, lw.labAdj i ≠ v) ∧ (∀ q0, lw.gAdj q0 ≠ v) ∧
        (∀ s : LeafExtScrC q Lc, lw.scr (.inr (.inr (.inr (.inr (.inr (.inr s)))))) ≠ v) := by
      rintro (i | (k | q0)) _ rfl
      · refine ⟨fun j h => lw.res1_ne_scr j _ h, fun t h => by have := lw.scr_inj h; simp [paW, modeμ] at this,
          fun t h => by have := lw.scr_inj h; simp [pbW, modeμ] at this,
          fun β h => by have := lw.scr_inj h; simp [indW, modeμ] at this,
          fun i h => lw.labAdj_ne_scr i _ h, fun q0 h => lw.gAdj_ne_scr q0 _ h,
          fun s h => by have := lw.scr_inj h; simp [modeμ] at this⟩
      · refine ⟨fun j h => lw.res1_ne_scr j _ h, fun t h => by have := lw.scr_inj h; simp [paW, progK] at this,
          fun t h => by have := lw.scr_inj h; simp [pbW, progK] at this,
          fun β h => by have := lw.scr_inj h; simp [indW, progK] at this,
          fun i h => lw.labAdj_ne_scr i _ h, fun q0 h => lw.gAdj_ne_scr q0 _ h,
          fun s h => by have := lw.scr_inj h; simp [progK] at this⟩
      · refine ⟨fun j h => by rcases q0 with w | d <;> exact lw.res1_ne_e j _ h,
          fun t h => by rcases q0 with w | d <;> exact lw.scr_ne_e _ _ h,
          fun t h => by rcases q0 with w | d <;> exact lw.scr_ne_e _ _ h,
          fun β h => by rcases q0 with w | d <;> exact lw.scr_ne_e _ _ h,
          fun i h => by rcases q0 with w | d <;> exact lw.labAdj_ne_nod i _ h,
          fun p h => by rcases q0 with w | d <;> exact lw.gAdj_ne_e p _ h,
          fun s h => by rcases q0 with w | d <;> exact lw.scr_ne_e _ _ h⟩
    have hpers_inj : Function.Injective lw.leafPersMap :=
      lw.leafInterpMap_inj.comp Sum.inl_injective
    refine SelLeaf.supp_liftOp_mul hpers_inj _ ?_ ?_
    · intro z y hag hy
      have heq : ∀ v, (∀ p, lw.leafPersMap p ≠ v) → z v = y v := fun v hv =>
        hag v (by rintro ⟨p, hp⟩; exact hv p hp)
      refine ⟨funext fun j => by
          rw [Function.comp_apply, heq (W1.res j) (fun p hp => (hpers_ne p _ hp).1 j rfl)]
          exact congrFun hy.1 j,
        ⟨fun t => by rw [heq (W1.pa t) (fun p hp => (hpers_ne p _ hp).2.1 t rfl)]; exact hy.2.1.1 t,
         fun t => by rw [heq (W1.pb t) (fun p hp => (hpers_ne p _ hp).2.2.1 t rfl)]; exact hy.2.1.2.1 t,
         fun β => by rw [heq (W1.ind β) (fun p hp => (hpers_ne p _ hp).2.2.2.1 β rfl)]; exact hy.2.1.2.2 β⟩,
        ?_⟩
      have hlab : z ∘ lw.labAdj = y ∘ lw.labAdj := funext fun i =>
        heq _ (fun p hp => (hpers_ne p _ hp).2.2.2.2.1 i rfl)
      have hg : ∀ p, z (lw.gAdj p) = y (lw.gAdj p) := fun p =>
        heq _ (fun p' hp' => (hpers_ne p' _ hp').2.2.2.2.2.1 p rfl)
      have hs : ∀ s : LeafExtScrC q Lc,
          z (lw.scr (.inr (.inr (.inr (.inr (.inr (.inr s))))))) =
          y (lw.scr (.inr (.inr (.inr (.inr (.inr (.inr s))))))) := fun s =>
        heq _ (fun p hp => (hpers_ne p _ hp).2.2.2.2.2.2 s rfl)
      have hyG := hy.2.2
      simp only [Gext, Prop21.GoodExt, ecW, workW, accW, corrCW, corrC0W, hlab, hg, hs] at hyG ⊢
      exact hyG
    · refine W0.supp_xorOp_mul f ?_
        (fun z k h => ⟨(hY z k h).2.2.2.2.1, (hY z k h).2.2.1, (hY z k h).2.2.2.2.2⟩)
      intro z z' hz
      have h1 : z ∘ W1.res = z' ∘ W1.res := funext fun j =>
        hz _ (by rintro ⟨k, hk⟩; exact lw.res1_ne_scr j _ hk.symm)
      have hcl : W1.Clean z = W1.Clean z' := by
        have hpa : ∀ t, z (W1.pa t) = z' (W1.pa t) := fun t =>
          hz _ (by rintro ⟨k, hk⟩; have := lw.scr_inj hk; simp [XorLk.Wires.dst, lkWiresC, progK, paW] at this)
        have hpb : ∀ t, z (W1.pb t) = z' (W1.pb t) := fun t =>
          hz _ (by rintro ⟨k, hk⟩; have := lw.scr_inj hk; simp [XorLk.Wires.dst, lkWiresC, progK, pbW] at this)
        have hind : ∀ β, z (W1.ind β) = z' (W1.ind β) := fun β =>
          hz _ (by rintro ⟨k, hk⟩; have := lw.scr_inj hk; simp [XorLk.Wires.dst, lkWiresC, progK, indW] at this)
        simp only [XorLk.Wires.Clean, hpa, hpb, hind]
      have hge : Gext z = Gext z' := hGext_work false z z' (fun v hv => hz v (by
        rintro ⟨k, rfl⟩; exact hv (W0.work_dst k)))
      show (z ∘ W1.res = bzero ∧ W1.Clean z ∧ Gext z) =
        (z' ∘ W1.res = bzero ∧ W1.Clean z' ∧ Gext z')
      rw [h1, hcl, hge]
  have h3 := records_xorLkDesc W1 lw.extReadWiresC (hhc true) (hhc₀ true) f
    (fun _ h => h) (hGext_work true) hs3
  have hW10 : W1.xorOp f = W0.xorOp f := by
    have : ∀ g : Bits (Fin (Lr + Lc + (Lin + 1))) → Bits (Fin (ahKC q)) → Bits (Fin (alKC q)) →
        Bits (Fin (Round.KL q)), W1.xorOp g = W0.xorOp g := fun _ => rfl
    exact this f
  rw [hW10] at h3
  -- Collapse the two lookups around the interpreter to `Colour.blk W'.qCh (modeOp ...)`
  have hMidEq : W0.xorOp f * (U_int * (W0.xorOp f * Y)) =
      Colour.blk W'.qCh (fun z =>
        modeOp (Node.altsG (lw.leafChildUC P z) (cA (z W'.adj)) (Node.altG (z ∘ W'.p) (z ∘ W'.r)))
          (z ∘ lw.modeμ)) * Y := by
    have hpers_inj : Function.Injective lw.leafPersMap :=
      lw.leafInterpMap_inj.comp Sum.inl_injective
    ext z' k
    rw [W0.xorOp_mul_apply, ← Matrix.mul_assoc, Matrix.mul_apply, Matrix.mul_apply]
    refine Finset.sum_congr rfl fun z _ => ?_
    by_cases hzk : Y z k = 0
    · rw [hzk, mul_zero, mul_zero]
    congr 1
    rw [W0.mul_xorOp_apply]
    dsimp only [U_int]
    rw [liftOp_apply hpers_inj, SelLeaf.modeSelect_apply', Colour.blk_apply]
    have hprog : z ∘ W0.dst = bzero := funext fun j => (hY z k hzk).1 j
    have hz_dst : W0.xorMap f z ∘ W0.dst = f (z ∘ lw.labAdj) (z ∘ lw.hiW) (z ∘ lw.loW) := by
      rw [W0.xorMap_dst, hprog]; funext j; simp [bxor, bzero]; rfl
    have hz'_dst : W0.xorMap f z' ∘ W0.dst =
        bxor (z' ∘ W0.dst) (f (z' ∘ lw.labAdj) (z' ∘ lw.hiW) (z' ∘ lw.loW)) := W0.xorMap_dst f z'
    have hqCh_eq : ∀ u : Bits ι, (W0.xorMap f u ∘ lw.leafPersMap) ∘ Sum.inr ∘ Sum.inr = u ∘ W'.qCh :=
      fun u => funext fun q0 => W0.xorMap_apply_of_not_dst f u _ (fun j h => by
        rcases q0 with w | d <;> exact lw.scr_ne_e _ _ h)
    have hmode_eq : ∀ u : Bits ι, (W0.xorMap f u ∘ lw.leafPersMap) ∘ Sum.inl = u ∘ lw.modeμ :=
      fun u => funext fun i => W0.xorMap_apply_of_not_dst f u _ (fun j h => by
        have := lw.scr_inj h; simp [XorLk.Wires.dst, lkWiresC, progK, modeμ] at this)
    have hprog_eq : ∀ u : Bits ι, (W0.xorMap f u ∘ lw.leafPersMap) ∘ Sum.inr ∘ Sum.inl =
        W0.xorMap f u ∘ W0.dst := fun _ => rfl
    have hAg_iff : AgreeOff lw.leafPersMap (W0.xorMap f z') (W0.xorMap f z) ∧
        ((W0.xorMap f z' ∘ lw.leafPersMap) ∘ Sum.inl = (W0.xorMap f z ∘ lw.leafPersMap) ∘ Sum.inl ∧
         (W0.xorMap f z' ∘ lw.leafPersMap) ∘ Sum.inr ∘ Sum.inl =
           (W0.xorMap f z ∘ lw.leafPersMap) ∘ Sum.inr ∘ Sum.inl) ↔
        AgreeOff W'.qCh z' z := by
      rw [hmode_eq, hmode_eq, hprog_eq, hprog_eq, hz_dst, hz'_dst]
      constructor
      · rintro ⟨hA, hm, hp⟩ v hv
        by_cases hmode : ∃ i, lw.modeμ i = v
        · obtain ⟨i, rfl⟩ := hmode; exact congrFun hm i
        · by_cases hdst : ∃ j, W0.dst j = v
          · obtain ⟨j, rfl⟩ := hdst
            have hlab' : z' ∘ lw.labAdj = z ∘ lw.labAdj := funext fun i => by
              have h1 := hA (lw.labAdj i) (by rintro ⟨p, hp0⟩; exact hI_ne_lab (.inl p) i hp0)
              have hnd : ∀ k, W0.dst k ≠ lw.labAdj i := fun k h => lw.labAdj_ne_scr i _ h.symm
              rw [W0.xorMap_apply_of_not_dst _ _ _ hnd, W0.xorMap_apply_of_not_dst _ _ _ hnd] at h1
              exact h1
            have hhi' : z' ∘ lw.hiW = z ∘ lw.hiW := funext fun i => by
              have h1 := hA (lw.hiW i) (by
                rintro ⟨p, hp0⟩
                dsimp only [hiW] at hp0
                generalize (eLeafAddrC hq).symm (.inl i) = x at hp0
                rcases p with a | (a | a)
                · rcases x with u | u <;> exact lw.scr_ne_e _ _ hp0
                · rcases x with u | u <;> exact lw.scr_ne_e _ _ hp0
                · rcases a with w | d <;> rcases x with u | u <;>
                    exact W.ne_of (by simp) hp0)
              have hnd : ∀ k, W0.dst k ≠ lw.hiW i := fun k h => by
                dsimp only [hiW] at h
                generalize (eLeafAddrC hq).symm (.inl i) = x at h
                rcases x with u | u <;> exact lw.scr_ne_e _ _ h
              rw [W0.xorMap_apply_of_not_dst _ _ _ hnd, W0.xorMap_apply_of_not_dst _ _ _ hnd] at h1
              exact h1
            have hlo' : z' ∘ lw.loW = z ∘ lw.loW := funext fun i => by
              have h1 := hA (lw.loW i) (by
                rintro ⟨p, hp0⟩
                dsimp only [loW] at hp0
                generalize (eLeafAddrC hq).symm (.inr i) = x at hp0
                rcases p with a | (a | a)
                · rcases x with u | u <;> exact lw.scr_ne_e _ _ hp0
                · rcases x with u | u <;> exact lw.scr_ne_e _ _ hp0
                · rcases a with w | d <;> rcases x with u | u <;>
                    exact W.ne_of (by simp) hp0)
              have hnd : ∀ k, W0.dst k ≠ lw.loW i := fun k h => by
                dsimp only [loW] at h
                generalize (eLeafAddrC hq).symm (.inr i) = x at h
                rcases x with u | u <;> exact lw.scr_ne_e _ _ h
              rw [W0.xorMap_apply_of_not_dst _ _ _ hnd, W0.xorMap_apply_of_not_dst _ _ _ hnd] at h1
              exact h1
            rw [hlab', hhi', hlo'] at hp
            have hj := congrFun hp j
            simp only [bxor] at hj
            have hzj : z (W0.dst j) = false := congrFun hprog j
            rw [hzj]
            cases h1 : z' (W0.dst j) <;> cases h2 : f (z ∘ lw.labAdj) (z ∘ lw.hiW) (z ∘ lw.loW) j <;>
              simp [h1, h2] at hj ⊢
          · have h1 := hA v (by
              rintro ⟨(i | (j | q0)), rfl⟩
              · exact hmode ⟨i, rfl⟩
              · exact hdst ⟨j, rfl⟩
              · exact hv ⟨q0, rfl⟩)
            rw [W0.xorMap_apply_of_not_dst _ _ _ (fun j h => hdst ⟨j, h⟩),
              W0.xorMap_apply_of_not_dst _ _ _ (fun j h => hdst ⟨j, h⟩)] at h1
            exact h1
      · intro hA
        have hqCh_ne_lab : ∀ q0 i, W'.qCh q0 ≠ lw.labAdj i := fun q0 i h => by
          rcases q0 with w | d <;> exact lw.labAdj_ne_nod i _ h.symm
        have hqCh_ne_scr : ∀ q0 s, W'.qCh q0 ≠ lw.scr s := fun q0 s h => by
          rcases q0 with w | d <;> exact lw.scr_ne_e s _ h.symm
        have hqCh_ne_red : ∀ q0 x, W'.qCh q0 ≠ lw.leafRedAddrC x := fun q0 x h => by
          rcases q0 with w | d <;> rcases x with a | a <;> exact W.ne_of (by simp) h
        have hlab' : z' ∘ lw.labAdj = z ∘ lw.labAdj := funext fun i =>
          hA _ (by rintro ⟨q0, hq0⟩; exact hqCh_ne_lab q0 i hq0)
        have hhi' : z' ∘ lw.hiW = z ∘ lw.hiW := funext fun i =>
          hA _ (by rintro ⟨q0, hq0⟩; exact hqCh_ne_red q0 _ hq0)
        have hlo' : z' ∘ lw.loW = z ∘ lw.loW := funext fun i =>
          hA _ (by rintro ⟨q0, hq0⟩; exact hqCh_ne_red q0 _ hq0)
        have hdst' : z' ∘ W0.dst = z ∘ W0.dst := funext fun j =>
          hA _ (by rintro ⟨q0, hq0⟩; exact hqCh_ne_scr q0 _ hq0)
        refine ⟨fun v hv => ?_,
          funext fun i => hA _ (by rintro ⟨q0, hq0⟩; exact hqCh_ne_scr q0 _ hq0), ?_⟩
        · have hnd : ∀ j, W0.dst j ≠ v := fun j h => hv ⟨.inr (.inl j), h⟩
          rw [W0.xorMap_apply_of_not_dst _ _ _ hnd, W0.xorMap_apply_of_not_dst _ _ _ hnd]
          exact hA v (fun ⟨q0, hq0⟩ => hv ⟨.inr (.inr q0), hq0⟩)
        · rw [hdst', hprog, hlab', hhi', hlo']; funext j; simp [bxor, bzero]
    by_cases hAg : AgreeOff W'.qCh z' z
    · obtain ⟨h1, h2, h3⟩ := hAg_iff.2 hAg
      have hqCh_eq' : ∀ u : Bits ι,
          ((W0.xorMap f u ∘ lw.leafPersMap) ∘ Sum.inr) ∘ Sum.inr = u ∘ W'.qCh := hqCh_eq
      have hprog_eq' : ∀ u : Bits ι,
          ((W0.xorMap f u ∘ lw.leafPersMap) ∘ Sum.inr) ∘ Sum.inl = W0.xorMap f u ∘ W0.dst := hprog_eq
      rw [if_pos h1, if_pos ⟨h2, h3⟩, if_pos hAg, hmode_eq, hqCh_eq', hqCh_eq', hprog_eq']
      have h3' : W0.xorMap f z' ∘ W0.dst = W0.xorMap f z ∘ W0.dst := by
        simpa only [hprog_eq] using h3
      rw [h3', hz_dst]
      have hmode_z : z' ∘ lw.modeμ = z ∘ lw.modeμ := by
        rw [hmode_eq, hmode_eq] at h2; exact h2
      rw [hmode_z]
      have htab : f (z ∘ lw.labAdj) (z ∘ lw.hiW) (z ∘ lw.loW) =
          Node.altsG (fun p r => (P (Prop21.labR (z ∘ lw.labAdj)) (Prop21.labC (z ∘ lw.labAdj))
            (Fin.init (Prop21.labIn (z ∘ lw.labAdj)))).2 (encBLC hq 0 p, encBLC hq 0 r))
            (cA (z W'.adj)) (Node.altG (z ∘ W'.p) (z ∘ W'.r)) := by
        dsimp only [f]
        unfold leafTableC leafTableOfDescC
        rw [Prop21.labIn_last_eq_last, Function.comp_apply, lw.labAdj_last]
        exact congrArg (Node.altsG _ (cA (z W.adj))) (altOfLeafAddrC_comp hq W.p W.r z)
      have halts : Micro.csemLB 7 (Depth.bexp q) (gridExpC q) (Round.KL q)
          (f (z ∘ lw.labAdj) (z ∘ lw.hiW) (z ∘ lw.loW)) =
          Node.altsG (lw.leafChildUC P z) (cA (z W'.adj)) (Node.altG (z ∘ W'.p) (z ∘ W'.r)) := by
        rw [htab]
        unfold Node.altsG leafChildUC decUCC decUCM
        rfl
      rw [halts]
    · rw [if_neg hAg]
      split_ifs with h1 h2
      · exact absurd (hAg_iff.1 ⟨h1, h2⟩) hAg
      · rfl
      · rfl
  -- Step 4: Wrap with `B` before and `B.reverse` after, collapsing `modeOp` to `execOp`.
  have hcommB : Circ.listOp B * lw.leafSlotPendC P cA = lw.leafSlotPendC P cA * Circ.listOp B := by
    have hBfr := Prop21.leafModeBridge_frame W.chAdj W.chEn lw.modeμ
    have hB_side : ∀ (res : Fin (wLeafC q + wLeafC q) → ι),
        (∀ k x, res k ≠ W.e x) → (∀ k s, res k ≠ lw.scr s) →
        Circ.listOp B * (selQ lw.labAdj res (lkQC f) * Circ.listOp (Circ.hReg res)) =
        (selQ lw.labAdj res (lkQC f) * Circ.listOp (Circ.hReg res)) * Circ.listOp B := by
      intro res hre hrs
      have hS : Circ.listOp B * selQ lw.labAdj res (lkQC f) =
          selQ lw.labAdj res (lkQC f) * Circ.listOp B := by
        refine (Parity.mono_id_comm_listOp hBfr ?_).symm
        intro z z' hz
        have h1 : z ∘ lw.labAdj = z' ∘ lw.labAdj := funext fun i => hz _ (by
          rintro (h | h | h | h)
          · exact lw.labAdj_ne_anc i _ h
          · exact lw.labAdj_ne_anc i _ h
          · exact lw.labAdj_ne_scr i _ h
          · exact lw.labAdj_ne_scr i _ h)
        have h2 : z ∘ res = z' ∘ res := funext fun k => hz _ (by
          rintro (h | h | h | h)
          · exact hre k _ h
          · exact hre k _ h
          · exact hrs k _ h
          · exact hrs k _ h)
        simp only [h1, h2]
      have hH : Circ.listOp B * Circ.listOp (Circ.hReg res) =
          Circ.listOp (Circ.hReg res) * Circ.listOp B :=
        Parity.listOp_comm_of_disjoint hBfr (Parity.frame_hReg res) (by
          rintro v (rfl | rfl | rfl | rfl) ⟨k, hk⟩
          · exact hre k _ hk
          · exact hre k _ hk
          · exact hrs k _ hk
          · exact hrs k _ hk)
      calc Circ.listOp B * (selQ lw.labAdj res (lkQC f) * Circ.listOp (Circ.hReg res))
          = (Circ.listOp B * selQ lw.labAdj res (lkQC f)) * Circ.listOp (Circ.hReg res) := by
            rw [Matrix.mul_assoc]
        _ = selQ lw.labAdj res (lkQC f) * (Circ.listOp B * Circ.listOp (Circ.hReg res)) := by
            rw [hS, Matrix.mul_assoc]
        _ = (selQ lw.labAdj res (lkQC f) * Circ.listOp (Circ.hReg res)) * Circ.listOp B := by
            rw [hH, Matrix.mul_assoc]
    have hB0 : Circ.listOp B * R0 = R0 * Circ.listOp B :=
      hB_side lw.res0 lw.res0_ne_e lw.res0_ne_scr
    have hB1 : Circ.listOp B * R1 = R1 * Circ.listOp B :=
      hB_side lw.res1 lw.res1_ne_e lw.res1_ne_scr
    change Circ.listOp B * (R0 * R1) = (R0 * R1) * Circ.listOp B
    rw [← Matrix.mul_assoc, hB0, Matrix.mul_assoc, hB1, ← Matrix.mul_assoc]
  have hfull : RecordsAre (lw.leafSlotCallDesc P cA).circ (lw.leafSlotPendC P cA * X)
      (Circ.listOp B.reverse *
        (Colour.blk W'.qCh (fun z =>
          modeOp (Node.altsG (lw.leafChildUC P z) (cA (z W'.adj)) (Node.altG (z ∘ W'.p) (z ∘ W'.r)))
            (z ∘ lw.modeμ)) * (Circ.listOp B * X)))
      (1 : Matrix Kc Kc ℂ) (teleWeights (wLeafC q + wLeafC q)) := by
    rw [lw.leafSlotCallDesc_circ]
    have hmidList : ∀ l : List ℝ, (l.flatMap fun g => [1].map (· * g)) = l := fun l => by
      induction l with
      | nil => rfl
      | cons a l ih => simp [ih]
    have hw1 : ((((teleWeights (LeafCall.wd (ahKC q) (alKC q) (Round.KL q))).flatMap
        fun g => [1].map (· * g)).flatMap fun g =>
        (teleWeights (LeafCall.wd (ahKC q) (alKC q) (Round.KL q))).map (· * g))) =
        teleWeights (wLeafC q + wLeafC q) := by
      rw [hmidList, teleWeights_seq]; rfl
    generalize (xorLkDesc W0 lw.gAdj lw.ecW lw.workW lw.accW lw.corrCW lw.corrC0W f).circ = c0 at h1' ⊢
    generalize (xorLkDesc W1 lw.gAdj lw.ecW lw.workW lw.accW lw.corrCW lw.corrC0W f).circ = c1 at h3 ⊢
    generalize Circ.ofList lw.leafInterpGatesC = cI at h2 ⊢
    have h123 := (h1'.seq h2).seq h3
    rw [hw1] at h123
    have h123' : RecordsAre (c0.seq (cI.seq c1))
        (lw.leafSlotPendC P cA * Y)
        (Colour.blk W'.qCh (fun z =>
          modeOp (Node.altsG (lw.leafChildUC P z) (cA (z W'.adj)) (Node.altG (z ∘ W'.p) (z ∘ W'.r)))
            (z ∘ lw.modeμ)) * Y)
        (1 : Matrix Kc Kc ℂ) (teleWeights (wLeafC q + wLeafC q)) := by
      rw [← Circ.seq_assoc]
      refine (h123.congr_in (by
        show selQ W0.lab W0.res (lkQC f) * Circ.listOp (Circ.hReg W0.res) * (R1 * Y) =
          lw.leafSlotPendC P cA * Y
        simp only [leafSlotPendC, R1, Matrix.mul_assoc]; rfl)).congr_out ?_
      simp only [Matrix.mul_one, hMidEq]
    have hpost := Parity.RecordsAre.seq_ofList (gs := B.reverse) h123'
    rw [Circ.seq_assoc, Circ.seq_assoc] at hpost
    refine RecordsAre.ofList_seq ?_
    rw [← Matrix.mul_assoc, hcommB, Matrix.mul_assoc]
    exact hpost
  refine hfull.congr_out ?_
  rw [Matrix.mul_one, Matrix.mul_one]
  rw [Circ.listOp_classical _ hBcl, Circ.listOp_classical _ (Circ.classical_reverse hBcl)]
  let eB : Bits ι ≃ Bits ι :=
    ⟨Circ.listFn B.reverse, Circ.listFn B,
      fun y => by have := Circ.listFn_reverse_apply B.reverse y; rwa [List.reverse_reverse] at this,
      Circ.listFn_reverse_apply B⟩
  have hAgB : ∀ z' z : Bits ι,
      AgreeOff W'.qCh (Circ.listFn B z') (Circ.listFn B z) ↔ AgreeOff W'.qCh z' z := by
    have hfr : Circ.Frame B (fun v => ∀ q0, W'.qCh q0 ≠ v) :=
      (Prop21.leafModeBridge_frame W.chAdj W.chEn lw.modeμ).mono fun v hv q0 hq0 => by
        rcases hv with rfl | rfl | rfl | rfl
        · rcases q0 with w | d <;> exact W.ne_of (by simp) hq0
        · rcases q0 with w | d <;> exact W.ne_of (by simp) hq0
        · rcases q0 with w | d <;> exact lw.scr_ne_e _ _ hq0.symm
        · rcases q0 with w | d <;> exact lw.scr_ne_e _ _ hq0.symm
    have fwd : ∀ (gs : List (Gate ι)), Circ.Frame gs (fun v => ∀ q0, W'.qCh q0 ≠ v) →
        ∀ a b : Bits ι, AgreeOff W'.qCh a b →
          AgreeOff W'.qCh (Circ.listFn gs a) (Circ.listFn gs b) := by
      intro gs hgs a b hab v hv
      exact Circ.listFn_congr_of_frame hgs a b (fun w hw => hab w fun ⟨q0, hq0⟩ => hw q0 hq0) v
        (fun q0 h => hv ⟨q0, h⟩)
    intro z' z
    exact ⟨fun h => by
        have h' := fwd _ hfr.reverse _ _ h
        rwa [Circ.listFn_reverse_apply, Circ.listFn_reverse_apply] at h',
      fwd _ hfr z' z⟩
  ext z' k
  rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, Matrix.mul_apply, Matrix.mul_apply]
  refine Finset.sum_congr rfl fun z _ => ?_
  by_cases hzk : X z k = 0
  · rw [hzk, mul_zero, mul_zero]
  congr 1
  have hlhs : (mono (Circ.listFn B.reverse) (fun _ => 1) *
      Colour.blk W'.qCh (fun y =>
        modeOp (Node.altsG (lw.leafChildUC P y) (cA (y W'.adj)) (Node.altG (y ∘ W'.p) (y ∘ W'.r)))
          (y ∘ lw.modeμ)) *
      mono (Circ.listFn B) (fun _ => 1)) z' z =
      Colour.blk W'.qCh (fun y =>
        modeOp (Node.altsG (lw.leafChildUC P y) (cA (y W'.adj)) (Node.altG (y ∘ W'.p) (y ∘ W'.r)))
          (y ∘ lw.modeμ)) (Circ.listFn B z') (Circ.listFn B z) := by
    rw [mul_mono_apply, mul_one]
    have := equiv_mono_mul_apply eB (fun _ => 1)
      (Colour.blk W'.qCh (fun y =>
        modeOp (Node.altsG (lw.leafChildUC P y) (cA (y W'.adj)) (Node.altG (y ∘ W'.p) (y ∘ W'.r)))
          (y ∘ lw.modeμ))) z' (Circ.listFn B z)
    simpa [eB] using this
  rw [hlhs, Prop21.childSelOp, Colour.blk_apply, Colour.blk_apply]
  by_cases hq' : AgreeOff W'.qCh z' z
  · rw [if_pos ((hAgB z' z).2 hq'), if_pos hq']
    have hoff : ∀ v, v ≠ lw.modeμ 0 → v ≠ lw.modeμ 1 → Circ.listFn B z v = z v :=
      fun v h0 h1 => Prop21.listFn_leafModeBridge_off z h0 h1
    have hoff' : ∀ v, v ≠ lw.modeμ 0 → v ≠ lw.modeμ 1 → Circ.listFn B z' v = z' v :=
      fun v h0 h1 => Prop21.listFn_leafModeBridge_off z' h0 h1
    have hqCh_ne : ∀ q0 i, W'.qCh q0 ≠ lw.modeμ i := fun q0 i h => by
      rcases q0 with w | d <;> exact lw.scr_ne_e _ _ h.symm
    have hq1 : Circ.listFn B z' ∘ W'.qCh = z' ∘ W'.qCh :=
      funext fun q0 => hoff' _ (hqCh_ne q0 0) (hqCh_ne q0 1)
    have hq0 : Circ.listFn B z ∘ W'.qCh = z ∘ W'.qCh :=
      funext fun q0 => hoff _ (hqCh_ne q0 0) (hqCh_ne q0 1)
    have hlab : Circ.listFn B z ∘ lw.labAdj = z ∘ lw.labAdj :=
      funext fun i => hoff _ (lw.labAdj_ne_scr i (.inl 0)) (lw.labAdj_ne_scr i (.inl 1))
    have hadj : Circ.listFn B z W'.adj = z W'.adj :=
      hoff W'.adj (fun h => lw.scr_ne_e _ _ h.symm) (fun h => lw.scr_ne_e _ _ h.symm)
    have hp : Circ.listFn B z ∘ W'.p = z ∘ W'.p :=
      funext fun w => hoff _ (fun h => lw.scr_ne_e _ _ h.symm) (fun h => lw.scr_ne_e _ _ h.symm)
    have hr : Circ.listFn B z ∘ W'.r = z ∘ W'.r :=
      funext fun w => hoff _ (fun h => lw.scr_ne_e _ _ h.symm) (fun h => lw.scr_ne_e _ _ h.symm)
    have hU : lw.leafChildUC P (Circ.listFn B z) = lw.leafChildUC P z := by
      unfold leafChildUC; rw [hlab]
    obtain ⟨-, -, -, hscr⟩ := hX z k hzk
    have hm0 := Prop21.listFn_leafModeBridge_m0 lw.modeWiresC z (hscr (.inl 0))
    have hm1 := Prop21.listFn_leafModeBridge_m1 lw.modeWiresC z (hscr (.inl 1))
    rw [hq1, hq0, hU, hadj, hp, hr,
      Prop21.modeOp_leafModeBridge _ (z W'.chAdj) (z W'.chEn) (Circ.listFn B z ∘ lw.modeμ) hm0 hm1]
  · rw [if_neg (fun h => hq' ((hAgB z' z).1 h)), if_neg hq']

end LeafCallWiresC

end LeafSlotDesc

end Bridge6

/-! ## Section 8 (Bridge 7): Typed `CircuitDesc` Recursive Tower & Root Selection -/

section Bridge7

/-! ### Part 7.1: Linear computable bijection combinators, `circSeqFinDesc`, and `walshWordWrapC` -/

section Bridge7Core

/-- Computable persistent wire type of `decUCC` at layout `q` and height `H`. -/
abbrev PWC (q H : ℕ) : Type :=
  WW4C q H ⊕ Prog.DW (Depth.bexp q) (Round.hcL q) (Round.jcL q) H

/-- Canonical computable linear sum bijection `α ⊕ β ≃ Fin (n₁ + n₂)`. -/
def sumEquivC {α β : Type} {n₁ n₂ : ℕ} (e₁ : α ≃ Fin n₁) (e₂ : β ≃ Fin n₂) :
    α ⊕ β ≃ Fin (n₁ + n₂) :=
  (Equiv.sumCongr e₁ e₂).trans finSumFinEquiv

/-- Canonical computable linear product bijection `α × β ≃ Fin (n₁ * n₂)`. -/
def prodEquivC {α β : Type} {n₁ n₂ : ℕ} (e₁ : α ≃ Fin n₁) (e₂ : β ≃ Fin n₂) :
    α × β ≃ Fin (n₁ * n₂) :=
  (Equiv.prodCongr e₁ e₂).trans finProdFinEquiv

@[simp] lemma sumEquivC_inl_val {α β : Type} {n₁ n₂ : ℕ} (e₁ : α ≃ Fin n₁) (e₂ : β ≃ Fin n₂)
    (a : α) : (sumEquivC e₁ e₂ (.inl a)).val = (e₁ a).val := by
  simp [sumEquivC]

@[simp] lemma sumEquivC_inr_val {α β : Type} {n₁ n₂ : ℕ} (e₁ : α ≃ Fin n₁) (e₂ : β ≃ Fin n₂)
    (b : β) : (sumEquivC e₁ e₂ (.inr b)).val = n₁ + (e₂ b).val := by
  simp [sumEquivC]

@[simp] lemma prodEquivC_val {α β : Type} {n₁ n₂ : ℕ} (e₁ : α ≃ Fin n₁) (e₂ : β ≃ Fin n₂)
    (a : α) (b : β) : (prodEquivC e₁ e₂ (a, b)).val = n₂ * (e₁ a).val + (e₂ b).val := by
  simp [prodEquivC, finProdFinEquiv, Nat.add_comm]

/-- Computable `Fin`-indexed sequential composition of `CircuitDesc`s matching `Prop21.circSeqFin`. -/
def circSeqFinDesc {ι : Type*} : ∀ {n : ℕ}, (Fin n → CircuitDesc ι) → CircuitDesc ι
  | 0, _ => .gates []
  | _ + 1, d => .seq (d 0) (circSeqFinDesc fun i => d i.succ)

lemma circSeqFinDesc_noCrossDep {ι : Type*} :
    ∀ {n : ℕ} {d : Fin n → CircuitDesc ι}, (∀ i, (d i).NoCrossDep) →
      (circSeqFinDesc d).NoCrossDep
  | 0, _, _ => trivial
  | _ + 1, _, hd => ⟨hd 0, circSeqFinDesc_noCrossDep (fun i => hd i.succ)⟩

lemma circSeqFinDesc_circ {ι : Type*} [DecidableEq ι] :
    ∀ {n : ℕ} {d : Fin n → CircuitDesc ι}, (∀ i, (d i).NoCrossDep) →
      (circSeqFinDesc d).circ = Prop21.circSeqFin (fun i => (d i).circ)
  | 0, _, _ => rfl
  | _ + 1, d, hd => by
    unfold circSeqFinDesc Prop21.circSeqFin
    rw [CircuitDesc.circ_seq _ _ (circSeqFinDesc_noCrossDep (fun i => hd i.succ)),
      circSeqFinDesc_circ (fun i => hd i.succ)]

/-- Pure computable coherent Walsh basis-word wrapper using `polyWalshGatesC` directly. -/
def walshWordWrapC (q : ℕ) (hq : 4095 ≤ q) (h : ℕ) (hh : h < Depth.kk q + 1) {ι : Type}
    (φ : ((Fin 2 ⊕ (Fin (rSeedC q h) ⊕
      Prog.DW (Depth.bexp q) (Round.hcL q) (Round.jcL q) (h + 1))) ⊕ Fin (tSeedC q h)) → ι)
    (en : ι) (isPost : Bool) (ld : List (Gate ι)) : List (Gate ι) :=
  let m := φ (.inl (.inl (if isPost then 1 else 0)))
  [Gate.cnot en m] ++ ld ++ (polyWalshGatesC q hq h hh).map (Gate.map φ) ++ ld.reverse ++
    [Gate.cnot en m]

/-- Proof-level seed-index shift aligning `Fin ((polyWalshFamC q).r h)` with `Fin (rSeedC q h)`. -/
noncomputable def walshShiftC {q : ℕ} (hq : 4095 ≤ q) (h : ℕ) :
    ((Fin 2 ⊕ (Fin ((polyWalshFamC q).r h) ⊕
      Prog.DW (Depth.bexp q) (Round.hcL q) (Round.jcL q) (h + 1))) ⊕ Fin (tSeedC q h)) ≃
    ((Fin 2 ⊕ (Fin (rSeedC q h) ⊕
      Prog.DW (Depth.bexp q) (Round.hcL q) (Round.jcL q) (h + 1))) ⊕ Fin (tSeedC q h)) :=
  Equiv.sumCongr
    (Equiv.sumCongr (Equiv.refl (Fin 2))
      (Equiv.sumCongr (finCongr (rSeedC_eq hq h)).symm (Equiv.refl _)))
    (Equiv.refl (Fin (tSeedC q h)))

lemma walshWordWrapC_eq (q : ℕ) (hq : 4095 ≤ q) (h : ℕ) (hh : h < Depth.kk q + 1) {ι : Type}
    (φ : ((Fin 2 ⊕ (Fin (rSeedC q h) ⊕
      Prog.DW (Depth.bexp q) (Round.hcL q) (Round.jcL q) (h + 1))) ⊕ Fin (tSeedC q h)) → ι)
    (en : ι) (isPost : Bool) (ld : List (Gate ι)) :
    walshWordWrapC q hq h hh φ en isPost ld =
      Prop21.walshWordWrap polyWalshCoherentSeedFamC hq hh (φ ∘ walshShiftC hq h) en isPost ld := by
  unfold walshWordWrapC Prop21.walshWordWrap
  have hm : φ (.inl (.inl (if isPost then 1 else 0))) =
      (φ ∘ walshShiftC hq h) (.inl (.inl (if isPost then 1 else 0))) := rfl
  have hmap : (polyWalshGatesC q hq h hh).map (Gate.map φ) =
      (polyWalshCoherentSeedFamC.gates hq h hh).map (Gate.map (φ ∘ walshShiftC hq h)) := by
    simp only [polyWalshCoherentSeedFamC, List.map_map]
    refine List.map_congr_left fun g _ => ?_
    rw [Function.comp_apply, gate_map_comp']
    congr 1
    funext x
    rcases x with ((k | (i | d)) | t) <;> simp [walshShiftC]
  rw [hm, hmap]
  rfl

lemma walshWordWrapC_elem {q : ℕ} (hq : 4095 ≤ q) {h : ℕ} (hh : h < Depth.kk q + 1)
    {ι : Type} [DecidableEq ι]
    {φ : ((Fin 2 ⊕ (Fin (rSeedC q h) ⊕
      Prog.DW (Depth.bexp q) (Round.hcL q) (Round.jcL q) (h + 1))) ⊕ Fin (tSeedC q h)) → ι}
    (hφ : Function.Injective φ) {en : ι} (hen : ∀ x, en ≠ φ x)
    (isPost : Bool) {ld : List (Gate ι)} (hld : ∀ g ∈ ld, g.Elem) :
    ∀ g ∈ walshWordWrapC q hq h hh φ en isPost ld, g.Elem := by
  rw [walshWordWrapC_eq]
  exact Prop21.walshWordWrap_elem polyWalshCoherentSeedFamC hq hh
    (hφ.comp (walshShiftC hq h).injective) (fun x => hen _) isPost hld

lemma length_walshWordWrapC_le {q : ℕ} (hq : 4095 ≤ q) {h : ℕ} (hh : h < Depth.kk q + 1)
    {ι : Type}
    (φ : ((Fin 2 ⊕ (Fin (rSeedC q h) ⊕
      Prog.DW (Depth.bexp q) (Round.hcL q) (Round.jcL q) (h + 1))) ⊕ Fin (tSeedC q h)) → ι)
    (en : ι) (isPost : Bool) (ld : List (Gate ι)) :
    (walshWordWrapC q hq h hh φ en isPost ld).length ≤
      2 * ld.length + polyWalshCoherentSeedFamC.C_seed * (q + 1) ^ 4 + 2 := by
  rw [walshWordWrapC_eq]
  exact Prop21.length_walshWordWrap_le polyWalshCoherentSeedFamC hq hh _ en isPost ld

lemma tof_walshWordWrapC_le {q : ℕ} (hq : 4095 ≤ q) {h : ℕ} (hh : h < Depth.kk q + 1)
    {ι : Type}
    (φ : ((Fin 2 ⊕ (Fin (rSeedC q h) ⊕
      Prog.DW (Depth.bexp q) (Round.hcL q) (Round.jcL q) (h + 1))) ⊕ Fin (tSeedC q h)) → ι)
    (en : ι) (isPost : Bool) (ld : List (Gate ι)) :
    ((walshWordWrapC q hq h hh φ en isPost ld).map Gate.tof).sum ≤
      2 * (ld.map Gate.tof).sum + polyWalshCoherentSeedFamC.C_seed * (q + 1) ^ 4 := by
  rw [walshWordWrapC_eq]
  exact Prop21.tof_walshWordWrap_le polyWalshCoherentSeedFamC hq hh _ en isPost ld

lemma walshWordWrapC_frame {q : ℕ} (hq : 4095 ≤ q) {h : ℕ} (hh : h < Depth.kk q + 1)
    {ι : Type} [Fintype ι] [DecidableEq ι]
    (φ : ((Fin 2 ⊕ (Fin (rSeedC q h) ⊕
      Prog.DW (Depth.bexp q) (Round.hcL q) (Round.jcL q) (h + 1))) ⊕ Fin (tSeedC q h)) → ι)
    (en : ι) (isPost : Bool) {ld : List (Gate ι)} {U : ι → Prop} (hld : Circ.Frame ld U) :
    Circ.Frame (walshWordWrapC q hq h hh φ en isPost ld)
      (fun v => v = en ∨ (∃ x, φ x = v) ∨ U v) := by
  rw [walshWordWrapC_eq]
  exact (Prop21.walshWordWrap_frame polyWalshCoherentSeedFamC hq hh _ en isPost hld).mono
    fun v hv => by
      rcases hv with rfl | ⟨x, rfl⟩ | hu
      · exact Or.inl rfl
      · exact Or.inr (Or.inl ⟨walshShiftC hq h x, rfl⟩)
      · exact Or.inr (Or.inr hu)

end Bridge7Core

/-! ### Part 7.2: Computable `NodeScrDomC`, `eNodeScrC`, `NodeWiresC`, and `nodeAssembleDesc` -/

section NodeAssembleDesc

/-- Computable width of `Prop21.TsAnc h nW`. -/
def tsAncNC (h nW : ℕ) : ℕ := (1 + (2 + (nW + 1))) + ((1 + (2 + (h + 1))) + 1)

/-- Canonical computable linear equivalence `Prop21.TsAnc h nW ≃ Fin (tsAncNC h nW)`. -/
def eTsAncC (h nW : ℕ) : Prop21.TsAnc h nW ≃ Fin (tsAncNC h nW) :=
  sumEquivC
    (sumEquivC (Equiv.refl (Fin 1)) (sumEquivC (Equiv.refl (Fin 2)) (Equiv.refl (Fin (nW + 1)))))
    (sumEquivC
      (sumEquivC (Equiv.refl (Fin 1)) (sumEquivC (Equiv.refl (Fin 2)) (Equiv.refl (Fin (h + 1)))))
      unitEquivFinOneC)

/-- Computable width of `Prop21.ColAnc h`. -/
def colAncNC (h : ℕ) : ℕ := 2 + (3 * h + 2)

/-- Canonical computable linear equivalence `Prop21.ColAnc h ≃ Fin (colAncNC h)`. -/
def eColAncC (h : ℕ) : Prop21.ColAnc h ≃ Fin (colAncNC h) :=
  sumEquivC (Equiv.refl (Fin 2)) (Equiv.refl (Fin (3 * h + 2)))

/-- Computable width of `ColAncDomC nW (Prop21.ColAnc h)`. -/
def colAncDomNC (h nW : ℕ) : ℕ := (6 + 23) + ((1 + colAncNC h) + (2 + (1 + nW)))

/-- Canonical computable linear equivalence `ColAncDomC nW (ColAnc h) ≃ Fin (colAncDomNC h nW)`. -/
def eColAncDomC (h nW : ℕ) :
    ColAncDomC nW (Prop21.ColAnc h) ≃ Fin (colAncDomNC h nW) :=
  sumEquivC
    (sumEquivC (Equiv.refl (Fin 6)) (Equiv.refl (Fin 23)))
    (sumEquivC
      (sumEquivC unitEquivFinOneC (eColAncC h))
      (sumEquivC (Equiv.refl (Fin 2)) (sumEquivC unitEquivFinOneC (Equiv.refl (Fin nW)))))

/-- Computable scratch domain of one four-scale node invocation (mirroring `Prop21.NodeScrDom`). -/
abbrev NodeScrDomC (q h Lr Lc Lin scrCall : ℕ) : Type :=
  (Bits (Fin Lr) × Bits (Fin (Lin + 1))) ⊕
  (Fin 3 ⊕ Fin 2 ⊕
    ((Fin 2 ⊕ Fin (rSeedC q h) ⊕ Fin (tSeedC q h)) ⊕
     (Bits (Fin Lc) ⊕ (Bits (Fin Lc) × Fin (rSeedC q h)) ⊕ Unit)) ⊕
    (Unit ⊕ Prop21.TsAnc (Round.hcL q h) (wnCardC q h) ⊕
     ColAncDomC (wnCardC q h) (Prop21.ColAnc (Round.hcL q h)) ⊕
     Fin scrCall))

/-- Exact computable scratch width of `NodeScrDomC q h Lr Lc Lin scrCall`. -/
def nodeScrNC (q h Lr Lc Lin scrCall : ℕ) : ℕ :=
  (2 ^ Lr * 2 ^ (Lin + 1)) +
  (3 + (2 +
    (((2 + (rSeedC q h + tSeedC q h)) + (2 ^ Lc + (2 ^ Lc * rSeedC q h + 1))) +
     (1 + (tsAncNC (Round.hcL q h) (wnCardC q h) +
       (colAncDomNC (Round.hcL q h) (wnCardC q h) + scrCall))))))

/-- Canonical computable linear equivalence `NodeScrDomC q h Lr Lc Lin scrCall ≃ Fin (nodeScrNC ...)`. -/
def eNodeScrC (q h Lr Lc Lin scrCall : ℕ) :
    NodeScrDomC q h Lr Lc Lin scrCall ≃ Fin (nodeScrNC q h Lr Lc Lin scrCall) :=
  let eGAdj := prodEquivC (Prop21.bitsEquivFin Lr).symm (Prop21.bitsEquivFin (Lin + 1)).symm
  let eWalshA := sumEquivC (Equiv.refl (Fin 2))
    (sumEquivC (Equiv.refl (Fin (rSeedC q h))) (Equiv.refl (Fin (tSeedC q h))))
  let eWalshB := sumEquivC (Prop21.bitsEquivFin Lc).symm
    (sumEquivC (prodEquivC (Prop21.bitsEquivFin Lc).symm (Equiv.refl (Fin (rSeedC q h))))
      unitEquivFinOneC)
  let eWalsh := sumEquivC eWalshA eWalshB
  let eLoop := sumEquivC unitEquivFinOneC
    (sumEquivC (eTsAncC (Round.hcL q h) (wnCardC q h))
      (sumEquivC (eColAncDomC (Round.hcL q h) (wnCardC q h))
        (Equiv.refl (Fin scrCall))))
  sumEquivC eGAdj
    (sumEquivC (Equiv.refl (Fin 3))
      (sumEquivC (Equiv.refl (Fin 2)) (sumEquivC eWalsh eLoop)))

lemma nodeScrNC_eq {q : ℕ} (hq : 4095 ≤ q) {h : ℕ} (hh : h < Depth.kk q + 1)
    (Lr Lc Lin scrCall : ℕ) :
    nodeScrNC q h Lr Lc Lin scrCall =
      Prop21.nodeScrN polyWalshCoherentSeedFamC hq hh Lr Lc Lin scrCall := by
  rw [Prop21.nodeScrN_eq]
  unfold nodeScrNC tsAncNC colAncDomNC colAncNC
  have hr : rSeedC q h = (polyWalshCoherentSeedFamC.fam q).r h := rSeedC_eq hq h
  have ht : tSeedC q h = polyWalshCoherentSeedFamC.tSeed hq h hh := rfl
  have hwn := wnCardC_eq q h
  rw [hr, ht, hwn, pow_succ]
  ring

/-- Computable full wire domain of one four-scale node invocation. -/
abbrev NodeDomC (q h Lr Lc Lin Kper wP scrCall : ℕ) : Type :=
  ((Fin Lr ⊕ Fin Lc ⊕ Fin Lin) ⊕ (Bits (Fin Lr) × Bits (Fin Lin)) ⊕ (Unit ⊕ Unit)) ⊕
  (PWC q (h + 1) ⊕
   (Fin (2 ^ Round.hcL q h) × Fin 3 × Fin Kper × Fin (wP + wP)) ⊕
   NodeScrDomC q h Lr Lc Lin scrCall)

/-- Computable injective wire placement for one four-scale node invocation inside ambient `ι`. -/
structure NodeWiresC (q h Lr Lc Lin Kper wP scrCall : ℕ) (ι : Type) where
  e : NodeDomC q h Lr Lc Lin Kper wP scrCall → ι
  inj : Function.Injective e

namespace NodeWiresC

variable {q h Lr Lc Lin Kper wP scrCall : ℕ} {ι : Type}
variable (W : NodeWiresC q h Lr Lc Lin Kper wP scrCall ι)

lemma ne_of {a b : NodeDomC q h Lr Lc Lin Kper wP scrCall} (hab : a ≠ b) : W.e a ≠ W.e b :=
  fun h' => hab (W.inj h')

def labR (i : Fin Lr) : ι := W.e (.inl (.inl (.inl i)))
def labC (j : Fin Lc) : ι := W.e (.inl (.inl (.inr (.inl j))))
def labIn (k : Fin Lin) : ι := W.e (.inl (.inl (.inr (.inr k))))
def lab : Fin (Lr + Lc + Lin) → ι := Fin.append (Fin.append W.labR W.labC) W.labIn
def gIn (p : Bits (Fin Lr) × Bits (Fin Lin)) : ι := W.e (.inl (.inr (.inl p)))
def adj : ι := W.e (.inl (.inr (.inr (.inl ()))))
def en : ι := W.e (.inl (.inr (.inr (.inr ()))))
def labAdj : Fin (Lr + Lc + Lin + 1) → ι := Fin.snoc W.lab W.adj
def targ (v : PWC q (h + 1)) : ι := W.e (.inr (.inl v))
def nw4 (v : Prog.NW4 (Round.hcL q h) (Round.jcL q h) (WW4C q h)
    (Prog.DW (Depth.bexp q) (Round.hcL q) (Round.jcL q) h)) : ι :=
  W.targ (Round.eN4 (m := gridExpC q) h v)
def sel (s : Fin 4) : ι := W.nw4 (.inl s)
def flag4 : ι := W.nw4 (.inr (.inl ()))
def nw (v : Prog.NW (Round.hcL q h) (Round.jcL q h) (WW4C q h)
    (Prog.DW (Depth.bexp q) (Round.hcL q) (Round.jcL q) h)) : ι :=
  W.nw4 (.inr (.inr v))
def ts (k : Fin (Round.hcL q h + 1)) : ι := W.nw (.inl k)
def sig (w : Prog.WN (Round.hcL q h) (Round.jcL q h) (WW4C q h)) : ι := W.nw (.inr (.inl w))
def dat (d : Prog.DQ (Round.hcL q h) (Round.jcL q h)
    (Prog.DW (Depth.bexp q) (Round.hcL q) (Round.jcL q) h)) : ι := W.nw (.inr (.inr d))
def nod : Prog.WN (Round.hcL q h) (Round.jcL q h) (WW4C q h) ⊕
    Prog.DQ (Round.hcL q h) (Round.jcL q h)
      (Prog.DW (Depth.bexp q) (Round.hcL q) (Round.jcL q) h) → ι :=
  Sum.elim W.sig W.dat
def grade : ι := W.nw Prog.gN
def dw (d : Prog.DW (Depth.bexp q) (Round.hcL q) (Round.jcL q) (h + 1)) : ι := W.nw (Prog.dN d)
def res (τ : Fin (2 ^ Round.hcL q h)) (d : Fin 3) (u : Fin Kper) (β : Fin (wP + wP)) : ι :=
  W.e (.inr (.inr (.inl (τ, d, u, β))))
def resFlat (τ : Fin (2 ^ Round.hcL q h)) (k : Fin (3 * Kper)) (β : Fin (wP + wP)) : ι :=
  W.res τ (finProdFinEquiv.symm k).1 (finProdFinEquiv.symm k).2 β
def scr (s : NodeScrDomC q h Lr Lc Lin scrCall) : ι := W.e (.inr (.inr (.inr s)))
def gAdj (p : Bits (Fin Lr) × Bits (Fin (Lin + 1))) : ι := W.scr (.inl p)
def selAnc (i : Fin 3) : ι := W.scr (.inr (.inl i))
def gradeAnc (i : Fin 2) : ι := W.scr (.inr (.inr (.inl i)))
def wMode (i : Fin 2) : ι := W.scr (.inr (.inr (.inr (.inl (.inl (.inl i))))))
def wSeed (i : Fin (rSeedC q h)) : ι := W.scr (.inr (.inr (.inr (.inl (.inl (.inr (.inl i)))))))
def wTSeed (t : Fin (tSeedC q h)) : ι := W.scr (.inr (.inr (.inr (.inl (.inl (.inr (.inr t)))))))
def wEc (c : Bits (Fin Lc)) : ι := W.scr (.inr (.inr (.inr (.inl (.inr (.inl c))))))
def wWork (p : Bits (Fin Lc) × Fin (rSeedC q h)) : ι :=
  W.scr (.inr (.inr (.inr (.inl (.inr (.inr (.inl p)))))))
def wAcc : ι := W.scr (.inr (.inr (.inr (.inl (.inr (.inr (.inr ())))))))
def tsE : ι := W.scr (.inr (.inr (.inr (.inr (.inl ())))))
def tsAnc (a : Prop21.TsAnc (Round.hcL q h) (wnCardC q h)) : ι :=
  W.scr (.inr (.inr (.inr (.inr (.inr (.inl a))))))
def colAnc (a : ColAncDomC (wnCardC q h) (Prop21.ColAnc (Round.hcL q h))) : ι :=
  W.scr (.inr (.inr (.inr (.inr (.inr (.inr (.inl a)))))))
def callScr (s : Fin scrCall) : ι :=
  W.scr (.inr (.inr (.inr (.inr (.inr (.inr (.inr s)))))))

def walshPhi :
    ((Fin 2 ⊕ (Fin (rSeedC q h) ⊕
      Prog.DW (Depth.bexp q) (Round.hcL q) (Round.jcL q) (h + 1))) ⊕ Fin (tSeedC q h)) → ι
  | .inl (.inl k) => W.wMode k
  | .inl (.inr (.inl i)) => W.wSeed i
  | .inl (.inr (.inr d)) => W.dw d
  | .inr t => W.wTSeed t

def Clean (z : Bits ι) : Prop :=
  (∀ τ d u β, z (W.res τ d u β) = false) ∧ (∀ s, z (W.scr s) = false)

def Good (z : Bits ι) : Prop := Prop21.GoodG W.labR W.labIn W.gIn z ∧ W.Clean z

lemma targ_injective : Function.Injective W.targ := fun _ _ h' => by
  have := W.inj h'; simpa using this

lemma nw4_injective : Function.Injective W.nw4 :=
  W.targ_injective.comp (Round.eN4 (m := gridExpC q) h).injective

lemma nw_injective : Function.Injective W.nw :=
  W.nw4_injective.comp (Sum.inr_injective.comp Sum.inr_injective)

lemma res_injective :
    ∀ τ₁ d₁ u₁ β₁ τ₂ d₂ u₂ β₂,
      W.res τ₁ d₁ u₁ β₁ = W.res τ₂ d₂ u₂ β₂ → τ₁ = τ₂ ∧ d₁ = d₂ ∧ u₁ = u₂ ∧ β₁ = β₂ := by
  intro τ₁ d₁ u₁ β₁ τ₂ d₂ u₂ β₂ h'
  have := W.inj h'; simpa using this

lemma resFlat_injective :
    ∀ τ₁ k₁ β₁ τ₂ k₂ β₂,
      W.resFlat τ₁ k₁ β₁ = W.resFlat τ₂ k₂ β₂ → τ₁ = τ₂ ∧ k₁ = k₂ ∧ β₁ = β₂ := by
  intro τ₁ k₁ β₁ τ₂ k₂ β₂ h'
  have h1 := W.res_injective _ _ _ _ _ _ _ _ h'
  refine ⟨h1.1, ?_, h1.2.2.2⟩
  exact finProdFinEquiv.symm.injective (Prod.ext h1.2.1 h1.2.2.1)

lemma lab_mem_inl (a : Fin (Lr + Lc + Lin)) :
    ∃ x : Fin Lr ⊕ Fin Lc ⊕ Fin Lin, W.lab a = W.e (.inl (.inl x)) := by
  refine Fin.addCases (fun i1 => ?_) (fun k => ?_) a
  · refine Fin.addCases (fun i => ?_) (fun j => ?_) i1
    · exact ⟨.inl i, by simp [NodeWiresC.lab, NodeWiresC.labR]⟩
    · exact ⟨.inr (.inl j), by simp [NodeWiresC.lab, NodeWiresC.labC]⟩
  · exact ⟨.inr (.inr k), by simp [NodeWiresC.lab, NodeWiresC.labIn]⟩

lemma labAdj_mem_inl (a : Fin (Lr + Lc + Lin + 1)) :
    ∃ x, W.labAdj a = W.e (.inl x) := by
  refine Fin.lastCases ?_ (fun b => ?_) a
  · exact ⟨.inr (.inr (.inl ())), by simp [NodeWiresC.labAdj, NodeWiresC.adj]⟩
  · obtain ⟨x, hx⟩ := W.lab_mem_inl b
    exact ⟨.inl x, by simp [NodeWiresC.labAdj, hx]⟩

lemma labAdj_ne_en (a : Fin (Lr + Lc + Lin + 1)) : W.labAdj a ≠ W.en := by
  refine Fin.lastCases ?_ (fun b => ?_) a
  · simp only [NodeWiresC.labAdj, Fin.snoc_last]; exact W.ne_of (by simp)
  · simp only [NodeWiresC.labAdj, Fin.snoc_castSucc]
    obtain ⟨x, hx⟩ := W.lab_mem_inl b
    rw [hx]; exact W.ne_of (by simp)

lemma labAdj_eq_append :
    W.labAdj = Fin.append (Fin.append W.labR W.labC) (Fin.snoc W.labIn W.adj) := by
  funext a
  refine Fin.lastCases ?_ (fun b => ?_) a
  · simp only [NodeWiresC.labAdj, Fin.snoc_last]
    have h1 : Fin.last (Lr + Lc + Lin) = Fin.natAdd (Lr + Lc) (Fin.last Lin) := by
      ext; simp [Fin.last]
    rw [h1, Fin.append_right, Fin.snoc_last]
  · simp only [NodeWiresC.labAdj, Fin.snoc_castSucc]
    refine Fin.addCases (fun i1 => ?_) (fun k => ?_) b
    · have h1 : (Fin.castAdd Lin i1).castSucc = Fin.castAdd (Lin + 1) i1 := by ext; rfl
      rw [h1, Fin.append_left, NodeWiresC.lab, Fin.append_left]
    · have h1 : (Fin.natAdd (Lr + Lc) k).castSucc = Fin.natAdd (Lr + Lc) k.castSucc := by
        ext; simp
      rw [h1, Fin.append_right, Fin.snoc_castSucc, NodeWiresC.lab, Fin.append_right]

lemma lab_ne_resFlat (a : Fin (Lr + Lc + Lin)) (τ : Fin (2 ^ Round.hcL q h))
    (k : Fin (3 * Kper)) (β : Fin (wP + wP)) : W.lab a ≠ W.resFlat τ k β := by
  obtain ⟨x, hx⟩ := W.lab_mem_inl a
  rw [hx]; exact W.ne_of (by simp)

lemma labAdj_ne_res (a : Fin (Lr + Lc + Lin + 1)) (τ : Fin (2 ^ Round.hcL q h))
    (d : Fin 3) (u : Fin Kper) (β : Fin (wP + wP)) : W.labAdj a ≠ W.res τ d u β := by
  obtain ⟨x, hx⟩ := W.labAdj_mem_inl a
  rw [hx]; exact W.ne_of (by simp)

lemma labAdj_ne_nw4 (a : Fin (Lr + Lc + Lin + 1))
    (x : Prog.NW4 (Round.hcL q h) (Round.jcL q h) (WW4C q h)
      (Prog.DW (Depth.bexp q) (Round.hcL q) (Round.jcL q) h)) : W.labAdj a ≠ W.nw4 x := by
  obtain ⟨u, hu⟩ := W.labAdj_mem_inl a
  rw [hu]; exact W.ne_of (by simp)

lemma nw_eq_sumElim : W.nw = Sum.elim W.ts (Sum.elim W.sig W.dat) := by
  funext x; rcases x with k | (w | d) <;> rfl

/-- Computable `ColWiresC` extracted from `NodeWiresC`. -/
def colWiresC : ColWiresC ι (Round.hcL q h) (Round.jcL q h) (wnCardC q h) (WW4C q h)
    (Prog.DW (Depth.bexp q) (Round.hcL q) (Round.jcL q) h) (Prop21.ColAnc (Round.hcL q h)) where
  e := Sum.elim
    (Sum.elim
      (Sum.elim W.sel (fun i : Fin 2 => if i = 0 then W.adj else W.en))
      W.nod)
    W.colAnc
  inj := by
    rintro (((s₁ | i₁) | n₁) | a₁) (((s₂ | i₂) | n₂) | a₂) hab <;>
      simp only [Sum.elim_inl, Sum.elim_inr] at hab
    · exact congrArg (fun s => Sum.inl (Sum.inl (Sum.inl s))) (Sum.inl_injective (W.nw4_injective hab))
    · exfalso; fin_cases i₂ <;> exact W.ne_of (by simp) hab
    · exfalso
      have h' : W.nw4 (.inl s₁) = W.nw4 (.inr (.inr (.inr n₂))) := by
        rcases n₂ with w | d <;> exact hab
      exact absurd (W.nw4_injective h') (by simp)
    · exfalso; exact W.ne_of (by simp) hab
    · exfalso; fin_cases i₁ <;> exact W.ne_of (by simp) hab
    · fin_cases i₁ <;> fin_cases i₂
      · rfl
      · exact absurd hab (W.ne_of (by simp))
      · exact absurd hab (W.ne_of (by simp))
      · rfl
    · exfalso
      fin_cases i₁ <;> rcases n₂ with w | d <;> exact W.ne_of (by simp) hab
    · exfalso; fin_cases i₁ <;> exact W.ne_of (by simp) hab
    · exfalso
      have h' : W.nw4 (.inr (.inr (.inr n₁))) = W.nw4 (.inl s₂) := by
        rcases n₁ with w | d <;> exact hab
      exact absurd (W.nw4_injective h') (by simp)
    · exfalso
      fin_cases i₂ <;> rcases n₁ with w | d <;> exact W.ne_of (by simp) hab
    · have h' : W.nw (.inr n₁) = W.nw (.inr n₂) := by
        rcases n₁ with w₁ | d₁ <;> rcases n₂ with w₂ | d₂ <;> exact hab
      exact congrArg (fun n => Sum.inl (Sum.inr n)) (Sum.inr_injective (W.nw_injective h'))
    · exfalso; rcases n₁ with w | d <;> exact W.ne_of (by simp) hab
    · exfalso; exact W.ne_of (by simp) hab
    · exfalso; fin_cases i₂ <;> exact W.ne_of (by simp) hab
    · exfalso; rcases n₂ with w | d <;> exact W.ne_of (by simp) hab
    · have := W.inj hab; simp_all

lemma gSplitDisj : Prop21.GSplitDisj W.gIn W.adj W.gAdj where
  hgAdj := fun _ _ h' => by have := W.inj h'; simpa using this
  hgIn_adj := fun _ => W.ne_of (by simp)
  hgIn_gAdj := fun _ _ => W.ne_of (by simp)
  hadj_gAdj := fun _ => W.ne_of (by simp)

lemma gradeWires : Prop21.GradeWires W.adj W.en W.grade (W.gradeAnc 0) (W.gradeAnc 1) where
  adj_ne_en := W.ne_of (by simp)
  adj_ne_g := W.ne_of (by simp)
  adj_ne_a1 := W.ne_of (by simp)
  adj_ne_a2 := W.ne_of (by simp)
  en_ne_g := W.ne_of (by simp)
  en_ne_a1 := W.ne_of (by simp)
  en_ne_a2 := W.ne_of (by simp)
  g_ne_a1 := W.ne_of (by simp)
  g_ne_a2 := W.ne_of (by simp)
  a1_ne_a2 := W.ne_of (by simp)

lemma selSignWires :
    Prop21.SelSignWires W.en W.sel W.flag4 (W.selAnc 0) (W.selAnc 1) (W.selAnc 2) where
  sel_inj := fun _ _ h' => Sum.inl_injective (W.nw4_injective h')
  en_ne_sel := fun _ => W.ne_of (by simp)
  en_ne_f := W.ne_of (by simp)
  en_ne_a0 := W.ne_of (by simp)
  en_ne_a1 := W.ne_of (by simp)
  en_ne_a2 := W.ne_of (by simp)
  f_ne_sel := fun s h' => by have := W.nw4_injective h'; cases this
  f_ne_a0 := W.ne_of (by simp)
  f_ne_a1 := W.ne_of (by simp)
  f_ne_a2 := W.ne_of (by simp)
  a0_ne_sel := fun _ => W.ne_of (by simp)
  a1_ne_sel := fun _ => W.ne_of (by simp)
  a2_ne_sel := fun _ => W.ne_of (by simp)
  a0_ne_a1 := W.ne_of (by simp)
  a0_ne_a2 := W.ne_of (by simp)
  a1_ne_a2 := W.ne_of (by simp)

lemma walshPhi_injective : Function.Injective W.walshPhi := by
  rintro ((k₁ | (i₁ | d₁)) | t₁) ((k₂ | (i₂ | d₂)) | t₂) hab <;>
    simp only [walshPhi] at hab
  · have := W.inj hab; simp_all
  · exact absurd hab (W.ne_of (by simp))
  · exact absurd hab (W.ne_of (by simp))
  · exact absurd hab (W.ne_of (by simp))
  · exact absurd hab (W.ne_of (by simp))
  · have := W.inj hab; simp_all
  · exact absurd hab (W.ne_of (by simp))
  · exact absurd hab (W.ne_of (by simp))
  · exact absurd hab (W.ne_of (by simp))
  · exact absurd hab (W.ne_of (by simp))
  · exact congrArg (fun d => Sum.inl (Sum.inr (Sum.inr d))) (Prog.dN_injective (W.nw_injective hab))
  · exact absurd hab (W.ne_of (by simp))
  · exact absurd hab (W.ne_of (by simp))
  · exact absurd hab (W.ne_of (by simp))
  · exact absurd hab (W.ne_of (by simp))
  · have := W.inj hab; simp_all

lemma en_ne_walshPhi : ∀ x, W.en ≠ W.walshPhi x := by
  rintro ((k | (i | d)) | t) <;> exact W.ne_of (by simp)

lemma extReadWires : Prop21.ExtReadWires W.gAdj W.labC W.wEc W.wWork W.wAcc W.wSeed where
  hec := fun _ _ h' => by have := W.inj h'; simpa using this
  hW := fun _ _ h' => by have := W.inj h'; simpa using this
  hdst := fun _ _ h' => by have := W.inj h'; simpa using this
  hlc_ec := fun _ _ => W.ne_of (by simp)
  hg_ec := fun _ _ => W.ne_of (by simp)
  hg_W := fun _ _ => W.ne_of (by simp)
  hg_acc := fun _ => W.ne_of (by simp)
  hg_dst := fun _ _ => W.ne_of (by simp)
  hlc_dst := fun _ _ => W.ne_of (by simp)
  hec_W := fun _ _ => W.ne_of (by simp)
  hec_acc := fun _ => W.ne_of (by simp)
  hec_dst := fun _ _ => W.ne_of (by simp)
  hW_acc := fun _ => W.ne_of (by simp)
  hW_dst := fun _ _ => W.ne_of (by simp)
  hacc_dst := fun _ => W.ne_of (by simp)

lemma timeSlotDisjC : TimeSlotDisjC W.adj W.en W.tsE W.ts W.sig W.dat W.tsAnc where
  adj_ne_en := W.ne_of (by simp)
  adj_ne_eAnc := W.ne_of (by simp)
  en_ne_eAnc := W.ne_of (by simp)
  inj_φ := by rw [← W.nw_eq_sumElim]; exact W.nw_injective
  inj_anc := fun _ _ h' => by have := W.inj h'; simpa using this
  adj_ne_φ := fun x => by rw [← W.nw_eq_sumElim]; exact W.ne_of (by simp)
  en_ne_φ := fun x => by rw [← W.nw_eq_sumElim]; exact W.ne_of (by simp)
  eAnc_ne_φ := fun x => by rw [← W.nw_eq_sumElim]; exact W.ne_of (by simp)
  adj_ne_anc := fun _ => W.ne_of (by simp)
  en_ne_anc := fun _ => W.ne_of (by simp)
  eAnc_ne_anc := fun _ => W.ne_of (by simp)
  φ_ne_anc := fun x _ => by rw [← W.nw_eq_sumElim]; exact W.ne_of (by simp)

end NodeWiresC

/-- Computable colour preparation gate list on `ColWiresC`. -/
def colPrepWC {ι : Type} {h j nW : ℕ} {CW CD : Type}
    (W : ColWiresC ι h j nW CW CD (Prop21.ColAnc h)) (cA : Bool → Fin h → Bool) : List (Gate ι) :=
  Prop21.prepLG cA W.adj (W.qX Prog.gW) (W.qX ∘ Prog.pG) (W.qX ∘ Prog.rG)
    (fun k => W.qX (Prog.pW (.inr k))) (W.qX ∘ Prog.rI)

/-- Computable colour test gate list on `ColWiresC` (using `colQGComp`). -/
def colTestWC {ι : Type} [DecidableEq ι] {h j nW : ℕ} {CW CD : Type}
    (W : ColWiresC ι h j nW CW CD (Prop21.ColAnc h)) (cA : Bool → Fin h → Bool) : List (Gate ι) :=
  colQGComp cA W.adj (W.brOut 0) (W.p ∘ Sum.inl) (W.r ∘ Sum.inl) W.colOut W.colAnc

/-- Computable child-mode setup gate list on `ColWiresC`. -/
def colChMdWC {ι : Type} {h j nW : ℕ} {CW CD : Type}
    (W : ColWiresC ι h j nW CW CD (Prop21.ColAnc h)) : List (Gate ι) :=
  Prop21.chMdG W.colOut W.g W.chAdj W.chEn

lemma colPrepWC_eq {ι : Type} [Fintype ι] [DecidableEq ι] {h j nW : ℕ} {CW CD : Type}
    [Fintype CW] (W : ColWiresC ι h j nW CW CD (Prop21.ColAnc h))
    (hnW : nW = Fintype.card (Prog.WN h j CW)) (cA : Bool → Fin h → Bool) :
    colPrepWC W cA = Prop21.colPrepW (W.toColWires hnW) cA := rfl

lemma colTestWC_eq {ι : Type} [Fintype ι] [DecidableEq ι] {h j nW : ℕ} {CW CD : Type}
    [Fintype CW] (W : ColWiresC ι h j nW CW CD (Prop21.ColAnc h))
    (hnW : nW = Fintype.card (Prog.WN h j CW)) (cA : Bool → Fin h → Bool) :
    colTestWC W cA = Prop21.colTestW (W.toColWires hnW) cA :=
  colQGComp_eq cA W.adj (W.brOut 0) (W.p ∘ Sum.inl) (W.r ∘ Sum.inl) W.colOut W.colAnc

lemma colChMdWC_eq {ι : Type} [Fintype ι] [DecidableEq ι] {h j nW : ℕ} {CW CD : Type}
    [Fintype CW] (W : ColWiresC ι h j nW CW CD (Prop21.ColAnc h))
    (hnW : nW = Fintype.card (Prog.WN h j CW)) :
    colChMdWC W = Prop21.colChMdW (W.toColWires hnW) := rfl

/-- Computable pre-step Walsh seed table indexed by `Fin (rSeedC q h)`. -/
def preSeedTableC {q : ℕ} (hq : 4095 ≤ q) {h Lr Lc Lin : ℕ}
    (P : Bits (Fin Lr) → Bits (Fin Lc) → Bits (Fin Lin) → Round.FDesc (polyWalshFamC q) (h + 1))
    (r : Bits (Fin Lr)) (c : Bits (Fin Lc)) (a' : Bits (Fin (Lin + 1))) :
    Bits (Fin (rSeedC q h)) :=
  fun i =>
    let i' : Fin ((polyWalshFamC q).r h) := ⟨i.1, (rSeedC_eq hq h) ▸ i.2⟩
    if a' (Fin.last Lin) then (P r c (Fin.init a')).1.1 i' else (P r c (Fin.init a')).1.2 i'

/-- Computable post-step Walsh seed table indexed by `Fin (rSeedC q h)`. -/
def postSeedTableC {q : ℕ} (hq : 4095 ≤ q) {h Lr Lc Lin : ℕ}
    (P : Bits (Fin Lr) → Bits (Fin Lc) → Bits (Fin Lin) → Round.FDesc (polyWalshFamC q) (h + 1))
    (r : Bits (Fin Lr)) (c : Bits (Fin Lc)) (a' : Bits (Fin (Lin + 1))) :
    Bits (Fin (rSeedC q h)) :=
  fun i =>
    let i' : Fin ((polyWalshFamC q).r h) := ⟨i.1, (rSeedC_eq hq h) ▸ i.2⟩
    if a' (Fin.last Lin) then (P r c (Fin.init a')).1.2 i' else (P r c (Fin.init a')).1.1 i'

/-- Computable pre-step coherent Walsh basis-word gate list (`isPost = false`). -/
def preWalshGatesC (q : ℕ) (hq : 4095 ≤ q) (h : ℕ) (hh : h < Depth.kk q + 1)
    {Lr Lc Lin Kper wP scrCall : ℕ} {ι : Type}
    (W : NodeWiresC q h Lr Lc Lin Kper wP scrCall ι)
    (P : Bits (Fin Lr) → Bits (Fin Lc) → Bits (Fin Lin) → Round.FDesc (polyWalshFamC q) (h + 1)) :
    List (Gate ι) :=
  walshWordWrapC q hq h hh W.walshPhi W.en false
    (Prop21.extRead W.gAdj W.labC W.wEc W.wWork W.wAcc W.wSeed (preSeedTableC hq P))

/-- Computable post-step coherent Walsh basis-word gate list (`isPost = true`). -/
def postWalshGatesC (q : ℕ) (hq : 4095 ≤ q) (h : ℕ) (hh : h < Depth.kk q + 1)
    {Lr Lc Lin Kper wP scrCall : ℕ} {ι : Type}
    (W : NodeWiresC q h Lr Lc Lin Kper wP scrCall ι)
    (P : Bits (Fin Lr) → Bits (Fin Lc) → Bits (Fin Lin) → Round.FDesc (polyWalshFamC q) (h + 1)) :
    List (Gate ι) :=
  walshWordWrapC q hq h hh W.walshPhi W.en true
    (Prop21.extRead W.gAdj W.labC W.wEc W.wWork W.wAcc W.wSeed (postSeedTableC hq P))

/-- **Pure computable `CircuitDesc` four-scale node assembly `nodeAssembleDesc`** (mirroring
`Prop21.nodeAssemble` with zero noncomputable choices). -/
def nodeAssembleDesc (q : ℕ) (hq : 4095 ≤ q) (h : ℕ) (hh : h < Depth.kk q + 1)
    {Lr Lc Lin Kper wP scrCall : ℕ} {ι : Type} [DecidableEq ι]
    (W : NodeWiresC q h Lr Lc Lin Kper wP scrCall ι)
    (P : Bits (Fin Lr) → Bits (Fin Lc) → Bits (Fin Lin) → Round.FDesc (polyWalshFamC q) (h + 1))
    (dCall : Fin (2 ^ Round.hcL q h) → Fin 3 → CircuitDesc ι) : CircuitDesc ι :=
  let preList : List (Gate ι) :=
    Prop21.gSplitAdj W.gIn W.adj W.gAdj ++
    Prop21.revSwapPend W.adj W.resFlat ++
    Circ.hReg W.sel ++
    Prop21.selSignFlagG W.en W.sel W.flag4 (W.selAnc 0) (W.selAnc 1) (W.selAnc 2) ++
    preWalshGatesC q hq h hh W P ++
    Prop21.preGradeG W.adj W.en W.grade (W.gradeAnc 0) (W.gradeAnc 1)
  let loopDesc : CircuitDesc ι :=
    circSeqFinDesc fun τ : Fin (2 ^ Round.hcL q h) =>
      timeSlotDesc (eWNCompL q h) W.adj W.en W.tsE (Prop21.colAtSlot q h τ) W.ts W.sig W.tsAnc
        (colourStepDesc W.colWiresC (eWNCompL q h)
          (colPrepWC W.colWiresC (Prop21.colAtSlot q h τ))
          (colTestWC W.colWiresC (Prop21.colAtSlot q h τ))
          (colChMdWC W.colWiresC)
          (dCall τ))
  let postList : List (Gate ι) :=
    Prop21.postGradeG W.adj W.en W.grade (W.gradeAnc 0) (W.gradeAnc 1) ++
    postWalshGatesC q hq h hh W P ++
    Circ.hReg W.sel ++
    (Prop21.gSplitAdj W.gIn W.adj W.gAdj).reverse
  .seq (.seq (.gates preList) loopDesc) (.gates postList)

lemma nodeAssembleDesc_noCrossDep (q : ℕ) (hq : 4095 ≤ q) (h : ℕ) (hh : h < Depth.kk q + 1)
    {Lr Lc Lin Kper wP scrCall : ℕ} {ι : Type} [DecidableEq ι]
    (W : NodeWiresC q h Lr Lc Lin Kper wP scrCall ι)
    (P : Bits (Fin Lr) → Bits (Fin Lc) → Bits (Fin Lin) → Round.FDesc (polyWalshFamC q) (h + 1))
    {dCall : Fin (2 ^ Round.hcL q h) → Fin 3 → CircuitDesc ι}
    (hnc : ∀ τ d, (dCall τ d).NoCrossDep) :
    (nodeAssembleDesc q hq h hh W P dCall).NoCrossDep :=
  ⟨⟨trivial, circSeqFinDesc_noCrossDep fun τ =>
    timeSlotDesc_noCrossDep (eWNCompL q h) _ _ _ _ _ _ _
      (colourStepDesc_noCrossDep W.colWiresC (eWNCompL q h) _ _ _ (hnc τ))⟩, trivial⟩

lemma nodeAssembleDesc_circ (q : ℕ) (hq : 4095 ≤ q) (h : ℕ) (hh : h < Depth.kk q + 1)
    {Lr Lc Lin Kper wP scrCall : ℕ} {ι : Type} [DecidableEq ι]
    (W : NodeWiresC q h Lr Lc Lin Kper wP scrCall ι)
    (P : Bits (Fin Lr) → Bits (Fin Lc) → Bits (Fin Lin) → Round.FDesc (polyWalshFamC q) (h + 1))
    {dCall : Fin (2 ^ Round.hcL q h) → Fin 3 → CircuitDesc ι}
    (hnc : ∀ τ d, (dCall τ d).NoCrossDep) :
    (nodeAssembleDesc q hq h hh W P dCall).circ =
      ((Circ.ofList
        (Prop21.gSplitAdj W.gIn W.adj W.gAdj ++
         Prop21.revSwapPend W.adj W.resFlat ++
         Circ.hReg W.sel ++
         Prop21.selSignFlagG W.en W.sel W.flag4 (W.selAnc 0) (W.selAnc 1) (W.selAnc 2) ++
         preWalshGatesC q hq h hh W P ++
         Prop21.preGradeG W.adj W.en W.grade (W.gradeAnc 0) (W.gradeAnc 1))).seq
        (Prop21.circSeqFin fun τ : Fin (2 ^ Round.hcL q h) =>
          (timeSlotDesc (eWNCompL q h) W.adj W.en W.tsE (Prop21.colAtSlot q h τ) W.ts W.sig W.tsAnc
            (colourStepDesc W.colWiresC (eWNCompL q h)
              (colPrepWC W.colWiresC (Prop21.colAtSlot q h τ))
              (colTestWC W.colWiresC (Prop21.colAtSlot q h τ))
              (colChMdWC W.colWiresC)
              (dCall τ))).circ)).seq
      (Circ.ofList
        (Prop21.postGradeG W.adj W.en W.grade (W.gradeAnc 0) (W.gradeAnc 1) ++
         postWalshGatesC q hq h hh W P ++
         Circ.hReg W.sel ++
         (Prop21.gSplitAdj W.gIn W.adj W.gAdj).reverse)) := by
  unfold nodeAssembleDesc
  have hloop_nc : (circSeqFinDesc fun τ : Fin (2 ^ Round.hcL q h) =>
      timeSlotDesc (eWNCompL q h) W.adj W.en W.tsE (Prop21.colAtSlot q h τ) W.ts W.sig W.tsAnc
        (colourStepDesc W.colWiresC (eWNCompL q h)
          (colPrepWC W.colWiresC (Prop21.colAtSlot q h τ))
          (colTestWC W.colWiresC (Prop21.colAtSlot q h τ))
          (colChMdWC W.colWiresC) (dCall τ))).NoCrossDep :=
    circSeqFinDesc_noCrossDep fun τ =>
      timeSlotDesc_noCrossDep (eWNCompL q h) _ _ _ _ _ _ _
        (colourStepDesc_noCrossDep W.colWiresC (eWNCompL q h) _ _ _ (hnc τ))
  rw [CircuitDesc.circ_seq _ _ (by simp [CircuitDesc.NoCrossDep]),
    CircuitDesc.circ_seq _ _ hloop_nc, CircuitDesc.circ_gates, CircuitDesc.circ_gates,
    circSeqFinDesc_circ (fun τ => timeSlotDesc_noCrossDep (eWNCompL q h) _ _ _ _ _ _ _
      (colourStepDesc_noCrossDep W.colWiresC (eWNCompL q h) _ _ _ (hnc τ)))]

section NodeAssembleProofs

variable {q : ℕ} {hq : 4095 ≤ q} {h : ℕ} {hh : h < Depth.kk q + 1}
variable {Lr Lc Lin Kper wP scrCall : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι]

/-- Child unitary decoded from `P` via `decUCC` and `encBLC` at ambient state `z`. -/
noncomputable def nodeChildUC (hq : 4095 ≤ q)
    (P : Bits (Fin Lr) → Bits (Fin Lc) → Bits (Fin Lin) → Round.FDesc (polyWalshFamC q) (h + 1))
    (W : NodeWiresC q h Lr Lc Lin Kper wP scrCall ι) (z : Bits ι)
    (p r : Bits (Prog.FW (Round.hcL q h) (Round.jcL q h))) : Op (PWC q h) :=
  decUCC hq h ((P (z ∘ W.labR) (z ∘ W.labC) (z ∘ W.labIn)).2 (encBLC hq h p, encBLC hq h r))

/-- Pending phase-state operator consumed by slot `(τ, d)` after `revSwapPend`. -/
noncomputable def slotPendC (W : NodeWiresC q h Lr Lc Lin Kper wP scrCall ι)
    (slotQ : Bits (Fin (Lr + Lc + Lin)) → Fin (2 ^ Round.hcL q h) → Fin 3 → Fin Kper →
      Matrix (Fin (wP + wP)) (Fin (wP + wP)) (ZMod 2))
    (τ : Fin (2 ^ Round.hcL q h)) (d : Fin 3) : Op ι :=
  ((List.finRange Kper).map fun u =>
    Prop21.pendOne W.labAdj (W.res τ d u)
      (fun x => slotQ (Fin.init x) (if x (Fin.last (Lr + Lc + Lin)) then τ.rev else τ) d u)).prod

/-- Admissibility invariant provided to slot call `(τ, d)`. -/
def SlotAdmC (W : NodeWiresC q h Lr Lc Lin Kper wP scrCall ι)
    (τ : Fin (2 ^ Round.hcL q h)) (d : Fin 3) (z : Bits ι) : Prop :=
  Prop21.GoodG W.labR (Fin.snoc W.labIn W.adj) W.gAdj z ∧
  (∀ s : Fin scrCall, z (W.callScr s) = false) ∧
  (∀ u β, z (W.res τ d u β) = false)

/-- **Elementarity of `nodeAssembleDesc`**. -/
theorem nodeAssembleDesc_elem (W : NodeWiresC q h Lr Lc Lin Kper wP scrCall ι)
    (P : Bits (Fin Lr) → Bits (Fin Lc) → Bits (Fin Lin) → Round.FDesc (polyWalshFamC q) (h + 1))
    {dCall : Fin (2 ^ Round.hcL q h) → Fin 3 → CircuitDesc ι}
    (hnc : ∀ τ d, (dCall τ d).NoCrossDep) (hElem : ∀ τ d, (dCall τ d).circ.Elem) :
    (nodeAssembleDesc q hq h hh W P dCall).circ.Elem := by
  have hPreW : ∀ g ∈ preWalshGatesC q hq h hh W P, g.Elem :=
    walshWordWrapC_elem hq hh W.walshPhi_injective W.en_ne_walshPhi false
      (Prop21.extRead_elem W.extReadWires _)
  have hPostW : ∀ g ∈ postWalshGatesC q hq h hh W P, g.Elem :=
    walshWordWrapC_elem hq hh W.walshPhi_injective W.en_ne_walshPhi true
      (Prop21.extRead_elem W.extReadWires _)
  have hPre : ∀ g ∈
      Prop21.gSplitAdj W.gIn W.adj W.gAdj ++
      Prop21.revSwapPend W.adj W.resFlat ++
      Circ.hReg W.sel ++
      Prop21.selSignFlagG W.en W.sel W.flag4 (W.selAnc 0) (W.selAnc 1) (W.selAnc 2) ++
      preWalshGatesC q hq h hh W P ++
      Prop21.preGradeG W.adj W.en W.grade (W.gradeAnc 0) (W.gradeAnc 1), g.Elem :=
    Prop21.elem_append
      (Prop21.elem_append
        (Prop21.elem_append
          (Prop21.elem_append
            (Prop21.elem_append
              (Prop21.gSplitAdj_elem W.gSplitDisj)
              (Prop21.revSwapPend_elem W.resFlat_injective (fun _ _ _ => W.ne_of (by simp))))
            (Prop21.hReg_elem W.sel))
          (Prop21.selSignFlagG_elem W.selSignWires))
        hPreW)
      (Prop21.preGradeG_elem W.gradeWires)
  have hPost : ∀ g ∈
      Prop21.postGradeG W.adj W.en W.grade (W.gradeAnc 0) (W.gradeAnc 1) ++
      postWalshGatesC q hq h hh W P ++
      Circ.hReg W.sel ++
      (Prop21.gSplitAdj W.gIn W.adj W.gAdj).reverse, g.Elem :=
    Prop21.elem_append
      (Prop21.elem_append
        (Prop21.elem_append (Prop21.postGradeG_elem W.gradeWires) hPostW)
        (Prop21.hReg_elem W.sel))
      (Prop21.elem_reverse (Prop21.gSplitAdj_elem W.gSplitDisj))
  have hLoop : (Prop21.circSeqFin fun τ : Fin (2 ^ Round.hcL q h) =>
      (timeSlotDesc (eWNCompL q h) W.adj W.en W.tsE (Prop21.colAtSlot q h τ) W.ts W.sig W.tsAnc
        (colourStepDesc W.colWiresC (eWNCompL q h)
          (colPrepWC W.colWiresC (Prop21.colAtSlot q h τ))
          (colTestWC W.colWiresC (Prop21.colAtSlot q h τ))
          (colChMdWC W.colWiresC) (dCall τ))).circ).Elem := by
    refine Prop21.circSeqFin_elem _ fun τ => ?_
    have hnW := wnCardC_eq_WW4C q h
    have hCol : (colourStepDesc W.colWiresC (eWNCompL q h)
        (colPrepWC W.colWiresC (Prop21.colAtSlot q h τ))
        (colTestWC W.colWiresC (Prop21.colAtSlot q h τ))
        (colChMdWC W.colWiresC) (dCall τ)).circ.Elem := by
      have hP := Prop21.prepLG_spec (W.colWiresC.toColWires hnW) (Prop21.colAtSlot q h τ)
      have hQ := Prop21.colQG_spec (W.colWiresC.toColWires hnW) (Prop21.colAtSlot q h τ)
      have hM := Prop21.chMdG_spec (W.colWiresC.toColWires hnW)
      rw [← colPrepWC_eq W.colWiresC hnW] at hP
      rw [← colTestWC_eq W.colWiresC hnW] at hQ
      rw [← colChMdWC_eq W.colWiresC hnW] at hM
      exact (counts_colourStepDesc W.colWiresC (eWNCompL q h) hnW hP hQ hM (hnc τ) (hElem τ)).1
    exact timeSlotDesc_elem W.timeSlotDisjC
      (colourStepDesc_noCrossDep W.colWiresC (eWNCompL q h) _ _ _ (hnc τ)) hCol
  rw [nodeAssembleDesc_circ q hq h hh W P hnc]
  have h1 := Circ.elem_ofList hPre
  have h3 := Circ.elem_ofList hPost
  generalize Circ.ofList _ = c1 at h1 ⊢
  generalize Prop21.circSeqFin _ = c2 at hLoop ⊢
  generalize Circ.ofList _ = c3 at h3 ⊢
  exact (h1.seq hLoop).seq h3

/-- **Bundled elementarity and resource bounds for `nodeAssembleDesc`** (matching
`Prop21.counts_nodeAssemble` with `polyWalshCoherentSeedFamC`). -/
theorem counts_nodeAssembleDesc (W : NodeWiresC q h Lr Lc Lin Kper wP scrCall ι)
    (P : Bits (Fin Lr) → Bits (Fin Lc) → Bits (Fin Lin) → Round.FDesc (polyWalshFamC q) (h + 1))
    {dCall : Fin (2 ^ Round.hcL q h) → Fin 3 → CircuitDesc ι}
    {T_c : ℕ} {G_c : ℝ}
    (hnc : ∀ τ d, (dCall τ d).NoCrossDep)
    (hElem : ∀ τ d, (dCall τ d).circ.Elem)
    (hT : ∀ τ d, (dCall τ d).circ.tofCount ≤ T_c)
    (hG : ∀ τ d, ((dCall τ d).circ.opCount : ℝ) ≤ G_c) :
    (nodeAssembleDesc q hq h hh W P dCall).circ.Elem ∧
    nodeScrNC q h Lr Lc Lin scrCall ≤
      scrCall +
      2 * Fintype.card (Prog.WN (Round.hcL q h) (Round.jcL q h)
        (Round.WW4 (Round.gridExp q) (Round.hcL q) (Round.jcL q) h)) +
      4 * Round.hcL q h + 2 * polyWalshCoherentSeedFamC.C_seed * (q + 1) ^ 4 + 55 +
      2 * (2 ^ Lr * 2 ^ Lin) +
      ((polyWalshCoherentSeedFamC.fam q).r h + 2) * 2 ^ Lc ∧
    (nodeAssembleDesc q hq h hh W P dCall).circ.tofCount ≤
      3 * 2 ^ Round.hcL q h * T_c +
      2 ^ Round.hcL q h * (50 * Round.hcL q h + 6 * Round.jcL q h +
        16 * Fintype.card (Prog.WN (Round.hcL q h) (Round.jcL q h)
          (Round.WW4 (Round.gridExp q) (Round.hcL q) (Round.jcL q) h)) + 350) +
      6 * 2 ^ Round.hcL q h * Kper * wP +
      2 * polyWalshCoherentSeedFamC.C_seed * (q + 1) ^ 4 + 28 +
      2 * (2 ^ Lr * 2 ^ Lin) +
      4 * ((polyWalshCoherentSeedFamC.fam q).r h + 2) * 2 ^ Lc ∧
    ((nodeAssembleDesc q hq h hh W P dCall).circ.opCount : ℝ) ≤
      3 * (2 ^ Round.hcL q h : ℝ) * G_c +
      (2 ^ Round.hcL q h : ℝ) * (272 * (Round.hcL q h : ℝ) + 24 * (Round.jcL q h : ℝ) +
        48 * (Fintype.card (Prog.WN (Round.hcL q h) (Round.jcL q h)
          (Round.WW4 (Round.gridExp q) (Round.hcL q) (Round.jcL q) h)) : ℝ) + 1519) +
      18 * (2 ^ Round.hcL q h : ℝ) * (Kper : ℝ) * (wP : ℝ) +
      2 * (polyWalshCoherentSeedFamC.C_seed : ℝ) * ((q : ℝ) + 1) ^ 4 + 88 +
      6 * ((2 : ℝ) ^ Lr * (2 : ℝ) ^ Lin) +
      120 * (2 * ((polyWalshCoherentSeedFamC.fam q).r h + 2 : ℕ) : ℝ) * (2 : ℝ) ^ Lc +
      96 * (4 * ((polyWalshCoherentSeedFamC.fam q).r h : ℕ) : ℝ) *
        (((2 : ℝ) ^ Lr * (2 : ℝ) ^ Lc) / Real.logb 2 (2 + (2 : ℝ) ^ Lc) * (2 : ℝ) ^ Lin) := by
  have hrEq : rSeedC q h = (polyWalshCoherentSeedFamC.fam q).r h := rSeedC_eq hq h
  have hnW : wnCardC q h = Fintype.card (Prog.WN (Round.hcL q h) (Round.jcL q h) (WW4C q h)) :=
    wnCardC_eq_WW4C q h
  have hwnG : wnCardC q h = Fintype.card (Prog.WN (Round.hcL q h) (Round.jcL q h)
      (Round.WW4 (Round.gridExp q) (Round.hcL q) (Round.jcL q) h)) :=
    wnCardC_eq q h
  refine ⟨nodeAssembleDesc_elem W P hnc hElem,
    (nodeScrNC_eq hq hh Lr Lc Lin scrCall).trans_le
      (Prop21.nodeScrN_le polyWalshCoherentSeedFamC hq hh Lr Lc Lin scrCall), ?_, ?_⟩
  · -- Toffoli bound
    have hH0 : ((Circ.hReg W.sel).map Gate.tof).sum = 0 := by
      apply List.sum_eq_zero; intro x hx
      simp only [Circ.hReg, Circ.hLayer, List.map_map, List.mem_map] at hx
      obtain ⟨_, _, rfl⟩ := hx; rfl
    have hPreW : ((preWalshGatesC q hq h hh W P).map Gate.tof).sum ≤
        2 * ((polyWalshCoherentSeedFamC.fam q).r h + 2) * 2 ^ Lc +
          polyWalshCoherentSeedFamC.C_seed * (q + 1) ^ 4 := by
      unfold preWalshGatesC
      refine (tof_walshWordWrapC_le hq hh _ _ false _).trans ?_
      have h1 := Prop21.tof_extRead_le W.gAdj W.labC W.wEc W.wWork W.wAcc W.wSeed
        (preSeedTableC hq P)
      have h2 : 2 * (2 ^ Lc * rSeedC q h + 2 * 2 ^ Lc) =
          2 * ((polyWalshCoherentSeedFamC.fam q).r h + 2) * 2 ^ Lc := by rw [hrEq]; ring
      omega
    have hPostW : ((postWalshGatesC q hq h hh W P).map Gate.tof).sum ≤
        2 * ((polyWalshCoherentSeedFamC.fam q).r h + 2) * 2 ^ Lc +
          polyWalshCoherentSeedFamC.C_seed * (q + 1) ^ 4 := by
      unfold postWalshGatesC
      refine (tof_walshWordWrapC_le hq hh _ _ true _).trans ?_
      have h1 := Prop21.tof_extRead_le W.gAdj W.labC W.wEc W.wWork W.wAcc W.wSeed
        (postSeedTableC hq P)
      have h2 : 2 * (2 ^ Lc * rSeedC q h + 2 * 2 ^ Lc) =
          2 * ((polyWalshCoherentSeedFamC.fam q).r h + 2) * 2 ^ Lc := by rw [hrEq]; ring
      omega
    have hRev : ((Prop21.revSwapPend W.adj W.resFlat).map Gate.tof).sum ≤
        6 * 2 ^ Round.hcL q h * Kper * wP := by
      refine (Prop21.tof_revSwapPend_le W.adj W.resFlat).trans ?_
      have : 2 ^ Round.hcL q h * (3 * Kper) * (wP + wP) = 6 * 2 ^ Round.hcL q h * Kper * wP := by
        ring
      omega
    have hSlot : ∀ τ : Fin (2 ^ Round.hcL q h),
        (timeSlotDesc (eWNCompL q h) W.adj W.en W.tsE (Prop21.colAtSlot q h τ) W.ts W.sig W.tsAnc
          (colourStepDesc W.colWiresC (eWNCompL q h)
            (colPrepWC W.colWiresC (Prop21.colAtSlot q h τ))
            (colTestWC W.colWiresC (Prop21.colAtSlot q h τ))
            (colChMdWC W.colWiresC) (dCall τ))).circ.tofCount ≤
        3 * T_c + (50 * Round.hcL q h + 6 * Round.jcL q h + 16 * wnCardC q h + 350) := by
      intro τ
      rw [tofCount_timeSlotDesc (eWNCompL q h) _ _ _ _ _ _ _
        (colourStepDesc_noCrossDep W.colWiresC (eWNCompL q h) _ _ _ (hnc τ))]
      have hcol := tofCount_colourStepDesc_le W.colWiresC (eWNCompL q h)
        (colPrepWC W.colWiresC (Prop21.colAtSlot q h τ))
        (colTestWC W.colWiresC (Prop21.colAtSlot q h τ))
        (colChMdWC W.colWiresC) (hnc τ)
      have hsum : (∑ d : Fin 3, (dCall τ d).circ.tofCount) ≤ 3 * T_c := by
        simp only [Fin.sum_univ_three]
        have := hT τ 0; have := hT τ 1; have := hT τ 2; omega
      have hp : ((colPrepWC W.colWiresC (Prop21.colAtSlot q h τ)).map Gate.tof).sum ≤
          Round.hcL q h + Round.jcL q h :=
        Prop21.tof_prepLG_le _ _ _ _ _ _ _
      have hqT : ((colTestWC W.colWiresC (Prop21.colAtSlot q h τ)).map Gate.tof).sum ≤
          6 * Round.hcL q h + 8 := by
        rw [colTestWC_eq W.colWiresC hnW]
        exact Prop21.tof_colQG_le _ _ _ _ _ _ _
      have hm : ((colChMdWC W.colWiresC).map Gate.tof).sum = 0 := Prop21.tof_chMdG _ _ _ _
      omega
    have hLoop : (Prop21.circSeqFin fun τ : Fin (2 ^ Round.hcL q h) =>
        (timeSlotDesc (eWNCompL q h) W.adj W.en W.tsE (Prop21.colAtSlot q h τ) W.ts W.sig W.tsAnc
          (colourStepDesc W.colWiresC (eWNCompL q h)
            (colPrepWC W.colWiresC (Prop21.colAtSlot q h τ))
            (colTestWC W.colWiresC (Prop21.colAtSlot q h τ))
            (colChMdWC W.colWiresC) (dCall τ))).circ).tofCount ≤
        3 * 2 ^ Round.hcL q h * T_c +
        2 ^ Round.hcL q h * (50 * Round.hcL q h + 6 * Round.jcL q h + 16 * wnCardC q h + 350) := by
      rw [Prop21.circSeqFin_tofCount]
      calc ∑ τ : Fin (2 ^ Round.hcL q h), _
          ≤ ∑ _τ : Fin (2 ^ Round.hcL q h),
              (3 * T_c + (50 * Round.hcL q h + 6 * Round.jcL q h + 16 * wnCardC q h + 350)) :=
            Finset.sum_le_sum fun τ _ => hSlot τ
        _ = _ := by
            simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]; ring
    rw [nodeAssembleDesc_circ q hq h hh W P hnc]
    simp only [Circ.tofCount_seq, Circ.tofCount_ofList, List.map_append, List.sum_append,
      Prop21.tof_reverse, hH0, Prop21.tof_gSplitAdj]
    have hSsf := Prop21.tof_selSignFlagG_le W.en W.sel W.flag4 (W.selAnc 0) (W.selAnc 1) (W.selAnc 2)
    have hPreG := Prop21.tof_preGradeG_le W.adj W.en W.grade (W.gradeAnc 0) (W.gradeAnc 1)
    have hPostG := Prop21.tof_postGradeG_le W.adj W.en W.grade (W.gradeAnc 0) (W.gradeAnc 1)
    rw [← hwnG]
    have h2e : 2 * polyWalshCoherentSeedFamC.C_seed * (q + 1) ^ 4 =
        polyWalshCoherentSeedFamC.C_seed * (q + 1) ^ 4 +
          polyWalshCoherentSeedFamC.C_seed * (q + 1) ^ 4 := by ring
    have h4r : 4 * ((polyWalshCoherentSeedFamC.fam q).r h + 2) * 2 ^ Lc =
        2 * ((polyWalshCoherentSeedFamC.fam q).r h + 2) * 2 ^ Lc +
          2 * ((polyWalshCoherentSeedFamC.fam q).r h + 2) * 2 ^ Lc := by ring
    have h2g : 2 * (2 ^ Lr * 2 ^ Lin) = 2 ^ Lr * 2 ^ Lin + 2 ^ Lr * 2 ^ Lin := by ring
    omega
  · -- OpCount bound
    have hWalshLen : ∀ (isPost : Bool) (tb : Bits (Fin Lr) → Bits (Fin Lc) → Bits (Fin (Lin + 1)) →
        Bits (Fin (rSeedC q h))),
        ((walshWordWrapC q hq h hh W.walshPhi W.en isPost
          (Prop21.extRead W.gAdj W.labC W.wEc W.wWork W.wAcc W.wSeed tb)).length : ℝ) ≤
          (polyWalshCoherentSeedFamC.C_seed : ℝ) * ((q : ℝ) + 1) ^ 4 + 2 +
          120 * (((polyWalshCoherentSeedFamC.fam q).r h : ℝ) + 2) * (2 : ℝ) ^ Lc +
          96 * (2 * ((polyWalshCoherentSeedFamC.fam q).r h : ℝ)) *
            (((2 : ℝ) ^ Lr * (2 : ℝ) ^ Lc) / Real.logb 2 (2 + (2 : ℝ) ^ Lc) * (2 : ℝ) ^ Lin) := by
      intro isPost tb
      have h1 : ((walshWordWrapC q hq h hh W.walshPhi W.en isPost
          (Prop21.extRead W.gAdj W.labC W.wEc W.wWork W.wAcc W.wSeed tb)).length : ℝ) ≤
          2 * ((Prop21.extRead W.gAdj W.labC W.wEc W.wWork W.wAcc W.wSeed tb).length : ℝ) +
            (polyWalshCoherentSeedFamC.C_seed : ℝ) * ((q : ℝ) + 1) ^ 4 + 2 := by
        exact_mod_cast length_walshWordWrapC_le hq hh W.walshPhi W.en isPost _
      have h2 := Prop21.length_extRead_le W.gAdj W.labC W.wEc W.wWork W.wAcc W.wSeed tb
      have hpow : (2 : ℝ) ^ (Lin + 1) = 2 * (2 : ℝ) ^ Lin := by rw [pow_succ]; ring
      rw [hpow] at h2
      have hrEqR : (rSeedC q h : ℝ) = ((polyWalshCoherentSeedFamC.fam q).r h : ℝ) := by
        exact_mod_cast hrEq
      rw [hrEqR] at h2
      have hc_pos : (0 : ℝ) ≤ (2 : ℝ) ^ Lc := by positivity
      have hr_nn : (0 : ℝ) ≤ ((polyWalshCoherentSeedFamC.fam q).r h : ℝ) := Nat.cast_nonneg _
      nlinarith
    have hPreW : ((preWalshGatesC q hq h hh W P).length : ℝ) ≤ _ :=
      hWalshLen false (preSeedTableC hq P)
    have hPostW : ((postWalshGatesC q hq h hh W P).length : ℝ) ≤ _ :=
      hWalshLen true (postSeedTableC hq P)
    have hH : ((Circ.hReg W.sel).length : ℝ) = 4 := by
      have : (Circ.hReg W.sel).length = 4 := by simp [Circ.hReg, Circ.hLayer]
      exact_mod_cast this
    have hRev : ((Prop21.revSwapPend W.adj W.resFlat).length : ℝ) ≤
        18 * (2 ^ Round.hcL q h : ℝ) * (Kper : ℝ) * (wP : ℝ) := by
      have hn := Prop21.length_revSwapPend_le W.adj W.resFlat
      have hcast : ((3 * 2 ^ Round.hcL q h * (3 * Kper) * (wP + wP) : ℕ) : ℝ) =
          18 * (2 ^ Round.hcL q h : ℝ) * (Kper : ℝ) * (wP : ℝ) := by push_cast; ring
      have hr : ((Prop21.revSwapPend W.adj W.resFlat).length : ℝ) ≤
          ((3 * 2 ^ Round.hcL q h * (3 * Kper) * (wP + wP) : ℕ) : ℝ) := by exact_mod_cast hn
      linarith
    have hGS : ((Prop21.gSplitAdj W.gIn W.adj W.gAdj).length : ℝ) =
        3 * ((2 : ℝ) ^ Lr * (2 : ℝ) ^ Lin) := by
      rw [Prop21.length_gSplitAdj]; push_cast; ring
    have hSsf : ((Prop21.selSignFlagG W.en W.sel W.flag4 (W.selAnc 0) (W.selAnc 1) (W.selAnc 2)).length : ℝ) ≤
        36 := by exact_mod_cast Prop21.length_selSignFlagG_le W.en W.sel W.flag4 (W.selAnc 0) (W.selAnc 1) (W.selAnc 2)
    have hPreG : ((Prop21.preGradeG W.adj W.en W.grade (W.gradeAnc 0) (W.gradeAnc 1)).length : ℝ) ≤ 20 := by
      exact_mod_cast Prop21.length_preGradeG_le W.adj W.en W.grade (W.gradeAnc 0) (W.gradeAnc 1)
    have hPostG : ((Prop21.postGradeG W.adj W.en W.grade (W.gradeAnc 0) (W.gradeAnc 1)).length : ℝ) ≤ 20 := by
      exact_mod_cast Prop21.length_postGradeG_le W.adj W.en W.grade (W.gradeAnc 0) (W.gradeAnc 1)
    have hSlot : ∀ τ : Fin (2 ^ Round.hcL q h),
        ((timeSlotDesc (eWNCompL q h) W.adj W.en W.tsE (Prop21.colAtSlot q h τ) W.ts W.sig W.tsAnc
          (colourStepDesc W.colWiresC (eWNCompL q h)
            (colPrepWC W.colWiresC (Prop21.colAtSlot q h τ))
            (colTestWC W.colWiresC (Prop21.colAtSlot q h τ))
            (colChMdWC W.colWiresC) (dCall τ))).circ.opCount : ℝ) ≤
        3 * G_c + (272 * (Round.hcL q h : ℝ) + 24 * (Round.jcL q h : ℝ) +
          48 * (wnCardC q h : ℝ) + 1519) := by
      intro τ
      have hts := opCount_timeSlotDesc_le (eWNCompL q h) W.adj W.en W.tsE
        (Prop21.colAtSlot q h τ) W.ts W.sig W.tsAnc
        (colourStepDesc_noCrossDep W.colWiresC (eWNCompL q h)
          (colPrepWC W.colWiresC (Prop21.colAtSlot q h τ))
          (colTestWC W.colWiresC (Prop21.colAtSlot q h τ))
          (colChMdWC W.colWiresC) (hnc τ))
      have hcol := opCount_colourStepDesc_le W.colWiresC (eWNCompL q h)
        (colPrepWC W.colWiresC (Prop21.colAtSlot q h τ))
        (colTestWC W.colWiresC (Prop21.colAtSlot q h τ))
        (colChMdWC W.colWiresC) (hnc τ)
      have hp : (colPrepWC W.colWiresC (Prop21.colAtSlot q h τ)).length ≤
          6 * Round.hcL q h + 4 * Round.jcL q h :=
        Prop21.length_prepLG_le _ _ _ _ _ _ _
      have hqL : (colTestWC W.colWiresC (Prop21.colAtSlot q h τ)).length ≤
          36 * Round.hcL q h + 40 := by
        rw [colTestWC_eq W.colWiresC hnW]
        exact Prop21.length_colQG_le _ _ _ _ _ _ _
      have hm : (colChMdWC W.colWiresC).length = 3 := Prop21.length_chMdG _ _ _ _
      have hcomb : (timeSlotDesc (eWNCompL q h) W.adj W.en W.tsE (Prop21.colAtSlot q h τ) W.ts W.sig W.tsAnc
          (colourStepDesc W.colWiresC (eWNCompL q h)
            (colPrepWC W.colWiresC (Prop21.colAtSlot q h τ))
            (colTestWC W.colWiresC (Prop21.colAtSlot q h τ))
            (colChMdWC W.colWiresC) (dCall τ))).circ.opCount ≤
          (∑ d : Fin 3, (dCall τ d).circ.opCount) +
            (272 * Round.hcL q h + 24 * Round.jcL q h + 48 * wnCardC q h + 1519) := by
        omega
      have hr : ((timeSlotDesc (eWNCompL q h) W.adj W.en W.tsE (Prop21.colAtSlot q h τ) W.ts W.sig W.tsAnc
          (colourStepDesc W.colWiresC (eWNCompL q h)
            (colPrepWC W.colWiresC (Prop21.colAtSlot q h τ))
            (colTestWC W.colWiresC (Prop21.colAtSlot q h τ))
            (colChMdWC W.colWiresC) (dCall τ))).circ.opCount : ℝ) ≤
          (((∑ d : Fin 3, (dCall τ d).circ.opCount) +
            (272 * Round.hcL q h + 24 * Round.jcL q h + 48 * wnCardC q h + 1519) : ℕ) : ℝ) := by
        exact_mod_cast hcomb
      simp only [Fin.sum_univ_three, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat] at hr
      have h0 := hG τ 0; have h1 := hG τ 1; have h2 := hG τ 2
      linarith
    have hLoop : ((Prop21.circSeqFin fun τ : Fin (2 ^ Round.hcL q h) =>
        (timeSlotDesc (eWNCompL q h) W.adj W.en W.tsE (Prop21.colAtSlot q h τ) W.ts W.sig W.tsAnc
          (colourStepDesc W.colWiresC (eWNCompL q h)
            (colPrepWC W.colWiresC (Prop21.colAtSlot q h τ))
            (colTestWC W.colWiresC (Prop21.colAtSlot q h τ))
            (colChMdWC W.colWiresC) (dCall τ))).circ).opCount : ℝ) ≤
        3 * (2 ^ Round.hcL q h : ℝ) * G_c +
        (2 ^ Round.hcL q h : ℝ) * (272 * (Round.hcL q h : ℝ) + 24 * (Round.jcL q h : ℝ) +
          48 * (wnCardC q h : ℝ) + 1519) := by
      rw [Prop21.circSeqFin_opCount, Nat.cast_sum]
      calc ∑ τ : Fin (2 ^ Round.hcL q h), _
          ≤ ∑ _τ : Fin (2 ^ Round.hcL q h),
              (3 * G_c + (272 * (Round.hcL q h : ℝ) + 24 * (Round.jcL q h : ℝ) +
                48 * (wnCardC q h : ℝ) + 1519)) :=
            Finset.sum_le_sum fun τ _ => hSlot τ
        _ = _ := by
            simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
            push_cast; ring
    rw [nodeAssembleDesc_circ q hq h hh W P hnc]
    simp only [Circ.opCount_seq, Circ.opCount_ofList, List.length_append, List.length_reverse,
      Nat.cast_add, Nat.cast_ofNat]
    rw [← hwnG]
    have hC1 : 120 * (2 * (((polyWalshCoherentSeedFamC.fam q).r h : ℝ) + 2)) * (2 : ℝ) ^ Lc =
        120 * (((polyWalshCoherentSeedFamC.fam q).r h : ℝ) + 2) * (2 : ℝ) ^ Lc +
        120 * (((polyWalshCoherentSeedFamC.fam q).r h : ℝ) + 2) * (2 : ℝ) ^ Lc := by ring
    have hC2 : 96 * (4 * ((polyWalshCoherentSeedFamC.fam q).r h : ℝ)) *
          (((2 : ℝ) ^ Lr * (2 : ℝ) ^ Lc) / Real.logb 2 (2 + (2 : ℝ) ^ Lc) * (2 : ℝ) ^ Lin) =
        96 * (2 * ((polyWalshCoherentSeedFamC.fam q).r h : ℝ)) *
          (((2 : ℝ) ^ Lr * (2 : ℝ) ^ Lc) / Real.logb 2 (2 + (2 : ℝ) ^ Lc) * (2 : ℝ) ^ Lin) +
        96 * (2 * ((polyWalshCoherentSeedFamC.fam q).r h : ℝ)) *
          (((2 : ℝ) ^ Lr * (2 : ℝ) ^ Lc) / Real.logb 2 (2 + (2 : ℝ) ^ Lc) * (2 : ℝ) ^ Lin) := by
      ring
    rw [hC1, hC2]
    linarith

private lemma pendAll_split_slotsC (W : NodeWiresC q h Lr Lc Lin Kper wP scrCall ι)
    (slotQ : Bits (Fin (Lr + Lc + Lin)) → Fin (2 ^ Round.hcL q h) → Fin 3 → Fin Kper →
      Matrix (Fin (wP + wP)) (Fin (wP + wP)) (ZMod 2)) :
    Prop21.pendAll W.labAdj W.resFlat
      (fun x τ k => slotQ (Fin.init x) (if x (Fin.last (Lr + Lc + Lin)) then τ.rev else τ)
        (finProdFinEquiv.symm k).1 (finProdFinEquiv.symm k).2) =
    ((List.finRange (2 ^ Round.hcL q h)).map fun τ =>
      slotPendC W slotQ τ 0 * (slotPendC W slotQ τ 1 * slotPendC W slotQ τ 2)).prod := by
  let S := 2 ^ Round.hcL q h
  let f : Fin S × Fin (3 * Kper) → Op ι := fun p =>
    Prop21.pendOne W.labAdj (W.resFlat p.1 p.2)
      (fun x => slotQ (Fin.init x) (if x (Fin.last (Lr + Lc + Lin)) then p.1.rev else p.1)
        (finProdFinEquiv.symm p.2).1 (finProdFinEquiv.symm p.2).2)
  have hslot : ∀ τ : Fin S,
      slotPendC W slotQ τ 0 * (slotPendC W slotQ τ 1 * slotPendC W slotQ τ 2) =
        ((List.finRange 3 ×ˢ List.finRange Kper).map fun du => f (τ, finProdFinEquiv du)).prod := by
    intro τ
    have hfin3 : List.finRange 3 = [0, 1, 2] := by decide
    have hprod3 : List.finRange 3 ×ˢ List.finRange Kper =
        (List.finRange Kper).map (Prod.mk (0 : Fin 3)) ++
        ((List.finRange Kper).map (Prod.mk (1 : Fin 3)) ++
         (List.finRange Kper).map (Prod.mk (2 : Fin 3))) := by
      rw [hfin3]; simp [SProd.sprod, List.product]
    have hrf : ∀ (d : Fin 3) (u : Fin Kper),
        W.resFlat τ (finProdFinEquiv (d, u)) = W.res τ d u := fun d u =>
      funext fun β => by simp [NodeWiresC.resFlat]
    rw [hprod3, List.map_append, List.map_append, List.prod_append, List.prod_append]
    simp only [slotPendC, List.map_map, Function.comp_def, f, hrf, Equiv.symm_apply_apply]
  simp_rw [hslot]
  have hflat : ∀ (L : List (Fin S)),
      (L.map fun τ => ((List.finRange 3 ×ˢ List.finRange Kper).map
          fun du => f (τ, finProdFinEquiv du)).prod).prod =
        ((L.flatMap fun τ => (List.finRange 3 ×ˢ List.finRange Kper).map
          fun du => (τ, finProdFinEquiv du)).map f).prod := by
    intro L
    induction L with
    | nil => simp
    | cons τ L ih =>
      simp only [List.map_cons, List.prod_cons, List.flatMap_cons, List.map_append,
        List.prod_append, List.map_map, Function.comp_def, ih]
  rw [hflat]
  have hperm : ((List.finRange S).flatMap fun τ =>
      (List.finRange 3 ×ˢ List.finRange Kper).map fun du => (τ, finProdFinEquiv du)).Perm
      (List.finRange S ×ˢ List.finRange (3 * Kper)) := by
    have hnd1 : ((List.finRange S).flatMap fun τ =>
        (List.finRange 3 ×ˢ List.finRange Kper).map fun du => (τ, finProdFinEquiv du)).Nodup := by
      rw [List.nodup_flatMap]
      refine ⟨fun τ _ => ((List.nodup_finRange 3).product (List.nodup_finRange Kper)).map
        (fun a b hab => finProdFinEquiv.injective (Prod.mk.inj hab).2), ?_⟩
      refine (List.nodup_finRange S).pairwise_of_forall_ne fun τ₁ _ τ₂ _ hne => ?_
      rw [Function.onFun, List.disjoint_left]
      intro x hx1 hx2
      simp only [List.mem_map] at hx1 hx2
      obtain ⟨_, -, rfl⟩ := hx1; obtain ⟨_, -, h2⟩ := hx2
      exact hne (Prod.mk.inj h2).1.symm
    have hnd2 := (List.nodup_finRange S).product (List.nodup_finRange (3 * Kper))
    rw [List.perm_ext_iff_of_nodup hnd1 hnd2]
    intro p; rcases p with ⟨τ, k⟩
    simp only [List.mem_flatMap, List.mem_map]
    constructor
    · intro _; exact List.mem_product.2 ⟨List.mem_finRange _, List.mem_finRange _⟩
    · intro _
      exact ⟨τ, List.mem_finRange _, finProdFinEquiv.symm k,
        List.mem_product.2 ⟨List.mem_finRange _, List.mem_finRange _⟩,
        Prod.ext rfl (Equiv.apply_symm_apply finProdFinEquiv k)⟩
  exact (Prop21.pendAll_eq_perm W.resFlat_injective (fun a τ k β => W.labAdj_ne_res a τ _ _ β)
    _ hperm).symm

private lemma slotPendC_isPending (W : NodeWiresC q h Lr Lc Lin Kper wP scrCall ι)
    (hnW : wnCardC q h = Fintype.card (Prog.WN (Round.hcL q h) (Round.jcL q h) (WW4C q h)))
    (slotQ : Bits (Fin (Lr + Lc + Lin)) → Fin (2 ^ Round.hcL q h) → Fin 3 → Fin Kper →
      Matrix (Fin (wP + wP)) (Fin (wP + wP)) (ZMod 2))
    (τ : Fin (2 ^ Round.hcL q h)) (d : Fin 3) :
    Prop21.IsPendingOp (W.colWiresC.toColWires hnW) (fun v => ∃ u β, W.res τ d u β = v)
      (slotPendC W slotQ τ d) := by
  classical
  have hdisj : ∀ v, (∃ u β, W.res τ d u β = v) → ¬(W.colWiresC.toColWires hnW).Mut v := by
    rintro v ⟨u, β, rfl⟩ (⟨x, hx⟩ | ⟨a, ha⟩)
    · rcases x with w | c <;> exact W.ne_of (by simp) hx
    · exact W.ne_of (by simp) ha
  have hlab_nm : ∀ a, ¬(W.colWiresC.toColWires hnW).Mut (W.labAdj a) := by
    intro a hm
    obtain ⟨x, hx⟩ := W.labAdj_mem_inl a
    rcases hm with ⟨y, hy⟩ | ⟨y, hy⟩
    · rcases y with w | c <;> exact W.ne_of (by simp) (hy.trans hx)
    · exact W.ne_of (by simp) (hy.trans hx)
  unfold slotPendC
  generalize List.finRange Kper = L
  induction L with
  | nil => exact Prop21.IsPendingOp.one (W.colWiresC.toColWires hnW) _
  | cons u L ih =>
    simp only [List.map_cons, List.prod_cons]
    exact (Prop21.IsPendingOp.pend hdisj hlab_nm (fun β => ⟨u, β, rfl⟩) _).mul hdisj ih

private structure NodeBaseInvC (W : NodeWiresC q h Lr Lc Lin Kper wP scrCall ι)
    (hnW : wnCardC q h = Fintype.card (Prog.WN (Round.hcL q h) (Round.jcL q h) (WW4C q h)))
    (z : Bits ι) : Prop where
  gAdj     : Prop21.GoodG W.labR (Fin.snoc W.labIn W.adj) W.gAdj z
  res      : ∀ τ d u β, z (W.res τ d u β) = false
  selAnc   : ∀ s : Fin 3, z (W.selAnc s) = false
  gradeAnc : ∀ s : Fin 2, z (W.gradeAnc s) = false
  wMode    : ∀ k : Fin 2, z (W.wMode k) = false
  wSeed    : ∀ i, z (W.wSeed i) = false
  wTSeed   : ∀ t, z (W.wTSeed t) = false
  wEc      : ∀ c, z (W.wEc c) = false
  wWork    : ∀ p, z (W.wWork p) = false
  wAcc     : z W.wAcc = false
  tsE      : z W.tsE = false
  tsAnc    : ∀ a, z (W.tsAnc a) = false
  colClean : (W.colWiresC.toColWires hnW).CleanLocal z
  callScr  : ∀ s : Fin scrCall, z (W.callScr s) = false

private lemma nodeBaseInvC_of_agreeOff_nw4 (W : NodeWiresC q h Lr Lc Lin Kper wP scrCall ι)
    (hnW : wnCardC q h = Fintype.card (Prog.WN (Round.hcL q h) (Round.jcL q h) (WW4C q h)))
    {z z' : Bits ι} (hag : AgreeOff W.nw4 z z') (h' : NodeBaseInvC W hnW z') :
    NodeBaseInvC W hnW z := by
  have hEq : ∀ v, (∀ x, W.nw4 x ≠ v) → z v = z' v := fun v hv => hag v (fun ⟨x, hx⟩ => hv x hx)
  have hEq_inl : ∀ x, z (W.e (.inl x)) = z' (W.e (.inl x)) := fun x =>
    hEq _ (fun _ => W.ne_of (by simp))
  have hEq_res : ∀ τ d u β, z (W.res τ d u β) = z' (W.res τ d u β) := fun _ _ _ _ =>
    hEq _ (fun _ => W.ne_of (by simp))
  have hEq_scr : ∀ s, z (W.scr s) = z' (W.scr s) := fun _ =>
    hEq _ (fun _ => W.ne_of (by simp))
  refine
    { gAdj := fun r a' => ?_
      res := fun τ d u β => (hEq_res τ d u β).trans (h'.res τ d u β)
      selAnc := fun s => (hEq_scr _).trans (h'.selAnc s)
      gradeAnc := fun s => (hEq_scr _).trans (h'.gradeAnc s)
      wMode := fun k => (hEq_scr _).trans (h'.wMode k)
      wSeed := fun i => (hEq_scr _).trans (h'.wSeed i)
      wTSeed := fun t => (hEq_scr _).trans (h'.wTSeed t)
      wEc := fun c => (hEq_scr _).trans (h'.wEc c)
      wWork := fun p => (hEq_scr _).trans (h'.wWork p)
      wAcc := (hEq_scr _).trans h'.wAcc
      tsE := (hEq_scr _).trans h'.tsE
      tsAnc := fun a => (hEq_scr _).trans (h'.tsAnc a)
      colClean := fun a => (hEq_scr _).trans (h'.colClean a)
      callScr := fun s => (hEq_scr _).trans (h'.callScr s) }
  have hR : z ∘ W.labR = z' ∘ W.labR := funext fun i => hEq_inl _
  have hIn : z ∘ Fin.snoc W.labIn W.adj = z' ∘ Fin.snoc W.labIn W.adj := funext fun k =>
    Fin.lastCases (by simp only [Function.comp_apply, Fin.snoc_last]; exact hEq_inl _)
      (fun j => by simp only [Function.comp_apply, Fin.snoc_castSucc]; exact hEq_inl _) k
  rw [show z (W.gAdj (r, a')) = z' (W.gAdj (r, a')) from hEq_scr _, hR, hIn]
  exact h'.gAdj r a'

private lemma nodeBaseInvC_of_agreeOff_nw (W : NodeWiresC q h Lr Lc Lin Kper wP scrCall ι)
    (hnW : wnCardC q h = Fintype.card (Prog.WN (Round.hcL q h) (Round.jcL q h) (WW4C q h)))
    {z z' : Bits ι} (hag : AgreeOff W.nw z z') (h' : NodeBaseInvC W hnW z') :
    NodeBaseInvC W hnW z :=
  nodeBaseInvC_of_agreeOff_nw4 W hnW
    (fun v hv => hag v (fun ⟨x, hx⟩ => hv ⟨.inr (.inr x), hx⟩)) h'

private lemma nodeBaseInvC_gSplitAdj (W : NodeWiresC q h Lr Lc Lin Kper wP scrCall ι)
    (hnW : wnCardC q h = Fintype.card (Prog.WN (Round.hcL q h) (Round.jcL q h) (WW4C q h)))
    {Kc : Type*} {E : Matrix (Bits ι) Kc ℂ} (hE : ∀ z k, E z k ≠ 0 → W.Good z) :
    ∀ z k, (Circ.listOp (Prop21.gSplitAdj W.gIn W.adj W.gAdj) * E) z k ≠ 0 →
      NodeBaseInvC W hnW z := by
  intro z k hz
  rw [Circ.listOp_classical _ (Prop21.gSplitAdj_classical W.gIn W.adj W.gAdj),
    Matrix.mul_apply] at hz
  obtain ⟨y, -, hy⟩ := Finset.exists_ne_zero_of_sum_ne_zero hz
  have hml := left_ne_zero_of_mul hy
  rw [mono_apply] at hml
  split_ifs at hml with hzy
  · subst hzy
    have hEy := hE y k (right_ne_zero_of_mul hy)
    have hOff : ∀ v, (∀ p, W.gAdj p ≠ v) →
        Circ.listFn (Prop21.gSplitAdj W.gIn W.adj W.gAdj) y v = y v :=
      (Prop21.listFn_gSplitAdj W.gSplitDisj y (fun p => hEy.2.2 (.inl p))).2
    exact
      { gAdj := Prop21.listFn_gSplitAdj_goodG W.gSplitDisj (fun _ _ => W.ne_of (by simp))
          (fun _ _ => W.ne_of (by simp)) y hEy.1 (fun p => hEy.2.2 (.inl p))
        res := fun τ d u β => (hOff (W.res τ d u β) (fun _ => W.ne_of (by simp))).trans (hEy.2.1 τ d u β)
        selAnc := fun s => (hOff (W.selAnc s) (fun _ => W.ne_of (by simp))).trans (hEy.2.2 _)
        gradeAnc := fun s => (hOff (W.gradeAnc s) (fun _ => W.ne_of (by simp))).trans (hEy.2.2 _)
        wMode := fun k => (hOff (W.wMode k) (fun _ => W.ne_of (by simp))).trans (hEy.2.2 _)
        wSeed := fun i => (hOff (W.wSeed i) (fun _ => W.ne_of (by simp))).trans (hEy.2.2 _)
        wTSeed := fun t => (hOff (W.wTSeed t) (fun _ => W.ne_of (by simp))).trans (hEy.2.2 _)
        wEc := fun c => (hOff (W.wEc c) (fun _ => W.ne_of (by simp))).trans (hEy.2.2 _)
        wWork := fun p => (hOff (W.wWork p) (fun _ => W.ne_of (by simp))).trans (hEy.2.2 _)
        wAcc := (hOff W.wAcc (fun _ => W.ne_of (by simp))).trans (hEy.2.2 _)
        tsE := (hOff W.tsE (fun _ => W.ne_of (by simp))).trans (hEy.2.2 _)
        tsAnc := fun a => (hOff (W.tsAnc a) (fun _ => W.ne_of (by simp))).trans (hEy.2.2 _)
        colClean := fun a => (hOff (W.colAnc _) (fun _ => W.ne_of (by simp))).trans (hEy.2.2 _)
        callScr := fun s => (hOff (W.callScr s) (fun _ => W.ne_of (by simp))).trans (hEy.2.2 _) }
  · exact absurd rfl hml

private noncomputable def nodeHSelOpC (W : NodeWiresC q h Lr Lc Lin Kper wP scrCall ι) : Op ι :=
  Colour.blk W.nw4 (fun _ => Logical.HcG 4 (Unit ⊕ Prog.NW _ _ _ _))

private noncomputable def nodeSsfOpC (W : NodeWiresC q h Lr Lc Lin Kper wP scrCall ι) : Op ι :=
  Colour.blk W.nw4 (fun z => selOpG fun b : Bits (Fin 4) =>
    (if z W.en && Node.negB b then -1 else 1 : ℂ) •
      (if z W.en && Node.flagB b then (Logical.flagFlip : Op (Unit ⊕ Prog.NW _ _ _ _)) else 1))

private noncomputable def nodePreWOpC (W : NodeWiresC q h Lr Lc Lin Kper wP scrCall ι)
    (P : Bits (Fin Lr) → Bits (Fin Lc) → Bits (Fin Lin) → Round.FDesc (polyWalshFamC q) (h + 1)) :
    Op ι :=
  Colour.blk W.nw fun z =>
    if z W.en then
      liftOp Prog.dN
        (if z W.adj then (polyWalshFamC q).V h (P (z ∘ W.labR) (z ∘ W.labC) (z ∘ W.labIn)).1.1
         else (polyWalshFamC q).V h (P (z ∘ W.labR) (z ∘ W.labC) (z ∘ W.labIn)).1.2)
    else 1

private noncomputable def nodePreGOpC (W : NodeWiresC q h Lr Lc Lin Kper wP scrCall ι) : Op ι :=
  Colour.blk W.nw fun z =>
    if z W.en then (if z W.adj then (Prog.PhG : Op (Prog.NW _ _ _ _))ᴴ else Prog.XG) else 1

private noncomputable def nodePostGOpC (W : NodeWiresC q h Lr Lc Lin Kper wP scrCall ι) : Op ι :=
  Colour.blk W.nw fun z =>
    if z W.en then (if z W.adj then (Prog.XG : Op (Prog.NW _ _ _ _)) else Prog.PhG) else 1

private noncomputable def nodePostWOpC (W : NodeWiresC q h Lr Lc Lin Kper wP scrCall ι)
    (P : Bits (Fin Lr) → Bits (Fin Lc) → Bits (Fin Lin) → Round.FDesc (polyWalshFamC q) (h + 1)) :
    Op ι :=
  Colour.blk W.nw fun z =>
    if z W.en then
      liftOp Prog.dN
        (if z W.adj then ((polyWalshFamC q).V h (P (z ∘ W.labR) (z ∘ W.labC) (z ∘ W.labIn)).1.2)ᴴ
         else ((polyWalshFamC q).V h (P (z ∘ W.labR) (z ∘ W.labC) (z ∘ W.labIn)).1.1)ᴴ)
    else 1

private noncomputable def nodeStepSlotC (hq : 4095 ≤ q)
    (W : NodeWiresC q h Lr Lc Lin Kper wP scrCall ι)
    (P : Bits (Fin Lr) → Bits (Fin Lc) → Bits (Fin Lin) → Round.FDesc (polyWalshFamC q) (h + 1))
    (τ : Fin (2 ^ Round.hcL q h)) : Op ι :=
  Prop21.stepOpG W.adj W.en (Prop21.colAtSlot q h τ)
    (fun z => Prog.pieceW4 (nodeChildUC hq P W z)
      (Prop21.colAtSlot q h τ (z W.adj)) (Node.σOf (z ∘ W.sel)))
    W.ts W.sig W.dat

private noncomputable def nodeRemPendC (W : NodeWiresC q h Lr Lc Lin Kper wP scrCall ι)
    (slotQ : Bits (Fin (Lr + Lc + Lin)) → Fin (2 ^ Round.hcL q h) → Fin 3 → Fin Kper →
      Matrix (Fin (wP + wP)) (Fin (wP + wP)) (ZMod 2))
    (k : ℕ) : Op ι :=
  (((List.finRange (2 ^ Round.hcL q h)).drop k).map fun τ =>
    slotPendC W slotQ τ 0 * (slotPendC W slotQ τ 1 * slotPendC W slotQ τ 2)).prod

private lemma walshTargetOp_eq_blk_nwC {CW : Type} [Fintype CW] [DecidableEq CW]
    {nw : Prog.NW (Round.hcL q h) (Round.jcL q h) CW
      (Prog.DW (Depth.bexp q) (Round.hcL q) (Round.jcL q) h) → ι}
    (hnw : Function.Injective nw) (en : ι) (isPost : Bool)
    (s : Bits ι → Bits (Fin ((polyWalshCoherentSeedFamC.fam q).r h))) :
    Prop21.walshTargetOp polyWalshCoherentSeedFamC (fun d => nw (Prog.dN d)) en isPost s =
      Colour.blk nw (fun z =>
        if z en then
          liftOp Prog.dN
            (if isPost then ((polyWalshFamC q).V h (s z))ᴴ else (polyWalshFamC q).V h (s z))
        else 1) := by
  have h1 : Prop21.walshTargetOp polyWalshCoherentSeedFamC (fun d => nw (Prog.dN d)) en isPost s =
      Colour.blk (nw ∘ Prog.dN) (fun z =>
        if z en then
          (if isPost then ((polyWalshFamC q).V h (s z))ᴴ else (polyWalshFamC q).V h (s z))
        else 1) := by
    ext z' z; simp [Prop21.walshTargetOp, Colour.blk_apply, polyWalshCoherentSeedFamC]; rfl
  rw [h1, Prop21.blk_comp_eq_liftOp hnw Prog.dN_injective]
  congr 1; funext z
  cases z en <;> simp [liftOp_one Prog.dN_injective]

private lemma listOp_preWalshGatesC_mul (W : NodeWiresC q h Lr Lc Lin Kper wP scrCall ι)
    (hnW : wnCardC q h = Fintype.card (Prog.WN (Round.hcL q h) (Round.jcL q h) (WW4C q h)))
    (P : Bits (Fin Lr) → Bits (Fin Lc) → Bits (Fin Lin) → Round.FDesc (polyWalshFamC q) (h + 1))
    {Kc : Type*} (X : Matrix (Bits ι) Kc ℂ) (hX : ∀ z k, X z k ≠ 0 → NodeBaseInvC W hnW z) :
    Circ.listOp (preWalshGatesC q hq h hh W P) * X = nodePreWOpC W P * X := by
  have hfr : Circ.Frame
      (Prop21.extRead W.gAdj W.labC W.wEc W.wWork W.wAcc W.wSeed (preSeedTableC hq P))
      (fun v =>
        (∀ d, (W.walshPhi ∘ walshShiftC hq h) (.inl (.inr (.inr d))) ≠ v) ∧
        (∀ k, (W.walshPhi ∘ walshShiftC hq h) (.inl (.inl k)) ≠ v) ∧
        (∀ t, (W.walshPhi ∘ walshShiftC hq h) (.inr t) ≠ v)) :=
    (Prop21.extRead_frame _ _ _ _ _ _ _).mono fun v hv => by
      rcases hv with ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ | rfl | ⟨_, rfl⟩ <;>
        exact ⟨fun _ => W.ne_of (by simp), fun _ => W.ne_of (by simp), fun _ => W.ne_of (by simp)⟩
  unfold preWalshGatesC
  rw [walshWordWrapC_eq, Prop21.listOp_walshWordWrap_mul polyWalshCoherentSeedFamC hq hh
    (W.walshPhi_injective.comp (walshShiftC hq h).injective)
    (fun x => W.en_ne_walshPhi _) false (Prop21.extRead_classical _ _ _ _ _ _ _) hfr
    (fun z => if z W.adj then (P (z ∘ W.labR) (z ∘ W.labC) (z ∘ W.labIn)).1.1
      else (P (z ∘ W.labR) (z ∘ W.labC) (z ∘ W.labIn)).1.2)
    (fun z k hz => by
      have hB := hX z k hz
      refine ⟨hB.wMode, hB.wTSeed, fun i => ?_⟩
      have hfn := (Prop21.listFn_extRead W.extReadWires (preSeedTableC hq P) (z ∘ W.labR)
        (z ∘ Fin.snoc W.labIn W.adj) z (fun r a => hB.gAdj.symm_eq r a)
        hB.wEc hB.wWork hB.wAcc).1 ((finCongr (rSeedC_eq hq h)).symm i)
      change Circ.listFn _ z (W.wSeed ((finCongr (rSeedC_eq hq h)).symm i)) = _
      rw [hfn, hB.wSeed _, Bool.false_xor]
      have hinit : Fin.init (z ∘ Fin.snoc W.labIn W.adj) = z ∘ W.labIn := by
        funext j; simp [Fin.init]
      have hi : (⟨((finCongr (rSeedC_eq hq h)).symm i).1,
          Nat.lt_of_lt_of_eq ((finCongr (rSeedC_eq hq h)).symm i).2 (rSeedC_eq hq h)⟩ :
          Fin ((polyWalshFamC q).r h)) = i := Fin.ext rfl
      simp only [preSeedTableC, Function.comp_apply, Fin.snoc_last, hinit]
      cases z W.adj <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> exact congrArg _ hi)]
  congr 1
  unfold nodePreWOpC
  have hw := walshTargetOp_eq_blk_nwC (q := q) (h := h) W.nw_injective W.en false
    (fun z => if z W.adj then (P (z ∘ W.labR) (z ∘ W.labC) (z ∘ W.labIn)).1.1
      else (P (z ∘ W.labR) (z ∘ W.labC) (z ∘ W.labIn)).1.2)
  refine hw.trans ?_
  congr 1; funext z
  cases z W.en
  · rfl
  · cases z W.adj <;> rfl

private lemma listOp_postWalshGatesC_mul (W : NodeWiresC q h Lr Lc Lin Kper wP scrCall ι)
    (hnW : wnCardC q h = Fintype.card (Prog.WN (Round.hcL q h) (Round.jcL q h) (WW4C q h)))
    (P : Bits (Fin Lr) → Bits (Fin Lc) → Bits (Fin Lin) → Round.FDesc (polyWalshFamC q) (h + 1))
    {Kc : Type*} (X : Matrix (Bits ι) Kc ℂ) (hX : ∀ z k, X z k ≠ 0 → NodeBaseInvC W hnW z) :
    Circ.listOp (postWalshGatesC q hq h hh W P) * X = nodePostWOpC W P * X := by
  have hfr : Circ.Frame
      (Prop21.extRead W.gAdj W.labC W.wEc W.wWork W.wAcc W.wSeed (postSeedTableC hq P))
      (fun v =>
        (∀ d, (W.walshPhi ∘ walshShiftC hq h) (.inl (.inr (.inr d))) ≠ v) ∧
        (∀ k, (W.walshPhi ∘ walshShiftC hq h) (.inl (.inl k)) ≠ v) ∧
        (∀ t, (W.walshPhi ∘ walshShiftC hq h) (.inr t) ≠ v)) :=
    (Prop21.extRead_frame _ _ _ _ _ _ _).mono fun v hv => by
      rcases hv with ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ | rfl | ⟨_, rfl⟩ <;>
        exact ⟨fun _ => W.ne_of (by simp), fun _ => W.ne_of (by simp), fun _ => W.ne_of (by simp)⟩
  unfold postWalshGatesC
  rw [walshWordWrapC_eq, Prop21.listOp_walshWordWrap_mul polyWalshCoherentSeedFamC hq hh
    (W.walshPhi_injective.comp (walshShiftC hq h).injective)
    (fun x => W.en_ne_walshPhi _) true (Prop21.extRead_classical _ _ _ _ _ _ _) hfr
    (fun z => if z W.adj then (P (z ∘ W.labR) (z ∘ W.labC) (z ∘ W.labIn)).1.2
      else (P (z ∘ W.labR) (z ∘ W.labC) (z ∘ W.labIn)).1.1)
    (fun z k hz => by
      have hB := hX z k hz
      refine ⟨hB.wMode, hB.wTSeed, fun i => ?_⟩
      have hfn := (Prop21.listFn_extRead W.extReadWires (postSeedTableC hq P) (z ∘ W.labR)
        (z ∘ Fin.snoc W.labIn W.adj) z (fun r a => hB.gAdj.symm_eq r a)
        hB.wEc hB.wWork hB.wAcc).1 ((finCongr (rSeedC_eq hq h)).symm i)
      change Circ.listFn _ z (W.wSeed ((finCongr (rSeedC_eq hq h)).symm i)) = _
      rw [hfn, hB.wSeed _, Bool.false_xor]
      have hinit : Fin.init (z ∘ Fin.snoc W.labIn W.adj) = z ∘ W.labIn := by
        funext j; simp [Fin.init]
      have hi : (⟨((finCongr (rSeedC_eq hq h)).symm i).1,
          Nat.lt_of_lt_of_eq ((finCongr (rSeedC_eq hq h)).symm i).2 (rSeedC_eq hq h)⟩ :
          Fin ((polyWalshFamC q).r h)) = i := Fin.ext rfl
      simp only [postSeedTableC, Function.comp_apply, Fin.snoc_last, hinit]
      cases z W.adj <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> exact congrArg _ hi)]
  congr 1
  unfold nodePostWOpC
  have hw := walshTargetOp_eq_blk_nwC (q := q) (h := h) W.nw_injective W.en true
    (fun z => if z W.adj then (P (z ∘ W.labR) (z ∘ W.labC) (z ∘ W.labIn)).1.2
      else (P (z ∘ W.labR) (z ∘ W.labC) (z ∘ W.labIn)).1.1)
  refine hw.trans ?_
  congr 1; funext z
  cases z W.en
  · rfl
  · cases z W.adj <;> rfl

private lemma comm_list_prod_rightC {α : Type*} [Monoid α] {a : α} :
    ∀ {l : List α}, (∀ x ∈ l, Commute a x) → Commute a l.prod
  | [], _ => Commute.one_right a
  | x :: xs, h =>
    (h x List.mem_cons_self).mul_right
      (comm_list_prod_rightC fun y hy => h y (List.mem_cons_of_mem _ hy))

private lemma nodeAssembleDesc_preList_eval (W : NodeWiresC q h Lr Lc Lin Kper wP scrCall ι)
    (hnW : wnCardC q h = Fintype.card (Prog.WN (Round.hcL q h) (Round.jcL q h) (WW4C q h)))
    (P : Bits (Fin Lr) → Bits (Fin Lc) → Bits (Fin Lin) → Round.FDesc (polyWalshFamC q) (h + 1))
    (slotQ : Bits (Fin (Lr + Lc + Lin)) → Fin (2 ^ Round.hcL q h) → Fin 3 → Fin Kper →
      Matrix (Fin (wP + wP)) (Fin (wP + wP)) (ZMod 2))
    {Kc : Type*} (E : Matrix (Bits ι) Kc ℂ) (hE : ∀ z k, E z k ≠ 0 → W.Good z) :
    Circ.listOp
      (Prop21.gSplitAdj W.gIn W.adj W.gAdj ++
       Prop21.revSwapPend W.adj W.resFlat ++
       Circ.hReg W.sel ++
       Prop21.selSignFlagG W.en W.sel W.flag4 (W.selAnc 0) (W.selAnc 1) (W.selAnc 2) ++
       preWalshGatesC q hq h hh W P ++
       Prop21.preGradeG W.adj W.en W.grade (W.gradeAnc 0) (W.gradeAnc 1)) *
      (Prop21.pendAll W.lab W.resFlat
        (fun u τ k => slotQ u τ (finProdFinEquiv.symm k).1 (finProdFinEquiv.symm k).2) * E) =
    Prop21.pendAll W.labAdj W.resFlat
      (fun x τ k => slotQ (Fin.init x) (if x (Fin.last (Lr + Lc + Lin)) then τ.rev else τ)
        (finProdFinEquiv.symm k).1 (finProdFinEquiv.symm k).2) *
      (nodePreGOpC W * (nodePreWOpC W P * (nodeSsfOpC W * (nodeHSelOpC W *
        (Circ.listOp (Prop21.gSplitAdj W.gIn W.adj W.gAdj) * E))))) := by
  let S := 2 ^ Round.hcL q h
  let Q0 := Prop21.pendAll W.lab W.resFlat
    (fun u τ k => slotQ u τ (finProdFinEquiv.symm k).1 (finProdFinEquiv.symm k).2)
  let Qrev := Prop21.pendAll W.labAdj W.resFlat
    (fun x τ k => slotQ (Fin.init x) (if x (Fin.last (Lr + Lc + Lin)) then τ.rev else τ)
      (finProdFinEquiv.symm k).1 (finProdFinEquiv.symm k).2)
  let E1 : Matrix (Bits ι) Kc ℂ := Circ.listOp (Prop21.gSplitAdj W.gIn W.adj W.gAdj) * E
  have hE1_base : ∀ z k, E1 z k ≠ 0 → NodeBaseInvC W hnW z := nodeBaseInvC_gSplitAdj W hnW hE
  have hE1_hSel_base : ∀ z k, (nodeHSelOpC W * E1) z k ≠ 0 → NodeBaseInvC W hnW z :=
    Prop21.supp_blk_mul (fun _ _ => nodeBaseInvC_of_agreeOff_nw4 W hnW) hE1_base
  have hE1_ssf_base : ∀ z k, (nodeSsfOpC W * (nodeHSelOpC W * E1)) z k ≠ 0 →
      NodeBaseInvC W hnW z :=
    Prop21.supp_blk_mul (fun _ _ => nodeBaseInvC_of_agreeOff_nw4 W hnW) hE1_hSel_base
  have hE1_preW_base : ∀ z k, (nodePreWOpC W P * (nodeSsfOpC W * (nodeHSelOpC W * E1))) z k ≠ 0 →
      NodeBaseInvC W hnW z :=
    Prop21.supp_blk_mul (fun _ _ => nodeBaseInvC_of_agreeOff_nw W hnW) hE1_ssf_base
  have hcomm_gSplit_Q0 : Commute (Circ.listOp (Prop21.gSplitAdj W.gIn W.adj W.gAdj)) Q0 := by
    apply comm_list_prod_rightC
    intro M hM; simp only [List.mem_map] at hM; obtain ⟨p, -, rfl⟩ := hM
    refine Prop21.comm_listOp_pendOne (Prop21.gSplitAdj_frame W.gIn W.adj W.gAdj) ?_ ?_ _
    · intro β hU; rcases hU with ⟨u, hu⟩ | hu | ⟨u, hu⟩ <;> exact W.ne_of (by simp) hu
    · intro a hU
      obtain ⟨x, hx⟩ := W.lab_mem_inl a; rw [hx] at hU
      rcases hU with ⟨u, hu⟩ | hu | ⟨u, hu⟩ <;> exact W.ne_of (by simp) hu
  have hcomm_list_Qrev : ∀ {gs : List (Gate ι)} {V : ι → Prop},
      Circ.Frame gs V → (∀ τ d u β, ¬V (W.res τ d u β)) →
      (∀ a, ¬V (W.labAdj a)) → Commute (Circ.listOp gs) Qrev := by
    intro gs V hfr hVres hVlab
    apply comm_list_prod_rightC
    intro M hM; simp only [List.mem_map] at hM; obtain ⟨p, -, rfl⟩ := hM
    exact Prop21.comm_listOp_pendOne hfr (fun β => hVres _ _ _ β) hVlab _
  have hcomm_notTarget_Qrev : ∀ {gs : List (Gate ι)} {V : ι → Prop},
      Circ.Frame gs V → (∀ τ d u β, ¬V (W.res τ d u β)) →
      (∀ a, ∀ g ∈ gs, Prop21.Gate.NotTarget (W.labAdj a) g) →
      Commute (Circ.listOp gs) Qrev := by
    intro gs V hfr hVres hNT
    apply comm_list_prod_rightC
    intro M hM; simp only [List.mem_map] at hM; obtain ⟨p, -, rfl⟩ := hM
    unfold Prop21.pendOne
    let Qp : Bits (Fin (Lr + Lc + Lin + 1)) → Matrix (Fin (wP + wP)) (Fin (wP + wP)) (ZMod 2) :=
      fun x => slotQ (Fin.init x) (if x (Fin.last (Lr + Lc + Lin)) then p.1.rev else p.1)
        (finProdFinEquiv.symm p.2).1 (finProdFinEquiv.symm p.2).2
    have hcH : Commute (Circ.listOp gs) (Circ.listOp (Circ.hReg (W.resFlat p.1 p.2))) :=
      Parity.listOp_comm_of_disjoint hfr (Parity.frame_hReg _)
        fun _ hv ⟨β, hβ⟩ => hVres _ _ _ β (hβ ▸ hv)
    have hcS : Commute (Circ.listOp gs) (selQ W.labAdj (W.resFlat p.1 p.2) Qp) := by
      show Circ.listOp gs * selQ W.labAdj (W.resFlat p.1 p.2) Qp =
        selQ W.labAdj (W.resFlat p.1 p.2) Qp * Circ.listOp gs
      ext z' z
      rw [selQ, mono_id_eq_diagonal, Matrix.mul_diagonal, Matrix.diagonal_mul]
      by_cases h0 : Circ.listOp gs z' z = 0
      · simp [h0]
      · have hlab_eq : z' ∘ W.labAdj = z ∘ W.labAdj :=
          funext fun a => Prop21.listOp_apply_of_notTarget (hNT a) h0
        have hres_eq : z' ∘ W.resFlat p.1 p.2 = z ∘ W.resFlat p.1 p.2 :=
          funext fun β => Prop21.listOp_apply_of_notTarget
            (Prop21.notTarget_of_frame hfr (hVres _ _ _ β)) h0
        simp only [hlab_eq, hres_eq]
        exact mul_comm _ _
    exact hcS.mul_right hcH
  have hNT_extRead : ∀ (tb : Bits (Fin Lr) → Bits (Fin Lc) → Bits (Fin (Lin + 1)) →
      Bits (Fin (rSeedC q h))) (a : Fin (Lr + Lc + Lin + 1)),
      ∀ g ∈ Prop21.extRead W.gAdj W.labC W.wEc W.wWork W.wAcc W.wSeed tb,
        Prop21.Gate.NotTarget (W.labAdj a) g := by
    intro tb a
    obtain ⟨x, hx⟩ := W.labAdj_mem_inl a
    have hnot : ∀ g ∈ Prop21.extReadFwd W.gAdj W.labC W.wEc W.wWork W.wAcc tb,
        Prop21.Gate.NotTarget (W.labAdj a) g := by
      intro g hg
      rcases List.mem_append.1 hg with hg | hg
      · have hdec : ∀ (k : ℕ) (x0 : Fin k → ι) (e0 : Bits (Fin k) → ι),
            (∀ c, e0 c ≠ W.labAdj a) → ∀ gt ∈ Circ.decoder k x0 e0,
              Prop21.Gate.NotTarget (W.labAdj a) gt := by
          intro k; induction k with
          | zero =>
            intro x0 e0 he0 gt hgt
            simp only [Circ.decoder, List.mem_singleton] at hgt; subst hgt; exact he0 _
          | succ k ih =>
            intro x0 e0 he0 gt hgt
            simp only [Circ.decoder, List.mem_append, List.mem_flatMap, List.mem_cons,
              List.not_mem_nil, or_false] at hgt
            rcases hgt with hgt | ⟨b, -, rfl | rfl⟩
            · exact ih _ _ (fun b => he0 _) gt hgt
            · exact he0 _
            · exact he0 _
        exact hdec Lc W.labC W.wEc (fun c => by rw [hx]; exact W.ne_of (by simp)) g hg
      · have hfr_dfs := Prop21.dfsLinMap_frame (W.gAdj ∘ Prop21.eIn Lr (Lin + 1))
          (W.wWork ∘ Prop21.eOut Lc (rSeedC q h)) W.wAcc (Prop21.extMat tb)
        exact Prop21.notTarget_of_frame hfr_dfs (by
          rw [hx]; rintro (⟨_, h'⟩ | ⟨_, h'⟩ | h') <;> exact W.ne_of (by simp) h') g hg
    have hctrl : ∀ g ∈ Prop21.ctrlXor W.wEc W.wWork W.wSeed, Prop21.Gate.NotTarget (W.labAdj a) g := by
      intro g hg
      simp only [Prop21.ctrlXor, Prop21.ctrlXorTriples, List.mem_map, List.mem_flatMap,
        List.mem_finRange, true_and] at hg
      obtain ⟨_, ⟨_, -, _, rfl⟩, rfl⟩ := hg
      rw [hx]; exact W.ne_of (by simp)
    exact Prop21.notTarget_append (Prop21.notTarget_append hnot hctrl) (Prop21.notTarget_reverse hnot)
  have hcomm_hSel_Qrev : Commute (Circ.listOp (Circ.hReg W.sel)) Qrev :=
    hcomm_list_Qrev (Parity.frame_hReg W.sel) (fun _ _ _ _ ⟨_, h'⟩ => W.ne_of (by simp) h')
      (fun a ⟨s, hs⟩ => W.labAdj_ne_nw4 a (.inl s) hs.symm)
  have hcomm_ssf_Qrev : Commute (Circ.listOp (Prop21.selSignFlagG W.en W.sel W.flag4
      (W.selAnc 0) (W.selAnc 1) (W.selAnc 2))) Qrev :=
    hcomm_list_Qrev (Prop21.selSignFlagG_frame _ _ _ _ _ _)
      (fun _ _ _ _ h' => by
        rcases h' with h' | ⟨_, h'⟩ | h' | h' | h' | h' <;> exact W.ne_of (by simp) h'.symm)
      (fun a h' => by
        rcases h' with h' | ⟨_, h'⟩ | h' | h' | h' | h'
        · exact W.labAdj_ne_en a h'
        · obtain ⟨x, hx⟩ := W.labAdj_mem_inl a; rw [hx] at h'; exact W.ne_of (by simp) h'
        · obtain ⟨x, hx⟩ := W.labAdj_mem_inl a; rw [hx] at h'; exact W.ne_of (by simp) h'
        · obtain ⟨x, hx⟩ := W.labAdj_mem_inl a; rw [hx] at h'; exact W.ne_of (by simp) h'
        · obtain ⟨x, hx⟩ := W.labAdj_mem_inl a; rw [hx] at h'; exact W.ne_of (by simp) h'
        · obtain ⟨x, hx⟩ := W.labAdj_mem_inl a; rw [hx] at h'; exact W.ne_of (by simp) h')
  have hcomm_preW_Qrev : Commute (Circ.listOp (preWalshGatesC q hq h hh W P)) Qrev := by
    refine hcomm_notTarget_Qrev (walshWordWrapC_frame hq hh W.walshPhi W.en false
      (Prop21.extRead_frame _ _ _ _ _ _ _)) ?_ ?_
    · intro τ d u β hV
      rcases hV with h' | ⟨x, hx⟩ | h'
      · exact W.ne_of (by simp) h'.symm
      · rcases x with ((k | (i | c)) | t) <;> exact W.ne_of (by simp) hx
      · rcases h' with ⟨_, h'⟩ | ⟨_, h'⟩ | ⟨_, h'⟩ | ⟨_, h'⟩ | h' | ⟨_, h'⟩ <;>
          first | exact W.ne_of (by simp) h' | exact W.ne_of (by simp) h'.symm
    · intro a
      obtain ⟨x, hx⟩ := W.labAdj_mem_inl a
      have hcm : ∀ g ∈ [Gate.cnot W.en (W.walshPhi (.inl (.inl 0)))],
          Prop21.Gate.NotTarget (W.labAdj a) g := by
        intro g hg; simp only [List.mem_singleton] at hg; subst hg
        rw [hx]; exact W.ne_of (by simp)
      have hgates : ∀ g ∈ (polyWalshGatesC q hq h hh).map (Gate.map W.walshPhi),
          Prop21.Gate.NotTarget (W.labAdj a) g := by
        refine Prop21.notTarget_of_frame (U := fun v => ∃ y, W.walshPhi y = v)
          (fun g hg v hv => ?_) (by
            rintro ⟨y, hy⟩
            rw [hx] at hy
            rcases y with ((k | (i | c)) | t) <;> exact W.ne_of (by simp) hy)
        simp only [List.mem_map] at hg
        obtain ⟨g0, -, rfl⟩ := hg
        cases g0 <;> simp only [Gate.map, Gate.wires, List.mem_cons, List.not_mem_nil,
          or_false] at hv <;> rcases hv with rfl | rfl | rfl <;> exact ⟨_, rfl⟩
      exact Prop21.notTarget_append
        (Prop21.notTarget_append
          (Prop21.notTarget_append (Prop21.notTarget_append hcm (hNT_extRead _ a)) hgates)
          (Prop21.notTarget_reverse (hNT_extRead _ a))) hcm
  have hQrev_pres_gradeAnc : ∀ (X : Matrix (Bits ι) Kc ℂ),
      (∀ z k, X z k ≠ 0 → NodeBaseInvC W hnW z) →
      ∀ z k, (Qrev * X) z k ≠ 0 → z (W.gradeAnc 0) = false ∧ z (W.gradeAnc 1) = false := by
    intro X hX
    have haux : ∀ (L : List (Fin S × Fin (3 * Kper))),
        ∀ z k, ((L.map fun p => Prop21.pendOne W.labAdj (W.resFlat p.1 p.2)
          (fun x => slotQ (Fin.init x) (if x (Fin.last (Lr + Lc + Lin)) then p.1.rev else p.1)
            (finProdFinEquiv.symm p.2).1 (finProdFinEquiv.symm p.2).2)).prod * X) z k ≠ 0 →
        z (W.gradeAnc 0) = false ∧ z (W.gradeAnc 1) = false := by
      intro L
      induction L with
      | nil =>
        intro z k hz
        simp only [List.map_nil, List.prod_nil, Matrix.one_mul] at hz
        have hB := hX z k hz
        exact ⟨hB.gradeAnc 0, hB.gradeAnc 1⟩
      | cons p L ih =>
        simp only [List.map_cons, List.prod_cons, Matrix.mul_assoc]
        rw [Prop21.pendOne_eq_blk (fun β₁ β₂ h => (W.resFlat_injective p.1 p.2 β₁ p.1 p.2 β₂ h).2.2)
          (fun a β => W.labAdj_ne_res a p.1 _ _ β)]
        exact Prop21.supp_blk_mul (fun z z' hag h' =>
          ⟨by rw [hag _ (fun ⟨β, hβ⟩ => W.ne_of (by simp) hβ)]; exact h'.1,
           by rw [hag _ (fun ⟨β, hβ⟩ => W.ne_of (by simp) hβ)]; exact h'.2⟩) ih
    exact haux _
  have hcomm_preGOp_Qrev : Commute (nodePreGOpC W) Qrev := by
    apply comm_list_prod_rightC
    intro M hM; simp only [List.mem_map] at hM; obtain ⟨p, -, rfl⟩ := hM
    refine Prop21.comm_blk_pendOne W.nw_injective
      (fun β₁ β₂ h => (W.resFlat_injective p.1 p.2 β₁ p.1 p.2 β₂ h).2.2)
      (fun _ _ => W.ne_of (by simp))
      (fun a β => W.labAdj_ne_res a p.1 _ _ β)
      (fun a x => W.labAdj_ne_nw4 a (.inr (.inr x)))
      (fun z v => by
        have h1 : Function.extend (W.resFlat p.1 p.2) v z W.en = z W.en :=
          Function.extend_apply' _ _ _ (fun ⟨β, hβ⟩ => W.ne_of (by simp) hβ)
        have h2 : Function.extend (W.resFlat p.1 p.2) v z W.adj = z W.adj :=
          Function.extend_apply' _ _ _ (fun ⟨β, hβ⟩ => W.ne_of (by simp) hβ)
        simp only [h1, h2]) _
  change Circ.listOp _ * (Q0 * E) =
    Qrev * (nodePreGOpC W * (nodePreWOpC W P * (nodeSsfOpC W * (nodeHSelOpC W * E1))))
  simp only [Circ.listOp_append, Matrix.mul_assoc]
  rw [← Matrix.mul_assoc (Circ.listOp (Prop21.gSplitAdj _ _ _)) Q0 E, hcomm_gSplit_Q0.eq,
    Matrix.mul_assoc Q0]
  change _ * (_ * (_ * (_ * (_ * (Q0 * E1))))) = _
  dsimp only [Q0]
  rw [Prop21.listOp_revSwapPend_pendAll (adj := W.adj) W.resFlat_injective
    (fun _ _ _ => W.ne_of (by simp)) W.lab_ne_resFlat _ (fun z k hz i j β =>
      (hE1_base z k hz).res i (finProdFinEquiv.symm j).1 (finProdFinEquiv.symm j).2 β)]
  change _ * (_ * (_ * (_ * (Qrev * E1)))) = _
  rw [← Matrix.mul_assoc (Circ.listOp (Circ.hReg W.sel)) Qrev E1, hcomm_hSel_Qrev.eq,
    Matrix.mul_assoc Qrev,
    show Circ.listOp (Circ.hReg W.sel) = nodeHSelOpC W from
      Prop21.listOp_hReg_sel_eq_blk_nw4 W.nw4_injective]
  rw [← Matrix.mul_assoc (Circ.listOp (Prop21.selSignFlagG _ _ _ _ _ _)) Qrev, hcomm_ssf_Qrev.eq,
    Matrix.mul_assoc Qrev,
    Prop21.listOp_selSignFlagG_mul W.selSignWires (fun z k hz =>
      ⟨(hE1_hSel_base z k hz).selAnc 0, (hE1_hSel_base z k hz).selAnc 1,
       (hE1_hSel_base z k hz).selAnc 2⟩),
    show Prop21.selSignFlagOp W.en W.sel W.flag4 = nodeSsfOpC W from
      Prop21.selSignFlagOp_eq_blk_nw4 W.nw4_injective (fun _ => W.ne_of (by simp))]
  change _ * (_ * (Qrev * (nodeSsfOpC W * (nodeHSelOpC W * E1)))) = _
  rw [← Matrix.mul_assoc (Circ.listOp (preWalshGatesC _ _ _ _ _ _)) Qrev, hcomm_preW_Qrev.eq,
    Matrix.mul_assoc Qrev, listOp_preWalshGatesC_mul W hnW P _ hE1_ssf_base]
  rw [Prop21.listOp_preGradeG_mul W.gradeWires (hQrev_pres_gradeAnc _ hE1_preW_base),
    show W.grade = W.nw Prog.gN from rfl, Prop21.preGradeOp_eq_blk_nw W.nw_injective,
    show (Colour.blk W.nw fun z =>
      if z W.en then (if z W.adj then (Prog.PhG : Op (Prog.NW _ _ _ _))ᴴ else Prog.XG) else 1) =
      nodePreGOpC W from rfl,
    ← Matrix.mul_assoc (nodePreGOpC W) Qrev, hcomm_preGOp_Qrev.eq, Matrix.mul_assoc Qrev]

private lemma nodeAssembleDesc_done_base (W : NodeWiresC q h Lr Lc Lin Kper wP scrCall ι)
    (hnW : wnCardC q h = Fintype.card (Prog.WN (Round.hcL q h) (Round.jcL q h) (WW4C q h)))
    (P : Bits (Fin Lr) → Bits (Fin Lc) → Bits (Fin Lin) → Round.FDesc (polyWalshFamC q) (h + 1))
    {Kc : Type*} {X : Matrix (Bits ι) Kc ℂ} (hX : ∀ z c, X z c ≠ 0 → NodeBaseInvC W hnW z)
    (k : ℕ) :
    ∀ z c, (Prop21.prefixProd (nodeStepSlotC hq W P) k * X) z c ≠ 0 → NodeBaseInvC W hnW z := by
  induction k with
  | zero => simp only [Prop21.prefixProd, Matrix.one_mul]; exact hX
  | succ k ih =>
    simp only [Prop21.prefixProd]
    split_ifs with hk
    · rw [Matrix.mul_assoc]
      have heq : nodeStepSlotC hq W P ⟨k, hk⟩ = Colour.blk W.nw (fun z =>
          Node.stepEG (Prog.kap (Prop21.colAtSlot q h ⟨k, hk⟩ (z W.adj)))
            (Prog.pieceW4 (nodeChildUC hq P W z) (Prop21.colAtSlot q h ⟨k, hk⟩ (z W.adj))
              (Node.σOf (z ∘ W.sel)))
            (z W.adj) (z W.en)) := by
        unfold nodeStepSlotC Prop21.stepOpG; rw [← W.nw_eq_sumElim]
      rw [heq]
      exact Prop21.supp_blk_mul (fun _ _ => nodeBaseInvC_of_agreeOff_nw W hnW) ih
    · exact ih

private lemma nodeAssembleDesc_remPend_pres (W : NodeWiresC q h Lr Lc Lin Kper wP scrCall ι)
    (slotQ : Bits (Fin (Lr + Lc + Lin)) → Fin (2 ^ Round.hcL q h) → Fin 3 → Fin Kper →
      Matrix (Fin (wP + wP)) (Fin (wP + wP)) (ZMod 2))
    {Kc : Type*} (L : List (Fin (2 ^ Round.hcL q h))) (P0 : Bits ι → Prop)
    (hP0 : ∀ τ ∈ L, ∀ d u z z', AgreeOff (W.res τ d u) z z' → P0 z' → P0 z)
    (X : Matrix (Bits ι) Kc ℂ) (hX : ∀ z c, X z c ≠ 0 → P0 z) :
    ∀ z c, (((L.map fun τ =>
      slotPendC W slotQ τ 0 * (slotPendC W slotQ τ 1 * slotPendC W slotQ τ 2)).prod) * X) z c ≠ 0 →
      P0 z := by
  have hsp : ∀ τ d, (∀ u z z', AgreeOff (W.res τ d u) z z' → P0 z' → P0 z) →
      ∀ (Y : Matrix (Bits ι) Kc ℂ), (∀ z c, Y z c ≠ 0 → P0 z) →
      ∀ z c, (slotPendC W slotQ τ d * Y) z c ≠ 0 → P0 z := by
    intro τ d hτ Y hY
    unfold slotPendC
    generalize List.finRange Kper = Us
    induction Us with
    | nil => simpa using hY
    | cons u Us ih =>
      simp only [List.map_cons, List.prod_cons, Matrix.mul_assoc]
      rw [Prop21.pendOne_eq_blk (fun β₁ β₂ h => (W.res_injective τ d u β₁ τ d u β₂ h).2.2.2)
        (fun a β => W.labAdj_ne_res a τ d u β)]
      exact Prop21.supp_blk_mul (hτ u) ih
  induction L with
  | nil => simpa using hX
  | cons τ L ih =>
    simp only [List.map_cons, List.prod_cons, Matrix.mul_assoc]
    exact hsp τ 0 (hP0 τ List.mem_cons_self 0) _
      (hsp τ 1 (hP0 τ List.mem_cons_self 1) _
        (hsp τ 2 (hP0 τ List.mem_cons_self 2) _
          (ih (fun τ' hτ' => hP0 τ' (List.mem_cons_of_mem _ hτ')))))

private lemma nodeAssembleDesc_comm_nw_rem (W : NodeWiresC q h Lr Lc Lin Kper wP scrCall ι)
    (slotQ : Bits (Fin (Lr + Lc + Lin)) → Fin (2 ^ Round.hcL q h) → Fin 3 → Fin Kper →
      Matrix (Fin (wP + wP)) (Fin (wP + wP)) (ZMod 2))
    (A : Bits ι → Op (Prog.NW _ _ _ _))
    (hA : ∀ τ d u, Colour.ReadsOff (W.res τ d u) A)
    (L : List (Fin (2 ^ Round.hcL q h))) :
    Commute (Colour.blk W.nw A)
      ((L.map fun τ => slotPendC W slotQ τ 0 * (slotPendC W slotQ τ 1 * slotPendC W slotQ τ 2)).prod) := by
  apply comm_list_prod_rightC
  intro M hM; simp only [List.mem_map] at hM; obtain ⟨τ, -, rfl⟩ := hM
  have hsd : ∀ d : Fin 3, Commute (Colour.blk W.nw A) (slotPendC W slotQ τ d) := fun d => by
    apply comm_list_prod_rightC
    intro N hN; simp only [List.mem_map] at hN; obtain ⟨u, -, rfl⟩ := hN
    exact Prop21.comm_blk_pendOne W.nw_injective
      (fun β₁ β₂ h => (W.res_injective τ d u β₁ τ d u β₂ h).2.2.2)
      (fun _ _ => W.ne_of (by simp))
      (fun a β => W.labAdj_ne_res a τ d u β)
      (fun a x => W.labAdj_ne_nw4 a (.inr (.inr x)))
      (hA τ d u) _
  exact (hsd 0).mul_right ((hsd 1).mul_right (hsd 2))

private lemma nodeAssembleDesc_loop_step (W : NodeWiresC q h Lr Lc Lin Kper wP scrCall ι)
    (hnW : wnCardC q h = Fintype.card (Prog.WN (Round.hcL q h) (Round.jcL q h) (WW4C q h)))
    (P : Bits (Fin Lr) → Bits (Fin Lc) → Bits (Fin Lin) → Round.FDesc (polyWalshFamC q) (h + 1))
    (slotQ : Bits (Fin (Lr + Lc + Lin)) → Fin (2 ^ Round.hcL q h) → Fin 3 → Fin Kper →
      Matrix (Fin (wP + wP)) (Fin (wP + wP)) (ZMod 2))
    {mCall : ℕ} {dCall : Fin (2 ^ Round.hcL q h) → Fin 3 → CircuitDesc ι}
    (hnc : ∀ τ d, (dCall τ d).NoCrossDep)
    {Kc : Type*} [Fintype Kc] [DecidableEq Kc]
    (hCall : ∀ (τ : Fin (2 ^ Round.hcL q h)) (d : Fin 3),
      Prop21.CallSpec (W.colWiresC.toColWires hnW) (nodeChildUC hq P W)
        (Prop21.colAtSlot q h τ) (slotPendC W slotQ τ d) (SlotAdmC W τ d)
        (teleWeights mCall) (dCall τ d).circ Kc)
    (E2 : Matrix (Bits ι) Kc ℂ) (hE2 : ∀ z c, E2 z c ≠ 0 → NodeBaseInvC W hnW z)
    (τ : Fin (2 ^ Round.hcL q h)) :
    RecordsAre
      (timeSlotDesc (eWNCompL q h) W.adj W.en W.tsE (Prop21.colAtSlot q h τ) W.ts W.sig W.tsAnc
        (colourStepDesc W.colWiresC (eWNCompL q h)
          (colPrepWC W.colWiresC (Prop21.colAtSlot q h τ))
          (colTestWC W.colWiresC (Prop21.colAtSlot q h τ))
          (colChMdWC W.colWiresC) (dCall τ))).circ
      (nodeRemPendC W slotQ τ.val * (Prop21.prefixProd (nodeStepSlotC hq W P) τ.val * E2))
      (nodeRemPendC W slotQ (τ.val + 1) * (Prop21.prefixProd (nodeStepSlotC hq W P) (τ.val + 1) * E2))
      (1 : Matrix Kc Kc ℂ) (teleWeights (3 * mCall)) := by
  let S := 2 ^ Round.hcL q h
  let U := nodeChildUC hq P W
  let Wcol := W.colWiresC.toColWires hnW
  have hdrop : (List.finRange (2 ^ Round.hcL q h)).drop τ.val =
      τ :: (List.finRange (2 ^ Round.hcL q h)).drop (τ.val + 1) := by
    have hlen : τ.val < (List.finRange (2 ^ Round.hcL q h)).length := by simp [τ.isLt]
    rw [List.drop_eq_getElem_cons hlen]; simp
  have hrem_split : nodeRemPendC W slotQ τ.val =
      slotPendC W slotQ τ 0 * (slotPendC W slotQ τ 1 *
        (slotPendC W slotQ τ 2 * nodeRemPendC W slotQ (τ.val + 1))) := by
    simp only [nodeRemPendC, hdrop, List.map_cons, List.prod_cons, Matrix.mul_assoc]
  have hdone_base := nodeAssembleDesc_done_base (hq := hq) W hnW P hE2
  have hts_supp : ∀ z c,
      (nodeRemPendC W slotQ τ.val * (Prop21.prefixProd (nodeStepSlotC hq W P) τ.val * E2)) z c ≠ 0 →
      z W.tsE = false ∧ ∀ a, z (W.tsAnc a) = false :=
    nodeAssembleDesc_remPend_pres W slotQ ((List.finRange S).drop τ.val)
      (fun z => z W.tsE = false ∧ ∀ a, z (W.tsAnc a) = false)
      (fun τ' _ d u z z' hag h' =>
        ⟨by rw [hag _ (fun ⟨β, hβ⟩ => W.ne_of (by simp) hβ)]; exact h'.1,
         fun a => by rw [hag _ (fun ⟨β, hβ⟩ => W.ne_of (by simp) hβ)]; exact h'.2 a⟩)
      _ (fun z c hz => ⟨(hdone_base τ.val z c hz).tsE, (hdone_base τ.val z c hz).tsAnc⟩)
  let E_out : Matrix (Bits ι) Kc ℂ :=
    nodeRemPendC W slotQ (τ.val + 1) * (Prop21.prefixProd (nodeStepSlotC hq W P) τ.val * E2)
  have hE_out_ts : ∀ z c, E_out z c ≠ 0 → z W.tsE = false ∧ ∀ a, z (W.tsAnc a) = false :=
    nodeAssembleDesc_remPend_pres W slotQ ((List.finRange S).drop (τ.val + 1))
      (fun z => z W.tsE = false ∧ ∀ a, z (W.tsAnc a) = false)
      (fun τ' _ d u z z' hag h' =>
        ⟨by rw [hag _ (fun ⟨β, hβ⟩ => W.ne_of (by simp) hβ)]; exact h'.1,
         fun a => by rw [hag _ (fun ⟨β, hβ⟩ => W.ne_of (by simp) hβ)]; exact h'.2 a⟩)
      _ (fun z c hz => ⟨(hdone_base τ.val z c hz).tsE, (hdone_base τ.val z c hz).tsAnc⟩)
  have hcomm_preTs_slot : ∀ d : Fin 3,
      Commute (Prop21.preTsOp W.adj W.en (Prop21.colAtSlot q h τ) W.ts W.sig W.dat)
        (slotPendC W slotQ τ d) := by
    intro d
    unfold Prop21.preTsOp
    rw [← W.nw_eq_sumElim]
    apply comm_list_prod_rightC
    intro N hN; simp only [List.mem_map] at hN; obtain ⟨u, -, rfl⟩ := hN
    refine Prop21.comm_blk_pendOne W.nw_injective
      (fun β₁ β₂ h => (W.res_injective τ d u β₁ τ d u β₂ h).2.2.2)
      (fun _ _ => W.ne_of (by simp))
      (fun a β => W.labAdj_ne_res a τ d u β)
      (fun a x => W.labAdj_ne_nw4 a (.inr (.inr x)))
      (fun z v => by
        have h1 : Function.extend (W.res τ d u) v z W.en = z W.en :=
          Function.extend_apply' _ _ _ (fun ⟨β, hβ⟩ => W.ne_of (by simp) hβ)
        have h2 : Function.extend (W.res τ d u) v z W.adj = z W.adj :=
          Function.extend_apply' _ _ _ (fun ⟨β, hβ⟩ => W.ne_of (by simp) hβ)
        simp only [h1, h2]) _
  have hMid_in : Prop21.preTsOp W.adj W.en (Prop21.colAtSlot q h τ) W.ts W.sig W.dat *
      (nodeRemPendC W slotQ τ.val * (Prop21.prefixProd (nodeStepSlotC hq W P) τ.val * E2)) =
      slotPendC W slotQ τ 0 * (slotPendC W slotQ τ 1 * (slotPendC W slotQ τ 2 *
        (Prop21.preTsOp W.adj W.en (Prop21.colAtSlot q h τ) W.ts W.sig W.dat * E_out))) := by
    rw [hrem_split]
    simp only [E_out, ← Matrix.mul_assoc]
    rw [(hcomm_preTs_slot 0).eq]
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc (Prop21.preTsOp _ _ _ _ _ _) (slotPendC W slotQ τ 1),
      (hcomm_preTs_slot 1).eq]
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc (Prop21.preTsOp _ _ _ _ _ _) (slotPendC W slotQ τ 2),
      (hcomm_preTs_slot 2).eq]
    simp only [Matrix.mul_assoc]
  have hPreTs_out_supp : ∀ z c,
      (Prop21.preTsOp W.adj W.en (Prop21.colAtSlot q h τ) W.ts W.sig W.dat * E_out) z c ≠ 0 →
      Wcol.CleanLocal z ∧ ∀ d : Fin 3, SlotAdmC W τ d z := by
    have hInv_Eout : ∀ z c, E_out z c ≠ 0 →
        Wcol.CleanLocal z ∧ ∀ d : Fin 3, SlotAdmC W τ d z := by
      refine nodeAssembleDesc_remPend_pres W slotQ ((List.finRange S).drop (τ.val + 1))
        (fun z => Wcol.CleanLocal z ∧ ∀ d : Fin 3, SlotAdmC W τ d z)
        (fun τ' hτ' d' u' z z' hag ⟨hcl, hadm⟩ => ?_)
        _ (fun z c hz => by
          have hB := hdone_base τ.val z c hz
          exact ⟨hB.colClean, fun d => ⟨hB.gAdj, hB.callScr, fun u β => hB.res τ d u β⟩⟩)
      have hne : τ' ≠ τ := by
        have hmem := (List.mem_iff_getElem).1 hτ'
        obtain ⟨i, hi, rfl⟩ := hmem
        intro heq
        have hv := congrArg Fin.val heq
        simp only [List.getElem_drop, List.getElem_finRange, Fin.val_cast, Fin.val_mk] at hv
        omega
      have hEq : ∀ v, (∀ β, W.res τ' d' u' β ≠ v) → z v = z' v := fun v hv =>
        hag v (fun ⟨β, hβ⟩ => hv β hβ)
      refine ⟨fun a => by
          show z (W.colAnc _) = false
          rw [hEq (W.colAnc _) (fun _ => W.ne_of (by simp))]; exact hcl a,
        fun d => ?_⟩
      refine ⟨?_, fun s => by rw [hEq (W.callScr s) (fun _ => W.ne_of (by simp))]; exact (hadm d).2.1 s,
        fun u β => by
          rw [hEq (W.res τ d u β) (fun β' h => hne (W.res_injective _ _ _ _ _ _ _ _ h).1)]
          exact (hadm d).2.2 u β⟩
      intro r a'
      have hR : z ∘ W.labR = z' ∘ W.labR :=
        funext fun i => hEq (W.labR i) (fun _ => W.ne_of (by simp))
      have hIn : z ∘ Fin.snoc W.labIn W.adj = z' ∘ Fin.snoc W.labIn W.adj :=
        funext fun k => Fin.lastCases
          (by simp only [Function.comp_apply, Fin.snoc_last]; exact hEq W.adj (fun _ => W.ne_of (by simp)))
          (fun j => by simp only [Function.comp_apply, Fin.snoc_castSucc]; exact hEq (W.labIn j) (fun _ => W.ne_of (by simp))) k
      rw [hEq (W.gAdj (r, a')) (fun _ => W.ne_of (by simp)), hR, hIn]
      exact (hadm d).1 r a'
    unfold Prop21.preTsOp
    rw [← W.nw_eq_sumElim]
    refine Prop21.supp_blk_mul (fun z z' hag ⟨hcl, hadm⟩ => ?_) hInv_Eout
    have hEq : ∀ v, (∀ x, W.nw x ≠ v) → z v = z' v := fun v hv => hag v (fun ⟨x, hx⟩ => hv x hx)
    refine ⟨fun a => by
        show z (W.colAnc _) = false
        rw [hEq (W.colAnc _) (fun _ => W.ne_of (by simp))]; exact hcl a,
      fun d => ?_⟩
    refine ⟨?_, fun s => by rw [hEq (W.callScr s) (fun _ => W.ne_of (by simp))]; exact (hadm d).2.1 s,
      fun u β => by rw [hEq (W.res τ d u β) (fun _ => W.ne_of (by simp))]; exact (hadm d).2.2 u β⟩
    intro r a'
    have hR : z ∘ W.labR = z' ∘ W.labR :=
      funext fun i => hEq (W.labR i) (fun _ => W.ne_of (by simp))
    have hIn : z ∘ Fin.snoc W.labIn W.adj = z' ∘ Fin.snoc W.labIn W.adj :=
      funext fun k => Fin.lastCases
        (by simp only [Function.comp_apply, Fin.snoc_last]; exact hEq W.adj (fun _ => W.ne_of (by simp)))
        (fun j => by simp only [Function.comp_apply, Fin.snoc_castSucc]; exact hEq (W.labIn j) (fun _ => W.ne_of (by simp))) k
    rw [hEq (W.gAdj (r, a')) (fun _ => W.ne_of (by simp)), hR, hIn]
    exact (hadm d).1 r a'
  have hPrepS : Prop21.PrepSpec Wcol (Prop21.colAtSlot q h τ)
      (colPrepWC W.colWiresC (Prop21.colAtSlot q h τ)) :=
    Prop21.prepLG_spec Wcol (Prop21.colAtSlot q h τ)
  have hColS : Prop21.ColQSpec Wcol (Prop21.colAtSlot q h τ)
      (colTestWC W.colWiresC (Prop21.colAtSlot q h τ)) := by
    rw [colTestWC_eq W.colWiresC hnW]
    exact Prop21.colQG_spec Wcol (Prop21.colAtSlot q h τ)
  have hChMdS : Prop21.ChMdSpec Wcol (colChMdWC W.colWiresC) :=
    Prop21.chMdG_spec Wcol
  have hColRec := records_colourStepDesc_teleWeights W.colWiresC (eWNCompL q h) hnW
    (U := U)
    (hU_mut := fun z z' hzz => by
      have hR : z ∘ W.labR = z' ∘ W.labR := funext fun i => hzz _ (by
        rintro (⟨y, hy⟩ | ⟨a, ha⟩)
        · rcases y with w | c <;> exact W.ne_of (by simp) hy
        · exact W.ne_of (by simp) ha)
      have hC : z ∘ W.labC = z' ∘ W.labC := funext fun j => hzz _ (by
        rintro (⟨y, hy⟩ | ⟨a, ha⟩)
        · rcases y with w | c <;> exact W.ne_of (by simp) hy
        · exact W.ne_of (by simp) ha)
      have hIn : z ∘ W.labIn = z' ∘ W.labIn := funext fun k => hzz _ (by
        rintro (⟨y, hy⟩ | ⟨a, ha⟩)
        · rcases y with w | c <;> exact W.ne_of (by simp) hy
        · exact W.ne_of (by simp) ha)
      funext p r; simp only [U, nodeChildUC, hR, hC, hIn])
    (hU_uni := fun z p r => decUCC_mem_unitaryGroup hq h _)
    (hPrep := hPrepS) (hCol := hColS) (hChMd := hChMdS)
    (Res := fun d v => ∃ u β, W.res τ d u β = v)
    (hRes_disj := fun d v ⟨u, β, hvu⟩ ⟨x, hx⟩ => by
      rcases x with (((s | i) | n) | a)
      · exact W.ne_of (by simp) (hx.trans hvu.symm)
      · fin_cases i <;> exact W.ne_of (by simp) (hx.trans hvu.symm)
      · rcases n with w | c <;> exact W.ne_of (by simp) (hx.trans hvu.symm)
      · exact W.ne_of (by simp) (hx.trans hvu.symm))
    (hU_res := fun d z z' hzz => by
      have hR : z ∘ W.labR = z' ∘ W.labR := funext fun i => hzz _ (fun ⟨_, _, h'⟩ => W.ne_of (by simp) h')
      have hC : z ∘ W.labC = z' ∘ W.labC := funext fun j => hzz _ (fun ⟨_, _, h'⟩ => W.ne_of (by simp) h')
      have hIn : z ∘ W.labIn = z' ∘ W.labIn := funext fun k => hzz _ (fun ⟨_, _, h'⟩ => W.ne_of (by simp) h')
      funext p r; simp only [U, nodeChildUC, hR, hC, hIn])
    (hP := fun d => slotPendC_isPending W hnW slotQ τ d)
    (hAdm_mut := fun d z z' hzz => by
      have hnm : ∀ x, ¬Wcol.Mut (W.e (.inl x)) := by
        intro x; rintro (⟨y, hy⟩ | ⟨a, ha⟩)
        · rcases y with w | c <;> exact W.ne_of (by simp) hy
        · exact W.ne_of (by simp) ha
      have hnm_gAdj : ∀ p, ¬Wcol.Mut (W.gAdj p) := by
        intro p; rintro (⟨y, hy⟩ | ⟨a, ha⟩)
        · rcases y with w | c <;> exact W.ne_of (by simp) hy
        · exact W.ne_of (by simp) ha
      have hnm_scr : ∀ s, ¬Wcol.Mut (W.callScr s) := by
        intro s; rintro (⟨y, hy⟩ | ⟨a, ha⟩)
        · rcases y with w | c <;> exact W.ne_of (by simp) hy
        · exact W.ne_of (by simp) ha
      have hnm_res : ∀ u β, ¬Wcol.Mut (W.res τ d u β) := by
        intro u β; rintro (⟨y, hy⟩ | ⟨a, ha⟩)
        · rcases y with w | c <;> exact W.ne_of (by simp) hy
        · exact W.ne_of (by simp) ha
      have hR : z ∘ W.labR = z' ∘ W.labR := funext fun i => hzz _ (hnm _)
      have hIn : z ∘ Fin.snoc W.labIn W.adj = z' ∘ Fin.snoc W.labIn W.adj :=
        funext fun k => Fin.lastCases
          (by simp only [Function.comp_apply, Fin.snoc_last]; exact hzz _ (hnm _))
          (fun j => by simp only [Function.comp_apply, Fin.snoc_castSucc]; exact hzz _ (hnm _)) k
      apply propext
      refine and_congr ?_ (and_congr ?_ ?_)
      · refine forall₂_congr fun r a' => by rw [hzz _ (hnm_gAdj _), hR, hIn]
      · refine forall_congr' fun s => by rw [hzz _ (hnm_scr s)]
      · refine forall₂_congr fun u β => by rw [hzz _ (hnm_res u β)])
    (hAdm_res := fun d d' hlt z z' hzz => by
      have hne : d' ≠ d := ne_of_gt hlt
      have hR : z ∘ W.labR = z' ∘ W.labR := funext fun i => hzz _ (fun ⟨_, _, h'⟩ => W.ne_of (by simp) h')
      have hIn : z ∘ Fin.snoc W.labIn W.adj = z' ∘ Fin.snoc W.labIn W.adj :=
        funext fun k => Fin.lastCases
          (by simp only [Function.comp_apply, Fin.snoc_last]; exact hzz _ (fun ⟨_, _, h'⟩ => W.ne_of (by simp) h'))
          (fun j => by simp only [Function.comp_apply, Fin.snoc_castSucc]; exact hzz _ (fun ⟨_, _, h'⟩ => W.ne_of (by simp) h')) k
      apply propext
      refine and_congr ?_ (and_congr ?_ ?_)
      · refine forall₂_congr fun r a' => by rw [hzz _ (fun ⟨_, _, h'⟩ => W.ne_of (by simp) h'), hR, hIn]
      · refine forall_congr' fun s => by rw [hzz _ (fun ⟨_, _, h'⟩ => W.ne_of (by simp) h')]
      · refine forall₂_congr fun u β => by
          rw [hzz _ (fun ⟨u', β', h'⟩ => hne (W.res_injective _ _ _ _ _ _ _ _ h').2.1)])
    (hnc := hnc τ) (hCall := hCall τ)
    (E := Prop21.preTsOp W.adj W.en (Prop21.colAtSlot q h τ) W.ts W.sig W.dat * E_out)
    (hE := hPreTs_out_supp)
  rw [show mCall + mCall + mCall = 3 * mCall by omega] at hColRec
  rw [← hMid_in] at hColRec
  have hSlot := records_timeSlotDesc_pieceW4 (eW := eWNCompL q h) W.timeSlotDisjC U (fun z => Node.σOf (z ∘ W.sel))
    (hU := fun z v => by
      have hR : Function.extend (Sum.elim W.ts (Sum.elim W.sig W.dat)) v z ∘ W.labR = z ∘ W.labR :=
        funext fun i => Function.extend_apply' _ _ _ (by rw [← W.nw_eq_sumElim]; rintro ⟨x, hx⟩; exact W.ne_of (by simp) hx)
      have hC : Function.extend (Sum.elim W.ts (Sum.elim W.sig W.dat)) v z ∘ W.labC = z ∘ W.labC :=
        funext fun j => Function.extend_apply' _ _ _ (by rw [← W.nw_eq_sumElim]; rintro ⟨x, hx⟩; exact W.ne_of (by simp) hx)
      have hIn : Function.extend (Sum.elim W.ts (Sum.elim W.sig W.dat)) v z ∘ W.labIn = z ∘ W.labIn :=
        funext fun k => Function.extend_apply' _ _ _ (by rw [← W.nw_eq_sumElim]; rintro ⟨x, hx⟩; exact W.ne_of (by simp) hx)
      funext p r; simp only [U, nodeChildUC, hR, hC, hIn])
    (hσ := fun z v => by
      have hsel : Function.extend (Sum.elim W.ts (Sum.elim W.sig W.dat)) v z ∘ W.sel = z ∘ W.sel :=
        funext fun s => Function.extend_apply' _ _ _ (by
          rw [← W.nw_eq_sumElim]; rintro ⟨x, hx⟩; exact absurd (W.nw4_injective hx) (by simp))
      simp only [hsel])
    (colourStepDesc_noCrossDep W.colWiresC (eWNCompL q h) _ _ _ (hnc τ))
    hts_supp hE_out_ts hColRec
  refine hSlot.congr_out ?_
  simp only [Matrix.mul_one, E_out]
  have hcomm_step : Commute (nodeStepSlotC hq W P τ) (nodeRemPendC W slotQ (τ.val + 1)) := by
    have heq : nodeStepSlotC hq W P τ = Colour.blk W.nw (fun z =>
        Node.stepEG (Prog.kap (Prop21.colAtSlot q h τ (z W.adj)))
          (Prog.pieceW4 (U z) (Prop21.colAtSlot q h τ (z W.adj)) (Node.σOf (z ∘ W.sel)))
          (z W.adj) (z W.en)) := by
      unfold nodeStepSlotC Prop21.stepOpG; rw [← W.nw_eq_sumElim]
    rw [heq]
    refine nodeAssembleDesc_comm_nw_rem W slotQ _ (fun τ' d' u' z v => ?_) _
    have h1 : Function.extend (W.res τ' d' u') v z W.adj = z W.adj :=
      Function.extend_apply' _ _ _ (fun ⟨β, hβ⟩ => W.ne_of (by simp) hβ)
    have h2 : Function.extend (W.res τ' d' u') v z W.en = z W.en :=
      Function.extend_apply' _ _ _ (fun ⟨β, hβ⟩ => W.ne_of (by simp) hβ)
    have h3 : Function.extend (W.res τ' d' u') v z ∘ W.sel = z ∘ W.sel :=
      funext fun s => Function.extend_apply' _ _ _ (fun ⟨β, hβ⟩ => W.ne_of (by simp) hβ)
    have h4 : U (Function.extend (W.res τ' d' u') v z) = U z := by
      have hR : Function.extend (W.res τ' d' u') v z ∘ W.labR = z ∘ W.labR :=
        funext fun i => Function.extend_apply' _ _ _ (fun ⟨β, hβ⟩ => W.ne_of (by simp) hβ)
      have hC : Function.extend (W.res τ' d' u') v z ∘ W.labC = z ∘ W.labC :=
        funext fun j => Function.extend_apply' _ _ _ (fun ⟨β, hβ⟩ => W.ne_of (by simp) hβ)
      have hIn : Function.extend (W.res τ' d' u') v z ∘ W.labIn = z ∘ W.labIn :=
        funext fun k => Function.extend_apply' _ _ _ (fun ⟨β, hβ⟩ => W.ne_of (by simp) hβ)
      funext p r; simp only [U, nodeChildUC, hR, hC, hIn]
    simp only [h1, h2, h3, h4]
  change nodeStepSlotC hq W P τ *
      (nodeRemPendC W slotQ (τ.val + 1) * (Prop21.prefixProd (nodeStepSlotC hq W P) τ.val * E2)) =
    nodeRemPendC W slotQ (τ.val + 1) * (Prop21.prefixProd (nodeStepSlotC hq W P) (τ.val + 1) * E2)
  rw [← Matrix.mul_assoc (nodeStepSlotC hq W P τ), hcomm_step.eq,
    Matrix.mul_assoc (nodeRemPendC W slotQ (τ.val + 1))]
  simp only [Prop21.prefixProd, dif_pos τ.isLt, Matrix.mul_assoc]

private lemma nodeAssembleDesc_full_op (W : NodeWiresC q h Lr Lc Lin Kper wP scrCall ι)
    (P : Bits (Fin Lr) → Bits (Fin Lc) → Bits (Fin Lin) → Round.FDesc (polyWalshFamC q) (h + 1)) :
    nodeHSelOpC W * (nodePostWOpC W P * (nodePostGOpC W *
      (Prop21.prefixProd (nodeStepSlotC hq W P) (2 ^ Round.hcL q h) *
        (nodePreGOpC W * (nodePreWOpC W P * (nodeSsfOpC W * nodeHSelOpC W)))))) =
    Colour.blk W.targ (fun z =>
      execOp (decUCC hq (h + 1) (P (z ∘ W.labR) (z ∘ W.labC) (z ∘ W.labIn)))
        (z W.adj) (z W.en)) := by
  let S := 2 ^ Round.hcL q h
  let cs := (Sec2.colList (Round.hcL q h)).reverse
  let U := nodeChildUC hq P W
  let sV : Bits ι → Bits (Fin ((polyWalshFamC q).r h)) :=
    fun z => (P (z ∘ W.labR) (z ∘ W.labC) (z ∘ W.labIn)).1.1
  let sW : Bits ι → Bits (Fin ((polyWalshFamC q).r h)) :=
    fun z => (P (z ∘ W.labR) (z ∘ W.labC) (z ∘ W.labIn)).1.2
  have hts_blk : Prop21.prefixProd (nodeStepSlotC hq W P) S =
      Colour.blk W.nw (fun z =>
        execOp (Logical.tsProd (Node.tsListG4 cs (U z) (Node.σOf (z ∘ W.sel)))) (z W.adj) (z W.en)) := by
    rw [Prop21.prefixProd_eq_tprod]
    have hstep_eq : nodeStepSlotC hq W P = fun τ => Colour.blk W.nw (fun z =>
        Node.stepEG (Prog.kap (Prop21.colAtSlot q h τ (z W.adj)))
          (Prog.pieceW4 (U z) (Prop21.colAtSlot q h τ (z W.adj)) (Node.σOf (z ∘ W.sel)))
          (z W.adj) (z W.en)) := by
      funext τ; unfold nodeStepSlotC Prop21.stepOpG; rw [← W.nw_eq_sumElim]
    rw [hstep_eq, Prop21.tprod_blk W.nw_injective]
    · congr 1; funext z
      rw [Node.execOp_tsListG4_eq cs (U z) (Node.σOf (z ∘ W.sel)) (z W.adj) (z W.en),
        Node.tprod_castG (Prop21.length_colList_rev (Round.hcL q h))]
      rfl
    · intro τ z v
      have h1 : Function.extend W.nw v z W.adj = z W.adj :=
        Function.extend_apply' _ _ _ (fun ⟨x, hx⟩ => W.ne_of (by simp) hx)
      have h2 : Function.extend W.nw v z W.en = z W.en :=
        Function.extend_apply' _ _ _ (fun ⟨x, hx⟩ => W.ne_of (by simp) hx)
      have h3 : Function.extend W.nw v z ∘ W.sel = z ∘ W.sel :=
        funext fun s => Function.extend_apply' _ _ _ (fun ⟨x, hx⟩ => absurd (W.nw4_injective hx) (by simp))
      have h4 : U (Function.extend W.nw v z) = U z := by
        have hR : Function.extend W.nw v z ∘ W.labR = z ∘ W.labR :=
          funext fun i => Function.extend_apply' _ _ _ (fun ⟨x, hx⟩ => W.ne_of (by simp) hx)
        have hC : Function.extend W.nw v z ∘ W.labC = z ∘ W.labC :=
          funext fun j => Function.extend_apply' _ _ _ (fun ⟨x, hx⟩ => W.ne_of (by simp) hx)
        have hIn : Function.extend W.nw v z ∘ W.labIn = z ∘ W.labIn :=
          funext fun k => Function.extend_apply' _ _ _ (fun ⟨x, hx⟩ => W.ne_of (by simp) hx)
        funext p r; simp only [U, nodeChildUC, hR, hC, hIn]
      simp only [h1, h2, h3, h4]
  have hR_nw_adj : ∀ (z : Bits ι) (v : Bits _), Function.extend W.nw v z W.adj = z W.adj :=
    fun z v => Function.extend_apply' _ _ _ (fun ⟨x, hx⟩ => W.ne_of (by simp) hx)
  have hR_nw_en : ∀ (z : Bits ι) (v : Bits _), Function.extend W.nw v z W.en = z W.en :=
    fun z v => Function.extend_apply' _ _ _ (fun ⟨x, hx⟩ => W.ne_of (by simp) hx)
  have hR_nw_lab : ∀ (z : Bits ι) (v : Bits _),
      Function.extend W.nw v z ∘ W.labR = z ∘ W.labR ∧
      Function.extend W.nw v z ∘ W.labC = z ∘ W.labC ∧
      Function.extend W.nw v z ∘ W.labIn = z ∘ W.labIn := fun z v =>
    ⟨funext fun i => Function.extend_apply' _ _ _ (fun ⟨x, hx⟩ => W.ne_of (by simp) hx),
     funext fun j => Function.extend_apply' _ _ _ (fun ⟨x, hx⟩ => W.ne_of (by simp) hx),
     funext fun k => Function.extend_apply' _ _ _ (fun ⟨x, hx⟩ => W.ne_of (by simp) hx)⟩
  have hR_nw_U : ∀ (z : Bits ι) (v : Bits _), U (Function.extend W.nw v z) = U z := fun z v => by
    obtain ⟨hR, hC, hIn⟩ := hR_nw_lab z v
    funext p r; simp only [U, nodeChildUC, hR, hC, hIn]
  have hR_nw_sel : ∀ (z : Bits ι) (v : Bits _), Function.extend W.nw v z ∘ W.sel = z ∘ W.sel :=
    fun z v =>
      funext fun s => Function.extend_apply' _ _ _ (fun ⟨x, hx⟩ => absurd (W.nw4_injective hx) (by simp))
  have hMid_op : nodePostWOpC W P * nodePostGOpC W *
      Prop21.prefixProd (nodeStepSlotC hq W P) (2 ^ Round.hcL q h) *
      nodePreGOpC W * nodePreWOpC W P =
      Colour.blk W.nw (fun z =>
        execOp (Node.nodeOpG4 cs (U z) (Node.σOf (z ∘ W.sel))
          ((polyWalshFamC q).V h (sV z)) ((polyWalshFamC q).V h (sW z))) (z W.adj) (z W.en)) := by
    rw [show Prop21.prefixProd (nodeStepSlotC hq W P) (2 ^ Round.hcL q h) =
        Colour.blk W.nw (fun z =>
          execOp (Logical.tsProd (Node.tsListG4 cs (U z) (Node.σOf (z ∘ W.sel)))) (z W.adj) (z W.en)) from hts_blk]
    unfold nodePostWOpC nodePostGOpC nodePreGOpC nodePreWOpC
    rw [Colour.blk_mul_blk W.nw_injective (fun z v => by
          obtain ⟨hR, hC, hIn⟩ := hR_nw_lab z v
          simp only [hR_nw_en, hR_nw_adj, hR, hC, hIn]),
      Colour.blk_mul_blk W.nw_injective (fun z v => by
          obtain ⟨hR, hC, hIn⟩ := hR_nw_lab z v
          simp only [hR_nw_en, hR_nw_adj, hR, hC, hIn]),
      Colour.blk_mul_blk W.nw_injective (fun z v => by
          obtain ⟨hR, hC, hIn⟩ := hR_nw_lab z v
          simp only [hR_nw_en, hR_nw_adj, hR, hC, hIn, hR_nw_U, hR_nw_sel]),
      Colour.blk_mul_blk W.nw_injective (fun z v => by
          obtain ⟨hR, hC, hIn⟩ := hR_nw_lab z v
          simp only [hR_nw_en, hR_nw_adj, hR, hC, hIn, hR_nw_U, hR_nw_sel])]
    congr 1; funext z
    rw [Prop21.execOp_nodeOpG4_op]
  have hR_nw4_en : ∀ (z : Bits ι) (v : Bits _), Function.extend W.nw4 v z W.en = z W.en :=
    fun z v => Function.extend_apply' _ _ _ (fun ⟨x, hx⟩ => W.ne_of (by simp) hx)
  have hR_nw4_adj : ∀ (z : Bits ι) (v : Bits _), Function.extend W.nw4 v z W.adj = z W.adj :=
    fun z v => Function.extend_apply' _ _ _ (fun ⟨x, hx⟩ => W.ne_of (by simp) hx)
  have hR_nw4_lab : ∀ (z : Bits ι) (v : Bits _),
      Function.extend W.nw4 v z ∘ W.labR = z ∘ W.labR ∧
      Function.extend W.nw4 v z ∘ W.labC = z ∘ W.labC ∧
      Function.extend W.nw4 v z ∘ W.labIn = z ∘ W.labIn := fun z v =>
    ⟨funext fun i => Function.extend_apply' _ _ _ (fun ⟨x, hx⟩ => W.ne_of (by simp) hx),
     funext fun j => Function.extend_apply' _ _ _ (fun ⟨x, hx⟩ => W.ne_of (by simp) hx),
     funext fun k => Function.extend_apply' _ _ _ (fun ⟨x, hx⟩ => W.ne_of (by simp) hx)⟩
  have hR_nw4_U : ∀ (z : Bits ι) (v : Bits _), U (Function.extend W.nw4 v z) = U z := fun z v => by
    obtain ⟨hR, hC, hIn⟩ := hR_nw4_lab z v
    funext p r; simp only [U, nodeChildUC, hR, hC, hIn]
  have hassoc : nodeHSelOpC W * (nodePostWOpC W P * (nodePostGOpC W *
      (Prop21.prefixProd (nodeStepSlotC hq W P) (2 ^ Round.hcL q h) *
        (nodePreGOpC W * (nodePreWOpC W P * (nodeSsfOpC W * nodeHSelOpC W)))))) =
      nodeHSelOpC W * ((nodePostWOpC W P * nodePostGOpC W *
        Prop21.prefixProd (nodeStepSlotC hq W P) (2 ^ Round.hcL q h) *
        nodePreGOpC W * nodePreWOpC W P) * nodeSsfOpC W * nodeHSelOpC W) := by
    simp only [Matrix.mul_assoc]
  rw [hassoc, hMid_op, show W.nw = (fun x => W.nw4 (.inr (.inr x))) from rfl,
    show W.sel = (fun s => W.nw4 (.inl s)) from rfl, Prop21.blk_nw_to_nw4 W.nw4_injective
    (fun z b => execOp (Node.nodeOpG4 cs (U z) (Node.σOf b)
      ((polyWalshFamC q).V h (sV z)) ((polyWalshFamC q).V h (sW z))) (z W.adj) (z W.en))]
  unfold nodeHSelOpC nodeSsfOpC
  rw [Colour.blk_mul_blk W.nw4_injective (fun z v => by
        obtain ⟨hR, hC, hIn⟩ := hR_nw4_lab z v
        simp only [hR_nw4_en, hR_nw4_adj, sV, sW, hR, hC, hIn, hR_nw4_U]),
    Colour.blk_mul_blk W.nw4_injective (fun z v => by
        obtain ⟨hR, hC, hIn⟩ := hR_nw4_lab z v
        simp only [hR_nw4_en, hR_nw4_adj, sV, sW, hR, hC, hIn, hR_nw4_U]),
    Colour.blk_mul_blk W.nw4_injective (Colour.readsOff_const _)]
  have hnw4_eq : W.nw4 = W.targ ∘ Round.eN4 (m := gridExpC q) h := rfl
  rw [hnw4_eq, Prop21.blk_comp_eq_liftOp W.targ_injective (Round.eN4 (m := gridExpC q) h).injective]
  congr 1; funext z
  rw [decUCC, decUCM, Node.execOp_liftOp (Round.eN4 (m := gridExpC q) h).injective]
  congr 1
  rw [← Node.nodeG4'_colList, Node.nodeG4', Node.execOp_sandwich, selectOp_eq_selOpG]
  rw [← Matrix.mul_assoc, selOpG_mul]
  congr 2
  refine congrArg selOpG (funext fun b => ?_)
  rw [Node.execOp_selBr, Matrix.mul_smul]
  congr 1
  split_ifs
  · exact (Node.flagFlip_comm _).symm
  · rw [Matrix.mul_one, Matrix.one_mul]; rfl

/-- **Main record theorem for `nodeAssembleDesc`**: consumes `pendAll W.lab W.resFlat` and applies
`decUCC hq (h + 1)` with exact weights `teleWeights (3 * 2 ^ Round.hcL q h * mCall)`. -/
theorem records_nodeAssembleDesc (W : NodeWiresC q h Lr Lc Lin Kper wP scrCall ι)
    (P : Bits (Fin Lr) → Bits (Fin Lc) → Bits (Fin Lin) → Round.FDesc (polyWalshFamC q) (h + 1))
    (slotQ : Bits (Fin (Lr + Lc + Lin)) → Fin (2 ^ Round.hcL q h) → Fin 3 → Fin Kper →
      Matrix (Fin (wP + wP)) (Fin (wP + wP)) (ZMod 2))
    {mCall : ℕ} {dCall : Fin (2 ^ Round.hcL q h) → Fin 3 → CircuitDesc ι}
    (hnc : ∀ τ d, (dCall τ d).NoCrossDep)
    {Kc : Type*} [Fintype Kc] [DecidableEq Kc]
    (hCall : ∀ (τ : Fin (2 ^ Round.hcL q h)) (d : Fin 3),
      Prop21.CallSpec (W.colWiresC.toColWires (wnCardC_eq_WW4C q h)) (nodeChildUC hq P W)
        (Prop21.colAtSlot q h τ) (slotPendC W slotQ τ d) (SlotAdmC W τ d)
        (teleWeights mCall) (dCall τ d).circ Kc)
    (E : Matrix (Bits ι) Kc ℂ)
    (hE : ∀ z k, E z k ≠ 0 → W.Good z) :
    RecordsAre (nodeAssembleDesc q hq h hh W P dCall).circ
      (Prop21.pendAll W.lab W.resFlat
        (fun u τ k => slotQ u τ (finProdFinEquiv.symm k).1 (finProdFinEquiv.symm k).2) * E)
      (Colour.blk W.targ (fun z =>
        execOp (decUCC hq (h + 1) (P (z ∘ W.labR) (z ∘ W.labC) (z ∘ W.labIn)))
          (z W.adj) (z W.en)) * E)
      (1 : Matrix Kc Kc ℂ) (teleWeights (3 * 2 ^ Round.hcL q h * mCall)) := by
  have hnW := wnCardC_eq_WW4C q h
  let S := 2 ^ Round.hcL q h
  let E1 : Matrix (Bits ι) Kc ℂ := Circ.listOp (Prop21.gSplitAdj W.gIn W.adj W.gAdj) * E
  let E2 : Matrix (Bits ι) Kc ℂ :=
    nodePreGOpC W * (nodePreWOpC W P * (nodeSsfOpC W * (nodeHSelOpC W * E1)))
  have hE2_base : ∀ z k, E2 z k ≠ 0 → NodeBaseInvC W hnW z :=
    Prop21.supp_blk_mul (fun _ _ => nodeBaseInvC_of_agreeOff_nw W hnW)
      (Prop21.supp_blk_mul (fun _ _ => nodeBaseInvC_of_agreeOff_nw W hnW)
        (Prop21.supp_blk_mul (fun _ _ => nodeBaseInvC_of_agreeOff_nw4 W hnW)
          (Prop21.supp_blk_mul (fun _ _ => nodeBaseInvC_of_agreeOff_nw4 W hnW)
            (nodeBaseInvC_gSplitAdj W hnW hE))))
  have hLoop := (Prop21.recordsAre_fin_loop
    (fun τ : Fin S =>
      (timeSlotDesc (eWNCompL q h) W.adj W.en W.tsE (Prop21.colAtSlot q h τ) W.ts W.sig W.tsAnc
        (colourStepDesc W.colWiresC (eWNCompL q h)
          (colPrepWC W.colWiresC (Prop21.colAtSlot q h τ))
          (colTestWC W.colWiresC (Prop21.colAtSlot q h τ))
          (colChMdWC W.colWiresC) (dCall τ))).circ)
    (fun k => nodeRemPendC W slotQ k * (Prop21.prefixProd (nodeStepSlotC hq W P) k * E2))
    (fun τ => by
      have hP := Prop21.prepLG_spec (W.colWiresC.toColWires hnW) (Prop21.colAtSlot q h τ)
      have hQ := Prop21.colQG_spec (W.colWiresC.toColWires hnW) (Prop21.colAtSlot q h τ)
      have hM := Prop21.chMdG_spec (W.colWiresC.toColWires hnW)
      rw [← colPrepWC_eq W.colWiresC hnW] at hP
      rw [← colTestWC_eq W.colWiresC hnW] at hQ
      rw [← colChMdWC_eq W.colWiresC hnW] at hM
      exact timeSlotDesc_elem W.timeSlotDisjC
        (colourStepDesc_noCrossDep W.colWiresC (eWNCompL q h) _ _ _ (hnc τ))
        (counts_colourStepDesc W.colWiresC (eWNCompL q h) hnW hP hQ hM (hnc τ)
          (fun d => (hCall τ d).elem)).1)
    (fun τ => nodeAssembleDesc_loop_step W hnW P slotQ hnc hCall E2 hE2_base τ)).2.1
  have hE0_eq : nodeRemPendC W slotQ 0 * (Prop21.prefixProd (nodeStepSlotC hq W P) 0 * E2) =
      Prop21.pendAll W.labAdj W.resFlat
        (fun x τ k => slotQ (Fin.init x) (if x (Fin.last (Lr + Lc + Lin)) then τ.rev else τ)
          (finProdFinEquiv.symm k).1 (finProdFinEquiv.symm k).2) * E2 := by
    simp only [nodeRemPendC, List.drop_zero, Prop21.prefixProd, Matrix.one_mul]
    rw [← pendAll_split_slotsC W slotQ]
  have hES_eq : nodeRemPendC W slotQ (2 ^ Round.hcL q h) *
        (Prop21.prefixProd (nodeStepSlotC hq W P) (2 ^ Round.hcL q h) * E2) =
      Prop21.prefixProd (nodeStepSlotC hq W P) (2 ^ Round.hcL q h) * E2 := by
    have hdropS : (List.finRange (2 ^ Round.hcL q h)).drop (2 ^ Round.hcL q h) = [] := by
      rw [List.drop_eq_nil_iff]; simp
    simp only [nodeRemPendC, hdropS, List.map_nil, List.prod_nil, Matrix.one_mul]
  rw [hE0_eq, show nodeRemPendC W slotQ S * (Prop21.prefixProd (nodeStepSlotC hq W P) S * E2) =
        Prop21.prefixProd (nodeStepSlotC hq W P) S * E2 from hES_eq,
      show S * (3 * mCall) = 3 * S * mCall by ring] at hLoop
  rw [nodeAssembleDesc_circ q hq h hh W P hnc]
  have h1 := RecordsAre.ofList_seq (gs :=
      Prop21.gSplitAdj W.gIn W.adj W.gAdj ++
      Prop21.revSwapPend W.adj W.resFlat ++
      Circ.hReg W.sel ++
      Prop21.selSignFlagG W.en W.sel W.flag4 (W.selAnc 0) (W.selAnc 1) (W.selAnc 2) ++
      preWalshGatesC q hq h hh W P ++
      Prop21.preGradeG W.adj W.en W.grade (W.gradeAnc 0) (W.gradeAnc 1))
    (hLoop.congr_in (nodeAssembleDesc_preList_eval W hnW P slotQ E hE).symm)
  have h2 := Parity.RecordsAre.seq_ofList (gs :=
      Prop21.postGradeG W.adj W.en W.grade (W.gradeAnc 0) (W.gradeAnc 1) ++
      postWalshGatesC q hq h hh W P ++
      Circ.hReg W.sel ++
      (Prop21.gSplitAdj W.gIn W.adj W.gAdj).reverse) h1
  refine h2.congr_out ?_
  rw [Matrix.mul_one, Matrix.mul_one]
  simp only [Circ.listOp_append, Matrix.mul_assoc]
  have hS_base := nodeAssembleDesc_done_base (hq := hq) W hnW P hE2_base S
  rw [Prop21.listOp_postGradeG_mul W.gradeWires (fun z c hz =>
      ⟨(hS_base z c hz).gradeAnc 0, (hS_base z c hz).gradeAnc 1⟩),
    show W.grade = W.nw Prog.gN from rfl, Prop21.postGradeOp_eq_blk_nw W.nw_injective]
  change _ * (_ * (_ * (nodePostGOpC W * (Prop21.prefixProd (nodeStepSlotC hq W P) S * E2)))) = _
  have hPG_base : ∀ z c, (nodePostGOpC W * (Prop21.prefixProd (nodeStepSlotC hq W P) S * E2)) z c ≠ 0 →
      NodeBaseInvC W hnW z :=
    Prop21.supp_blk_mul (fun _ _ => nodeBaseInvC_of_agreeOff_nw W hnW) hS_base
  rw [listOp_postWalshGatesC_mul W hnW P _ hPG_base, show W.sel = (fun s => W.nw4 (.inl s)) from rfl,
    Prop21.listOp_hReg_sel_eq_blk_nw4 W.nw4_injective]
  change Circ.listOp (Prop21.gSplitAdj W.gIn W.adj W.gAdj).reverse *
      (nodeHSelOpC W * (nodePostWOpC W P * (nodePostGOpC W *
        (Prop21.prefixProd (nodeStepSlotC hq W P) S * E2)))) = _
  have hrw : nodeHSelOpC W * (nodePostWOpC W P * (nodePostGOpC W *
      (Prop21.prefixProd (nodeStepSlotC hq W P) S * E2))) =
      Colour.blk W.targ (fun z =>
        execOp (decUCC hq (h + 1) (P (z ∘ W.labR) (z ∘ W.labC) (z ∘ W.labIn)))
          (z W.adj) (z W.en)) * E1 := by
    have ha : nodeHSelOpC W * (nodePostWOpC W P * (nodePostGOpC W *
        (Prop21.prefixProd (nodeStepSlotC hq W P) S * E2))) =
        (nodeHSelOpC W * (nodePostWOpC W P * (nodePostGOpC W *
          (Prop21.prefixProd (nodeStepSlotC hq W P) S *
            (nodePreGOpC W * (nodePreWOpC W P * (nodeSsfOpC W * nodeHSelOpC W))))))) * E1 := by
      simp only [E2, Matrix.mul_assoc]
    rw [ha, nodeAssembleDesc_full_op W P]
  have hcomm_rev_targ :
      Commute (Circ.listOp (Prop21.gSplitAdj W.gIn W.adj W.gAdj).reverse)
        (Colour.blk W.targ (fun z =>
          execOp (decUCC hq (h + 1) (P (z ∘ W.labR) (z ∘ W.labC) (z ∘ W.labIn)))
            (z W.adj) (z W.en))) := by
    refine Prop21.comm_classical_blk (Circ.classical_reverse (Prop21.gSplitAdj_classical _ _ _))
      (((Prop21.gSplitAdj_frame W.gIn W.adj W.gAdj).reverse).mono fun v hv a ha => by
        rcases hv with ⟨_, rfl⟩ | rfl | ⟨_, rfl⟩ <;> exact W.ne_of (by simp) ha)
      (fun z => ?_)
    have hnt : ∀ v, (∀ p, W.gAdj p ≠ v) →
        Circ.listFn (Prop21.gSplitAdj W.gIn W.adj W.gAdj).reverse z v = z v := fun v hv =>
      Prop21.listFn_of_notTarget (Prop21.notTarget_reverse (Prop21.gSplitAdj_notTarget W.gIn W.adj W.gAdj hv)) z
    have hR : Circ.listFn (Prop21.gSplitAdj W.gIn W.adj W.gAdj).reverse z ∘ W.labR = z ∘ W.labR :=
      funext fun i => hnt _ (fun _ => W.ne_of (by simp))
    have hC : Circ.listFn (Prop21.gSplitAdj W.gIn W.adj W.gAdj).reverse z ∘ W.labC = z ∘ W.labC :=
      funext fun j => hnt _ (fun _ => W.ne_of (by simp))
    have hIn : Circ.listFn (Prop21.gSplitAdj W.gIn W.adj W.gAdj).reverse z ∘ W.labIn = z ∘ W.labIn :=
      funext fun k => hnt _ (fun _ => W.ne_of (by simp))
    have hadj : Circ.listFn (Prop21.gSplitAdj W.gIn W.adj W.gAdj).reverse z W.adj = z W.adj :=
      hnt _ (fun _ => W.ne_of (by simp))
    have hen : Circ.listFn (Prop21.gSplitAdj W.gIn W.adj W.gAdj).reverse z W.en = z W.en :=
      hnt _ (fun _ => W.ne_of (by simp))
    simp only [hR, hC, hIn, hadj, hen]
  rw [hrw, ← Matrix.mul_assoc, hcomm_rev_targ.eq, Matrix.mul_assoc]
  simp only [E1, ← Matrix.mul_assoc (Circ.listOp (Prop21.gSplitAdj _ _ _).reverse),
    Prop21.listOp_gSplitAdj_rev_mul, Matrix.one_mul]

end NodeAssembleProofs

end NodeAssembleDesc

/-! ### Part 7.3: Computable `LevWiresC`, `DescLevel`, `PackSupWiresC`, and `packedChildCallDesc` -/

section PackedCallDesc

/-- Computable wire domain for one recursive level at height `H` (mirroring `Prop21.LevDom`). -/
abbrev LevDomC (q H Lr Lc Lin scrN : ℕ) : Type :=
  ((Fin Lr ⊕ Fin Lc ⊕ Fin Lin) ⊕ (Bits (Fin Lr) × Bits (Fin Lin)) ⊕ (Unit ⊕ Unit)) ⊕
  (PWC q H ⊕ (Fin (nTrHC q H) × Fin 3 × Fin (wLevHC q H + wLevHC q H)) ⊕ Fin scrN)

/-- Computable injective wire placement for one recursive level inside ambient `ι`. -/
structure LevWiresC (q H Lr Lc Lin scrN : ℕ) (ι : Type) where
  e : LevDomC q H Lr Lc Lin scrN → ι
  inj : Function.Injective e

namespace LevWiresC

variable {q H Lr Lc Lin scrN : ℕ} {ι : Type}
variable (W : LevWiresC q H Lr Lc Lin scrN ι)

lemma ne_of {a b : LevDomC q H Lr Lc Lin scrN} (hab : a ≠ b) : W.e a ≠ W.e b :=
  fun h' => hab (W.inj h')

def labR (i : Fin Lr) : ι := W.e (.inl (.inl (.inl i)))
def labC (j : Fin Lc) : ι := W.e (.inl (.inl (.inr (.inl j))))
def labIn (k : Fin Lin) : ι := W.e (.inl (.inl (.inr (.inr k))))
def lab : Fin (Lr + Lc + Lin) → ι := Fin.append (Fin.append W.labR W.labC) W.labIn
def gIn (p : Bits (Fin Lr) × Bits (Fin Lin)) : ι := W.e (.inl (.inr (.inl p)))
def adj : ι := W.e (.inl (.inr (.inr (.inl ()))))
def en : ι := W.e (.inl (.inr (.inr (.inr ()))))
def targ (v : PWC q H) : ι := W.e (.inr (.inl v))
def res (i : Fin (nTrHC q H)) (d : Fin 3) (β : Fin (wLevHC q H + wLevHC q H)) : ι :=
  W.e (.inr (.inr (.inl (i, d, β))))
def scr (s : Fin scrN) : ι := W.e (.inr (.inr (.inr s)))

def Clean (z : Bits ι) : Prop :=
  (∀ i d β, z (W.res i d β) = false) ∧ (∀ s, z (W.scr s) = false)

def Good (z : Bits ι) : Prop := Prop21.GoodG W.labR W.labIn W.gIn z ∧ W.Clean z

lemma targ_injective : Function.Injective W.targ := fun _ _ h' => by
  have := W.inj h'; simpa using this

lemma res_injective : ∀ i₁ d₁ β₁ i₂ d₂ β₂,
    W.res i₁ d₁ β₁ = W.res i₂ d₂ β₂ → i₁ = i₂ ∧ d₁ = d₂ ∧ β₁ = β₂ := by
  intro i₁ d₁ β₁ i₂ d₂ β₂ h'
  have := W.inj h'; simpa using this

lemma lab_mem_inl (a : Fin (Lr + Lc + Lin)) :
    ∃ x : Fin Lr ⊕ Fin Lc ⊕ Fin Lin, W.lab a = W.e (.inl (.inl x)) := by
  refine Fin.addCases (fun i1 => ?_) (fun k => ?_) a
  · refine Fin.addCases (fun i => ?_) (fun j => ?_) i1
    · exact ⟨.inl i, by simp [LevWiresC.lab, LevWiresC.labR]⟩
    · exact ⟨.inr (.inl j), by simp [LevWiresC.lab, LevWiresC.labC]⟩
  · exact ⟨.inr (.inr k), by simp [LevWiresC.lab, LevWiresC.labIn]⟩

lemma lab_ne_res (a : Fin (Lr + Lc + Lin)) (i : Fin (nTrHC q H)) (d : Fin 3)
    (β : Fin (wLevHC q H + wLevHC q H)) : W.lab a ≠ W.res i d β := by
  obtain ⟨x, hx⟩ := W.lab_mem_inl a
  rw [hx]; exact W.ne_of (by simp)

end LevWiresC

/-- Computable `CircuitDesc`-producing recursive level bundle at height `H`, mirroring
`Prop21.ElemLevel` on `PWC q H` and `decUCC hq H` with zero noncomputable choices in `Type`. -/
structure DescLevel (q : ℕ) (hq : 4095 ≤ q) (pub : PublicLevelData q)
    (H : ℕ) (hH1 : 1 ≤ H) (hHk : H ≤ Depth.kk q + 1) where
  mat : Round.FDesc (polyWalshFamC q) H → Fin (nTrHC q H) →
    Matrix (Fin (wLevHC q H)) (Fin (wLevHC q H)) (ZMod 2)
  scrN : ℕ → ℕ → ℕ → ℕ
  buildDesc : ∀ (Lr Lc Lin : ℕ),
    (Bits (Fin Lr) → Bits (Fin Lc) → Bits (Fin Lin) → Round.FDesc (polyWalshFamC q) H) →
    ∀ {ι : Type} [DecidableEq ι], LevWiresC q H Lr Lc Lin (scrN Lr Lc Lin) ι → CircuitDesc ι
  scrN_eq : ∀ Lr Lc Lin,
    scrN Lr Lc Lin =
      (Prop21.elemLevel_upto polyWalshCoherentSeedFamC detScheduleBanks hq H hH1 hHk).scrN
        Lr Lc Lin
  buildDesc_noCrossDep : ∀ (Lr Lc Lin : ℕ)
    (P : Bits (Fin Lr) → Bits (Fin Lc) → Bits (Fin Lin) → Round.FDesc (polyWalshFamC q) H)
    {ι : Type} [DecidableEq ι] (W : LevWiresC q H Lr Lc Lin (scrN Lr Lc Lin) ι),
    (buildDesc Lr Lc Lin P W).NoCrossDep
  buildDesc_elem : ∀ (Lr Lc Lin : ℕ)
    (P : Bits (Fin Lr) → Bits (Fin Lc) → Bits (Fin Lin) → Round.FDesc (polyWalshFamC q) H)
    {ι : Type} [Fintype ι] [DecidableEq ι] (W : LevWiresC q H Lr Lc Lin (scrN Lr Lc Lin) ι),
    (buildDesc Lr Lc Lin P W).circ.Elem
  buildDesc_bounds : ∀ (Lr Lc Lin : ℕ)
    (P : Bits (Fin Lr) → Bits (Fin Lc) → Bits (Fin Lin) → Round.FDesc (polyWalshFamC q) H)
    {ι : Type} [Fintype ι] [DecidableEq ι] (W : LevWiresC q H Lr Lc Lin (scrN Lr Lc Lin) ι),
    Prop21.LevelBounds
      (Prop21.elemLevel_upto polyWalshCoherentSeedFamC detScheduleBanks hq H hH1 hHk).cost
      Lr Lc Lin (scrN Lr Lc Lin) (buildDesc Lr Lc Lin P W).circ
  buildDesc_records : pub.Valid hq → ∀ (Lr Lc Lin : ℕ)
    (P : Bits (Fin Lr) → Bits (Fin Lc) → Bits (Fin Lin) → Round.FDesc (polyWalshFamC q) H)
    {ι : Type} [Fintype ι] [DecidableEq ι] (W : LevWiresC q H Lr Lc Lin (scrN Lr Lc Lin) ι)
    {Kc : Type} [Fintype Kc] [DecidableEq Kc] (E : Matrix (Bits ι) Kc ℂ),
    (∀ z k, E z k ≠ 0 → W.Good z) →
    RecordsAre (buildDesc Lr Lc Lin P W).circ
      (Prop21.pendAll W.lab W.res (fun u i _ =>
        Parity.blockQ (mat (P (Prop21.labR u) (Prop21.labC u) (Prop21.labIn u)) i)) * E)
      (Colour.blk W.targ (fun z =>
        execOp (decUCC hq H (P (z ∘ W.labR) (z ∘ W.labC) (z ∘ W.labIn))) (z W.adj) (z W.en)) * E)
      (1 : Matrix Kc Kc ℂ) (teleWeights (Prop21.tauRec detScheduleBanks hq H))

/-- Computable width of `Supply.RegNL qS H w`. -/
def regNLNC (qS H w : ℕ) : ℕ :=
  qS * qS + (qS + (qS + (qS * qS + (qS * qS +
    (H * (3 * (w + w)) + H * ((qS * qS + (qS + qS)) * (w + w)))))))

/-- Canonical computable linear equivalence `Supply.RegNL qS H w ≃ Fin (regNLNC qS H w)`. -/
def eRegNLC (qS H w : ℕ) : Supply.RegNL qS H w ≃ Fin (regNLNC qS H w) :=
  let eq2 : Fin qS × Fin qS ≃ Fin (qS * qS) := finProdFinEquiv
  let e5 : Fin H × Fin 3 × Fin (w + w) ≃ Fin (H * (3 * (w + w))) :=
    prodEquivC (Equiv.refl (Fin H)) (prodEquivC (Equiv.refl (Fin 3)) (Equiv.refl (Fin (w + w))))
  let e6 : Fin H × Parity.Enc qS × Fin (w + w) ≃ Fin (H * ((qS * qS + (qS + qS)) * (w + w))) :=
    prodEquivC (Equiv.refl (Fin H)) (prodEquivC (Supply.encFin qS) (Equiv.refl (Fin (w + w))))
  sumEquivC eq2
    (sumEquivC (Equiv.refl (Fin qS))
      (sumEquivC (Equiv.refl (Fin qS))
        (sumEquivC eq2 (sumEquivC eq2 (sumEquivC e5 e6)))))

/-- Computable width of `Prop21.PackBankScr q j w Rb nA`. -/
def packBankScrNC (q j w Rb nA : ℕ) : ℕ :=
  Prop21.hEv q j * w + (Prop21.hEv q j * w + (Rb * w + (Rb * w + nA)))

/-- Canonical computable linear equivalence for `Prop21.PackBankScr`. -/
def ePackBankScrC (q j w Rb nA : ℕ) :
    Prop21.PackBankScr q j w Rb nA ≃ Fin (packBankScrNC q j w Rb nA) :=
  sumEquivC finProdFinEquiv
    (sumEquivC finProdFinEquiv
      (sumEquivC finProdFinEquiv (sumEquivC finProdFinEquiv (Equiv.refl (Fin nA)))))

/-- Computable width of `Prop21.PackCorrScr Lc mP`. -/
def packCorrScrNC (Lc mP : ℕ) : ℕ :=
  2 ^ Lc + (2 ^ Lc * (mP + 1) + (1 + (mP + 1)))

/-- Canonical computable linear equivalence for `Prop21.PackCorrScr`. -/
def ePackCorrScrC (Lc mP : ℕ) : Prop21.PackCorrScr Lc mP ≃ Fin (packCorrScrNC Lc mP) :=
  let eLc := (Prop21.bitsEquivFin Lc).symm
  sumEquivC eLc
    (sumEquivC (prodEquivC eLc (Equiv.refl (Fin (mP + 1))))
      (sumEquivC unitEquivFinOneC (sumEquivC (Equiv.refl (Fin mP)) unitEquivFinOneC)))

/-- Computable packed-supply scratch domain at height `H + 1` (`j = kk q - H`). -/
abbrev PackSupScrC (q H Lr Lc LinP : ℕ) : Type :=
  let j := Depth.kk q - H
  let Rb := bankRC q j
  let k := bankKC q j
  let w := wLevHC q H
  let mP := Rb * w + Rb * w
  Supply.RegNL (Prop21.qSz q j) (nTrHC q H) w ⊕
    Fin (Prop21.Mgrp q j) ⊕
    Prop21.PackBankScr q j w Rb (Bank.BatchW.ancN k Rb) ⊕
    Prop21.PackCorrScr Lc mP ⊕
    (Bits (Fin Lr) × Bits (Fin (LinP + Prop21.addrExp q H))) ⊕
    Unit

/-- Exact computable width of `PackSupScrC q H Lr Lc LinP`. -/
def packSupScrNC (q H Lr Lc LinP : ℕ) : ℕ :=
  let j := Depth.kk q - H
  let Rb := bankRC q j
  let k := bankKC q j
  let w := wLevHC q H
  let mP := Rb * w + Rb * w
  regNLNC (Prop21.qSz q j) (nTrHC q H) w +
    (Prop21.Mgrp q j +
      (packBankScrNC q j w Rb (Bank.BatchW.ancN k Rb) +
        (packCorrScrNC Lc mP + (2 ^ Lr * 2 ^ (LinP + Prop21.addrExp q H) + 1))))

/-- Canonical computable linear equivalence `PackSupScrC ≃ Fin (packSupScrNC ...)`. -/
def ePackSupScrC (q H Lr Lc LinP : ℕ) :
    PackSupScrC q H Lr Lc LinP ≃ Fin (packSupScrNC q H Lr Lc LinP) :=
  let j := Depth.kk q - H
  let Rb := bankRC q j
  let k := bankKC q j
  let w := wLevHC q H
  let mP := Rb * w + Rb * w
  sumEquivC (eRegNLC (Prop21.qSz q j) (nTrHC q H) w)
    (sumEquivC (Equiv.refl (Fin (Prop21.Mgrp q j)))
      (sumEquivC (ePackBankScrC q j w Rb (Bank.BatchW.ancN k Rb))
        (sumEquivC (ePackCorrScrC Lc mP)
          (sumEquivC
            (prodEquivC (Prop21.bitsEquivFin Lr).symm
              (Prop21.bitsEquivFin (LinP + Prop21.addrExp q H)).symm)
            unitEquivFinOneC))))

lemma packSupScrNC_eq {q : ℕ} (hq : 4095 ≤ q) {H : ℕ} (hH1 : 1 ≤ H) (hH : H ≤ Depth.kk q)
    (Lr Lc LinP : ℕ) :
    packSupScrNC q H Lr Lc LinP =
      Fintype.card (Prop21.PackSupScr detScheduleBanks hq H hH1 hH Lr Lc LinP) := by
  have hj : Depth.kk q - H < Depth.kk q := by omega
  simp only [packSupScrNC, regNLNC, packBankScrNC, packCorrScrNC, Prop21.PackSupScr,
    Supply.RegNL, Parity.Enc, Prop21.PackBankScr, Prop21.PackCorrScr,
    Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, Fintype.card_unit,
    Fintype.card_fun, Fintype.card_bool]
  rw [bankRC_eq_Rb hq _ hj, bankKC_eq_k hq _ hj, wLevHC_eq_wLevH hq H, nTrHC_eq hq H]

/-- Computable combined scratch domain of one packed child call. -/
abbrev PackCallScrC (q H : ℕ) (chScrN : ℕ → ℕ → ℕ → ℕ) (Lr Lc Lin : ℕ) : Type :=
  PackSupScrC q H Lr Lc (Lin + 1) ⊕ Fin (chScrN Lr Lc (Lin + 1 + Prop21.addrExp q H))

/-- Exact computable scratch width of one packed child call. -/
def packCallScrNC (q H : ℕ) (chScrN : ℕ → ℕ → ℕ → ℕ) (Lr Lc Lin : ℕ) : ℕ :=
  packSupScrNC q H Lr Lc (Lin + 1) + chScrN Lr Lc (Lin + 1 + Prop21.addrExp q H)

/-- Canonical computable linear equivalence `PackCallScrC ≃ Fin (packCallScrNC ...)`. -/
def ePackCallScrC (q H : ℕ) (chScrN : ℕ → ℕ → ℕ → ℕ) (Lr Lc Lin : ℕ) :
    PackCallScrC q H chScrN Lr Lc Lin ≃ Fin (packCallScrNC q H chScrN Lr Lc Lin) :=
  sumEquivC (ePackSupScrC q H Lr Lc (Lin + 1)) (Equiv.refl _)

lemma packCallScrNC_eq {q : ℕ} (hq : 4095 ≤ q) {H : ℕ} (hH1 : 1 ≤ H) (hH : H ≤ Depth.kk q)
    {chScrN chScrN' : ℕ → ℕ → ℕ → ℕ} (hch : ∀ a b c, chScrN a b c = chScrN' a b c)
    (Lr Lc Lin : ℕ) :
    packCallScrNC q H chScrN Lr Lc Lin =
      Prop21.packCallScrN detScheduleBanks hq H hH1 hH chScrN' Lr Lc Lin := by
  unfold packCallScrNC Prop21.packCallScrN Prop21.PackCallScr
  rw [Fintype.card_sum, Fintype.card_fin, packSupScrNC_eq hq hH1 hH, hch]

/-- Computable external wire domain of the packed supply prefix at height `H + 1`. -/
abbrev PackSupExtC (q H Lr Lc LinP : ℕ) : Type :=
  (Fin Lr ⊕ Fin Lc ⊕ Fin LinP) ⊕
    (Bits (Fin Lr) × Bits (Fin LinP)) ⊕
    (Prog.FW (Round.hcL q H) (Round.jcL q H) ⊕ Fin (Round.jcL q H)) ⊕
    Fin (wLevHC q (H + 1) + wLevHC q (H + 1))

/-- Computable full wire domain of the packed supply prefix at height `H + 1`. -/
abbrev PackSupDomC (q H Lr Lc LinP : ℕ) : Type :=
  PackSupExtC q H Lr Lc LinP ⊕ PackSupScrC q H Lr Lc LinP

/-- Computable injective wire placement for the packed supply prefix and `gChildBuild`. -/
structure PackSupWiresC (q H Lr Lc LinP : ℕ) (ι : Type) where
  e : PackSupDomC q H Lr Lc LinP → ι
  inj : Function.Injective e

/-- Computable dense bank matrix `F̂` at height `H + 1` using `oneTileC` and `levelBankMC`. -/
def packBankMatC (q : ℕ) (hq : 4095 ≤ q) (pub : PublicLevelData q) {H : ℕ}
    (hH1 : 1 ≤ H) (hH : H ≤ Depth.kk q) {Lr Lc LinP : ℕ}
    (G : Bits (Fin (Lr + Lc + LinP)) → Fin (Prop21.Mgrp q (Depth.kk q - H)) →
      Fin (Prop21.qSz q (Depth.kk q - H)) × Fin (Prop21.qSz q (Depth.kk q - H)) →
      Fin (nTrHC q H) → Matrix (Fin (wLevHC q H)) (Fin (wLevHC q H)) (ZMod 2))
    (u : Bits (Fin (Lr + Lc + LinP))) :
    Matrix (Fin (bankRC q (Depth.kk q - H) * wLevHC q H))
      (Fin (bankRC q (Depth.kk q - H) * wLevHC q H)) (ZMod 2) :=
  Bank.BatchW.Fhat
    (oneTileC (Prop21.hEv q (Depth.kk q - H)) (wLevHC q H) (wLevHC_pos hq H))
    (levelBankMC q hq pub (Depth.kk q - H) (by omega))
    (Supply.bankData (Prop21.evEH hq hH1 hH) G u)

/-- Computable compact child matrix extracted from `G` via the child label. -/
def packChildMatC (q : ℕ) (hq : 4095 ≤ q) {H : ℕ} (hH : H ≤ Depth.kk q) {Lr Lc LinP : ℕ}
    (G : Bits (Fin (Lr + Lc + LinP)) → Fin (Prop21.Mgrp q (Depth.kk q - H)) →
      Fin (Prop21.qSz q (Depth.kk q - H)) × Fin (Prop21.qSz q (Depth.kk q - H)) →
      Fin (nTrHC q H) → Matrix (Fin (wLevHC q H)) (Fin (wLevHC q H)) (ZMod 2))
    (c : Fin (nTrHC q H)) (u : Bits (Fin (Lr + Lc + (LinP + Prop21.addrExp q H)))) :
    Matrix (Fin (wLevHC q H)) (Fin (wLevHC q H)) (ZMod 2) :=
  let ux : Bits (Fin (Lr + Lc + LinP)) :=
    Prop21.joinRCI (Prop21.labR u) (Prop21.labC u)
      (fun i => Prop21.labIn u (Fin.castAdd (Prop21.addrExp q H) i))
  let as := Prop21.bitsToGE hq hH (fun i => Prop21.labIn u (Fin.natAdd LinP i))
  G ux as.1 as.2 c

/-- Computable parent pending-state matrix reindexed to `Fin (wLevHC q (H + 1))`. -/
def packParentMatC (q : ℕ) (hq : 4095 ≤ q) (pub : PublicLevelData q) {H : ℕ}
    (hH1 : 1 ≤ H) (hH : H ≤ Depth.kk q) {Lr Lc LinP : ℕ}
    (G : Bits (Fin (Lr + Lc + LinP)) → Fin (Prop21.Mgrp q (Depth.kk q - H)) →
      Fin (Prop21.qSz q (Depth.kk q - H)) × Fin (Prop21.qSz q (Depth.kk q - H)) →
      Fin (nTrHC q H) → Matrix (Fin (wLevHC q H)) (Fin (wLevHC q H)) (ZMod 2))
    (u : Bits (Fin (Lr + Lc + LinP))) :
    Matrix (Fin (wLevHC q (H + 1))) (Fin (wLevHC q (H + 1))) (ZMod 2) :=
  Matrix.reindex (finCongr (wLevHC_succ hH1 hH).symm)
    (finCongr (wLevHC_succ hH1 hH).symm) (packBankMatC q hq pub hH1 hH G u)

private lemma packSupplyC_op_arith
    {op q w wP Rb M ancN k2k hEv nTr C_anc Bcorr Lr Lc LinP : ℕ}
    (hwP : wP = Rb * w)
    (hOp : op ≤ nTr * 3 * (w + w) + 2 * (6 * (q * q) + nTr * (w + w) * (3 * (q * q) + 2 * q)) +
        (2 * (2 * (hEv * w) + 2 * (w * (2 * hEv + 6 * k2k + 3 * Rb))) +
          2 * (ancN * M) + (3 * (Rb * w + Rb * w) + Bcorr)))
    (hrt : 2 * k2k + 3 * Rb ≤ C_anc * Rb)
    (hancM : 2 * (ancN * M) ≤ 2 * C_anc * Rb * M)
    (hEvW : hEv * w ≤ wP)
    (hTrW : nTr * w ≤ wP)
    (hCopy : 2 * (nTr * (w + w) * (3 * (q * q) + 2 * q)) ≤ 12 * wP)
    (hBcorr : (Bcorr : ℝ) ≤
      2 * (48 * (((2 : ℝ) ^ Lr * (2 : ℝ) ^ Lc) / Real.logb 2 (2 + (2 : ℝ) ^ Lc) *
          ((2 : ℝ) ^ LinP * (2 * (wP : ℝ) + 1)) + (2 : ℝ) ^ Lc * (2 * (wP : ℝ) + 1)) +
        10 * (2 : ℝ) ^ Lc * ((2 * (wP : ℝ) + 1) + 1)) +
      3 * (2 * (wP : ℝ) + 1)) :
    (op : ℝ) ≤
      (36 * (q : ℝ) ^ 2 + (126 + 36 * (C_anc : ℝ)) * (wP : ℝ) +
        6 * (C_anc : ℝ) * (Rb : ℝ) * (M : ℝ) + 9) +
      120 * ((6 * wP + 4 : ℕ) : ℝ) * (2 : ℝ) ^ Lc +
      96 * ((3 * (2 * wP + 1) : ℕ) : ℝ) *
        (((2 : ℝ) ^ Lr * (2 : ℝ) ^ Lc) / Real.logb 2 (2 + (2 : ℝ) ^ Lc) * (2 : ℝ) ^ LinP) := by
  have hscat_op : 2 * (2 * (w * (2 * hEv + 6 * k2k + 3 * Rb))) ≤ (8 + 12 * C_anc) * wP := by
    have h63 : 6 * k2k + 3 * Rb ≤ 3 * (C_anc * Rb) := by
      have : 6 * k2k + 3 * Rb ≤ 3 * (2 * k2k + 3 * Rb) := by omega
      exact this.trans (Nat.mul_le_mul_left 3 hrt)
    calc 2 * (2 * (w * (2 * hEv + 6 * k2k + 3 * Rb)))
        = 8 * (hEv * w) + 4 * (w * (6 * k2k + 3 * Rb)) := by ring
      _ ≤ 8 * wP + 4 * (w * (3 * (C_anc * Rb))) :=
          Nat.add_le_add (Nat.mul_le_mul_left 8 hEvW)
            (Nat.mul_le_mul_left 4 (Nat.mul_le_mul_left w h63))
      _ = 8 * wP + 12 * C_anc * (Rb * w) := by ring
      _ = (8 + 12 * C_anc) * wP := by rw [← hwP]; ring
  have hnat_inner :
      op ≤ 12 * q ^ 2 + (36 + 12 * C_anc) * wP + 2 * C_anc * Rb * M + Bcorr := by
    have h1 : nTr * 3 * (w + w) ≤ 6 * wP := by
      calc nTr * 3 * (w + w) = 6 * (nTr * w) := by ring
        _ ≤ 6 * wP := Nat.mul_le_mul_left 6 hTrW
    have h2 : 2 * (6 * (q * q) + nTr * (w + w) * (3 * (q * q) + 2 * q)) ≤
        12 * q ^ 2 + 12 * wP := by
      have hq : q * q = q ^ 2 := (sq q).symm
      calc 2 * (6 * (q * q) + nTr * (w + w) * (3 * (q * q) + 2 * q))
          = 12 * q ^ 2 + 2 * (nTr * (w + w) * (3 * (q * q) + 2 * q)) := by rw [hq]; ring
        _ ≤ 12 * q ^ 2 + 12 * wP := Nat.add_le_add_left hCopy _
    have h3 : 2 * (2 * (hEv * w)) ≤ 4 * wP := by
      calc 2 * (2 * (hEv * w)) = 4 * (hEv * w) := by ring
        _ ≤ 4 * wP := Nat.mul_le_mul_left 4 hEvW
    have h4 : 3 * (Rb * w + Rb * w) = 6 * wP := by rw [← hwP]; ring
    have h5 : 2 * (2 * (hEv * w) + 2 * (w * (2 * hEv + 6 * k2k + 3 * Rb))) ≤
        (12 + 12 * C_anc) * wP := by
      have hsplit : 2 * (2 * (hEv * w) + 2 * (w * (2 * hEv + 6 * k2k + 3 * Rb))) =
          2 * (2 * (hEv * w)) + 2 * (2 * (w * (2 * hEv + 6 * k2k + 3 * Rb))) := by ring
      rw [hsplit]
      have h6 := Nat.add_le_add h3 hscat_op
      have h7 : 4 * wP + (8 + 12 * C_anc) * wP = (12 + 12 * C_anc) * wP := by ring
      omega
    have hsum : 6 * wP + (12 * q ^ 2 + 12 * wP) + (12 + 12 * C_anc) * wP + 6 * wP =
        12 * q ^ 2 + (36 + 12 * C_anc) * wP := by ring
    omega
  have hOp_real : (op : ℝ) ≤
      3 * (12 * (q : ℝ) ^ 2 + (36 + 12 * (C_anc : ℝ)) * (wP : ℝ) +
        2 * (C_anc : ℝ) * (Rb : ℝ) * (M : ℝ) + (Bcorr : ℝ)) := by
    have h3 : op ≤ 3 * (12 * q ^ 2 + (36 + 12 * C_anc) * wP + 2 * C_anc * Rb * M + Bcorr) :=
      hnat_inner.trans (Nat.le_mul_of_pos_left _ (by omega))
    exact_mod_cast h3
  have hB_eq :
      3 * (2 * (48 * (((2 : ℝ) ^ Lr * (2 : ℝ) ^ Lc) / Real.logb 2 (2 + (2 : ℝ) ^ Lc) *
          ((2 : ℝ) ^ LinP * (2 * (wP : ℝ) + 1)) + (2 : ℝ) ^ Lc * (2 * (wP : ℝ) + 1)) +
        10 * (2 : ℝ) ^ Lc * ((2 * (wP : ℝ) + 1) + 1)) +
      3 * (2 * (wP : ℝ) + 1)) =
      (18 * (wP : ℝ) + 9) +
      (696 * (wP : ℝ) + 408) * (2 : ℝ) ^ Lc +
      96 * (3 * (2 * (wP : ℝ) + 1)) *
        (((2 : ℝ) ^ Lr * (2 : ℝ) ^ Lc) / Real.logb 2 (2 + (2 : ℝ) ^ Lc) * (2 : ℝ) ^ LinP) := by
    ring
  have hLc_bound : (696 * (wP : ℝ) + 408) * (2 : ℝ) ^ Lc ≤
      120 * (6 * (wP : ℝ) + 4) * (2 : ℝ) ^ Lc :=
    mul_le_mul_of_nonneg_right (by linarith [Nat.cast_nonneg (α := ℝ) wP]) (by positivity)
  push_cast
  linarith

namespace PackSupWiresC

variable {q H Lr Lc LinP : ℕ} {ι : Type}
variable (W : PackSupWiresC q H Lr Lc LinP ι)

lemma ne_of {a b : PackSupDomC q H Lr Lc LinP} (hab : a ≠ b) : W.e a ≠ W.e b :=
  fun h' => hab (W.inj h')

def labR (i : Fin Lr) : ι := W.e (.inl (.inl (.inl i)))
def labC (i : Fin Lc) : ι := W.e (.inl (.inl (.inr (.inl i))))
def labInP (i : Fin LinP) : ι := W.e (.inl (.inl (.inr (.inr i))))
def gP (p : Bits (Fin Lr) × Bits (Fin LinP)) : ι := W.e (.inl (.inr (.inl p)))
def addr (v : Prog.FW (Round.hcL q H) (Round.jcL q H) ⊕ Fin (Round.jcL q H)) : ι :=
  W.e (.inl (.inr (.inr (.inl v))))
def rParent (i : Fin (wLevHC q (H + 1) + wLevHC q (H + 1))) : ι :=
  W.e (.inl (.inr (.inr (.inr i))))
def scr (s : PackSupScrC q H Lr Lc LinP) : ι := W.e (.inr s)
def regNL (r : Supply.RegNL (Prop21.qSz q (Depth.kk q - H)) (nTrHC q H) (wLevHC q H)) : ι :=
  W.scr (.inl r)
def indG (a : Fin (Prop21.Mgrp q (Depth.kk q - H))) : ι := W.scr (.inr (.inl a))
def bankTA (p : Fin (Prop21.hEv q (Depth.kk q - H)) × Fin (wLevHC q H)) : ι :=
  W.scr (.inr (.inr (.inl (.inl p))))
def bankTB (p : Fin (Prop21.hEv q (Depth.kk q - H)) × Fin (wLevHC q H)) : ι :=
  W.scr (.inr (.inr (.inl (.inr (.inl p)))))
def bankBL (p : Fin (bankRC q (Depth.kk q - H)) × Fin (wLevHC q H)) : ι :=
  W.scr (.inr (.inr (.inl (.inr (.inr (.inl p))))))
def bankBR (p : Fin (bankRC q (Depth.kk q - H)) × Fin (wLevHC q H)) : ι :=
  W.scr (.inr (.inr (.inl (.inr (.inr (.inr (.inl p)))))))
def bankAnc
    (g : Fin (Bank.BatchW.ancN (bankKC q (Depth.kk q - H)) (bankRC q (Depth.kk q - H)))) : ι :=
  W.scr (.inr (.inr (.inl (.inr (.inr (.inr (.inr g)))))))
def corrEC (c : Bits (Fin Lc)) : ι := W.scr (.inr (.inr (.inr (.inl (.inl c)))))
def corrW
    (p : Bits (Fin Lc) ×
      Fin (bankRC q (Depth.kk q - H) * wLevHC q H +
           bankRC q (Depth.kk q - H) * wLevHC q H + 1)) : ι :=
  W.scr (.inr (.inr (.inr (.inl (.inr (.inl p))))))
def corrAcc : ι := W.scr (.inr (.inr (.inr (.inl (.inr (.inr (.inl ())))))))
def corrC
    (k : Fin (bankRC q (Depth.kk q - H) * wLevHC q H +
              bankRC q (Depth.kk q - H) * wLevHC q H)) : ι :=
  W.scr (.inr (.inr (.inr (.inl (.inr (.inr (.inr (.inl k))))))))
def corrC0 : ι := W.scr (.inr (.inr (.inr (.inl (.inr (.inr (.inr (.inr ()))))))))
def gChild (ry : Bits (Fin Lr) × Bits (Fin (LinP + Prop21.addrExp q H))) : ι :=
  W.scr (.inr (.inr (.inr (.inr (.inl ry)))))
def tmp : ι := W.scr (.inr (.inr (.inr (.inr (.inr ())))))

def labX (i : Fin (Lr + Lc + LinP)) : ι :=
  Fin.addCases (Fin.addCases W.labR W.labC) W.labInP i
def labInCh (i : Fin (LinP + Prop21.addrExp q H)) : ι :=
  Fin.append W.labInP (Prop21.addrReg q H W.addr) i
def labChild (i : Fin (Lr + Lc + (LinP + Prop21.addrExp q H))) : ι :=
  Fin.addCases (Fin.addCases W.labR W.labC) W.labInCh i
def rParentBC (hH1 : 1 ≤ H) (hH : H ≤ Depth.kk q)
    (i : Fin (bankRC q (Depth.kk q - H) * wLevHC q H +
              bankRC q (Depth.kk q - H) * wLevHC q H)) : ι :=
  W.rParent (finCongr
    (congrArg₂ (· + ·) (wLevHC_succ hH1 hH).symm (wLevHC_succ hH1 hH).symm) i)

lemma labX_injective : Function.Injective W.labX := by
  intro i j hij; revert hij
  refine Fin.addCases (fun i1 => ?_) (fun i2 => ?_) i <;>
    refine Fin.addCases (fun j1 => ?_) (fun j2 => ?_) j <;> intro hij
  · simp only [labX, Fin.addCases_left] at hij; revert hij
    refine Fin.addCases (fun ir => ?_) (fun ic => ?_) i1 <;>
      refine Fin.addCases (fun jr => ?_) (fun jc => ?_) j1 <;> intro hij
    · simp only [Fin.addCases_left] at hij
      have := W.inj hij; simp only [labR, Sum.inl.injEq] at this; subst this; rfl
    · simp only [Fin.addCases_left, Fin.addCases_right] at hij; exact absurd hij (W.ne_of (by simp))
    · simp only [Fin.addCases_left, Fin.addCases_right] at hij; exact absurd hij (W.ne_of (by simp))
    · simp only [Fin.addCases_right] at hij
      have := W.inj hij; simp only [labC, Sum.inl.injEq, Sum.inr.injEq] at this; subst this; rfl
  · simp only [labX, Fin.addCases_left, Fin.addCases_right] at hij; revert hij
    refine Fin.addCases (fun _ => ?_) (fun _ => ?_) i1 <;> intro hij <;>
      simp only [Fin.addCases_left, Fin.addCases_right] at hij <;> exact absurd hij (W.ne_of (by simp))
  · simp only [labX, Fin.addCases_left, Fin.addCases_right] at hij; revert hij
    refine Fin.addCases (fun _ => ?_) (fun _ => ?_) j1 <;> intro hij <;>
      simp only [Fin.addCases_left, Fin.addCases_right] at hij <;> exact absurd hij (W.ne_of (by simp))
  · simp only [labX, Fin.addCases_right] at hij
    have := W.inj hij; simp only [labInP, Sum.inl.injEq, Sum.inr.injEq] at this; subst this; rfl

lemma labX_mem_ext (i : Fin (Lr + Lc + LinP)) :
    ∃ x : Fin Lr ⊕ Fin Lc ⊕ Fin LinP, W.labX i = W.e (.inl (.inl x)) := by
  refine Fin.addCases (fun i1 => ?_) (fun i2 => ?_) i
  · refine Fin.addCases (fun ir => ⟨.inl ir, by simp [labX, labR]⟩)
      (fun ic => ⟨.inr (.inl ic), by simp [labX, labC]⟩) i1
  · exact ⟨.inr (.inr i2), by simp [labX, labInP]⟩

lemma labX_ne_of_not_lbl {d : PackSupDomC q H Lr Lc LinP} (hd : ∀ x, d ≠ .inl (.inl x))
    (i : Fin (Lr + Lc + LinP)) : W.labX i ≠ W.e d := by
  obtain ⟨x, hx⟩ := W.labX_mem_ext i
  rw [hx]; exact W.ne_of (fun h => hd x h.symm)

lemma labR_comp_labX (z : Bits ι) : Prop21.labR (z ∘ W.labX) = z ∘ W.labR := by
  funext i; simp [Prop21.labR, labX]
lemma labC_comp_labX (z : Bits ι) : Prop21.labC (z ∘ W.labX) = z ∘ W.labC := by
  funext i; simp [Prop21.labC, labX]
lemma labIn_comp_labX (z : Bits ι) : Prop21.labIn (z ∘ W.labX) = z ∘ W.labInP := by
  funext i; simp [Prop21.labIn, labX]
lemma labColReg_labX : Prop21.labColReg W.labX = W.labC := by
  funext i; simp [Prop21.labColReg, labX]
lemma labR_comp_labChild (z : Bits ι) : Prop21.labR (z ∘ W.labChild) = z ∘ W.labR := by
  funext i; simp [Prop21.labR, labChild]
lemma labC_comp_labChild (z : Bits ι) : Prop21.labC (z ∘ W.labChild) = z ∘ W.labC := by
  funext i; simp [Prop21.labC, labChild]
lemma labIn_comp_labChild (z : Bits ι) :
    Prop21.labIn (z ∘ W.labChild) = Fin.append (z ∘ W.labInP) (z ∘ Prop21.addrReg q H W.addr) := by
  funext i
  simp only [Prop21.labIn, labChild, Function.comp_apply, Fin.addCases_right, labInCh]
  refine Fin.addCases (fun i1 => by simp [Fin.append_left]) (fun i2 => by simp [Fin.append_right]) i

/-- Computable `Supply.Wires` placement inside `W`. -/
def supWC : Supply.Wires ι ((Lr + Lc + LinP) + Prop21.Mgrp q (Depth.kk q - H))
    (Prop21.qSz q (Depth.kk q - H)) (nTrHC q H) (wLevHC q H) where
  e
    | .inl i => Fin.addCases W.labX W.indG i
    | .inr r => W.regNL r
  inj := by
    rintro (i | r) (i' | r') h
    · revert h
      refine Fin.addCases (fun a => ?_) (fun a => ?_) i <;>
        refine Fin.addCases (fun b => ?_) (fun b => ?_) i' <;> intro h
      · simp only [Fin.addCases_left] at h; rw [W.labX_injective h]
      · simp only [Fin.addCases_left, Fin.addCases_right] at h
        exact absurd h (W.labX_ne_of_not_lbl (by simp) a)
      · simp only [Fin.addCases_left, Fin.addCases_right] at h
        exact absurd h.symm (W.labX_ne_of_not_lbl (by simp) b)
      · simp only [Fin.addCases_right] at h
        have := W.inj h; simp only [indG, scr, Sum.inr.injEq, Sum.inl.injEq] at this; rw [this]
    · revert h
      refine Fin.addCases (fun a => ?_) (fun _ => ?_) i <;> intro h
      · simp only [Fin.addCases_left] at h; exact absurd h (W.labX_ne_of_not_lbl (by simp) a)
      · simp only [Fin.addCases_right] at h; exact absurd h (W.ne_of (by simp))
    · revert h
      refine Fin.addCases (fun b => ?_) (fun _ => ?_) i' <;> intro h
      · simp only [Fin.addCases_left] at h; exact absurd h.symm (W.labX_ne_of_not_lbl (by simp) b)
      · simp only [Fin.addCases_right] at h; exact absurd h (W.ne_of (by simp))
    · have := W.inj h; simp only [regNL, scr, Sum.inr.injEq, Sum.inl.injEq] at this; rw [this]

@[simp] lemma supWC_labX [Fintype ι] [DecidableEq ι] (i : Fin (Lr + Lc + LinP)) :
    W.supWC.labX i = W.labX i := by simp [Supply.Wires.labX, Supply.Wires.lab, supWC]

@[simp] lemma supWC_indG [Fintype ι] [DecidableEq ι] (a : Fin (Prop21.Mgrp q (Depth.kk q - H))) :
    W.supWC.indG a = W.indG a := by simp [Supply.Wires.indG, Supply.Wires.lab, supWC]

/-- Computable `Bank.BatchW` placement inside `W`. -/
def bankMapC (hq : 4095 ≤ q) (hH1 : 1 ≤ H) (hH : H ≤ Depth.kk q) :
    Bank.BatchW (Prop21.hEv q (Depth.kk q - H)) (fun _ => wLevHC q H)
      (Prop21.Mgrp q (Depth.kk q - H)) (bankRC q (Depth.kk q - H))
      (wLevHC q H) (Prop21.hEv q (Depth.kk q - H)) 0
      (Bank.BatchW.ancN (bankKC q (Depth.kk q - H)) (bankRC q (Depth.kk q - H))) → ι
  | .portA e i => W.regNL (.inr (.inr (.inr (.inr (.inr (.inr
      ((Prop21.evEH hq hH1 hH e).1, (Prop21.evEH hq hH1 hH e).2, Fin.castAdd (wLevHC q H) i)))))))
  | .portB e i => W.regNL (.inr (.inr (.inr (.inr (.inr (.inr
      ((Prop21.evEH hq hH1 hH e).1, (Prop21.evEH hq hH1 hH e).2, Fin.natAdd (wLevHC q H) i)))))))
  | .ind a => W.indG a
  | .tA t i => W.bankTA (t, i)
  | .tB t i => W.bankTB (t, i)
  | .iL _ k => k.elim0
  | .iR _ k => k.elim0
  | .bL r i => W.bankBL (r, i)
  | .bR r i => W.bankBR (r, i)
  | .anc g => W.bankAnc g

lemma bankMapC_injective (hq : 4095 ≤ q) (hH1 : 1 ≤ H) (hH : H ≤ Depth.kk q) :
    Function.Injective (W.bankMapC hq hH1 hH) := by
  intro x y hxy
  cases x with
  | iL _ k => exact k.elim0
  | iR _ k => exact k.elim0
  | portA e i =>
    cases y with
    | iL _ k => exact k.elim0
    | iR _ k => exact k.elim0
    | portA e' i' =>
      have h := W.inj hxy
      simp only [bankMapC, regNL, scr, Sum.inr.injEq, Sum.inl.injEq, Prod.mk.injEq] at h
      obtain ⟨h1, h2, h3⟩ := h
      obtain rfl := Prop21.evEH_inj hq hH1 hH h1 h2
      obtain rfl : i = i' := Fin.ext (by simpa using congrArg Fin.val h3)
      rfl
    | portB e' i' =>
      have h := W.inj hxy
      simp only [bankMapC, regNL, scr, Sum.inr.injEq, Sum.inl.injEq, Prod.mk.injEq] at h
      exact absurd h.2.2 (Supply.castAdd_ne_natAdd _ _)
    | _ =>
      have h := W.inj hxy
      simp [bankMapC, regNL, indG, bankTA, bankTB, bankBL, bankBR, bankAnc, scr] at h
  | portB e i =>
    cases y with
    | iL _ k => exact k.elim0
    | iR _ k => exact k.elim0
    | portA e' i' =>
      have h := W.inj hxy
      simp only [bankMapC, regNL, scr, Sum.inr.injEq, Sum.inl.injEq, Prod.mk.injEq] at h
      exact absurd h.2.2.symm (Supply.castAdd_ne_natAdd _ _)
    | portB e' i' =>
      have h := W.inj hxy
      simp only [bankMapC, regNL, scr, Sum.inr.injEq, Sum.inl.injEq, Prod.mk.injEq] at h
      obtain ⟨h1, h2, h3⟩ := h
      obtain rfl := Prop21.evEH_inj hq hH1 hH h1 h2
      obtain rfl : i = i' := Fin.ext (by simpa using congrArg Fin.val h3)
      rfl
    | _ =>
      have h := W.inj hxy
      simp [bankMapC, regNL, indG, bankTA, bankTB, bankBL, bankBR, bankAnc, scr] at h
  | _ =>
    cases y with
    | iL _ k => exact k.elim0
    | iR _ k => exact k.elim0
    | _ =>
      have h := W.inj hxy
      simp_all [bankMapC, regNL, indG, bankTA, bankTB, bankBL, bankBR, bankAnc, scr]

lemma bankMapC_scr (hq : 4095 ≤ q) (hH1 : 1 ≤ H) (hH : H ≤ Depth.kk q) (b)
    (hA : ∀ e i, b ≠ Bank.BatchW.portA e i) (hB : ∀ e i, b ≠ Bank.BatchW.portB e i)
    (hI : ∀ a, b ≠ Bank.BatchW.ind a) (x) : W.bankMapC hq hH1 hH b ≠ W.supWC.e x := by
  cases b with
  | portA e i => exact absurd rfl (hA e i)
  | portB e i => exact absurd rfl (hB e i)
  | ind a => exact absurd rfl (hI a)
  | iL _ k => exact k.elim0
  | iR _ k => exact k.elim0
  | tA _ _ | tB _ _ | bL _ _ | bR _ _ | anc _ =>
    rcases x with idx | r
    · refine Fin.addCases (fun j => ?_) (fun _ => ?_) idx
      · simp only [supWC, Fin.addCases_left, bankMapC]
        exact (W.labX_ne_of_not_lbl (by simp) j).symm
      · simp only [supWC, Fin.addCases_right, bankMapC]; exact W.ne_of (by simp)
    · simp only [supWC, bankMapC]; exact W.ne_of (by simp)

lemma bankMapC_ne_ext (hq : 4095 ≤ q) (hH1 : 1 ≤ H) (hH : H ≤ Depth.kk q) (b)
    {d : PackSupExtC q H Lr Lc LinP} : W.bankMapC hq hH1 hH b ≠ W.e (.inl d) := by
  cases b with
  | iL _ k => exact k.elim0
  | iR _ k => exact k.elim0
  | _ => simp only [bankMapC]; exact W.ne_of (by simp)

lemma bankMapC_ne_corr (hq : 4095 ≤ q) (hH1 : 1 ≤ H) (hH : H ≤ Depth.kk q) (b) {c} :
    W.bankMapC hq hH1 hH b ≠ W.scr (.inr (.inr (.inr c))) := by
  cases b with
  | iL _ k => exact k.elim0
  | iR _ k => exact k.elim0
  | _ => simp only [bankMapC]; exact W.ne_of (by simp)

lemma extReadWiresC :
    Prop21.ExtReadWires W.gP (Prop21.labColReg W.labX) W.corrEC W.corrW W.corrAcc
      (Prop21.wordDst W.corrC W.corrC0) where
  hec := fun _ _ h => by have := W.inj h; simpa [corrEC, scr] using this
  hW := fun _ _ h => by have := W.inj h; simpa [corrW, scr] using this
  hdst := fun i j h => by
    revert h
    refine Fin.cases ?_ (fun i' => ?_) i <;> refine Fin.cases ?_ (fun j' => ?_) j <;> intro h
    · rfl
    · exact absurd h (W.ne_of (by simp))
    · exact absurd h (W.ne_of (by simp))
    · have h1 := W.inj h
      simp only [Prop21.wordDst, Fin.cons_succ, corrC, scr, Sum.inr.injEq, Sum.inl.injEq] at h1
      exact congrArg Fin.succ (Fin.ext (congrArg Fin.val h1))
  hlc_ec := fun _ _ => by rw [W.labColReg_labX]; exact W.ne_of (by simp)
  hg_ec := fun _ _ => W.ne_of (by simp)
  hg_W := fun _ _ => W.ne_of (by simp)
  hg_acc := fun _ => W.ne_of (by simp)
  hg_dst := fun _ k => Fin.cases (W.ne_of (by simp)) (fun _ => W.ne_of (by simp)) k
  hlc_dst := fun _ k => by
    rw [W.labColReg_labX]; exact Fin.cases (W.ne_of (by simp)) (fun _ => W.ne_of (by simp)) k
  hec_W := fun _ _ => W.ne_of (by simp)
  hec_acc := fun _ => W.ne_of (by simp)
  hec_dst := fun _ k => Fin.cases (W.ne_of (by simp)) (fun _ => W.ne_of (by simp)) k
  hW_acc := fun _ => W.ne_of (by simp)
  hW_dst := fun _ k => Fin.cases (W.ne_of (by simp)) (fun _ => W.ne_of (by simp)) k
  hacc_dst := fun k => Fin.cases (W.ne_of (by simp)) (fun _ => W.ne_of (by simp)) k

lemma labChild_ne_yW [Fintype ι] [DecidableEq ι] (i : Fin (Lr + Lc + (LinP + Prop21.addrExp q H)))
    (c : Fin (nTrHC q H)) (d : Fin 3) (β : Fin (wLevHC q H + wLevHC q H)) :
    W.labChild i ≠ W.supWC.yW c d β := by
  refine Fin.addCases (fun i1 => ?_) (fun i2 => ?_) i
  · simp only [labChild, Fin.addCases_left]
    refine Fin.addCases (fun _ => ?_) (fun _ => ?_) i1 <;>
      simp only [Fin.addCases_left, Fin.addCases_right] <;> exact W.ne_of (by simp)
  · simp only [labChild, Fin.addCases_right, labInCh]
    refine Fin.addCases (fun _ => ?_) (fun _ => ?_) i2 <;>
      simp only [Fin.append_left, Fin.append_right, Prop21.addrReg] <;> exact W.ne_of (by simp)

def CleanScr (z : Bits ι) : Prop := ∀ s : PackSupScrC q H Lr Lc LinP, z (W.scr s) = false

lemma gChildWiresC [Fintype ι] [DecidableEq ι] :
    Prop21.GChildWires W.gP W.indG W.supWC.pI W.gChild W.tmp where
  hgChild_inj := fun _ _ h => by have := W.inj h; simpa [gChild, scr] using this
  hgP_indG := fun _ _ => W.ne_of (by simp)
  hgP_tmp := fun _ => W.ne_of (by simp)
  hgP_gChild := fun _ _ => W.ne_of (by simp)
  hindG_tmp := fun _ => W.ne_of (by simp)
  hindG_gChild := fun _ _ => W.ne_of (by simp)
  hpI_tmp := fun _ => W.ne_of (by simp)
  hpI_gChild := fun _ _ => W.ne_of (by simp)
  htmp_gChild := fun _ => W.ne_of (by simp)

/-- **Pure computable `CircuitDesc` for the packed supply prefix** (using `packedSupplyDescIdx`,
`oneTileC`, `levelRouterC`, `levelSwLIdxC`, `levelSwRIdxC`, `levelEnLC`, `levelEnRC`). -/
def packedSupplyDescC [DecidableEq ι] (hq : 4095 ≤ q) (hH1 : 1 ≤ H) (hH : H ≤ Depth.kk q)
    (pub : PublicLevelData q)
    (G : Bits (Fin (Lr + Lc + LinP)) → Fin (Prop21.Mgrp q (Depth.kk q - H)) →
      Fin (Prop21.qSz q (Depth.kk q - H)) × Fin (Prop21.qSz q (Depth.kk q - H)) →
      Fin (nTrHC q H) → Matrix (Fin (wLevHC q H)) (Fin (wLevHC q H)) (ZMod 2)) :
    CircuitDesc ι :=
  have hj : Depth.kk q - H < Depth.kk q := by omega
  packedSupplyDescIdx W.supWC
    (oneTileC (Prop21.hEv q (Depth.kk q - H)) (wLevHC q H) (wLevHC_pos hq H))
    (levelRouterC q hq (Depth.kk q - H) hj)
    (levelRouterC_k q hq (Depth.kk q - H) hj)
    (levelSwLIdxC q hq pub (Depth.kk q - H) hj)
    (levelSwRIdxC q hq pub (Depth.kk q - H) hj)
    (levelEnLC q hq pub (Depth.kk q - H) hj)
    (levelEnRC q hq pub (Depth.kk q - H) hj)
    (W.bankMapC hq hH1 hH)
    (W.rParentBC hH1 hH)
    W.gP W.labX W.corrEC W.corrW W.corrAcc W.corrC W.corrC0
    (fun u => Parity.blockQ (packBankMatC q hq pub hH1 hH G u))

lemma packedSupplyDescC_noCrossDep [DecidableEq ι] (hq : 4095 ≤ q) (hH1 : 1 ≤ H)
    (hH : H ≤ Depth.kk q) (pub : PublicLevelData q)
    (G : Bits (Fin (Lr + Lc + LinP)) → Fin (Prop21.Mgrp q (Depth.kk q - H)) →
      Fin (Prop21.qSz q (Depth.kk q - H)) × Fin (Prop21.qSz q (Depth.kk q - H)) →
      Fin (nTrHC q H) → Matrix (Fin (wLevHC q H)) (Fin (wLevHC q H)) (ZMod 2)) :
    (W.packedSupplyDescC hq hH1 hH pub G).NoCrossDep := by
  unfold packedSupplyDescC
  exact packedSupplyDescIdx_noCrossDep ..

theorem counts_packedSupplyDescC [Fintype ι] [DecidableEq ι] (hq : 4095 ≤ q) (hH1 : 1 ≤ H)
    (hH : H ≤ Depth.kk q) (pub : PublicLevelData q)
    (G : Bits (Fin (Lr + Lc + LinP)) → Fin (Prop21.Mgrp q (Depth.kk q - H)) →
      Fin (Prop21.qSz q (Depth.kk q - H)) × Fin (Prop21.qSz q (Depth.kk q - H)) →
      Fin (nTrHC q H) → Matrix (Fin (wLevHC q H)) (Fin (wLevHC q H)) (ZMod 2)) :
    (W.packedSupplyDescC hq hH1 hH pub G).circ.Elem ∧
    (W.packedSupplyDescC hq hH1 hH pub G).circ.tofCount ≤
      (12 + 4 * detScheduleBanks.C_anc) * Prop21.wLevH detScheduleBanks.bank hq (H + 1) +
        (4 * Prop21.wLevH detScheduleBanks.bank hq (H + 1) + 6) * 2 ^ Lc ∧
    ((W.packedSupplyDescC hq hH1 hH pub G).circ.opCount : ℝ) ≤
      (36 * (Prop21.qSz q (Depth.kk q - H) : ℝ) ^ 2 +
        (126 + 36 * (detScheduleBanks.C_anc : ℝ)) *
          (Prop21.wLevH detScheduleBanks.bank hq (H + 1) : ℝ) +
        6 * (detScheduleBanks.C_anc : ℝ) *
          ((detScheduleBanks.bank hq (Depth.kk q - H) (by omega)).Rb : ℝ) *
          (Prop21.Mgrp q (Depth.kk q - H) : ℝ) + 9) +
      120 * ((6 * Prop21.wLevH detScheduleBanks.bank hq (H + 1) + 4 : ℕ) : ℝ) * (2 : ℝ) ^ Lc +
      96 * ((3 * (2 * Prop21.wLevH detScheduleBanks.bank hq (H + 1) + 1) : ℕ) : ℝ) *
        (((2 : ℝ) ^ Lr * (2 : ℝ) ^ Lc) / Real.logb 2 (2 + (2 : ℝ) ^ Lc) * (2 : ℝ) ^ LinP) := by
  have hj : Depth.kk q - H < Depth.kk q := by omega
  have hElem : (W.packedSupplyDescC hq hH1 hH pub G).circ.Elem :=
    packedSupplyDescIdx_elem W.supWC _ _ (levelRouterC_k q hq (Depth.kk q - H) hj) _ _ _ _
      (W.bankMapC_injective hq hH1 hH)
      (fun b _ => W.bankMapC_ne_ext hq hH1 hH b) W.extReadWiresC _
  let Bcorr : ℕ := Finset.univ.sup (fun s =>
    (Prop21.extCorr W.gP W.labX W.corrEC W.corrW W.corrAcc W.corrC W.corrC0
      (Bank.BatchW.bankReg (W.bankMapC hq hH1 hH))
      (fun u => Parity.blockQ (packBankMatC q hq pub hH1 hH G u)) s).length)
  have hBcorr : ∀ s, (Prop21.extCorr W.gP W.labX W.corrEC W.corrW W.corrAcc W.corrC W.corrC0
      (Bank.BatchW.bankReg (W.bankMapC hq hH1 hH))
      (fun u => Parity.blockQ (packBankMatC q hq pub hH1 hH G u)) s).length ≤ Bcorr :=
    fun s => Finset.le_sup (f := fun s =>
      (Prop21.extCorr W.gP W.labX W.corrEC W.corrW W.corrAcc W.corrC W.corrC0
        (Bank.BatchW.bankReg (W.bankMapC hq hH1 hH))
        (fun u => Parity.blockQ (packBankMatC q hq pub hH1 hH G u)) s).length) (Finset.mem_univ s)
  have hTcorr : ∀ s, ((Prop21.extCorr W.gP W.labX W.corrEC W.corrW W.corrAcc W.corrC W.corrC0
      (Bank.BatchW.bankReg (W.bankMapC hq hH1 hH))
      (fun u => Parity.blockQ (packBankMatC q hq pub hH1 hH G u)) s).map Gate.tof).sum ≤
      2 * (2 ^ Lc * ((bankRC q (Depth.kk q - H) * wLevHC q H +
        bankRC q (Depth.kk q - H) * wLevHC q H) + 1) + 2 * 2 ^ Lc) :=
    fun s => Prop21.tof_extCorr_le W.gP W.labX W.corrEC W.corrW W.corrAcc W.corrC W.corrC0
      (Bank.BatchW.bankReg (W.bankMapC hq hH1 hH))
      (fun u => Parity.blockQ (packBankMatC q hq pub hH1 hH G u)) s
  obtain ⟨hTof, hOp⟩ := counts_packed_slots_idx W.supWC
    (oneTileC (Prop21.hEv q (Depth.kk q - H)) (wLevHC q H) (wLevHC_pos hq H))
    (levelRouterC q hq (Depth.kk q - H) hj)
    (levelRouterC_k q hq (Depth.kk q - H) hj)
    (levelSwLIdxC q hq pub (Depth.kk q - H) hj)
    (levelSwRIdxC q hq pub (Depth.kk q - H) hj)
    (levelEnLC q hq pub (Depth.kk q - H) hj) (levelEnRC q hq pub (Depth.kk q - H) hj)
    (W.bankMapC hq hH1 hH) (W.rParentBC hH1 hH)
    W.gP W.labX W.corrEC W.corrW W.corrAcc W.corrC W.corrC0
    (fun u => Parity.blockQ (packBankMatC q hq pub hH1 hH G u)) hBcorr hTcorr
  let Q := fun u => Parity.blockQ (packBankMatC q hq pub hH1 hH G u)
  let mP := bankRC q (Depth.kk q - H) * wLevHC q H + bankRC q (Depth.kk q - H) * wLevHC q H
  have hR : bankRC q (Depth.kk q - H) = (detScheduleBanks.bank hq (Depth.kk q - H) hj).Rb :=
    bankRC_eq_Rb hq (Depth.kk q - H) hj
  have hk : bankKC q (Depth.kk q - H) = (detScheduleBanks.bank hq (Depth.kk q - H) hj).rt.k :=
    bankKC_eq_k hq (Depth.kk q - H) hj
  have hw : wLevHC q H = Prop21.wLevH detScheduleBanks.bank hq H := wLevHC_eq_wLevH hq H
  have hwP : wLevHC q (H + 1) = Prop21.wLevH detScheduleBanks.bank hq (H + 1) :=
    wLevHC_eq_wLevH hq (H + 1)
  have hwSucc : Prop21.wLevH detScheduleBanks.bank hq (H + 1) =
      (detScheduleBanks.bank hq (Depth.kk q - H) hj).Rb * Prop21.wLevH detScheduleBanks.bank hq H :=
    Prop21.wLevH_succ detScheduleBanks.bank hq hH1 hH
  have hmP_eq : mP = 2 * Prop21.wLevH detScheduleBanks.bank hq (H + 1) := by
    dsimp only [mP]; rw [hR, hw, ← hwSucc]; ring
  have hBcorr_real : (Bcorr : ℝ) ≤
      2 * (48 * (((2 : ℝ) ^ Lr * (2 : ℝ) ^ Lc) / Real.logb 2 (2 + (2 : ℝ) ^ Lc) *
          ((2 : ℝ) ^ LinP * (2 * (Prop21.wLevH detScheduleBanks.bank hq (H + 1) : ℝ) + 1)) +
          (2 : ℝ) ^ Lc * (2 * (Prop21.wLevH detScheduleBanks.bank hq (H + 1) : ℝ) + 1)) +
        10 * (2 : ℝ) ^ Lc * ((2 * (Prop21.wLevH detScheduleBanks.bank hq (H + 1) : ℝ) + 1) + 1)) +
      3 * (2 * (Prop21.wLevH detScheduleBanks.bank hq (H + 1) : ℝ) + 1) := by
    have hne : (Finset.univ : Finset (Bits (Fin mP))).Nonempty := ⟨bzero, Finset.mem_univ _⟩
    obtain ⟨s₀, -, hs₀⟩ := Finset.exists_mem_eq_sup Finset.univ hne (fun s =>
      (Prop21.extCorr W.gP W.labX W.corrEC W.corrW W.corrAcc W.corrC W.corrC0
        (Bank.BatchW.bankReg (W.bankMapC hq hH1 hH)) Q s).length)
    have hmP_real : ((mP + 1 : ℕ) : ℝ) =
        2 * (Prop21.wLevH detScheduleBanks.bank hq (H + 1) : ℝ) + 1 := by
      exact_mod_cast (show mP + 1 = 2 * Prop21.wLevH detScheduleBanks.bank hq (H + 1) + 1 by omega)
    rw [show Bcorr = _ from hs₀, ← hmP_real]
    exact Prop21.length_extCorr_le W.gP W.labX W.corrEC W.corrW W.corrAcc W.corrC W.corrC0
      (Bank.BatchW.bankReg (W.bankMapC hq hH1 hH)) Q s₀
  have hrt := detScheduleBanks.route_work_le hq (Depth.kk q - H) hj
  have hancM := Prop21.ancN_mul_Mgrp_le detScheduleBanks hq (Depth.kk q - H) hj
  have hEvW := Prop21.hEv_mul_w_le_wP detScheduleBanks hq hH1 hH
  have hTrW := Prop21.nTrH_mul_w_le_wP detScheduleBanks hq hH1 hH
  have hCopy := Prop21.copy_tof_le_wP detScheduleBanks hq hH1 hH
  change (W.packedSupplyDescC hq hH1 hH pub G).circ.Elem ∧ _ ∧ _
  have hTof' : (W.packedSupplyDescC hq hH1 hH pub G).circ.tofCount ≤
      2 * (Prop21.nTrH hq H * (Prop21.wLevH detScheduleBanks.bank hq H +
            Prop21.wLevH detScheduleBanks.bank hq H) *
          (3 * (Prop21.qSz q (Depth.kk q - H) * Prop21.qSz q (Depth.kk q - H)) +
            2 * Prop21.qSz q (Depth.kk q - H))) +
        (2 * (2 * (Prop21.wLevH detScheduleBanks.bank hq H *
            (2 * ((detScheduleBanks.bank hq (Depth.kk q - H) hj).rt.k *
                  2 ^ (detScheduleBanks.bank hq (Depth.kk q - H) hj).rt.k) +
              3 * (detScheduleBanks.bank hq (Depth.kk q - H) hj).Rb))) +
          2 * (2 ^ Lc * (mP + 1) + 2 * 2 ^ Lc)) := by
    refine hTof.trans (le_of_eq ?_)
    dsimp only [mP]
    rw [hR, hk, hw, nTrHC_eq hq H]
  have hOp' : (W.packedSupplyDescC hq hH1 hH pub G).circ.opCount ≤
      Prop21.nTrH hq H * 3 * (Prop21.wLevH detScheduleBanks.bank hq H +
          Prop21.wLevH detScheduleBanks.bank hq H) +
      2 * (6 * (Prop21.qSz q (Depth.kk q - H) * Prop21.qSz q (Depth.kk q - H)) +
        Prop21.nTrH hq H * (Prop21.wLevH detScheduleBanks.bank hq H +
            Prop21.wLevH detScheduleBanks.bank hq H) *
          (3 * (Prop21.qSz q (Depth.kk q - H) * Prop21.qSz q (Depth.kk q - H)) +
            2 * Prop21.qSz q (Depth.kk q - H))) +
      (2 * (2 * (Prop21.hEv q (Depth.kk q - H) * Prop21.wLevH detScheduleBanks.bank hq H) +
        2 * (Prop21.wLevH detScheduleBanks.bank hq H *
          (2 * Prop21.hEv q (Depth.kk q - H) +
            6 * ((detScheduleBanks.bank hq (Depth.kk q - H) hj).rt.k *
                 2 ^ (detScheduleBanks.bank hq (Depth.kk q - H) hj).rt.k) +
            3 * (detScheduleBanks.bank hq (Depth.kk q - H) hj).Rb))) +
        2 * (Bank.BatchW.ancN (detScheduleBanks.bank hq (Depth.kk q - H) hj).rt.k
              (detScheduleBanks.bank hq (Depth.kk q - H) hj).Rb *
            Prop21.Mgrp q (Depth.kk q - H)) +
        (3 * ((detScheduleBanks.bank hq (Depth.kk q - H) hj).Rb * Prop21.wLevH detScheduleBanks.bank hq H +
              (detScheduleBanks.bank hq (Depth.kk q - H) hj).Rb * Prop21.wLevH detScheduleBanks.bank hq H) +
          Bcorr)) := by
    refine hOp.trans (le_of_eq ?_)
    rw [hR, hk, hw, nTrHC_eq hq H]
  refine ⟨hElem, ?_,
    packSupplyC_op_arith hwSucc hOp' hrt hancM hEvW hTrW hCopy hBcorr_real⟩
  have hscat : 2 * (2 * (Prop21.wLevH detScheduleBanks.bank hq H *
      (2 * ((detScheduleBanks.bank hq (Depth.kk q - H) hj).rt.k *
            2 ^ (detScheduleBanks.bank hq (Depth.kk q - H) hj).rt.k) +
        3 * (detScheduleBanks.bank hq (Depth.kk q - H) hj).Rb))) ≤
      4 * detScheduleBanks.C_anc * Prop21.wLevH detScheduleBanks.bank hq (H + 1) := by
    calc _ ≤ 2 * (2 * (Prop21.wLevH detScheduleBanks.bank hq H *
            (detScheduleBanks.C_anc * (detScheduleBanks.bank hq (Depth.kk q - H) hj).Rb))) :=
          Nat.mul_le_mul_left 2 (Nat.mul_le_mul_left 2 (Nat.mul_le_mul_left _ hrt))
      _ = 4 * detScheduleBanks.C_anc *
            ((detScheduleBanks.bank hq (Depth.kk q - H) hj).Rb * Prop21.wLevH detScheduleBanks.bank hq H) := by
          ring
      _ = 4 * detScheduleBanks.C_anc * Prop21.wLevH detScheduleBanks.bank hq (H + 1) := by
          rw [← hwSucc]
  have htc : 2 * (2 ^ Lc * (mP + 1) + 2 * 2 ^ Lc) =
      (4 * Prop21.wLevH detScheduleBanks.bank hq (H + 1) + 6) * 2 ^ Lc := by
    rw [hmP_eq]; ring
  calc (W.packedSupplyDescC hq hH1 hH pub G).circ.tofCount
      ≤ 12 * Prop21.wLevH detScheduleBanks.bank hq (H + 1) +
          (4 * detScheduleBanks.C_anc * Prop21.wLevH detScheduleBanks.bank hq (H + 1) +
            (4 * Prop21.wLevH detScheduleBanks.bank hq (H + 1) + 6) * 2 ^ Lc) := by
        rw [← htc]
        exact hTof'.trans (Nat.add_le_add hCopy (Nat.add_le_add_right hscat _))
    _ = _ := by ring

theorem records_packedSupplyDescC [Fintype ι] [DecidableEq ι] (hq : 4095 ≤ q) (hH1 : 1 ≤ H)
    (hH : H ≤ Depth.kk q) {pub : PublicLevelData q} (hpub : pub.Valid hq)
    (G : Bits (Fin (Lr + Lc + LinP)) → Fin (Prop21.Mgrp q (Depth.kk q - H)) →
      Fin (Prop21.qSz q (Depth.kk q - H)) × Fin (Prop21.qSz q (Depth.kk q - H)) →
      Fin (nTrHC q H) → Matrix (Fin (wLevHC q H)) (Fin (wLevHC q H)) (ZMod 2))
    {Kc : Type*} [Fintype Kc] [DecidableEq Kc] {E : Matrix (Bits ι) Kc ℂ}
    (hE : ∀ z k, E z k ≠ 0 →
      W.supWC.Clean z ∧
      Bank.BatchW.Clean (z ∘ W.bankMapC hq hH1 hH) ∧
      (∀ i, z (W.indG i) = decide (i = Prop21.encGrp q (Depth.kk q - H)
        (z ∘ Prop21.grpReg hq hH W.addr))) ∧
      (∀ s, z (W.supWC.pI s) = decide (s = Prop21.encEnt q (Depth.kk q - H)
        (z ∘ Prop21.entReg hq hH W.addr))) ∧
      z ∘ W.rParent = bzero ∧
      Prop21.GoodExt W.labX W.gP W.corrEC W.corrW W.corrAcc W.corrC W.corrC0 z) :
    RecordsAre (W.packedSupplyDescC hq hH1 hH pub G).circ
      (Prop21.pendOne W.labX W.rParent (fun u => Parity.blockQ (packParentMatC q hq pub hH1 hH G u)) * E)
      (Prop21.pendAll W.labChild W.supWC.yW
        (fun u c _ => Parity.blockQ (packChildMatC q hq hH G c u)) * E)
      1 (teleWeights (wLevHC q (H + 1))) := by
  have hj : Depth.kk q - H < Depth.kk q := by omega
  have hfw : FeedWires (W.rParentBC hH1 hH) (Bank.BatchW.bankReg (W.bankMapC hq hH1 hH))
      W.supWC.labX :=
    { hr := fun i k h => by
        have h1 := W.inj h
        simp only [rParentBC, rParent, Sum.inl.injEq, Sum.inr.injEq] at h1
        exact (finCongr _).injective h1
      hro := fun i k h => by
        obtain ⟨b, hb⟩ := Supply.bankReg_mem (W.bankMapC hq hH1 hH) k
        exact W.bankMapC_ne_ext hq hH1 hH b (hb.symm.trans h.symm)
      hlr := fun i _ => by rw [W.supWC_labX]; exact W.labX_ne_of_not_lbl (by simp) i }
  have hcorr : CorrValid
      (Prop21.extCorr W.gP W.supWC.labX W.corrEC W.corrW W.corrAcc W.corrC W.corrC0
        (Bank.BatchW.bankReg (W.bankMapC hq hH1 hH))
        (fun u => Parity.blockQ (packBankMatC q hq pub hH1 hH G u)))
      W.supWC.labX (Bank.BatchW.bankReg (W.bankMapC hq hH1 hH))
      (fun u => Parity.blockQ (packBankMatC q hq pub hH1 hH G u))
      (Prop21.GoodExt W.labX W.gP W.corrEC W.corrW W.corrAcc W.corrC W.corrC0) := by
    have hlab : W.supWC.labX = W.labX := funext W.supWC_labX
    rw [hlab]
    exact Prop21.extRead_corrValid W.extReadWiresC
      (fun _ k => by
        obtain ⟨b, hb⟩ := Supply.bankReg_mem (W.bankMapC hq hH1 hH) k
        rw [hb]; exact (W.bankMapC_ne_corr hq hH1 hH b).symm)
      (fun k => by
        obtain ⟨b, hb⟩ := Supply.bankReg_mem (W.bankMapC hq hH1 hH) k
        rw [hb]; exact (W.bankMapC_ne_corr hq hH1 hH b).symm) _
  have hPbank : Parity.Indep (fun v => ∃ x, W.bankMapC hq hH1 hH x = v)
      (Prop21.GoodExt W.labX W.gP W.corrEC W.corrW W.corrAcc W.corrC W.corrC0) := by
    intro z z' hzz
    have hl : z ∘ W.labX = z' ∘ W.labX := funext fun i => hzz _ fun ⟨b, hb⟩ => by
      obtain ⟨x, hx⟩ := W.labX_mem_ext i; rw [hx] at hb; exact W.bankMapC_ne_ext hq hH1 hH b hb
    have hg : ∀ p, z (W.gP p) = z' (W.gP p) := fun p => hzz _ fun ⟨b, hb⟩ => W.bankMapC_ne_ext hq hH1 hH b hb
    have hec : ∀ c, z (W.corrEC c) = z' (W.corrEC c) := fun c => hzz _ fun ⟨b, hb⟩ => W.bankMapC_ne_corr hq hH1 hH b hb
    have hW : ∀ p, z (W.corrW p) = z' (W.corrW p) := fun p => hzz _ fun ⟨b, hb⟩ => W.bankMapC_ne_corr hq hH1 hH b hb
    have hacc : z W.corrAcc = z' W.corrAcc := hzz _ fun ⟨b, hb⟩ => W.bankMapC_ne_corr hq hH1 hH b hb
    have hc : ∀ k, z (W.corrC k) = z' (W.corrC k) := fun k => hzz _ fun ⟨b, hb⟩ => W.bankMapC_ne_corr hq hH1 hH b hb
    have hc0 : z W.corrC0 = z' W.corrC0 := hzz _ fun ⟨b, hb⟩ => W.bankMapC_ne_corr hq hH1 hH b hb
    simp only [Prop21.GoodExt, hl, hg, hec, hW, hacc, hc, hc0]
  have hPown : Parity.Indep W.supWC.Own
      (Prop21.GoodExt W.labX W.gP W.corrEC W.corrW W.corrAcc W.corrC W.corrC0) := by
    intro z z' hzz
    have hl : z ∘ W.labX = z' ∘ W.labX := funext fun i => hzz _ fun ⟨_, ha⟩ =>
      W.labX_ne_of_not_lbl (by simp) i ha.symm
    have hg : ∀ p, z (W.gP p) = z' (W.gP p) := fun _ => hzz _ fun ⟨_, ha⟩ => W.ne_of (by simp) ha
    have hec : ∀ c, z (W.corrEC c) = z' (W.corrEC c) := fun _ => hzz _ fun ⟨_, ha⟩ => W.ne_of (by simp) ha
    have hW : ∀ p, z (W.corrW p) = z' (W.corrW p) := fun _ => hzz _ fun ⟨_, ha⟩ => W.ne_of (by simp) ha
    have hacc : z W.corrAcc = z' W.corrAcc := hzz _ fun ⟨_, ha⟩ => W.ne_of (by simp) ha
    have hc : ∀ k, z (W.corrC k) = z' (W.corrC k) := fun _ => hzz _ fun ⟨_, ha⟩ => W.ne_of (by simp) ha
    have hc0 : z W.corrC0 = z' W.corrC0 := hzz _ fun ⟨_, ha⟩ => W.ne_of (by simp) ha
    simp only [Prop21.GoodExt, hl, hg, hec, hW, hacc, hc, hc0]
  have hcm : ∀ z c, packChildMatC q hq hH G c (z ∘ W.labChild) =
      G (z ∘ W.labX) (Prop21.encGrp q (Depth.kk q - H) (z ∘ Prop21.grpReg hq hH W.addr))
        (Prop21.encEnt q (Depth.kk q - H) (z ∘ Prop21.entReg hq hH W.addr)) c := by
    intro z c; unfold packChildMatC
    have hux : Prop21.joinRCI (Prop21.labR (z ∘ W.labChild)) (Prop21.labC (z ∘ W.labChild))
        (fun i => Prop21.labIn (z ∘ W.labChild) (Fin.castAdd (Prop21.addrExp q H) i)) =
        z ∘ W.labX := by
      rw [W.labR_comp_labChild, W.labC_comp_labChild, W.labIn_comp_labChild]
      have hpre : (fun i => Fin.append (z ∘ W.labInP) (z ∘ Prop21.addrReg q H W.addr)
          (Fin.castAdd (Prop21.addrExp q H) i)) = z ∘ W.labInP := by
        funext i; simp [Fin.append_left]
      rw [hpre, ← W.labR_comp_labX, ← W.labC_comp_labX, ← W.labIn_comp_labX, Prop21.joinRCI_lab]
    have hsuf : (fun i => Prop21.labIn (z ∘ W.labChild) (Fin.natAdd LinP i)) =
        z ∘ Prop21.addrReg q H W.addr := by
      rw [W.labIn_comp_labChild]; funext i; simp [Fin.append_right]
    dsimp only; rw [hux, hsuf, Prop21.bitsToGE_addrReg hq hH W.addr z]
  have hlabX_eq : W.supWC.labX = W.labX := funext W.supWC_labX
  have hrec := records_packed_slots_idx W.supWC (Prop21.evEH hq hH1 hH) G
    (oneTileC (Prop21.hEv q (Depth.kk q - H)) (wLevHC q H) (wLevHC_pos hq H))
    (levelBankMC q hq pub (Depth.kk q - H) hj) (levelBankMC_isBank hq hpub (Depth.kk q - H) hj)
    (levelRouterC q hq (Depth.kk q - H) hj)
    (levelRouterC_k q hq (Depth.kk q - H) hj)
    (levelSwLIdxC q hq pub (Depth.kk q - H) hj)
    (levelSwRIdxC q hq pub (Depth.kk q - H) hj)
    (levelEnLC q hq pub (Depth.kk q - H) hj) (levelEnRC q hq pub (Depth.kk q - H) hj)
    (validSettingsIdxK_of_rfl (levelSettings_valid hq hpub (Depth.kk q - H) hj))
    (wLevHC_pos hq H)
    (W.bankMapC_injective hq hH1 hH) (fun _ _ => rfl) (fun _ _ => rfl)
    (fun a => (W.supWC_indG a).symm) (W.bankMapC_scr hq hH1 hH)
    (W.rParentBC hH1 hH)
    (fun b _ => W.bankMapC_ne_ext hq hH1 hH b) (fun _ _ => W.ne_of (by simp))
    hfw hcorr hPbank hPown
    (packChildMatC q hq hH G) (fun _ => W.labChild) (fun _ i c' d β => W.labChild_ne_yW i c' d β)
    (List.Perm.refl (Supply.Wires.allSlots (nTrHC q H))) (E := E)
    (fun z k hz => by
      obtain ⟨hClean, hBclean, hG, hP, hr0, hExt⟩ := hE z k hz
      refine ⟨⟨⟨hClean, _, hP⟩, funext fun i => congrFun hr0 _, hExt,
        ⟨hBclean, Prop21.encGrp q (Depth.kk q - H) (z ∘ Prop21.grpReg hq hH W.addr), hG⟩⟩,
        Prop21.encGrp q (Depth.kk q - H) (z ∘ Prop21.grpReg hq hH W.addr),
        Prop21.encEnt q (Depth.kk q - H) (z ∘ Prop21.entReg hq hH W.addr),
        fun a => by rw [W.supWC_indG]; exact hG a, hP,
        fun c => by rw [hlabX_eq, hcm z c]⟩)
  have hw := wLevHC_succ hH1 hH
  have htele : teleWeights (bankRC q (Depth.kk q - H) * wLevHC q H) =
      teleWeights (wLevHC q (H + 1)) :=
    congrArg teleWeights hw.symm
  have hin : selQ W.supWC.labX (W.rParentBC hH1 hH)
      (fun u => Parity.blockQ (packBankMatC q hq pub hH1 hH G u)) *
      Circ.listOp (Circ.hReg (W.rParentBC hH1 hH)) =
      Prop21.pendOne W.labX W.rParent
        (fun u => Parity.blockQ (packParentMatC q hq pub hH1 hH G u)) := by
    rw [hlabX_eq]
    exact Prop21.pendOne_cast hw.symm W.labX W.rParent (packBankMatC q hq pub hH1 hH G)
  have hout : ((Supply.Wires.allSlots (nTrHC q H)).map fun cd =>
      W.supWC.pendC (packChildMatC q hq hH G cd.1) W.labChild cd).prod =
      Prop21.pendAll W.labChild W.supWC.yW
        (fun u c _ => Parity.blockQ (packChildMatC q hq hH G c u)) :=
    Prop21.pendAll_eq_perm
      (fun c₁ d₁ β₁ c₂ d₂ β₂ h => by
        have h' := W.supWC.inj h
        simp only [Supply.Wires.yW, Sum.inr.injEq, Sum.inl.injEq, Prod.mk.injEq] at h'
        exact ⟨h'.1, h'.2.1, h'.2.2⟩)
      (fun i c d β => W.labChild_ne_yW i c d β)
      (fun u c _ => Parity.blockQ (packChildMatC q hq hH G c u))
      (List.Perm.refl (Supply.Wires.allSlots (nTrHC q H)))
  have hdesc : packedSupplyDescIdx W.supWC
      (oneTileC (Prop21.hEv q (Depth.kk q - H)) (wLevHC q H) (wLevHC_pos hq H))
      (levelRouterC q hq (Depth.kk q - H) hj)
      (levelRouterC_k q hq (Depth.kk q - H) hj)
      (levelSwLIdxC q hq pub (Depth.kk q - H) hj)
      (levelSwRIdxC q hq pub (Depth.kk q - H) hj)
      (levelEnLC q hq pub (Depth.kk q - H) hj) (levelEnRC q hq pub (Depth.kk q - H) hj)
      (W.bankMapC hq hH1 hH) (W.rParentBC hH1 hH)
      W.gP W.supWC.labX W.corrEC W.corrW W.corrAcc W.corrC W.corrC0
      (fun u => Parity.blockQ (packBankMatC q hq pub hH1 hH G u)) =
      W.packedSupplyDescC hq hH1 hH pub G := by
    unfold packedSupplyDescC
    exact congrArg (fun l => packedSupplyDescIdx W.supWC
      (oneTileC (Prop21.hEv q (Depth.kk q - H)) (wLevHC q H) (wLevHC_pos hq H))
      (levelRouterC q hq (Depth.kk q - H) hj)
      (levelRouterC_k q hq (Depth.kk q - H) hj)
      (levelSwLIdxC q hq pub (Depth.kk q - H) hj)
      (levelSwRIdxC q hq pub (Depth.kk q - H) hj)
      (levelEnLC q hq pub (Depth.kk q - H) hj) (levelEnRC q hq pub (Depth.kk q - H) hj)
      (W.bankMapC hq hH1 hH) (W.rParentBC hH1 hH)
      W.gP l W.corrEC W.corrW W.corrAcc W.corrC W.corrC0
      (fun u => Parity.blockQ (packBankMatC q hq pub hH1 hH G u))) hlabX_eq
  change RecordsAre
      (packedSupplyDescIdx W.supWC
        (oneTileC (Prop21.hEv q (Depth.kk q - H)) (wLevHC q H) (wLevHC_pos hq H))
        (levelRouterC q hq (Depth.kk q - H) hj)
        (levelRouterC_k q hq (Depth.kk q - H) hj)
        (levelSwLIdxC q hq pub (Depth.kk q - H) hj)
        (levelSwRIdxC q hq pub (Depth.kk q - H) hj)
        (levelEnLC q hq pub (Depth.kk q - H) hj) (levelEnRC q hq pub (Depth.kk q - H) hj)
        (W.bankMapC hq hH1 hH) (W.rParentBC hH1 hH)
        W.gP W.supWC.labX W.corrEC W.corrW W.corrAcc W.corrC W.corrC0
        (fun u => Parity.blockQ (packBankMatC q hq pub hH1 hH G u))).circ
      ((selQ W.supWC.labX (W.rParentBC hH1 hH)
        (fun u => Parity.blockQ (packBankMatC q hq pub hH1 hH G u)) *
        Circ.listOp (Circ.hReg (W.rParentBC hH1 hH))) * E) _ _ _ at hrec
  rw [hdesc, hin, hout, htele] at hrec
  exact hrec

/-- Pure computable generic packed child-call wrapper `CircuitDesc`. -/
def packedChildWrapDesc [DecidableEq ι] (hq : 4095 ≤ q) (hH1 : 1 ≤ H) (hH : H ≤ Depth.kk q)
    (pub : PublicLevelData q)
    (G : Bits (Fin (Lr + Lc + LinP)) → Fin (Prop21.Mgrp q (Depth.kk q - H)) →
      Fin (Prop21.qSz q (Depth.kk q - H)) × Fin (Prop21.qSz q (Depth.kk q - H)) →
      Fin (nTrHC q H) → Matrix (Fin (wLevHC q H)) (Fin (wLevHC q H)) (ZMod 2))
    (dChild : CircuitDesc ι) : CircuitDesc ι :=
  let decs := Prop21.addrDecoders hq hH W.addr W.indG (fun p => W.regNL (.inl p))
  let gBld := Prop21.gChildBuild W.gP W.indG (fun p => W.regNL (.inl p)) W.gChild W.tmp
    (Prop21.bitsToGE hq hH)
  .seq (.gates decs)
    (.seq (W.packedSupplyDescC hq hH1 hH pub G)
      (.seq (.gates gBld)
        (.seq dChild
          (.seq (.gates gBld.reverse) (.gates decs.reverse)))))

lemma packedChildWrapDesc_noCrossDep [DecidableEq ι] (hq : 4095 ≤ q) (hH1 : 1 ≤ H)
    (hH : H ≤ Depth.kk q) (pub : PublicLevelData q)
    (G : Bits (Fin (Lr + Lc + LinP)) → Fin (Prop21.Mgrp q (Depth.kk q - H)) →
      Fin (Prop21.qSz q (Depth.kk q - H)) × Fin (Prop21.qSz q (Depth.kk q - H)) →
      Fin (nTrHC q H) → Matrix (Fin (wLevHC q H)) (Fin (wLevHC q H)) (ZMod 2))
    {dChild : CircuitDesc ι} (hnc : dChild.NoCrossDep) :
    (W.packedChildWrapDesc hq hH1 hH pub G dChild).NoCrossDep :=
  ⟨trivial, W.packedSupplyDescC_noCrossDep hq hH1 hH pub G, trivial, hnc, trivial, trivial⟩

lemma packedChildWrapDesc_circ [DecidableEq ι] (hq : 4095 ≤ q) (hH1 : 1 ≤ H)
    (hH : H ≤ Depth.kk q) (pub : PublicLevelData q)
    (G : Bits (Fin (Lr + Lc + LinP)) → Fin (Prop21.Mgrp q (Depth.kk q - H)) →
      Fin (Prop21.qSz q (Depth.kk q - H)) × Fin (Prop21.qSz q (Depth.kk q - H)) →
      Fin (nTrHC q H) → Matrix (Fin (wLevHC q H)) (Fin (wLevHC q H)) (ZMod 2))
    {dChild : CircuitDesc ι} (hnc : dChild.NoCrossDep) :
    (W.packedChildWrapDesc hq hH1 hH pub G dChild).circ =
      (Circ.ofList (Prop21.addrDecoders hq hH W.addr W.indG (fun p => W.regNL (.inl p)))).seq
        ((W.packedSupplyDescC hq hH1 hH pub G).circ.seq
          ((Circ.ofList (Prop21.gChildBuild W.gP W.indG (fun p => W.regNL (.inl p))
              W.gChild W.tmp (Prop21.bitsToGE hq hH))).seq
            (dChild.circ.seq
              ((Circ.ofList (Prop21.gChildBuild W.gP W.indG (fun p => W.regNL (.inl p))
                  W.gChild W.tmp (Prop21.bitsToGE hq hH)).reverse).seq
                (Circ.ofList (Prop21.addrDecoders hq hH W.addr W.indG
                  (fun p => W.regNL (.inl p))).reverse))))) := by
  unfold packedChildWrapDesc
  let decs := Prop21.addrDecoders hq hH W.addr W.indG (fun p => W.regNL (.inl p))
  let gBld := Prop21.gChildBuild W.gP W.indG (fun p => W.regNL (.inl p)) W.gChild W.tmp
    (Prop21.bitsToGE hq hH)
  have h0 : (CircuitDesc.gates decs.reverse).NoCrossDep := trivial
  have h1 : (CircuitDesc.seq (.gates gBld.reverse) (.gates decs.reverse)).NoCrossDep :=
    ⟨trivial, h0⟩
  have h2 : (CircuitDesc.seq dChild (CircuitDesc.seq (.gates gBld.reverse) (.gates decs.reverse))).NoCrossDep :=
    ⟨hnc, h1⟩
  have h3 : (CircuitDesc.seq (.gates gBld)
      (CircuitDesc.seq dChild (CircuitDesc.seq (.gates gBld.reverse) (.gates decs.reverse)))).NoCrossDep :=
    ⟨trivial, h2⟩
  have h4 : (CircuitDesc.seq (W.packedSupplyDescC hq hH1 hH pub G)
      (CircuitDesc.seq (.gates gBld)
        (CircuitDesc.seq dChild (CircuitDesc.seq (.gates gBld.reverse) (.gates decs.reverse))))).NoCrossDep :=
    ⟨W.packedSupplyDescC_noCrossDep hq hH1 hH pub G, h3⟩
  rw [CircuitDesc.circ_seq _ _ h4, CircuitDesc.circ_seq _ _ h3, CircuitDesc.circ_seq _ _ h2,
    CircuitDesc.circ_seq _ _ h1, CircuitDesc.circ_seq _ _ h0]
  simp only [CircuitDesc.circ_gates]
  rfl

theorem elem_packedChildWrapDesc [Fintype ι] [DecidableEq ι] (hq : 4095 ≤ q) (hH1 : 1 ≤ H)
    (hH : H ≤ Depth.kk q) (pub : PublicLevelData q)
    (G : Bits (Fin (Lr + Lc + LinP)) → Fin (Prop21.Mgrp q (Depth.kk q - H)) →
      Fin (Prop21.qSz q (Depth.kk q - H)) × Fin (Prop21.qSz q (Depth.kk q - H)) →
      Fin (nTrHC q H) → Matrix (Fin (wLevHC q H)) (Fin (wLevHC q H)) (ZMod 2))
    {dChild : CircuitDesc ι} (hnc : dChild.NoCrossDep) (hCh : dChild.circ.Elem) :
    (W.packedChildWrapDesc hq hH1 hH pub G dChild).circ.Elem := by
  have hdec : ∀ g ∈ Prop21.addrDecoders hq hH W.addr W.indG (fun p => W.regNL (.inl p)), g.Elem :=
    Prop21.addrDecoders_elem hq hH
      (fun _ _ h => by have := W.inj h; simpa [indG, scr] using this)
      (fun _ _ h => by have := W.inj h; simpa [regNL, scr] using this)
      (fun _ _ => W.ne_of (by simp)) (fun _ _ => W.ne_of (by simp))
  have hgB : ∀ g ∈ Prop21.gChildBuild W.gP W.indG (fun p => W.regNL (.inl p)) W.gChild W.tmp
      (Prop21.bitsToGE hq hH), g.Elem :=
    Prop21.gChildBuild_elem W.gChildWiresC (Prop21.bitsToGE hq hH)
  have hsup : (W.packedSupplyDescC hq hH1 hH pub G).circ.Elem :=
    (W.counts_packedSupplyDescC hq hH1 hH pub G).1
  rw [W.packedChildWrapDesc_circ hq hH1 hH pub G hnc]
  have hd1 := Circ.elem_ofList hdec
  have hg1 := Circ.elem_ofList hgB
  have hg2 := Circ.elem_ofList fun g hg => hgB g (List.mem_reverse.1 hg)
  have hd2 := Circ.elem_ofList fun g hg => hdec g (List.mem_reverse.1 hg)
  generalize Circ.ofList (Prop21.addrDecoders _ _ _ _ _) = cD1 at hd1 ⊢
  generalize (W.packedSupplyDescC hq hH1 hH pub G).circ = cSup at hsup ⊢
  generalize Circ.ofList (Prop21.gChildBuild _ _ _ _ _ _) = cG1 at hg1 ⊢
  generalize dChild.circ = cCh at hCh ⊢
  generalize Circ.ofList (Prop21.gChildBuild _ _ _ _ _ _).reverse = cG2 at hg2 ⊢
  generalize Circ.ofList (Prop21.addrDecoders _ _ _ _ _).reverse = cD2 at hd2 ⊢
  exact hd1.seq (hsup.seq (hg1.seq (hCh.seq (hg2.seq hd2))))

theorem tofCount_packedChildWrapDesc_le [Fintype ι] [DecidableEq ι] (hq : 4095 ≤ q) (hH1 : 1 ≤ H)
    (hH : H ≤ Depth.kk q) (pub : PublicLevelData q)
    (G : Bits (Fin (Lr + Lc + LinP)) → Fin (Prop21.Mgrp q (Depth.kk q - H)) →
      Fin (Prop21.qSz q (Depth.kk q - H)) × Fin (Prop21.qSz q (Depth.kk q - H)) →
      Fin (nTrHC q H) → Matrix (Fin (wLevHC q H)) (Fin (wLevHC q H)) (ZMod 2))
    {dChild : CircuitDesc ι} (hnc : dChild.NoCrossDep) :
    (W.packedChildWrapDesc hq hH1 hH pub G dChild).circ.tofCount ≤
      dChild.circ.tofCount +
        (2 * Prop21.Mgrp q (Depth.kk q - H) + 2 * Prop21.qSz q (Depth.kk q - H) ^ 2 +
          (12 + 4 * detScheduleBanks.C_anc) * Prop21.wLevH detScheduleBanks.bank hq (H + 1)) +
        6 * (2 ^ Lr * 2 ^ (LinP + Prop21.addrExp q H)) +
        (4 * Prop21.wLevH detScheduleBanks.bank hq (H + 1) + 6) * 2 ^ Lc := by
  have hdec := Prop21.tof_addrDecoders_le hq hH W.addr W.indG (fun p => W.regNL (.inl p))
  have hsup := (W.counts_packedSupplyDescC hq hH1 hH pub G).2.1
  have hgB := Prop21.tof_gChildBuild W.gP W.indG (fun p => W.regNL (.inl p)) W.gChild W.tmp
    (Prop21.bitsToGE hq hH)
  rw [W.packedChildWrapDesc_circ hq hH1 hH pub G hnc]
  simp only [Circ.tofCount_seq, Circ.tofCount_ofList, List.map_reverse, List.sum_reverse, hgB]
  omega

theorem opCount_packedChildWrapDesc_le [Fintype ι] [DecidableEq ι] (hq : 4095 ≤ q) (hH1 : 1 ≤ H)
    (hH : H ≤ Depth.kk q) (pub : PublicLevelData q)
    (G : Bits (Fin (Lr + Lc + LinP)) → Fin (Prop21.Mgrp q (Depth.kk q - H)) →
      Fin (Prop21.qSz q (Depth.kk q - H)) × Fin (Prop21.qSz q (Depth.kk q - H)) →
      Fin (nTrHC q H) → Matrix (Fin (wLevHC q H)) (Fin (wLevHC q H)) (ZMod 2))
    {dChild : CircuitDesc ι} (hnc : dChild.NoCrossDep) :
    ((W.packedChildWrapDesc hq hH1 hH pub G dChild).circ.opCount : ℝ) ≤
      (dChild.circ.opCount : ℝ) +
        (4 * (Prop21.Mgrp q (Depth.kk q - H) : ℝ) + 40 * (Prop21.qSz q (Depth.kk q - H) : ℝ) ^ 2 +
          (126 + 36 * (detScheduleBanks.C_anc : ℝ)) *
            (Prop21.wLevH detScheduleBanks.bank hq (H + 1) : ℝ) +
          6 * (detScheduleBanks.C_anc : ℝ) *
            ((detScheduleBanks.bank hq (Depth.kk q - H) (by omega)).Rb : ℝ) *
            (Prop21.Mgrp q (Depth.kk q - H) : ℝ) + 9) +
        6 * ((2 : ℝ) ^ Lr * (2 : ℝ) ^ (LinP + Prop21.addrExp q H)) +
        120 * ((6 * Prop21.wLevH detScheduleBanks.bank hq (H + 1) + 4 : ℕ) : ℝ) * (2 : ℝ) ^ Lc +
        96 * ((3 * (2 * Prop21.wLevH detScheduleBanks.bank hq (H + 1) + 1) : ℕ) : ℝ) *
          (((2 : ℝ) ^ Lr * (2 : ℝ) ^ Lc) / Real.logb 2 (2 + (2 : ℝ) ^ Lc) * (2 : ℝ) ^ LinP) := by
  have hdec : ((Prop21.addrDecoders hq hH W.addr W.indG (fun p => W.regNL (.inl p))).length : ℝ) ≤
      2 * (Prop21.Mgrp q (Depth.kk q - H) : ℝ) + 2 * (Prop21.qSz q (Depth.kk q - H) : ℝ) ^ 2 := by
    exact_mod_cast Prop21.length_addrDecoders_le hq hH W.addr W.indG (fun p => W.regNL (.inl p))
  have hsup := (W.counts_packedSupplyDescC hq hH1 hH pub G).2.2
  have hgB : ((Prop21.gChildBuild W.gP W.indG (fun p => W.regNL (.inl p)) W.gChild W.tmp
      (Prop21.bitsToGE hq hH)).length : ℝ) =
      3 * ((2 : ℝ) ^ Lr * (2 : ℝ) ^ (LinP + Prop21.addrExp q H)) := by
    exact_mod_cast Prop21.length_gChildBuild W.gP W.indG (fun p => W.regNL (.inl p))
      W.gChild W.tmp (Prop21.bitsToGE hq hH)
  have hexact : ((W.packedChildWrapDesc hq hH1 hH pub G dChild).circ.opCount : ℝ) =
      2 * ((Prop21.addrDecoders hq hH W.addr W.indG (fun p => W.regNL (.inl p))).length : ℝ) +
      ((W.packedSupplyDescC hq hH1 hH pub G).circ.opCount : ℝ) +
      2 * ((Prop21.gChildBuild W.gP W.indG (fun p => W.regNL (.inl p)) W.gChild W.tmp
        (Prop21.bitsToGE hq hH)).length : ℝ) +
      (dChild.circ.opCount : ℝ) := by
    have hnat : (W.packedChildWrapDesc hq hH1 hH pub G dChild).circ.opCount =
        2 * (Prop21.addrDecoders hq hH W.addr W.indG (fun p => W.regNL (.inl p))).length +
        (W.packedSupplyDescC hq hH1 hH pub G).circ.opCount +
        2 * (Prop21.gChildBuild W.gP W.indG (fun p => W.regNL (.inl p)) W.gChild W.tmp
          (Prop21.bitsToGE hq hH)).length +
        dChild.circ.opCount := by
      rw [W.packedChildWrapDesc_circ hq hH1 hH pub G hnc]
      simp only [Circ.opCount_seq, Circ.opCount_ofList, List.length_reverse]
      omega
    exact_mod_cast hnat
  linarith

private lemma comm_classical_blk_packC {Q : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype Q] [DecidableEq Q] {gs : List (Gate ι)} (hcl : ∀ g ∈ gs, Circ.Classical g)
    {S T : ι → Prop} (hfr : Circ.Frame gs (fun v => S v ∨ T v))
    (hT : ∀ z v, ¬T v → Circ.listFn gs z v = z v)
    {qW : Q → ι} (hSq : ∀ v, S v → ∀ a, qW a ≠ v) (hTq : ∀ v, T v → ∀ a, qW a ≠ v)
    {A : Bits ι → Op Q} (hA : ∀ x x', (∀ v, ¬T v → x v = x' v) → A x = A x') :
    Circ.listOp gs * Colour.blk qW A = Colour.blk qW A * Circ.listOp gs := by
  classical
  refine Supply.comm_classical_of_inv hcl ?_
  refine Supply.inv_of_local (S := S) (T := T) (U := fun v => ∃ a, qW a = v) hfr hT
    (fun v hv ⟨a, ha⟩ => hSq v hv a ha) (fun v hv ⟨a, ha⟩ => hTq v hv a ha)
    (B := fun y x => A x (y ∘ qW) (x ∘ qW)) (fun y x => by rw [Colour.blk_apply]; rfl)
    (fun y x y' x' hy hx => by
      have hAx : A x = A x' := hA x x' hx
      have hyq : y ∘ qW = y' ∘ qW := funext fun a => hy (qW a) (fun h => hTq _ h a rfl)
      have hxq : x ∘ qW = x' ∘ qW := funext fun a => hx (qW a) (fun h => hTq _ h a rfl)
      rw [hAx, hyq, hxq])

theorem records_packedChildWrapDesc [Fintype ι] [DecidableEq ι] (hq : 4095 ≤ q) (hH1 : 1 ≤ H)
    (hH : H ≤ Depth.kk q) {pub : PublicLevelData q} (hpub : pub.Valid hq)
    (G : Bits (Fin (Lr + Lc + LinP)) → Fin (Prop21.Mgrp q (Depth.kk q - H)) →
      Fin (Prop21.qSz q (Depth.kk q - H)) × Fin (Prop21.qSz q (Depth.kk q - H)) →
      Fin (nTrHC q H) → Matrix (Fin (wLevHC q H)) (Fin (wLevHC q H)) (ZMod 2))
    {dChild : CircuitDesc ι} (hnc : dChild.NoCrossDep) {tauCh : ℕ}
    {Q : Type*} [Fintype Q] [DecidableEq Q] {qCh : Q → ι} {A : Bits ι → Op Q}
    (hq_ext : ∀ a d, qCh a ≠ W.e d)
    (hA_ind : ∀ x x',
      (∀ v, (∀ a, W.indG a ≠ v) → (∀ s, W.supWC.pI s ≠ v) → (∀ ry, W.gChild ry ≠ v) →
        W.tmp ≠ v → x v = x' v) → A x = A x')
    {ChildExtra : Bits ι → Prop}
    (hExtra_ind : ∀ x x',
      (∀ v, (∀ a, W.indG a ≠ v) → (∀ s, W.supWC.pI s ≠ v) → (∀ ry, W.gChild ry ≠ v) →
        W.tmp ≠ v → x v = x' v) → (ChildExtra x ↔ ChildExtra x'))
    {Kc : Type*} [Fintype Kc] [DecidableEq Kc]
    (hChild : ∀ (X : Matrix (Bits ι) Kc ℂ),
      (∀ z k, X z k ≠ 0 →
        (∀ r y, z (W.gChild (r, y)) = decide (z ∘ W.labR = r ∧ z ∘ W.labInCh = y)) ∧
        (∀ c d β, z (W.supWC.yW c d β) = false) ∧ ChildExtra z) →
      RecordsAre dChild.circ
        (Prop21.pendAll W.labChild W.supWC.yW
          (fun u c _ => Parity.blockQ (packChildMatC q hq hH G c u)) * X)
        (Colour.blk qCh A * X) 1 (teleWeights tauCh))
    {E : Matrix (Bits ι) Kc ℂ}
    (hE : ∀ z k, E z k ≠ 0 →
      W.CleanScr z ∧ z ∘ W.rParent = bzero ∧
      (∀ r x, z (W.gP (r, x)) = decide (z ∘ W.labR = r ∧ z ∘ W.labInP = x)) ∧
      ChildExtra z) :
    RecordsAre (W.packedChildWrapDesc hq hH1 hH pub G dChild).circ
      (Prop21.pendOne W.labX W.rParent
        (fun u => Parity.blockQ (packParentMatC q hq pub hH1 hH G u)) * E)
      (Colour.blk qCh A * E) 1 (teleWeights (wLevHC q (H + 1) + tauCh)) := by
  set decs := Prop21.addrDecoders hq hH W.addr W.indG W.supWC.pI
  set gBld := Prop21.gChildBuild W.gP W.indG W.supWC.pI W.gChild W.tmp (Prop21.bitsToGE hq hH)
  have hclD : ∀ g ∈ decs, Circ.Classical g := Prop21.addrDecoders_classical hq hH _ _ _
  have hclG : ∀ g ∈ gBld, Circ.Classical g := Prop21.gChildBuild_classical _ _ _ _ _ _
  have hclDr : ∀ g ∈ decs.reverse, Circ.Classical g := Circ.classical_reverse hclD
  have hclGr : ∀ g ∈ gBld.reverse, Circ.Classical g := Circ.classical_reverse hclG
  have hcomm_Dr_blk : Circ.listOp decs.reverse * Colour.blk qCh A =
      Colour.blk qCh A * Circ.listOp decs.reverse :=
    comm_classical_blk_packC hclDr
      (S := fun v => ∃ u, W.addr u = v)
      (T := fun v => (∃ a, W.indG a = v) ∨ ∃ s, W.supWC.pI s = v)
      (fun g hg => Prop21.addrDecoders_frame hq hH _ _ _ g (List.mem_reverse.1 hg))
      (fun z v hv => Prop21.listFn_addrDecoders_rev_not hq hH _ _ _ z v
        (fun a h => hv (Or.inl ⟨a, h⟩)) (fun s h => hv (Or.inr ⟨s, h⟩)))
      (fun v ⟨_, hu⟩ a => hu ▸ hq_ext a _)
      (fun v hv a => hv.elim (fun ⟨_, hb⟩ => hb ▸ hq_ext a _) (fun ⟨_, hs⟩ => hs ▸ hq_ext a _))
      (fun x x' h => hA_ind x x' fun v hG hP _ _ => h v fun hv =>
        hv.elim (fun ⟨a, ha⟩ => hG a ha) (fun ⟨s, hs⟩ => hP s hs))
  have hcomm_Gr_blk : Circ.listOp gBld.reverse * Colour.blk qCh A =
      Colour.blk qCh A * Circ.listOp gBld.reverse :=
    comm_classical_blk_packC hclGr
      (S := fun v => (∃ p, W.gP p = v) ∨ (∃ a, W.indG a = v) ∨ ∃ s, W.supWC.pI s = v)
      (T := fun v => (∃ ry, W.gChild ry = v) ∨ v = W.tmp)
      (fun g hg v hv => by
        rcases Prop21.gChildBuild_frame _ _ _ _ _ _ g (List.mem_reverse.1 hg) v hv with
          h | h | h | h | h
        · exact Or.inl (Or.inl h)
        · exact Or.inl (Or.inr (Or.inl h))
        · exact Or.inl (Or.inr (Or.inr h))
        · exact Or.inr (Or.inl h)
        · exact Or.inr (Or.inr h))
      (fun z v hv => Prop21.listFn_gChildBuild_rev_not _ _ _ _ _ _ z v
        (fun ry h => hv (Or.inl ⟨ry, h⟩)) (fun h => hv (Or.inr h.symm)))
      (fun v hv a => by
        rcases hv with ⟨_, hp⟩ | ⟨_, hb⟩ | ⟨_, hs⟩
        · exact hp ▸ hq_ext a _
        · exact hb ▸ hq_ext a _
        · exact hs ▸ hq_ext a _)
      (fun v hv a => hv.elim (fun ⟨_, hry⟩ => hry ▸ hq_ext a _) (fun ht => ht ▸ hq_ext a _))
      (fun x x' h => hA_ind x x' fun v _ _ hC hT => h v fun hv =>
        hv.elim (fun ⟨ry, hry⟩ => hC ry hry) (fun ht => hT ht.symm))
  have hcomm_D_pend : Circ.listOp decs *
      Prop21.pendOne W.labX W.rParent (fun u => Parity.blockQ (packParentMatC q hq pub hH1 hH G u)) =
      Prop21.pendOne W.labX W.rParent (fun u => Parity.blockQ (packParentMatC q hq pub hH1 hH G u)) *
        Circ.listOp decs := by
    have hsel : selQ W.labX W.rParent (fun u => Parity.blockQ (packParentMatC q hq pub hH1 hH G u)) *
        Circ.listOp decs = Circ.listOp decs *
        selQ W.labX W.rParent (fun u => Parity.blockQ (packParentMatC q hq pub hH1 hH G u)) := by
      unfold selQ
      apply Supply.comm_mono_id_classical hclD; intro z
      have h1 : Circ.listFn decs z ∘ W.labX = z ∘ W.labX := funext fun i =>
        Prop21.listFn_addrDecoders_not hq hH _ _ _ z _
          (fun _ h => W.labX_ne_of_not_lbl (by simp) i h.symm)
          (fun _ h => W.labX_ne_of_not_lbl (by simp) i h.symm)
      have h2 : Circ.listFn decs z ∘ W.rParent = z ∘ W.rParent := funext fun _ =>
        Prop21.listFn_addrDecoders_not hq hH _ _ _ z _
          (fun _ => W.ne_of (by simp)) (fun _ => W.ne_of (by simp))
      simp only [h1, h2]
    have hh : Circ.listOp (Circ.hReg W.rParent) * Circ.listOp decs =
        Circ.listOp decs * Circ.listOp (Circ.hReg W.rParent) :=
      Parity.listOp_comm_of_disjoint (Parity.frame_hReg W.rParent) (Prop21.addrDecoders_frame hq hH _ _ _)
        fun _ ⟨_, hi⟩ h => by
          rcases h with ⟨_, hu⟩ | ⟨_, ha⟩ | ⟨_, hs⟩
          · exact W.ne_of (by simp) (hi.trans hu.symm)
          · exact W.ne_of (by simp) (hi.trans ha.symm)
          · exact W.ne_of (by simp) (hi.trans hs.symm)
    unfold Prop21.pendOne
    rw [← Matrix.mul_assoc, ← hsel, Matrix.mul_assoc, ← hh, ← Matrix.mul_assoc]
  have hcomm_G_pend : Circ.listOp gBld *
      Prop21.pendAll W.labChild W.supWC.yW (fun u c _ => Parity.blockQ (packChildMatC q hq hH G c u)) =
      Prop21.pendAll W.labChild W.supWC.yW (fun u c _ => Parity.blockQ (packChildMatC q hq hH G c u)) *
        Circ.listOp gBld := by
    have hlab_ne : ∀ i, (∀ ry, W.gChild ry ≠ W.labChild i) ∧ W.tmp ≠ W.labChild i := fun i => by
      refine Fin.addCases (fun i1 => ?_) (fun i2 => ?_) i
      · simp only [labChild, Fin.addCases_left]
        refine Fin.addCases (fun _ => ?_) (fun _ => ?_) i1 <;>
          simp only [Fin.addCases_left, Fin.addCases_right] <;>
          exact ⟨fun _ => W.ne_of (by simp), W.ne_of (by simp)⟩
      · simp only [labChild, Fin.addCases_right, labInCh]
        refine Fin.addCases (fun _ => ?_) (fun _ => ?_) i2 <;>
          simp only [Fin.append_left, Fin.append_right, Prop21.addrReg] <;>
          exact ⟨fun _ => W.ne_of (by simp), W.ne_of (by simp)⟩
    unfold Prop21.pendAll
    refine (comm_list_prod_rightC fun x hx => ?_).eq
    obtain ⟨cd, -, rfl⟩ := List.mem_map.1 hx
    have hsel : selQ W.labChild (W.supWC.yW cd.1 cd.2)
          (fun x => Parity.blockQ (packChildMatC q hq hH G cd.1 x)) * Circ.listOp gBld =
        Circ.listOp gBld * selQ W.labChild (W.supWC.yW cd.1 cd.2)
          (fun x => Parity.blockQ (packChildMatC q hq hH G cd.1 x)) := by
      unfold selQ; apply Supply.comm_mono_id_classical hclG; intro z
      have h1 : Circ.listFn gBld z ∘ W.labChild = z ∘ W.labChild := funext fun i =>
        Prop21.listFn_gChildBuild_not _ _ _ _ _ _ z _ (hlab_ne i).1 (hlab_ne i).2
      have h2 : Circ.listFn gBld z ∘ W.supWC.yW cd.1 cd.2 = z ∘ W.supWC.yW cd.1 cd.2 :=
        funext fun _ => Prop21.listFn_gChildBuild_not _ _ _ _ _ _ z _
          (fun _ => W.ne_of (by simp)) (W.ne_of (by simp))
      simp only [h1, h2]
    have hh : Circ.listOp (Circ.hReg (W.supWC.yW cd.1 cd.2)) * Circ.listOp gBld =
        Circ.listOp gBld * Circ.listOp (Circ.hReg (W.supWC.yW cd.1 cd.2)) :=
      Parity.listOp_comm_of_disjoint (Parity.frame_hReg _) (Prop21.gChildBuild_frame _ _ _ _ _ _)
        fun _ ⟨_, hβ⟩ h => by
          rcases h with ⟨_, hp⟩ | ⟨_, ha⟩ | ⟨_, hs⟩ | ⟨_, hry⟩ | rfl
          · exact W.ne_of (by simp) (hβ.trans hp.symm)
          · exact W.ne_of (by simp) (hβ.trans ha.symm)
          · exact W.ne_of (by simp) (hβ.trans hs.symm)
          · exact W.ne_of (by simp) (hβ.trans hry.symm)
          · exact W.ne_of (by simp) hβ
    show Circ.listOp gBld * (selQ _ _ _ * Circ.listOp _) =
      (selQ _ _ _ * Circ.listOp _) * Circ.listOp gBld
    rw [← Matrix.mul_assoc, ← hsel, Matrix.mul_assoc, ← hh, ← Matrix.mul_assoc]
  set X₁ := Circ.listOp decs * E with hX₁
  have hX₁_supp : ∀ z k, X₁ z k ≠ 0 →
      W.supWC.Clean z ∧
      Bank.BatchW.Clean (z ∘ W.bankMapC hq hH1 hH) ∧
      (∀ i, z (W.indG i) = decide (i = Prop21.encGrp q (Depth.kk q - H)
        (z ∘ Prop21.grpReg hq hH W.addr))) ∧
      (∀ s, z (W.supWC.pI s) = decide (s = Prop21.encEnt q (Depth.kk q - H)
        (z ∘ Prop21.entReg hq hH W.addr))) ∧
      z ∘ W.rParent = bzero ∧
      Prop21.GoodExt W.labX W.gP W.corrEC W.corrW W.corrAcc W.corrC W.corrC0 z ∧
      (∀ c d β, z (W.supWC.yW c d β) = false) ∧
      (∀ ry, z (W.gChild ry) = false) ∧
      z W.tmp = false ∧
      (∀ r x, z (W.gP (r, x)) = decide (z ∘ W.labR = r ∧ z ∘ W.labInP = x)) ∧
      ChildExtra z := by
    intro z k hz
    obtain ⟨z₀, rfl, hz₀⟩ := Supply.supp_classical hclD hz
    obtain ⟨hScr, hr0, hgP, hEx⟩ := hE z₀ k hz₀
    obtain ⟨hdG, hdP, hdO⟩ := Prop21.listFn_addrDecoders hq hH (addrW := W.addr)
      (indG := W.indG) (pI := W.supWC.pI)
      (fun _ _ h => by have := W.inj h; simpa [indG, scr] using this)
      (fun _ _ h => by have := W.inj h; simpa [Supply.Wires.pI, supWC, regNL, scr] using this)
      (fun _ _ => W.ne_of (by simp)) (fun _ _ => W.ne_of (by simp))
      (fun _ _ => W.ne_of (by simp)) z₀ (fun _ => hScr _) (fun _ => hScr _)
    have hlabR : Circ.listFn decs z₀ ∘ W.labR = z₀ ∘ W.labR :=
      funext fun _ => hdO _ (fun _ => W.ne_of (by simp)) (fun _ => W.ne_of (by simp))
    have hlabInP : Circ.listFn decs z₀ ∘ W.labInP = z₀ ∘ W.labInP :=
      funext fun _ => hdO _ (fun _ => W.ne_of (by simp)) (fun _ => W.ne_of (by simp))
    have haddr : Circ.listFn decs z₀ ∘ W.addr = z₀ ∘ W.addr :=
      funext fun _ => hdO _ (fun _ => W.ne_of (by simp)) (fun _ => W.ne_of (by simp))
    have hgrp : Circ.listFn decs z₀ ∘ Prop21.grpReg hq hH W.addr =
        z₀ ∘ Prop21.grpReg hq hH W.addr := funext fun _ => congrFun haddr _
    have hent : Circ.listFn decs z₀ ∘ Prop21.entReg hq hH W.addr =
        z₀ ∘ Prop21.entReg hq hH W.addr := funext fun _ => congrFun haddr _
    have hgP' : ∀ r x, Circ.listFn decs z₀ (W.gP (r, x)) =
        decide (Circ.listFn decs z₀ ∘ W.labR = r ∧ Circ.listFn decs z₀ ∘ W.labInP = x) := by
      intro r x
      rw [hlabR, hlabInP]
      exact (hdO _ (fun _ => W.ne_of (by simp)) (fun _ => W.ne_of (by simp))).trans (hgP r x)
    refine ⟨⟨fun _ => (hdO _ (fun _ => W.ne_of (by simp)) (fun _ => W.ne_of (by simp))).trans (hScr _),
        fun _ => (hdO _ (fun _ => W.ne_of (by simp)) (fun _ => W.ne_of (by simp))).trans (hScr _),
        fun _ => (hdO _ (fun _ => W.ne_of (by simp)) (fun _ => W.ne_of (by simp))).trans (hScr _),
        fun _ => (hdO _ (fun _ => W.ne_of (by simp)) (fun _ => W.ne_of (by simp))).trans (hScr _),
        fun _ _ _ => (hdO _ (fun _ => W.ne_of (by simp)) (fun _ => W.ne_of (by simp))).trans (hScr _)⟩,
      ⟨fun _ _ => (hdO _ (fun _ => W.ne_of (by simp)) (fun _ => W.ne_of (by simp))).trans (hScr _),
        fun _ _ => (hdO _ (fun _ => W.ne_of (by simp)) (fun _ => W.ne_of (by simp))).trans (hScr _),
        fun _ k => k.elim0, fun _ k => k.elim0,
        fun _ _ => (hdO _ (fun _ => W.ne_of (by simp)) (fun _ => W.ne_of (by simp))).trans (hScr _),
        fun _ _ => (hdO _ (fun _ => W.ne_of (by simp)) (fun _ => W.ne_of (by simp))).trans (hScr _),
        fun _ => (hdO _ (fun _ => W.ne_of (by simp)) (fun _ => W.ne_of (by simp))).trans (hScr _)⟩,
      fun i => by rw [hgrp]; exact hdG i, fun s => by rw [hent]; exact hdP s,
      funext fun i => (hdO _ (fun _ => W.ne_of (by simp)) (fun _ => W.ne_of (by simp))).trans (congrFun hr0 i),
      ⟨fun r a => by rw [W.labR_comp_labX, W.labIn_comp_labX]; exact hgP' r a,
        fun _ => (hdO _ (fun _ => W.ne_of (by simp)) (fun _ => W.ne_of (by simp))).trans (hScr _),
        fun _ => (hdO _ (fun _ => W.ne_of (by simp)) (fun _ => W.ne_of (by simp))).trans (hScr _),
        (hdO _ (fun _ => W.ne_of (by simp)) (fun _ => W.ne_of (by simp))).trans (hScr _),
        fun _ => (hdO _ (fun _ => W.ne_of (by simp)) (fun _ => W.ne_of (by simp))).trans (hScr _),
        (hdO _ (fun _ => W.ne_of (by simp)) (fun _ => W.ne_of (by simp))).trans (hScr _)⟩,
      fun _ _ _ => (hdO _ (fun _ => W.ne_of (by simp)) (fun _ => W.ne_of (by simp))).trans (hScr _),
      fun _ => (hdO _ (fun _ => W.ne_of (by simp)) (fun _ => W.ne_of (by simp))).trans (hScr _),
      (hdO _ (fun _ => W.ne_of (by simp)) (fun _ => W.ne_of (by simp))).trans (hScr _),
      hgP', (hExtra_ind _ _ fun v hG hP _ _ => hdO v hG hP).2 hEx⟩
  have hSup := W.records_packedSupplyDescC hq hH1 hH hpub G (E := X₁) fun z k hz => by
    obtain ⟨h1, h2, h3, h4, h5, h6, -⟩ := hX₁_supp z k hz; exact ⟨h1, h2, h3, h4, h5, h6⟩
  set X₂ := Circ.listOp gBld * X₁ with hX₂
  have hX₂_supp : ∀ z k, X₂ z k ≠ 0 →
      (∀ r y, z (W.gChild (r, y)) = decide (z ∘ W.labR = r ∧ z ∘ W.labInCh = y)) ∧
      (∀ c d β, z (W.supWC.yW c d β) = false) ∧ ChildExtra z := by
    intro z k hz
    obtain ⟨z₁, rfl, hz₁⟩ := Supply.supp_classical hclG hz
    obtain ⟨-, -, hG, hP, -, -, hyW, hgC, htmp, hgP, hEx⟩ := hX₁_supp z₁ k hz₁
    have hO := fun v hC hT => Prop21.listFn_gChildBuild_not W.gP W.indG W.supWC.pI W.gChild W.tmp
      (Prop21.bitsToGE hq hH) z₁ v hC hT
    have hlabR : Circ.listFn gBld z₁ ∘ W.labR = z₁ ∘ W.labR :=
      funext fun _ => hO _ (fun _ => W.ne_of (by simp)) (W.ne_of (by simp))
    have hlabInCh : Circ.listFn gBld z₁ ∘ W.labInCh = z₁ ∘ W.labInCh := funext fun i => by
      refine Fin.addCases (fun _ => ?_) (fun _ => ?_) i <;>
        simp only [Function.comp_apply, labInCh, Fin.append_left, Fin.append_right, Prop21.addrReg] <;>
        exact hO _ (fun _ => W.ne_of (by simp)) (W.ne_of (by simp))
    refine ⟨fun r y => ?_,
      fun c d β => (hO _ (fun _ => W.ne_of (by simp)) (W.ne_of (by simp))).trans (hyW c d β),
      (hExtra_ind _ _ fun v _ _ hC hT => hO v hC hT).2 hEx⟩
    rw [hlabR, hlabInCh]
    obtain ⟨h1, -⟩ := Prop21.listFn_gChildBuild W.gChildWiresC (Prop21.bitsToGE hq hH) z₁ htmp hgC
    rw [h1 (r, y), hgP, hG, hP]
    simp only [← Bool.decide_and]; congr 1; apply propext; constructor
    · rintro ⟨⟨⟨hr, hx⟩, ha⟩, hs⟩
      refine ⟨hr, ?_⟩
      have hsuf : (fun i => y (Fin.natAdd LinP i)) = z₁ ∘ Prop21.addrReg q H W.addr :=
        (Prop21.bitsToGE hq hH).injective
          (by rw [Prop21.bitsToGE_addrReg hq hH W.addr z₁]; exact Prod.ext ha hs)
      funext i; refine Fin.addCases (fun i1 => ?_) (fun i2 => ?_) i
      · simpa [labInCh, Fin.append_left] using congrFun hx i1
      · simpa [labInCh, Fin.append_right] using (congrFun hsuf i2).symm
    · rintro ⟨hr, hy⟩
      have hx : z₁ ∘ W.labInP = fun i => y (Fin.castAdd (Prop21.addrExp q H) i) := funext fun i => by
        simpa [labInCh, Fin.append_left] using congrFun hy (Fin.castAdd (Prop21.addrExp q H) i)
      have hsuf : z₁ ∘ Prop21.addrReg q H W.addr = fun i => y (Fin.natAdd LinP i) := funext fun i => by
        simpa [labInCh, Fin.append_right] using congrFun hy (Fin.natAdd LinP i)
      have hge := congrArg (Prop21.bitsToGE hq hH) hsuf.symm
      rw [Prop21.bitsToGE_addrReg hq hH W.addr z₁] at hge
      exact ⟨⟨⟨hr, hx⟩, congrArg Prod.fst hge⟩, congrArg Prod.snd hge⟩
  have hUnG : RecordsAre (Circ.ofList gBld.reverse)
      (Colour.blk qCh A * X₂) (Colour.blk qCh A * X₁) 1 [1] :=
    Prop21.recordsAre_ofList_one <| by
      rw [← Matrix.mul_assoc, hcomm_Gr_blk, Matrix.mul_assoc, hX₂,
        ← Matrix.mul_assoc (Circ.listOp gBld.reverse), Supply.listOp_rev_mul_self hclG, Matrix.one_mul]
  have hUnD : RecordsAre (Circ.ofList decs.reverse)
      (Colour.blk qCh A * X₁) (Colour.blk qCh A * E) 1 [1] :=
    Prop21.recordsAre_ofList_one <| by
      rw [← Matrix.mul_assoc, hcomm_Dr_blk, Matrix.mul_assoc, hX₁,
        ← Matrix.mul_assoc (Circ.listOp decs.reverse), Supply.listOp_rev_mul_self hclD, Matrix.one_mul]
  have hUn := Prop21.recordsAre_seq_one_left hUnG hUnD
  have hTail := Prop21.recordsAre_seq_one_right (hChild X₂ hX₂_supp) hUn
  have hGTail : RecordsAre ((Circ.ofList gBld).seq (dChild.circ.seq
      ((Circ.ofList gBld.reverse).seq (Circ.ofList decs.reverse))))
      (Prop21.pendAll W.labChild W.supWC.yW
        (fun u c _ => Parity.blockQ (packChildMatC q hq hH G c u)) * X₁)
      (Colour.blk qCh A * E) 1 (teleWeights tauCh) := by
    refine RecordsAre.ofList_seq ?_
    rw [← Matrix.mul_assoc, hcomm_G_pend, Matrix.mul_assoc]; exact hTail
  have hSupTail := Prop21.recordsAre_teleWeights_seq hSup hGTail
  rw [W.packedChildWrapDesc_circ hq hH1 hH pub G hnc]
  refine RecordsAre.ofList_seq ?_
  change RecordsAre ((W.packedSupplyDescC hq hH1 hH pub G).circ.seq
      ((Circ.ofList gBld).seq (dChild.circ.seq
        ((Circ.ofList gBld.reverse).seq (Circ.ofList decs.reverse)))))
      (Circ.listOp decs *
        (Prop21.pendOne W.labX W.rParent
          (fun u => Parity.blockQ (packParentMatC q hq pub hH1 hH G u)) * E)) _ _ _
  rw [← Matrix.mul_assoc, hcomm_D_pend, Matrix.mul_assoc]
  exact hSupTail

end PackSupWiresC

/-- Pure computable child descriptor at colour `col` and reduced alternative `alt` (using
`CompileV3.encBLC` directly). -/
def packedChildDescC {q : ℕ} (hq : 4095 ≤ q) {H : ℕ}
    (desc : Round.FDesc (polyWalshFamC q) (H + 1)) (col : Fin (Round.hcL q H) → Bool)
    (alt : Node.AltG (Round.hcL q H) (Round.jcL q H)) : Round.FDesc (polyWalshFamC q) H :=
  desc.2 (encBLC hq H alt.1, encBLC hq H (Prog.nbr col alt.1 alt.2))

/-- Pure computable child program table fed into `ch.buildDesc`. -/
def packedChildProgC {q : ℕ} (hq : 4095 ≤ q) {H Lr Lc Lin : ℕ}
    (P : Bits (Fin Lr) → Bits (Fin Lc) → Bits (Fin Lin) → Round.FDesc (polyWalshFamC q) (H + 1))
    (cA : Bool → Fin (Round.hcL q H) → Bool)
    (r : Bits (Fin Lr)) (c : Bits (Fin Lc)) (y : Bits (Fin (Lin + 1 + Prop21.addrExp q H))) :
    Round.FDesc (polyWalshFamC q) H :=
  let xP : Bits (Fin (Lin + 1)) := fun i => y (Fin.castAdd (Prop21.addrExp q H) i)
  let yA : Bits (Fin (Prop21.addrExp q H)) := fun i => y (Fin.natAdd (Lin + 1) i)
  packedChildDescC hq (P r c (Fin.init xP)) (cA (xP (Fin.last Lin)))
    ((Prop21.altToBits q H).symm yA)

/-- Pure computable group/entry/triple child-matrix table fed into `packedSupplyDescC`. -/
def packedSlotGC {q : ℕ} (hq : 4095 ≤ q) {H : ℕ} (hH : H ≤ Depth.kk q) {Lr Lc Lin : ℕ}
    (chMat : Round.FDesc (polyWalshFamC q) H → Fin (nTrHC q H) →
      Matrix (Fin (wLevHC q H)) (Fin (wLevHC q H)) (ZMod 2))
    (P : Bits (Fin Lr) → Bits (Fin Lc) → Bits (Fin Lin) → Round.FDesc (polyWalshFamC q) (H + 1))
    (cA : Bool → Fin (Round.hcL q H) → Bool)
    (u : Bits (Fin (Lr + Lc + (Lin + 1))))
    (a : Fin (Prop21.Mgrp q (Depth.kk q - H)))
    (s : Fin (Prop21.qSz q (Depth.kk q - H)) × Fin (Prop21.qSz q (Depth.kk q - H)))
    (i : Fin (nTrHC q H)) : Matrix (Fin (wLevHC q H)) (Fin (wLevHC q H)) (ZMod 2) :=
  chMat (packedChildDescC hq
    (P (Prop21.labR u) (Prop21.labC u) (Fin.init (Prop21.labIn u)))
    (cA (Prop21.labIn u (Fin.last Lin)))
    ((Prop21.altToGE hq hH).symm (a, s))) i

/-- Pure computable single-colour parent pending-state matrix at height `H + 1`. -/
def packedParentMatAtC (q : ℕ) (hq : 4095 ≤ q) (pub : PublicLevelData q) {H : ℕ}
    (hH1 : 1 ≤ H) (hH : H ≤ Depth.kk q)
    (chMat : Round.FDesc (polyWalshFamC q) H → Fin (nTrHC q H) →
      Matrix (Fin (wLevHC q H)) (Fin (wLevHC q H)) (ZMod 2))
    (desc : Round.FDesc (polyWalshFamC q) (H + 1))
    (col : Fin (Round.hcL q H) → Bool) :
    Matrix (Fin (wLevHC q (H + 1))) (Fin (wLevHC q (H + 1))) (ZMod 2) :=
  packParentMatC q hq pub hH1 hH
    (fun (_ : Bits (Fin (0 + 0 + 0))) a s i =>
      chMat (packedChildDescC hq desc col ((Prop21.altToGE hq hH).symm (a, s))) i)
    (fun k => k.elim0)

lemma packParentMatC_packedSlotGC (q : ℕ) (hq : 4095 ≤ q) (pub : PublicLevelData q) {H : ℕ}
    (hH1 : 1 ≤ H) (hH : H ≤ Depth.kk q) {Lr Lc Lin : ℕ}
    (chMat : Round.FDesc (polyWalshFamC q) H → Fin (nTrHC q H) →
      Matrix (Fin (wLevHC q H)) (Fin (wLevHC q H)) (ZMod 2))
    (P : Bits (Fin Lr) → Bits (Fin Lc) → Bits (Fin Lin) → Round.FDesc (polyWalshFamC q) (H + 1))
    (cA : Bool → Fin (Round.hcL q H) → Bool) (u : Bits (Fin (Lr + Lc + (Lin + 1)))) :
    packParentMatC q hq pub hH1 hH (packedSlotGC hq hH chMat P cA) u =
      packedParentMatAtC q hq pub hH1 hH chMat
        (P (Prop21.labR u) (Prop21.labC u) (Fin.init (Prop21.labIn u)))
        (cA (Prop21.labIn u (Fin.last Lin))) := rfl

lemma packChildMatC_packedSlotGC {q : ℕ} (hq : 4095 ≤ q) {H : ℕ} (hH : H ≤ Depth.kk q)
    {Lr Lc Lin : ℕ}
    (chMat : Round.FDesc (polyWalshFamC q) H → Fin (nTrHC q H) →
      Matrix (Fin (wLevHC q H)) (Fin (wLevHC q H)) (ZMod 2))
    (P : Bits (Fin Lr) → Bits (Fin Lc) → Bits (Fin Lin) → Round.FDesc (polyWalshFamC q) (H + 1))
    (cA : Bool → Fin (Round.hcL q H) → Bool)
    (i : Fin (nTrHC q H)) (u : Bits (Fin (Lr + Lc + (Lin + 1 + Prop21.addrExp q H)))) :
    packChildMatC q hq hH (packedSlotGC hq hH chMat P cA) i u =
      chMat (packedChildProgC hq P cA (Prop21.labR u) (Prop21.labC u) (Prop21.labIn u)) i := by
  unfold packChildMatC packedSlotGC packedChildProgC; dsimp only
  have hR : Prop21.labR (Prop21.joinRCI (Prop21.labR u) (Prop21.labC u)
      (fun k => Prop21.labIn u (Fin.castAdd (Prop21.addrExp q H) k))) = Prop21.labR u := by
    funext k; simp [Prop21.labR, Prop21.joinRCI]
  have hC : Prop21.labC (Prop21.joinRCI (Prop21.labR u) (Prop21.labC u)
      (fun k => Prop21.labIn u (Fin.castAdd (Prop21.addrExp q H) k))) = Prop21.labC u := by
    funext k; simp [Prop21.labC, Prop21.joinRCI]
  have hIn : Prop21.labIn (Prop21.joinRCI (Prop21.labR u) (Prop21.labC u)
      (fun k => Prop21.labIn u (Fin.castAdd (Prop21.addrExp q H) k))) =
      fun k => Prop21.labIn u (Fin.castAdd (Prop21.addrExp q H) k) := by
    funext k; simp [Prop21.labIn, Prop21.joinRCI]
  have hAlt : (Prop21.altToGE hq hH).symm
      ((Prop21.bitsToGE hq hH (fun k => Prop21.labIn u (Fin.natAdd (Lin + 1) k))).1,
       (Prop21.bitsToGE hq hH (fun k => Prop21.labIn u (Fin.natAdd (Lin + 1) k))).2) =
      (Prop21.altToBits q H).symm (fun k => Prop21.labIn u (Fin.natAdd (Lin + 1) k)) := by
    simp [Prop21.altToGE]
  rw [hR, hC, hIn, hAlt]

/-- Computable full wire domain of one packed child call at height `H + 1`. -/
abbrev PackCallDomC (q H : ℕ) (chScrN : ℕ → ℕ → ℕ → ℕ) (Lr Lc Lin : ℕ) : Type :=
  (Fin Lr ⊕ Fin Lc ⊕ Fin Lin ⊕ Unit) ⊕
  (Bits (Fin Lr) × Bits (Fin (Lin + 1))) ⊕
  (Prog.FW (Round.hcL q H) (Round.jcL q H) ⊕ Fin (Round.jcL q H)) ⊕
  (Unit ⊕ Unit ⊕ PWC q H) ⊕
  Fin (wLevHC q (H + 1) + wLevHC q (H + 1)) ⊕
  Fin (packCallScrNC q H chScrN Lr Lc Lin)

/-- Computable injective wire placement for one packed child call inside ambient `ι`. -/
structure PackCallWiresC (q H : ℕ) (chScrN : ℕ → ℕ → ℕ → ℕ) (Lr Lc Lin : ℕ) (ι : Type) where
  e : PackCallDomC q H chScrN Lr Lc Lin → ι
  inj : Function.Injective e

namespace PackCallWiresC

variable {q H : ℕ} {chScrN : ℕ → ℕ → ℕ → ℕ} {Lr Lc Lin : ℕ} {ι : Type}
variable (W : PackCallWiresC q H chScrN Lr Lc Lin ι)

lemma ne_of {a b : PackCallDomC q H chScrN Lr Lc Lin} (hab : a ≠ b) : W.e a ≠ W.e b :=
  fun h' => hab (W.inj h')

def labR (i : Fin Lr) : ι := W.e (.inl (.inl i))
def labC (j : Fin Lc) : ι := W.e (.inl (.inr (.inl j)))
def labIn (k : Fin Lin) : ι := W.e (.inl (.inr (.inr (.inl k))))
def adj : ι := W.e (.inl (.inr (.inr (.inr ()))))
def gAdj (p : Bits (Fin Lr) × Bits (Fin (Lin + 1))) : ι := W.e (.inr (.inl p))
def addr (a : Prog.FW (Round.hcL q H) (Round.jcL q H) ⊕ Fin (Round.jcL q H)) : ι :=
  W.e (.inr (.inr (.inl a)))
def p (v : Prog.FW (Round.hcL q H) (Round.jcL q H)) : ι := W.addr (.inl v)
def rIntra (v : Fin (Round.jcL q H)) : ι := W.addr (.inr v)
def chAdj : ι := W.e (.inr (.inr (.inr (.inl (.inl ())))))
def chEn : ι := W.e (.inr (.inr (.inr (.inl (.inr (.inl ()))))))
def qCh (v : PWC q H) : ι := W.e (.inr (.inr (.inr (.inl (.inr (.inr v))))))
def rParent (β : Fin (wLevHC q (H + 1) + wLevHC q (H + 1))) : ι :=
  W.e (.inr (.inr (.inr (.inr (.inl β)))))
def scr (s : Fin (packCallScrNC q H chScrN Lr Lc Lin)) : ι :=
  W.e (.inr (.inr (.inr (.inr (.inr s)))))
def supScrC (s : PackSupScrC q H Lr Lc (Lin + 1)) : ι :=
  W.scr (ePackCallScrC q H chScrN Lr Lc Lin (.inl s))
def chScrC (s : Fin (chScrN Lr Lc (Lin + 1 + Prop21.addrExp q H))) : ι :=
  W.scr (ePackCallScrC q H chScrN Lr Lc Lin (.inr s))
def labInAdj : Fin (Lin + 1) → ι := Fin.snoc W.labIn W.adj

private def domOfSupC : PackSupDomC q H Lr Lc (Lin + 1) → PackCallDomC q H chScrN Lr Lc Lin
  | .inl (.inl (.inl i)) => .inl (.inl i)
  | .inl (.inl (.inr (.inl j))) => .inl (.inr (.inl j))
  | .inl (.inl (.inr (.inr k))) =>
      Fin.lastCases (.inl (.inr (.inr (.inr ())))) (fun k' => .inl (.inr (.inr (.inl k')))) k
  | .inl (.inr (.inl p)) => .inr (.inl p)
  | .inl (.inr (.inr (.inl a))) => .inr (.inr (.inl a))
  | .inl (.inr (.inr (.inr β))) => .inr (.inr (.inr (.inr (.inl β))))
  | .inr s => .inr (.inr (.inr (.inr (.inr (ePackCallScrC q H chScrN Lr Lc Lin (.inl s))))))

private lemma domOfSupC_injective :
    Function.Injective (domOfSupC (q := q) (H := H) (chScrN := chScrN) (Lr := Lr) (Lc := Lc) (Lin := Lin)) := by
  rintro (((i₁ | j₁ | k₁) | p₁ | a₁ | β₁) | s₁) (((i₂ | j₂ | k₂) | p₂ | a₂ | β₂) | s₂) h <;>
    simp only [domOfSupC, Sum.inl.injEq, Sum.inr.injEq, reduceCtorEq] at h
  all_goals first
    | (subst h; rfl)
    | (have := (ePackCallScrC q H chScrN Lr Lc Lin).injective h; simp at this; subst this; rfl)
    | (revert h; refine Fin.lastCases ?_ (fun _ => ?_) k₁ <;>
        first
        | (refine Fin.lastCases ?_ (fun _ => ?_) k₂ <;> intro h <;>
            simp only [Fin.lastCases_last, Fin.lastCases_castSucc, Sum.inl.injEq, Sum.inr.injEq,
              reduceCtorEq] at h; first | rfl | (subst h; rfl))
        | (intro h; simp at h))
    | (revert h; refine Fin.lastCases ?_ (fun _ => ?_) k₂ <;> intro h <;> simp at h)
    | (simp at h)

/-- Computable embedded `PackSupWiresC` inside `W` (via `ePackCallScrC`). -/
def toSupC : PackSupWiresC q H Lr Lc (Lin + 1) ι where
  e := W.e ∘ domOfSupC
  inj := W.inj.comp domOfSupC_injective

lemma toSupC_labR : W.toSupC.labR = W.labR := rfl
lemma toSupC_labC : W.toSupC.labC = W.labC := rfl
lemma toSupC_labInP : W.toSupC.labInP = W.labInAdj := by
  funext k; refine Fin.lastCases ?_ (fun k' => ?_) k <;>
    simp [PackSupWiresC.labInP, toSupC, domOfSupC, labInAdj, adj, labIn]
lemma toSupC_addr : W.toSupC.addr = W.addr := rfl
lemma toSupC_gP : W.toSupC.gP = W.gAdj := rfl
lemma toSupC_rParent : W.toSupC.rParent = W.rParent := rfl
lemma toSupC_scr : W.toSupC.scr = W.supScrC := rfl

lemma toSupC_labX_eq_snoc :
    W.toSupC.labX = Fin.snoc (Fin.append (Fin.append W.labR W.labC) W.labIn) W.adj := by
  rw [Prop21.finSnoc_append_eq W.labR W.labC W.labIn W.adj]
  funext k
  refine Fin.addCases (fun i1 => ?_) (fun i2 => ?_) k
  · refine Fin.addCases (fun ir => by simp [PackSupWiresC.labX, toSupC_labR, Fin.append_left])
      (fun ic => by simp [PackSupWiresC.labX, toSupC_labC, Fin.append_left, Fin.append_right]) i1
  · simp [PackSupWiresC.labX, toSupC_labInP, labInAdj, Fin.append_right]

lemma qCh_ne_toSupC (v : PWC q H) (d : PackSupDomC q H Lr Lc (Lin + 1)) :
    W.qCh v ≠ W.toSupC.e d := by
  change W.e (.inr (.inr (.inr (.inl (.inr (.inr v)))))) ≠ W.e (domOfSupC d)
  refine W.ne_of ?_
  rcases d with (((i | j | k) | p | a | β) | s) <;> try (simp [domOfSupC]; done)
  dsimp only [domOfSupC]
  refine Fin.lastCases (motive := fun k =>
    (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inr v))))) :
      PackCallDomC q H chScrN Lr Lc Lin) ≠
    Fin.lastCases (.inl (.inr (.inr (.inr ())))) (fun k' => .inl (.inr (.inr (.inl k')))) k)
    (by rw [Fin.lastCases_last]; intro h; cases h)
    (fun _ => by rw [Fin.lastCases_castSucc]; intro h; cases h) k

lemma chScrC_ne_toSupC_scr (s : Fin (chScrN Lr Lc (Lin + 1 + Prop21.addrExp q H)))
    (t : PackSupScrC q H Lr Lc (Lin + 1)) : W.chScrC s ≠ W.toSupC.scr t := by
  intro h
  have h1 := W.inj h
  simp only [domOfSupC, Sum.inr.injEq] at h1
  exact Sum.inr_ne_inl ((ePackCallScrC q H chScrN Lr Lc Lin).injective h1)

private def domOfChildLevC :
    LevDomC q H Lr Lc (Lin + 1 + Prop21.addrExp q H) (chScrN Lr Lc (Lin + 1 + Prop21.addrExp q H)) →
      PackCallDomC q H chScrN Lr Lc Lin
  | .inl (.inl (.inl i)) => .inl (.inl i)
  | .inl (.inl (.inr (.inl j))) => .inl (.inr (.inl j))
  | .inl (.inl (.inr (.inr k))) =>
      Fin.addCases
        (fun k1 => Fin.lastCases (.inl (.inr (.inr (.inr ()))))
          (fun k' => .inl (.inr (.inr (.inl k')))) k1)
        (fun k2 => .inr (.inr (.inl ((Prop21.eAddrFin q H).symm k2)))) k
  | .inl (.inr (.inl p)) =>
      .inr (.inr (.inr (.inr (.inr (ePackCallScrC q H chScrN Lr Lc Lin
        (.inl (.inr (.inr (.inr (.inr (.inl p)))))))))))
  | .inl (.inr (.inr (.inl ()))) => .inr (.inr (.inr (.inl (.inl ()))))
  | .inl (.inr (.inr (.inr ()))) => .inr (.inr (.inr (.inl (.inr (.inl ())))))
  | .inr (.inl v) => .inr (.inr (.inr (.inl (.inr (.inr v)))))
  | .inr (.inr (.inl (c, d, β))) =>
      .inr (.inr (.inr (.inr (.inr (ePackCallScrC q H chScrN Lr Lc Lin
        (.inl (.inl (.inr (.inr (.inr (.inr (.inr (.inl (c, d, β))))))))))))))
  | .inr (.inr (.inr s)) =>
      .inr (.inr (.inr (.inr (.inr (ePackCallScrC q H chScrN Lr Lc Lin (.inr s))))))

private lemma domOfChildLevC_injective :
    Function.Injective (domOfChildLevC (q := q) (H := H) (chScrN := chScrN) (Lr := Lr) (Lc := Lc) (Lin := Lin)) := by
  have he : ∀ a b,
      ePackCallScrC q H chScrN Lr Lc Lin a = ePackCallScrC q H chScrN Lr Lc Lin b → a = b :=
    fun _ _ h => (ePackCallScrC q H chScrN Lr Lc Lin).injective h
  have hadd : ∀ (k₁ k₂ : Fin (Lin + 1 + Prop21.addrExp q H)),
      domOfChildLevC (q := q) (H := H) (chScrN := chScrN) (Lr := Lr) (Lc := Lc) (Lin := Lin)
        (.inl (.inl (.inr (.inr k₁)))) =
      domOfChildLevC (.inl (.inl (.inr (.inr k₂)))) → k₁ = k₂ := by
    intro k₁ k₂ h
    revert h
    refine Fin.addCases (fun a₁ => ?_) (fun a₂ => ?_) k₁ <;>
      refine Fin.addCases (fun b₁ => ?_) (fun b₂ => ?_) k₂ <;> intro h <;>
      simp only [domOfChildLevC, Fin.addCases_left, Fin.addCases_right] at h
    · revert h
      refine Fin.lastCases ?_ (fun a' => ?_) a₁ <;> refine Fin.lastCases ?_ (fun b' => ?_) b₁ <;>
        intro h <;> simp at h
      · rfl
      · subst h; rfl
    · revert h; refine Fin.lastCases (fun h => by simp at h) (fun _ h => by simp at h) a₁
    · revert h; refine Fin.lastCases (fun h => by simp at h) (fun _ h => by simp at h) b₁
    · simp only [Sum.inr.injEq, Sum.inl.injEq] at h
      rw [(Prop21.eAddrFin q H).symm.injective h]
  have hne_k : ∀ (k : Fin (Lin + 1 + Prop21.addrExp q H)) (d : PackCallDomC q H chScrN Lr Lc Lin),
      (∀ x : Fin Lin ⊕ Unit, d ≠ .inl (.inr (.inr x))) →
      (∀ a, d ≠ .inr (.inr (.inl a))) →
      domOfChildLevC (q := q) (H := H) (chScrN := chScrN) (Lr := Lr) (Lc := Lc) (Lin := Lin)
        (.inl (.inl (.inr (.inr k)))) ≠ d := by
    intro k d h1 h2
    refine Fin.addCases (fun k1 => ?_) (fun k2 => ?_) k
    · simp only [domOfChildLevC, Fin.addCases_left]
      refine Fin.lastCases (by simpa using (h1 (.inr ())).symm)
        (fun k' => by simpa using (h1 (.inl k')).symm) k1
    · simp only [domOfChildLevC, Fin.addCases_right]
      exact (h2 _).symm
  rintro (((i₁ | j₁ | k₁) | p₁ | (⟨⟩ | ⟨⟩)) | (v₁ | ⟨c₁, d₁, β₁⟩ | s₁))
    (((i₂ | j₂ | k₂) | p₂ | (⟨⟩ | ⟨⟩)) | (v₂ | ⟨c₂, d₂, β₂⟩ | s₂)) h
  all_goals first
    | rfl
    | (rw [hadd k₁ k₂ h])
    | (exact absurd h (hne_k k₁ _ (by simp [domOfChildLevC]) (by simp [domOfChildLevC])))
    | (exact absurd h.symm (hne_k k₂ _ (by simp [domOfChildLevC]) (by simp [domOfChildLevC])))
    | (simp only [domOfChildLevC, Sum.inl.injEq, Sum.inr.injEq, reduceCtorEq] at h;
        first
        | done
        | (subst h; rfl)
        | (have := he _ _ h; simp at this;
            first | done | (subst this; rfl) | (obtain ⟨rfl, rfl, rfl⟩ := this; rfl)))

/-- Computable embedded child `LevWiresC` placement inside `W`. -/
def toChildLevC :
    LevWiresC q H Lr Lc (Lin + 1 + Prop21.addrExp q H)
      (chScrN Lr Lc (Lin + 1 + Prop21.addrExp q H)) ι where
  e := W.e ∘ domOfChildLevC
  inj := W.inj.comp domOfChildLevC_injective

lemma toChildLevC_labIn : W.toChildLevC.labIn = W.toSupC.labInCh := by
  funext k; refine Fin.addCases (fun k1 => ?_) (fun k2 => ?_) k
  · refine Fin.lastCases ?_ (fun k' => ?_) k1 <;>
      simp [LevWiresC.labIn, toChildLevC, domOfChildLevC, PackSupWiresC.labInCh,
        toSupC_labInP, labInAdj, adj, labIn, Fin.append_left]
  · simp [LevWiresC.labIn, toChildLevC, domOfChildLevC, PackSupWiresC.labInCh,
      toSupC_addr, Prop21.addrReg, addr, Fin.append_right]

lemma toChildLevC_lab : W.toChildLevC.lab = W.toSupC.labChild := by
  funext k; refine Fin.addCases (fun i1 => ?_) (fun i2 => ?_) k
  · refine Fin.addCases (fun _ => by simp [LevWiresC.lab, PackSupWiresC.labChild,
        toSupC_labR, LevWiresC.labR, toChildLevC, domOfChildLevC, labR, Fin.append_left])
      (fun _ => by simp [LevWiresC.lab, PackSupWiresC.labChild, toSupC_labC, LevWiresC.labC,
        toChildLevC, domOfChildLevC, labC, Fin.append_left, Fin.append_right]) i1
  · simp [LevWiresC.lab, PackSupWiresC.labChild, toChildLevC_labIn, Fin.append_right]

/-- **Pure computable `CircuitDesc` for one packed child call** wrapping `ch.buildDesc`. -/
def packedChildCallDesc [DecidableEq ι] {hq : 4095 ≤ q} {hH1 : 1 ≤ H} (hH : H ≤ Depth.kk q)
    {pub : PublicLevelData q} (ch : DescLevel q hq pub H hH1 (by omega))
    (W : PackCallWiresC q H ch.scrN Lr Lc Lin ι)
    (P : Bits (Fin Lr) → Bits (Fin Lc) → Bits (Fin Lin) → Round.FDesc (polyWalshFamC q) (H + 1))
    (cA : Bool → Fin (Round.hcL q H) → Bool) : CircuitDesc ι :=
  W.toSupC.packedChildWrapDesc hq hH1 hH pub (packedSlotGC hq hH ch.mat P cA)
    (ch.buildDesc Lr Lc (Lin + 1 + Prop21.addrExp q H) (packedChildProgC hq P cA) W.toChildLevC)

lemma packedChildCallDesc_noCrossDep [DecidableEq ι] {hq : 4095 ≤ q} {hH1 : 1 ≤ H}
    (hH : H ≤ Depth.kk q) {pub : PublicLevelData q} (ch : DescLevel q hq pub H hH1 (by omega))
    (W : PackCallWiresC q H ch.scrN Lr Lc Lin ι)
    (P : Bits (Fin Lr) → Bits (Fin Lc) → Bits (Fin Lin) → Round.FDesc (polyWalshFamC q) (H + 1))
    (cA : Bool → Fin (Round.hcL q H) → Bool) :
    (W.packedChildCallDesc hH ch P cA).NoCrossDep :=
  W.toSupC.packedChildWrapDesc_noCrossDep hq hH1 hH pub _ (ch.buildDesc_noCrossDep _ _ _ _ _)

theorem packedChildCallDesc_elem [Fintype ι] [DecidableEq ι] {hq : 4095 ≤ q} {hH1 : 1 ≤ H}
    (hH : H ≤ Depth.kk q) {pub : PublicLevelData q} (ch : DescLevel q hq pub H hH1 (by omega))
    (W : PackCallWiresC q H ch.scrN Lr Lc Lin ι)
    (P : Bits (Fin Lr) → Bits (Fin Lc) → Bits (Fin Lin) → Round.FDesc (polyWalshFamC q) (H + 1))
    (cA : Bool → Fin (Round.hcL q H) → Bool) :
    (W.packedChildCallDesc hH ch P cA).circ.Elem :=
  W.toSupC.elem_packedChildWrapDesc hq hH1 hH pub _
    (ch.buildDesc_noCrossDep _ _ _ _ _) (ch.buildDesc_elem _ _ _ _ _)

theorem tofCount_packedChildCallDesc_le [Fintype ι] [DecidableEq ι] {hq : 4095 ≤ q} {hH1 : 1 ≤ H}
    (hH : H ≤ Depth.kk q) {pub : PublicLevelData q} (ch : DescLevel q hq pub H hH1 (by omega))
    (W : PackCallWiresC q H ch.scrN Lr Lc Lin ι)
    (P : Bits (Fin Lr) → Bits (Fin Lc) → Bits (Fin Lin) → Round.FDesc (polyWalshFamC q) (H + 1))
    (cA : Bool → Fin (Round.hcL q H) → Bool) :
    let chCost := (Prop21.elemLevel_upto polyWalshCoherentSeedFamC detScheduleBanks hq H hH1 (by omega)).cost
    (W.packedChildCallDesc hH ch P cA).circ.tofCount ≤
      (chCost.T_loc + 2 * Prop21.Mgrp q (Depth.kk q - H) + 2 * Prop21.qSz q (Depth.kk q - H) ^ 2 +
        (12 + 4 * detScheduleBanks.C_anc) * Prop21.wLevH detScheduleBanks.bank hq (H + 1)) +
      (8 * chCost.indOps + 6) * (2 ^ Lr * 2 ^ (Lin + 1 + Prop21.addrExp q H)) +
      (4 * chCost.readTot + 4 * Prop21.wLevH detScheduleBanks.bank hq (H + 1) + 6) * 2 ^ Lc := by
  dsimp only
  have hWrap := W.toSupC.tofCount_packedChildWrapDesc_le hq hH1 hH pub
    (packedSlotGC hq hH ch.mat P cA)
    (ch.buildDesc_noCrossDep Lr Lc (Lin + 1 + Prop21.addrExp q H)
      (packedChildProgC hq P cA) W.toChildLevC)
  have hCh := (ch.buildDesc_bounds Lr Lc (Lin + 1 + Prop21.addrExp q H)
    (packedChildProgC hq P cA) W.toChildLevC).2.1
  set chCost := (Prop21.elemLevel_upto polyWalshCoherentSeedFamC detScheduleBanks hq H hH1 (by omega)).cost
  have h1 : (8 * chCost.indOps + 6) * (2 ^ Lr * 2 ^ (Lin + 1 + Prop21.addrExp q H)) =
      8 * chCost.indOps * (2 ^ Lr * 2 ^ (Lin + 1 + Prop21.addrExp q H)) +
      6 * (2 ^ Lr * 2 ^ (Lin + 1 + Prop21.addrExp q H)) := by ring
  have h2 : (4 * chCost.readTot + 4 * Prop21.wLevH detScheduleBanks.bank hq (H + 1) + 6) * 2 ^ Lc =
      4 * chCost.readTot * 2 ^ Lc +
      (4 * Prop21.wLevH detScheduleBanks.bank hq (H + 1) + 6) * 2 ^ Lc := by ring
  unfold packedChildCallDesc
  omega

theorem opCount_packedChildCallDesc_le [Fintype ι] [DecidableEq ι] {hq : 4095 ≤ q} {hH1 : 1 ≤ H}
    (hH : H ≤ Depth.kk q) {pub : PublicLevelData q} (ch : DescLevel q hq pub H hH1 (by omega))
    (W : PackCallWiresC q H ch.scrN Lr Lc Lin ι)
    (P : Bits (Fin Lr) → Bits (Fin Lc) → Bits (Fin Lin) → Round.FDesc (polyWalshFamC q) (H + 1))
    (cA : Bool → Fin (Round.hcL q H) → Bool) :
    let chCost := (Prop21.elemLevel_upto polyWalshCoherentSeedFamC detScheduleBanks hq H hH1 (by omega)).cost
    ((W.packedChildCallDesc hH ch P cA).circ.opCount : ℝ) ≤
      ((chCost.G_loc : ℝ) +
        4 * (Prop21.Mgrp q (Depth.kk q - H) : ℝ) + 40 * (Prop21.qSz q (Depth.kk q - H) : ℝ) ^ 2 +
        (126 + 36 * (detScheduleBanks.C_anc : ℝ)) *
          (Prop21.wLevH detScheduleBanks.bank hq (H + 1) : ℝ) +
        6 * (detScheduleBanks.C_anc : ℝ) *
          ((detScheduleBanks.bank hq (Depth.kk q - H) (by omega)).Rb : ℝ) *
          (Prop21.Mgrp q (Depth.kk q - H) : ℝ) + 9) +
      (32 * (chCost.indOps : ℝ) + 6) *
        ((2 : ℝ) ^ Lr * (2 : ℝ) ^ (Lin + 1 + Prop21.addrExp q H)) +
      120 * ((chCost.readTot + 6 * Prop21.wLevH detScheduleBanks.bank hq (H + 1) + 4 : ℕ) : ℝ) *
        (2 : ℝ) ^ Lc +
      96 * ((chCost.readProd * 2 ^ (1 + Prop21.addrExp q H) +
          6 * (2 * Prop21.wLevH detScheduleBanks.bank hq (H + 1) + 1) : ℕ) : ℝ) *
        (((2 : ℝ) ^ Lr * (2 : ℝ) ^ Lc) / Real.logb 2 (2 + (2 : ℝ) ^ Lc) * (2 : ℝ) ^ Lin) := by
  dsimp only
  have hWrap := W.toSupC.opCount_packedChildWrapDesc_le hq hH1 hH pub
    (packedSlotGC hq hH ch.mat P cA)
    (ch.buildDesc_noCrossDep Lr Lc (Lin + 1 + Prop21.addrExp q H)
      (packedChildProgC hq P cA) W.toChildLevC)
  have hCh := (ch.buildDesc_bounds Lr Lc (Lin + 1 + Prop21.addrExp q H)
    (packedChildProgC hq P cA) W.toChildLevC).2.2
  have hpow1 : (2 : ℝ) ^ (Lin + 1) = 2 * (2 : ℝ) ^ Lin := by rw [pow_succ]; ring
  have hpow2 : (2 : ℝ) ^ (Lin + 1 + Prop21.addrExp q H) =
      (2 : ℝ) ^ (1 + Prop21.addrExp q H) * (2 : ℝ) ^ Lin := by
    rw [show Lin + 1 + Prop21.addrExp q H = (1 + Prop21.addrExp q H) + Lin by omega, pow_add]
  set chCost := (Prop21.elemLevel_upto polyWalshCoherentSeedFamC detScheduleBanks hq H hH1 (by omega)).cost
  have hcastRT : ((chCost.readTot + 6 * Prop21.wLevH detScheduleBanks.bank hq (H + 1) + 4 : ℕ) : ℝ) =
      (chCost.readTot : ℝ) + ((6 * Prop21.wLevH detScheduleBanks.bank hq (H + 1) + 4 : ℕ) : ℝ) := by
    push_cast; ring
  have hcastRP : ((chCost.readProd * 2 ^ (1 + Prop21.addrExp q H) +
      6 * (2 * Prop21.wLevH detScheduleBanks.bank hq (H + 1) + 1) : ℕ) : ℝ) =
      (chCost.readProd : ℝ) * (2 : ℝ) ^ (1 + Prop21.addrExp q H) +
      2 * ((3 * (2 * Prop21.wLevH detScheduleBanks.bank hq (H + 1) + 1) : ℕ) : ℝ) := by
    push_cast; ring
  unfold packedChildCallDesc
  rw [hcastRT, hcastRP, hpow2]
  rw [hpow1, hpow2] at hWrap
  rw [hpow2] at hCh
  linarith

theorem records_packedChildCallDesc [Fintype ι] [DecidableEq ι] {hq : 4095 ≤ q} {hH1 : 1 ≤ H}
    (hH : H ≤ Depth.kk q) {pub : PublicLevelData q} (hpub : pub.Valid hq)
    (ch : DescLevel q hq pub H hH1 (by omega))
    (W : PackCallWiresC q H ch.scrN Lr Lc Lin ι)
    (P : Bits (Fin Lr) → Bits (Fin Lc) → Bits (Fin Lin) → Round.FDesc (polyWalshFamC q) (H + 1))
    (cA : Bool → Fin (Round.hcL q H) → Bool)
    {Kc : Type} [Fintype Kc] [DecidableEq Kc]
    (E : Matrix (Bits ι) Kc ℂ)
    (hE : ∀ z k, E z k ≠ 0 →
      Prop21.GoodG W.labR (Fin.snoc W.labIn W.adj) W.gAdj z ∧
      (∀ s, z (W.scr s) = false) ∧ (∀ β, z (W.rParent β) = false)) :
    RecordsAre (W.packedChildCallDesc hH ch P cA).circ
      (Prop21.pendOne (Fin.snoc (Fin.append (Fin.append W.labR W.labC) W.labIn) W.adj) W.rParent
        (fun (x : Bits (Fin (Lr + Lc + (Lin + 1)))) => Parity.blockQ
          (packedParentMatAtC q hq pub hH1 hH ch.mat
            (P (Prop21.labR (Lin := Lin + 1) x) (Prop21.labC (Lin := Lin + 1) x)
              (Fin.init (Prop21.labIn (Lin := Lin + 1) x)))
            (cA (Prop21.labIn (Lin := Lin + 1) x (Fin.last Lin))))) * E)
      (Colour.blk W.qCh (fun z =>
        execOp (decUCC hq H
          (packedChildProgC hq P cA (z ∘ W.labR) (z ∘ W.labC) (z ∘ W.toSupC.labInCh)))
          (z W.chAdj) (z W.chEn)) * E)
      (1 : Matrix Kc Kc ℂ) (teleWeights (wLevHC q (H + 1) + Prop21.tauRec detScheduleBanks hq H)) := by
  have hPeq :
      Prop21.pendOne (Fin.snoc (Fin.append (Fin.append W.labR W.labC) W.labIn) W.adj) W.rParent
        (fun (x : Bits (Fin (Lr + Lc + (Lin + 1)))) => Parity.blockQ
          (packedParentMatAtC q hq pub hH1 hH ch.mat
            (P (Prop21.labR (Lin := Lin + 1) x) (Prop21.labC (Lin := Lin + 1) x)
              (Fin.init (Prop21.labIn (Lin := Lin + 1) x)))
            (cA (Prop21.labIn (Lin := Lin + 1) x (Fin.last Lin))))) =
      Prop21.pendOne W.toSupC.labX W.toSupC.rParent
        (fun x => Parity.blockQ (packParentMatC q hq pub hH1 hH (packedSlotGC hq hH ch.mat P cA) x)) := by
    rw [W.toSupC_labX_eq_snoc]; rfl
  rw [hPeq]
  unfold packedChildCallDesc
  refine W.toSupC.records_packedChildWrapDesc hq hH1 hH hpub
    (G := packedSlotGC hq hH ch.mat P cA)
    (hnc := ch.buildDesc_noCrossDep _ _ _ _ _)
    (tauCh := Prop21.tauRec detScheduleBanks hq H)
    (qCh := W.qCh) (hq_ext := W.qCh_ne_toSupC)
    (hA_ind := fun x x' hxx => ?_)
    (ChildExtra := fun z => ∀ s, z (W.chScrC s) = false)
    (hExtra_ind := fun x x' hxx => ?_)
    (hChild := fun X hX => ?_)
    (hE := fun z k hz => ?_)
  · have hInNe : ∀ k (d : PackCallDomC q H ch.scrN Lr Lc Lin),
        (∀ x, d ≠ .inl (.inr (.inr x))) → (∀ a, d ≠ .inr (.inr (.inl a))) →
        W.toSupC.labInCh k ≠ W.e d := fun k d h1 h2 => by
      rw [← W.toChildLevC_labIn]
      change W.e (domOfChildLevC (.inl (.inl (.inr (.inr k))))) ≠ W.e d
      refine W.ne_of ?_
      refine Fin.addCases (fun k1 => ?_) (fun k2 => ?_) k
      · simp only [domOfChildLevC, Fin.addCases_left]
        refine Fin.lastCases (by simpa using (h1 (.inr ())).symm)
          (fun k' => by simpa using (h1 (.inl k')).symm) k1
      · simp only [domOfChildLevC, Fin.addCases_right]; exact (h2 _).symm
    have hR : x ∘ W.labR = x' ∘ W.labR := funext fun _ => hxx _
      (fun _ => W.ne_of (by simp [domOfSupC])) (fun _ => W.ne_of (by simp [domOfSupC]))
      (fun _ => W.ne_of (by simp [domOfSupC])) (W.ne_of (by simp [domOfSupC]))
    have hC : x ∘ W.labC = x' ∘ W.labC := funext fun _ => hxx _
      (fun _ => W.ne_of (by simp [domOfSupC])) (fun _ => W.ne_of (by simp [domOfSupC]))
      (fun _ => W.ne_of (by simp [domOfSupC])) (W.ne_of (by simp [domOfSupC]))
    have hIn : x ∘ W.toSupC.labInCh = x' ∘ W.toSupC.labInCh := funext fun k => hxx _
      (fun _ h => hInNe k _ (by simp [domOfSupC]) (by simp [domOfSupC]) h.symm)
      (fun _ h => hInNe k _ (by simp [domOfSupC]) (by simp [domOfSupC]) h.symm)
      (fun _ h => hInNe k _ (by simp [domOfSupC]) (by simp [domOfSupC]) h.symm)
      (fun h => hInNe k _ (by simp [domOfSupC]) (by simp [domOfSupC]) h.symm)
    have hAdj : x W.chAdj = x' W.chAdj := hxx _
      (fun _ => W.ne_of (by simp [domOfSupC])) (fun _ => W.ne_of (by simp [domOfSupC]))
      (fun _ => W.ne_of (by simp [domOfSupC])) (W.ne_of (by simp [domOfSupC]))
    have hEn : x W.chEn = x' W.chEn := hxx _
      (fun _ => W.ne_of (by simp [domOfSupC])) (fun _ => W.ne_of (by simp [domOfSupC]))
      (fun _ => W.ne_of (by simp [domOfSupC])) (W.ne_of (by simp [domOfSupC]))
    rw [hR, hC, hIn, hAdj, hEn]
  · refine forall_congr' fun s => ?_
    rw [hxx _ (fun _ h => W.chScrC_ne_toSupC_scr s _ h.symm)
      (fun _ h => W.chScrC_ne_toSupC_scr s _ h.symm)
      (fun _ h => W.chScrC_ne_toSupC_scr s _ h.symm)
      (fun h => W.chScrC_ne_toSupC_scr s _ h.symm)]
  · have hRec := ch.buildDesc_records hpub Lr Lc (Lin + 1 + Prop21.addrExp q H)
      (packedChildProgC hq P cA) W.toChildLevC X (fun z k hz => by
        obtain ⟨hG, hyW, hScr⟩ := hX z k hz
        refine ⟨fun r y => ?_, ⟨hyW, hScr⟩⟩
        have hGr := hG r y
        rw [← W.toChildLevC_labIn] at hGr
        exact hGr)
    have hMat : (fun u (c : Fin (nTrHC q H)) (_ : Fin 3) =>
        Parity.blockQ (ch.mat (packedChildProgC hq P cA (Prop21.labR u) (Prop21.labC u)
          (Prop21.labIn u)) c)) =
      (fun u (c : Fin (nTrHC q H)) (_ : Fin 3) =>
        Parity.blockQ (packChildMatC q hq hH (packedSlotGC hq hH ch.mat P cA) c u)) := by
      funext u c _; rw [packChildMatC_packedSlotGC]
    rw [hMat, W.toChildLevC_lab, W.toChildLevC_labIn] at hRec
    exact hRec
  · obtain ⟨hg, hscr, hr⟩ := hE z k hz
    exact ⟨fun _ => hscr _, funext hr,
      fun r x => by rw [W.toSupC_labInP]; exact hg r x, fun _ => hscr _⟩

theorem callSpec_packedChildCallDesc [Fintype ι] [DecidableEq ι] {hq : 4095 ≤ q} {hH1 : 1 ≤ H}
    (hH : H ≤ Depth.kk q) {pub : PublicLevelData q} (hpub : pub.Valid hq)
    (ch : DescLevel q hq pub H hH1 (by omega))
    (W : PackCallWiresC q H ch.scrN Lr Lc Lin ι)
    (P : Bits (Fin Lr) → Bits (Fin Lc) → Bits (Fin Lin) → Round.FDesc (polyWalshFamC q) (H + 1))
    (cA : Bool → Fin (Round.hcL q H) → Bool)
    {ColAnc : Type}
    (Wcol : Prop21.ColWires ι (Round.hcL q H) (Round.jcL q H) (WW4C q H)
      (Prog.DW (Depth.bexp q) (Round.hcL q) (Round.jcL q) H) ColAnc)
    (hadj : Wcol.adj = W.adj) (hp : Wcol.p = W.p) (hr : Wcol.r ∘ Sum.inr = W.rIntra)
    (hqCh : Wcol.qCh = W.qCh) (hchAdj : Wcol.chAdj = W.chAdj) (hchEn : Wcol.chEn = W.chEn)
    {Kc : Type} [Fintype Kc] [DecidableEq Kc] :
    Prop21.CallSpec Wcol
      (fun z p r => decUCC hq H ((P (z ∘ W.labR) (z ∘ W.labC) (z ∘ W.labIn)).2
        (encBLC hq H p, encBLC hq H r)))
      cA
      (Prop21.pendOne (Fin.snoc (Fin.append (Fin.append W.labR W.labC) W.labIn) W.adj) W.rParent
        (fun (x : Bits (Fin (Lr + Lc + (Lin + 1)))) => Parity.blockQ
          (packedParentMatAtC q hq pub hH1 hH ch.mat
            (P (Prop21.labR (Lin := Lin + 1) x) (Prop21.labC (Lin := Lin + 1) x)
              (Fin.init (Prop21.labIn (Lin := Lin + 1) x)))
            (cA (Prop21.labIn (Lin := Lin + 1) x (Fin.last Lin))))))
      (fun z => Prop21.GoodG W.labR (Fin.snoc W.labIn W.adj) W.gAdj z ∧
        (∀ s, z (W.scr s) = false) ∧ (∀ β, z (W.rParent β) = false))
      (teleWeights (wLevHC q (H + 1) + Prop21.tauRec detScheduleBanks hq H))
      (W.packedChildCallDesc hH ch P cA).circ Kc where
  elem := W.packedChildCallDesc_elem hH ch P cA
  records X hX := by
    have hrec := W.records_packedChildCallDesc hH hpub ch P cA X hX
    have hOp : Colour.blk W.qCh (fun z =>
        execOp (decUCC hq H
          (packedChildProgC hq P cA (z ∘ W.labR) (z ∘ W.labC) (z ∘ W.toSupC.labInCh)))
          (z W.chAdj) (z W.chEn)) =
      Prop21.childSelOp Wcol
        (fun z p r => decUCC hq H ((P (z ∘ W.labR) (z ∘ W.labC) (z ∘ W.labIn)).2
          (encBLC hq H p, encBLC hq H r))) cA := by
      unfold Prop21.childSelOp
      rw [hqCh, hadj, hchAdj, hchEn]; congr 1; funext z; congr 2
      unfold packedChildProgC packedChildDescC; dsimp only
      have hinit : Fin.init (fun i => (z ∘ W.toSupC.labInCh) (Fin.castAdd (Prop21.addrExp q H) i)) =
          z ∘ W.labIn := funext fun i => by
        simp only [Fin.init, Function.comp_apply, PackSupWiresC.labInCh, Fin.append_left,
          toSupC_labInP, labInAdj, Fin.snoc_castSucc]
      have hlast : (z ∘ W.toSupC.labInCh) (Fin.castAdd (Prop21.addrExp q H) (Fin.last Lin)) =
          z W.adj := by
        simp only [Function.comp_apply, PackSupWiresC.labInCh, Fin.append_left,
          toSupC_labInP, labInAdj, Fin.snoc_last]
      have hyA : (fun i => (z ∘ W.toSupC.labInCh) (Fin.natAdd (Lin + 1) i)) =
          z ∘ Prop21.addrReg q H (Sum.elim Wcol.p (Wcol.r ∘ Sum.inr)) := funext fun i => by
        have haddrEq : W.addr = Sum.elim Wcol.p (Wcol.r ∘ Sum.inr) := by
          funext a; rcases a with v | v <;> simp [hp, p, hr, rIntra]
        simp [PackSupWiresC.labInCh, Fin.append_right, toSupC_addr, Prop21.addrReg, haddrEq]
      rw [hinit, hlast, hyA, Prop21.altToBits_symm_addrReg]
    rwa [hOp] at hrec

end PackCallWiresC

end PackedCallDesc

/-! ### Part 7.4: Computable height-1 (`descLevel_one`), height-`(H+1)` (`descLevel_succ`), and `descLevel_upto` -/

section HeightOneDesc

/-- Pure computable bijection splitting the `nTrHC q 1 = 2 ^ hcL q 0 * 2` height-1 triples into
`(τ, u) : Fin (2 ^ Round.hcL q 0) × Fin 2` (time slot and load/erase copy). -/
def eLeafTrC {q : ℕ} (hq : 4095 ≤ q) :
    Fin (nTrHC q 1) ≃ Fin (2 ^ Round.hcL q 0) × Fin 2 :=
  (finCongr (Prop21.nTrH_one_eq_mul_two hq)).trans finProdFinEquiv.symm

/-- Pure computable reindexing bijection between node-level flattened pending slots
`Fin (2 ^ hcL q 0) × Fin (3 * 2)` and level-level slots `Fin (nTrHC q 1) × Fin 3`. -/
def eLeafPendSlotC {q : ℕ} (hq : 4095 ≤ q) :
    Fin (2 ^ Round.hcL q 0) × Fin (3 * 2) ≃ Fin (nTrHC q 1) × Fin 3 where
  toFun p := ((eLeafTrC hq).symm (p.1, (finProdFinEquiv.symm p.2).2), (finProdFinEquiv.symm p.2).1)
  invFun x := ((eLeafTrC hq x.1).1, finProdFinEquiv (x.2, (eLeafTrC hq x.1).2))
  left_inv p := by rcases p with ⟨τ, k⟩; simp only [Equiv.apply_symm_apply, Prod.mk.eta]
  right_inv x := by rcases x with ⟨i, d⟩; simp only [Equiv.symm_apply_apply, Prod.mk.eta]

private lemma colAtSlot_eq_falseC (q h : ℕ) (τ : Fin (2 ^ Round.hcL q h)) (a : Bool) :
    Prop21.colAtSlot q h (if a then τ.rev else τ) false = Prop21.colAtSlot q h τ a := by
  unfold Prop21.colAtSlot Node.colAtG
  cases a
  · rfl
  · simp only [Bool.false_eq_true, ↓reduceIte]
    congr 1; ext; simp only [Fin.val_cast, Fin.val_rev, Prop21.length_colList_rev]

private lemma labR_initC {Lr Lc Lin : ℕ} (x : Bits (Fin (Lr + Lc + (Lin + 1)))) :
    Prop21.labR (Fin.init x) = Prop21.labR x :=
  funext fun i => congrArg x (by ext; simp [Fin.init])

private lemma labC_initC {Lr Lc Lin : ℕ} (x : Bits (Fin (Lr + Lc + (Lin + 1)))) :
    Prop21.labC (Fin.init x) = Prop21.labC x :=
  funext fun j => congrArg x (by ext; simp [Fin.init])

private lemma labIn_initC {Lr Lc Lin : ℕ} (x : Bits (Fin (Lr + Lc + (Lin + 1)))) :
    Prop21.labIn (Fin.init x) = Fin.init (Prop21.labIn x) :=
  funext fun k => congrArg x (by ext; simp [Fin.init])

private lemma labIn_lastC {Lr Lc Lin : ℕ} (x : Bits (Fin (Lr + Lc + (Lin + 1)))) :
    Prop21.labIn x (Fin.last Lin) = x (Fin.last (Lr + Lc + Lin)) :=
  congrArg x (by ext; simp [Fin.last])

/-- Pure computable pending phase-state matrix table at height 1 (reindexed along `wLevHC_one`). -/
def leafLevelMatComp {q : ℕ} (hq : 4095 ≤ q)
    (desc : Round.FDesc (polyWalshFamC q) 1) (i : Fin (nTrHC q 1)) :
    Matrix (Fin (wLevHC q 1)) (Fin (wLevHC q 1)) (ZMod 2) :=
  Matrix.reindex (finCongr (wLevHC_one q).symm) (finCongr (wLevHC_one q).symm)
    (leafMatComp hq desc (Prop21.colAtSlot q 0 (eLeafTrC hq i).1 false))

/-- Pure computable scratch wire count of the height-1 level. -/
def leafLevelScrNC (q Lr Lc Lin : ℕ) : ℕ :=
  nodeScrNC q 0 Lr Lc Lin (leafSlotScrNC q Lc)

lemma leafLevelScrNC_eq {q : ℕ} (hq : 4095 ≤ q) (Lr Lc Lin : ℕ) :
    leafLevelScrNC q Lr Lc Lin =
      Prop21.leafLevelScrN polyWalshCoherentSeedFamC hq Lr Lc Lin := by
  unfold leafLevelScrNC Prop21.leafLevelScrN
  rw [nodeScrNC_eq hq (Nat.zero_lt_succ _), leafSlotScrNC_eq_card hq Lc]

/-- Slot-indexed pending phase-state matrix table for height-1 `records_nodeAssembleDesc`. -/
def leafSlotQC {q : ℕ} (hq : 4095 ≤ q) {Lr Lc Lin : ℕ}
    (P : Bits (Fin Lr) → Bits (Fin Lc) → Bits (Fin Lin) → Round.FDesc (polyWalshFamC q) 1)
    (u : Bits (Fin (Lr + Lc + Lin))) (τ : Fin (2 ^ Round.hcL q 0)) (_d : Fin 3) (_v : Fin 2) :
    Matrix (Fin (wLeafC q + wLeafC q)) (Fin (wLeafC q + wLeafC q)) (ZMod 2) :=
  Parity.blockQ (leafMatComp hq (P (Prop21.labR u) (Prop21.labC u) (Prop21.labIn u))
    (Prop21.colAtSlot q 0 τ false))

private def leafNodeToLevDomC {q : ℕ} (hq : 4095 ≤ q) {Lr Lc Lin : ℕ} :
    NodeDomC q 0 Lr Lc Lin 2 (wLeafC q) (leafSlotScrNC q Lc) →
    LevDomC q 1 Lr Lc Lin (leafLevelScrNC q Lr Lc Lin)
  | .inl x => .inl x
  | .inr (.inl v) => .inr (.inl v)
  | .inr (.inr (.inl (τ, d, u, β))) =>
      .inr (.inr (.inl ((eLeafTrC hq).symm (τ, u), d, finCongr (by rw [wLevHC_one]) β)))
  | .inr (.inr (.inr s)) => .inr (.inr (.inr (eNodeScrC q 0 Lr Lc Lin (leafSlotScrNC q Lc) s)))

private lemma leafNodeToLevDomC_injective {q : ℕ} (hq : 4095 ≤ q) {Lr Lc Lin : ℕ} :
    Function.Injective (leafNodeToLevDomC hq (Lr := Lr) (Lc := Lc) (Lin := Lin)) := by
  intro a b h
  rcases a with x₁ | (v₁ | (⟨τ₁, d₁, u₁, β₁⟩ | s₁)) <;>
    rcases b with x₂ | (v₂ | (⟨τ₂, d₂, u₂, β₂⟩ | s₂)) <;>
    simp only [leafNodeToLevDomC, Sum.inl.injEq, Sum.inr.injEq, Prod.mk.injEq, reduceCtorEq] at h
  · rw [h]
  · rw [h]
  · obtain ⟨h1, rfl, h2⟩ := h
    have htu := (eLeafTrC hq).symm.injective h1
    have hβ : β₁ = β₂ := (finCongr (by rw [wLevHC_one])).injective h2
    rcases Prod.mk.inj htu with ⟨rfl, rfl⟩
    rw [hβ]
  · rw [(eNodeScrC q 0 Lr Lc Lin (leafSlotScrNC q Lc)).injective h]

/-- Computable embedding of a height-1 `LevWiresC` into `NodeWiresC`. -/
def leafNodeWiresOfLevC {q : ℕ} (hq : 4095 ≤ q) {Lr Lc Lin : ℕ} {ι : Type}
    (W : LevWiresC q 1 Lr Lc Lin (leafLevelScrNC q Lr Lc Lin) ι) :
    NodeWiresC q 0 Lr Lc Lin 2 (wLeafC q) (leafSlotScrNC q Lc) ι where
  e := W.e ∘ leafNodeToLevDomC hq
  inj := W.inj.comp (leafNodeToLevDomC_injective hq)

private lemma leafNodeWiresOfLevC_good {q : ℕ} (hq : 4095 ≤ q) {Lr Lc Lin : ℕ} {ι : Type}
    (W : LevWiresC q 1 Lr Lc Lin (leafLevelScrNC q Lr Lc Lin) ι) {z : Bits ι} (hW : W.Good z) :
    (leafNodeWiresOfLevC hq W).Good z :=
  ⟨hW.1, fun τ d u β => hW.2.1 ((eLeafTrC hq).symm (τ, u)) d (finCongr (by rw [wLevHC_one]) β),
    fun s => hW.2.2 (eNodeScrC q 0 Lr Lc Lin (leafSlotScrNC q Lc) s)⟩

private lemma nodeWiresC_labAdj_injective {q h Lr Lc Lin Kper wP scrCall : ℕ} {ι : Type}
    (NW : NodeWiresC q h Lr Lc Lin Kper wP scrCall ι) : Function.Injective NW.labAdj := by
  have hlab_inj : Function.Injective NW.lab := by
    intro a b
    refine Fin.addCases (m := Lr + Lc) (n := Lin) (fun a1 => ?_) (fun ka => ?_) a <;>
      refine Fin.addCases (m := Lr + Lc) (n := Lin) (fun b1 => ?_) (fun kb => ?_) b
    · refine Fin.addCases (m := Lr) (n := Lc) (fun ia => ?_) (fun ja => ?_) a1 <;>
        refine Fin.addCases (m := Lr) (n := Lc) (fun ib => ?_) (fun jb => ?_) b1 <;>
        intro hab <;> simp only [NodeWiresC.lab, Fin.append_left, Fin.append_right] at hab
      · have := NW.inj hab; simp_all [NodeWiresC.labR]
      · exact absurd hab (NW.ne_of (by simp))
      · exact absurd hab (NW.ne_of (by simp))
      · have := NW.inj hab; simp_all [NodeWiresC.labC]
    · refine Fin.addCases (m := Lr) (n := Lc) (fun _ => ?_) (fun _ => ?_) a1 <;>
        intro hab <;> simp only [NodeWiresC.lab, Fin.append_left, Fin.append_right] at hab <;>
        exact absurd hab (NW.ne_of (by simp))
    · refine Fin.addCases (m := Lr) (n := Lc) (fun _ => ?_) (fun _ => ?_) b1 <;>
        intro hab <;> simp only [NodeWiresC.lab, Fin.append_left, Fin.append_right] at hab <;>
        exact absurd hab (NW.ne_of (by simp))
    · intro hab; simp only [NodeWiresC.lab, Fin.append_right] at hab
      have := NW.inj hab; simp_all [NodeWiresC.labIn]
  intro a b
  refine Fin.lastCases ?_ (fun a' => ?_) a <;> refine Fin.lastCases ?_ (fun b' => ?_) b <;>
    intro hab <;> simp only [NodeWiresC.labAdj, Fin.snoc_last, Fin.snoc_castSucc] at hab
  · rfl
  · obtain ⟨x, hx⟩ := NW.lab_mem_inl b'; rw [hx] at hab; exact absurd hab (NW.ne_of (by simp))
  · obtain ⟨x, hx⟩ := NW.lab_mem_inl a'; rw [hx] at hab; exact absurd hab (NW.ne_of (by simp))
  · exact congrArg Fin.castSucc (hlab_inj hab)

/-- Computable extraction of `LeafCallWiresC` for slot `(τ, d)` from a height-1 `NodeWiresC`. -/
def leafCallWiresOfNodeC {q : ℕ} (hq : 4095 ≤ q) {Lr Lc Lin : ℕ} {ι : Type}
    (NW : NodeWiresC q 0 Lr Lc Lin 2 (wLeafC q) (leafSlotScrNC q Lc) ι)
    (τ : Fin (2 ^ Round.hcL q 0)) (d : Fin 3) :
    LeafCallWiresC q hq Lr Lc Lin NW.colWiresC where
  labAdj := NW.labAdj
  gAdj := NW.gAdj
  res0 := NW.res τ d 0
  res1 := NW.res τ d 1
  scr := fun s => NW.callScr (eLeafSlotScrC q Lc s)
  labAdj_last := by simp only [NodeWiresC.labAdj, Fin.snoc_last]; rfl
  labAdj_inj := nodeWiresC_labAdj_injective NW
  gAdj_inj := fun _ _ h => by have := NW.inj h; simpa using this
  res0_inj := fun _ _ h => (NW.res_injective _ _ _ _ _ _ _ _ h).2.2.2
  res1_inj := fun _ _ h => (NW.res_injective _ _ _ _ _ _ _ _ h).2.2.2
  scr_inj := fun _ _ h => (eLeafSlotScrC q Lc).injective (by have := NW.inj h; simpa using this)
  labAdj_ne_nod := fun i v => by
    obtain ⟨x, hx⟩ := NW.labAdj_mem_inl i; rw [hx]
    rcases v with w | c <;> exact NW.ne_of (by simp)
  labAdj_ne_anc := fun i _ => by
    obtain ⟨x, hx⟩ := NW.labAdj_mem_inl i; rw [hx]; exact NW.ne_of (by simp)
  gAdj_ne_e := fun _ x => by
    rcases x with (((s | i) | (w | c)) | a)
    · exact NW.ne_of (by simp)
    · fin_cases i <;> exact NW.ne_of (by simp)
    · exact NW.ne_of (by simp)
    · exact NW.ne_of (by simp)
    · exact NW.ne_of (by simp)
  res0_ne_e := fun _ x => by
    rcases x with (((s | i) | (w | c)) | a)
    · exact NW.ne_of (by simp)
    · fin_cases i <;> exact NW.ne_of (by simp)
    · exact NW.ne_of (by simp)
    · exact NW.ne_of (by simp)
    · exact NW.ne_of (by simp)
  res1_ne_e := fun _ x => by
    rcases x with (((s | i) | (w | c)) | a)
    · exact NW.ne_of (by simp)
    · fin_cases i <;> exact NW.ne_of (by simp)
    · exact NW.ne_of (by simp)
    · exact NW.ne_of (by simp)
    · exact NW.ne_of (by simp)
  scr_ne_e := fun _ x => by
    rcases x with (((s | i) | (w | c)) | a)
    · exact NW.ne_of (by simp)
    · fin_cases i <;> exact NW.ne_of (by simp)
    · exact NW.ne_of (by simp)
    · exact NW.ne_of (by simp)
    · exact NW.ne_of (by simp)
  labAdj_ne_gAdj := fun i _ => by
    obtain ⟨x, hx⟩ := NW.labAdj_mem_inl i; rw [hx]; exact NW.ne_of (by simp)
  labAdj_ne_res0 := fun i k => NW.labAdj_ne_res i τ d 0 k
  labAdj_ne_res1 := fun i k => NW.labAdj_ne_res i τ d 1 k
  labAdj_ne_scr := fun i _ => by
    obtain ⟨x, hx⟩ := NW.labAdj_mem_inl i; rw [hx]; exact NW.ne_of (by simp)
  gAdj_ne_res0 := fun _ _ => NW.ne_of (by simp)
  gAdj_ne_res1 := fun _ _ => NW.ne_of (by simp)
  gAdj_ne_scr := fun _ _ => NW.ne_of (by simp)
  res0_ne_res1 := fun _ _ h => absurd (NW.res_injective _ _ _ _ _ _ _ _ h).2.2.1 (by decide)
  res0_ne_scr := fun _ _ => NW.ne_of (by simp)
  res1_ne_scr := fun _ _ => NW.ne_of (by simp)

private lemma labR_comp_nodeC_labAdj {q h Lr Lc Lin Kper wP scrCall : ℕ} {ι : Type}
    (NW : NodeWiresC q h Lr Lc Lin Kper wP scrCall ι) (z : Bits ι) :
    Prop21.labR (Lr := Lr) (Lc := Lc) (Lin := Lin + 1) (z ∘ NW.labAdj) = z ∘ NW.labR := by
  rw [NW.labAdj_eq_append]; funext i; simp [Prop21.labR, Fin.append_left]

private lemma labC_comp_nodeC_labAdj {q h Lr Lc Lin Kper wP scrCall : ℕ} {ι : Type}
    (NW : NodeWiresC q h Lr Lc Lin Kper wP scrCall ι) (z : Bits ι) :
    Prop21.labC (Lr := Lr) (Lc := Lc) (Lin := Lin + 1) (z ∘ NW.labAdj) = z ∘ NW.labC := by
  rw [NW.labAdj_eq_append]; funext j; simp [Prop21.labC, Fin.append_left, Fin.append_right]

private lemma labIn_comp_nodeC_labAdj {q h Lr Lc Lin Kper wP scrCall : ℕ} {ι : Type}
    (NW : NodeWiresC q h Lr Lc Lin Kper wP scrCall ι) (z : Bits ι) :
    Prop21.labIn (Lr := Lr) (Lc := Lc) (Lin := Lin + 1) (z ∘ NW.labAdj) =
      z ∘ Fin.snoc NW.labIn NW.adj := by
  rw [NW.labAdj_eq_append]; funext k; simp [Prop21.labIn, Fin.append_right]

private lemma leafChildUC_ofNode {q : ℕ} (hq : 4095 ≤ q) {Lr Lc Lin : ℕ} {ι : Type}
    (NW : NodeWiresC q 0 Lr Lc Lin 2 (wLeafC q) (leafSlotScrNC q Lc) ι)
    (P : Bits (Fin Lr) → Bits (Fin Lc) → Bits (Fin Lin) → Round.FDesc (polyWalshFamC q) 1)
    (τ : Fin (2 ^ Round.hcL q 0)) (d : Fin 3) :
    (leafCallWiresOfNodeC hq NW τ d).leafChildUC P = nodeChildUC hq P NW := by
  funext z p r
  unfold LeafCallWiresC.leafChildUC nodeChildUC
  have hlab : (leafCallWiresOfNodeC hq NW τ d).labAdj = NW.labAdj := rfl
  have hR : Prop21.labR (Lr := Lr) (Lc := Lc) (Lin := Lin + 1)
      (z ∘ (leafCallWiresOfNodeC hq NW τ d).labAdj) = z ∘ NW.labR := by
    rw [hlab]; exact labR_comp_nodeC_labAdj NW z
  have hC : Prop21.labC (Lr := Lr) (Lc := Lc) (Lin := Lin + 1)
      (z ∘ (leafCallWiresOfNodeC hq NW τ d).labAdj) = z ∘ NW.labC := by
    rw [hlab]; exact labC_comp_nodeC_labAdj NW z
  have hIn : Fin.init (Prop21.labIn (Lr := Lr) (Lc := Lc) (Lin := Lin + 1)
      (z ∘ (leafCallWiresOfNodeC hq NW τ d).labAdj)) = z ∘ NW.labIn := by
    rw [hlab, labIn_comp_nodeC_labAdj NW z]; funext k; simp [Fin.init]
  rw [hR, hC, hIn]

private lemma leafSlotPendC_ofNode {q : ℕ} (hq : 4095 ≤ q) {Lr Lc Lin : ℕ} {ι : Type}
    [Fintype ι] [DecidableEq ι]
    (NW : NodeWiresC q 0 Lr Lc Lin 2 (wLeafC q) (leafSlotScrNC q Lc) ι)
    (P : Bits (Fin Lr) → Bits (Fin Lc) → Bits (Fin Lin) → Round.FDesc (polyWalshFamC q) 1)
    (τ : Fin (2 ^ Round.hcL q 0)) (d : Fin 3) :
    (leafCallWiresOfNodeC hq NW τ d).leafSlotPendC P (Prop21.colAtSlot q 0 τ) =
      slotPendC NW (leafSlotQC hq P) τ d := by
  have hfin2 : List.finRange 2 = [0, 1] := by decide
  have hQ : ∀ (v : Fin 2),
      lkQC (leafTableC hq P (Prop21.colAtSlot q 0 τ)) =
        fun x : Bits (Fin (Lr + Lc + (Lin + 1))) =>
          leafSlotQC hq P (Fin.init x)
            (if x (Fin.last (Lr + Lc + Lin)) then τ.rev else τ) d v := by
    intro v; funext x
    rw [lkQC_leafTableC_eq_blockQ]
    unfold leafSlotQC
    rw [labR_initC (Lr := Lr) (Lc := Lc) (Lin := Lin) x,
      labC_initC (Lr := Lr) (Lc := Lc) (Lin := Lin) x,
      labIn_initC (Lr := Lr) (Lc := Lc) (Lin := Lin) x,
      ← labIn_lastC (Lr := Lr) (Lc := Lc) (Lin := Lin) x,
      colAtSlot_eq_falseC]
  unfold slotPendC LeafCallWiresC.leafSlotPendC
  rw [hfin2]
  simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, Matrix.mul_one]
  exact congrArg₂ (· * ·)
    (congrArg (Prop21.pendOne NW.labAdj (NW.res τ d 0)) (hQ 0))
    (congrArg (Prop21.pendOne NW.labAdj (NW.res τ d 1)) (hQ 1))

private lemma leafSlotCallDesc_ofNode_spec {q : ℕ} (hq : 4095 ≤ q) {Lr Lc Lin : ℕ} {ι : Type}
    [Fintype ι] [DecidableEq ι]
    (NW : NodeWiresC q 0 Lr Lc Lin 2 (wLeafC q) (leafSlotScrNC q Lc) ι)
    (P : Bits (Fin Lr) → Bits (Fin Lc) → Bits (Fin Lin) → Round.FDesc (polyWalshFamC q) 1)
    (τ : Fin (2 ^ Round.hcL q 0)) (d : Fin 3)
    {Kc : Type*} [Fintype Kc] [DecidableEq Kc] :
    Prop21.CallSpec (NW.colWiresC.toColWires (wnCardC_eq_WW4C q 0)) (nodeChildUC hq P NW)
      (Prop21.colAtSlot q 0 τ) (slotPendC NW (leafSlotQC hq P) τ d) (SlotAdmC NW τ d)
      (teleWeights (wLeafC q + wLeafC q))
      ((leafCallWiresOfNodeC hq NW τ d).leafSlotCallDesc P (Prop21.colAtSlot q 0 τ)).circ Kc := by
  have hspec := (leafCallWiresOfNodeC hq NW τ d).leafSlotCallDesc_spec (wnCardC_eq_WW4C q 0)
    P (Prop21.colAtSlot q 0 τ) (Kc := Kc)
  rw [leafChildUC_ofNode hq NW P τ d, leafSlotPendC_ofNode hq NW P τ d] at hspec
  refine ⟨hspec.1, fun X hX => hspec.2 X fun z k hzk => ?_⟩
  obtain ⟨hg, hscr, hres⟩ := hX z k hzk
  refine ⟨fun r a => ?_, fun j => hres 0 j, fun j => hres 1 j, fun s => hscr _⟩
  change z (NW.gAdj (r, a)) = decide (Prop21.labR (Lr := Lr) (Lc := Lc) (Lin := Lin + 1)
    (z ∘ NW.labAdj) = r ∧ Prop21.labIn (Lr := Lr) (Lc := Lc) (Lin := Lin + 1) (z ∘ NW.labAdj) = a)
  rw [labR_comp_nodeC_labAdj NW z, labIn_comp_nodeC_labAdj NW z]
  exact hg r a

private lemma pendOne_finCongr {ι : Type} [Fintype ι] [DecidableEq ι] {L n₁ n₂ : ℕ}
    (hn : n₁ = n₂) (lab : Fin L → ι) (r : Fin (n₂ + n₂) → ι)
    (M : Bits (Fin L) → Matrix (Fin n₁) (Fin n₁) (ZMod 2)) :
    Prop21.pendOne lab (fun β => r (finCongr (by rw [hn]) β)) (fun x => Parity.blockQ (M x)) =
    Prop21.pendOne lab r (fun x => Parity.blockQ
      (Matrix.reindex (finCongr hn) (finCongr hn) (M x))) := by
  subst hn; rfl

private lemma pendAll_leafNodeWiresOfLevC {q : ℕ} (hq : 4095 ≤ q) {Lr Lc Lin : ℕ} {ι : Type}
    [Fintype ι] [DecidableEq ι]
    (W : LevWiresC q 1 Lr Lc Lin (leafLevelScrNC q Lr Lc Lin) ι)
    (P : Bits (Fin Lr) → Bits (Fin Lc) → Bits (Fin Lin) → Round.FDesc (polyWalshFamC q) 1) :
    Prop21.pendAll (leafNodeWiresOfLevC hq W).lab (leafNodeWiresOfLevC hq W).resFlat
      (fun u τ k => leafSlotQC hq P u τ
        (finProdFinEquiv.symm k).1 (finProdFinEquiv.symm k).2) =
    Prop21.pendAll W.lab W.res (fun u i _ =>
      Parity.blockQ (leafLevelMatComp hq (P (Prop21.labR u) (Prop21.labC u) (Prop21.labIn u)) i)) := by
  have hre := Prop21.pendAll_reindex W.lab W.res W.res_injective W.lab_ne_res (eLeafPendSlotC hq)
    (fun u i _ => Parity.blockQ (leafLevelMatComp hq
      (P (Prop21.labR u) (Prop21.labC u) (Prop21.labIn u)) i))
  rw [← hre]
  unfold Prop21.pendAll
  refine congrArg List.prod (List.map_congr_left fun p _ => ?_)
  have hfst : (eLeafTrC hq (eLeafPendSlotC hq p).1).1 = p.1 := by
    have h1 : (eLeafPendSlotC hq p).1 = (eLeafTrC hq).symm (p.1, (finProdFinEquiv.symm p.2).2) := rfl
    rw [h1, Equiv.apply_symm_apply]
  have hres_p : (leafNodeWiresOfLevC hq W).resFlat p.1 p.2 =
      fun β => W.res (eLeafPendSlotC hq p).1 (eLeafPendSlotC hq p).2
        (finCongr (by rw [(wLevHC_one q).symm]) β) := rfl
  have hlab_p : (leafNodeWiresOfLevC hq W).lab = W.lab := rfl
  have hM : (fun u => Parity.blockQ (leafLevelMatComp hq
      (P (Prop21.labR u) (Prop21.labC u) (Prop21.labIn u)) (eLeafPendSlotC hq p).1)) =
      (fun u => Parity.blockQ (Matrix.reindex (finCongr (wLevHC_one q).symm)
        (finCongr (wLevHC_one q).symm)
        (leafMatComp hq (P (Prop21.labR u) (Prop21.labC u) (Prop21.labIn u))
          (Prop21.colAtSlot q 0 p.1 false)))) := by
    funext u; unfold leafLevelMatComp; rw [hfst]
  rw [hlab_p, hres_p, hM]
  unfold leafSlotQC
  exact pendOne_finCongr (wLevHC_one q).symm W.lab
    (W.res (eLeafPendSlotC hq p).1 (eLeafPendSlotC hq p).2)
    (fun u => leafMatComp hq (P (Prop21.labR u) (Prop21.labC u) (Prop21.labIn u))
      (Prop21.colAtSlot q 0 p.1 false))

/-- **Pure computable `CircuitDesc` for the height-1 reduced-address leaf level**. -/
def leafLevelBuildDesc (q : ℕ) (hq : 4095 ≤ q) {Lr Lc Lin : ℕ}
    (P : Bits (Fin Lr) → Bits (Fin Lc) → Bits (Fin Lin) → Round.FDesc (polyWalshFamC q) 1)
    {ι : Type} [DecidableEq ι]
    (W : LevWiresC q 1 Lr Lc Lin (leafLevelScrNC q Lr Lc Lin) ι) : CircuitDesc ι :=
  let NW := leafNodeWiresOfLevC hq W
  nodeAssembleDesc q hq 0 (Nat.zero_lt_succ _) NW P fun τ d =>
    (leafCallWiresOfNodeC hq NW τ d).leafSlotCallDesc P (Prop21.colAtSlot q 0 τ)

lemma leafLevelBuildDesc_noCrossDep (q : ℕ) (hq : 4095 ≤ q) {Lr Lc Lin : ℕ}
    (P : Bits (Fin Lr) → Bits (Fin Lc) → Bits (Fin Lin) → Round.FDesc (polyWalshFamC q) 1)
    {ι : Type} [DecidableEq ι]
    (W : LevWiresC q 1 Lr Lc Lin (leafLevelScrNC q Lr Lc Lin) ι) :
    (leafLevelBuildDesc q hq P W).NoCrossDep :=
  nodeAssembleDesc_noCrossDep q hq 0 (Nat.zero_lt_succ _) _ P fun _ _ =>
    LeafCallWiresC.leafSlotCallDesc_noCrossDep _ P _

theorem leafLevelBuildDesc_elem (q : ℕ) (hq : 4095 ≤ q) {Lr Lc Lin : ℕ}
    (P : Bits (Fin Lr) → Bits (Fin Lc) → Bits (Fin Lin) → Round.FDesc (polyWalshFamC q) 1)
    {ι : Type} [Fintype ι] [DecidableEq ι]
    (W : LevWiresC q 1 Lr Lc Lin (leafLevelScrNC q Lr Lc Lin) ι) :
    (leafLevelBuildDesc q hq P W).circ.Elem :=
  nodeAssembleDesc_elem (leafNodeWiresOfLevC hq W) P
    (fun _ _ => LeafCallWiresC.leafSlotCallDesc_noCrossDep _ P _)
    (fun τ d => ((leafCallWiresOfNodeC hq (leafNodeWiresOfLevC hq W) τ d).counts_leafSlotCallDesc P _).1)

private theorem leafLevelBuildDesc_bounds (q : ℕ) (hq : 4095 ≤ q) {Lr Lc Lin : ℕ}
    (P : Bits (Fin Lr) → Bits (Fin Lc) → Bits (Fin Lin) → Round.FDesc (polyWalshFamC q) 1)
    {ι : Type} [Fintype ι] [DecidableEq ι]
    (W : LevWiresC q 1 Lr Lc Lin (leafLevelScrNC q Lr Lc Lin) ι) :
    Prop21.LevelBounds (Prop21.leafLevelCost polyWalshCoherentSeedFamC hq) Lr Lc Lin
      (leafLevelScrNC q Lr Lc Lin) (leafLevelBuildDesc q hq P W).circ := by
  unfold leafLevelBuildDesc leafLevelScrNC Prop21.LevelBounds
  have hCallSpec : ∀ (τ : Fin (2 ^ Round.hcL q 0)) (d : Fin 3),
      ((leafCallWiresOfNodeC hq (leafNodeWiresOfLevC hq W) τ d).leafSlotCallDesc P
        (Prop21.colAtSlot q 0 τ)).circ.Elem ∧
      ((leafCallWiresOfNodeC hq (leafNodeWiresOfLevC hq W) τ d).leafSlotCallDesc P
        (Prop21.colAtSlot q 0 τ)).circ.tofCount ≤
          (12 * Prop21.wLeaf hq + Prop21.leafInterpG q + 4) + (8 * Prop21.wLeaf hq + 12) * 2 ^ Lc ∧
      (((leafCallWiresOfNodeC hq (leafNodeWiresOfLevC hq W) τ d).leafSlotCallDesc P
        (Prop21.colAtSlot q 0 τ)).circ.opCount : ℝ) ≤
        ((108 * Prop21.wLeaf hq + 3 * Prop21.leafInterpG q + 6 : ℕ) : ℝ) +
          ((834 * (2 * Prop21.wLeaf hq + 1) : ℕ) : ℝ) * (2 : ℝ) ^ Lc +
          ((1152 * (2 * Prop21.wLeaf hq + 1) : ℕ) : ℝ) *
            (((2 : ℝ) ^ Lr * (2 : ℝ) ^ Lc) / Real.logb 2 (2 + (2 : ℝ) ^ Lc) * (2 : ℝ) ^ Lin) :=
    fun τ d => (leafCallWiresOfNodeC hq (leafNodeWiresOfLevC hq W) τ d).counts_leafSlotCallDesc P _
  obtain ⟨hElemN, hscrN, htofN, hopN⟩ := counts_nodeAssembleDesc (hq := hq) (hh := Nat.zero_lt_succ _)
    (leafNodeWiresOfLevC hq W) P
    (fun _ _ => LeafCallWiresC.leafSlotCallDesc_noCrossDep _ P _)
    (fun τ d => (hCallSpec τ d).1)
    (fun τ d => (hCallSpec τ d).2.1)
    (fun τ d => (hCallSpec τ d).2.2)
  clear hElemN hCallSpec
  dsimp only
  generalize nodeScrNC q 0 Lr Lc Lin (leafSlotScrNC q Lc) = S_val at hscrN ⊢
  generalize (nodeAssembleDesc q hq 0 (Nat.zero_lt_succ _) (leafNodeWiresOfLevC hq W) P
    fun τ d => (leafCallWiresOfNodeC hq (leafNodeWiresOfLevC hq W) τ d).leafSlotCallDesc P
      (Prop21.colAtSlot q 0 τ)).circ.tofCount = T_val at htofN ⊢
  generalize (nodeAssembleDesc q hq 0 (Nat.zero_lt_succ _) (leafNodeWiresOfLevC hq W) P
    fun τ d => (leafCallWiresOfNodeC hq (leafNodeWiresOfLevC hq W) τ d).leafSlotCallDesc P
      (Prop21.colAtSlot q 0 τ)).circ.opCount = G_val at hopN ⊢
  rw [wLeafC_eq_wLeaf hq] at htofN hopN
  have hsK_pos : 1 ≤ 2 ^ Round.hcL q 0 := Nat.one_le_two_pow
  refine ⟨?_, ?_, ?_⟩
  · clear htofN hopN
    have hscrCall : leafSlotScrNC q Lc ≤
        (4 + Round.KL q + Micro.tL (Depth.bexp q) (Round.gridExp q) (Round.KL q) + 5 * Prop21.wLeaf hq) +
          (2 * Prop21.wLeaf hq + 2) * 2 ^ Lc := by
      rw [leafSlotScrNC_eq_card hq Lc]; exact Prop21.card_LeafSlotScr_le hq Lc
    have hcoeff : 2 * Prop21.wLeaf hq + 2 + ((polyWalshCoherentSeedFamC.fam q).r 0 + 2) ≤
        4 * (Prop21.leafLevelCost polyWalshCoherentSeedFamC hq).readTot := by
      dsimp only [Prop21.leafLevelCost]
      have h1 : 2 * Prop21.wLeaf hq + 1 ≤ 2 ^ Round.hcL q 0 * (2 * Prop21.wLeaf hq + 1) :=
        Nat.le_mul_of_pos_left _ hsK_pos
      have h2 : 21 * 2 ^ Round.hcL q 0 * (2 * Prop21.wLeaf hq + 1) =
          21 * (2 ^ Round.hcL q 0 * (2 * Prop21.wLeaf hq + 1)) := by ring
      omega
    have hLc : (2 * Prop21.wLeaf hq + 2) * 2 ^ Lc +
        ((polyWalshCoherentSeedFamC.fam q).r 0 + 2) * 2 ^ Lc ≤
        4 * (Prop21.leafLevelCost polyWalshCoherentSeedFamC hq).readTot * 2 ^ Lc := by
      have hsum : (2 * Prop21.wLeaf hq + 2) * 2 ^ Lc +
          ((polyWalshCoherentSeedFamC.fam q).r 0 + 2) * 2 ^ Lc =
          (2 * Prop21.wLeaf hq + 2 + ((polyWalshCoherentSeedFamC.fam q).r 0 + 2)) * 2 ^ Lc := by ring
      rw [hsum]; exact Nat.mul_le_mul_right _ hcoeff
    have hW_eq : (Prop21.leafLevelCost polyWalshCoherentSeedFamC hq).W_loc =
        Round.KL q + Micro.tL (Depth.bexp q) (Round.gridExp q) (Round.KL q) + 5 * Prop21.wLeaf hq +
        2 * Fintype.card (Prog.WN (Round.hcL q 0) (Round.jcL q 0)
          (Round.WW4 (Round.gridExp q) (Round.hcL q) (Round.jcL q) 0)) +
        4 * Round.hcL q 0 + 2 * polyWalshCoherentSeedFamC.C_seed * (q + 1) ^ 4 + 59 := rfl
    have hI_eq : (Prop21.leafLevelCost polyWalshCoherentSeedFamC hq).indOps = 1 := rfl
    rw [hW_eq, hI_eq]; omega
  · clear hscrN hopN
    have hT_exp :
        3 * 2 ^ Round.hcL q 0 *
          ((12 * Prop21.wLeaf hq + Prop21.leafInterpG q + 4) + (8 * Prop21.wLeaf hq + 12) * 2 ^ Lc) +
        2 ^ Round.hcL q 0 * (50 * Round.hcL q 0 + 6 * Round.jcL q 0 +
          16 * Fintype.card (Prog.WN (Round.hcL q 0) (Round.jcL q 0)
            (Round.WW4 (Round.gridExp q) (Round.hcL q) (Round.jcL q) 0)) + 350) +
        6 * 2 ^ Round.hcL q 0 * 2 * Prop21.wLeaf hq +
        2 * polyWalshCoherentSeedFamC.C_seed * (q + 1) ^ 4 + 28 +
        2 * (2 ^ Lr * 2 ^ Lin) +
        4 * ((polyWalshCoherentSeedFamC.fam q).r 0 + 2) * 2 ^ Lc =
        (Prop21.leafLevelCost polyWalshCoherentSeedFamC hq).T_loc + 2 * (2 ^ Lr * 2 ^ Lin) +
          (3 * 2 ^ Round.hcL q 0 * (8 * Prop21.wLeaf hq + 12) +
            4 * ((polyWalshCoherentSeedFamC.fam q).r 0 + 2)) * 2 ^ Lc := by
      dsimp only [Prop21.leafLevelCost]; ring
    have hLc : (3 * 2 ^ Round.hcL q 0 * (8 * Prop21.wLeaf hq + 12) +
        4 * ((polyWalshCoherentSeedFamC.fam q).r 0 + 2)) * 2 ^ Lc ≤
        4 * (Prop21.leafLevelCost polyWalshCoherentSeedFamC hq).readTot * 2 ^ Lc := by
      refine Nat.mul_le_mul_right _ ?_
      dsimp only [Prop21.leafLevelCost]
      have h1 : 3 * 2 ^ Round.hcL q 0 * (8 * Prop21.wLeaf hq + 12) =
          24 * (2 ^ Round.hcL q 0 * Prop21.wLeaf hq) + 36 * 2 ^ Round.hcL q 0 := by ring
      have h2 : 4 * (21 * 2 ^ Round.hcL q 0 * (2 * Prop21.wLeaf hq + 1) +
            2 * ((polyWalshCoherentSeedFamC.fam q).r 0 + 2)) =
          168 * (2 ^ Round.hcL q 0 * Prop21.wLeaf hq) + 84 * 2 ^ Round.hcL q 0 +
            8 * ((polyWalshCoherentSeedFamC.fam q).r 0 + 2) := by ring
      omega
    have hI : 2 * (2 ^ Lr * 2 ^ Lin) ≤
        8 * (Prop21.leafLevelCost polyWalshCoherentSeedFamC hq).indOps * (2 ^ Lr * 2 ^ Lin) := by
      dsimp only [Prop21.leafLevelCost]; omega
    rw [hT_exp] at htofN; omega
  · clear hscrN htofN
    set X : ℝ := ((2 : ℝ) ^ Lr * (2 : ℝ) ^ Lc) / Real.logb 2 (2 + (2 : ℝ) ^ Lc) * (2 : ℝ) ^ Lin
    set C : ℝ := (2 : ℝ) ^ Lc
    set I : ℝ := (2 : ℝ) ^ Lr * (2 : ℝ) ^ Lin
    set sK : ℝ := (2 ^ Round.hcL q 0 : ℝ)
    set wK : ℝ := (Prop21.wLeaf hq : ℝ)
    have hC_nn : 0 ≤ C := by positivity
    have hI_nn : 0 ≤ I := by positivity
    have hsK_nn : 0 ≤ sK := by positivity
    have hwK_nn : 0 ≤ wK := Nat.cast_nonneg _
    have hG_cast : ((Prop21.leafLevelCost polyWalshCoherentSeedFamC hq).G_loc : ℝ) =
        3 * sK * ((108 * Prop21.wLeaf hq + 3 * Prop21.leafInterpG q + 6 : ℕ) : ℝ) +
        sK * (272 * (Round.hcL q 0 : ℝ) + 24 * (Round.jcL q 0 : ℝ) +
          48 * (Fintype.card (Prog.WN (Round.hcL q 0) (Round.jcL q 0)
            (Round.WW4 (Round.gridExp q) (Round.hcL q) (Round.jcL q) 0)) : ℝ) + 1519) +
        18 * sK * (2 : ℝ) * wK +
        2 * (polyWalshCoherentSeedFamC.C_seed : ℝ) * ((q : ℝ) + 1) ^ 4 + 88 := by
      dsimp only [Prop21.leafLevelCost, sK, wK]; push_cast; ring
    have hI_cast : 32 * ((Prop21.leafLevelCost polyWalshCoherentSeedFamC hq).indOps : ℝ) * I =
        32 * I := by
      dsimp only [Prop21.leafLevelCost]; push_cast; ring
    have hRT_le : 3 * sK * ((834 * (2 * Prop21.wLeaf hq + 1) : ℕ) : ℝ) * C +
        120 * (2 * ((polyWalshCoherentSeedFamC.fam q).r 0 + 2 : ℕ) : ℝ) * C ≤
        120 * ((Prop21.leafLevelCost polyWalshCoherentSeedFamC hq).readTot : ℝ) * C := by
      have hdiff : 120 * ((Prop21.leafLevelCost polyWalshCoherentSeedFamC hq).readTot : ℝ) -
          (3 * sK * ((834 * (2 * Prop21.wLeaf hq + 1) : ℕ) : ℝ) +
            120 * (2 * ((polyWalshCoherentSeedFamC.fam q).r 0 + 2 : ℕ) : ℝ)) =
          18 * sK * (2 * wK + 1) := by
        dsimp only [Prop21.leafLevelCost, sK, wK]; push_cast; ring
      have hnonneg : 0 ≤ 18 * sK * (2 * wK + 1) := by positivity
      nlinarith
    have hRP_eq : 3 * sK * ((1152 * (2 * Prop21.wLeaf hq + 1) : ℕ) : ℝ) * X +
        96 * (4 * ((polyWalshCoherentSeedFamC.fam q).r 0 : ℕ) : ℝ) * X =
        96 * ((Prop21.leafLevelCost polyWalshCoherentSeedFamC hq).readProd : ℝ) * X := by
      dsimp only [Prop21.leafLevelCost, sK, wK]; push_cast; ring
    have hDist :
        3 * sK * (((108 * Prop21.wLeaf hq + 3 * Prop21.leafInterpG q + 6 : ℕ) : ℝ) +
          ((834 * (2 * Prop21.wLeaf hq + 1) : ℕ) : ℝ) * C +
          ((1152 * (2 * Prop21.wLeaf hq + 1) : ℕ) : ℝ) * X) =
        3 * sK * ((108 * Prop21.wLeaf hq + 3 * Prop21.leafInterpG q + 6 : ℕ) : ℝ) +
        3 * sK * ((834 * (2 * Prop21.wLeaf hq + 1) : ℕ) : ℝ) * C +
        3 * sK * ((1152 * (2 * Prop21.wLeaf hq + 1) : ℕ) : ℝ) * X := by ring
    change (G_val : ℝ) ≤
      ((Prop21.leafLevelCost polyWalshCoherentSeedFamC hq).G_loc : ℝ) +
      32 * ((Prop21.leafLevelCost polyWalshCoherentSeedFamC hq).indOps : ℝ) * I +
      120 * ((Prop21.leafLevelCost polyWalshCoherentSeedFamC hq).readTot : ℝ) * C +
      96 * ((Prop21.leafLevelCost polyWalshCoherentSeedFamC hq).readProd : ℝ) * X
    rw [hG_cast, hI_cast, ← hRP_eq]
    have hopN' : (G_val : ℝ) ≤
        3 * sK * (((108 * Prop21.wLeaf hq + 3 * Prop21.leafInterpG q + 6 : ℕ) : ℝ) +
          ((834 * (2 * Prop21.wLeaf hq + 1) : ℕ) : ℝ) * C +
          ((1152 * (2 * Prop21.wLeaf hq + 1) : ℕ) : ℝ) * X) +
        sK * (272 * (Round.hcL q 0 : ℝ) + 24 * (Round.jcL q 0 : ℝ) +
          48 * (Fintype.card (Prog.WN (Round.hcL q 0) (Round.jcL q 0)
            (Round.WW4 (Round.gridExp q) (Round.hcL q) (Round.jcL q) 0)) : ℝ) + 1519) +
        18 * sK * (2 : ℝ) * wK +
        2 * (polyWalshCoherentSeedFamC.C_seed : ℝ) * ((q : ℝ) + 1) ^ 4 + 88 +
        6 * I +
        120 * (2 * ((polyWalshCoherentSeedFamC.fam q).r 0 + 2 : ℕ) : ℝ) * C +
        96 * (4 * ((polyWalshCoherentSeedFamC.fam q).r 0 : ℕ) : ℝ) * X := by
      simpa only [X, C, I, sK, wK, Nat.cast_ofNat] using hopN
    rw [hDist] at hopN'
    linarith

/-- **Pure computable height-1 `DescLevel`** (base case of `descLevel_upto`). -/
def descLevel_one (q : ℕ) (hq : 4095 ≤ q) (pub : PublicLevelData q) :
    DescLevel q hq pub 1 (by omega) (by omega) where
  mat := leafLevelMatComp hq
  scrN := leafLevelScrNC q
  buildDesc := fun _ _ _ P {_} [_] W => leafLevelBuildDesc q hq P W
  scrN_eq := fun Lr Lc Lin => leafLevelScrNC_eq hq Lr Lc Lin
  buildDesc_noCrossDep := fun _ _ _ P {_} [_] W => leafLevelBuildDesc_noCrossDep q hq P W
  buildDesc_elem := fun _ _ _ P {_} [_] [_] W => leafLevelBuildDesc_elem q hq P W
  buildDesc_bounds := fun _ _ _ P {_} [_] [_] W => leafLevelBuildDesc_bounds q hq P W
  buildDesc_records := fun _ _ _ _ P {_} [_] [_] W {_} [_] [_] E hE => by
    unfold leafLevelBuildDesc
    let NW := leafNodeWiresOfLevC hq W
    have hrec := records_nodeAssembleDesc (hq := hq) (hh := Nat.zero_lt_succ _) NW P (leafSlotQC hq P)
      (fun _ _ => LeafCallWiresC.leafSlotCallDesc_noCrossDep _ P _)
      (fun τ d => leafSlotCallDesc_ofNode_spec hq NW P τ d) E
      (fun z k hzk => leafNodeWiresOfLevC_good hq W (hE z k hzk))
    have htau : 3 * 2 ^ Round.hcL q 0 * (wLeafC q + wLeafC q) =
        Prop21.tauRec detScheduleBanks hq 1 := by
      rw [wLeafC_eq_wLeaf hq, ← Prop21.tauRec_one_eq_hcL detScheduleBanks hq]
    rw [pendAll_leafNodeWiresOfLevC hq W P, htau] at hrec
    exact hrec

end HeightOneDesc

section PackedLevelDesc

/-- Pure computable pending phase-state matrix table at height `H + 1`. -/
def packedLevelMatComp (q : ℕ) (hq : 4095 ≤ q) (pub : PublicLevelData q)
    {H : ℕ} (hH1 : 1 ≤ H) (hH : H ≤ Depth.kk q)
    (chMat : Round.FDesc (polyWalshFamC q) H → Fin (nTrHC q H) →
      Matrix (Fin (wLevHC q H)) (Fin (wLevHC q H)) (ZMod 2))
    (desc : Round.FDesc (polyWalshFamC q) (H + 1)) (i : Fin (nTrHC q (H + 1))) :
    Matrix (Fin (wLevHC q (H + 1))) (Fin (wLevHC q (H + 1))) (ZMod 2) :=
  packedParentMatAtC q hq pub hH1 hH chMat desc
    (Prop21.colAtSlot q H (Prop21.ePackTr hq hH1 hH i) false)

/-- Slot-indexed pending phase-state matrix table at height `H + 1`. -/
def packedSlotQC (q : ℕ) (hq : 4095 ≤ q) (pub : PublicLevelData q)
    {H : ℕ} (hH1 : 1 ≤ H) (hH : H ≤ Depth.kk q) {Lr Lc Lin : ℕ}
    (chMat : Round.FDesc (polyWalshFamC q) H → Fin (nTrHC q H) →
      Matrix (Fin (wLevHC q H)) (Fin (wLevHC q H)) (ZMod 2))
    (P : Bits (Fin Lr) → Bits (Fin Lc) → Bits (Fin Lin) → Round.FDesc (polyWalshFamC q) (H + 1))
    (u : Bits (Fin (Lr + Lc + Lin))) (τ : Fin (2 ^ Round.hcL q H)) (_d : Fin 3) (_v : Fin 1) :
    Matrix (Fin (wLevHC q (H + 1) + wLevHC q (H + 1)))
      (Fin (wLevHC q (H + 1) + wLevHC q (H + 1))) (ZMod 2) :=
  Parity.blockQ (packedParentMatAtC q hq pub hH1 hH chMat
    (P (Prop21.labR u) (Prop21.labC u) (Prop21.labIn u)) (Prop21.colAtSlot q H τ false))

/-- Pure computable scratch wire count of the height-`(H + 1)` level. -/
def packedLevelScrNC (q H : ℕ) (chScrN : ℕ → ℕ → ℕ → ℕ) (Lr Lc Lin : ℕ) : ℕ :=
  nodeScrNC q H Lr Lc Lin (packCallScrNC q H chScrN Lr Lc Lin)

lemma packedLevelScrNC_eq {q : ℕ} (hq : 4095 ≤ q) {H : ℕ} (hH1 : 1 ≤ H)
    (hHk : H + 1 ≤ Depth.kk q + 1) {chScrN chScrN' : ℕ → ℕ → ℕ → ℕ}
    (hch : ∀ a b c, chScrN a b c = chScrN' a b c) (Lr Lc Lin : ℕ) :
    packedLevelScrNC q H chScrN Lr Lc Lin =
      Prop21.packedLevelScrN polyWalshCoherentSeedFamC detScheduleBanks hq hH1 hHk
        chScrN' Lr Lc Lin := by
  unfold packedLevelScrNC Prop21.packedLevelScrN
  rw [nodeScrNC_eq hq (by omega), packCallScrNC_eq hq hH1 (by omega) hch]

private def packNodeToLevDomC {q : ℕ} (hq : 4095 ≤ q) {H : ℕ} (hH1 : 1 ≤ H)
    (hH : H ≤ Depth.kk q) (chScrN : ℕ → ℕ → ℕ → ℕ) {Lr Lc Lin : ℕ} :
    NodeDomC q H Lr Lc Lin 1 (wLevHC q (H + 1)) (packCallScrNC q H chScrN Lr Lc Lin) →
    LevDomC q (H + 1) Lr Lc Lin (packedLevelScrNC q H chScrN Lr Lc Lin)
  | .inl x => .inl x
  | .inr (.inl v) => .inr (.inl v)
  | .inr (.inr (.inl (τ, d, _u, β))) =>
      .inr (.inr (.inl ((Prop21.ePackTr hq hH1 hH).symm τ, d, β)))
  | .inr (.inr (.inr s)) =>
      .inr (.inr (.inr (eNodeScrC q H Lr Lc Lin (packCallScrNC q H chScrN Lr Lc Lin) s)))

private lemma packNodeToLevDomC_injective {q : ℕ} (hq : 4095 ≤ q) {H : ℕ} (hH1 : 1 ≤ H)
    (hH : H ≤ Depth.kk q) (chScrN : ℕ → ℕ → ℕ → ℕ) {Lr Lc Lin : ℕ} :
    Function.Injective (packNodeToLevDomC hq hH1 hH chScrN (Lr := Lr) (Lc := Lc) (Lin := Lin)) := by
  intro a b h
  rcases a with x₁ | (v₁ | (⟨τ₁, d₁, u₁, β₁⟩ | s₁)) <;>
    rcases b with x₂ | (v₂ | (⟨τ₂, d₂, u₂, β₂⟩ | s₂)) <;>
    simp only [packNodeToLevDomC, Sum.inl.injEq, Sum.inr.injEq, Prod.mk.injEq, reduceCtorEq] at h
  · rw [h]
  · rw [h]
  · obtain ⟨h1, rfl, rfl⟩ := h
    rw [(Prop21.ePackTr hq hH1 hH).symm.injective h1, Subsingleton.elim u₁ u₂]
  · rw [(eNodeScrC q H Lr Lc Lin (packCallScrNC q H chScrN Lr Lc Lin)).injective h]

/-- Computable embedding of a height-`(H + 1)` `LevWiresC` into `NodeWiresC`. -/
def packNodeWiresOfLevC {q : ℕ} (hq : 4095 ≤ q) {H : ℕ} (hH1 : 1 ≤ H) (hH : H ≤ Depth.kk q)
    (chScrN : ℕ → ℕ → ℕ → ℕ) {Lr Lc Lin : ℕ} {ι : Type}
    (W : LevWiresC q (H + 1) Lr Lc Lin (packedLevelScrNC q H chScrN Lr Lc Lin) ι) :
    NodeWiresC q H Lr Lc Lin 1 (wLevHC q (H + 1)) (packCallScrNC q H chScrN Lr Lc Lin) ι where
  e := W.e ∘ packNodeToLevDomC hq hH1 hH chScrN
  inj := W.inj.comp (packNodeToLevDomC_injective hq hH1 hH chScrN)

private lemma packNodeWiresOfLevC_good {q : ℕ} (hq : 4095 ≤ q) {H : ℕ} (hH1 : 1 ≤ H)
    (hH : H ≤ Depth.kk q) (chScrN : ℕ → ℕ → ℕ → ℕ) {Lr Lc Lin : ℕ} {ι : Type}
    (W : LevWiresC q (H + 1) Lr Lc Lin (packedLevelScrNC q H chScrN Lr Lc Lin) ι)
    {z : Bits ι} (hW : W.Good z) :
    (packNodeWiresOfLevC hq hH1 hH chScrN W).Good z :=
  ⟨hW.1, fun τ d _u β => hW.2.1 ((Prop21.ePackTr hq hH1 hH).symm τ) d β,
    fun s => hW.2.2 (eNodeScrC q H Lr Lc Lin (packCallScrNC q H chScrN Lr Lc Lin) s)⟩

private inductive PackCallGrpC
  | lbl | gAdj | colMut | res | callScr
  deriving DecidableEq

private def packCallGrpOfC {q H : ℕ} {chScrN : ℕ → ℕ → ℕ → ℕ} {Lr Lc Lin : ℕ} :
    PackCallDomC q H chScrN Lr Lc Lin → PackCallGrpC
  | .inl _ => .lbl
  | .inr (.inl _) => .gAdj
  | .inr (.inr (.inl _)) => .colMut
  | .inr (.inr (.inr (.inl _))) => .colMut
  | .inr (.inr (.inr (.inr (.inl _)))) => .res
  | .inr (.inr (.inr (.inr (.inr _)))) => .callScr

private def packCallMapC {q H : ℕ} {chScrN : ℕ → ℕ → ℕ → ℕ} {Lr Lc Lin : ℕ} {ι : Type}
    (NW : NodeWiresC q H Lr Lc Lin 1 (wLevHC q (H + 1)) (packCallScrNC q H chScrN Lr Lc Lin) ι)
    (τ : Fin (2 ^ Round.hcL q H)) (d : Fin 3) : PackCallDomC q H chScrN Lr Lc Lin → ι
  | .inl (.inl i) => NW.labR i
  | .inl (.inr (.inl j)) => NW.labC j
  | .inl (.inr (.inr (.inl k))) => NW.labIn k
  | .inl (.inr (.inr (.inr ()))) => NW.adj
  | .inr (.inl p) => NW.gAdj p
  | .inr (.inr (.inl (.inl v))) => NW.colWiresC.p v
  | .inr (.inr (.inl (.inr v))) => NW.colWiresC.r (.inr v)
  | .inr (.inr (.inr (.inl (.inl ())))) => NW.colWiresC.chAdj
  | .inr (.inr (.inr (.inl (.inr (.inl ()))))) => NW.colWiresC.chEn
  | .inr (.inr (.inr (.inl (.inr (.inr v))))) => NW.colWiresC.qCh v
  | .inr (.inr (.inr (.inr (.inl β)))) => NW.res τ d 0 β
  | .inr (.inr (.inr (.inr (.inr s)))) => NW.callScr s

private def InPackCallGrpC {q H : ℕ} {chScrN : ℕ → ℕ → ℕ → ℕ} {Lr Lc Lin : ℕ} {ι : Type}
    (NW : NodeWiresC q H Lr Lc Lin 1 (wLevHC q (H + 1)) (packCallScrNC q H chScrN Lr Lc Lin) ι)
    (τ : Fin (2 ^ Round.hcL q H)) (d : Fin 3) : PackCallGrpC → ι → Prop
  | .lbl, v => ∃ x, NW.e (.inl x) = v
  | .gAdj, v => ∃ p, NW.gAdj p = v
  | .colMut, v => (∃ n, NW.colWiresC.nod n = v) ∨ (∃ a, NW.colWiresC.anc a = v)
  | .res, v => ∃ β, NW.res τ d 0 β = v
  | .callScr, v => ∃ s, NW.callScr s = v

private lemma packCallMapC_inGrp {q H : ℕ} {chScrN : ℕ → ℕ → ℕ → ℕ} {Lr Lc Lin : ℕ} {ι : Type}
    (NW : NodeWiresC q H Lr Lc Lin 1 (wLevHC q (H + 1)) (packCallScrNC q H chScrN Lr Lc Lin) ι)
    (τ : Fin (2 ^ Round.hcL q H)) (d : Fin 3) (x : PackCallDomC q H chScrN Lr Lc Lin) :
    InPackCallGrpC NW τ d (packCallGrpOfC x) (packCallMapC NW τ d x) := by
  rcases x with (i | j | k | ⟨⟩) | p | (v | v) | (⟨⟩ | ⟨⟩ | (w | c)) | β | s
  · exact ⟨_, rfl⟩
  · exact ⟨_, rfl⟩
  · exact ⟨_, rfl⟩
  · exact ⟨_, rfl⟩
  · exact ⟨p, rfl⟩
  · exact Or.inl ⟨_, rfl⟩
  · exact Or.inl ⟨_, rfl⟩
  · exact Or.inr ⟨_, rfl⟩
  · exact Or.inr ⟨_, rfl⟩
  · exact Or.inl ⟨.inl (.inr (.inr (.inr w))), rfl⟩
  · exact Or.inl ⟨.inr (.inr (.inr c)), rfl⟩
  · exact ⟨β, rfl⟩
  · exact ⟨s, rfl⟩

private lemma packCallMapC_injective {q H : ℕ} {chScrN : ℕ → ℕ → ℕ → ℕ} {Lr Lc Lin : ℕ}
    {ι : Type}
    (NW : NodeWiresC q H Lr Lc Lin 1 (wLevHC q (H + 1)) (packCallScrNC q H chScrN Lr Lc Lin) ι)
    (τ : Fin (2 ^ Round.hcL q H)) (d : Fin 3) :
    Function.Injective (packCallMapC NW τ d) := by
  have hcm_ne : ∀ {v : ι} (hm : (∃ n, NW.colWiresC.nod n = v) ∨ (∃ a, NW.colWiresC.anc a = v)),
      (∀ x, NW.e (.inl x) ≠ v) ∧ (∀ p, NW.gAdj p ≠ v) ∧
      (∀ β, NW.res τ d 0 β ≠ v) ∧ (∀ s, NW.callScr s ≠ v) := by
    intro v hm
    rcases hm with ⟨n, rfl⟩ | ⟨a, rfl⟩
    · rcases n with w | c <;> exact ⟨fun _ => NW.ne_of (by simp), fun _ => NW.ne_of (by simp),
        fun _ => NW.ne_of (by simp), fun _ => NW.ne_of (by simp)⟩
    · exact ⟨fun _ => NW.ne_of (by simp), fun _ => NW.ne_of (by simp),
        fun _ => NW.ne_of (by simp), fun _ => NW.ne_of (by simp)⟩
  have huniq : ∀ {g₁ g₂ : PackCallGrpC} {v : ι},
      InPackCallGrpC NW τ d g₁ v → InPackCallGrpC NW τ d g₂ v → g₁ = g₂ := by
    intro g₁ g₂ v h₁ h₂
    cases g₁ <;> cases g₂
    · rfl
    · obtain ⟨_, rfl⟩ := h₁; obtain ⟨_, h⟩ := h₂; exact absurd h.symm (NW.ne_of (by simp))
    · obtain ⟨_, rfl⟩ := h₁; exact absurd rfl ((hcm_ne h₂).1 _)
    · obtain ⟨_, rfl⟩ := h₁; obtain ⟨_, h⟩ := h₂; exact absurd h.symm (NW.ne_of (by simp))
    · obtain ⟨_, rfl⟩ := h₁; obtain ⟨_, h⟩ := h₂; exact absurd h.symm (NW.ne_of (by simp))
    · obtain ⟨_, rfl⟩ := h₁; obtain ⟨_, h⟩ := h₂; exact absurd h (NW.ne_of (by simp))
    · rfl
    · obtain ⟨_, rfl⟩ := h₁; exact absurd rfl ((hcm_ne h₂).2.1 _)
    · obtain ⟨_, rfl⟩ := h₁; obtain ⟨_, h⟩ := h₂; exact absurd h.symm (NW.ne_of (by simp))
    · obtain ⟨_, rfl⟩ := h₁; obtain ⟨_, h⟩ := h₂; exact absurd h.symm (NW.ne_of (by simp))
    · obtain ⟨_, rfl⟩ := h₂; exact absurd rfl ((hcm_ne h₁).1 _)
    · obtain ⟨_, rfl⟩ := h₂; exact absurd rfl ((hcm_ne h₁).2.1 _)
    · rfl
    · obtain ⟨_, rfl⟩ := h₂; exact absurd rfl ((hcm_ne h₁).2.2.1 _)
    · obtain ⟨_, rfl⟩ := h₂; exact absurd rfl ((hcm_ne h₁).2.2.2 _)
    · obtain ⟨_, rfl⟩ := h₁; obtain ⟨_, h⟩ := h₂; exact absurd h (NW.ne_of (by simp))
    · obtain ⟨_, rfl⟩ := h₁; obtain ⟨_, h⟩ := h₂; exact absurd h (NW.ne_of (by simp))
    · obtain ⟨_, rfl⟩ := h₁; exact absurd rfl ((hcm_ne h₂).2.2.1 _)
    · rfl
    · obtain ⟨_, rfl⟩ := h₁; obtain ⟨_, h⟩ := h₂; exact absurd h.symm (NW.ne_of (by simp))
    · obtain ⟨_, rfl⟩ := h₁; obtain ⟨_, h⟩ := h₂; exact absurd h (NW.ne_of (by simp))
    · obtain ⟨_, rfl⟩ := h₁; obtain ⟨_, h⟩ := h₂; exact absurd h (NW.ne_of (by simp))
    · obtain ⟨_, rfl⟩ := h₁; exact absurd rfl ((hcm_ne h₂).2.2.2 _)
    · obtain ⟨_, rfl⟩ := h₁; obtain ⟨_, h⟩ := h₂; exact absurd h (NW.ne_of (by simp))
    · rfl
  intro a b hab
  have hgrp : packCallGrpOfC a = packCallGrpOfC b :=
    huniq (packCallMapC_inGrp NW τ d a) (hab ▸ packCallMapC_inGrp NW τ d b)
  rcases a with (i₁ | j₁ | k₁ | ⟨⟩) | p₁ | (v₁ | v₁) | (⟨⟩ | ⟨⟩ | v₁) | β₁ | s₁ <;>
    rcases b with (i₂ | j₂ | k₂ | ⟨⟩) | p₂ | (v₂ | v₂) | (⟨⟩ | ⟨⟩ | v₂) | β₂ | s₂ <;>
    try cases hgrp
  all_goals dsimp only [packCallMapC] at hab
  · have h := NW.inj hab; simp only [NodeWiresC.labR, Sum.inl.injEq] at h; rw [h]
  · exact absurd hab (NW.ne_of (by simp))
  · exact absurd hab (NW.ne_of (by simp))
  · exact absurd hab (NW.ne_of (by simp))
  · exact absurd hab (NW.ne_of (by simp))
  · have h := NW.inj hab; simp only [NodeWiresC.labC, Sum.inl.injEq, Sum.inr.injEq] at h; rw [h]
  · exact absurd hab (NW.ne_of (by simp))
  · exact absurd hab (NW.ne_of (by simp))
  · exact absurd hab (NW.ne_of (by simp))
  · exact absurd hab (NW.ne_of (by simp))
  · have h := NW.inj hab; simp only [NodeWiresC.labIn, Sum.inl.injEq, Sum.inr.injEq] at h; rw [h]
  · exact absurd hab (NW.ne_of (by simp))
  · exact absurd hab (NW.ne_of (by simp))
  · exact absurd hab (NW.ne_of (by simp))
  · exact absurd hab (NW.ne_of (by simp))
  · rfl
  · have h := NW.inj hab
    simp only [NodeWiresC.gAdj, NodeWiresC.scr, Sum.inr.injEq, Sum.inl.injEq] at h; rw [h]
  · have h := NW.colWiresC.inj hab
    simp only [ColWiresC.p, ColWiresC.nod, Sum.inl.injEq, Sum.inr.injEq] at h; rw [h]
  · exact absurd hab (NW.colWiresC.ne_of (by simp))
  · exact absurd hab (NW.colWiresC.ne_of (by simp))
  · exact absurd hab (NW.colWiresC.ne_of (by simp))
  · rcases v₂ with w | c <;> exact absurd hab (NW.colWiresC.ne_of (by simp))
  · exact absurd hab (NW.colWiresC.ne_of (by simp))
  · have h := NW.colWiresC.inj hab
    simp only [ColWiresC.r, ColWiresC.nod, Sum.inl.injEq, Sum.inr.injEq] at h; rw [h]
  · exact absurd hab (NW.colWiresC.ne_of (by simp))
  · exact absurd hab (NW.colWiresC.ne_of (by simp))
  · rcases v₂ with w | c <;> exact absurd hab (NW.colWiresC.ne_of (by simp))
  · exact absurd hab (NW.colWiresC.ne_of (by simp))
  · exact absurd hab (NW.colWiresC.ne_of (by simp))
  · rfl
  · exact absurd hab (NW.colWiresC.ne_of (by simp))
  · rcases v₂ with w | c <;> exact absurd hab (NW.colWiresC.ne_of (by simp))
  · exact absurd hab (NW.colWiresC.ne_of (by simp))
  · exact absurd hab (NW.colWiresC.ne_of (by simp))
  · exact absurd hab (NW.colWiresC.ne_of (by simp))
  · rfl
  · rcases v₂ with w | c <;> exact absurd hab (NW.colWiresC.ne_of (by simp))
  · rcases v₁ with w | c <;> exact absurd hab (NW.colWiresC.ne_of (by simp))
  · rcases v₁ with w | c <;> exact absurd hab (NW.colWiresC.ne_of (by simp))
  · rcases v₁ with w | c <;> exact absurd hab (NW.colWiresC.ne_of (by simp))
  · rcases v₁ with w | c <;> exact absurd hab (NW.colWiresC.ne_of (by simp))
  · rcases v₁ with w₁ | c₁ <;> rcases v₂ with w₂ | c₂ <;>
      (have h := NW.colWiresC.inj hab
       simp only [ColWiresC.qCh, ColWiresC.cw, ColWiresC.cd, ColWiresC.nod,
         Sum.inl.injEq, Sum.inr.injEq, reduceCtorEq] at h
       try rw [h])
  · rw [(NW.res_injective _ _ _ _ _ _ _ _ hab).2.2.2]
  · have h := NW.inj hab
    simp only [NodeWiresC.callScr, NodeWiresC.scr, Sum.inr.injEq] at h; rw [h]

/-- Computable extraction of `PackCallWiresC` for slot `(τ, d)` from a height-`(H + 1)`
`NodeWiresC`. -/
def packCallWiresOfNodeC {q H : ℕ} (chScrN : ℕ → ℕ → ℕ → ℕ) {Lr Lc Lin : ℕ} {ι : Type}
    (NW : NodeWiresC q H Lr Lc Lin 1 (wLevHC q (H + 1)) (packCallScrNC q H chScrN Lr Lc Lin) ι)
    (τ : Fin (2 ^ Round.hcL q H)) (d : Fin 3) :
    PackCallWiresC q H chScrN Lr Lc Lin ι where
  e := packCallMapC NW τ d
  inj := packCallMapC_injective NW τ d

/-- **Pure computable `CircuitDesc` for the height-`(H + 1)` packed recursive level**. -/
def packedLevelBuildDesc (q : ℕ) (hq : 4095 ≤ q) (pub : PublicLevelData q)
    {H : ℕ} (hH1 : 1 ≤ H) (hHk : H + 1 ≤ Depth.kk q + 1)
    (ch : DescLevel q hq pub H hH1 (by omega))
    {Lr Lc Lin : ℕ}
    (P : Bits (Fin Lr) → Bits (Fin Lc) → Bits (Fin Lin) → Round.FDesc (polyWalshFamC q) (H + 1))
    {ι : Type} [DecidableEq ι]
    (W : LevWiresC q (H + 1) Lr Lc Lin (packedLevelScrNC q H ch.scrN Lr Lc Lin) ι) :
    CircuitDesc ι :=
  let NW := packNodeWiresOfLevC hq hH1 (by omega) ch.scrN W
  nodeAssembleDesc q hq H (by omega) NW P fun τ d =>
    (packCallWiresOfNodeC ch.scrN NW τ d).packedChildCallDesc (by omega) ch P (Prop21.colAtSlot q H τ)

lemma packedLevelBuildDesc_noCrossDep (q : ℕ) (hq : 4095 ≤ q) (pub : PublicLevelData q)
    {H : ℕ} (hH1 : 1 ≤ H) (hHk : H + 1 ≤ Depth.kk q + 1)
    (ch : DescLevel q hq pub H hH1 (by omega))
    {Lr Lc Lin : ℕ}
    (P : Bits (Fin Lr) → Bits (Fin Lc) → Bits (Fin Lin) → Round.FDesc (polyWalshFamC q) (H + 1))
    {ι : Type} [DecidableEq ι]
    (W : LevWiresC q (H + 1) Lr Lc Lin (packedLevelScrNC q H ch.scrN Lr Lc Lin) ι) :
    (packedLevelBuildDesc q hq pub hH1 hHk ch P W).NoCrossDep :=
  nodeAssembleDesc_noCrossDep q hq H (by omega) _ P fun _ _ =>
    PackCallWiresC.packedChildCallDesc_noCrossDep (by omega) ch _ P _

theorem packedLevelBuildDesc_elem (q : ℕ) (hq : 4095 ≤ q) (pub : PublicLevelData q)
    {H : ℕ} (hH1 : 1 ≤ H) (hHk : H + 1 ≤ Depth.kk q + 1)
    (ch : DescLevel q hq pub H hH1 (by omega))
    {Lr Lc Lin : ℕ}
    (P : Bits (Fin Lr) → Bits (Fin Lc) → Bits (Fin Lin) → Round.FDesc (polyWalshFamC q) (H + 1))
    {ι : Type} [Fintype ι] [DecidableEq ι]
    (W : LevWiresC q (H + 1) Lr Lc Lin (packedLevelScrNC q H ch.scrN Lr Lc Lin) ι) :
    (packedLevelBuildDesc q hq pub hH1 hHk ch P W).circ.Elem :=
  nodeAssembleDesc_elem (packNodeWiresOfLevC hq hH1 (by omega) ch.scrN W) P
    (fun _ _ => PackCallWiresC.packedChildCallDesc_noCrossDep (by omega) ch _ P _)
    (fun τ d => (packCallWiresOfNodeC ch.scrN
      (packNodeWiresOfLevC hq hH1 (by omega) ch.scrN W) τ d).packedChildCallDesc_elem (by omega) ch P _)

private lemma packedSlotPendC_eq (q : ℕ) (hq : 4095 ≤ q) (pub : PublicLevelData q)
    {H : ℕ} (hH1 : 1 ≤ H) (hH : H ≤ Depth.kk q)
    (ch : DescLevel q hq pub H hH1 (by omega))
    {Lr Lc Lin : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι]
    (NW : NodeWiresC q H Lr Lc Lin 1 (wLevHC q (H + 1)) (packCallScrNC q H ch.scrN Lr Lc Lin) ι)
    (P : Bits (Fin Lr) → Bits (Fin Lc) → Bits (Fin Lin) → Round.FDesc (polyWalshFamC q) (H + 1))
    (τ : Fin (2 ^ Round.hcL q H)) (d : Fin 3) :
    let Wc := packCallWiresOfNodeC ch.scrN NW τ d
    Prop21.pendOne (Fin.snoc (Fin.append (Fin.append Wc.labR Wc.labC) Wc.labIn) Wc.adj) Wc.rParent
      (fun (x : Bits (Fin (Lr + Lc + (Lin + 1)))) => Parity.blockQ
        (packedParentMatAtC q hq pub hH1 hH ch.mat
          (P (Prop21.labR (Lin := Lin + 1) x) (Prop21.labC (Lin := Lin + 1) x)
            (Fin.init (Prop21.labIn (Lin := Lin + 1) x)))
          (Prop21.colAtSlot q H τ (Prop21.labIn (Lin := Lin + 1) x (Fin.last Lin))))) =
    slotPendC NW (packedSlotQC q hq pub hH1 hH ch.mat P) τ d := by
  dsimp only
  have hfin1 : List.finRange 1 = [0] := by decide
  unfold slotPendC
  rw [hfin1]
  simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, Matrix.mul_one]
  have hlab : Fin.snoc (Fin.append
      (Fin.append (packCallWiresOfNodeC ch.scrN NW τ d).labR
        (packCallWiresOfNodeC ch.scrN NW τ d).labC)
      (packCallWiresOfNodeC ch.scrN NW τ d).labIn)
      (packCallWiresOfNodeC ch.scrN NW τ d).adj = NW.labAdj := rfl
  have hr : (packCallWiresOfNodeC ch.scrN NW τ d).rParent = NW.res τ d 0 := rfl
  rw [hlab, hr]
  refine congrArg (Prop21.pendOne NW.labAdj (NW.res τ d 0)) (funext fun x => ?_)
  unfold packedSlotQC
  rw [labR_initC (Lr := Lr) (Lc := Lc) (Lin := Lin) x,
    labC_initC (Lr := Lr) (Lc := Lc) (Lin := Lin) x,
    labIn_initC (Lr := Lr) (Lc := Lc) (Lin := Lin) x,
    ← labIn_lastC (Lr := Lr) (Lc := Lc) (Lin := Lin) x,
    colAtSlot_eq_falseC]

private lemma packedSlotCallDesc_spec (q : ℕ) (hq : 4095 ≤ q) {pub : PublicLevelData q}
    (hpub : pub.Valid hq) {H : ℕ} (hH1 : 1 ≤ H) (hH : H ≤ Depth.kk q)
    (ch : DescLevel q hq pub H hH1 (by omega))
    {Lr Lc Lin : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι]
    (NW : NodeWiresC q H Lr Lc Lin 1 (wLevHC q (H + 1)) (packCallScrNC q H ch.scrN Lr Lc Lin) ι)
    (P : Bits (Fin Lr) → Bits (Fin Lc) → Bits (Fin Lin) → Round.FDesc (polyWalshFamC q) (H + 1))
    (τ : Fin (2 ^ Round.hcL q H)) (d : Fin 3)
    {Kc : Type} [Fintype Kc] [DecidableEq Kc] :
    Prop21.CallSpec (NW.colWiresC.toColWires (wnCardC_eq_WW4C q H)) (nodeChildUC hq P NW)
      (Prop21.colAtSlot q H τ)
      (slotPendC NW (packedSlotQC q hq pub hH1 hH ch.mat P) τ d)
      (SlotAdmC NW τ d)
      (teleWeights (wLevHC q (H + 1) + Prop21.tauRec detScheduleBanks hq H))
      ((packCallWiresOfNodeC ch.scrN NW τ d).packedChildCallDesc hH ch P
        (Prop21.colAtSlot q H τ)).circ Kc := by
  let Wc := packCallWiresOfNodeC ch.scrN NW τ d
  have hspec := Wc.callSpec_packedChildCallDesc hH hpub ch P (Prop21.colAtSlot q H τ)
    (NW.colWiresC.toColWires (wnCardC_eq_WW4C q H))
    rfl rfl rfl (by funext x; rcases x with w | c <;> rfl) rfl rfl (Kc := Kc)
  rw [packedSlotPendC_eq q hq pub hH1 hH ch NW P τ d] at hspec
  refine ⟨hspec.1, fun X hX => hspec.2 X fun z k hzk => ?_⟩
  obtain ⟨hg, hscr, hres⟩ := hX z k hzk
  exact ⟨hg, hscr, hres 0⟩

private lemma pendAll_packNodeWiresOfLevC (q : ℕ) (hq : 4095 ≤ q) (pub : PublicLevelData q)
    {H : ℕ} (hH1 : 1 ≤ H) (hH : H ≤ Depth.kk q)
    (ch : DescLevel q hq pub H hH1 (by omega))
    {Lr Lc Lin : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι]
    (W : LevWiresC q (H + 1) Lr Lc Lin (packedLevelScrNC q H ch.scrN Lr Lc Lin) ι)
    (P : Bits (Fin Lr) → Bits (Fin Lc) → Bits (Fin Lin) → Round.FDesc (polyWalshFamC q) (H + 1)) :
    let NW := packNodeWiresOfLevC hq hH1 hH ch.scrN W
    Prop21.pendAll NW.lab NW.resFlat
      (fun u τ k => packedSlotQC q hq pub hH1 hH ch.mat P u τ
        (finProdFinEquiv.symm k).1 (finProdFinEquiv.symm k).2) =
    Prop21.pendAll W.lab W.res (fun u i _ =>
      Parity.blockQ (packedLevelMatComp q hq pub hH1 hH ch.mat
        (P (Prop21.labR u) (Prop21.labC u) (Prop21.labIn u)) i)) := by
  dsimp only
  have hre := Prop21.pendAll_reindex W.lab W.res W.res_injective W.lab_ne_res
    (Prop21.ePackPendSlot hq hH1 hH)
    (fun u i _ => Parity.blockQ (packedLevelMatComp q hq pub hH1 hH ch.mat
      (P (Prop21.labR u) (Prop21.labC u) (Prop21.labIn u)) i))
  rw [← hre]
  have hlab : (packNodeWiresOfLevC hq hH1 hH ch.scrN W).lab = W.lab := rfl
  have hres : (packNodeWiresOfLevC hq hH1 hH ch.scrN W).resFlat =
      fun τ k => W.res (Prop21.ePackPendSlot hq hH1 hH (τ, k)).1
        (Prop21.ePackPendSlot hq hH1 hH (τ, k)).2 := rfl
  rw [hlab, hres]
  refine congrArg (Prop21.pendAll W.lab _) (funext fun u => funext fun τ => funext fun k => ?_)
  have htr : Prop21.ePackTr hq hH1 hH ((Prop21.ePackPendSlot hq hH1 hH (τ, k)).1) = τ :=
    Equiv.apply_symm_apply _ _
  exact congrArg (fun t => Parity.blockQ (packedParentMatAtC q hq pub hH1 hH ch.mat
    (P (Prop21.labR u) (Prop21.labC u) (Prop21.labIn u)) (Prop21.colAtSlot q H t false))) htr.symm

private theorem packedLevelBuildDesc_bounds (q : ℕ) (hq : 4095 ≤ q) (pub : PublicLevelData q)
    {H : ℕ} (hH1 : 1 ≤ H) (hHk : H + 1 ≤ Depth.kk q + 1)
    (ch : DescLevel q hq pub H hH1 (by omega))
    {Lr Lc Lin : ℕ}
    (P : Bits (Fin Lr) → Bits (Fin Lc) → Bits (Fin Lin) → Round.FDesc (polyWalshFamC q) (H + 1))
    {ι : Type} [Fintype ι] [DecidableEq ι]
    (W : LevWiresC q (H + 1) Lr Lc Lin (packedLevelScrNC q H ch.scrN Lr Lc Lin) ι) :
    let chRef := Prop21.elemLevel_upto polyWalshCoherentSeedFamC detScheduleBanks hq H hH1 (by omega)
    Prop21.LevelBounds (Prop21.packedStepCost polyWalshCoherentSeedFamC detScheduleBanks hq H hH1 hHk chRef.cost)
      Lr Lc Lin (packedLevelScrNC q H ch.scrN Lr Lc Lin)
      (packedLevelBuildDesc q hq pub hH1 hHk ch P W).circ := by
  dsimp only
  unfold packedLevelBuildDesc packedLevelScrNC Prop21.LevelBounds
  set chRef := Prop21.elemLevel_upto polyWalshCoherentSeedFamC detScheduleBanks hq H hH1 (by omega)
  let NW := packNodeWiresOfLevC hq hH1 (by omega) ch.scrN W
  have hElemCall : ∀ (τ : Fin (2 ^ Round.hcL q H)) (d : Fin 3),
      ((packCallWiresOfNodeC ch.scrN NW τ d).packedChildCallDesc (by omega) ch P
        (Prop21.colAtSlot q H τ)).circ.Elem :=
    fun τ d => (packCallWiresOfNodeC ch.scrN NW τ d).packedChildCallDesc_elem (by omega) ch P _
  have hTCall : ∀ (τ : Fin (2 ^ Round.hcL q H)) (d : Fin 3),
      ((packCallWiresOfNodeC ch.scrN NW τ d).packedChildCallDesc (by omega) ch P
        (Prop21.colAtSlot q H τ)).circ.tofCount ≤
      (chRef.cost.T_loc + 2 * Prop21.Mgrp q (Depth.kk q - H) +
        2 * Prop21.qSz q (Depth.kk q - H) ^ 2 +
        (12 + 4 * detScheduleBanks.C_anc) * Prop21.wLevH detScheduleBanks.bank hq (H + 1)) +
      (8 * chRef.cost.indOps + 6) * (2 ^ Lr * 2 ^ (Lin + 1 + Prop21.addrExp q H)) +
      (4 * chRef.cost.readTot + 4 * Prop21.wLevH detScheduleBanks.bank hq (H + 1) + 6) * 2 ^ Lc :=
    fun τ d =>
      (packCallWiresOfNodeC ch.scrN NW τ d).tofCount_packedChildCallDesc_le (by omega) ch P _
  have hGCall : ∀ (τ : Fin (2 ^ Round.hcL q H)) (d : Fin 3),
      (((packCallWiresOfNodeC ch.scrN NW τ d).packedChildCallDesc (by omega) ch P
        (Prop21.colAtSlot q H τ)).circ.opCount : ℝ) ≤
      ((chRef.cost.G_loc : ℝ) +
        4 * (Prop21.Mgrp q (Depth.kk q - H) : ℝ) +
        40 * (Prop21.qSz q (Depth.kk q - H) : ℝ) ^ 2 +
        (126 + 36 * (detScheduleBanks.C_anc : ℝ)) *
          (Prop21.wLevH detScheduleBanks.bank hq (H + 1) : ℝ) +
        6 * (detScheduleBanks.C_anc : ℝ) *
          ((detScheduleBanks.bank hq (Depth.kk q - H) (by omega)).Rb : ℝ) *
          (Prop21.Mgrp q (Depth.kk q - H) : ℝ) + 9) +
      (32 * (chRef.cost.indOps : ℝ) + 6) *
        ((2 : ℝ) ^ Lr * (2 : ℝ) ^ (Lin + 1 + Prop21.addrExp q H)) +
      120 * ((chRef.cost.readTot + 6 * Prop21.wLevH detScheduleBanks.bank hq (H + 1) + 4 : ℕ) : ℝ) *
        (2 : ℝ) ^ Lc +
      96 * ((chRef.cost.readProd * 2 ^ (1 + Prop21.addrExp q H) +
          6 * (2 * Prop21.wLevH detScheduleBanks.bank hq (H + 1) + 1) : ℕ) : ℝ) *
        (((2 : ℝ) ^ Lr * (2 : ℝ) ^ Lc) / Real.logb 2 (2 + (2 : ℝ) ^ Lc) * (2 : ℝ) ^ Lin) :=
    fun τ d =>
      (packCallWiresOfNodeC ch.scrN NW τ d).opCount_packedChildCallDesc_le (by omega) ch P _
  obtain ⟨hElemN, hscrN, htofN, hopN⟩ := counts_nodeAssembleDesc (hq := hq) (hh := by omega) NW P
    (fun _ _ => PackCallWiresC.packedChildCallDesc_noCrossDep (by omega) ch _ P _)
    hElemCall hTCall hGCall
  clear hElemN hElemCall hTCall hGCall
  dsimp only
  generalize nodeScrNC q H Lr Lc Lin (packCallScrNC q H ch.scrN Lr Lc Lin) = S_val at hscrN ⊢
  generalize (nodeAssembleDesc q hq H (by omega) NW P fun τ d =>
    (packCallWiresOfNodeC ch.scrN NW τ d).packedChildCallDesc (by omega) ch P
      (Prop21.colAtSlot q H τ)).circ.tofCount = T_val at htofN ⊢
  generalize (nodeAssembleDesc q hq H (by omega) NW P fun τ d =>
    (packCallWiresOfNodeC ch.scrN NW τ d).packedChildCallDesc (by omega) ch P
      (Prop21.colAtSlot q H τ)).circ.opCount = G_val at hopN ⊢
  rw [wLevHC_eq_wLevH hq (H + 1)] at htofN hopN
  have hHle : H ≤ Depth.kk q := by omega
  have hs_pos : 1 ≤ 2 ^ Round.hcL q H := Nat.one_le_two_pow
  have hpowI : 2 ^ Lr * 2 ^ (Lin + 1 + Prop21.addrExp q H) =
      2 ^ (1 + Prop21.addrExp q H) * (2 ^ Lr * 2 ^ Lin) := by
    rw [show Lin + 1 + Prop21.addrExp q H = (1 + Prop21.addrExp q H) + Lin by omega, pow_add]; ring
  have h6uu : 3 * 2 ^ Round.hcL q H * 2 ^ (1 + Prop21.addrExp q H) =
      6 * 2 ^ (2 * Depth.uu q (Depth.kk q - H)) :=
    Prop21.three_mul_hcL_mul_two_pow_succ_addrExp hq hHle
  refine ⟨?_, ?_, ?_⟩
  · clear htofN hopN
    have hpackScr : packCallScrNC q H ch.scrN Lr Lc Lin ≤
        (chRef.cost.W_loc + Prop21.Mgrp q (Depth.kk q - H) +
          5 * Prop21.qSz q (Depth.kk q - H) ^ 2 +
          (14 + detScheduleBanks.C_anc) * Prop21.wLevH detScheduleBanks.bank hq (H + 1) + 3) +
        (4 * chRef.cost.indOps + 1) * (2 ^ Lr * 2 ^ (Lin + 1 + Prop21.addrExp q H)) +
        (4 * chRef.cost.readTot + 2 * Prop21.wLevH detScheduleBanks.bank hq (H + 1) + 2) * 2 ^ Lc := by
      rw [packCallScrNC_eq hq hH1 hHle ch.scrN_eq]
      exact Prop21.packCallScrN_le (hH := hHle) chRef Lr Lc Lin
    rw [hpowI] at hpackScr
    have hA_le_uu : 2 ^ (1 + Prop21.addrExp q H) ≤ 2 * 2 ^ (2 * Depth.uu q (Depth.kk q - H)) := by
      rw [pow_add, pow_one, ← Prop21.two_pow_hcL_mul_two_pow_addrExp hq hHle]
      exact Nat.mul_le_mul_left 2 (Nat.le_mul_of_pos_left _ hs_pos)
    have hind_coeff :
        (4 * chRef.cost.indOps + 1) * 2 ^ (1 + Prop21.addrExp q H) + 2 ≤
          4 * (Prop21.packedStepCost polyWalshCoherentSeedFamC detScheduleBanks hq H hH1 hHk chRef.cost).indOps := by
      dsimp only [Prop21.packedStepCost]
      have h1 : (4 * chRef.cost.indOps + 1) * 2 ^ (1 + Prop21.addrExp q H) ≤
          (4 * chRef.cost.indOps + 1) * (2 * 2 ^ (2 * Depth.uu q (Depth.kk q - H))) :=
        Nat.mul_le_mul_left _ hA_le_uu
      have h2 : (4 * chRef.cost.indOps + 1) * (2 * 2 ^ (2 * Depth.uu q (Depth.kk q - H))) =
          8 * (2 ^ (2 * Depth.uu q (Depth.kk q - H)) * chRef.cost.indOps) +
            2 * 2 ^ (2 * Depth.uu q (Depth.kk q - H)) := by ring
      have h3 : 4 * (1 + 6 * 2 ^ (2 * Depth.uu q (Depth.kk q - H)) * (chRef.cost.indOps + 1)) =
          4 + 24 * (2 ^ (2 * Depth.uu q (Depth.kk q - H)) * chRef.cost.indOps) +
            24 * 2 ^ (2 * Depth.uu q (Depth.kk q - H)) := by ring
      omega
    have hI :
        (4 * chRef.cost.indOps + 1) * (2 ^ (1 + Prop21.addrExp q H) * (2 ^ Lr * 2 ^ Lin)) +
          2 * (2 ^ Lr * 2 ^ Lin) ≤
        4 * (Prop21.packedStepCost polyWalshCoherentSeedFamC detScheduleBanks hq H hH1 hHk chRef.cost).indOps *
          (2 ^ Lr * 2 ^ Lin) := by
      have hfac :
          (4 * chRef.cost.indOps + 1) * (2 ^ (1 + Prop21.addrExp q H) * (2 ^ Lr * 2 ^ Lin)) +
            2 * (2 ^ Lr * 2 ^ Lin) =
          ((4 * chRef.cost.indOps + 1) * 2 ^ (1 + Prop21.addrExp q H) + 2) * (2 ^ Lr * 2 ^ Lin) := by ring
      rw [hfac]; exact Nat.mul_le_mul_right _ hind_coeff
    have hrt_coeff :
        (4 * chRef.cost.readTot + 2 * Prop21.wLevH detScheduleBanks.bank hq (H + 1) + 2) +
          ((polyWalshCoherentSeedFamC.fam q).r H + 2) ≤
          4 * (Prop21.packedStepCost polyWalshCoherentSeedFamC detScheduleBanks hq H hH1 hHk chRef.cost).readTot := by
      dsimp only [Prop21.packedStepCost]
      have h1 : 4 * (3 * 2 ^ Round.hcL q H *
              (chRef.cost.readTot + 6 * Prop21.wLevH detScheduleBanks.bank hq (H + 1) + 4) +
            2 * ((polyWalshCoherentSeedFamC.fam q).r H + 2)) =
          12 * (2 ^ Round.hcL q H * chRef.cost.readTot) +
          72 * (2 ^ Round.hcL q H * Prop21.wLevH detScheduleBanks.bank hq (H + 1)) +
          48 * 2 ^ Round.hcL q H + 8 * ((polyWalshCoherentSeedFamC.fam q).r H + 2) := by ring
      have h2 : chRef.cost.readTot ≤ 2 ^ Round.hcL q H * chRef.cost.readTot :=
        Nat.le_mul_of_pos_left _ hs_pos
      have h3 : Prop21.wLevH detScheduleBanks.bank hq (H + 1) ≤
          2 ^ Round.hcL q H * Prop21.wLevH detScheduleBanks.bank hq (H + 1) :=
        Nat.le_mul_of_pos_left _ hs_pos
      omega
    have hC :
        (4 * chRef.cost.readTot + 2 * Prop21.wLevH detScheduleBanks.bank hq (H + 1) + 2) * 2 ^ Lc +
          ((polyWalshCoherentSeedFamC.fam q).r H + 2) * 2 ^ Lc ≤
        4 * (Prop21.packedStepCost polyWalshCoherentSeedFamC detScheduleBanks hq H hH1 hHk chRef.cost).readTot *
          2 ^ Lc := by
      have hfac :
          (4 * chRef.cost.readTot + 2 * Prop21.wLevH detScheduleBanks.bank hq (H + 1) + 2) * 2 ^ Lc +
            ((polyWalshCoherentSeedFamC.fam q).r H + 2) * 2 ^ Lc =
          ((4 * chRef.cost.readTot + 2 * Prop21.wLevH detScheduleBanks.bank hq (H + 1) + 2) +
            ((polyWalshCoherentSeedFamC.fam q).r H + 2)) * 2 ^ Lc := by ring
      rw [hfac]; exact Nat.mul_le_mul_right _ hrt_coeff
    have hW_eq : (Prop21.packedStepCost polyWalshCoherentSeedFamC detScheduleBanks hq H hH1 hHk chRef.cost).W_loc =
        chRef.cost.W_loc + Prop21.Mgrp q (Depth.kk q - H) + 5 * Prop21.qSz q (Depth.kk q - H) ^ 2 +
        (14 + detScheduleBanks.C_anc) * Prop21.wLevH detScheduleBanks.bank hq (H + 1) +
        2 * Fintype.card (Prog.WN (Round.hcL q H) (Round.jcL q H)
          (Round.WW4 (Round.gridExp q) (Round.hcL q) (Round.jcL q) H)) +
        4 * Round.hcL q H + 2 * polyWalshCoherentSeedFamC.C_seed * (q + 1) ^ 4 + 58 := rfl
    rw [hW_eq]; omega
  · clear hscrN hopN
    rw [hpowI] at htofN
    have hT_exp :
        3 * 2 ^ Round.hcL q H *
          ((chRef.cost.T_loc + 2 * Prop21.Mgrp q (Depth.kk q - H) +
              2 * Prop21.qSz q (Depth.kk q - H) ^ 2 +
              (12 + 4 * detScheduleBanks.C_anc) * Prop21.wLevH detScheduleBanks.bank hq (H + 1)) +
            (8 * chRef.cost.indOps + 6) * (2 ^ (1 + Prop21.addrExp q H) * (2 ^ Lr * 2 ^ Lin)) +
            (4 * chRef.cost.readTot + 4 * Prop21.wLevH detScheduleBanks.bank hq (H + 1) + 6) * 2 ^ Lc) +
        2 ^ Round.hcL q H * (50 * Round.hcL q H + 6 * Round.jcL q H +
          16 * Fintype.card (Prog.WN (Round.hcL q H) (Round.jcL q H)
            (Round.WW4 (Round.gridExp q) (Round.hcL q) (Round.jcL q) H)) + 350) +
        6 * 2 ^ Round.hcL q H * 1 * Prop21.wLevH detScheduleBanks.bank hq (H + 1) +
        2 * polyWalshCoherentSeedFamC.C_seed * (q + 1) ^ 4 + 28 +
        2 * (2 ^ Lr * 2 ^ Lin) +
        4 * ((polyWalshCoherentSeedFamC.fam q).r H + 2) * 2 ^ Lc =
        (Prop21.packedStepCost polyWalshCoherentSeedFamC detScheduleBanks hq H hH1 hHk chRef.cost).T_loc +
        ((3 * 2 ^ Round.hcL q H * 2 ^ (1 + Prop21.addrExp q H)) * (8 * chRef.cost.indOps + 6) + 2) *
          (2 ^ Lr * 2 ^ Lin) +
        (3 * 2 ^ Round.hcL q H *
            (4 * chRef.cost.readTot + 4 * Prop21.wLevH detScheduleBanks.bank hq (H + 1) + 6) +
          4 * ((polyWalshCoherentSeedFamC.fam q).r H + 2)) * 2 ^ Lc := by
      dsimp only [Prop21.packedStepCost]; ring
    rw [hT_exp, h6uu] at htofN
    have hI :
        (6 * 2 ^ (2 * Depth.uu q (Depth.kk q - H)) * (8 * chRef.cost.indOps + 6) + 2) *
          (2 ^ Lr * 2 ^ Lin) ≤
        8 * (Prop21.packedStepCost polyWalshCoherentSeedFamC detScheduleBanks hq H hH1 hHk chRef.cost).indOps *
          (2 ^ Lr * 2 ^ Lin) := by
      refine Nat.mul_le_mul_right _ ?_
      dsimp only [Prop21.packedStepCost]
      have h1 : 6 * 2 ^ (2 * Depth.uu q (Depth.kk q - H)) * (8 * chRef.cost.indOps + 6) + 2 =
          48 * 2 ^ (2 * Depth.uu q (Depth.kk q - H)) * chRef.cost.indOps +
            36 * 2 ^ (2 * Depth.uu q (Depth.kk q - H)) + 2 := by ring
      have h2 : 8 * (1 + 6 * 2 ^ (2 * Depth.uu q (Depth.kk q - H)) * (chRef.cost.indOps + 1)) =
          48 * 2 ^ (2 * Depth.uu q (Depth.kk q - H)) * chRef.cost.indOps +
            48 * 2 ^ (2 * Depth.uu q (Depth.kk q - H)) + 8 := by ring
      omega
    have hC :
        (3 * 2 ^ Round.hcL q H *
            (4 * chRef.cost.readTot + 4 * Prop21.wLevH detScheduleBanks.bank hq (H + 1) + 6) +
          4 * ((polyWalshCoherentSeedFamC.fam q).r H + 2)) * 2 ^ Lc ≤
        4 * (Prop21.packedStepCost polyWalshCoherentSeedFamC detScheduleBanks hq H hH1 hHk chRef.cost).readTot *
          2 ^ Lc := by
      refine Nat.mul_le_mul_right _ ?_
      dsimp only [Prop21.packedStepCost]
      have h1 : 3 * 2 ^ Round.hcL q H *
              (4 * chRef.cost.readTot + 4 * Prop21.wLevH detScheduleBanks.bank hq (H + 1) + 6) +
            4 * ((polyWalshCoherentSeedFamC.fam q).r H + 2) =
          12 * (2 ^ Round.hcL q H * chRef.cost.readTot) +
          12 * (2 ^ Round.hcL q H * Prop21.wLevH detScheduleBanks.bank hq (H + 1)) +
          18 * 2 ^ Round.hcL q H + 4 * ((polyWalshCoherentSeedFamC.fam q).r H + 2) := by ring
      have h2 : 4 * (3 * 2 ^ Round.hcL q H *
              (chRef.cost.readTot + 6 * Prop21.wLevH detScheduleBanks.bank hq (H + 1) + 4) +
            2 * ((polyWalshCoherentSeedFamC.fam q).r H + 2)) =
          12 * (2 ^ Round.hcL q H * chRef.cost.readTot) +
          72 * (2 ^ Round.hcL q H * Prop21.wLevH detScheduleBanks.bank hq (H + 1)) +
          48 * 2 ^ Round.hcL q H + 8 * ((polyWalshCoherentSeedFamC.fam q).r H + 2) := by ring
      omega
    omega
  · clear hscrN htofN
    set I : ℝ := (2 : ℝ) ^ Lr * (2 : ℝ) ^ Lin
    set C : ℝ := (2 : ℝ) ^ Lc
    set X : ℝ := ((2 : ℝ) ^ Lr * (2 : ℝ) ^ Lc) / Real.logb 2 (2 + (2 : ℝ) ^ Lc) * (2 : ℝ) ^ Lin
    set sJ : ℝ := (2 ^ Round.hcL q H : ℝ)
    set U2 : ℝ := (2 : ℝ) ^ (2 * Depth.uu q (Depth.kk q - H))
    have hI_nn : 0 ≤ I := by positivity
    have hU2_nn : 0 ≤ U2 := by positivity
    have hpowI_R : (2 : ℝ) ^ Lr * (2 : ℝ) ^ (Lin + 1 + Prop21.addrExp q H) =
        (2 : ℝ) ^ (1 + Prop21.addrExp q H) * I := by
      dsimp only [I]
      rw [show Lin + 1 + Prop21.addrExp q H = (1 + Prop21.addrExp q H) + Lin by omega, pow_add]; ring
    have h6uu_R : 3 * sJ * (2 : ℝ) ^ (1 + Prop21.addrExp q H) = 6 * U2 := by
      dsimp only [sJ, U2]; exact_mod_cast h6uu
    have hG_cast : ((Prop21.packedStepCost polyWalshCoherentSeedFamC detScheduleBanks hq H hH1 hHk chRef.cost).G_loc : ℝ) =
        3 * sJ * ((chRef.cost.G_loc : ℝ) +
          4 * (Prop21.Mgrp q (Depth.kk q - H) : ℝ) +
          40 * (Prop21.qSz q (Depth.kk q - H) : ℝ) ^ 2 +
          (126 + 36 * (detScheduleBanks.C_anc : ℝ)) *
            (Prop21.wLevH detScheduleBanks.bank hq (H + 1) : ℝ) +
          6 * (detScheduleBanks.C_anc : ℝ) *
            ((detScheduleBanks.bank hq (Depth.kk q - H) (by omega)).Rb : ℝ) *
            (Prop21.Mgrp q (Depth.kk q - H) : ℝ) + 9) +
        sJ * (272 * (Round.hcL q H : ℝ) + 24 * (Round.jcL q H : ℝ) +
          48 * (Fintype.card (Prog.WN (Round.hcL q H) (Round.jcL q H)
            (Round.WW4 (Round.gridExp q) (Round.hcL q) (Round.jcL q) H)) : ℝ) + 1519) +
        18 * sJ * (1 : ℝ) * (Prop21.wLevH detScheduleBanks.bank hq (H + 1) : ℝ) +
        2 * (polyWalshCoherentSeedFamC.C_seed : ℝ) * ((q : ℝ) + 1) ^ 4 + 88 := by
      dsimp only [Prop21.packedStepCost, sJ]; push_cast; ring
    have hRT_eq :
        3 * sJ * (120 * ((chRef.cost.readTot + 6 * Prop21.wLevH detScheduleBanks.bank hq (H + 1) + 4 : ℕ) : ℝ) * C) +
        120 * (2 * ((polyWalshCoherentSeedFamC.fam q).r H + 2 : ℕ) : ℝ) * C =
        120 * ((Prop21.packedStepCost polyWalshCoherentSeedFamC detScheduleBanks hq H hH1 hHk chRef.cost).readTot : ℝ) * C := by
      dsimp only [Prop21.packedStepCost, sJ]; push_cast; ring
    have hRP_eq :
        3 * sJ * (96 * ((chRef.cost.readProd * 2 ^ (1 + Prop21.addrExp q H) +
            6 * (2 * Prop21.wLevH detScheduleBanks.bank hq (H + 1) + 1) : ℕ) : ℝ) * X) +
        96 * (4 * ((polyWalshCoherentSeedFamC.fam q).r H : ℕ) : ℝ) * X =
        96 * ((Prop21.packedStepCost polyWalshCoherentSeedFamC detScheduleBanks hq H hH1 hHk chRef.cost).readProd : ℝ) * X := by
      dsimp only [Prop21.packedStepCost]; push_cast
      calc 3 * sJ * (96 * ((chRef.cost.readProd : ℝ) * (2 : ℝ) ^ (1 + Prop21.addrExp q H) +
              6 * (2 * (Prop21.wLevH detScheduleBanks.bank hq (H + 1) : ℝ) + 1)) * X) +
            96 * (4 * ((polyWalshCoherentSeedFamC.fam q).r H : ℝ)) * X
          = 96 * ((3 * sJ * (2 : ℝ) ^ (1 + Prop21.addrExp q H)) * (chRef.cost.readProd : ℝ) +
              18 * sJ * (2 * (Prop21.wLevH detScheduleBanks.bank hq (H + 1) : ℝ) + 1) +
              4 * ((polyWalshCoherentSeedFamC.fam q).r H : ℝ)) * X := by ring
        _ = 96 * (6 * U2 * (chRef.cost.readProd : ℝ) +
              18 * sJ * (2 * (Prop21.wLevH detScheduleBanks.bank hq (H + 1) : ℝ) + 1) +
              4 * ((polyWalshCoherentSeedFamC.fam q).r H : ℝ)) * X := by rw [h6uu_R]
        _ = _ := rfl
    have hI_le :
        3 * sJ * ((32 * (chRef.cost.indOps : ℝ) + 6) * ((2 : ℝ) ^ (1 + Prop21.addrExp q H) * I)) + 6 * I ≤
        32 * ((Prop21.packedStepCost polyWalshCoherentSeedFamC detScheduleBanks hq H hH1 hHk chRef.cost).indOps : ℝ) * I := by
      have hlhs :
          3 * sJ * ((32 * (chRef.cost.indOps : ℝ) + 6) * ((2 : ℝ) ^ (1 + Prop21.addrExp q H) * I)) + 6 * I =
          ((3 * sJ * (2 : ℝ) ^ (1 + Prop21.addrExp q H)) * (32 * (chRef.cost.indOps : ℝ) + 6) + 6) * I := by ring
      have hrhs :
          32 * ((Prop21.packedStepCost polyWalshCoherentSeedFamC detScheduleBanks hq H hH1 hHk chRef.cost).indOps : ℝ) * I =
          (32 + 192 * U2 * (chRef.cost.indOps : ℝ) + 192 * U2) * I := by
        dsimp only [Prop21.packedStepCost, U2]; push_cast; ring
      rw [hlhs, h6uu_R, hrhs]
      have hdiff : (32 + 192 * U2 * (chRef.cost.indOps : ℝ) + 192 * U2) -
          (6 * U2 * (32 * (chRef.cost.indOps : ℝ) + 6) + 6) = 26 + 156 * U2 := by ring
      exact mul_le_mul_of_nonneg_right (by linarith) hI_nn
    have hDist :
        ∀ a b c d : ℝ, 3 * sJ * (a + b + c + d) =
          3 * sJ * a + 3 * sJ * b + 3 * sJ * c + 3 * sJ * d := fun a b c d => by ring
    have hopN' : (G_val : ℝ) ≤
        3 * sJ * (((chRef.cost.G_loc : ℝ) +
            4 * (Prop21.Mgrp q (Depth.kk q - H) : ℝ) +
            40 * (Prop21.qSz q (Depth.kk q - H) : ℝ) ^ 2 +
            (126 + 36 * (detScheduleBanks.C_anc : ℝ)) *
              (Prop21.wLevH detScheduleBanks.bank hq (H + 1) : ℝ) +
            6 * (detScheduleBanks.C_anc : ℝ) *
              ((detScheduleBanks.bank hq (Depth.kk q - H) (by omega)).Rb : ℝ) *
              (Prop21.Mgrp q (Depth.kk q - H) : ℝ) + 9) +
          (32 * (chRef.cost.indOps : ℝ) + 6) * ((2 : ℝ) ^ (1 + Prop21.addrExp q H) * I) +
          120 * ((chRef.cost.readTot + 6 * Prop21.wLevH detScheduleBanks.bank hq (H + 1) + 4 : ℕ) : ℝ) * C +
          96 * ((chRef.cost.readProd * 2 ^ (1 + Prop21.addrExp q H) +
              6 * (2 * Prop21.wLevH detScheduleBanks.bank hq (H + 1) + 1) : ℕ) : ℝ) * X) +
        sJ * (272 * (Round.hcL q H : ℝ) + 24 * (Round.jcL q H : ℝ) +
          48 * (Fintype.card (Prog.WN (Round.hcL q H) (Round.jcL q H)
            (Round.WW4 (Round.gridExp q) (Round.hcL q) (Round.jcL q) H)) : ℝ) + 1519) +
        18 * sJ * (1 : ℝ) * (Prop21.wLevH detScheduleBanks.bank hq (H + 1) : ℝ) +
        2 * (polyWalshCoherentSeedFamC.C_seed : ℝ) * ((q : ℝ) + 1) ^ 4 + 88 +
        6 * I +
        120 * (2 * ((polyWalshCoherentSeedFamC.fam q).r H + 2 : ℕ) : ℝ) * C +
        96 * (4 * ((polyWalshCoherentSeedFamC.fam q).r H : ℕ) : ℝ) * X := by
      rw [hpowI_R] at hopN
      simpa only [I, C, X, sJ, Nat.cast_one] using hopN
    rw [hDist] at hopN'
    change (G_val : ℝ) ≤
      ((Prop21.packedStepCost polyWalshCoherentSeedFamC detScheduleBanks hq H hH1 hHk chRef.cost).G_loc : ℝ) +
      32 * ((Prop21.packedStepCost polyWalshCoherentSeedFamC detScheduleBanks hq H hH1 hHk chRef.cost).indOps : ℝ) * I +
      120 * ((Prop21.packedStepCost polyWalshCoherentSeedFamC detScheduleBanks hq H hH1 hHk chRef.cost).readTot : ℝ) * C +
      96 * ((Prop21.packedStepCost polyWalshCoherentSeedFamC detScheduleBanks hq H hH1 hHk chRef.cost).readProd : ℝ) * X
    rw [hG_cast, ← hRT_eq, ← hRP_eq]
    linarith

private lemma elemLevel_upto_succ_scrN {q : ℕ} (hq : 4095 ≤ q) {H : ℕ} (hH1 : 1 ≤ H)
    (hHk : H + 1 ≤ Depth.kk q + 1) :
    (Prop21.elemLevel_upto polyWalshCoherentSeedFamC detScheduleBanks hq (H + 1) (by omega) hHk).scrN =
      Prop21.packedLevelScrN polyWalshCoherentSeedFamC detScheduleBanks hq hH1 hHk
        (Prop21.elemLevel_upto polyWalshCoherentSeedFamC detScheduleBanks hq H hH1 (by omega)).scrN := by
  obtain ⟨H', rfl⟩ : ∃ H', H = H' + 1 := ⟨H - 1, by omega⟩
  rfl

/-- **Pure computable inductive packed recursive `DescLevel` step (`descLevel_succ`)**. -/
def descLevel_succ (q : ℕ) (hq : 4095 ≤ q) (pub : PublicLevelData q)
    {H : ℕ} (hH1 : 1 ≤ H) (hHk : H + 1 ≤ Depth.kk q + 1)
    (ch : DescLevel q hq pub H hH1 (by omega)) :
    DescLevel q hq pub (H + 1) (by omega) hHk where
  mat := packedLevelMatComp q hq pub hH1 (by omega) ch.mat
  scrN := packedLevelScrNC q H ch.scrN
  buildDesc := fun _ _ _ P {_} [_] W => packedLevelBuildDesc q hq pub hH1 hHk ch P W
  scrN_eq := fun Lr Lc Lin => by
    rw [elemLevel_upto_succ_scrN hq hH1 hHk]
    exact packedLevelScrNC_eq hq hH1 hHk ch.scrN_eq Lr Lc Lin
  buildDesc_noCrossDep := fun _ _ _ P {_} [_] W =>
    packedLevelBuildDesc_noCrossDep q hq pub hH1 hHk ch P W
  buildDesc_elem := fun _ _ _ P {_} [_] [_] W =>
    packedLevelBuildDesc_elem q hq pub hH1 hHk ch P W
  buildDesc_bounds := fun _ _ _ P {_} [_] [_] W => by
    rw [Prop21.elemLevel_upto_succ_cost polyWalshCoherentSeedFamC detScheduleBanks hq hH1 hHk]
    exact packedLevelBuildDesc_bounds q hq pub hH1 hHk ch P W
  buildDesc_records := fun hpub _ _ _ P {_} [_] [_] W {_} [_] [_] E hE => by
    unfold packedLevelBuildDesc
    let NW := packNodeWiresOfLevC hq hH1 (by omega) ch.scrN W
    have hrec := records_nodeAssembleDesc (hq := hq) (hh := by omega) NW P
      (packedSlotQC q hq pub hH1 (by omega) ch.mat P)
      (fun _ _ => PackCallWiresC.packedChildCallDesc_noCrossDep (by omega) ch _ P _)
      (fun τ d => packedSlotCallDesc_spec q hq hpub hH1 (by omega) ch NW P τ d) E
      (fun z k hzk => packNodeWiresOfLevC_good hq hH1 (by omega) ch.scrN W (hE z k hzk))
    have htau : 3 * 2 ^ Round.hcL q H *
        (wLevHC q (H + 1) + Prop21.tauRec detScheduleBanks hq H) =
        Prop21.tauRec detScheduleBanks hq (H + 1) := by
      rw [wLevHC_eq_wLevH hq (H + 1), ← Prop21.tauRec_succ_eq_hcL detScheduleBanks hq hH1 hHk]
    rw [pendAll_packNodeWiresOfLevC q hq pub hH1 (by omega) ch W P, htau] at hrec
    exact hrec

/-- **Pure computable recursive `DescLevel` family** built by height induction from `descLevel_one`
(`H = 1`) and `descLevel_succ` (`H → H + 1`) up to height `Depth.kk q + 1`. -/
def descLevel_upto (q : ℕ) (hq : 4095 ≤ q) (pub : PublicLevelData q) :
    ∀ (H : ℕ) (hH1 : 1 ≤ H) (hHk : H ≤ Depth.kk q + 1), DescLevel q hq pub H hH1 hHk
  | 0, hH1, _ => absurd hH1 (by omega)
  | 1, _, _ => descLevel_one q hq pub
  | H + 2, _, hHk =>
      descLevel_succ q hq pub (by omega) hHk
        (descLevel_upto q hq pub (H + 1) (by omega) (by omega))

lemma descLevel_upto_one (q : ℕ) (hq : 4095 ≤ q) (pub : PublicLevelData q) :
    descLevel_upto q hq pub 1 (by omega) (by omega) = descLevel_one q hq pub := rfl

lemma descLevel_upto_succ (q : ℕ) (hq : 4095 ≤ q) (pub : PublicLevelData q)
    {H : ℕ} (hH1 : 1 ≤ H) (hHk : H + 1 ≤ Depth.kk q + 1) :
    descLevel_upto q hq pub (H + 1) (by omega) hHk =
      descLevel_succ q hq pub hH1 hHk (descLevel_upto q hq pub H hH1 (by omega)) := by
  obtain ⟨H', rfl⟩ : ∃ H', H = H' + 1 := ⟨H - 1, by omega⟩
  rfl

end PackedLevelDesc

/-! ### Part 7.5: Computable Root Selection Wrapper (`rootSelectDesc`, `rootSelectDesc_spec`) -/

section RootSelectDesc

/-- Computable persistent wire type of the root selection circuit (using `concWorkC q`). -/
abbrev RootPersC (q L : ℕ) : Type :=
  Fin 2 ⊕ (Fin L ⊕ (Fin q ⊕ Fin (concWorkC q)))

/-- Computable structured temporary wire layout for the root selection circuit (mirroring
`Prop21.RootTmp` using `wLevHC` and `nTrHC`). -/
abbrev RootTmpC (q Lr Lc scrRoot : ℕ) : Type :=
  ((Unit ⊕ Unit ⊕ Unit) ⊕ (Bits (Fin Lr) ⊕ Bits (Fin Lc))) ⊕
  (((Bits (Fin Lr) × Fin (wLevHC q (Depth.kk q + 1))) ⊕
    (Bits (Fin Lc) × Fin (wLevHC q (Depth.kk q + 1)))) ⊕
   ((Fin (nTrHC q (Depth.kk q + 1)) × Fin 3 ×
      Fin (wLevHC q (Depth.kk q + 1) + wLevHC q (Depth.kk q + 1))) ⊕
    Fin scrRoot))

/-- Exact computable temporary wire count of `RootTmpC q Lr Lc scrRoot`. -/
def rootTmpNC (q Lr Lc scrRoot : ℕ) : ℕ :=
  let w0 := wLevHC q (Depth.kk q + 1)
  let nTr0 := nTrHC q (Depth.kk q + 1)
  ((1 + (1 + 1)) + (2 ^ Lr + 2 ^ Lc)) +
  ((2 ^ Lr * w0 + 2 ^ Lc * w0) + (nTr0 * (3 * (w0 + w0)) + scrRoot))

/-- Canonical computable linear equivalence `RootTmpC q Lr Lc scrRoot ≃ Fin (rootTmpNC ...)`. -/
def eRootTmpC (q Lr Lc scrRoot : ℕ) :
    RootTmpC q Lr Lc scrRoot ≃ Fin (rootTmpNC q Lr Lc scrRoot) :=
  let w0 := wLevHC q (Depth.kk q + 1)
  let nTr0 := nTrHC q (Depth.kk q + 1)
  let eLr := (Prop21.bitsEquivFin Lr).symm
  let eLc := (Prop21.bitsEquivFin Lc).symm
  sumEquivC
    (sumEquivC
      (sumEquivC unitEquivFinOneC (sumEquivC unitEquivFinOneC unitEquivFinOneC))
      (sumEquivC eLr eLc))
    (sumEquivC
      (sumEquivC
        (prodEquivC eLr (Equiv.refl (Fin w0)))
        (prodEquivC eLc (Equiv.refl (Fin w0))))
      (sumEquivC
        (prodEquivC (Equiv.refl (Fin nTr0))
          (prodEquivC (Equiv.refl (Fin 3)) (Equiv.refl (Fin (w0 + w0)))))
        (Equiv.refl (Fin scrRoot))))

lemma rootTmpNC_eq_card {q : ℕ} (hq : 4095 ≤ q) (Lr Lc scrRoot : ℕ) :
    rootTmpNC q Lr Lc scrRoot =
      3 + 2 ^ Lr + 2 ^ Lc +
      2 ^ Lr * Prop21.wLevH detScheduleBanks.bank hq (Depth.kk q + 1) +
      2 ^ Lc * Prop21.wLevH detScheduleBanks.bank hq (Depth.kk q + 1) +
      Prop21.nTrH hq (Depth.kk q + 1) * 3 *
        (Prop21.wLevH detScheduleBanks.bank hq (Depth.kk q + 1) +
         Prop21.wLevH detScheduleBanks.bank hq (Depth.kk q + 1)) +
      scrRoot := by
  unfold rootTmpNC
  dsimp only
  rw [wLevHC_eq_wLevH hq (Depth.kk q + 1), nTrHC_eq hq (Depth.kk q + 1)]
  ring

/-- Full structured computable wire type before flattening temporaries to `Fin t`. -/
abbrev RootWireC (q L Lr Lc scrRoot : ℕ) : Type :=
  RootPersC q L ⊕ RootTmpC q Lr Lc scrRoot

section RootWiresC

variable {q L scrRoot : ℕ}

local notation "Lr0" => (L + 1) / 2
local notation "Lc0" => L / 2
local notation "w0C" => wLevHC q (Depth.kk q + 1)
local notation "nTr0C" => nTrHC q (Depth.kk q + 1)
local notation "RWC" => RootWireC q L Lr0 Lc0 scrRoot

/-- Persistent mode wires `μ : Fin 2 → RWC`. -/
def rwMuC (b : Fin 2) : RWC := .inl (.inl b)
/-- Persistent raw label wires `Fin L → RWC`. -/
def rwLabRawC (i : Fin L) : RWC := .inl (.inr (.inl i))
/-- Split label register `Fin (Lr + Lc) → RWC`. -/
def rwLabRCC (i : Fin (Lr0 + Lc0)) : RWC := rwLabRawC (Prop21.eRootLab L i)
/-- Row label register `Fin Lr → RWC`. -/
def rwLabRC (i : Fin Lr0) : RWC := rwLabRCC (Fin.castAdd Lc0 i)
/-- Column label register `Fin Lc → RWC`. -/
def rwLabCC (j : Fin Lc0) : RWC := rwLabRCC (Fin.natAdd Lr0 j)
/-- Persistent target wires mapped from `PWC q (kk q + 1) = WWLC q ⊕ Round.DWL q` via `eIfaceC'`. -/
def rwTargC (hq : 4095 ≤ q) (v : PWC q (Depth.kk q + 1)) : RWC :=
  .inl (.inr (.inr (eIfaceC' hq v)))
/-- Temporary direction wire `adj`. -/
def rwAdjC : RWC := .inr (.inl (.inl (.inl ())))
/-- Temporary enable wire `en`. -/
def rwEnC : RWC := .inr (.inl (.inl (.inr (.inl ()))))
/-- Shared DFS accumulator `acc`. -/
def rwAccC : RWC := .inr (.inl (.inl (.inr (.inr ()))))
/-- Row one-hot indicator register `er`. -/
def rwErC (r : Bits (Fin Lr0)) : RWC := .inr (.inl (.inr (.inl r)))
/-- Column one-hot indicator register `ec`. -/
def rwEcC (c : Bits (Fin Lc0)) : RWC := .inr (.inl (.inr (.inr c)))
/-- Shared row copy bank `ba`. -/
def rwBaC (p : Bits (Fin Lr0) × Fin w0C) : RWC := .inr (.inr (.inl (.inl p)))
/-- Shared column copy bank `bb`. -/
def rwBbC (p : Bits (Fin Lc0) × Fin w0C) : RWC := .inr (.inr (.inl (.inr p)))
/-- Root pending phase-state registers `res`. -/
def rwResC (i : Fin nTr0C) (d : Fin 3) (β : Fin (w0C + w0C)) : RWC :=
  .inr (.inr (.inr (.inl (i, d, β))))
/-- Level scratch register `levScr`. -/
def rwLevScrC (s : Fin scrRoot) : RWC := .inr (.inr (.inr (.inr s)))

lemma rwLabRCC_injective : Function.Injective (rwLabRCC (q := q) (L := L) (scrRoot := scrRoot)) := by
  intro a b h
  simp only [rwLabRCC, rwLabRawC, Sum.inl.injEq, Sum.inr.injEq] at h
  exact (Prop21.eRootLab L).injective h

lemma rwLabRC_injective : Function.Injective (rwLabRC (q := q) (L := L) (scrRoot := scrRoot)) :=
  (rwLabRCC_injective (q := q) (L := L) (scrRoot := scrRoot)).comp (Fin.castAdd_injective Lr0 Lc0)

lemma rwLabCC_injective : Function.Injective (rwLabCC (q := q) (L := L) (scrRoot := scrRoot)) :=
  (rwLabRCC_injective (q := q) (L := L) (scrRoot := scrRoot)).comp (Fin.natAdd_injective Lc0 Lr0)

lemma rwLabRC_ne_rwLabCC (i : Fin Lr0) (j : Fin Lc0) : (rwLabRC i : RWC) ≠ rwLabCC j := by
  intro h
  have h1 := rwLabRCC_injective h
  have hval := congrArg Fin.val h1
  simp only [Fin.val_castAdd, Fin.val_natAdd] at hval
  omega

lemma rwTargC_injective (hq : 4095 ≤ q) :
    Function.Injective (rwTargC (q := q) (L := L) (scrRoot := scrRoot) hq) := by
  intro a b h
  simp only [rwTargC, Sum.inl.injEq, Sum.inr.injEq] at h
  exact (eIfaceC' hq).injective h

lemma rwErC_injective : Function.Injective (rwErC (q := q) (L := L) (scrRoot := scrRoot)) := by
  intro a b h; simpa only [rwErC, Sum.inr.injEq, Sum.inl.injEq] using h

lemma rwEcC_injective : Function.Injective (rwEcC (q := q) (L := L) (scrRoot := scrRoot)) := by
  intro a b h; simpa only [rwEcC, Sum.inr.injEq, Sum.inl.injEq] using h

lemma rwBaC_injective : Function.Injective (rwBaC (q := q) (L := L) (scrRoot := scrRoot)) := by
  intro a b h; simpa only [rwBaC, Sum.inr.injEq, Sum.inl.injEq] using h

lemma rwBbC_injective : Function.Injective (rwBbC (q := q) (L := L) (scrRoot := scrRoot)) := by
  intro a b h; simpa only [rwBbC, Sum.inr.injEq, Sum.inl.injEq] using h

lemma rwResC_injective (i₁ : Fin nTr0C) (d₁ : Fin 3) (β₁ : Fin (w0C + w0C))
    (i₂ : Fin nTr0C) (d₂ : Fin 3) (β₂ : Fin (w0C + w0C))
    (h : (rwResC i₁ d₁ β₁ : RWC) = rwResC i₂ d₂ β₂) :
    i₁ = i₂ ∧ d₁ = d₂ ∧ β₁ = β₂ := by
  simpa only [rwResC, Sum.inr.injEq, Sum.inl.injEq, Prod.mk.injEq] using h

/-- Pure computable `LevWiresC` placement of the height-`(kk q + 1)` level circuit into `RWC`. -/
def rootLevWiresC (hq : 4095 ≤ q) :
    LevWiresC q (Depth.kk q + 1) Lr0 Lc0 0 scrRoot RWC where
  e
    | .inl (.inl (.inl i)) => rwLabRC i
    | .inl (.inl (.inr (.inl j))) => rwLabCC j
    | .inl (.inl (.inr (.inr k))) => k.elim0
    | .inl (.inr (.inl p)) => rwErC p.1
    | .inl (.inr (.inr (.inl ()))) => rwAdjC
    | .inl (.inr (.inr (.inr ()))) => rwEnC
    | .inr (.inl v) => rwTargC hq v
    | .inr (.inr (.inl (i, d, β))) => rwResC i d β
    | .inr (.inr (.inr s)) => rwLevScrC s
  inj := by
    rintro (((i₁ | j₁ | k₁) | p₁ | (⟨⟩ | ⟨⟩)) | (v₁ | ⟨i₁, d₁, β₁⟩ | s₁))
      (((i₂ | j₂ | k₂) | p₂ | (⟨⟩ | ⟨⟩)) | (v₂ | ⟨i₂, d₂, β₂⟩ | s₂)) h <;>
    first
    | exact k₁.elim0
    | exact k₂.elim0
    | rfl
    | (dsimp only at h; rw [rwLabRC_injective h])
    | (dsimp only at h; exact absurd h (rwLabRC_ne_rwLabCC i₁ j₂))
    | (dsimp only at h; exact absurd h.symm (rwLabRC_ne_rwLabCC i₂ j₁))
    | (dsimp only at h; rw [rwLabCC_injective h])
    | (dsimp only at h; have h1 := rwErC_injective h;
        have h2 : p₁.2 = p₂.2 := funext fun x => x.elim0; rw [Prod.ext h1 h2])
    | (dsimp only at h; rw [rwTargC_injective hq h])
    | (dsimp only at h; obtain ⟨rfl, rfl, rfl⟩ := rwResC_injective _ _ _ _ _ _ h; rfl)
    | (dsimp only at h; simp only [rwLevScrC, Sum.inr.injEq] at h; subst h; rfl)
    | (dsimp only at h;
        simp [rwLabRC, rwLabCC, rwLabRCC, rwLabRawC, rwErC, rwAdjC, rwEnC, rwTargC, rwResC,
          rwLevScrC] at h)

lemma rootLevWiresC_lab_eq (hq : 4095 ≤ q) :
    (rootLevWiresC (q := q) (L := L) (scrRoot := scrRoot) hq).lab = rwLabRCC := by
  funext i
  refine Fin.addCases (m := Lr0 + Lc0) (n := 0) (fun i1 => ?_) (fun k => k.elim0) i
  refine Fin.addCases (m := Lr0) (n := Lc0) (fun ir => ?_) (fun ic => ?_) i1
  · rw [LevWiresC.lab, Fin.append_left, Fin.append_left]; rfl
  · rw [LevWiresC.lab, Fin.append_left, Fin.append_right]; rfl

lemma rootGridWiresC_rw (i : Fin nTr0C) (d : Fin 3) :
    Prop21.RootGridWires (rwErC (q := q) (L := L) (scrRoot := scrRoot))
      rwEcC rwBaC rwBbC rwAccC (rwResC i d) where
  hba := rwBaC_injective
  hbb := rwBbC_injective
  her_r := fun _ _ => by simp [rwErC, rwResC]
  hec_r := fun _ _ => by simp [rwEcC, rwResC]
  her_ba := fun _ _ => by simp [rwErC, rwBaC]
  her_bb := fun _ _ => by simp [rwErC, rwBbC]
  hec_ba := fun _ _ => by simp [rwEcC, rwBaC]
  hec_bb := fun _ _ => by simp [rwEcC, rwBbC]
  hr_ba := fun _ _ => by simp [rwResC, rwBaC]
  hr_bb := fun _ _ => by simp [rwResC, rwBbC]
  hba_bb := fun _ _ => by simp [rwBaC, rwBbC]
  hba_acc := fun _ => by simp [rwBaC, rwAccC]
  hbb_acc := fun _ => by simp [rwBbC, rwAccC]
  hr_acc := fun _ => by simp [rwResC, rwAccC]

/-- Split description lookup table `P_root` passed to `rootLv.buildDesc Lr0 Lc0 0`. -/
def rootPC (xs : Bits (Fin L) → Round.FDesc (polyWalshFamC q) (Depth.kk q + 1))
    (r : Bits (Fin Lr0)) (c : Bits (Fin Lc0)) (_ : Bits (Fin 0)) :
    Round.FDesc (polyWalshFamC q) (Depth.kk q + 1) :=
  xs ((Fin.append r c) ∘ (Prop21.eRootLab L).symm)

lemma rootPC_eval (xs : Bits (Fin L) → Round.FDesc (polyWalshFamC q) (Depth.kk q + 1))
    (z : Bits RWC) (a : Bits (Fin 0)) :
    rootPC xs (z ∘ rwLabRC) (z ∘ rwLabCC) a = xs (z ∘ rwLabRawC) := by
  unfold rootPC
  congr 1
  funext k
  set j := (Prop21.eRootLab L).symm k with hj
  have hkj : Prop21.eRootLab L j = k := Equiv.apply_symm_apply _ k
  simp only [Function.comp_apply, ← hj]
  revert hkj
  refine Fin.addCases (m := Lr0) (n := Lc0) (fun ir hkj => ?_) (fun ic hkj => ?_) j
  · simp [rwLabRC, rwLabRCC, hkj, Fin.append_left]
  · simp [rwLabCC, rwLabRCC, hkj, Fin.append_right]

/-- Pure computable Stage 1a: `modeConvG` + row one-hot decoder. -/
def rootPreBaseC : List (Gate RWC) :=
  Prop21.modeConvG rwMuC rwAdjC rwEnC ++ Circ.decoder Lr0 rwLabRC rwErC

/-- Pure computable Stage 1b: column one-hot decoder. -/
def rootDecCC : List (Gate RWC) :=
  Circ.decoder Lc0 rwLabCC rwEcC

/-- Pure computable Stage 2: sequential `3 * nTr0C` `rootGridPrep` calls preparing all root
pending phase states. -/
def rootGridPrepAllC
    (mat : Round.FDesc (polyWalshFamC q) (Depth.kk q + 1) → Fin nTr0C →
      Matrix (Fin w0C) (Fin w0C) (ZMod 2))
    (xs : Bits (Fin L) → Round.FDesc (polyWalshFamC q) (Depth.kk q + 1)) : List (Gate RWC) :=
  (List.finRange nTr0C ×ˢ List.finRange 3).flatMap fun p =>
    Prop21.rootGridPrep rwErC rwEcC rwBaC rwBbC rwAccC (rwResC p.1 p.2)
      (fun r c => mat (rootPC xs r c Fin.elim0) p.1)

lemma rootPreBaseC_classical :
    ∀ g ∈ (rootPreBaseC (q := q) (L := L) (scrRoot := scrRoot)), Circ.Classical g := by
  intro g hg
  rcases List.mem_append.1 hg with hg | hg
  · exact Prop21.modeConvG_classical _ _ _ g hg
  · exact Circ.decoder_classical _ _ _ g hg

lemma rootDecCC_classical :
    ∀ g ∈ (rootDecCC (q := q) (L := L) (scrRoot := scrRoot)), Circ.Classical g :=
  Circ.decoder_classical _ _ _

lemma rootPreBaseC_elem :
    ∀ g ∈ (rootPreBaseC (q := q) (L := L) (scrRoot := scrRoot)), g.Elem := by
  intro g hg
  rcases List.mem_append.1 hg with hg | hg
  · exact Prop21.modeConvG_elem (by simp [rwMuC, rwAdjC]) (by simp [rwMuC, rwEnC])
      (by simp [rwMuC, rwEnC]) g hg
  · exact Prop21.decoder_elem _ _ _ rwErC_injective
      (fun _ _ => by simp [rwLabRC, rwLabRCC, rwLabRawC, rwErC]) g hg

lemma rootDecCC_elem :
    ∀ g ∈ (rootDecCC (q := q) (L := L) (scrRoot := scrRoot)), g.Elem :=
  Prop21.decoder_elem _ _ _ rwEcC_injective
    (fun _ _ => by simp [rwLabCC, rwLabRCC, rwLabRawC, rwEcC])

lemma rootGridPrepAllC_elem
    (mat : Round.FDesc (polyWalshFamC q) (Depth.kk q + 1) → Fin nTr0C →
      Matrix (Fin w0C) (Fin w0C) (ZMod 2))
    (xs : Bits (Fin L) → Round.FDesc (polyWalshFamC q) (Depth.kk q + 1)) :
    ∀ g ∈ (rootGridPrepAllC (q := q) (L := L) (scrRoot := scrRoot) mat xs), g.Elem := by
  intro g hg
  obtain ⟨p, -, hp⟩ := List.mem_flatMap.1 hg
  exact Prop21.rootGridPrep_elem (rootGridWiresC_rw p.1 p.2) _ g hp

lemma listFn_rootPreBaseC (z : Bits RWC) (hclean : ∀ t, z (.inr t) = false) :
    let z1 := Circ.listFn rootPreBaseC z
    (∀ p, z1 (.inl p) = z (.inl p)) ∧
    z1 rwAdjC = z (rwMuC 1) ∧
    z1 rwEnC = xor (z (rwMuC 0)) (z (rwMuC 1)) ∧
    (∀ r, z1 (rwErC r) = decide (z ∘ rwLabRC = r)) ∧
    (∀ c, z1 (rwEcC c) = false) ∧
    (∀ p, z1 (rwBaC p) = false) ∧
    (∀ p, z1 (rwBbC p) = false) ∧
    z1 rwAccC = false ∧
    (∀ i d β, z1 (rwResC i d β) = false) ∧
    (∀ s, z1 (rwLevScrC s) = false) := by
  have hm := Prop21.listFn_modeConvG
    (μ := rwMuC (q := q) (L := L) (scrRoot := scrRoot)) (adj := rwAdjC) (en := rwEnC)
    (by simp [rwMuC, rwAdjC]) (by simp [rwMuC, rwAdjC])
    (by simp [rwMuC, rwEnC]) (by simp [rwMuC, rwEnC]) (by simp [rwAdjC, rwEnC])
    z (hclean _) (hclean _)
  set z0 := Circ.listFn (Prop21.modeConvG rwMuC rwAdjC rwEnC) z with hz0
  have hz0_off : ∀ v, v ≠ rwAdjC → v ≠ rwEnC → z0 v = z v := fun v ha he => by
    rw [hm, Function.update_of_ne he, Function.update_of_ne ha]
  have hz0_er : ∀ r, z0 (rwErC r) = false := fun r => by
    rw [hz0_off _ (by simp [rwErC, rwAdjC]) (by simp [rwErC, rwEnC])]; exact hclean _
  have hz0_labR : z0 ∘ rwLabRC = z ∘ rwLabRC := funext fun i =>
    hz0_off (rwLabRC i) (by simp [rwLabRC, rwLabRCC, rwLabRawC, rwAdjC])
      (by simp [rwLabRC, rwLabRCC, rwLabRawC, rwEnC])
  obtain ⟨hd1, hd2⟩ := Circ.listFn_decoder Lr0 rwLabRC rwErC rwErC_injective
    (fun _ _ => by simp [rwLabRC, rwLabRCC, rwLabRawC, rwErC]) z0 hz0_er
  have hz1 : Circ.listFn rootPreBaseC z = Circ.listFn (Circ.decoder Lr0 rwLabRC rwErC) z0 := by
    simp [rootPreBaseC, Circ.listFn_append, hz0]
  dsimp only
  rw [hz1]
  refine ⟨fun p => ?_, ?_, ?_, fun r => ?_, fun c => ?_, fun p => ?_, fun p => ?_, ?_,
      fun i d β => ?_, fun s => ?_⟩
  · rw [hd2 _ (fun _ => by simp [rwErC]), hz0_off _ (by simp [rwAdjC]) (by simp [rwEnC])]
  · rw [hd2 _ (fun _ => by simp [rwErC, rwAdjC]), hm,
      Function.update_of_ne (by simp [rwAdjC, rwEnC]), Function.update_self]
  · rw [hd2 _ (fun _ => by simp [rwErC, rwEnC]), hm, Function.update_self]
  · rw [hd1 r, hz0_labR]
  · rw [hd2 _ (fun _ => by simp [rwErC, rwEcC]),
      hz0_off _ (by simp [rwEcC, rwAdjC]) (by simp [rwEcC, rwEnC])]; exact hclean _
  · rw [hd2 _ (fun _ => by simp [rwErC, rwBaC]),
      hz0_off _ (by simp [rwBaC, rwAdjC]) (by simp [rwBaC, rwEnC])]; exact hclean _
  · rw [hd2 _ (fun _ => by simp [rwErC, rwBbC]),
      hz0_off _ (by simp [rwBbC, rwAdjC]) (by simp [rwBbC, rwEnC])]; exact hclean _
  · rw [hd2 _ (fun _ => by simp [rwErC, rwAccC]),
      hz0_off _ (by simp [rwAccC, rwAdjC]) (by simp [rwAccC, rwEnC])]; exact hclean _
  · rw [hd2 _ (fun _ => by simp [rwErC, rwResC]),
      hz0_off _ (by simp [rwResC, rwAdjC]) (by simp [rwResC, rwEnC])]; exact hclean _
  · rw [hd2 _ (fun _ => by simp [rwErC, rwLevScrC]),
      hz0_off _ (by simp [rwLevScrC, rwAdjC]) (by simp [rwLevScrC, rwEnC])]; exact hclean _

lemma supp_preBaseC_good (hq : 4095 ≤ q) :
    ∀ z k, (Circ.listOp (rootPreBaseC (q := q) (L := L) (scrRoot := scrRoot)) *
        cleanEmb (RootPersC q L) (RootTmpC q Lr0 Lc0 scrRoot)) z k ≠ 0 →
      (rootLevWiresC (q := q) (L := L) (scrRoot := scrRoot) hq).Good z ∧
      (∀ c, z (rwEcC c) = false) ∧ (∀ p, z (rwBaC p) = false) ∧
      (∀ p, z (rwBbC p) = false) ∧ z rwAccC = false := by
  intro z k hzk
  rw [Circ.listOp_classical _ rootPreBaseC_classical, cleanEmb, mul_bemb_apply, mono_apply] at hzk
  split_ifs at hzk with hz
  · subst hz
    have hclean : ∀ t, (Sum.elim k (fun _ => false) : Bits RWC) (.inr t) = false := fun _ => rfl
    obtain ⟨hpers, _, _, her, hec, hba, hbb, hacc, hres, hscr⟩ :=
      listFn_rootPreBaseC (Sum.elim k fun _ => false) hclean
    have hlabR : Circ.listFn rootPreBaseC (Sum.elim k fun _ => false) ∘ rwLabRC =
        (Sum.elim k fun _ => false) ∘ rwLabRC := funext fun i => hpers _
    refine ⟨⟨fun r a => ?_, ⟨hres, hscr⟩⟩, hec, hba, hbb, hacc⟩
    have ha : Circ.listFn rootPreBaseC (Sum.elim k fun _ => false) ∘
        (rootLevWiresC (q := q) (L := L) (scrRoot := scrRoot) hq).labIn = a :=
      funext fun x => x.elim0
    show Circ.listFn rootPreBaseC (Sum.elim k fun _ => false) (rwErC r) = _
    rw [her r]
    change decide ((Sum.elim k fun _ => false) ∘ rwLabRC = r) =
      decide (Circ.listFn rootPreBaseC (Sum.elim k fun _ => false) ∘ rwLabRC = r ∧
        Circ.listFn rootPreBaseC (Sum.elim k fun _ => false) ∘
          (rootLevWiresC (q := q) (L := L) (scrRoot := scrRoot) hq).labIn = a)
    rw [hlabR, ha]
    simp
  · exact absurd rfl hzk

lemma supp_preSetupC_goodRootGrid (hq : 4095 ≤ q) :
    ∀ z k, (Circ.listOp (rootDecCC (q := q) (L := L) (scrRoot := scrRoot)) *
        (Circ.listOp (rootPreBaseC (q := q) (L := L) (scrRoot := scrRoot)) *
          cleanEmb (RootPersC q L) (RootTmpC q Lr0 Lc0 scrRoot))) z k ≠ 0 →
      Prop21.GoodRootGrid rwLabRCC rwErC rwEcC rwBaC rwBbC rwAccC z := by
  intro z k hzk
  rw [Circ.listOp_classical _ rootDecCC_classical, mono_mul_apply] at hzk
  obtain ⟨y, -, hy⟩ := Finset.exists_ne_zero_of_sum_ne_zero hzk
  split_ifs at hy with hzy
  · rw [rootDecCC] at hzy
    have hy0 : (Circ.listOp (rootPreBaseC (q := q) (L := L) (scrRoot := scrRoot)) *
        cleanEmb (RootPersC q L) (RootTmpC q Lr0 Lc0 scrRoot)) y k ≠ 0 :=
      right_ne_zero_of_mul hy
    obtain ⟨⟨hG, -⟩, hec, hba, hbb, hacc⟩ := supp_preBaseC_good hq y k hy0
    obtain ⟨hd1, hd2⟩ := Circ.listFn_decoder Lc0 rwLabCC rwEcC rwEcC_injective
      (fun _ _ => by simp [rwLabCC, rwLabRCC, rwLabRawC, rwEcC]) y hec
    have hlabRC : z ∘ rwLabRCC = y ∘ rwLabRCC := funext fun i => by
      change z (rwLabRCC i) = y (rwLabRCC i)
      rw [hzy, hd2 _ (fun _ => by simp [rwLabRCC, rwLabRawC, rwEcC])]
    refine ⟨fun i => ?_, fun j => ?_, fun p => ?_, fun p => ?_, ?_⟩
    · rw [hzy, hd2 _ (fun _ => by simp [rwErC, rwEcC]), ← hzy, hlabRC]
      have hGi := hG i Fin.elim0
      have ha : y ∘ (rootLevWiresC (q := q) (L := L) (scrRoot := scrRoot) hq).labIn = Fin.elim0 :=
        funext fun x => x.elim0
      rw [ha] at hGi
      have hGi' : y (rwErC i) = decide (y ∘ rwLabRC = i ∧ (Fin.elim0 : Bits (Fin 0)) = Fin.elim0) := hGi
      have hlo : loB (y ∘ rwLabRCC) = y ∘ rwLabRC := rfl
      rw [hlo]
      simpa using hGi'
    · rw [hzy, hd1 j, ← hzy, hlabRC]; rfl
    · rw [hzy, hd2 _ (fun _ => by simp [rwBaC, rwEcC]), hba p]
    · rw [hzy, hd2 _ (fun _ => by simp [rwBbC, rwEcC]), hbb p]
    · rw [hzy, hd2 _ (fun _ => by simp [rwAccC, rwEcC]), hacc]
  · exact absurd rfl hy

private lemma supp_pendOneC_goodRootGrid {K_in : Type*} {E : Matrix (Bits RWC) K_in ℂ}
    (i : Fin nTr0C) (d : Fin 3)
    (Q : Bits (Fin (Lr0 + Lc0)) → Matrix (Fin (w0C + w0C)) (Fin (w0C + w0C)) (ZMod 2))
    (hE : ∀ z k, E z k ≠ 0 → Prop21.GoodRootGrid rwLabRCC rwErC rwEcC rwBaC rwBbC rwAccC z) :
    ∀ z k, (Prop21.pendOne (rwLabRCC (q := q) (L := L) (scrRoot := scrRoot))
        (rwResC (q := q) (L := L) (scrRoot := scrRoot) i d) Q * E) z k ≠ 0 →
      Prop21.GoodRootGrid rwLabRCC rwErC rwEcC rwBaC rwBbC rwAccC z := by
  let labRC : Fin (Lr0 + Lc0) → RWC := rwLabRCC (q := q) (L := L) (scrRoot := scrRoot)
  let resID : Fin (w0C + w0C) → RWC := rwResC (q := q) (L := L) (scrRoot := scrRoot) i d
  have h1 : ∀ z k, (Circ.listOp (Circ.hReg resID) * E) z k ≠ 0 →
      Prop21.GoodRootGrid rwLabRCC rwErC rwEcC rwBaC rwBbC rwAccC z := by
    apply Parity.supp_listOp_mul (Parity.frame_hReg resID) _ hE
    intro z z' hagree
    have hlab : z ∘ rwLabRCC = z' ∘ rwLabRCC := funext fun a =>
      hagree _ (by rintro ⟨β, hβ⟩; simp [resID, rwLabRCC, rwLabRawC, rwResC] at hβ)
    have her : ∀ r, z (rwErC r) = z' (rwErC r) := fun r =>
      hagree _ (by rintro ⟨β, hβ⟩; simp [resID, rwErC, rwResC] at hβ)
    have hec : ∀ c, z (rwEcC c) = z' (rwEcC c) := fun c =>
      hagree _ (by rintro ⟨β, hβ⟩; simp [resID, rwEcC, rwResC] at hβ)
    have hba : ∀ p, z (rwBaC p) = z' (rwBaC p) := fun p =>
      hagree _ (by rintro ⟨β, hβ⟩; simp [resID, rwBaC, rwResC] at hβ)
    have hbb : ∀ p, z (rwBbC p) = z' (rwBbC p) := fun p =>
      hagree _ (by rintro ⟨β, hβ⟩; simp [resID, rwBbC, rwResC] at hβ)
    have hacc : z rwAccC = z' rwAccC :=
      hagree _ (by rintro ⟨β, hβ⟩; simp [resID, rwAccC, rwResC] at hβ)
    simp only [Prop21.GoodRootGrid, hlab, her, hec, hba, hbb, hacc]
  intro z k hzk
  change (Prop21.pendOne labRC resID Q * E) z k ≠ 0 at hzk
  rw [Prop21.pendOne, Matrix.mul_assoc, selQ, mono_mul_apply] at hzk
  obtain ⟨y, -, hy⟩ := Finset.exists_ne_zero_of_sum_ne_zero hzk
  split_ifs at hy with hzy
  · rw [hzy]; exact h1 y k (right_ne_zero_of_mul hy)
  · exact absurd rfl hy

private lemma listOp_rootGridPrepC_flatMap
    (mat : Round.FDesc (polyWalshFamC q) (Depth.kk q + 1) → Fin nTr0C →
      Matrix (Fin w0C) (Fin w0C) (ZMod 2))
    (xs : Bits (Fin L) → Round.FDesc (polyWalshFamC q) (Depth.kk q + 1)) :
    ∀ (slots : List (Fin nTr0C × Fin 3)) {K_in : Type*} {E : Matrix (Bits RWC) K_in ℂ},
      (∀ z k, E z k ≠ 0 → Prop21.GoodRootGrid rwLabRCC rwErC rwEcC rwBaC rwBbC rwAccC z) →
      Circ.listOp (slots.flatMap fun p =>
        Prop21.rootGridPrep rwErC rwEcC rwBaC rwBbC rwAccC (rwResC p.1 p.2)
          (fun r c => mat (rootPC xs r c Fin.elim0) p.1)) * E =
      (slots.reverse.map fun p =>
        Prop21.pendOne rwLabRCC (rwResC p.1 p.2)
          (fun x => Parity.blockQ (mat (rootPC xs (loB x) (hiB x) Fin.elim0) p.1))).prod * E
  | [], _, E, _ => by simp [Circ.listOp]
  | p :: slots, _, E, hE => by
    rw [List.flatMap_cons, Circ.listOp_append, Matrix.mul_assoc]
    have hstep := Prop21.listOp_rootGridPrep_mul (rootGridWiresC_rw p.1 p.2)
      (fun _ _ => by simp [rwLabRCC, rwLabRawC, rwResC])
      (fun r c => mat (rootPC xs r c Fin.elim0) p.1) hE
    rw [hstep, ← Prop21.pendOne]
    have hE' := supp_pendOneC_goodRootGrid p.1 p.2
      (fun x => Parity.blockQ (mat (rootPC xs (loB x) (hiB x) Fin.elim0) p.1)) hE
    rw [listOp_rootGridPrepC_flatMap mat xs slots hE']
    simp only [List.reverse_cons, List.map_append, List.map_singleton, List.prod_append,
      List.prod_singleton, Matrix.mul_assoc]

lemma listOp_rootGridPrepAllC_mul
    (mat : Round.FDesc (polyWalshFamC q) (Depth.kk q + 1) → Fin nTr0C →
      Matrix (Fin w0C) (Fin w0C) (ZMod 2))
    (xs : Bits (Fin L) → Round.FDesc (polyWalshFamC q) (Depth.kk q + 1))
    {K_in : Type*} {E : Matrix (Bits RWC) K_in ℂ}
    (hE : ∀ z k, E z k ≠ 0 → Prop21.GoodRootGrid rwLabRCC rwErC rwEcC rwBaC rwBbC rwAccC z) :
    Circ.listOp (rootGridPrepAllC (q := q) (L := L) (scrRoot := scrRoot) mat xs) * E =
      Prop21.pendAll (rwLabRCC (q := q) (L := L) (scrRoot := scrRoot))
        (rwResC (q := q) (L := L) (scrRoot := scrRoot))
        (fun x i _ => Parity.blockQ (mat (rootPC xs (loB x) (hiB x) Fin.elim0) i)) * E := by
  unfold rootGridPrepAllC
  rw [listOp_rootGridPrepC_flatMap mat xs _ hE]
  have hperm := Prop21.pendAll_eq_perm
    (lab := rwLabRCC (q := q) (L := L) (scrRoot := scrRoot))
    (res := rwResC (q := q) (L := L) (scrRoot := scrRoot))
    (rwResC_injective (q := q) (L := L) (scrRoot := scrRoot))
    (fun _ _ _ _ => by simp [rwLabRCC, rwLabRawC, rwResC])
    (fun x i _ => Parity.blockQ (mat (rootPC xs (loB x) (hiB x) Fin.elim0) i))
    (List.reverse_perm (List.finRange nTr0C ×ˢ List.finRange 3))
  rw [hperm]

lemma comm_rootDecCC_rev_pendAll
    (Q : Bits (Fin (Lr0 + Lc0)) → Fin nTr0C → Fin 3 →
      Matrix (Fin (w0C + w0C)) (Fin (w0C + w0C)) (ZMod 2)) :
    Circ.listOp (rootDecCC (q := q) (L := L) (scrRoot := scrRoot)).reverse *
        Prop21.pendAll (rwLabRCC (q := q) (L := L) (scrRoot := scrRoot))
          (rwResC (q := q) (L := L) (scrRoot := scrRoot)) Q =
      Prop21.pendAll (rwLabRCC (q := q) (L := L) (scrRoot := scrRoot))
          (rwResC (q := q) (L := L) (scrRoot := scrRoot)) Q *
        Circ.listOp (rootDecCC (q := q) (L := L) (scrRoot := scrRoot)).reverse := by
  let decC : List (Gate RWC) := rootDecCC (q := q) (L := L) (scrRoot := scrRoot)
  let labRC : Fin (Lr0 + Lc0) → RWC := rwLabRCC (q := q) (L := L) (scrRoot := scrRoot)
  let resA : Fin nTr0C → Fin 3 → Fin (w0C + w0C) → RWC :=
    rwResC (q := q) (L := L) (scrRoot := scrRoot)
  have hcl : ∀ g ∈ decC.reverse, Circ.Classical g := Circ.classical_reverse rootDecCC_classical
  have hfr : Circ.Frame decC.reverse
      (fun v => (∃ j, rwLabCC (q := q) (L := L) (scrRoot := scrRoot) j = v) ∨
        ∃ c, rwEcC (q := q) (L := L) (scrRoot := scrRoot) c = v) :=
    (Circ.decoder_frame Lc0 _ _).reverse
  have hnotTgt : ∀ g ∈ decC.reverse, ∀ w ∈ g.targets,
      ∃ c, rwEcC (q := q) (L := L) (scrRoot := scrRoot) c = w :=
    fun g hg w hw => Circ.decoder_targets Lc0 _ _ g (List.mem_reverse.1 hg) w hw
  have hcomm_one : ∀ (p : Fin nTr0C × Fin 3),
      Commute (Circ.listOp decC.reverse) (Prop21.pendOne labRC (resA p.1 p.2) (fun x => Q x p.1 p.2)) := by
    intro p
    unfold Prop21.pendOne
    have hcH : Commute (Circ.listOp decC.reverse) (Circ.listOp (Circ.hReg (resA p.1 p.2))) :=
      Parity.listOp_comm_of_disjoint hfr (Parity.frame_hReg (resA p.1 p.2))
        (fun v hv ⟨β, hβ⟩ => by
          rcases hv with ⟨j, hj⟩ | ⟨c, hc⟩
          · have := hj.trans hβ.symm; simp [resA, rwLabCC, rwLabRCC, rwLabRawC, rwResC] at this
          · have := hc.trans hβ.symm; simp [resA, rwEcC, rwResC] at this)
    have hcS : Commute (Circ.listOp decC.reverse)
        (selQ labRC (resA p.1 p.2) (fun x => Q x p.1 p.2)) := by
      show Circ.listOp decC.reverse * selQ labRC (resA p.1 p.2) (fun x => Q x p.1 p.2) =
        selQ labRC (resA p.1 p.2) (fun x => Q x p.1 p.2) * Circ.listOp decC.reverse
      rw [Circ.listOp_classical _ hcl, selQ, mono_mul_mono, mono_mul_mono]
      congr 1; funext z; simp only [one_mul, mul_one]
      have hl' : Circ.listFn decC.reverse z ∘ labRC = z ∘ labRC := funext fun a =>
        Circ.listFn_apply_of_not_target z (labRC a) fun g hg hw => by
          obtain ⟨c, hc⟩ := hnotTgt g hg _ hw
          simp [labRC, rwEcC, rwLabRCC, rwLabRawC] at hc
      have hr' : Circ.listFn decC.reverse z ∘ resA p.1 p.2 = z ∘ resA p.1 p.2 := funext fun β =>
        Circ.listFn_apply_of_not_target z (resA p.1 p.2 β) fun g hg hw => by
          obtain ⟨c, hc⟩ := hnotTgt g hg _ hw
          simp [resA, rwEcC, rwResC] at hc
      rw [hl', hr']
    exact hcS.mul_right hcH
  change Commute (Circ.listOp decC.reverse) (Prop21.pendAll labRC resA Q)
  unfold Prop21.pendAll
  exact comm_list_prod_rightC fun x hx => by
    obtain ⟨p, -, rfl⟩ := List.mem_map.1 hx; exact hcomm_one p

private lemma modeSelect_apply_rootC {L' : ℕ} {R : Type*} [Fintype R] [DecidableEq R]
    (W : Bits (Fin L') → Op R) (a b : Bits (Fin 2 ⊕ (Fin L' ⊕ R))) :
    modeSelect W a b =
      if a ∘ Sum.inl = b ∘ Sum.inl ∧ (a ∘ Sum.inr) ∘ Sum.inl = (b ∘ Sum.inr) ∘ Sum.inl then
        modeOp (W ((a ∘ Sum.inr) ∘ Sum.inl)) (a ∘ Sum.inl)
          ((a ∘ Sum.inr) ∘ Sum.inr) ((b ∘ Sum.inr) ∘ Sum.inr)
      else 0 := by
  simp only [modeSelect, selectOp, Matrix.of_apply]
  by_cases hm : a ∘ Sum.inl = b ∘ Sum.inl
  · rw [if_pos hm]
    by_cases hlab : (a ∘ Sum.inr) ∘ Sum.inl = (b ∘ Sum.inr) ∘ Sum.inl
    · rw [if_pos ⟨hm, hlab⟩]
      have hi : a ∘ Sum.inr = b ∘ Sum.inr ↔ (a ∘ Sum.inr) ∘ Sum.inr = (b ∘ Sum.inr) ∘ Sum.inr :=
        ⟨fun h => congrArg (· ∘ Sum.inr) h,
         fun h => funext fun x => by
           rcases x with i | r
           · exact congrFun hlab i
           · exact congrFun h r⟩
      simp only [modeOp]
      split_ifs <;> simp [hlab, hi, Matrix.conjTranspose_apply, Matrix.one_apply, Matrix.of_apply]
    · rw [if_neg (fun h => hlab h.2)]
      have hi : ¬ a ∘ Sum.inr = b ∘ Sum.inr := fun h => hlab (congrArg (· ∘ Sum.inl) h)
      simp only [modeOp]
      split_ifs <;> simp [hlab, hi, Ne.symm hlab, Matrix.conjTranspose_apply, Matrix.of_apply]
  · rw [if_neg hm, if_neg (fun h => hm h.1)]

private lemma modeOp_liftOp_equiv {A B : Type*} [Fintype A] [DecidableEq A]
    [Fintype B] [DecidableEq B] (e : A ≃ B) (U : Op A) (μ : Bits (Fin 2)) (a b : Bits B) :
    modeOp (liftOp e U) μ a b = modeOp U μ (a ∘ e) (b ∘ e) := by
  have hAg : AgreeOff e a b :=
    fun v hv => absurd ⟨e.symm v, Equiv.apply_symm_apply e v⟩ hv
  unfold modeOp
  split_ifs
  · rw [liftOp_apply e.injective, if_pos hAg]
  · rw [← liftOp_conjTranspose e.injective, liftOp_apply e.injective, if_pos hAg]
  · rw [Matrix.one_apply, Matrix.one_apply]
    have heq : a = b ↔ a ∘ e = b ∘ e :=
      ⟨fun h => by rw [h], fun h => funext fun u => by
        have := congrFun h (e.symm u); simpa using this⟩
    simp only [heq]

lemma blk_rwTargC_cleanEmb_eq (hq : 4095 ≤ q)
    (xs : Bits (Fin L) → Round.FDesc (polyWalshFamC q) (Depth.kk q + 1)) :
    Colour.blk (rwTargC (q := q) (L := L) (scrRoot := scrRoot) hq)
        (fun z => modeOp (decUCC hq (Depth.kk q + 1) (xs (z ∘ rwLabRawC))) (z ∘ rwMuC)) *
      cleanEmb (RootPersC q L) (RootTmpC q Lr0 Lc0 scrRoot) =
    cleanEmb (RootPersC q L) (RootTmpC q Lr0 Lc0 scrRoot) *
      modeSelect (fun y => liftOp (eIfaceC' hq) (decUCC hq (Depth.kk q + 1) (xs y))) := by
  ext z' x
  rw [cleanEmb, mul_bemb_apply, bemb_mul_apply, Colour.blk_apply]
  have hrhs : (∑ b : Bits (RootPersC q L),
      if z' = Sum.elim b (fun _ => false) then
        modeSelect (fun y => liftOp (eIfaceC' hq) (decUCC hq (Depth.kk q + 1) (xs y))) b x
      else 0) =
      if z' ∘ Sum.inr = (fun _ => false) then
        modeSelect (fun y => liftOp (eIfaceC' hq) (decUCC hq (Depth.kk q + 1) (xs y)))
          (z' ∘ Sum.inl) x
      else 0 := by
    by_cases h0 : z' ∘ Sum.inr = (fun _ => false)
    · rw [if_pos h0, Finset.sum_eq_single (z' ∘ Sum.inl)]
      · have heq : z' = Sum.elim (z' ∘ Sum.inl) (fun _ => false) := by
          funext v; rcases v with p | t
          · rfl
          · exact congrFun h0 t
        rw [if_pos heq]
      · intro b _ hb
        rw [if_neg (fun heq => hb (by funext p; exact (congrFun heq (.inl p)).symm))]
      · simp
    · rw [if_neg h0]
      apply Finset.sum_eq_zero; intro b _
      rw [if_neg (fun heq => h0 (by funext t; exact congrFun heq (.inr t)))]
  rw [hrhs, modeSelect_apply_rootC]
  have hag_iff : AgreeOff (rwTargC (q := q) (L := L) (scrRoot := scrRoot) hq)
      z' (Sum.elim x fun _ => false) ↔
      z' ∘ Sum.inr = (fun _ => false) ∧
      (z' ∘ Sum.inl) ∘ Sum.inl = x ∘ Sum.inl ∧
      ((z' ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inl = (x ∘ Sum.inr) ∘ Sum.inl := by
    constructor
    · intro hag
      refine ⟨funext fun t => hag (.inr t) (by rintro ⟨v, hv⟩; cases hv),
        funext fun b => hag (.inl (.inl b)) (by rintro ⟨v, hv⟩; cases hv),
        funext fun i => hag (.inl (.inr (.inl i))) (by rintro ⟨v, hv⟩; cases hv)⟩
    · rintro ⟨h0, h1, h2⟩ v hv
      rcases v with (b | (i | u)) | t
      · exact congrFun h1 b
      · exact congrFun h2 i
      · exact absurd ⟨(eIfaceC' hq).symm u, by simp [rwTargC]⟩ hv
      · exact congrFun h0 t
  by_cases hag : AgreeOff (rwTargC (q := q) (L := L) (scrRoot := scrRoot) hq)
      z' (Sum.elim x fun _ => false)
  · obtain ⟨h0, h1, h2⟩ := hag_iff.1 hag
    rw [if_pos hag, if_pos h0, if_pos ⟨h1, h2⟩]
    have hlab : (Sum.elim x fun _ => false : Bits RWC) ∘ rwLabRawC = (x ∘ Sum.inr) ∘ Sum.inl := rfl
    have hmu : (Sum.elim x fun _ => false : Bits RWC) ∘ rwMuC = x ∘ Sum.inl := rfl
    rw [hlab, hmu, h1, h2, modeOp_liftOp_equiv (eIfaceC' hq)]
    rfl
  · rw [if_neg hag]
    split_ifs with h0 h12
    · exact absurd (hag_iff.2 ⟨h0, h12.1, h12.2⟩) hag
    · rfl
    · rfl

lemma tof_rootGridPrepAllC_le
    (mat : Round.FDesc (polyWalshFamC q) (Depth.kk q + 1) → Fin nTr0C →
      Matrix (Fin w0C) (Fin w0C) (ZMod 2))
    (xs : Bits (Fin L) → Round.FDesc (polyWalshFamC q) (Depth.kk q + 1)) :
    ((rootGridPrepAllC (q := q) (L := L) (scrRoot := scrRoot) mat xs).map Gate.tof).sum ≤
      3 * nTr0C * (2 * (2 ^ Lr0 + 2 ^ Lc0) * w0C) := by
  unfold rootGridPrepAllC
  rw [Circ.sum_map_flatMap]
  have hbound : ∀ p ∈ List.finRange nTr0C ×ˢ List.finRange 3,
      ((Prop21.rootGridPrep (rwErC (q := q) (L := L) (scrRoot := scrRoot))
          rwEcC rwBaC rwBbC rwAccC (rwResC p.1 p.2)
        (fun r c => mat (rootPC xs r c Fin.elim0) p.1)).map Gate.tof).sum ≤
      2 * (2 ^ Lr0 + 2 ^ Lc0) * w0C := fun p _ => Prop21.tof_rootGridPrep_le _ _ _ _ _ _ _
  have hsum : ∀ (l : List (Fin nTr0C × Fin 3)) (f : Fin nTr0C × Fin 3 → ℕ) (B : ℕ),
      (∀ a ∈ l, f a ≤ B) → (l.map f).sum ≤ l.length * B := by
    intro l f B h
    induction l with
    | nil => simp
    | cons a l ih =>
      simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.add_one_mul]
      have h1 := h a List.mem_cons_self
      have h2 := ih fun b hb => h b (List.mem_cons_of_mem _ hb)
      omega
  have hlen : (List.finRange nTr0C ×ˢ List.finRange 3).length = 3 * nTr0C := by
    have hcard : ∀ (l₁ : List (Fin nTr0C)) (l₂ : List (Fin 3)),
        (l₁ ×ˢ l₂).length = l₁.length * l₂.length := by
      intro l₁ l₂
      induction l₁ with
      | nil => simp [SProd.sprod, List.product]
      | cons a l ih =>
        change (l₂.map (Prod.mk a) ++ (l ×ˢ l₂)).length = (l.length + 1) * l₂.length
        rw [List.length_append, List.length_map, ih, Nat.add_one_mul, Nat.add_comm]
    rw [hcard, List.length_finRange, List.length_finRange, mul_comm]
  exact (hsum _ _ _ hbound).trans (by rw [hlen])

lemma length_rootGridPrepAllC_le
    (mat : Round.FDesc (polyWalshFamC q) (Depth.kk q + 1) → Fin nTr0C →
      Matrix (Fin w0C) (Fin w0C) (ZMod 2))
    (xs : Bits (Fin L) → Round.FDesc (polyWalshFamC q) (Depth.kk q + 1)) :
    ((rootGridPrepAllC (q := q) (L := L) (scrRoot := scrRoot) mat xs).length : ℝ) ≤
      (3 * (nTr0C : ℝ)) *
        (2 * ((w0C + w0C : ℕ) : ℝ) +
         2 * ((2 : ℝ) ^ Lr0 + (2 : ℝ) ^ Lc0) * (w0C : ℝ) +
         2 * (2 : ℝ) ^ Lc0 * (w0C : ℝ) +
         24 * ((((2 : ℝ) ^ Lr0 * (w0C : ℝ)) * ((2 : ℝ) ^ Lc0 * (w0C : ℝ))) /
           Real.logb 2 (2 + (2 : ℝ) ^ Lc0 * (w0C : ℝ)) + (2 : ℝ) ^ Lc0 * (w0C : ℝ))) := by
  unfold rootGridPrepAllC
  rw [List.length_flatMap]
  have hsum : ∀ (l : List (Fin nTr0C × Fin 3)) (f : Fin nTr0C × Fin 3 → ℕ) (B : ℝ),
      (∀ a ∈ l, (f a : ℝ) ≤ B) → ((l.map f).sum : ℝ) ≤ (l.length : ℝ) * B := by
    intro l f B h
    induction l with
    | nil => simp
    | cons a l ih =>
      simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.cast_add, Nat.cast_one]
      have h1 := h a List.mem_cons_self
      have h2 := ih fun b hb => h b (List.mem_cons_of_mem _ hb)
      linarith
  have hlen : ((List.finRange nTr0C ×ˢ List.finRange 3).length : ℝ) = 3 * (nTr0C : ℝ) := by
    have hcard : ∀ (l₁ : List (Fin nTr0C)) (l₂ : List (Fin 3)),
        (l₁ ×ˢ l₂).length = l₁.length * l₂.length := by
      intro l₁ l₂
      induction l₁ with
      | nil => simp [SProd.sprod, List.product]
      | cons a l ih =>
        change (l₂.map (Prod.mk a) ++ (l ×ˢ l₂)).length = (l.length + 1) * l₂.length
        rw [List.length_append, List.length_map, ih, Nat.add_one_mul, Nat.add_comm]
    rw [hcard, List.length_finRange, List.length_finRange]
    push_cast; ring
  have hres := hsum (List.finRange nTr0C ×ˢ List.finRange 3)
    (fun p => (Prop21.rootGridPrep (rwErC (q := q) (L := L) (scrRoot := scrRoot))
        rwEcC rwBaC rwBbC rwAccC (rwResC p.1 p.2)
      (fun r c => mat (rootPC xs r c Fin.elim0) p.1)).length) _
    (fun p _ => Prop21.length_rootGridPrep_le _ _ _ _ _ _ _)
  rwa [hlen] at hres

end RootWiresC

/-- **Pure computable structured root selection `CircuitDesc`** on `RootWireC` before flattening
temporaries to `Fin t`. -/
def rootSelectDescRaw (q : ℕ) (hq : 4095 ≤ q) (L : ℕ) (pub : PublicLevelData q)
    (rootLv : DescLevel q hq pub (Depth.kk q + 1) (by omega) le_rfl)
    (xs : Bits (Fin L) → Round.FDesc (polyWalshFamC q) (Depth.kk q + 1)) :
    CircuitDesc (RootWireC q L ((L + 1) / 2) (L / 2) (rootLv.scrN ((L + 1) / 2) (L / 2) 0)) :=
  let Lr0 := (L + 1) / 2
  let Lc0 := L / 2
  let scrR := rootLv.scrN Lr0 Lc0 0
  let preB := rootPreBaseC (q := q) (L := L) (scrRoot := scrR)
  let decC := rootDecCC (q := q) (L := L) (scrRoot := scrR)
  let gridP := rootGridPrepAllC (q := q) (L := L) (scrRoot := scrR) rootLv.mat xs
  .seq (.gates (preB ++ decC ++ gridP ++ decC.reverse))
    (.seq (rootLv.buildDesc Lr0 Lc0 0 (rootPC xs) (rootLevWiresC hq))
      (.gates preB.reverse))

lemma rootSelectDescRaw_noCrossDep (q : ℕ) (hq : 4095 ≤ q) (L : ℕ) (pub : PublicLevelData q)
    (rootLv : DescLevel q hq pub (Depth.kk q + 1) (by omega) le_rfl)
    (xs : Bits (Fin L) → Round.FDesc (polyWalshFamC q) (Depth.kk q + 1)) :
    (rootSelectDescRaw q hq L pub rootLv xs).NoCrossDep :=
  ⟨trivial, rootLv.buildDesc_noCrossDep _ _ _ _ _, trivial⟩

lemma rootSelectDescRaw_circ (q : ℕ) (hq : 4095 ≤ q) (L : ℕ) (pub : PublicLevelData q)
    (rootLv : DescLevel q hq pub (Depth.kk q + 1) (by omega) le_rfl)
    (xs : Bits (Fin L) → Round.FDesc (polyWalshFamC q) (Depth.kk q + 1)) :
    let Lr0 := (L + 1) / 2
    let Lc0 := L / 2
    let scrR := rootLv.scrN Lr0 Lc0 0
    let preB := rootPreBaseC (q := q) (L := L) (scrRoot := scrR)
    let decC := rootDecCC (q := q) (L := L) (scrRoot := scrR)
    let gridP := rootGridPrepAllC (q := q) (L := L) (scrRoot := scrR) rootLv.mat xs
    (rootSelectDescRaw q hq L pub rootLv xs).circ =
      (Circ.ofList (preB ++ decC ++ gridP ++ decC.reverse)).seq
        ((rootLv.buildDesc Lr0 Lc0 0 (rootPC xs) (rootLevWiresC hq)).circ.seq
          (Circ.ofList preB.reverse)) := by
  unfold rootSelectDescRaw
  dsimp only
  have h0 : (CircuitDesc.gates (rootPreBaseC (q := q) (L := L)
      (scrRoot := rootLv.scrN ((L + 1) / 2) (L / 2) 0)).reverse).NoCrossDep := trivial
  have h1 : (CircuitDesc.seq
      (rootLv.buildDesc ((L + 1) / 2) (L / 2) 0 (rootPC xs) (rootLevWiresC hq))
      (.gates (rootPreBaseC (q := q) (L := L)
        (scrRoot := rootLv.scrN ((L + 1) / 2) (L / 2) 0)).reverse)).NoCrossDep :=
    ⟨rootLv.buildDesc_noCrossDep _ _ _ _ _, h0⟩
  rw [CircuitDesc.circ_seq _ _ h1, CircuitDesc.circ_seq _ _ h0,
    CircuitDesc.circ_gates, CircuitDesc.circ_gates]

theorem rootSelectDescRaw_elem (q : ℕ) (hq : 4095 ≤ q) (L : ℕ) (pub : PublicLevelData q)
    (rootLv : DescLevel q hq pub (Depth.kk q + 1) (by omega) le_rfl)
    (xs : Bits (Fin L) → Round.FDesc (polyWalshFamC q) (Depth.kk q + 1)) :
    (rootSelectDescRaw q hq L pub rootLv xs).circ.Elem := by
  rw [rootSelectDescRaw_circ]
  have hpre : ∀ g ∈
      rootPreBaseC (q := q) (L := L) (scrRoot := rootLv.scrN ((L + 1) / 2) (L / 2) 0) ++
      rootDecCC (q := q) (L := L) (scrRoot := rootLv.scrN ((L + 1) / 2) (L / 2) 0) ++
      rootGridPrepAllC (q := q) (L := L) (scrRoot := rootLv.scrN ((L + 1) / 2) (L / 2) 0)
        rootLv.mat xs ++
      (rootDecCC (q := q) (L := L) (scrRoot := rootLv.scrN ((L + 1) / 2) (L / 2) 0)).reverse,
      g.Elem := by
    intro g hg
    simp only [List.mem_append] at hg
    rcases hg with ((hg | hg) | hg) | hg
    · exact rootPreBaseC_elem g hg
    · exact rootDecCC_elem g hg
    · exact rootGridPrepAllC_elem rootLv.mat xs g hg
    · exact Prop21.elem_reverse rootDecCC_elem g hg
  have h1 := Circ.elem_ofList hpre
  have h2 := rootLv.buildDesc_elem ((L + 1) / 2) (L / 2) 0 (rootPC xs) (rootLevWiresC hq)
  have h3 := Circ.elem_ofList (Prop21.elem_reverse
    (rootPreBaseC_elem (q := q) (L := L) (scrRoot := rootLv.scrN ((L + 1) / 2) (L / 2) 0)))
  generalize Circ.ofList _ = c1 at h1 ⊢
  generalize (rootLv.buildDesc ((L + 1) / 2) (L / 2) 0 (rootPC xs) (rootLevWiresC hq)).circ = c2 at h2 ⊢
  generalize Circ.ofList _ = c3 at h3 ⊢
  exact h1.seq (h2.seq h3)

theorem rootSelectDescRaw_implements (q : ℕ) (hq : 4095 ≤ q) (L : ℕ) {pub : PublicLevelData q}
    (hpub : pub.Valid hq)
    (rootLv : DescLevel q hq pub (Depth.kk q + 1) (by omega) le_rfl)
    (xs : Bits (Fin L) → Round.FDesc (polyWalshFamC q) (Depth.kk q + 1)) :
    Implements (rootSelectDescRaw q hq L pub rootLv xs).circ
      (cleanEmb (RootPersC q L) (RootTmpC q ((L + 1) / 2) (L / 2) (rootLv.scrN ((L + 1) / 2) (L / 2) 0)))
      (modeSelect fun y => liftOp (eIfaceC' hq) (decUCC hq (Depth.kk q + 1) (xs y))) := by
  let Lr0 := (L + 1) / 2
  let Lc0 := L / 2
  let scrR := rootLv.scrN Lr0 Lc0 0
  let preB : List (Gate (RootWireC q L Lr0 Lc0 scrR)) :=
    rootPreBaseC (q := q) (L := L) (scrRoot := scrR)
  let decC : List (Gate (RootWireC q L Lr0 Lc0 scrR)) :=
    rootDecCC (q := q) (L := L) (scrRoot := scrR)
  let gridP : List (Gate (RootWireC q L Lr0 Lc0 scrR)) :=
    rootGridPrepAllC (q := q) (L := L) (scrRoot := scrR) rootLv.mat xs
  let E0 := cleanEmb (RootPersC q L) (RootTmpC q Lr0 Lc0 scrR)
  let E_mid := Circ.listOp preB * E0
  let W_root := rootLevWiresC (q := q) (L := L) (scrRoot := scrR) hq
  have hpre :
      Circ.listOp (preB ++ decC ++ gridP ++ decC.reverse) * E0 =
        Prop21.pendAll W_root.lab W_root.res
          (fun u i _ => Parity.blockQ
            (rootLv.mat (rootPC xs (Prop21.labR u) (Prop21.labC u) (Prop21.labIn u)) i)) *
          E_mid := by
    let P0 : Op (RootWireC q L Lr0 Lc0 scrR) :=
      Prop21.pendAll (rwLabRCC (q := q) (L := L) (scrRoot := scrR))
        (rwResC (q := q) (L := L) (scrRoot := scrR))
        (fun x i _ => Parity.blockQ (rootLv.mat (rootPC xs (loB x) (hiB x) Fin.elim0) i))
    have h1 :
        Circ.listOp (preB ++ decC ++ gridP ++ decC.reverse) * E0 =
          Circ.listOp decC.reverse * (Circ.listOp gridP * (Circ.listOp decC * E_mid)) := by
      simp only [Circ.listOp_append, E_mid, Matrix.mul_assoc]
    have h2 : Circ.listOp gridP * (Circ.listOp decC * E_mid) = P0 * (Circ.listOp decC * E_mid) :=
      listOp_rootGridPrepAllC_mul (q := q) (L := L) (scrRoot := scrR)
        rootLv.mat xs (supp_preSetupC_goodRootGrid hq)
    have h3 : Circ.listOp decC.reverse * P0 = P0 * Circ.listOp decC.reverse :=
      comm_rootDecCC_rev_pendAll (q := q) (L := L) (scrRoot := scrR)
        (fun x i _ => Parity.blockQ (rootLv.mat (rootPC xs (loB x) (hiB x) Fin.elim0) i))
    have h4 : Circ.listOp decC.reverse * Circ.listOp decC = 1 :=
      Prop21.listOp_reverse_mul_classical rootDecCC_classical
    have hP0_eq : P0 =
        Prop21.pendAll W_root.lab W_root.res
          (fun u i _ => Parity.blockQ
            (rootLv.mat (rootPC xs (Prop21.labR u) (Prop21.labC u) (Prop21.labIn u)) i)) := by
      dsimp only [P0]
      rw [rootLevWiresC_lab_eq hq]
      congr 1
    calc Circ.listOp (preB ++ decC ++ gridP ++ decC.reverse) * E0
        = Circ.listOp decC.reverse * (Circ.listOp gridP * (Circ.listOp decC * E_mid)) := h1
      _ = Circ.listOp decC.reverse * (P0 * (Circ.listOp decC * E_mid)) := by rw [h2]
      _ = (Circ.listOp decC.reverse * P0) * (Circ.listOp decC * E_mid) := (Matrix.mul_assoc _ _ _).symm
      _ = (P0 * Circ.listOp decC.reverse) * (Circ.listOp decC * E_mid) := by rw [h3]
      _ = P0 * ((Circ.listOp decC.reverse * Circ.listOp decC) * E_mid) := by
            simp only [Matrix.mul_assoc]
      _ = P0 * E_mid := by rw [h4, Matrix.one_mul]
      _ = _ := by rw [hP0_eq]
  have hrec_pre : RecordsAre
      (Circ.ofList (preB ++ decC ++ gridP ++ decC.reverse)) E0
      (Prop21.pendAll W_root.lab W_root.res
        (fun u i _ => Parity.blockQ
          (rootLv.mat (rootPC xs (Prop21.labR u) (Prop21.labC u) (Prop21.labIn u)) i)) *
        E_mid) 1 [1] :=
    Prop21.recordsAre_ofList_one hpre
  have hrec_mid : RecordsAre (rootLv.buildDesc Lr0 Lc0 0 (rootPC xs) W_root).circ
      (Prop21.pendAll W_root.lab W_root.res
        (fun u i _ => Parity.blockQ
          (rootLv.mat (rootPC xs (Prop21.labR u) (Prop21.labC u) (Prop21.labIn u)) i)) *
        E_mid)
      (Colour.blk W_root.targ (fun z =>
        execOp (decUCC hq (Depth.kk q + 1)
          (rootPC xs (z ∘ W_root.labR) (z ∘ W_root.labC) (z ∘ W_root.labIn)))
          (z W_root.adj) (z W_root.en)) * E_mid)
      1 (teleWeights (Prop21.tauRec detScheduleBanks hq (Depth.kk q + 1))) :=
    rootLv.buildDesc_records hpub Lr0 Lc0 0 (rootPC xs) W_root E_mid fun z k hzk =>
      (supp_preBaseC_good hq z k hzk).1
  let B1 : Op (RootWireC q L Lr0 Lc0 scrR) :=
    Colour.blk W_root.targ fun z =>
      execOp (decUCC hq (Depth.kk q + 1)
        (rootPC xs (z ∘ W_root.labR) (z ∘ W_root.labC) (z ∘ W_root.labIn)))
        (z W_root.adj) (z W_root.en)
  let B2 : Op (RootWireC q L Lr0 Lc0 scrR) :=
    Colour.blk W_root.targ fun z =>
      execOp (decUCC hq (Depth.kk q + 1)
        (rootPC xs (Circ.listFn preB z ∘ W_root.labR)
          (Circ.listFn preB z ∘ W_root.labC) (Circ.listFn preB z ∘ W_root.labIn)))
        (Circ.listFn preB z W_root.adj) (Circ.listFn preB z W_root.en)
  have hpost :
      Circ.listOp preB.reverse * (B1 * E_mid) =
      E0 * modeSelect (fun y => liftOp (eIfaceC' hq) (decUCC hq (Depth.kk q + 1) (xs y))) := by
    have hfr_pre : Circ.Frame preB (fun w => ¬∃ v, W_root.targ v = w) := by
      have h1 : Circ.Frame (Prop21.modeConvG (rwMuC (q := q) (L := L) (scrRoot := scrR))
          rwAdjC rwEnC) (fun w => ¬∃ v, W_root.targ v = w) :=
        (Prop21.modeConvG_frame _ _ _).mono fun w hw ⟨v, hv⟩ => by
          rcases hw with rfl | rfl | rfl | rfl <;>
            simp [W_root, LevWiresC.targ, rootLevWiresC, rwTargC, rwMuC, rwAdjC, rwEnC] at hv
      have h2 : Circ.Frame (Circ.decoder Lr0
          (rwLabRC (q := q) (L := L) (scrRoot := scrR)) rwErC)
          (fun w => ¬∃ v, W_root.targ v = w) :=
        (Circ.decoder_frame Lr0 _ _).mono fun w hw ⟨v, hv⟩ => by
          rcases hw with ⟨i, rfl⟩ | ⟨r, rfl⟩ <;>
            simp [W_root, LevWiresC.targ, rootLevWiresC, rwTargC, rwLabRC, rwLabRCC, rwLabRawC,
              rwErC] at hv
      exact h1.append h2
    have hoff : Colour.OffQ W_root.targ (Circ.listFn preB) := Colour.offQ_listFn preB hfr_pre
    have hcomm : B1 * Circ.listOp preB = Circ.listOp preB * B2 := by
      rw [Circ.listOp_classical _ rootPreBaseC_classical]
      exact Colour.blk_mul_mono W_root.targ_injective hoff (Colour.readsOff_const 1) _
    have hstep1 : Circ.listOp preB.reverse * (B1 * E_mid) = B2 * E0 := by
      calc Circ.listOp preB.reverse * (B1 * (Circ.listOp preB * E0))
          = Circ.listOp preB.reverse * ((B1 * Circ.listOp preB) * E0) := by
              simp only [Matrix.mul_assoc]
        _ = (Circ.listOp preB.reverse * Circ.listOp preB) * (B2 * E0) := by
              rw [hcomm]; simp only [Matrix.mul_assoc]
        _ = B2 * E0 := by rw [Prop21.listOp_reverse_mul_classical rootPreBaseC_classical, Matrix.one_mul]
    rw [hstep1]
    have hcongr : B2 * E0 =
        Colour.blk W_root.targ (fun z =>
          modeOp (decUCC hq (Depth.kk q + 1) (xs (z ∘ rwLabRawC))) (z ∘ rwMuC)) * E0 := by
      ext z' k
      dsimp only [B2, E0]
      rw [cleanEmb, mul_bemb_apply, mul_bemb_apply, Colour.blk_apply, Colour.blk_apply]
      split_ifs with hag
      · set z0 : Bits (RootWireC q L Lr0 Lc0 scrR) := Sum.elim k fun _ => false
        have hclean : ∀ t, z0 (.inr t) = false := fun _ => rfl
        obtain ⟨hpers, hadj, hen, -⟩ := listFn_rootPreBaseC z0 hclean
        have hR : Circ.listFn preB z0 ∘ W_root.labR = z0 ∘ rwLabRC := funext fun i => hpers _
        have hC : Circ.listFn preB z0 ∘ W_root.labC = z0 ∘ rwLabCC := funext fun j => hpers _
        have hA : Circ.listFn preB z0 W_root.adj = z0 (rwMuC 1) := hadj
        have hE : Circ.listFn preB z0 W_root.en = xor (z0 (rwMuC 0)) (z0 (rwMuC 1)) := hen
        have hOp :
            execOp (decUCC hq (Depth.kk q + 1)
              (rootPC xs (Circ.listFn preB z0 ∘ W_root.labR)
                (Circ.listFn preB z0 ∘ W_root.labC)
                (Circ.listFn preB z0 ∘ W_root.labIn)))
              (Circ.listFn preB z0 W_root.adj) (Circ.listFn preB z0 W_root.en) =
            modeOp (decUCC hq (Depth.kk q + 1) (xs (z0 ∘ rwLabRawC))) (z0 ∘ rwMuC) := by
          rw [hR, hC, hA, hE, rootPC_eval xs z0]
          exact Prop21.execOp_modeConv _ (z0 ∘ rwMuC)
        exact congrFun (congrFun hOp _) _
      · rfl
    rw [hcongr]
    exact blk_rwTargC_cleanEmb_eq hq xs
  have hrec_post : RecordsAre (Circ.ofList preB.reverse) (B1 * E_mid)
      (E0 * modeSelect (fun y => liftOp (eIfaceC' hq) (decUCC hq (Depth.kk q + 1) (xs y)))) 1 [1] :=
    Prop21.recordsAre_ofList_one hpost
  have hrec_all : RecordsAre (rootSelectDescRaw q hq L pub rootLv xs).circ E0
      (E0 * modeSelect (fun y => liftOp (eIfaceC' hq) (decUCC hq (Depth.kk q + 1) (xs y)))) 1
      (teleWeights (Prop21.tauRec detScheduleBanks hq (Depth.kk q + 1))) := by
    rw [rootSelectDescRaw_circ]
    exact Prop21.recordsAre_seq_one_left hrec_pre (Prop21.recordsAre_seq_one_right hrec_mid hrec_post)
  exact Prop21.implements_of_recordsAre hrec_all (Prop21.validWeights_teleWeights _)

/-- Pure computable cast on persistent wires mapping `Fin (concWorkC q)` to `Fin (Round.concWork q)`. -/
def persMapC (q L : ℕ) :
    RootPersC q L → (Fin 2 ⊕ (Fin L ⊕ (Fin q ⊕ Fin (Round.concWork q)))) :=
  Sum.map id (Sum.map id (Sum.map id (toConcWork q)))

lemma persMapC_injective (q L : ℕ) : Function.Injective (persMapC q L) :=
  Sum.map_injective.2 ⟨Function.injective_id,
    Sum.map_injective.2 ⟨Function.injective_id,
      Sum.map_injective.2 ⟨Function.injective_id, toConcWork_injective q⟩⟩⟩

/-- Pure computable wire map from `RootWireC` to the flattened canonical selection wire type
`(Fin 2 ⊕ (Fin L ⊕ (Fin q ⊕ Fin (Round.concWork q)))) ⊕ Fin (rootTmpNC q Lr Lc scrRoot)`. -/
def rootWireMapC (q L Lr Lc scrRoot : ℕ) :
    RootWireC q L Lr Lc scrRoot →
      ((Fin 2 ⊕ (Fin L ⊕ (Fin q ⊕ Fin (Round.concWork q)))) ⊕
        Fin (rootTmpNC q Lr Lc scrRoot)) :=
  Sum.map (persMapC q L) (eRootTmpC q Lr Lc scrRoot)

lemma rootWireMapC_injective (q L Lr Lc scrRoot : ℕ) :
    Function.Injective (rootWireMapC q L Lr Lc scrRoot) :=
  Sum.map_injective.2 ⟨persMapC_injective q L, (eRootTmpC q Lr Lc scrRoot).injective⟩

/-- **Canonical 100% computable `CircuitDesc` mirror of Proposition 3.1 selection on `finUnitC`**. -/
def rootSelectDesc (q : ℕ) (hq : 4095 ≤ q) (L : ℕ)
    (xs : Bits (Fin L) → Round.FDesc (polyWalshFamC q) (Depth.kk q + 1))
    (pub : PublicLevelData q) :
    Σ t : ℕ, CircuitDesc ((Fin 2 ⊕ (Fin L ⊕ (Fin q ⊕ Fin (Round.concWork q)))) ⊕ Fin t) :=
  let Lr0 := (L + 1) / 2
  let Lc0 := L / 2
  let rootLv := descLevel_upto q hq pub (Depth.kk q + 1) (by omega) le_rfl
  let scrR := rootLv.scrN Lr0 Lc0 0
  ⟨rootTmpNC q Lr0 Lc0 scrR,
    (rootSelectDescRaw q hq L pub rootLv xs).map (rootWireMapC q L Lr0 Lc0 scrR)⟩

private noncomputable def eToConcWork (q : ℕ) : Fin (concWorkC q) ≃ Fin (Round.concWork q) where
  toFun := toConcWork q
  invFun i := ⟨i.1, (concWorkC_eq q).symm ▸ i.2⟩
  left_inv _ := Fin.ext rfl
  right_inv _ := Fin.ext rfl

private noncomputable def ePersC (q L : ℕ) :
    RootPersC q L ≃ (Fin 2 ⊕ (Fin L ⊕ (Fin q ⊕ Fin (Round.concWork q)))) :=
  Equiv.sumCongr (Equiv.refl (Fin 2))
    (Equiv.sumCongr (Equiv.refl (Fin L))
      (Equiv.sumCongr (Equiv.refl (Fin q)) (eToConcWork q)))

private lemma ePersC_coe (q L : ℕ) : (ePersC q L : _ → _) = persMapC q L := by
  funext x; rcases x with b | (i | (j | w)) <;> rfl

private lemma wc_rootWireMapC (q L Lr Lc scrRoot : ℕ) :
    WireCompat (rootWireMapC q L Lr Lc scrRoot) Sum.inl Sum.inl (persMapC q L) where
  inj_f := rootWireMapC_injective q L Lr Lc scrRoot
  inj_i₁ := Sum.inl_injective
  inj_i₂ := Sum.inl_injective
  inj_h := persMapC_injective q L
  comm := fun _ => rfl
  temp := by
    rintro (p | t) hp
    · exact absurd ⟨p, rfl⟩ hp
    · rintro ⟨p', hp'⟩; cases hp'

private lemma liftOp_persMapC_modeSelect (q L : ℕ)
    (U : Bits (Fin L) → Op (Fin q ⊕ Fin (concWorkC q))) :
    liftOp (persMapC q L) (modeSelect U) =
      modeSelect (fun y => liftOp (Sum.map id (toConcWork q)) (U y)) := by
  let eW : (Fin q ⊕ Fin (concWorkC q)) ≃ (Fin q ⊕ Fin (Round.concWork q)) :=
    Equiv.sumCongr (Equiv.refl (Fin q)) (eToConcWork q)
  have heW : (eW : _ → _) = Sum.map id (toConcWork q) := by
    funext x; rcases x with j | w <;> rfl
  rw [← ePersC_coe q L, ← heW]
  ext a b
  have hAg : AgreeOff (ePersC q L) a b :=
    fun v hv => absurd ⟨(ePersC q L).symm v, Equiv.apply_symm_apply _ v⟩ hv
  rw [liftOp_apply (ePersC q L).injective, if_pos hAg, modeSelect_apply_rootC,
    modeSelect_apply_rootC]
  have hm : (a ∘ ePersC q L) ∘ Sum.inl = a ∘ Sum.inl := rfl
  have hm' : (b ∘ ePersC q L) ∘ Sum.inl = b ∘ Sum.inl := rfl
  have hl : ((a ∘ ePersC q L) ∘ Sum.inr) ∘ Sum.inl = (a ∘ Sum.inr) ∘ Sum.inl := rfl
  have hl' : ((b ∘ ePersC q L) ∘ Sum.inr) ∘ Sum.inl = (b ∘ Sum.inr) ∘ Sum.inl := rfl
  rw [hm, hm', hl, hl']
  split_ifs with hcond
  · rw [modeOp_liftOp_equiv eW]
    rfl
  · rfl

private lemma liftOp_toConcWork_eIfaceC'_eq_finUnitC {q : ℕ} (hq : 4095 ≤ q)
    (x : Round.FDesc (polyWalshFamC q) (Depth.kk q + 1)) :
    liftOp (Sum.map id (toConcWork q)) (liftOp (eIfaceC' hq) (decUCC hq (Depth.kk q + 1) x)) =
      finUnitC x := by
  rw [← liftOp_eIfaceC'_decUCC_eq_finUnitC hq x]
  let eW : (Fin q ⊕ Fin (concWorkC q)) ≃ (Fin q ⊕ Fin (Round.concWork q)) :=
    Equiv.sumCongr (Equiv.refl (Fin q)) (eToConcWork q)
  have heW : (eW : _ → _) = Sum.map id (toConcWork q) := by
    funext u; rcases u with j | w <;> rfl
  let eAll : WWLC q ⊕ Round.DWL q ≃ Fin q ⊕ Fin (Round.concWork q) := (eIfaceC' hq).trans eW
  have heAll : (eAll : _ → _) = Sum.map id (toConcWork q) ∘ eIfaceC' hq := by
    funext u; simp [eAll, heW]
  rw [← heAll, ← heW]
  ext a b
  have hAgW : AgreeOff eW a b := fun v hv => absurd ⟨eW.symm v, Equiv.apply_symm_apply _ v⟩ hv
  have hAgI : AgreeOff (eIfaceC' hq) (a ∘ eW) (b ∘ eW) :=
    fun v hv => absurd ⟨(eIfaceC' hq).symm v, Equiv.apply_symm_apply _ v⟩ hv
  have hAgAll : AgreeOff eAll a b :=
    fun v hv => absurd ⟨eAll.symm v, Equiv.apply_symm_apply _ v⟩ hv
  rw [liftOp_apply eW.injective, if_pos hAgW, liftOp_apply (eIfaceC' hq).injective, if_pos hAgI,
    liftOp_apply eAll.injective, if_pos hAgAll]
  rfl

private lemma linExpr_domC {a b c d' e f g h i K x1 x2 x3 x4 x5 x6 x7 x8 x9 : ℝ}
    (hx1 : 0 ≤ x1) (hx2 : 0 ≤ x2) (hx3 : 0 ≤ x3) (hx4 : 0 ≤ x4) (hx5 : 0 ≤ x5)
    (hx6 : 0 ≤ x6) (hx7 : 0 ≤ x7) (hx8 : 0 ≤ x8) (hx9 : 0 ≤ x9)
    (ha : a ≤ K) (hb : b ≤ K) (hc : c ≤ K) (hd : d' ≤ K) (he : e ≤ K)
    (hf : f ≤ K) (hg : g ≤ K) (hh : h ≤ K) (hi : i ≤ K) :
    a * x1 + b * x2 + c * x3 + d' * x4 + e * x5 + f * x6 + g * x7 + h * x8 + i * x9 ≤
      K * (x1 + x2 + x3 + x4 + x5 + x6 + x7 + x8 + x9) := by
  have t1 := mul_le_mul_of_nonneg_right ha hx1
  have t2 := mul_le_mul_of_nonneg_right hb hx2
  have t3 := mul_le_mul_of_nonneg_right hc hx3
  have t4 := mul_le_mul_of_nonneg_right hd hx4
  have t5 := mul_le_mul_of_nonneg_right he hx5
  have t6 := mul_le_mul_of_nonneg_right hf hx6
  have t7 := mul_le_mul_of_nonneg_right hg hx7
  have t8 := mul_le_mul_of_nonneg_right hh hx8
  have t9 := mul_le_mul_of_nonneg_right hi hx9
  linarith

/-- **Headline specification of `rootSelectDesc`**: there is a single universal constant
`C_sel ≥ 1` such that for all `4095 ≤ q`, `L : ℕ`, `xs`, and valid `pub : PublicLevelData q`,
`rootSelectDesc q hq L xs pub` produces a non-cross-dependent `CircuitDesc` whose decoded circuit
is `Elem`, implements `modeSelect (fun y => finUnitC (xs y))`, and meets the three global-mode selector (43)–(44)
resource bounds. -/
theorem rootSelectDesc_spec :
    ∃ C_sel : ℝ, 1 ≤ C_sel ∧
      ∀ (q : ℕ) (hq : 4095 ≤ q) (L : ℕ)
        (xs : Bits (Fin L) → Round.FDesc (polyWalshFamC q) (Depth.kk q + 1))
        (pub : PublicLevelData q), pub.Valid hq →
        let r := rootSelectDesc q hq L xs pub
        r.2.NoCrossDep ∧
        r.2.circ.Elem ∧
        Implements r.2.circ
          (cleanEmb (Fin 2 ⊕ (Fin L ⊕ (Fin q ⊕ Fin (Round.concWork q)))) (Fin r.1))
          (modeSelect fun y => finUnitC (xs y)) ∧
        (r.2.circ.tofCount : ℝ) ≤ C_sel * ((2 : ℝ) ^ q * Real.sqrt ((2 : ℝ) ^ L)) ∧
        (Fintype.card ((Fin 2 ⊕ (Fin L ⊕ (Fin q ⊕ Fin (Round.concWork q)))) ⊕ Fin r.1) : ℝ) ≤
          C_sel * ((2 : ℝ) ^ q * Real.sqrt ((2 : ℝ) ^ L)) ∧
        ((r.1 + r.2.circ.opCount : ℕ) : ℝ) ≤
          C_sel * (((2 : ℝ) ^ q) ^ 2 * (2 : ℝ) ^ L /
            Real.logb 2 (2 + (2 : ℝ) ^ q * (2 : ℝ) ^ L)) := by
  obtain ⟨C_G, hCG, hG_root⟩ :=
    Prop21.elemLevel_root_G_loc_le polyWalshCoherentSeedFamC detScheduleBanks
  set C_lin : ℝ := C_G
  set C_ind : ℝ := 16
  set C_prod : ℝ := 2 * C_G
  set C0 : ℝ := Real.sqrt detScheduleBanks.C_A with hC0_def
  set C1 : ℝ := max C_ind 1 with hC1_def
  set C2 : ℝ := max C_lin C_prod with hC2_def
  set S0 : ℝ := (2 : ℝ) ^ 78 with hS0_def
  set Kt : ℝ := 10 + 6 * S0 + C_lin with hKt_def
  set Kw : ℝ := 210 + 6 * S0 + C_lin with hKw_def
  set Ko1 : ℝ := Kw + 130 + 84 * S0 + C_lin with hKo1_def
  set Ko2 : ℝ := 72 * S0 with hKo2_def
  set Ko3 : ℝ := 96 with hKo3_def
  have hClin : 0 ≤ C_lin := hCG
  have hCprod : 0 ≤ C_prod := by linarith
  have hC0 : 1 ≤ C0 := Real.one_le_sqrt.2 detScheduleBanks.one_le_C_A
  have hC1 : 0 ≤ C1 := le_trans zero_le_one (le_max_right _ _)
  have hC2 : 0 ≤ C2 := le_trans hClin (le_max_left _ _)
  have hS0 : 0 ≤ S0 := by positivity
  have hKt : 0 ≤ Kt := by linarith
  have hKw : 0 ≤ Kw := by linarith
  have hKo1 : 0 ≤ Ko1 := by linarith
  have hKo2 : 0 ≤ Ko2 := by linarith
  have hKo3 : 0 ≤ Ko3 := by norm_num
  refine ⟨Prop21.cselConst C0 C1 C2 Kt Kw Ko1 Ko2 Ko3,
    Prop21.one_le_cselConst C0 C1 C2 Kt Kw Ko1 Ko2 Ko3,
    fun q hq L xs pub hpub => ?_⟩
  dsimp only [rootSelectDesc]
  let Lr := (L + 1) / 2
  let Lc := L / 2
  let rootLv := descLevel_upto q hq pub (Depth.kk q + 1) (by omega) le_rfl
  let scrRoot := rootLv.scrN Lr Lc 0
  let t := rootTmpNC q Lr Lc scrRoot
  let dRaw := rootSelectDescRaw q hq L pub rootLv xs
  let fMap := rootWireMapC q L Lr Lc scrRoot
  let D := dRaw.map fMap
  have hfinj : Function.Injective fMap := rootWireMapC_injective q L Lr Lc scrRoot
  have hnc : D.NoCrossDep :=
    CircuitDesc.noCrossDep_map fMap (rootSelectDescRaw_noCrossDep q hq L pub rootLv xs)
  have hcirc : D.circ = dRaw.circ.map fMap := CircuitDesc.circ_map hfinj dRaw
  have helem : D.circ.Elem := by
    rw [hcirc]
    exact (rootSelectDescRaw_elem q hq L pub rootLv xs).map hfinj
  have himp : Implements D.circ
      (cleanEmb (Fin 2 ⊕ (Fin L ⊕ (Fin q ⊕ Fin (Round.concWork q)))) (Fin t))
      (modeSelect fun y => finUnitC (xs y)) := by
    rw [hcirc]
    have hraw := rootSelectDescRaw_implements q hq L hpub rootLv xs
    rw [cleanEmb_eq] at hraw ⊢
    have hmapped := hraw.map (wc_rootWireMapC q L Lr Lc scrRoot)
    rw [liftOp_persMapC_modeSelect] at hmapped
    have hfn : (fun y => liftOp (Sum.map id (toConcWork q))
        (liftOp (eIfaceC' hq) (decUCC hq (Depth.kk q + 1) (xs y)))) =
        (fun y => finUnitC (xs y)) :=
      funext fun y => liftOp_toConcWork_eIfaceC'_eq_finUnitC hq (xs y)
    rwa [hfn] at hmapped
  -- Unpack `LevelBounds` at `Lin = 0` and uniform six-counter root bounds.
  let rootRef := Prop21.elemLevel_root polyWalshCoherentSeedFamC detScheduleBanks hq
  obtain ⟨hbW, hbT, hbG⟩ := rootLv.buildDesc_bounds Lr Lc 0 (rootPC xs) (rootLevWiresC hq)
  simp only [pow_zero, mul_one] at hbW hbT hbG
  have hdom := Prop21.elemLevel_upto_cost_dom polyWalshCoherentSeedFamC detScheduleBanks
    hq (Depth.kk q + 1) (by omega) le_rfl
  have hG : (rootRef.cost.G_loc : ℝ) ≤ C_lin * (2 : ℝ) ^ q := hG_root hq
  have hT : (rootRef.cost.T_loc : ℝ) ≤ C_lin * (2 : ℝ) ^ q :=
    (Nat.cast_le.2 hdom.1).trans hG
  have hW : (rootRef.cost.W_loc : ℝ) ≤ C_lin * (2 : ℝ) ^ q :=
    (Nat.cast_le.2 hdom.2.1).trans hG
  have hRT : (rootRef.cost.readTot : ℝ) ≤ C_lin * (2 : ℝ) ^ q :=
    (Nat.cast_le.2 hdom.2.2).trans hG
  have hI : (rootRef.cost.indOps : ℝ) ≤
      C_ind * ((q : ℝ) + 1) ^ 4 * (2 : ℝ) ^ (2 * Depth.LL q) :=
    Prop21.elemLevel_root_indOps_le polyWalshCoherentSeedFamC detScheduleBanks hq
  have hRP : (rootRef.cost.readProd : ℝ) ≤
      C_prod * ((q : ℝ) + 1) ^ 4 * (2 : ℝ) ^ (2 * Depth.LL q) * (2 : ℝ) ^ q := by
    calc (rootRef.cost.readProd : ℝ)
        ≤ 2 * ((q : ℝ) + 1) ^ 4 * (2 : ℝ) ^ (2 * Depth.LL q) * (rootRef.cost.readTot : ℝ) :=
          Prop21.elemLevel_root_readProd_le polyWalshCoherentSeedFamC detScheduleBanks hq
      _ ≤ 2 * ((q : ℝ) + 1) ^ 4 * (2 : ℝ) ^ (2 * Depth.LL q) * (C_G * (2 : ℝ) ^ q) :=
          mul_le_mul_of_nonneg_left hRT (by positivity)
      _ = C_prod * ((q : ℝ) + 1) ^ 4 * (2 : ℝ) ^ (2 * Depth.LL q) * (2 : ℝ) ^ q := by
          dsimp only [C_prod]; ring
  set w0R : ℝ := (Prop21.wLevH detScheduleBanks.bank hq (Depth.kk q + 1) : ℝ) with hw0R_def
  set nTr0R : ℝ := (Prop21.nTrH hq (Depth.kk q + 1) : ℝ) with hnTr0R_def
  set A_max : ℝ := C1 * ((q : ℝ) + 1) ^ 4 * (2 : ℝ) ^ (2 * Depth.LL q) with hA_def
  set R_tot : ℝ := C2 * (2 : ℝ) ^ q with hR_def
  set d : ℝ := (2 : ℝ) ^ q with hd_def
  set Mr : ℝ := (2 : ℝ) ^ Lr with hMr_def
  set Mc : ℝ := (2 : ℝ) ^ Lc with hMc_def
  set linExpr : ℝ := Mr * (d + w0R + A_max) + Mc * (d + w0R + R_tot) + d + (q : ℝ) + (L : ℝ)
  have hlinEq : linExpr =
      Mr * d + Mr * w0R + Mr * A_max + Mc * d + Mc * w0R + Mc * R_tot + d + (q : ℝ) + (L : ℝ) := by
    dsimp only [linExpr]; ring
  have hd1 : 1 ≤ d := one_le_pow₀ (by norm_num)
  have hMr1 : 1 ≤ Mr := one_le_pow₀ (by norm_num)
  have hMc1 : 1 ≤ Mc := one_le_pow₀ (by norm_num)
  have hw0_nn : 0 ≤ w0R := Nat.cast_nonneg _
  have hw0_le : w0R ≤ C0 * d := Prop21.wLevH_root_le detScheduleBanks hq
  have hnTr_le : nTr0R ≤ S0 := by
    dsimp only [nTr0R, S0]; exact_mod_cast Prop21.nTrH_root_le hq
  have hA0 : 0 ≤ A_max := by positivity
  have hR0 : 0 ≤ R_tot := by positivity
  have hI_le : (rootRef.cost.indOps : ℝ) ≤ A_max :=
    hI.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)) (by positivity))
  have hRT_le : (rootRef.cost.readTot : ℝ) ≤ R_tot :=
    hRT.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))
  have hRP_le : (rootRef.cost.readProd : ℝ) ≤ A_max * R_tot := by
    have h1 : C_prod ≤ C1 * C2 := by
      have h1a : (1 : ℝ) ≤ C1 := le_max_right _ _
      have h1b : C_prod ≤ C2 := le_max_right _ _
      calc C_prod = 1 * C_prod := (one_mul _).symm
        _ ≤ C1 * C2 := mul_le_mul h1a h1b hCprod hC1
    calc (rootRef.cost.readProd : ℝ)
        ≤ C_prod * (((q : ℝ) + 1) ^ 4 * (2 : ℝ) ^ (2 * Depth.LL q) * d) := by linarith
      _ ≤ (C1 * C2) * (((q : ℝ) + 1) ^ 4 * (2 : ℝ) ^ (2 * Depth.LL q) * d) :=
          mul_le_mul_of_nonneg_right h1 (by positivity)
      _ = A_max * R_tot := by rw [hA_def, hR_def]; ring
  have hMr_le_Mrd : Mr ≤ Mr * d := le_mul_of_one_le_right (by positivity) hd1
  have hMc_le_Mcd : Mc ≤ Mc * d := le_mul_of_one_le_right (by positivity) hd1
  have hw0_le_Mrw : w0R ≤ Mr * w0R := le_mul_of_one_le_left hw0_nn hMr1
  have hI_Mr : (rootRef.cost.indOps : ℝ) * Mr ≤ Mr * A_max := by
    rw [mul_comm]; exact mul_le_mul_of_nonneg_left hI_le (by positivity)
  have hRT_Mc : (rootRef.cost.readTot : ℝ) * Mc ≤ Mc * R_tot := by
    rw [mul_comm]; exact mul_le_mul_of_nonneg_left hRT_le (by positivity)
  have hx1 : 0 ≤ Mr * d := by positivity
  have hx2 : 0 ≤ Mr * w0R := by positivity
  have hx3 : 0 ≤ Mr * A_max := by positivity
  have hx4 : 0 ≤ Mc * d := by positivity
  have hx5 : 0 ≤ Mc * w0R := by positivity
  have hx6 : 0 ≤ Mc * R_tot := by positivity
  have hx7 : 0 ≤ d := by positivity
  have hx8 : 0 ≤ (q : ℝ) := Nat.cast_nonneg _
  have hx9 : 0 ≤ (L : ℝ) := Nat.cast_nonneg _
  -- 1. Toffoli count bound
  have htof_le : (D.circ.tofCount : ℝ) ≤ Kt * linExpr := by
    have hmap : D.circ.tofCount = dRaw.circ.tofCount := by rw [hcirc, Circ.tofCount_map]
    have hraw : dRaw.circ.tofCount =
        ((rootPreBaseC (q := q) (L := L) (scrRoot := scrRoot)).map Gate.tof).sum +
        ((rootDecCC (q := q) (L := L) (scrRoot := scrRoot)).map Gate.tof).sum +
        ((rootGridPrepAllC (q := q) (L := L) (scrRoot := scrRoot) rootLv.mat xs).map Gate.tof).sum +
        ((rootDecCC (q := q) (L := L) (scrRoot := scrRoot)).reverse.map Gate.tof).sum +
        (rootLv.buildDesc Lr Lc 0 (rootPC xs) (rootLevWiresC hq)).circ.tofCount +
        ((rootPreBaseC (q := q) (L := L) (scrRoot := scrRoot)).reverse.map Gate.tof).sum := by
      dsimp only [dRaw]
      rw [rootSelectDescRaw_circ]
      simp only [Circ.tofCount_seq, Circ.tofCount_ofList, List.map_append, List.sum_append]
      ring
    have hpreT : ((rootPreBaseC (q := q) (L := L) (scrRoot := scrRoot)).map Gate.tof).sum ≤ 2 ^ Lr := by
      simpa only [rootPreBaseC, List.map_append, List.sum_append, Prop21.tof_modeConvG,
        Prop21.tof_decoder, zero_add] using Nat.sub_le (2 ^ Lr) 1
    have hdecCT : ((rootDecCC (q := q) (L := L) (scrRoot := scrRoot)).map Gate.tof).sum ≤ 2 ^ Lc := by
      simpa only [rootDecCC, Prop21.tof_decoder] using Nat.sub_le (2 ^ Lc) 1
    have hgridT := tof_rootGridPrepAllC_le (q := q) (L := L) (scrRoot := scrRoot) rootLv.mat xs
    rw [wLevHC_eq_wLevH hq (Depth.kk q + 1), nTrHC_eq hq (Depth.kk q + 1)] at hgridT
    have hrev1 : ((rootPreBaseC (q := q) (L := L) (scrRoot := scrRoot)).reverse.map Gate.tof).sum =
        ((rootPreBaseC (q := q) (L := L) (scrRoot := scrRoot)).map Gate.tof).sum := by
      rw [List.map_reverse, List.sum_reverse]
    have hrev2 : ((rootDecCC (q := q) (L := L) (scrRoot := scrRoot)).reverse.map Gate.tof).sum =
        ((rootDecCC (q := q) (L := L) (scrRoot := scrRoot)).map Gate.tof).sum := by
      rw [List.map_reverse, List.sum_reverse]
    have hnat : D.circ.tofCount ≤
        2 * 2 ^ Lr + 2 * 2 ^ Lc +
        3 * Prop21.nTrH hq (Depth.kk q + 1) *
          (2 * (2 ^ Lr + 2 ^ Lc) * Prop21.wLevH detScheduleBanks.bank hq (Depth.kk q + 1)) +
        (rootRef.cost.T_loc + 8 * rootRef.cost.indOps * 2 ^ Lr + 4 * rootRef.cost.readTot * 2 ^ Lc) := by
      rw [hmap, hraw, hrev1, hrev2]
      dsimp only [Lr, Lc, rootRef, Prop21.elemLevel_root] at hpreT hdecCT hgridT hbT ⊢
      omega
    have hreal : (D.circ.tofCount : ℝ) ≤
        2 * Mr + 2 * Mc + 6 * nTr0R * (Mr + Mc) * w0R +
        ((rootRef.cost.T_loc : ℝ) + 8 * (rootRef.cost.indOps : ℝ) * Mr +
          4 * (rootRef.cost.readTot : ℝ) * Mc) := by
      have hcast : (D.circ.tofCount : ℝ) ≤
          ((2 * 2 ^ Lr + 2 * 2 ^ Lc +
            3 * Prop21.nTrH hq (Depth.kk q + 1) *
              (2 * (2 ^ Lr + 2 ^ Lc) * Prop21.wLevH detScheduleBanks.bank hq (Depth.kk q + 1)) +
            (rootRef.cost.T_loc + 8 * rootRef.cost.indOps * 2 ^ Lr +
              4 * rootRef.cost.readTot * 2 ^ Lc) : ℕ) : ℝ) := Nat.cast_le.2 hnat
      push_cast at hcast
      linarith only [hcast]
    have h3 : 6 * nTr0R * (Mr + Mc) * w0R ≤ 6 * S0 * (Mr * w0R + Mc * w0R) := by
      have hstep := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hnTr_le (by norm_num : (0 : ℝ) ≤ 6))
        (by positivity : 0 ≤ (Mr + Mc) * w0R)
      linarith only [hstep]
    have h6 := linExpr_domC (K := Kt) hx1 hx2 hx3 hx4 hx5 hx6 hx7 hx8 hx9
      (a := 2) (b := 6 * S0) (c := 8) (d' := 2) (e := 6 * S0) (f := 4) (g := C_lin) (h := 0) (i := 0)
      (by linarith only [hKt_def, hS0, hClin]) (by linarith only [hKt_def, hClin])
      (by linarith only [hKt_def, hS0, hClin]) (by linarith only [hKt_def, hS0, hClin])
      (by linarith only [hKt_def, hClin]) (by linarith only [hKt_def, hS0, hClin])
      (by linarith only [hKt_def, hS0]) (by linarith only [hKt]) (by linarith only [hKt])
    rw [hlinEq]
    linarith only [hreal, hMr_le_Mrd, hMc_le_Mcd, h3, hI_Mr, hRT_Mc, hT, h6]
  -- 2. Width bound
  have hwid_le :
      (Fintype.card ((Fin 2 ⊕ (Fin L ⊕ (Fin q ⊕ Fin (Round.concWork q)))) ⊕ Fin t) : ℝ) ≤
        Kw * linExpr := by
    have hcardT : t = 3 + 2 ^ Lr + 2 ^ Lc +
        2 ^ Lr * Prop21.wLevH detScheduleBanks.bank hq (Depth.kk q + 1) +
        2 ^ Lc * Prop21.wLevH detScheduleBanks.bank hq (Depth.kk q + 1) +
        Prop21.nTrH hq (Depth.kk q + 1) * 3 *
          (Prop21.wLevH detScheduleBanks.bank hq (Depth.kk q + 1) +
           Prop21.wLevH detScheduleBanks.bank hq (Depth.kk q + 1)) + scrRoot :=
      rootTmpNC_eq_card hq Lr Lc scrRoot
    have hcardAll : Fintype.card ((Fin 2 ⊕ (Fin L ⊕ (Fin q ⊕ Fin (Round.concWork q)))) ⊕ Fin t) =
        2 + L + q + Round.concWork q + t := by
      simp only [Fintype.card_sum, Fintype.card_fin]; ring
    have hconc : (Round.concWork q : ℝ) ≤ 200 * d := Round.concWork_le q
    have hscrR : (scrRoot : ℝ) ≤ (rootRef.cost.W_loc : ℝ) +
        4 * (rootRef.cost.indOps : ℝ) * Mr + 4 * (rootRef.cost.readTot : ℝ) * Mc := by
      have hcast : (scrRoot : ℝ) ≤ ((rootRef.cost.W_loc + 4 * rootRef.cost.indOps * 2 ^ Lr +
          4 * rootRef.cost.readTot * 2 ^ Lc : ℕ) : ℝ) := Nat.cast_le.2 hbW
      push_cast at hcast
      exact hcast
    have hallR :
        (Fintype.card ((Fin 2 ⊕ (Fin L ⊕ (Fin q ⊕ Fin (Round.concWork q)))) ⊕ Fin t) : ℝ) =
        5 + (L : ℝ) + (q : ℝ) + (Round.concWork q : ℝ) + Mr + Mc +
        Mr * w0R + Mc * w0R + 6 * nTr0R * w0R + (scrRoot : ℝ) := by
      rw [hcardAll, hcardT]; push_cast; ring
    have h3 : 6 * nTr0R * w0R ≤ 6 * S0 * (Mr * w0R) := by
      have h3a := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hnTr_le (by norm_num : (0 : ℝ) ≤ 6)) hw0_nn
      have h3b := mul_le_mul_of_nonneg_left hw0_le_Mrw (by positivity : 0 ≤ 6 * S0)
      linarith only [h3a, h3b]
    have h7 := linExpr_domC (K := Kw) hx1 hx2 hx3 hx4 hx5 hx6 hx7 hx8 hx9
      (a := 1) (b := 1 + 6 * S0) (c := 4) (d' := 1) (e := 1) (f := 4) (g := 205 + C_lin)
      (h := 1) (i := 1)
      (by linarith only [hKw_def, hS0, hClin]) (by linarith only [hKw_def, hClin])
      (by linarith only [hKw_def, hS0, hClin]) (by linarith only [hKw_def, hS0, hClin])
      (by linarith only [hKw_def, hS0, hClin]) (by linarith only [hKw_def, hS0, hClin])
      (by linarith only [hKw_def, hS0]) (by linarith only [hKw_def, hS0, hClin])
      (by linarith only [hKw_def, hS0, hClin])
    rw [hlinEq]
    linarith only [hallR, hconc, hscrR, hMr_le_Mrd, hMc_le_Mcd, h3, hI_Mr, hRT_Mc, hW, hd1, h7]
  -- 3. Operations + preparation count bound
  have hops_le : ((t + D.circ.opCount : ℕ) : ℝ) ≤
      Ko1 * linExpr +
      Ko2 * ((Mr * w0R) * (Mc * w0R) / Real.logb 2 (2 + Mc * w0R)) +
      Ko3 * ((Mr * Mc / Real.logb 2 (2 + Mc)) * (A_max * R_tot)) := by
    have ht_le_wid : (t : ℝ) ≤
        (Fintype.card ((Fin 2 ⊕ (Fin L ⊕ (Fin q ⊕ Fin (Round.concWork q)))) ⊕ Fin t) : ℝ) := by
      have : t ≤ Fintype.card ((Fin 2 ⊕ (Fin L ⊕ (Fin q ⊕ Fin (Round.concWork q)))) ⊕ Fin t) := by
        simp only [Fintype.card_sum, Fintype.card_fin]; omega
      exact_mod_cast this
    have hmap : D.circ.opCount = dRaw.circ.opCount := by rw [hcirc, Circ.opCount_map]
    have hraw : dRaw.circ.opCount =
        (rootPreBaseC (q := q) (L := L) (scrRoot := scrRoot)).length +
        (rootDecCC (q := q) (L := L) (scrRoot := scrRoot)).length +
        (rootGridPrepAllC (q := q) (L := L) (scrRoot := scrRoot) rootLv.mat xs).length +
        (rootDecCC (q := q) (L := L) (scrRoot := scrRoot)).reverse.length +
        (rootLv.buildDesc Lr Lc 0 (rootPC xs) (rootLevWiresC hq)).circ.opCount +
        (rootPreBaseC (q := q) (L := L) (scrRoot := scrRoot)).reverse.length := by
      dsimp only [dRaw]
      rw [rootSelectDescRaw_circ]
      simp only [Circ.opCount_seq, Circ.opCount_ofList, List.length_append]
      ring
    have hpreL : (rootPreBaseC (q := q) (L := L) (scrRoot := scrRoot)).length ≤ 2 * 2 ^ Lr + 3 := by
      simp only [rootPreBaseC, List.length_append, Prop21.length_modeConvG, Prop21.length_decoder]
      dsimp only [Lr]; omega
    have hdecCL : (rootDecCC (q := q) (L := L) (scrRoot := scrRoot)).length ≤ 2 * 2 ^ Lc := by
      simp only [rootDecCC, Prop21.length_decoder]
      dsimp only [Lc]; omega
    have hpreLR : ((rootPreBaseC (q := q) (L := L) (scrRoot := scrRoot)).length : ℝ) ≤ 2 * Mr + 3 := by
      dsimp only [Mr]; exact_mod_cast hpreL
    have hdecCLR : ((rootDecCC (q := q) (L := L) (scrRoot := scrRoot)).length : ℝ) ≤ 2 * Mc := by
      dsimp only [Mc]; exact_mod_cast hdecCL
    have hgridL := length_rootGridPrepAllC_le (q := q) (L := L) (scrRoot := scrRoot) rootLv.mat xs
    rw [wLevHC_eq_wLevH hq (Depth.kk q + 1), nTrHC_eq hq (Depth.kk q + 1)] at hgridL
    have hlogG_pos : 0 < Real.logb 2 (2 + Mc * w0R) := Prop21.logb_two_add_pos (by positivity)
    have hlogC_pos : 0 < Real.logb 2 (2 + Mc) := Prop21.logb_two_add_pos (by positivity)
    have hgridL' : ((rootGridPrepAllC (q := q) (L := L) (scrRoot := scrRoot) rootLv.mat xs).length : ℝ) ≤
        3 * S0 * (6 * (Mr * w0R) + 28 * (Mc * w0R) +
          24 * ((Mr * w0R) * (Mc * w0R) / Real.logb 2 (2 + Mc * w0R))) := by
      have hcastW : ((Prop21.wLevH detScheduleBanks.bank hq (Depth.kk q + 1) +
          Prop21.wLevH detScheduleBanks.bank hq (Depth.kk q + 1) : ℕ) : ℝ) = 2 * w0R := by
        push_cast; ring
      rw [hcastW] at hgridL
      have hinner :
          2 * (2 * w0R) + 2 * (Mr + Mc) * w0R + 2 * Mc * w0R +
            24 * (((Mr * w0R) * (Mc * w0R)) / Real.logb 2 (2 + Mc * w0R) + Mc * w0R) ≤
          6 * (Mr * w0R) + 28 * (Mc * w0R) +
            24 * ((Mr * w0R) * (Mc * w0R) / Real.logb 2 (2 + Mc * w0R)) := by
        linarith only [hw0_le_Mrw]
      have hinner_nn : 0 ≤ 6 * (Mr * w0R) + 28 * (Mc * w0R) +
          24 * ((Mr * w0R) * (Mc * w0R) / Real.logb 2 (2 + Mc * w0R)) := by positivity
      calc ((rootGridPrepAllC (q := q) (L := L) (scrRoot := scrRoot) rootLv.mat xs).length : ℝ)
          ≤ (3 * nTr0R) * (6 * (Mr * w0R) + 28 * (Mc * w0R) +
              24 * ((Mr * w0R) * (Mc * w0R) / Real.logb 2 (2 + Mc * w0R))) :=
            hgridL.trans (mul_le_mul_of_nonneg_left hinner (by positivity))
        _ ≤ (3 * S0) * (6 * (Mr * w0R) + 28 * (Mc * w0R) +
              24 * ((Mr * w0R) * (Mc * w0R) / Real.logb 2 (2 + Mc * w0R))) :=
            mul_le_mul_of_nonneg_right (by linarith only [hnTr_le]) hinner_nn
    have hbuildL : ((rootLv.buildDesc Lr Lc 0 (rootPC xs) (rootLevWiresC hq)).circ.opCount : ℝ) ≤
        C_lin * d + 32 * (Mr * A_max) + 120 * (Mc * R_tot) +
        96 * ((Mr * Mc / Real.logb 2 (2 + Mc)) * (A_max * R_tot)) := by
      have hfac : 0 ≤ Mr * Mc / Real.logb 2 (2 + Mc) := by positivity
      have h3 := mul_le_mul_of_nonneg_right hRP_le hfac
      change _ ≤ (rootRef.cost.G_loc : ℝ) + 32 * (rootRef.cost.indOps : ℝ) * Mr +
        120 * (rootRef.cost.readTot : ℝ) * Mc +
        96 * (rootRef.cost.readProd : ℝ) * (Mr * Mc / Real.logb 2 (2 + Mc)) at hbG
      linarith only [hbG, hG, hI_Mr, hRT_Mc, h3]
    have hcs_op : (D.circ.opCount : ℝ) =
        2 * ((rootPreBaseC (q := q) (L := L) (scrRoot := scrRoot)).length : ℝ) +
        2 * ((rootDecCC (q := q) (L := L) (scrRoot := scrRoot)).length : ℝ) +
        ((rootGridPrepAllC (q := q) (L := L) (scrRoot := scrRoot) rootLv.mat xs).length : ℝ) +
        ((rootLv.buildDesc Lr Lc 0 (rootPC xs) (rootLevWiresC hq)).circ.opCount : ℝ) := by
      rw [hmap, hraw, List.length_reverse, List.length_reverse]
      push_cast; ring
    have hlinPart :
        Kw * linExpr + (4 * (Mr * d) + 4 * (Mc * d) + 6 * d) +
        (18 * S0 * (Mr * w0R) + 84 * S0 * (Mc * w0R)) +
        (C_lin * d + 32 * (Mr * A_max) + 120 * (Mc * R_tot)) ≤ Ko1 * linExpr := by
      have hdom' := linExpr_domC (K := Ko1 - Kw) hx1 hx2 hx3 hx4 hx5 hx6 hx7 hx8 hx9
        (a := 4) (b := 18 * S0) (c := 32) (d' := 4) (e := 84 * S0) (f := 120) (g := 6 + C_lin)
        (h := 0) (i := 0)
        (by linarith only [hKo1_def, hS0, hClin]) (by linarith only [hKo1_def, hS0, hClin])
        (by linarith only [hKo1_def, hS0, hClin]) (by linarith only [hKo1_def, hS0, hClin])
        (by linarith only [hKo1_def, hClin]) (by linarith only [hKo1_def, hS0, hClin])
        (by linarith only [hKo1_def, hS0]) (by linarith only [hKo1_def, hS0, hClin])
        (by linarith only [hKo1_def, hS0, hClin])
      rw [hlinEq]
      linarith only [hdom']
    rw [Nat.cast_add, hcs_op]
    linarith only [ht_le_wid, hwid_le, hpreLR, hdecCLR, hgridL', hbuildL,
      hMr_le_Mrd, hMc_le_Mcd, hd1, hlinPart, hKo2_def, hKo3_def]
  have ⟨_, hB1, hB2, hB3⟩ := Prop21.discharge_three_bounds hC0 hC1 hC2 hKt hKw hKo1 hKo2 hKo3 hq
    hw0_nn hw0_le hA0 le_rfl hR0 le_rfl htof_le hwid_le hops_le
  exact ⟨hnc, helem, himp, hB1, hB2, hB3⟩

/-! ### Part 7.6: Structural Decomposition Equations & Closed-Form `selWireIdx` Offset Formulas -/

section StructuralAPI

/-- Explicit temporary wire count of `rootSelectDesc`. -/
lemma rootSelectDesc_fst (q : ℕ) (hq : 4095 ≤ q) (L : ℕ)
    (xs : Bits (Fin L) → Round.FDesc (polyWalshFamC q) (Depth.kk q + 1))
    (pub : PublicLevelData q) :
    (rootSelectDesc q hq L xs pub).1 =
      rootTmpNC q ((L + 1) / 2) (L / 2)
        ((descLevel_upto q hq pub (Depth.kk q + 1) (by omega) le_rfl).scrN ((L + 1) / 2) (L / 2) 0) :=
  rfl

/-- Explicit circuit description of `rootSelectDesc`. -/
lemma rootSelectDesc_snd (q : ℕ) (hq : 4095 ≤ q) (L : ℕ)
    (xs : Bits (Fin L) → Round.FDesc (polyWalshFamC q) (Depth.kk q + 1))
    (pub : PublicLevelData q) :
    (rootSelectDesc q hq L xs pub).2 =
      (rootSelectDescRaw q hq L pub
        (descLevel_upto q hq pub (Depth.kk q + 1) (by omega) le_rfl) xs).map
        (rootWireMapC q L ((L + 1) / 2) (L / 2)
          ((descLevel_upto q hq pub (Depth.kk q + 1) (by omega) le_rfl).scrN
            ((L + 1) / 2) (L / 2) 0)) :=
  rfl

/-- Structural decomposition of `rootSelectDescRaw`. -/
lemma rootSelectDescRaw_def (q : ℕ) (hq : 4095 ≤ q) (L : ℕ) (pub : PublicLevelData q)
    (rootLv : DescLevel q hq pub (Depth.kk q + 1) (by omega) le_rfl)
    (xs : Bits (Fin L) → Round.FDesc (polyWalshFamC q) (Depth.kk q + 1)) :
    let Lr0 := (L + 1) / 2
    let Lc0 := L / 2
    let scrR := rootLv.scrN Lr0 Lc0 0
    let preB := rootPreBaseC (q := q) (L := L) (scrRoot := scrR)
    let decC := rootDecCC (q := q) (L := L) (scrRoot := scrR)
    let gridP := rootGridPrepAllC (q := q) (L := L) (scrRoot := scrR) rootLv.mat xs
    rootSelectDescRaw q hq L pub rootLv xs =
      .seq (.gates (preB ++ decC ++ gridP ++ decC.reverse))
        (.seq (rootLv.buildDesc Lr0 Lc0 0 (rootPC xs) (rootLevWiresC hq))
          (.gates preB.reverse)) :=
  rfl

/-- Structural decomposition of `leafLevelBuildDesc`. -/
lemma leafLevelBuildDesc_def (q : ℕ) (hq : 4095 ≤ q) {Lr Lc Lin : ℕ}
    (P : Bits (Fin Lr) → Bits (Fin Lc) → Bits (Fin Lin) → Round.FDesc (polyWalshFamC q) 1)
    {ι : Type} [DecidableEq ι]
    (W : LevWiresC q 1 Lr Lc Lin (leafLevelScrNC q Lr Lc Lin) ι) :
    leafLevelBuildDesc q hq P W =
      nodeAssembleDesc q hq 0 (Nat.zero_lt_succ _) (leafNodeWiresOfLevC hq W) P fun τ d =>
        (leafCallWiresOfNodeC hq (leafNodeWiresOfLevC hq W) τ d).leafSlotCallDesc P
          (Prop21.colAtSlot q 0 τ) :=
  rfl

/-- Structural decomposition of `packedLevelBuildDesc`. -/
lemma packedLevelBuildDesc_def (q : ℕ) (hq : 4095 ≤ q) (pub : PublicLevelData q)
    {H : ℕ} (hH1 : 1 ≤ H) (hHk : H + 1 ≤ Depth.kk q + 1)
    (ch : DescLevel q hq pub H hH1 (by omega))
    {Lr Lc Lin : ℕ}
    (P : Bits (Fin Lr) → Bits (Fin Lc) → Bits (Fin Lin) → Round.FDesc (polyWalshFamC q) (H + 1))
    {ι : Type} [DecidableEq ι]
    (W : LevWiresC q (H + 1) Lr Lc Lin (packedLevelScrNC q H ch.scrN Lr Lc Lin) ι) :
    packedLevelBuildDesc q hq pub hH1 hHk ch P W =
      nodeAssembleDesc q hq H (by omega) (packNodeWiresOfLevC hq hH1 (by omega) ch.scrN W) P
        fun τ d =>
          (packCallWiresOfNodeC ch.scrN
            (packNodeWiresOfLevC hq hH1 (by omega) ch.scrN W) τ d).packedChildCallDesc
            (by omega) ch P (Prop21.colAtSlot q H τ) :=
  rfl

/-- The embedded child `LevWiresC` placement inside a packed child call is independent of `(τ, d)`,
so all `d = 0, 1, 2` calls in a time slot `τ` share the exact same child `DescLevel.buildDesc`
circuit description (only the parent pending-state register `rParent = NW.res τ d 0` varies). -/
lemma packCallWiresOfNodeC_toChildLevC_indep {q H : ℕ} (chScrN : ℕ → ℕ → ℕ → ℕ)
    {Lr Lc Lin : ℕ} {ι : Type}
    (NW : NodeWiresC q H Lr Lc Lin 1 (wLevHC q (H + 1)) (packCallScrNC q H chScrN Lr Lc Lin) ι)
    (τ₁ τ₂ : Fin (2 ^ Round.hcL q H)) (d₁ d₂ : Fin 3) :
    (packCallWiresOfNodeC chScrN NW τ₁ d₁).toChildLevC =
      (packCallWiresOfNodeC chScrN NW τ₂ d₂).toChildLevC := by
  have he : (packCallWiresOfNodeC chScrN NW τ₁ d₁).toChildLevC.e =
      (packCallWiresOfNodeC chScrN NW τ₂ d₂).toChildLevC.e := by
    funext x
    rcases x with (((i | j | k) | p | (⟨⟩ | ⟨⟩)) | (v | ⟨c, d, β⟩ | s)) <;>
      simp only [PackCallWiresC.toChildLevC, Function.comp_apply, PackCallWiresC.domOfChildLevC,
        packCallWiresOfNodeC, packCallMapC]
    refine Fin.addCases (fun k1 => ?_) (fun k2 => ?_) k
    · simp only [Fin.addCases_left]
      refine Fin.lastCases ?_ (fun k' => ?_) k1 <;>
        simp only [Fin.lastCases_last, Fin.lastCases_castSucc, packCallMapC]
    · simp only [Fin.addCases_right]
      cases (Prop21.eAddrFin q H).symm k2 <;> rfl
  cases h1 : (packCallWiresOfNodeC chScrN NW τ₁ d₁).toChildLevC
  cases h2 : (packCallWiresOfNodeC chScrN NW τ₂ d₂).toChildLevC
  rw [h1, h2] at he
  simp only [LevWiresC.mk.injEq]
  exact he

/-- The scratch register placement of `leafCallWiresOfNodeC` is independent of `(τ, d)`. -/
lemma leafCallWiresOfNodeC_scr_indep {q : ℕ} (hq : 4095 ≤ q) {Lr Lc Lin : ℕ} {ι : Type}
    (NW : NodeWiresC q 0 Lr Lc Lin 2 (wLeafC q) (leafSlotScrNC q Lc) ι)
    (τ : Fin (2 ^ Round.hcL q 0)) (d : Fin 3) :
    (leafCallWiresOfNodeC hq NW τ d).scr = fun s => NW.callScr (eLeafSlotScrC q Lc s) :=
  rfl

/-- The scratch register placement of `packCallWiresOfNodeC` is independent of `(τ, d)`. -/
lemma packCallWiresOfNodeC_scr_indep {q H : ℕ} (chScrN : ℕ → ℕ → ℕ → ℕ)
    {Lr Lc Lin : ℕ} {ι : Type}
    (NW : NodeWiresC q H Lr Lc Lin 1 (wLevHC q (H + 1)) (packCallScrNC q H chScrN Lr Lc Lin) ι)
    (τ : Fin (2 ^ Round.hcL q H)) (d : Fin 3) :
    (packCallWiresOfNodeC chScrN NW τ d).scr = NW.callScr :=
  rfl

/-! #### Closed-form `selWireIdx` formulas on every root wire -/

section SelWireIdxFormulas

variable {q L scrRoot : ℕ}

local notation "Lr0" => (L + 1) / 2
local notation "Lc0" => L / 2
local notation "w0C" => wLevHC q (Depth.kk q + 1)
local notation "nTr0C" => nTrHC q (Depth.kk q + 1)
local notation "tR" => rootTmpNC q Lr0 Lc0 scrRoot
local notation "fR" => rootWireMapC q L Lr0 Lc0 scrRoot

@[simp] lemma selWireIdx_rwMuC (b : Fin 2) :
    selWireIdx q L tR (fR (rwMuC b)) = b.1 := rfl

@[simp] lemma selWireIdx_rwLabRawC (i : Fin L) :
    selWireIdx q L tR (fR (rwLabRawC i)) = 2 + i.1 := rfl

@[simp] lemma selWireIdx_rwLabRCC (i : Fin (Lr0 + Lc0)) :
    selWireIdx q L tR (fR (rwLabRCC i)) = 2 + i.1 := rfl

@[simp] lemma selWireIdx_rwLabRC (i : Fin Lr0) :
    selWireIdx q L tR (fR (rwLabRC i)) = 2 + i.1 := rfl

@[simp] lemma selWireIdx_rwLabCC (j : Fin Lc0) :
    selWireIdx q L tR (fR (rwLabCC j)) = 2 + Lr0 + j.1 := by
  simp [selWireIdx, rootWireMapC, persMapC, rwLabCC, rwLabRCC, rwLabRawC, Prop21.eRootLab]
  omega

@[simp] lemma selWireIdx_rwTargC_data (hq : 4095 ≤ q) (d : Round.DWL q) :
    selWireIdx q L tR (fR (rwTargC hq (.inr d))) = 2 + L + (eDataC hq d).1 := rfl

@[simp] lemma selWireIdx_rwTargC_work (hq : 4095 ≤ q) (w : WWLC q) :
    selWireIdx q L tR (fR (rwTargC hq (.inl w))) = 2 + L + q + (eWorkC' hq w).1 := rfl

@[simp] lemma selWireIdx_rwAdjC :
    selWireIdx q L tR (fR rwAdjC) = 2 + L + q + concWorkC q := rfl

@[simp] lemma selWireIdx_rwEnC :
    selWireIdx q L tR (fR rwEnC) = 2 + L + q + concWorkC q + 1 := by
  change 2 + L + q + concWorkC q + (1 + 0) = _
  omega

@[simp] lemma selWireIdx_rwAccC :
    selWireIdx q L tR (fR rwAccC) = 2 + L + q + concWorkC q + 2 := by
  change 2 + L + q + concWorkC q + (1 + (1 + 0)) = _
  omega

@[simp] lemma selWireIdx_rwErC (r : Bits (Fin Lr0)) :
    selWireIdx q L tR (fR (rwErC r)) =
      2 + L + q + concWorkC q + 3 + ((Prop21.bitsEquivFin Lr0).symm r).1 := by
  change 2 + L + q + concWorkC q + ((1 + (1 + 1)) + ((Prop21.bitsEquivFin Lr0).symm r).1) = _
  omega

@[simp] lemma selWireIdx_rwEcC (c : Bits (Fin Lc0)) :
    selWireIdx q L tR (fR (rwEcC c)) =
      2 + L + q + concWorkC q + 3 + 2 ^ Lr0 + ((Prop21.bitsEquivFin Lc0).symm c).1 := by
  change 2 + L + q + concWorkC q +
    ((1 + (1 + 1)) + (2 ^ Lr0 + ((Prop21.bitsEquivFin Lc0).symm c).1)) = _
  omega

@[simp] lemma selWireIdx_rwBaC (r : Bits (Fin Lr0)) (β : Fin w0C) :
    selWireIdx q L tR (fR (rwBaC (r, β))) =
      2 + L + q + concWorkC q + (3 + (2 ^ Lr0 + 2 ^ Lc0)) +
        (w0C * ((Prop21.bitsEquivFin Lr0).symm r).1 + β.1) := by
  change 2 + L + q + concWorkC q +
    (((1 + (1 + 1)) + (2 ^ Lr0 + 2 ^ Lc0)) +
      (β.1 + w0C * ((Prop21.bitsEquivFin Lr0).symm r).1)) = _
  omega

@[simp] lemma selWireIdx_rwBbC (c : Bits (Fin Lc0)) (β : Fin w0C) :
    selWireIdx q L tR (fR (rwBbC (c, β))) =
      2 + L + q + concWorkC q + (3 + (2 ^ Lr0 + 2 ^ Lc0)) + 2 ^ Lr0 * w0C +
        (w0C * ((Prop21.bitsEquivFin Lc0).symm c).1 + β.1) := by
  change 2 + L + q + concWorkC q +
    (((1 + (1 + 1)) + (2 ^ Lr0 + 2 ^ Lc0)) +
      (2 ^ Lr0 * w0C + (β.1 + w0C * ((Prop21.bitsEquivFin Lc0).symm c).1))) = _
  omega

@[simp] lemma selWireIdx_rwResC (i : Fin nTr0C) (d : Fin 3) (β : Fin (w0C + w0C)) :
    selWireIdx q L tR (fR (rwResC i d β)) =
      2 + L + q + concWorkC q + (3 + (2 ^ Lr0 + 2 ^ Lc0)) + (2 ^ Lr0 * w0C + 2 ^ Lc0 * w0C) +
        (3 * (w0C + w0C) * i.1 + ((w0C + w0C) * d.1 + β.1)) := by
  change 2 + L + q + concWorkC q +
    (((1 + (1 + 1)) + (2 ^ Lr0 + 2 ^ Lc0)) +
      ((2 ^ Lr0 * w0C + 2 ^ Lc0 * w0C) +
        ((β.1 + (w0C + w0C) * d.1) + 3 * (w0C + w0C) * i.1))) = _
  omega

@[simp] lemma selWireIdx_rwLevScrC (s : Fin scrRoot) :
    selWireIdx q L tR (fR (rwLevScrC s)) =
      2 + L + q + concWorkC q + (3 + (2 ^ Lr0 + 2 ^ Lc0)) + (2 ^ Lr0 * w0C + 2 ^ Lc0 * w0C) +
        nTr0C * (3 * (w0C + w0C)) + s.1 := by
  change 2 + L + q + concWorkC q +
    (((1 + (1 + 1)) + (2 ^ Lr0 + 2 ^ Lc0)) +
      ((2 ^ Lr0 * w0C + 2 ^ Lc0 * w0C) + (nTr0C * (3 * (w0C + w0C)) + s.1))) = _
  omega

/-- Closed-form offset of `ePackCallScrC (.inl s)` (packed supply scratch). -/
@[simp] lemma ePackCallScrC_inl_val (q H : ℕ) (chScrN : ℕ → ℕ → ℕ → ℕ) (Lr Lc Lin : ℕ)
    (s : PackSupScrC q H Lr Lc (Lin + 1)) :
    (ePackCallScrC q H chScrN Lr Lc Lin (.inl s)).val =
      (ePackSupScrC q H Lr Lc (Lin + 1) s).val := rfl

/-- Closed-form offset of `ePackCallScrC (.inr s)` (child level scratch). -/
@[simp] lemma ePackCallScrC_inr_val (q H : ℕ) (chScrN : ℕ → ℕ → ℕ → ℕ) (Lr Lc Lin : ℕ)
    (s : Fin (chScrN Lr Lc (Lin + 1 + Prop21.addrExp q H))) :
    (ePackCallScrC q H chScrN Lr Lc Lin (.inr s)).val =
      packSupScrNC q H Lr Lc (Lin + 1) + s.val := rfl

/-- Closed-form offset of `eNodeScrC` on the call-scratch subrange (`callScr s`). -/
lemma eNodeScrC_callScr_val (q h Lr Lc Lin scrCall : ℕ) (s : Fin scrCall) :
    (eNodeScrC q h Lr Lc Lin scrCall
      (.inr (.inr (.inr (.inr (.inr (.inr (.inr s)))))))).val =
      nodeScrNC q h Lr Lc Lin 0 + s.val := by
  change 2 ^ Lr * 2 ^ (Lin + 1) + (3 + (2 +
    (((2 + (rSeedC q h + tSeedC q h)) + (2 ^ Lc + (2 ^ Lc * rSeedC q h + 1))) +
      (1 + (tsAncNC (Round.hcL q h) (wnCardC q h) +
        (colAncDomNC (Round.hcL q h) (wnCardC q h) + s.val)))))) =
    nodeScrNC q h Lr Lc Lin 0 + s.val
  unfold nodeScrNC
  omega

end SelWireIdxFormulas

end StructuralAPI

end RootSelectDesc

end Bridge7

end Graded.CompileV3
