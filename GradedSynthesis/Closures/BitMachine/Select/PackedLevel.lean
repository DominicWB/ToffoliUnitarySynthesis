import GradedSynthesis.Closures.BitMachine.Select.ElemLevel
import GradedSynthesis.Closures.BitMachine.Select.NodeAssemble
import GradedSynthesis.Closures.BitMachine.Select.PackedCall
import GradedSynthesis.Closures.BitMachine.Select.WorkBounds

/-!
# Inductive packed recursive level step (Sections 7.3–7.5)

Plugs the single packed child call `PackCallWires.packedChildCall` into the four-scale node
assembly `nodeAssemble` (with `Kper = 1`, `nTrH hl (H + 1) = 2 ^ Round.hcL l H`,
`wP = wLevH SB.bank hl (H + 1)`, sharing ONE `callScr : Fin (packCallScrN ...)` slice and
reading `gAdj` across all `3 * 2 ^ Round.hcL l H` slot calls) to construct the inductive step:

* `packedStepCost CSF SB hl H hH1 hHk c`: explicit six-counter natural-number recurrence for
  `LevelCost` with coefficient `1` on `c.T_loc`, `c.G_loc`, `c.readTot`, additive `W_loc`,
  `indOps` matching `WorkBounds.indRec` (`indOps' + 1 = 2 + 6 * 2^(2 * uu l j) * (indOps + 1)`),
  `readProd` exposing `6 * 2^(2 * uu l j) * c.readProd = 3 * s_j * (2 * 2^addrExp l H) * c.readProd`,
  and routing CNOT term exposing `6 * SB.C_anc * B.Rb * Mgrp l j`.
* `elemLevel_succ CSF SB hl hH1 hHk ch`: lifts `ElemLevel CSF SB hl H` to
  `ElemLevel CSF SB hl (H + 1)` matching `Round.decU hl (H + 1)` and `tauRec SB hl (H + 1)` with
  exact cost equality `(elemLevel_succ ... ch).cost = packedStepCost ... ch.cost`.
-/

open Matrix

set_option linter.unusedSectionVars false
set_option synthInstance.maxSize 16384

namespace Graded

namespace Prop21

/-! ### Part 1: Schedule exponent and triple-count helpers at height `H + 1` -/

section ScheduleHelpers

lemma nTrH_succ_eq_hcL {l : ℕ} (hl : 4095 ≤ l) {H : ℕ} (hH1 : 1 ≤ H) (hH : H ≤ Depth.kk l) :
    nTrH hl (H + 1) = 2 ^ Round.hcL l H :=
  nTrH_succ hl hH1 hH

lemma wLevH_succ_eq_wDepth (bank : BankFamily) {l : ℕ} (hl : 4095 ≤ l) {H : ℕ}
    (hH : H ≤ Depth.kk l) :
    wLevH bank hl (H + 1) = wDepth bank hl (Depth.kk l - H) := by
  unfold wLevH
  congr 1
  omega

lemma hcL_add_addrExp_eq_two_uu {l H : ℕ} (hl : 4095 ≤ l) (hH : H ≤ Depth.kk l) :
    Round.hcL l H + addrExp l H = 2 * Depth.uu l (Depth.kk l - H) := by
  have h1 := gExp_add_two_aExp_eq_addrExp hl hH
  have h2 := gExp_add_ff_add_two_aExp hl (Nat.sub_le (Depth.kk l) H)
  have h3 : Round.hcL l H = Depth.ff (Depth.uu l (Depth.kk l - H)) := rfl
  omega

lemma two_pow_hcL_mul_two_pow_addrExp {l H : ℕ} (hl : 4095 ≤ l) (hH : H ≤ Depth.kk l) :
    2 ^ Round.hcL l H * 2 ^ addrExp l H = 2 ^ (2 * Depth.uu l (Depth.kk l - H)) := by
  rw [← pow_add, hcL_add_addrExp_eq_two_uu hl hH]

lemma three_mul_hcL_mul_two_pow_succ_addrExp {l H : ℕ} (hl : 4095 ≤ l) (hH : H ≤ Depth.kk l) :
    3 * 2 ^ Round.hcL l H * 2 ^ (1 + addrExp l H) =
      6 * 2 ^ (2 * Depth.uu l (Depth.kk l - H)) := by
  rw [pow_add, pow_one, ← two_pow_hcL_mul_two_pow_addrExp hl hH]
  ring

/-- Bijection identifying `Fin (nTrH hl (H + 1))` with `Fin (2 ^ Round.hcL l H)`. -/
def ePackTr {l : ℕ} (hl : 4095 ≤ l) {H : ℕ} (hH1 : 1 ≤ H) (hH : H ≤ Depth.kk l) :
    Fin (nTrH hl (H + 1)) ≃ Fin (2 ^ Round.hcL l H) :=
  finCongr (nTrH_succ_eq_hcL hl hH1 hH)

/-- Bijection between node-level flattened pending slots `Fin (2 ^ hcL l H) × Fin (3 * 1)` and
level-level slots `Fin (nTrH hl (H + 1)) × Fin 3`. -/
def ePackPendSlot {l : ℕ} (hl : 4095 ≤ l) {H : ℕ} (hH1 : 1 ≤ H) (hH : H ≤ Depth.kk l) :
    Fin (2 ^ Round.hcL l H) × Fin (3 * 1) ≃ Fin (nTrH hl (H + 1)) × Fin 3 where
  toFun p := ((ePackTr hl hH1 hH).symm p.1, (finProdFinEquiv.symm p.2).1)
  invFun q := (ePackTr hl hH1 hH q.1, finProdFinEquiv (q.2, (0 : Fin 1)))
  left_inv p := by
    rcases p with ⟨τ, k⟩
    ext
    · simp
    · have hpair : ((finProdFinEquiv.symm k).1, (0 : Fin 1)) = finProdFinEquiv.symm k :=
        Prod.ext rfl (Subsingleton.elim _ _)
      simp [hpair]
  right_inv q := by
    rcases q with ⟨i, d⟩
    simp

private lemma colAtSlot_eq_false (l h : ℕ) (τ : Fin (2 ^ Round.hcL l h)) (a : Bool) :
    colAtSlot l h (if a then τ.rev else τ) false = colAtSlot l h τ a := by
  unfold colAtSlot Node.colAtG
  cases a
  · rfl
  · simp only [Bool.false_eq_true, ↓reduceIte]
    congr 1
    ext
    simp only [Fin.val_cast, Fin.val_rev, length_colList_rev]

end ScheduleHelpers

/-! ### Part 2: Pending matrices, scratch width, and inductive `LevelCost` recurrence -/

section CostAndMat

/-- Pending phase-state matrix table at height `H + 1`: for each triple index
`i : Fin (nTrH hl (H + 1))`, evaluates `packedParentMatAt` at time-slot colour
`colAtSlot l H (ePackTr hl hH1 hH i) false`. -/
noncomputable def packedLevelMat (CSF : CoherentSeedFam) (SB : ScheduleBanks)
    {l : ℕ} (hl : 4095 ≤ l) {H : ℕ} (hH1 : 1 ≤ H) (hH : H ≤ Depth.kk l)
    (chMat : Round.FDesc (CSF.fam l) H → Fin (nTrH hl H) →
      Matrix (Fin (wLevH SB.bank hl H)) (Fin (wLevH SB.bank hl H)) (ZMod 2))
    (desc : Round.FDesc (CSF.fam l) (H + 1)) (i : Fin (nTrH hl (H + 1))) :
    Matrix (Fin (wLevH SB.bank hl (H + 1))) (Fin (wLevH SB.bank hl (H + 1))) (ZMod 2) :=
  packedParentMatAt SB hl hH1 hH chMat desc (colAtSlot l H (ePackTr hl hH1 hH i) false)

/-- Slot-indexed pending phase-state matrix table passed into `records_nodeAssemble` at height
`H + 1` (`Kper = 1`, `wP = wLevH SB.bank hl (H + 1)`). -/
noncomputable def packedSlotQ (CSF : CoherentSeedFam) (SB : ScheduleBanks)
    {l : ℕ} (hl : 4095 ≤ l) {H : ℕ} (hH1 : 1 ≤ H) (hH : H ≤ Depth.kk l) {Lr Lc Lin : ℕ}
    (chMat : Round.FDesc (CSF.fam l) H → Fin (nTrH hl H) →
      Matrix (Fin (wLevH SB.bank hl H)) (Fin (wLevH SB.bank hl H)) (ZMod 2))
    (P : Bits (Fin Lr) → Bits (Fin Lc) → Bits (Fin Lin) → Round.FDesc (CSF.fam l) (H + 1))
    (u : Bits (Fin (Lr + Lc + Lin))) (τ : Fin (2 ^ Round.hcL l H))
    (_d : Fin 3) (_v : Fin 1) :
    Matrix (Fin (wLevH SB.bank hl (H + 1) + wLevH SB.bank hl (H + 1)))
      (Fin (wLevH SB.bank hl (H + 1) + wLevH SB.bank hl (H + 1))) (ZMod 2) :=
  Parity.blockQ
    (packedParentMatAt SB hl hH1 hH chMat
      (P (labR u) (labC u) (labIn u)) (colAtSlot l H τ false))

/-- Scratch wire count of the height-`(H + 1)` level (depends only on `chScrN` and `(Lr, Lc, Lin)`). -/
noncomputable def packedLevelScrN (CSF : CoherentSeedFam) (SB : ScheduleBanks)
    {l : ℕ} (hl : 4095 ≤ l) {H : ℕ} (hH1 : 1 ≤ H) (hHk : H + 1 ≤ Depth.kk l + 1)
    (chScrN : ℕ → ℕ → ℕ → ℕ) (Lr Lc Lin : ℕ) : ℕ :=
  nodeScrN CSF hl (h := H) (by omega) Lr Lc Lin
    (packCallScrN SB hl H hH1 (by omega) chScrN Lr Lc Lin)

/-- Explicit inductive six-counter `LevelCost` step from height `H` to height `H + 1`
(depth `j = Depth.kk l - H < Depth.kk l`):
* `T_loc`, `G_loc`, `readTot` enter with coefficient `1` inside `3 * s_j * (...)`;
* `W_loc` is strictly additive along the root-to-leaf path (NOT multiplied by `3 * s_j`);
* `G_loc` exposes `6 * SB.C_anc * B.Rb * Mgrp l j` inside `3 * s_j * (...)`;
* `indOps` satisfies `indOps' + 1 = 2 + 6 * 2^(2 * uu l j) * (c.indOps + 1)` (matching `indRec`);
* `readProd` multiplies `c.readProd` by `6 * 2^(2 * uu l j) = 3 * s_j * (2 * 2^addrExp l H)`. -/
noncomputable def packedStepCost (CSF : CoherentSeedFam) (SB : ScheduleBanks)
    {l : ℕ} (hl : 4095 ≤ l) (H : ℕ) (hH1 : 1 ≤ H) (hHk : H + 1 ≤ Depth.kk l + 1)
    (c : LevelCost) : LevelCost where
  T_loc :=
    3 * 2 ^ Round.hcL l H *
      (c.T_loc + 2 * Mgrp l (Depth.kk l - H) + 2 * qSz l (Depth.kk l - H) ^ 2 +
        (14 + 4 * SB.C_anc) * wLevH SB.bank hl (H + 1)) +
    2 ^ Round.hcL l H *
      (50 * Round.hcL l H + 6 * Round.jcL l H +
        16 * Fintype.card (Prog.WN (Round.hcL l H) (Round.jcL l H)
          (Round.WW4 (Round.gridExp l) (Round.hcL l) (Round.jcL l) H)) + 350) +
    2 * CSF.C_seed * (l + 1) ^ 4 + 28
  G_loc :=
    3 * 2 ^ Round.hcL l H *
      (c.G_loc + 4 * Mgrp l (Depth.kk l - H) + 40 * qSz l (Depth.kk l - H) ^ 2 +
        (132 + 36 * SB.C_anc) * wLevH SB.bank hl (H + 1) +
        6 * SB.C_anc * (SB.bank hl (Depth.kk l - H) (by omega)).Rb *
          Mgrp l (Depth.kk l - H)) +
    2 ^ Round.hcL l H *
      (272 * Round.hcL l H + 24 * Round.jcL l H +
        48 * Fintype.card (Prog.WN (Round.hcL l H) (Round.jcL l H)
          (Round.WW4 (Round.gridExp l) (Round.hcL l) (Round.jcL l) H)) + 1546) +
    2 * CSF.C_seed * (l + 1) ^ 4 + 88
  W_loc :=
    c.W_loc + Mgrp l (Depth.kk l - H) + 5 * qSz l (Depth.kk l - H) ^ 2 +
    (14 + SB.C_anc) * wLevH SB.bank hl (H + 1) +
    2 * Fintype.card (Prog.WN (Round.hcL l H) (Round.jcL l H)
      (Round.WW4 (Round.gridExp l) (Round.hcL l) (Round.jcL l) H)) +
    4 * Round.hcL l H + 2 * CSF.C_seed * (l + 1) ^ 4 + 58
  indOps :=
    1 + 6 * 2 ^ (2 * Depth.uu l (Depth.kk l - H)) * (c.indOps + 1)
  readTot :=
    3 * 2 ^ Round.hcL l H * (c.readTot + 6 * wLevH SB.bank hl (H + 1) + 4) +
    2 * ((CSF.fam l).r H + 2)
  readProd :=
    6 * 2 ^ (2 * Depth.uu l (Depth.kk l - H)) * c.readProd +
    18 * 2 ^ Round.hcL l H * (2 * wLevH SB.bank hl (H + 1) + 1) +
    4 * (CSF.fam l).r H

lemma packedStepCost_T_loc (CSF : CoherentSeedFam) (SB : ScheduleBanks)
    {l : ℕ} (hl : 4095 ≤ l) {H : ℕ} (hH1 : 1 ≤ H) (hHk : H + 1 ≤ Depth.kk l + 1)
    (c : LevelCost) :
    (packedStepCost CSF SB hl H hH1 hHk c).T_loc =
      3 * 2 ^ Depth.ff (Depth.uu l (Depth.kk l - H)) *
        (c.T_loc + 2 * Mgrp l (Depth.kk l - H) + 2 * qSz l (Depth.kk l - H) ^ 2 +
          (14 + 4 * SB.C_anc) * wLevH SB.bank hl (H + 1)) +
      2 ^ Depth.ff (Depth.uu l (Depth.kk l - H)) *
        (50 * Round.hcL l H + 6 * Round.jcL l H +
          16 * Fintype.card (Prog.WN (Round.hcL l H) (Round.jcL l H)
            (Round.WW4 (Round.gridExp l) (Round.hcL l) (Round.jcL l) H)) + 350) +
      2 * CSF.C_seed * (l + 1) ^ 4 + 28 := rfl

lemma packedStepCost_G_loc (CSF : CoherentSeedFam) (SB : ScheduleBanks)
    {l : ℕ} (hl : 4095 ≤ l) {H : ℕ} (hH1 : 1 ≤ H) (hHk : H + 1 ≤ Depth.kk l + 1)
    (c : LevelCost) :
    (packedStepCost CSF SB hl H hH1 hHk c).G_loc =
      3 * 2 ^ Depth.ff (Depth.uu l (Depth.kk l - H)) *
        (c.G_loc + 4 * Mgrp l (Depth.kk l - H) + 40 * qSz l (Depth.kk l - H) ^ 2 +
          (132 + 36 * SB.C_anc) * wLevH SB.bank hl (H + 1) +
          6 * SB.C_anc * (SB.bank hl (Depth.kk l - H) (by omega)).Rb *
            Mgrp l (Depth.kk l - H)) +
      2 ^ Depth.ff (Depth.uu l (Depth.kk l - H)) *
        (272 * Round.hcL l H + 24 * Round.jcL l H +
          48 * Fintype.card (Prog.WN (Round.hcL l H) (Round.jcL l H)
            (Round.WW4 (Round.gridExp l) (Round.hcL l) (Round.jcL l) H)) + 1546) +
      2 * CSF.C_seed * (l + 1) ^ 4 + 88 := rfl

lemma packedStepCost_W_loc (CSF : CoherentSeedFam) (SB : ScheduleBanks)
    {l : ℕ} (hl : 4095 ≤ l) {H : ℕ} (hH1 : 1 ≤ H) (hHk : H + 1 ≤ Depth.kk l + 1)
    (c : LevelCost) :
    (packedStepCost CSF SB hl H hH1 hHk c).W_loc =
      c.W_loc + Mgrp l (Depth.kk l - H) + 5 * qSz l (Depth.kk l - H) ^ 2 +
      (14 + SB.C_anc) * wLevH SB.bank hl (H + 1) +
      2 * Fintype.card (Prog.WN (Round.hcL l H) (Round.jcL l H)
        (Round.WW4 (Round.gridExp l) (Round.hcL l) (Round.jcL l) H)) +
      4 * Round.hcL l H + 2 * CSF.C_seed * (l + 1) ^ 4 + 58 := rfl

lemma packedStepCost_indOps (CSF : CoherentSeedFam) (SB : ScheduleBanks)
    {l : ℕ} (hl : 4095 ≤ l) {H : ℕ} (hH1 : 1 ≤ H) (hHk : H + 1 ≤ Depth.kk l + 1)
    (c : LevelCost) :
    (packedStepCost CSF SB hl H hH1 hHk c).indOps =
      1 + 6 * 2 ^ (2 * Depth.uu l (Depth.kk l - H)) * (c.indOps + 1) := rfl

lemma packedStepCost_indOps_add_one (CSF : CoherentSeedFam) (SB : ScheduleBanks)
    {l : ℕ} (hl : 4095 ≤ l) {H : ℕ} (hH1 : 1 ≤ H) (hHk : H + 1 ≤ Depth.kk l + 1)
    (c : LevelCost) :
    (packedStepCost CSF SB hl H hH1 hHk c).indOps + 1 =
      2 + 6 * 2 ^ (2 * Depth.uu l (Depth.kk l - H)) * (c.indOps + 1) := by
  dsimp only [packedStepCost]
  omega

lemma packedStepCost_indOps_eq_indRec (CSF : CoherentSeedFam) (SB : ScheduleBanks)
    {l : ℕ} (hl : 4095 ≤ l) {H : ℕ} (hH1 : 1 ≤ H) (hHk : H + 1 ≤ Depth.kk l + 1)
    {c : LevelCost} (h : c.indOps + 1 = indRec l H) :
    (packedStepCost CSF SB hl H hH1 hHk c).indOps + 1 = indRec l (H + 1) := by
  rw [packedStepCost_indOps_add_one, h, indRec_succ l hH1]

lemma packedStepCost_readTot (CSF : CoherentSeedFam) (SB : ScheduleBanks)
    {l : ℕ} (hl : 4095 ≤ l) {H : ℕ} (hH1 : 1 ≤ H) (hHk : H + 1 ≤ Depth.kk l + 1)
    (c : LevelCost) :
    (packedStepCost CSF SB hl H hH1 hHk c).readTot =
      3 * 2 ^ Depth.ff (Depth.uu l (Depth.kk l - H)) *
        (c.readTot + 6 * wLevH SB.bank hl (H + 1) + 4) +
      2 * ((CSF.fam l).r H + 2) := rfl

lemma packedStepCost_readProd (CSF : CoherentSeedFam) (SB : ScheduleBanks)
    {l : ℕ} (hl : 4095 ≤ l) {H : ℕ} (hH1 : 1 ≤ H) (hHk : H + 1 ≤ Depth.kk l + 1)
    (c : LevelCost) :
    (packedStepCost CSF SB hl H hH1 hHk c).readProd =
      6 * 2 ^ (2 * Depth.uu l (Depth.kk l - H)) * c.readProd +
      18 * 2 ^ Depth.ff (Depth.uu l (Depth.kk l - H)) * (2 * wLevH SB.bank hl (H + 1) + 1) +
      4 * (CSF.fam l).r H := rfl

lemma packedStepCost_readProd_eq_addrExp (CSF : CoherentSeedFam) (SB : ScheduleBanks)
    {l : ℕ} (hl : 4095 ≤ l) {H : ℕ} (hH1 : 1 ≤ H) (hHk : H + 1 ≤ Depth.kk l + 1)
    (c : LevelCost) :
    (packedStepCost CSF SB hl H hH1 hHk c).readProd =
      3 * 2 ^ Round.hcL l H * (2 * 2 ^ addrExp l H) * c.readProd +
      18 * 2 ^ Round.hcL l H * (2 * wLevH SB.bank hl (H + 1) + 1) +
      4 * (CSF.fam l).r H := by
  dsimp only [packedStepCost]
  have h := three_mul_hcL_mul_two_pow_succ_addrExp hl (by omega : H ≤ Depth.kk l)
  rw [pow_add, pow_one] at h
  rw [h]

end CostAndMat

/-! ### Part 3: Wire placement bridges `LevWires → NodeWires → PackCallWires` -/

section WirePlumbing

variable (CSF : CoherentSeedFam) (SB : ScheduleBanks)
variable {l : ℕ} (hl : 4095 ≤ l) {H : ℕ} (hH1 : 1 ≤ H) (hHk : H + 1 ≤ Depth.kk l + 1)
variable (chScrN : ℕ → ℕ → ℕ → ℕ) {Lr Lc Lin : ℕ} {ι : Type}

private noncomputable def packNodeToLevDom :
    NodeDom CSF hl (h := H) (by omega) Lr Lc Lin 1 (wLevH SB.bank hl (H + 1))
      (packCallScrN SB hl H hH1 (by omega) chScrN Lr Lc Lin) →
    LevDom hl SB.bank (H + 1) Lr Lc Lin
      (packedLevelScrN CSF SB hl hH1 hHk chScrN Lr Lc Lin)
  | .inl x => .inl x
  | .inr (.inl v) => .inr (.inl v)
  | .inr (.inr (.inl (τ, d, _u, β))) =>
      .inr (.inr (.inl ((ePackTr hl hH1 (by omega)).symm τ, d, β)))
  | .inr (.inr (.inr s)) =>
      .inr (.inr (.inr (Fintype.equivFin _ s)))

private lemma packNodeToLevDom_injective :
    Function.Injective (packNodeToLevDom CSF SB hl hH1 hHk chScrN (Lr := Lr) (Lc := Lc) (Lin := Lin)) := by
  intro a b h
  rcases a with x₁ | (v₁ | (⟨τ₁, d₁, u₁, β₁⟩ | s₁)) <;>
    rcases b with x₂ | (v₂ | (⟨τ₂, d₂, u₂, β₂⟩ | s₂)) <;>
    simp only [packNodeToLevDom, Sum.inl.injEq, Sum.inr.injEq, Prod.mk.injEq, reduceCtorEq] at h
  · rw [h]
  · rw [h]
  · obtain ⟨h1, rfl, rfl⟩ := h
    have hτ := (ePackTr hl hH1 (by omega)).symm.injective h1
    have hu : u₁ = u₂ := Subsingleton.elim u₁ u₂
    rw [hτ, hu]
  · rw [(Fintype.equivFin _).injective h]

/-- Embed a height-`(H + 1)` `LevWires` placement into a four-scale `NodeWires` placement with
`Kper = 1`, `wP = wLevH SB.bank hl (H + 1)`, and shared call scratch `packCallScrN`. -/
noncomputable def packNodeWiresOfLev
    (W : LevWires hl SB.bank (H + 1) Lr Lc Lin
      (packedLevelScrN CSF SB hl hH1 hHk chScrN Lr Lc Lin) ι) :
    NodeWires CSF hl (h := H) (by omega) Lr Lc Lin 1 (wLevH SB.bank hl (H + 1))
      (packCallScrN SB hl H hH1 (by omega) chScrN Lr Lc Lin) ι where
  e := W.e ∘ packNodeToLevDom CSF SB hl hH1 hHk chScrN
  inj := W.inj.comp (packNodeToLevDom_injective CSF SB hl hH1 hHk chScrN)

private lemma packNodeWiresOfLev_good
    (W : LevWires hl SB.bank (H + 1) Lr Lc Lin
      (packedLevelScrN CSF SB hl hH1 hHk chScrN Lr Lc Lin) ι)
    {z : Bits ι} (hW : W.Good z) :
    (packNodeWiresOfLev CSF SB hl hH1 hHk chScrN W).Good z := by
  refine ⟨hW.1, fun τ d _u β => ?_, fun s => ?_⟩
  · exact hW.2.1 ((ePackTr hl hH1 (by omega)).symm τ) d β
  · exact hW.2.2 (Fintype.equivFin _ s)

private inductive PackCallGrp
  | lbl | gAdj | colMut | res | callScr
  deriving DecidableEq

private def packCallGrpOf :
    PackCallDom SB hl H hH1 (by omega) chScrN Lr Lc Lin → PackCallGrp
  | .inl _ => .lbl
  | .inr (.inl _) => .gAdj
  | .inr (.inr (.inl _)) => .colMut
  | .inr (.inr (.inr (.inl _))) => .colMut
  | .inr (.inr (.inr (.inr (.inl _)))) => .res
  | .inr (.inr (.inr (.inr (.inr _)))) => .callScr

private noncomputable def packCallMap
    (NW : NodeWires CSF hl (h := H) (by omega) Lr Lc Lin 1 (wLevH SB.bank hl (H + 1))
      (packCallScrN SB hl H hH1 (by omega) chScrN Lr Lc Lin) ι)
    (τ : Fin (2 ^ Round.hcL l H)) (d : Fin 3) :
    PackCallDom SB hl H hH1 (by omega) chScrN Lr Lc Lin → ι
  | .inl (.inl i) => NW.labR i
  | .inl (.inr (.inl j)) => NW.labC j
  | .inl (.inr (.inr (.inl k))) => NW.labIn k
  | .inl (.inr (.inr (.inr ()))) => NW.adj
  | .inr (.inl q) => NW.gAdj q
  | .inr (.inr (.inl (.inl v))) => NW.colWires.p v
  | .inr (.inr (.inl (.inr v))) => NW.colWires.r (.inr v)
  | .inr (.inr (.inr (.inl (.inl ())))) => NW.colWires.chAdj
  | .inr (.inr (.inr (.inl (.inr (.inl ()))))) => NW.colWires.chEn
  | .inr (.inr (.inr (.inl (.inr (.inr v))))) => NW.colWires.qCh v
  | .inr (.inr (.inr (.inr (.inl β)))) => NW.res τ d 0 β
  | .inr (.inr (.inr (.inr (.inr s)))) => NW.callScr s

private def InPackCallGrp
    (NW : NodeWires CSF hl (h := H) (by omega) Lr Lc Lin 1 (wLevH SB.bank hl (H + 1))
      (packCallScrN SB hl H hH1 (by omega) chScrN Lr Lc Lin) ι)
    (τ : Fin (2 ^ Round.hcL l H)) (d : Fin 3) : PackCallGrp → ι → Prop
  | .lbl, v => ∃ x, NW.e (.inl x) = v
  | .gAdj, v => ∃ q, NW.gAdj q = v
  | .colMut, v => NW.colWires.Mut v
  | .res, v => ∃ β, NW.res τ d 0 β = v
  | .callScr, v => ∃ s, NW.callScr s = v

private lemma packCallMap_inGrp
    (NW : NodeWires CSF hl (h := H) (by omega) Lr Lc Lin 1 (wLevH SB.bank hl (H + 1))
      (packCallScrN SB hl H hH1 (by omega) chScrN Lr Lc Lin) ι)
    (τ : Fin (2 ^ Round.hcL l H)) (d : Fin 3)
    (x : PackCallDom SB hl H hH1 (by omega) chScrN Lr Lc Lin) :
    InPackCallGrp CSF SB hl hH1 hHk chScrN NW τ d (packCallGrpOf SB hl hH1 hHk chScrN x)
      (packCallMap CSF SB hl hH1 hHk chScrN NW τ d x) := by
  rcases x with (i | j | k | ⟨⟩) | q | (v | v) | (⟨⟩ | ⟨⟩ | v) | β | s
  · exact ⟨_, rfl⟩
  · exact ⟨_, rfl⟩
  · exact ⟨_, rfl⟩
  · exact ⟨_, rfl⟩
  · exact ⟨q, rfl⟩
  · exact Or.inl ⟨_, rfl⟩
  · exact Or.inl ⟨_, rfl⟩
  · exact Or.inr ⟨_, rfl⟩
  · exact Or.inr ⟨_, rfl⟩
  · exact NW.colWires.qCh_mut v
  · exact ⟨β, rfl⟩
  · exact ⟨s, rfl⟩

private lemma node_colMut_ne_inl
    (NW : NodeWires CSF hl (h := H) (by omega) Lr Lc Lin 1 (wLevH SB.bank hl (H + 1))
      (packCallScrN SB hl H hH1 (by omega) chScrN Lr Lc Lin) ι)
    {v : ι} (hm : NW.colWires.Mut v) {x} : NW.e (.inl x) ≠ v := by
  rcases hm with ⟨n, rfl⟩ | ⟨a, rfl⟩
  · rcases n with w | c <;> exact NW.ne_of (by simp)
  · exact NW.ne_of (by simp)

private lemma node_colMut_ne_gAdj
    (NW : NodeWires CSF hl (h := H) (by omega) Lr Lc Lin 1 (wLevH SB.bank hl (H + 1))
      (packCallScrN SB hl H hH1 (by omega) chScrN Lr Lc Lin) ι)
    {v : ι} (hm : NW.colWires.Mut v) {q} : NW.gAdj q ≠ v := by
  rcases hm with ⟨n, rfl⟩ | ⟨a, rfl⟩
  · rcases n with w | c <;> exact NW.ne_of (by simp)
  · exact NW.ne_of (by simp)

private lemma node_colMut_ne_res
    (NW : NodeWires CSF hl (h := H) (by omega) Lr Lc Lin 1 (wLevH SB.bank hl (H + 1))
      (packCallScrN SB hl H hH1 (by omega) chScrN Lr Lc Lin) ι)
    {v : ι} (hm : NW.colWires.Mut v) {τ d u β} : NW.res τ d u β ≠ v := by
  rcases hm with ⟨n, rfl⟩ | ⟨a, rfl⟩
  · rcases n with w | c <;> exact NW.ne_of (by simp)
  · exact NW.ne_of (by simp)

private lemma node_colMut_ne_callScr
    (NW : NodeWires CSF hl (h := H) (by omega) Lr Lc Lin 1 (wLevH SB.bank hl (H + 1))
      (packCallScrN SB hl H hH1 (by omega) chScrN Lr Lc Lin) ι)
    {v : ι} (hm : NW.colWires.Mut v) {s} : NW.callScr s ≠ v := by
  rcases hm with ⟨n, rfl⟩ | ⟨a, rfl⟩
  · rcases n with w | c <;> exact NW.ne_of (by simp)
  · exact NW.ne_of (by simp)

private lemma inPackCallGrp_unique
    (NW : NodeWires CSF hl (h := H) (by omega) Lr Lc Lin 1 (wLevH SB.bank hl (H + 1))
      (packCallScrN SB hl H hH1 (by omega) chScrN Lr Lc Lin) ι)
    (τ : Fin (2 ^ Round.hcL l H)) (d : Fin 3) {g₁ g₂ : PackCallGrp} {v : ι}
    (h₁ : InPackCallGrp CSF SB hl hH1 hHk chScrN NW τ d g₁ v)
    (h₂ : InPackCallGrp CSF SB hl hH1 hHk chScrN NW τ d g₂ v) : g₁ = g₂ := by
  cases g₁ <;> cases g₂
  · rfl
  · obtain ⟨_, rfl⟩ := h₁; obtain ⟨_, h⟩ := h₂; exact absurd h.symm (NW.ne_of (by simp))
  · obtain ⟨_, rfl⟩ := h₁; exact absurd rfl (node_colMut_ne_inl CSF SB hl hH1 hHk chScrN NW h₂)
  · obtain ⟨_, rfl⟩ := h₁; obtain ⟨_, h⟩ := h₂; exact absurd h.symm (NW.ne_of (by simp))
  · obtain ⟨_, rfl⟩ := h₁; obtain ⟨_, h⟩ := h₂; exact absurd h.symm (NW.ne_of (by simp))
  · obtain ⟨_, rfl⟩ := h₁; obtain ⟨_, h⟩ := h₂; exact absurd h (NW.ne_of (by simp))
  · rfl
  · obtain ⟨_, rfl⟩ := h₁; exact absurd rfl (node_colMut_ne_gAdj CSF SB hl hH1 hHk chScrN NW h₂)
  · obtain ⟨_, rfl⟩ := h₁; obtain ⟨_, h⟩ := h₂; exact absurd h.symm (NW.ne_of (by simp))
  · obtain ⟨_, rfl⟩ := h₁; obtain ⟨_, h⟩ := h₂; exact absurd h.symm (NW.ne_of (by simp))
  · obtain ⟨_, rfl⟩ := h₂; exact absurd rfl (node_colMut_ne_inl CSF SB hl hH1 hHk chScrN NW h₁)
  · obtain ⟨_, rfl⟩ := h₂; exact absurd rfl (node_colMut_ne_gAdj CSF SB hl hH1 hHk chScrN NW h₁)
  · rfl
  · obtain ⟨_, rfl⟩ := h₂; exact absurd rfl (node_colMut_ne_res CSF SB hl hH1 hHk chScrN NW h₁)
  · obtain ⟨_, rfl⟩ := h₂; exact absurd rfl (node_colMut_ne_callScr CSF SB hl hH1 hHk chScrN NW h₁)
  · obtain ⟨_, rfl⟩ := h₁; obtain ⟨_, h⟩ := h₂; exact absurd h (NW.ne_of (by simp))
  · obtain ⟨_, rfl⟩ := h₁; obtain ⟨_, h⟩ := h₂; exact absurd h (NW.ne_of (by simp))
  · obtain ⟨_, rfl⟩ := h₁; exact absurd rfl (node_colMut_ne_res CSF SB hl hH1 hHk chScrN NW h₂)
  · rfl
  · obtain ⟨_, rfl⟩ := h₁; obtain ⟨_, h⟩ := h₂; exact absurd h.symm (NW.ne_of (by simp))
  · obtain ⟨_, rfl⟩ := h₁; obtain ⟨_, h⟩ := h₂; exact absurd h (NW.ne_of (by simp))
  · obtain ⟨_, rfl⟩ := h₁; obtain ⟨_, h⟩ := h₂; exact absurd h (NW.ne_of (by simp))
  · obtain ⟨_, rfl⟩ := h₁; exact absurd rfl (node_colMut_ne_callScr CSF SB hl hH1 hHk chScrN NW h₂)
  · obtain ⟨_, rfl⟩ := h₁; obtain ⟨_, h⟩ := h₂; exact absurd h (NW.ne_of (by simp))
  · rfl

private lemma packCallMap_injective
    (NW : NodeWires CSF hl (h := H) (by omega) Lr Lc Lin 1 (wLevH SB.bank hl (H + 1))
      (packCallScrN SB hl H hH1 (by omega) chScrN Lr Lc Lin) ι)
    (τ : Fin (2 ^ Round.hcL l H)) (d : Fin 3) :
    Function.Injective (packCallMap CSF SB hl hH1 hHk chScrN NW τ d) := by
  intro a b hab
  have hgrp : packCallGrpOf SB hl hH1 hHk chScrN a =
      packCallGrpOf SB hl hH1 hHk chScrN b :=
    inPackCallGrp_unique CSF SB hl hH1 hHk chScrN NW τ d
      (packCallMap_inGrp CSF SB hl hH1 hHk chScrN NW τ d a)
      (hab ▸ packCallMap_inGrp CSF SB hl hH1 hHk chScrN NW τ d b)
  rcases a with (i₁ | j₁ | k₁ | ⟨⟩) | q₁ | (v₁ | v₁) | (⟨⟩ | ⟨⟩ | v₁) | β₁ | s₁ <;>
    rcases b with (i₂ | j₂ | k₂ | ⟨⟩) | q₂ | (v₂ | v₂) | (⟨⟩ | ⟨⟩ | v₂) | β₂ | s₂ <;>
    try cases hgrp
  all_goals dsimp only [packCallMap] at hab
  · have := NW.inj hab; simp_all [NodeWires.labR]
  · exact absurd hab (NW.ne_of (by simp))
  · exact absurd hab (NW.ne_of (by simp))
  · exact absurd hab (NW.ne_of (by simp))
  · exact absurd hab (NW.ne_of (by simp))
  · have := NW.inj hab; simp_all [NodeWires.labC]
  · exact absurd hab (NW.ne_of (by simp))
  · exact absurd hab (NW.ne_of (by simp))
  · exact absurd hab (NW.ne_of (by simp))
  · exact absurd hab (NW.ne_of (by simp))
  · have := NW.inj hab; simp_all [NodeWires.labIn]
  · exact absurd hab (NW.ne_of (by simp))
  · exact absurd hab (NW.ne_of (by simp))
  · exact absurd hab (NW.ne_of (by simp))
  · exact absurd hab (NW.ne_of (by simp))
  · rfl
  · have := NW.inj hab; simp_all [NodeWires.gAdj, NodeWires.scr]
  · have := NW.colWires.inj hab; simp_all [ColWires.p, ColWires.nod]
  · exact absurd hab (NW.colWires.ne_of (by simp))
  · exact absurd hab (NW.colWires.ne_of (by simp))
  · exact absurd hab (NW.colWires.ne_of (by simp))
  · rcases v₂ with w | c <;> exact absurd hab (NW.colWires.ne_of (by simp))
  · exact absurd hab (NW.colWires.ne_of (by simp))
  · have := NW.colWires.inj hab; simp_all [ColWires.r, ColWires.nod]
  · exact absurd hab (NW.colWires.ne_of (by simp))
  · exact absurd hab (NW.colWires.ne_of (by simp))
  · rcases v₂ with w | c <;> exact absurd hab (NW.colWires.ne_of (by simp))
  · exact absurd hab (NW.colWires.ne_of (by simp))
  · exact absurd hab (NW.colWires.ne_of (by simp))
  · rfl
  · exact absurd hab (NW.colWires.ne_of (by simp))
  · rcases v₂ with w | c <;> exact absurd hab (NW.colWires.ne_of (by simp))
  · exact absurd hab (NW.colWires.ne_of (by simp))
  · exact absurd hab (NW.colWires.ne_of (by simp))
  · exact absurd hab (NW.colWires.ne_of (by simp))
  · rfl
  · rcases v₂ with w | c <;> exact absurd hab (NW.colWires.ne_of (by simp))
  · rcases v₁ with w | c <;> exact absurd hab (NW.colWires.ne_of (by simp))
  · rcases v₁ with w | c <;> exact absurd hab (NW.colWires.ne_of (by simp))
  · rcases v₁ with w | c <;> exact absurd hab (NW.colWires.ne_of (by simp))
  · rcases v₁ with w | c <;> exact absurd hab (NW.colWires.ne_of (by simp))
  · rw [NW.colWires.qCh_injective hab]
  · rw [(NW.res_injective _ _ _ _ _ _ _ _ hab).2.2.2]
  · have := NW.inj hab; simp_all [NodeWires.callScr, NodeWires.scr]

/-- Extract a `PackCallWires` placement for time slot `τ` and call index `d` from a height-`(H + 1)`
`NodeWires` placement, sharing the single `NW.callScr` slice and reading `NW.gAdj`. -/
noncomputable def packCallWiresOfNode
    (NW : NodeWires CSF hl (h := H) (by omega) Lr Lc Lin 1 (wLevH SB.bank hl (H + 1))
      (packCallScrN SB hl H hH1 (by omega) chScrN Lr Lc Lin) ι)
    (τ : Fin (2 ^ Round.hcL l H)) (d : Fin 3) :
    PackCallWires SB hl H hH1 (by omega) chScrN Lr Lc Lin ι where
  e := packCallMap CSF SB hl hH1 hHk chScrN NW τ d
  inj := packCallMap_injective CSF SB hl hH1 hHk chScrN NW τ d

end WirePlumbing

/-! ### Part 4: Inductive level assembly `elemLevel_succ` -/

section PackedLevelMain

variable (CSF : CoherentSeedFam) (SB : ScheduleBanks)
variable {l : ℕ} (hl : 4095 ≤ l) {H : ℕ} (hH1 : 1 ≤ H) (hHk : H + 1 ≤ Depth.kk l + 1)

/-- Height-`(H + 1)` circuit built by plugging `PackCallWires.packedChildCall` into `nodeAssemble`
with `Kper = 1` and shared `packCallScrN` scratch across all `3 * 2 ^ Round.hcL l H` slots. -/
noncomputable def packedLevelBuild (ch : ElemLevel CSF SB hl H hH1 (by omega))
    {Lr Lc Lin : ℕ}
    (P : Bits (Fin Lr) → Bits (Fin Lc) → Bits (Fin Lin) → Round.FDesc (CSF.fam l) (H + 1))
    {ι : Type} [Fintype ι] [DecidableEq ι]
    (W : LevWires hl SB.bank (H + 1) Lr Lc Lin
      (packedLevelScrN CSF SB hl hH1 hHk ch.scrN Lr Lc Lin) ι) : Circ ι :=
  let NW := packNodeWiresOfLev CSF SB hl hH1 hHk ch.scrN W
  nodeAssemble CSF hl (h := H) (by omega) NW P fun τ d =>
    (packCallWiresOfNode CSF SB hl hH1 hHk ch.scrN NW τ d).packedChildCall ch P (colAtSlot l H τ)

private lemma packedSlotPend_eq {Lr Lc Lin : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι]
    (ch : ElemLevel CSF SB hl H hH1 (by omega))
    (NW : NodeWires CSF hl (h := H) (by omega) Lr Lc Lin 1 (wLevH SB.bank hl (H + 1))
      (packCallScrN SB hl H hH1 (by omega) ch.scrN Lr Lc Lin) ι)
    (P : Bits (Fin Lr) → Bits (Fin Lc) → Bits (Fin Lin) → Round.FDesc (CSF.fam l) (H + 1))
    (τ : Fin (2 ^ Round.hcL l H)) (d : Fin 3) :
    let Wc := packCallWiresOfNode CSF SB hl hH1 hHk ch.scrN NW τ d
    pendOne (Fin.snoc (Fin.append (Fin.append Wc.labR Wc.labC) Wc.labIn) Wc.adj) Wc.rParent
      (fun (x : Bits (Fin (Lr + Lc + (Lin + 1)))) => Parity.blockQ
        (packedParentMatAt SB hl hH1 (by omega) ch.mat
          (P (Prop21.labR (Lin := Lin + 1) x) (Prop21.labC (Lin := Lin + 1) x)
            (Fin.init (Prop21.labIn (Lin := Lin + 1) x)))
          (colAtSlot l H τ (Prop21.labIn (Lin := Lin + 1) x (Fin.last Lin))))) =
    slotPend NW (packedSlotQ CSF SB hl hH1 (by omega) ch.mat P) τ d := by
  dsimp only
  have hfin1 : List.finRange 1 = [0] := by decide
  unfold slotPend
  rw [hfin1]
  simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, Matrix.mul_one]
  have hlab : Fin.snoc (Fin.append
      (Fin.append (packCallWiresOfNode CSF SB hl hH1 hHk ch.scrN NW τ d).labR
        (packCallWiresOfNode CSF SB hl hH1 hHk ch.scrN NW τ d).labC)
      (packCallWiresOfNode CSF SB hl hH1 hHk ch.scrN NW τ d).labIn)
      (packCallWiresOfNode CSF SB hl hH1 hHk ch.scrN NW τ d).adj = NW.labAdj := rfl
  have hr : (packCallWiresOfNode CSF SB hl hH1 hHk ch.scrN NW τ d).rParent = NW.res τ d 0 := rfl
  rw [hlab, hr]
  refine congrArg (pendOne NW.labAdj (NW.res τ d 0)) (funext fun x => ?_)
  unfold packedSlotQ
  rw [labR_finInit (Lr := Lr) (Lc := Lc) (Lin := Lin) x,
    labC_finInit (Lr := Lr) (Lc := Lc) (Lin := Lin) x,
    labIn_finInit (Lr := Lr) (Lc := Lc) (Lin := Lin) x,
    last_eq_labIn_last (Lr := Lr) (Lc := Lc) (Lin := Lin) x,
    colAtSlot_eq_false]

private lemma packedSlotCall_spec {Lr Lc Lin : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι]
    (ch : ElemLevel CSF SB hl H hH1 (by omega))
    (NW : NodeWires CSF hl (h := H) (by omega) Lr Lc Lin 1 (wLevH SB.bank hl (H + 1))
      (packCallScrN SB hl H hH1 (by omega) ch.scrN Lr Lc Lin) ι)
    (P : Bits (Fin Lr) → Bits (Fin Lc) → Bits (Fin Lin) → Round.FDesc (CSF.fam l) (H + 1))
    (τ : Fin (2 ^ Round.hcL l H)) (d : Fin 3)
    {Kc : Type} [Fintype Kc] [DecidableEq Kc] :
    CallSpec NW.colWires (nodeChildU hl P NW) (colAtSlot l H τ)
      (slotPend NW (packedSlotQ CSF SB hl hH1 (by omega) ch.mat P) τ d)
      (SlotAdm NW τ d)
      (teleWeights (wLevH SB.bank hl (H + 1) + tauRec SB hl H))
      ((packCallWiresOfNode CSF SB hl hH1 hHk ch.scrN NW τ d).packedChildCall ch P
        (colAtSlot l H τ)) Kc := by
  let Wc := packCallWiresOfNode CSF SB hl hH1 hHk ch.scrN NW τ d
  have hspec := Wc.callSpec_packedChildCall ch P (colAtSlot l H τ) NW.colWires
    rfl rfl rfl (by funext x; rcases x with w | c <;> rfl) rfl rfl (Kc := Kc)
  rw [packedSlotPend_eq CSF SB hl hH1 hHk ch NW P τ d] at hspec
  refine ⟨hspec.1, fun X hX => hspec.2 X fun z k hzk => ?_⟩
  obtain ⟨hg, hscr, hres⟩ := hX z k hzk
  exact ⟨hg, hscr, hres 0⟩

private lemma pendAll_packNodeWiresOfLev {Lr Lc Lin : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι]
    (ch : ElemLevel CSF SB hl H hH1 (by omega))
    (W : LevWires hl SB.bank (H + 1) Lr Lc Lin
      (packedLevelScrN CSF SB hl hH1 hHk ch.scrN Lr Lc Lin) ι)
    (P : Bits (Fin Lr) → Bits (Fin Lc) → Bits (Fin Lin) → Round.FDesc (CSF.fam l) (H + 1)) :
    let NW := packNodeWiresOfLev CSF SB hl hH1 hHk ch.scrN W
    pendAll NW.lab NW.resFlat
      (fun u τ k => packedSlotQ CSF SB hl hH1 (by omega) ch.mat P u τ
        (finProdFinEquiv.symm k).1 (finProdFinEquiv.symm k).2) =
    pendAll W.lab W.res (fun u i _ =>
      Parity.blockQ (packedLevelMat CSF SB hl hH1 (by omega) ch.mat
        (P (labR u) (labC u) (labIn u)) i)) := by
  dsimp only
  have hre := pendAll_reindex W.lab W.res W.res_injective W.lab_ne_res
    (ePackPendSlot hl hH1 (by omega))
    (fun u i _ => Parity.blockQ (packedLevelMat CSF SB hl hH1 (by omega) ch.mat
      (P (labR u) (labC u) (labIn u)) i))
  rw [← hre]
  have hlab : (packNodeWiresOfLev CSF SB hl hH1 hHk ch.scrN W).lab = W.lab := rfl
  have hres : (packNodeWiresOfLev CSF SB hl hH1 hHk ch.scrN W).resFlat =
      fun τ k => W.res (ePackPendSlot hl hH1 (by omega) (τ, k)).1
        (ePackPendSlot hl hH1 (by omega) (τ, k)).2 := rfl
  rw [hlab, hres]
  refine congrArg (pendAll W.lab _) (funext fun u => funext fun τ => funext fun k => ?_)
  simp only [packedSlotQ, packedLevelMat, ePackPendSlot, Equiv.coe_fn_mk, Equiv.apply_symm_apply]

private lemma packedLevelBuild_bounds (ch : ElemLevel CSF SB hl H hH1 (by omega))
    {Lr Lc Lin : ℕ}
    (P : Bits (Fin Lr) → Bits (Fin Lc) → Bits (Fin Lin) → Round.FDesc (CSF.fam l) (H + 1))
    {ι : Type} [Fintype ι] [DecidableEq ι]
    (W : LevWires hl SB.bank (H + 1) Lr Lc Lin
      (packedLevelScrN CSF SB hl hH1 hHk ch.scrN Lr Lc Lin) ι) :
    LevelBounds (packedStepCost CSF SB hl H hH1 hHk ch.cost) Lr Lc Lin
      (packedLevelScrN CSF SB hl hH1 hHk ch.scrN Lr Lc Lin)
      (packedLevelBuild CSF SB hl hH1 hHk ch P W) := by
  unfold packedLevelBuild packedLevelScrN LevelBounds
  let NW := packNodeWiresOfLev CSF SB hl hH1 hHk ch.scrN W
  have hElemCall : ∀ (τ : Fin (2 ^ Round.hcL l H)) (d : Fin 3),
      ((packCallWiresOfNode CSF SB hl hH1 hHk ch.scrN NW τ d).packedChildCall ch P
        (colAtSlot l H τ)).Elem :=
    fun τ d => (packCallWiresOfNode CSF SB hl hH1 hHk ch.scrN NW τ d).packedChildCall_elem ch P _
  have hTCall : ∀ (τ : Fin (2 ^ Round.hcL l H)) (d : Fin 3),
      ((packCallWiresOfNode CSF SB hl hH1 hHk ch.scrN NW τ d).packedChildCall ch P
        (colAtSlot l H τ)).tofCount ≤
      (ch.cost.T_loc + 2 * Mgrp l (Depth.kk l - H) + 2 * qSz l (Depth.kk l - H) ^ 2 +
        (12 + 4 * SB.C_anc) * wLevH SB.bank hl (H + 1)) +
      (8 * ch.cost.indOps + 6) * (2 ^ Lr * 2 ^ (Lin + 1 + addrExp l H)) +
      (4 * ch.cost.readTot + 4 * wLevH SB.bank hl (H + 1) + 6) * 2 ^ Lc :=
    fun τ d =>
      (packCallWiresOfNode CSF SB hl hH1 hHk ch.scrN NW τ d).tofCount_packedChildCall_le ch P _
  have hGCall : ∀ (τ : Fin (2 ^ Round.hcL l H)) (d : Fin 3),
      (((packCallWiresOfNode CSF SB hl hH1 hHk ch.scrN NW τ d).packedChildCall ch P
        (colAtSlot l H τ)).opCount : ℝ) ≤
      ((ch.cost.G_loc : ℝ) +
        4 * (Mgrp l (Depth.kk l - H) : ℝ) + 40 * (qSz l (Depth.kk l - H) : ℝ) ^ 2 +
        (126 + 36 * (SB.C_anc : ℝ)) * (wLevH SB.bank hl (H + 1) : ℝ) +
        6 * (SB.C_anc : ℝ) * ((SB.bank hl (Depth.kk l - H) (by omega)).Rb : ℝ) *
          (Mgrp l (Depth.kk l - H) : ℝ) + 9) +
      (32 * (ch.cost.indOps : ℝ) + 6) *
        ((2 : ℝ) ^ Lr * (2 : ℝ) ^ (Lin + 1 + addrExp l H)) +
      120 * ((ch.cost.readTot + 6 * wLevH SB.bank hl (H + 1) + 4 : ℕ) : ℝ) * (2 : ℝ) ^ Lc +
      96 * ((ch.cost.readProd * 2 ^ (1 + addrExp l H) +
          6 * (2 * wLevH SB.bank hl (H + 1) + 1) : ℕ) : ℝ) *
        (((2 : ℝ) ^ Lr * (2 : ℝ) ^ Lc) / Real.logb 2 (2 + (2 : ℝ) ^ Lc) * (2 : ℝ) ^ Lin) :=
    fun τ d =>
      (packCallWiresOfNode CSF SB hl hH1 hHk ch.scrN NW τ d).opCount_packedChildCall_le ch P _
  obtain ⟨_, hscrN, htofN, hopN⟩ := counts_nodeAssemble NW P hElemCall hTCall hGCall
  clear hElemCall hTCall hGCall
  dsimp only
  generalize nodeScrN CSF hl (h := H) (by omega) Lr Lc Lin
    (packCallScrN SB hl H hH1 (by omega) ch.scrN Lr Lc Lin) = S_val at hscrN ⊢
  generalize (nodeAssemble CSF hl (h := H) (by omega) NW P fun τ d =>
    (packCallWiresOfNode CSF SB hl hH1 hHk ch.scrN NW τ d).packedChildCall ch P
      (colAtSlot l H τ)).tofCount = T_val at htofN ⊢
  generalize (nodeAssemble CSF hl (h := H) (by omega) NW P fun τ d =>
    (packCallWiresOfNode CSF SB hl hH1 hHk ch.scrN NW τ d).packedChildCall ch P
      (colAtSlot l H τ)).opCount = G_val at hopN ⊢
  have hHle : H ≤ Depth.kk l := by omega
  have hs_pos : 1 ≤ 2 ^ Round.hcL l H := Nat.one_le_two_pow
  have hpowI : 2 ^ Lr * 2 ^ (Lin + 1 + addrExp l H) =
      2 ^ (1 + addrExp l H) * (2 ^ Lr * 2 ^ Lin) := by
    rw [show Lin + 1 + addrExp l H = (1 + addrExp l H) + Lin by omega, pow_add]
    ring
  have h6uu : 3 * 2 ^ Round.hcL l H * 2 ^ (1 + addrExp l H) =
      6 * 2 ^ (2 * Depth.uu l (Depth.kk l - H)) :=
    three_mul_hcL_mul_two_pow_succ_addrExp hl hHle
  refine ⟨?_, ?_, ?_⟩
  · -- Width bound (additive `W_loc`)
    clear htofN hopN
    have hpackScr := packCallScrN_le (hH := hHle) ch Lr Lc Lin
    rw [hpowI] at hpackScr
    have hA_le_uu : 2 ^ (1 + addrExp l H) ≤ 2 * 2 ^ (2 * Depth.uu l (Depth.kk l - H)) := by
      rw [pow_add, pow_one, ← two_pow_hcL_mul_two_pow_addrExp hl hHle]
      exact Nat.mul_le_mul_left 2 (Nat.le_mul_of_pos_left _ hs_pos)
    have hind_coeff :
        (4 * ch.cost.indOps + 1) * 2 ^ (1 + addrExp l H) + 2 ≤
          4 * (packedStepCost CSF SB hl H hH1 hHk ch.cost).indOps := by
      dsimp only [packedStepCost]
      have h1 : (4 * ch.cost.indOps + 1) * 2 ^ (1 + addrExp l H) ≤
          (4 * ch.cost.indOps + 1) * (2 * 2 ^ (2 * Depth.uu l (Depth.kk l - H))) :=
        Nat.mul_le_mul_left _ hA_le_uu
      have h2 : (4 * ch.cost.indOps + 1) * (2 * 2 ^ (2 * Depth.uu l (Depth.kk l - H))) =
          8 * (2 ^ (2 * Depth.uu l (Depth.kk l - H)) * ch.cost.indOps) +
            2 * 2 ^ (2 * Depth.uu l (Depth.kk l - H)) := by ring
      have h3 : 4 * (1 + 6 * 2 ^ (2 * Depth.uu l (Depth.kk l - H)) * (ch.cost.indOps + 1)) =
          4 + 24 * (2 ^ (2 * Depth.uu l (Depth.kk l - H)) * ch.cost.indOps) +
            24 * 2 ^ (2 * Depth.uu l (Depth.kk l - H)) := by ring
      omega
    have hI :
        (4 * ch.cost.indOps + 1) * (2 ^ (1 + addrExp l H) * (2 ^ Lr * 2 ^ Lin)) +
          2 * (2 ^ Lr * 2 ^ Lin) ≤
        4 * (packedStepCost CSF SB hl H hH1 hHk ch.cost).indOps * (2 ^ Lr * 2 ^ Lin) := by
      have hfac :
          (4 * ch.cost.indOps + 1) * (2 ^ (1 + addrExp l H) * (2 ^ Lr * 2 ^ Lin)) +
            2 * (2 ^ Lr * 2 ^ Lin) =
          ((4 * ch.cost.indOps + 1) * 2 ^ (1 + addrExp l H) + 2) * (2 ^ Lr * 2 ^ Lin) := by ring
      rw [hfac]
      exact Nat.mul_le_mul_right _ hind_coeff
    have hrt_coeff :
        (4 * ch.cost.readTot + 2 * wLevH SB.bank hl (H + 1) + 2) + ((CSF.fam l).r H + 2) ≤
          4 * (packedStepCost CSF SB hl H hH1 hHk ch.cost).readTot := by
      dsimp only [packedStepCost]
      have h1 : 4 * (3 * 2 ^ Round.hcL l H * (ch.cost.readTot + 6 * wLevH SB.bank hl (H + 1) + 4) +
            2 * ((CSF.fam l).r H + 2)) =
          12 * (2 ^ Round.hcL l H * ch.cost.readTot) +
          72 * (2 ^ Round.hcL l H * wLevH SB.bank hl (H + 1)) +
          48 * 2 ^ Round.hcL l H + 8 * ((CSF.fam l).r H + 2) := by ring
      have h2 : ch.cost.readTot ≤ 2 ^ Round.hcL l H * ch.cost.readTot :=
        Nat.le_mul_of_pos_left _ hs_pos
      have h3 : wLevH SB.bank hl (H + 1) ≤ 2 ^ Round.hcL l H * wLevH SB.bank hl (H + 1) :=
        Nat.le_mul_of_pos_left _ hs_pos
      omega
    have hC :
        (4 * ch.cost.readTot + 2 * wLevH SB.bank hl (H + 1) + 2) * 2 ^ Lc +
          ((CSF.fam l).r H + 2) * 2 ^ Lc ≤
        4 * (packedStepCost CSF SB hl H hH1 hHk ch.cost).readTot * 2 ^ Lc := by
      have hfac :
          (4 * ch.cost.readTot + 2 * wLevH SB.bank hl (H + 1) + 2) * 2 ^ Lc +
            ((CSF.fam l).r H + 2) * 2 ^ Lc =
          ((4 * ch.cost.readTot + 2 * wLevH SB.bank hl (H + 1) + 2) +
            ((CSF.fam l).r H + 2)) * 2 ^ Lc := by ring
      rw [hfac]
      exact Nat.mul_le_mul_right _ hrt_coeff
    have hW_eq : (packedStepCost CSF SB hl H hH1 hHk ch.cost).W_loc =
        ch.cost.W_loc + Mgrp l (Depth.kk l - H) + 5 * qSz l (Depth.kk l - H) ^ 2 +
        (14 + SB.C_anc) * wLevH SB.bank hl (H + 1) +
        2 * Fintype.card (Prog.WN (Round.hcL l H) (Round.jcL l H)
          (Round.WW4 (Round.gridExp l) (Round.hcL l) (Round.jcL l) H)) +
        4 * Round.hcL l H + 2 * CSF.C_seed * (l + 1) ^ 4 + 58 := rfl
    rw [hW_eq]
    omega
  · -- Toffoli bound (coefficient 1 on `ch.cost.T_loc` inside `3 * s_j * (...)`)
    clear hscrN hopN
    rw [hpowI] at htofN
    have hT_exp :
        3 * 2 ^ Round.hcL l H *
          ((ch.cost.T_loc + 2 * Mgrp l (Depth.kk l - H) + 2 * qSz l (Depth.kk l - H) ^ 2 +
              (12 + 4 * SB.C_anc) * wLevH SB.bank hl (H + 1)) +
            (8 * ch.cost.indOps + 6) * (2 ^ (1 + addrExp l H) * (2 ^ Lr * 2 ^ Lin)) +
            (4 * ch.cost.readTot + 4 * wLevH SB.bank hl (H + 1) + 6) * 2 ^ Lc) +
        2 ^ Round.hcL l H * (50 * Round.hcL l H + 6 * Round.jcL l H +
          16 * Fintype.card (Prog.WN (Round.hcL l H) (Round.jcL l H)
            (Round.WW4 (Round.gridExp l) (Round.hcL l) (Round.jcL l) H)) + 350) +
        6 * 2 ^ Round.hcL l H * 1 * wLevH SB.bank hl (H + 1) +
        2 * CSF.C_seed * (l + 1) ^ 4 + 28 +
        2 * (2 ^ Lr * 2 ^ Lin) +
        4 * ((CSF.fam l).r H + 2) * 2 ^ Lc =
        (packedStepCost CSF SB hl H hH1 hHk ch.cost).T_loc +
        ((3 * 2 ^ Round.hcL l H * 2 ^ (1 + addrExp l H)) * (8 * ch.cost.indOps + 6) + 2) *
          (2 ^ Lr * 2 ^ Lin) +
        (3 * 2 ^ Round.hcL l H * (4 * ch.cost.readTot + 4 * wLevH SB.bank hl (H + 1) + 6) +
          4 * ((CSF.fam l).r H + 2)) * 2 ^ Lc := by
      dsimp only [packedStepCost]
      ring
    rw [hT_exp, h6uu] at htofN
    have hI :
        (6 * 2 ^ (2 * Depth.uu l (Depth.kk l - H)) * (8 * ch.cost.indOps + 6) + 2) *
          (2 ^ Lr * 2 ^ Lin) ≤
        8 * (packedStepCost CSF SB hl H hH1 hHk ch.cost).indOps * (2 ^ Lr * 2 ^ Lin) := by
      refine Nat.mul_le_mul_right _ ?_
      dsimp only [packedStepCost]
      have h1 : 6 * 2 ^ (2 * Depth.uu l (Depth.kk l - H)) * (8 * ch.cost.indOps + 6) + 2 =
          48 * 2 ^ (2 * Depth.uu l (Depth.kk l - H)) * ch.cost.indOps +
            36 * 2 ^ (2 * Depth.uu l (Depth.kk l - H)) + 2 := by ring
      have h2 : 8 * (1 + 6 * 2 ^ (2 * Depth.uu l (Depth.kk l - H)) * (ch.cost.indOps + 1)) =
          48 * 2 ^ (2 * Depth.uu l (Depth.kk l - H)) * ch.cost.indOps +
            48 * 2 ^ (2 * Depth.uu l (Depth.kk l - H)) + 8 := by ring
      omega
    have hC :
        (3 * 2 ^ Round.hcL l H * (4 * ch.cost.readTot + 4 * wLevH SB.bank hl (H + 1) + 6) +
          4 * ((CSF.fam l).r H + 2)) * 2 ^ Lc ≤
        4 * (packedStepCost CSF SB hl H hH1 hHk ch.cost).readTot * 2 ^ Lc := by
      refine Nat.mul_le_mul_right _ ?_
      dsimp only [packedStepCost]
      have h1 : 3 * 2 ^ Round.hcL l H * (4 * ch.cost.readTot + 4 * wLevH SB.bank hl (H + 1) + 6) +
            4 * ((CSF.fam l).r H + 2) =
          12 * (2 ^ Round.hcL l H * ch.cost.readTot) +
          12 * (2 ^ Round.hcL l H * wLevH SB.bank hl (H + 1)) +
          18 * 2 ^ Round.hcL l H + 4 * ((CSF.fam l).r H + 2) := by ring
      have h2 : 4 * (3 * 2 ^ Round.hcL l H * (ch.cost.readTot + 6 * wLevH SB.bank hl (H + 1) + 4) +
            2 * ((CSF.fam l).r H + 2)) =
          12 * (2 ^ Round.hcL l H * ch.cost.readTot) +
          72 * (2 ^ Round.hcL l H * wLevH SB.bank hl (H + 1)) +
          48 * 2 ^ Round.hcL l H + 8 * ((CSF.fam l).r H + 2) := by ring
      omega
    omega
  · -- Operation count bound (coefficient 1 on `ch.cost.G_loc` inside `3 * s_j * (...)`)
    clear hscrN htofN
    set I : ℝ := (2 : ℝ) ^ Lr * (2 : ℝ) ^ Lin
    set C : ℝ := (2 : ℝ) ^ Lc
    set X : ℝ := ((2 : ℝ) ^ Lr * (2 : ℝ) ^ Lc) / Real.logb 2 (2 + (2 : ℝ) ^ Lc) * (2 : ℝ) ^ Lin
    set sJ : ℝ := (2 ^ Round.hcL l H : ℝ)
    set U2 : ℝ := (2 : ℝ) ^ (2 * Depth.uu l (Depth.kk l - H))
    have hI_nn : 0 ≤ I := by positivity
    have hU2_nn : 0 ≤ U2 := by positivity
    have hpowI_R : (2 : ℝ) ^ Lr * (2 : ℝ) ^ (Lin + 1 + addrExp l H) =
        (2 : ℝ) ^ (1 + addrExp l H) * I := by
      dsimp only [I]
      rw [show Lin + 1 + addrExp l H = (1 + addrExp l H) + Lin by omega, pow_add]
      ring
    have h6uu_R : 3 * sJ * (2 : ℝ) ^ (1 + addrExp l H) = 6 * U2 := by
      dsimp only [sJ, U2]
      exact_mod_cast h6uu
    have hG_cast : ((packedStepCost CSF SB hl H hH1 hHk ch.cost).G_loc : ℝ) =
        3 * sJ * ((ch.cost.G_loc : ℝ) +
          4 * (Mgrp l (Depth.kk l - H) : ℝ) + 40 * (qSz l (Depth.kk l - H) : ℝ) ^ 2 +
          (126 + 36 * (SB.C_anc : ℝ)) * (wLevH SB.bank hl (H + 1) : ℝ) +
          6 * (SB.C_anc : ℝ) * ((SB.bank hl (Depth.kk l - H) (by omega)).Rb : ℝ) *
            (Mgrp l (Depth.kk l - H) : ℝ) + 9) +
        sJ * (272 * (Round.hcL l H : ℝ) + 24 * (Round.jcL l H : ℝ) +
          48 * (Fintype.card (Prog.WN (Round.hcL l H) (Round.jcL l H)
            (Round.WW4 (Round.gridExp l) (Round.hcL l) (Round.jcL l) H)) : ℝ) + 1519) +
        18 * sJ * (1 : ℝ) * (wLevH SB.bank hl (H + 1) : ℝ) +
        2 * (CSF.C_seed : ℝ) * ((l : ℝ) + 1) ^ 4 + 88 := by
      dsimp only [packedStepCost, sJ]
      push_cast
      ring
    have hRT_eq :
        3 * sJ * (120 * ((ch.cost.readTot + 6 * wLevH SB.bank hl (H + 1) + 4 : ℕ) : ℝ) * C) +
        120 * (2 * ((CSF.fam l).r H + 2 : ℕ) : ℝ) * C =
        120 * ((packedStepCost CSF SB hl H hH1 hHk ch.cost).readTot : ℝ) * C := by
      dsimp only [packedStepCost, sJ]
      push_cast
      ring
    have hRP_eq :
        3 * sJ * (96 * ((ch.cost.readProd * 2 ^ (1 + addrExp l H) +
            6 * (2 * wLevH SB.bank hl (H + 1) + 1) : ℕ) : ℝ) * X) +
        96 * (4 * ((CSF.fam l).r H : ℕ) : ℝ) * X =
        96 * ((packedStepCost CSF SB hl H hH1 hHk ch.cost).readProd : ℝ) * X := by
      dsimp only [packedStepCost]
      push_cast
      calc 3 * sJ * (96 * ((ch.cost.readProd : ℝ) * (2 : ℝ) ^ (1 + addrExp l H) +
              6 * (2 * (wLevH SB.bank hl (H + 1) : ℝ) + 1)) * X) +
            96 * (4 * ((CSF.fam l).r H : ℝ)) * X
          = 96 * ((3 * sJ * (2 : ℝ) ^ (1 + addrExp l H)) * (ch.cost.readProd : ℝ) +
              18 * sJ * (2 * (wLevH SB.bank hl (H + 1) : ℝ) + 1) +
              4 * ((CSF.fam l).r H : ℝ)) * X := by ring
        _ = 96 * (6 * U2 * (ch.cost.readProd : ℝ) +
              18 * sJ * (2 * (wLevH SB.bank hl (H + 1) : ℝ) + 1) +
              4 * ((CSF.fam l).r H : ℝ)) * X := by rw [h6uu_R]
        _ = 96 * (6 * (2 : ℝ) ^ (2 * Depth.uu l (Depth.kk l - H)) * (ch.cost.readProd : ℝ) +
              18 * (2 : ℝ) ^ Round.hcL l H * (2 * (wLevH SB.bank hl (H + 1) : ℝ) + 1) +
              4 * ((CSF.fam l).r H : ℝ)) * X := rfl
    have hI_le :
        3 * sJ * ((32 * (ch.cost.indOps : ℝ) + 6) * ((2 : ℝ) ^ (1 + addrExp l H) * I)) + 6 * I ≤
        32 * ((packedStepCost CSF SB hl H hH1 hHk ch.cost).indOps : ℝ) * I := by
      have hlhs :
          3 * sJ * ((32 * (ch.cost.indOps : ℝ) + 6) * ((2 : ℝ) ^ (1 + addrExp l H) * I)) + 6 * I =
          ((3 * sJ * (2 : ℝ) ^ (1 + addrExp l H)) * (32 * (ch.cost.indOps : ℝ) + 6) + 6) * I := by
        ring
      have hrhs :
          32 * ((packedStepCost CSF SB hl H hH1 hHk ch.cost).indOps : ℝ) * I =
          (32 + 192 * U2 * (ch.cost.indOps : ℝ) + 192 * U2) * I := by
        dsimp only [packedStepCost, U2]
        push_cast
        ring
      rw [hlhs, h6uu_R, hrhs]
      have hdiff : (32 + 192 * U2 * (ch.cost.indOps : ℝ) + 192 * U2) -
          (6 * U2 * (32 * (ch.cost.indOps : ℝ) + 6) + 6) = 26 + 156 * U2 := by ring
      exact mul_le_mul_of_nonneg_right (by linarith) hI_nn
    have hDist :
        ∀ a b c d : ℝ, 3 * sJ * (a + b + c + d) =
          3 * sJ * a + 3 * sJ * b + 3 * sJ * c + 3 * sJ * d := fun a b c d => by ring
    have hopN' : (G_val : ℝ) ≤
        3 * sJ * (((ch.cost.G_loc : ℝ) +
            4 * (Mgrp l (Depth.kk l - H) : ℝ) + 40 * (qSz l (Depth.kk l - H) : ℝ) ^ 2 +
            (126 + 36 * (SB.C_anc : ℝ)) * (wLevH SB.bank hl (H + 1) : ℝ) +
            6 * (SB.C_anc : ℝ) * ((SB.bank hl (Depth.kk l - H) (by omega)).Rb : ℝ) *
              (Mgrp l (Depth.kk l - H) : ℝ) + 9) +
          (32 * (ch.cost.indOps : ℝ) + 6) * ((2 : ℝ) ^ (1 + addrExp l H) * I) +
          120 * ((ch.cost.readTot + 6 * wLevH SB.bank hl (H + 1) + 4 : ℕ) : ℝ) * C +
          96 * ((ch.cost.readProd * 2 ^ (1 + addrExp l H) +
              6 * (2 * wLevH SB.bank hl (H + 1) + 1) : ℕ) : ℝ) * X) +
        sJ * (272 * (Round.hcL l H : ℝ) + 24 * (Round.jcL l H : ℝ) +
          48 * (Fintype.card (Prog.WN (Round.hcL l H) (Round.jcL l H)
            (Round.WW4 (Round.gridExp l) (Round.hcL l) (Round.jcL l) H)) : ℝ) + 1519) +
        18 * sJ * (1 : ℝ) * (wLevH SB.bank hl (H + 1) : ℝ) +
        2 * (CSF.C_seed : ℝ) * ((l : ℝ) + 1) ^ 4 + 88 +
        6 * I +
        120 * (2 * ((CSF.fam l).r H + 2 : ℕ) : ℝ) * C +
        96 * (4 * ((CSF.fam l).r H : ℕ) : ℝ) * X := by
      rw [hpowI_R] at hopN
      simpa only [I, C, X, sJ, Nat.cast_one] using hopN
    rw [hDist] at hopN'
    change (G_val : ℝ) ≤
      ((packedStepCost CSF SB hl H hH1 hHk ch.cost).G_loc : ℝ) +
      32 * ((packedStepCost CSF SB hl H hH1 hHk ch.cost).indOps : ℝ) * I +
      120 * ((packedStepCost CSF SB hl H hH1 hHk ch.cost).readTot : ℝ) * C +
      96 * ((packedStepCost CSF SB hl H hH1 hHk ch.cost).readProd : ℝ) * X
    rw [hG_cast, ← hRT_eq, ← hRP_eq]
    linarith

/-- **Inductive packed recursive level (`elemLevel_succ`)**:
plugs `PackCallWires.packedChildCall` into `nodeAssemble` at height `H + 1` (`1 ≤ H ≤ kk l`,
depth `j = kk l - H`), lifting `ElemLevel CSF SB hl H` to `ElemLevel CSF SB hl (H + 1)` with
exact `Round.decU hl (H + 1)` semantics, exact `teleWeights (tauRec SB hl (H + 1))` record
weights, direct `Circ.Elem` (no recursive `Circ.legal`), and exact `LevelCost` step
`packedStepCost CSF SB hl H hH1 hHk ch.cost`. -/
noncomputable def elemLevel_succ (ch : ElemLevel CSF SB hl H hH1 (by omega)) :
    ElemLevel CSF SB hl (H + 1) (by omega) hHk where
  mat := packedLevelMat CSF SB hl hH1 (by omega) ch.mat
  cost := packedStepCost CSF SB hl H hH1 hHk ch.cost
  scrN := packedLevelScrN CSF SB hl hH1 hHk ch.scrN
  build := fun _ _ _ P {_} [_] [_] W => packedLevelBuild CSF SB hl hH1 hHk ch P W
  build_elem := fun _ _ _ P {_} [_] [_] W => by
    unfold packedLevelBuild
    exact nodeAssemble_elem (packNodeWiresOfLev CSF SB hl hH1 hHk ch.scrN W) P fun τ d =>
      (packCallWiresOfNode CSF SB hl hH1 hHk ch.scrN
        (packNodeWiresOfLev CSF SB hl hH1 hHk ch.scrN W) τ d).packedChildCall_elem ch P _
  build_bounds := fun _ _ _ P {_} [_] [_] W => packedLevelBuild_bounds CSF SB hl hH1 hHk ch P W
  build_records := fun _ _ _ P {_} [_] [_] W {_} [_] [_] E hE => by
    unfold packedLevelBuild
    let NW := packNodeWiresOfLev CSF SB hl hH1 hHk ch.scrN W
    have hrec := records_nodeAssemble NW P (packedSlotQ CSF SB hl hH1 (by omega) ch.mat P)
      (fun τ d => packedSlotCall_spec CSF SB hl hH1 hHk ch NW P τ d) E
      (fun z k hzk => packNodeWiresOfLev_good CSF SB hl hH1 hHk ch.scrN W (hE z k hzk))
    rw [pendAll_packNodeWiresOfLev CSF SB hl hH1 hHk ch W P,
      ← tauRec_succ_eq_hcL SB hl hH1 hHk] at hrec
    exact hrec

@[simp] lemma elemLevel_succ_cost_eq (ch : ElemLevel CSF SB hl H hH1 (by omega)) :
    (elemLevel_succ CSF SB hl hH1 hHk ch).cost =
      packedStepCost CSF SB hl H hH1 hHk ch.cost := rfl

@[simp] lemma elemLevel_succ_mat_eq (ch : ElemLevel CSF SB hl H hH1 (by omega)) :
    (elemLevel_succ CSF SB hl hH1 hHk ch).mat =
      packedLevelMat CSF SB hl hH1 (by omega) ch.mat := rfl

@[simp] lemma elemLevel_succ_scrN_eq (ch : ElemLevel CSF SB hl H hH1 (by omega)) :
    (elemLevel_succ CSF SB hl hH1 hHk ch).scrN =
      packedLevelScrN CSF SB hl hH1 hHk ch.scrN := rfl

end PackedLevelMain

end Prop21

end Graded
