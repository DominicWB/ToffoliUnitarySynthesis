import GradedSynthesis.Closures.BitMachine.Compiler.EmitBlocksShell

/-!
# Constructive Selection Compiler Instantiation (`emitSelectProg`, `compiledSelect_proved`)

Instantiates `CompiledSelect` (`CompiledSelectIface`) by compiling `SelectDesc.rootSelectDesc`
into ONE finite, 100% computable deterministic `BitWhile.DetProg` `emitSelectProg` using a
4-pass bottom-up `Gen.scan` driver over `EmitKit`, `EmitBlocksCore`, and `EmitBlocksShell`:

1. **Pass 0 (wire layout):** bottom-up `scrN` table + top-down `LevWiresC` scalar offset layout
   (`7` scalars + `labIn` array per depth `j = 0 .. kk q`), exploiting
   `packCallWiresOfNodeC_toChildLevC_indep` and closed-form `selWireIdx_rw*C` / `eNodeScrC` /
   `ePackCallScrC` formulas.
2. **Pass 1 (per-level cached tables):** `levelBankInfoVal` per depth `j < kk q` and
   `polyWalshGatesC` per depth `j ≤ kk q`.
3. **Pass 2 (flattened sub-descriptions, `pathSubIdx`, and bottom-up matrices):**
   top-down flattening of `xs y` at every depth `j ≤ kk q`, top-down `(π, u_in) ↦ subIdx`
   mapping, and bottom-up `mat[H]` via `emitLeafMatComp` / `emitPackedChildIdx` /
   `emitBankDataMat` / `emitFhatOneTile`.
4. **Pass 3 (bottom-up `CircuitDesc` table & root wrapper):** bottom-up `D_arr[H]` for
   `H = 1 .. kk q + 1` with linear child-reuse recurrence `Tot(H + 1) ≤ 3 * Tot(H) + Overhead`,
   wrapped by `rootPreBaseC`, `rootDecCC`, and `rootGridPrepAllC` to emit
   `valOfPair (valOfNat r.1) (descValOf (selWireIdx q L r.1) r.2)` for
   `r = rootSelectDesc q hq L xs pub`.
-/

open Matrix Finset
open Graded.BitWhile

set_option linter.unusedSectionVars false
set_option synthInstance.maxSize 16384

namespace Graded.CompileV3

/-! ## Section 1: Instance Context (`SelInst`, `selCtx`), Input Bounds, and Shared Helpers -/

section SelInstAndBounds

/-- Input instance bundle for the selection compiler. -/
structure SelInst where
  q : ℕ
  hq : 4095 ≤ q
  L : ℕ
  xs : Bits (Fin L) → Round.FDesc (polyWalshFamC q) (Depth.kk q + 1)
  pub : PublicLevelData q
  hpub : pub.Valid hq
  hnone : ∀ (j : ℕ) (hj : j < Depth.kk q), Depth.uu q j < U0_det → pub.banks j hj = none

/-- Problem size parameter `2 ^ q + 2 ^ L`. -/
def SelInst.sz (x : SelInst) : ℕ := 2 ^ x.q + 2 ^ x.L

/-- Row half-length `(L + 1) / 2`. -/
abbrev selLr (L : ℕ) : ℕ := (L + 1) / 2

/-- Column half-length `L / 2`. -/
abbrev selLc (L : ℕ) : ℕ := L / 2

private lemma two_le_selSz (x : SelInst) : 2 ≤ x.sz := by
  have h1 : 1 ≤ 2 ^ x.q := Nat.one_le_two_pow
  have h2 : 1 ≤ 2 ^ x.L := Nat.one_le_two_pow
  unfold SelInst.sz; omega

private lemma nat_size_mono_c6f {a b : ℕ} (h : a ≤ b) : a.size ≤ b.size :=
  Nat.size_le.mpr (lt_of_le_of_lt h (Nat.size_le.mp le_rfl))

private lemma nat_size_le_self_c6f (n : ℕ) : n.size ≤ n :=
  Nat.size_le.mpr Nat.lt_two_pow_self

private lemma uu_le_q_c6f {q : ℕ} (hq : 4095 ≤ q) (j : ℕ) : Depth.uu q j ≤ q := by
  unfold Depth.uu
  split_ifs with hlt
  · have h1 : Depth.pre q (j + 1) ≤ Depth.LL q := by
      rw [← Depth.pre_kk hq]; exact Depth.pre_mono q (by omega)
    have h2 := Depth.LL_le q
    omega
  · omega

private lemma mgrp_mul_hEv_le_c6f {q j : ℕ} (hq : 4095 ≤ q) (hj : j < Depth.kk q) :
    Prop21.Mgrp q j * Prop21.hEv q j ≤ 4 * (2 ^ q) ^ 3 := by
  have hg : Prop21.gExp q j + 2 * Prop21.aExp q j =
      2 * Depth.uu q j - Depth.ff (Depth.uu q j) := Prop21.gExp_add_entry hq (le_of_lt hj)
  have hh := Prop21.hEv_le_pow hq (le_of_lt hj)
  have hu1 : Depth.uu q j ≤ q := uu_le_q_c6f hq j
  have hu2 : Depth.uu q (j + 1) ≤ q := uu_le_q_c6f hq (j + 1)
  have hff2 : Depth.ff (Depth.uu q (j + 1)) ≤ Depth.uu q (j + 1) :=
    Depth.ff_le ((Depth.ratios hq).le (j + 1) hj)
  have hexp : Prop21.gExp q j + (2 * Prop21.aExp q j + Depth.ff (Depth.uu q (j + 1)) + 2) ≤
      3 * q + 2 := by omega
  calc Prop21.Mgrp q j * Prop21.hEv q j
      ≤ 2 ^ Prop21.gExp q j * 2 ^ (2 * Prop21.aExp q j + Depth.ff (Depth.uu q (j + 1)) + 2) :=
        Nat.mul_le_mul_left _ hh
    _ = 2 ^ (Prop21.gExp q j + (2 * Prop21.aExp q j + Depth.ff (Depth.uu q (j + 1)) + 2)) :=
        (pow_add _ _ _).symm
    _ ≤ 2 ^ (3 * q + 2) := Nat.pow_le_pow_right (by norm_num) hexp
    _ = 4 * (2 ^ q) ^ 3 := by rw [pow_add, ← pow_mul, mul_comm q 3]; ring

private lemma mgrp_le_c6f {q j : ℕ} (hq : 4095 ≤ q) (hj : j < Depth.kk q) :
    Prop21.Mgrp q j ≤ 4 * (2 ^ q) ^ 3 := by
  have hpos : 1 ≤ Prop21.hEv q j := Prop21.hEv_pos q j
  calc Prop21.Mgrp q j = Prop21.Mgrp q j * 1 := (Nat.mul_one _).symm
    _ ≤ Prop21.Mgrp q j * Prop21.hEv q j := Nat.mul_le_mul_left _ hpos
    _ ≤ 4 * (2 ^ q) ^ 3 := mgrp_mul_hEv_le_c6f hq hj

private lemma hEv_le_c6f {q j : ℕ} (hq : 4095 ≤ q) (hj : j < Depth.kk q) :
    Prop21.hEv q j ≤ 4 * (2 ^ q) ^ 3 := by
  have hpos : 1 ≤ Prop21.Mgrp q j := Prop21.Mgrp_pos q j
  calc Prop21.hEv q j = 1 * Prop21.hEv q j := (Nat.one_mul _).symm
    _ ≤ Prop21.Mgrp q j * Prop21.hEv q j := Nat.mul_le_mul_right _ hpos
    _ ≤ 4 * (2 ^ q) ^ 3 := mgrp_mul_hEv_le_c6f hq hj

private lemma bankRC_le_const_mul {q j : ℕ} (hq : 4095 ≤ q) (hj : j < Depth.kk q) :
    (bankRC q j : ℝ) ≤ detScheduleBanks.C_rb * (2 * ((2 : ℝ) ^ q) ^ 2) := by
  rw [bankRC_eq_Rb hq j hj]
  have hrb := detScheduleBanks.Rb_le hq j hj
  have hmh : ((Prop21.Mgrp q j : ℝ) * (Prop21.hEv q j : ℝ)) ≤ (2 * ((2 : ℝ) ^ q) ^ 2) ^ 2 := by
    have hnat : Prop21.Mgrp q j * Prop21.hEv q j ≤ 4 * (2 ^ q) ^ 3 := mgrp_mul_hEv_le_c6f hq hj
    have hpow : 4 * (2 ^ q) ^ 3 ≤ 4 * (2 ^ q) ^ 4 := by
      have h1 : 1 ≤ 2 ^ q := Nat.one_le_two_pow
      have h2 : (2 ^ q) ^ 3 ≤ (2 ^ q) ^ 4 := Nat.pow_le_pow_right h1 (by omega)
      omega
    have hcast : ((Prop21.Mgrp q j : ℝ) * (Prop21.hEv q j : ℝ)) ≤ 4 * ((2 : ℝ) ^ q) ^ 4 := by
      exact_mod_cast le_trans hnat hpow
    nlinarith
  have hsq : Real.sqrt ((Prop21.Mgrp q j : ℝ) * (Prop21.hEv q j : ℝ)) ≤ 2 * ((2 : ℝ) ^ q) ^ 2 :=
    (Real.sqrt_le_iff).2 ⟨by positivity, hmh⟩
  have hC : 0 ≤ detScheduleBanks.C_rb := le_trans zero_le_one detScheduleBanks.one_le_C_rb
  exact hrb.trans (mul_le_mul_of_nonneg_left hsq hC)

private lemma exists_bankRC_bound :
    ∃ C : ℕ, ∀ (q : ℕ) (hq : 4095 ≤ q) (j : ℕ) (hj : j < Depth.kk q),
      bankRC q j ≤ C * (2 ^ q) ^ 2 ∧
      2 ^ bankKC q j ≤ detScheduleBanks.C_anc * (C * (2 ^ q) ^ 2) := by
  refine ⟨2 * (Nat.ceil detScheduleBanks.C_rb + 1), fun q hq j hj => ?_⟩
  have hrbR := bankRC_le_const_mul hq hj
  have hceil : detScheduleBanks.C_rb ≤ (Nat.ceil detScheduleBanks.C_rb : ℝ) + 1 := by
    linarith [Nat.le_ceil detScheduleBanks.C_rb]
  have hrb : bankRC q j ≤ 2 * (Nat.ceil detScheduleBanks.C_rb + 1) * (2 ^ q) ^ 2 := by
    have hR : (bankRC q j : ℝ) ≤
        ((2 * (Nat.ceil detScheduleBanks.C_rb + 1) * (2 ^ q) ^ 2 : ℕ) : ℝ) := by
      push_cast
      have hpos : (0 : ℝ) ≤ 2 * ((2 : ℝ) ^ q) ^ 2 := by positivity
      calc (bankRC q j : ℝ) ≤ detScheduleBanks.C_rb * (2 * ((2 : ℝ) ^ q) ^ 2) := hrbR
        _ ≤ ((Nat.ceil detScheduleBanks.C_rb : ℝ) + 1) * (2 * ((2 : ℝ) ^ q) ^ 2) :=
          mul_le_mul_of_nonneg_right hceil hpos
        _ = 2 * ((Nat.ceil detScheduleBanks.C_rb : ℝ) + 1) * ((2 : ℝ) ^ q) ^ 2 := by ring
    exact_mod_cast hR
  have hanc := detScheduleBanks.anc_le hq j hj
  unfold Bank.BatchW.ancN at hanc
  have hrb_eq := bankRC_eq_Rb hq j hj
  have hkc_eq := bankKC_eq_k hq j hj
  have hpowk : 2 ^ bankKC q j ≤ detScheduleBanks.C_anc * bankRC q j := by
    rw [hrb_eq, hkc_eq]; omega
  exact ⟨hrb, hpowk.trans (Nat.mul_le_mul_left _ hrb)⟩

private lemma minIrredMask_lt_two_pow {d : ℕ} (hd : 1 ≤ d) :
    CompilerMath.minIrredMask d < 2 ^ (d + 1) := by
  have hlog : Nat.log 2 (CompilerMath.minIrredMask d) = d :=
    CompilerMath.log_two_minIrredMask (by omega)
  have h := Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) (CompilerMath.minIrredMask d)
  rwa [hlog] at h

private lemma bitLen_bankVal_le {M h : ℕ} (b : BankDet.PackedBank M h) :
    (BankDet.bankVal b).bitLen ≤
      20 + b.R + b.k +
      M * (h * (2 * b.R + 8) + 2) +
      2 * (M * (8 * (b.k + 1) * 2 ^ b.k + 1) + 1) +
      2 * (M * (4 * b.R + 2) + 1) := by
  have hRsz : b.R.size ≤ b.R := nat_size_le_self_c6f b.R
  have hksz : b.k.size ≤ b.k := nat_size_le_self_c6f b.k
  have hm : (valOfFinVec (fun row : Fin h → Fin b.R × Fin b.R => valOfFinVec BankDet.valOfEdge row) b.m).bitLen ≤
      1 + M * (2 + h * (2 * b.R + 8)) := by
    have hrow : ∀ a : Fin M,
        (valOfFinVec BankDet.valOfEdge (b.m a)).bitLen ≤ 1 + h * (2 * b.R + 8) := fun a => by
      have h1 := bitLen_valOfFinVec_le (enc := BankDet.valOfEdge) (f := b.m a) (B := 2 * b.R + 7)
        (fun e => (BankDet.bitLen_valOfEdge_le (b.m a e)).trans (by omega))
      have heq : 1 + (2 * b.R + 7) = 2 * b.R + 8 := by omega
      rwa [heq] at h1
    have h2 := bitLen_valOfFinVec_le
      (enc := fun row : Fin h → Fin b.R × Fin b.R => valOfFinVec BankDet.valOfEdge row)
      (f := b.m) (B := 1 + h * (2 * b.R + 8)) hrow
    have heq : 1 + (1 + h * (2 * b.R + 8)) = 2 + h * (2 * b.R + 8) := by omega
    rwa [heq] at h2
  have hswL : (valOfFinVec (BankDet.valOfSwI b.k) b.swL).bitLen ≤
      1 + M * (8 * (b.k + 1) * 2 ^ b.k + 1) := by
    have h1 := bitLen_valOfFinVec_le (enc := BankDet.valOfSwI b.k) (f := b.swL)
      (B := 8 * (b.k + 1) * 2 ^ b.k) (fun a => BankDet.bitLen_valOfSwI_le b.k (b.swL a))
    have heq : 1 + 8 * (b.k + 1) * 2 ^ b.k = 8 * (b.k + 1) * 2 ^ b.k + 1 := by omega
    rwa [heq] at h1
  have hswR : (valOfFinVec (BankDet.valOfSwI b.k) b.swR).bitLen ≤
      1 + M * (8 * (b.k + 1) * 2 ^ b.k + 1) := by
    have h1 := bitLen_valOfFinVec_le (enc := BankDet.valOfSwI b.k) (f := b.swR)
      (B := 8 * (b.k + 1) * 2 ^ b.k) (fun a => BankDet.bitLen_valOfSwI_le b.k (b.swR a))
    have heq : 1 + 8 * (b.k + 1) * 2 ^ b.k = 8 * (b.k + 1) * 2 ^ b.k + 1 := by omega
    rwa [heq] at h1
  have henL : (valOfFinVec valOfBits b.enL).bitLen ≤ 1 + M * (4 * b.R + 2) := by
    have h1 := bitLen_valOfFinVec_le (enc := valOfBits) (f := b.enL) (B := 1 + 4 * b.R)
      (fun a => bitLen_valOfBits_le (b.enL a))
    have heq : 1 + (1 + 4 * b.R) = 4 * b.R + 2 := by omega
    rwa [heq] at h1
  have henR : (valOfFinVec valOfBits b.enR).bitLen ≤ 1 + M * (4 * b.R + 2) := by
    have h1 := bitLen_valOfFinVec_le (enc := valOfBits) (f := b.enR) (B := 1 + 4 * b.R)
      (fun a => bitLen_valOfBits_le (b.enR a))
    have heq : 1 + (1 + 4 * b.R) = 4 * b.R + 2 := by omega
    rwa [heq] at h1
  have hmul : M * (2 + h * (2 * b.R + 8)) = M * (h * (2 * b.R + 8) + 2) := by ring
  unfold BankDet.bankVal
  simp only [Val.bitLen_arr, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    bitLen_valOfNat]
  rw [hmul] at hm
  omega

private lemma bitLen_pubVal_small_aux (Crb Ca : ℕ)
    (hCrb : ∀ (q : ℕ) (hq : 4095 ≤ q) (j : ℕ) (hj : j < Depth.kk q),
      bankRC q j ≤ Crb * (2 ^ q) ^ 2 ∧ 2 ^ bankKC q j ≤ Ca * (Crb * (2 ^ q) ^ 2)) :
    ∃ k, ∀ x : SelInst, (pubVal x.pub).bitLen ≤ polyBd k x.sz := by
  have h1 : ∀ x : SelInst,
      (valOfFinVec (fun h : Fin (Depth.kk x.q + 1) => valOfNat (x.pub.irredMasks h.1 h.2)) id).bitLen ≤
        1 + (x.q + 1) * (x.q + 5) := fun x => by
    have helem : ∀ h : Fin (Depth.kk x.q + 1),
        (valOfNat (x.pub.irredMasks h.1 h.2)).bitLen ≤ x.q + 4 := fun h => by
      rw [x.hpub.1 h.1 h.2]
      have hd1 : 1 ≤ Round.uB x.q h.1 + Round.bB x.q h.1 := by
        have := Round.qW_ne_zero x.hq h.2; omega
      have hdq : Round.uB x.q h.1 + Round.bB x.q h.1 ≤ x.q := uB_add_bB_le_l x.hq h.2
      have hlt : CompilerMath.minIrredMask (Round.uB x.q h.1 + Round.bB x.q h.1) < 2 ^ (x.q + 1) :=
        lt_of_lt_of_le (minIrredMask_lt_two_pow hd1) (Nat.pow_le_pow_right (by norm_num) (by omega))
      have hsz : (CompilerMath.minIrredMask (Round.uB x.q h.1 + Round.bB x.q h.1)).size ≤ x.q + 1 :=
        Nat.size_le.mpr hlt
      simp only [bitLen_valOfNat]; omega
    have hbd := bitLen_valOfFinVec_le
      (enc := fun h : Fin (Depth.kk x.q + 1) => valOfNat (x.pub.irredMasks h.1 h.2)) (f := id)
      (B := x.q + 4) helem
    have hkk : Depth.kk x.q + 1 ≤ x.q + 1 := kk_succ_le x.q
    calc _ ≤ 1 + (Depth.kk x.q + 1) * (1 + (x.q + 4)) := hbd
      _ ≤ 1 + (x.q + 1) * (x.q + 5) := by
          have : 1 + (x.q + 4) = x.q + 5 := by omega
          rw [this]; exact Nat.add_le_add_left (Nat.mul_le_mul_right _ hkk) 1
  set B0 : ℕ := 100 + Crb + Ca * Crb + 200 * (Ca + 1) ^ 2 * (Crb + 1) ^ 2 with hB0_def
  have h2 : ∀ x : SelInst,
      (valOfFinVec (fun j : Fin (Depth.kk x.q) => optBankVal (x.pub.banks j.1 j.2)) id).bitLen ≤
        1 + x.q * (1 + (B0 * x.sz ^ 7 + 100)) := fun x => by
    have hN : 2 ^ x.q ≤ x.sz := Nat.le_add_right _ _
    have hN1 : 1 ≤ x.sz := le_trans (by decide) (two_le_selSz x)
    have hNp : ∀ a b, a ≤ b → x.sz ^ a ≤ x.sz ^ b := fun a b hab => Nat.pow_le_pow_right hN1 hab
    have helem : ∀ j : Fin (Depth.kk x.q),
        (optBankVal (x.pub.banks j.1 j.2)).bitLen ≤ B0 * x.sz ^ 7 + 100 := fun j => by
      by_cases hu : U0_det ≤ Depth.uu x.q j.1
      · obtain ⟨b, -, hbank, hR, hk, -, -, -, -, -⟩ := x.hpub.2 j.1 j.2 hu
        rw [hbank]
        simp only [optBankVal, bitLen_valOfPair]
        have h1b : (valOfNat 1).bitLen = 3 := by decide
        have hR_le : b.R ≤ Crb * x.sz ^ 2 := by
          rw [hR, ← bankRC_eq_Rb x.hq j.1 j.2]
          exact (hCrb x.q x.hq j.1 j.2).1.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hN 2))
        have hpowk_le : 2 ^ b.k ≤ Ca * Crb * x.sz ^ 2 := by
          rw [hk, ← bankKC_eq_k x.hq j.1 j.2]
          have h := (hCrb x.q x.hq j.1 j.2).2
          calc 2 ^ bankKC x.q j.1 ≤ Ca * (Crb * (2 ^ x.q) ^ 2) := h
            _ = Ca * Crb * (2 ^ x.q) ^ 2 := by ring
            _ ≤ Ca * Crb * x.sz ^ 2 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hN 2)
        have hk_le : b.k ≤ Ca * Crb * x.sz ^ 2 :=
          le_trans (le_of_lt Nat.lt_two_pow_self) hpowk_le
        have hMH : Prop21.Mgrp x.q j.1 * Prop21.hEv x.q j.1 ≤ 4 * x.sz ^ 3 :=
          (mgrp_mul_hEv_le_c6f x.hq j.2).trans (Nat.mul_le_mul_left 4 (Nat.pow_le_pow_left hN 3))
        have hM : Prop21.Mgrp x.q j.1 ≤ 4 * x.sz ^ 3 :=
          (mgrp_le_c6f x.hq j.2).trans (Nat.mul_le_mul_left 4 (Nat.pow_le_pow_left hN 3))
        have hbv := bitLen_bankVal_le b
        have h2r : 2 * b.R + 8 ≤ (2 * Crb + 8) * x.sz ^ 2 := by
          have h12 : 1 ≤ x.sz ^ 2 := by simpa using hNp 0 2 (by decide)
          have h8 : 8 ≤ 8 * x.sz ^ 2 := Nat.le_mul_of_pos_right 8 h12
          calc 2 * b.R + 8 ≤ 2 * (Crb * x.sz ^ 2) + 8 * x.sz ^ 2 :=
                Nat.add_le_add (Nat.mul_le_mul_left 2 hR_le) h8
            _ = (2 * Crb + 8) * x.sz ^ 2 := by ring
        have ht1 : Prop21.Mgrp x.q j.1 * (Prop21.hEv x.q j.1 * (2 * b.R + 8) + 2) ≤
            (8 * Crb + 40) * x.sz ^ 5 := by
          calc Prop21.Mgrp x.q j.1 * (Prop21.hEv x.q j.1 * (2 * b.R + 8) + 2)
              = (Prop21.Mgrp x.q j.1 * Prop21.hEv x.q j.1) * (2 * b.R + 8) + 2 * Prop21.Mgrp x.q j.1 := by ring
            _ ≤ (4 * x.sz ^ 3) * ((2 * Crb + 8) * x.sz ^ 2) + 2 * (4 * x.sz ^ 3) :=
              Nat.add_le_add (Nat.mul_le_mul hMH h2r) (Nat.mul_le_mul_left 2 hM)
            _ ≤ (4 * x.sz ^ 3) * ((2 * Crb + 8) * x.sz ^ 2) + 8 * x.sz ^ 5 := by
              have h35 := hNp 3 5 (by decide); omega
            _ = (8 * Crb + 40) * x.sz ^ 5 := by ring
        have ht2 : Prop21.Mgrp x.q j.1 * (8 * (b.k + 1) * 2 ^ b.k + 1) ≤
            (32 * (Ca * Crb + 1) * (Ca * Crb) + 4) * x.sz ^ 7 := by
          have hk1 : b.k + 1 ≤ (Ca * Crb + 1) * x.sz ^ 2 := by
            have h12 : 1 ≤ x.sz ^ 2 := by simpa using hNp 0 2 (by decide)
            calc b.k + 1 ≤ Ca * Crb * x.sz ^ 2 + x.sz ^ 2 := Nat.add_le_add hk_le h12
              _ = (Ca * Crb + 1) * x.sz ^ 2 := by ring
          have hprod : 8 * (b.k + 1) * 2 ^ b.k + 1 ≤
              (8 * (Ca * Crb + 1) * (Ca * Crb) + 1) * x.sz ^ 4 := by
            have h14 : 1 ≤ x.sz ^ 4 := by simpa using hNp 0 4 (by decide)
            calc 8 * (b.k + 1) * 2 ^ b.k + 1
                ≤ 8 * ((Ca * Crb + 1) * x.sz ^ 2) * (Ca * Crb * x.sz ^ 2) + x.sz ^ 4 :=
                  Nat.add_le_add (Nat.mul_le_mul (Nat.mul_le_mul_left 8 hk1) hpowk_le) h14
              _ = (8 * (Ca * Crb + 1) * (Ca * Crb) + 1) * x.sz ^ 4 := by ring
          calc Prop21.Mgrp x.q j.1 * (8 * (b.k + 1) * 2 ^ b.k + 1)
              ≤ (4 * x.sz ^ 3) * ((8 * (Ca * Crb + 1) * (Ca * Crb) + 1) * x.sz ^ 4) :=
                Nat.mul_le_mul hM hprod
            _ = (32 * (Ca * Crb + 1) * (Ca * Crb) + 4) * x.sz ^ 7 := by ring
        have ht3 : Prop21.Mgrp x.q j.1 * (4 * b.R + 2) ≤ (16 * Crb + 8) * x.sz ^ 5 := by
          have h4r : 4 * b.R + 2 ≤ (4 * Crb + 2) * x.sz ^ 2 := by
            have h12 : 1 ≤ x.sz ^ 2 := by simpa using hNp 0 2 (by decide)
            have h2 : 2 ≤ 2 * x.sz ^ 2 := Nat.le_mul_of_pos_right 2 h12
            calc 4 * b.R + 2 ≤ 4 * (Crb * x.sz ^ 2) + 2 * x.sz ^ 2 :=
                  Nat.add_le_add (Nat.mul_le_mul_left 4 hR_le) h2
              _ = (4 * Crb + 2) * x.sz ^ 2 := by ring
          calc Prop21.Mgrp x.q j.1 * (4 * b.R + 2)
              ≤ (4 * x.sz ^ 3) * ((4 * Crb + 2) * x.sz ^ 2) := Nat.mul_le_mul hM h4r
            _ = (16 * Crb + 8) * x.sz ^ 5 := by ring
        have h27 : x.sz ^ 2 ≤ x.sz ^ 7 := hNp 2 7 (by decide)
        have h57 : x.sz ^ 5 ≤ x.sz ^ 7 := hNp 5 7 (by decide)
        have hcoef :
            Crb + Ca * Crb + (8 * Crb + 40) + 2 * (32 * (Ca * Crb + 1) * (Ca * Crb) + 4) +
              2 * (16 * Crb + 8) ≤ B0 := by
          rw [hB0_def]
          have h1 : Ca * Crb + 1 ≤ (Ca + 1) * (Crb + 1) := by
            have : (Ca + 1) * (Crb + 1) = Ca * Crb + Ca + Crb + 1 := by ring
            omega
          have h2 : Ca * Crb ≤ (Ca + 1) * (Crb + 1) := le_trans (Nat.le_succ _) h1
          have hsq : (Ca * Crb + 1) * (Ca * Crb) ≤ (Ca + 1) ^ 2 * (Crb + 1) ^ 2 := by
            calc (Ca * Crb + 1) * (Ca * Crb)
                ≤ ((Ca + 1) * (Crb + 1)) * ((Ca + 1) * (Crb + 1)) := Nat.mul_le_mul h1 h2
              _ = (Ca + 1) ^ 2 * (Crb + 1) ^ 2 := by ring
          have hCa1 : 1 ≤ (Ca + 1) ^ 2 := Nat.one_le_pow 2 (Ca + 1) (by omega)
          have hCrb1 : Crb + 1 ≤ (Crb + 1) ^ 2 := by
            rw [sq]; exact Nat.le_mul_of_pos_right (Crb + 1) (by omega)
          have hlin : Crb + 1 ≤ (Ca + 1) ^ 2 * (Crb + 1) ^ 2 := by
            calc Crb + 1 = 1 * (Crb + 1) := (one_mul _).symm
              _ ≤ (Ca + 1) ^ 2 * (Crb + 1) ^ 2 := Nat.mul_le_mul hCa1 hCrb1
          have hsq2 : 32 * (Ca * Crb + 1) * (Ca * Crb) = 32 * ((Ca * Crb + 1) * (Ca * Crb)) := by ring
          have h200 : 200 * (Ca + 1) ^ 2 * (Crb + 1) ^ 2 = 200 * ((Ca + 1) ^ 2 * (Crb + 1) ^ 2) := by ring
          have hCaCrb : Ca * Crb ≤ (Ca + 1) ^ 2 * (Crb + 1) ^ 2 :=
            le_trans h2 (Nat.mul_le_mul (by rw [sq]; exact Nat.le_mul_of_pos_right _ (by omega)) hCrb1)
          omega
        have hsum :
            b.R + b.k +
              Prop21.Mgrp x.q j.1 * (Prop21.hEv x.q j.1 * (2 * b.R + 8) + 2) +
              2 * (Prop21.Mgrp x.q j.1 * (8 * (b.k + 1) * 2 ^ b.k + 1)) +
              2 * (Prop21.Mgrp x.q j.1 * (4 * b.R + 2)) ≤ B0 * x.sz ^ 7 := by
          have hR7 := hR_le.trans (Nat.mul_le_mul_left _ h27)
          have hk7 := hk_le.trans (Nat.mul_le_mul_left _ h27)
          have ht17 := ht1.trans (Nat.mul_le_mul_left _ h57)
          have ht37 := ht3.trans (Nat.mul_le_mul_left _ h57)
          calc _ ≤ Crb * x.sz ^ 7 + Ca * Crb * x.sz ^ 7 + (8 * Crb + 40) * x.sz ^ 7 +
                2 * ((32 * (Ca * Crb + 1) * (Ca * Crb) + 4) * x.sz ^ 7) +
                2 * ((16 * Crb + 8) * x.sz ^ 7) := by omega
            _ = (Crb + Ca * Crb + (8 * Crb + 40) +
                  2 * (32 * (Ca * Crb + 1) * (Ca * Crb) + 4) + 2 * (16 * Crb + 8)) * x.sz ^ 7 := by
                  ring
            _ ≤ B0 * x.sz ^ 7 := Nat.mul_le_mul_right _ hcoef
        omega
      · rw [x.hnone j.1 j.2 (lt_of_not_ge hu)]
        have h0 : (optBankVal (M := Prop21.Mgrp x.q j.1) (h := Prop21.hEv x.q j.1) none).bitLen = 2 := by
          simp only [optBankVal, bitLen_valOfNat]; decide
        omega
    exact le_trans (bitLen_valOfFinVec_le (f := id) helem)
      (Nat.add_le_add_left (Nat.mul_le_mul_right _ (by have := kk_succ_le x.q; omega)) 1)
  refine ⟨B0 + 200, fun x => ?_⟩
  have hN : 2 ^ x.q ≤ x.sz := Nat.le_add_right _ _
  have hqN : x.q ≤ x.sz := le_trans (le_of_lt Nat.lt_two_pow_self) hN
  have hN2 : 2 ≤ x.sz := two_le_selSz x
  have hpub_eq : (pubVal x.pub).bitLen =
      (valOfFinVec (fun h : Fin (Depth.kk x.q + 1) => valOfNat (x.pub.irredMasks h.1 h.2)) id).bitLen +
      (valOfFinVec (fun j : Fin (Depth.kk x.q) => optBankVal (x.pub.banks j.1 j.2)) id).bitLen + 3 := by
    unfold pubVal; exact bitLen_valOfPair _ _
  have h1x := h1 x
  have h2x := h2 x
  have hA : 1 + (x.q + 1) * (x.q + 5) ≤ (x.sz + 2) ^ 3 := by
    have hq1 : x.q + 1 ≤ x.sz + 2 := by omega
    have hq5 : x.q + 5 ≤ (x.sz + 2) * 2 := by omega
    have hmul : (x.q + 1) * (x.q + 5) ≤ (x.sz + 2) * ((x.sz + 2) * 2) := Nat.mul_le_mul hq1 hq5
    have h2s : (x.sz + 2) * ((x.sz + 2) * 2) + 1 ≤ (x.sz + 2) ^ 3 := by
      have h4 : 4 ≤ x.sz + 2 := by omega
      have hsq : 16 ≤ (x.sz + 2) ^ 2 := by
        calc 16 = 4 ^ 2 := by decide
          _ ≤ (x.sz + 2) ^ 2 := Nat.pow_le_pow_left h4 2
      have h3 : (x.sz + 2) ^ 3 = (x.sz + 2) * (x.sz + 2) ^ 2 := by ring
      have h2eq : (x.sz + 2) * ((x.sz + 2) * 2) = 2 * (x.sz + 2) ^ 2 := by ring
      have h4s : 4 * (x.sz + 2) ^ 2 ≤ (x.sz + 2) * (x.sz + 2) ^ 2 := Nat.mul_le_mul_right _ h4
      omega
    omega
  have hB : 1 + x.q * (1 + (B0 * x.sz ^ 7 + 100)) ≤ (B0 + 102) * (x.sz + 2) ^ 8 := by
    have hq' : x.q ≤ x.sz + 2 := by omega
    have h7 : x.sz ^ 7 ≤ (x.sz + 2) ^ 7 := Nat.pow_le_pow_left (by omega) 7
    have h17 : 1 ≤ (x.sz + 2) ^ 7 := Nat.one_le_pow _ _ (by omega)
    have hinner : 1 + (B0 * x.sz ^ 7 + 100) ≤ (B0 + 101) * (x.sz + 2) ^ 7 := by
      have h101 : 101 ≤ 101 * (x.sz + 2) ^ 7 := Nat.le_mul_of_pos_right 101 h17
      have hB7 : B0 * x.sz ^ 7 ≤ B0 * (x.sz + 2) ^ 7 := Nat.mul_le_mul_left B0 h7
      have hdist : B0 * (x.sz + 2) ^ 7 + 101 * (x.sz + 2) ^ 7 = (B0 + 101) * (x.sz + 2) ^ 7 := by ring
      omega
    have hmul : x.q * (1 + (B0 * x.sz ^ 7 + 100)) ≤ (x.sz + 2) * ((B0 + 101) * (x.sz + 2) ^ 7) :=
      Nat.mul_le_mul hq' hinner
    have hpow : (x.sz + 2) * ((B0 + 101) * (x.sz + 2) ^ 7) = (B0 + 101) * (x.sz + 2) ^ 8 := by ring
    have h18 : 1 ≤ (x.sz + 2) ^ 8 := Nat.one_le_pow _ _ (by omega)
    have hdist2 : (B0 + 101) * (x.sz + 2) ^ 8 + (x.sz + 2) ^ 8 = (B0 + 102) * (x.sz + 2) ^ 8 := by ring
    omega
  have hC : (B0 + 104) * (x.sz + 2) ^ 8 ≤ (x.sz + 2) ^ (B0 + 200) := by
    have hbase : B0 + 104 ≤ (x.sz + 2) ^ (B0 + 104) := nat_le_polyBd_self (B0 + 104) x.sz
    have hexp : (x.sz + 2) ^ (B0 + 104 + 8) ≤ (x.sz + 2) ^ (B0 + 200) :=
      Nat.pow_le_pow_right (by omega) (by omega)
    calc (B0 + 104) * (x.sz + 2) ^ 8
        ≤ (x.sz + 2) ^ (B0 + 104) * (x.sz + 2) ^ 8 := Nat.mul_le_mul_right _ hbase
      _ = (x.sz + 2) ^ (B0 + 104 + 8) := (pow_add _ _ _).symm
      _ ≤ (x.sz + 2) ^ (B0 + 200) := hexp
  have h38 : (x.sz + 2) ^ 3 ≤ (x.sz + 2) ^ 8 := Nat.pow_le_pow_right (by omega) (by decide)
  have h3' : 3 ≤ (x.sz + 2) ^ 8 := by
    have : 4 ≤ x.sz + 2 := by omega
    calc 3 ≤ x.sz + 2 := by omega
      _ = (x.sz + 2) ^ 1 := (pow_one _).symm
      _ ≤ (x.sz + 2) ^ 8 := Nat.pow_le_pow_right (by omega) (by decide)
  have hsum8 : (B0 + 102) * (x.sz + 2) ^ 8 + (x.sz + 2) ^ 8 + (x.sz + 2) ^ 8 =
      (B0 + 104) * (x.sz + 2) ^ 8 := by ring
  unfold polyBd
  omega

private lemma bitLen_pubVal_small :
    ∃ k, ∀ x : SelInst, (pubVal x.pub).bitLen ≤ polyBd k x.sz := by
  obtain ⟨Crb, hCrb⟩ := exists_bankRC_bound
  exact bitLen_pubVal_small_aux Crb detScheduleBanks.C_anc hCrb

private lemma bitLen_selInputVal_small :
    ∃ k, ∀ x : SelInst, (selInputVal x.q x.L x.xs x.pub).bitLen ≤ polyBd k x.sz := by
  obtain ⟨kp, hkp⟩ := bitLen_pubVal_small
  refine ⟨max kp 10 + 1, fun x => ?_⟩
  have hqN : 2 ^ x.q ≤ x.sz := Nat.le_add_right _ _
  have hLN : 2 ^ x.L ≤ x.sz := Nat.le_add_left _ _
  have hq_le : x.q ≤ x.sz := le_trans (le_of_lt Nat.lt_two_pow_self) hqN
  have hL_le : x.L ≤ x.sz := le_trans (le_of_lt Nat.lt_two_pow_self) hLN
  have hxs : (valOfFinVec (valOfFDesc (Depth.kk x.q + 1)) (x.xs ∘ Prop21.bitsEquivFin x.L)).bitLen ≤
      1 + 2 ^ x.L * (1 + (85 + 5 * (x.q + 1)) * (2 ^ x.q) ^ 2) := by
    refine bitLen_valOfFinVec_le fun i => ?_
    have h := bitLen_valOfFDesc_le x.hq (Depth.kk x.q + 1) le_rfl (x.xs (Prop21.bitsEquivFin x.L i))
    rw [bB_root x.q] at h
    have hkk : Depth.kk x.q + 1 ≤ x.q + 1 := kk_succ_le x.q
    exact h.trans (Nat.mul_le_mul_right _ (by omega))
  have hxs_poly : (valOfFinVec (valOfFDesc (Depth.kk x.q + 1))
      (x.xs ∘ Prop21.bitsEquivFin x.L)).bitLen ≤ (x.sz + 2) ^ 9 := by
    have hN2 : 2 ≤ x.sz := two_le_selSz x
    have hcoef : 1 + (85 + 5 * (x.q + 1)) * (2 ^ x.q) ^ 2 ≤ (x.sz + 2) ^ 7 := by
      have h1 : 85 + 5 * (x.q + 1) ≤ (x.sz + 2) ^ 4 := by
        have h4 : 4 ≤ x.sz + 2 := by omega
        have h43 : 64 ≤ (x.sz + 2) ^ 3 := by
          calc 64 = 4 ^ 3 := by decide
            _ ≤ (x.sz + 2) ^ 3 := Nat.pow_le_pow_left h4 3
        have h44 : 256 ≤ (x.sz + 2) ^ 4 := by
          calc 256 = 4 ^ 4 := by decide
            _ ≤ (x.sz + 2) ^ 4 := Nat.pow_le_pow_left h4 4
        have hlin : (x.sz + 2) * 64 ≤ (x.sz + 2) ^ 4 := by
          rw [pow_succ']; exact Nat.mul_le_mul_left _ h43
        omega
      have h2 : (2 ^ x.q) ^ 2 ≤ (x.sz + 2) ^ 2 := Nat.pow_le_pow_left (by omega) 2
      have h3 : (85 + 5 * (x.q + 1)) * (2 ^ x.q) ^ 2 ≤ (x.sz + 2) ^ 6 := by
        calc _ ≤ (x.sz + 2) ^ 4 * (x.sz + 2) ^ 2 := Nat.mul_le_mul h1 h2
          _ = (x.sz + 2) ^ 6 := by ring
      have h4 : (x.sz + 2) ^ 6 + 1 ≤ (x.sz + 2) ^ 7 := by
        have hpos : 1 ≤ (x.sz + 2) ^ 6 := Nat.one_le_pow _ _ (by omega)
        rw [pow_succ]; nlinarith
      omega
    have hmul : 2 ^ x.L * (1 + (85 + 5 * (x.q + 1)) * (2 ^ x.q) ^ 2) ≤ (x.sz + 2) ^ 8 := by
      calc _ ≤ (x.sz + 2) * (x.sz + 2) ^ 7 := Nat.mul_le_mul (by omega) hcoef
        _ = (x.sz + 2) ^ 8 := by ring
    have h89 : 1 + (x.sz + 2) ^ 8 ≤ (x.sz + 2) ^ 9 := by
      have hpos : 1 ≤ (x.sz + 2) ^ 8 := Nat.one_le_pow _ _ (by omega)
      rw [pow_succ]; nlinarith
    omega
  have hqbl : (valOfNat x.q).bitLen ≤ x.sz + 2 := by
    have := nat_size_le_self_c6f x.q; simp [bitLen_valOfNat]; omega
  have hLbl : (valOfNat x.L).bitLen ≤ x.sz + 2 := by
    have := nat_size_le_self_c6f x.L; simp [bitLen_valOfNat]; omega
  have hsel : (selInputVal x.q x.L x.xs x.pub).bitLen =
      ((valOfNat x.q).bitLen + (valOfNat x.L).bitLen + 3) +
      ((valOfFinVec (valOfFDesc (Depth.kk x.q + 1)) (x.xs ∘ Prop21.bitsEquivFin x.L)).bitLen +
        (pubVal x.pub).bitLen + 3) + 3 := by
    unfold selInputVal; simp only [bitLen_valOfPair]
  have hkp' : (pubVal x.pub).bitLen ≤ polyBd (max kp 10) x.sz :=
    (hkp x).trans (Nat.pow_le_pow_right (by omega) (le_max_left kp 10))
  have hrest :
      ((valOfNat x.q).bitLen + (valOfNat x.L).bitLen + 3) +
      (valOfFinVec (valOfFDesc (Depth.kk x.q + 1)) (x.xs ∘ Prop21.bitsEquivFin x.L)).bitLen + 6 ≤
      polyBd 10 x.sz := by
    unfold polyBd
    have hN2 : 2 ≤ x.sz := two_le_selSz x
    have h19 : (x.sz + 2) ^ 9 ≤ (x.sz + 2) ^ 10 := Nat.pow_le_pow_right (by omega) (by decide)
    have h11 : x.sz + 2 ≤ (x.sz + 2) ^ 9 := by
      calc x.sz + 2 = (x.sz + 2) ^ 1 := (pow_one _).symm
        _ ≤ (x.sz + 2) ^ 9 := Nat.pow_le_pow_right (by omega) (by decide)
    have h4 : 4 ≤ x.sz + 2 := by omega
    have hpow : 4 * (x.sz + 2) ^ 9 ≤ (x.sz + 2) ^ 10 := by
      rw [pow_succ]; nlinarith
    have h9 : 9 ≤ (x.sz + 2) ^ 9 := by
      calc 9 ≤ 4 ^ 9 := by decide
        _ ≤ (x.sz + 2) ^ 9 := Nat.pow_le_pow_left h4 9
    omega
  have hrest' :
      ((valOfNat x.q).bitLen + (valOfNat x.L).bitLen + 3) +
      (valOfFinVec (valOfFDesc (Depth.kk x.q + 1)) (x.xs ∘ Prop21.bitsEquivFin x.L)).bitLen + 6 ≤
      polyBd (max kp 10) x.sz :=
    hrest.trans (Nat.pow_le_pow_right (by omega) (le_max_right kp 10))
  have hadd := polyBd_add_le (max kp 10) (max kp 10) x.sz
  simp only [max_self] at hadd
  omega

/-- Root `GenCtx` for the selection compiler (`size x = 2 ^ x.q + 2 ^ x.L`). -/
noncomputable def selCtx : GenCtx where
  X := SelInst
  size := SelInst.sz
  input x := selInputVal x.q x.L x.xs x.pub
  ge := two_le_selSz
  small := bitLen_selInputVal_small

/-- Computable input bundle carrying the pre-encoded `Val` fields alongside their specifications,
so `selCtxC : GenCtx.{0}` and `selCtxParamC : SelParam selCtxC` are 100% computable without
referencing `noncomputable selInputVal` in any computational field. -/
private structure SelInstC where
  inst : SelInst
  xsVal : Val
  hxsVal : xsVal = valOfFinVec (valOfFDesc (Depth.kk inst.q + 1)) (inst.xs ∘ Prop21.bitsEquivFin inst.L)
  inVal : Val
  hinVal : inVal = selInputVal inst.q inst.L inst.xs inst.pub

private def selCtxC : GenCtx.{0} where
  X := SelInstC
  size x := x.inst.sz
  input x := x.inVal
  ge x := two_le_selSz x.inst
  small := by
    obtain ⟨k, hk⟩ := bitLen_selInputVal_small
    exact ⟨k, fun x => by rw [x.hinVal]; exact hk x.inst⟩

/-- Polymorphic selection-input specification on an arbitrary `GenCtx`. -/
structure SelParam (Γ : GenCtx) where
  q : Γ.X → ℕ
  hq : ∀ x, 4095 ≤ q x
  L : Γ.X → ℕ
  xs : ∀ x, Bits (Fin (L x)) → Round.FDesc (polyWalshFamC (q x)) (Depth.kk (q x) + 1)
  pub : ∀ x, PublicLevelData (q x)
  hpub : ∀ x, (pub x).Valid (hq x)
  xsArr : Γ.X → Val
  hxsArr : ∀ x, xsArr x =
    valOfFinVec (valOfFDesc (Depth.kk (q x) + 1)) (xs x ∘ Prop21.bitsEquivFin (L x))
  hIn : ∀ x, Γ.input x =
    valOfPair (valOfPair (valOfNat (q x)) (valOfNat (L x))) (valOfPair (xsArr x) (pubVal (pub x)))
  hSz : ∀ x, 2 ^ q x + 2 ^ L x ≤ Γ.size x

/-- 100% computable `SelParam selCtxC` directly representing every valid `SelInst`. -/
private def selCtxParamC : SelParam selCtxC where
  q x := x.inst.q
  hq x := x.inst.hq
  L x := x.inst.L
  xs x := x.inst.xs
  pub x := x.inst.pub
  hpub x := x.inst.hpub
  xsArr x := x.xsVal
  hxsArr x := x.hxsVal
  hIn x := by change x.inVal = _; rw [x.hinVal, x.hxsVal]; rfl
  hSz _ := le_rfl

/-! ### Reusable `Small Γ` bounds on schedule parameters for any `P : SelParam Γ` -/

lemma small_selTwoPowQ {Γ : GenCtx} (P : SelParam Γ) : Small Γ (fun x => 2 ^ P.q x) :=
  Small.mono Small.size (fun x => le_trans (Nat.le_add_right _ _) (P.hSz x))

lemma small_selTwoPowL {Γ : GenCtx} (P : SelParam Γ) : Small Γ (fun x => 2 ^ P.L x) :=
  Small.mono Small.size (fun x => le_trans (Nat.le_add_left _ _) (P.hSz x))

lemma small_selQ {Γ : GenCtx} (P : SelParam Γ) : Small Γ P.q :=
  Small.mono (small_selTwoPowQ P) (fun x => le_of_lt Nat.lt_two_pow_self)

lemma small_selL {Γ : GenCtx} (P : SelParam Γ) : Small Γ P.L :=
  Small.mono (small_selTwoPowL P) (fun x => le_of_lt Nat.lt_two_pow_self)

lemma small_selKK {Γ : GenCtx} (P : SelParam Γ) : Small Γ (fun x => Depth.kk (P.q x)) :=
  Small.mono (small_selQ P) (fun x => by have := kk_succ_le (P.q x); omega)

lemma small_selKKSucc {Γ : GenCtx} (P : SelParam Γ) : Small Γ (fun x => Depth.kk (P.q x) + 1) :=
  Small.add (small_selKK P) (Small.const 1)

lemma small_selTwoPowLr {Γ : GenCtx} (P : SelParam Γ) : Small Γ (fun x => 2 ^ selLr (P.L x)) :=
  Small.of_le_mul 2 (small_selTwoPowL P) (fun x => by
    have h1 : selLr (P.L x) ≤ P.L x + 1 := by unfold selLr; omega
    calc 2 ^ selLr (P.L x) ≤ 2 ^ (P.L x + 1) := Nat.pow_le_pow_right (by norm_num) h1
      _ = 2 * 2 ^ P.L x := by rw [pow_succ'] )

lemma small_selTwoPowLc {Γ : GenCtx} (P : SelParam Γ) : Small Γ (fun x => 2 ^ selLc (P.L x)) :=
  Small.mono (small_selTwoPowL P) (fun x => Nat.pow_le_pow_right (by norm_num) (by unfold selLc; omega))

lemma small_selLr {Γ : GenCtx} (P : SelParam Γ) : Small Γ (fun x => selLr (P.L x)) :=
  Small.mono (small_selTwoPowLr P) (fun x => le_of_lt Nat.lt_two_pow_self)

lemma small_selLc {Γ : GenCtx} (P : SelParam Γ) : Small Γ (fun x => selLc (P.L x)) :=
  Small.mono (small_selTwoPowLc P) (fun x => le_of_lt Nat.lt_two_pow_self)

lemma small_selConcWorkC {Γ : GenCtx} (P : SelParam Γ) : Small Γ (fun x => concWorkC (P.q x)) :=
  Small.of_le_mul 200 (small_selTwoPowQ P) (fun x => by
    rw [concWorkC_eq (P.q x)]
    have h : (Round.concWork (P.q x) : ℝ) ≤ 200 * (2 : ℝ) ^ P.q x := Round.concWork_le (P.q x)
    exact_mod_cast h)

lemma small_selTW {Γ : GenCtx} (P : SelParam Γ) : Small Γ (fun x => Round.tW (P.q x)) :=
  Small.of_le_mul 2 (Small.add (small_selQ P) (Small.const 1)) (fun _ => le_rfl)

lemma wLevHC_le_const_twoPowQ :
    ∃ C : ℕ, ∀ (q : ℕ) (hq : 4095 ≤ q) (H : ℕ), 1 ≤ H → H ≤ Depth.kk q + 1 →
      wLevHC q H ≤ C * 2 ^ q := by
  refine ⟨Nat.ceil (Real.sqrt detScheduleBanks.C_A) + 1, fun q hq H hH1 hHk => ?_⟩
  have h1 := detScheduleBanks.wLevH_le hq hH1 hHk
  rw [← wLevHC_eq_wLevH hq H] at h1
  have hz : Depth.zexp q (Depth.kk q + 1 - H) ≤ q := Depth.zexp_le q _ hq
  have h2 : (2 : ℝ) ^ Depth.zexp q (Depth.kk q + 1 - H) ≤ (2 : ℝ) ^ q :=
    pow_le_pow_right₀ (by norm_num) hz
  have hC : Real.sqrt detScheduleBanks.C_A ≤ (Nat.ceil (Real.sqrt detScheduleBanks.C_A) : ℝ) + 1 := by
    linarith [Nat.le_ceil (Real.sqrt detScheduleBanks.C_A)]
  have hR : (wLevHC q H : ℝ) ≤ ((Nat.ceil (Real.sqrt detScheduleBanks.C_A) + 1) * 2 ^ q : ℕ) := by
    push_cast
    calc (wLevHC q H : ℝ)
        ≤ Real.sqrt detScheduleBanks.C_A * (2 : ℝ) ^ Depth.zexp q (Depth.kk q + 1 - H) := h1
      _ ≤ Real.sqrt detScheduleBanks.C_A * (2 : ℝ) ^ q :=
        mul_le_mul_of_nonneg_left h2 (Real.sqrt_nonneg _)
      _ ≤ ((Nat.ceil (Real.sqrt detScheduleBanks.C_A) : ℝ) + 1) * (2 : ℝ) ^ q :=
        mul_le_mul_of_nonneg_right hC (by positivity)
  exact_mod_cast hR

lemma nTrHC_le_twoPowQ {q : ℕ} (hq : 4095 ≤ q) {H : ℕ} (hH1 : 1 ≤ H) (hHk : H ≤ Depth.kk q + 1) :
    nTrHC q H ≤ 2 * 2 ^ q := by
  unfold nTrHC Prop21.nTrDepth
  split_ifs with h
  · have hu : Depth.uu q (Depth.kk q) ≤ q := uu_le_q_c6f hq _
    have hf : Depth.ff (Depth.uu q (Depth.kk q)) ≤ Depth.uu q (Depth.kk q) :=
      Depth.ff_le ((Depth.ratios hq).le (Depth.kk q) le_rfl)
    exact Nat.mul_le_mul_left 2 (Nat.pow_le_pow_right (by norm_num) (hf.trans hu))
  · have hj : Depth.kk q + 1 - H ≤ Depth.kk q := by omega
    have hu : Depth.uu q (Depth.kk q + 1 - H) ≤ q := uu_le_q_c6f hq _
    have hf : Depth.ff (Depth.uu q (Depth.kk q + 1 - H)) ≤ Depth.uu q (Depth.kk q + 1 - H) :=
      Depth.ff_le ((Depth.ratios hq).le _ hj)
    have hp := Nat.pow_le_pow_right (by norm_num : 1 ≤ 2) (hf.trans hu)
    omega

lemma twoPow_hcL_le_twoPowQ {q : ℕ} (hq : 4095 ≤ q) {h : ℕ} (hh : h < Depth.kk q + 1) :
    2 ^ Round.hcL q h ≤ 2 ^ q := by
  have h1 : Round.hcL q h ≤ Round.uB q h := by
    have := Round.hc_add_jc hq h
    unfold Round.uB
    omega
  have h2 : Round.uB q h ≤ q := uB_le_l hq hh
  exact Nat.pow_le_pow_right (by norm_num) (h1.trans h2)

lemma rSeedC_le_c6f {q : ℕ} (hq : 4095 ≤ q) {h : ℕ} (hh : h < Depth.kk q + 1) :
    rSeedC q h ≤ 4096 * (q + 1) ^ 4 := by
  rw [rSeedC_eq hq h]
  have h1 : (polyWalshFamC q).r h ≤ 4096 * (q + 1) ^ 3 :=
    polyWalshCoherentSeedFamC.r_le hq h hh
  have h2 : (q + 1) ^ 3 ≤ (q + 1) ^ 4 := Nat.pow_le_pow_right (by omega) (by decide)
  exact h1.trans (Nat.mul_le_mul_left 4096 h2)

lemma tSeedC_le_c6f {q : ℕ} (hq : 4095 ≤ q) {h : ℕ} (hh : h < Depth.kk q + 1) :
    tSeedC q h ≤ 4096 * (q + 1) ^ 4 :=
  polyWalshCoherentSeedFamC.tSeed_le hq h hh

lemma ww4Card_le_concWorkC {q : ℕ} (hq : 4095 ≤ q) :
    ∀ h ≤ Depth.kk q + 1, ww4Card (gridExpC q) (Round.hcL q) (Round.jcL q) h ≤ concWorkC q := by
  have hmono : ∀ a b, a ≤ b →
      ww4Card (gridExpC q) (Round.hcL q) (Round.jcL q) a ≤
        ww4Card (gridExpC q) (Round.hcL q) (Round.jcL q) b := by
    intro a b hab
    induction hab with
    | refl => exact le_rfl
    | @step m _ ih =>
        refine ih.trans ?_
        change ww4Card (gridExpC q) (Round.hcL q) (Round.jcL q) m ≤
          4 + (1 + ((Round.hcL q m + 1) +
            ((2 + (1 + ((Round.hcL q m + Round.jcL q m) +
              ww4Card (gridExpC q) (Round.hcL q) (Round.jcL q) m))) + 1)))
        omega
  intro h hh
  simpa [concWorkC, hq] using hmono h (Depth.kk q + 1) hh

lemma wnCardC_le_c6f {q : ℕ} (hq : 4095 ≤ q) {h : ℕ} (hh : h < Depth.kk q + 1) :
    wnCardC q h ≤ concWorkC q + 2 * q + 3 := by
  unfold wnCardC wnCard
  have h1 := ww4Card_le_concWorkC hq h (le_of_lt hh)
  have h2 : Round.hcL q h + Round.jcL q h = Round.uB q h := Round.hc_add_jc hq h
  have h3 : Round.uB q h ≤ q := uB_le_l hq hh
  omega

/-! ### Input-accessor generators (polymorphic, 100% computable) and shared `Gen` utilities -/

namespace Gen

/-- View `Γ.input x` as the structured selection input tuple. -/
def selInput {Γ : GenCtx} (P : SelParam Γ) :
    Gen Γ (fun x =>
      valOfPair (valOfPair (valOfNat (P.q x)) (valOfNat (P.L x)))
        (valOfPair (P.xsArr x) (pubVal (P.pub x)))) :=
  congr Gen.id P.hIn

/-- Extract `q` from the selection input. -/
def selQ {Γ : GenCtx} (P : SelParam Γ) : Gen Γ (fun x => valOfNat (P.q x)) :=
  congr (fst (fst (selInput P))) (fun _ => rfl)

/-- Extract `L` from the selection input. -/
def selL {Γ : GenCtx} (P : SelParam Γ) : Gen Γ (fun x => valOfNat (P.L x)) :=
  congr (snd (fst (selInput P))) (fun _ => rfl)

/-- Extract `Lr = (L + 1) / 2` from the selection input. -/
def selLrG {Γ : GenCtx} (P : SelParam Γ) : Gen Γ (fun x => valOfNat (selLr (P.L x))) :=
  divNat (addNat (selL P) (constNat 1)) (constNat 2)

/-- Extract `Lc = L / 2` from the selection input. -/
def selLcG {Γ : GenCtx} (P : SelParam Γ) : Gen Γ (fun x => valOfNat (selLc (P.L x))) :=
  divNat (selL P) (constNat 2)

/-- Extract the `2 ^ L`-element array of root descriptions `P.xsArr x`. -/
def selXsArr {Γ : GenCtx} (P : SelParam Γ) : Gen Γ P.xsArr :=
  congr (fst (snd (selInput P))) (fun _ => rfl)

/-- Extract `pubVal pub` from the selection input. -/
def selPub {Γ : GenCtx} (P : SelParam Γ) : Gen Γ (fun x => pubVal (P.pub x)) :=
  congr (snd (snd (selInput P))) (fun _ => rfl)

/-- Extract the `kk q + 1`-element array of `irredMasks` from `pubVal pub`. -/
def selIrredMasks {Γ : GenCtx} (P : SelParam Γ) : Gen Γ (fun x =>
    valOfFinVec (fun h : Fin (Depth.kk (P.q x) + 1) => valOfNat ((P.pub x).irredMasks h.1 h.2)) _root_.id) :=
  congr (fst (selPub P)) (fun _ => rfl)

/-- Extract the `kk q`-element array of `optBankVal (pub.banks j hj)` from `pubVal pub`. -/
def selBanks {Γ : GenCtx} (P : SelParam Γ) : Gen Γ (fun x =>
    valOfFinVec (fun j : Fin (Depth.kk (P.q x)) => optBankVal ((P.pub x).banks j.1 j.2)) _root_.id) :=
  congr (snd (selPub P)) (fun _ => rfl)

/-- Emit the contiguous wire-index vector `[base, base + 1, ..., base + len - 1]`. -/
def iotaRange {Γ : GenCtx} {base len : Γ.X → ℕ}
    (gBase : Gen Γ (fun x => valOfNat (base x)))
    (gLen : Gen Γ (fun x => valOfNat (len x)))
    (hLen : Small Γ len) :
    Gen Γ (fun x => valOfFinVec (fun i : Fin (len x) => valOfNat (base x + i.1)) _root_.id) :=
  congr
    (tabulate len (fun x i => valOfNat (base x + i.1)) gLen hLen
      (addNat (liftFin gBase) finIdx))
    (fun x => by rw [valOfFinVec_id_left, valOfFinVec_id_eq])

/-- Emit a strided arithmetic progression `[base, base + step, ..., base + (len - 1) * step]`. -/
def strideRange {Γ : GenCtx} {base step len : Γ.X → ℕ}
    (gBase : Gen Γ (fun x => valOfNat (base x)))
    (gStep : Gen Γ (fun x => valOfNat (step x)))
    (gLen : Gen Γ (fun x => valOfNat (len x)))
    (hLen : Small Γ len) :
    Gen Γ (fun x => valOfFinVec (fun i : Fin (len x) => valOfNat (base x + i.1 * step x)) _root_.id) :=
  congr
    (tabulate len (fun x i => valOfNat (base x + i.1 * step x)) gLen hLen
      (addNat (liftFin gBase) (mulNat finIdx (liftFin gStep))))
    (fun x => by rw [valOfFinVec_id_left, valOfFinVec_id_eq])

end Gen

/-! ### Reindexing and MSB-first `bitsEquivFin` split lemmas -/

lemma valOfZMod2Mat_reindex_finCongr {m n : ℕ} (h : m = n) (M : Matrix (Fin m) (Fin m) (ZMod 2)) :
    valOfZMod2Mat (Matrix.reindex (finCongr h) (finCongr h) M) = valOfZMod2Mat M := by
  subst h; rfl

lemma bitsEquivFin_append_val {a b : ℕ} (ia : Fin (2 ^ a)) (ib : Fin (2 ^ b)) :
    have hlt : ia.1 * 2 ^ b + ib.1 < 2 ^ (a + b) := by
      rw [pow_add]
      have h1 := Nat.mul_le_mul_right (2 ^ b) ia.2
      rw [Nat.succ_mul] at h1
      have := ib.2
      omega
    Prop21.bitsEquivFin (a + b) ⟨ia.1 * 2 ^ b + ib.1, hlt⟩ =
      Fin.append (Prop21.bitsEquivFin a ia) (Prop21.bitsEquivFin b ib) := by
  intro hlt
  funext k
  rw [Gen.bitsEquivFin_apply_eq_testBit]
  refine Fin.addCases (fun ka => ?_) (fun kb => ?_) k
  · simp only [Fin.append_left, Gen.bitsEquivFin_apply_eq_testBit, Fin.val_castAdd]
    have hexp : a + b - 1 - ka.1 = (a - 1 - ka.1) + b := by omega
    rw [hexp, Nat.testBit_add, Nat.add_comm (ia.1 * 2 ^ b) ib.1,
      Nat.add_mul_div_right _ _ (by positivity), Nat.div_eq_of_lt ib.2, Nat.zero_add]
  · simp only [Fin.append_right, Gen.bitsEquivFin_apply_eq_testBit, Fin.val_natAdd]
    have hexp : a + b - 1 - (a + kb.1) = b - 1 - kb.1 := by omega
    have hltb : b - 1 - kb.1 < b := by omega
    rw [hexp, show ia.1 * 2 ^ b + ib.1 = 2 ^ b * ia.1 + ib.1 by ring]
    rw [Nat.testBit_two_pow_mul_add, if_pos hltb]
    exact ib.2

lemma bitsEquivFin_snoc_val {a : ℕ} (ia : Fin (2 ^ a)) (b : Bool) :
    have hlt : ia.1 * 2 + b.toNat < 2 ^ (a + 1) := by
      rw [pow_succ]; cases b <;> simp <;> omega
    Prop21.bitsEquivFin (a + 1) ⟨ia.1 * 2 + b.toNat, hlt⟩ =
      Fin.snoc (Prop21.bitsEquivFin a ia) b := by
  intro hlt
  funext k
  rw [Gen.bitsEquivFin_apply_eq_testBit]
  refine Fin.lastCases ?_ (fun ka => ?_) k
  · simp only [Fin.snoc_last, Fin.val_last, Nat.add_sub_cancel, Nat.sub_self, Nat.testBit_zero]
    cases b <;> simp [Nat.mul_comm]
  · simp only [Fin.snoc_castSucc, Gen.bitsEquivFin_apply_eq_testBit, Fin.val_castSucc]
    have hexp : a + 1 - 1 - ka.1 = (a - 1 - ka.1) + 1 := by omega
    rw [hexp, Nat.testBit_succ]
    have hdiv : (ia.1 * 2 + b.toNat) / 2 = ia.1 := by
      cases b <;> simp <;> omega
    rw [hdiv]

end SelInstAndBounds

/-! ## Section 3: Pass 1a (Per-Level Bank Info) & Pass 0 (Wire Layout and `scrN` Table) -/

section Pass0AndBankInfo

/-! ### Pass 1a: Cached per-level `levelBankInfoVal` table (`j = 0 .. kk q - 1`) -/

/-- All `kk q` per-level bank info records `[levelBankInfoVal q hq pub 0 _, ...]`. -/
def allBankInfoVal (q : ℕ) (hq : 4095 ≤ q) (pub : PublicLevelData q) : Val :=
  valOfFinVec (fun j : Fin (Depth.kk q) => Gen.levelBankInfoVal q hq pub j.1 j.2) id

namespace Gen

/-- Emit `allBankInfoVal (P.q x) (P.hq x) (P.pub x)` by tabulating `emitLevelBankInfo` once per depth `j < kk q`. -/
def emitAllBankInfo {Γ : GenCtx} (P : SelParam Γ) :
    Gen Γ (fun x => allBankInfoVal (P.q x) (P.hq x) (P.pub x)) :=
  have hKK := small_selKK P
  have hQ := small_selQ P
  have h2Q := small_selTwoPowQ P
  let cJ := finArgCtx Γ (fun x => Depth.kk (P.q x)) hKK
  have hqJ : Small cJ (fun z => P.q z.x) := small_liftFin hKK hQ
  have hPowKJ : Small cJ (fun z => 2 ^ bankKC (P.q z.x) z.i) := by
    obtain ⟨Crb, hCrb⟩ := exists_bankRC_bound
    refine Small.mono (Small.of_le_mul (detScheduleBanks.C_anc * Crb)
      (Small.pow_const (small_liftFin hKK h2Q) 2) (fun _ => le_rfl)) fun z => ?_
    have h := (hCrb (P.q z.x) (P.hq z.x) z.i z.hi).2
    calc 2 ^ bankKC (P.q z.x) z.i ≤ detScheduleBanks.C_anc * (Crb * (2 ^ P.q z.x) ^ 2) := h
      _ = detScheduleBanks.C_anc * Crb * (2 ^ P.q z.x) ^ 2 := by ring
  have hRJ : Small cJ (fun z => bankRC (P.q z.x) z.i) := by
    obtain ⟨Crb, hCrb⟩ := exists_bankRC_bound
    exact Small.of_le_mul Crb (Small.pow_const (small_liftFin hKK h2Q) 2)
      (fun z => (hCrb (P.q z.x) (P.hq z.x) z.i z.hi).1)
  have hMJ : Small cJ (fun z => Prop21.Mgrp (P.q z.x) z.i) :=
    Small.of_le_mul 4 (Small.pow_const (small_liftFin hKK h2Q) 3)
      (fun z => mgrp_le_c6f (P.hq z.x) z.hi)
  have hHEvJ : Small cJ (fun z => Prop21.hEv (P.q z.x) z.i) :=
    Small.of_le_mul 4 (Small.pow_const (small_liftFin hKK h2Q) 3)
      (fun z => hEv_le_c6f (P.hq z.x) z.hi)
  let gOptBank : Gen cJ (fun z => optBankVal ((P.pub z.x).banks z.i z.hi)) :=
    congr (getFinVec (Γ := cJ) (liftFin (selBanks P)) finIdx (fun (z : cJ.X) => z.hi)) (fun _ => rfl)
  congr
    (tabulate (fun x => Depth.kk (P.q x))
      (fun x j => levelBankInfoVal (P.q x) (P.hq x) (P.pub x) j.1 j.2)
      (depthKK (selQ P)) hKK
      (emitLevelBankInfo (Γ := cJ) (fun z => P.hq z.x) hqJ (fun z => z.hi)
        (fun z => P.hpub z.x) (liftFin (selQ P)) finIdx gOptBank hPowKJ hRJ hMJ hHEvJ))
    (fun x => by unfold allBankInfoVal; rw [valOfFinVec_id_left, valOfFinVec_id_eq])

end Gen

/-! ### Depth-indexed input label width `linAt`, height-indexed `scrNFn`, and `wLevHC` table -/

/-- Accumulated inner label width `Lin` at depth `j ≤ kk q` (`Lin 0 = 0`). -/
def linAt (q : ℕ) : ℕ → ℕ
  | 0 => 0
  | j + 1 => linAt q j + 1 + Prop21.addrExp q (Depth.kk q - j)

lemma linAt_le {q : ℕ} (hq : 4095 ≤ q) :
    ∀ j ≤ Depth.kk q, linAt q j ≤ j + 2 * Depth.pre q j
  | 0, _ => by simp [linAt, Depth.pre_zero]
  | j + 1, hj => by
      have ih := linAt_le hq j (by omega)
      have haddr : Prop21.addrExp q (Depth.kk q - j) ≤ 2 * Depth.uu q j := by
        unfold Prop21.addrExp
        have h1 := Prop21.gExp_add_entry_eq_hc_jc hq (by omega : j ≤ Depth.kk q)
        have h2 := Prop21.gExp_add_entry hq (by omega : j ≤ Depth.kk q)
        omega
      have hu : Depth.uu q j = Depth.pre q (j + 1) - Depth.pre q j := by
        unfold Depth.uu; rw [if_pos (by omega)]
      have hmono : Depth.pre q j ≤ Depth.pre q (j + 1) := Depth.pre_mono q (Nat.le_succ j)
      simp only [linAt]
      omega

lemma twoPow_linAt_le {q : ℕ} (hq : 4095 ≤ q) {j : ℕ} (hj : j ≤ Depth.kk q) :
    2 ^ linAt q j ≤ (q + 1) * (2 ^ q) ^ 2 := by
  have h1 := linAt_le hq j hj
  have hpre : Depth.pre q j ≤ q := by
    have h2 : Depth.pre q j ≤ Depth.LL q := by
      rw [← Depth.pre_kk hq]; exact Depth.pre_mono q hj
    have h3 := Depth.LL_le q
    omega
  calc 2 ^ linAt q j ≤ 2 ^ (j + 2 * Depth.pre q j) := Nat.pow_le_pow_right (by norm_num) h1
    _ = 2 ^ j * (2 ^ Depth.pre q j) ^ 2 := by rw [pow_add, mul_comm 2, pow_mul]
    _ ≤ 2 ^ Depth.kk q * (2 ^ q) ^ 2 :=
        Nat.mul_le_mul (Nat.pow_le_pow_right (by norm_num) hj)
          (Nat.pow_le_pow_left (Nat.pow_le_pow_right (by norm_num) hpre) 2)
    _ ≤ (q + 1) * (2 ^ q) ^ 2 := Nat.mul_le_mul_right _ (Depth.two_pow_kk_le q)

/-- Pure `pub`-independent scratch-width function matching `(descLevel_upto ... (m + 1)).scrN`. -/
def scrNFn (q : ℕ) : ℕ → ℕ → ℕ → ℕ → ℕ
  | 0 => leafLevelScrNC q
  | m + 1 => packedLevelScrNC q (m + 1) (scrNFn q m)

lemma descLevel_upto_scrN (q : ℕ) (hq : 4095 ≤ q) (pub : PublicLevelData q) :
    ∀ (m : ℕ) (hm : m + 1 ≤ Depth.kk q + 1),
      (descLevel_upto q hq pub (m + 1) (by omega) hm).scrN = scrNFn q m
  | 0, _ => rfl
  | m + 1, hm => by
      change packedLevelScrNC q (m + 1)
        (descLevel_upto q hq pub (m + 1) (by omega) (by omega)).scrN =
        packedLevelScrNC q (m + 1) (scrNFn q m)
      rw [descLevel_upto_scrN q hq pub m (by omega)]

/-- Evaluated scratch width `scrN` at height `m + 1` (`0 ≤ m ≤ kk q`) for root label split `(Lr, Lc)`. -/
def scrNVal (q Lr Lc m : ℕ) : ℕ :=
  scrNFn q m Lr Lc (linAt q (Depth.kk q - m))

lemma scrNVal_zero (q Lr Lc : ℕ) :
    scrNVal q Lr Lc 0 = leafLevelScrNC q Lr Lc (linAt q (Depth.kk q)) := rfl

lemma scrNVal_succ (q Lr Lc : ℕ) {m : ℕ} (hm : m < Depth.kk q) :
    scrNVal q Lr Lc (m + 1) =
      nodeScrNC q (m + 1) Lr Lc (linAt q (Depth.kk q - (m + 1)))
        (packSupScrNC q (m + 1) Lr Lc (linAt q (Depth.kk q - (m + 1)) + 1) + scrNVal q Lr Lc m) := by
  have hsub : Depth.kk q - (Depth.kk q - (m + 1)) = m + 1 := by omega
  have hlin : linAt q (Depth.kk q - (m + 1)) + 1 + Prop21.addrExp q (m + 1) =
      linAt q (Depth.kk q - m) := by
    have heq : Depth.kk q - m = (Depth.kk q - (m + 1)) + 1 := by omega
    rw [heq, linAt, hsub]
  change nodeScrNC q (m + 1) Lr Lc (linAt q (Depth.kk q - (m + 1)))
      (packSupScrNC q (m + 1) Lr Lc (linAt q (Depth.kk q - (m + 1)) + 1) +
        scrNFn q m Lr Lc (linAt q (Depth.kk q - (m + 1)) + 1 + Prop21.addrExp q (m + 1))) = _
  rw [hlin]; rfl

lemma scrNVal_mono (q Lr Lc : ℕ) {m : ℕ} (hm : m < Depth.kk q) :
    scrNVal q Lr Lc m ≤ scrNVal q Lr Lc (m + 1) := by
  rw [scrNVal_succ q Lr Lc hm]
  unfold nodeScrNC
  exact le_trans (Nat.le_add_left _ _)
    (le_trans (Nat.le_add_left _ _)
      (le_trans (Nat.le_add_left _ _)
        (le_trans (Nat.le_add_left _ _)
          (le_trans (Nat.le_add_left _ _)
            (le_trans (Nat.le_add_left _ _)
              (le_trans (Nat.le_add_left _ _) (Nat.le_add_left _ _)))))))

lemma scrNVal_le_root (q Lr Lc : ℕ) :
    ∀ m ≤ Depth.kk q, scrNVal q Lr Lc m ≤ scrNVal q Lr Lc (Depth.kk q) := by
  intro m hm
  obtain ⟨d, hd⟩ : ∃ d, Depth.kk q - m = d := ⟨_, rfl⟩
  induction d generalizing m with
  | zero =>
      have hmq : m = Depth.kk q := by omega
      rw [hmq]
  | succ d ih =>
      exact (scrNVal_mono q Lr Lc (by omega)).trans (ih (m + 1) (by omega) (by omega))

lemma scrNVal_top_eq (q : ℕ) (hq : 4095 ≤ q) (L : ℕ) (pub : PublicLevelData q) :
    scrNVal q (selLr L) (selLc L) (Depth.kk q) =
      (descLevel_upto q hq pub (Depth.kk q + 1) (by omega) le_rfl).scrN (selLr L) (selLc L) 0 := by
  rw [descLevel_upto_scrN q hq pub (Depth.kk q) le_rfl]
  simp [scrNVal, linAt]

lemma exists_rootTmpNC_bound :
    ∃ C : ℕ, ∀ (q : ℕ) (hq : 4095 ≤ q) (L : ℕ)
      (xs : Bits (Fin L) → Round.FDesc (polyWalshFamC q) (Depth.kk q + 1))
      (pub : PublicLevelData q), pub.Valid hq →
      rootTmpNC q (selLr L) (selLc L) (scrNVal q (selLr L) (selLc L) (Depth.kk q)) ≤
        C * (2 ^ q + 2 ^ L) ^ 2 := by
  obtain ⟨C_sel, hC1, hspec⟩ := rootSelectDesc_spec
  refine ⟨Nat.ceil C_sel + 1, fun q hq L xs pub hpub => ?_⟩
  have hs := hspec q hq L xs pub hpub
  have hwid := hs.2.2.2.2.1
  have ht_eq : (rootSelectDesc q hq L xs pub).1 =
      rootTmpNC q (selLr L) (selLc L) (scrNVal q (selLr L) (selLc L) (Depth.kk q)) := by
    rw [rootSelectDesc_fst, scrNVal_top_eq q hq L pub]
  have ht_le_card : (rootSelectDesc q hq L xs pub).1 ≤
      Fintype.card ((Fin 2 ⊕ (Fin L ⊕ (Fin q ⊕ Fin (Round.concWork q)))) ⊕
        Fin (rootSelectDesc q hq L xs pub).1) := by
    simp only [Fintype.card_sum, Fintype.card_fin]; omega
  have hsqrt : Real.sqrt ((2 : ℝ) ^ L) ≤ (2 : ℝ) ^ L := by
    have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ L := one_le_pow₀ (by norm_num)
    exact (Real.sqrt_le_iff).2 ⟨by positivity, by nlinarith⟩
  have hN1 : (2 : ℝ) ^ q ≤ ((2 ^ q + 2 ^ L : ℕ) : ℝ) := by
    exact_mod_cast Nat.le_add_right (2 ^ q) (2 ^ L)
  have hN2 : (2 : ℝ) ^ L ≤ ((2 ^ q + 2 ^ L : ℕ) : ℝ) := by
    exact_mod_cast Nat.le_add_left (2 ^ L) (2 ^ q)
  have hC : C_sel ≤ (Nat.ceil C_sel : ℝ) + 1 := by linarith [Nat.le_ceil C_sel]
  have hR : ((rootSelectDesc q hq L xs pub).1 : ℝ) ≤
      (((Nat.ceil C_sel + 1) * (2 ^ q + 2 ^ L) ^ 2 : ℕ) : ℝ) := by
    push_cast
    calc ((rootSelectDesc q hq L xs pub).1 : ℝ)
        ≤ (Fintype.card ((Fin 2 ⊕ (Fin L ⊕ (Fin q ⊕ Fin (Round.concWork q)))) ⊕
            Fin (rootSelectDesc q hq L xs pub).1) : ℝ) := by exact_mod_cast ht_le_card
      _ ≤ C_sel * ((2 : ℝ) ^ q * Real.sqrt ((2 : ℝ) ^ L)) := hwid
      _ ≤ C_sel * ((2 : ℝ) ^ q * (2 : ℝ) ^ L) := by gcongr
      _ ≤ C_sel * (((2 : ℝ) ^ q + (2 : ℝ) ^ L) * ((2 : ℝ) ^ q + (2 : ℝ) ^ L)) := by
          have h1 : (2 : ℝ) ^ q ≤ (2 : ℝ) ^ q + (2 : ℝ) ^ L := by
            linarith [show (0 : ℝ) ≤ (2 : ℝ) ^ L by positivity]
          have h2 : (2 : ℝ) ^ L ≤ (2 : ℝ) ^ q + (2 : ℝ) ^ L := by
            linarith [show (0 : ℝ) ≤ (2 : ℝ) ^ q by positivity]
          gcongr
      _ = C_sel * ((2 : ℝ) ^ q + (2 : ℝ) ^ L) ^ 2 := by ring
      _ ≤ ((Nat.ceil C_sel : ℝ) + 1) * ((2 : ℝ) ^ q + (2 : ℝ) ^ L) ^ 2 := by gcongr
  rw [← ht_eq]
  exact_mod_cast hR

lemma small_rootTmpNC {Γ : GenCtx} (P : SelParam Γ) :
    Small Γ (fun x =>
      rootTmpNC (P.q x) (selLr (P.L x)) (selLc (P.L x))
        (scrNVal (P.q x) (selLr (P.L x)) (selLc (P.L x)) (Depth.kk (P.q x)))) := by
  obtain ⟨C, hC⟩ := exists_rootTmpNC_bound
  exact Small.of_le_mul C (Small.pow_const Small.size 2) (fun x =>
    (hC (P.q x) (P.hq x) (P.L x) (P.xs x) (P.pub x) (P.hpub x)).trans
      (Nat.mul_le_mul_left C (Nat.pow_le_pow_left (P.hSz x) 2)))

lemma small_scrRoot {Γ : GenCtx} (P : SelParam Γ) :
    Small Γ (fun x => scrNVal (P.q x) (selLr (P.L x)) (selLc (P.L x)) (Depth.kk (P.q x))) :=
  Small.mono (small_rootTmpNC P) (fun x => by
    unfold rootTmpNC; dsimp only
    exact le_trans (Nat.le_add_left _ _) (le_trans (Nat.le_add_left _ _) (Nat.le_add_left _ _)))

/-! ### Exact scalar-offset `LevWiresC` tower (`levWiresAt`, `LevLayout`, `levLayoutAt`) -/

/-- Ambient root wire type specialized to `scrNFn q (Depth.kk q) (selLr L) (selLc L) 0`. -/
abbrev SelRWC (q L : ℕ) : Type :=
  RootWireC q L (selLr L) (selLc L) (scrNFn q (Depth.kk q) (selLr L) (selLc L) 0)

/-- Linear wire index `selWireIdx ∘ rootWireMapC` on `SelRWC q L`. -/
def wRoot (q L : ℕ) : SelRWC q L → ℕ :=
  let scrR := scrNFn q (Depth.kk q) (selLr L) (selLc L) 0
  fun v => selWireIdx q L (rootTmpNC q (selLr L) (selLc L) scrR)
    (rootWireMapC q L (selLr L) (selLc L) scrR v)

lemma wRoot_injective (q L : ℕ) : Function.Injective (wRoot q L) :=
  (selWireIdx_injective _ _ _).comp (rootWireMapC_injective _ _ _ _ _)

/-- Recursive level wire placement `LevWiresC` at depth `j ≤ kk q` (height `kk q + 1 - j`),
matching `rootLevWiresC` at `j = 0` and `(packCallWiresOfNodeC ... 0 0).toChildLevC` at `j → j + 1`. -/
def levWiresAt (q : ℕ) (hq : 4095 ≤ q) (L : ℕ) :
    ∀ (j : ℕ) (_hj : j ≤ Depth.kk q),
      LevWiresC q (Depth.kk q + 1 - j) (selLr L) (selLc L) (linAt q j)
        (scrNFn q (Depth.kk q - j) (selLr L) (selLc L) (linAt q j)) (SelRWC q L)
  | 0, _ =>
      rootLevWiresC (q := q) (L := L)
        (scrRoot := scrNFn q (Depth.kk q) (selLr L) (selLc L) 0) hq
  | j + 1, hj =>
      let H := Depth.kk q - j
      have hH1 : 1 ≤ H := by omega
      have hH : H ≤ Depth.kk q := by omega
      have hprev := levWiresAt q hq L j (by omega)
      let e1 : Depth.kk q + 1 - j = H + 1 := by omega
      let eS : scrNFn q (Depth.kk q - j) (selLr L) (selLc L) (linAt q j) =
          packedLevelScrNC q H (scrNFn q (H - 1)) (selLr L) (selLc L) (linAt q j) := by
        have hHpos : H = (H - 1) + 1 := by omega
        conv_lhs => rw [show Depth.kk q - j = (H - 1) + 1 from hHpos]
        simp [scrNFn, ← hHpos]
      let hprev' : LevWiresC q (H + 1) (selLr L) (selLc L) (linAt q j)
          (packedLevelScrNC q H (scrNFn q (H - 1)) (selLr L) (selLc L) (linAt q j)) (SelRWC q L) :=
        e1 ▸ eS ▸ hprev
      let NW := packNodeWiresOfLevC hq hH1 hH (scrNFn q (H - 1)) hprev'
      let Wch : LevWiresC q H (selLr L) (selLc L) (linAt q (j + 1))
          (scrNFn q (H - 1) (selLr L) (selLc L) (linAt q (j + 1))) (SelRWC q L) :=
        (packCallWiresOfNodeC (scrNFn q (H - 1)) NW 0 0).toChildLevC
      let e3 : H = Depth.kk q + 1 - (j + 1) := by omega
      let e4 : scrNFn q (H - 1) (selLr L) (selLc L) (linAt q (j + 1)) =
          scrNFn q (Depth.kk q - (j + 1)) (selLr L) (selLc L) (linAt q (j + 1)) :=
        congrArg (fun k => scrNFn q k (selLr L) (selLc L) (linAt q (j + 1))) (by omega)
      e3 ▸ e4 ▸ Wch

/-- Compact 7-scalar + `labIn` array wire-offset layout for `LevWiresC` at depth `j`. -/
structure LevLayout where
  targWBase : ℕ
  targDBase : ℕ
  gInBase   : ℕ
  adj       : ℕ
  en        : ℕ
  resBase   : ℕ
  scrBase   : ℕ
  labIn     : List ℕ

/-- Concrete `Val` encoding of `LevLayout` as an 8-element array. -/
def levLayoutVal (ly : LevLayout) : Val :=
  Val.arr
    [valOfNat ly.targWBase, valOfNat ly.targDBase, valOfNat ly.gInBase,
     valOfNat ly.adj, valOfNat ly.en, valOfNat ly.resBase, valOfNat ly.scrBase,
     valOfList valOfNat ly.labIn]

/-- Pure computable scalar offset layout at depth `0` (`rootLevWiresC`). -/
def levLayoutZero (q L : ℕ) : LevLayout :=
  let Lr0 := selLr L
  let Lc0 := selLc L
  let w0 := wLevHC q (Depth.kk q + 1)
  let nTr0 := nTrHC q (Depth.kk q + 1)
  let base0 := 2 + L + q + concWorkC q
  let resB := base0 + (3 + (2 ^ Lr0 + 2 ^ Lc0)) + (2 ^ Lr0 * w0 + 2 ^ Lc0 * w0)
  { targWBase := 2 + L + q
    targDBase := 2 + L
    gInBase   := base0 + 3
    adj       := base0
    en        := base0 + 1
    resBase   := resB
    scrBase   := resB + nTr0 * (3 * (w0 + w0))
    labIn     := [] }

/-- Pure computable scalar offset transition from depth `j` to `j + 1` (`H = kk q - j`). -/
def levLayoutStep (q L j : ℕ) (ly : LevLayout) : LevLayout :=
  let H := Depth.kk q - j
  let Lr0 := selLr L
  let Lc0 := selLc L
  let Lin := linAt q j
  let hc := Round.hcL q H
  let jc := Round.jcL q H
  let nW := wnCardC q H
  let qS := Prop21.qSz q j
  let nTr := nTrHC q H
  let w := wLevHC q H
  let Rb := bankRC q j
  let k := bankKC q j
  let M := Prop21.Mgrp q j
  let colAncBase := ly.scrBase + (2 ^ Lr0 * 2 ^ (Lin + 1)) +
    (3 + (2 + (((2 + (rSeedC q H + tSeedC q H)) + (2 ^ Lc0 + (2 ^ Lc0 * rSeedC q H + 1))) +
      (1 + tsAncNC hc nW))))
  let callScrBase := ly.scrBase + nodeScrNC q H Lr0 Lc0 Lin 0
  let pRange := (List.range (hc + jc)).map (fun i => ly.targDBase + i)
  let rRange := (List.range jc).map (fun j => ly.targWBase + 9 + 2 * hc + j)
  { targWBase := ly.targWBase + 9 + 2 * hc + jc
    targDBase := ly.targDBase + (hc + jc)
    gInBase   := callScrBase + regNLNC qS nTr w + M +
                   packBankScrNC q j w Rb (Bank.BatchW.ancN k Rb) +
                   packCorrScrNC Lc0 (Rb * w + Rb * w)
    adj       := colAncBase + 34 + 3 * hc
    en        := colAncBase + 35 + 3 * hc
    resBase   := callScrBase + (qS * qS + (qS + (qS + (qS * qS + qS * qS))))
    scrBase   := callScrBase + packSupScrNC q H Lr0 Lc0 (Lin + 1)
    labIn     := ly.labIn ++ [ly.adj] ++ pRange ++ rRange }

/-- Pure computable scalar offset layout at depth `j` (`0 ≤ j ≤ kk q`). -/
def levLayoutAt (q L : ℕ) : ℕ → LevLayout
  | 0 => levLayoutZero q L
  | j + 1 => levLayoutStep q L j (levLayoutAt q L j)

lemma length_levLayoutAt_labIn (q L : ℕ) :
    ∀ j, (levLayoutAt q L j).labIn.length = linAt q j
  | 0 => rfl
  | j + 1 => by
      simp only [levLayoutAt, levLayoutStep, linAt, Prop21.addrExp,
        List.length_append, List.length_singleton, List.length_map, List.length_range,
        length_levLayoutAt_labIn q L j]
      omega

/-- Exact specification invariant relating `levLayoutAt q L j` to `wRoot q L ∘ (levWiresAt q hq L j hj).e`. -/
structure LayoutMatches (q : ℕ) (hq : 4095 ≤ q) (L : ℕ) (j : ℕ) (hj : j ≤ Depth.kk q)
    (ly : LevLayout) : Prop where
  hlen : ly.labIn.length = linAt q j
  labR : ∀ i : Fin (selLr L), wRoot q L ((levWiresAt q hq L j hj).labR i) = 2 + i.1
  labC : ∀ i : Fin (selLc L), wRoot q L ((levWiresAt q hq L j hj).labC i) = 2 + selLr L + i.1
  labIn : ∀ k : Fin (linAt q j),
    wRoot q L ((levWiresAt q hq L j hj).labIn k) = ly.labIn[k.1]'(hlen.symm ▸ k.2)
  gIn : ∀ p : Bits (Fin (selLr L)) × Bits (Fin (linAt q j)),
    wRoot q L ((levWiresAt q hq L j hj).gIn p) =
      ly.gInBase + ((Prop21.eIn (selLr L) (linAt q j)).symm p).1
  adj : wRoot q L (levWiresAt q hq L j hj).adj = ly.adj
  en : wRoot q L (levWiresAt q hq L j hj).en = ly.en
  targW : ∀ w : WW4C q (Depth.kk q + 1 - j),
    wRoot q L ((levWiresAt q hq L j hj).targ (.inl w)) =
      ly.targWBase + (eWW4 (gridExpC q) (Round.hcL q) (Round.jcL q) (Depth.kk q + 1 - j) w).1
  targD : ∀ d : Prog.DW (Depth.bexp q) (Round.hcL q) (Round.jcL q) (Depth.kk q + 1 - j),
    wRoot q L ((levWiresAt q hq L j hj).targ (.inr d)) =
      ly.targDBase + ((eDC hq (Depth.kk q + 1 - j) (by omega)).symm d).1
  res : ∀ (i : Fin (nTrHC q (Depth.kk q + 1 - j))) (d : Fin 3)
      (β : Fin (wLevHC q (Depth.kk q + 1 - j) + wLevHC q (Depth.kk q + 1 - j))),
    wRoot q L ((levWiresAt q hq L j hj).res i d β) =
      ly.resBase +
        (3 * (wLevHC q (Depth.kk q + 1 - j) + wLevHC q (Depth.kk q + 1 - j)) * i.1 +
          ((wLevHC q (Depth.kk q + 1 - j) + wLevHC q (Depth.kk q + 1 - j)) * d.1 + β.1))
  scr : ∀ s : Fin (scrNFn q (Depth.kk q - j) (selLr L) (selLc L) (linAt q j)),
    wRoot q L ((levWiresAt q hq L j hj).scr s) = ly.scrBase + s.1

/-! ### Helper index-arithmetic lemmas for `eWW4`, `eDC`, `eNodeScrC`, `ePackSupScrC`, `eRegNLC` -/

private lemma eWW4_succ_sel_val {m : ℕ} {hc jc : ℕ → ℕ} (k : ℕ) (s : Fin 4) :
    (eWW4 m hc jc (k + 1) (.inl s)).1 = s.1 := rfl

private lemma eWW4_succ_flag4_val {m : ℕ} {hc jc : ℕ → ℕ} (k : ℕ) :
    (eWW4 m hc jc (k + 1) (.inr (.inl ()))).1 = 4 := rfl

private lemma eWW4_succ_ts_val {m : ℕ} {hc jc : ℕ → ℕ} (k : ℕ) (i : Fin (hc k + 1)) :
    (eWW4 m hc jc (k + 1) (.inr (.inr (.inl i)))).1 = 5 + i.1 := by
  change 4 + (1 + i.1) = 5 + i.1; omega

private lemma eWW4_succ_sig_val {m : ℕ} {hc jc : ℕ → ℕ} (k : ℕ)
    (i : Fin (wnCard (hc k) (jc k) (ww4Card m hc jc k))) :
    (eWW4 m hc jc (k + 1) (.inr (.inr (.inr (.inl
      (eWNComp (hc k) (jc k) (ww4Card m hc jc k) (eWW4 m hc jc k) i)))))).1 =
      5 + (hc k + 1) + i.1 := by
  let e1 : Prog.WN (hc k) (jc k) (Round.WW4 m hc jc k) ≃
      Fin (wnCard (hc k) (jc k) (ww4Card m hc jc k)) :=
    (Equiv.sumCongr (Equiv.refl (Fin 2))
      ((Equiv.sumCongr unitEquivFinOne
        ((Equiv.sumCongr finSumFinEquiv (eWW4 m hc jc k)).trans finSumFinEquiv)).trans
        finSumFinEquiv)).trans finSumFinEquiv
  have h1 : ∀ w, e1 w = (eWNComp (hc k) (jc k) (ww4Card m hc jc k) (eWW4 m hc jc k)).symm w := by
    rintro (c | (⟨⟩ | (f | cw))) <;> apply Fin.ext <;> rfl
  have hval : (eWW4 m hc jc (k + 1) (.inr (.inr (.inr (.inl
      (eWNComp (hc k) (jc k) (ww4Card m hc jc k) (eWW4 m hc jc k) i)))))).1 =
      4 + (1 + ((hc k + 1) + (e1 (eWNComp (hc k) (jc k) (ww4Card m hc jc k) (eWW4 m hc jc k) i)).1)) := rfl
  rw [hval, h1, Equiv.symm_apply_apply]
  omega

private lemma eWW4_succ_p_inl_val {m : ℕ} {hc jc : ℕ → ℕ} (k : ℕ) (i : Fin (hc k)) :
    (eWW4 m hc jc (k + 1) (.inr (.inr (.inr (.inl (.inr (.inr (.inl (.inl i))))))))).1 =
      9 + hc k + i.1 := by
  change 4 + (1 + ((hc k + 1) + (2 + (1 + i.1)))) = 9 + hc k + i.1; omega

private lemma eWW4_succ_p_inr_val {m : ℕ} {hc jc : ℕ → ℕ} (k : ℕ) (j : Fin (jc k)) :
    (eWW4 m hc jc (k + 1) (.inr (.inr (.inr (.inl (.inr (.inr (.inl (.inr j))))))))).1 =
      9 + 2 * hc k + j.1 := by
  change 4 + (1 + ((hc k + 1) + (2 + (1 + (hc k + j.1))))) = 9 + 2 * hc k + j.1; omega

private lemma eWW4_succ_cw_val {m : ℕ} {hc jc : ℕ → ℕ} (k : ℕ) (w : Round.WW4 m hc jc k) :
    (eWW4 m hc jc (k + 1) (.inr (.inr (.inr (.inl (.inr (.inr (.inr w)))))))).1 =
      9 + 2 * hc k + jc k + (eWW4 m hc jc k w).1 := by
  change 4 + (1 + ((hc k + 1) + (2 + (1 + ((hc k + jc k) + (eWW4 m hc jc k w).1))))) =
    9 + 2 * hc k + jc k + (eWW4 m hc jc k w).1
  omega

private lemma eWW4_succ_grade_val {m : ℕ} {hc jc : ℕ → ℕ} (k : ℕ) :
    (eWW4 m hc jc (k + 1) (.inr (.inr (.inr (.inr ()))))).1 =
      5 + (hc k + 1) + wnCard (hc k) (jc k) (ww4Card m hc jc k) := by
  change 4 + (1 + ((hc k + 1) + (wnCard (hc k) (jc k) (ww4Card m hc jc k) + 0))) = _
  omega

private lemma eDC_symm_succ_inl_inl_val {q : ℕ} (hq : 4095 ≤ q) {h : ℕ} (hh : h + 1 ≤ Depth.kk q + 1)
    (i : Fin (Round.hcL q h)) :
    ((eDC hq (h + 1) hh).symm (.inl (.inl i))).1 = i.1 := by
  simp [eDC, eUC]

private lemma eDC_symm_succ_inl_inr_val {q : ℕ} (hq : 4095 ≤ q) {h : ℕ} (hh : h + 1 ≤ Depth.kk q + 1)
    (j : Fin (Round.jcL q h)) :
    ((eDC hq (h + 1) hh).symm (.inl (.inr j))).1 = Round.hcL q h + j.1 := by
  simp [eDC, eUC]

private lemma eDC_symm_succ_inr_val {q : ℕ} (hq : 4095 ≤ q) {h : ℕ} (hh : h + 1 ≤ Depth.kk q + 1)
    (d : Prog.DW (Depth.bexp q) (Round.hcL q) (Round.jcL q) h) :
    ((eDC hq (h + 1) hh).symm (.inr d)).1 =
      (Round.hcL q h + Round.jcL q h) + ((eDC hq h (by omega)).symm d).1 := by
  have huc : Round.uB q h = Round.hcL q h + Round.jcL q h := (Round.hc_add_jc hq h).symm
  change Round.uB q h + ((eDC hq h (by omega)).symm d).1 = _
  rw [huc]

private lemma eNodeScrC_colAnc_val (q h Lr Lc Lin scrCall : ℕ)
    (a : ColAncDomC (wnCardC q h) (Prop21.ColAnc (Round.hcL q h))) :
    (eNodeScrC q h Lr Lc Lin scrCall
      (.inr (.inr (.inr (.inr (.inr (.inr (.inl a)))))))).1 =
      (2 ^ Lr * 2 ^ (Lin + 1)) +
      (3 + (2 + (((2 + (rSeedC q h + tSeedC q h)) + (2 ^ Lc + (2 ^ Lc * rSeedC q h + 1))) +
        (1 + tsAncNC (Round.hcL q h) (wnCardC q h))))) +
      (eColAncDomC (Round.hcL q h) (wnCardC q h) a).1 := by
  change 2 ^ Lr * 2 ^ (Lin + 1) + (3 + (2 +
    (((2 + (rSeedC q h + tSeedC q h)) + (2 ^ Lc + (2 ^ Lc * rSeedC q h + 1))) +
      (1 + (tsAncNC (Round.hcL q h) (wnCardC q h) +
        (eColAncDomC (Round.hcL q h) (wnCardC q h) a).1))))) = _
  omega

private lemma eColAncDomC_chMd_val (h nW : ℕ) (i : Fin 2) :
    (eColAncDomC h nW (.inr (.inr (.inl i)))).1 = 34 + 3 * h + i.1 := by
  change (6 + 23) + ((1 + colAncNC h) + i.1) = 34 + 3 * h + i.1
  unfold colAncNC; omega

private lemma eRegNLC_yW_val (qS H w : ℕ) (c : Fin H) (d : Fin 3) (β : Fin (w + w)) :
    (eRegNLC qS H w (.inr (.inr (.inr (.inr (.inr (.inl (c, d, β)))))))).1 =
      (qS * qS + (qS + (qS + (qS * qS + qS * qS)))) +
        (3 * (w + w) * c.1 + ((w + w) * d.1 + β.1)) := by
  change qS * qS + (qS + (qS + (qS * qS + (qS * qS +
    (prodEquivC (Equiv.refl (Fin H))
      (prodEquivC (Equiv.refl (Fin 3)) (Equiv.refl (Fin (w + w)))) (c, d, β)).val)))) = _
  simp only [prodEquivC_val, Equiv.refl_apply]
  ring

private lemma ePackSupScrC_gChild_val (q H Lr Lc LinP : ℕ)
    (p : Bits (Fin Lr) × Bits (Fin (LinP + Prop21.addrExp q H))) :
    (ePackSupScrC q H Lr Lc LinP (.inr (.inr (.inr (.inr (.inl p)))))).1 =
      regNLNC (Prop21.qSz q (Depth.kk q - H)) (nTrHC q H) (wLevHC q H) +
      Prop21.Mgrp q (Depth.kk q - H) +
      packBankScrNC q (Depth.kk q - H) (wLevHC q H) (bankRC q (Depth.kk q - H))
        (Bank.BatchW.ancN (bankKC q (Depth.kk q - H)) (bankRC q (Depth.kk q - H))) +
      packCorrScrNC Lc (bankRC q (Depth.kk q - H) * wLevHC q H +
        bankRC q (Depth.kk q - H) * wLevHC q H) +
      ((Prop21.eIn Lr (LinP + Prop21.addrExp q H)).symm p).1 := by
  change regNLNC (Prop21.qSz q (Depth.kk q - H)) (nTrHC q H) (wLevHC q H) +
    (Prop21.Mgrp q (Depth.kk q - H) +
      (packBankScrNC q (Depth.kk q - H) (wLevHC q H) (bankRC q (Depth.kk q - H))
        (Bank.BatchW.ancN (bankKC q (Depth.kk q - H)) (bankRC q (Depth.kk q - H))) +
        (packCorrScrNC Lc (bankRC q (Depth.kk q - H) * wLevHC q H +
          bankRC q (Depth.kk q - H) * wLevHC q H) +
          ((Prop21.eIn Lr (LinP + Prop21.addrExp q H)).symm p).1))) = _
  omega

private lemma toChildLevC_labIn_eq {q H : ℕ} {chScrN : ℕ → ℕ → ℕ → ℕ} {Lr Lc Lin : ℕ} {ι : Type}
    (P : PackCallWiresC q H chScrN Lr Lc Lin ι) (k : Fin (Lin + 1 + Prop21.addrExp q H)) :
    P.toChildLevC.labIn k =
      P.e (Fin.addCases
        (fun k1 => Fin.lastCases (.inl (.inr (.inr (.inr ()))))
          (fun k' => .inl (.inr (.inr (.inl k')))) k1)
        (fun k2 => .inr (.inr (.inl ((Prop21.eAddrFin q H).symm k2)))) k) := rfl

private lemma length_levLayoutStep_labIn (q L j : ℕ) (ly : LevLayout) :
    (levLayoutStep q L j ly).labIn.length = ly.labIn.length + 1 + Prop21.addrExp q (Depth.kk q - j) := by
  simp only [levLayoutStep, List.length_append, List.length_singleton, List.length_map,
    List.length_range, Prop21.addrExp]
  omega

private lemma levLayoutStep_labIn_old (q L j : ℕ) (ly : LevLayout) {i : ℕ}
    (hi : i < ly.labIn.length) (h2 : i < (levLayoutStep q L j ly).labIn.length) :
    (levLayoutStep q L j ly).labIn[i]'h2 = ly.labIn[i]'hi := by
  simp only [levLayoutStep, List.append_assoc, List.getElem_append_left hi]

private lemma levLayoutStep_labIn_adj (q L j : ℕ) (ly : LevLayout)
    (h2 : ly.labIn.length < (levLayoutStep q L j ly).labIn.length) :
    (levLayoutStep q L j ly).labIn[ly.labIn.length]'h2 = ly.adj := by
  simp only [levLayoutStep, List.append_assoc, List.getElem_append_right le_rfl, Nat.sub_self,
    List.cons_append, List.nil_append, List.getElem_cons_zero]

private lemma levLayoutStep_labIn_p (q L j : ℕ) (ly : LevLayout) {k : ℕ}
    (hk : k < Round.hcL q (Depth.kk q - j) + Round.jcL q (Depth.kk q - j))
    (h2 : ly.labIn.length + 1 + k < (levLayoutStep q L j ly).labIn.length) :
    (levLayoutStep q L j ly).labIn[ly.labIn.length + 1 + k]'h2 =
      ly.targDBase + k := by
  have hge1 : ly.labIn.length ≤ ly.labIn.length + 1 + k := by omega
  simp only [levLayoutStep, List.append_assoc, List.getElem_append_right hge1]
  have hsub1 : ly.labIn.length + 1 + k - ly.labIn.length = k + 1 := by omega
  simp only [hsub1, List.cons_append, List.nil_append, List.getElem_cons_succ]
  rw [List.getElem_append_left (by simp [hk])]
  simp

private lemma levLayoutStep_labIn_r (q L j : ℕ) (ly : LevLayout) {k : ℕ}
    (hk : k < Round.jcL q (Depth.kk q - j))
    (h2 : ly.labIn.length + 1 + (Round.hcL q (Depth.kk q - j) + Round.jcL q (Depth.kk q - j) + k) <
      (levLayoutStep q L j ly).labIn.length) :
    (levLayoutStep q L j ly).labIn[ly.labIn.length + 1 +
        (Round.hcL q (Depth.kk q - j) + Round.jcL q (Depth.kk q - j) + k)]'h2 =
      ly.targWBase + 9 + 2 * Round.hcL q (Depth.kk q - j) + k := by
  have hge1 : ly.labIn.length ≤
      ly.labIn.length + 1 + (Round.hcL q (Depth.kk q - j) + Round.jcL q (Depth.kk q - j) + k) := by omega
  simp only [levLayoutStep, List.append_assoc, List.getElem_append_right hge1]
  have hsub1 : ly.labIn.length + 1 +
      (Round.hcL q (Depth.kk q - j) + Round.jcL q (Depth.kk q - j) + k) - ly.labIn.length =
      (Round.hcL q (Depth.kk q - j) + Round.jcL q (Depth.kk q - j) + k) + 1 := by omega
  simp only [hsub1, List.cons_append, List.nil_append, List.getElem_cons_succ]
  rw [List.getElem_append_right (by simp)]
  simp

/-- **Main Pass 0 correctness theorem**: `levLayoutAt q L j` matches `wRoot q L ∘ (levWiresAt q hq L j hj).e`
for every depth `0 ≤ j ≤ kk q`. -/
theorem levLayoutAt_matches (q : ℕ) (hq : 4095 ≤ q) (L : ℕ) :
    ∀ (j : ℕ) (hj : j ≤ Depth.kk q), LayoutMatches q hq L j hj (levLayoutAt q L j)
  | 0, hj => by
      let sr := scrNFn q (Depth.kk q) (selLr L) (selLc L) 0
      refine
        { hlen := rfl
          labR := fun i => selWireIdx_rwLabRC (q := q) (L := L) (scrRoot := sr) i
          labC := fun i => selWireIdx_rwLabCC (q := q) (L := L) (scrRoot := sr) i
          labIn := fun k => k.elim0
          gIn := fun p => by
            have h0 : ((Prop21.eIn (selLr L) (linAt q 0)).symm p).1 =
                ((Prop21.bitsEquivFin (selLr L)).symm p.1).1 := by
              change ((finProdFinEquiv
                ((Prop21.bitsEquivFin (selLr L)).symm p.1,
                 (Prop21.bitsEquivFin 0).symm p.2))).1 = _
              have hb : ((Prop21.bitsEquivFin 0).symm p.2).1 = 0 := by omega
              simp [finProdFinEquiv, hb]
            rw [h0]
            exact selWireIdx_rwErC (q := q) (L := L) (scrRoot := sr) p.1
          adj := selWireIdx_rwAdjC (q := q) (L := L) (scrRoot := sr)
          en := selWireIdx_rwEnC (q := q) (L := L) (scrRoot := sr)
          targW := fun w => by
            have h := selWireIdx_rwTargC_work (L := L) (scrRoot := sr) hq w
            simpa [levLayoutAt, levLayoutZero, levWiresAt, rootLevWiresC, LevWiresC.targ, wRoot,
              eWorkC', finCongr_apply] using h
          targD := fun d => by
            have h := selWireIdx_rwTargC_data (L := L) (scrRoot := sr) hq d
            simpa [levLayoutAt, levLayoutZero, levWiresAt, rootLevWiresC, LevWiresC.targ, wRoot,
              eDataC, finCongr_apply] using h
          res := fun i d β => selWireIdx_rwResC (q := q) (L := L) (scrRoot := sr) i d β
          scr := fun s => by
            have h := selWireIdx_rwLevScrC (q := q) (L := L) (scrRoot := sr) s
            simpa [levLayoutAt, levLayoutZero, levWiresAt, rootLevWiresC, LevWiresC.scr, wRoot] using h }
  | j + 1, hj => by
      have ih := levLayoutAt_matches q hq L j (by omega)
      let H := Depth.kk q - j
      have hH1 : 1 ≤ H := by omega
      have hH : H ≤ Depth.kk q := by omega
      have hHsucc : Depth.kk q + 1 - j = H + 1 := by omega
      have hHcur : Depth.kk q + 1 - (j + 1) = H := by omega
      have hHsub : Depth.kk q - (j + 1) = H - 1 := by omega
      have hly'_len : (levLayoutStep q L j (levLayoutAt q L j)).labIn.length = linAt q (j + 1) := by
        rw [length_levLayoutStep_labIn, ih.hlen]; rfl
      -- Core step on the first lookup with no transports: pure definitional unfolding.
      have hcore :
          ∀ (W0 : LevWiresC q (H + 1) (selLr L) (selLc L) (linAt q j)
              (packedLevelScrNC q H (scrNFn q (H - 1)) (selLr L) (selLc L) (linAt q j)) (SelRWC q L)),
            (∀ i, wRoot q L (W0.labR i) = 2 + i.1) →
            (∀ i, wRoot q L (W0.labC i) = 2 + selLr L + i.1) →
            (∀ k : Fin (linAt q j), wRoot q L (W0.labIn k) = (levLayoutAt q L j).labIn[k.1]'(ih.hlen.symm ▸ k.2)) →
            (wRoot q L W0.adj = (levLayoutAt q L j).adj) →
            (∀ w : WW4C q (H + 1), wRoot q L (W0.targ (.inl w)) =
              (levLayoutAt q L j).targWBase + (eWW4 (gridExpC q) (Round.hcL q) (Round.jcL q) (H + 1) w).1) →
            (∀ (hH1le : H + 1 ≤ Depth.kk q + 1) (d : Prog.DW (Depth.bexp q) (Round.hcL q) (Round.jcL q) (H + 1)),
              wRoot q L (W0.targ (.inr d)) =
                (levLayoutAt q L j).targDBase + ((eDC hq (H + 1) hH1le).symm d).1) →
            (∀ s, wRoot q L (W0.scr s) = (levLayoutAt q L j).scrBase + s.1) →
            let Wch := (packCallWiresOfNodeC (scrNFn q (H - 1))
              (packNodeWiresOfLevC hq hH1 hH (scrNFn q (H - 1)) W0) 0 0).toChildLevC
            let ly' := levLayoutStep q L j (levLayoutAt q L j)
            (∀ i, wRoot q L (Wch.labR i) = 2 + i.1) ∧
            (∀ i, wRoot q L (Wch.labC i) = 2 + selLr L + i.1) ∧
            (∀ k : Fin (linAt q (j + 1)),
              wRoot q L (Wch.labIn k) = ly'.labIn[k.1]'(hly'_len.symm ▸ k.2)) ∧
            (∀ p, wRoot q L (Wch.gIn p) =
              ly'.gInBase + ((Prop21.eIn (selLr L) (linAt q (j + 1))).symm p).1) ∧
            (wRoot q L Wch.adj = ly'.adj) ∧
            (wRoot q L Wch.en = ly'.en) ∧
            (∀ w : WW4C q H, wRoot q L (Wch.targ (.inl w)) =
              ly'.targWBase + (eWW4 (gridExpC q) (Round.hcL q) (Round.jcL q) H w).1) ∧
            (∀ d : Prog.DW (Depth.bexp q) (Round.hcL q) (Round.jcL q) H,
              wRoot q L (Wch.targ (.inr d)) =
                ly'.targDBase + ((eDC hq H (by omega)).symm d).1) ∧
            (∀ (i : Fin (nTrHC q H)) (d : Fin 3) (β : Fin (wLevHC q H + wLevHC q H)),
              wRoot q L (Wch.res i d β) =
                ly'.resBase + (3 * (wLevHC q H + wLevHC q H) * i.1 +
                  ((wLevHC q H + wLevHC q H) * d.1 + β.1))) ∧
            (∀ s, wRoot q L (Wch.scr s) = ly'.scrBase + s.1) := by
        intro W0 hlabR0 hlabC0 hlabIn0 hadj0 htW0 htD0 hscr0
        refine ⟨fun i => hlabR0 i, fun i => hlabC0 i, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
        · intro k
          have hly_len : (levLayoutAt q L j).labIn.length = linAt q j := ih.hlen
          let NW0 := packNodeWiresOfLevC hq hH1 hH (scrNFn q (H - 1)) W0
          let PC0 := packCallWiresOfNodeC (scrNFn q (H - 1)) NW0 0 0
          refine Fin.addCases (fun k1 => ?_) (fun k2 => ?_) k
          · refine Fin.lastCases ?_ (fun k' => ?_) k1
            · have hlhs : PC0.toChildLevC.labIn
                  (Fin.castAdd (Prop21.addrExp q H) (Fin.last (linAt q j))) = W0.adj := by
                rw [toChildLevC_labIn_eq, Fin.addCases_left, Fin.lastCases_last]; rfl
              change wRoot q L (PC0.toChildLevC.labIn _) = _
              rw [hlhs, hadj0]
              have hidx : (Fin.castAdd (Prop21.addrExp q H) (Fin.last (linAt q j))).1 =
                  (levLayoutAt q L j).labIn.length := by simp [hly_len]
              exact (levLayoutStep_labIn_adj q L j (levLayoutAt q L j) (by rw [← hidx]; exact hly'_len.symm ▸ (Fin.castAdd (Prop21.addrExp q H) (Fin.last (linAt q j))).2)).symm.trans
                (by congr 1)
            · have hlhs : PC0.toChildLevC.labIn
                  (Fin.castAdd (Prop21.addrExp q H) k'.castSucc) = W0.labIn k' := by
                rw [toChildLevC_labIn_eq, Fin.addCases_left, Fin.lastCases_castSucc]; rfl
              change wRoot q L (PC0.toChildLevC.labIn _) = _
              rw [hlhs, hlabIn0 k']
              have hidx : (Fin.castAdd (Prop21.addrExp q H) k'.castSucc).1 = k'.1 := by simp
              exact (levLayoutStep_labIn_old q L j (levLayoutAt q L j) (hly_len.symm ▸ k'.2)
                (by rw [← hidx]; exact hly'_len.symm ▸ (Fin.castAdd (Prop21.addrExp q H) k'.castSucc).2)).symm.trans
                (by congr 1)
          · have hlhs0 : PC0.toChildLevC.labIn (Fin.natAdd (linAt q j + 1) k2) =
                PC0.e (.inr (.inr (.inl ((Prop21.eAddrFin q H).symm k2)))) := by
              rw [toChildLevC_labIn_eq, Fin.addCases_right]
            change wRoot q L (PC0.toChildLevC.labIn _) = _
            rw [hlhs0]
            by_cases hlt1 : k2.1 < Round.hcL q H + Round.jcL q H
            · have hidx : (Fin.natAdd (linAt q j + 1) k2).1 =
                  (levLayoutAt q L j).labIn.length + 1 + k2.1 := by simp [hly_len]
              have hb : (levLayoutAt q L j).labIn.length + 1 + k2.1 <
                  (levLayoutStep q L j (levLayoutAt q L j)).labIn.length :=
                hidx ▸ hly'_len.symm ▸ (Fin.natAdd (linAt q j + 1) k2).2
              have hstep_eq : (levLayoutStep q L j (levLayoutAt q L j)).labIn[(Fin.natAdd (linAt q j + 1) k2).1]'(hly'_len.symm ▸ (Fin.natAdd (linAt q j + 1) k2).2) =
                  (levLayoutStep q L j (levLayoutAt q L j)).labIn[(levLayoutAt q L j).labIn.length + 1 + k2.1]'hb := by
                have hc : ∀ {l : List ℕ} {a b : ℕ} (hab : a = b) (ha : a < l.length) (hb : b < l.length),
                    l[a]'ha = l[b]'hb := by rintro l a _ rfl _ _; rfl
                exact hc hidx _ hb
              rw [hstep_eq, levLayoutStep_labIn_p q L j (levLayoutAt q L j) hlt1 hb]
              by_cases hlt0 : k2.1 < Round.hcL q H
              · have heq_a : (Prop21.eAddrFin q H).symm k2 = .inl (.inl ⟨k2.1, hlt0⟩) := by
                  apply (Prop21.eAddrFin q H).injective; rw [Equiv.apply_symm_apply]; apply Fin.ext
                  change k2.1 = k2.1; rfl
                rw [heq_a]
                change wRoot q L (W0.targ (.inr (.inl (.inl ⟨k2.1, hlt0⟩)))) = _
                rw [htD0 (by omega), eDC_symm_succ_inl_inl_val]
              · have hltj : k2.1 - Round.hcL q H < Round.jcL q H := by omega
                have heq_a : (Prop21.eAddrFin q H).symm k2 = .inl (.inr ⟨k2.1 - Round.hcL q H, hltj⟩) := by
                  apply (Prop21.eAddrFin q H).injective; rw [Equiv.apply_symm_apply]; apply Fin.ext
                  change k2.1 = Round.hcL q H + (k2.1 - Round.hcL q H); omega
                rw [heq_a]
                change wRoot q L (W0.targ (.inr (.inl (.inr ⟨k2.1 - Round.hcL q H, hltj⟩)))) = _
                rw [htD0 (by omega), eDC_symm_succ_inl_inr_val]
                dsimp only; omega
            · have hltj : k2.1 - (Round.hcL q H + Round.jcL q H) < Round.jcL q H := by
                have := k2.2; unfold Prop21.addrExp at this; dsimp only [H] at hlt1 this ⊢; omega
              have hidx : (Fin.natAdd (linAt q j + 1) k2).1 =
                  (levLayoutAt q L j).labIn.length + 1 +
                    (Round.hcL q H + Round.jcL q H + (k2.1 - (Round.hcL q H + Round.jcL q H))) := by
                simp [hly_len]; omega
              have hb : (levLayoutAt q L j).labIn.length + 1 +
                    (Round.hcL q H + Round.jcL q H + (k2.1 - (Round.hcL q H + Round.jcL q H))) <
                  (levLayoutStep q L j (levLayoutAt q L j)).labIn.length :=
                hidx ▸ hly'_len.symm ▸ (Fin.natAdd (linAt q j + 1) k2).2
              have hstep_eq : (levLayoutStep q L j (levLayoutAt q L j)).labIn[(Fin.natAdd (linAt q j + 1) k2).1]'(hly'_len.symm ▸ (Fin.natAdd (linAt q j + 1) k2).2) =
                  (levLayoutStep q L j (levLayoutAt q L j)).labIn[(levLayoutAt q L j).labIn.length + 1 +
                    (Round.hcL q H + Round.jcL q H + (k2.1 - (Round.hcL q H + Round.jcL q H)))]'hb := by
                have hc : ∀ {l : List ℕ} {a b : ℕ} (hab : a = b) (ha : a < l.length) (hb : b < l.length),
                    l[a]'ha = l[b]'hb := by rintro l a _ rfl _ _; rfl
                exact hc hidx _ hb
              rw [hstep_eq, levLayoutStep_labIn_r q L j (levLayoutAt q L j) hltj hb]
              have heq_a : (Prop21.eAddrFin q H).symm k2 = .inr ⟨k2.1 - (Round.hcL q H + Round.jcL q H), hltj⟩ := by
                apply (Prop21.eAddrFin q H).injective; rw [Equiv.apply_symm_apply]; apply Fin.ext
                change k2.1 = (Round.hcL q H + Round.jcL q H) + (k2.1 - (Round.hcL q H + Round.jcL q H)); omega
              rw [heq_a]
              change wRoot q L (W0.targ (.inl (.inr (.inr (.inr (.inl (.inr (.inr (.inl (.inr ⟨k2.1 - (Round.hcL q H + Round.jcL q H), hltj⟩)))))))))) = _
              rw [htW0, eWW4_succ_p_inr_val]
              dsimp only [H]; omega
        · intro p
          change wRoot q L (W0.scr (eNodeScrC q H (selLr L) (selLc L) (linAt q j)
            (packCallScrNC q H (scrNFn q (H - 1)) (selLr L) (selLc L) (linAt q j))
            (.inr (.inr (.inr (.inr (.inr (.inr (.inr
              (ePackCallScrC q H (scrNFn q (H - 1)) (selLr L) (selLc L) (linAt q j)
                (.inl (.inr (.inr (.inr (.inr (.inl p)))))))))))))))) = _
          rw [hscr0, eNodeScrC_callScr_val, ePackCallScrC_inl_val, ePackSupScrC_gChild_val]
          have hj_eq : Depth.kk q - H = j := by omega
          simp only [levLayoutStep, hj_eq]
          dsimp only [linAt, H]; omega
        · change wRoot q L (W0.scr (eNodeScrC q H (selLr L) (selLc L) (linAt q j)
            (packCallScrNC q H (scrNFn q (H - 1)) (selLr L) (selLc L) (linAt q j))
            (.inr (.inr (.inr (.inr (.inr (.inr (.inl (.inr (.inr (.inl 0)))))))))))) = _
          rw [hscr0, eNodeScrC_colAnc_val, eColAncDomC_chMd_val]
          simp only [levLayoutStep, Fin.val_zero]; dsimp only [H]; omega
        · change wRoot q L (W0.scr (eNodeScrC q H (selLr L) (selLc L) (linAt q j)
            (packCallScrNC q H (scrNFn q (H - 1)) (selLr L) (selLc L) (linAt q j))
            (.inr (.inr (.inr (.inr (.inr (.inr (.inl (.inr (.inr (.inl 1)))))))))))) = _
          rw [hscr0, eNodeScrC_colAnc_val, eColAncDomC_chMd_val]
          simp only [levLayoutStep, Fin.val_one]; dsimp only [H]; omega
        · intro w
          change wRoot q L (W0.targ (.inl (.inr (.inr (.inr (.inl (.inr (.inr (.inr w))))))))) = _
          rw [htW0, eWW4_succ_cw_val]
          simp only [levLayoutStep]; dsimp only [H]; omega
        · intro d
          change wRoot q L (W0.targ (.inr (.inr d))) = _
          rw [htD0 (by omega), eDC_symm_succ_inr_val]
          simp only [levLayoutStep]; dsimp only [H]; omega
        · intro i d β
          change wRoot q L (W0.scr (eNodeScrC q H (selLr L) (selLc L) (linAt q j)
            (packCallScrNC q H (scrNFn q (H - 1)) (selLr L) (selLc L) (linAt q j))
            (.inr (.inr (.inr (.inr (.inr (.inr (.inr
              (ePackCallScrC q H (scrNFn q (H - 1)) (selLr L) (selLc L) (linAt q j)
                (.inl (.inl (.inr (.inr (.inr (.inr (.inr (.inl (i, d, β))))))))))))))))))) = _
          rw [hscr0, eNodeScrC_callScr_val, ePackCallScrC_inl_val]
          change (levLayoutAt q L j).scrBase +
            (nodeScrNC q H (selLr L) (selLc L) (linAt q j) 0 +
              (eRegNLC (Prop21.qSz q (Depth.kk q - H)) (nTrHC q H) (wLevHC q H)
                (.inr (.inr (.inr (.inr (.inr (.inl (i, d, β)))))))).1) = _
          rw [eRegNLC_yW_val]
          have hj_eq : Depth.kk q - H = j := by omega
          simp only [levLayoutStep, hj_eq]
          dsimp only [H]; omega
        · intro s
          change wRoot q L (W0.scr (eNodeScrC q H (selLr L) (selLc L) (linAt q j)
            (packCallScrNC q H (scrNFn q (H - 1)) (selLr L) (selLc L) (linAt q j))
            (.inr (.inr (.inr (.inr (.inr (.inr (.inr
              (ePackCallScrC q H (scrNFn q (H - 1)) (selLr L) (selLc L) (linAt q j)
                (.inr s))))))))))) = _
          rw [hscr0, eNodeScrC_callScr_val, ePackCallScrC_inr_val]
          simp only [levLayoutStep]; dsimp only [H]; omega
      -- Transport input `W` into `hcore` via `subst` on generalized indices.
      have htrans_in :
          ∀ {H1 S : ℕ} (e1 : H1 = H + 1)
            (eS : S = packedLevelScrNC q H (scrNFn q (H - 1)) (selLr L) (selLc L) (linAt q j))
            (W : LevWiresC q H1 (selLr L) (selLc L) (linAt q j) S (SelRWC q L)),
            (∀ i, wRoot q L (W.labR i) = 2 + i.1) →
            (∀ i, wRoot q L (W.labC i) = 2 + selLr L + i.1) →
            (∀ k : Fin (linAt q j), wRoot q L (W.labIn k) = (levLayoutAt q L j).labIn[k.1]'(ih.hlen.symm ▸ k.2)) →
            (wRoot q L W.adj = (levLayoutAt q L j).adj) →
            (∀ w : WW4C q H1, wRoot q L (W.targ (.inl w)) =
              (levLayoutAt q L j).targWBase + (eWW4 (gridExpC q) (Round.hcL q) (Round.jcL q) H1 w).1) →
            (∀ (hH1le : H1 ≤ Depth.kk q + 1) (d : Prog.DW (Depth.bexp q) (Round.hcL q) (Round.jcL q) H1),
              wRoot q L (W.targ (.inr d)) =
                (levLayoutAt q L j).targDBase + ((eDC hq H1 hH1le).symm d).1) →
            (∀ s, wRoot q L (W.scr s) = (levLayoutAt q L j).scrBase + s.1) →
            let W' : LevWiresC q (H + 1) (selLr L) (selLc L) (linAt q j)
                (packedLevelScrNC q H (scrNFn q (H - 1)) (selLr L) (selLc L) (linAt q j)) (SelRWC q L) :=
              e1 ▸ eS ▸ W
            let Wch := (packCallWiresOfNodeC (scrNFn q (H - 1))
              (packNodeWiresOfLevC hq hH1 hH (scrNFn q (H - 1)) W') 0 0).toChildLevC
            let ly' := levLayoutStep q L j (levLayoutAt q L j)
            (∀ i, wRoot q L (Wch.labR i) = 2 + i.1) ∧
            (∀ i, wRoot q L (Wch.labC i) = 2 + selLr L + i.1) ∧
            (∀ k : Fin (linAt q (j + 1)),
              wRoot q L (Wch.labIn k) = ly'.labIn[k.1]'(hly'_len.symm ▸ k.2)) ∧
            (∀ p, wRoot q L (Wch.gIn p) =
              ly'.gInBase + ((Prop21.eIn (selLr L) (linAt q (j + 1))).symm p).1) ∧
            (wRoot q L Wch.adj = ly'.adj) ∧
            (wRoot q L Wch.en = ly'.en) ∧
            (∀ w : WW4C q H, wRoot q L (Wch.targ (.inl w)) =
              ly'.targWBase + (eWW4 (gridExpC q) (Round.hcL q) (Round.jcL q) H w).1) ∧
            (∀ d : Prog.DW (Depth.bexp q) (Round.hcL q) (Round.jcL q) H,
              wRoot q L (Wch.targ (.inr d)) =
                ly'.targDBase + ((eDC hq H (by omega)).symm d).1) ∧
            (∀ (i : Fin (nTrHC q H)) (d : Fin 3) (β : Fin (wLevHC q H + wLevHC q H)),
              wRoot q L (Wch.res i d β) =
                ly'.resBase + (3 * (wLevHC q H + wLevHC q H) * i.1 +
                  ((wLevHC q H + wLevHC q H) * d.1 + β.1))) ∧
            (∀ s, wRoot q L (Wch.scr s) = ly'.scrBase + s.1) := by
        intro H1 S e1 eS W h1 h2 h3 h4 h5 h6 h7
        subst e1; subst eS
        exact hcore W h1 h2 h3 h4 h5 h6 h7
      have hscr_val : scrNFn q (Depth.kk q - j) (selLr L) (selLc L) (linAt q j) =
          packedLevelScrNC q H (scrNFn q (H - 1)) (selLr L) (selLc L) (linAt q j) := by
        have hHpos : H = (H - 1) + 1 := by omega
        conv_lhs => rw [show Depth.kk q - j = (H - 1) + 1 from hHpos]
        simp [scrNFn, ← hHpos]
      have hres := htrans_in hHsucc hscr_val
        (levWiresAt q hq L j (by omega)) ih.labR ih.labC ih.labIn ih.adj ih.targW
        (fun _ d => ih.targD d) ih.scr
      -- Transport output `Wch` to `levWiresAt q hq L (j + 1) hj` via proof irrelevance on `Eq.rec`.
      have hfinal :
          ∀ {Ha Sb : ℕ} (ea : H = Ha)
            (eSb : scrNFn q (H - 1) (selLr L) (selLc L) (linAt q (j + 1)) = Sb)
            (Wch : LevWiresC q H (selLr L) (selLc L) (linAt q (j + 1))
              (scrNFn q (H - 1) (selLr L) (selLc L) (linAt q (j + 1))) (SelRWC q L)),
            let ly' := levLayoutStep q L j (levLayoutAt q L j)
            (∀ i, wRoot q L (Wch.labR i) = 2 + i.1) →
            (∀ i, wRoot q L (Wch.labC i) = 2 + selLr L + i.1) →
            (∀ k : Fin (linAt q (j + 1)),
              wRoot q L (Wch.labIn k) = ly'.labIn[k.1]'(hly'_len.symm ▸ k.2)) →
            (∀ p, wRoot q L (Wch.gIn p) =
              ly'.gInBase + ((Prop21.eIn (selLr L) (linAt q (j + 1))).symm p).1) →
            (wRoot q L Wch.adj = ly'.adj) →
            (wRoot q L Wch.en = ly'.en) →
            (∀ w : WW4C q H, wRoot q L (Wch.targ (.inl w)) =
              ly'.targWBase + (eWW4 (gridExpC q) (Round.hcL q) (Round.jcL q) H w).1) →
            (∀ d : Prog.DW (Depth.bexp q) (Round.hcL q) (Round.jcL q) H,
              wRoot q L (Wch.targ (.inr d)) =
                ly'.targDBase + ((eDC hq H (by omega)).symm d).1) →
            (∀ (i : Fin (nTrHC q H)) (d : Fin 3) (β : Fin (wLevHC q H + wLevHC q H)),
              wRoot q L (Wch.res i d β) =
                ly'.resBase + (3 * (wLevHC q H + wLevHC q H) * i.1 +
                  ((wLevHC q H + wLevHC q H) * d.1 + β.1))) →
            (∀ s, wRoot q L (Wch.scr s) = ly'.scrBase + s.1) →
            let Wfin : LevWiresC q Ha (selLr L) (selLc L) (linAt q (j + 1)) Sb (SelRWC q L) :=
              ea ▸ eSb ▸ Wch
            (∀ i, wRoot q L (Wfin.labR i) = 2 + i.1) ∧
            (∀ i, wRoot q L (Wfin.labC i) = 2 + selLr L + i.1) ∧
            (∀ k : Fin (linAt q (j + 1)),
              wRoot q L (Wfin.labIn k) = ly'.labIn[k.1]'(hly'_len.symm ▸ k.2)) ∧
            (∀ p, wRoot q L (Wfin.gIn p) =
              ly'.gInBase + ((Prop21.eIn (selLr L) (linAt q (j + 1))).symm p).1) ∧
            (wRoot q L Wfin.adj = ly'.adj) ∧
            (wRoot q L Wfin.en = ly'.en) ∧
            (∀ w : WW4C q Ha, wRoot q L (Wfin.targ (.inl w)) =
              ly'.targWBase + (eWW4 (gridExpC q) (Round.hcL q) (Round.jcL q) Ha w).1) ∧
            (∀ (hHa : Ha ≤ Depth.kk q + 1) (d : Prog.DW (Depth.bexp q) (Round.hcL q) (Round.jcL q) Ha),
              wRoot q L (Wfin.targ (.inr d)) =
                ly'.targDBase + ((eDC hq Ha hHa).symm d).1) ∧
            (∀ (i : Fin (nTrHC q Ha)) (d : Fin 3) (β : Fin (wLevHC q Ha + wLevHC q Ha)),
              wRoot q L (Wfin.res i d β) =
                ly'.resBase + (3 * (wLevHC q Ha + wLevHC q Ha) * i.1 +
                  ((wLevHC q Ha + wLevHC q Ha) * d.1 + β.1))) ∧
            (∀ s, wRoot q L (Wfin.scr s) = ly'.scrBase + s.1) := by
        intro Ha Sb ea eSb Wch ly' h1 h2 h3 h4 h5 h6 h7 h8 h9 h10
        subst ea; subst eSb
        exact ⟨h1, h2, h3, h4, h5, h6, h7, fun _ d => h8 d, h9, h10⟩
      obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩ :=
        hfinal hHcur.symm (congrArg (fun k => scrNFn q k (selLr L) (selLc L) (linAt q (j + 1))) hHsub.symm)
          _ hres.1 hres.2.1 hres.2.2.1 hres.2.2.2.1
          hres.2.2.2.2.1 hres.2.2.2.2.2.1 hres.2.2.2.2.2.2.1 hres.2.2.2.2.2.2.2.1
          hres.2.2.2.2.2.2.2.2.1 hres.2.2.2.2.2.2.2.2.2
      exact
        { hlen := length_levLayoutAt_labIn q L (j + 1)
          labR := h1
          labC := h2
          labIn := h3
          gIn := h4
          adj := h5
          en := h6
          targW := h7
          targD := h8 (by omega)
          res := h9
          scr := h10 }

/-! ### Pass 0 `Gen` Emitters: `linTable`, `ww4Table`, `wLevTable`, `scrNTable`, `layoutTable` -/

lemma wLevHC_succ_eq (q i : ℕ) (hi : i ≤ Depth.kk q) :
    wLevHC q (i + 1) = wDepthAuxC q i := by
  unfold wLevHC
  have h : Depth.kk q - (Depth.kk q + 1 - (i + 1)) = i := by omega
  rw [h]

lemma ww4Card_succ_eq (m : ℕ) (hc jc : ℕ → ℕ) (k : ℕ) :
    ww4Card m hc jc (k + 1) =
      4 + (1 + ((hc k + 1) + ((2 + (1 + ((hc k + jc k) + ww4Card m hc jc k))) + 1))) := rfl

lemma bitLen_levLayoutVal_le (ly : LevLayout) (M : ℕ)
    (h1 : ly.targWBase ≤ M) (h2 : ly.targDBase ≤ M) (h3 : ly.gInBase ≤ M)
    (h4 : ly.adj ≤ M) (h5 : ly.en ≤ M) (h6 : ly.resBase ≤ M) (h7 : ly.scrBase ≤ M)
    (h8 : ∀ v ∈ ly.labIn, v ≤ M) :
    (levLayoutVal ly).bitLen ≤ 1 + 7 * (1 + (M.size + 2)) + (1 + (1 + ly.labIn.length * (1 + (M.size + 2)))) := by
  have hnat : ∀ n, n ≤ M → (valOfNat n).bitLen ≤ M.size + 2 := fun n hn => by
    simp only [bitLen_valOfNat]; have := nat_size_mono hn; omega
  have hlab : (valOfList valOfNat ly.labIn).bitLen ≤ 1 + ly.labIn.length * (1 + (M.size + 2)) :=
    bitLen_valOfList_le (enc := valOfNat) (B := M.size + 2) (fun v hv => hnat v (h8 v hv))
  simp only [levLayoutVal, Val.bitLen, Val.listBitLen, List.map]
  have b1 := hnat _ h1; have b2 := hnat _ h2; have b3 := hnat _ h3
  have b4 := hnat _ h4; have b5 := hnat _ h5; have b6 := hnat _ h6; have b7 := hnat _ h7
  omega

lemma levLayoutAt_le_bound (q : ℕ) (hq : 4095 ≤ q) (L : ℕ) (j : ℕ) (hj : j ≤ Depth.kk q) :
    let B := 2 + L + q + concWorkC q + rootTmpNC q (selLr L) (selLc L)
      (scrNFn q (Depth.kk q) (selLr L) (selLc L) 0)
    (levLayoutAt q L j).targWBase ≤ B ∧
    (levLayoutAt q L j).targDBase ≤ B ∧
    (levLayoutAt q L j).gInBase ≤ B ∧
    (levLayoutAt q L j).adj ≤ B ∧
    (levLayoutAt q L j).en ≤ B ∧
    (levLayoutAt q L j).resBase ≤ B ∧
    (levLayoutAt q L j).scrBase ≤ B ∧
    ∀ v ∈ (levLayoutAt q L j).labIn, v ≤ B := by
  intro B
  have hm := levLayoutAt_matches q hq L j hj
  have hlt : ∀ w : SelRWC q L, wRoot q L w ≤ B := fun w => by
    change selWireIdx q L (rootTmpNC q (selLr L) (selLc L)
      (scrNFn q (Depth.kk q) (selLr L) (selLc L) 0))
      (rootWireMapC q L (selLr L) (selLc L) (scrNFn q (Depth.kk q) (selLr L) (selLc L) 0) w) ≤ B
    have hcw : Round.concWork q = concWorkC q := (concWorkC_eq q).symm
    rcases rootWireMapC q L (selLr L) (selLc L) (scrNFn q (Depth.kk q) (selLr L) (selLc L) 0) w with
      ((b | i | k | cw) | s)
    · simp only [selWireIdx]; have := b.2; dsimp only [B]; omega
    · simp only [selWireIdx]; have := i.2; dsimp only [B]; omega
    · simp only [selWireIdx]; have := k.2; dsimp only [B]; omega
    · simp only [selWireIdx]; have := cw.2; dsimp only [B]; omega
    · simp only [selWireIdx]; have := s.2; dsimp only [B]; omega
  have hAdj : (levLayoutAt q L j).adj ≤ B := by rw [← hm.adj]; exact hlt _
  have hEn : (levLayoutAt q L j).en ≤ B := by rw [← hm.en]; exact hlt _
  have hLabIn : ∀ v ∈ (levLayoutAt q L j).labIn, v ≤ B := by
    intro v hv
    rw [List.mem_iff_getElem] at hv
    obtain ⟨idx, hidx, rfl⟩ := hv
    have hk : idx < linAt q j := hm.hlen ▸ hidx
    have heq := hm.labIn ⟨idx, hk⟩
    rw [← heq]; exact hlt _
  have hGIn : (levLayoutAt q L j).gInBase ≤ B := by
    have heq := hm.gIn (fun _ => false, fun _ => false)
    have hle := hlt ((levWiresAt q hq L j hj).gIn (fun _ => false, fun _ => false))
    omega
  have hTargW : (levLayoutAt q L j).targWBase ≤ B := by
    have hpos : 0 < ww4Card (gridExpC q) (Round.hcL q) (Round.jcL q) (Depth.kk q + 1 - j) := by
      have : Depth.kk q + 1 - j = (Depth.kk q - j) + 1 := by omega
      rw [this, ww4Card_succ_eq]; omega
    let w0 : WW4C q (Depth.kk q + 1 - j) :=
      (eWW4 (gridExpC q) (Round.hcL q) (Round.jcL q) (Depth.kk q + 1 - j)).symm ⟨0, hpos⟩
    have heq := hm.targW w0
    have hle := hlt ((levWiresAt q hq L j hj).targ (.inl w0))
    omega
  have hTargD : (levLayoutAt q L j).targDBase ≤ B := by
    have hpos : 0 < Round.bB q (Depth.kk q + 1 - j) := by
      have hsub : Depth.kk q + 1 - j = (Depth.kk q - j) + 1 := by omega
      rw [hsub, ← bB_succ hq (by omega : Depth.kk q - j < Depth.kk q + 1)]
      have hne := Round.qW_ne_zero hq (by omega : Depth.kk q - j < Depth.kk q + 1)
      omega
    let d0 := eDC hq (Depth.kk q + 1 - j) (by omega) ⟨0, hpos⟩
    have heq := hm.targD d0
    have hle := hlt ((levWiresAt q hq L j hj).targ (.inr d0))
    omega
  have hRes : (levLayoutAt q L j).resBase ≤ B := by
    have hnTr : 0 < nTrHC q (Depth.kk q + 1 - j) := by
      unfold nTrHC Prop21.nTrDepth; split_ifs <;> positivity
    have hwPos : 0 < wLevHC q (Depth.kk q + 1 - j) + wLevHC q (Depth.kk q + 1 - j) := by
      have h1 : 0 < wLevHC q (Depth.kk q + 1 - j) := by
        rw [wLevHC_eq_wLevH hq (Depth.kk q + 1 - j)]
        exact Prop21.wLevH_pos detBankBundle hq (Depth.kk q + 1 - j)
      omega
    have heq := hm.res ⟨0, hnTr⟩ 0 ⟨0, hwPos⟩
    have hle := hlt ((levWiresAt q hq L j hj).res ⟨0, hnTr⟩ 0 ⟨0, hwPos⟩)
    omega
  have hScr : (levLayoutAt q L j).scrBase ≤ B := by
    have hpos : 0 < scrNFn q (Depth.kk q - j) (selLr L) (selLc L) (linAt q j) := by
      have h2 := Nat.two_pow_pos (selLc L)
      cases hk : Depth.kk q - j with
      | zero => unfold scrNFn leafLevelScrNC nodeScrNC; omega
      | succ m => unfold scrNFn packedLevelScrNC nodeScrNC; omega
    have heq := hm.scr ⟨0, hpos⟩
    have hle := hlt ((levWiresAt q hq L j hj).scr ⟨0, hpos⟩)
    omega
  exact ⟨hTargW, hTargD, hGIn, hAdj, hEn, hRes, hScr, hLabIn⟩

private lemma depth_pre_le_LL_c6f (q j : ℕ) (hj : j ≤ Depth.kk q) : Depth.pre q j ≤ Depth.LL q := by
  unfold Depth.pre
  by_cases hk : Depth.kk q = 0
  · simp [hk]
  · refine Nat.div_le_of_le_mul ?_
    rw [mul_comm]
    exact Nat.mul_le_mul_right _ (Nat.sub_le_sub_right (Nat.pow_le_pow_right (by decide : 0 < 2) hj) 1)

private lemma depth_pre_le_q_c6f (q j : ℕ) (hj : j ≤ Depth.kk q) : Depth.pre q j ≤ q := by
  have h1 := depth_pre_le_LL_c6f q j hj
  have h2 : Depth.LL q ≤ q := by unfold Depth.LL; omega
  omega

private lemma depth_uu_le_c6f (q j : ℕ) : Depth.uu q j ≤ q := by
  unfold Depth.uu
  split_ifs with hj
  · have h1 := depth_pre_le_LL_c6f q (j + 1) hj
    have h2 : Depth.LL q ≤ q := by unfold Depth.LL; omega
    omega
  · omega

private lemma depth_ff_le_c6f (u : ℕ) : Depth.ff u ≤ u + 9 := by
  unfold Depth.ff; omega

private lemma hcL_le_c6f (q h : ℕ) : Round.hcL q h ≤ q + 9 := by
  show Depth.ff (Depth.uu q (Depth.kk q - h)) ≤ q + 9
  have := depth_uu_le_c6f q (Depth.kk q - h)
  have := depth_ff_le_c6f (Depth.uu q (Depth.kk q - h))
  omega

private lemma jcL_le_c6f (q h : ℕ) : Round.jcL q h ≤ q := by
  unfold Round.jcL
  have := depth_uu_le_c6f q (Depth.kk q - h)
  omega

private lemma ww4Card_le_c6f (q m i : ℕ) :
    ww4Card m (Round.hcL q) (Round.jcL q) i ≤ m + 1 + i * (3 * q + 28) := by
  induction i with
  | zero => simp [ww4Card]
  | succ i ih =>
      rw [ww4Card_succ_eq]
      have hf := hcL_le_c6f q i
      have hj := jcL_le_c6f q i
      have : (i + 1) * (3 * q + 28) = i * (3 * q + 28) + (3 * q + 28) := by ring
      omega

private lemma valOfFinVec_succ_append (f : ℕ → Val) (m : ℕ) :
    Val.arr ((List.ofFn fun i : Fin (m + 1) => f i.1) ++ [f (m + 1)]) =
      valOfFinVec (fun i : Fin (m + 2) => f i.1) _root_.id := by
  simp only [valOfFinVec, valOfList, List.map_ofFn, Function.comp_def, _root_.id,
    List.ofFn_succ', List.concat_eq_append, List.map_append, List.map_cons, List.map_nil,
    Fin.val_castSucc, Fin.val_last]

private lemma scrNVal_kk_eq (q Lr Lc : ℕ) :
    scrNVal q Lr Lc (Depth.kk q) = scrNFn q (Depth.kk q) Lr Lc 0 := by
  simp [scrNVal, linAt]

private lemma iotaRange_eq_valOfList (base n : ℕ) :
    valOfFinVec (fun i : Fin n => valOfNat (base + i.1)) _root_.id =
      valOfList valOfNat ((List.range n).map (fun i => base + i)) := by
  simp only [valOfFinVec, valOfList, List.map_ofFn, Function.comp_def, _root_.id, List.map_map]
  congr 1
  apply List.ext_getElem <;> simp

namespace Gen

private lemma small_liftScan {Γ : GenCtx} {n : Γ.X → ℕ} {s : Γ.X → ℕ → Val}
    (hn : Small Γ n) (hs : ∃ k, ∀ x i, i ≤ n x → (s x i).bitLen ≤ polyBd k (Γ.size x))
    {f : Γ.X → ℕ} (hf : Small Γ f) :
    Small (scanStepCtx Γ n s hn hs) (fun z => f z.x) :=
  let ⟨k, hk⟩ := hf; ⟨k, fun z => hk z.x⟩

private lemma small_liftScan' {Γ : GenCtx} {n : Γ.X → ℕ} {s : Γ.X → ℕ → Val}
    {hn : Small Γ n} {hs : ∃ k, ∀ x i, i ≤ n x → (s x i).bitLen ≤ polyBd k (Γ.size x)}
    {f : Γ.X → ℕ} (hf : Small Γ f) :
    Small (scanStepCtx Γ n s hn hs) (fun z => f z.x) :=
  let ⟨k, hk⟩ := hf; ⟨k, fun z => hk z.x⟩

/-- Emit `valOfNat (rSeedC (q x) (h x))`. -/
def genRSeedC {Γ : GenCtx} {q h : Γ.X → ℕ}
    (gQ : Gen Γ (fun x => valOfNat (q x)))
    (gH : Gen Γ (fun x => valOfNat (h x))) :
    Gen Γ (fun x => valOfNat (rSeedC (q x) (h x))) :=
  let gT := roundTW gQ
  let gUB := addNat (roundUB gQ gH) (roundBB gQ gH)
  congr
    (mulNat (addNat (mulNat (constNat 8) gT) (constNat 1))
      (mulNat (mulNat (constNat 2) gT) gUB))
    (fun _ => rfl)

/-- Emit `valOfNat (tSeedC (q x) (h x))`. -/
def genTSeedC {Γ : GenCtx} {q h : Γ.X → ℕ}
    (gQ : Gen Γ (fun x => valOfNat (q x)))
    (gH : Gen Γ (fun x => valOfNat (h x))) :
    Gen Γ (fun x => valOfNat (tSeedC (q x) (h x))) :=
  let gT := roundTW gQ
  let gUB := addNat (roundUB gQ gH) (roundBB gQ gH)
  congr
    (addNat (mulNat (addNat (mulNat (constNat 6) gT) (constNat 1)) gUB) (constNat 2))
    (fun _ => rfl)

/-- Emit `valOfNat (tLC (q x))` using `Micro.nD_eq` and `Micro.length_flagGates`. -/
def genTLC {Γ : GenCtx} {q : Γ.X → ℕ}
    (gQ : Gen Γ (fun x => valOfNat (q x))) :
    Gen Γ (fun x => valOfNat (tLC (q x))) :=
  let gB := depthBexp gQ
  let gM := Gen.gridExpC gQ
  let gK := roundKL gQ
  let gND := addNat (constNat 2)
    (mulNat (addNat (addNat (constNat 17) (mulNat (constNat 7) gM)) (mulNat (constNat 8) gB)) gK)
  let g2B := mulNat (constNat 2) gB
  congr (addNat (addNat (addNat gND (addNat g2B (constNat 3))) g2B) (constNat 3))
    (fun x => by
      congr 1
      unfold tLC tLComp Micro.nF
      rw [Micro.nD_eq, Micro.length_flagGates])

/-- Emit `valOfNat (nTrHC (q x) (H x))`. -/
def genNTrHC {Γ : GenCtx} {q H : Γ.X → ℕ}
    (gQ : Gen Γ (fun x => valOfNat (q x)))
    (gH : Gen Γ (fun x => valOfNat (H x)))
    (hqSmall : Small Γ q) :
    Gen Γ (fun x => valOfNat (nTrHC (q x) (H x))) :=
  let gJ := subNat (addNat (depthKK gQ) (constNat 1)) gH
  have hFk : Small Γ (fun x => Depth.ff (Depth.uu (q x) (Depth.kk (q x)))) :=
    Small.mono (Small.add hqSmall (Small.const 9)) (fun x => by
      have := depth_uu_le_c6f (q x) (Depth.kk (q x))
      have := depth_ff_le_c6f (Depth.uu (q x) (Depth.kk (q x))); omega)
  have hFj : Small Γ (fun x => Depth.ff (Depth.uu (q x) (Depth.kk (q x) + 1 - H x))) :=
    Small.mono (Small.add hqSmall (Small.const 9)) (fun x => by
      have := depth_uu_le_c6f (q x) (Depth.kk (q x) + 1 - H x)
      have := depth_ff_le_c6f (Depth.uu (q x) (Depth.kk (q x) + 1 - H x)); omega)
  let gCond := eqNat gJ (depthKK gQ)
  let gTrue : Gen Γ (fun x => valOfNat (2 * 2 ^ Depth.ff (Depth.uu (q x) (Depth.kk (q x))))) :=
    shiftLNat (constNat 2) (depthFF (depthUU gQ (depthKK gQ))) hFk
  let gFalse : Gen Γ (fun x => valOfNat (2 ^ Depth.ff (Depth.uu (q x) (Depth.kk (q x) + 1 - H x)))) :=
    congr (shiftLNat (constNat 1) (depthFF (depthUU gQ gJ)) hFj) (fun x => by simp)
  congr (iteNat gCond gTrue gFalse) (fun x => by
    unfold nTrHC Prop21.nTrDepth
    by_cases h : Depth.kk (q x) + 1 - H x = Depth.kk (q x) <;> simp [h])

/-- Emit the `(kk q + 2)`-entry table `[ww4Card ... 0, ..., ww4Card ... (kk q + 1)]`. -/
def genWW4Table {Γ : GenCtx} {q : Γ.X → ℕ}
    (gQ : Gen Γ (fun x => valOfNat (q x)))
    (hqSmall : Small Γ q) :
    Gen Γ (fun x =>
      valOfFinVec
        (fun h : Fin (Depth.kk (q x) + 2) =>
          valOfNat (ww4Card (CompileV3.gridExpC (q x)) (Round.hcL (q x)) (Round.jcL (q x)) h.1))
        _root_.id) :=
  let gGrid := Gen.gridExpC gQ
  let n : Γ.X → ℕ := fun x => Depth.kk (q x) + 1
  have hn : Small Γ n :=
    Small.mono (Small.add hqSmall (Small.const 1)) (fun x => by
      have := kk_succ_le (q x); dsimp only [n]; omega)
  let s : Γ.X → ℕ → Val := fun x m =>
    valOfFinVec
      (fun h : Fin (m + 1) =>
        valOfNat (ww4Card (CompileV3.gridExpC (q x)) (Round.hcL (q x)) (Round.jcL (q x)) h.1))
      _root_.id
  have hStateSmall : ∃ k, ∀ x m, m ≤ n x → (s x m).bitLen ≤ polyBd k (Γ.size x) := by
    have hbd : Small Γ (fun x => 1 + (q x + 2) * (1 + ((valOfNat (CompileV3.gridExpC (q x))).bitLen +
        2 * (valOfNat (q x)).bitLen + 25))) :=
      Small.add (Small.const 1)
        (Small.mul (Small.add hqSmall (Small.const 2))
          (Small.add (Small.const 1)
            (Small.add (Small.add gGrid.small (Small.of_le_mul 2 gQ.small (fun _ => le_rfl)))
              (Small.const 25))))
    rcases hbd with ⟨k, hk⟩
    refine ⟨k, fun x m hm => ?_⟩
    have hm_le : m + 1 ≤ q x + 2 := by have := kk_succ_le (q x); dsimp only [n] at hm; omega
    have helem : ∀ h : Fin (m + 1),
        (valOfNat (ww4Card (CompileV3.gridExpC (q x)) (Round.hcL (q x)) (Round.jcL (q x)) h.1)).bitLen ≤
          (valOfNat (CompileV3.gridExpC (q x))).bitLen + 2 * (valOfNat (q x)).bitLen + 25 := fun h => by
      have h1 := ww4Card_le_c6f (q x) (CompileV3.gridExpC (q x)) h.1
      have h2 := nat_size_mono h1
      have h3 := nat_size_add_le (CompileV3.gridExpC (q x) + 1) (h.1 * (3 * q x + 28))
      have h4 := nat_size_add_le (CompileV3.gridExpC (q x)) 1
      have h5 := nat_size_mul_le h.1 (3 * q x + 28)
      have h6 := nat_size_add_le (3 * q x) 28
      have h7 := nat_size_mul_le 3 (q x)
      have hh_sz : h.1.size ≤ (valOfNat (q x)).bitLen + 1 := by
        have hkk := kk_succ_le (q x)
        have h1' : h.1 ≤ q x + 1 := by have := h.2; dsimp only [n] at hm; omega
        have h2' := nat_size_mono h1'
        have h3' := nat_size_add_le (q x) 1
        have h1s' : (1 : ℕ).size = 1 := by decide
        simp only [bitLen_valOfNat]; omega
      have h1s : (1 : ℕ).size = 1 := by decide
      have h3s : (3 : ℕ).size = 2 := by decide
      have h28s : (28 : ℕ).size = 5 := by decide
      simp only [bitLen_valOfNat] at hh_sz ⊢; omega
    have hbv := bitLen_valOfFinVec_le
      (enc := fun h : Fin (m + 1) =>
        valOfNat (ww4Card (CompileV3.gridExpC (q x)) (Round.hcL (q x)) (Round.jcL (q x)) h.1))
      (f := _root_.id) helem
    exact le_trans hbv (le_trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ hm_le) 1) (hk x))
  let gInit : Gen Γ (fun x => s x 0) :=
    congr (arr1 (addNat gGrid (constNat 1))) (fun x => by
      simp [s, valOfFinVec, valOfList, ww4Card])
  let sc := scanStepCtx Γ n s hn hStateSmall
  let gPrev : Gen sc (fun z =>
      valOfNat (ww4Card (CompileV3.gridExpC (q z.x)) (Round.hcL (q z.x)) (Round.jcL (q z.x)) z.i)) :=
    congr (getFinVec (Γ := sc) scanState scanIdx (fun z => Nat.lt_succ_self z.i)) (fun _ => rfl)
  let gHc := roundHcL (liftScan gQ) scanIdx
  let gJc := roundJcL (liftScan gQ) scanIdx
  let gNext : Gen sc (fun z =>
      valOfNat (ww4Card (CompileV3.gridExpC (q z.x)) (Round.hcL (q z.x)) (Round.jcL (q z.x)) (z.i + 1))) :=
    congr
      (addNat (constNat 4)
        (addNat (constNat 1)
          (addNat (addNat gHc (constNat 1))
            (addNat (addNat (constNat 2) (addNat (constNat 1) (addNat (addNat gHc gJc) gPrev)))
              (constNat 1)))))
      (fun _ => rfl)
  let gStep : Gen sc (fun z => s z.x (z.i + 1)) :=
    congr (pushArr scanState gNext) (fun z => by
      simpa only [s, valOfFinVec, valOfList, List.map_ofFn, Function.comp_def, _root_.id] using
        valOfFinVec_succ_append
          (fun h => valOfNat (ww4Card (CompileV3.gridExpC (q z.x)) (Round.hcL (q z.x)) (Round.jcL (q z.x)) h)) z.i)
  congr (scan n s (addNat (depthKK gQ) (constNat 1)) hn gInit hStateSmall gStep) (fun _ => rfl)

/-- Emit `valOfNat (nodeScrNC (q x) (h x) (Lr x) (Lc x) (Lin x) (scrCall x))`. -/
def genNodeScrNC {Γ : GenCtx} {q h Lr Lc Lin scrCall : Γ.X → ℕ}
    (gQ : Gen Γ (fun x => valOfNat (q x)))
    (gH : Gen Γ (fun x => valOfNat (h x)))
    (gLr : Gen Γ (fun x => valOfNat (Lr x)))
    (gLc : Gen Γ (fun x => valOfNat (Lc x)))
    (gLin : Gen Γ (fun x => valOfNat (Lin x)))
    (gScrCall : Gen Γ (fun x => valOfNat (scrCall x)))
    (gWW4 : Gen Γ (fun x =>
      valOfNat (ww4Card (CompileV3.gridExpC (q x)) (Round.hcL (q x)) (Round.jcL (q x)) (h x))))
    (hLr : Small Γ Lr) (hLc : Small Γ Lc) (hLin : Small Γ Lin) :
    Gen Γ (fun x => valOfNat (nodeScrNC (q x) (h x) (Lr x) (Lc x) (Lin x) (scrCall x))) :=
  have hLin1 : Small Γ (fun x => Lin x + 1) := Small.add hLin (Small.const 1)
  let gPowLr : Gen Γ (fun x => valOfNat (2 ^ Lr x)) :=
    congr (shiftLNat (constNat 1) gLr hLr) (fun x => by simp)
  let gPowLc : Gen Γ (fun x => valOfNat (2 ^ Lc x)) :=
    congr (shiftLNat (constNat 1) gLc hLc) (fun x => by simp)
  let gPowLin1 : Gen Γ (fun x => valOfNat (2 ^ (Lin x + 1))) :=
    congr (shiftLNat (constNat 1) (addNat gLin (constNat 1)) hLin1) (fun x => by simp)
  let gRS := genRSeedC gQ gH
  let gTS := genTSeedC gQ gH
  let gHc := roundHcL gQ gH
  let gJc := roundJcL gQ gH
  let gNW : Gen Γ (fun x => valOfNat (wnCardC (q x) (h x))) :=
    congr (addNat (constNat 2) (addNat (constNat 1) (addNat (addNat gHc gJc) gWW4))) (fun _ => rfl)
  let gTsAnc : Gen Γ (fun x => valOfNat (tsAncNC (Round.hcL (q x) (h x)) (wnCardC (q x) (h x)))) :=
    congr
      (addNat (addNat (constNat 1) (addNat (constNat 2) (addNat gNW (constNat 1))))
        (addNat (addNat (constNat 1) (addNat (constNat 2) (addNat gHc (constNat 1)))) (constNat 1)))
      (fun _ => rfl)
  let gColAnc : Gen Γ (fun x => valOfNat (colAncDomNC (Round.hcL (q x) (h x)) (wnCardC (q x) (h x)))) :=
    congr
      (addNat (addNat (constNat 6) (constNat 23))
        (addNat (addNat (constNat 1) (addNat (constNat 2) (addNat (mulNat (constNat 3) gHc) (constNat 2))))
          (addNat (constNat 2) (addNat (constNat 1) gNW))))
      (fun _ => by unfold colAncDomNC colAncNC; rfl)
  congr
    (addNat (mulNat gPowLr gPowLin1)
      (addNat (constNat 3)
        (addNat (constNat 2)
          (addNat
            (addNat (addNat (constNat 2) (addNat gRS gTS))
              (addNat gPowLc (addNat (mulNat gPowLc gRS) (constNat 1))))
            (addNat (constNat 1) (addNat gTsAnc (addNat gColAnc gScrCall)))))))
    (fun _ => rfl)

/-- Emit `valOfNat (leafLevelScrNC (q x) (Lr x) (Lc x) (Lin x))`. -/
def genLeafLevelScrNC {Γ : GenCtx} {q Lr Lc Lin : Γ.X → ℕ}
    (hq : ∀ x, 4095 ≤ q x)
    (gQ : Gen Γ (fun x => valOfNat (q x)))
    (gLr : Gen Γ (fun x => valOfNat (Lr x)))
    (gLc : Gen Γ (fun x => valOfNat (Lc x)))
    (gLin : Gen Γ (fun x => valOfNat (Lin x)))
    (gWW40 : Gen Γ (fun x =>
      valOfNat (ww4Card (CompileV3.gridExpC (q x)) (Round.hcL (q x)) (Round.jcL (q x)) 0)))
    (hqSmall : Small Γ q) (hLr : Small Γ Lr) (hLc : Small Γ Lc) (hLin : Small Γ Lin)
    (hAl : Small Γ (fun x => CompileV3.alKC (q x))) :
    Gen Γ (fun x => valOfNat (leafLevelScrNC (q x) (Lr x) (Lc x) (Lin x))) :=
  let gPowLc : Gen Γ (fun x => valOfNat (2 ^ Lc x)) :=
    congr (shiftLNat (constNat 1) gLc hLc) (fun x => by simp)
  let gWLeaf : Gen Γ (fun x => valOfNat (CompileV3.wLeafC (q x))) :=
    congr (Gen.wLeafC gQ hqSmall) (fun x => by rw [wLeafVal_eq_wLeaf (hq x), ← wLeafC_eq_wLeaf (hq x)])
  let gAl : Gen Γ (fun x => valOfNat (CompileV3.alKC (q x))) :=
    congr (Gen.alKC gQ hqSmall) (fun x => by rw [alKVal_eq_alK (hq x), alKC_eq_alK (hq x)])
  let gPowAl : Gen Γ (fun x => valOfNat (2 ^ CompileV3.alKC (q x))) :=
    congr (shiftLNat (constNat 1) gAl hAl) (fun x => by simp)
  let gW2 := addNat gWLeaf gWLeaf
  let gExt : Gen Γ (fun x => valOfNat (leafExtScrNC (q x) (Lc x))) :=
    congr
      (addNat gPowLc
        (addNat (mulNat gPowLc (addNat gW2 (constNat 1)))
          (addNat (constNat 1) (addNat gW2 (constNat 1)))))
      (fun _ => rfl)
  let gSlot : Gen Γ (fun x => valOfNat (leafSlotScrNC (q x) (Lc x))) :=
    congr
      (addNat (constNat 2)
        (addNat (roundKL gQ)
          (addNat (genTLC gQ)
            (addNat gWLeaf (addNat gWLeaf (addNat gPowAl gExt))))))
      (fun _ => rfl)
  congr
    (genNodeScrNC gQ (constNat 0) gLr gLc gLin gSlot gWW40 hLr hLc hLin)
    (fun _ => rfl)

/-- Emit `valOfNat (packSupScrNC (q x) (H x) (Lr x) (Lc x) (LinP x))` given precomputed `wLevHC`, `bankRC`, `bankKC`. -/
def genPackSupScrNC {Γ : GenCtx} {q H Lr Lc LinP : Γ.X → ℕ}
    (gQ : Gen Γ (fun x => valOfNat (q x)))
    (gH : Gen Γ (fun x => valOfNat (H x)))
    (gLr : Gen Γ (fun x => valOfNat (Lr x)))
    (gLc : Gen Γ (fun x => valOfNat (Lc x)))
    (gLinP : Gen Γ (fun x => valOfNat (LinP x)))
    (gW : Gen Γ (fun x => valOfNat (wLevHC (q x) (H x))))
    (gRb : Gen Γ (fun x => valOfNat (bankRC (q x) (Depth.kk (q x) - H x))))
    (gK : Gen Γ (fun x => valOfNat (bankKC (q x) (Depth.kk (q x) - H x))))
    (hqSmall : Small Γ q) (hLr : Small Γ Lr) (hLc : Small Γ Lc)
    (hLinPA : Small Γ (fun x => LinP x + Prop21.addrExp (q x) (H x)))
    (hK : Small Γ (fun x => bankKC (q x) (Depth.kk (q x) - H x))) :
    Gen Γ (fun x => valOfNat (packSupScrNC (q x) (H x) (Lr x) (Lc x) (LinP x))) :=
  let gJ := subNat (depthKK gQ) gH
  let gQs := Gen.qSz gQ gJ
  let gQs2 := mulNat gQs gQs
  let gNTr := genNTrHC gQ gH hqSmall
  let gW2 := addNat gW gW
  let gReg : Gen Γ (fun x =>
      valOfNat (regNLNC (Prop21.qSz (q x) (Depth.kk (q x) - H x)) (nTrHC (q x) (H x)) (wLevHC (q x) (H x)))) :=
    congr
      (addNat gQs2
        (addNat gQs
          (addNat gQs
            (addNat gQs2
              (addNat gQs2
                (addNat (mulNat gNTr (mulNat (constNat 3) gW2))
                  (mulNat gNTr (mulNat (addNat gQs2 (addNat gQs gQs)) gW2))))))))
      (fun _ => rfl)
  let gM := Gen.mgrp gQ gJ hqSmall
  let gHEv := Gen.hEv gQ gJ hqSmall
  let gPowK : Gen Γ (fun x => valOfNat (2 ^ bankKC (q x) (Depth.kk (q x) - H x))) :=
    congr (shiftLNat (constNat 1) gK hK) (fun x => by simp)
  let gAncN : Gen Γ (fun x =>
      valOfNat (Bank.BatchW.ancN (bankKC (q x) (Depth.kk (q x) - H x)) (bankRC (q x) (Depth.kk (q x) - H x)))) :=
    congr
      (addNat gPowK (mulNat (constNat 2) (addNat (mulNat gK gPowK) (mulNat (constNat 3) gRb))))
      (fun _ => rfl)
  let gHW := mulNat gHEv gW
  let gRW := mulNat gRb gW
  let gBankScr : Gen Γ (fun x =>
      valOfNat (packBankScrNC (q x) (Depth.kk (q x) - H x) (wLevHC (q x) (H x))
        (bankRC (q x) (Depth.kk (q x) - H x))
        (Bank.BatchW.ancN (bankKC (q x) (Depth.kk (q x) - H x)) (bankRC (q x) (Depth.kk (q x) - H x))))) :=
    congr (addNat gHW (addNat gHW (addNat gRW (addNat gRW gAncN)))) (fun _ => rfl)
  let gPowLc : Gen Γ (fun x => valOfNat (2 ^ Lc x)) :=
    congr (shiftLNat (constNat 1) gLc hLc) (fun x => by simp)
  let gMP := addNat gRW gRW
  let gCorrScr : Gen Γ (fun x =>
      valOfNat (packCorrScrNC (Lc x) (bankRC (q x) (Depth.kk (q x) - H x) * wLevHC (q x) (H x) +
        bankRC (q x) (Depth.kk (q x) - H x) * wLevHC (q x) (H x)))) :=
    congr
      (addNat gPowLc
        (addNat (mulNat gPowLc (addNat gMP (constNat 1)))
          (addNat (constNat 1) (addNat gMP (constNat 1)))))
      (fun _ => rfl)
  let gPowLr : Gen Γ (fun x => valOfNat (2 ^ Lr x)) :=
    congr (shiftLNat (constNat 1) gLr hLr) (fun x => by simp)
  let gPowLinPA : Gen Γ (fun x => valOfNat (2 ^ (LinP x + Prop21.addrExp (q x) (H x)))) :=
    congr (shiftLNat (constNat 1) (addNat gLinP (Gen.addrExp gQ gH)) hLinPA) (fun x => by simp)
  congr
    (addNat gReg
      (addNat gM
        (addNat gBankScr
          (addNat gCorrScr (addNat (mulNat gPowLr gPowLinPA) (constNat 1))))))
    (fun _ => rfl)

/-- Pass 0a: emit `[linAt q 0, ..., linAt q (kk q)]`. -/
def emitLinTable {Γ : GenCtx} (P : SelParam Γ) :
    Gen Γ (fun x =>
      valOfFinVec (fun j : Fin (Depth.kk (P.q x) + 1) => valOfNat (linAt (P.q x) j.1)) _root_.id) :=
  let gQ := selQ P
  let n : Γ.X → ℕ := fun x => Depth.kk (P.q x)
  have hn : Small Γ n := small_selKK P
  let s : Γ.X → ℕ → Val := fun x m =>
    valOfFinVec (fun j : Fin (m + 1) => valOfNat (linAt (P.q x) j.1)) _root_.id
  have hStateSmall : ∃ k, ∀ x m, m ≤ n x → (s x m).bitLen ≤ polyBd k (Γ.size x) := by
    have hbd : Small Γ (fun x => 1 + (P.q x + 1) * (1 + (3 * P.q x + 3))) :=
      Small.add (Small.const 1)
        (Small.mul (Small.add (small_selQ P) (Small.const 1))
          (Small.add (Small.const 1) (Small.add (Small.of_le_mul 3 (small_selQ P) (fun _ => le_rfl)) (Small.const 3))))
    rcases hbd with ⟨k, hk⟩
    refine ⟨k, fun x m hm => ?_⟩
    have hm_le : m + 1 ≤ P.q x + 1 := by have := kk_succ_le (P.q x); dsimp only [n] at hm; omega
    have helem : ∀ j : Fin (m + 1), (valOfNat (linAt (P.q x) j.1)).bitLen ≤ 3 * P.q x + 3 := fun j => by
      have hj : j.1 ≤ Depth.kk (P.q x) := by have := j.2; dsimp only [n] at hm; omega
      have h1 := linAt_le (P.hq x) j.1
      have h2 := depth_pre_le_q_c6f (P.q x) j.1 hj
      have h3 : j.1 ≤ P.q x := by have := kk_succ_le (P.q x); omega
      have hsz := nat_size_le_self (linAt (P.q x) j.1)
      simp only [bitLen_valOfNat]; omega
    exact le_trans (bitLen_valOfFinVec_le (enc := fun j : Fin (m + 1) => valOfNat (linAt (P.q x) j.1)) (f := _root_.id) helem)
      (le_trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ hm_le) 1) (hk x))
  let gInit : Gen Γ (fun x => s x 0) :=
    congr (arr1 (constNat 0)) (fun x => by simp [s, valOfFinVec, valOfList, linAt])
  let sc := scanStepCtx Γ n s hn hStateSmall
  let gPrev : Gen sc (fun z => valOfNat (linAt (P.q z.x) z.i)) :=
    congr (getFinVec (Γ := sc) scanState scanIdx (fun z => Nat.lt_succ_self z.i)) (fun _ => rfl)
  let gQsc := liftScan gQ
  let gHsc := subNat (depthKK gQsc) scanIdx
  let gNext : Gen sc (fun z => valOfNat (linAt (P.q z.x) (z.i + 1))) :=
    congr (addNat (addNat gPrev (constNat 1)) (Gen.addrExp gQsc gHsc)) (fun _ => rfl)
  let gStep : Gen sc (fun z => s z.x (z.i + 1)) :=
    congr (pushArr scanState gNext) (fun z => by
      simpa only [s, valOfFinVec, valOfList, List.map_ofFn, Function.comp_def, _root_.id] using
        valOfFinVec_succ_append (fun j => valOfNat (linAt (P.q z.x) j)) z.i)
  congr (scan n s (depthKK gQ) hn gInit hStateSmall gStep) (fun _ => rfl)

/-- Pass 0b: emit `[wLevHC q 1, ..., wLevHC q (kk q + 1)]` using `allBankInfo[j][0] = bankRC q j`. -/
def emitWLevTable {Γ : GenCtx} (P : SelParam Γ)
    (gAllBank : Gen Γ (fun x => allBankInfoVal (P.q x) (P.hq x) (P.pub x))) :
    Gen Γ (fun x =>
      valOfFinVec (fun i : Fin (Depth.kk (P.q x) + 1) => valOfNat (wLevHC (P.q x) (i.1 + 1))) _root_.id) :=
  let gQ := selQ P
  let n : Γ.X → ℕ := fun x => Depth.kk (P.q x)
  have hn : Small Γ n := small_selKK P
  let s : Γ.X → ℕ → Val := fun x m =>
    valOfFinVec (fun i : Fin (m + 1) => valOfNat (wDepthAuxC (P.q x) i.1)) _root_.id
  have hStateSmall : ∃ k, ∀ x m, m ≤ n x → (s x m).bitLen ≤ polyBd k (Γ.size x) := by
    obtain ⟨Cw, hCw⟩ := wLevHC_le_const_twoPowQ
    have hbd : Small Γ (fun x => 1 + (P.q x + 1) * (1 + (Cw.size + P.q x + 4))) :=
      Small.add (Small.const 1)
        (Small.mul (Small.add (small_selQ P) (Small.const 1))
          (Small.add (Small.const 1)
            (Small.add (Small.add (Small.const Cw.size) (small_selQ P)) (Small.const 4))))
    rcases hbd with ⟨k, hk⟩
    refine ⟨k, fun x m hm => ?_⟩
    have hm_le : m + 1 ≤ P.q x + 1 := by have := kk_succ_le (P.q x); dsimp only [n] at hm; omega
    have helem : ∀ i : Fin (m + 1), (valOfNat (wDepthAuxC (P.q x) i.1)).bitLen ≤ Cw.size + P.q x + 4 := fun i => by
      have hi : i.1 ≤ Depth.kk (P.q x) := by have := i.2; dsimp only [n] at hm; omega
      have heq : wDepthAuxC (P.q x) i.1 = wLevHC (P.q x) (i.1 + 1) := (wLevHC_succ_eq (P.q x) i.1 hi).symm
      rw [heq]
      have h1 := hCw (P.q x) (P.hq x) (i.1 + 1) (by omega) (by omega)
      have h2 := nat_size_mono h1
      have h3 := nat_size_mul_le Cw (2 ^ P.q x)
      have h4 : (2 ^ P.q x).size ≤ P.q x + 1 := by
        refine Nat.size_le.mpr ?_; have := Nat.two_pow_pos (P.q x); rw [pow_succ]; omega
      simp only [bitLen_valOfNat]; omega
    exact le_trans (bitLen_valOfFinVec_le (enc := fun i : Fin (m + 1) => valOfNat (wDepthAuxC (P.q x) i.1)) (f := _root_.id) helem)
      (le_trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ hm_le) 1) (hk x))
  let gWLeaf : Gen Γ (fun x => valOfNat (wDepthAuxC (P.q x) 0)) :=
    congr (Gen.wLeafC gQ (small_selQ P)) (fun x => by
      rw [wLeafVal_eq_wLeaf (P.hq x), ← wLeafC_eq_wLeaf (P.hq x)]; rfl)
  let gInit : Gen Γ (fun x => s x 0) :=
    congr (arr1 gWLeaf) (fun x => by simp [s, valOfFinVec, valOfList])
  let sc := scanStepCtx Γ n s hn hStateSmall
  let gPrev : Gen sc (fun z => valOfNat (wDepthAuxC (P.q z.x) z.i)) :=
    congr (getFinVec (Γ := sc) scanState scanIdx (fun z => Nat.lt_succ_self z.i)) (fun _ => rfl)
  let gQsc := liftScan gQ
  let gJsc : Gen sc (fun z => valOfNat (Depth.kk (P.q z.x) - (z.i + 1))) :=
    subNat (depthKK gQsc) (addNat scanIdx (constNat 1))
  let gInfoJ : Gen sc (fun z =>
      Gen.levelBankInfoVal (P.q z.x) (P.hq z.x) (P.pub z.x)
        (Depth.kk (P.q z.x) - (z.i + 1)) (by have := z.hi; dsimp only [n] at this; omega)) :=
    congr
      (getFinVec (Γ := sc) (liftScan gAllBank) gJsc (fun z => by
        have := z.hi; dsimp only [n] at this; omega))
      (fun _ => rfl)
  let gRb : Gen sc (fun z => valOfNat (bankRC (P.q z.x) (Depth.kk (P.q z.x) - (z.i + 1)))) :=
    congr (getArrD gInfoJ (constNat 0)) (fun z => by simp [Gen.levelBankInfoVal])
  let gNext : Gen sc (fun z => valOfNat (wDepthAuxC (P.q z.x) (z.i + 1))) :=
    congr (mulNat gRb gPrev) (fun z => by
      have hi : z.i < Depth.kk (P.q z.x) := z.hi
      simp [wDepthAuxC, hi])
  let gStep : Gen sc (fun z => s z.x (z.i + 1)) :=
    congr (pushArr scanState gNext) (fun z => by
      simpa only [s, valOfFinVec, valOfList, List.map_ofFn, Function.comp_def, _root_.id] using
        valOfFinVec_succ_append (fun i => valOfNat (wDepthAuxC (P.q z.x) i)) z.i)
  congr (scan n s (depthKK gQ) hn gInit hStateSmall gStep) (fun x => by
    simp only [s, valOfFinVec, valOfList]
    congr 1; apply List.map_congr_left; intro i _
    rw [wLevHC_succ_eq (P.q x) i.1 (Nat.lt_succ_iff.mp i.2)])

/-- Pass 0c: emit `[scrNFn q 0 Lr Lc (linAt q kk), ..., scrNFn q kk Lr Lc 0]`. -/
def emitScrNTable {Γ : GenCtx} (P : SelParam Γ)
    (gAllBank : Gen Γ (fun x => allBankInfoVal (P.q x) (P.hq x) (P.pub x)))
    (gWW4Tab : Gen Γ (fun x =>
      valOfFinVec (fun h : Fin (Depth.kk (P.q x) + 2) =>
        valOfNat (ww4Card (CompileV3.gridExpC (P.q x)) (Round.hcL (P.q x)) (Round.jcL (P.q x)) h.1))
        _root_.id))
    (gLinTab : Gen Γ (fun x =>
      valOfFinVec (fun j : Fin (Depth.kk (P.q x) + 1) => valOfNat (linAt (P.q x) j.1)) _root_.id))
    (gWLevTab : Gen Γ (fun x =>
      valOfFinVec (fun i : Fin (Depth.kk (P.q x) + 1) => valOfNat (wLevHC (P.q x) (i.1 + 1))) _root_.id)) :
    Gen Γ (fun x =>
      valOfFinVec
        (fun k : Fin (Depth.kk (P.q x) + 1) =>
          valOfNat (scrNFn (P.q x) k.1 (selLr (P.L x)) (selLc (P.L x))
            (linAt (P.q x) (Depth.kk (P.q x) - k.1))))
        _root_.id) :=
  let gQ := selQ P
  let gLr := selLrG P
  let gLc := selLcG P
  let n : Γ.X → ℕ := fun x => Depth.kk (P.q x)
  have hn : Small Γ n := small_selKK P
  let s : Γ.X → ℕ → Val := fun x m =>
    valOfFinVec
      (fun k : Fin (m + 1) =>
        valOfNat (scrNFn (P.q x) k.1 (selLr (P.L x)) (selLc (P.L x))
          (linAt (P.q x) (Depth.kk (P.q x) - k.1))))
      _root_.id
  have hStateSmall : ∃ c, ∀ x m, m ≤ n x → (s x m).bitLen ≤ polyBd c (Γ.size x) := by
    have hSr : Small Γ (fun x => scrNFn (P.q x) (Depth.kk (P.q x)) (selLr (P.L x)) (selLc (P.L x)) 0) := by
      simpa only [scrNVal_kk_eq] using small_scrRoot P
    have hbd : Small Γ (fun x => 1 + (P.q x + 1) * (1 + (scrNFn (P.q x) (Depth.kk (P.q x))
        (selLr (P.L x)) (selLc (P.L x)) 0 + 2))) :=
      Small.add (Small.const 1)
        (Small.mul (Small.add (small_selQ P) (Small.const 1))
          (Small.add (Small.const 1) (Small.add hSr (Small.const 2))))
    rcases hbd with ⟨c, hc⟩
    refine ⟨c, fun x m hm => ?_⟩
    have hm_le : m + 1 ≤ P.q x + 1 := by have := kk_succ_le (P.q x); dsimp only [n] at hm; omega
    have helem : ∀ k : Fin (m + 1),
        (valOfNat (scrNFn (P.q x) k.1 (selLr (P.L x)) (selLc (P.L x))
          (linAt (P.q x) (Depth.kk (P.q x) - k.1)))).bitLen ≤
          scrNFn (P.q x) (Depth.kk (P.q x)) (selLr (P.L x)) (selLc (P.L x)) 0 + 2 := fun k => by
      have hk : k.1 ≤ Depth.kk (P.q x) := by have := k.2; dsimp only [n] at hm; omega
      have h1 : scrNFn (P.q x) k.1 (selLr (P.L x)) (selLc (P.L x))
            (linAt (P.q x) (Depth.kk (P.q x) - k.1)) ≤
          scrNFn (P.q x) (Depth.kk (P.q x)) (selLr (P.L x)) (selLc (P.L x)) 0 := by
        have := scrNVal_le_root (P.q x) (selLr (P.L x)) (selLc (P.L x)) k.1 hk
        rw [scrNVal_kk_eq] at this
        exact this
      have hsz := nat_size_le_self (scrNFn (P.q x) k.1 (selLr (P.L x)) (selLc (P.L x))
        (linAt (P.q x) (Depth.kk (P.q x) - k.1)))
      simp only [bitLen_valOfNat]; omega
    exact le_trans
      (bitLen_valOfFinVec_le
        (enc := fun k : Fin (m + 1) =>
          valOfNat (scrNFn (P.q x) k.1 (selLr (P.L x)) (selLc (P.L x))
            (linAt (P.q x) (Depth.kk (P.q x) - k.1))))
        (f := _root_.id) helem)
      (le_trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ hm_le) 1) (hc x))
  have hAl : Small Γ (fun x => CompileV3.alKC (P.q x)) :=
    Small.mono (Small.add (Small.of_le_mul 3 (small_selQ P) (fun _ => le_rfl)) (Small.const 9)) (fun x => by
      have h1 := alKC_eq_alK (P.hq x)
      have h2 := Prop21.ahK_add_alK (P.hq x)
      have h3 := Prop21.hcL_zero_add_two_jcL_zero (P.hq x)
      have h4 := hcL_le_c6f (P.q x) 0
      have h5 := jcL_le_c6f (P.q x) 0
      omega)
  have hLinK : Small Γ (fun x => linAt (P.q x) (Depth.kk (P.q x))) :=
    Small.mono (Small.add (Small.of_le_mul 3 (small_selQ P) (fun _ => le_rfl)) (Small.const 1)) (fun x => by
      have h1 := linAt_le (P.hq x) (Depth.kk (P.q x))
      have h2 := depth_pre_le_q_c6f (P.q x) (Depth.kk (P.q x)) le_rfl
      have h3 := kk_succ_le (P.q x)
      omega)
  let gLinK : Gen Γ (fun x => valOfNat (linAt (P.q x) (Depth.kk (P.q x)))) :=
    congr (getFinVec gLinTab (depthKK gQ) (fun x => Nat.lt_succ_self _)) (fun _ => rfl)
  let gWW40 : Gen Γ (fun x =>
      valOfNat (ww4Card (CompileV3.gridExpC (P.q x)) (Round.hcL (P.q x)) (Round.jcL (P.q x)) 0)) :=
    congr (getFinVec gWW4Tab (constNat 0) (fun _ => Nat.zero_lt_succ _)) (fun _ => rfl)
  let gLeafScr : Gen Γ (fun x =>
      valOfNat (scrNFn (P.q x) 0 (selLr (P.L x)) (selLc (P.L x)) (linAt (P.q x) (Depth.kk (P.q x) - 0)))) :=
    congr
      (genLeafLevelScrNC P.hq gQ gLr gLc gLinK gWW40 (small_selQ P) (small_selLr P) (small_selLc P) hLinK hAl)
      (fun _ => rfl)
  let gInit : Gen Γ (fun x => s x 0) :=
    congr (arr1 gLeafScr) (fun x => by simp [s, valOfFinVec, valOfList])
  let sc := scanStepCtx Γ n s hn hStateSmall
  let gQsc := liftScan gQ
  let gLrsc := liftScan gLr
  let gLcsc := liftScan gLc
  let gHsc : Gen sc (fun z => valOfNat (z.i + 1)) := addNat scanIdx (constNat 1)
  let gJsc : Gen sc (fun z => valOfNat (Depth.kk (P.q z.x) - (z.i + 1))) :=
    subNat (depthKK gQsc) gHsc
  let gPrev : Gen sc (fun z =>
      valOfNat (scrNFn (P.q z.x) z.i (selLr (P.L z.x)) (selLc (P.L z.x))
        (linAt (P.q z.x) (Depth.kk (P.q z.x) - z.i)))) :=
    congr (getFinVec (Γ := sc) scanState scanIdx (fun z => Nat.lt_succ_self z.i)) (fun _ => rfl)
  let gLinJ : Gen sc (fun z => valOfNat (linAt (P.q z.x) (Depth.kk (P.q z.x) - (z.i + 1)))) :=
    congr
      (getFinVec (Γ := sc) (liftScan gLinTab) gJsc (fun z => by omega))
      (fun _ => rfl)
  let gWW4H : Gen sc (fun z =>
      valOfNat (ww4Card (CompileV3.gridExpC (P.q z.x)) (Round.hcL (P.q z.x)) (Round.jcL (P.q z.x)) (z.i + 1))) :=
    congr
      (getFinVec (Γ := sc) (liftScan gWW4Tab) gHsc (fun z => by
        have := z.hi; dsimp only [n] at this; omega))
      (fun _ => rfl)
  let gWH : Gen sc (fun z => valOfNat (wLevHC (P.q z.x) (z.i + 1))) :=
    congr
      (getFinVec (Γ := sc) (liftScan gWLevTab) scanIdx (fun z => by
        have := z.hi; dsimp only [n] at this; omega))
      (fun _ => rfl)
  let gInfoJ : Gen sc (fun z =>
      Gen.levelBankInfoVal (P.q z.x) (P.hq z.x) (P.pub z.x)
        (Depth.kk (P.q z.x) - (z.i + 1)) (by have := z.hi; dsimp only [n] at this; omega)) :=
    congr
      (getFinVec (Γ := sc) (liftScan gAllBank) gJsc (fun z => by
        have := z.hi; dsimp only [n] at this; omega))
      (fun _ => rfl)
  let gRb : Gen sc (fun z => valOfNat (bankRC (P.q z.x) (Depth.kk (P.q z.x) - (z.i + 1)))) :=
    congr (getArrD gInfoJ (constNat 0)) (fun z => by simp [Gen.levelBankInfoVal])
  let gK : Gen sc (fun z => valOfNat (bankKC (P.q z.x) (Depth.kk (P.q z.x) - (z.i + 1)))) :=
    congr (getArrD gInfoJ (constNat 1)) (fun z => by simp [Gen.levelBankInfoVal])
  have hQsc : Small sc (fun z => P.q z.x) := small_liftScan hn hStateSmall (small_selQ P)
  have hLrsc : Small sc (fun z => selLr (P.L z.x)) := small_liftScan hn hStateSmall (small_selLr P)
  have hLcsc : Small sc (fun z => selLc (P.L z.x)) := small_liftScan hn hStateSmall (small_selLc P)
  have hLinJsc : Small sc (fun z => linAt (P.q z.x) (Depth.kk (P.q z.x) - (z.i + 1))) :=
    Small.mono (Small.add (Small.of_le_mul 3 hQsc (fun _ => le_rfl)) (Small.const 1)) (fun z => by
      have h1 := linAt_le (P.hq z.x) (Depth.kk (P.q z.x) - (z.i + 1))
      have h2 := depth_pre_le_q_c6f (P.q z.x) (Depth.kk (P.q z.x) - (z.i + 1)) (by omega)
      have h3 := kk_succ_le (P.q z.x); omega)
  have hLinPAsc : Small sc (fun z =>
      (linAt (P.q z.x) (Depth.kk (P.q z.x) - (z.i + 1)) + 1) + Prop21.addrExp (P.q z.x) (z.i + 1)) :=
    Small.mono (Small.add (Small.of_le_mul 6 hQsc (fun _ => le_rfl)) (Small.const 11)) (fun z => by
      have h1 := linAt_le (P.hq z.x) (Depth.kk (P.q z.x) - (z.i + 1))
      have h2 := depth_pre_le_q_c6f (P.q z.x) (Depth.kk (P.q z.x) - (z.i + 1)) (by omega)
      have h3 := kk_succ_le (P.q z.x)
      have h4 := hcL_le_c6f (P.q z.x) (z.i + 1)
      have h5 := jcL_le_c6f (P.q z.x) (z.i + 1)
      unfold Prop21.addrExp; omega)
  have hKsc : Small sc (fun z => bankKC (P.q z.x) (Depth.kk (P.q z.x) - (z.i + 1))) := by
    have ⟨Crb, hCrb⟩ := exists_bankRC_bound
    have hN2 := small_liftScan hn hStateSmall (Small.mul (small_selTwoPowQ P) (small_selTwoPowQ P))
    refine Small.mono (Small.of_le_mul (detScheduleBanks.C_anc * Crb) hN2 (fun _ => le_rfl)) (fun z => ?_)
    have hjlt : Depth.kk (P.q z.x) - (z.i + 1) < Depth.kk (P.q z.x) := by
      have := z.hi; dsimp only [n] at this; omega
    have h2k := (hCrb (P.q z.x) (P.hq z.x) _ hjlt).2
    have hlt := Nat.lt_two_pow_self (n := bankKC (P.q z.x) (Depth.kk (P.q z.x) - (z.i + 1)))
    have hsq : (2 ^ P.q z.x) ^ 2 = 2 ^ P.q z.x * 2 ^ P.q z.x := sq _
    calc bankKC (P.q z.x) (Depth.kk (P.q z.x) - (z.i + 1))
        ≤ 2 ^ bankKC (P.q z.x) (Depth.kk (P.q z.x) - (z.i + 1)) := le_of_lt hlt
      _ ≤ detScheduleBanks.C_anc * (Crb * (2 ^ P.q z.x) ^ 2) := h2k
      _ = detScheduleBanks.C_anc * Crb * (2 ^ P.q z.x * 2 ^ P.q z.x) := by rw [hsq]; ring
  let gSup : Gen sc (fun z =>
      valOfNat (packSupScrNC (P.q z.x) (z.i + 1) (selLr (P.L z.x)) (selLc (P.L z.x))
        (linAt (P.q z.x) (Depth.kk (P.q z.x) - (z.i + 1)) + 1))) :=
    genPackSupScrNC gQsc gHsc gLrsc gLcsc (addNat gLinJ (constNat 1)) gWH gRb gK
      hQsc hLrsc hLcsc hLinPAsc hKsc
  let gCallScr : Gen sc (fun z =>
      valOfNat (packCallScrNC (P.q z.x) (z.i + 1) (scrNFn (P.q z.x) z.i)
        (selLr (P.L z.x)) (selLc (P.L z.x)) (linAt (P.q z.x) (Depth.kk (P.q z.x) - (z.i + 1))))) :=
    congr (addNat gSup gPrev) (fun z => by
      congr 1; unfold packCallScrNC
      have hlin : linAt (P.q z.x) (Depth.kk (P.q z.x) - (z.i + 1)) + 1 + Prop21.addrExp (P.q z.x) (z.i + 1) =
          linAt (P.q z.x) (Depth.kk (P.q z.x) - z.i) := by
        have hstep : Depth.kk (P.q z.x) - z.i = (Depth.kk (P.q z.x) - (z.i + 1)) + 1 := by
          have := z.hi; dsimp only [n] at this; omega
        rw [hstep]; simp only [linAt]
        have hH : Depth.kk (P.q z.x) - (Depth.kk (P.q z.x) - (z.i + 1)) = z.i + 1 := by
          have := z.hi; dsimp only [n] at this; omega
        rw [hH]
      rw [hlin])
  let gNext : Gen sc (fun z =>
      valOfNat (scrNFn (P.q z.x) (z.i + 1) (selLr (P.L z.x)) (selLc (P.L z.x))
        (linAt (P.q z.x) (Depth.kk (P.q z.x) - (z.i + 1))))) :=
    congr
      (genNodeScrNC gQsc gHsc gLrsc gLcsc gLinJ gCallScr gWW4H hLrsc hLcsc hLinJsc)
      (fun _ => rfl)
  let gStep : Gen sc (fun z => s z.x (z.i + 1)) :=
    congr (pushArr scanState gNext) (fun z => by
      simpa only [s, valOfFinVec, valOfList, List.map_ofFn, Function.comp_def, _root_.id] using
        valOfFinVec_succ_append
          (fun k => valOfNat (scrNFn (P.q z.x) k (selLr (P.L z.x)) (selLc (P.L z.x))
            (linAt (P.q z.x) (Depth.kk (P.q z.x) - k)))) z.i)
  congr (scan n s (depthKK gQ) hn gInit hStateSmall gStep) (fun _ => rfl)

/-- Pass 0d: emit `[levLayoutVal (levLayoutAt q L 0), ..., levLayoutVal (levLayoutAt q L (kk q))]`. -/
def emitLayoutTable {Γ : GenCtx} (P : SelParam Γ)
    (gAllBank : Gen Γ (fun x => allBankInfoVal (P.q x) (P.hq x) (P.pub x)))
    (gWW4Tab : Gen Γ (fun x =>
      valOfFinVec (fun h : Fin (Depth.kk (P.q x) + 2) =>
        valOfNat (ww4Card (CompileV3.gridExpC (P.q x)) (Round.hcL (P.q x)) (Round.jcL (P.q x)) h.1))
        _root_.id))
    (gLinTab : Gen Γ (fun x =>
      valOfFinVec (fun j : Fin (Depth.kk (P.q x) + 1) => valOfNat (linAt (P.q x) j.1)) _root_.id))
    (gWLevTab : Gen Γ (fun x =>
      valOfFinVec (fun i : Fin (Depth.kk (P.q x) + 1) => valOfNat (wLevHC (P.q x) (i.1 + 1))) _root_.id)) :
    Gen Γ (fun x =>
      valOfFinVec (fun j : Fin (Depth.kk (P.q x) + 1) =>
        levLayoutVal (levLayoutAt (P.q x) (P.L x) j.1)) _root_.id) :=
  let gQ := selQ P
  let gL := selL P
  let gLr := selLrG P
  let gLc := selLcG P
  let n : Γ.X → ℕ := fun x => Depth.kk (P.q x)
  have hn : Small Γ n := small_selKK P
  let s : Γ.X → ℕ → Val := fun x m =>
    valOfFinVec (fun j : Fin (m + 1) => levLayoutVal (levLayoutAt (P.q x) (P.L x) j.1)) _root_.id
  have hStateSmall : ∃ c, ∀ x m, m ≤ n x → (s x m).bitLen ≤ polyBd c (Γ.size x) := by
    have hRt : Small Γ (fun x => rootTmpNC (P.q x) (selLr (P.L x)) (selLc (P.L x))
        (scrNFn (P.q x) (Depth.kk (P.q x)) (selLr (P.L x)) (selLc (P.L x)) 0)) := by
      simpa only [scrNVal_kk_eq] using small_rootTmpNC P
    have hB : Small Γ (fun x =>
        2 + P.L x + P.q x + CompileV3.concWorkC (P.q x) +
          rootTmpNC (P.q x) (selLr (P.L x)) (selLc (P.L x))
            (scrNFn (P.q x) (Depth.kk (P.q x)) (selLr (P.L x)) (selLc (P.L x)) 0)) :=
      Small.add
        (Small.add (Small.add (Small.add (Small.const 2) (small_selL P)) (small_selQ P)) (small_selConcWorkC P))
        hRt
    have hbd : Small Γ (fun x =>
        1 + (P.q x + 1) * (1 + (1 + 7 * (1 + ((2 + P.L x + P.q x + CompileV3.concWorkC (P.q x) +
          rootTmpNC (P.q x) (selLr (P.L x)) (selLc (P.L x))
            (scrNFn (P.q x) (Depth.kk (P.q x)) (selLr (P.L x)) (selLc (P.L x)) 0)) + 2)) +
          (1 + (1 + (3 * P.q x + 1) * (1 + ((2 + P.L x + P.q x + CompileV3.concWorkC (P.q x) +
          rootTmpNC (P.q x) (selLr (P.L x)) (selLc (P.L x))
            (scrNFn (P.q x) (Depth.kk (P.q x)) (selLr (P.L x)) (selLc (P.L x)) 0)) + 2))))))) :=
      Small.add (Small.const 1)
        (Small.mul (Small.add (small_selQ P) (Small.const 1))
          (Small.add (Small.const 1)
            (Small.add
              (Small.add (Small.const 1)
                (Small.of_le_mul 7 (Small.add (Small.const 1) (Small.add hB (Small.const 2))) (fun _ => le_rfl)))
              (Small.add (Small.const 1)
                (Small.add (Small.const 1)
                  (Small.mul (Small.add (Small.of_le_mul 3 (small_selQ P) (fun _ => le_rfl)) (Small.const 1))
                    (Small.add (Small.const 1) (Small.add hB (Small.const 2)))))))))
    rcases hbd with ⟨c, hc⟩
    refine ⟨c, fun x m hm => ?_⟩
    have hm_le : m + 1 ≤ P.q x + 1 := by have := kk_succ_le (P.q x); dsimp only [n] at hm; omega
    set M := 2 + P.L x + P.q x + CompileV3.concWorkC (P.q x) +
      rootTmpNC (P.q x) (selLr (P.L x)) (selLc (P.L x))
        (scrNFn (P.q x) (Depth.kk (P.q x)) (selLr (P.L x)) (selLc (P.L x)) 0)
    have hMsz : M.size ≤ M := nat_size_le_self M
    have helem : ∀ j : Fin (m + 1),
        (levLayoutVal (levLayoutAt (P.q x) (P.L x) j.1)).bitLen ≤
          1 + 7 * (1 + (M + 2)) + (1 + (1 + (3 * P.q x + 1) * (1 + (M + 2)))) := fun j => by
      have hj : j.1 ≤ Depth.kk (P.q x) := by have := j.2; dsimp only [n] at hm; omega
      obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := levLayoutAt_le_bound (P.q x) (P.hq x) (P.L x) j.1 hj
      have hlv := bitLen_levLayoutVal_le (levLayoutAt (P.q x) (P.L x) j.1) M h1 h2 h3 h4 h5 h6 h7 h8
      have hlen : (levLayoutAt (P.q x) (P.L x) j.1).labIn.length ≤ 3 * P.q x + 1 := by
        rw [length_levLayoutAt_labIn]
        have := linAt_le (P.hq x) j.1
        have := depth_pre_le_q_c6f (P.q x) j.1 hj
        have := kk_succ_le (P.q x); omega
      have hmul : (levLayoutAt (P.q x) (P.L x) j.1).labIn.length * (1 + (M.size + 2)) ≤
          (3 * P.q x + 1) * (1 + (M + 2)) :=
        Nat.mul_le_mul hlen (by omega)
      omega
    exact le_trans
      (bitLen_valOfFinVec_le
        (enc := fun j : Fin (m + 1) => levLayoutVal (levLayoutAt (P.q x) (P.L x) j.1))
        (f := _root_.id) helem)
      (le_trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ hm_le) 1) (hc x))
  let gPowLr : Gen Γ (fun x => valOfNat (2 ^ selLr (P.L x))) :=
    congr (shiftLNat (constNat 1) gLr (small_selLr P)) (fun x => by simp)
  let gPowLc : Gen Γ (fun x => valOfNat (2 ^ selLc (P.L x))) :=
    congr (shiftLNat (constNat 1) gLc (small_selLc P)) (fun x => by simp)
  let gW0 : Gen Γ (fun x => valOfNat (wLevHC (P.q x) (Depth.kk (P.q x) + 1))) :=
    congr (getFinVec gWLevTab (depthKK gQ) (fun x => Nat.lt_succ_self _)) (fun _ => rfl)
  let gNTr0 : Gen Γ (fun x => valOfNat (nTrHC (P.q x) (Depth.kk (P.q x) + 1))) :=
    genNTrHC gQ (addNat (depthKK gQ) (constNat 1)) (small_selQ P)
  let gBase0 := addNat (addNat (addNat (constNat 2) gL) gQ) (Gen.concWorkC gQ)
  let gResB0 := addNat (addNat gBase0 (addNat (constNat 3) (addNat gPowLr gPowLc)))
    (addNat (mulNat gPowLr gW0) (mulNat gPowLc gW0))
  let gScrB0 := addNat gResB0 (mulNat gNTr0 (mulNat (constNat 3) (addNat gW0 gW0)))
  let gLy0 : Gen Γ (fun x => levLayoutVal (levLayoutZero (P.q x) (P.L x))) :=
    congr
      (pushArr
        (pushArr
          (pushArr
            (pushArr
              (pushArr
                (arr3 (addNat (addNat (addNat (constNat 2) gL) gQ) (constNat 0))
                  (addNat (constNat 2) gL)
                  (addNat gBase0 (constNat 3)))
                gBase0)
              (addNat gBase0 (constNat 1)))
            gResB0)
          gScrB0)
        emptyArr)
      (fun x => by
        simp only [levLayoutVal, levLayoutZero, valOfList, List.map_nil, add_zero]
        rfl)
  let gInit : Gen Γ (fun x => s x 0) :=
    congr (arr1 gLy0) (fun x => by simp [s, valOfFinVec, valOfList, levLayoutAt])
  let sc := scanStepCtx Γ n s hn hStateSmall
  let gQsc := liftScan gQ
  let gLrsc := liftScan gLr
  let gLcsc := liftScan gLc
  let gHsc : Gen sc (fun z => valOfNat (Depth.kk (P.q z.x) - z.i)) :=
    subNat (depthKK gQsc) scanIdx
  let gLyPrev : Gen sc (fun z => levLayoutVal (levLayoutAt (P.q z.x) (P.L z.x) z.i)) :=
    congr (getFinVec (Γ := sc) scanState scanIdx (fun z => Nat.lt_succ_self z.i)) (fun _ => rfl)
  let gTW : Gen sc (fun z => valOfNat (levLayoutAt (P.q z.x) (P.L z.x) z.i).targWBase) :=
    congr (getArrD gLyPrev (constNat 0)) (fun _ => rfl)
  let gTD : Gen sc (fun z => valOfNat (levLayoutAt (P.q z.x) (P.L z.x) z.i).targDBase) :=
    congr (getArrD gLyPrev (constNat 1)) (fun _ => rfl)
  let gAdjP : Gen sc (fun z => valOfNat (levLayoutAt (P.q z.x) (P.L z.x) z.i).adj) :=
    congr (getArrD gLyPrev (constNat 3)) (fun _ => rfl)
  let gScrP : Gen sc (fun z => valOfNat (levLayoutAt (P.q z.x) (P.L z.x) z.i).scrBase) :=
    congr (getArrD gLyPrev (constNat 6)) (fun _ => rfl)
  let gLabP : Gen sc (fun z => valOfList valOfNat (levLayoutAt (P.q z.x) (P.L z.x) z.i).labIn) :=
    congr (getArrD gLyPrev (constNat 7)) (fun _ => rfl)
  let gLinJ : Gen sc (fun z => valOfNat (linAt (P.q z.x) z.i)) :=
    congr
      (getFinVec (Γ := sc) (liftScan gLinTab) scanIdx (fun z => by
        have := z.hi; dsimp only [n] at this; omega))
      (fun _ => rfl)
  let gHc := roundHcL gQsc gHsc
  let gJc := roundJcL gQsc gHsc
  let gWW4H : Gen sc (fun z =>
      valOfNat (ww4Card (CompileV3.gridExpC (P.q z.x)) (Round.hcL (P.q z.x)) (Round.jcL (P.q z.x))
        (Depth.kk (P.q z.x) - z.i))) :=
    congr
      (getFinVec (Γ := sc) (liftScan gWW4Tab) gHsc (fun z => by omega))
      (fun _ => rfl)
  let gWH : Gen sc (fun z => valOfNat (wLevHC (P.q z.x) (Depth.kk (P.q z.x) - z.i))) :=
    congr
      (getFinVec (Γ := sc) (liftScan gWLevTab) (subNat gHsc (constNat 1)) (fun z => by
        have := z.hi; dsimp only [n] at this; omega))
      (fun z => by
        dsimp only [_root_.id]
        congr 2
        have := z.hi; dsimp only [n] at this; omega)
  let gInfoJ : Gen sc (fun z =>
      Gen.levelBankInfoVal (P.q z.x) (P.hq z.x) (P.pub z.x) z.i (by exact z.hi)) :=
    congr (getFinVec (Γ := sc) (liftScan gAllBank) scanIdx (fun z => z.hi)) (fun _ => rfl)
  let gRb : Gen sc (fun z => valOfNat (bankRC (P.q z.x) z.i)) :=
    congr (getArrD gInfoJ (constNat 0)) (fun z => by simp [Gen.levelBankInfoVal])
  let gK : Gen sc (fun z => valOfNat (bankKC (P.q z.x) z.i)) :=
    congr (getArrD gInfoJ (constNat 1)) (fun z => by simp [Gen.levelBankInfoVal])
  have hQsc : Small sc (fun z => P.q z.x) := small_liftScan hn hStateSmall (small_selQ P)
  have hLrsc : Small sc (fun z => selLr (P.L z.x)) := small_liftScan hn hStateSmall (small_selLr P)
  have hLcsc : Small sc (fun z => selLc (P.L z.x)) := small_liftScan hn hStateSmall (small_selLc P)
  have hLinJsc : Small sc (fun z => linAt (P.q z.x) z.i) :=
    Small.mono (Small.add (Small.of_le_mul 3 hQsc (fun _ => le_rfl)) (Small.const 1)) (fun z => by
      have := linAt_le (P.hq z.x) z.i
      have := depth_pre_le_q_c6f (P.q z.x) z.i (le_of_lt z.hi)
      have := kk_succ_le (P.q z.x); have := z.hi; dsimp only [n] at this; omega)
  have hLin1sc : Small sc (fun z => linAt (P.q z.x) z.i + 1) := Small.add hLinJsc (Small.const 1)
  have hLinPAsc : Small sc (fun z =>
      (linAt (P.q z.x) z.i + 1) + Prop21.addrExp (P.q z.x) (Depth.kk (P.q z.x) - z.i)) :=
    Small.mono (Small.add (Small.of_le_mul 6 hQsc (fun _ => le_rfl)) (Small.const 11)) (fun z => by
      have := linAt_le (P.hq z.x) z.i
      have := depth_pre_le_q_c6f (P.q z.x) z.i (le_of_lt z.hi)
      have := kk_succ_le (P.q z.x); have := z.hi; dsimp only [n] at this
      have := hcL_le_c6f (P.q z.x) (Depth.kk (P.q z.x) - z.i)
      have := jcL_le_c6f (P.q z.x) (Depth.kk (P.q z.x) - z.i)
      unfold Prop21.addrExp; omega)
  have hKsc : Small sc (fun z => bankKC (P.q z.x) (Depth.kk (P.q z.x) - (Depth.kk (P.q z.x) - z.i))) := by
    have ⟨Crb, hCrb⟩ := exists_bankRC_bound
    have hN2 := small_liftScan hn hStateSmall (Small.mul (small_selTwoPowQ P) (small_selTwoPowQ P))
    refine Small.mono (Small.of_le_mul (detScheduleBanks.C_anc * Crb) hN2 (fun _ => le_rfl)) (fun z => ?_)
    have hjeq : Depth.kk (P.q z.x) - (Depth.kk (P.q z.x) - z.i) = z.i := by
      have := z.hi; dsimp only [n] at this; omega
    rw [hjeq]
    have h2k := (hCrb (P.q z.x) (P.hq z.x) z.i z.hi).2
    have hlt := Nat.lt_two_pow_self (n := bankKC (P.q z.x) z.i)
    have hsq : (2 ^ P.q z.x) ^ 2 = 2 ^ P.q z.x * 2 ^ P.q z.x := sq _
    calc bankKC (P.q z.x) z.i ≤ 2 ^ bankKC (P.q z.x) z.i := le_of_lt hlt
      _ ≤ detScheduleBanks.C_anc * (Crb * (2 ^ P.q z.x) ^ 2) := h2k
      _ = detScheduleBanks.C_anc * Crb * (2 ^ P.q z.x * 2 ^ P.q z.x) := by rw [hsq]; ring
  have hHcJcSc : Small sc (fun z => Round.hcL (P.q z.x) (Depth.kk (P.q z.x) - z.i) +
      Round.jcL (P.q z.x) (Depth.kk (P.q z.x) - z.i)) :=
    Small.mono (Small.add (Small.of_le_mul 2 hQsc (fun _ => le_rfl)) (Small.const 9)) (fun z => by
      have := hcL_le_c6f (P.q z.x) (Depth.kk (P.q z.x) - z.i)
      have := jcL_le_c6f (P.q z.x) (Depth.kk (P.q z.x) - z.i); omega)
  have hJcSc : Small sc (fun z => Round.jcL (P.q z.x) (Depth.kk (P.q z.x) - z.i)) :=
    Small.mono hQsc (fun z => jcL_le_c6f (P.q z.x) (Depth.kk (P.q z.x) - z.i))
  let gPowLrSc : Gen sc (fun z => valOfNat (2 ^ selLr (P.L z.x))) :=
    congr (shiftLNat (constNat 1) gLrsc hLrsc) (fun z => by simp)
  let gPowLcSc : Gen sc (fun z => valOfNat (2 ^ selLc (P.L z.x))) :=
    congr (shiftLNat (constNat 1) gLcsc hLcsc) (fun z => by simp)
  let gPowLin1Sc : Gen sc (fun z => valOfNat (2 ^ (linAt (P.q z.x) z.i + 1))) :=
    congr (shiftLNat (constNat 1) (addNat gLinJ (constNat 1)) hLin1sc) (fun z => by simp)
  let gRS := genRSeedC gQsc gHsc
  let gTS := genTSeedC gQsc gHsc
  let gNW : Gen sc (fun z => valOfNat (wnCardC (P.q z.x) (Depth.kk (P.q z.x) - z.i))) :=
    congr (addNat (constNat 2) (addNat (constNat 1) (addNat (addNat gHc gJc) gWW4H))) (fun _ => rfl)
  let gTsAnc : Gen sc (fun z =>
      valOfNat (tsAncNC (Round.hcL (P.q z.x) (Depth.kk (P.q z.x) - z.i))
        (wnCardC (P.q z.x) (Depth.kk (P.q z.x) - z.i)))) :=
    congr
      (addNat (addNat (constNat 1) (addNat (constNat 2) (addNat gNW (constNat 1))))
        (addNat (addNat (constNat 1) (addNat (constNat 2) (addNat gHc (constNat 1)))) (constNat 1)))
      (fun _ => rfl)
  let gColAncBase :=
    addNat (addNat gScrP (mulNat gPowLrSc gPowLin1Sc))
      (addNat (constNat 3)
        (addNat (constNat 2)
          (addNat
            (addNat (addNat (constNat 2) (addNat gRS gTS))
              (addNat gPowLcSc (addNat (mulNat gPowLcSc gRS) (constNat 1))))
            (addNat (constNat 1) gTsAnc))))
  let gCallScrBase :=
    addNat gScrP (genNodeScrNC gQsc gHsc gLrsc gLcsc gLinJ (constNat 0) gWW4H hLrsc hLcsc hLinJsc)
  let gQs := Gen.qSz gQsc scanIdx
  let gQs2 := mulNat gQs gQs
  let gNTr := genNTrHC gQsc gHsc hQsc
  let gW2 := addNat gWH gWH
  let gReg :=
    addNat gQs2
      (addNat gQs
        (addNat gQs
          (addNat gQs2
            (addNat gQs2
              (addNat (mulNat gNTr (mulNat (constNat 3) gW2))
                (mulNat gNTr (mulNat (addNat gQs2 (addNat gQs gQs)) gW2)))))))
  let gM := Gen.mgrp gQsc scanIdx hQsc
  let gHEv := Gen.hEv gQsc scanIdx hQsc
  have hKsc' : Small sc (fun z => bankKC (P.q z.x) z.i) :=
    Small.mono hKsc (fun z => by
      have hjeq : Depth.kk (P.q z.x) - (Depth.kk (P.q z.x) - z.i) = z.i := by
        have := z.hi; dsimp only [n] at this; omega
      rw [hjeq])
  let gPowK : Gen sc (fun z => valOfNat (2 ^ bankKC (P.q z.x) z.i)) :=
    congr (shiftLNat (constNat 1) gK hKsc') (fun z => by simp)
  let gAncN :=
    addNat gPowK (mulNat (constNat 2) (addNat (mulNat gK gPowK) (mulNat (constNat 3) gRb)))
  let gHW := mulNat gHEv gWH
  let gRW := mulNat gRb gWH
  let gBankScr := addNat gHW (addNat gHW (addNat gRW (addNat gRW gAncN)))
  let gMP := addNat gRW gRW
  let gCorrScr :=
    addNat gPowLcSc
      (addNat (mulNat gPowLcSc (addNat gMP (constNat 1)))
        (addNat (constNat 1) (addNat gMP (constNat 1))))
  let gRb' : Gen sc (fun z => valOfNat (bankRC (P.q z.x) (Depth.kk (P.q z.x) - (Depth.kk (P.q z.x) - z.i)))) :=
    congr gRb (fun z => by
      have hjeq : Depth.kk (P.q z.x) - (Depth.kk (P.q z.x) - z.i) = z.i := by
        have := z.hi; dsimp only [n] at this; omega
      rw [hjeq])
  let gK' : Gen sc (fun z => valOfNat (bankKC (P.q z.x) (Depth.kk (P.q z.x) - (Depth.kk (P.q z.x) - z.i)))) :=
    congr gK (fun z => by
      have hjeq : Depth.kk (P.q z.x) - (Depth.kk (P.q z.x) - z.i) = z.i := by
        have := z.hi; dsimp only [n] at this; omega
      rw [hjeq])
  let gSup := genPackSupScrNC gQsc gHsc gLrsc gLcsc (addNat gLinJ (constNat 1)) gWH gRb' gK'
    hQsc hLrsc hLcsc hLinPAsc hKsc
  let gTWNext := addNat (addNat (addNat gTW (constNat 9)) (mulNat (constNat 2) gHc)) gJc
  let gTDNext := addNat gTD (addNat gHc gJc)
  let gGInNext := addNat (addNat (addNat (addNat gCallScrBase gReg) gM) gBankScr) gCorrScr
  let gAdjNext := addNat (addNat gColAncBase (constNat 34)) (mulNat (constNat 3) gHc)
  let gEnNext := addNat (addNat gColAncBase (constNat 35)) (mulNat (constNat 3) gHc)
  let gResNext := addNat gCallScrBase (addNat gQs2 (addNat gQs (addNat gQs (addNat gQs2 gQs2))))
  let gScrNext := addNat gCallScrBase gSup
  let gPRange := iotaRange gTD (addNat gHc gJc) hHcJcSc
  let gRRange := iotaRange (addNat (addNat gTW (constNat 9)) (mulNat (constNat 2) gHc)) gJc hJcSc
  let gLabNext := appendArr (appendArr (pushArr gLabP gAdjP) gPRange) gRRange
  let gLyNext : Gen sc (fun z => levLayoutVal (levLayoutAt (P.q z.x) (P.L z.x) (z.i + 1))) :=
    congr
      (pushArr
        (pushArr
          (pushArr
            (pushArr
              (pushArr (arr3 gTWNext gTDNext gGInNext) gAdjNext)
              gEnNext)
            gResNext)
          gScrNext)
        gLabNext)
      (fun z => by
        have hPR := iotaRange_eq_valOfList (levLayoutAt (P.q z.x) (P.L z.x) z.i).targDBase
          (Round.hcL (P.q z.x) (Depth.kk (P.q z.x) - z.i) +
            Round.jcL (P.q z.x) (Depth.kk (P.q z.x) - z.i))
        have hRR := iotaRange_eq_valOfList
          ((levLayoutAt (P.q z.x) (P.L z.x) z.i).targWBase + 9 +
            2 * Round.hcL (P.q z.x) (Depth.kk (P.q z.x) - z.i))
          (Round.jcL (P.q z.x) (Depth.kk (P.q z.x) - z.i))
        simp only [levLayoutAt, levLayoutVal, levLayoutStep, valOfList,
          List.cons_append, List.nil_append, List.append_assoc, List.map_append,
          List.map_cons, List.map_nil]
        simp only [valOfFinVec, valOfList, List.map_ofFn, Function.comp_def, _root_.id] at hPR hRR
        have hPR' : (List.ofFn fun i : Fin (Round.hcL (P.q z.x) (Depth.kk (P.q z.x) - z.i) +
              Round.jcL (P.q z.x) (Depth.kk (P.q z.x) - z.i)) =>
            valOfNat ((levLayoutAt (P.q z.x) (P.L z.x) z.i).targDBase + i.1)) =
            List.map valOfNat (List.map (fun i => (levLayoutAt (P.q z.x) (P.L z.x) z.i).targDBase + i)
              (List.range (Round.hcL (P.q z.x) (Depth.kk (P.q z.x) - z.i) +
                Round.jcL (P.q z.x) (Depth.kk (P.q z.x) - z.i)))) :=
          Val.arr.inj hPR
        have hRR' : (List.ofFn fun i : Fin (Round.jcL (P.q z.x) (Depth.kk (P.q z.x) - z.i)) =>
            valOfNat ((levLayoutAt (P.q z.x) (P.L z.x) z.i).targWBase + 9 +
              2 * Round.hcL (P.q z.x) (Depth.kk (P.q z.x) - z.i) + i.1)) =
            List.map valOfNat (List.map (fun i => (levLayoutAt (P.q z.x) (P.L z.x) z.i).targWBase + 9 +
              2 * Round.hcL (P.q z.x) (Depth.kk (P.q z.x) - z.i) + i)
              (List.range (Round.jcL (P.q z.x) (Depth.kk (P.q z.x) - z.i)))) :=
          Val.arr.inj hRR
        simp only [valOfFinVec, valOfList, List.map_ofFn, Function.comp_def, _root_.id]
        rw [hPR', hRR']
        have hjeq : Depth.kk (P.q z.x) - (Depth.kk (P.q z.x) - z.i) = z.i := by
          have := z.hi; dsimp only [n] at this; omega
        simp only [regNLNC, packBankScrNC, packCorrScrNC, Bank.BatchW.ancN, hjeq])
  let gStep : Gen sc (fun z => s z.x (z.i + 1)) :=
    congr (pushArr scanState gLyNext) (fun z => by
      simpa only [s, valOfFinVec, valOfList, List.map_ofFn, Function.comp_def, _root_.id] using
        valOfFinVec_succ_append (fun j => levLayoutVal (levLayoutAt (P.q z.x) (P.L z.x) j)) z.i)
  congr (scan n s (depthKK gQ) hn gInit hStateSmall gStep) (fun _ => rfl)

end Gen

end Pass0AndBankInfo

/-! ## Section 4: Pass 1b — Per-Depth Hoisted `polyWalshGatesC` Table -/

section Pass1bPolyWalsh

/-- Uniform Walsh wire map induced by `LevWiresC` at any height `h + 1` (matches both
`(leafNodeWiresOfLevC hq W).walshPhi` and `(packNodeWiresOfLevC ... W).walshPhi` by `rfl`). -/
def walshPhiOfLev {q h Lr Lc Lin scrCall : ℕ} {ι : Type}
    (W : LevWiresC q (h + 1) Lr Lc Lin (nodeScrNC q h Lr Lc Lin scrCall) ι) :
    ((Fin 2 ⊕ (Fin (rSeedC q h) ⊕ Prog.DW (Depth.bexp q) (Round.hcL q) (Round.jcL q) (h + 1))) ⊕
      Fin (tSeedC q h)) → ι
  | .inl (.inl k) =>
      W.scr (eNodeScrC q h Lr Lc Lin scrCall (.inr (.inr (.inr (.inl (.inl (.inl k)))))))
  | .inl (.inr (.inl i)) =>
      W.scr (eNodeScrC q h Lr Lc Lin scrCall (.inr (.inr (.inr (.inl (.inl (.inr (.inl i))))))))
  | .inl (.inr (.inr d)) => W.targ (.inr d)
  | .inr t =>
      W.scr (eNodeScrC q h Lr Lc Lin scrCall (.inr (.inr (.inr (.inl (.inl (.inr (.inr t))))))))

lemma walshPhiOfLev_injective {q h Lr Lc Lin scrCall : ℕ} {ι : Type}
    (W : LevWiresC q (h + 1) Lr Lc Lin (nodeScrNC q h Lr Lc Lin scrCall) ι) :
    Function.Injective (walshPhiOfLev W) := by
  intro a b hab
  rcases a with (k₁ | (i₁ | d₁)) | t₁ <;> rcases b with (k₂ | (i₂ | d₂)) | t₂
  all_goals
    simp only [walshPhiOfLev, LevWiresC.scr, LevWiresC.targ] at hab
    have h1 := W.inj hab
    try (simp only [Sum.inl.injEq, Sum.inr.injEq, reduceCtorEq] at h1)
    try (have h2 := (eNodeScrC q h Lr Lc Lin scrCall).injective h1; simp at h2; try (subst h2; rfl))
    try (subst h1; rfl)

/-- Helper: `scrNFn q h Lr Lc Lin` always has the shape `nodeScrNC q h Lr Lc Lin scrCall`. -/
def scrCallAt (q L : ℕ) (h : ℕ) (Lin : ℕ) : ℕ :=
  match h with
  | 0 => leafSlotScrNC q (selLc L)
  | m + 1 => packCallScrNC q (m + 1) (scrNFn q m) (selLr L) (selLc L) Lin

lemma scrNFn_eq_nodeScrNC (q L h Lin : ℕ) :
    scrNFn q h (selLr L) (selLc L) Lin = nodeScrNC q h (selLr L) (selLc L) Lin (scrCallAt q L h Lin) := by
  cases h <;> rfl

/-- Uniform `LevWiresC` at depth `j ≤ kk q` transported to height `(kk q - j) + 1` and `nodeScrNC`. -/
def levWiresNodeAt (q : ℕ) (hq : 4095 ≤ q) (L j : ℕ) (hj : j ≤ Depth.kk q) :
    LevWiresC q ((Depth.kk q - j) + 1) (selLr L) (selLc L) (linAt q j)
      (nodeScrNC q (Depth.kk q - j) (selLr L) (selLc L) (linAt q j)
        (scrCallAt q L (Depth.kk q - j) (linAt q j))) (SelRWC q L) :=
  (show Depth.kk q + 1 - j = (Depth.kk q - j) + 1 by omega) ▸
    (scrNFn_eq_nodeScrNC q L (Depth.kk q - j) (linAt q j)) ▸
    levWiresAt q hq L j hj

/-- All `kk q + 1` hoisted per-depth `polyWalshGatesC` gate lists at depths `j = 0 .. kk q`. -/
def allPolyWalshVal (q : ℕ) (hq : 4095 ≤ q) (L : ℕ) : Val :=
  valOfFinVec
    (fun j : Fin (Depth.kk q + 1) =>
      gateListValOf (wRoot q L)
        ((polyWalshGatesC q hq (Depth.kk q - j.1) (by omega)).map
          (Gate.map (walshPhiOfLev (levWiresNodeAt q hq L j.1 (Nat.lt_succ_iff.mp j.2))))))
    _root_.id

private lemma eDC_symm_eWC_val {q : ℕ} (hq : 4095 ≤ q) {h : ℕ} (hh : h < Depth.kk q + 1)
    (b : Fin (Round.uB q h + Round.bB q h)) :
    ((eDC hq (h + 1) (by omega)).symm (eWC hq hh.le (finSumFinEquiv.symm b))).1 = b.1 := by
  rw [eDC_succ_eq hq hh]
  simp only [Equiv.symm_trans_apply, Equiv.symm_apply_apply, Equiv.symm_symm,
    Equiv.apply_symm_apply, finCongr_symm, finCongr_apply, Fin.val_cast]

private lemma walshPhiOfLev_offsets (q : ℕ) (hq : 4095 ≤ q) (L j : ℕ) (hj : j ≤ Depth.kk q) :
    let h := Depth.kk q - j
    let ly := levLayoutAt q L j
    let φ := walshPhiOfLev (levWiresNodeAt q hq L j hj)
    let wBase := ly.scrBase + 2 ^ selLr L * 2 ^ (linAt q j + 1) + 5
    (∀ k : Fin 2, wRoot q L (φ (.inl (.inl k))) = wBase + k.1) ∧
    (∀ i : Fin (rSeedC q h), wRoot q L (φ (.inl (.inr (.inl i)))) = wBase + 2 + i.1) ∧
    (∀ b : Fin (Round.uB q h + Round.bB q h),
      wRoot q L (φ (.inl (.inr (.inr (eWC hq (by omega) (finSumFinEquiv.symm b)))))) =
        ly.targDBase + b.1) ∧
    (∀ t : Fin (tSeedC q h), wRoot q L (φ (.inr t)) = wBase + 2 + rSeedC q h + t.1) := by
  have hm := levLayoutAt_matches q hq L j hj
  let h := Depth.kk q - j
  have hh : h < Depth.kk q + 1 := by omega
  have hgen : ∀ {H1 S : ℕ} (e1 : H1 = h + 1)
      (eS : S = nodeScrNC q h (selLr L) (selLc L) (linAt q j) (scrCallAt q L h (linAt q j)))
      (W : LevWiresC q H1 (selLr L) (selLc L) (linAt q j) S (SelRWC q L)),
      (∀ (hH1 : H1 ≤ Depth.kk q + 1) (d : Prog.DW (Depth.bexp q) (Round.hcL q) (Round.jcL q) H1),
        wRoot q L (W.targ (.inr d)) = (levLayoutAt q L j).targDBase + ((eDC hq H1 hH1).symm d).1) →
      (∀ s, wRoot q L (W.scr s) = (levLayoutAt q L j).scrBase + s.1) →
      let W' : LevWiresC q (h + 1) (selLr L) (selLc L) (linAt q j)
          (nodeScrNC q h (selLr L) (selLc L) (linAt q j) (scrCallAt q L h (linAt q j))) (SelRWC q L) :=
        e1 ▸ eS ▸ W
      let φ := walshPhiOfLev W'
      let wBase := (levLayoutAt q L j).scrBase + 2 ^ selLr L * 2 ^ (linAt q j + 1) + 5
      (∀ k : Fin 2, wRoot q L (φ (.inl (.inl k))) = wBase + k.1) ∧
      (∀ i : Fin (rSeedC q h), wRoot q L (φ (.inl (.inr (.inl i)))) = wBase + 2 + i.1) ∧
      (∀ b : Fin (Round.uB q h + Round.bB q h),
        wRoot q L (φ (.inl (.inr (.inr (eWC hq (by omega) (finSumFinEquiv.symm b)))))) =
          (levLayoutAt q L j).targDBase + b.1) ∧
      (∀ t : Fin (tSeedC q h), wRoot q L (φ (.inr t)) = wBase + 2 + rSeedC q h + t.1) := by
    intro H1 S e1 eS W htD hscr
    subst e1; subst eS
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro k
      rw [walshPhiOfLev, hscr]
      change (levLayoutAt q L j).scrBase + (2 ^ selLr L * 2 ^ (linAt q j + 1) + (3 + (2 + k.1))) = _
      omega
    · intro i
      rw [walshPhiOfLev, hscr]
      change (levLayoutAt q L j).scrBase + (2 ^ selLr L * 2 ^ (linAt q j + 1) + (3 + (2 + (2 + i.1)))) = _
      omega
    · intro b
      rw [walshPhiOfLev, htD (by omega), eDC_symm_eWC_val hq hh b]
    · intro t
      rw [walshPhiOfLev, hscr]
      change (levLayoutAt q L j).scrBase +
        (2 ^ selLr L * 2 ^ (linAt q j + 1) + (3 + (2 + (2 + (rSeedC q h + t.1))))) = _
      omega
  exact hgen (by omega) (scrNFn_eq_nodeScrNC q L h (linAt q j))
    (levWiresAt q hq L j hj) (fun _ d => hm.targD d) hm.scr

namespace Gen

/-- Pass 1b: emit the `(kk q + 1)`-entry table `allPolyWalshVal q hq L` (hoisted once per depth `j`). -/
def emitAllPolyWalsh {Γ : GenCtx} (P : SelParam Γ)
    (gLinTab : Gen Γ (fun x =>
      valOfFinVec (fun j : Fin (Depth.kk (P.q x) + 1) => valOfNat (linAt (P.q x) j.1)) _root_.id))
    (gLyTab : Gen Γ (fun x =>
      valOfFinVec (fun j : Fin (Depth.kk (P.q x) + 1) =>
        levLayoutVal (levLayoutAt (P.q x) (P.L x) j.1)) _root_.id)) :
    Gen Γ (fun x => allPolyWalshVal (P.q x) (P.hq x) (P.L x)) :=
  let gQ := selQ P
  let gLr := selLrG P
  let gMasks := selIrredMasks P
  have hKK1 : Small Γ (fun x => Depth.kk (P.q x) + 1) := small_selKKSucc P
  let cJ := finArgCtx Γ (fun x => Depth.kk (P.q x) + 1) hKK1
  have hQ_cJ : Small cJ (fun u => P.q u.x) := small_liftFin hKK1 (small_selQ P)
  have hLr_cJ : Small cJ (fun u => selLr (P.L u.x)) := small_liftFin hKK1 (small_selLr P)
  have hT_cJ : Small cJ (fun u => Round.tW (P.q u.x)) := small_liftFin hKK1 (small_selTW P)
  have hLin_cJ : Small cJ (fun u => linAt (P.q u.x) u.i) :=
    Small.mono (Small.add (Small.of_le_mul 3 hQ_cJ (fun _ => le_rfl)) (Small.const 1)) (fun u => by
      have := linAt_le (P.hq u.x) u.i
      have := depth_pre_le_q_c6f (P.q u.x) u.i (Nat.lt_succ_iff.mp u.hi)
      have := kk_succ_le (P.q u.x); have := u.hi; omega)
  have hLin1_cJ : Small cJ (fun u => linAt (P.q u.x) u.i + 1) := Small.add hLin_cJ (Small.const 1)
  let gQ_cJ := liftFin gQ
  let gLr_cJ := liftFin gLr
  let gH_cJ : Gen cJ (fun u => valOfNat (Depth.kk (P.q u.x) - u.i)) :=
    subNat (depthKK gQ_cJ) finIdx
  let gMaskH : Gen cJ (fun u =>
      valOfNat (CompilerMath.minIrredMask
        (Round.uB (P.q u.x) (Depth.kk (P.q u.x) - u.i) + Round.bB (P.q u.x) (Depth.kk (P.q u.x) - u.i)))) :=
    congr
      (getFinVec (Γ := cJ) (liftFin gMasks) gH_cJ (fun u => by omega))
      (fun u => by
        dsimp only [_root_.id]
        have hvalid := (P.hpub u.x).1 (Depth.kk (P.q u.x) - u.i) (by omega)
        rw [hvalid])
  let gLinJ : Gen cJ (fun u => valOfNat (linAt (P.q u.x) u.i)) :=
    congr (getFinVec (Γ := cJ) (liftFin gLinTab) finIdx (fun u => u.hi)) (fun _ => rfl)
  let gLyJ : Gen cJ (fun u => levLayoutVal (levLayoutAt (P.q u.x) (P.L u.x) u.i)) :=
    congr (getFinVec (Γ := cJ) (liftFin gLyTab) finIdx (fun u => u.hi)) (fun _ => rfl)
  let gTD : Gen cJ (fun u => valOfNat (levLayoutAt (P.q u.x) (P.L u.x) u.i).targDBase) :=
    congr (getArrD gLyJ (constNat 1)) (fun _ => rfl)
  let gScr : Gen cJ (fun u => valOfNat (levLayoutAt (P.q u.x) (P.L u.x) u.i).scrBase) :=
    congr (getArrD gLyJ (constNat 6)) (fun _ => rfl)
  let gPowLr : Gen cJ (fun u => valOfNat (2 ^ selLr (P.L u.x))) :=
    congr (shiftLNat (constNat 1) gLr_cJ hLr_cJ) (fun u => by simp)
  let gPowLin1 : Gen cJ (fun u => valOfNat (2 ^ (linAt (P.q u.x) u.i + 1))) :=
    congr (shiftLNat (constNat 1) (addNat gLinJ (constNat 1)) hLin1_cJ) (fun u => by simp)
  let gWBase := addNat (addNat gScr (mulNat gPowLr gPowLin1)) (constNat 5)
  let gRS := genRSeedC gQ_cJ gH_cJ
  let gTS := genTSeedC gQ_cJ gH_cJ
  let gUBB := addNat (roundUB gQ_cJ gH_cJ) (roundBB gQ_cJ gH_cJ)
  have hUBB_cJ : Small cJ (fun u =>
      Round.uB (P.q u.x) (Depth.kk (P.q u.x) - u.i) + Round.bB (P.q u.x) (Depth.kk (P.q u.x) - u.i)) :=
    Small.mono (Small.add hQ_cJ (Small.const 1)) (fun u => by
      have := (Round.bal_conds (P.hq u.x) (by omega : Depth.kk (P.q u.x) - u.i < Depth.kk (P.q u.x) + 1)).2.2
      omega)
  have hRS_cJ : Small cJ (fun u => rSeedC (P.q u.x) (Depth.kk (P.q u.x) - u.i)) :=
    Small.mul (Small.add (Small.of_le_mul 8 hT_cJ (fun _ => le_rfl)) (Small.const 1))
      (Small.mul (Small.of_le_mul 2 hT_cJ (fun _ => le_rfl)) hUBB_cJ)
  have hTS_cJ : Small cJ (fun u => tSeedC (P.q u.x) (Depth.kk (P.q u.x) - u.i)) :=
    Small.add (Small.mul (Small.add (Small.of_le_mul 6 hT_cJ (fun _ => le_rfl)) (Small.const 1)) hUBB_cJ)
      (Small.const 2)
  let gMu : Gen cJ (fun u =>
      valOfFinVec (fun k : Fin 2 =>
        valOfNat (wRoot (P.q u.x) (P.L u.x)
          (walshPhiOfLev (levWiresNodeAt (P.q u.x) (P.hq u.x) (P.L u.x) u.i (Nat.lt_succ_iff.mp u.hi))
            (.inl (.inl k))))) _root_.id) :=
    congr (iotaRange gWBase (constNat 2) (Small.const 2)) (fun u => by
      simp only [valOfFinVec, valOfList]
      congr 1; apply List.map_congr_left; intro k _
      rw [(walshPhiOfLev_offsets (P.q u.x) (P.hq u.x) (P.L u.x) u.i (Nat.lt_succ_iff.mp u.hi)).1 k])
  let gSeed : Gen cJ (fun u =>
      valOfFinVec (fun i : Fin (rSeedC (P.q u.x) (Depth.kk (P.q u.x) - u.i)) =>
        valOfNat (wRoot (P.q u.x) (P.L u.x)
          (walshPhiOfLev (levWiresNodeAt (P.q u.x) (P.hq u.x) (P.L u.x) u.i (Nat.lt_succ_iff.mp u.hi))
            (.inl (.inr (.inl i)))))) _root_.id) :=
    congr (iotaRange (addNat gWBase (constNat 2)) gRS hRS_cJ) (fun u => by
      simp only [valOfFinVec, valOfList]
      congr 1; apply List.map_congr_left; intro i _
      rw [(walshPhiOfLev_offsets (P.q u.x) (P.hq u.x) (P.L u.x) u.i (Nat.lt_succ_iff.mp u.hi)).2.1 i])
  let gData : Gen cJ (fun u =>
      valOfFinVec (fun b : Fin (Round.uB (P.q u.x) (Depth.kk (P.q u.x) - u.i) +
          Round.bB (P.q u.x) (Depth.kk (P.q u.x) - u.i)) =>
        valOfNat (wRoot (P.q u.x) (P.L u.x)
          (walshPhiOfLev (levWiresNodeAt (P.q u.x) (P.hq u.x) (P.L u.x) u.i (Nat.lt_succ_iff.mp u.hi))
            (.inl (.inr (.inr (eWC (P.hq u.x) (by omega) (finSumFinEquiv.symm b)))))))) _root_.id) :=
    congr (iotaRange gTD gUBB hUBB_cJ) (fun u => by
      simp only [valOfFinVec, valOfList]
      congr 1; apply List.map_congr_left; intro b _
      rw [(walshPhiOfLev_offsets (P.q u.x) (P.hq u.x) (P.L u.x) u.i (Nat.lt_succ_iff.mp u.hi)).2.2.1 b])
  let gSw : Gen cJ (fun u =>
      valOfFinVec (fun t : Fin (tSeedC (P.q u.x) (Depth.kk (P.q u.x) - u.i)) =>
        valOfNat (wRoot (P.q u.x) (P.L u.x)
          (walshPhiOfLev (levWiresNodeAt (P.q u.x) (P.hq u.x) (P.L u.x) u.i (Nat.lt_succ_iff.mp u.hi))
            (.inr t)))) _root_.id) :=
    congr (iotaRange (addNat (addNat gWBase (constNat 2)) gRS) gTS hTS_cJ) (fun u => by
      simp only [valOfFinVec, valOfList]
      congr 1; apply List.map_congr_left; intro t _
      rw [(walshPhiOfLev_offsets (P.q u.x) (P.hq u.x) (P.L u.x) u.i (Nat.lt_succ_iff.mp u.hi)).2.2.2 t])
  let gBody : Gen cJ (fun u =>
      gateListValOf (wRoot (P.q u.x) (P.L u.x))
        ((polyWalshGatesC (P.q u.x) (P.hq u.x) (Depth.kk (P.q u.x) - u.i) (by omega)).map
          (Gate.map (walshPhiOfLev (levWiresNodeAt (P.q u.x) (P.hq u.x) (P.L u.x) u.i
            (Nat.lt_succ_iff.mp u.hi)))))) :=
    emitPolyWalshGatesC (Γ := cJ)
      (q := fun u => P.q u.x) (h := fun u => Depth.kk (P.q u.x) - u.i)
      (fun u => P.hq u.x) (fun u => by omega)
      (w := fun u => wRoot (P.q u.x) (P.L u.x))
      (φ := fun u => walshPhiOfLev (levWiresNodeAt (P.q u.x) (P.hq u.x) (P.L u.x) u.i
        (Nat.lt_succ_iff.mp u.hi)))
      (fun u => wRoot_injective _ _)
      (fun u => walshPhiOfLev_injective _)
      gQ_cJ gH_cJ hT_cJ gMaskH gMu gSeed gData gSw
  congr
    (tabulate (fun x => Depth.kk (P.q x) + 1)
      (fun x j =>
        gateListValOf (wRoot (P.q x) (P.L x))
          ((polyWalshGatesC (P.q x) (P.hq x) (Depth.kk (P.q x) - j.1) (by omega)).map
            (Gate.map (walshPhiOfLev (levWiresNodeAt (P.q x) (P.hq x) (P.L x) j.1
              (Nat.lt_succ_iff.mp j.2))))))
      (addNat (depthKK gQ) (constNat 1)) hKK1 gBody)
    (fun x => by
      unfold allPolyWalshVal
      rw [valOfFinVec_id_left, valOfFinVec_id_eq])

end Gen

end Pass1bPolyWalsh

/-! ## Section 5 (Pass 2): `allDescs`, `pathSubIdx`, and Bottom-Up `allMats` -/

section Pass2Tables

/-! ### 4.1: Sub-description indexing (`subCount`, `subDescAt`, `allDescsVal`) -/

/-- Number of sub-descriptions at depth `j ≤ kk q`: `2 ^ (2 * Depth.pre q j)`. -/
def subCount (q j : ℕ) : ℕ := 2 ^ (2 * Depth.pre q j)

lemma depth_pre_succ_c6f {q j : ℕ} (hj : j < Depth.kk q) :
    Depth.pre q (j + 1) = Depth.pre q j + Depth.uu q j := by
  have h1 := Prop21.sum_uu_lt (l := q) j (le_of_lt hj)
  have h2 := Prop21.sum_uu_lt (l := q) (j + 1) hj
  rw [Finset.sum_range_succ, h1] at h2
  exact h2.symm

lemma depth_pre_add_zexp_c6f {q : ℕ} (hq : 4095 ≤ q) {j : ℕ} (hj : j ≤ Depth.kk q) :
    Depth.pre q j + Depth.zexp q j = q := by
  have hle : Depth.pre q j ≤ q := depth_pre_le_q_c6f q j hj
  unfold Depth.zexp
  rw [if_pos hj]
  omega

lemma subCount_zero (q : ℕ) : subCount q 0 = 1 := by
  simp [subCount, Depth.pre_zero]

lemma subCount_succ {q j : ℕ} (hj : j < Depth.kk q) :
    subCount q (j + 1) = subCount q j * (2 ^ Depth.uu q j * 2 ^ Depth.uu q j) := by
  unfold subCount
  rw [depth_pre_succ_c6f hj, Nat.mul_add, pow_add, two_mul (Depth.uu q j), pow_add]

lemma subCount_le_sq {q j : ℕ} (hj : j ≤ Depth.kk q) :
    subCount q j ≤ (2 ^ q) ^ 2 := by
  unfold subCount
  rw [← pow_mul, mul_comm q 2]
  exact Nat.pow_le_pow_right (by norm_num) (Nat.mul_le_mul_left 2 (depth_pre_le_q_c6f q j hj))

lemma subCount_mul_zexp_sq {q : ℕ} (hq : 4095 ≤ q) {j : ℕ} (hj : j ≤ Depth.kk q) :
    subCount q j * (2 ^ Depth.zexp q j) ^ 2 = (2 ^ q) ^ 2 := by
  unfold subCount
  rw [← pow_mul, mul_comm (Depth.zexp q j) 2, ← pow_add, ← Nat.mul_add,
    depth_pre_add_zexp_c6f hq hj, mul_comm 2 q, pow_mul]

lemma shp_R_kk_sub {q j : ℕ} (hj : j < Depth.kk q) :
    (Round.shp q).R (Depth.kk q - j) = 2 ^ Depth.uu q j := by
  simp only [Round.shp, Round.uB]
  congr 2; omega

lemma valOfFDesc_cast {q h₁ h₂ : ℕ} (heq : h₁ = h₂) (d : Round.FDesc (polyWalshFamC q) h₁) :
    valOfFDesc h₂ (heq ▸ d) = valOfFDesc h₁ d := by
  subst heq; rfl

/-- Explicit dependent height cast on `Round.FDesc` avoiding inline `▸` motive inference. -/
def castFDesc {q h₁ h₂ : ℕ} (heq : h₁ = h₂) (d : Round.FDesc (polyWalshFamC q) h₁) :
    Round.FDesc (polyWalshFamC q) h₂ :=
  heq ▸ d

private lemma list_ofFn_append_last {α : Type*} (n : ℕ) (f : ℕ → α) :
    (List.ofFn fun i : Fin n => f i.1) ++ [f n] = List.ofFn fun i : Fin (n + 1) => f i.1 := by
  rw [List.ofFn_succ', List.concat_eq_append]; rfl

/-- Canonical flattened sub-description at depth `j ≤ kk q` (height `kk q + 1 - j`). -/
def subDescAt (q : ℕ) (hq : 4095 ≤ q)
    (d : Round.FDesc (polyWalshFamC q) (Depth.kk q + 1)) :
    (j : ℕ) → j ≤ Depth.kk q → Fin (subCount q j) →
      Round.FDesc (polyWalshFamC q) (Depth.kk q + 1 - j)
  | 0, _, _ => d
  | j + 1, hj, idx =>
      let R := 2 ^ Depth.uu q j
      have hsub : subCount q (j + 1) = subCount q j * (R * R) := subCount_succ (by omega)
      let p := finProdFinEquiv.symm (finCongr hsub idx)
      let rc := finProdFinEquiv.symm p.2
      have hH : Depth.kk q + 1 - j = (Depth.kk q + 1 - (j + 1)) + 1 := by omega
      let parent : Round.FDesc (polyWalshFamC q) ((Depth.kk q + 1 - (j + 1)) + 1) :=
        hH ▸ subDescAt q hq d j (by omega) p.1
      have hR : R = (Round.shp q).R (Depth.kk q + 1 - (j + 1)) := by
        have h1 : Depth.kk q + 1 - (j + 1) = Depth.kk q - j := by omega
        rw [h1, shp_R_kk_sub (by omega)]
      parent.2 (finCongr hR rc.1, finCongr hR rc.2)

lemma valOfFDesc_subDescAt_succ (q : ℕ) (hq : 4095 ≤ q)
    (d : Round.FDesc (polyWalshFamC q) (Depth.kk q + 1))
    {j : ℕ} (hj : j < Depth.kk q) (idx : Fin (subCount q (j + 1))) :
    let R := 2 ^ Depth.uu q j
    let pIdx := idx.1 / (R * R)
    let rem := idx.1 % (R * R)
    let r := rem / R
    let c := rem % R
    valOfFDesc (Depth.kk q + 1 - (j + 1)) (subDescAt q hq d (j + 1) hj idx) =
      Gen.valGetD
        (Gen.valGetD
          (Gen.valGetD
            (valOfFDesc (Depth.kk q + 1 - j)
              (subDescAt q hq d j (le_of_lt hj) ⟨pIdx, by
                have hsub := subCount_succ (q := q) hj
                exact (Nat.div_lt_iff_lt_mul (by positivity : 0 < R * R)).2 (hsub ▸ idx.2)⟩))
            2)
          r)
        c := by
  intro R pIdx rem r c
  have hsub : subCount q (j + 1) = subCount q j * (R * R) := subCount_succ hj
  have hH : Depth.kk q + 1 - j = (Depth.kk q + 1 - (j + 1)) + 1 := by omega
  have hR : R = (Round.shp q).R (Depth.kk q + 1 - (j + 1)) := by
    have h1 : Depth.kk q + 1 - (j + 1) = Depth.kk q - j := by omega
    rw [h1, shp_R_kk_sub hj]
  have hp1 : (finProdFinEquiv.symm (finCongr hsub idx)).1 =
      ⟨pIdx, (Nat.div_lt_iff_lt_mul (by positivity : 0 < R * R)).2 (hsub ▸ idx.2)⟩ := by
    apply Fin.ext; simp [pIdx, finProdFinEquiv_symm_apply, Fin.divNat]
  have hrc1 : (finProdFinEquiv.symm (finProdFinEquiv.symm (finCongr hsub idx)).2).1.1 = r := by
    simp [r, rem, finProdFinEquiv_symm_apply, Fin.divNat, Fin.modNat]
  have hrc2 : (finProdFinEquiv.symm (finProdFinEquiv.symm (finCongr hsub idx)).2).2.1 = c := by
    simp [c, rem, finProdFinEquiv_symm_apply, Fin.modNat]
  have hrlt : r < (Round.shp q).R (Depth.kk q + 1 - (j + 1)) := by
    rw [← hrc1, ← hR]; exact (finProdFinEquiv.symm _).1.2
  have hclt : c < (Round.shp q).R (Depth.kk q + 1 - (j + 1)) := by
    rw [← hrc2, ← hR]; exact (finProdFinEquiv.symm _).2.2
  rw [← valOfFDesc_cast hH]
  set parent : Round.FDesc (polyWalshFamC q) ((Depth.kk q + 1 - (j + 1)) + 1) :=
    hH ▸ subDescAt q hq d j (le_of_lt hj) ⟨pIdx, _⟩
  have hpar : (hH ▸ subDescAt q hq d j (le_of_lt hj) (finProdFinEquiv.symm (finCongr hsub idx)).1 :
      Round.FDesc (polyWalshFamC q) ((Depth.kk q + 1 - (j + 1)) + 1)) = parent := by
    rw [hp1]
  have hsub_eq : subDescAt q hq d (j + 1) hj idx =
      parent.2 (⟨r, hrlt⟩, ⟨c, hclt⟩) := by
    simp only [subDescAt]
    rw [hpar]
    congr 1
  rw [hsub_eq]
  simp only [valOfFDesc, valOfTriple, Gen.valGetD_arr, List.getD_cons_succ, List.getD_cons_zero]
  rw [Gen.valGetD_valOfFinVec _ _ r hrlt]
  dsimp only [id]
  rw [Gen.valGetD_valOfFinVec _ _ c hclt]

/-- One depth row of `allDescs`: `[y ↦ [s ↦ valOfFDesc (kk q + 1 - j) (subDescAt (xs y) j s)]]`. -/
noncomputable def allDescsRow (q : ℕ) (hq : 4095 ≤ q) (L : ℕ)
    (xs : Bits (Fin L) → Round.FDesc (polyWalshFamC q) (Depth.kk q + 1))
    (j : ℕ) (hj : j ≤ Depth.kk q) : Val :=
  valOfFinVec
    (fun y : Fin (2 ^ L) =>
      valOfFinVec
        (fun s : Fin (subCount q j) =>
          valOfFDesc (Depth.kk q + 1 - j) (subDescAt q hq (xs (Prop21.bitsEquivFin L y)) j hj s))
        _root_.id)
    _root_.id

/-- Prefix of `t` depth rows (`t ≤ kk q + 1`) built by the top-down `allDescs` scan. -/
noncomputable def allDescsPrefix (q : ℕ) (hq : 4095 ≤ q) (L : ℕ)
    (xs : Bits (Fin L) → Round.FDesc (polyWalshFamC q) (Depth.kk q + 1))
    (t : ℕ) (ht : t ≤ Depth.kk q + 1) : Val :=
  Val.arr (List.ofFn fun j : Fin t => allDescsRow q hq L xs j.1 (by omega))

/-- Full `(kk q + 1)`-depth `allDescs` table. -/
noncomputable def allDescsVal (q : ℕ) (hq : 4095 ≤ q) (L : ℕ)
    (xs : Bits (Fin L) → Round.FDesc (polyWalshFamC q) (Depth.kk q + 1)) : Val :=
  valOfFinVec (fun j : Fin (Depth.kk q + 1) => allDescsRow q hq L xs j.1 (Nat.lt_succ_iff.mp j.2)) _root_.id

lemma allDescsPrefix_full (q : ℕ) (hq : 4095 ≤ q) (L : ℕ)
    (xs : Bits (Fin L) → Round.FDesc (polyWalshFamC q) (Depth.kk q + 1)) :
    allDescsPrefix q hq L xs (Depth.kk q + 1) le_rfl = allDescsVal q hq L xs := by
  unfold allDescsPrefix allDescsVal
  rw [Gen.valOfFinVec_id_eq]

/-- Computable top-down flattening of `xsArr` (array of `2 ^ L` encoded `FDesc`s) at depth `j`. -/
def descTreeRow (q L : ℕ) (xsArr : Val) : ℕ → Val
  | 0 =>
      valOfFinVec (fun y : Fin (2 ^ L) => Val.arr [Gen.valGetD xsArr y.1]) _root_.id
  | j + 1 =>
      let prev := descTreeRow q L xsArr j
      let R := 2 ^ Depth.uu q j
      valOfFinVec
        (fun y : Fin (2 ^ L) =>
          let prevY := Gen.valGetD prev y.1
          valOfFinVec
            (fun s : Fin (subCount q (j + 1)) =>
              let pIdx := s.1 / (R * R)
              let rem := s.1 % (R * R)
              Gen.valGetD (Gen.valGetD (Gen.valGetD (Gen.valGetD prevY pIdx) 2) (rem / R)) (rem % R))
            _root_.id)
        _root_.id

/-- Computable prefix of `t` depth rows of `descTreeRow`. -/
def descTreePrefix (q L : ℕ) (xsArr : Val) (t : ℕ) : Val :=
  Val.arr (List.ofFn fun j : Fin t => descTreeRow q L xsArr j.1)

/-- Computable full `(kk q + 1)`-depth flattened `FDesc` table. -/
def descTreeVal (q L : ℕ) (xsArr : Val) : Val :=
  valOfFinVec (fun j : Fin (Depth.kk q + 1) => descTreeRow q L xsArr j.1) _root_.id

lemma descTreePrefix_full (q L : ℕ) (xsArr : Val) :
    descTreePrefix q L xsArr (Depth.kk q + 1) = descTreeVal q L xsArr := by
  unfold descTreePrefix descTreeVal
  rw [Gen.valOfFinVec_id_eq]

lemma descTreeRow_eq_allDescsRow (q : ℕ) (hq : 4095 ≤ q) (L : ℕ)
    (xs : Bits (Fin L) → Round.FDesc (polyWalshFamC q) (Depth.kk q + 1))
    (xsArr : Val)
    (hxs : xsArr = valOfFinVec (valOfFDesc (Depth.kk q + 1)) (xs ∘ Prop21.bitsEquivFin L)) :
    ∀ (j : ℕ) (hj : j ≤ Depth.kk q),
      descTreeRow q L xsArr j = allDescsRow q hq L xs j hj
  | 0, _ => by
      unfold descTreeRow allDescsRow
      rw [Gen.valOfFinVec_id_eq, Gen.valOfFinVec_id_eq]
      congr 1; apply List.ext_getElem
      · simp
      · intro y hy1 hy2
        simp only [List.getElem_ofFn, Gen.valOfFinVec_id_eq]
        have hy : y < 2 ^ L := by simpa using hy1
        rw [hxs, Gen.valGetD_valOfFinVec _ _ y hy]
        dsimp only [Function.comp_def]
        congr 1
        have h1 : subCount q 0 = 1 := subCount_zero q
        apply List.ext_getElem
        · simp [h1]
        · intro s hs1 hs2
          simp only [List.getElem_singleton, List.getElem_ofFn, subDescAt, Nat.sub_zero]
  | j + 1, hj => by
      have ih := descTreeRow_eq_allDescsRow q hq L xs xsArr hxs j (by omega)
      unfold descTreeRow allDescsRow
      rw [Gen.valOfFinVec_id_eq, Gen.valOfFinVec_id_eq]
      congr 1; apply List.ext_getElem
      · simp
      · intro y hy1 hy2
        have hy : y < 2 ^ L := by simpa using hy1
        simp only [List.getElem_ofFn, Gen.valOfFinVec_id_eq]
        congr 1; apply List.ext_getElem
        · simp
        · intro s hs1 hs2
          have hs : s < subCount q (j + 1) := by simpa using hs1
          simp only [List.getElem_ofFn]
          rw [ih]
          unfold allDescsRow
          rw [Gen.valGetD_valOfFinVec _ _ y hy]
          dsimp only [_root_.id]
          have hsub := subCount_succ (q := q) (by omega : j < Depth.kk q)
          have hRpos : 0 < 2 ^ Depth.uu q j * 2 ^ Depth.uu q j := by positivity
          have hpLt : s / (2 ^ Depth.uu q j * 2 ^ Depth.uu q j) < subCount q j :=
            (Nat.div_lt_iff_lt_mul hRpos).2 (hsub ▸ hs)
          rw [Gen.valGetD_valOfFinVec _ _ _ hpLt]
          dsimp only [_root_.id]
          exact (valOfFDesc_subDescAt_succ q hq (xs (Prop21.bitsEquivFin L ⟨y, hy⟩))
            (by omega) ⟨s, hs⟩).symm

lemma descTreePrefix_eq_allDescsPrefix (q : ℕ) (hq : 4095 ≤ q) (L : ℕ)
    (xs : Bits (Fin L) → Round.FDesc (polyWalshFamC q) (Depth.kk q + 1))
    (xsArr : Val)
    (hxs : xsArr = valOfFinVec (valOfFDesc (Depth.kk q + 1)) (xs ∘ Prop21.bitsEquivFin L))
    (t : ℕ) (ht : t ≤ Depth.kk q + 1) :
    descTreePrefix q L xsArr t = allDescsPrefix q hq L xs t ht := by
  unfold descTreePrefix allDescsPrefix
  congr 1; apply List.ext_getElem
  · simp
  · intro j hj1 _
    have hj : j < t := by simpa using hj1
    simp only [List.getElem_ofFn]
    exact descTreeRow_eq_allDescsRow q hq L xs xsArr hxs j (by omega)

lemma descTreeVal_eq_allDescsVal (q : ℕ) (hq : 4095 ≤ q) (L : ℕ)
    (xs : Bits (Fin L) → Round.FDesc (polyWalshFamC q) (Depth.kk q + 1))
    (xsArr : Val)
    (hxs : xsArr = valOfFinVec (valOfFDesc (Depth.kk q + 1)) (xs ∘ Prop21.bitsEquivFin L)) :
    descTreeVal q L xsArr = allDescsVal q hq L xs := by
  rw [← descTreePrefix_full, ← allDescsPrefix_full]
  exact descTreePrefix_eq_allDescsPrefix q hq L xs xsArr hxs (Depth.kk q + 1) le_rfl

lemma bitLen_allDescsRow_le (q : ℕ) (hq : 4095 ≤ q) (L : ℕ)
    (xs : Bits (Fin L) → Round.FDesc (polyWalshFamC q) (Depth.kk q + 1))
    (j : ℕ) (hj : j ≤ Depth.kk q) :
    (allDescsRow q hq L xs j hj).bitLen ≤
      1 + 2 ^ L * (2 + (6 * q + 95) * (2 ^ q) ^ 2) := by
  unfold allDescsRow
  have hkk : Depth.kk q + 1 - j ≤ q + 1 := by
    have := kk_succ_le q; omega
  have hsq : subCount q j * (2 ^ Round.bB q (Depth.kk q + 1 - j)) ^ 2 = (2 ^ q) ^ 2 := by
    have hb : Round.bB q (Depth.kk q + 1 - j) = Depth.zexp q j := by
      unfold Round.bB; congr 1; omega
    rw [hb]
    exact subCount_mul_zexp_sq hq hj
  have hsub_le : subCount q j ≤ (2 ^ q) ^ 2 := subCount_le_sq hj
  have hinner : ∀ y : Fin (2 ^ L),
      (valOfFinVec
        (fun s : Fin (subCount q j) =>
          valOfFDesc (Depth.kk q + 1 - j) (subDescAt q hq (xs (Prop21.bitsEquivFin L y)) j hj s))
        _root_.id).bitLen ≤ 1 + (6 * q + 95) * (2 ^ q) ^ 2 := fun y => by
    have h1 := BitWhile.bitLen_valOfFinVec_le
      (enc := fun s : Fin (subCount q j) =>
        valOfFDesc (Depth.kk q + 1 - j) (subDescAt q hq (xs (Prop21.bitsEquivFin L y)) j hj s))
      (f := _root_.id)
      (B := (85 + 5 * (Depth.kk q + 1 - j)) * (2 ^ Round.bB q (Depth.kk q + 1 - j)) ^ 2)
      (fun s => bitLen_valOfFDesc_le hq (Depth.kk q + 1 - j) (by omega) _)
    refine h1.trans ?_
    have hexp : subCount q j * (1 + (85 + 5 * (Depth.kk q + 1 - j)) *
        (2 ^ Round.bB q (Depth.kk q + 1 - j)) ^ 2) =
        subCount q j + (85 + 5 * (Depth.kk q + 1 - j)) *
          (subCount q j * (2 ^ Round.bB q (Depth.kk q + 1 - j)) ^ 2) := by ring
    rw [hexp, hsq]
    have hcoef : 85 + 5 * (Depth.kk q + 1 - j) ≤ 6 * q + 94 := by omega
    have hmul := Nat.mul_le_mul_right ((2 ^ q) ^ 2) hcoef
    nlinarith
  have h2 := BitWhile.bitLen_valOfFinVec_le
    (enc := fun y : Fin (2 ^ L) =>
      valOfFinVec
        (fun s : Fin (subCount q j) =>
          valOfFDesc (Depth.kk q + 1 - j) (subDescAt q hq (xs (Prop21.bitsEquivFin L y)) j hj s))
        _root_.id)
    (f := _root_.id)
    (B := 1 + (6 * q + 95) * (2 ^ q) ^ 2)
    hinner
  refine h2.trans ?_
  have heq : 1 + (1 + (6 * q + 95) * (2 ^ q) ^ 2) = 2 + (6 * q + 95) * (2 ^ q) ^ 2 := by omega
  rw [heq]

lemma bitLen_allDescsPrefix_le (q : ℕ) (hq : 4095 ≤ q) (L : ℕ)
    (xs : Bits (Fin L) → Round.FDesc (polyWalshFamC q) (Depth.kk q + 1))
    (t : ℕ) (ht : t ≤ Depth.kk q + 1) :
    (allDescsPrefix q hq L xs t ht).bitLen ≤
      1 + (q + 1) * (2 + 2 ^ L * (2 + (6 * q + 95) * (2 ^ q) ^ 2)) := by
  have ht_le : t ≤ q + 1 := ht.trans (kk_succ_le q)
  have h1 := BitWhile.bitLen_valOfFinVec_le
    (enc := fun j : Fin t => allDescsRow q hq L xs j.1 (by omega))
    (f := _root_.id)
    (B := 1 + 2 ^ L * (2 + (6 * q + 95) * (2 ^ q) ^ 2))
    (fun j => bitLen_allDescsRow_le q hq L xs j.1 (by omega))
  rw [Gen.valOfFinVec_id_eq] at h1
  refine h1.trans ?_
  have heq : 1 + (1 + 2 ^ L * (2 + (6 * q + 95) * (2 ^ q) ^ 2)) =
      2 + 2 ^ L * (2 + (6 * q + 95) * (2 ^ q) ^ 2) := by omega
  rw [heq]
  exact Nat.add_le_add_left (Nat.mul_le_mul_right _ ht_le) 1

namespace Gen

/-- Pass 2a: emit `descTreeVal` top-down in `Depth.kk q` scan steps (100% computable). -/
def emitAllDescs {Γ : GenCtx} (P : SelParam Γ) :
    Gen Γ (fun x => descTreeVal (P.q x) (P.L x) (P.xsArr x)) :=
  let gQ := selQ P
  let gL := selL P
  let gXs := selXsArr P
  have hKK : Small Γ (fun x => Depth.kk (P.q x)) := small_selKK P
  have h2L : Small Γ (fun x => 2 ^ P.L x) := small_selTwoPowL P
  have hL : Small Γ P.L := small_selL P
  let g2L : Gen Γ (fun x => valOfNat (2 ^ P.L x)) :=
    congr (shiftLNat (constNat 1) gL hL) (fun x => by simp)
  let gRow0 : Gen Γ (fun x => descTreeRow (P.q x) (P.L x) (P.xsArr x) 0) :=
    congr
      (tabulate (fun x => 2 ^ P.L x)
        (fun x y => Val.arr [valGetD (P.xsArr x) y.1])
        g2L h2L
        (arr1 (getValD (liftFin gXs) finIdx)))
      (fun x => by
        rw [valOfFinVec_id_left]
        unfold descTreeRow
        rw [valOfFinVec_id_eq])
  let gInit : Gen Γ (fun x => descTreePrefix (P.q x) (P.L x) (P.xsArr x) 1) :=
    congr (arr1 gRow0) (fun x => by
      unfold descTreePrefix
      simp [List.ofFn_succ, List.ofFn_zero])
  have hStateSmall : ∃ c, ∀ x j, j ≤ Depth.kk (P.q x) →
      (descTreePrefix (P.q x) (P.L x) (P.xsArr x) (j + 1)).bitLen ≤
        polyBd c (Γ.size x) := by
    have hbd : Small Γ (fun x =>
        1 + (P.q x + 1) * (2 + 2 ^ P.L x * (2 + (6 * P.q x + 95) * (2 ^ P.q x) ^ 2))) :=
      Small.add (Small.const 1)
        (Small.mul (Small.add (small_selQ P) (Small.const 1))
          (Small.add (Small.const 2)
            (Small.mul h2L
              (Small.add (Small.const 2)
                (Small.mul (Small.add (Small.of_le_mul 6 (small_selQ P) (fun _ => le_rfl)) (Small.const 95))
                  (Small.pow_const (small_selTwoPowQ P) 2))))))
    rcases hbd with ⟨c, hc⟩
    refine ⟨c, fun x j hj => ?_⟩
    rw [descTreePrefix_eq_allDescsPrefix (P.q x) (P.hq x) (P.L x) (P.xs x) (P.xsArr x) (P.hxsArr x) (j + 1) (by omega)]
    exact (bitLen_allDescsPrefix_le (P.q x) (P.hq x) (P.L x) (P.xs x) (j + 1) (by omega)).trans (hc x)
  let gScan :=
    scan (fun x => Depth.kk (P.q x))
      (fun x j => descTreePrefix (P.q x) (P.L x) (P.xsArr x) (j + 1))
      (depthKK gQ) hKK
      gInit
      hStateSmall
      (let sc := scanStepCtx Γ (fun x => Depth.kk (P.q x))
          (fun x j => descTreePrefix (P.q x) (P.L x) (P.xsArr x) (j + 1)) hKK hStateSmall
       have h2L_sc : Small sc (fun z => 2 ^ P.L z.x) := small_liftScan' h2L
       have hQ_sc : Small sc (fun z => P.q z.x) := small_liftScan' (small_selQ P)
       have h2Q_sc : Small sc (fun z => 2 ^ P.q z.x) := small_liftScan' (small_selTwoPowQ P)
       have hIdx1_sc : Small sc (fun z => z.i + 1) :=
         Small.mono (Small.add hQ_sc (Small.const 1)) (fun z => by
           have h1 := kk_succ_le (P.q z.x); have h2 := z.hi; omega)
       have hPre_sc : Small sc (fun z => Depth.pre (P.q z.x) (z.i + 1)) :=
         Small.mono hQ_sc (fun z => depth_pre_le_q_c6f (P.q z.x) (z.i + 1) (Nat.succ_le_of_lt z.hi))
       have hUU_sc : Small sc (fun z => Depth.uu (P.q z.x) z.i) :=
         Small.mono hQ_sc (fun z => depth_uu_le_c6f (P.q z.x) z.i)
       have hSub_sc : Small sc (fun z => subCount (P.q z.x) (z.i + 1)) :=
         Small.mono (Small.pow_const h2Q_sc 2) (fun z => subCount_le_sq (Nat.succ_le_of_lt z.hi))
       let gQ_sc := liftScan gQ
       let g2L_sc := liftScan g2L
       let gR : Gen sc (fun z => valOfNat (2 ^ Depth.uu (P.q z.x) z.i)) :=
         congr (shiftLNat (constNat 1) (depthUU gQ_sc scanIdx) hUU_sc) (fun z => by simp)
       let gR2 : Gen sc (fun z => valOfNat (2 ^ Depth.uu (P.q z.x) z.i * 2 ^ Depth.uu (P.q z.x) z.i)) :=
         mulNat gR gR
       let gSubNext : Gen sc (fun z => valOfNat (subCount (P.q z.x) (z.i + 1))) :=
         congr (shiftLNat (constNat 1) (mulNat (constNat 2) (depthPre gQ_sc (addNat scanIdx (constNat 1)) hIdx1_sc))
             (Small.of_le_mul 2 hPre_sc (fun _ => le_rfl)))
           (fun z => by simp [subCount])
       let gPrevRow : Gen sc (fun z => descTreeRow (P.q z.x) (P.L z.x) (P.xsArr z.x) z.i) :=
         congr (getValD scanState scanIdx) (fun z => by
           unfold descTreePrefix
           rw [valGetD_arr, List.getD_eq_getElem?_getD,
             List.getElem?_eq_getElem (by simp), Option.getD_some, List.getElem_ofFn])
       let cY := finArgCtx sc (fun z => 2 ^ P.L z.x) h2L_sc
       have hSub_cY : Small cY (fun u => subCount (P.q u.x.x) (u.x.i + 1)) := small_liftFin h2L_sc hSub_sc
       let gNextRow : Gen sc (fun z => descTreeRow (P.q z.x) (P.L z.x) (P.xsArr z.x) (z.i + 1)) :=
         congr
           (tabulate (Γ := sc) (fun z => 2 ^ P.L z.x)
             (fun z y =>
               let prevY := valGetD (descTreeRow (P.q z.x) (P.L z.x) (P.xsArr z.x) z.i) y.1
               let R := 2 ^ Depth.uu (P.q z.x) z.i
               valOfFinVec
                 (fun s : Fin (subCount (P.q z.x) (z.i + 1)) =>
                   let pIdx := s.1 / (R * R)
                   let rem := s.1 % (R * R)
                   valGetD (valGetD (valGetD (valGetD prevY pIdx) 2) (rem / R)) (rem % R))
                 _root_.id)
             g2L_sc h2L_sc
             (let gPrevY := getValD (liftFin gPrevRow) finIdx
              congr
                (tabulate (Γ := cY) (fun u => subCount (P.q u.x.x) (u.x.i + 1))
                  (fun u s =>
                    let prevY := valGetD (descTreeRow (P.q u.x.x) (P.L u.x.x) (P.xsArr u.x.x) u.x.i) u.i
                    let R := 2 ^ Depth.uu (P.q u.x.x) u.x.i
                    let pIdx := s.1 / (R * R)
                    let rem := s.1 % (R * R)
                    valGetD (valGetD (valGetD (valGetD prevY pIdx) 2) (rem / R)) (rem % R))
                  (liftFin gSubNext) hSub_cY
                  (let gR_s := liftFin (liftFin gR)
                   let gR2_s := liftFin (liftFin gR2)
                   let gPIdx := divNat finIdx gR2_s
                   let gRem := modNat finIdx gR2_s
                   let gRC := divNat gRem gR_s
                   let gCC := modNat gRem gR_s
                   getValD (getValD (getValD (getValD (liftFin gPrevY) gPIdx) (constNat 2)) gRC) gCC))
                (fun u => by rw [valOfFinVec_id_left, valOfFinVec_id_eq])))
           (fun z => by
             rw [valOfFinVec_id_left]
             conv_rhs => unfold descTreeRow
             rw [valOfFinVec_id_eq])
       congr (pushArr scanState gNextRow) (fun z => by
         unfold descTreePrefix
         congr 1
         exact list_ofFn_append_last (z.i + 1) (fun j => descTreeRow (P.q z.x) (P.L z.x) (P.xsArr z.x) j)))
  congr gScan (fun x => descTreePrefix_full (P.q x) (P.L x) (P.xsArr x))

end Gen

/-! ### 4.2: Path-to-sub-description index table (`numPaths`, `pathProgAt`, `pathSubIdxAt`) -/

/-- Number of distinct slot paths reaching depth `j`: `∏_{i < j} 2 ^ hcL q (kk q - i)`. -/
def numPaths (q : ℕ) : ℕ → ℕ
  | 0 => 1
  | j + 1 => numPaths q j * 2 ^ Round.hcL q (Depth.kk q - j)

lemma numPaths_pos (q : ℕ) : ∀ j, 0 < numPaths q j
  | 0 => by simp [numPaths]
  | j + 1 => Nat.mul_pos (numPaths_pos q j) (Nat.two_pow_pos _)

lemma numPaths_le_twoPow_pre {q : ℕ} (hq : 4095 ≤ q) :
    ∀ j ≤ Depth.kk q, numPaths q j ≤ 2 ^ Depth.pre q j
  | 0, _ => by simp [numPaths, Depth.pre_zero]
  | j + 1, hj => by
      have ih := numPaths_le_twoPow_pre hq j (by omega)
      have hhc : Round.hcL q (Depth.kk q - j) ≤ Depth.uu q j := by
        have h2 : Depth.kk q - (Depth.kk q - j) = j := by omega
        have h3 : Round.uB q (Depth.kk q - j) = Depth.uu q j := by
          unfold Round.uB; rw [h2]
        have h4 : Round.hcL q (Depth.kk q - j) + Round.jcL q (Depth.kk q - j) = Round.uB q (Depth.kk q - j) :=
          Round.hc_add_jc hq _
        omega
      rw [numPaths, depth_pre_succ_c6f (by omega), pow_add]
      exact Nat.mul_le_mul ih (Nat.pow_le_pow_right (by norm_num) hhc)

lemma numPaths_mul_twoPow_linAt {q : ℕ} (hq : 4095 ≤ q) :
    ∀ j ≤ Depth.kk q, numPaths q j * 2 ^ linAt q j = 2 ^ j * subCount q j
  | 0, _ => by simp [numPaths, linAt, subCount_zero]
  | j + 1, hj => by
      have ih := numPaths_mul_twoPow_linAt hq j (by omega)
      have hH : Depth.kk q - j ≤ Depth.kk q := Nat.sub_le _ _
      have hprod := Prop21.two_pow_hcL_mul_two_pow_addrExp hq hH
      have hsub2 : Depth.kk q - (Depth.kk q - j) = j := by omega
      rw [hsub2] at hprod
      have h2u : 2 ^ (2 * Depth.uu q j) = 2 ^ Depth.uu q j * 2 ^ Depth.uu q j := by
        rw [two_mul, pow_add]
      rw [numPaths, linAt, pow_add, pow_add, pow_one, subCount_succ (by omega), pow_succ]
      calc numPaths q j * 2 ^ Round.hcL q (Depth.kk q - j) *
            (2 ^ linAt q j * 2 * 2 ^ Prop21.addrExp q (Depth.kk q - j))
          = (numPaths q j * 2 ^ linAt q j) * 2 *
              (2 ^ Round.hcL q (Depth.kk q - j) * 2 ^ Prop21.addrExp q (Depth.kk q - j)) := by ring
        _ = (2 ^ j * subCount q j) * 2 * (2 ^ Depth.uu q j * 2 ^ Depth.uu q j) := by
              rw [ih, hprod, h2u]
        _ = 2 ^ j * 2 * (subCount q j * (2 ^ Depth.uu q j * 2 ^ Depth.uu q j)) := by ring

lemma numPaths_mul_twoPow_linAt_le {q : ℕ} (hq : 4095 ≤ q) {j : ℕ} (hj : j ≤ Depth.kk q) :
    numPaths q j * 2 ^ linAt q j ≤ (q + 1) * (2 ^ q) ^ 2 := by
  rw [numPaths_mul_twoPow_linAt hq j hj]
  have h1 : 2 ^ j ≤ q + 1 :=
    (Nat.pow_le_pow_right (by norm_num) hj).trans (Depth.two_pow_kk_le q)
  exact Nat.mul_le_mul h1 (subCount_le_sq hj)

/-- Canonical program table `P` along slot path `π : Fin (numPaths q j)` at depth `j ≤ kk q`. -/
def pathProgAt (q : ℕ) (hq : 4095 ≤ q) (L : ℕ)
    (xs : Bits (Fin L) → Round.FDesc (polyWalshFamC q) (Depth.kk q + 1)) :
    (j : ℕ) → j ≤ Depth.kk q → Fin (numPaths q j) →
      Bits (Fin (selLr L)) → Bits (Fin (selLc L)) → Bits (Fin (linAt q j)) →
        Round.FDesc (polyWalshFamC q) (Depth.kk q + 1 - j)
  | 0, _, _ => rootPC xs
  | j + 1, hj, pi =>
      let H := Depth.kk q - j
      have hH : Depth.kk q + 1 - j = H + 1 := by omega
      have hH' : Depth.kk q + 1 - (j + 1) = H := by omega
      let p := finProdFinEquiv.symm pi
      let prevP : Bits (Fin (selLr L)) → Bits (Fin (selLc L)) → Bits (Fin (linAt q j)) →
          Round.FDesc (polyWalshFamC q) (H + 1) :=
        fun r c u => hH ▸ pathProgAt q hq L xs j (by omega) p.1 r c u
      fun r c y => hH'.symm ▸ packedChildProgC hq prevP (Prop21.colAtSlot q H p.2) r c y

/-- Pure `xs`-independent sub-description index for slot path `π` and inner bits `uIdx`. -/
def pathSubIdxAt (q : ℕ) (hq : 4095 ≤ q) :
    (j : ℕ) → j ≤ Depth.kk q → Fin (numPaths q j) → Fin (2 ^ linAt q j) → Fin (subCount q j)
  | 0, _, _, _ => ⟨0, by rw [subCount_zero]; omega⟩
  | j + 1, hj, pi, yIdx =>
      let H := Depth.kk q - j
      let A := Prop21.addrExp q H
      let R := 2 ^ Depth.uu q j
      let p := finProdFinEquiv.symm pi
      let y := Prop21.bitsEquivFin (linAt q (j + 1)) yIdx
      let xP : Bits (Fin (linAt q j + 1)) := fun i => y (Fin.castAdd A i)
      let yA : Bits (Fin A) := fun i => y (Fin.natAdd (linAt q j + 1) i)
      let uPrevIdx : Fin (2 ^ linAt q j) := (Prop21.bitsEquivFin (linAt q j)).symm (Fin.init xP)
      let oldSub : Fin (subCount q j) := pathSubIdxAt q hq j (by omega) p.1 uPrevIdx
      let col := Prop21.colAtSlot q H p.2 (xP (Fin.last (linAt q j)))
      let alt := (Prop21.altToBits q H).symm yA
      have hR : (Round.shp q).R H = R := shp_R_kk_sub (by omega)
      let pEnc : Fin R := finCongr hR (encBLC hq H alt.1)
      let rEnc : Fin R := finCongr hR (encBLC hq H (Prog.nbr col alt.1 alt.2))
      have hsub : subCount q (j + 1) = subCount q j * (R * R) := subCount_succ (by omega)
      (finCongr hsub).symm (finProdFinEquiv (oldSub, finProdFinEquiv (pEnc, rEnc)))

/-- Every path's `pathProgAt` evaluates to `subDescAt` indexed by `pathSubIdxAt` (independent of `(r, c)`). -/
theorem pathProgAt_eq_subDescAt (q : ℕ) (hq : 4095 ≤ q) (L : ℕ)
    (xs : Bits (Fin L) → Round.FDesc (polyWalshFamC q) (Depth.kk q + 1)) :
    ∀ (j : ℕ) (hj : j ≤ Depth.kk q) (pi : Fin (numPaths q j))
      (r : Bits (Fin (selLr L))) (c : Bits (Fin (selLc L))) (u : Bits (Fin (linAt q j))),
      pathProgAt q hq L xs j hj pi r c u =
        subDescAt q hq (rootPC xs r c Fin.elim0) j hj
          (pathSubIdxAt q hq j hj pi ((Prop21.bitsEquivFin (linAt q j)).symm u))
  | 0, _, _, r, c, u => by
      have hu : u = Fin.elim0 := funext fun x => x.elim0
      rw [hu]; rfl
  | j + 1, hj, pi, r, c, y => by
      set H := Depth.kk q - j
      set A := Prop21.addrExp q H
      set R := 2 ^ Depth.uu q j
      have hH : Depth.kk q + 1 - j = H + 1 := by omega
      have hH' : Depth.kk q + 1 - (j + 1) = H := by omega
      have hsub : subCount q (j + 1) = subCount q j * (R * R) := subCount_succ (by omega)
      have hR : (Round.shp q).R H = R := shp_R_kk_sub (by omega)
      set p := finProdFinEquiv.symm pi
      set xP : Bits (Fin (linAt q j + 1)) := fun i => y (Fin.castAdd A i)
      set yA : Bits (Fin A) := fun i => y (Fin.natAdd (linAt q j + 1) i)
      set uPrevIdx := (Prop21.bitsEquivFin (linAt q j)).symm (Fin.init xP)
      set col := Prop21.colAtSlot q H p.2 (xP (Fin.last (linAt q j)))
      set alt := (Prop21.altToBits q H).symm yA
      have ih := pathProgAt_eq_subDescAt q hq L xs j (by omega) p.1 r c (Fin.init xP)
      have hcast_eq : ∀ {a b : ℕ} (hab : a = b)
          (e1 : Depth.kk q + 1 - j = a + 1) (e2 : Depth.kk q + 1 - j = b + 1)
          (f : Round.FDesc (polyWalshFamC q) (Depth.kk q + 1 - j))
          (i₁ i₂ : Fin ((Round.shp q).R a)),
          hab ▸ (e1 ▸ f : Round.FDesc (polyWalshFamC q) (a + 1)).2 (i₁, i₂) =
            (e2 ▸ f : Round.FDesc (polyWalshFamC q) (b + 1)).2
              (finCongr (by rw [hab]) i₁, finCongr (by rw [hab]) i₂) := by
        intro a b hab; subst hab; intro _ _ _ _ _; rfl
      set idx := pathSubIdxAt q hq (j + 1) hj pi ((Prop21.bitsEquivFin (linAt q (j + 1))).symm y)
      set oldSub := pathSubIdxAt q hq j (by omega) p.1 uPrevIdx
      have hidx_eq : finProdFinEquiv.symm (finCongr hsub idx) =
          (oldSub, finProdFinEquiv (finCongr hR (encBLC hq H alt.1),
            finCongr hR (encBLC hq H (Prog.nbr col alt.1 alt.2)))) := by
        dsimp only [idx, pathSubIdxAt]
        rw [Equiv.apply_symm_apply, Equiv.symm_apply_apply]
        have hy_eq : Prop21.bitsEquivFin (linAt q (j + 1)) ((Prop21.bitsEquivFin (linAt q (j + 1))).symm y) = y :=
          Equiv.apply_symm_apply _ _
        simp only [hy_eq]
        rfl
      have hidx1 : (finProdFinEquiv.symm (finCongr hsub idx)).1 = oldSub := by
        rw [hidx_eq]
      have hidx2 : (finProdFinEquiv.symm (finProdFinEquiv.symm (finCongr hsub idx)).2).1 =
          finCongr hR (encBLC hq H alt.1) := by
        rw [hidx_eq]; simp
      have hidx3 : (finProdFinEquiv.symm (finProdFinEquiv.symm (finCongr hsub idx)).2).2 =
          finCongr hR (encBLC hq H (Prog.nbr col alt.1 alt.2)) := by
        rw [hidx_eq]; simp
      have hlhs : pathProgAt q hq L xs (j + 1) hj pi r c y =
          hH'.symm ▸ (hH ▸ subDescAt q hq (rootPC xs r c Fin.elim0) j (by omega) oldSub).2
            (encBLC hq H alt.1, encBLC hq H (Prog.nbr col alt.1 alt.2)) := by
        unfold pathProgAt packedChildProgC packedChildDescC
        dsimp only
        rw [ih]
      have hrhs : subDescAt q hq (rootPC xs r c Fin.elim0) (j + 1) hj idx =
          ((by omega : Depth.kk q + 1 - j = (Depth.kk q + 1 - (j + 1)) + 1) ▸
            subDescAt q hq (rootPC xs r c Fin.elim0) j (by omega) oldSub).2
            (finCongr (by rw [hH'.symm]) (encBLC hq H alt.1),
             finCongr (by rw [hH'.symm]) (encBLC hq H (Prog.nbr col alt.1 alt.2))) := by
        conv_lhs => unfold subDescAt
        dsimp only
        rw [hidx1, hidx2, hidx3]
        congr 1
      rw [hlhs, hrhs]
      exact hcast_eq hH'.symm hH (by omega) _ _ _

private lemma bitsEquivFin_split_general (m A : ℕ) (yIdx : Fin (2 ^ ((m + 1) + A))) :
    let y := Prop21.bitsEquivFin ((m + 1) + A) yIdx
    let xP : Bits (Fin (m + 1)) := fun i => y (Fin.castAdd A i)
    let yA : Bits (Fin A) := fun i => y (Fin.natAdd (m + 1) i)
    ((Prop21.bitsEquivFin m).symm (Fin.init xP)).1 = yIdx.1 / (2 * 2 ^ A) ∧
    xP (Fin.last m) = decide ((yIdx.1 / 2 ^ A) % 2 = 1) ∧
    ((Prop21.bitsEquivFin A).symm yA).1 = yIdx.1 % 2 ^ A := by
  intro y xP yA
  have h2A : 0 < 2 ^ A := Nat.two_pow_pos A
  have hpow1 : 2 ^ ((m + 1) + A) = 2 ^ (m + 1) * 2 ^ A := pow_add 2 (m + 1) A
  have hpow2 : 2 ^ ((m + 1) + A) = 2 ^ m * (2 * 2 ^ A) := by rw [pow_add, pow_succ, mul_assoc]
  have hdiv1 : yIdx.1 / 2 ^ A < 2 ^ (m + 1) :=
    (Nat.div_lt_iff_lt_mul h2A).2 (hpow1 ▸ yIdx.2)
  have hdiv2 : yIdx.1 / (2 * 2 ^ A) < 2 ^ m :=
    (Nat.div_lt_iff_lt_mul (by positivity)).2 (hpow2 ▸ yIdx.2)
  have hmodA : yIdx.1 % 2 ^ A < 2 ^ A := Nat.mod_lt _ h2A
  have hsplit1 : yIdx = ⟨(yIdx.1 / 2 ^ A) * 2 ^ A + yIdx.1 % 2 ^ A, by
      have hdm := Nat.div_add_mod yIdx.1 (2 ^ A)
      have hy : yIdx.1 < 2 ^ (m + 1 + A) := yIdx.2
      rw [mul_comm] at hdm; omega⟩ := by
    apply Fin.ext; dsimp only; have hdm := Nat.div_add_mod yIdx.1 (2 ^ A); rw [mul_comm] at hdm; omega
  have hy_eq : y = Fin.append (Prop21.bitsEquivFin (m + 1) ⟨yIdx.1 / 2 ^ A, hdiv1⟩)
      (Prop21.bitsEquivFin A ⟨yIdx.1 % 2 ^ A, hmodA⟩) := by
    conv_lhs => rw [show y = Prop21.bitsEquivFin ((m + 1) + A) yIdx from rfl, hsplit1]
    exact bitsEquivFin_append_val ⟨yIdx.1 / 2 ^ A, hdiv1⟩ ⟨yIdx.1 % 2 ^ A, hmodA⟩
  have hxP_eq : xP = Prop21.bitsEquivFin (m + 1) ⟨yIdx.1 / 2 ^ A, hdiv1⟩ := by
    funext i; dsimp only [xP]; rw [hy_eq, Fin.append_left]
  have hyA_eq : yA = Prop21.bitsEquivFin A ⟨yIdx.1 % 2 ^ A, hmodA⟩ := by
    funext i; dsimp only [yA]; rw [hy_eq, Fin.append_right]
  have hq_div : (yIdx.1 / 2 ^ A) / 2 = yIdx.1 / (2 * 2 ^ A) := by
    rw [Nat.div_div_eq_div_mul, mul_comm]
  have hsplit2 : (⟨yIdx.1 / 2 ^ A, hdiv1⟩ : Fin (2 ^ (m + 1))) =
      ⟨(yIdx.1 / (2 * 2 ^ A)) * 2 + (decide ((yIdx.1 / 2 ^ A) % 2 = 1)).toNat, by
        have hdm := Nat.div_add_mod (yIdx.1 / 2 ^ A) 2
        have hm2 : (yIdx.1 / 2 ^ A) % 2 < 2 := Nat.mod_lt _ (by decide)
        rw [hq_div] at hdm
        cases hb : decide ((yIdx.1 / 2 ^ A) % 2 = 1) <;>
          simp only [Bool.toNat_false, Bool.toNat_true, decide_eq_false_iff_not, decide_eq_true_eq] at hb ⊢ <;>
          omega⟩ := by
    apply Fin.ext; dsimp only
    have hdm := Nat.div_add_mod (yIdx.1 / 2 ^ A) 2
    have hm2 : (yIdx.1 / 2 ^ A) % 2 < 2 := Nat.mod_lt _ (by decide)
    rw [hq_div] at hdm
    cases hb : decide ((yIdx.1 / 2 ^ A) % 2 = 1) <;>
      simp only [Bool.toNat_false, Bool.toNat_true, decide_eq_false_iff_not, decide_eq_true_eq] at hb ⊢ <;>
      omega
  have hxP_snoc : xP = Fin.snoc (Prop21.bitsEquivFin m ⟨yIdx.1 / (2 * 2 ^ A), hdiv2⟩)
      (decide ((yIdx.1 / 2 ^ A) % 2 = 1)) := by
    rw [hxP_eq, hsplit2]
    exact bitsEquivFin_snoc_val ⟨yIdx.1 / (2 * 2 ^ A), hdiv2⟩ (decide ((yIdx.1 / 2 ^ A) % 2 = 1))
  refine ⟨?_, ?_, ?_⟩
  · have hinit : Fin.init xP = Prop21.bitsEquivFin m ⟨yIdx.1 / (2 * 2 ^ A), hdiv2⟩ := by
      rw [hxP_snoc, Fin.init_snoc]
    rw [hinit, Equiv.symm_apply_apply]
  · rw [hxP_snoc, Fin.snoc_last]
  · rw [hyA_eq, Equiv.symm_apply_apply]

lemma bitsEquivFin_split_linAt {q j : ℕ} (_hj : j < Depth.kk q)
    (yIdx : Fin (2 ^ linAt q (j + 1))) :
    let H := Depth.kk q - j
    let A := Prop21.addrExp q H
    let y := Prop21.bitsEquivFin (linAt q (j + 1)) yIdx
    let xP : Bits (Fin (linAt q j + 1)) := fun i => y (Fin.castAdd A i)
    let yA : Bits (Fin A) := fun i => y (Fin.natAdd (linAt q j + 1) i)
    ((Prop21.bitsEquivFin (linAt q j)).symm (Fin.init xP)).1 = yIdx.1 / (2 * 2 ^ A) ∧
    xP (Fin.last (linAt q j)) = decide ((yIdx.1 / 2 ^ A) % 2 = 1) ∧
    ((Prop21.bitsEquivFin A).symm yA).1 = yIdx.1 % 2 ^ A :=
  bitsEquivFin_split_general (linAt q j) (Prop21.addrExp q (Depth.kk q - j)) yIdx

/-- One depth row of `pathSubIdx`: `[pi ↦ [uIdx ↦ valOfNat (pathSubIdxAt j pi uIdx).1]]`. -/
def pathSubIdxRow (q : ℕ) (hq : 4095 ≤ q) (j : ℕ) (hj : j ≤ Depth.kk q) : Val :=
  valOfFinVec
    (fun pi : Fin (numPaths q j) =>
      valOfFinVec
        (fun uIdx : Fin (2 ^ linAt q j) => valOfNat (pathSubIdxAt q hq j hj pi uIdx).1)
        _root_.id)
    _root_.id

/-- Prefix of `t` depth rows (`t ≤ kk q + 1`) built by the `pathSubIdx` scan. -/
def pathSubIdxPrefix (q : ℕ) (hq : 4095 ≤ q) (t : ℕ) (ht : t ≤ Depth.kk q + 1) : Val :=
  Val.arr (List.ofFn fun j : Fin t => pathSubIdxRow q hq j.1 (by omega))

/-- Full `(kk q + 1)`-depth `pathSubIdx` table. -/
def pathSubIdxVal (q : ℕ) (hq : 4095 ≤ q) : Val :=
  valOfFinVec (fun j : Fin (Depth.kk q + 1) => pathSubIdxRow q hq j.1 (Nat.lt_succ_iff.mp j.2)) _root_.id

lemma pathSubIdxPrefix_full (q : ℕ) (hq : 4095 ≤ q) :
    pathSubIdxPrefix q hq (Depth.kk q + 1) le_rfl = pathSubIdxVal q hq := by
  unfold pathSubIdxPrefix pathSubIdxVal
  rw [Gen.valOfFinVec_id_eq]

lemma bitLen_pathSubIdxRow_le (q : ℕ) (hq : 4095 ≤ q) (j : ℕ) (hj : j ≤ Depth.kk q) :
    (pathSubIdxRow q hq j hj).bitLen ≤
      1 + (q + 1) * (2 ^ q) ^ 2 * (2 * q + 6) := by
  unfold pathSubIdxRow
  have hentry : ∀ (pi : Fin (numPaths q j)) (uIdx : Fin (2 ^ linAt q j)),
      (valOfNat (pathSubIdxAt q hq j hj pi uIdx).1).bitLen ≤ 2 * q + 3 := fun pi uIdx => by
    rw [bitLen_valOfNat]
    have hlt : (pathSubIdxAt q hq j hj pi uIdx).1 < 2 ^ (2 * q) := by
      have h1 := (pathSubIdxAt q hq j hj pi uIdx).2
      have h2 := subCount_le_sq hj
      rw [← pow_mul, mul_comm q 2] at h2
      omega
    have hsz : (pathSubIdxAt q hq j hj pi uIdx).1.size ≤ (2 ^ (2 * q)).size :=
      BankDet.nat_size_mono' (le_of_lt hlt)
    have hsz2 : (2 ^ (2 * q)).size = 2 * q + 1 := by simp [Nat.size_pow]
    omega
  have hrow : ∀ pi : Fin (numPaths q j),
      (valOfFinVec
        (fun uIdx : Fin (2 ^ linAt q j) => valOfNat (pathSubIdxAt q hq j hj pi uIdx).1)
        _root_.id).bitLen ≤ 1 + 2 ^ linAt q j * (2 * q + 4) := fun pi => by
    have h1 := BitWhile.bitLen_valOfFinVec_le
      (enc := fun uIdx : Fin (2 ^ linAt q j) => valOfNat (pathSubIdxAt q hq j hj pi uIdx).1)
      (f := _root_.id) (B := 2 * q + 3) (hentry pi)
    exact h1.trans (by simp only [show 1 + (2 * q + 3) = 2 * q + 4 by omega]; exact le_rfl)
  have htot := BitWhile.bitLen_valOfFinVec_le
    (enc := fun pi : Fin (numPaths q j) =>
      valOfFinVec
        (fun uIdx : Fin (2 ^ linAt q j) => valOfNat (pathSubIdxAt q hq j hj pi uIdx).1)
        _root_.id)
    (f := _root_.id) (B := 1 + 2 ^ linAt q j * (2 * q + 4)) hrow
  refine htot.trans ?_
  have hprod := numPaths_mul_twoPow_linAt_le hq hj
  have hnp_le : numPaths q j ≤ numPaths q j * 2 ^ linAt q j :=
    Nat.le_mul_of_pos_right _ (Nat.two_pow_pos _)
  have hstep : numPaths q j * (1 + (1 + 2 ^ linAt q j * (2 * q + 4))) =
      2 * numPaths q j + (numPaths q j * 2 ^ linAt q j) * (2 * q + 4) := by ring
  rw [hstep]
  have h2 : 2 * numPaths q j + (numPaths q j * 2 ^ linAt q j) * (2 * q + 4) ≤
      (numPaths q j * 2 ^ linAt q j) * (2 * q + 6) := by nlinarith
  have h3 := Nat.mul_le_mul_right (2 * q + 6) hprod
  omega

lemma bitLen_pathSubIdxPrefix_le (q : ℕ) (hq : 4095 ≤ q) (t : ℕ) (ht : t ≤ Depth.kk q + 1) :
    (pathSubIdxPrefix q hq t ht).bitLen ≤
      1 + (q + 1) * (2 + (q + 1) * (2 ^ q) ^ 2 * (2 * q + 6)) := by
  have ht_le : t ≤ q + 1 := ht.trans (kk_succ_le q)
  have h1 := BitWhile.bitLen_valOfFinVec_le
    (enc := fun j : Fin t => pathSubIdxRow q hq j.1 (by omega))
    (f := _root_.id)
    (B := 1 + (q + 1) * (2 ^ q) ^ 2 * (2 * q + 6))
    (fun j => bitLen_pathSubIdxRow_le q hq j.1 (by omega))
  rw [Gen.valOfFinVec_id_eq] at h1
  refine h1.trans ?_
  have heq : 1 + (1 + (q + 1) * (2 ^ q) ^ 2 * (2 * q + 6)) =
      2 + (q + 1) * (2 ^ q) ^ 2 * (2 * q + 6) := by omega
  rw [heq]
  exact Nat.add_le_add_left (Nat.mul_le_mul_right _ ht_le) 1

namespace Gen

/-- Pass 2a-aux: emit the `(kk q + 1)`-entry table `[j ↦ valOfNat (numPaths q j)]`. -/
def emitNumPathsTable {Γ : GenCtx} (P : SelParam Γ) :
    Gen Γ (fun x =>
      valOfFinVec (fun j : Fin (Depth.kk (P.q x) + 1) => valOfNat (numPaths (P.q x) j.1)) _root_.id) :=
  let gQ := selQ P
  have hKK : Small Γ (fun x => Depth.kk (P.q x)) := small_selKK P
  have hStateSmall : ∃ c, ∀ x j, j ≤ Depth.kk (P.q x) →
      (Val.arr (List.ofFn fun i : Fin (j + 1) => valOfNat (numPaths (P.q x) i.1))).bitLen ≤
        polyBd c (Γ.size x) := by
    have hbd : Small Γ (fun x => 1 + (P.q x + 1) * (P.q x + 4)) :=
      Small.add (Small.const 1)
        (Small.mul (Small.add (small_selQ P) (Small.const 1)) (Small.add (small_selQ P) (Small.const 4)))
    rcases hbd with ⟨c, hc⟩
    refine ⟨c, fun x j hj => ?_⟩
    have h1 := BitWhile.bitLen_valOfFinVec_le
      (enc := fun i : Fin (j + 1) => valOfNat (numPaths (P.q x) i.1))
      (f := _root_.id) (B := P.q x + 3) (fun i => by
        dsimp only [_root_.id]
        rw [bitLen_valOfNat]
        have hnp : numPaths (P.q x) i.1 ≤ 2 ^ P.q x :=
          (numPaths_le_twoPow_pre (P.hq x) i.1 (by omega)).trans
            (Nat.pow_le_pow_right (by norm_num) (depth_pre_le_q_c6f (P.q x) i.1 (by omega)))
        have hsz : (numPaths (P.q x) i.1).size ≤ (2 ^ P.q x).size := BankDet.nat_size_mono' hnp
        have hsz2 : (2 ^ P.q x).size = P.q x + 1 := by simp [Nat.size_pow]
        omega)
    rw [valOfFinVec_id_eq] at h1
    refine h1.trans (le_trans ?_ (hc x))
    have hj1 : j + 1 ≤ P.q x + 1 := (Nat.add_le_add_right hj 1).trans (kk_succ_le (P.q x))
    have heq : 1 + (P.q x + 3) = P.q x + 4 := by omega
    rw [heq]
    exact Nat.add_le_add_left (Nat.mul_le_mul_right _ hj1) 1
  congr
    (scan (fun x => Depth.kk (P.q x))
      (fun x j => Val.arr (List.ofFn fun i : Fin (j + 1) => valOfNat (numPaths (P.q x) i.1)))
      (depthKK gQ) hKK
      (congr (arr1 (constNat 1)) (fun _ => by simp [List.ofFn_succ, List.ofFn_zero, numPaths]))
      hStateSmall
      (let sc := scanStepCtx Γ (fun x => Depth.kk (P.q x))
          (fun x j => Val.arr (List.ofFn fun i : Fin (j + 1) => valOfNat (numPaths (P.q x) i.1)))
          hKK hStateSmall
       have hHc_sc : Small sc (fun z => Round.hcL (P.q z.x) (Depth.kk (P.q z.x) - z.i)) :=
         Small.mono (Small.add (small_liftScan' (small_selQ P)) (Small.const 9)) (fun z => hcL_le_c6f (P.q z.x) _)
       let gQ_sc := liftScan gQ
       let gH_sc := subNat (depthKK gQ_sc) scanIdx
       let gPrev : Gen sc (fun z => valOfNat (numPaths (P.q z.x) z.i)) :=
         congr (getArr scanState scanIdx (fun z => by simp)) (fun z => by rw [List.getElem_ofFn])
       let gPowHc : Gen sc (fun z => valOfNat (2 ^ Round.hcL (P.q z.x) (Depth.kk (P.q z.x) - z.i))) :=
         congr (shiftLNat (constNat 1) (roundHcL gQ_sc gH_sc) hHc_sc) (fun z => by simp)
       congr (pushArr scanState (mulNat gPrev gPowHc)) (fun z => by
         congr 1; exact list_ofFn_append_last (z.i + 1) (fun i => valOfNat (numPaths (P.q z.x) i)))))
    (fun x => by rw [valOfFinVec_id_eq])

private def pathAddrAllB {q j : ℕ} (yIdx : Fin (2 ^ linAt q (j + 1))) :
    Fin (Round.hcL q (Depth.kk q - j) + Round.jcL q (Depth.kk q - j) +
      Round.jcL q (Depth.kk q - j)) → Bool :=
  fun k => Prop21.bitsEquivFin (Prop21.addrExp q (Depth.kk q - j))
    ⟨yIdx.1 % 2 ^ Prop21.addrExp q (Depth.kk q - j), Nat.mod_lt _ (Nat.two_pow_pos _)⟩
    (finCongr (by unfold Prop21.addrExp; omega) k)

private def pathAddrAlt {q j : ℕ} (yIdx : Fin (2 ^ linAt q (j + 1))) :
    Node.AltG (Round.hcL q (Depth.kk q - j)) (Round.jcL q (Depth.kk q - j)) :=
  (fun w => pathAddrAllB yIdx (finSumFinEquiv (.inl (finSumFinEquiv w))),
   fun u => pathAddrAllB yIdx (finSumFinEquiv (.inr u)))

private lemma pathSubIdxAt_step_val {q j : ℕ} (hq : 4095 ≤ q) (hj : j < Depth.kk q)
    (pi : Fin (numPaths q (j + 1))) (yIdx : Fin (2 ^ linAt q (j + 1))) :
    let H := Depth.kk q - j
    let A := Prop21.addrExp q H
    let R := 2 ^ Depth.uu q j
    let altOf := pathAddrAlt (q := q) (j := j) yIdx
    let col := Prop21.colAtSlot q H (finProdFinEquiv.symm pi).2 (decide ((yIdx.1 / 2 ^ A) % 2 = 1))
    let oldSub := pathSubIdxAt q hq j (le_of_lt hj) (finProdFinEquiv.symm pi).1
      ((Prop21.bitsEquivFin (linAt q j)).symm
        (Fin.init fun i => Prop21.bitsEquivFin (linAt q (j + 1)) yIdx (Fin.castAdd A i)))
    oldSub.1 * (R * R) + ((encBLC hq H altOf.1).1 * R + (encBLC hq H (Prog.nbr col altOf.1 altOf.2)).1) =
      (pathSubIdxAt q hq (j + 1) (Nat.succ_le_of_lt hj) pi yIdx).1 := by
  intro H A R altOf col oldSub
  have hYALt : yIdx.1 % 2 ^ A < 2 ^ A := Nat.mod_lt _ (Nat.two_pow_pos _)
  obtain ⟨_, hAdj, hYA⟩ := bitsEquivFin_split_linAt (q := q) hj yIdx
  have hya_eq : Prop21.bitsEquivFin A ⟨yIdx.1 % 2 ^ A, hYALt⟩ =
      fun i => Prop21.bitsEquivFin (linAt q (j + 1)) yIdx (Fin.natAdd (linAt q j + 1) i) := by
    have h1 : (⟨yIdx.1 % 2 ^ A, hYALt⟩ : Fin (2 ^ A)) =
        (Prop21.bitsEquivFin A).symm
          (fun i => Prop21.bitsEquivFin (linAt q (j + 1)) yIdx (Fin.natAdd (linAt q j + 1) i)) :=
      Fin.ext hYA.symm
    rw [h1, Equiv.apply_symm_apply]
  have halt_eq : altOf =
      (Prop21.altToBits q H).symm
        (fun i => Prop21.bitsEquivFin (linAt q (j + 1)) yIdx (Fin.natAdd (linAt q j + 1) i)) := by
    dsimp only [altOf, pathAddrAlt, pathAddrAllB]
    rw [← hya_eq]
    refine Prod.ext (funext fun w => ?_) (funext fun u => ?_) <;>
      (simp only [Prop21.altToBits, Prop21.eAddrFin, Equiv.symm_trans_apply, Equiv.arrowCongr_symm,
        Equiv.arrowCongr_apply, Equiv.refl_symm, Equiv.refl_apply, Equiv.sumArrowEquivProdArrow,
        Equiv.coe_fn_symm_mk, Equiv.sumCongr_symm, Equiv.sumCongr_apply, Equiv.symm_symm,
        Sum.map_inl, Sum.map_inr, Function.comp_apply, finCongr_apply, finSumFinEquiv_apply_left,
        finSumFinEquiv_apply_right]; rfl)
  have hcol_eq : col = Prop21.colAtSlot q H (finProdFinEquiv.symm pi).2
      (Prop21.bitsEquivFin (linAt q (j + 1)) yIdx (Fin.castAdd A (Fin.last (linAt q j)))) := by
    dsimp only [col]; rw [← hAdj]
  simp only [pathSubIdxAt, finProdFinEquiv_apply_val, finCongr_symm, finCongr_apply, Fin.val_cast]
  change oldSub.1 * (R * R) + ((encBLC hq H altOf.1).1 * R + (encBLC hq H (Prog.nbr col altOf.1 altOf.2)).1) = _
  rw [halt_eq, hcol_eq]
  ring

/-- Helper: emit one entry `(pathSubIdxAt q hq (j + 1) _ pi yIdx).1` cleanly without nested `let` bloat. -/
private def emitPathSubIdxEntry {Γ : GenCtx}
    {q j : Γ.X → ℕ} (hq : ∀ x, 4095 ≤ q x) (hj : ∀ x, j x < Depth.kk (q x))
    {pi : ∀ x, Fin (numPaths (q x) (j x + 1))}
    {yIdx : ∀ x, Fin (2 ^ linAt (q x) (j x + 1))}
    (gQ : Gen Γ (fun x => valOfNat (q x)))
    (gH : Gen Γ (fun x => valOfNat (Depth.kk (q x) - j x)))
    (gA : Gen Γ (fun x => valOfNat (Prop21.addrExp (q x) (Depth.kk (q x) - j x))))
    (gPowA : Gen Γ (fun x => valOfNat (2 ^ Prop21.addrExp (q x) (Depth.kk (q x) - j x))))
    (g2PowA : Gen Γ (fun x => valOfNat (2 * 2 ^ Prop21.addrExp (q x) (Depth.kk (q x) - j x))))
    (gR : Gen Γ (fun x => valOfNat (2 ^ Depth.uu (q x) (j x))))
    (gR2 : Gen Γ (fun x => valOfNat (2 ^ Depth.uu (q x) (j x) * 2 ^ Depth.uu (q x) (j x))))
    (gTau : Gen Γ (fun x => valOfNat (finProdFinEquiv.symm (pi x)).2.1))
    (gYIdx : Gen Γ (fun x => valOfNat (yIdx x).1))
    (gPrevPi : Gen Γ (fun x =>
      valOfFinVec (fun uIdx : Fin (2 ^ linAt (q x) (j x)) =>
        valOfNat (pathSubIdxAt (q x) (hq x) (j x) (le_of_lt (hj x))
          (finProdFinEquiv.symm (pi x)).1 uIdx).1) _root_.id))
    (hHc : Small Γ (fun x => Round.hcL (q x) (Depth.kk (q x) - j x)))
    (hA : Small Γ (fun x => Prop21.addrExp (q x) (Depth.kk (q x) - j x)))
    (hUB : Small Γ (fun x => Round.uB (q x) (Depth.kk (q x) - j x))) :
    Gen Γ (fun x => valOfNat (pathSubIdxAt (q x) (hq x) (j x + 1) (Nat.succ_le_of_lt (hj x)) (pi x) (yIdx x)).1) :=
  let gUPrev := divNat gYIdx g2PowA
  let gAdj : Gen Γ (fun x =>
      valOfBool (decide (((yIdx x).1 / 2 ^ Prop21.addrExp (q x) (Depth.kk (q x) - j x)) % 2 = 1))) :=
    eqNat (modNat (divNat gYIdx gPowA) (constNat 2)) (constNat 1)
  let gYAIdx := modNat gYIdx gPowA
  have hYALt : ∀ x,
      (yIdx x).1 % 2 ^ Prop21.addrExp (q x) (Depth.kk (q x) - j x) <
        2 ^ Prop21.addrExp (q x) (Depth.kk (q x) - j x) :=
    fun _ => Nat.mod_lt _ (Nat.two_pow_pos _)
  let gYABits := emitNatToMSBBits hYALt gA hA gYAIdx
  let gAllB : Gen Γ (fun x => valOfBits (pathAddrAllB (yIdx x))) :=
    congr gYABits (fun x => by
      simp only [pathAddrAllB, valOfBits, valOfFinVec, valOfList, List.map_ofFn, Function.comp_def]
      congr 1; apply List.ext_getElem
      · simp [Prop21.addrExp]; omega
      · intro i _ _; simp [finCongr_apply])
  let gCol := colAtSlot (Γ := Γ) (τ := fun x => (finProdFinEquiv.symm (pi x)).2) gQ gH gTau gAdj hHc
  let gPR : Gen Γ (fun x =>
      valOfPair
        (valOfNat (encBLC (hq x) (Depth.kk (q x) - j x) (pathAddrAlt (yIdx x)).1).1)
        (valOfNat (encBLC (hq x) (Depth.kk (q x) - j x)
          (Prog.nbr (Prop21.colAtSlot (q x) (Depth.kk (q x) - j x) (finProdFinEquiv.symm (pi x)).2
            (decide (((yIdx x).1 / 2 ^ Prop21.addrExp (q x) (Depth.kk (q x) - j x)) % 2 = 1)))
            (pathAddrAlt (yIdx x)).1 (pathAddrAlt (yIdx x)).2)).1)) :=
    congr (emitEncBLCPair (Γ := Γ) hq gQ gH hUB gCol gAllB) (fun _ => by
      dsimp only [pathAddrAlt])
  let gPEnc := fst gPR
  let gREnc := snd gPR
  let gOldSub : Gen Γ (fun x =>
      valOfNat (pathSubIdxAt (q x) (hq x) (j x) (le_of_lt (hj x))
        (finProdFinEquiv.symm (pi x)).1
        ((Prop21.bitsEquivFin (linAt (q x) (j x))).symm
          (Fin.init fun i =>
            Prop21.bitsEquivFin (linAt (q x) (j x + 1)) (yIdx x)
              (Fin.castAdd (Prop21.addrExp (q x) (Depth.kk (q x) - j x)) i)))).1) :=
    congr (getValD gPrevPi gUPrev) (fun x => by
      obtain ⟨hU, _, _⟩ := bitsEquivFin_split_linAt (q := q x) (hj x) (yIdx x)
      have huLt : (yIdx x).1 / (2 * 2 ^ Prop21.addrExp (q x) (Depth.kk (q x) - j x)) < 2 ^ linAt (q x) (j x) := by
        rw [← hU]; exact Fin.isLt _
      have huEq : (⟨(yIdx x).1 / (2 * 2 ^ Prop21.addrExp (q x) (Depth.kk (q x) - j x)), huLt⟩ : Fin (2 ^ linAt (q x) (j x))) =
          (Prop21.bitsEquivFin (linAt (q x) (j x))).symm
            (Fin.init fun i => Prop21.bitsEquivFin (linAt (q x) (j x + 1)) (yIdx x)
              (Fin.castAdd (Prop21.addrExp (q x) (Depth.kk (q x) - j x)) i)) :=
        Fin.ext hU.symm
      rw [valGetD_valOfFinVec _ _ _ huLt, huEq]; rfl)
  congr (addNat (mulNat gOldSub gR2) (addNat (mulNat gPEnc gR) gREnc))
    (fun x => congrArg valOfNat (pathSubIdxAt_step_val (hq x) (hj x) (pi x) (yIdx x)))

/-- Pass 2b: emit `pathSubIdxVal` top-down in `Depth.kk q` scan steps. -/
def emitPathSubIdx {Γ : GenCtx} (P : SelParam Γ)
    (gLinTab : Gen Γ (fun x =>
      valOfFinVec (fun j : Fin (Depth.kk (P.q x) + 1) => valOfNat (linAt (P.q x) j.1)) _root_.id))
    (gNPTab : Gen Γ (fun x =>
      valOfFinVec (fun j : Fin (Depth.kk (P.q x) + 1) => valOfNat (numPaths (P.q x) j.1)) _root_.id)) :
    Gen Γ (fun x => pathSubIdxVal (P.q x) (P.hq x)) :=
  let gQ := selQ P
  have hKK : Small Γ (fun x => Depth.kk (P.q x)) := small_selKK P
  let gInit : Gen Γ (fun x => pathSubIdxPrefix (P.q x) (P.hq x) 1 (by omega)) :=
    congr (arr1 (arr1 (arr1 (constNat 0)))) (fun x => by
      unfold pathSubIdxPrefix pathSubIdxRow
      simp [List.ofFn_succ, List.ofFn_zero, valOfFinVec_id_eq, numPaths, linAt, pathSubIdxAt])
  have hStateSmall : ∃ c, ∀ x j (hj : j ≤ Depth.kk (P.q x)),
      (pathSubIdxPrefix (P.q x) (P.hq x) (j + 1) (by omega)).bitLen ≤ polyBd c (Γ.size x) := by
    have hbd : Small Γ (fun x =>
        1 + (P.q x + 1) * (2 + (P.q x + 1) * (2 ^ P.q x) ^ 2 * (2 * P.q x + 6))) :=
      Small.add (Small.const 1)
        (Small.mul (Small.add (small_selQ P) (Small.const 1))
          (Small.add (Small.const 2)
            (Small.mul (Small.mul (Small.add (small_selQ P) (Small.const 1))
                (Small.pow_const (small_selTwoPowQ P) 2))
              (Small.add (Small.of_le_mul 2 (small_selQ P) (fun _ => le_rfl)) (Small.const 6)))))
    rcases hbd with ⟨c, hc⟩
    exact ⟨c, fun x j hj => (bitLen_pathSubIdxPrefix_le (P.q x) (P.hq x) (j + 1) (by omega)).trans (hc x)⟩
  let gScan :=
    scan (fun x => Depth.kk (P.q x))
      (fun x j =>
        if hj : j ≤ Depth.kk (P.q x) then
          pathSubIdxPrefix (P.q x) (P.hq x) (j + 1) (by omega)
        else .int 0)
      (depthKK gQ) hKK
      (congr gInit (fun x => by rw [dif_pos (Nat.zero_le _)]))
      (by
        rcases hStateSmall with ⟨c, hc⟩
        exact ⟨c, fun x j hj => by rw [dif_pos hj]; exact hc x j hj⟩)
      (let sc := scanStepCtx Γ (fun x => Depth.kk (P.q x))
          (fun x j =>
            if hj : j ≤ Depth.kk (P.q x) then
              pathSubIdxPrefix (P.q x) (P.hq x) (j + 1) (by omega)
            else .int 0) hKK
          (by rcases hStateSmall with ⟨c, hc⟩; exact ⟨c, fun x j hj => by rw [dif_pos hj]; exact hc x j hj⟩)
       have hQ_sc : Small sc (fun z => P.q z.x) := small_liftScan' (small_selQ P)
       have h2Q_sc : Small sc (fun z => 2 ^ P.q z.x) := small_liftScan' (small_selTwoPowQ P)
       have hNP_sc : Small sc (fun z => numPaths (P.q z.x) (z.i + 1)) :=
         Small.mono h2Q_sc (fun z =>
           (numPaths_le_twoPow_pre (P.hq z.x) (z.i + 1) (Nat.succ_le_of_lt z.hi)).trans
             (Nat.pow_le_pow_right (by norm_num) (depth_pre_le_q_c6f (P.q z.x) (z.i + 1) (Nat.succ_le_of_lt z.hi))))
       have hHc_sc : Small sc (fun z => Round.hcL (P.q z.x) (Depth.kk (P.q z.x) - z.i)) :=
         Small.mono (Small.add hQ_sc (Small.const 9)) (fun z => hcL_le_c6f (P.q z.x) _)
       have hUU_sc : Small sc (fun z => Depth.uu (P.q z.x) z.i) :=
         Small.mono hQ_sc (fun z => depth_uu_le_c6f (P.q z.x) z.i)
       have hA_sc : Small sc (fun z => Prop21.addrExp (P.q z.x) (Depth.kk (P.q z.x) - z.i)) :=
         Small.mono (Small.add (Small.of_le_mul 3 hQ_sc (fun _ => le_rfl)) (Small.const 9)) (fun z => by
           unfold Prop21.addrExp
           have h1 := hcL_le_c6f (P.q z.x) (Depth.kk (P.q z.x) - z.i)
           have h2 := jcL_le_c6f (P.q z.x) (Depth.kk (P.q z.x) - z.i)
           omega)
       have hLinNext_sc : Small sc (fun z => linAt (P.q z.x) (z.i + 1)) :=
         Small.mono (Small.add (Small.of_le_mul 3 hQ_sc (fun _ => le_rfl)) (Small.const 1)) (fun z => by
           have := linAt_le (P.hq z.x) (z.i + 1)
           have := depth_pre_le_q_c6f (P.q z.x) (z.i + 1) (Nat.succ_le_of_lt z.hi)
           have := kk_succ_le (P.q z.x); have := z.hi; omega)
       have h2LinNext_sc : Small sc (fun z => 2 ^ linAt (P.q z.x) (z.i + 1)) :=
         Small.mono (Small.mul (Small.add hQ_sc (Small.const 1)) (Small.pow_const h2Q_sc 2)) (fun z =>
           (Nat.le_mul_of_pos_left _ (numPaths_pos (P.q z.x) (z.i + 1))).trans
             (numPaths_mul_twoPow_linAt_le (P.hq z.x) (Nat.succ_le_of_lt z.hi)))
       let gQ_sc := liftScan gQ
       let gH_sc : Gen sc (fun z => valOfNat (Depth.kk (P.q z.x) - z.i)) := subNat (depthKK gQ_sc) scanIdx
       let gA_sc : Gen sc (fun z => valOfNat (Prop21.addrExp (P.q z.x) (Depth.kk (P.q z.x) - z.i))) :=
         Gen.addrExp gQ_sc gH_sc
       let gPowA : Gen sc (fun z => valOfNat (2 ^ Prop21.addrExp (P.q z.x) (Depth.kk (P.q z.x) - z.i))) :=
         congr (shiftLNat (constNat 1) gA_sc hA_sc) (fun z => by simp)
       let g2PowA := mulNat (constNat 2) gPowA
       let gPowHc : Gen sc (fun z => valOfNat (2 ^ Round.hcL (P.q z.x) (Depth.kk (P.q z.x) - z.i))) :=
         congr (shiftLNat (constNat 1) (roundHcL gQ_sc gH_sc) hHc_sc) (fun z => by simp)
       let gR : Gen sc (fun z => valOfNat (2 ^ Depth.uu (P.q z.x) z.i)) :=
         congr (shiftLNat (constNat 1) (depthUU gQ_sc scanIdx) hUU_sc) (fun z => by simp)
       let gR2 := mulNat gR gR
       let gNPNext : Gen sc (fun z => valOfNat (numPaths (P.q z.x) (z.i + 1))) :=
         congr (getFinVec (Γ := sc) (liftScan gNPTab) (addNat scanIdx (constNat 1)) (fun z => Nat.succ_lt_succ z.hi))
           (fun _ => rfl)
       let gLinNext : Gen sc (fun z => valOfNat (linAt (P.q z.x) (z.i + 1))) :=
         congr (getFinVec (Γ := sc) (liftScan gLinTab) (addNat scanIdx (constNat 1)) (fun z => Nat.succ_lt_succ z.hi))
           (fun _ => rfl)
       let g2LinNext : Gen sc (fun z => valOfNat (2 ^ linAt (P.q z.x) (z.i + 1))) :=
         congr (shiftLNat (constNat 1) gLinNext hLinNext_sc) (fun z => by simp)
       let gPrevRow : Gen sc (fun z => pathSubIdxRow (P.q z.x) (P.hq z.x) z.i (le_of_lt z.hi)) :=
         congr (getValD scanState scanIdx) (fun z => by
           rw [dif_pos (le_of_lt z.hi)]
           unfold pathSubIdxPrefix
           rw [valGetD_arr, List.getD_eq_getElem?_getD,
             List.getElem?_eq_getElem (by simp), Option.getD_some, List.getElem_ofFn])
       let cP := finArgCtx sc (fun z => numPaths (P.q z.x) (z.i + 1)) hNP_sc
       have h2Lin_cP : Small cP (fun u => 2 ^ linAt (P.q u.x.x) (u.x.i + 1)) := small_liftFin hNP_sc h2LinNext_sc
       let gNextRow : Gen sc (fun z => pathSubIdxRow (P.q z.x) (P.hq z.x) (z.i + 1) (Nat.succ_le_of_lt z.hi)) :=
         congr
           (tabulate (Γ := sc) (fun z => numPaths (P.q z.x) (z.i + 1))
             (fun z pi =>
               valOfFinVec
                 (fun yIdx : Fin (2 ^ linAt (P.q z.x) (z.i + 1)) =>
                   valOfNat (pathSubIdxAt (P.q z.x) (P.hq z.x) (z.i + 1) (Nat.succ_le_of_lt z.hi) pi yIdx).1)
                 _root_.id)
             gNPNext hNP_sc
             (let gPiPrev := divNat finIdx (liftFin gPowHc)
              let gTau : Gen cP (fun u => valOfNat (finProdFinEquiv.symm (⟨u.i, u.hi⟩ : Fin (numPaths (P.q u.x.x) (u.x.i + 1)))).2.1) :=
                congr (modNat finIdx (liftFin gPowHc)) (fun (u : cP.X) => by
                  simp [finProdFinEquiv_symm_apply, Fin.modNat, numPaths])
              let gPrevPi : Gen cP (fun u =>
                  valOfFinVec (fun uIdx : Fin (2 ^ linAt (P.q u.x.x) u.x.i) =>
                    valOfNat (pathSubIdxAt (P.q u.x.x) (P.hq u.x.x) u.x.i (le_of_lt u.x.hi)
                      (finProdFinEquiv.symm (⟨u.i, u.hi⟩ : Fin (numPaths (P.q u.x.x) (u.x.i + 1)))).1 uIdx).1) _root_.id) :=
                congr (getValD (liftFin gPrevRow) gPiPrev) (fun (u : cP.X) => by
                  have hpi1 : u.i / 2 ^ Round.hcL (P.q u.x.x) (Depth.kk (P.q u.x.x) - u.x.i) <
                      numPaths (P.q u.x.x) u.x.i :=
                    (Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _)).2 u.hi
                  have hpiEq : (⟨u.i / 2 ^ Round.hcL (P.q u.x.x) (Depth.kk (P.q u.x.x) - u.x.i), hpi1⟩ :
                      Fin (numPaths (P.q u.x.x) u.x.i)) =
                      (finProdFinEquiv.symm (⟨u.i, u.hi⟩ : Fin (numPaths (P.q u.x.x) (u.x.i + 1)))).1 := by
                    apply Fin.ext; simp [finProdFinEquiv_symm_apply, Fin.divNat, numPaths]
                  unfold pathSubIdxRow
                  rw [valGetD_valOfFinVec _ _ _ hpi1, hpiEq]; rfl)
              let cY := finArgCtx cP (fun u => 2 ^ linAt (P.q u.x.x) (u.x.i + 1)) h2Lin_cP
              have hHc_cY : Small cY (fun v => Round.hcL (P.q v.x.x.x) (Depth.kk (P.q v.x.x.x) - v.x.x.i)) :=
                small_liftFin h2Lin_cP (small_liftFin hNP_sc hHc_sc)
              have hA_cY : Small cY (fun v => Prop21.addrExp (P.q v.x.x.x) (Depth.kk (P.q v.x.x.x) - v.x.x.i)) :=
                small_liftFin h2Lin_cP (small_liftFin hNP_sc hA_sc)
              have hUB_cY : Small cY (fun v => Round.uB (P.q v.x.x.x) (Depth.kk (P.q v.x.x.x) - v.x.x.i)) :=
                Small.mono (small_liftFin h2Lin_cP (small_liftFin hNP_sc hQ_sc))
                  (fun v => depth_uu_le_c6f (P.q v.x.x.x) _)
              congr
                (tabulate (Γ := cP) (fun u => 2 ^ linAt (P.q u.x.x) (u.x.i + 1))
                  (fun u yIdx =>
                    valOfNat (pathSubIdxAt (P.q u.x.x) (P.hq u.x.x) (u.x.i + 1) (Nat.succ_le_of_lt u.x.hi) ⟨u.i, u.hi⟩ yIdx).1)
                  (liftFin g2LinNext) h2Lin_cP
                  (emitPathSubIdxEntry (Γ := cY)
                    (q := fun v => P.q v.x.x.x) (j := fun v => v.x.x.i)
                    (fun v => P.hq v.x.x.x) (fun v => v.x.x.hi)
                    (pi := fun v => ⟨v.x.i, v.x.hi⟩) (yIdx := fun v => ⟨v.i, v.hi⟩)
                    (liftFin (liftFin gQ_sc)) (liftFin (liftFin gH_sc))
                    (liftFin (liftFin gA_sc)) (liftFin (liftFin gPowA)) (liftFin (liftFin g2PowA))
                    (liftFin (liftFin gR)) (liftFin (liftFin gR2))
                    (liftFin gTau) finIdx (liftFin gPrevPi) hHc_cY hA_cY hUB_cY))
                (fun u => by rw [valOfFinVec_id_left, valOfFinVec_id_eq])))
           (fun z => by
             rw [valOfFinVec_id_left]
             unfold pathSubIdxRow
             rw [valOfFinVec_id_eq])
       congr
         (pushArr
           (congr scanState (fun z => by rw [dif_pos (le_of_lt z.hi)]; rfl))
           gNextRow)
         (fun z => by
           rw [dif_pos (Nat.succ_le_of_lt z.hi)]
           unfold pathSubIdxPrefix
           congr 1
           apply List.ext_getElem
           · simp
           · intro i hi1 hi2
             have hi : i < z.i + 2 := by rw [List.length_ofFn] at hi2; exact hi2
             by_cases hlt : i < z.i + 1
             · rw [List.getElem_append_left (by simp [hlt]), List.getElem_ofFn, List.getElem_ofFn]
             · have heq : i = z.i + 1 := by omega
               subst heq
               rw [List.getElem_append_right (by simp), List.getElem_ofFn]
               simp))
  congr gScan (fun x => by
    rw [dif_pos le_rfl, pathSubIdxPrefix_full])

end Gen

/-! ### 4.3: Bottom-up pending-state matrix table (`allMatsRow`, `allMatsVal`) -/

/-- One height row of `allMats` (`m = H - 1 ∈ 0..kk q`, depth `j = kk q - m`):
`[y ↦ [s ↦ [i ↦ valOfZMod2Mat ((descLevel_upto ... (m + 1)).mat (subDescAt (xs y) j s) i)]]]`. -/
def allMatsRow (q : ℕ) (hq : 4095 ≤ q) (L : ℕ)
    (xs : Bits (Fin L) → Round.FDesc (polyWalshFamC q) (Depth.kk q + 1))
    (pub : PublicLevelData q) (m : ℕ) (hm : m ≤ Depth.kk q) : Val :=
  let j := Depth.kk q - m
  have hH1 : Depth.kk q + 1 - j = m + 1 := by omega
  valOfFinVec
    (fun y : Fin (2 ^ L) =>
      valOfFinVec
        (fun s : Fin (subCount q j) =>
          valOfFinVec
            (fun i : Fin (nTrHC q (m + 1)) =>
              valOfZMod2Mat
                ((descLevel_upto q hq pub (m + 1) (by omega) (by omega)).mat
                  (hH1 ▸ subDescAt q hq (xs (Prop21.bitsEquivFin L y)) j (by omega) s) i))
            _root_.id)
        _root_.id)
    _root_.id

/-- Prefix of `t` height rows (`1 ≤ t ≤ kk q + 1`) built by the bottom-up `allMats` scan. -/
def allMatsPrefix (q : ℕ) (hq : 4095 ≤ q) (L : ℕ)
    (xs : Bits (Fin L) → Round.FDesc (polyWalshFamC q) (Depth.kk q + 1))
    (pub : PublicLevelData q) (t : ℕ) (ht : t ≤ Depth.kk q + 1) : Val :=
  Val.arr (List.ofFn fun m : Fin t => allMatsRow q hq L xs pub m.1 (by omega))

/-- Full `(kk q + 1)`-height `allMats` table. -/
def allMatsVal (q : ℕ) (hq : 4095 ≤ q) (L : ℕ)
    (xs : Bits (Fin L) → Round.FDesc (polyWalshFamC q) (Depth.kk q + 1))
    (pub : PublicLevelData q) : Val :=
  valOfFinVec (fun m : Fin (Depth.kk q + 1) => allMatsRow q hq L xs pub m.1 (Nat.lt_succ_iff.mp m.2)) _root_.id

lemma allMatsPrefix_full (q : ℕ) (hq : 4095 ≤ q) (L : ℕ)
    (xs : Bits (Fin L) → Round.FDesc (polyWalshFamC q) (Depth.kk q + 1))
    (pub : PublicLevelData q) :
    allMatsPrefix q hq L xs pub (Depth.kk q + 1) le_rfl = allMatsVal q hq L xs pub := by
  unfold allMatsPrefix allMatsVal
  rw [Gen.valOfFinVec_id_eq]

lemma bitLen_valOfZMod2Mat_sq_le {w : ℕ} (hw : 1 ≤ w) (M : Matrix (Fin w) (Fin w) (ZMod 2)) :
    (valOfZMod2Mat M).bitLen ≤ 7 * w ^ 2 := by
  have h1 := bitLen_valOfZMod2Mat_le M
  have hsq : w ≤ w ^ 2 := by nlinarith
  have h1w : 1 ≤ w ^ 2 := by nlinarith
  nlinarith

lemma area_nat_bound :
    ∃ C : ℕ, ∀ (q : ℕ) (hq : 4095 ≤ q) (m : ℕ) (hm : m ≤ Depth.kk q),
      nTrHC q (m + 1) * (wLevHC q (m + 1)) ^ 2 ≤ C * (2 ^ Depth.zexp q (Depth.kk q - m)) ^ 2 := by
  refine ⟨Nat.ceil detScheduleBanks.C_A + 1, fun q hq m hm => ?_⟩
  set j := Depth.kk q - m
  have hj : j ≤ Depth.kk q := Nat.sub_le _ _
  have harea := detScheduleBanks.area_le hq j hj
  unfold Prop21.areaBits at harea
  have hnTr : nTrHC q (m + 1) = Prop21.nTrDepth q j := by
    unfold nTrHC; congr 1; omega
  have hw : wLevHC q (m + 1) = Prop21.wDepth detScheduleBanks.bank hq j := by
    rw [wLevHC_eq_wLevH hq (m + 1)]
    unfold Prop21.wLevH
    congr 1; omega
  have hC : detScheduleBanks.C_A ≤ (Nat.ceil detScheduleBanks.C_A : ℝ) + 1 := by
    linarith [Nat.le_ceil detScheduleBanks.C_A]
  have hR : ((nTrHC q (m + 1) * (wLevHC q (m + 1)) ^ 2 : ℕ) : ℝ) ≤
      (((Nat.ceil detScheduleBanks.C_A + 1) * (2 ^ Depth.zexp q j) ^ 2 : ℕ) : ℝ) := by
    rw [hnTr, hw]
    push_cast
    have hnn : (0 : ℝ) ≤ (Prop21.nTrDepth q j : ℝ) * (Prop21.wDepth detScheduleBanks.bank hq j : ℝ) ^ 2 := by
      positivity
    calc (Prop21.nTrDepth q j : ℝ) * (Prop21.wDepth detScheduleBanks.bank hq j : ℝ) ^ 2
        ≤ 3 * (Prop21.nTrDepth q j : ℝ) * (Prop21.wDepth detScheduleBanks.bank hq j : ℝ) ^ 2 := by linarith
      _ ≤ detScheduleBanks.C_A * ((2 : ℝ) ^ Depth.zexp q j) ^ 2 := harea
      _ ≤ ((Nat.ceil detScheduleBanks.C_A : ℝ) + 1) * ((2 : ℝ) ^ Depth.zexp q j) ^ 2 := by gcongr
  exact_mod_cast hR

lemma exists_allMatsPrefix_bound :
    ∃ C : ℕ, ∀ (q : ℕ) (hq : 4095 ≤ q) (L : ℕ)
      (xs : Bits (Fin L) → Round.FDesc (polyWalshFamC q) (Depth.kk q + 1))
      (pub : PublicLevelData q) (t : ℕ) (ht : t ≤ Depth.kk q + 1),
      (allMatsPrefix q hq L xs pub t ht).bitLen ≤
        1 + (q + 1) * (2 + 2 ^ L * (2 + C * (2 ^ q) ^ 2)) := by
  obtain ⟨CA, hCA⟩ := area_nat_bound
  refine ⟨10 * CA + 10, fun q hq L xs pub t ht => ?_⟩
  have hrow : ∀ (m : ℕ) (hm : m ≤ Depth.kk q),
      (allMatsRow q hq L xs pub m hm).bitLen ≤
        1 + 2 ^ L * (2 + (10 * CA + 10) * (2 ^ q) ^ 2) := fun m hm => by
    set j := Depth.kk q - m
    have hj : j ≤ Depth.kk q := Nat.sub_le _ _
    have hwpos : 1 ≤ wLevHC q (m + 1) := wLevHC_pos hq (m + 1)
    have hnpos : 1 ≤ nTrHC q (m + 1) := by
      rw [nTrHC_eq hq (m + 1)]; exact Prop21.nTrDepth_pos q _
    have harea := hCA q hq m hm
    have hsq := subCount_mul_zexp_sq hq hj
    have hsub_le := subCount_le_sq hj
    have hM_le : ∀ (y : Fin (2 ^ L)) (s : Fin (subCount q j)),
        (valOfFinVec
          (fun i : Fin (nTrHC q (m + 1)) =>
            valOfZMod2Mat
              ((descLevel_upto q hq pub (m + 1) (by omega) (by omega)).mat
                ((by omega : Depth.kk q + 1 - j = m + 1) ▸
                  subDescAt q hq (xs (Prop21.bitsEquivFin L y)) j hj s) i))
          _root_.id).bitLen ≤
        1 + 8 * CA * (2 ^ Depth.zexp q j) ^ 2 := fun y s => by
      have h1 := BitWhile.bitLen_valOfFinVec_le
        (enc := fun i : Fin (nTrHC q (m + 1)) =>
          valOfZMod2Mat
            ((descLevel_upto q hq pub (m + 1) (by omega) (by omega)).mat
              ((by omega : Depth.kk q + 1 - j = m + 1) ▸
                subDescAt q hq (xs (Prop21.bitsEquivFin L y)) j hj s) i))
        (f := _root_.id) (B := 7 * (wLevHC q (m + 1)) ^ 2)
        (fun i => bitLen_valOfZMod2Mat_sq_le hwpos _)
      refine h1.trans ?_
      have hw1 : 1 ≤ (wLevHC q (m + 1)) ^ 2 := by nlinarith
      have hstep : nTrHC q (m + 1) * (1 + 7 * (wLevHC q (m + 1)) ^ 2) ≤
          8 * (nTrHC q (m + 1) * (wLevHC q (m + 1)) ^ 2) := by nlinarith
      have harea' : nTrHC q (m + 1) * (wLevHC q (m + 1)) ^ 2 ≤ CA * (2 ^ Depth.zexp q j) ^ 2 := harea
      have hmul := Nat.mul_le_mul_left 8 harea'
      have h8 : 8 * (CA * (2 ^ Depth.zexp q j) ^ 2) = 8 * CA * (2 ^ Depth.zexp q j) ^ 2 := by ring
      omega
    have hY_le : ∀ y : Fin (2 ^ L),
        (valOfFinVec
          (fun s : Fin (subCount q j) =>
            valOfFinVec
              (fun i : Fin (nTrHC q (m + 1)) =>
                valOfZMod2Mat
                  ((descLevel_upto q hq pub (m + 1) (by omega) (by omega)).mat
                    ((by omega : Depth.kk q + 1 - j = m + 1) ▸
                      subDescAt q hq (xs (Prop21.bitsEquivFin L y)) j hj s) i))
              _root_.id)
          _root_.id).bitLen ≤
        1 + (10 * CA + 10) * (2 ^ q) ^ 2 := fun y => by
      have h1 := BitWhile.bitLen_valOfFinVec_le
        (enc := fun s : Fin (subCount q j) =>
          valOfFinVec
            (fun i : Fin (nTrHC q (m + 1)) =>
              valOfZMod2Mat
                ((descLevel_upto q hq pub (m + 1) (by omega) (by omega)).mat
                  ((by omega : Depth.kk q + 1 - j = m + 1) ▸
                    subDescAt q hq (xs (Prop21.bitsEquivFin L y)) j hj s) i))
            _root_.id)
        (f := _root_.id) (B := 1 + 8 * CA * (2 ^ Depth.zexp q j) ^ 2) (hM_le y)
      refine h1.trans ?_
      have hexp : subCount q j * (1 + (1 + 8 * CA * (2 ^ Depth.zexp q j) ^ 2)) =
          2 * subCount q j + 8 * CA * (subCount q j * (2 ^ Depth.zexp q j) ^ 2) := by ring
      rw [hexp, hsq]
      nlinarith
    unfold allMatsRow
    have h2 := BitWhile.bitLen_valOfFinVec_le
      (enc := fun y : Fin (2 ^ L) =>
        valOfFinVec
          (fun s : Fin (subCount q j) =>
            valOfFinVec
              (fun i : Fin (nTrHC q (m + 1)) =>
                valOfZMod2Mat
                  ((descLevel_upto q hq pub (m + 1) (by omega) (by omega)).mat
                    ((by omega : Depth.kk q + 1 - j = m + 1) ▸
                      subDescAt q hq (xs (Prop21.bitsEquivFin L y)) j hj s) i))
              _root_.id)
          _root_.id)
      (f := _root_.id) (B := 1 + (10 * CA + 10) * (2 ^ q) ^ 2) hY_le
    refine h2.trans ?_
    have heq : 1 + (1 + (10 * CA + 10) * (2 ^ q) ^ 2) = 2 + (10 * CA + 10) * (2 ^ q) ^ 2 := by omega
    rw [heq]
  have ht_le : t ≤ q + 1 := ht.trans (kk_succ_le q)
  have h1 := BitWhile.bitLen_valOfFinVec_le
    (enc := fun m : Fin t => allMatsRow q hq L xs pub m.1 (by omega))
    (f := _root_.id)
    (B := 1 + 2 ^ L * (2 + (10 * CA + 10) * (2 ^ q) ^ 2))
    (fun m => hrow m.1 (by omega))
  rw [Gen.valOfFinVec_id_eq] at h1
  refine h1.trans ?_
  have heq : 1 + (1 + 2 ^ L * (2 + (10 * CA + 10) * (2 ^ q) ^ 2)) =
      2 + 2 ^ L * (2 + (10 * CA + 10) * (2 ^ q) ^ 2) := by omega
  rw [heq]
  exact Nat.add_le_add_left (Nat.mul_le_mul_right _ ht_le) 1

namespace Gen

/-- Helper: emit `allMatsRow` at `m = 0` (`H = 1`, depth `kk q`) via `emitLeafMatComp`. -/
private def emitLeafMatsRow {Γ : GenCtx} (P : SelParam Γ)
    (gAllDescs : Gen Γ (fun x => descTreeVal (P.q x) (P.L x) (P.xsArr x))) :
    Gen Γ (fun x => allMatsRow (P.q x) (P.hq x) (P.L x) (P.xs x) (P.pub x) 0 (Nat.zero_le _)) :=
  let gQ := selQ P
  let gL := selL P
  have h2L : Small Γ (fun x => 2 ^ P.L x) := small_selTwoPowL P
  have hL : Small Γ P.L := small_selL P
  have hQ : Small Γ P.q := small_selQ P
  have h2Q : Small Γ (fun x => 2 ^ P.q x) := small_selTwoPowQ P
  have hKK : Small Γ (fun x => Depth.kk (P.q x)) := small_selKK P
  have hSubK : Small Γ (fun x => subCount (P.q x) (Depth.kk (P.q x))) :=
    Small.mono (Small.pow_const h2Q 2) (fun x => subCount_le_sq le_rfl)
  have hPreK : Small Γ (fun x => Depth.pre (P.q x) (Depth.kk (P.q x))) :=
    Small.mono hQ (fun x => depth_pre_le_q_c6f (P.q x) (Depth.kk (P.q x)) le_rfl)
  have hNTr1 : Small Γ (fun x => nTrHC (P.q x) 1) :=
    Small.of_le_mul 2 h2Q (fun x => nTrHC_le_twoPowQ (P.hq x) le_rfl (by omega))
  have hHc0 : Small Γ (fun x => Round.hcL (P.q x) 0) :=
    Small.mono (Small.add hQ (Small.const 9)) (fun x => hcL_le_c6f (P.q x) 0)
  have hWLeaf : Small Γ (fun x => CompileV3.wLeafC (P.q x)) := by
    obtain ⟨C, hC⟩ := wLevHC_le_const_twoPowQ
    exact Small.of_le_mul C h2Q (fun x => by
      rw [← wLevHC_one (P.q x)]
      exact hC (P.q x) (P.hq x) 1 le_rfl (by omega))
  let g2L : Gen Γ (fun x => valOfNat (2 ^ P.L x)) :=
    congr (shiftLNat (constNat 1) gL hL) (fun x => by simp)
  let gKK := depthKK gQ
  let gSubK : Gen Γ (fun x => valOfNat (subCount (P.q x) (Depth.kk (P.q x)))) :=
    congr (shiftLNat (constNat 1) (mulNat (constNat 2) (depthPre gQ gKK hKK))
        (Small.of_le_mul 2 hPreK (fun _ => le_rfl)))
      (fun x => by simp [subCount])
  let gNTr1 : Gen Γ (fun x => valOfNat (nTrHC (P.q x) 1)) :=
    genNTrHC gQ (constNat 1) hQ
  let gDescsK : Gen Γ (fun x => descTreeRow (P.q x) (P.L x) (P.xsArr x) (Depth.kk (P.q x))) :=
    congr (getValD gAllDescs gKK) (fun x => by
      unfold descTreeVal
      rw [valGetD_valOfFinVec _ _ (Depth.kk (P.q x)) (Nat.lt_succ_self _)]; rfl)
  let cY := finArgCtx Γ (fun x => 2 ^ P.L x) h2L
  have hSub_cY : Small cY (fun u => subCount (P.q u.x) (Depth.kk (P.q u.x))) := small_liftFin h2L hSubK
  congr
    (tabulate (fun x => 2 ^ P.L x)
      (fun x y =>
        valOfFinVec
          (fun s : Fin (subCount (P.q x) (Depth.kk (P.q x))) =>
            valOfFinVec
              (fun i : Fin (nTrHC (P.q x) 1) =>
                valOfZMod2Mat
                  ((descLevel_upto (P.q x) (P.hq x) (P.pub x) 1 (by omega) (by omega)).mat
                    ((by omega : Depth.kk (P.q x) + 1 - Depth.kk (P.q x) = 1) ▸
                      subDescAt (P.q x) (P.hq x) (P.xs x (Prop21.bitsEquivFin (P.L x) y))
                        (Depth.kk (P.q x)) le_rfl s) i))
              _root_.id)
          _root_.id)
      g2L h2L
      (let gDescsKY := getValD (liftFin gDescsK) finIdx
       let cS := finArgCtx cY (fun u => subCount (P.q u.x) (Depth.kk (P.q u.x))) hSub_cY
       have hNTr_cS : Small cS (fun v => nTrHC (P.q v.x.x) 1) := small_liftFin hSub_cY (small_liftFin h2L hNTr1)
       congr
         (tabulate (Γ := cY) (fun u => subCount (P.q u.x) (Depth.kk (P.q u.x)))
           (fun u s =>
             valOfFinVec
               (fun i : Fin (nTrHC (P.q u.x) 1) =>
                 valOfZMod2Mat
                   ((descLevel_upto (P.q u.x) (P.hq u.x) (P.pub u.x) 1 (by omega) (by omega)).mat
                     ((by omega : Depth.kk (P.q u.x) + 1 - Depth.kk (P.q u.x) = 1) ▸
                       subDescAt (P.q u.x) (P.hq u.x)
                         (P.xs u.x (Prop21.bitsEquivFin (P.L u.x) ⟨u.i, u.hi⟩))
                         (Depth.kk (P.q u.x)) le_rfl s) i))
               _root_.id)
           (liftFin gSubK) hSub_cY
           (let gGrid : Gen cS (fun v =>
                let d1 : Round.FDesc (polyWalshFamC (P.q v.x.x)) 1 :=
                  (by omega : Depth.kk (P.q v.x.x) + 1 - Depth.kk (P.q v.x.x) = 1) ▸
                    subDescAt (P.q v.x.x) (P.hq v.x.x)
                      (P.xs v.x.x (Prop21.bitsEquivFin (P.L v.x.x) ⟨v.x.i, v.x.hi⟩))
                      (Depth.kk (P.q v.x.x)) le_rfl ⟨v.i, v.hi⟩
                valOfFinVec
                  (fun i : Fin ((Round.shp (P.q v.x.x)).R 0) =>
                    valOfFinVec (fun j : Fin ((Round.shp (P.q v.x.x)).R 0) => valOfBits (d1.2 (i, j))) _root_.id)
                  _root_.id) :=
              congr (getValD (getValD (liftFin gDescsKY) finIdx) (constNat 2)) (fun (v : cS.X) => by
                rw [descTreeRow_eq_allDescsRow (P.q v.x.x) (P.hq v.x.x) (P.L v.x.x) (P.xs v.x.x) (P.xsArr v.x.x) (P.hxsArr v.x.x)
                  (Depth.kk (P.q v.x.x)) le_rfl]
                unfold allDescsRow
                rw [valGetD_valOfFinVec _ _ v.x.i v.x.hi]
                dsimp only [_root_.id]
                rw [valGetD_valOfFinVec _ _ v.i v.hi]
                dsimp only [_root_.id]
                rw [← valOfFDesc_cast (by omega : Depth.kk (P.q v.x.x) + 1 - Depth.kk (P.q v.x.x) = 1)]
                exact valGetD_valOfFDesc_one_two _)
            let cI := finArgCtx cS (fun v => nTrHC (P.q v.x.x) 1) hNTr_cS
            have hQ_cI : Small cI (fun w => P.q w.x.x.x) :=
              small_liftFin hNTr_cS (small_liftFin hSub_cY (small_liftFin h2L hQ))
            have hHc0_cI : Small cI (fun w => Round.hcL (P.q w.x.x.x) 0) :=
              small_liftFin hNTr_cS (small_liftFin hSub_cY (small_liftFin h2L hHc0))
            have hWL_cI : Small cI (fun w => CompileV3.wLeafC (P.q w.x.x.x)) :=
              small_liftFin hNTr_cS (small_liftFin hSub_cY (small_liftFin h2L hWLeaf))
            congr
              (tabulate (Γ := cS) (fun v => nTrHC (P.q v.x.x) 1)
                (fun v i =>
                  valOfZMod2Mat
                    ((descLevel_upto (P.q v.x.x) (P.hq v.x.x) (P.pub v.x.x) 1 (by omega) (by omega)).mat
                      ((by omega : Depth.kk (P.q v.x.x) + 1 - Depth.kk (P.q v.x.x) = 1) ▸
                        subDescAt (P.q v.x.x) (P.hq v.x.x)
                          (P.xs v.x.x (Prop21.bitsEquivFin (P.L v.x.x) ⟨v.x.i, v.x.hi⟩))
                          (Depth.kk (P.q v.x.x)) le_rfl ⟨v.i, v.hi⟩) i))
                (liftFin (liftFin gNTr1)) hNTr_cS
                (let gQ_i := liftFin (liftFin (liftFin gQ))
                 let gTau : Gen cI (fun w => valOfNat (eLeafTrC (P.hq w.x.x.x) ⟨w.i, w.hi⟩).1.1) :=
                   congr (divNat finIdx (constNat 2)) (fun (_ : cI.X) => rfl)
                 let gCol : Gen cI (fun w =>
                     valOfBits (Prop21.colAtSlot (P.q w.x.x.x) 0 (eLeafTrC (P.hq w.x.x.x) ⟨w.i, w.hi⟩).1 false)) :=
                   colAtSlot (τ := fun w : cI.X => (eLeafTrC (P.hq w.x.x.x) ⟨w.i, w.hi⟩).1)
                     gQ_i (constNat 0) gTau (constBool false) hHc0_cI
                 congr
                   (emitLeafMatComp (Γ := cI) (fun (w : cI.X) => P.hq w.x.x.x) hQ_cI
                     (desc := fun (w : cI.X) =>
                       castFDesc (by omega : Depth.kk (P.q w.x.x.x) + 1 - Depth.kk (P.q w.x.x.x) = 1)
                         (subDescAt (P.q w.x.x.x) (P.hq w.x.x.x)
                           (P.xs w.x.x.x (Prop21.bitsEquivFin (P.L w.x.x.x) ⟨w.x.x.i, w.x.x.hi⟩))
                           (Depth.kk (P.q w.x.x.x)) le_rfl ⟨w.x.i, w.x.hi⟩))
                     (col := fun (w : cI.X) => Prop21.colAtSlot (P.q w.x.x.x) 0 (eLeafTrC (P.hq w.x.x.x) ⟨w.i, w.hi⟩).1 false)
                     gQ_i (liftFin gGrid) gCol hWL_cI)
                   (fun (w : cI.X) => by
                     simp only [descLevel_upto_one, descLevel_one, leafLevelMatComp, castFDesc]
                     exact (valOfZMod2Mat_reindex_finCongr (wLevHC_one (P.q w.x.x.x)).symm _).symm)))
              (fun v => by rw [valOfFinVec_id_left, valOfFinVec_id_eq])))
         (fun u => by rw [valOfFinVec_id_left, valOfFinVec_id_eq])))
    (fun x => by
      rw [valOfFinVec_id_left]
      unfold allMatsRow
      simp only [Nat.sub_zero, valOfFinVec_id_eq])

/-- Polymorphic context view of `(q, L, xs, pub)` that lifts freely across `bind`, `scan`, and `tabulate`. -/
structure SelView (Γ : GenCtx) where
  q : Γ.X → ℕ
  hq : ∀ x, 4095 ≤ q x
  L : Γ.X → ℕ
  xs : ∀ x, Bits (Fin (L x)) → Round.FDesc (polyWalshFamC (q x)) (Depth.kk (q x) + 1)
  pub : ∀ x, PublicLevelData (q x)
  hpub : ∀ x, (pub x).Valid (hq x)
  gQ : Gen Γ (fun x => valOfNat (q x))
  gL : Gen Γ (fun x => valOfNat (L x))
  h2Q : Small Γ (fun x => 2 ^ q x)
  h2L : Small Γ (fun x => 2 ^ L x)

def SelView.ofParam {Γ : GenCtx} (P : SelParam Γ) : SelView Γ where
  q := P.q
  hq := P.hq
  L := P.L
  xs := P.xs
  pub := P.pub
  hpub := P.hpub
  gQ := selQ P
  gL := selL P
  h2Q := small_selTwoPowQ P
  h2L := small_selTwoPowL P

abbrev SelView.liftScan {Γ : GenCtx} {n : Γ.X → ℕ} {s : Γ.X → ℕ → Val}
    {hn : Small Γ n} {hs : ∃ c, ∀ x i, i ≤ n x → (s x i).bitLen ≤ polyBd c (Γ.size x)}
    (V : SelView Γ) : SelView (scanStepCtx Γ n s hn hs) where
  q := fun z => V.q z.x
  hq := fun z => V.hq z.x
  L := fun z => V.L z.x
  xs := fun z => V.xs z.x
  pub := fun z => V.pub z.x
  hpub := fun z => V.hpub z.x
  gQ := Gen.liftScan V.gQ
  gL := Gen.liftScan V.gL
  h2Q := small_liftScan' V.h2Q
  h2L := small_liftScan' V.h2L

abbrev SelView.liftBind {Γ : GenCtx} {f₁ : Γ.X → Val} {hf₁ : Small Γ (fun x => (f₁ x).bitLen)}
    (V : SelView Γ) : SelView (bindCtx Γ hf₁) where
  q := V.q
  hq := V.hq
  L := V.L
  xs := V.xs
  pub := V.pub
  hpub := V.hpub
  gQ := Gen.liftBind V.gQ
  gL := Gen.liftBind V.gL
  h2Q := small_liftBind V.h2Q
  h2L := small_liftBind V.h2L

abbrev SelView.liftFin {Γ : GenCtx} {n : Γ.X → ℕ} {hn : Small Γ n}
    (V : SelView Γ) : SelView (finArgCtx Γ n hn) where
  q := fun u => V.q u.x
  hq := fun u => V.hq u.x
  L := fun u => V.L u.x
  xs := fun u => V.xs u.x
  pub := fun u => V.pub u.x
  hpub := fun u => V.hpub u.x
  gQ := Gen.liftFin V.gQ
  gL := Gen.liftFin V.gL
  h2Q := small_liftFin hn V.h2Q
  h2L := small_liftFin hn V.h2L

private lemma subDescAt_packedChild_eq {q mv : ℕ} (hq : 4095 ≤ q) (hmv : mv < Depth.kk q)
    (d : Round.FDesc (polyWalshFamC q) (Depth.kk q + 1))
    (s : Fin (subCount q (Depth.kk q - (mv + 1))))
    (col : Fin (Round.hcL q (mv + 1)) → Bool)
    (alt : Node.AltG (Round.hcL q (mv + 1)) (Round.jcL q (mv + 1))) :
    let j := Depth.kk q - (mv + 1)
    let R := 2 ^ Depth.uu q j
    let pEnc := (encBLC hq (mv + 1) alt.1).1
    let rEnc := (encBLC hq (mv + 1) (Prog.nbr col alt.1 alt.2)).1
    ∃ hchLt : s.1 * (R * R) + (pEnc * R + rEnc) < subCount q (Depth.kk q - mv),
      castFDesc (by omega : Depth.kk q + 1 - (Depth.kk q - mv) = mv + 1)
        (subDescAt q hq d (Depth.kk q - mv) (Nat.sub_le _ _) ⟨s.1 * (R * R) + (pEnc * R + rEnc), hchLt⟩) =
      packedChildDescC hq
        (castFDesc (by omega : Depth.kk q + 1 - j = mv + 2)
          (subDescAt q hq d j (Nat.sub_le _ _) s))
        col alt := by
  intro j R pEnc rEnc
  have hjlt : j < Depth.kk q := by omega
  have hj1 : j + 1 = Depth.kk q - mv := by omega
  have hsub := subCount_succ (q := q) hjlt
  have hR : (Round.shp q).R (mv + 1) = R := by
    have h1 : mv + 1 = Depth.kk q - j := by omega
    rw [h1]; exact shp_R_kk_sub hjlt
  have hpLt : pEnc < R := hR ▸ (encBLC hq (mv + 1) alt.1).2
  have hrLt : rEnc < R := hR ▸ (encBLC hq (mv + 1) (Prog.nbr col alt.1 alt.2)).2
  have hrcLt : pEnc * R + rEnc < R * R := by
    have hm1 := Nat.mul_le_mul_right R hpLt; rw [Nat.succ_mul] at hm1; omega
  have hchLt : s.1 * (R * R) + (pEnc * R + rEnc) < subCount q (Depth.kk q - mv) := by
    rw [← hj1, hsub]
    have hs2 : s.1 < subCount q j := s.2
    have hm1 := Nat.mul_le_mul_right (R * R) hs2
    rw [Nat.succ_mul] at hm1
    change s.1 * (R * R) + (pEnc * R + rEnc) < subCount q j * (R * R)
    omega
  refine ⟨hchLt, ?_⟩
  have hgen : ∀ (j1 : ℕ) (hj1' : j1 = j + 1) (hj1le : j1 ≤ Depth.kk q)
      (s1 : Fin (subCount q j1)) (hs1 : s1.1 = s.1 * (R * R) + (pEnc * R + rEnc)),
      castFDesc (by omega : Depth.kk q + 1 - j1 = mv + 1) (subDescAt q hq d j1 hj1le s1) =
      packedChildDescC hq (castFDesc (by omega : Depth.kk q + 1 - j = mv + 2) (subDescAt q hq d j (Nat.sub_le _ _) s)) col alt := by
    intro j1 hj1' hj1le s1 hs1
    subst hj1'
    have heqH : Depth.kk q + 1 - (j + 1) = mv + 1 := by omega
    have hcast2 : ∀ {a b : ℕ} (hab : a = b)
        (e1 : Depth.kk q + 1 - j = a + 1) (e2 : Depth.kk q + 1 - j = b + 1)
        (f : Round.FDesc (polyWalshFamC q) (Depth.kk q + 1 - j))
        (i₁ i₂ : Fin ((Round.shp q).R a)),
        hab ▸ (e1 ▸ f : Round.FDesc (polyWalshFamC q) (a + 1)).2 (i₁, i₂) =
          (e2 ▸ f : Round.FDesc (polyWalshFamC q) (b + 1)).2
            (finCongr (by rw [hab]) i₁, finCongr (by rw [hab]) i₂) := by
      intro a b hab; subst hab; intro _ _ _ _ _; rfl
    have hdiv1 : s1.1 / (R * R) = s.1 := by
      rw [hs1, mul_comm s.1 (R * R), Nat.mul_add_div (by positivity), Nat.div_eq_of_lt hrcLt, add_zero]
    have hmod1 : s1.1 % (R * R) = pEnc * R + rEnc := by
      rw [hs1, mul_comm s.1 (R * R), Nat.mul_add_mod, Nat.mod_eq_of_lt hrcLt]
    have hdiv2 : (s1.1 % (R * R)) / R = pEnc := by
      rw [hmod1, mul_comm pEnc R, Nat.mul_add_div (by positivity), Nat.div_eq_of_lt hrLt, add_zero]
    have hmod2 : (s1.1 % (R * R)) % R = rEnc := by
      rw [hmod1, mul_comm pEnc R, Nat.mul_add_mod, Nat.mod_eq_of_lt hrLt]
    have hp1 : (finProdFinEquiv.symm (finCongr hsub s1)).1 = s := by
      apply Fin.ext; simp [finProdFinEquiv_symm_apply, Fin.divNat, R, hdiv1]
    have hrc1 : (finProdFinEquiv.symm (finProdFinEquiv.symm (finCongr hsub s1)).2).1.1 = pEnc := by
      simp [finProdFinEquiv_symm_apply, Fin.divNat, Fin.modNat, R, hdiv2]
    have hrc2 : (finProdFinEquiv.symm (finProdFinEquiv.symm (finCongr hsub s1)).2).2.1 = rEnc := by
      simp [finProdFinEquiv_symm_apply, Fin.modNat, R, hmod2]
    unfold castFDesc packedChildDescC
    conv_lhs => unfold subDescAt
    dsimp only
    rw [hp1, hcast2 heqH (by omega) (by omega)]
    refine congrArg _ (Prod.ext (Fin.ext ?_) (Fin.ext ?_))
    · change (finProdFinEquiv.symm (finProdFinEquiv.symm (finCongr hsub s1)).2).1.1 = pEnc
      exact hrc1
    · change (finProdFinEquiv.symm (finProdFinEquiv.symm (finCongr hsub s1)).2).2.1 = rEnc
      exact hrc2
  exact hgen (Depth.kk q - mv) hj1.symm (Nat.sub_le _ _) _ rfl

private lemma bankData_evEH_eq {q mv : ℕ} (hq : 4095 ≤ q) (hmv : mv < Depth.kk q)
    (G : Fin (Prop21.Mgrp q (Depth.kk q - (mv + 1))) →
      Fin (Prop21.qSz q (Depth.kk q - (mv + 1))) × Fin (Prop21.qSz q (Depth.kk q - (mv + 1))) →
      Fin (nTrHC q (mv + 1)) → Matrix (Fin (wLevHC q (mv + 1))) (Fin (wLevHC q (mv + 1))) (ZMod 2)) :
    valOfFinVec (fun a =>
      valOfFinVec (fun e : Fin (Supply.nEv (Prop21.qSz q (Depth.kk q - (mv + 1))) (nTrHC q (mv + 1))) =>
        valOfZMod2Mat (Supply.bankData (Supply.evE (Prop21.qSz q (Depth.kk q - (mv + 1))) (nTrHC q (mv + 1)))
          (fun (_ : Bits (Fin (0 + 0 + 0))) => G) (fun k => k.elim0) a e)) _root_.id) _root_.id =
    valOfFinVec (fun a =>
      valOfFinVec (fun e : Fin (Prop21.hEv q (Depth.kk q - (mv + 1))) =>
        valOfZMod2Mat (Supply.bankData (Prop21.evEH hq (by omega) hmv)
          (fun (_ : Bits (Fin (0 + 0 + 0))) => G) (fun k => k.elim0) a e)) _root_.id) _root_.id := by
  rw [valOfFinVec_id_eq, valOfFinVec_id_eq]
  congr 1; apply List.ext_getElem
  · simp
  · intro a ha1 ha2
    simp only [List.getElem_ofFn, valOfFinVec_id_eq]
    congr 1
    have hHtr : nTrHC q (mv + 1) = Prop21.Htr q (Depth.kk q - (mv + 1)) := by
      rw [nTrHC_eq hq (mv + 1)]
      exact Prop21.nTrH_eq_Htr hq (by omega) hmv
    have hEvEq : Supply.nEv (Prop21.qSz q (Depth.kk q - (mv + 1))) (nTrHC q (mv + 1)) =
        Prop21.hEv q (Depth.kk q - (mv + 1)) := by
      rw [hHtr]; rfl
    apply List.ext_getElem
    · simp [hEvEq]
    · intro e he1 he2
      have he1' : e < Supply.nEv (Prop21.qSz q (Depth.kk q - (mv + 1))) (nTrHC q (mv + 1)) := by
        rw [List.length_ofFn] at he1; exact he1
      have he2' : e < Prop21.hEv q (Depth.kk q - (mv + 1)) := by
        rw [List.length_ofFn] at he2; exact he2
      simp only [List.getElem_ofFn, Supply.bankData]
      have h1 : ∀ (H1 H2 : ℕ) (hH : H1 = H2) (qS : ℕ) (eIdx : ℕ)
          (h1' : eIdx < Supply.nEv qS H1) (h2' : eIdx < Supply.nEv qS H2),
          (Supply.evE qS H1 ⟨eIdx, h1'⟩).1.1 = (Supply.evE qS H2 ⟨eIdx, h2'⟩).1.1 ∧
          (Supply.evE qS H1 ⟨eIdx, h1'⟩).2 = (Supply.evE qS H2 ⟨eIdx, h2'⟩).2 := by
        intro H1 H2 hH; subst hH; intro _ _ _ _; exact ⟨rfl, rfl⟩
      obtain ⟨hc1, hc2⟩ := h1 _ _ hHtr _ e he1' he2'
      have hev1 : (Prop21.evEH hq (by omega) hmv ⟨e, he2'⟩).1 =
          (Supply.evE _ (nTrHC q (mv + 1)) ⟨e, he1'⟩).1 := by
        apply Fin.ext
        simp only [Prop21.evEH, Equiv.trans_apply, Equiv.prodCongr_apply, Prod.map_apply,
          finCongr_apply, Fin.val_cast]
        exact hc1.symm
      have hev2 : (Prop21.evEH hq (by omega) hmv ⟨e, he2'⟩).2 =
          (Supply.evE _ (nTrHC q (mv + 1)) ⟨e, he1'⟩).2 := by
        simp only [Prop21.evEH, Equiv.trans_apply, Equiv.prodCongr_apply, Prod.map_apply,
          Equiv.refl_apply]
        exact hc2.symm
      rw [hev1, hev2]

private lemma packedLevelMat_eq_fhatOneTile {q mv : ℕ} (hq : 4095 ≤ q) (hmv : mv < Depth.kk q)
    (pub : PublicLevelData q)
    (desc : Round.FDesc (polyWalshFamC q) (mv + 2))
    (i : Fin (nTrHC q (mv + 2))) :
    let Gfn := fun (a : Fin (Prop21.Mgrp q (Depth.kk q - (mv + 1))))
        (ps : Fin (Prop21.qSz q (Depth.kk q - (mv + 1))) × Fin (Prop21.qSz q (Depth.kk q - (mv + 1))))
        (c : Fin (nTrHC q (mv + 1))) =>
      (descLevel_upto q hq pub (mv + 1) (by omega) (by omega)).mat
        (packedChildDescC hq desc
          (Prop21.colAtSlot q (mv + 1) (Prop21.ePackTr hq (by omega) hmv i) false)
          ((Prop21.altToGE hq hmv).symm (a, ps)))
        c
    valOfZMod2Mat (Bank.BatchW.Fhat
      (oneTileC (Prop21.hEv q (Depth.kk q - (mv + 1))) (wLevHC q (mv + 1)) (wLevHC_pos hq (mv + 1)))
      (levelBankMC q hq pub (Depth.kk q - (mv + 1)) (by omega))
      (Supply.bankData (Prop21.evEH hq (by omega) hmv)
        (fun (_ : Bits (Fin (0 + 0 + 0))) => Gfn) (fun k => k.elim0))) =
    valOfZMod2Mat ((descLevel_upto q hq pub (mv + 2) (by omega) (by omega)).mat desc i) := by
  have hle : mv + 2 ≤ Depth.kk q + 1 := by omega
  rw [descLevel_upto_succ q hq pub (by omega) hle]
  simp only [descLevel_succ, packedLevelMatComp, packedParentMatAtC, packParentMatC, packBankMatC]
  exact (valOfZMod2Mat_reindex_finCongr
    (wLevHC_succ (q := q) (H := mv + 1) (by omega) hmv).symm _).symm

/-- Helper: emit ONE matrix `mat(y, s, i)` at height `m + 2` from `prevY` (`allMatsRow m` at `y`). -/
private def emitPackedMatsOneEntry {Γ : GenCtx} (P : SelView Γ) {m : Γ.X → ℕ}
    (hm : ∀ x, m x < Depth.kk (P.q x))
    {y : ∀ x, Fin (2 ^ P.L x)}
    {s : ∀ x, Fin (subCount (P.q x) (Depth.kk (P.q x) - (m x + 1)))}
    {i : ∀ x, Fin (nTrHC (P.q x) (m x + 2))}
    (gH : Gen Γ (fun x => valOfNat (m x + 1)))
    (gMgrp : Gen Γ (fun x => valOfNat (Prop21.Mgrp (P.q x) (Depth.kk (P.q x) - (m x + 1)))))
    (gQSz : Gen Γ (fun x => valOfNat (Prop21.qSz (P.q x) (Depth.kk (P.q x) - (m x + 1)))))
    (gQSz2 : Gen Γ (fun x =>
      valOfNat (Prop21.qSz (P.q x) (Depth.kk (P.q x) - (m x + 1)) *
        Prop21.qSz (P.q x) (Depth.kk (P.q x) - (m x + 1)))))
    (gNTrCur : Gen Γ (fun x => valOfNat (nTrHC (P.q x) (m x + 1))))
    (gWCur : Gen Γ (fun x => valOfNat (wLevHC (P.q x) (m x + 1))))
    (gRb : Gen Γ (fun x => valOfNat (bankRC (P.q x) (Depth.kk (P.q x) - (m x + 1)))))
    (gHEv : Gen Γ (fun x => valOfNat (Prop21.hEv (P.q x) (Depth.kk (P.q x) - (m x + 1)))))
    (gBankM : Gen Γ (fun x =>
      valOfFinVec (fun a => valOfFinVec BankDet.valOfEdge
        (levelBankMC (P.q x) (P.hq x) (P.pub x) (Depth.kk (P.q x) - (m x + 1)) (by have := hm x; omega) a)) _root_.id))
    (gR : Gen Γ (fun x => valOfNat (2 ^ Depth.uu (P.q x) (Depth.kk (P.q x) - (m x + 1)))))
    (gR2 : Gen Γ (fun x =>
      valOfNat (2 ^ Depth.uu (P.q x) (Depth.kk (P.q x) - (m x + 1)) *
        2 ^ Depth.uu (P.q x) (Depth.kk (P.q x) - (m x + 1)))))
    (gPrevY : Gen Γ (fun x =>
      valOfFinVec (fun s' : Fin (subCount (P.q x) (Depth.kk (P.q x) - m x)) =>
        valOfFinVec (fun c : Fin (nTrHC (P.q x) (m x + 1)) =>
          valOfZMod2Mat
            ((descLevel_upto (P.q x) (P.hq x) (P.pub x) (m x + 1) (by omega) (by have := hm x; omega)).mat
              (castFDesc (by have := hm x; omega : Depth.kk (P.q x) + 1 - (Depth.kk (P.q x) - m x) = m x + 1)
                (subDescAt (P.q x) (P.hq x) (P.xs x (Prop21.bitsEquivFin (P.L x) (y x)))
                  (Depth.kk (P.q x) - m x) (Nat.sub_le _ _) s')) c)) _root_.id) _root_.id))
    (gS : Gen Γ (fun x => valOfNat (s x).1))
    (gI : Gen Γ (fun x => valOfNat (i x).1))
    (hHc : Small Γ (fun x => Round.hcL (P.q x) (m x + 1)))
    (hMgrp : Small Γ (fun x => Prop21.Mgrp (P.q x) (Depth.kk (P.q x) - (m x + 1))))
    (hQSz : Small Γ (fun x => Prop21.qSz (P.q x) (Depth.kk (P.q x) - (m x + 1))))
    (hNTrCur : Small Γ (fun x => nTrHC (P.q x) (m x + 1)))
    (hWCur : Small Γ (fun x => wLevHC (P.q x) (m x + 1)))
    (hRb : Small Γ (fun x => bankRC (P.q x) (Depth.kk (P.q x) - (m x + 1))))
    (hHEv : Small Γ (fun x => Prop21.hEv (P.q x) (Depth.kk (P.q x) - (m x + 1))))
    (hAddr : Small Γ (fun x => Prop21.addrExp (P.q x) (m x + 1))) :
    Gen Γ (fun x =>
      valOfZMod2Mat
        ((descLevel_upto (P.q x) (P.hq x) (P.pub x) (m x + 2) (by omega) (by have := hm x; omega)).mat
          (castFDesc (by have := hm x; omega : Depth.kk (P.q x) + 1 - (Depth.kk (P.q x) - (m x + 1)) = m x + 2)
            (subDescAt (P.q x) (P.hq x) (P.xs x (Prop21.bitsEquivFin (P.L x) (y x)))
              (Depth.kk (P.q x) - (m x + 1)) (Nat.sub_le _ _) (s x))) (i x))) :=
  have hQSz2 : Small Γ (fun x =>
      Prop21.qSz (P.q x) (Depth.kk (P.q x) - (m x + 1)) *
      Prop21.qSz (P.q x) (Depth.kk (P.q x) - (m x + 1))) := Small.mul hQSz hQSz
  let gCol : Gen Γ (fun x =>
      valOfBits (Prop21.colAtSlot (P.q x) (m x + 1)
        (Prop21.ePackTr (P.hq x) (by omega) (hm x) (i x)) false)) :=
    colAtSlot (τ := fun x => Prop21.ePackTr (P.hq x) (by omega) (hm x) (i x))
      P.gQ gH (congr gI (fun _ => rfl)) (constBool false) hHc
  let Gfn : ∀ x,
      Fin (Prop21.Mgrp (P.q x) (Depth.kk (P.q x) - (m x + 1))) →
      Fin (Prop21.qSz (P.q x) (Depth.kk (P.q x) - (m x + 1))) ×
        Fin (Prop21.qSz (P.q x) (Depth.kk (P.q x) - (m x + 1))) →
      Fin (nTrHC (P.q x) (m x + 1)) →
      Matrix (Fin (wLevHC (P.q x) (m x + 1))) (Fin (wLevHC (P.q x) (m x + 1))) (ZMod 2) :=
    fun x a ps c =>
      (descLevel_upto (P.q x) (P.hq x) (P.pub x) (m x + 1) (by omega) (by have := hm x; omega)).mat
        (packedChildDescC (P.hq x)
          (castFDesc (by have := hm x; omega : Depth.kk (P.q x) + 1 - (Depth.kk (P.q x) - (m x + 1)) = m x + 2)
            (subDescAt (P.q x) (P.hq x) (P.xs x (Prop21.bitsEquivFin (P.L x) (y x)))
              (Depth.kk (P.q x) - (m x + 1)) (Nat.sub_le _ _) (s x)))
          (Prop21.colAtSlot (P.q x) (m x + 1) (Prop21.ePackTr (P.hq x) (by omega) (hm x) (i x)) false)
          ((Prop21.altToGE (P.hq x) (hm x)).symm (a, ps)))
        c
  let cA := finArgCtx Γ (fun x => Prop21.Mgrp (P.q x) (Depth.kk (P.q x) - (m x + 1))) hMgrp
  have hQSz2_cA : Small cA (fun a =>
      Prop21.qSz (P.q a.x) (Depth.kk (P.q a.x) - (m a.x + 1)) *
      Prop21.qSz (P.q a.x) (Depth.kk (P.q a.x) - (m a.x + 1))) :=
    small_liftFin hMgrp hQSz2
  let gG : Gen Γ (fun x =>
      valOfFinVec (fun a =>
        valOfFinVec (fun pIdx =>
          valOfFinVec (fun c => valOfZMod2Mat (Gfn x a (finProdFinEquiv.symm pIdx) c)) _root_.id) _root_.id) _root_.id) :=
    congr
      (tabulate (Γ := Γ) (fun x => Prop21.Mgrp (P.q x) (Depth.kk (P.q x) - (m x + 1)))
        (fun x a =>
          valOfFinVec (fun pIdx =>
            valOfFinVec (fun c => valOfZMod2Mat (Gfn x a (finProdFinEquiv.symm pIdx) c)) _root_.id) _root_.id)
        gMgrp hMgrp
        (let cP := finArgCtx cA (fun a =>
             Prop21.qSz (P.q a.x) (Depth.kk (P.q a.x) - (m a.x + 1)) *
             Prop21.qSz (P.q a.x) (Depth.kk (P.q a.x) - (m a.x + 1))) hQSz2_cA
         have hAddr_cP : Small cP (fun z => Prop21.addrExp (P.q z.x.x) (m z.x.x + 1)) :=
           small_liftFin hQSz2_cA (small_liftFin hMgrp hAddr)
         congr
           (tabulate (Γ := cA) (fun a =>
               Prop21.qSz (P.q a.x) (Depth.kk (P.q a.x) - (m a.x + 1)) *
               Prop21.qSz (P.q a.x) (Depth.kk (P.q a.x) - (m a.x + 1)))
             (fun a pIdx =>
               valOfFinVec (fun c => valOfZMod2Mat (Gfn a.x ⟨a.i, a.hi⟩ (finProdFinEquiv.symm pIdx) c)) _root_.id)
             (liftFin gQSz2) hQSz2_cA
             (let gQSz_p := liftFin (liftFin gQSz)
              let gS1 : Gen cP (fun z => valOfNat (finProdFinEquiv.symm (⟨z.i, z.hi⟩ : Fin _)).1.1) :=
                congr (divNat finIdx gQSz_p) (fun (z : cP.X) => by
                  simp [finProdFinEquiv_symm_apply, Fin.divNat])
              let gS2 : Gen cP (fun z => valOfNat (finProdFinEquiv.symm (⟨z.i, z.hi⟩ : Fin _)).2.1) :=
                congr (modNat finIdx gQSz_p) (fun (z : cP.X) => by
                  simp [finProdFinEquiv_symm_apply, Fin.modNat])
              let gPR := emitPackedChildIdx (Γ := cP)
                (q := fun z => P.q z.x.x) (H := fun z => m z.x.x + 1)
                (fun z => P.hq z.x.x) (fun z => hm z.x.x)
                (col := fun z => Prop21.colAtSlot (P.q z.x.x) (m z.x.x + 1)
                  (Prop21.ePackTr (P.hq z.x.x) (by omega) (hm z.x.x) (i z.x.x)) false)
                (a := fun z => ⟨z.x.i, z.x.hi⟩)
                (s := fun z => finProdFinEquiv.symm ⟨z.i, z.hi⟩)
                (liftFin (liftFin P.gQ)) (liftFin (liftFin gH)) hAddr_cP
                (liftFin (liftFin gCol)) (liftFin finIdx) gS1 gS2
              let gChildIdx := addNat (mulNat (liftFin (liftFin gS)) (liftFin (liftFin gR2)))
                (addNat (mulNat (fst gPR) (liftFin (liftFin gR))) (snd gPR))
              congr (getValD (liftFin (liftFin gPrevY)) gChildIdx) (fun (z : cP.X) => by
                obtain ⟨hchLt, hdescEq⟩ := subDescAt_packedChild_eq (P.hq z.x.x) (hm z.x.x)
                  (P.xs z.x.x (Prop21.bitsEquivFin (P.L z.x.x) (y z.x.x))) (s z.x.x)
                  (Prop21.colAtSlot (P.q z.x.x) (m z.x.x + 1) (Prop21.ePackTr (P.hq z.x.x) (by omega) (hm z.x.x) (i z.x.x)) false)
                  ((Prop21.altToGE (P.hq z.x.x) (hm z.x.x)).symm (⟨z.x.i, z.x.hi⟩, finProdFinEquiv.symm ⟨z.i, z.hi⟩))
                rw [valGetD_valOfFinVec _ _ _ hchLt]
                dsimp only [_root_.id, Gfn]
                congr 1; funext c; congr 1; congr 1)))
           (fun a => by rw [valOfFinVec_id_left, valOfFinVec_id_eq])))
      (fun x => by rw [valOfFinVec_id_left, valOfFinVec_id_eq])
  let gBankData := emitBankDataMat (Γ := Γ)
    (M := fun x => Prop21.Mgrp (P.q x) (Depth.kk (P.q x) - (m x + 1)))
    (q := fun x => Prop21.qSz (P.q x) (Depth.kk (P.q x) - (m x + 1)))
    (H := fun x => nTrHC (P.q x) (m x + 1))
    (wd := fun x => wLevHC (P.q x) (m x + 1))
    (G := Gfn)
    gMgrp gQSz gNTrCur gWCur hMgrp hQSz hNTrCur hWCur gG
  let gBankData' : Gen Γ (fun x =>
      valOfFinVec (fun a =>
        valOfFinVec (fun e : Fin (Prop21.hEv (P.q x) (Depth.kk (P.q x) - (m x + 1))) =>
          valOfZMod2Mat (Supply.bankData (Prop21.evEH (P.hq x) (by omega) (hm x))
            (fun (_ : Bits (Fin (0 + 0 + 0))) => Gfn x) (fun k => k.elim0) a e)) _root_.id) _root_.id) :=
    congr gBankData (fun x => bankData_evEH_eq (P.hq x) (hm x) (Gfn x))
  congr
    (emitFhatOneTile (Γ := Γ)
      (M := fun x => Prop21.Mgrp (P.q x) (Depth.kk (P.q x) - (m x + 1)))
      (h := fun x => Prop21.hEv (P.q x) (Depth.kk (P.q x) - (m x + 1)))
      (R := fun x => bankRC (P.q x) (Depth.kk (P.q x) - (m x + 1)))
      (wd := fun x => wLevHC (P.q x) (m x + 1))
      (fun x => wLevHC_pos (P.hq x) (m x + 1))
      (m := fun x => levelBankMC (P.q x) (P.hq x) (P.pub x)
        (Depth.kk (P.q x) - (m x + 1)) (by have := hm x; omega))
      (fun x => levelBankMC_isBank (P.hq x) (P.hpub x) _ _)
      (F := fun x => Supply.bankData (Prop21.evEH (P.hq x) (by omega) (hm x))
        (fun (_ : Bits (Fin (0 + 0 + 0))) => Gfn x) (fun k => k.elim0))
      gMgrp gHEv gRb gWCur hMgrp hHEv hRb hWCur gBankM gBankData')
    (fun x => packedLevelMat_eq_fhatOneTile (P.hq x) (hm x) (P.pub x)
      (castFDesc (by have := hm x; omega : Depth.kk (P.q x) + 1 - (Depth.kk (P.q x) - (m x + 1)) = m x + 2)
        (subDescAt (P.q x) (P.hq x) (P.xs x (Prop21.bitsEquivFin (P.L x) (y x)))
          (Depth.kk (P.q x) - (m x + 1)) (Nat.sub_le _ _) (s x)))
      (i x))

private lemma levelBankInfoVal_getArrD_0 {q j : ℕ} (hq : 4095 ≤ q) (pub : PublicLevelData q)
    (hj : j < Depth.kk q) :
    valGetD (Gen.levelBankInfoVal q hq pub j hj) 0 = valOfNat (bankRC q j) := by
  simp [Gen.levelBankInfoVal]

private lemma levelBankInfoVal_getArrD_2 {q j : ℕ} (hq : 4095 ≤ q) (pub : PublicLevelData q)
    (hj : j < Depth.kk q) :
    valGetD (Gen.levelBankInfoVal q hq pub j hj) 2 =
      valOfFinVec (fun a => valOfFinVec BankDet.valOfEdge (levelBankMC q hq pub j hj a)) _root_.id := by
  simp [Gen.levelBankInfoVal]

/-- Helper: emit all `nTrHC q (m + 2)` matrices for a fixed `(y, s)` at height `m + 2`. -/
private def emitPackedMatsForS {Γ : GenCtx} (P : SelView Γ) {m : Γ.X → ℕ}
    (hm : ∀ x, m x < Depth.kk (P.q x))
    {y : ∀ x, Fin (2 ^ P.L x)}
    {s : ∀ x, Fin (subCount (P.q x) (Depth.kk (P.q x) - (m x + 1)))}
    (gH : Gen Γ (fun x => valOfNat (m x + 1)))
    (gNTrNext : Gen Γ (fun x => valOfNat (nTrHC (P.q x) (m x + 2))))
    (gMgrp : Gen Γ (fun x => valOfNat (Prop21.Mgrp (P.q x) (Depth.kk (P.q x) - (m x + 1)))))
    (gQSz : Gen Γ (fun x => valOfNat (Prop21.qSz (P.q x) (Depth.kk (P.q x) - (m x + 1)))))
    (gQSz2 : Gen Γ (fun x =>
      valOfNat (Prop21.qSz (P.q x) (Depth.kk (P.q x) - (m x + 1)) *
        Prop21.qSz (P.q x) (Depth.kk (P.q x) - (m x + 1)))))
    (gNTrCur : Gen Γ (fun x => valOfNat (nTrHC (P.q x) (m x + 1))))
    (gWCur : Gen Γ (fun x => valOfNat (wLevHC (P.q x) (m x + 1))))
    (gRb : Gen Γ (fun x => valOfNat (bankRC (P.q x) (Depth.kk (P.q x) - (m x + 1)))))
    (gHEv : Gen Γ (fun x => valOfNat (Prop21.hEv (P.q x) (Depth.kk (P.q x) - (m x + 1)))))
    (gBankM : Gen Γ (fun x =>
      valOfFinVec (fun a => valOfFinVec BankDet.valOfEdge
        (levelBankMC (P.q x) (P.hq x) (P.pub x) (Depth.kk (P.q x) - (m x + 1)) (by have := hm x; omega) a)) _root_.id))
    (gR : Gen Γ (fun x => valOfNat (2 ^ Depth.uu (P.q x) (Depth.kk (P.q x) - (m x + 1)))))
    (gR2 : Gen Γ (fun x =>
      valOfNat (2 ^ Depth.uu (P.q x) (Depth.kk (P.q x) - (m x + 1)) *
        2 ^ Depth.uu (P.q x) (Depth.kk (P.q x) - (m x + 1)))))
    (gPrevY : Gen Γ (fun x =>
      valOfFinVec (fun s' : Fin (subCount (P.q x) (Depth.kk (P.q x) - m x)) =>
        valOfFinVec (fun c : Fin (nTrHC (P.q x) (m x + 1)) =>
          valOfZMod2Mat
            ((descLevel_upto (P.q x) (P.hq x) (P.pub x) (m x + 1) (by omega) (by have := hm x; omega)).mat
              (castFDesc (by have := hm x; omega : Depth.kk (P.q x) + 1 - (Depth.kk (P.q x) - m x) = m x + 1)
                (subDescAt (P.q x) (P.hq x) (P.xs x (Prop21.bitsEquivFin (P.L x) (y x)))
                  (Depth.kk (P.q x) - m x) (Nat.sub_le _ _) s')) c)) _root_.id) _root_.id))
    (gS : Gen Γ (fun x => valOfNat (s x).1))
    (hNTrNext : Small Γ (fun x => nTrHC (P.q x) (m x + 2)))
    (hHc : Small Γ (fun x => Round.hcL (P.q x) (m x + 1)))
    (hMgrp : Small Γ (fun x => Prop21.Mgrp (P.q x) (Depth.kk (P.q x) - (m x + 1))))
    (hQSz : Small Γ (fun x => Prop21.qSz (P.q x) (Depth.kk (P.q x) - (m x + 1))))
    (hNTrCur : Small Γ (fun x => nTrHC (P.q x) (m x + 1)))
    (hWCur : Small Γ (fun x => wLevHC (P.q x) (m x + 1)))
    (hRb : Small Γ (fun x => bankRC (P.q x) (Depth.kk (P.q x) - (m x + 1))))
    (hHEv : Small Γ (fun x => Prop21.hEv (P.q x) (Depth.kk (P.q x) - (m x + 1))))
    (hAddr : Small Γ (fun x => Prop21.addrExp (P.q x) (m x + 1))) :
    Gen Γ (fun x =>
      valOfFinVec
        (fun i : Fin (nTrHC (P.q x) (m x + 2)) =>
          valOfZMod2Mat
            ((descLevel_upto (P.q x) (P.hq x) (P.pub x) (m x + 2) (by omega) (by have := hm x; omega)).mat
              (castFDesc (by have := hm x; omega : Depth.kk (P.q x) + 1 - (Depth.kk (P.q x) - (m x + 1)) = m x + 2)
                (subDescAt (P.q x) (P.hq x) (P.xs x (Prop21.bitsEquivFin (P.L x) (y x)))
                  (Depth.kk (P.q x) - (m x + 1)) (Nat.sub_le _ _) (s x))) i))
        _root_.id) :=
  let cI := finArgCtx Γ (fun x => nTrHC (P.q x) (m x + 2)) hNTrNext
  let VI : SelView cI := P.liftFin (hn := hNTrNext)
  congr
    (tabulate (Γ := Γ) (fun x => nTrHC (P.q x) (m x + 2))
      (fun x i =>
        valOfZMod2Mat
          ((descLevel_upto (P.q x) (P.hq x) (P.pub x) (m x + 2) (by omega) (by have := hm x; omega)).mat
            (castFDesc (by have := hm x; omega : Depth.kk (P.q x) + 1 - (Depth.kk (P.q x) - (m x + 1)) = m x + 2)
              (subDescAt (P.q x) (P.hq x) (P.xs x (Prop21.bitsEquivFin (P.L x) (y x)))
                (Depth.kk (P.q x) - (m x + 1)) (Nat.sub_le _ _) (s x))) i))
      gNTrNext hNTrNext
      (emitPackedMatsOneEntry (Γ := cI) VI (m := fun w => m w.x) (fun w => hm w.x)
        (y := fun w => y w.x) (s := fun w => s w.x) (i := fun w => ⟨w.i, w.hi⟩)
        (liftFin gH) (liftFin gMgrp) (liftFin gQSz) (liftFin gQSz2)
        (liftFin gNTrCur) (liftFin gWCur) (liftFin gRb) (liftFin gHEv)
        (liftFin gBankM) (liftFin gR) (liftFin gR2) (liftFin gPrevY) (liftFin gS) finIdx
        (small_liftFin hNTrNext hHc) (small_liftFin hNTrNext hMgrp)
        (small_liftFin hNTrNext hQSz) (small_liftFin hNTrNext hNTrCur)
        (small_liftFin hNTrNext hWCur) (small_liftFin hNTrNext hRb)
        (small_liftFin hNTrNext hHEv) (small_liftFin hNTrNext hAddr)))
    (fun x => by rw [valOfFinVec_id_left, valOfFinVec_id_eq])

/-- Helper: emit `allMatsRow` at `m + 1` (`H + 1 = m + 2`, depth `j = kk q - (m + 1)`) from `prevRow` at `m`. -/
private def emitPackedMatsStep {Γ : GenCtx} (P : SelView Γ) {m : Γ.X → ℕ}
    (hm : ∀ x, m x < Depth.kk (P.q x))
    (gM : Gen Γ (fun x => valOfNat (m x)))
    (gBankTab : Gen Γ (fun x => allBankInfoVal (P.q x) (P.hq x) (P.pub x)))
    (gWLevTab : Gen Γ (fun x =>
      valOfFinVec (fun idx : Fin (Depth.kk (P.q x) + 1) =>
        valOfNat (wLevHC (P.q x) (idx.1 + 1))) _root_.id))
    (gPrevRow : Gen Γ (fun x =>
      allMatsRow (P.q x) (P.hq x) (P.L x) (P.xs x) (P.pub x) (m x) (le_of_lt (hm x)))) :
    Gen Γ (fun x =>
      allMatsRow (P.q x) (P.hq x) (P.L x) (P.xs x) (P.pub x) (m x + 1) (hm x)) :=
  let gQ := P.gQ
  let gL := P.gL
  have h2Q : Small Γ (fun x => 2 ^ P.q x) := P.h2Q
  have hQ : Small Γ P.q := Small.mono h2Q (fun x => le_of_lt Nat.lt_two_pow_self)
  have h2L : Small Γ (fun x => 2 ^ P.L x) := P.h2L
  have hL : Small Γ P.L := Small.mono h2L (fun x => le_of_lt Nat.lt_two_pow_self)
  have hJ : Small Γ (fun x => Depth.kk (P.q x) - (m x + 1)) :=
    Small.mono hQ (fun x => by have := kk_succ_le (P.q x); omega)
  have hPreJ : Small Γ (fun x => Depth.pre (P.q x) (Depth.kk (P.q x) - (m x + 1))) :=
    Small.mono hQ (fun x => depth_pre_le_q_c6f (P.q x) _ (Nat.sub_le _ _))
  have hSubJ : Small Γ (fun x => subCount (P.q x) (Depth.kk (P.q x) - (m x + 1))) :=
    Small.mono (Small.pow_const h2Q 2) (fun x => subCount_le_sq (Nat.sub_le _ _))
  have hHcH : Small Γ (fun x => Round.hcL (P.q x) (m x + 1)) :=
    Small.mono (Small.add hQ (Small.const 9)) (fun x => hcL_le_c6f (P.q x) (m x + 1))
  have hNTrNext : Small Γ (fun x => nTrHC (P.q x) (m x + 2)) :=
    Small.of_le_mul 2 h2Q (fun x => nTrHC_le_twoPowQ (P.hq x) (by omega) (by have := hm x; omega))
  have hNTrCur : Small Γ (fun x => nTrHC (P.q x) (m x + 1)) :=
    Small.of_le_mul 2 h2Q (fun x => nTrHC_le_twoPowQ (P.hq x) (by omega) (by have := hm x; omega))
  have hUU : Small Γ (fun x => Depth.uu (P.q x) (Depth.kk (P.q x) - (m x + 1))) :=
    Small.mono hQ (fun x => depth_uu_le_c6f (P.q x) _)
  have hMgrp : Small Γ (fun x => Prop21.Mgrp (P.q x) (Depth.kk (P.q x) - (m x + 1))) :=
    Small.mono (Small.pow_const h2Q 2) (fun x => by
      have h1 : Prop21.gExp (P.q x) (Depth.kk (P.q x) - (m x + 1)) ≤ 2 * P.q x := by
        have hsum := Prop21.gExp_add_ff_add_two_aExp (l := P.q x) (j := Depth.kk (P.q x) - (m x + 1))
          (P.hq x) (Nat.sub_le _ _)
        have hu := depth_uu_le_c6f (P.q x) (Depth.kk (P.q x) - (m x + 1))
        omega
      calc Prop21.Mgrp (P.q x) (Depth.kk (P.q x) - (m x + 1))
          = 2 ^ Prop21.gExp (P.q x) (Depth.kk (P.q x) - (m x + 1)) := rfl
        _ ≤ 2 ^ (2 * P.q x) := Nat.pow_le_pow_right (by norm_num) h1
        _ = (2 ^ P.q x) ^ 2 := by rw [← pow_mul, mul_comm])
  have hQSz : Small Γ (fun x => Prop21.qSz (P.q x) (Depth.kk (P.q x) - (m x + 1))) :=
    Small.mono h2Q (fun x => by
      have h1 : Prop21.aExp (P.q x) (Depth.kk (P.q x) - (m x + 1)) ≤ P.q x := by
        have hsum := Prop21.gExp_add_ff_add_two_aExp (l := P.q x) (j := Depth.kk (P.q x) - (m x + 1))
          (P.hq x) (Nat.sub_le _ _)
        have hu := depth_uu_le_c6f (P.q x) (Depth.kk (P.q x) - (m x + 1))
        omega
      exact Nat.pow_le_pow_right (by norm_num) h1)
  have hAExp : Small Γ (fun x => Prop21.aExp (P.q x) (Depth.kk (P.q x) - (m x + 1))) :=
    Small.mono hQSz (fun x => le_of_lt Nat.lt_two_pow_self)
  have hGExp : Small Γ (fun x => Prop21.gExp (P.q x) (Depth.kk (P.q x) - (m x + 1))) :=
    Small.mono hMgrp (fun x => le_of_lt Nat.lt_two_pow_self)
  have hAddr : Small Γ (fun x => Prop21.addrExp (P.q x) (m x + 1)) :=
    Small.mono (Small.add (Small.of_le_mul 3 hQ (fun _ => le_rfl)) (Small.const 9)) (fun x => by
      unfold Prop21.addrExp
      have h1 := hcL_le_c6f (P.q x) (m x + 1)
      have h2 := jcL_le_c6f (P.q x) (m x + 1)
      omega)
  have hWCur : Small Γ (fun x => wLevHC (P.q x) (m x + 1)) := by
    obtain ⟨C, hC⟩ := wLevHC_le_const_twoPowQ
    exact Small.of_le_mul C h2Q (fun x => hC (P.q x) (P.hq x) (m x + 1) (by omega) (by have := hm x; omega))
  have hRb : Small Γ (fun x => bankRC (P.q x) (Depth.kk (P.q x) - (m x + 1))) := by
    obtain ⟨C, hC⟩ := wLevHC_le_const_twoPowQ
    exact Small.of_le_mul C h2Q (fun x => by
      have hw1 : 1 ≤ wLevHC (P.q x) (m x + 1) := wLevHC_pos (P.hq x) (m x + 1)
      have hsucc := wLevHC_succ (q := P.q x) (H := m x + 1) (by omega) (hm x)
      have hbd := hC (P.q x) (P.hq x) (m x + 2) (by omega) (by have := hm x; omega)
      calc bankRC (P.q x) (Depth.kk (P.q x) - (m x + 1))
          ≤ bankRC (P.q x) (Depth.kk (P.q x) - (m x + 1)) * wLevHC (P.q x) (m x + 1) :=
            Nat.le_mul_of_pos_right _ hw1
        _ = wLevHC (P.q x) (m x + 2) := hsucc.symm
        _ ≤ C * 2 ^ P.q x := hbd)
  have hHEv : Small Γ (fun x => Prop21.hEv (P.q x) (Depth.kk (P.q x) - (m x + 1))) := by
    have hEq : ∀ x, Prop21.hEv (P.q x) (Depth.kk (P.q x) - (m x + 1)) =
        nTrHC (P.q x) (m x + 1) *
          (Prop21.qSz (P.q x) (Depth.kk (P.q x) - (m x + 1)) *
             Prop21.qSz (P.q x) (Depth.kk (P.q x) - (m x + 1)) +
           (Prop21.qSz (P.q x) (Depth.kk (P.q x) - (m x + 1)) +
            Prop21.qSz (P.q x) (Depth.kk (P.q x) - (m x + 1)))) := fun x => by
      have h1 : nTrHC (P.q x) (m x + 1) = Prop21.Htr (P.q x) (Depth.kk (P.q x) - (m x + 1)) := by
        rw [nTrHC_eq (P.hq x) (m x + 1)]
        exact Prop21.nTrH_eq_Htr (P.hq x) (by omega) (hm x)
      rw [h1]; rfl
    have hProd := Small.mul hNTrCur (Small.add (Small.mul hQSz hQSz) (Small.add hQSz hQSz))
    exact Small.mono hProd (fun x => by rw [hEq x])
  let gH := addNat gM (constNat 1)
  let gJ : Gen Γ (fun x => valOfNat (Depth.kk (P.q x) - (m x + 1))) := subNat (depthKK gQ) gH
  let g2L : Gen Γ (fun x => valOfNat (2 ^ P.L x)) :=
    congr (shiftLNat (constNat 1) gL hL) (fun x => by simp)
  let gSubJ : Gen Γ (fun x => valOfNat (subCount (P.q x) (Depth.kk (P.q x) - (m x + 1)))) :=
    congr (shiftLNat (constNat 1) (mulNat (constNat 2) (depthPre gQ gJ hJ))
        (Small.of_le_mul 2 hPreJ (fun _ => le_rfl)))
      (fun x => by simp [subCount])
  let gNTrNext : Gen Γ (fun x => valOfNat (nTrHC (P.q x) (m x + 2))) :=
    congr (genNTrHC gQ (addNat gM (constNat 2)) hQ) (fun _ => rfl)
  let gNTrCur : Gen Γ (fun x => valOfNat (nTrHC (P.q x) (m x + 1))) :=
    congr (Gen.hTr gQ gJ hQ) (fun x => congrArg valOfNat (by
      rw [nTrHC_eq (P.hq x) (m x + 1)]
      exact (Prop21.nTrH_eq_Htr (P.hq x) (by omega) (hm x)).symm))
  let gMgrp : Gen Γ (fun x => valOfNat (Prop21.Mgrp (P.q x) (Depth.kk (P.q x) - (m x + 1)))) :=
    congr (shiftLNat (constNat 1) (Gen.gExp gQ gJ) hGExp) (fun x => by simp [Prop21.Mgrp])
  let gQSz : Gen Γ (fun x => valOfNat (Prop21.qSz (P.q x) (Depth.kk (P.q x) - (m x + 1)))) :=
    congr (shiftLNat (constNat 1) (Gen.aExp gQ gJ) hAExp) (fun x => by simp [Prop21.qSz])
  let gQSz2 := mulNat gQSz gQSz
  let gHEv : Gen Γ (fun x => valOfNat (Prop21.hEv (P.q x) (Depth.kk (P.q x) - (m x + 1)))) :=
    Gen.hEv gQ gJ hQ
  let gR : Gen Γ (fun x => valOfNat (2 ^ Depth.uu (P.q x) (Depth.kk (P.q x) - (m x + 1)))) :=
    congr (shiftLNat (constNat 1) (depthUU gQ gJ) hUU) (fun x => by simp)
  let gR2 := mulNat gR gR
  let gWCur : Gen Γ (fun x => valOfNat (wLevHC (P.q x) (m x + 1))) :=
    congr (getFinVec gWLevTab gM (fun x => by have := hm x; omega)) (fun _ => rfl)
  let gBankInfo : Gen Γ (fun x =>
      levelBankInfoVal (P.q x) (P.hq x) (P.pub x) (Depth.kk (P.q x) - (m x + 1)) (by have := hm x; omega)) :=
    congr (getValD gBankTab gJ) (fun x => by
      have hj : Depth.kk (P.q x) - (m x + 1) < Depth.kk (P.q x) := by have := hm x; omega
      unfold allBankInfoVal
      rw [valGetD_valOfFinVec _ _ _ hj]; rfl)
  let gRb : Gen Γ (fun x => valOfNat (bankRC (P.q x) (Depth.kk (P.q x) - (m x + 1)))) :=
    congr (getValD gBankInfo (constNat 0)) (fun x => levelBankInfoVal_getArrD_0 (P.hq x) (P.pub x) _)
  let gBankM : Gen Γ (fun x =>
      valOfFinVec (fun a => valOfFinVec BankDet.valOfEdge
        (levelBankMC (P.q x) (P.hq x) (P.pub x) (Depth.kk (P.q x) - (m x + 1)) (by have := hm x; omega) a)) _root_.id) :=
    congr (getValD gBankInfo (constNat 2)) (fun x => levelBankInfoVal_getArrD_2 (P.hq x) (P.pub x) _)
  let cY := finArgCtx Γ (fun x => 2 ^ P.L x) h2L
  have hSub_cY : Small cY (fun u => subCount (P.q u.x) (Depth.kk (P.q u.x) - (m u.x + 1))) :=
    small_liftFin h2L hSubJ
  congr
    (tabulate (fun x => 2 ^ P.L x)
      (fun x y =>
        valOfFinVec
          (fun s : Fin (subCount (P.q x) (Depth.kk (P.q x) - (m x + 1))) =>
            valOfFinVec
              (fun i : Fin (nTrHC (P.q x) (m x + 2)) =>
                valOfZMod2Mat
                  ((descLevel_upto (P.q x) (P.hq x) (P.pub x) (m x + 2) (by omega) (by have := hm x; omega)).mat
                    (castFDesc (by have := hm x; omega : Depth.kk (P.q x) + 1 - (Depth.kk (P.q x) - (m x + 1)) = m x + 2)
                      (subDescAt (P.q x) (P.hq x) (P.xs x (Prop21.bitsEquivFin (P.L x) y))
                        (Depth.kk (P.q x) - (m x + 1)) (Nat.sub_le _ _) s)) i))
              _root_.id)
          _root_.id)
      g2L h2L
      (let gPrevY : Gen cY (fun u =>
           valOfFinVec (fun s' : Fin (subCount (P.q u.x) (Depth.kk (P.q u.x) - m u.x)) =>
             valOfFinVec (fun c : Fin (nTrHC (P.q u.x) (m u.x + 1)) =>
               valOfZMod2Mat
                 ((descLevel_upto (P.q u.x) (P.hq u.x) (P.pub u.x) (m u.x + 1) (by omega) (by have := hm u.x; omega)).mat
                   (castFDesc (by have := hm u.x; omega : Depth.kk (P.q u.x) + 1 - (Depth.kk (P.q u.x) - m u.x) = m u.x + 1)
                     (subDescAt (P.q u.x) (P.hq u.x) (P.xs u.x (Prop21.bitsEquivFin (P.L u.x) ⟨u.i, u.hi⟩))
                       (Depth.kk (P.q u.x) - m u.x) (Nat.sub_le _ _) s')) c)) _root_.id) _root_.id) :=
         congr (getValD (liftFin gPrevRow) finIdx) (fun (u : cY.X) => by
           unfold allMatsRow castFDesc
           rw [valGetD_valOfFinVec _ _ u.i u.hi]; rfl)
       let cS := finArgCtx cY (fun u => subCount (P.q u.x) (Depth.kk (P.q u.x) - (m u.x + 1))) hSub_cY
       have liftS {f : Γ.X → ℕ} (hf : Small Γ f) : Small cS (fun v => f v.x.x) :=
         small_liftFin hSub_cY (small_liftFin h2L hf)
       let VS : SelView cS := (P.liftFin (hn := h2L)).liftFin (hn := hSub_cY)
       congr
         (tabulate (Γ := cY) (fun u => subCount (P.q u.x) (Depth.kk (P.q u.x) - (m u.x + 1)))
           (fun u s =>
             valOfFinVec
               (fun i : Fin (nTrHC (P.q u.x) (m u.x + 2)) =>
                 valOfZMod2Mat
                   ((descLevel_upto (P.q u.x) (P.hq u.x) (P.pub u.x) (m u.x + 2) (by omega) (by have := hm u.x; omega)).mat
                     (castFDesc (by have := hm u.x; omega : Depth.kk (P.q u.x) + 1 - (Depth.kk (P.q u.x) - (m u.x + 1)) = m u.x + 2)
                       (subDescAt (P.q u.x) (P.hq u.x)
                         (P.xs u.x (Prop21.bitsEquivFin (P.L u.x) ⟨u.i, u.hi⟩))
                         (Depth.kk (P.q u.x) - (m u.x + 1)) (Nat.sub_le _ _) s)) i))
               _root_.id)
           (liftFin gSubJ) hSub_cY
           (emitPackedMatsForS (Γ := cS) VS (m := fun v => m v.x.x) (fun v => hm v.x.x)
             (y := fun v => ⟨v.x.i, v.x.hi⟩) (s := fun v => ⟨v.i, v.hi⟩)
             (liftFin (liftFin gH)) (liftFin (liftFin gNTrNext))
             (liftFin (liftFin gMgrp)) (liftFin (liftFin gQSz)) (liftFin (liftFin gQSz2))
             (liftFin (liftFin gNTrCur)) (liftFin (liftFin gWCur))
             (liftFin (liftFin gRb)) (liftFin (liftFin gHEv))
             (liftFin (liftFin gBankM)) (liftFin (liftFin gR)) (liftFin (liftFin gR2))
             (liftFin gPrevY) finIdx
             (liftS hNTrNext) (liftS hHcH) (liftS hMgrp) (liftS hQSz)
             (liftS hNTrCur) (liftS hWCur) (liftS hRb) (liftS hHEv) (liftS hAddr)))
         (fun u => by rw [valOfFinVec_id_left, valOfFinVec_id_eq])))
    (fun x => by unfold allMatsRow castFDesc; rw [valOfFinVec_id_left, valOfFinVec_id_eq])

/-- Pass 2c: emit `allMatsVal` bottom-up in `Depth.kk q` scan steps. -/
def emitAllMats {Γ : GenCtx} (P : SelParam Γ)
    (gBankTab : Gen Γ (fun x => allBankInfoVal (P.q x) (P.hq x) (P.pub x)))
    (gWLevTab : Gen Γ (fun x =>
      valOfFinVec (fun idx : Fin (Depth.kk (P.q x) + 1) =>
        valOfNat (wLevHC (P.q x) (idx.1 + 1))) _root_.id))
    (gAllDescs : Gen Γ (fun x => descTreeVal (P.q x) (P.L x) (P.xsArr x))) :
    Gen Γ (fun x => allMatsVal (P.q x) (P.hq x) (P.L x) (P.xs x) (P.pub x)) :=
  let gQ := selQ P
  have hKK : Small Γ (fun x => Depth.kk (P.q x)) := small_selKK P
  let gInit : Gen Γ (fun x => allMatsPrefix (P.q x) (P.hq x) (P.L x) (P.xs x) (P.pub x) 1 (by omega)) :=
    congr (arr1 (emitLeafMatsRow P gAllDescs)) (fun x => by
      unfold allMatsPrefix
      simp [List.ofFn_succ, List.ofFn_zero])
  have hStateSmall : ∃ c, ∀ x m (hm : m ≤ Depth.kk (P.q x)),
      (allMatsPrefix (P.q x) (P.hq x) (P.L x) (P.xs x) (P.pub x) (m + 1) (by omega)).bitLen ≤
        polyBd c (Γ.size x) := by
    obtain ⟨C, hC⟩ := exists_allMatsPrefix_bound
    have hbd : Small Γ (fun x =>
        1 + (P.q x + 1) * (2 + 2 ^ P.L x * (2 + C * (2 ^ P.q x) ^ 2))) :=
      Small.add (Small.const 1)
        (Small.mul (Small.add (small_selQ P) (Small.const 1))
          (Small.add (Small.const 2)
            (Small.mul (small_selTwoPowL P)
              (Small.add (Small.const 2)
                (Small.of_le_mul C (Small.pow_const (small_selTwoPowQ P) 2) (fun _ => le_rfl))))))
    rcases hbd with ⟨c, hc⟩
    exact ⟨c, fun x m hm => (hC (P.q x) (P.hq x) (P.L x) (P.xs x) (P.pub x) (m + 1) (by omega)).trans (hc x)⟩
  let gScan :=
    scan (fun x => Depth.kk (P.q x))
      (fun x m =>
        if hm : m ≤ Depth.kk (P.q x) then
          allMatsPrefix (P.q x) (P.hq x) (P.L x) (P.xs x) (P.pub x) (m + 1) (by omega)
        else .int 0)
      (depthKK gQ) hKK
      (congr gInit (fun x => by rw [dif_pos (Nat.zero_le _)]))
      (by
        rcases hStateSmall with ⟨c, hc⟩
        exact ⟨c, fun x m hm => by rw [dif_pos hm]; exact hc x m hm⟩)
      (let sc := scanStepCtx Γ (fun x => Depth.kk (P.q x))
          (fun x m =>
            if hm : m ≤ Depth.kk (P.q x) then
              allMatsPrefix (P.q x) (P.hq x) (P.L x) (P.xs x) (P.pub x) (m + 1) (by omega)
            else .int 0) hKK
          (by rcases hStateSmall with ⟨c, hc⟩; exact ⟨c, fun x m hm => by rw [dif_pos hm]; exact hc x m hm⟩)
       let Vsc : SelView sc := (SelView.ofParam P).liftScan
       let gPrevRow : Gen sc (fun z =>
           allMatsRow (Vsc.q z) (Vsc.hq z) (Vsc.L z) (Vsc.xs z) (Vsc.pub z) z.i (le_of_lt z.hi)) :=
         congr (getValD scanState scanIdx) (fun z => by
           rw [dif_pos (le_of_lt z.hi)]
           unfold allMatsPrefix
           rw [valGetD_arr, List.getD_eq_getElem?_getD,
             List.getElem?_eq_getElem (by simp), Option.getD_some, List.getElem_ofFn]; rfl)
       let gNextRow := emitPackedMatsStep (Γ := sc) Vsc (m := fun z => z.i) (fun z => z.hi)
         scanIdx (liftScan gBankTab) (liftScan gWLevTab) gPrevRow
       congr
         (pushArr
           (congr scanState (fun z => by rw [dif_pos (le_of_lt z.hi)]; rfl))
           gNextRow)
         (fun z => by
           rw [dif_pos (Nat.succ_le_of_lt z.hi)]
           unfold allMatsPrefix
           congr 1
           apply List.ext_getElem
           · simp
           · intro i hi1 hi2
             have hi : i < z.i + 2 := by rw [List.length_ofFn] at hi2; exact hi2
             by_cases hlt : i < z.i + 1
             · rw [List.getElem_append_left (by simp [hlt]), List.getElem_ofFn, List.getElem_ofFn]
             · have heq : i = z.i + 1 := by omega
               subst heq
               rw [List.getElem_append_right (by simp), List.getElem_ofFn]
               simp; rfl))
  congr gScan (fun x => by
    rw [dif_pos le_rfl, allMatsPrefix_full])

end Gen

end Pass2Tables

/-! ## Section 6 (Pass 3): Bottom-Up `CircuitDesc` Table `D_arr` and `descTable_small` -/

section Pass3DescTable

/-! ### 5.1: Canonical `pathBuildDescAt`, `descArrRow`, `descArrVal`, and structural identities -/

/-- Exact root-label lookup: `rootPC xs` on MSB-first `(r, c)` equals `xs` at `r * 2 ^ Lc + c`. -/
lemma rootPC_bitsEquivFin {q L : ℕ}
    (xs : Bits (Fin L) → Round.FDesc (polyWalshFamC q) (Depth.kk q + 1))
    (r : Fin (2 ^ selLr L)) (c : Fin (2 ^ selLc L)) :
    have hlt : r.1 * 2 ^ selLc L + c.1 < 2 ^ L := by
      have hsum : selLr L + selLc L = L := by unfold selLr selLc; omega
      have hpow : 2 ^ L = 2 ^ selLr L * 2 ^ selLc L := by conv_lhs => rw [← hsum, pow_add]
      have h1 := Nat.mul_le_mul_right (2 ^ selLc L) r.2
      rw [Nat.succ_mul] at h1
      have := c.2; omega
    rootPC xs (Prop21.bitsEquivFin (selLr L) r) (Prop21.bitsEquivFin (selLc L) c) Fin.elim0 =
      xs (Prop21.bitsEquivFin L ⟨r.1 * 2 ^ selLc L + c.1, hlt⟩) := by
  intro hlt
  have hsum : selLr L + selLc L = L := by unfold selLr selLc; omega
  have hlt' : r.1 * 2 ^ selLc L + c.1 < 2 ^ (selLr L + selLc L) := hsum.symm ▸ hlt
  unfold rootPC
  congr 1
  rw [← bitsEquivFin_append_val r c]
  funext k
  have hk : ((Prop21.eRootLab L).symm k).1 = k.1 := by
    simp [Prop21.eRootLab, finCongr_apply]
  simp only [Function.comp_apply, Gen.bitsEquivFin_apply_eq_testBit, hk, hsum]

/-- Explicit dependent height/scratch-width transport on `LevWiresC`, avoiding inline `▸` motive errors. -/
def castLevWires {q H₁ H₂ Lr Lc Lin S₁ S₂ : ℕ} {ι : Type}
    (hH : H₁ = H₂) (hS : S₁ = S₂) (W : LevWiresC q H₁ Lr Lc Lin S₁ ι) :
    LevWiresC q H₂ Lr Lc Lin S₂ ι :=
  hH ▸ hS ▸ W

lemma castLevWires_refl {q H Lr Lc Lin S : ℕ} {ι : Type}
    (W : LevWiresC q H Lr Lc Lin S ι) :
    castLevWires rfl rfl W = W := rfl

lemma castLevWires_trans {q H₁ H₂ H₃ Lr Lc Lin S₁ S₂ S₃ : ℕ} {ι : Type}
    (hH1 : H₁ = H₂) (hH2 : H₂ = H₃) (hS1 : S₁ = S₂) (hS2 : S₂ = S₃)
    (W : LevWiresC q H₁ Lr Lc Lin S₁ ι) :
    castLevWires hH2 hS2 (castLevWires hH1 hS1 W) =
      castLevWires (hH1.trans hH2) (hS1.trans hS2) W := by
  subst hH1; subst hH2; subst hS1; subst hS2; rfl

/-- Canonical `CircuitDesc (SelRWC q L)` at height `m + 1` (`m ≤ kk q`, depth `j = kk q - m`)
and slot path `pi : Fin (numPaths q (kk q - m))`. -/
def pathBuildDescAt (q : ℕ) (hq : 4095 ≤ q) (L : ℕ)
    (xs : Bits (Fin L) → Round.FDesc (polyWalshFamC q) (Depth.kk q + 1))
    (pub : PublicLevelData q) (m : ℕ) (hm : m ≤ Depth.kk q)
    (pi : Fin (numPaths q (Depth.kk q - m))) : CircuitDesc (SelRWC q L) :=
  let j := Depth.kk q - m
  have hH : Depth.kk q + 1 - j = m + 1 := by omega
  have hS : scrNFn q (Depth.kk q - j) (selLr L) (selLc L) (linAt q j) =
      (descLevel_upto q hq pub (m + 1) (by omega) (by omega)).scrN
        (selLr L) (selLc L) (linAt q j) := by
    rw [descLevel_upto_scrN q hq pub m (by omega)]
    congr 1; omega
  let Wj := castLevWires hH hS (levWiresAt q hq L j (Nat.sub_le _ _))
  let Pj : Bits (Fin (selLr L)) → Bits (Fin (selLc L)) → Bits (Fin (linAt q j)) →
      Round.FDesc (polyWalshFamC q) (m + 1) :=
    fun r c u => castFDesc hH (pathProgAt q hq L xs j (Nat.sub_le _ _) pi r c u)
  (descLevel_upto q hq pub (m + 1) (by omega) (by omega)).buildDesc
    (selLr L) (selLc L) (linAt q j) Pj Wj

/-- One height row of the bottom-up `CircuitDesc` table `D_arr` at height `m + 1`. -/
def descArrRow (q : ℕ) (hq : 4095 ≤ q) (L : ℕ)
    (xs : Bits (Fin L) → Round.FDesc (polyWalshFamC q) (Depth.kk q + 1))
    (pub : PublicLevelData q) (m : ℕ) (hm : m ≤ Depth.kk q) : Val :=
  valOfFinVec
    (fun pi : Fin (numPaths q (Depth.kk q - m)) =>
      descValOf (wRoot q L) (pathBuildDescAt q hq L xs pub m hm pi))
    _root_.id

/-- Prefix of `t` height rows (`1 ≤ t ≤ kk q + 1`) built by the Pass 3 `scan`. -/
def descArrPrefix (q : ℕ) (hq : 4095 ≤ q) (L : ℕ)
    (xs : Bits (Fin L) → Round.FDesc (polyWalshFamC q) (Depth.kk q + 1))
    (pub : PublicLevelData q) (t : ℕ) (ht : t ≤ Depth.kk q + 1) : Val :=
  Val.arr (List.ofFn fun m : Fin t => descArrRow q hq L xs pub m.1 (by omega))

/-- Full `(kk q + 1)`-height bottom-up `CircuitDesc` table `D_arr`. -/
def descArrVal (q : ℕ) (hq : 4095 ≤ q) (L : ℕ)
    (xs : Bits (Fin L) → Round.FDesc (polyWalshFamC q) (Depth.kk q + 1))
    (pub : PublicLevelData q) : Val :=
  valOfFinVec
    (fun m : Fin (Depth.kk q + 1) =>
      descArrRow q hq L xs pub m.1 (Nat.lt_succ_iff.mp m.2))
    _root_.id

lemma descArrPrefix_full (q : ℕ) (hq : 4095 ≤ q) (L : ℕ)
    (xs : Bits (Fin L) → Round.FDesc (polyWalshFamC q) (Depth.kk q + 1))
    (pub : PublicLevelData q) :
    descArrPrefix q hq L xs pub (Depth.kk q + 1) le_rfl = descArrVal q hq L xs pub := by
  unfold descArrPrefix descArrVal
  rw [Gen.valOfFinVec_id_eq]

/-- Leaf `LevWiresC` at depth `kk q` transported to height `1` and `leafLevelScrNC`. -/
def leafLevWiresAt (q : ℕ) (hq : 4095 ≤ q) (L : ℕ) :
    LevWiresC q 1 (selLr L) (selLc L) (linAt q (Depth.kk q))
      (leafLevelScrNC q (selLr L) (selLc L) (linAt q (Depth.kk q))) (SelRWC q L) :=
  castLevWires (by omega) (by simp [scrNFn]) (levWiresAt q hq L (Depth.kk q) le_rfl)

/-- Leaf `NodeWiresC` at depth `kk q`. -/
def leafNodeWiresAt (q : ℕ) (hq : 4095 ≤ q) (L : ℕ) :
    NodeWiresC q 0 (selLr L) (selLc L) (linAt q (Depth.kk q)) 2 (wLeafC q)
      (leafSlotScrNC q (selLc L)) (SelRWC q L) :=
  leafNodeWiresOfLevC hq (leafLevWiresAt q hq L)

/-- Leaf description program at path `pi : Fin (numPaths q (kk q))`. -/
def leafPathProg (q : ℕ) (hq : 4095 ≤ q) (L : ℕ)
    (xs : Bits (Fin L) → Round.FDesc (polyWalshFamC q) (Depth.kk q + 1))
    (pi : Fin (numPaths q (Depth.kk q))) :
    Bits (Fin (selLr L)) → Bits (Fin (selLc L)) → Bits (Fin (linAt q (Depth.kk q))) →
      Round.FDesc (polyWalshFamC q) 1 :=
  fun r c u => castFDesc (by omega) (pathProgAt q hq L xs (Depth.kk q) le_rfl pi r c u)

lemma pathBuildDescAt_zero (q : ℕ) (hq : 4095 ≤ q) (L : ℕ)
    (xs : Bits (Fin L) → Round.FDesc (polyWalshFamC q) (Depth.kk q + 1))
    (pub : PublicLevelData q) (pi : Fin (numPaths q (Depth.kk q - 0))) :
    pathBuildDescAt q hq L xs pub 0 (Nat.zero_le _) pi =
      nodeAssembleDesc q hq 0 (Nat.zero_lt_succ _) (leafNodeWiresAt q hq L)
        (leafPathProg q hq L xs pi)
        (fun τ d =>
          (leafCallWiresOfNodeC hq (leafNodeWiresAt q hq L) τ d).leafSlotCallDesc
            (leafPathProg q hq L xs pi) (Prop21.colAtSlot q 0 τ)) := by
  dsimp only [pathBuildDescAt]
  have hgen : ∀ (dl : DescLevel q hq pub 1 (by omega) (by omega))
      (hdl : dl = descLevel_one q hq pub)
      (hH : Depth.kk q + 1 - Depth.kk q = 1)
      (hS : scrNFn q (Depth.kk q - Depth.kk q) (selLr L) (selLc L) (linAt q (Depth.kk q)) =
        dl.scrN (selLr L) (selLc L) (linAt q (Depth.kk q))),
      dl.buildDesc (selLr L) (selLc L) (linAt q (Depth.kk q))
        (fun r c u => castFDesc hH (pathProgAt q hq L xs (Depth.kk q) le_rfl pi r c u))
        (castLevWires hH hS (levWiresAt q hq L (Depth.kk q) le_rfl)) =
      nodeAssembleDesc q hq 0 (Nat.zero_lt_succ _) (leafNodeWiresAt q hq L)
        (leafPathProg q hq L xs pi)
        (fun τ d =>
          (leafCallWiresOfNodeC hq (leafNodeWiresAt q hq L) τ d).leafSlotCallDesc
            (leafPathProg q hq L xs pi) (Prop21.colAtSlot q 0 τ)) := by
    intro dl hdl; subst hdl; intro _ _; rfl
  exact hgen _ (descLevel_upto_one q hq pub) _ _

/-- Packed `LevWiresC` at height `m + 2` (`m < kk q`, depth `j = kk q - (m + 1)`) using `scrNFn q m`. -/
def packLevWiresAt (q : ℕ) (hq : 4095 ≤ q) (L m : ℕ) (hm : m < Depth.kk q) :
    LevWiresC q (m + 2) (selLr L) (selLc L) (linAt q (Depth.kk q - (m + 1)))
      (packedLevelScrNC q (m + 1) (scrNFn q m) (selLr L) (selLc L) (linAt q (Depth.kk q - (m + 1))))
      (SelRWC q L) :=
  let j := Depth.kk q - (m + 1)
  castLevWires (by omega)
    (by have hsub : Depth.kk q - j = m + 1 := by omega
        rw [hsub]; rfl)
    (levWiresAt q hq L j (Nat.sub_le _ _))

/-- Packed `NodeWiresC` at height `m + 2` (`m < kk q`) using `scrNFn q m`. -/
def packNodeWiresAt (q : ℕ) (hq : 4095 ≤ q) (L m : ℕ) (hm : m < Depth.kk q) :
    NodeWiresC q (m + 1) (selLr L) (selLc L) (linAt q (Depth.kk q - (m + 1))) 1
      (wLevHC q (m + 2))
      (packCallScrNC q (m + 1) (scrNFn q m) (selLr L) (selLc L) (linAt q (Depth.kk q - (m + 1))))
      (SelRWC q L) :=
  packNodeWiresOfLevC hq (by omega) hm (scrNFn q m) (packLevWiresAt q hq L m hm)

/-- Packed description program at height `m + 2` (`m < kk q`) and path `pi`. -/
def packPathProg (q : ℕ) (hq : 4095 ≤ q) (L m : ℕ) (hm : m < Depth.kk q)
    (xs : Bits (Fin L) → Round.FDesc (polyWalshFamC q) (Depth.kk q + 1))
    (pi : Fin (numPaths q (Depth.kk q - (m + 1)))) :
    Bits (Fin (selLr L)) → Bits (Fin (selLc L)) → Bits (Fin (linAt q (Depth.kk q - (m + 1)))) →
      Round.FDesc (polyWalshFamC q) (m + 2) :=
  fun r c u => castFDesc (by omega) (pathProgAt q hq L xs (Depth.kk q - (m + 1)) (Nat.sub_le _ _) pi r c u)

/-- Child path index `(pi, τ)` at depth `kk q - m` from parent path `pi` at depth `kk q - (m + 1)`
and slot `τ : Fin (2 ^ hcL q (m + 1))`. -/
def childPathIdx {q m : ℕ} (hm : m < Depth.kk q)
    (pi : Fin (numPaths q (Depth.kk q - (m + 1))))
    (τ : Fin (2 ^ Round.hcL q (m + 1))) : Fin (numPaths q (Depth.kk q - m)) :=
  let j := Depth.kk q - (m + 1)
  have h1 : j + 1 = Depth.kk q - m := by omega
  have h2 : Depth.kk q - j = m + 1 := by omega
  finCongr (congrArg (numPaths q) h1)
    (finProdFinEquiv (pi, finCongr (congrArg (fun k => 2 ^ Round.hcL q k) h2.symm) τ))

lemma childPathIdx_val {q m : ℕ} (hm : m < Depth.kk q)
    (pi : Fin (numPaths q (Depth.kk q - (m + 1))))
    (τ : Fin (2 ^ Round.hcL q (m + 1))) :
    (childPathIdx hm pi τ).1 = pi.1 * 2 ^ Round.hcL q (m + 1) + τ.1 := by
  unfold childPathIdx
  simp only [finCongr_apply, Fin.val_cast, finProdFinEquiv_apply_val]
  have h2 : Depth.kk q - (Depth.kk q - (m + 1)) = m + 1 := by omega
  rw [h2]; ring

private lemma packCallWiresOfNodeC_toChildLevC_eq {q H : ℕ} (chScrN : ℕ → ℕ → ℕ → ℕ)
    {Lr Lc Lin : ℕ} {ι : Type}
    (NW : NodeWiresC q H Lr Lc Lin 1 (wLevHC q (H + 1)) (packCallScrNC q H chScrN Lr Lc Lin) ι)
    (τ : Fin (2 ^ Round.hcL q H)) (d : Fin 3) :
    (packCallWiresOfNodeC chScrN NW τ d).toChildLevC =
      (packCallWiresOfNodeC chScrN NW 0 0).toChildLevC := by
  have he : ∀ x, (packCallWiresOfNodeC chScrN NW τ d).toChildLevC.e x =
      (packCallWiresOfNodeC chScrN NW 0 0).toChildLevC.e x := by
    intro x
    rcases x with (((i | j | k) | p | (⟨⟩ | ⟨⟩)) | (v | ⟨c, d', β⟩ | s))
    · rfl
    · rfl
    · change (packCallWiresOfNodeC chScrN NW τ d).toChildLevC.labIn k =
          (packCallWiresOfNodeC chScrN NW 0 0).toChildLevC.labIn k
      rw [PackCallWiresC.toChildLevC_labIn, PackCallWiresC.toChildLevC_labIn]
      refine Fin.addCases (fun k1 => ?_) (fun k2 => ?_) k
      · simp only [PackSupWiresC.labInCh, Fin.append_left, PackCallWiresC.toSupC_labInP]; rfl
      · simp only [PackSupWiresC.labInCh, Fin.append_right, PackCallWiresC.toSupC_addr]
        unfold Prop21.addrReg
        rcases (Prop21.eAddrFin q H).symm k2 with a | b <;> rfl
    · rfl
    · rfl
    · rfl
    · rfl
    · rfl
    · rfl
  unfold PackCallWiresC.toChildLevC
  congr 1
  exact funext he

private lemma packedLevelBuildDesc_unfold_scrN {q m L Lin : ℕ} (hq : 4095 ≤ q) (hm : m < Depth.kk q)
    {pub : PublicLevelData q} (ch : DescLevel q hq pub (m + 1) (by omega) (by omega))
    (Sfn : ℕ → ℕ → ℕ → ℕ) (hSfn : ch.scrN = Sfn)
    (P : Bits (Fin (selLr L)) → Bits (Fin (selLc L)) → Bits (Fin Lin) →
      Round.FDesc (polyWalshFamC q) (m + 2))
    (W : LevWiresC q (m + 2) (selLr L) (selLc L) Lin
      (packedLevelScrNC q (m + 1) Sfn (selLr L) (selLc L) Lin) (SelRWC q L))
    (hS : packedLevelScrNC q (m + 1) Sfn (selLr L) (selLc L) Lin =
      packedLevelScrNC q (m + 1) ch.scrN (selLr L) (selLc L) Lin)
    (hSch : Sfn (selLr L) (selLc L) (Lin + 1 + Prop21.addrExp q (m + 1)) =
      ch.scrN (selLr L) (selLc L) (Lin + 1 + Prop21.addrExp q (m + 1))) :
    packedLevelBuildDesc q hq pub (by omega) (by omega) ch P (castLevWires rfl hS W) =
      nodeAssembleDesc q hq (m + 1) (by omega)
        (packNodeWiresOfLevC hq (by omega) hm Sfn W) P
        (fun τ d =>
          (packCallWiresOfNodeC Sfn (packNodeWiresOfLevC hq (by omega) hm Sfn W) τ d).toSupC.packedChildWrapDesc
            hq (by omega) hm pub
            (packedSlotGC hq hm ch.mat P (Prop21.colAtSlot q (m + 1) τ))
            (ch.buildDesc (selLr L) (selLc L) (Lin + 1 + Prop21.addrExp q (m + 1))
              (packedChildProgC hq P (Prop21.colAtSlot q (m + 1) τ))
              (castLevWires rfl hSch
                (packCallWiresOfNodeC Sfn (packNodeWiresOfLevC hq (by omega) hm Sfn W) 0 0).toChildLevC))) := by
  subst hSfn
  cases hS
  cases hSch
  unfold packedLevelBuildDesc PackCallWiresC.packedChildCallDesc castLevWires
  dsimp only
  congr 1; funext τ; funext d
  rw [packCallWiresOfNodeC_toChildLevC_eq]

private lemma packChild_eq_pathBuildDescAt {q L m : ℕ} (hq : 4095 ≤ q) (hm : m < Depth.kk q)
    (xs : Bits (Fin L) → Round.FDesc (polyWalshFamC q) (Depth.kk q + 1))
    (pub : PublicLevelData q)
    (pi : Fin (numPaths q (Depth.kk q - (m + 1))))
    (τ : Fin (2 ^ Round.hcL q (m + 1))) :
    let j := Depth.kk q - (m + 1)
    let ch := descLevel_upto q hq pub (m + 1) (by omega) (by omega)
    have hchScr : ch.scrN = scrNFn q m := descLevel_upto_scrN q hq pub m (by omega)
    ch.buildDesc (selLr L) (selLc L) (linAt q j + 1 + Prop21.addrExp q (m + 1))
      (packedChildProgC hq (packPathProg q hq L m hm xs pi) (Prop21.colAtSlot q (m + 1) τ))
      (castLevWires rfl (by rw [hchScr])
        (packCallWiresOfNodeC (scrNFn q m) (packNodeWiresAt q hq L m hm) 0 0).toChildLevC) =
      pathBuildDescAt q hq L xs pub m (le_of_lt hm) (childPathIdx hm pi τ) := by
  intro j ch hchScr
  have hj1 : j + 1 = Depth.kk q - m := by omega
  have hH_eq : Depth.kk q - j = m + 1 := by omega
  dsimp only [pathBuildDescAt]
  have hstep : ∀ (j1 : ℕ) (hj1_eq : j + 1 = j1) (hj1_le : j1 ≤ Depth.kk q)
      (hH1 : Depth.kk q + 1 - j1 = m + 1)
      (hS1 : scrNFn q (Depth.kk q - j1) (selLr L) (selLc L) (linAt q j1) =
        ch.scrN (selLr L) (selLc L) (linAt q j1))
      (pi1 : Fin (numPaths q j1))
      (hpi1 : pi1 = finCongr (congrArg (numPaths q) hj1_eq)
        (finProdFinEquiv (pi, finCongr (congrArg (fun k => 2 ^ Round.hcL q k) hH_eq.symm) τ))),
      ch.buildDesc (selLr L) (selLc L) (linAt q j + 1 + Prop21.addrExp q (m + 1))
        (packedChildProgC hq (packPathProg q hq L m hm xs pi) (Prop21.colAtSlot q (m + 1) τ))
        (castLevWires rfl (by rw [hchScr])
          (packCallWiresOfNodeC (scrNFn q m) (packNodeWiresAt q hq L m hm) 0 0).toChildLevC) =
      ch.buildDesc (selLr L) (selLc L) (linAt q j1)
        (fun r c u => castFDesc hH1 (pathProgAt q hq L xs j1 hj1_le pi1 r c u))
        (castLevWires hH1 hS1 (levWiresAt q hq L j1 hj1_le)) := by
    intro j1 hj1_eq; subst hj1_eq
    intro hj1_le hH1 hS1 pi1 hpi1; subst hpi1
    have hsub : ∀ (H' : ℕ) (hH' : Depth.kk q - j = H') (hH'1 : 1 ≤ H') (hH'le : H' ≤ Depth.kk q)
        (ch' : DescLevel q hq pub H' hH'1 (by omega))
        (hch' : ch'.scrN = scrNFn q (H' - 1))
        (W' : LevWiresC q (H' + 1) (selLr L) (selLc L) (linAt q j)
          (packedLevelScrNC q H' (scrNFn q (H' - 1)) (selLr L) (selLc L) (linAt q j)) (SelRWC q L))
        (hW' : W' = castLevWires (by omega)
          (by have hpos : H' = (H' - 1) + 1 := by omega
              conv_lhs => rw [hH', hpos]; simp [scrNFn, ← hpos])
          (levWiresAt q hq L j (Nat.sub_le _ _)))
        (P' : Bits (Fin (selLr L)) → Bits (Fin (selLc L)) → Bits (Fin (linAt q j)) →
          Round.FDesc (polyWalshFamC q) (H' + 1))
        (hP' : P' = fun r c u => castFDesc (by omega) (pathProgAt q hq L xs j (Nat.sub_le _ _) pi r c u))
        (τ' : Fin (2 ^ Round.hcL q H'))
        (hH1' : Depth.kk q + 1 - (j + 1) = H')
        (hS1' : scrNFn q (Depth.kk q - (j + 1)) (selLr L) (selLc L) (linAt q (j + 1)) =
          ch'.scrN (selLr L) (selLc L) (linAt q (j + 1))),
        ch'.buildDesc (selLr L) (selLc L) (linAt q j + 1 + Prop21.addrExp q H')
          (packedChildProgC hq P' (Prop21.colAtSlot q H' τ'))
          (castLevWires rfl (by rw [hch'])
            (packCallWiresOfNodeC (scrNFn q (H' - 1))
              (packNodeWiresOfLevC hq hH'1 hH'le (scrNFn q (H' - 1)) W') 0 0).toChildLevC) =
        ch'.buildDesc (selLr L) (selLc L) (linAt q (j + 1))
          (fun r c u => castFDesc hH1' (pathProgAt q hq L xs (j + 1) hj1_le
            (finProdFinEquiv (pi, finCongr (congrArg (fun k => 2 ^ Round.hcL q k) hH'.symm) τ')) r c u))
          (castLevWires hH1' hS1' (levWiresAt q hq L (j + 1) hj1_le)) := by
      intro H' hH'; subst hH'
      intro hH'1 hH'le ch' hch' W' hW' P' hP' τ' hH1' hS1'
      subst hW'; subst hP'
      have hPeq : packedChildProgC hq
          (fun r c u => castFDesc (by omega) (pathProgAt q hq L xs j (Nat.sub_le _ _) pi r c u))
          (Prop21.colAtSlot q (Depth.kk q - j) τ') =
          fun r c u => castFDesc hH1' (pathProgAt q hq L xs (j + 1) hj1_le
            (finProdFinEquiv (pi, τ')) r c u) := by
        funext r c u
        have hstepP : pathProgAt q hq L xs (j + 1) hj1_le (finProdFinEquiv (pi, τ')) r c u =
            hH1'.symm ▸ packedChildProgC hq
              (fun r c u => castFDesc (by omega) (pathProgAt q hq L xs j (Nat.sub_le _ _) pi r c u))
              (Prop21.colAtSlot q (Depth.kk q - j) τ') r c u := by
          conv_lhs => unfold pathProgAt
          simp only [Equiv.symm_apply_apply]; rfl
        rw [hstepP]
        unfold castFDesc
        have hinv : ∀ {a b : ℕ} (h : a = b) (x : Round.FDesc (polyWalshFamC q) b),
            h ▸ (h.symm ▸ x) = x := by rintro a _ rfl x; rfl
        exact (hinv hH1' _).symm
      have hWeq :
          castLevWires rfl (by rw [hch']; rfl)
            (packCallWiresOfNodeC (scrNFn q (Depth.kk q - j - 1))
              (packNodeWiresOfLevC hq hH'1 hH'le (scrNFn q (Depth.kk q - j - 1))
                (castLevWires (by omega)
                  (by have hpos : Depth.kk q - j = (Depth.kk q - j - 1) + 1 := by omega
                      conv_lhs => rw [hpos]; simp [scrNFn, ← hpos])
                  (levWiresAt q hq L j (Nat.sub_le _ _)))) 0 0).toChildLevC =
          castLevWires hH1' hS1' (levWiresAt q hq L (j + 1) hj1_le) := by
        have hstepW : levWiresAt q hq L (j + 1) hj1_le =
            castLevWires (by omega)
              (congrArg (fun k => scrNFn q k (selLr L) (selLc L) (linAt q (j + 1))) (by omega))
              (packCallWiresOfNodeC (scrNFn q (Depth.kk q - j - 1))
                (packNodeWiresOfLevC hq hH'1 hH'le (scrNFn q (Depth.kk q - j - 1))
                  (castLevWires (by omega)
                    (by have hpos : Depth.kk q - j = (Depth.kk q - j - 1) + 1 := by omega
                        conv_lhs => rw [hpos]; simp [scrNFn, ← hpos])
                    (levWiresAt q hq L j (Nat.sub_le _ _)))) 0 0).toChildLevC := rfl
        rw [hstepW]
        exact (castLevWires_trans _ _ _ _ _).symm
      have hfin : finCongr (congrArg (fun k => 2 ^ Round.hcL q k) (rfl : Depth.kk q - j = Depth.kk q - j)) τ' = τ' :=
        rfl
      rw [hfin, hPeq]
      exact congrArg (ch'.buildDesc (selLr L) (selLc L) (linAt q (j + 1)) _) hWeq
    exact hsub (m + 1) hH_eq (by omega) hm ch hchScr
      (packLevWiresAt q hq L m hm) rfl (packPathProg q hq L m hm xs pi) rfl τ hH1 hS1
  exact hstep (Depth.kk q - m) hj1 (Nat.sub_le _ _) (by omega) _ (childPathIdx hm pi τ) rfl

/-- Key structural unfolding: `pathBuildDescAt` at `m + 1` is `nodeAssembleDesc` over `packNodeWiresAt`
whose slot calls are `packedChildWrapDesc` wrapping `pathBuildDescAt ... m (childPathIdx hm pi τ)`. -/
lemma pathBuildDescAt_succ (q : ℕ) (hq : 4095 ≤ q) (L : ℕ)
    (xs : Bits (Fin L) → Round.FDesc (polyWalshFamC q) (Depth.kk q + 1))
    (pub : PublicLevelData q) (m : ℕ) (hm : m < Depth.kk q)
    (pi : Fin (numPaths q (Depth.kk q - (m + 1)))) :
    let NW := packNodeWiresAt q hq L m hm
    let P := packPathProg q hq L m hm xs pi
    let ch := descLevel_upto q hq pub (m + 1) (by omega) (by omega)
    pathBuildDescAt q hq L xs pub (m + 1) hm pi =
      nodeAssembleDesc q hq (m + 1) (by omega) NW P fun τ d =>
        (packCallWiresOfNodeC (scrNFn q m) NW τ d).toSupC.packedChildWrapDesc hq (by omega) hm pub
          (packedSlotGC hq hm ch.mat P (Prop21.colAtSlot q (m + 1) τ))
          (pathBuildDescAt q hq L xs pub m (le_of_lt hm) (childPathIdx hm pi τ)) := by
  intro NW P ch
  have hchScr : ch.scrN = scrNFn q m := descLevel_upto_scrN q hq pub m (by omega)
  have hsucc := descLevel_upto_succ q hq pub (H := m + 1) (by omega) (by omega)
  have hbuild : pathBuildDescAt q hq L xs pub (m + 1) hm pi =
      packedLevelBuildDesc q hq pub (by omega) (by omega) ch P
        (castLevWires rfl (by rw [hchScr]) (packLevWiresAt q hq L m hm)) := by
    dsimp only [pathBuildDescAt]
    have hrew : ∀ (dl : DescLevel q hq pub (m + 2) (by omega) (by omega))
        (hdl : dl = descLevel_succ q hq pub (by omega) (by omega) ch)
        (hH : Depth.kk q + 1 - (Depth.kk q - (m + 1)) = m + 2)
        (hS : scrNFn q (Depth.kk q - (Depth.kk q - (m + 1))) (selLr L) (selLc L) (linAt q (Depth.kk q - (m + 1))) =
          dl.scrN (selLr L) (selLc L) (linAt q (Depth.kk q - (m + 1)))),
        dl.buildDesc (selLr L) (selLc L) (linAt q (Depth.kk q - (m + 1))) P
          (castLevWires hH hS (levWiresAt q hq L (Depth.kk q - (m + 1)) (Nat.sub_le _ _))) =
        packedLevelBuildDesc q hq pub (by omega) (by omega) ch P
          (castLevWires rfl (by rw [hchScr]) (packLevWiresAt q hq L m hm)) := by
      intro dl hdl; subst hdl
      intro hH hS
      change packedLevelBuildDesc q hq pub (by omega) (by omega) ch P _ = _
      congr 1
      unfold packLevWiresAt
      rw [castLevWires_trans]
      rfl
    exact hrew _ hsucc _ _
  refine (hbuild.trans (packedLevelBuildDesc_unfold_scrN hq hm ch (scrNFn q m) hchScr P
    (packLevWiresAt q hq L m hm) (by rw [hchScr]) (by rw [hchScr]))).trans ?_
  exact congrArg (nodeAssembleDesc q hq (m + 1) (by omega) NW P)
    (funext fun τ => funext fun d =>
      congrArg ((packCallWiresOfNodeC (scrNFn q m) NW τ d).toSupC.packedChildWrapDesc hq (by omega) hm pub
        (packedSlotGC hq hm ch.mat P (Prop21.colAtSlot q (m + 1) τ)))
        (packChild_eq_pathBuildDescAt hq hm xs pub pi τ))

/-- Root equality: `pathBuildDescAt` at `m = Depth.kk q`, `pi = 0` matches `rootLv.buildDesc`
in `rootSelectDescRaw` under `descValOf (wRoot q L)`. -/
lemma descValOf_pathBuildDescAt_root (q : ℕ) (hq : 4095 ≤ q) (L : ℕ)
    (xs : Bits (Fin L) → Round.FDesc (polyWalshFamC q) (Depth.kk q + 1))
    (pub : PublicLevelData q) :
    let rootLv := descLevel_upto q hq pub (Depth.kk q + 1) (by omega) le_rfl
    let Lr0 := selLr L
    let Lc0 := selLc L
    let scrR := rootLv.scrN Lr0 Lc0 0
    descValOf (wRoot q L)
        (pathBuildDescAt q hq L xs pub (Depth.kk q) le_rfl ⟨0, by simp [numPaths]⟩) =
      descValOf
        (selWireIdx q L (rootTmpNC q Lr0 Lc0 scrR) ∘ rootWireMapC q L Lr0 Lc0 scrR)
        (rootLv.buildDesc Lr0 Lc0 0 (rootPC xs) (rootLevWiresC hq)) := by
  intro rootLv Lr0 Lc0 scrR
  have hscr : scrNFn q (Depth.kk q) Lr0 Lc0 0 = scrR :=
    (congrFun (congrFun (congrFun (descLevel_upto_scrN q hq pub (Depth.kk q) le_rfl) Lr0) Lc0) 0).symm
  have hgen : ∀ (S : ℕ) (hS : S = scrR),
      descValOf
        (selWireIdx q L (rootTmpNC q Lr0 Lc0 S) ∘ rootWireMapC q L Lr0 Lc0 S)
        (rootLv.buildDesc Lr0 Lc0 0 (rootPC xs)
          (castLevWires rfl hS (rootLevWiresC (q := q) (L := L) (scrRoot := S) hq))) =
      descValOf
        (selWireIdx q L (rootTmpNC q Lr0 Lc0 scrR) ∘ rootWireMapC q L Lr0 Lc0 scrR)
        (rootLv.buildDesc Lr0 Lc0 0 (rootPC xs) (rootLevWiresC hq)) := by
    intro S hS; subst hS; rfl
  rw [← hgen (scrNFn q (Depth.kk q) Lr0 Lc0 0) hscr]
  congr 1
  unfold pathBuildDescAt
  have h0 : Depth.kk q - Depth.kk q = 0 := Nat.sub_self _
  have hgen0 : ∀ (j : ℕ) (hj0 : j = 0) (hj : j ≤ Depth.kk q)
      (hH : Depth.kk q + 1 - j = Depth.kk q + 1)
      (hS : scrNFn q (Depth.kk q - j) Lr0 Lc0 (linAt q j) = rootLv.scrN Lr0 Lc0 (linAt q j))
      (pi : Fin (numPaths q j)),
      rootLv.buildDesc Lr0 Lc0 (linAt q j)
        (fun r c u => castFDesc hH (pathProgAt q hq L xs j hj pi r c u))
        (castLevWires hH hS (levWiresAt q hq L j hj)) =
      rootLv.buildDesc Lr0 Lc0 0 (rootPC xs)
        (castLevWires rfl hscr (rootLevWiresC (q := q) (L := L) (scrRoot := scrNFn q (Depth.kk q) Lr0 Lc0 0) hq)) := by
    intro j hj0; subst hj0; intro _ _ _ _; rfl
  exact hgen0 (Depth.kk q - Depth.kk q) h0 (Nat.sub_le _ _) _ _ _

/-! ### 5.2: Exact wire-index offset lemmas from `LayoutMatches` -/

private lemma finProd_div_mod_val {m n : ℕ} (idx : Fin (m * n)) :
    (finProdFinEquiv.symm idx).1.1 * n + (finProdFinEquiv.symm idx).2.1 = idx.1 := by
  have h := congrArg Fin.val (Equiv.apply_symm_apply finProdFinEquiv idx)
  rw [finProdFinEquiv_apply_val] at h
  linarith

/-- Unified `NodeWiresC` offset record: holds for both `leafNodeWiresAt` and `packNodeWiresAt`. -/
structure NodeLayoutMatches {q h L Kper wP scrCall : ℕ}
    (hq : 4095 ≤ q) (hh : h < Depth.kk q + 1) (j : ℕ)
    (NW : NodeWiresC q h (selLr L) (selLc L) (linAt q j) Kper wP scrCall (SelRWC q L))
    (ly : LevLayout) : Prop where
  hlen : ly.labIn.length = linAt q j
  labR : ∀ i, wRoot q L (NW.labR i) = 2 + i.1
  labC : ∀ i, wRoot q L (NW.labC i) = 2 + selLr L + i.1
  labIn : ∀ k : Fin (linAt q j), wRoot q L (NW.labIn k) = ly.labIn[k.1]'(hlen.symm ▸ k.2)
  gIn : ∀ p, wRoot q L (NW.gIn p) = ly.gInBase + ((Prop21.eIn (selLr L) (linAt q j)).symm p).1
  adj : wRoot q L NW.adj = ly.adj
  en : wRoot q L NW.en = ly.en
  targW : ∀ w : WW4C q (h + 1), wRoot q L (NW.targ (.inl w)) =
    ly.targWBase + (eWW4 (gridExpC q) (Round.hcL q) (Round.jcL q) (h + 1) w).1
  targD : ∀ d : Prog.DW (Depth.bexp q) (Round.hcL q) (Round.jcL q) (h + 1),
    wRoot q L (NW.targ (.inr d)) = ly.targDBase + ((eDC hq (h + 1) (by omega)).symm d).1
  scr : ∀ s, wRoot q L (NW.scr s) = ly.scrBase + (eNodeScrC q h (selLr L) (selLc L) (linAt q j) scrCall s).1

lemma leafNodeWiresAt_matches (q : ℕ) (hq : 4095 ≤ q) (L : ℕ) :
    NodeLayoutMatches hq (Nat.zero_lt_succ _) (Depth.kk q)
      (leafNodeWiresAt q hq L) (levLayoutAt q L (Depth.kk q)) := by
  have hm := levLayoutAt_matches q hq L (Depth.kk q) le_rfl
  have hgen : ∀ {H1 S : ℕ} (e1 : H1 = 1)
      (eS : S = leafLevelScrNC q (selLr L) (selLc L) (linAt q (Depth.kk q)))
      (W : LevWiresC q H1 (selLr L) (selLc L) (linAt q (Depth.kk q)) S (SelRWC q L)),
      (∀ i, wRoot q L (W.labR i) = 2 + i.1) →
      (∀ i, wRoot q L (W.labC i) = 2 + selLr L + i.1) →
      (∀ k : Fin (linAt q (Depth.kk q)), wRoot q L (W.labIn k) = (levLayoutAt q L (Depth.kk q)).labIn[k.1]'(hm.hlen.symm ▸ k.2)) →
      (∀ p, wRoot q L (W.gIn p) = (levLayoutAt q L (Depth.kk q)).gInBase + ((Prop21.eIn (selLr L) (linAt q (Depth.kk q))).symm p).1) →
      (wRoot q L W.adj = (levLayoutAt q L (Depth.kk q)).adj) →
      (wRoot q L W.en = (levLayoutAt q L (Depth.kk q)).en) →
      (∀ w : WW4C q H1, wRoot q L (W.targ (.inl w)) =
        (levLayoutAt q L (Depth.kk q)).targWBase + (eWW4 (gridExpC q) (Round.hcL q) (Round.jcL q) H1 w).1) →
      (∀ (hH1 : H1 ≤ Depth.kk q + 1) (d : Prog.DW (Depth.bexp q) (Round.hcL q) (Round.jcL q) H1),
        wRoot q L (W.targ (.inr d)) = (levLayoutAt q L (Depth.kk q)).targDBase + ((eDC hq H1 hH1).symm d).1) →
      (∀ s, wRoot q L (W.scr s) = (levLayoutAt q L (Depth.kk q)).scrBase + s.1) →
      NodeLayoutMatches hq (Nat.zero_lt_succ _) (Depth.kk q)
        (leafNodeWiresOfLevC hq (castLevWires e1 eS W)) (levLayoutAt q L (Depth.kk q)) := by
    intro H1 S e1 eS W hR hC hIn hgIn hadj hen htW htD hscr
    subst e1; subst eS
    exact
      { hlen := hm.hlen, labR := hR, labC := hC, labIn := hIn, gIn := hgIn,
        adj := hadj, en := hen, targW := htW, targD := fun d => htD (by omega) d,
        scr := fun s => hscr (eNodeScrC _ _ _ _ _ _ s) }
  exact hgen _ _ (levWiresAt q hq L (Depth.kk q) le_rfl)
    hm.labR hm.labC hm.labIn hm.gIn hm.adj hm.en hm.targW (fun _ d => hm.targD d) hm.scr

lemma packNodeWiresAt_matches (q : ℕ) (hq : 4095 ≤ q) (L m : ℕ) (hm : m < Depth.kk q) :
    NodeLayoutMatches hq (by omega) (Depth.kk q - (m + 1))
      (packNodeWiresAt q hq L m hm) (levLayoutAt q L (Depth.kk q - (m + 1))) := by
  set j := Depth.kk q - (m + 1)
  have hlm := levLayoutAt_matches q hq L j (Nat.sub_le _ _)
  have hgen : ∀ {H1 S : ℕ} (e1 : H1 = m + 2)
      (eS : S = packedLevelScrNC q (m + 1) (scrNFn q m) (selLr L) (selLc L) (linAt q j))
      (W : LevWiresC q H1 (selLr L) (selLc L) (linAt q j) S (SelRWC q L)),
      (∀ i, wRoot q L (W.labR i) = 2 + i.1) →
      (∀ i, wRoot q L (W.labC i) = 2 + selLr L + i.1) →
      (∀ k : Fin (linAt q j), wRoot q L (W.labIn k) = (levLayoutAt q L j).labIn[k.1]'(hlm.hlen.symm ▸ k.2)) →
      (∀ p, wRoot q L (W.gIn p) = (levLayoutAt q L j).gInBase + ((Prop21.eIn (selLr L) (linAt q j)).symm p).1) →
      (wRoot q L W.adj = (levLayoutAt q L j).adj) →
      (wRoot q L W.en = (levLayoutAt q L j).en) →
      (∀ w : WW4C q H1, wRoot q L (W.targ (.inl w)) =
        (levLayoutAt q L j).targWBase + (eWW4 (gridExpC q) (Round.hcL q) (Round.jcL q) H1 w).1) →
      (∀ (hH1 : H1 ≤ Depth.kk q + 1) (d : Prog.DW (Depth.bexp q) (Round.hcL q) (Round.jcL q) H1),
        wRoot q L (W.targ (.inr d)) = (levLayoutAt q L j).targDBase + ((eDC hq H1 hH1).symm d).1) →
      (∀ s, wRoot q L (W.scr s) = (levLayoutAt q L j).scrBase + s.1) →
      NodeLayoutMatches hq (by omega) j
        (packNodeWiresOfLevC hq (by omega) hm (scrNFn q m) (castLevWires e1 eS W)) (levLayoutAt q L j) := by
    intro H1 S e1 eS W hR hC hIn hgIn hadj hen htW htD hscr
    subst e1; subst eS
    exact
      { hlen := hlm.hlen, labR := hR, labC := hC, labIn := hIn, gIn := hgIn,
        adj := hadj, en := hen, targW := htW, targD := fun d => htD (by omega) d,
        scr := fun s => hscr (eNodeScrC _ _ _ _ _ _ s) }
  exact hgen _ _ (levWiresAt q hq L j (Nat.sub_le _ _))
    hlm.labR hlm.labC hlm.labIn hlm.gIn hlm.adj hlm.en hlm.targW (fun _ d => hlm.targD d) hlm.scr

/- Exact wire-offset formulas for every field of `NodeWiresC` and `NodeWiresC.colWiresC`. -/
section NodeWireOffsets

variable {q h L Kper wP scrCall j : ℕ} {hq : 4095 ≤ q} {hh : h < Depth.kk q + 1}
variable {NW : NodeWiresC q h (selLr L) (selLc L) (linAt q j) Kper wP scrCall (SelRWC q L)}
variable {ly : LevLayout}

private lemma nw_sel (M : NodeLayoutMatches hq hh j NW ly) (s : Fin 4) :
    wRoot q L (NW.sel s) = ly.targWBase + s.1 := by
  change wRoot q L (NW.targ (.inl (.inl s))) = _
  rw [M.targW, eWW4_succ_sel_val]

private lemma nw_flag4 (M : NodeLayoutMatches hq hh j NW ly) :
    wRoot q L NW.flag4 = ly.targWBase + 4 := by
  change wRoot q L (NW.targ (.inl (.inr (.inl ())))) = _
  rw [M.targW, eWW4_succ_flag4_val]

private lemma nw_ts (M : NodeLayoutMatches hq hh j NW ly) (k : Fin (Round.hcL q h + 1)) :
    wRoot q L (NW.ts k) = ly.targWBase + 5 + k.1 := by
  change wRoot q L (NW.targ (.inl (.inr (.inr (.inl k))))) = _
  rw [M.targW, eWW4_succ_ts_val]; omega

private lemma nw_sig (M : NodeLayoutMatches hq hh j NW ly) (i : Fin (wnCardC q h)) :
    wRoot q L (NW.sig (eWNCompL q h i)) = ly.targWBase + 6 + Round.hcL q h + i.1 := by
  change wRoot q L (NW.targ (.inl (.inr (.inr (.inr (.inl (eWNCompL q h i))))))) = _
  rw [M.targW]
  have h1 := eWW4_succ_sig_val (m := gridExpC q) (hc := Round.hcL q) (jc := Round.jcL q) h i
  exact (congrArg (ly.targWBase + ·) h1).trans (by omega)

private lemma nw_grade (M : NodeLayoutMatches hq hh j NW ly) :
    wRoot q L NW.grade = ly.targWBase + 6 + Round.hcL q h + wnCardC q h := by
  change wRoot q L (NW.targ (.inl (.inr (.inr (.inr (.inr ())))))) = _
  rw [M.targW, eWW4_succ_grade_val]; unfold wnCardC; omega

private lemma nw_col_coin (M : NodeLayoutMatches hq hh j NW ly) (c : Fin 2) :
    wRoot q L (NW.colWiresC.coin c) = ly.targWBase + 6 + Round.hcL q h + c.1 := by
  change wRoot q L (NW.targ (.inl (.inr (.inr (.inr (.inl (.inl c))))))) = _
  rw [M.targW]
  change ly.targWBase + (4 + (1 + ((Round.hcL q h + 1) + c.1))) = _
  omega

private lemma nw_col_flag (M : NodeLayoutMatches hq hh j NW ly) :
    wRoot q L NW.colWiresC.flag = ly.targWBase + 8 + Round.hcL q h := by
  change wRoot q L (NW.targ (.inl (.inr (.inr (.inr (.inl (.inr (.inl ())))))))) = _
  rw [M.targW]
  change ly.targWBase + (4 + (1 + ((Round.hcL q h + 1) + (2 + 0)))) = _
  omega

private lemma nw_col_p_inl (M : NodeLayoutMatches hq hh j NW ly) (i : Fin (Round.hcL q h)) :
    wRoot q L (NW.colWiresC.p (.inl i)) = ly.targDBase + i.1 := by
  change wRoot q L (NW.targ (.inr (.inl (.inl i)))) = _
  rw [M.targD, eDC_symm_succ_inl_inl_val]

private lemma nw_col_r_inl (M : NodeLayoutMatches hq hh j NW ly) (i : Fin (Round.hcL q h)) :
    wRoot q L (NW.colWiresC.r (.inl i)) = ly.targWBase + 9 + Round.hcL q h + i.1 := by
  change wRoot q L (NW.targ (.inl (.inr (.inr (.inr (.inl (.inr (.inr (.inl (.inl i)))))))))) = _
  rw [M.targW, eWW4_succ_p_inl_val]; omega

private lemma nw_col_pI (M : NodeLayoutMatches hq hh j NW ly) (k : Fin (Round.jcL q h)) :
    wRoot q L (NW.colWiresC.qX (Prog.pW (.inr k))) = ly.targDBase + Round.hcL q h + k.1 := by
  change wRoot q L (NW.targ (.inr (.inl (.inr k)))) = _
  rw [M.targD, eDC_symm_succ_inl_inr_val]; omega

private lemma nw_col_rI (M : NodeLayoutMatches hq hh j NW ly) (k : Fin (Round.jcL q h)) :
    wRoot q L (NW.colWiresC.qX (Prog.rI k)) = ly.targWBase + 9 + 2 * Round.hcL q h + k.1 := by
  change wRoot q L (NW.targ (.inl (.inr (.inr (.inr (.inl (.inr (.inr (.inl (.inr k)))))))))) = _
  rw [M.targW, eWW4_succ_p_inr_val]; omega

private lemma nw_gAdj (M : NodeLayoutMatches hq hh j NW ly)
    (idx : Fin (2 ^ selLr L * 2 ^ (linAt q j + 1))) :
    wRoot q L (NW.gAdj (Prop21.eIn (selLr L) (linAt q j + 1) idx)) = ly.scrBase + idx.1 := by
  change wRoot q L (NW.scr (.inl (Prop21.eIn (selLr L) (linAt q j + 1) idx))) = _
  rw [M.scr]
  have h1 : (eNodeScrC q h (selLr L) (selLc L) (linAt q j) scrCall
      (.inl (Prop21.eIn (selLr L) (linAt q j + 1) idx))).1 = idx.1 := by
    change (prodEquivC (Prop21.bitsEquivFin (selLr L)).symm (Prop21.bitsEquivFin (linAt q j + 1)).symm
      (Prop21.eIn (selLr L) (linAt q j + 1) idx)).1 = idx.1
    rw [prodEquivC_val]
    simp only [Prop21.eIn, Equiv.trans_apply, Equiv.prodCongr_apply, Prod.map_fst, Prod.map_snd,
      Equiv.symm_apply_apply]
    have hdiv := finProd_div_mod_val idx
    linarith
  rw [h1]

private lemma nw_selAnc (M : NodeLayoutMatches hq hh j NW ly) (i : Fin 3) :
    wRoot q L (NW.selAnc i) = ly.scrBase + 2 ^ selLr L * 2 ^ (linAt q j + 1) + i.1 := by
  change wRoot q L (NW.scr (.inr (.inl i))) = _
  rw [M.scr]
  change ly.scrBase + (2 ^ selLr L * 2 ^ (linAt q j + 1) + i.1) = _
  omega

private lemma nw_gradeAnc (M : NodeLayoutMatches hq hh j NW ly) (i : Fin 2) :
    wRoot q L (NW.gradeAnc i) = ly.scrBase + 2 ^ selLr L * 2 ^ (linAt q j + 1) + 3 + i.1 := by
  change wRoot q L (NW.scr (.inr (.inr (.inl i)))) = _
  rw [M.scr]
  change ly.scrBase + (2 ^ selLr L * 2 ^ (linAt q j + 1) + (3 + i.1)) = _
  omega

private lemma nw_wMode (M : NodeLayoutMatches hq hh j NW ly) (i : Fin 2) :
    wRoot q L (NW.wMode i) = ly.scrBase + 2 ^ selLr L * 2 ^ (linAt q j + 1) + 5 + i.1 := by
  change wRoot q L (NW.scr (.inr (.inr (.inr (.inl (.inl (.inl i))))))) = _
  rw [M.scr]
  change ly.scrBase + (2 ^ selLr L * 2 ^ (linAt q j + 1) + (3 + (2 + i.1))) = _
  omega

private lemma nw_wSeed (M : NodeLayoutMatches hq hh j NW ly) (i : Fin (rSeedC q h)) :
    wRoot q L (NW.wSeed i) = ly.scrBase + 2 ^ selLr L * 2 ^ (linAt q j + 1) + 7 + i.1 := by
  change wRoot q L (NW.scr (.inr (.inr (.inr (.inl (.inl (.inr (.inl i)))))))) = _
  rw [M.scr]
  change ly.scrBase + (2 ^ selLr L * 2 ^ (linAt q j + 1) + (3 + (2 + (2 + i.1)))) = _
  omega

private lemma nw_wEc (M : NodeLayoutMatches hq hh j NW ly) (idx : Fin (2 ^ selLc L)) :
    wRoot q L (NW.wEc (Prop21.bitsEquivFin (selLc L) idx)) =
      ly.scrBase + 2 ^ selLr L * 2 ^ (linAt q j + 1) + 7 + rSeedC q h + tSeedC q h + idx.1 := by
  change wRoot q L (NW.scr (.inr (.inr (.inr (.inl (.inr (.inl (Prop21.bitsEquivFin (selLc L) idx)))))))) = _
  rw [M.scr]
  have h1 : (eNodeScrC q h (selLr L) (selLc L) (linAt q j) scrCall
      (.inr (.inr (.inr (.inl (.inr (.inl (Prop21.bitsEquivFin (selLc L) idx)))))))).1 =
      2 ^ selLr L * 2 ^ (linAt q j + 1) + (3 + (2 + ((2 + (rSeedC q h + tSeedC q h)) + idx.1))) := by
    change 2 ^ selLr L * 2 ^ (linAt q j + 1) + (3 + (2 + ((2 + (rSeedC q h + tSeedC q h)) +
      ((Prop21.bitsEquivFin (selLc L)).symm (Prop21.bitsEquivFin (selLc L) idx)).1))) = _
    rw [Equiv.symm_apply_apply]
  rw [h1]; omega

private lemma nw_wWork (M : NodeLayoutMatches hq hh j NW ly)
    (idx : Fin (2 ^ selLc L * rSeedC q h)) :
    wRoot q L (NW.wWork (Prop21.eOut (selLc L) (rSeedC q h) idx)) =
      ly.scrBase + 2 ^ selLr L * 2 ^ (linAt q j + 1) + 7 + rSeedC q h + tSeedC q h + 2 ^ selLc L + idx.1 := by
  change wRoot q L (NW.scr (.inr (.inr (.inr (.inl (.inr (.inr (.inl (Prop21.eOut (selLc L) (rSeedC q h) idx))))))))) = _
  rw [M.scr]
  have h1 : (eNodeScrC q h (selLr L) (selLc L) (linAt q j) scrCall
      (.inr (.inr (.inr (.inl (.inr (.inr (.inl (Prop21.eOut (selLc L) (rSeedC q h) idx))))))))).1 =
      2 ^ selLr L * 2 ^ (linAt q j + 1) + (3 + (2 + ((2 + (rSeedC q h + tSeedC q h)) + (2 ^ selLc L + idx.1)))) := by
    change 2 ^ selLr L * 2 ^ (linAt q j + 1) + (3 + (2 + ((2 + (rSeedC q h + tSeedC q h)) + (2 ^ selLc L +
      (prodEquivC (Prop21.bitsEquivFin (selLc L)).symm (Equiv.refl (Fin (rSeedC q h)))
        (Prop21.eOut (selLc L) (rSeedC q h) idx)).1)))) = _
    rw [prodEquivC_val]
    simp only [Prop21.eOut, Equiv.trans_apply, Equiv.prodCongr_apply, Prod.map_fst, Prod.map_snd,
      Equiv.refl_apply, Equiv.symm_apply_apply]
    have hdiv := finProd_div_mod_val idx
    linarith
  rw [h1]; omega

private lemma nw_wAcc (M : NodeLayoutMatches hq hh j NW ly) :
    wRoot q L NW.wAcc =
      ly.scrBase + 2 ^ selLr L * 2 ^ (linAt q j + 1) + 7 + rSeedC q h + tSeedC q h +
        2 ^ selLc L + 2 ^ selLc L * rSeedC q h := by
  change wRoot q L (NW.scr (.inr (.inr (.inr (.inl (.inr (.inr (.inr ())))))))) = _
  rw [M.scr]
  change ly.scrBase + (2 ^ selLr L * 2 ^ (linAt q j + 1) + (3 + (2 +
    ((2 + (rSeedC q h + tSeedC q h)) + (2 ^ selLc L + (2 ^ selLc L * rSeedC q h + 0)))))) = _
  omega

/-- Base offset of `tsE` inside `NW.scr` (i.e., `wRoot q L NW.tsE`). -/
def nodeTsEOff (q h Lr Lc Lin : ℕ) (scrBase : ℕ) : ℕ :=
  scrBase + 2 ^ Lr * 2 ^ (Lin + 1) + 7 + rSeedC q h + tSeedC q h + 2 ^ Lc + 2 ^ Lc * rSeedC q h + 1

private lemma nw_tsE (M : NodeLayoutMatches hq hh j NW ly) :
    wRoot q L NW.tsE = nodeTsEOff q h (selLr L) (selLc L) (linAt q j) ly.scrBase := by
  change wRoot q L (NW.scr (.inr (.inr (.inr (.inr (.inl ())))))) = _
  rw [M.scr]; unfold nodeTsEOff
  change ly.scrBase + (2 ^ selLr L * 2 ^ (linAt q j + 1) + (3 + (2 +
    (((2 + (rSeedC q h + tSeedC q h)) + (2 ^ selLc L + (2 ^ selLc L * rSeedC q h + 1))) + 0)))) = _
  omega

private lemma nw_tsAnc (M : NodeLayoutMatches hq hh j NW ly)
    (a : Prop21.TsAnc (Round.hcL q h) (wnCardC q h)) :
    wRoot q L (NW.tsAnc a) =
      nodeTsEOff q h (selLr L) (selLc L) (linAt q j) ly.scrBase + 1 +
        (eTsAncC (Round.hcL q h) (wnCardC q h) a).1 := by
  change wRoot q L (NW.scr (.inr (.inr (.inr (.inr (.inr (.inl a))))))) = _
  rw [M.scr]; unfold nodeTsEOff
  change ly.scrBase + (2 ^ selLr L * 2 ^ (linAt q j + 1) + (3 + (2 +
    (((2 + (rSeedC q h + tSeedC q h)) + (2 ^ selLc L + (2 ^ selLc L * rSeedC q h + 1))) +
      (1 + (eTsAncC (Round.hcL q h) (wnCardC q h) a).1))))) = _
  omega

private lemma nw_colAnc (M : NodeLayoutMatches hq hh j NW ly)
    (a : ColAncDomC (wnCardC q h) (Prop21.ColAnc (Round.hcL q h))) :
    wRoot q L (NW.colAnc a) =
      nodeTsEOff q h (selLr L) (selLc L) (linAt q j) ly.scrBase + 1 +
        tsAncNC (Round.hcL q h) (wnCardC q h) +
        (eColAncDomC (Round.hcL q h) (wnCardC q h) a).1 := by
  change wRoot q L (NW.scr (.inr (.inr (.inr (.inr (.inr (.inr (.inl a)))))))) = _
  rw [M.scr, eNodeScrC_colAnc_val]; unfold nodeTsEOff; omega

private lemma nw_callScr (M : NodeLayoutMatches hq hh j NW ly) (s : Fin scrCall) :
    wRoot q L (NW.callScr s) =
      ly.scrBase + nodeScrNC q h (selLr L) (selLc L) (linAt q j) 0 + s.1 := by
  change wRoot q L (NW.scr (.inr (.inr (.inr (.inr (.inr (.inr (.inr s)))))))) = _
  rw [M.scr, eNodeScrC_callScr_val]; omega

end NodeWireOffsets

private lemma levWiresNodeAt_eq_castLevWires (q : ℕ) (hq : 4095 ≤ q) (L j : ℕ) (hj : j ≤ Depth.kk q) :
    levWiresNodeAt q hq L j hj =
      castLevWires (by omega) (scrNFn_eq_nodeScrNC q L (Depth.kk q - j) (linAt q j))
        (levWiresAt q hq L j hj) := rfl

private lemma nw_polyWalsh_leaf (q : ℕ) (hq : 4095 ≤ q) (L : ℕ) :
    gateListValOf (wRoot q L)
      ((polyWalshGatesC q hq 0 (Nat.zero_lt_succ _)).map
        (Gate.map (leafNodeWiresAt q hq L).walshPhi)) =
    Gen.valGetD (allPolyWalshVal q hq L) (Depth.kk q) := by
  unfold allPolyWalshVal
  rw [Gen.valGetD_valOfFinVec _ _ (Depth.kk q) (Nat.lt_succ_self _)]
  dsimp only [_root_.id]
  have hsub : Depth.kk q - Depth.kk q = 0 := Nat.sub_self _
  have hgen : ∀ (k : ℕ) (hk : k = 0) (W : LevWiresC q (k + 1) (selLr L) (selLc L)
      (linAt q (Depth.kk q)) (nodeScrNC q k (selLr L) (selLc L) (linAt q (Depth.kk q))
        (scrCallAt q L k (linAt q (Depth.kk q)))) (SelRWC q L)),
      W = castLevWires (by rw [hk]) (by subst hk; rfl) (leafLevWiresAt q hq L) →
      gateListValOf (wRoot q L)
        ((polyWalshGatesC q hq 0 (Nat.zero_lt_succ _)).map
          (Gate.map (leafNodeWiresOfLevC hq (leafLevWiresAt q hq L)).walshPhi)) =
      gateListValOf (wRoot q L)
        ((polyWalshGatesC q hq k (by omega)).map (Gate.map (walshPhiOfLev W))) := by
    intro k hk; subst hk; intro W hW; rw [hW]; rfl
  refine hgen (Depth.kk q - Depth.kk q) hsub _ ?_
  exact (castLevWires_trans (by omega) (by rw [hsub]) (by simp [scrNFn]) (by rw [hsub]; rfl)
    (levWiresAt q hq L (Depth.kk q) le_rfl)).symm

private lemma nw_polyWalsh_pack (q : ℕ) (hq : 4095 ≤ q) (L m : ℕ) (hm : m < Depth.kk q) :
    gateListValOf (wRoot q L)
      ((polyWalshGatesC q hq (m + 1) (by omega)).map
        (Gate.map (packNodeWiresAt q hq L m hm).walshPhi)) =
    Gen.valGetD (allPolyWalshVal q hq L) (Depth.kk q - (m + 1)) := by
  set j := Depth.kk q - (m + 1)
  unfold allPolyWalshVal
  rw [Gen.valGetD_valOfFinVec _ _ j (by omega)]
  dsimp only [_root_.id]
  have hsub : Depth.kk q - j = m + 1 := by omega
  have hgen : ∀ (k : ℕ) (hk : k = m + 1) (W : LevWiresC q (k + 1) (selLr L) (selLc L)
      (linAt q j) (nodeScrNC q k (selLr L) (selLc L) (linAt q j)
        (scrCallAt q L k (linAt q j))) (SelRWC q L)),
      W = castLevWires (by rw [hk]) (by subst hk; rfl) (packLevWiresAt q hq L m hm) →
      gateListValOf (wRoot q L)
        ((polyWalshGatesC q hq (m + 1) (by omega)).map
          (Gate.map (packNodeWiresOfLevC hq (by omega) hm (scrNFn q m) (packLevWiresAt q hq L m hm)).walshPhi)) =
      gateListValOf (wRoot q L)
        ((polyWalshGatesC q hq k (by omega)).map (Gate.map (walshPhiOfLev W))) := by
    intro k hk; subst hk; intro W hW; rw [hW]; rfl
  refine hgen (Depth.kk q - j) hsub _ ?_
  exact (castLevWires_trans (by omega) (by rw [hsub])
    (by rw [hsub]; rfl)
    (by rw [hsub]; rfl)
    (levWiresAt q hq L j (Nat.sub_le _ _))).symm

/-- Leaf `res` wire offset for `(τ, d, u, β)`. -/
private lemma leaf_nw_res (q : ℕ) (hq : 4095 ≤ q) (L : ℕ)
    (τ : Fin (2 ^ Round.hcL q 0)) (d : Fin 3) (u : Fin 2) (β : Fin (wLeafC q + wLeafC q)) :
    wRoot q L ((leafNodeWiresAt q hq L).res τ d u β) =
      (levLayoutAt q L (Depth.kk q)).resBase +
        (3 * (wLeafC q + wLeafC q) * (τ.1 * 2 + u.1) + ((wLeafC q + wLeafC q) * d.1 + β.1)) := by
  have hm := levLayoutAt_matches q hq L (Depth.kk q) le_rfl
  have hgen : ∀ {H1 S : ℕ} (e1 : H1 = 1)
      (eS : S = leafLevelScrNC q (selLr L) (selLc L) (linAt q (Depth.kk q)))
      (W : LevWiresC q H1 (selLr L) (selLc L) (linAt q (Depth.kk q)) S (SelRWC q L)),
      (∀ (i : Fin (nTrHC q H1)) (d : Fin 3) (β : Fin (wLevHC q H1 + wLevHC q H1)),
        wRoot q L (W.res i d β) =
          (levLayoutAt q L (Depth.kk q)).resBase +
            (3 * (wLevHC q H1 + wLevHC q H1) * i.1 + ((wLevHC q H1 + wLevHC q H1) * d.1 + β.1))) →
      wRoot q L ((leafNodeWiresOfLevC hq (castLevWires e1 eS W)).res τ d u β) =
        (levLayoutAt q L (Depth.kk q)).resBase +
          (3 * (wLeafC q + wLeafC q) * (τ.1 * 2 + u.1) + ((wLeafC q + wLeafC q) * d.1 + β.1)) := by
    intro H1 S e1 eS W hres; subst e1; subst eS
    change wRoot q L (W.res ((eLeafTrC hq).symm (τ, u)) d (finCongr (by rw [wLevHC_one]) β)) = _
    rw [hres]
    have hβ : (finCongr (by rw [wLevHC_one] : wLeafC q + wLeafC q = wLevHC q 1 + wLevHC q 1) β).1 = β.1 := rfl
    have htr : ((eLeafTrC hq).symm (τ, u)).1 = τ.1 * 2 + u.1 := by
      change (finProdFinEquiv (τ, u)).1 = τ.1 * 2 + u.1
      rw [finProdFinEquiv_apply_val]; ring
    rw [hβ, htr, wLevHC_one q]
  exact hgen _ _ (levWiresAt q hq L (Depth.kk q) le_rfl) hm.res

/-- Packed `res` wire offset for `(τ, d, 0, β)`. -/
private lemma pack_nw_res (q : ℕ) (hq : 4095 ≤ q) (L m : ℕ) (hm : m < Depth.kk q)
    (τ : Fin (2 ^ Round.hcL q (m + 1))) (d : Fin 3) (β : Fin (wLevHC q (m + 2) + wLevHC q (m + 2))) :
    wRoot q L ((packNodeWiresAt q hq L m hm).res τ d 0 β) =
      (levLayoutAt q L (Depth.kk q - (m + 1))).resBase +
        (3 * (wLevHC q (m + 2) + wLevHC q (m + 2)) * τ.1 +
          ((wLevHC q (m + 2) + wLevHC q (m + 2)) * d.1 + β.1)) := by
  set j := Depth.kk q - (m + 1)
  have hlm := levLayoutAt_matches q hq L j (Nat.sub_le _ _)
  have hgen : ∀ {H1 S : ℕ} (e1 : H1 = m + 2)
      (eS : S = packedLevelScrNC q (m + 1) (scrNFn q m) (selLr L) (selLc L) (linAt q j))
      (W : LevWiresC q H1 (selLr L) (selLc L) (linAt q j) S (SelRWC q L)),
      (∀ (i : Fin (nTrHC q H1)) (d : Fin 3) (β : Fin (wLevHC q H1 + wLevHC q H1)),
        wRoot q L (W.res i d β) =
          (levLayoutAt q L j).resBase +
            (3 * (wLevHC q H1 + wLevHC q H1) * i.1 + ((wLevHC q H1 + wLevHC q H1) * d.1 + β.1))) →
      wRoot q L ((packNodeWiresOfLevC hq (by omega) hm (scrNFn q m) (castLevWires e1 eS W)).res τ d 0 β) =
        (levLayoutAt q L j).resBase +
          (3 * (wLevHC q (m + 2) + wLevHC q (m + 2)) * τ.1 +
            ((wLevHC q (m + 2) + wLevHC q (m + 2)) * d.1 + β.1)) := by
    intro H1 S e1 eS W hres; subst e1; subst eS
    change wRoot q L (W.res ((Prop21.ePackTr hq (by omega) hm).symm τ) d β) = _
    rw [hres]
    have htr : ((Prop21.ePackTr hq (by omega) hm).symm τ).1 = τ.1 := by
      simp [Prop21.ePackTr, finCongr_apply]
    rw [htr]
  exact hgen _ _ (levWiresAt q hq L j (Nat.sub_le _ _)) hlm.res

/-- Leaf `qCh` wire offsets (`addrL`, `flagL`, `dataL`). -/
private lemma leaf_qCh_offsets (q : ℕ) (hq : 4095 ≤ q) (L : ℕ) :
    let ly := levLayoutAt q L (Depth.kk q)
    let NW := leafNodeWiresAt q hq L
    (∀ i : Fin (gridExpC q),
      wRoot q L (NW.colWiresC.qCh (.inl (.inl i))) =
        ly.targWBase + 9 + 2 * Round.hcL q 0 + Round.jcL q 0 + i.1) ∧
    (wRoot q L (NW.colWiresC.qCh (.inl (.inr ()))) =
      ly.targWBase + 9 + 2 * Round.hcL q 0 + Round.jcL q 0 + gridExpC q) ∧
    (∀ b : Fin (Depth.bexp q),
      wRoot q L (NW.colWiresC.qCh (.inr b)) =
        ly.targDBase + (Round.hcL q 0 + Round.jcL q 0) + b.1) := by
  have M := leafNodeWiresAt_matches q hq L
  refine ⟨?_, ?_, ?_⟩
  · intro i
    change wRoot q L ((leafNodeWiresAt q hq L).targ (.inl (.inr (.inr (.inr (.inl (.inr (.inr (.inr (.inl i)))))))))) = _
    rw [M.targW, eWW4_succ_cw_val]
    change _ + (9 + 2 * Round.hcL q 0 + Round.jcL q 0 + i.1) = _; omega
  · change wRoot q L ((leafNodeWiresAt q hq L).targ (.inl (.inr (.inr (.inr (.inl (.inr (.inr (.inr (.inr ())))))))))) = _
    rw [M.targW, eWW4_succ_cw_val]
    change _ + (9 + 2 * Round.hcL q 0 + Round.jcL q 0 + (gridExpC q + 0)) = _; omega
  · intro b
    change wRoot q L ((leafNodeWiresAt q hq L).targ (.inr (.inr b))) = _
    rw [M.targD, eDC_symm_succ_inr_val]
    have hb : ((eDC hq 0 (Nat.zero_le _)).symm b).1 = b.1 := by
      simp [eDC, finCongr_apply]
    rw [hb]; omega

/-- Leaf `leafRedAddrC` concatenated array matches `hiW` and `loW`. -/
private lemma leaf_redAddr_offsets (q : ℕ) (hq : 4095 ≤ q) (L : ℕ)
    (τ : Fin (2 ^ Round.hcL q 0)) (d : Fin 3) :
    let ly := levLayoutAt q L (Depth.kk q)
    let lw := leafCallWiresOfNodeC hq (leafNodeWiresAt q hq L) τ d
    let hc := Round.hcL q 0
    let jc := Round.jcL q 0
    let arr := List.ofFn (fun i : Fin (hc + jc) => ly.targDBase + i.1) ++
      List.ofFn (fun u : Fin jc => ly.targWBase + 9 + 2 * hc + u.1)
    arr.length = ahKC q + alKC q ∧
    (∀ i : Fin (ahKC q), wRoot q L (lw.hiW i) = arr[i.1]'(by simp [arr]; have h1 := Prop21.hcL_zero_add_two_jcL_zero hq; have h2 := ahKC_add_alKC hq; have := i.2; omega)) ∧
    (∀ j : Fin (alKC q), wRoot q L (lw.loW j) = arr[ahKC q + j.1]'(by simp [arr]; have h1 := Prop21.hcL_zero_add_two_jcL_zero hq; have h2 := ahKC_add_alKC hq; have := j.2; omega)) := by
  intro ly lw hc jc arr
  have M := leafNodeWiresAt_matches q hq L
  have h1 := Prop21.hcL_zero_add_two_jcL_zero hq
  have h2 := ahKC_add_alKC hq
  have hlen : arr.length = ahKC q + alKC q := by simp [arr]; omega
  have hget : ∀ (k : ℕ) (hk : k < (hc + jc) + jc),
      wRoot q L (lw.leafRedAddrC
        (((Equiv.sumCongr finSumFinEquiv (Equiv.refl (Fin jc))).trans finSumFinEquiv).symm ⟨k, hk⟩)) =
      arr[k]'(by simp [arr]; omega) := by
    intro k hk
    by_cases hlt1 : k < hc + jc
    · rw [List.getElem_append_left (by simp [hlt1]), List.getElem_ofFn]
      have hsymm : (((Equiv.sumCongr finSumFinEquiv (Equiv.refl (Fin jc))).trans finSumFinEquiv).symm ⟨k, hk⟩) =
          .inl (finSumFinEquiv.symm ⟨k, hlt1⟩) := by
        apply ((Equiv.sumCongr finSumFinEquiv (Equiv.refl (Fin jc))).trans finSumFinEquiv).injective
        rw [Equiv.apply_symm_apply]; apply Fin.ext
        simp [Equiv.trans_apply, Equiv.sumCongr_apply, finSumFinEquiv_apply_left]
      rw [hsymm]
      change wRoot q L ((leafNodeWiresAt q hq L).colWiresC.p (finSumFinEquiv.symm ⟨k, hlt1⟩)) = _
      by_cases hlt0 : k < hc
      · have hs0 : finSumFinEquiv.symm (⟨k, hlt1⟩ : Fin (hc + jc)) = .inl ⟨k, hlt0⟩ := by
          apply finSumFinEquiv.injective; rw [Equiv.apply_symm_apply]; apply Fin.ext
          simp [finSumFinEquiv_apply_left]
        rw [hs0]; exact nw_col_p_inl M ⟨k, hlt0⟩
      · have hltj : k - hc < jc := by omega
        have hs0 : finSumFinEquiv.symm (⟨k, hlt1⟩ : Fin (hc + jc)) = .inr ⟨k - hc, hltj⟩ := by
          apply finSumFinEquiv.injective; rw [Equiv.apply_symm_apply]; apply Fin.ext
          simp [finSumFinEquiv_apply_right]; omega
        rw [hs0]
        change wRoot q L ((leafNodeWiresAt q hq L).colWiresC.qX (Prog.pW (.inr ⟨k - hc, hltj⟩))) = _
        rw [nw_col_pI M ⟨k - hc, hltj⟩]; dsimp only [ly, hc]; omega
    · rw [List.getElem_append_right (by simp; omega), List.getElem_ofFn]
      have hltj : k - (hc + jc) < jc := by omega
      have hsymm : (((Equiv.sumCongr finSumFinEquiv (Equiv.refl (Fin jc))).trans finSumFinEquiv).symm ⟨k, hk⟩) =
          .inr ⟨k - (hc + jc), hltj⟩ := by
        apply ((Equiv.sumCongr finSumFinEquiv (Equiv.refl (Fin jc))).trans finSumFinEquiv).injective
        rw [Equiv.apply_symm_apply]; apply Fin.ext
        simp [Equiv.trans_apply, Equiv.sumCongr_apply, finSumFinEquiv_apply_right]; omega
      rw [hsymm]
      change wRoot q L ((leafNodeWiresAt q hq L).colWiresC.qX (Prog.rI ⟨k - (hc + jc), hltj⟩)) = _
      rw [nw_col_rI M ⟨k - (hc + jc), hltj⟩]; simp only [List.length_ofFn]; rfl
  refine ⟨hlen, ?_, ?_⟩
  · intro i
    have hi : i.1 < (hc + jc) + jc := by omega
    have heq : (eLeafAddrC hq).symm (.inl i) =
        ((Equiv.sumCongr finSumFinEquiv (Equiv.refl (Fin jc))).trans finSumFinEquiv).symm ⟨i.1, hi⟩ := by
      apply ((Equiv.sumCongr finSumFinEquiv (Equiv.refl (Fin jc))).trans finSumFinEquiv).injective
      rw [Equiv.apply_symm_apply]; apply Fin.ext
      simp [eLeafAddrC, Equiv.symm_trans_apply, finSumFinEquiv_apply_left, finCongr_symm, finCongr_apply]
    change wRoot q L (lw.leafRedAddrC ((eLeafAddrC hq).symm (.inl i))) = _
    rw [heq]; exact hget i.1 hi
  · intro j
    have hj : ahKC q + j.1 < (hc + jc) + jc := by omega
    have heq : (eLeafAddrC hq).symm (.inr j) =
        ((Equiv.sumCongr finSumFinEquiv (Equiv.refl (Fin jc))).trans finSumFinEquiv).symm ⟨ahKC q + j.1, hj⟩ := by
      apply ((Equiv.sumCongr finSumFinEquiv (Equiv.refl (Fin jc))).trans finSumFinEquiv).injective
      rw [Equiv.apply_symm_apply]; apply Fin.ext
      simp [eLeafAddrC, Equiv.symm_trans_apply, finSumFinEquiv_apply_right, finCongr_symm, finCongr_apply]
    change wRoot q L (lw.leafRedAddrC ((eLeafAddrC hq).symm (.inr j))) = _
    rw [heq]; exact hget (ahKC q + j.1) hj

private lemma eLeafExtScrC_val (q Lc : ℕ) (e : LeafExtScrC q Lc) :
    (eLeafExtScrC q Lc e).1 =
      (((Equiv.sumCongr (Prop21.bitsEquivFin Lc).symm
        ((Equiv.sumCongr ((Equiv.prodCongr (Prop21.bitsEquivFin Lc).symm
            (Equiv.refl (Fin (wLeafC q + wLeafC q + 1)))).trans finProdFinEquiv)
          ((Equiv.sumCongr unitEquivFinOneC
            ((Equiv.sumCongr (Equiv.refl (Fin (wLeafC q + wLeafC q))) unitEquivFinOneC).trans
              finSumFinEquiv)).trans finSumFinEquiv)).trans finSumFinEquiv)).trans
        finSumFinEquiv) e).1 := rfl

private lemma eLeafSlotScrC_val (q Lc : ℕ) (s : LeafSlotScrC q Lc) :
    (eLeafSlotScrC q Lc s).1 =
      (((Equiv.sumCongr (Equiv.refl (Fin 2))
        ((Equiv.sumCongr (Equiv.refl (Fin (Round.KL q)))
          ((Equiv.sumCongr (Equiv.refl (Fin (tLC q)))
            ((Equiv.sumCongr (Equiv.refl (Fin (wLeafC q)))
              ((Equiv.sumCongr (Equiv.refl (Fin (wLeafC q)))
                ((Equiv.sumCongr (Prop21.bitsEquivFin (alKC q)).symm (eLeafExtScrC q Lc)).trans
                  finSumFinEquiv)).trans finSumFinEquiv)).trans finSumFinEquiv)).trans
            finSumFinEquiv)).trans finSumFinEquiv)).trans finSumFinEquiv) s).1 := rfl

/-- Leaf scratch offsets (`modeμ`, `progK`, `tmpL`, `paW`, `pbW`, `indW`, `ecW`, `workW`, `accW`, `corrCW`, `corrC0W`). -/
private lemma leaf_scr_offsets (q : ℕ) (hq : 4095 ≤ q) (L : ℕ)
    (τ : Fin (2 ^ Round.hcL q 0)) (d : Fin 3) :
    let ly := levLayoutAt q L (Depth.kk q)
    let lw := leafCallWiresOfNodeC hq (leafNodeWiresAt q hq L) τ d
    let callB := ly.scrBase + nodeScrNC q 0 (selLr L) (selLc L) (linAt q (Depth.kk q)) 0
    let wL := wLeafC q
    let extB := callB + 2 + Round.KL q + tLC q + wL + wL + 2 ^ alKC q
    (∀ i, wRoot q L (lw.modeμ i) = callB + i.1) ∧
    (∀ k, wRoot q L (lw.progK k) = callB + 2 + k.1) ∧
    (∀ t, wRoot q L (lw.tmpL t) = callB + 2 + Round.KL q + t.1) ∧
    (∀ t, wRoot q L (lw.paW t) = callB + 2 + Round.KL q + tLC q + t.1) ∧
    (∀ t, wRoot q L (lw.pbW t) = callB + 2 + Round.KL q + tLC q + wL + t.1) ∧
    (∀ idx : Fin (2 ^ alKC q), wRoot q L (lw.indW (Prop21.bitsEquivFin (alKC q) idx)) =
      callB + 2 + Round.KL q + tLC q + wL + wL + idx.1) ∧
    (∀ idx : Fin (2 ^ selLc L), wRoot q L (lw.ecW (Prop21.bitsEquivFin (selLc L) idx)) = extB + idx.1) ∧
    (∀ idx : Fin (2 ^ selLc L * (wL + wL + 1)),
      wRoot q L (lw.workW (Prop21.eOut (selLc L) (wL + wL + 1) idx)) = extB + 2 ^ selLc L + idx.1) ∧
    (wRoot q L lw.accW = extB + 2 ^ selLc L + 2 ^ selLc L * (wL + wL + 1)) ∧
    (∀ k, wRoot q L (lw.corrCW k) = extB + 2 ^ selLc L + 2 ^ selLc L * (wL + wL + 1) + 1 + k.1) ∧
    (wRoot q L lw.corrC0W = extB + 2 ^ selLc L + 2 ^ selLc L * (wL + wL + 1) + 1 + (wL + wL)) := by
  intro ly lw callB wL extB
  have M := leafNodeWiresAt_matches q hq L
  have hbase : ∀ s, wRoot q L (lw.scr s) = callB + (eLeafSlotScrC q (selLc L) s).1 := fun s =>
    nw_callScr M (eLeafSlotScrC q (selLc L) s)
  have hext : ∀ e, (eLeafSlotScrC q (selLc L) (.inr (.inr (.inr (.inr (.inr (.inr e))))))).1 =
      2 + (Round.KL q + (tLC q + (wL + (wL + (2 ^ alKC q + (eLeafExtScrC q (selLc L) e).1))))) := fun e => by
    rw [eLeafSlotScrC_val]
    simp only [Equiv.trans_apply, Equiv.sumCongr_apply, Sum.map_inr, Equiv.refl_apply,
      finSumFinEquiv_apply_right, Fin.val_natAdd, wL]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i; rw [LeafCallWiresC.modeμ, hbase, eLeafSlotScrC_val]
    simp only [Equiv.trans_apply, Equiv.sumCongr_apply, Sum.map_inl, Equiv.refl_apply,
      finSumFinEquiv_apply_left, Fin.val_castAdd]
  · intro k; rw [LeafCallWiresC.progK, hbase, eLeafSlotScrC_val]
    simp only [Equiv.trans_apply, Equiv.sumCongr_apply, Sum.map_inl, Sum.map_inr,
      Equiv.refl_apply, finSumFinEquiv_apply_left, finSumFinEquiv_apply_right,
      Fin.val_castAdd, Fin.val_natAdd]; omega
  · intro t; rw [LeafCallWiresC.tmpL, hbase, eLeafSlotScrC_val]
    simp only [Equiv.trans_apply, Equiv.sumCongr_apply, Sum.map_inl, Sum.map_inr,
      Equiv.refl_apply, finSumFinEquiv_apply_left, finSumFinEquiv_apply_right,
      Fin.val_castAdd, Fin.val_natAdd]; omega
  · intro t; rw [LeafCallWiresC.paW, hbase, eLeafSlotScrC_val]
    simp only [Equiv.trans_apply, Equiv.sumCongr_apply, Sum.map_inl, Sum.map_inr,
      Equiv.refl_apply, finSumFinEquiv_apply_left, finSumFinEquiv_apply_right,
      Fin.val_castAdd, Fin.val_natAdd]; omega
  · intro t; rw [LeafCallWiresC.pbW, hbase, eLeafSlotScrC_val]
    simp only [Equiv.trans_apply, Equiv.sumCongr_apply, Sum.map_inl, Sum.map_inr,
      Equiv.refl_apply, finSumFinEquiv_apply_left, finSumFinEquiv_apply_right,
      Fin.val_castAdd, Fin.val_natAdd]; omega
  · intro idx; rw [LeafCallWiresC.indW, hbase, eLeafSlotScrC_val]
    simp only [Equiv.trans_apply, Equiv.sumCongr_apply, Sum.map_inl, Sum.map_inr,
      Equiv.refl_apply, finSumFinEquiv_apply_left, finSumFinEquiv_apply_right,
      Fin.val_castAdd, Fin.val_natAdd, Equiv.symm_apply_apply]; omega
  · intro idx; rw [LeafCallWiresC.ecW, hbase, hext, eLeafExtScrC_val]
    simp only [Equiv.trans_apply, Equiv.sumCongr_apply, Sum.map_inl, Equiv.refl_apply,
      finSumFinEquiv_apply_left, Fin.val_castAdd, Equiv.symm_apply_apply]; omega
  · intro idx; rw [LeafCallWiresC.workW, hbase, hext, eLeafExtScrC_val]
    have hinv : ∀ p : Fin (2 ^ selLc L) × Fin (wLeafC q + wLeafC q + 1),
        Prod.map (Prop21.bitsEquivFin (selLc L)).symm (Equiv.refl _)
          (Prod.map (Prop21.bitsEquivFin (selLc L)) (Equiv.refl _) p) = p := by
      rintro ⟨a, b⟩; simp
    simp only [Prop21.eOut, Equiv.trans_apply, Equiv.sumCongr_apply, Equiv.prodCongr_apply,
      Sum.map_inl, Sum.map_inr, Equiv.refl_apply,
      finSumFinEquiv_apply_left, finSumFinEquiv_apply_right, Fin.val_castAdd, Fin.val_natAdd, wL]
    rw [hinv, Equiv.apply_symm_apply]; omega
  · rw [LeafCallWiresC.accW, hbase, hext, eLeafExtScrC_val]
    simp only [unitEquivFinOneC, Equiv.trans_apply, Equiv.sumCongr_apply, Sum.map_inl,
      Sum.map_inr, Equiv.refl_apply, finSumFinEquiv_apply_left, finSumFinEquiv_apply_right,
      Fin.val_castAdd, Fin.val_natAdd, Equiv.coe_fn_mk, Fin.val_zero, wL]; omega
  · intro k; rw [LeafCallWiresC.corrCW, hbase, hext, eLeafExtScrC_val]
    simp only [Equiv.trans_apply, Equiv.sumCongr_apply, Sum.map_inl, Sum.map_inr,
      Equiv.refl_apply, finSumFinEquiv_apply_left, finSumFinEquiv_apply_right,
      Fin.val_castAdd, Fin.val_natAdd, wL]; omega
  · rw [LeafCallWiresC.corrC0W, hbase, hext, eLeafExtScrC_val]
    simp only [unitEquivFinOneC, Equiv.trans_apply, Equiv.sumCongr_apply, Sum.map_inl,
      Sum.map_inr, Equiv.refl_apply, finSumFinEquiv_apply_left, finSumFinEquiv_apply_right,
      Fin.val_castAdd, Fin.val_natAdd, Equiv.coe_fn_mk, Fin.val_zero, wL]; omega

private lemma eRegNLC_sW_val (qS H w : ℕ) (c : Fin H) (e : Parity.Enc qS) (β : Fin (w + w)) :
    (eRegNLC qS H w (.inr (.inr (.inr (.inr (.inr (.inr (c, e, β)))))))).1 =
      (qS * qS + (qS + (qS + (qS * qS + qS * qS)))) + H * (3 * (w + w)) +
        ((qS * qS + (qS + qS)) * (w + w) * c.1 + ((w + w) * (Supply.encFin qS e).1 + β.1)) := by
  change qS * qS + (qS + (qS + (qS * qS + (qS * qS + (H * (3 * (w + w)) +
    (prodEquivC (Equiv.refl (Fin H))
      (prodEquivC (Supply.encFin qS) (Equiv.refl (Fin (w + w)))) (c, e, β)).val))))) = _
  simp only [prodEquivC_val, Equiv.refl_apply]
  ring

/-- Packed `PackSupWiresC` offsets for all supply/bank/corr/gChild/tmp wires. -/
private lemma pack_sup_scr_offsets (q : ℕ) (hq : 4095 ≤ q) (L m : ℕ) (hm : m < Depth.kk q)
    (τ : Fin (2 ^ Round.hcL q (m + 1))) (d : Fin 3) :
    let H := m + 1
    let j := Depth.kk q - H
    let ly := levLayoutAt q L j
    let W := (packCallWiresOfNodeC (scrNFn q m) (packNodeWiresAt q hq L m hm) τ d).toSupC
    let callB := ly.scrBase + nodeScrNC q H (selLr L) (selLc L) (linAt q j) 0
    let qS := Prop21.qSz q j
    let nTr := nTrHC q H
    let w := wLevHC q H
    let M := Prop21.Mgrp q j
    let hEv := Prop21.hEv q j
    let Rb := bankRC q j
    let k := bankKC q j
    let nA := Bank.BatchW.ancN k Rb
    let mP := Rb * w + Rb * w
    let yWB := callB + 3 * (qS * qS) + 2 * qS
    let sWB := yWB + nTr * (3 * (w + w))
    let indGB := callB + regNLNC qS nTr w
    let bankB := indGB + M
    let corrB := bankB + packBankScrNC q j w Rb nA
    let gChB := corrB + packCorrScrNC (selLc L) mP
    (∀ idx : Fin (qS * qS), wRoot q L (W.supWC.pI (finProdFinEquiv.symm idx)) = callB + idx.1) ∧
    (∀ a : Fin qS, wRoot q L (W.supWC.rF a) = callB + qS * qS + a.1) ∧
    (∀ b : Fin qS, wRoot q L (W.supWC.cF b) = callB + qS * qS + qS + b.1) ∧
    (∀ idx : Fin (qS * qS), wRoot q L (W.supWC.t1 (finProdFinEquiv.symm idx)) = callB + qS * qS + 2 * qS + idx.1) ∧
    (∀ idx : Fin (qS * qS), wRoot q L (W.supWC.t2 (finProdFinEquiv.symm idx)) = callB + 2 * (qS * qS) + 2 * qS + idx.1) ∧
    (∀ idx : Fin ((nTr * 3) * (w + w)),
      let p := finProdFinEquiv.symm idx
      let cd := finProdFinEquiv.symm p.1
      wRoot q L (W.supWC.yW cd.1 cd.2 p.2) = yWB + idx.1) ∧
    (∀ idx : Fin ((nTr * (qS * qS + (qS + qS))) * (w + w)),
      let p := finProdFinEquiv.symm idx
      let ck := finProdFinEquiv.symm p.1
      wRoot q L (W.supWC.sW ck.1 ((Supply.encFin qS).symm ck.2) p.2) = sWB + idx.1) ∧
    (∀ a : Fin M, wRoot q L (W.indG a) = indGB + a.1) ∧
    (∀ idx : Fin (hEv * w),
      let p := finProdFinEquiv.symm idx
      wRoot q L (W.bankMapC hq (by omega) (by omega) (.portA p.1 p.2)) = sWB + p.1.1 * (w + w) + p.2.1) ∧
    (∀ idx : Fin (hEv * w),
      let p := finProdFinEquiv.symm idx
      wRoot q L (W.bankMapC hq (by omega) (by omega) (.portB p.1 p.2)) = sWB + p.1.1 * (w + w) + w + p.2.1) ∧
    (∀ idx : Fin (hEv * w),
      let p := finProdFinEquiv.symm idx
      wRoot q L (W.bankMapC hq (by omega) (by omega) (.tA p.1 p.2)) = bankB + idx.1) ∧
    (∀ idx : Fin (hEv * w),
      let p := finProdFinEquiv.symm idx
      wRoot q L (W.bankMapC hq (by omega) (by omega) (.tB p.1 p.2)) = bankB + hEv * w + idx.1) ∧
    (∀ idx : Fin (Rb * w),
      let p := finProdFinEquiv.symm idx
      wRoot q L (W.bankMapC hq (by omega) (by omega) (.bL p.1 p.2)) = bankB + 2 * (hEv * w) + idx.1) ∧
    (∀ idx : Fin (Rb * w),
      let p := finProdFinEquiv.symm idx
      wRoot q L (W.bankMapC hq (by omega) (by omega) (.bR p.1 p.2)) = bankB + 2 * (hEv * w) + Rb * w + idx.1) ∧
    (∀ idx : Fin mP,
      wRoot q L (Bank.BatchW.bankReg (W.bankMapC hq (by omega) (by omega)) idx) = bankB + 2 * (hEv * w) + idx.1) ∧
    (∀ g : Fin nA,
      wRoot q L (W.bankMapC hq (by omega) (by omega) (.anc g)) = bankB + 2 * (hEv * w) + mP + g.1) ∧
    (∀ idx : Fin (2 ^ selLc L), wRoot q L (W.corrEC (Prop21.bitsEquivFin (selLc L) idx)) = corrB + idx.1) ∧
    (∀ idx : Fin (2 ^ selLc L * (mP + 1)),
      wRoot q L (W.corrW (Prop21.eOut (selLc L) (mP + 1) idx)) = corrB + 2 ^ selLc L + idx.1) ∧
    (wRoot q L W.corrAcc = corrB + 2 ^ selLc L + 2 ^ selLc L * (mP + 1)) ∧
    (∀ i : Fin mP, wRoot q L (W.corrC i) = corrB + 2 ^ selLc L + 2 ^ selLc L * (mP + 1) + 1 + i.1) ∧
    (wRoot q L W.corrC0 = corrB + 2 ^ selLc L + 2 ^ selLc L * (mP + 1) + 1 + mP) ∧
    (∀ idx : Fin (2 ^ selLr L * 2 ^ (linAt q j + 1 + Prop21.addrExp q H)),
      wRoot q L (W.gChild (Prop21.eIn (selLr L) (linAt q j + 1 + Prop21.addrExp q H) idx)) = gChB + idx.1) ∧
    (wRoot q L W.tmp = gChB + 2 ^ selLr L * 2 ^ (linAt q j + 1 + Prop21.addrExp q H)) := by
  intro H j ly W callB qS nTr w M hEv Rb k nA mP yWB sWB indGB bankB corrB gChB
  have hM := packNodeWiresAt_matches q hq L m hm
  have hscr : ∀ s : PackSupScrC q H (selLr L) (selLc L) (linAt q j + 1),
      wRoot q L (W.scr s) =
        callB + (ePackSupScrC q H (selLr L) (selLc L) (linAt q j + 1) s).1 := fun s => by
    change wRoot q L ((packNodeWiresAt q hq L m hm).callScr
      (ePackCallScrC q H (scrNFn q m) (selLr L) (selLc L) (linAt q j) (.inl s))) = _
    rw [nw_callScr hM, ePackCallScrC_inl_val]
  have hregNL : ∀ r, wRoot q L (W.regNL r) = callB + (eRegNLC qS nTr w r).1 := fun r => by
    rw [PackSupWiresC.regNL, hscr]; rfl
  have hevEH_val : ∀ (e : Fin hEv),
      (Prop21.evEH hq (by omega : 1 ≤ H) (by omega : H ≤ Depth.kk q) e).1.1 * (qS * qS + (qS + qS)) +
        (Supply.encFin qS (Prop21.evEH hq (by omega : 1 ≤ H) (by omega : H ≤ Depth.kk q) e).2).1 = e.1 := fun e => by
    let e' : Fin (Prop21.Htr q j * (qS * qS + (qS + qS))) := e
    have h1 : (Prop21.evEH hq (by omega : 1 ≤ H) (by omega : H ≤ Depth.kk q) e).1.1 = (finProdFinEquiv.symm e').1.1 := rfl
    have h2 : (Supply.encFin qS (Prop21.evEH hq (by omega : 1 ≤ H) (by omega : H ≤ Depth.kk q) e).2).1 =
        (finProdFinEquiv.symm e').2.1 := by
      change (Supply.encFin qS ((Supply.encFin qS).symm (finProdFinEquiv.symm e').2)).1 = _
      rw [Equiv.apply_symm_apply]
    rw [h1, h2]
    exact finProd_div_mod_val e'
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro idx; change wRoot q L (W.regNL (.inl _)) = _; rw [hregNL]
    change callB + (finProdFinEquiv (finProdFinEquiv.symm idx)).1 = _
    rw [Equiv.apply_symm_apply]
  · intro a; change wRoot q L (W.regNL (.inr (.inl a))) = _; rw [hregNL]
    change callB + (qS * qS + a.1) = _; omega
  · intro b; change wRoot q L (W.regNL (.inr (.inr (.inl b)))) = _; rw [hregNL]
    change callB + (qS * qS + (qS + b.1)) = _; omega
  · intro idx; change wRoot q L (W.regNL (.inr (.inr (.inr (.inl _))))) = _; rw [hregNL]
    change callB + (qS * qS + (qS + (qS + (finProdFinEquiv (finProdFinEquiv.symm idx)).1))) = _
    rw [Equiv.apply_symm_apply]; omega
  · intro idx; change wRoot q L (W.regNL (.inr (.inr (.inr (.inr (.inl _)))))) = _; rw [hregNL]
    change callB + (qS * qS + (qS + (qS + (qS * qS + (finProdFinEquiv (finProdFinEquiv.symm idx)).1)))) = _
    rw [Equiv.apply_symm_apply]; omega
  · intro idx
    change wRoot q L (W.regNL (.inr (.inr (.inr (.inr (.inr (.inl _))))))) = _
    rw [hregNL, eRegNLC_yW_val]
    have h1 := finProd_div_mod_val idx
    have h2 := finProd_div_mod_val (finProdFinEquiv.symm idx).1
    have : 3 * (w + w) * (finProdFinEquiv.symm (finProdFinEquiv.symm idx).1).1.1 +
        ((w + w) * (finProdFinEquiv.symm (finProdFinEquiv.symm idx).1).2.1 +
          (finProdFinEquiv.symm idx).2.1) = idx.1 := by nlinarith
    omega
  · intro idx
    change wRoot q L (W.regNL (.inr (.inr (.inr (.inr (.inr (.inr _))))))) = _
    rw [hregNL, eRegNLC_sW_val, Equiv.apply_symm_apply]
    have h1 := finProd_div_mod_val idx
    have h2 := finProd_div_mod_val (finProdFinEquiv.symm idx).1
    have hmul : (qS * qS + (qS + qS)) * (w + w) * (finProdFinEquiv.symm (finProdFinEquiv.symm idx).1).1.1 +
        ((w + w) * (finProdFinEquiv.symm (finProdFinEquiv.symm idx).1).2.1 +
          (finProdFinEquiv.symm idx).2.1) = idx.1 := by nlinarith
    omega
  · intro a; rw [PackSupWiresC.indG, hscr]
    change callB + (regNLNC qS nTr w + a.1) = _; omega
  · intro idx
    change wRoot q L (W.regNL (.inr (.inr (.inr (.inr (.inr (.inr _))))))) = _
    rw [hregNL, eRegNLC_sW_val]
    have he := hevEH_val (finProdFinEquiv.symm idx).1
    have hmul : (qS * qS + (qS + qS)) * (w + w) *
        (Prop21.evEH hq (by omega : 1 ≤ H) (by omega : H ≤ Depth.kk q) (finProdFinEquiv.symm idx).1).1.1 +
      (w + w) * (Supply.encFin qS
        (Prop21.evEH hq (by omega : 1 ≤ H) (by omega : H ≤ Depth.kk q) (finProdFinEquiv.symm idx).1).2).1 =
      (finProdFinEquiv.symm idx).1.1 * (w + w) := by nlinarith
    have hfin : (Fin.castAdd (wLevHC q (m + 1)) (finProdFinEquiv.symm idx).2).1 = (finProdFinEquiv.symm idx).2.1 :=
      Fin.val_castAdd _ _
    dsimp only [sWB, yWB, H, w] at hmul ⊢
    omega
  · intro idx
    change wRoot q L (W.regNL (.inr (.inr (.inr (.inr (.inr (.inr _))))))) = _
    rw [hregNL, eRegNLC_sW_val]
    have he := hevEH_val (finProdFinEquiv.symm idx).1
    have hmul : (qS * qS + (qS + qS)) * (w + w) *
        (Prop21.evEH hq (by omega : 1 ≤ H) (by omega : H ≤ Depth.kk q) (finProdFinEquiv.symm idx).1).1.1 +
      (w + w) * (Supply.encFin qS
        (Prop21.evEH hq (by omega : 1 ≤ H) (by omega : H ≤ Depth.kk q) (finProdFinEquiv.symm idx).1).2).1 =
      (finProdFinEquiv.symm idx).1.1 * (w + w) := by nlinarith
    have hfin : (Fin.natAdd (wLevHC q (m + 1)) (finProdFinEquiv.symm idx).2).1 =
        wLevHC q (m + 1) + (finProdFinEquiv.symm idx).2.1 :=
      Fin.val_natAdd _ _
    dsimp only [sWB, yWB, H, w] at hmul ⊢
    omega
  · intro idx; change wRoot q L (W.bankTA _) = _; rw [PackSupWiresC.bankTA, hscr]
    change callB + (regNLNC qS nTr w + (M + (finProdFinEquiv (finProdFinEquiv.symm idx)).1)) = _
    rw [Equiv.apply_symm_apply]; omega
  · intro idx; change wRoot q L (W.bankTB _) = _; rw [PackSupWiresC.bankTB, hscr]
    change callB + (regNLNC qS nTr w + (M + (hEv * w + (finProdFinEquiv (finProdFinEquiv.symm idx)).1))) = _
    rw [Equiv.apply_symm_apply]; omega
  · intro idx; change wRoot q L (W.bankBL _) = _; rw [PackSupWiresC.bankBL, hscr]
    change callB + (regNLNC qS nTr w + (M + (hEv * w + (hEv * w +
      (finProdFinEquiv (finProdFinEquiv.symm idx)).1)))) = _
    rw [Equiv.apply_symm_apply]; omega
  · intro idx; change wRoot q L (W.bankBR _) = _; rw [PackSupWiresC.bankBR, hscr]
    change callB + (regNLNC qS nTr w + (M + (hEv * w + (hEv * w +
      (Rb * w + (finProdFinEquiv (finProdFinEquiv.symm idx)).1))))) = _
    rw [Equiv.apply_symm_apply]; omega
  · intro idx
    dsimp only [mP] at idx ⊢
    refine Fin.addCases (fun i1 => ?_) (fun i2 => ?_) idx
    · rw [Bank.BatchW.bankReg, Fin.append_left]
      change wRoot q L (W.bankBL (finProdFinEquiv.symm i1)) = _
      rw [PackSupWiresC.bankBL, hscr]
      change callB + (regNLNC qS nTr w + (M + (hEv * w + (hEv * w +
        (finProdFinEquiv (finProdFinEquiv.symm i1)).1)))) = _
      rw [Equiv.apply_symm_apply]; simp only [Fin.val_castAdd]; omega
    · rw [Bank.BatchW.bankReg, Fin.append_right]
      change wRoot q L (W.bankBR (finProdFinEquiv.symm i2)) = _
      rw [PackSupWiresC.bankBR, hscr]
      change callB + (regNLNC qS nTr w + (M + (hEv * w + (hEv * w +
        (Rb * w + (finProdFinEquiv (finProdFinEquiv.symm i2)).1))))) = _
      rw [Equiv.apply_symm_apply]; simp only [Fin.val_natAdd]; omega
  · intro g; change wRoot q L (W.bankAnc g) = _; rw [PackSupWiresC.bankAnc, hscr]
    change callB + (regNLNC qS nTr w + (M + (hEv * w + (hEv * w +
      (Rb * w + (Rb * w + g.1)))))) = _; omega
  · intro idx; rw [PackSupWiresC.corrEC, hscr]
    change callB + (regNLNC qS nTr w + (M + (packBankScrNC q j w Rb nA +
      ((Prop21.bitsEquivFin (selLc L)).symm (Prop21.bitsEquivFin (selLc L) idx)).1))) = _
    rw [Equiv.symm_apply_apply]; omega
  · intro idx; rw [PackSupWiresC.corrW, hscr]
    change callB + (regNLNC qS nTr w + (M + (packBankScrNC q j w Rb nA + (2 ^ selLc L +
      (prodEquivC (Prop21.bitsEquivFin (selLc L)).symm (Equiv.refl _)
        (Prop21.eOut (selLc L) (mP + 1) idx)).1)))) = _
    rw [prodEquivC_val]
    simp only [Prop21.eOut, Equiv.trans_apply, Equiv.prodCongr_apply, Prod.map_fst, Prod.map_snd,
      Equiv.refl_apply, Equiv.symm_apply_apply]
    have hdiv := finProd_div_mod_val idx
    dsimp only [corrB, bankB, indGB]
    linarith
  · rw [PackSupWiresC.corrAcc, hscr]
    change callB + (regNLNC qS nTr w + (M + (packBankScrNC q j w Rb nA +
      (2 ^ selLc L + (2 ^ selLc L * (mP + 1) + 0))))) = _; omega
  · intro i; rw [PackSupWiresC.corrC, hscr]
    change callB + (regNLNC qS nTr w + (M + (packBankScrNC q j w Rb nA +
      (2 ^ selLc L + (2 ^ selLc L * (mP + 1) + (1 + i.1)))))) = _; omega
  · rw [PackSupWiresC.corrC0, hscr]
    change callB + (regNLNC qS nTr w + (M + (packBankScrNC q j w Rb nA +
      (2 ^ selLc L + (2 ^ selLc L * (mP + 1) + (1 + (mP + 0))))))) = _; omega
  · intro idx; rw [PackSupWiresC.gChild, hscr, ePackSupScrC_gChild_val]
    simp only [Equiv.symm_apply_apply]
    dsimp only [gChB, corrB, bankB, indGB, H, j, qS, nTr, w, M, Rb, k, nA, mP]; omega
  · rw [PackSupWiresC.tmp, hscr]
    change callB + (regNLNC qS nTr w + (M + (packBankScrNC q j w Rb nA +
      (packCorrScrNC (selLc L) mP + (2 ^ selLr L * 2 ^ (linAt q j + 1 + Prop21.addrExp q H) + 0))))) = _; omega

/-- Packed `Prop21.addrReg` wire offsets (`addr = p ++ rIntra`). -/
private lemma pack_addrReg_offset (q : ℕ) (hq : 4095 ≤ q) (L m : ℕ) (hm : m < Depth.kk q)
    (τ : Fin (2 ^ Round.hcL q (m + 1))) (d : Fin 3) (i : Fin (Prop21.addrExp q (m + 1))) :
    let H := m + 1
    let j := Depth.kk q - H
    let ly := levLayoutAt q L j
    let W := (packCallWiresOfNodeC (scrNFn q m) (packNodeWiresAt q hq L m hm) τ d).toSupC
    let hc := Round.hcL q H
    let jc := Round.jcL q H
    wRoot q L (Prop21.addrReg q H W.addr i) =
      if i.1 < hc + jc then ly.targDBase + i.1
      else ly.targWBase + 9 + 2 * hc + (i.1 - (hc + jc)) := by
  intro H j ly W hc jc
  have hM := packNodeWiresAt_matches q hq L m hm
  unfold Prop21.addrReg
  by_cases hlt1 : i.1 < hc + jc
  · rw [if_pos hlt1]
    by_cases hlt0 : i.1 < hc
    · have heq : (Prop21.eAddrFin q H).symm i = .inl (.inl ⟨i.1, hlt0⟩) := by
        apply (Prop21.eAddrFin q H).injective; rw [Equiv.apply_symm_apply]; apply Fin.ext; rfl
      rw [heq]; exact nw_col_p_inl hM ⟨i.1, hlt0⟩
    · have hltj : i.1 - hc < jc := by omega
      have heq : (Prop21.eAddrFin q H).symm i = .inl (.inr ⟨i.1 - hc, hltj⟩) := by
        apply (Prop21.eAddrFin q H).injective; rw [Equiv.apply_symm_apply]; apply Fin.ext
        change i.1 = hc + (i.1 - hc); omega
      rw [heq]
      change wRoot q L ((packNodeWiresAt q hq L m hm).colWiresC.qX (Prog.pW (.inr ⟨i.1 - hc, hltj⟩))) = _
      rw [nw_col_pI hM ⟨i.1 - hc, hltj⟩]; dsimp only [H, j, ly, hc, jc] at hlt0 hlt1 ⊢; omega
  · rw [if_neg hlt1]
    have hltj : i.1 - (hc + jc) < jc := by
      have := i.2; unfold Prop21.addrExp at this; dsimp only [H, hc, jc] at hlt1 ⊢; omega
    have heq : (Prop21.eAddrFin q H).symm i = .inr ⟨i.1 - (hc + jc), hltj⟩ := by
      apply (Prop21.eAddrFin q H).injective; rw [Equiv.apply_symm_apply]; apply Fin.ext
      change i.1 = (hc + jc) + (i.1 - (hc + jc)); omega
    rw [heq]
    change wRoot q L ((packNodeWiresAt q hq L m hm).colWiresC.qX (Prog.rI ⟨i.1 - (hc + jc), hltj⟩)) = _
    rw [nw_col_rI hM ⟨i.1 - (hc + jc), hltj⟩]

/-- Router neighbor index formula for `levelRouterC`. -/
private lemma levelRouterC_nbr_val {q j : ℕ} (hq : 4095 ≤ q) (hj : j < Depth.kk q)
    (r : Fin (bankRC q j)) (c : Fin 3) :
    (Bank.posIdx (bankKC q j) ((levelRouterC q hq j hj).nbr r c)).1 =
      if U0_det ≤ Depth.uu q j then r.1 % 2 ^ bankKC q j else r.1 % Prop21.hEv q j := by
  unfold levelRouterC
  dsimp only
  split_ifs
  · simp [BankDet.binPos]
  · simp

/-! ### 5.3: Computable Seed-Table & Slot-Q-Matrix Emitters (from Pass 2 tables) -/

/-- Entry-level equality for `preSeedTableC` / `postSeedTableC` read out of `descTreeVal` + `pathSubIdxVal`. -/
private lemma seedMat_entry_eq {q L j : ℕ} (hq : 4095 ≤ q) (hj : j ≤ Depth.kk q)
    (xs : Bits (Fin L) → Round.FDesc (polyWalshFamC q) (Depth.kk q + 1))
    (xsArr : Val)
    (hxs : xsArr = valOfFinVec (valOfFDesc (Depth.kk q + 1)) (xs ∘ Prop21.bitsEquivFin L))
    (pi : Fin (numPaths q j)) (isPost : Bool)
    (outIdx : Fin (2 ^ selLc L * rSeedC q (Depth.kk q - j)))
    (inIdx : Fin (2 ^ selLr L * 2 ^ (linAt q j + 1))) :
    let h := Depth.kk q - j
    let c := outIdx.1 / rSeedC q h
    let k := outIdx.1 % rSeedC q h
    let r := inIdx.1 / 2 ^ (linAt q j + 1)
    let u' := inIdx.1 % 2 ^ (linAt q j + 1)
    let u := u' / 2
    let adj := decide (u' % 2 = 1)
    let y := r * 2 ^ selLc L + c
    let s := Gen.valGetD (Gen.valGetD (Gen.valGetD (pathSubIdxVal q hq) j) pi.1) u
    let dVal := Gen.valGetD (Gen.valGetD (Gen.valGetD (descTreeVal q L xsArr) j) y) (match s with | .int n => n.toNat | _ => 0)
    let bitIdx := if xor isPost adj then 0 else 1
    let Pj : Bits (Fin (selLr L)) → Bits (Fin (selLc L)) → Bits (Fin (linAt q j)) →
        Round.FDesc (polyWalshFamC q) (h + 1) :=
      fun rB cB uB => castFDesc (by omega) (pathProgAt q hq L xs j hj pi rB cB uB)
    let tbl := if isPost then postSeedTableC hq Pj else preSeedTableC hq Pj
    Gen.valGetD (Gen.valGetD dVal bitIdx) k = valOfZMod2 (Prop21.extMat tbl outIdx inIdx) := by
  intro h c k r u' u adj y s dVal bitIdx Pj tbl
  have hrS_pos : 0 < rSeedC q h := by
    have h1 : 0 < Round.uB q h + Round.bB q h :=
      Nat.pos_of_ne_zero (Round.qW_ne_zero hq (by omega : h < Depth.kk q + 1))
    have h2 : 0 < Round.tW q := by unfold Round.tW; omega
    unfold rSeedC Walsh.seedLen; positivity
  have hcLt : c < 2 ^ selLc L := (Nat.div_lt_iff_lt_mul hrS_pos).2 outIdx.2
  have hkLt : k < rSeedC q h := Nat.mod_lt _ hrS_pos
  have hrLt : r < 2 ^ selLr L := (Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _)).2 inIdx.2
  have hu'Lt : u' < 2 ^ (linAt q j + 1) := Nat.mod_lt _ (Nat.two_pow_pos _)
  have huLt : u < 2 ^ linAt q j := by
    have hp : 2 ^ (linAt q j + 1) = 2 ^ linAt q j * 2 := by rw [pow_succ]
    exact (Nat.div_lt_iff_lt_mul (by omega)).2 (hp ▸ hu'Lt)
  have hyLt : y < 2 ^ L := by
    have hsum : selLr L + selLc L = L := by unfold selLr selLc; omega
    rw [← hsum, pow_add]
    have h1 := Nat.mul_le_mul_right (2 ^ selLc L) hrLt
    rw [Nat.succ_mul] at h1; omega
  have hs_val : s = valOfNat (pathSubIdxAt q hq j hj pi ⟨u, huLt⟩).1 := by
    dsimp only [s]
    unfold pathSubIdxVal pathSubIdxRow
    rw [Gen.valGetD_valOfFinVec _ _ j (by omega)]; dsimp only [_root_.id]
    rw [Gen.valGetD_valOfFinVec _ _ pi.1 pi.2]; dsimp only [_root_.id]
    rw [Gen.valGetD_valOfFinVec _ _ u huLt]; rfl
  have hd_val : dVal = valOfFDesc (h + 1)
      (castFDesc (by omega)
        (subDescAt q hq (xs (Prop21.bitsEquivFin L ⟨y, hyLt⟩)) j hj
          (pathSubIdxAt q hq j hj pi ⟨u, huLt⟩))) := by
    dsimp only [dVal]
    rw [hs_val]
    have hnat : (match valOfNat (pathSubIdxAt q hq j hj pi ⟨u, huLt⟩).1 with
        | .int n => n.toNat | _ => 0) = (pathSubIdxAt q hq j hj pi ⟨u, huLt⟩).1 := by
      simp [valOfNat]
    rw [hnat]
    rw [descTreeVal_eq_allDescsVal q hq L xs xsArr hxs]
    unfold allDescsVal allDescsRow
    rw [Gen.valGetD_valOfFinVec _ _ j (by omega)]; dsimp only [_root_.id]
    rw [Gen.valGetD_valOfFinVec _ _ y hyLt]; dsimp only [_root_.id]
    rw [Gen.valGetD_valOfFinVec _ _ _ (pathSubIdxAt q hq j hj pi ⟨u, huLt⟩).2]
    dsimp only [_root_.id]
    exact (valOfFDesc_cast (by omega) _).symm
  -- Rewrite `eOut` and `eIn` into `(c, k)` and `(r, u')`, then split `u'` into `(u, adj)`.
  have heOut : Prop21.eOut (selLc L) (rSeedC q h) outIdx =
      (Prop21.bitsEquivFin (selLc L) ⟨c, hcLt⟩, ⟨k, hkLt⟩) := by
    simp [Prop21.eOut, finProdFinEquiv_symm_apply, Fin.divNat, Fin.modNat, c, k]
  have heIn : Prop21.eIn (selLr L) (linAt q j + 1) inIdx =
      (Prop21.bitsEquivFin (selLr L) ⟨r, hrLt⟩, Prop21.bitsEquivFin (linAt q j + 1) ⟨u', hu'Lt⟩) := by
    simp [Prop21.eIn, finProdFinEquiv_symm_apply, Fin.divNat, Fin.modNat, r, u']
  have hsnoc : Prop21.bitsEquivFin (linAt q j + 1) ⟨u', hu'Lt⟩ =
      Fin.snoc (Prop21.bitsEquivFin (linAt q j) ⟨u, huLt⟩) adj := by
    have hu_eq : u' = u * 2 + adj.toNat := by
      dsimp only [u, adj]
      rcases Nat.mod_two_eq_zero_or_one u' with h0 | h1
      · simp [h0]; omega
      · simp [h1]; omega
    have hfin : (⟨u', hu'Lt⟩ : Fin (2 ^ (linAt q j + 1))) = ⟨u * 2 + adj.toNat, by rw [← hu_eq]; exact hu'Lt⟩ :=
      Fin.ext hu_eq
    rw [hfin]; exact bitsEquivFin_snoc_val ⟨u, huLt⟩ adj
  have hinit : Fin.init (Prop21.bitsEquivFin (linAt q j + 1) ⟨u', hu'Lt⟩) =
      Prop21.bitsEquivFin (linAt q j) ⟨u, huLt⟩ := by
    rw [hsnoc, Fin.init_snoc]
  have hlast : Prop21.bitsEquivFin (linAt q j + 1) ⟨u', hu'Lt⟩ (Fin.last (linAt q j)) = adj := by
    rw [hsnoc, Fin.snoc_last]
  have hP_eq : Pj (Prop21.bitsEquivFin (selLr L) ⟨r, hrLt⟩)
      (Prop21.bitsEquivFin (selLc L) ⟨c, hcLt⟩)
      (Fin.init (Prop21.bitsEquivFin (linAt q j + 1) ⟨u', hu'Lt⟩)) =
      castFDesc (by omega)
        (subDescAt q hq (xs (Prop21.bitsEquivFin L ⟨y, hyLt⟩)) j hj
          (pathSubIdxAt q hq j hj pi ⟨u, huLt⟩)) := by
    dsimp only [Pj]
    rw [hinit, pathProgAt_eq_subDescAt, Equiv.symm_apply_apply, rootPC_bitsEquivFin]
  -- Evaluate `valGetD (valGetD dVal bitIdx) k` on `valOfFDesc (h + 1) desc`.
  rw [hd_val]
  set desc := castFDesc (by omega : Depth.kk q + 1 - j = h + 1)
    (subDescAt q hq (xs (Prop21.bitsEquivFin L ⟨y, hyLt⟩)) j hj (pathSubIdxAt q hq j hj pi ⟨u, huLt⟩))
  have hk' : k < (polyWalshFamC q).r h := (rSeedC_eq hq h) ▸ hkLt
  have hbv : ∀ b : Bool, valOfBool b = valOfZMod2 (bv b) := by
    intro b; cases b <;> rfl
  simp only [Prop21.extMat, Matrix.of_apply, heOut, heIn]
  cases hpost : isPost <;> cases hadj : adj
  · -- isPost = false, adj = false → preSeedTableC uses desc.1.2 (bitIdx = 1)
    have hbit : bitIdx = 1 := by simp [bitIdx, hpost, hadj]
    rw [hbit]
    change Gen.valGetD (valOfBits desc.1.2) k = _
    rw [Gen.valGetD_valOfBits _ _ hk', hbv]
    dsimp only [tbl]; simp only [hpost, Bool.false_eq_true, ↓reduceIte, preSeedTableC]
    rw [hlast, hadj, hP_eq]; simp
  · -- isPost = false, adj = true → preSeedTableC uses desc.1.1 (bitIdx = 0)
    have hbit : bitIdx = 0 := by simp [bitIdx, hpost, hadj]
    rw [hbit]
    change Gen.valGetD (valOfBits desc.1.1) k = _
    rw [Gen.valGetD_valOfBits _ _ hk', hbv]
    dsimp only [tbl]; simp only [hpost, Bool.false_eq_true, ↓reduceIte, preSeedTableC]
    rw [hlast, hadj, hP_eq]; simp
  · -- isPost = true, adj = false → postSeedTableC uses desc.1.1 (bitIdx = 0)
    have hbit : bitIdx = 0 := by simp [bitIdx, hpost, hadj]
    rw [hbit]
    change Gen.valGetD (valOfBits desc.1.1) k = _
    rw [Gen.valGetD_valOfBits _ _ hk', hbv]
    dsimp only [tbl]; simp only [hpost, ↓reduceIte, postSeedTableC]
    rw [hlast, hadj, hP_eq]; simp
  · -- isPost = true, adj = true → postSeedTableC uses desc.1.2 (bitIdx = 1)
    have hbit : bitIdx = 1 := by simp [bitIdx, hpost, hadj]
    rw [hbit]
    change Gen.valGetD (valOfBits desc.1.2) k = _
    rw [Gen.valGetD_valOfBits _ _ hk', hbv]
    dsimp only [tbl]; simp only [hpost, ↓reduceIte, postSeedTableC]
    rw [hlast, hadj, hP_eq]; simp

/-- Entry-level lookup equality for `lkQC (leafTableC ...)` out of `allMatsVal[0]`. -/
private lemma leafSlotQMat_entry_eq {q L : ℕ} (hq : 4095 ≤ q)
    (xs : Bits (Fin L) → Round.FDesc (polyWalshFamC q) (Depth.kk q + 1))
    (pub : PublicLevelData q)
    (pi : Fin (numPaths q (Depth.kk q)))
    (τ : Fin (2 ^ Round.hcL q 0))
    (idx : Fin (2 ^ (selLr L + selLc L + (linAt q (Depth.kk q) + 1)))) :
    let Lin := linAt q (Depth.kk q)
    let powLin1 := 2 ^ (Lin + 1)
    let y := idx.1 / powLin1
    let u' := idx.1 % powLin1
    let u := u' / 2
    let adj := decide (u' % 2 = 1)
    let tau' := if adj then 2 ^ Round.hcL q 0 - 1 - τ.1 else τ.1
    let s := Gen.valGetD (Gen.valGetD (Gen.valGetD (pathSubIdxVal q hq) (Depth.kk q)) pi.1) u
    let matV := Gen.valGetD
      (Gen.valGetD (Gen.valGetD (Gen.valGetD (allMatsVal q hq L xs pub) 0) y)
        (match s with | .int n => n.toNat | _ => 0))
      (2 * tau')
    matV = valOfZMod2Mat
      (Matrix.reindex (finCongr (wLevHC_one q).symm) (finCongr (wLevHC_one q).symm)
        (leafMatComp hq
          (leafPathProg q hq L xs pi
            (Prop21.labR (Prop21.bitsEquivFin (selLr L + selLc L + (Lin + 1)) idx))
            (Prop21.labC (Prop21.bitsEquivFin (selLr L + selLc L + (Lin + 1)) idx))
            (Fin.init (Prop21.labIn (Prop21.bitsEquivFin (selLr L + selLc L + (Lin + 1)) idx))))
          (Prop21.colAtSlot q 0 τ
            (Prop21.labIn (Prop21.bitsEquivFin (selLr L + selLc L + (Lin + 1)) idx) (Fin.last Lin))))) := by
  intro Lin powLin1 y u' u adj tau' s matV
  have hLsum : selLr L + selLc L = L := by unfold selLr selLc; omega
  have hpow : 2 ^ (selLr L + selLc L + (Lin + 1)) = 2 ^ L * powLin1 := by
    rw [hLsum, pow_add]
  have hyLt : y < 2 ^ L := (Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _)).2 (hpow ▸ idx.2)
  have hu'Lt : u' < powLin1 := Nat.mod_lt _ (Nat.two_pow_pos _)
  have huLt : u < 2 ^ Lin := by
    have hp : powLin1 = 2 ^ Lin * 2 := by dsimp only [powLin1]; rw [pow_succ]
    exact (Nat.div_lt_iff_lt_mul (by omega)).2 (hp ▸ hu'Lt)
  have htau'Lt : tau' < 2 ^ Round.hcL q 0 := by
    dsimp only [tau']; split_ifs <;> omega
  have h2tLt : 2 * tau' < nTrHC q 1 := by
    have hn : nTrHC q 1 = 2 ^ Round.hcL q 0 * 2 := Prop21.nTrH_one_eq_mul_two hq
    omega
  have hs_val : s = valOfNat (pathSubIdxAt q hq (Depth.kk q) le_rfl pi ⟨u, huLt⟩).1 := by
    dsimp only [s]; unfold pathSubIdxVal pathSubIdxRow
    rw [Gen.valGetD_valOfFinVec _ _ (Depth.kk q) (Nat.lt_succ_self _)]; dsimp only [_root_.id]
    rw [Gen.valGetD_valOfFinVec _ _ pi.1 pi.2]; dsimp only [_root_.id]
    rw [Gen.valGetD_valOfFinVec _ _ u huLt]; rfl
  -- Split `idx` into `(r, c, u, adj)` via `bitsEquivFin_append_val` + `bitsEquivFin_snoc_val`.
  set r := y / 2 ^ selLc L
  set c := y % 2 ^ selLc L
  have hrLt : r < 2 ^ selLr L := (Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _)).2 (by rw [← pow_add, hLsum]; exact hyLt)
  have hcLt : c < 2 ^ selLc L := Nat.mod_lt _ (Nat.two_pow_pos _)
  have hrc_eq : r * 2 ^ selLc L + c = y := Nat.div_add_mod' y (2 ^ selLc L)
  have hidx_eq : idx.1 = (r * 2 ^ selLc L + c) * 2 ^ (Lin + 1) + u' := by
    rw [hrc_eq]; exact (Nat.div_add_mod' idx.1 powLin1).symm
  have hbits_full : Prop21.bitsEquivFin (selLr L + selLc L + (Lin + 1)) idx =
      Fin.append (Fin.append (Prop21.bitsEquivFin (selLr L) ⟨r, hrLt⟩) (Prop21.bitsEquivFin (selLc L) ⟨c, hcLt⟩))
        (Prop21.bitsEquivFin (Lin + 1) ⟨u', hu'Lt⟩) := by
    have hrcLt : r * 2 ^ selLc L + c < 2 ^ (selLr L + selLc L) := by rw [hrc_eq, hLsum]; exact hyLt
    have h1 := bitsEquivFin_append_val (a := selLr L + selLc L) (b := Lin + 1)
      ⟨r * 2 ^ selLc L + c, hrcLt⟩ ⟨u', hu'Lt⟩
    have h2 := bitsEquivFin_append_val (a := selLr L) (b := selLc L) ⟨r, hrLt⟩ ⟨c, hcLt⟩
    have hfin : idx = ⟨(r * 2 ^ selLc L + c) * 2 ^ (Lin + 1) + u', by rw [← hidx_eq]; exact idx.2⟩ :=
      Fin.ext hidx_eq
    rw [hfin, h1, h2]
  have hlabR : Prop21.labR (Prop21.bitsEquivFin (selLr L + selLc L + (Lin + 1)) idx) =
      Prop21.bitsEquivFin (selLr L) ⟨r, hrLt⟩ := by
    rw [hbits_full]; funext i; simp [Prop21.labR, Fin.append_left]
  have hlabC : Prop21.labC (Prop21.bitsEquivFin (selLr L + selLc L + (Lin + 1)) idx) =
      Prop21.bitsEquivFin (selLc L) ⟨c, hcLt⟩ := by
    rw [hbits_full]; funext i; simp [Prop21.labC, Fin.append_left, Fin.append_right]
  have hlabIn : Prop21.labIn (Prop21.bitsEquivFin (selLr L + selLc L + (Lin + 1)) idx) =
      Prop21.bitsEquivFin (Lin + 1) ⟨u', hu'Lt⟩ := by
    rw [hbits_full]; funext i; simp [Prop21.labIn, Fin.append_right]
  have hsnoc : Prop21.bitsEquivFin (Lin + 1) ⟨u', hu'Lt⟩ =
      Fin.snoc (Prop21.bitsEquivFin Lin ⟨u, huLt⟩) adj := by
    have hu_eq : u' = u * 2 + adj.toNat := by
      dsimp only [u, adj]
      rcases Nat.mod_two_eq_zero_or_one u' with h0 | h1
      · simp [h0]; omega
      · simp [h1]; omega
    have hfin : (⟨u', hu'Lt⟩ : Fin (2 ^ (Lin + 1))) = ⟨u * 2 + adj.toNat, by rw [← hu_eq]; exact hu'Lt⟩ :=
      Fin.ext hu_eq
    rw [hfin]; exact bitsEquivFin_snoc_val ⟨u, huLt⟩ adj
  have hinit : Fin.init (Prop21.bitsEquivFin (Lin + 1) ⟨u', hu'Lt⟩) = Prop21.bitsEquivFin Lin ⟨u, huLt⟩ := by
    rw [hsnoc, Fin.init_snoc]
  have hlast : Prop21.bitsEquivFin (Lin + 1) ⟨u', hu'Lt⟩ (Fin.last Lin) = adj := by
    rw [hsnoc, Fin.snoc_last]
  have hy_eq : (⟨r * 2 ^ selLc L + c, by rw [hrc_eq]; exact hyLt⟩ : Fin (2 ^ L)) = ⟨y, hyLt⟩ :=
    Fin.ext hrc_eq
  have hP_eq : leafPathProg q hq L xs pi (Prop21.bitsEquivFin (selLr L) ⟨r, hrLt⟩)
      (Prop21.bitsEquivFin (selLc L) ⟨c, hcLt⟩) (Prop21.bitsEquivFin Lin ⟨u, huLt⟩) =
      castFDesc (by omega)
        (subDescAt q hq (xs (Prop21.bitsEquivFin L ⟨y, hyLt⟩)) (Depth.kk q) le_rfl
          (pathSubIdxAt q hq (Depth.kk q) le_rfl pi ⟨u, huLt⟩)) := by
    unfold leafPathProg
    rw [pathProgAt_eq_subDescAt, Equiv.symm_apply_apply, rootPC_bitsEquivFin]
    congr 2; exact congrArg xs (congrArg (Prop21.bitsEquivFin L) hy_eq)
  have heLeaf : (eLeafTrC hq ⟨2 * tau', h2tLt⟩).1 = if adj then τ.rev else τ := by
    apply Fin.ext
    have hdiv : ((eLeafTrC hq ⟨2 * tau', h2tLt⟩).1).1 = (2 * tau') / 2 := rfl
    rw [hdiv, Nat.mul_div_cancel_left _ (by omega : 0 < 2)]
    cases hadj : adj <;> simp [tau', hadj, Fin.val_rev]; omega
  have hcol_eq : Prop21.colAtSlot q 0 (eLeafTrC hq ⟨2 * tau', h2tLt⟩).1 false =
      Prop21.colAtSlot q 0 τ adj := by
    rw [heLeaf]
    unfold Prop21.colAtSlot Node.colAtG
    cases hadj : adj
    · rfl
    · simp only [Bool.false_eq_true, ↓reduceIte]
      congr 1; apply Fin.ext; simp only [Fin.val_cast, Fin.val_rev, Prop21.length_colList_rev]
  dsimp only [matV]
  rw [hs_val]
  have hnat : (match valOfNat (pathSubIdxAt q hq (Depth.kk q) le_rfl pi ⟨u, huLt⟩).1 with
      | .int n => n.toNat | _ => 0) = (pathSubIdxAt q hq (Depth.kk q) le_rfl pi ⟨u, huLt⟩).1 := by
    simp [valOfNat]
  rw [hnat]
  unfold allMatsVal allMatsRow
  rw [Gen.valGetD_valOfFinVec _ _ 0 (Nat.zero_lt_succ _)]; dsimp only [_root_.id]
  rw [Gen.valGetD_valOfFinVec _ _ y hyLt]; dsimp only [_root_.id]
  rw [Gen.valGetD_valOfFinVec _ _ _ (pathSubIdxAt q hq (Depth.kk q) le_rfl pi ⟨u, huLt⟩).2]; dsimp only [_root_.id]
  rw [Gen.valGetD_valOfFinVec _ _ (2 * tau') h2tLt]; dsimp only [_root_.id]
  rw [hlabR, hlabC, hlabIn, hinit, hlast, hP_eq]
  change valOfZMod2Mat (leafLevelMatComp hq _ ⟨2 * tau', h2tLt⟩) = _
  unfold leafLevelMatComp
  rw [hcol_eq]; rfl

/-- Entry-level lookup equality for `packBankMatC ... (packedSlotGC ...)` out of `allMatsVal[m + 1]`. -/
private lemma packSlotQMat_entry_eq {q L m : ℕ} (hq : 4095 ≤ q) (hm : m < Depth.kk q)
    (xs : Bits (Fin L) → Round.FDesc (polyWalshFamC q) (Depth.kk q + 1))
    (pub : PublicLevelData q)
    (pi : Fin (numPaths q (Depth.kk q - (m + 1))))
    (τ : Fin (2 ^ Round.hcL q (m + 1)))
    (idx : Fin (2 ^ (selLr L + selLc L + (linAt q (Depth.kk q - (m + 1)) + 1)))) :
    let H := m + 1
    let j := Depth.kk q - H
    let Lin := linAt q j
    let powLin1 := 2 ^ (Lin + 1)
    let y := idx.1 / powLin1
    let u' := idx.1 % powLin1
    let u := u' / 2
    let adj := decide (u' % 2 = 1)
    let tau' := if adj then 2 ^ Round.hcL q H - 1 - τ.1 else τ.1
    let s := Gen.valGetD (Gen.valGetD (Gen.valGetD (pathSubIdxVal q hq) j) pi.1) u
    let matV := Gen.valGetD
      (Gen.valGetD (Gen.valGetD (Gen.valGetD (allMatsVal q hq L xs pub) (m + 1)) y)
        (match s with | .int n => n.toNat | _ => 0))
      tau'
    let ch := descLevel_upto q hq pub H (by omega) (by omega)
    matV = valOfZMod2Mat
      (packBankMatC q hq pub (by omega) hm
        (packedSlotGC hq hm ch.mat (packPathProg q hq L m hm xs pi) (Prop21.colAtSlot q H τ))
        (Prop21.bitsEquivFin (selLr L + selLc L + (Lin + 1)) idx)) := by
  intro H j Lin powLin1 y u' u adj tau' s matV ch
  have hLsum : selLr L + selLc L = L := by unfold selLr selLc; omega
  have hpow : 2 ^ (selLr L + selLc L + (Lin + 1)) = 2 ^ L * powLin1 := by
    rw [hLsum, pow_add]
  have hyLt : y < 2 ^ L := (Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _)).2 (hpow ▸ idx.2)
  have hu'Lt : u' < powLin1 := Nat.mod_lt _ (Nat.two_pow_pos _)
  have huLt : u < 2 ^ Lin := by
    have hp : powLin1 = 2 ^ Lin * 2 := by dsimp only [powLin1]; rw [pow_succ]
    exact (Nat.div_lt_iff_lt_mul (by omega)).2 (hp ▸ hu'Lt)
  have htau'Lt : tau' < 2 ^ Round.hcL q H := by
    dsimp only [tau', H]; split_ifs <;> omega
  have hnTrEq : nTrHC q (m + 2) = 2 ^ Round.hcL q H := by
    have h1 := Prop21.ePackTr (l := q) (H := H) hq (by omega) hm
    have h2 : Fintype.card (Fin (Prop21.nTrH hq (H + 1))) = Fintype.card (Fin (2 ^ Round.hcL q H)) :=
      Fintype.card_congr h1
    simp only [Fintype.card_fin] at h2
    rw [nTrHC_eq hq (m + 2)]; exact h2
  have htau'Tr : tau' < nTrHC q (m + 2) := hnTrEq.symm ▸ htau'Lt
  have hs_val : s = valOfNat (pathSubIdxAt q hq j (Nat.sub_le _ _) pi ⟨u, huLt⟩).1 := by
    dsimp only [s]; unfold pathSubIdxVal pathSubIdxRow
    rw [Gen.valGetD_valOfFinVec _ _ j (by omega)]; dsimp only [_root_.id]
    rw [Gen.valGetD_valOfFinVec _ _ pi.1 pi.2]; dsimp only [_root_.id]
    rw [Gen.valGetD_valOfFinVec _ _ u huLt]; rfl
  set r := y / 2 ^ selLc L
  set c := y % 2 ^ selLc L
  have hrLt : r < 2 ^ selLr L := (Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _)).2 (by rw [← pow_add, hLsum]; exact hyLt)
  have hcLt : c < 2 ^ selLc L := Nat.mod_lt _ (Nat.two_pow_pos _)
  have hrc_eq : r * 2 ^ selLc L + c = y := Nat.div_add_mod' y (2 ^ selLc L)
  have hidx_eq : idx.1 = (r * 2 ^ selLc L + c) * 2 ^ (Lin + 1) + u' := by
    rw [hrc_eq]; exact (Nat.div_add_mod' idx.1 powLin1).symm
  have hbits_full : Prop21.bitsEquivFin (selLr L + selLc L + (Lin + 1)) idx =
      Fin.append (Fin.append (Prop21.bitsEquivFin (selLr L) ⟨r, hrLt⟩) (Prop21.bitsEquivFin (selLc L) ⟨c, hcLt⟩))
        (Prop21.bitsEquivFin (Lin + 1) ⟨u', hu'Lt⟩) := by
    have hrcLt : r * 2 ^ selLc L + c < 2 ^ (selLr L + selLc L) := by rw [hrc_eq, hLsum]; exact hyLt
    have h1 := bitsEquivFin_append_val (a := selLr L + selLc L) (b := Lin + 1)
      ⟨r * 2 ^ selLc L + c, hrcLt⟩ ⟨u', hu'Lt⟩
    have h2 := bitsEquivFin_append_val (a := selLr L) (b := selLc L) ⟨r, hrLt⟩ ⟨c, hcLt⟩
    have hfin : idx = ⟨(r * 2 ^ selLc L + c) * 2 ^ (Lin + 1) + u', by rw [← hidx_eq]; exact idx.2⟩ :=
      Fin.ext hidx_eq
    rw [hfin, h1, h2]
  have hlabR : Prop21.labR (Prop21.bitsEquivFin (selLr L + selLc L + (Lin + 1)) idx) =
      Prop21.bitsEquivFin (selLr L) ⟨r, hrLt⟩ := by
    rw [hbits_full]; funext i; simp [Prop21.labR, Fin.append_left]
  have hlabC : Prop21.labC (Prop21.bitsEquivFin (selLr L + selLc L + (Lin + 1)) idx) =
      Prop21.bitsEquivFin (selLc L) ⟨c, hcLt⟩ := by
    rw [hbits_full]; funext i; simp [Prop21.labC, Fin.append_left, Fin.append_right]
  have hlabIn : Prop21.labIn (Prop21.bitsEquivFin (selLr L + selLc L + (Lin + 1)) idx) =
      Prop21.bitsEquivFin (Lin + 1) ⟨u', hu'Lt⟩ := by
    rw [hbits_full]; funext i; simp [Prop21.labIn, Fin.append_right]
  have hsnoc : Prop21.bitsEquivFin (Lin + 1) ⟨u', hu'Lt⟩ =
      Fin.snoc (Prop21.bitsEquivFin Lin ⟨u, huLt⟩) adj := by
    have hu_eq : u' = u * 2 + adj.toNat := by
      dsimp only [u, adj]
      rcases Nat.mod_two_eq_zero_or_one u' with h0 | h1
      · simp [h0]; omega
      · simp [h1]; omega
    have hfin : (⟨u', hu'Lt⟩ : Fin (2 ^ (Lin + 1))) = ⟨u * 2 + adj.toNat, by rw [← hu_eq]; exact hu'Lt⟩ :=
      Fin.ext hu_eq
    rw [hfin]; exact bitsEquivFin_snoc_val ⟨u, huLt⟩ adj
  have hinit : Fin.init (Prop21.bitsEquivFin (Lin + 1) ⟨u', hu'Lt⟩) = Prop21.bitsEquivFin Lin ⟨u, huLt⟩ := by
    rw [hsnoc, Fin.init_snoc]
  have hlast : Prop21.bitsEquivFin (Lin + 1) ⟨u', hu'Lt⟩ (Fin.last Lin) = adj := by
    rw [hsnoc, Fin.snoc_last]
  have hy_eq : (⟨r * 2 ^ selLc L + c, by rw [hrc_eq]; exact hyLt⟩ : Fin (2 ^ L)) = ⟨y, hyLt⟩ :=
    Fin.ext hrc_eq
  have hP_eq : packPathProg q hq L m hm xs pi (Prop21.bitsEquivFin (selLr L) ⟨r, hrLt⟩)
      (Prop21.bitsEquivFin (selLc L) ⟨c, hcLt⟩) (Prop21.bitsEquivFin Lin ⟨u, huLt⟩) =
      castFDesc (by omega)
        (subDescAt q hq (xs (Prop21.bitsEquivFin L ⟨y, hyLt⟩)) j (Nat.sub_le _ _)
          (pathSubIdxAt q hq j (Nat.sub_le _ _) pi ⟨u, huLt⟩)) := by
    unfold packPathProg
    rw [pathProgAt_eq_subDescAt, Equiv.symm_apply_apply, rootPC_bitsEquivFin]
    congr 2; exact congrArg xs (congrArg (Prop21.bitsEquivFin L) hy_eq)
  have hePack : Prop21.ePackTr hq (by omega) hm ⟨tau', htau'Tr⟩ =
      if adj then τ.rev else τ := by
    apply Fin.ext
    have hval : (Prop21.ePackTr hq (by omega) hm ⟨tau', htau'Tr⟩).1 = tau' := rfl
    rw [hval]
    cases hadj : adj <;> simp [tau', hadj, Fin.val_rev, H]; omega
  have hcol_eq : Prop21.colAtSlot q H (Prop21.ePackTr hq (by omega) hm ⟨tau', htau'Tr⟩) false =
      Prop21.colAtSlot q H τ adj := by
    rw [hePack]
    unfold Prop21.colAtSlot Node.colAtG
    cases hadj : adj
    · rfl
    · simp only [Bool.false_eq_true, ↓reduceIte]
      congr 1; apply Fin.ext; simp only [Fin.val_cast, Fin.val_rev, Prop21.length_colList_rev]
  dsimp only [matV]
  rw [hs_val]
  have hnat : (match valOfNat (pathSubIdxAt q hq j (Nat.sub_le _ _) pi ⟨u, huLt⟩).1 with
      | .int n => n.toNat | _ => 0) = (pathSubIdxAt q hq j (Nat.sub_le _ _) pi ⟨u, huLt⟩).1 := by
    simp [valOfNat]
  rw [hnat]
  unfold allMatsVal allMatsRow
  rw [Gen.valGetD_valOfFinVec _ _ (m + 1) (by omega)]; dsimp only [_root_.id]
  rw [Gen.valGetD_valOfFinVec _ _ y hyLt]; dsimp only [_root_.id]
  rw [Gen.valGetD_valOfFinVec _ _ _ (pathSubIdxAt q hq j (Nat.sub_le _ _) pi ⟨u, huLt⟩).2]; dsimp only [_root_.id]
  rw [Gen.valGetD_valOfFinVec _ _ tau' htau'Tr]; dsimp only [_root_.id]
  have hle : m + 2 ≤ Depth.kk q + 1 := by omega
  rw [descLevel_upto_succ q hq pub (H := H) (by omega) hle]
  change valOfZMod2Mat (packedParentMatAtC q hq pub (by omega) hm ch.mat _
    (Prop21.colAtSlot q H (Prop21.ePackTr hq (by omega) hm ⟨tau', htau'Tr⟩) false)) = _
  rw [hcol_eq]
  have hrhs : valOfZMod2Mat (packBankMatC q hq pub (by omega) hm
      (packedSlotGC hq hm ch.mat (packPathProg q hq L m hm xs pi) (Prop21.colAtSlot q H τ))
      (Prop21.bitsEquivFin (selLr L + selLc L + (Lin + 1)) idx)) =
    valOfZMod2Mat (packedParentMatAtC q hq pub (by omega) hm ch.mat
      (packPathProg q hq L m hm xs pi
        (Prop21.labR (Prop21.bitsEquivFin (selLr L + selLc L + (Lin + 1)) idx))
        (Prop21.labC (Prop21.bitsEquivFin (selLr L + selLc L + (Lin + 1)) idx))
        (Fin.init (Prop21.labIn (Prop21.bitsEquivFin (selLr L + selLc L + (Lin + 1)) idx))))
      (Prop21.colAtSlot q H τ
        (Prop21.labIn (Prop21.bitsEquivFin (selLr L + selLc L + (Lin + 1)) idx) (Fin.last Lin)))) := by
    rw [← packParentMatC_packedSlotGC]
    unfold packParentMatC
    exact (valOfZMod2Mat_reindex_finCongr (wLevHC_succ (q := q) (H := H) (by omega) hm).symm _).symm
  rw [hrhs, hlabR, hlabC, hlabIn, hinit, hlast, hP_eq]; rfl

private lemma pathSubIdxVal_getValD_eq {q j : ℕ} (hq : 4095 ≤ q) (hj : j ≤ Depth.kk q)
    (pi : Fin (numPaths q j)) (u : ℕ) (hu : u < 2 ^ linAt q j) :
    Gen.valGetD (Gen.valGetD (Gen.valGetD (pathSubIdxVal q hq) j) pi.1) u =
      valOfNat (pathSubIdxAt q hq j hj pi ⟨u, hu⟩).1 := by
  unfold pathSubIdxVal pathSubIdxRow
  rw [Gen.valGetD_valOfFinVec _ _ j (by omega)]; dsimp only [_root_.id]
  rw [Gen.valGetD_valOfFinVec _ _ pi.1 pi.2]; dsimp only [_root_.id]
  rw [Gen.valGetD_valOfFinVec _ _ u hu]; rfl

private lemma pathSubIdxVal_getValD_toNat {q j : ℕ} (hq : 4095 ≤ q) (hj : j ≤ Depth.kk q)
    (pi : Fin (numPaths q j)) (u : ℕ) (hu : u < 2 ^ linAt q j) :
    Gen.valGetD (Gen.valGetD (Gen.valGetD (pathSubIdxVal q hq) j) pi.1) u =
      valOfNat (match Gen.valGetD (Gen.valGetD (Gen.valGetD (pathSubIdxVal q hq) j) pi.1) u with
        | .int n => n.toNat | _ => 0) := by
  rw [pathSubIdxVal_getValD_eq hq hj pi u hu]; simp [valOfNat]

namespace Gen

/-- Emit `valOfZMod2RectMat (Prop21.extMat (pre/postSeedTableC ...))` from `descTreeVal` + `pathSubIdxVal`. -/
private def emitSeedMat {Γ : GenCtx} (P : SelView Γ)
    {xsArr : Γ.X → Val}
    (hxsArr : ∀ x, xsArr x = valOfFinVec (valOfFDesc (Depth.kk (P.q x) + 1))
      (P.xs x ∘ Prop21.bitsEquivFin (P.L x)))
    {j : Γ.X → ℕ} (hj : ∀ x, j x ≤ Depth.kk (P.q x))
    {pi : ∀ x, Fin (numPaths (P.q x) (j x))}
    (isPost : Bool)
    (gJ : Gen Γ (fun x => valOfNat (j x)))
    (gLr : Gen Γ (fun x => valOfNat (selLr (P.L x))))
    (gLc : Gen Γ (fun x => valOfNat (selLc (P.L x))))
    (gLin : Gen Γ (fun x => valOfNat (linAt (P.q x) (j x))))
    (gRSeed : Gen Γ (fun x => valOfNat (rSeedC (P.q x) (Depth.kk (P.q x) - j x))))
    (gPi : Gen Γ (fun x => valOfNat (pi x).1))
    (gAllDescs : Gen Γ (fun x => descTreeVal (P.q x) (P.L x) (xsArr x)))
    (gPathSub : Gen Γ (fun x => pathSubIdxVal (P.q x) (P.hq x)))
    (hPowLr : Small Γ (fun x => 2 ^ selLr (P.L x)))
    (hPowLc : Small Γ (fun x => 2 ^ selLc (P.L x)))
    (hPowLin1 : Small Γ (fun x => 2 ^ (linAt (P.q x) (j x) + 1)))
    (hRSeed : Small Γ (fun x => rSeedC (P.q x) (Depth.kk (P.q x) - j x))) :
    Gen Γ (fun x =>
      let Pj : Bits (Fin (selLr (P.L x))) → Bits (Fin (selLc (P.L x))) →
          Bits (Fin (linAt (P.q x) (j x))) → Round.FDesc (polyWalshFamC (P.q x)) ((Depth.kk (P.q x) - j x) + 1) :=
        fun rB cB uB => castFDesc (by have := hj x; omega)
          (pathProgAt (P.q x) (P.hq x) (P.L x) (P.xs x) (j x) (hj x) (pi x) rB cB uB)
      valOfZMod2RectMat (Prop21.extMat (if isPost then postSeedTableC (P.hq x) Pj else preSeedTableC (P.hq x) Pj))) :=
  have hLr : Small Γ (fun x => selLr (P.L x)) := Small.mono hPowLr (fun _ => le_of_lt Nat.lt_two_pow_self)
  have hLc : Small Γ (fun x => selLc (P.L x)) := Small.mono hPowLc (fun _ => le_of_lt Nat.lt_two_pow_self)
  have hLin1 : Small Γ (fun x => linAt (P.q x) (j x) + 1) := Small.mono hPowLin1 (fun _ => le_of_lt Nat.lt_two_pow_self)
  have hOut : Small Γ (fun x => 2 ^ selLc (P.L x) * rSeedC (P.q x) (Depth.kk (P.q x) - j x)) :=
    Small.mul hPowLc hRSeed
  have hIn : Small Γ (fun x => 2 ^ selLr (P.L x) * 2 ^ (linAt (P.q x) (j x) + 1)) :=
    Small.mul hPowLr hPowLin1
  let gPowLr : Gen Γ (fun x => valOfNat (2 ^ selLr (P.L x))) :=
    congr (shiftLNat (constNat 1) gLr hLr) (fun x => by simp)
  let gPowLc : Gen Γ (fun x => valOfNat (2 ^ selLc (P.L x))) :=
    congr (shiftLNat (constNat 1) gLc hLc) (fun x => by simp)
  let gPowLin1 : Gen Γ (fun x => valOfNat (2 ^ (linAt (P.q x) (j x) + 1))) :=
    congr (shiftLNat (constNat 1) (addNat gLin (constNat 1)) hLin1) (fun x => by simp)
  let gOutN := mulNat gPowLc gRSeed
  let gInN := mulNat gPowLr gPowLin1
  let gDescJ := getValD gAllDescs gJ
  let gSubPi := getValD (getValD gPathSub gJ) gPi
  let cO := finArgCtx Γ (fun x => 2 ^ selLc (P.L x) * rSeedC (P.q x) (Depth.kk (P.q x) - j x)) hOut
  have hIn_cO : Small cO (fun u => 2 ^ selLr (P.L u.x) * 2 ^ (linAt (P.q u.x) (j u.x) + 1)) :=
    small_liftFin hOut hIn
  congr
    (tabulate (fun x => 2 ^ selLc (P.L x) * rSeedC (P.q x) (Depth.kk (P.q x) - j x))
      (fun x outIdx =>
        let Pj : Bits (Fin (selLr (P.L x))) → Bits (Fin (selLc (P.L x))) →
            Bits (Fin (linAt (P.q x) (j x))) → Round.FDesc (polyWalshFamC (P.q x)) ((Depth.kk (P.q x) - j x) + 1) :=
          fun rB cB uB => castFDesc (by have := hj x; omega)
            (pathProgAt (P.q x) (P.hq x) (P.L x) (P.xs x) (j x) (hj x) (pi x) rB cB uB)
        valOfFinVec (fun inIdx =>
          valOfZMod2 (Prop21.extMat (if isPost then postSeedTableC (P.hq x) Pj else preSeedTableC (P.hq x) Pj)
            outIdx inIdx)) _root_.id)
      gOutN hOut
      (let gC := divNat finIdx (liftFin gRSeed)
       let gK := modNat finIdx (liftFin gRSeed)
       let cI := finArgCtx cO (fun u => 2 ^ selLr (P.L u.x) * 2 ^ (linAt (P.q u.x) (j u.x) + 1)) hIn_cO
       congr
         (tabulate (Γ := cO) (fun u => 2 ^ selLr (P.L u.x) * 2 ^ (linAt (P.q u.x) (j u.x) + 1))
           (fun u inIdx =>
             let Pj : Bits (Fin (selLr (P.L u.x))) → Bits (Fin (selLc (P.L u.x))) →
                 Bits (Fin (linAt (P.q u.x) (j u.x))) →
                   Round.FDesc (polyWalshFamC (P.q u.x)) ((Depth.kk (P.q u.x) - j u.x) + 1) :=
               fun rB cB uB => castFDesc (by have := hj u.x; omega)
                 (pathProgAt (P.q u.x) (P.hq u.x) (P.L u.x) (P.xs u.x) (j u.x) (hj u.x) (pi u.x) rB cB uB)
             valOfZMod2 (Prop21.extMat (if isPost then postSeedTableC (P.hq u.x) Pj else preSeedTableC (P.hq u.x) Pj)
               ⟨u.i, u.hi⟩ inIdx))
           (liftFin gInN) hIn_cO
           (let gR := divNat finIdx (liftFin (liftFin gPowLin1))
            let gU' := modNat finIdx (liftFin (liftFin gPowLin1))
            let gU := divNat gU' (constNat 2)
            let gAdj := eqNat (modNat gU' (constNat 2)) (constNat 1)
            let gY := addNat (mulNat gR (liftFin (liftFin gPowLc))) (liftFin gC)
            let gS : Gen cI (fun z =>
                valOfNat (match valGetD (valGetD (valGetD (pathSubIdxVal (P.q z.x.x) (P.hq z.x.x)) (j z.x.x)) (pi z.x.x).1)
                  ((z.i % 2 ^ (linAt (P.q z.x.x) (j z.x.x) + 1)) / 2) with | .int n => n.toNat | _ => 0)) :=
              congr (getValD (liftFin (liftFin gSubPi)) gU) (fun z =>
                pathSubIdxVal_getValD_toNat (P.hq z.x.x) (hj z.x.x) (pi z.x.x) _
                  (by have hlt : z.i % 2 ^ (linAt (P.q z.x.x) (j z.x.x) + 1) < 2 ^ (linAt (P.q z.x.x) (j z.x.x) + 1) :=
                        Nat.mod_lt _ (Nat.two_pow_pos _)
                      rw [pow_succ] at hlt; exact (Nat.div_lt_iff_lt_mul (by omega)).2 hlt))
            let gDVal := getValD (getValD (liftFin (liftFin gDescJ)) gY) gS
            let gBitIdx : Gen cI (fun z =>
                valOfNat (if xor isPost (decide ((z.i % 2 ^ (linAt (P.q z.x.x) (j z.x.x) + 1)) % 2 = 1))
                  then 0 else 1)) :=
              match isPost with
              | true => congr (ite gAdj (constNat 1) (constNat 0))
                  (fun z => by cases decide ((z.i % 2 ^ (linAt (P.q z.x.x) (j z.x.x) + 1)) % 2 = 1) <;> rfl)
              | false => congr (ite gAdj (constNat 0) (constNat 1))
                  (fun z => by cases decide ((z.i % 2 ^ (linAt (P.q z.x.x) (j z.x.x) + 1)) % 2 = 1) <;> rfl)
            congr (getValD (getValD gDVal gBitIdx) (liftFin gK)) (fun z =>
              seedMat_entry_eq (P.hq z.x.x) (hj z.x.x) (P.xs z.x.x) (xsArr z.x.x)
                (hxsArr z.x.x) (pi z.x.x) isPost ⟨z.x.i, z.x.hi⟩ ⟨z.i, z.hi⟩)))
         (fun u => by rw [valOfFinVec_id_left, valOfFinVec_id_eq])))
    (fun x => by
      unfold valOfZMod2RectMat valOfFinVec valOfList
      simp only [List.map_ofFn, Function.comp_def, _root_.id])

/-- Emit `gQMat` for `emitLeafSlotCallDesc` directly by looking up `allMatsVal[0]` + `emitBlockQ`. -/
private def emitLeafSlotQMat {Γ : GenCtx} (P : SelView Γ)
    {pi : ∀ x, Fin (numPaths (P.q x) (Depth.kk (P.q x)))}
    {τ : ∀ x, Fin (2 ^ Round.hcL (P.q x) 0)}
    (gLin : Gen Γ (fun x => valOfNat (linAt (P.q x) (Depth.kk (P.q x)))))
    (gWLeaf : Gen Γ (fun x => valOfNat (CompileV3.wLeafC (P.q x))))
    (gPowHc0 : Gen Γ (fun x => valOfNat (2 ^ Round.hcL (P.q x) 0)))
    (gPi : Gen Γ (fun x => valOfNat (pi x).1))
    (gTau : Gen Γ (fun x => valOfNat (τ x).1))
    (gPathSub : Gen Γ (fun x => pathSubIdxVal (P.q x) (P.hq x)))
    (gAllMats : Gen Γ (fun x => allMatsVal (P.q x) (P.hq x) (P.L x) (P.xs x) (P.pub x)))
    (hPowLin1 : Small Γ (fun x => 2 ^ (linAt (P.q x) (Depth.kk (P.q x)) + 1)))
    (hWLeaf : Small Γ (fun x => CompileV3.wLeafC (P.q x))) :
    Gen Γ (fun x =>
      valOfFinVec (fun idx : Fin (2 ^ (selLr (P.L x) + selLc (P.L x) + (linAt (P.q x) (Depth.kk (P.q x)) + 1))) =>
        valOfZMod2Mat (lkQC (leafTableC (P.hq x) (leafPathProg (P.q x) (P.hq x) (P.L x) (P.xs x) (pi x))
          (Prop21.colAtSlot (P.q x) 0 (τ x)))
          (Prop21.bitsEquivFin (selLr (P.L x) + selLc (P.L x) + (linAt (P.q x) (Depth.kk (P.q x)) + 1)) idx)))
        _root_.id) :=
  have h2L : Small Γ (fun x => 2 ^ P.L x) := P.h2L
  have hL : Small Γ P.L := Small.mono h2L (fun _ => le_of_lt Nat.lt_two_pow_self)
  have hLin1 : Small Γ (fun x => linAt (P.q x) (Depth.kk (P.q x)) + 1) :=
    Small.mono hPowLin1 (fun _ => le_of_lt Nat.lt_two_pow_self)
  have hTot : Small Γ (fun x => 2 ^ (selLr (P.L x) + selLc (P.L x) + (linAt (P.q x) (Depth.kk (P.q x)) + 1))) :=
    Small.mono (Small.mul h2L hPowLin1) (fun x => by
      have hs : selLr (P.L x) + selLc (P.L x) = P.L x := by unfold selLr selLc; omega
      rw [hs, pow_add])
  let gPowL : Gen Γ (fun x => valOfNat (2 ^ P.L x)) :=
    congr (shiftLNat (constNat 1) P.gL hL) (fun x => by simp)
  let gPowLin1 : Gen Γ (fun x => valOfNat (2 ^ (linAt (P.q x) (Depth.kk (P.q x)) + 1))) :=
    congr (shiftLNat (constNat 1) (addNat gLin (constNat 1)) hLin1) (fun x => by simp)
  let gTot : Gen Γ (fun x =>
      valOfNat (2 ^ (selLr (P.L x) + selLc (P.L x) + (linAt (P.q x) (Depth.kk (P.q x)) + 1)))) :=
    congr (mulNat gPowL gPowLin1) (fun x => congrArg valOfNat (by
      have hs : selLr (P.L x) + selLc (P.L x) = P.L x := by unfold selLr selLc; omega
      rw [hs]; simp only [pow_add]))
  let gSubPi := getValD (getValD gPathSub (depthKK P.gQ)) gPi
  let gMats0 := getValD gAllMats (constNat 0)
  let gTauRev := subNat (subNat gPowHc0 (constNat 1)) gTau
  let cIdx := finArgCtx Γ
    (fun x => 2 ^ (selLr (P.L x) + selLc (P.L x) + (linAt (P.q x) (Depth.kk (P.q x)) + 1))) hTot
  congr
    (tabulate (fun x => 2 ^ (selLr (P.L x) + selLc (P.L x) + (linAt (P.q x) (Depth.kk (P.q x)) + 1)))
      (fun x idx =>
        valOfZMod2Mat (lkQC (leafTableC (P.hq x) (leafPathProg (P.q x) (P.hq x) (P.L x) (P.xs x) (pi x))
          (Prop21.colAtSlot (P.q x) 0 (τ x)))
          (Prop21.bitsEquivFin (selLr (P.L x) + selLc (P.L x) + (linAt (P.q x) (Depth.kk (P.q x)) + 1)) idx)))
      gTot hTot
      (let gY := divNat finIdx (liftFin gPowLin1)
       let gU' := modNat finIdx (liftFin gPowLin1)
       let gU := divNat gU' (constNat 2)
       let gAdj := eqNat (modNat gU' (constNat 2)) (constNat 1)
       let gTau' : Gen cIdx (fun u =>
           valOfNat (if decide ((u.i % 2 ^ (linAt (P.q u.x) (Depth.kk (P.q u.x)) + 1)) % 2 = 1)
             then 2 ^ Round.hcL (P.q u.x) 0 - 1 - (τ u.x).1 else (τ u.x).1)) :=
         congr (ite gAdj (liftFin gTauRev) (liftFin gTau)) (fun u => by split_ifs <;> rfl)
       let gS : Gen cIdx (fun u =>
           valOfNat (match valGetD (valGetD (valGetD (pathSubIdxVal (P.q u.x) (P.hq u.x)) (Depth.kk (P.q u.x))) (pi u.x).1)
             ((u.i % 2 ^ (linAt (P.q u.x) (Depth.kk (P.q u.x)) + 1)) / 2) with | .int n => n.toNat | _ => 0)) :=
         congr (getValD (liftFin gSubPi) gU) (fun u =>
           pathSubIdxVal_getValD_toNat (P.hq u.x) le_rfl (pi u.x) _
             (by have hlt : u.i % 2 ^ (linAt (P.q u.x) (Depth.kk (P.q u.x)) + 1) <
                   2 ^ (linAt (P.q u.x) (Depth.kk (P.q u.x)) + 1) := Nat.mod_lt _ (Nat.two_pow_pos _)
                 rw [pow_succ] at hlt; exact (Nat.div_lt_iff_lt_mul (by omega)).2 hlt))
       let gMat : Gen cIdx (fun u =>
           valOfZMod2Mat
             (leafMatComp (P.hq u.x)
               (leafPathProg (P.q u.x) (P.hq u.x) (P.L u.x) (P.xs u.x) (pi u.x)
                 (Prop21.labR (Prop21.bitsEquivFin _ ⟨u.i, u.hi⟩))
                 (Prop21.labC (Prop21.bitsEquivFin _ ⟨u.i, u.hi⟩))
                 (Fin.init (Prop21.labIn (Prop21.bitsEquivFin _ ⟨u.i, u.hi⟩))))
               (Prop21.colAtSlot (P.q u.x) 0 (τ u.x)
                 (Prop21.labIn (Prop21.bitsEquivFin _ ⟨u.i, u.hi⟩) (Fin.last _))))) :=
         congr (getValD (getValD (getValD (liftFin gMats0) gY) gS) (mulNat (constNat 2) gTau')) (fun u => by
           rw [leafSlotQMat_entry_eq (P.hq u.x) (P.xs u.x) (P.pub u.x) (pi u.x) (τ u.x) ⟨u.i, u.hi⟩,
             valOfZMod2Mat_reindex_finCongr (wLevHC_one (P.q u.x)).symm])
       congr (emitBlockQ (liftFin gWLeaf) (small_liftFin hTot hWLeaf) gMat) (fun _ => rfl)))
    (fun x => by rw [valOfFinVec_id_left, valOfFinVec_id_eq])

/-- Emit `gQ` for `emitPackedSupplyAssemble` directly by looking up `allMatsVal[m + 1]` + `emitBlockQ`. -/
private def emitPackSlotQMat {Γ : GenCtx} (P : SelView Γ)
    {m : Γ.X → ℕ} (hm : ∀ x, m x < Depth.kk (P.q x))
    {pi : ∀ x, Fin (numPaths (P.q x) (Depth.kk (P.q x) - (m x + 1)))}
    {τ : ∀ x, Fin (2 ^ Round.hcL (P.q x) (m x + 1))}
    (gM : Gen Γ (fun x => valOfNat (m x)))
    (gJ : Gen Γ (fun x => valOfNat (Depth.kk (P.q x) - (m x + 1))))
    (gLin : Gen Γ (fun x => valOfNat (linAt (P.q x) (Depth.kk (P.q x) - (m x + 1)))))
    (gRbW : Gen Γ (fun x => valOfNat (bankRC (P.q x) (Depth.kk (P.q x) - (m x + 1)) * wLevHC (P.q x) (m x + 1))))
    (gPowHc : Gen Γ (fun x => valOfNat (2 ^ Round.hcL (P.q x) (m x + 1))))
    (gPi : Gen Γ (fun x => valOfNat (pi x).1))
    (gTau : Gen Γ (fun x => valOfNat (τ x).1))
    (gPathSub : Gen Γ (fun x => pathSubIdxVal (P.q x) (P.hq x)))
    (gAllMats : Gen Γ (fun x => allMatsVal (P.q x) (P.hq x) (P.L x) (P.xs x) (P.pub x)))
    (hPowLin1 : Small Γ (fun x => 2 ^ (linAt (P.q x) (Depth.kk (P.q x) - (m x + 1)) + 1)))
    (hRbW : Small Γ (fun x => bankRC (P.q x) (Depth.kk (P.q x) - (m x + 1)) * wLevHC (P.q x) (m x + 1))) :
    Gen Γ (fun x =>
      let H := m x + 1
      let j := Depth.kk (P.q x) - H
      let ch := descLevel_upto (P.q x) (P.hq x) (P.pub x) H (by omega) (by have := hm x; omega)
      valOfFinVec (fun idx : Fin (2 ^ (selLr (P.L x) + selLc (P.L x) + (linAt (P.q x) j + 1))) =>
        valOfZMod2Mat (Parity.blockQ (packBankMatC (P.q x) (P.hq x) (P.pub x) (by omega) (hm x)
          (packedSlotGC (P.hq x) (hm x) ch.mat (packPathProg (P.q x) (P.hq x) (P.L x) (m x) (hm x) (P.xs x) (pi x))
            (Prop21.colAtSlot (P.q x) H (τ x)))
          (Prop21.bitsEquivFin (selLr (P.L x) + selLc (P.L x) + (linAt (P.q x) j + 1)) idx))))
        _root_.id) :=
  have h2L : Small Γ (fun x => 2 ^ P.L x) := P.h2L
  have hL : Small Γ P.L := Small.mono h2L (fun _ => le_of_lt Nat.lt_two_pow_self)
  have hLin1 : Small Γ (fun x => linAt (P.q x) (Depth.kk (P.q x) - (m x + 1)) + 1) :=
    Small.mono hPowLin1 (fun _ => le_of_lt Nat.lt_two_pow_self)
  have hTot : Small Γ (fun x => 2 ^ (selLr (P.L x) + selLc (P.L x) + (linAt (P.q x) (Depth.kk (P.q x) - (m x + 1)) + 1))) :=
    Small.mono (Small.mul h2L hPowLin1) (fun x => by
      have hs : selLr (P.L x) + selLc (P.L x) = P.L x := by unfold selLr selLc; omega
      rw [hs, pow_add])
  let gPowL : Gen Γ (fun x => valOfNat (2 ^ P.L x)) :=
    congr (shiftLNat (constNat 1) P.gL hL) (fun x => by simp)
  let gPowLin1 : Gen Γ (fun x => valOfNat (2 ^ (linAt (P.q x) (Depth.kk (P.q x) - (m x + 1)) + 1))) :=
    congr (shiftLNat (constNat 1) (addNat gLin (constNat 1)) hLin1) (fun x => by simp)
  let gTot : Gen Γ (fun x =>
      valOfNat (2 ^ (selLr (P.L x) + selLc (P.L x) + (linAt (P.q x) (Depth.kk (P.q x) - (m x + 1)) + 1)))) :=
    congr (mulNat gPowL gPowLin1) (fun x => congrArg valOfNat (by
      have hs : selLr (P.L x) + selLc (P.L x) = P.L x := by unfold selLr selLc; omega
      rw [hs]; simp only [pow_add]))
  let gSubPi := getValD (getValD gPathSub gJ) gPi
  let gMatsM1 := getValD gAllMats (addNat gM (constNat 1))
  let gTauRev := subNat (subNat gPowHc (constNat 1)) gTau
  let cIdx := finArgCtx Γ
    (fun x => 2 ^ (selLr (P.L x) + selLc (P.L x) + (linAt (P.q x) (Depth.kk (P.q x) - (m x + 1)) + 1))) hTot
  congr
    (tabulate (fun x => 2 ^ (selLr (P.L x) + selLc (P.L x) + (linAt (P.q x) (Depth.kk (P.q x) - (m x + 1)) + 1)))
      (fun x idx =>
        let H := m x + 1
        let j := Depth.kk (P.q x) - H
        let ch := descLevel_upto (P.q x) (P.hq x) (P.pub x) H (by omega) (by have := hm x; omega)
        valOfZMod2Mat (Parity.blockQ (packBankMatC (P.q x) (P.hq x) (P.pub x) (by omega) (hm x)
          (packedSlotGC (P.hq x) (hm x) ch.mat (packPathProg (P.q x) (P.hq x) (P.L x) (m x) (hm x) (P.xs x) (pi x))
            (Prop21.colAtSlot (P.q x) H (τ x)))
          (Prop21.bitsEquivFin (selLr (P.L x) + selLc (P.L x) + (linAt (P.q x) j + 1)) idx))))
      gTot hTot
      (let gY := divNat finIdx (liftFin gPowLin1)
       let gU' := modNat finIdx (liftFin gPowLin1)
       let gU := divNat gU' (constNat 2)
       let gAdj := eqNat (modNat gU' (constNat 2)) (constNat 1)
       let gTau' : Gen cIdx (fun u =>
           valOfNat (if decide ((u.i % 2 ^ (linAt (P.q u.x) (Depth.kk (P.q u.x) - (m u.x + 1)) + 1)) % 2 = 1)
             then 2 ^ Round.hcL (P.q u.x) (m u.x + 1) - 1 - (τ u.x).1 else (τ u.x).1)) :=
         congr (ite gAdj (liftFin gTauRev) (liftFin gTau)) (fun u => by split_ifs <;> rfl)
       let gS : Gen cIdx (fun u =>
           valOfNat (match valGetD (valGetD (valGetD (pathSubIdxVal (P.q u.x) (P.hq u.x)) (Depth.kk (P.q u.x) - (m u.x + 1))) (pi u.x).1)
             ((u.i % 2 ^ (linAt (P.q u.x) (Depth.kk (P.q u.x) - (m u.x + 1)) + 1)) / 2) with | .int n => n.toNat | _ => 0)) :=
         congr (getValD (liftFin gSubPi) gU) (fun u =>
           pathSubIdxVal_getValD_toNat (P.hq u.x) (Nat.sub_le _ _) (pi u.x) _
             (by have hlt : u.i % 2 ^ (linAt (P.q u.x) (Depth.kk (P.q u.x) - (m u.x + 1)) + 1) <
                   2 ^ (linAt (P.q u.x) (Depth.kk (P.q u.x) - (m u.x + 1)) + 1) := Nat.mod_lt _ (Nat.two_pow_pos _)
                 rw [pow_succ] at hlt; exact (Nat.div_lt_iff_lt_mul (by omega)).2 hlt))
       let gMat : Gen cIdx (fun u =>
           let H := m u.x + 1
           let ch := descLevel_upto (P.q u.x) (P.hq u.x) (P.pub u.x) H (by omega) (by have := hm u.x; omega)
           valOfZMod2Mat (packBankMatC (P.q u.x) (P.hq u.x) (P.pub u.x) (by omega) (hm u.x)
             (packedSlotGC (P.hq u.x) (hm u.x) ch.mat
               (packPathProg (P.q u.x) (P.hq u.x) (P.L u.x) (m u.x) (hm u.x) (P.xs u.x) (pi u.x))
               (Prop21.colAtSlot (P.q u.x) H (τ u.x)))
             (Prop21.bitsEquivFin _ ⟨u.i, u.hi⟩))) :=
         congr (getValD (getValD (getValD (liftFin gMatsM1) gY) gS) gTau') (fun u =>
           packSlotQMat_entry_eq (P.hq u.x) (hm u.x) (P.xs u.x) (P.pub u.x) (pi u.x) (τ u.x) ⟨u.i, u.hi⟩)
       emitBlockQ (liftFin gRbW) (small_liftFin hTot hRbW) gMat))
    (fun x => by rw [valOfFinVec_id_left, valOfFinVec_id_eq])

/-! ### 5.4: Pass 3 Bottom-Up `CircuitDesc` Table (`emitLeafDescArr`, `emitPackedDescStepAux`, `descTable_small`, `emitDescArr`) -/

private def instDecEqRootWireC (q L Lr Lc S : ℕ) : DecidableEq (RootWireC q L Lr Lc S) :=
  inferInstance

private def instFintypeRootWireC (q L Lr Lc S : ℕ) : Fintype (RootWireC q L Lr Lc S) :=
  inferInstance

attribute [local instance 10000] instDecEqRootWireC instFintypeRootWireC

/-- Bundled Pass 0–2 cached tables lifted cleanly across `liftFin`, `liftBind`, `liftScan`. -/
private structure Pass3Env (Γ : GenCtx) where
  V : SelView Γ
  xsArr : Γ.X → Val
  hxsArr : ∀ x, xsArr x =
    valOfFinVec (valOfFDesc (Depth.kk (V.q x) + 1)) (V.xs x ∘ Prop21.bitsEquivFin (V.L x))
  gBankTab : Gen Γ (fun x => allBankInfoVal (V.q x) (V.hq x) (V.pub x))
  gWW4Tab : Gen Γ (fun x =>
    valOfFinVec (fun h : Fin (Depth.kk (V.q x) + 2) =>
      valOfNat (ww4Card (CompileV3.gridExpC (V.q x)) (Round.hcL (V.q x)) (Round.jcL (V.q x)) h.1))
      _root_.id)
  gLinTab : Gen Γ (fun x =>
    valOfFinVec (fun j : Fin (Depth.kk (V.q x) + 1) => valOfNat (linAt (V.q x) j.1)) _root_.id)
  gWLevTab : Gen Γ (fun x =>
    valOfFinVec (fun i : Fin (Depth.kk (V.q x) + 1) => valOfNat (wLevHC (V.q x) (i.1 + 1))) _root_.id)
  gLayoutTab : Gen Γ (fun x =>
    valOfFinVec (fun j : Fin (Depth.kk (V.q x) + 1) =>
      levLayoutVal (levLayoutAt (V.q x) (V.L x) j.1)) _root_.id)
  gPolyTab : Gen Γ (fun x => allPolyWalshVal (V.q x) (V.hq x) (V.L x))
  gDescTab : Gen Γ (fun x => descTreeVal (V.q x) (V.L x) (xsArr x))
  gNumPathsTab : Gen Γ (fun x =>
    valOfFinVec (fun j : Fin (Depth.kk (V.q x) + 1) => valOfNat (numPaths (V.q x) j.1)) _root_.id)
  gPathSubTab : Gen Γ (fun x => pathSubIdxVal (V.q x) (V.hq x))
  gMatsTab : Gen Γ (fun x => allMatsVal (V.q x) (V.hq x) (V.L x) (V.xs x) (V.pub x))

private abbrev Pass3Env.liftFin {Γ : GenCtx} {n : Γ.X → ℕ} {hn : Small Γ n} (E : Pass3Env Γ) :
    Pass3Env (finArgCtx Γ n hn) where
  V := E.V.liftFin (hn := hn)
  xsArr z := E.xsArr z.x
  hxsArr z := E.hxsArr z.x
  gBankTab := Gen.liftFin E.gBankTab
  gWW4Tab := Gen.liftFin E.gWW4Tab
  gLinTab := Gen.liftFin E.gLinTab
  gWLevTab := Gen.liftFin E.gWLevTab
  gLayoutTab := Gen.liftFin E.gLayoutTab
  gPolyTab := Gen.liftFin E.gPolyTab
  gDescTab := Gen.liftFin E.gDescTab
  gNumPathsTab := Gen.liftFin E.gNumPathsTab
  gPathSubTab := Gen.liftFin E.gPathSubTab
  gMatsTab := Gen.liftFin E.gMatsTab

private abbrev Pass3Env.liftBind {Γ : GenCtx} {f₁ : Γ.X → Val} {hf₁ : Small Γ (fun x => (f₁ x).bitLen)}
    (E : Pass3Env Γ) : Pass3Env (bindCtx Γ hf₁) where
  V := E.V.liftBind (hf₁ := hf₁)
  xsArr := E.xsArr
  hxsArr := E.hxsArr
  gBankTab := Gen.liftBind E.gBankTab
  gWW4Tab := Gen.liftBind E.gWW4Tab
  gLinTab := Gen.liftBind E.gLinTab
  gWLevTab := Gen.liftBind E.gWLevTab
  gLayoutTab := Gen.liftBind E.gLayoutTab
  gPolyTab := Gen.liftBind E.gPolyTab
  gDescTab := Gen.liftBind E.gDescTab
  gNumPathsTab := Gen.liftBind E.gNumPathsTab
  gPathSubTab := Gen.liftBind E.gPathSubTab
  gMatsTab := Gen.liftBind E.gMatsTab

private abbrev Pass3Env.liftScan {Γ : GenCtx} {n : Γ.X → ℕ} {s : Γ.X → ℕ → Val}
    {hn : Small Γ n} {hs : ∃ k, ∀ x i, i ≤ n x → (s x i).bitLen ≤ polyBd k (Γ.size x)}
    (E : Pass3Env Γ) : Pass3Env (scanStepCtx Γ n s hn hs) where
  V := E.V.liftScan (hn := hn) (hs := hs)
  xsArr z := E.xsArr z.x
  hxsArr z := E.hxsArr z.x
  gBankTab := Gen.liftScan E.gBankTab
  gWW4Tab := Gen.liftScan E.gWW4Tab
  gLinTab := Gen.liftScan E.gLinTab
  gWLevTab := Gen.liftScan E.gWLevTab
  gLayoutTab := Gen.liftScan E.gLayoutTab
  gPolyTab := Gen.liftScan E.gPolyTab
  gDescTab := Gen.liftScan E.gDescTab
  gNumPathsTab := Gen.liftScan E.gNumPathsTab
  gPathSubTab := Gen.liftScan E.gPathSubTab
  gMatsTab := Gen.liftScan E.gMatsTab

private lemma small_selView_q {Γ : GenCtx} (V : SelView Γ) : Small Γ V.q :=
  Small.mono V.h2Q (fun _ => le_of_lt Nat.lt_two_pow_self)

private lemma small_selView_L {Γ : GenCtx} (V : SelView Γ) : Small Γ V.L :=
  Small.mono V.h2L (fun _ => le_of_lt Nat.lt_two_pow_self)

private lemma small_selView_concWorkC {Γ : GenCtx} (V : SelView Γ) :
    Small Γ (fun x => CompileV3.concWorkC (V.q x)) :=
  Small.of_le_mul 200 V.h2Q (fun x => by
    rw [concWorkC_eq (V.q x)]
    have h : (Round.concWork (V.q x) : ℝ) ≤ 200 * (2 : ℝ) ^ V.q x := Round.concWork_le (V.q x)
    exact_mod_cast h)

private lemma small_selView_twoPowLr {Γ : GenCtx} (V : SelView Γ) :
    Small Γ (fun x => 2 ^ selLr (V.L x)) :=
  Small.mono V.h2L (fun x => Nat.pow_le_pow_right (by omega) (by unfold selLr; omega))

private lemma small_selView_twoPowLc {Γ : GenCtx} (V : SelView Γ) :
    Small Γ (fun x => 2 ^ selLc (V.L x)) :=
  Small.mono V.h2L (fun x => Nat.pow_le_pow_right (by omega) (by unfold selLc; omega))

private lemma small_selView_twoPowLin1 {Γ : GenCtx} (V : SelView Γ)
    {j : Γ.X → ℕ} (hj : ∀ x, j x ≤ Depth.kk (V.q x)) :
    Small Γ (fun x => 2 ^ (linAt (V.q x) (j x) + 1)) := by
  have hq := small_selView_q V
  refine Small.mono (Small.of_le_mul 2 (Small.mul (Small.add hq (Small.const 1)) (Small.pow_const V.h2Q 2)) (fun _ => le_rfl))
    fun x => ?_
  rw [pow_succ']
  exact Nat.mul_le_mul_left 2 (twoPow_linAt_le (V.hq x) (hj x))

private lemma small_selView_twoPowHc {Γ : GenCtx} (V : SelView Γ)
    {h : Γ.X → ℕ} (hh : ∀ x, h x < Depth.kk (V.q x) + 1) :
    Small Γ (fun x => 2 ^ Round.hcL (V.q x) (h x)) :=
  Small.mono V.h2Q (fun x => twoPow_hcL_le_twoPowQ (V.hq x) (hh x))

private lemma small_selView_rSeedC {Γ : GenCtx} (V : SelView Γ)
    {h : Γ.X → ℕ} (hh : ∀ x, h x < Depth.kk (V.q x) + 1) :
    Small Γ (fun x => rSeedC (V.q x) (h x)) :=
  Small.of_le_mul 4096 (Small.pow_const (Small.add (small_selView_q V) (Small.const 1)) 4)
    (fun x => rSeedC_le_c6f (V.hq x) (hh x))

private lemma small_selView_wnCardC {Γ : GenCtx} (V : SelView Γ)
    {h : Γ.X → ℕ} (hh : ∀ x, h x < Depth.kk (V.q x) + 1) :
    Small Γ (fun x => wnCardC (V.q x) (h x)) :=
  Small.mono (Small.add (small_selView_concWorkC V)
    (Small.add (Small.of_le_mul 2 (small_selView_q V) (fun _ => le_rfl)) (Small.const 3)))
    (fun x => wnCardC_le_c6f (V.hq x) (hh x))

private lemma small_selView_numPaths {Γ : GenCtx} (V : SelView Γ)
    {j : Γ.X → ℕ} (hj : ∀ x, j x ≤ Depth.kk (V.q x)) :
    Small Γ (fun x => numPaths (V.q x) (j x)) := by
  refine Small.mono (Small.mul (Small.add (small_selView_q V) (Small.const 1)) (Small.pow_const V.h2Q 2)) fun x => ?_
  have h1 : numPaths (V.q x) (j x) ≤ numPaths (V.q x) (j x) * 2 ^ linAt (V.q x) (j x) :=
    Nat.le_mul_of_pos_right _ (Nat.two_pow_pos _)
  exact h1.trans (numPaths_mul_twoPow_linAt_le (V.hq x) (hj x))

private lemma small_selView_wLeafC {Γ : GenCtx} (V : SelView Γ) :
    Small Γ (fun x => CompileV3.wLeafC (V.q x)) := by
  obtain ⟨Cw, hCw⟩ := wLevHC_le_const_twoPowQ
  exact Small.of_le_mul Cw V.h2Q (fun x => by
    rw [← wLevHC_one (V.q x)]
    exact hCw (V.q x) (V.hq x) 1 (by omega) (by omega))

private lemma small_selView_wLevHC {Γ : GenCtx} (V : SelView Γ)
    {H : Γ.X → ℕ} (hH1 : ∀ x, 1 ≤ H x) (hHk : ∀ x, H x ≤ Depth.kk (V.q x) + 1) :
    Small Γ (fun x => wLevHC (V.q x) (H x)) := by
  obtain ⟨Cw, hCw⟩ := wLevHC_le_const_twoPowQ
  exact Small.of_le_mul Cw V.h2Q (fun x => hCw (V.q x) (V.hq x) (H x) (hH1 x) (hHk x))

private lemma small_selView_bankRC {Γ : GenCtx} (V : SelView Γ)
    {j : Γ.X → ℕ} (hj : ∀ x, j x < Depth.kk (V.q x)) :
    Small Γ (fun x => bankRC (V.q x) (j x)) := by
  obtain ⟨Crb, hCrb⟩ := exists_bankRC_bound
  exact Small.of_le_mul Crb (Small.pow_const V.h2Q 2) (fun x => (hCrb (V.q x) (V.hq x) (j x) (hj x)).1)

private lemma small_selView_twoPowBankKC {Γ : GenCtx} (V : SelView Γ)
    {j : Γ.X → ℕ} (hj : ∀ x, j x < Depth.kk (V.q x)) :
    Small Γ (fun x => 2 ^ bankKC (V.q x) (j x)) := by
  obtain ⟨Crb, hCrb⟩ := exists_bankRC_bound
  refine Small.of_le_mul (detScheduleBanks.C_anc * Crb) (Small.pow_const V.h2Q 2) fun x => ?_
  have h := (hCrb (V.q x) (V.hq x) (j x) (hj x)).2
  calc 2 ^ bankKC (V.q x) (j x) ≤ detScheduleBanks.C_anc * (Crb * (2 ^ V.q x) ^ 2) := h
    _ = detScheduleBanks.C_anc * Crb * (2 ^ V.q x) ^ 2 := by ring

private lemma small_selView_Mgrp {Γ : GenCtx} (V : SelView Γ)
    {j : Γ.X → ℕ} (hj : ∀ x, j x < Depth.kk (V.q x)) :
    Small Γ (fun x => Prop21.Mgrp (V.q x) (j x)) :=
  Small.of_le_mul 4 (Small.pow_const V.h2Q 3) (fun x => mgrp_le_c6f (V.hq x) (hj x))

private lemma small_selView_hEv {Γ : GenCtx} (V : SelView Γ)
    {j : Γ.X → ℕ} (hj : ∀ x, j x < Depth.kk (V.q x)) :
    Small Γ (fun x => Prop21.hEv (V.q x) (j x)) :=
  Small.of_le_mul 4 (Small.pow_const V.h2Q 3) (fun x => hEv_le_c6f (V.hq x) (hj x))

private lemma small_selView_qSz {Γ : GenCtx} (V : SelView Γ)
    {j : Γ.X → ℕ} (hj : ∀ x, j x < Depth.kk (V.q x)) :
    Small Γ (fun x => Prop21.qSz (V.q x) (j x)) := by
  refine Small.mono (small_selView_hEv V hj) fun x => ?_
  have hpos : 0 < Prop21.Htr (V.q x) (j x) :=
    Nat.pos_of_mul_pos_right (Prop21.hEv_pos (V.q x) (j x))
  exact le_trans (by omega : Prop21.qSz (V.q x) (j x) ≤
      Prop21.qSz (V.q x) (j x) * Prop21.qSz (V.q x) (j x) + (Prop21.qSz (V.q x) (j x) + Prop21.qSz (V.q x) (j x)))
    (Nat.le_mul_of_pos_left _ hpos)

private lemma small_selView_nTrHC {Γ : GenCtx} (V : SelView Γ)
    {H : Γ.X → ℕ} (hH1 : ∀ x, 1 ≤ H x) (hHk : ∀ x, H x ≤ Depth.kk (V.q x) + 1) :
    Small Γ (fun x => nTrHC (V.q x) (H x)) :=
  Small.of_le_mul 2 V.h2Q (fun x => nTrHC_le_twoPowQ (V.hq x) (hH1 x) (hHk x))

/-- Extract scalar and `labIn` fields from `levLayoutVal (levLayoutAt q L j)`. -/
private lemma levLayoutVal_getArrD (ly : LevLayout) :
    valGetD (levLayoutVal ly) 0 = valOfNat ly.targWBase ∧
    valGetD (levLayoutVal ly) 1 = valOfNat ly.targDBase ∧
    valGetD (levLayoutVal ly) 2 = valOfNat ly.gInBase ∧
    valGetD (levLayoutVal ly) 3 = valOfNat ly.adj ∧
    valGetD (levLayoutVal ly) 4 = valOfNat ly.en ∧
    valGetD (levLayoutVal ly) 5 = valOfNat ly.resBase ∧
    valGetD (levLayoutVal ly) 6 = valOfNat ly.scrBase ∧
    valGetD (levLayoutVal ly) 7 = valOfList valOfNat ly.labIn := by
  simp [levLayoutVal, valGetD]

private lemma levelBankInfoVal_fields {q j : ℕ} (hq : 4095 ≤ q) (pub : PublicLevelData q) (hj : j < Depth.kk q) :
    valGetD (Gen.levelBankInfoVal q hq pub j hj) 0 = valOfNat (bankRC q j) ∧
    valGetD (Gen.levelBankInfoVal q hq pub j hj) 1 = valOfNat (bankKC q j) ∧
    valGetD (Gen.levelBankInfoVal q hq pub j hj) 3 =
      valOfFinVec (fun a => valOfBits (levelSwLIdxC q hq pub j hj a)) _root_.id ∧
    valGetD (Gen.levelBankInfoVal q hq pub j hj) 4 =
      valOfFinVec (fun a => valOfBits (levelSwRIdxC q hq pub j hj a)) _root_.id ∧
    valGetD (Gen.levelBankInfoVal q hq pub j hj) 5 =
      valOfFinVec (fun a => valOfFinVec (fun r => valOfBits (levelEnLC q hq pub j hj a r)) _root_.id) _root_.id ∧
    valGetD (Gen.levelBankInfoVal q hq pub j hj) 6 =
      valOfFinVec (fun a => valOfFinVec (fun r => valOfBits (levelEnRC q hq pub j hj a r)) _root_.id) _root_.id := by
  simp [Gen.levelBankInfoVal, valGetD]

/-- Shared `emitNodePrePost` driver reading all node wire offsets from `NodeLayoutMatches`. -/
private def emitNodePrePostFromLayout {Γ : GenCtx} (E : Pass3Env Γ)
    {h j Kper wP scrCall : Γ.X → ℕ}
    (hh : ∀ x, h x < Depth.kk (E.V.q x) + 1)
    (hj : ∀ x, j x ≤ Depth.kk (E.V.q x))
    {NW : ∀ x, NodeWiresC (E.V.q x) (h x) (selLr (E.V.L x)) (selLc (E.V.L x))
      (linAt (E.V.q x) (j x)) (Kper x) (wP x) (scrCall x) (SelRWC (E.V.q x) (E.V.L x))}
    (hM : ∀ x, NodeLayoutMatches (E.V.hq x) (hh x) (j x) (NW x) (levLayoutAt (E.V.q x) (E.V.L x) (j x)))
    {P : ∀ x, Bits (Fin (selLr (E.V.L x))) → Bits (Fin (selLc (E.V.L x))) →
      Bits (Fin (linAt (E.V.q x) (j x))) → Round.FDesc (polyWalshFamC (E.V.q x)) (h x + 1)}
    (gH : Gen Γ (fun x => valOfNat (h x)))
    (gJ : Gen Γ (fun x => valOfNat (j x)))
    (gKper : Gen Γ (fun x => valOfNat (Kper x)))
    (gWP : Gen Γ (fun x => valOfNat (wP x)))
    (hKper : Small Γ Kper) (hWP : Small Γ wP)
    (gResFlat : Gen Γ (fun x =>
      valOfFinVec (fun idx : Fin (2 ^ Round.hcL (E.V.q x) (h x) * ((3 * Kper x) * (wP x + wP x))) =>
        let p := finProdFinEquiv.symm idx
        let r := finProdFinEquiv.symm p.2
        valOfNat (wRoot (E.V.q x) (E.V.L x) ((NW x).resFlat p.1 r.1 r.2))) _root_.id))
    (gPoly : Gen Γ (fun x =>
      gateListValOf (wRoot (E.V.q x) (E.V.L x))
        ((polyWalshGatesC (E.V.q x) (E.V.hq x) (h x) (hh x)).map (Gate.map (NW x).walshPhi))))
    (gPreSeed : Gen Γ (fun x => valOfZMod2RectMat (Prop21.extMat (preSeedTableC (E.V.hq x) (P x)))))
    (gPostSeed : Gen Γ (fun x => valOfZMod2RectMat (Prop21.extMat (postSeedTableC (E.V.hq x) (P x))))) :
    Gen Γ (fun x => valOfPair
      (gateListValOf (wRoot (E.V.q x) (E.V.L x))
        (Prop21.gSplitAdj (NW x).gIn (NW x).adj (NW x).gAdj ++
         Prop21.revSwapPend (NW x).adj (NW x).resFlat ++
         Circ.hReg (NW x).sel ++
         Prop21.selSignFlagG (NW x).en (NW x).sel (NW x).flag4
           ((NW x).selAnc 0) ((NW x).selAnc 1) ((NW x).selAnc 2) ++
         preWalshGatesC (E.V.q x) (E.V.hq x) (h x) (hh x) (NW x) (P x) ++
         Prop21.preGradeG (NW x).adj (NW x).en (NW x).grade ((NW x).gradeAnc 0) ((NW x).gradeAnc 1)))
      (gateListValOf (wRoot (E.V.q x) (E.V.L x))
        (Prop21.postGradeG (NW x).adj (NW x).en (NW x).grade ((NW x).gradeAnc 0) ((NW x).gradeAnc 1) ++
         postWalshGatesC (E.V.q x) (E.V.hq x) (h x) (hh x) (NW x) (P x) ++
         Circ.hReg (NW x).sel ++
         (Prop21.gSplitAdj (NW x).gIn (NW x).adj (NW x).gAdj).reverse))) :=
  let gQ := E.V.gQ
  let gLr : Gen Γ (fun x => valOfNat (selLr (E.V.L x))) :=
    congr (divNat (addNat E.V.gL (constNat 1)) (constNat 2)) (fun _ => rfl)
  let gLc : Gen Γ (fun x => valOfNat (selLc (E.V.L x))) :=
    congr (divNat E.V.gL (constNat 2)) (fun _ => rfl)
  let gLin : Gen Γ (fun x => valOfNat (linAt (E.V.q x) (j x))) :=
    congr (getValD E.gLinTab gJ) (fun x => by rw [valGetD_valOfFinVec _ _ (j x) (by have := hj x; omega)]; rfl)
  let gLy : Gen Γ (fun x => levLayoutVal (levLayoutAt (E.V.q x) (E.V.L x) (j x))) :=
    congr (getValD E.gLayoutTab gJ) (fun x => by rw [valGetD_valOfFinVec _ _ (j x) (by have := hj x; omega)]; rfl)
  let gTW : Gen Γ (fun x => valOfNat (levLayoutAt (E.V.q x) (E.V.L x) (j x)).targWBase) :=
    congr (getValD gLy (constNat 0)) (fun x => (levLayoutVal_getArrD _).1)
  let gGInB : Gen Γ (fun x => valOfNat (levLayoutAt (E.V.q x) (E.V.L x) (j x)).gInBase) :=
    congr (getValD gLy (constNat 2)) (fun x => (levLayoutVal_getArrD _).2.2.1)
  let gAdj : Gen Γ (fun x => valOfNat (wRoot (E.V.q x) (E.V.L x) (NW x).adj)) :=
    congr (getValD gLy (constNat 3)) (fun x => ((levLayoutVal_getArrD _).2.2.2.1).trans (congrArg valOfNat (hM x).adj.symm))
  let gEn : Gen Γ (fun x => valOfNat (wRoot (E.V.q x) (E.V.L x) (NW x).en)) :=
    congr (getValD gLy (constNat 4)) (fun x => ((levLayoutVal_getArrD _).2.2.2.2.1).trans (congrArg valOfNat (hM x).en.symm))
  let gScrB : Gen Γ (fun x => valOfNat (levLayoutAt (E.V.q x) (E.V.L x) (j x)).scrBase) :=
    congr (getValD gLy (constNat 6)) (fun x => (levLayoutVal_getArrD _).2.2.2.2.2.2.1)
  have hPowLr := small_selView_twoPowLr E.V
  have hPowLc := small_selView_twoPowLc E.V
  have hPowLin1 := small_selView_twoPowLin1 E.V hj
  have hPowLin : Small Γ (fun x => 2 ^ linAt (E.V.q x) (j x)) :=
    Small.mono hPowLin1 (fun _ => Nat.pow_le_pow_right (by omega) (by omega))
  have hLr : Small Γ (fun x => selLr (E.V.L x)) := Small.mono hPowLr (fun _ => le_of_lt Nat.lt_two_pow_self)
  have hLc : Small Γ (fun x => selLc (E.V.L x)) := Small.mono hPowLc (fun _ => le_of_lt Nat.lt_two_pow_self)
  have hLin1 : Small Γ (fun x => linAt (E.V.q x) (j x) + 1) := Small.mono hPowLin1 (fun _ => le_of_lt Nat.lt_two_pow_self)
  have hLin : Small Γ (fun x => linAt (E.V.q x) (j x)) := Small.mono hPowLin (fun _ => le_of_lt Nat.lt_two_pow_self)
  have hRSeed := small_selView_rSeedC E.V hh
  let gPowLr : Gen Γ (fun x => valOfNat (2 ^ selLr (E.V.L x))) := congr (shiftLNat (constNat 1) gLr hLr) (fun x => by simp)
  let gPowLc : Gen Γ (fun x => valOfNat (2 ^ selLc (E.V.L x))) := congr (shiftLNat (constNat 1) gLc hLc) (fun x => by simp)
  let gPowLin : Gen Γ (fun x => valOfNat (2 ^ linAt (E.V.q x) (j x))) := congr (shiftLNat (constNat 1) gLin hLin) (fun x => by simp)
  let gPowLin1 : Gen Γ (fun x => valOfNat (2 ^ (linAt (E.V.q x) (j x) + 1))) :=
    congr (shiftLNat (constNat 1) (addNat gLin (constNat 1)) hLin1) (fun x => by simp)
  let gRS := genRSeedC gQ gH
  let gTS := genTSeedC gQ gH
  let gHC := roundHcL gQ gH
  let gJC := roundJcL gQ gH
  let gWW4 : Gen Γ (fun x => valOfNat (ww4Card (CompileV3.gridExpC (E.V.q x)) (Round.hcL (E.V.q x)) (Round.jcL (E.V.q x)) (h x))) :=
    congr (getValD E.gWW4Tab gH) (fun x => by rw [valGetD_valOfFinVec _ _ (h x) (by have := hh x; omega)]; rfl)
  let gNW : Gen Γ (fun x => valOfNat (wnCardC (E.V.q x) (h x))) :=
    congr (addNat (constNat 2) (addNat (constNat 1) (addNat (addNat gHC gJC) gWW4))) (fun _ => rfl)
  let gGAdjLen := mulNat gPowLr gPowLin1
  let gSelAncB := addNat gScrB gGAdjLen
  let gWEcB := addNat (addNat (addNat gSelAncB (constNat 7)) gRS) gTS
  let gWWorkB := addNat gWEcB gPowLc
  let gWWorkLen := mulNat gPowLc gRS
  let gGIn := congr (iotaRange gGInB (mulNat gPowLr gPowLin) (Small.mul hPowLr hPowLin)) (fun x => by
    congr 1; funext idx; rw [(hM x).gIn, Equiv.symm_apply_apply])
  let gGAdj := congr (iotaRange gScrB gGAdjLen (Small.mul hPowLr hPowLin1)) (fun x => by
    congr 1; funext idx; rw [nw_gAdj (hM x)])
  let gSel := congr (iotaRange gTW (constNat 4) (Small.const 4)) (fun x => by
    congr 1; funext s; rw [nw_sel (hM x)])
  let gFlag4 := congr (addNat gTW (constNat 4)) (fun x => congrArg valOfNat (nw_flag4 (hM x)).symm)
  let gSelAnc0 := congr gSelAncB (fun x => congrArg valOfNat (by rw [nw_selAnc (hM x)]; omega))
  let gSelAnc1 := congr (addNat gSelAncB (constNat 1)) (fun x => congrArg valOfNat (nw_selAnc (hM x) 1).symm)
  let gSelAnc2 := congr (addNat gSelAncB (constNat 2)) (fun x => congrArg valOfNat (nw_selAnc (hM x) 2).symm)
  let gGrade := congr (addNat (addNat (addNat gTW (constNat 6)) gHC) gNW)
    (fun x => congrArg valOfNat (nw_grade (hM x)).symm)
  let gGradeAnc0 := congr (addNat gSelAncB (constNat 3))
    (fun x => congrArg valOfNat (by rw [nw_gradeAnc (hM x)]; omega))
  let gGradeAnc1 := congr (addNat gSelAncB (constNat 4))
    (fun x => congrArg valOfNat (by rw [nw_gradeAnc (hM x)]; omega))
  let gLabC := congr (iotaRange (addNat (constNat 2) gLr) gLc hLc) (fun x => by
    congr 1; funext i; rw [(hM x).labC])
  let gWEc := congr (iotaRange gWEcB gPowLc hPowLc) (fun x => by
    congr 1; funext idx; rw [nw_wEc (hM x)])
  let gWWork := congr (iotaRange gWWorkB gWWorkLen (Small.mul hPowLc hRSeed)) (fun x => by
    congr 1; funext idx; rw [nw_wWork (hM x)])
  let gWAcc := congr (addNat gWWorkB gWWorkLen)
    (fun x => congrArg valOfNat (nw_wAcc (hM x)).symm)
  let gWSeed := congr (iotaRange (addNat gSelAncB (constNat 7)) gRS hRSeed) (fun x => by
    congr 1; funext i; rw [nw_wSeed (hM x)])
  let gWMode := congr (iotaRange (addNat gSelAncB (constNat 5)) (constNat 2) (Small.const 2)) (fun x => by
    congr 1; funext i; rw [nw_wMode (hM x)])
  emitNodePrePost E.V.hq hh (fun x => wRoot_injective (E.V.q x) (E.V.L x))
    gQ gH gLr gLc gLin gKper gWP (small_selView_twoPowHc E.V hh) hKper hWP
    gGIn gAdj gEn gGAdj gResFlat gSel gFlag4 gSelAnc0 gSelAnc1 gSelAnc2
    gGrade gGradeAnc0 gGradeAnc1 gLabC gWEc gWWork gWAcc gWSeed gWMode
    gPoly gPreSeed gPostSeed

/-- Shared `emitNodeSlotLoop` driver reading all 33 node/time-slot/colour wire offsets from `NodeLayoutMatches`. -/
private def emitNodeSlotLoopFromLayout {Γ : GenCtx} (E : Pass3Env Γ)
    {h j Kper wP scrCall : Γ.X → ℕ}
    (hh : ∀ x, h x < Depth.kk (E.V.q x) + 1)
    (hj : ∀ x, j x ≤ Depth.kk (E.V.q x))
    {NW : ∀ x, NodeWiresC (E.V.q x) (h x) (selLr (E.V.L x)) (selLc (E.V.L x))
      (linAt (E.V.q x) (j x)) (Kper x) (wP x) (scrCall x) (SelRWC (E.V.q x) (E.V.L x))}
    (hM : ∀ x, NodeLayoutMatches (E.V.hq x) (hh x) (j x) (NW x) (levLayoutAt (E.V.q x) (E.V.L x) (j x)))
    {dCall : ∀ x, Fin (2 ^ Round.hcL (E.V.q x) (h x)) → Fin 3 → CircuitDesc (SelRWC (E.V.q x) (E.V.L x))}
    (gH : Gen Γ (fun x => valOfNat (h x)))
    (gJ : Gen Γ (fun x => valOfNat (j x)))
    (gDCall : Gen Γ (fun x =>
      valOfFinVec (fun τ : Fin (2 ^ Round.hcL (E.V.q x) (h x)) =>
        valOfFinVec (fun d : Fin 3 => descValOf (wRoot (E.V.q x) (E.V.L x)) (dCall x τ d)) _root_.id) _root_.id)) :
    Emits Γ (fun x => wRoot (E.V.q x) (E.V.L x)) (fun x =>
      circSeqFinDesc fun τ : Fin (2 ^ Round.hcL (E.V.q x) (h x)) =>
        timeSlotDesc (eWNCompL (E.V.q x) (h x)) (NW x).adj (NW x).en (NW x).tsE
          (Prop21.colAtSlot (E.V.q x) (h x) τ) (NW x).ts (NW x).sig (NW x).tsAnc
          (colourStepDesc (NW x).colWiresC (eWNCompL (E.V.q x) (h x))
            (colPrepWC (NW x).colWiresC (Prop21.colAtSlot (E.V.q x) (h x) τ))
            (colTestWC (NW x).colWiresC (Prop21.colAtSlot (E.V.q x) (h x) τ))
            (colChMdWC (NW x).colWiresC) (dCall x τ))) :=
  let gQ := E.V.gQ
  let gLr : Gen Γ (fun x => valOfNat (selLr (E.V.L x))) :=
    congr (divNat (addNat E.V.gL (constNat 1)) (constNat 2)) (fun _ => rfl)
  let gLc : Gen Γ (fun x => valOfNat (selLc (E.V.L x))) :=
    congr (divNat E.V.gL (constNat 2)) (fun _ => rfl)
  let gLin : Gen Γ (fun x => valOfNat (linAt (E.V.q x) (j x))) :=
    congr (getValD E.gLinTab gJ) (fun x => by rw [valGetD_valOfFinVec _ _ (j x) (by have := hj x; omega)]; rfl)
  let gLy : Gen Γ (fun x => levLayoutVal (levLayoutAt (E.V.q x) (E.V.L x) (j x))) :=
    congr (getValD E.gLayoutTab gJ) (fun x => by rw [valGetD_valOfFinVec _ _ (j x) (by have := hj x; omega)]; rfl)
  let gTW : Gen Γ (fun x => valOfNat (levLayoutAt (E.V.q x) (E.V.L x) (j x)).targWBase) :=
    congr (getValD gLy (constNat 0)) (fun x => (levLayoutVal_getArrD _).1)
  let gTD : Gen Γ (fun x => valOfNat (levLayoutAt (E.V.q x) (E.V.L x) (j x)).targDBase) :=
    congr (getValD gLy (constNat 1)) (fun x => (levLayoutVal_getArrD _).2.1)
  let gAdj : Gen Γ (fun x => valOfNat (wRoot (E.V.q x) (E.V.L x) (NW x).adj)) :=
    congr (getValD gLy (constNat 3)) (fun x => ((levLayoutVal_getArrD _).2.2.2.1).trans (congrArg valOfNat (hM x).adj.symm))
  let gEn : Gen Γ (fun x => valOfNat (wRoot (E.V.q x) (E.V.L x) (NW x).en)) :=
    congr (getValD gLy (constNat 4)) (fun x => ((levLayoutVal_getArrD _).2.2.2.2.1).trans (congrArg valOfNat (hM x).en.symm))
  let gScrB : Gen Γ (fun x => valOfNat (levLayoutAt (E.V.q x) (E.V.L x) (j x)).scrBase) :=
    congr (getValD gLy (constNat 6)) (fun x => (levLayoutVal_getArrD _).2.2.2.2.2.2.1)
  have hPowLr := small_selView_twoPowLr E.V
  have hPowLc := small_selView_twoPowLc E.V
  have hPowLin1 := small_selView_twoPowLin1 E.V hj
  have hLr : Small Γ (fun x => selLr (E.V.L x)) := Small.mono hPowLr (fun _ => le_of_lt Nat.lt_two_pow_self)
  have hLc : Small Γ (fun x => selLc (E.V.L x)) := Small.mono hPowLc (fun _ => le_of_lt Nat.lt_two_pow_self)
  have hLin1 : Small Γ (fun x => linAt (E.V.q x) (j x) + 1) := Small.mono hPowLin1 (fun _ => le_of_lt Nat.lt_two_pow_self)
  have hPowHc := small_selView_twoPowHc E.V hh
  have hHc : Small Γ (fun x => Round.hcL (E.V.q x) (h x)) := Small.mono hPowHc (fun _ => le_of_lt Nat.lt_two_pow_self)
  have hJc : Small Γ (fun x => Round.jcL (E.V.q x) (h x)) :=
    Small.mono (small_selView_q E.V) (fun x => jcL_le_c6f (E.V.q x) (h x))
  have hNW := small_selView_wnCardC E.V hh
  let gPowLr : Gen Γ (fun x => valOfNat (2 ^ selLr (E.V.L x))) := congr (shiftLNat (constNat 1) gLr hLr) (fun x => by simp)
  let gPowLc : Gen Γ (fun x => valOfNat (2 ^ selLc (E.V.L x))) := congr (shiftLNat (constNat 1) gLc hLc) (fun x => by simp)
  let gPowLin1 : Gen Γ (fun x => valOfNat (2 ^ (linAt (E.V.q x) (j x) + 1))) :=
    congr (shiftLNat (constNat 1) (addNat gLin (constNat 1)) hLin1) (fun x => by simp)
  let gRS := genRSeedC gQ gH
  let gTS := genTSeedC gQ gH
  let gHC := roundHcL gQ gH
  let gJC := roundJcL gQ gH
  let gWW4 : Gen Γ (fun x => valOfNat (ww4Card (CompileV3.gridExpC (E.V.q x)) (Round.hcL (E.V.q x)) (Round.jcL (E.V.q x)) (h x))) :=
    congr (getValD E.gWW4Tab gH) (fun x => by rw [valGetD_valOfFinVec _ _ (h x) (by have := hh x; omega)]; rfl)
  let gNW : Gen Γ (fun x => valOfNat (wnCardC (E.V.q x) (h x))) :=
    congr (addNat (constNat 2) (addNat (constNat 1) (addNat (addNat gHC gJC) gWW4))) (fun _ => rfl)
  let gTsEOff : Gen Γ (fun x => valOfNat (nodeTsEOff (E.V.q x) (h x) (selLr (E.V.L x)) (selLc (E.V.L x))
      (linAt (E.V.q x) (j x)) (levLayoutAt (E.V.q x) (E.V.L x) (j x)).scrBase)) :=
    congr (addNat (addNat (addNat (addNat (addNat (addNat (addNat gScrB (mulNat gPowLr gPowLin1))
      (constNat 7)) gRS) gTS) gPowLc) (mulNat gPowLc gRS)) (constNat 1)) (fun _ => rfl)
  let gTsB := addNat gTsEOff (constNat 1)
  let gColB := addNat gTsB (addNat (addNat (constNat 9) gNW) gHC)
  let gTsE := congr gTsEOff (fun x => congrArg valOfNat (nw_tsE (hM x)).symm)
  let gTs := congr (iotaRange (addNat gTW (constNat 5)) (addNat gHC (constNat 1)) (Small.add hHc (Small.const 1)))
    (fun x => by congr 1; funext k; rw [nw_ts (hM x)])
  let gSig := congr (iotaRange (addNat (addNat gTW (constNat 6)) gHC) gNW hNW)
    (fun x => by congr 1; funext i; rw [nw_sig (hM x)])
  let gSigOut := congr gTsB (fun x => congrArg valOfNat (by rw [nw_tsAnc (hM x)]; change _ = _ + 0; omega))
  let gSigA0 := congr (addNat gTsB (constNat 1)) (fun x => congrArg valOfNat (by rw [nw_tsAnc (hM x)]; change _ = _ + (1 + 0); omega))
  let gSigA1 := congr (addNat gTsB (constNat 2)) (fun x => congrArg valOfNat (by rw [nw_tsAnc (hM x)]; change _ = _ + (1 + 1); omega))
  let gSigLad := congr (iotaRange (addNat gTsB (constNat 3)) (addNat gNW (constNat 1)) (Small.add hNW (Small.const 1)))
    (fun x => by congr 1; funext k; congr 1; rw [nw_tsAnc (hM x)]; change _ = _ + (1 + (2 + k.1)); omega)
  let gTailOut := congr (addNat (addNat gTsB (constNat 4)) gNW)
    (fun x => congrArg valOfNat (by rw [nw_tsAnc (hM x)]; change _ = _ + ((1 + (2 + (wnCardC _ _ + 1))) + 0); omega))
  let gTailA0 := congr (addNat (addNat gTsB (constNat 5)) gNW)
    (fun x => congrArg valOfNat (by rw [nw_tsAnc (hM x)]; change _ = _ + ((1 + (2 + (wnCardC _ _ + 1))) + (1 + 0)); omega))
  let gTailA1 := congr (addNat (addNat gTsB (constNat 6)) gNW)
    (fun x => congrArg valOfNat (by rw [nw_tsAnc (hM x)]; change _ = _ + ((1 + (2 + (wnCardC _ _ + 1))) + (1 + 1)); omega))
  let gTailLad := congr (iotaRange (addNat (addNat gTsB (constNat 7)) gNW) (addNat gHC (constNat 1)) (Small.add hHc (Small.const 1)))
    (fun x => by congr 1; funext k; congr 1; rw [nw_tsAnc (hM x)]; change _ = _ + ((1 + (2 + (wnCardC _ _ + 1))) + (1 + (2 + k.1))); omega)
  let gTsTmp := congr (addNat (addNat (addNat gTsB (constNat 8)) gNW) gHC)
    (fun x => congrArg valOfNat (by rw [nw_tsAnc (hM x)]; change _ = _ + ((1 + (2 + (wnCardC _ _ + 1))) + ((1 + (2 + (Round.hcL _ _ + 1))) + 0)); omega))
  let gSel := congr (iotaRange gTW (constNat 4) (Small.const 4)) (fun x => by
    congr 1; funext s; exact congrArg valOfNat (nw_sel (hM x) s).symm)
  let gMd : Gen Γ (fun x => valOfFinVec (fun i : Fin 2 => valOfNat (wRoot (E.V.q x) (E.V.L x) ((NW x).colWiresC.md i))) _root_.id) :=
    congr (arr2 gAdj gEn) (fun x => by
      simp [valOfFinVec, valOfList, List.ofFn_succ, List.ofFn_zero, ColWiresC.md, NodeWiresC.colWiresC])
  let gCoin := congr (iotaRange (addNat (addNat gTW (constNat 6)) gHC) (constNat 2) (Small.const 2))
    (fun x => by congr 1; funext c; rw [nw_col_coin (hM x)])
  let gFlag := congr (addNat (addNat gTW (constNat 8)) gHC) (fun x => congrArg valOfNat (nw_col_flag (hM x)).symm)
  let gG := congr (addNat (addNat (addNat gTW (constNat 6)) gHC) gNW) (fun x => congrArg valOfNat (nw_grade (hM x)).symm)
  let gChAdj := congr (addNat (addNat gColB (constNat 34)) (mulNat (constNat 3) gHC))
    (fun x => congrArg valOfNat (by
      change _ = wRoot _ _ ((NW x).colAnc (.inr (.inr (.inl 0))))
      rw [nw_colAnc (hM x), eColAncDomC_chMd_val]; unfold tsAncNC; omega))
  let gChEn := congr (addNat (addNat gColB (constNat 35)) (mulNat (constNat 3) gHC))
    (fun x => congrArg valOfNat (by
      change _ = wRoot _ _ ((NW x).colAnc (.inr (.inr (.inl 1))))
      rw [nw_colAnc (hM x), eColAncDomC_chMd_val]; unfold tsAncNC; omega))
  let gPG := congr (iotaRange gTD gHC hHc) (fun x => by congr 1; funext i; rw [nw_col_p_inl (hM x)])
  let gRG := congr (iotaRange (addNat (addNat gTW (constNat 9)) gHC) gHC hHc)
    (fun x => by congr 1; funext i; rw [nw_col_r_inl (hM x)])
  let gPI := congr (iotaRange (addNat gTD gHC) gJC hJc) (fun x => by congr 1; funext k; rw [nw_col_pI (hM x)])
  let gRI := congr (iotaRange (addNat (addNat gTW (constNat 9)) (mulNat (constNat 2) gHC)) gJC hJc)
    (fun x => by congr 1; funext k; rw [nw_col_rI (hM x)])
  let gBrOut := congr (iotaRange gColB (constNat 6) (Small.const 6)) (fun x => by
    congr 1; funext o; congr 1; change _ = wRoot _ _ ((NW x).colAnc (.inl (.inl o)))
    rw [nw_colAnc (hM x)]; change _ = _ + o.1; unfold tsAncNC; omega)
  let gBrAnc := congr (iotaRange (addNat gColB (constNat 6)) (constNat 23) (Small.const 23)) (fun x => by
    congr 1; funext a; congr 1; change _ = wRoot _ _ ((NW x).colAnc (.inl (.inr a)))
    rw [nw_colAnc (hM x)]; change _ = _ + (6 + a.1); unfold tsAncNC; omega)
  let gColOut := congr (addNat gColB (constNat 29)) (fun x => congrArg valOfNat (by
    change _ = wRoot _ _ ((NW x).colAnc (.inr (.inl (.inl ()))))
    rw [nw_colAnc (hM x)]; change _ = _ + ((6 + 23) + 0); unfold tsAncNC; omega))
  let gColAnc0 := congr (addNat gColB (constNat 30)) (fun x => congrArg valOfNat (by
    change _ = wRoot _ _ ((NW x).colAnc (.inr (.inl (.inr (.inl 0)))))
    rw [nw_colAnc (hM x)]; change _ = _ + ((6 + 23) + (1 + 0)); unfold tsAncNC; omega))
  let gColAnc1 := congr (addNat gColB (constNat 31)) (fun x => congrArg valOfNat (by
    change _ = wRoot _ _ ((NW x).colAnc (.inr (.inl (.inr (.inl 1)))))
    rw [nw_colAnc (hM x)]; change _ = _ + ((6 + 23) + (1 + 1)); unfold tsAncNC; omega))
  let gColAncWork := congr (iotaRange (addNat gColB (constNat 32)) (addNat (mulNat (constNat 3) gHC) (constNat 2))
      (Small.add (Small.of_le_mul 3 hHc (fun _ => le_rfl)) (Small.const 2))) (fun x => by
    congr 1; funext k; congr 1; change _ = wRoot _ _ ((NW x).colAnc (.inr (.inl (.inr (.inr k)))))
    rw [nw_colAnc (hM x)]; change _ = _ + ((6 + 23) + (1 + (2 + k.1))); unfold tsAncNC; omega)
  let gReflOut := congr (addNat (addNat gColB (constNat 36)) (mulNat (constNat 3) gHC))
    (fun x => congrArg valOfNat (by
      change _ = wRoot _ _ ((NW x).colAnc (.inr (.inr (.inr (.inl ())))))
      rw [nw_colAnc (hM x)]; change _ = _ + ((6 + 23) + ((1 + colAncNC _) + (2 + 0)))
      unfold tsAncNC colAncNC; omega))
  let gReflAnc := congr (iotaRange (addNat (addNat gColB (constNat 37)) (mulNat (constNat 3) gHC)) gNW hNW)
    (fun x => by
      congr 1; funext a; congr 1; change _ = wRoot _ _ ((NW x).colAnc (.inr (.inr (.inr (.inr a)))))
      rw [nw_colAnc (hM x)]; change _ = _ + ((6 + 23) + ((1 + colAncNC _) + (2 + (1 + a.1))))
      unfold tsAncNC colAncNC; omega)
  emitNodeSlotLoop (fun x => wRoot_injective (E.V.q x) (E.V.L x))
    gQ gH hPowHc gAdj gEn gTsE gTs gSig gSigOut gSigA0 gSigA1 gSigLad
    gTailOut gTailA0 gTailA1 gTailLad gTsTmp gSel gMd gCoin gFlag gG
    gChAdj gChEn gPG gRG gPI gRI gBrOut gBrAnc gColOut gColAnc0 gColAnc1
    gColAncWork gReflOut gReflAnc gDCall

/-- Emit `gResFlat` for the height-1 leaf node (`Kper = 2`, `(d, u)` swapped per `leaf_nw_res`). -/
private def emitLeafResFlat {Γ : GenCtx} (E : Pass3Env Γ) :
    Gen Γ (fun x =>
      valOfFinVec (fun idx : Fin (2 ^ Round.hcL (E.V.q x) 0 * ((3 * 2) * (CompileV3.wLeafC (E.V.q x) + CompileV3.wLeafC (E.V.q x)))) =>
        let p := finProdFinEquiv.symm idx
        let r := finProdFinEquiv.symm p.2
        valOfNat (wRoot (E.V.q x) (E.V.L x) ((leafNodeWiresAt (E.V.q x) (E.V.hq x) (E.V.L x)).resFlat p.1 r.1 r.2)))
        _root_.id) :=
  let gQ := E.V.gQ
  let gJ := depthKK gQ
  let gLy : Gen Γ (fun x => levLayoutVal (levLayoutAt (E.V.q x) (E.V.L x) (Depth.kk (E.V.q x)))) :=
    congr (getValD E.gLayoutTab gJ) (fun x => by rw [valGetD_valOfFinVec _ _ _ (Nat.lt_succ_self _)]; rfl)
  let gResB : Gen Γ (fun x => valOfNat (levLayoutAt (E.V.q x) (E.V.L x) (Depth.kk (E.V.q x))).resBase) :=
    congr (getValD gLy (constNat 5)) (fun x => (levLayoutVal_getArrD _).2.2.2.2.2.1)
  let gWL : Gen Γ (fun x => valOfNat (CompileV3.wLeafC (E.V.q x))) :=
    congr (getValD E.gWLevTab (constNat 0)) (fun x => by
      rw [valGetD_valOfFinVec _ _ 0 (Nat.zero_lt_succ _)]; exact congrArg valOfNat (wLevHC_one (E.V.q x)))
  have hPowHc0 := small_selView_twoPowHc E.V (h := fun _ => 0) (fun _ => Nat.zero_lt_succ _)
  have hHc0 : Small Γ (fun x => Round.hcL (E.V.q x) 0) := Small.mono hPowHc0 (fun _ => le_of_lt Nat.lt_two_pow_self)
  have hWL := small_selView_wLeafC E.V
  have hTot : Small Γ (fun x => 2 ^ Round.hcL (E.V.q x) 0 * ((3 * 2) * (CompileV3.wLeafC (E.V.q x) + CompileV3.wLeafC (E.V.q x)))) :=
    Small.mul hPowHc0 (Small.of_le_mul 6 (Small.add hWL hWL) (fun _ => le_rfl))
  let gPowHc0 : Gen Γ (fun x => valOfNat (2 ^ Round.hcL (E.V.q x) 0)) :=
    congr (shiftLNat (constNat 1) (roundHcL gQ (constNat 0)) hHc0) (fun x => by simp)
  let gW2 := addNat gWL gWL
  let gBlock := mulNat (constNat 6) gW2
  let gTot := mulNat gPowHc0 gBlock
  congr
    (tabulate (fun x => 2 ^ Round.hcL (E.V.q x) 0 * ((3 * 2) * (CompileV3.wLeafC (E.V.q x) + CompileV3.wLeafC (E.V.q x))))
      (fun x idx =>
        let p := finProdFinEquiv.symm idx
        let r := finProdFinEquiv.symm p.2
        valOfNat (wRoot (E.V.q x) (E.V.L x) ((leafNodeWiresAt (E.V.q x) (E.V.hq x) (E.V.L x)).resFlat p.1 r.1 r.2)))
      gTot hTot
      (let gTau := divNat finIdx (liftFin gBlock)
       let gRem := modNat finIdx (liftFin gBlock)
       let gK := divNat gRem (liftFin gW2)
       let gBeta := modNat gRem (liftFin gW2)
       let gD := divNat gK (constNat 2)
       let gU := modNat gK (constNat 2)
       let gOff := addNat (mulNat (mulNat (constNat 3) (liftFin gW2)) (addNat (mulNat gTau (constNat 2)) gU))
         (addNat (mulNat (liftFin gW2) gD) gBeta)
       congr (addNat (liftFin gResB) gOff) (fun u => congrArg valOfNat (by
         have hwl_pos : 0 < CompileV3.wLeafC (E.V.q u.x) := by
           rw [← wLevHC_one (E.V.q u.x)]; exact wLevHC_pos (E.V.hq u.x) 1
         set idx : Fin (2 ^ Round.hcL (E.V.q u.x) 0 * ((3 * 2) * (CompileV3.wLeafC (E.V.q u.x) + CompileV3.wLeafC (E.V.q u.x)))) := ⟨u.i, u.hi⟩
         set p := finProdFinEquiv.symm idx
         set r := finProdFinEquiv.symm p.2
         set du := finProdFinEquiv.symm r.1
         change _ = wRoot (E.V.q u.x) (E.V.L u.x)
           ((leafNodeWiresAt (E.V.q u.x) (E.V.hq u.x) (E.V.L u.x)).res p.1 du.1 du.2 r.2)
         rw [leaf_nw_res]
         have hp1 : p.1.1 = u.i / (6 * (CompileV3.wLeafC (E.V.q u.x) + CompileV3.wLeafC (E.V.q u.x))) := rfl
         have hp2 : p.2.1 = u.i % (6 * (CompileV3.wLeafC (E.V.q u.x) + CompileV3.wLeafC (E.V.q u.x))) := rfl
         have hr1 : r.1.1 = p.2.1 / (CompileV3.wLeafC (E.V.q u.x) + CompileV3.wLeafC (E.V.q u.x)) := rfl
         have hr2 : r.2.1 = p.2.1 % (CompileV3.wLeafC (E.V.q u.x) + CompileV3.wLeafC (E.V.q u.x)) := rfl
         have hdu1 : du.1.1 = r.1.1 / 2 := rfl
         have hdu2 : du.2.1 = r.1.1 % 2 := rfl
         rw [hdu2, hdu1, hr2, hr1, hp2, hp1]))))
    (fun x => by rw [valOfFinVec_id_left, valOfFinVec_id_eq])

/-- Helper lemma: `[2, ..., 2+Lr+Lc-1] ++ ly.labIn ++ [ly.adj]` matches `NW.labAdj`. -/
private lemma valOfFinVec_labAdj_eq {q h L j Kper wP scrCall : ℕ}
    {hq : 4095 ≤ q} {hh : h < Depth.kk q + 1}
    {NW : NodeWiresC q h (selLr L) (selLc L) (linAt q j) Kper wP scrCall (SelRWC q L)}
    {ly : LevLayout}
    (M : NodeLayoutMatches hq hh j NW ly) :
    Val.arr ((List.ofFn (fun i : Fin (selLr L + selLc L) => valOfNat (2 + i.1))) ++
        ly.labIn.map valOfNat ++ [valOfNat ly.adj]) =
      valOfFinVec (fun i => valOfNat (wRoot q L (NW.labAdj i))) _root_.id := by
  have hlen := M.hlen
  rw [valOfFinVec_id_eq]
  congr 1; apply List.ext_getElem
  · simp [hlen]; omega
  · intro k hk1 hk2
    simp only [List.length_ofFn] at hk2
    rw [List.getElem_ofFn]
    unfold NodeWiresC.labAdj
    by_cases h2 : k < selLr L + selLc L + linAt q j
    · have hfin : (⟨k, hk2⟩ : Fin (selLr L + selLc L + linAt q j + 1)) = Fin.castSucc ⟨k, h2⟩ := Fin.ext rfl
      rw [hfin, Fin.snoc_castSucc]; unfold NodeWiresC.lab
      by_cases h1 : k < selLr L + selLc L
      · rw [List.getElem_append_left (by simp [hlen]; omega),
          List.getElem_append_left (by simp [h1]), List.getElem_ofFn]
        have hfin1 : (⟨k, h2⟩ : Fin (selLr L + selLc L + linAt q j)) = Fin.castAdd _ ⟨k, h1⟩ := Fin.ext rfl
        rw [hfin1, Fin.append_left]
        by_cases h0 : k < selLr L
        · have hfin0 : (⟨k, h1⟩ : Fin (selLr L + selLc L)) = Fin.castAdd _ ⟨k, h0⟩ := Fin.ext rfl
          rw [hfin0, Fin.append_left, M.labR]; simp
        · have hltc : k - selLr L < selLc L := by omega
          have hfin0 : (⟨k, h1⟩ : Fin (selLr L + selLc L)) = Fin.natAdd _ ⟨k - selLr L, hltc⟩ := Fin.ext (by simp; omega)
          rw [hfin0, Fin.append_right, M.labC]; congr 1; simp; omega
      · rw [List.getElem_append_left (by simp [hlen]; omega),
          List.getElem_append_right (by simp; omega), List.getElem_map]
        have hlti : k - (selLr L + selLc L) < linAt q j := by omega
        have hfin1 : (⟨k, h2⟩ : Fin (selLr L + selLc L + linAt q j)) = Fin.natAdd _ ⟨k - (selLr L + selLc L), hlti⟩ :=
          Fin.ext (by simp; omega)
        rw [hfin1, Fin.append_right, M.labIn]; simp
    · have hk_eq : k = selLr L + selLc L + linAt q j := by omega
      rw [List.getElem_append_right (by simp [hlen]; omega)]
      have hfin : (⟨k, hk2⟩ : Fin (selLr L + selLc L + linAt q j + 1)) = Fin.last _ := Fin.ext (by simp; omega)
      rw [hfin, Fin.snoc_last, M.adj]
      simp [hlen, hk_eq]

/-- Helper lemma: `castFDesc` composition. -/
private lemma castFDesc_trans {q h1 h2 h3 : ℕ} (e1 : h1 = h2) (e2 : h2 = h3)
    (x : Round.FDesc (polyWalshFamC q) h1) :
    castFDesc e2 (castFDesc e1 x) = castFDesc (e1.trans e2) x := by
  subst e1; subst e2; rfl

/-- Helper lemma: cast `preSeedTableC` across `k1 = k2`. -/
private lemma valOfZMod2RectMat_extMat_preSeed_cast {q Lr Lc Lin k1 k2 : ℕ} (hq : 4095 ≤ q) (hk : k1 = k2)
    {P1 : Bits (Fin Lr) → Bits (Fin Lc) → Bits (Fin Lin) → Round.FDesc (polyWalshFamC q) (k1 + 1)}
    {P2 : Bits (Fin Lr) → Bits (Fin Lc) → Bits (Fin Lin) → Round.FDesc (polyWalshFamC q) (k2 + 1)}
    (hP : ∀ r c uB, P1 r c uB = castFDesc (by rw [hk]) (P2 r c uB)) :
    valOfZMod2RectMat (Prop21.extMat (preSeedTableC hq P1)) =
      valOfZMod2RectMat (Prop21.extMat (preSeedTableC hq P2)) := by
  subst hk
  have hEq : P1 = P2 := funext fun r => funext fun c => funext fun uB => hP r c uB
  subst hEq; rfl

/-- Helper lemma: cast `postSeedTableC` across `k1 = k2`. -/
private lemma valOfZMod2RectMat_extMat_postSeed_cast {q Lr Lc Lin k1 k2 : ℕ} (hq : 4095 ≤ q) (hk : k1 = k2)
    {P1 : Bits (Fin Lr) → Bits (Fin Lc) → Bits (Fin Lin) → Round.FDesc (polyWalshFamC q) (k1 + 1)}
    {P2 : Bits (Fin Lr) → Bits (Fin Lc) → Bits (Fin Lin) → Round.FDesc (polyWalshFamC q) (k2 + 1)}
    (hP : ∀ r c uB, P1 r c uB = castFDesc (by rw [hk]) (P2 r c uB)) :
    valOfZMod2RectMat (Prop21.extMat (postSeedTableC hq P1)) =
      valOfZMod2RectMat (Prop21.extMat (postSeedTableC hq P2)) := by
  subst hk
  have hEq : P1 = P2 := funext fun r => funext fun c => funext fun uB => hP r c uB
  subst hEq; rfl

/-- `(packCallWiresOfNodeC ...).toSupC.labX = NW.labAdj`. -/
private lemma packCallWiresOfNodeC_labX_eq {q H : ℕ} {chScrN : ℕ → ℕ → ℕ → ℕ} {Lr Lc Lin : ℕ}
    {ι : Type} (NW : NodeWiresC q H Lr Lc Lin 1 (wLevHC q (H + 1)) (packCallScrNC q H chScrN Lr Lc Lin) ι)
    (τ : Fin (2 ^ Round.hcL q H)) (d : Fin 3) :
    (packCallWiresOfNodeC chScrN NW τ d).toSupC.labX = NW.labAdj := by
  rw [PackCallWiresC.toSupC_labX_eq_snoc]; rfl

/-- `(packCallWiresOfNodeC ... τ d).toSupC.supWC` is independent of `(τ, d)`. -/
private lemma packCallWiresOfNodeC_supWC_eq {q H : ℕ} {chScrN : ℕ → ℕ → ℕ → ℕ} {Lr Lc Lin : ℕ}
    {ι : Type} [Fintype ι] [DecidableEq ι]
    (NW : NodeWiresC q H Lr Lc Lin 1 (wLevHC q (H + 1)) (packCallScrNC q H chScrN Lr Lc Lin) ι)
    (τ : Fin (2 ^ Round.hcL q H)) (d : Fin 3) :
    (packCallWiresOfNodeC chScrN NW 0 0).toSupC.supWC =
      (packCallWiresOfNodeC chScrN NW τ d).toSupC.supWC := by
  have he : (packCallWiresOfNodeC chScrN NW 0 0).toSupC.supWC.e =
      (packCallWiresOfNodeC chScrN NW τ d).toSupC.supWC.e := by
    funext u
    rcases u with i | r
    · revert i; refine Fin.addCases (fun a => ?_) (fun a => ?_)
      · simp only [PackSupWiresC.supWC, Fin.addCases_left, packCallWiresOfNodeC_labX_eq]
      · simp only [PackSupWiresC.supWC, Fin.addCases_right]; rfl
    · rfl
  cases h1 : (packCallWiresOfNodeC chScrN NW 0 0).toSupC.supWC
  cases h2 : (packCallWiresOfNodeC chScrN NW τ d).toSupC.supWC
  rw [h1, h2] at he; subst he; rfl

/-- `(packCallWiresOfNodeC ... τ d).toSupC.bankMapC` is independent of `(τ, d)`. -/
private lemma packCallWiresOfNodeC_bankMapC_eq {q H : ℕ} (hq : 4095 ≤ q) (hH1 : 1 ≤ H)
    (hH : H ≤ Depth.kk q) {chScrN : ℕ → ℕ → ℕ → ℕ} {Lr Lc Lin : ℕ} {ι : Type}
    (NW : NodeWiresC q H Lr Lc Lin 1 (wLevHC q (H + 1)) (packCallScrNC q H chScrN Lr Lc Lin) ι)
    (τ : Fin (2 ^ Round.hcL q H)) (d : Fin 3) :
    (packCallWiresOfNodeC chScrN NW 0 0).toSupC.bankMapC hq hH1 hH =
      (packCallWiresOfNodeC chScrN NW τ d).toSupC.bankMapC hq hH1 hH := by
  funext b; cases b <;> rfl

/-- Emit ONE leaf slot-call `CircuitDesc` for fixed `(pi, τ, d)` given precomputed `gQMat`. -/
private def emitLeafCallOne {Γ : GenCtx} (E : Pass3Env Γ)
    {pi : ∀ x, Fin (numPaths (E.V.q x) (Depth.kk (E.V.q x)))}
    {τ : ∀ x, Fin (2 ^ Round.hcL (E.V.q x) 0)}
    {d : ∀ x, Fin 3}
    (gTau : Gen Γ (fun x => valOfNat (τ x).1))
    (gD : Gen Γ (fun x => valOfNat (d x).1))
    (gQMat : Gen Γ (fun x =>
      valOfFinVec (fun idx : Fin (2 ^ (selLr (E.V.L x) + selLc (E.V.L x) + (linAt (E.V.q x) (Depth.kk (E.V.q x)) + 1))) =>
        valOfZMod2Mat (lkQC (leafTableC (E.V.hq x) (leafPathProg (E.V.q x) (E.V.hq x) (E.V.L x) (E.V.xs x) (pi x))
          (Prop21.colAtSlot (E.V.q x) 0 (τ x))) (Prop21.bitsEquivFin _ idx))) _root_.id)) :
    Gen Γ (fun x =>
      descValOf (wRoot (E.V.q x) (E.V.L x))
        ((leafCallWiresOfNodeC (E.V.hq x) (leafNodeWiresAt (E.V.q x) (E.V.hq x) (E.V.L x))
          (τ x) (d x)).leafSlotCallDesc
          (leafPathProg (E.V.q x) (E.V.hq x) (E.V.L x) (E.V.xs x) (pi x))
          (Prop21.colAtSlot (E.V.q x) 0 (τ x)))) :=
  let gQ := E.V.gQ
  let gLr : Gen Γ (fun x => valOfNat (selLr (E.V.L x))) :=
    congr (divNat (addNat E.V.gL (constNat 1)) (constNat 2)) (fun _ => rfl)
  let gLc : Gen Γ (fun x => valOfNat (selLc (E.V.L x))) :=
    congr (divNat E.V.gL (constNat 2)) (fun _ => rfl)
  let gJ := depthKK gQ
  let gLin : Gen Γ (fun x => valOfNat (linAt (E.V.q x) (Depth.kk (E.V.q x)))) :=
    congr (getValD E.gLinTab gJ) (fun x => by rw [valGetD_valOfFinVec _ _ _ (Nat.lt_succ_self _)]; rfl)
  let gWL : Gen Γ (fun x => valOfNat (CompileV3.wLeafC (E.V.q x))) :=
    congr (getValD E.gWLevTab (constNat 0)) (fun x => by
      rw [valGetD_valOfFinVec _ _ 0 (Nat.zero_lt_succ _)]; exact congrArg valOfNat (wLevHC_one (E.V.q x)))
  let gLy : Gen Γ (fun x => levLayoutVal (levLayoutAt (E.V.q x) (E.V.L x) (Depth.kk (E.V.q x)))) :=
    congr (getValD E.gLayoutTab gJ) (fun x => by rw [valGetD_valOfFinVec _ _ _ (Nat.lt_succ_self _)]; rfl)
  let gTW := congr (getValD gLy (constNat 0)) (fun x => (levLayoutVal_getArrD _).1)
  let gTD := congr (getValD gLy (constNat 1)) (fun x => (levLayoutVal_getArrD _).2.1)
  let gAdj := congr (getValD gLy (constNat 3)) (fun x => (levLayoutVal_getArrD _).2.2.2.1)
  let gResB := congr (getValD gLy (constNat 5)) (fun x => (levLayoutVal_getArrD _).2.2.2.2.2.1)
  let gScrB := congr (getValD gLy (constNat 6)) (fun x => (levLayoutVal_getArrD _).2.2.2.2.2.2.1)
  let gLabIn := congr (getValD gLy (constNat 7)) (fun x => (levLayoutVal_getArrD _).2.2.2.2.2.2.2)
  have hq := small_selView_q E.V
  have hPowLr := small_selView_twoPowLr E.V
  have hPowLc := small_selView_twoPowLc E.V
  have hPowLin1 := small_selView_twoPowLin1 E.V (j := fun x => Depth.kk (E.V.q x)) (fun _ => le_rfl)
  have hLr : Small Γ (fun x => selLr (E.V.L x)) := Small.mono hPowLr (fun _ => le_of_lt Nat.lt_two_pow_self)
  have hLc : Small Γ (fun x => selLc (E.V.L x)) := Small.mono hPowLc (fun _ => le_of_lt Nat.lt_two_pow_self)
  have hLin1 : Small Γ (fun x => linAt (E.V.q x) (Depth.kk (E.V.q x)) + 1) :=
    Small.mono hPowLin1 (fun _ => le_of_lt Nat.lt_two_pow_self)
  have hLin : Small Γ (fun x => linAt (E.V.q x) (Depth.kk (E.V.q x))) := Small.mono hLin1 (fun _ => by omega)
  have hHc0 : Small Γ (fun x => Round.hcL (E.V.q x) 0) :=
    Small.mono (Small.add hq (Small.const 9)) (fun x => hcL_le_c6f (E.V.q x) 0)
  have hJc0 : Small Γ (fun x => Round.jcL (E.V.q x) 0) :=
    Small.mono hq (fun x => jcL_le_c6f (E.V.q x) 0)
  have hWL := small_selView_wLeafC E.V
  have hBexp : Small Γ (fun x => Depth.bexp (E.V.q x)) := by
    refine Small.of_le_mul 2 (Small.pow_const (Small.add hq (Small.const 1)) 5) fun x => ?_
    exact le_trans (le_of_lt Nat.lt_two_pow_self) (Depth.pow_bexp_le (E.V.q x))
  have hKL : Small Γ (fun x => Round.KL (E.V.q x)) := by
    refine Small.of_le_mul 84 (Small.pow_const (Small.add hq (Small.const 1)) 10) fun x => ?_
    have hp := Depth.pow_bexp_le (E.V.q x)
    unfold Round.KL
    calc 21 * (2 ^ Depth.bexp (E.V.q x)) ^ 2
        ≤ 21 * (2 * (E.V.q x + 1) ^ 5) ^ 2 := Nat.mul_le_mul_left 21 (Nat.pow_le_pow_left hp 2)
      _ = 84 * (E.V.q x + 1) ^ 10 := by ring
  have hGrid : Small Γ (fun x => CompileV3.gridExpC (E.V.q x)) := by
    refine Small.mono (small_selView_concWorkC E.V) fun x => ?_
    have h0 := ww4Card_le_concWorkC (E.V.hq x) 0 (Nat.zero_le _)
    unfold ww4Card at h0; omega
  have hTL : Small Γ (fun x => tLC (E.V.q x)) := by
    refine Small.mono (Small.add
      (Small.add (Small.const 2) (Small.mul (Small.add (Small.const 17)
        (Small.add (Small.of_le_mul 7 hGrid (fun _ => le_rfl)) (Small.of_le_mul 8 hBexp (fun _ => le_rfl)))) hKL))
      (Small.add (Small.of_le_mul 4 hBexp (fun _ => le_rfl)) (Small.const 6))) fun x => ?_
    unfold tLC tLComp Micro.nF
    rw [Micro.nD_eq, Micro.length_flagGates]
    have hmul : (17 + 7 * CompileV3.gridExpC (E.V.q x) + 8 * Depth.bexp (E.V.q x)) * Round.KL (E.V.q x) =
        (17 + (7 * CompileV3.gridExpC (E.V.q x) + 8 * Depth.bexp (E.V.q x))) * Round.KL (E.V.q x) := by ring
    omega
  have hMk_le : ∀ x : Γ.X, Round.MkExp (E.V.q x) ≤ 2 * E.V.q x := fun x => by
    have h1 := Prop21.hcL_zero_add_two_jcL_zero (E.V.hq x)
    have h2 : Round.hcL (E.V.q x) 0 + Round.jcL (E.V.q x) 0 = Round.uB (E.V.q x) 0 := Round.hc_add_jc (E.V.hq x) 0
    have h3 : Round.uB (E.V.q x) 0 ≤ E.V.q x := uB_le_l (E.V.hq x) (Nat.zero_lt_succ _)
    have h4 : Round.jcL (E.V.q x) 0 ≤ E.V.q x := jcL_le_c6f (E.V.q x) 0
    omega
  have hAh : Small Γ (fun x => CompileV3.ahKC (E.V.q x)) :=
    Small.of_le_mul 2 hq (fun x => le_trans (by have := ahKC_add_alKC (E.V.hq x); omega) (hMk_le x))
  have hAl : Small Γ (fun x => CompileV3.alKC (E.V.q x)) :=
    Small.of_le_mul 2 hq (fun x => le_trans (alKC_le_Mk (E.V.hq x)) (hMk_le x))
  have hPowAl : Small Γ (fun x => 2 ^ CompileV3.alKC (E.V.q x)) :=
    Small.mono (Small.pow_const E.V.h2Q 2) (fun x => by
      rw [← pow_mul, mul_comm (E.V.q x) 2]
      exact Nat.pow_le_pow_right (by omega) (le_trans (alKC_le_Mk (E.V.hq x)) (hMk_le x)))
  let gHC0 := roundHcL gQ (constNat 0)
  let gJC0 := roundJcL gQ (constNat 0)
  let gWW40 : Gen Γ (fun x => valOfNat (ww4Card (CompileV3.gridExpC (E.V.q x)) (Round.hcL (E.V.q x)) (Round.jcL (E.V.q x)) 0)) :=
    congr (getValD E.gWW4Tab (constNat 0)) (fun x => by rw [valGetD_valOfFinVec _ _ 0 (Nat.zero_lt_succ _)]; rfl)
  let gNW0 : Gen Γ (fun x => valOfNat (wnCardC (E.V.q x) 0)) :=
    congr (addNat (constNat 2) (addNat (constNat 1) (addNat (addNat gHC0 gJC0) gWW40))) (fun _ => rfl)
  let gPowLr := congr (shiftLNat (constNat 1) gLr hLr) (fun x => by simp)
  let gPowLc := congr (shiftLNat (constNat 1) gLc hLc) (fun x => by simp)
  let gPowLin1 := congr (shiftLNat (constNat 1) (addNat gLin (constNat 1)) hLin1) (fun x => by simp)
  let gRS0 := genRSeedC gQ (constNat 0)
  let gTS0 := genTSeedC gQ (constNat 0)
  let gTsEOff := addNat (addNat (addNat (addNat (addNat (addNat (addNat gScrB (mulNat gPowLr gPowLin1))
    (constNat 7)) gRS0) gTS0) gPowLc) (mulNat gPowLc gRS0)) (constNat 1)
  let gColB := addNat (addNat gTsEOff (constNat 1)) (addNat (addNat (constNat 9) gNW0) gHC0)
  let gChAdj := congr (addNat (addNat gColB (constNat 34)) (mulNat (constNat 3) gHC0))
    (fun x => congrArg valOfNat (by
      change _ = wRoot _ _ ((leafNodeWiresAt (E.V.q x) (E.V.hq x) (E.V.L x)).colAnc (.inr (.inr (.inl 0))))
      rw [nw_colAnc (leafNodeWiresAt_matches _ _ _), eColAncDomC_chMd_val]; unfold nodeTsEOff tsAncNC; omega))
  let gChEn := congr (addNat (addNat gColB (constNat 35)) (mulNat (constNat 3) gHC0))
    (fun x => congrArg valOfNat (by
      change _ = wRoot _ _ ((leafNodeWiresAt (E.V.q x) (E.V.hq x) (E.V.L x)).colAnc (.inr (.inr (.inl 1))))
      rw [nw_colAnc (leafNodeWiresAt_matches _ _ _), eColAncDomC_chMd_val]; unfold nodeTsEOff tsAncNC; omega))
  let gLabAdj : Gen Γ (fun x =>
      valOfFinVec (fun i => valOfNat (wRoot (E.V.q x) (E.V.L x)
        ((leafCallWiresOfNodeC (E.V.hq x) (leafNodeWiresAt (E.V.q x) (E.V.hq x) (E.V.L x))
          (τ x) (d x)).labAdj i))) _root_.id) :=
    congr (pushArr (appendArr (iotaRange (constNat 2) (addNat gLr gLc) (Small.add hLr hLc)) gLabIn) gAdj)
      (fun x => by
        change _ = valOfFinVec (fun i => valOfNat (wRoot (E.V.q x) (E.V.L x)
          ((leafNodeWiresAt (E.V.q x) (E.V.hq x) (E.V.L x)).labAdj i))) _root_.id
        simpa only [valOfFinVec, valOfList, List.map_ofFn, Function.comp_def, _root_.id] using
          valOfFinVec_labAdj_eq (leafNodeWiresAt_matches (E.V.q x) (E.V.hq x) (E.V.L x)))
  let gRedAddr := appendArr (iotaRange gTD (addNat gHC0 gJC0) (Small.add hHc0 hJc0))
    (iotaRange (addNat (addNat gTW (constNat 9)) (mulNat (constNat 2) gHC0)) gJC0 hJc0)
  let gAh : Gen Γ (fun x => valOfNat (CompileV3.ahKC (E.V.q x))) :=
    congr (Gen.ahKC gQ hq) (fun x => by rw [ahKVal_eq_ahK (E.V.hq x), ahKC_eq_ahK (E.V.hq x)])
  let gAl : Gen Γ (fun x => valOfNat (CompileV3.alKC (E.V.q x))) :=
    congr (Gen.alKC gQ hq) (fun x => by rw [alKVal_eq_alK (E.V.hq x), alKC_eq_alK (E.V.hq x)])
  let gHi : Gen Γ (fun x => valOfFinVec (fun i => valOfNat (wRoot (E.V.q x) (E.V.L x)
      ((leafCallWiresOfNodeC (E.V.hq x) (leafNodeWiresAt (E.V.q x) (E.V.hq x) (E.V.L x))
        (τ x) (d x)).hiW i))) _root_.id) :=
    congr
      (tabulate (fun x => CompileV3.ahKC (E.V.q x))
        (fun x i => valOfNat (wRoot (E.V.q x) (E.V.L x)
          ((leafCallWiresOfNodeC (E.V.hq x) (leafNodeWiresAt (E.V.q x) (E.V.hq x) (E.V.L x))
            (τ x) (d x)).hiW i)))
        gAh hAh
        (congr (getValD (liftFin gRedAddr) finIdx) (fun v => by
          have h := leaf_redAddr_offsets (E.V.q v.x) (E.V.hq v.x) (E.V.L v.x) (τ v.x) (d v.x)
          have hltA : v.i < (Round.hcL (E.V.q v.x) 0 + Round.jcL (E.V.q v.x) 0) + Round.jcL (E.V.q v.x) 0 := by
            have h1 := Prop21.hcL_zero_add_two_jcL_zero (E.V.hq v.x)
            have h2 := ahKC_add_alKC (E.V.hq v.x); have := v.hi; omega
          have hmap : ∀ {n : ℕ} (f : Fin n → ℕ),
              List.map (fun i => valOfNat (f i)) (List.ofFn _root_.id) = (List.ofFn f).map valOfNat := fun f => by
            rw [List.map_ofFn, List.map_ofFn]; rfl
          rw [hmap (fun i : Fin (Round.hcL (E.V.q v.x) 0 + Round.jcL (E.V.q v.x) 0) =>
              (levLayoutAt (E.V.q v.x) (E.V.L v.x) (Depth.kk (E.V.q v.x))).targDBase + i.1),
            hmap (fun u : Fin (Round.jcL (E.V.q v.x) 0) =>
              (levLayoutAt (E.V.q v.x) (E.V.L v.x) (Depth.kk (E.V.q v.x))).targWBase + 9 + 2 * Round.hcL (E.V.q v.x) 0 + u.1),
            ← List.map_append, valGetD_arr, List.getD_eq_getElem?_getD,
            List.getElem?_eq_getElem (by simp; omega), Option.getD_some, List.getElem_map]
          exact congrArg valOfNat (h.2.1 ⟨v.i, v.hi⟩).symm)))
      (fun _ => by rw [valOfFinVec_id_left, valOfFinVec_id_eq])
  let gLo : Gen Γ (fun x => valOfFinVec (fun j => valOfNat (wRoot (E.V.q x) (E.V.L x)
      ((leafCallWiresOfNodeC (E.V.hq x) (leafNodeWiresAt (E.V.q x) (E.V.hq x) (E.V.L x))
        (τ x) (d x)).loW j))) _root_.id) :=
    congr
      (tabulate (fun x => CompileV3.alKC (E.V.q x))
        (fun x j => valOfNat (wRoot (E.V.q x) (E.V.L x)
          ((leafCallWiresOfNodeC (E.V.hq x) (leafNodeWiresAt (E.V.q x) (E.V.hq x) (E.V.L x))
            (τ x) (d x)).loW j)))
        gAl hAl
        (congr (getValD (liftFin gRedAddr) (addNat (liftFin gAh) finIdx)) (fun v => by
          have h := leaf_redAddr_offsets (E.V.q v.x) (E.V.hq v.x) (E.V.L v.x) (τ v.x) (d v.x)
          have hltA : CompileV3.ahKC (E.V.q v.x) + v.i < (Round.hcL (E.V.q v.x) 0 + Round.jcL (E.V.q v.x) 0) + Round.jcL (E.V.q v.x) 0 := by
            have h1 := Prop21.hcL_zero_add_two_jcL_zero (E.V.hq v.x)
            have h2 := ahKC_add_alKC (E.V.hq v.x); have := v.hi; omega
          have hmap : ∀ {n : ℕ} (f : Fin n → ℕ),
              List.map (fun i => valOfNat (f i)) (List.ofFn _root_.id) = (List.ofFn f).map valOfNat := fun f => by
            rw [List.map_ofFn, List.map_ofFn]; rfl
          rw [hmap (fun i : Fin (Round.hcL (E.V.q v.x) 0 + Round.jcL (E.V.q v.x) 0) =>
              (levLayoutAt (E.V.q v.x) (E.V.L v.x) (Depth.kk (E.V.q v.x))).targDBase + i.1),
            hmap (fun u : Fin (Round.jcL (E.V.q v.x) 0) =>
              (levLayoutAt (E.V.q v.x) (E.V.L v.x) (Depth.kk (E.V.q v.x))).targWBase + 9 + 2 * Round.hcL (E.V.q v.x) 0 + u.1),
            ← List.map_append, valGetD_arr, List.getD_eq_getElem?_getD,
            List.getElem?_eq_getElem (by simp; omega), Option.getD_some, List.getElem_map]
          exact congrArg valOfNat (h.2.2 ⟨v.i, v.hi⟩).symm)))
      (fun _ => by rw [valOfFinVec_id_left, valOfFinVec_id_eq])
  let gCallB := addNat gScrB (genNodeScrNC gQ (constNat 0) gLr gLc gLin (constNat 0) gWW40 hLr hLc hLin)
  let gKL := roundKL gQ
  let gTL := genTLC gQ
  let gPowAl := congr (shiftLNat (constNat 1) gAl hAl) (fun x => by simp)
  let gModeMu := congr (iotaRange gCallB (constNat 2) (Small.const 2)) (fun x => by
    congr 1; funext i; exact congrArg valOfNat ((leaf_scr_offsets (E.V.q x) (E.V.hq x) (E.V.L x) (τ x) (d x)).1 i).symm)
  let gProgK := congr (iotaRange (addNat gCallB (constNat 2)) gKL hKL) (fun x => by
    congr 1; funext k; exact congrArg valOfNat ((leaf_scr_offsets (E.V.q x) (E.V.hq x) (E.V.L x) (τ x) (d x)).2.1 k).symm)
  let gAddrL := congr (iotaRange (addNat (addNat (addNat gTW (constNat 9)) (mulNat (constNat 2) gHC0)) gJC0)
      (Gen.gridExpC gQ) hGrid) (fun x => by
    congr 1; funext i; exact congrArg valOfNat ((leaf_qCh_offsets (E.V.q x) (E.V.hq x) (E.V.L x)).1 i).symm)
  let gFlagL := congr (addNat (addNat (addNat (addNat gTW (constNat 9)) (mulNat (constNat 2) gHC0)) gJC0)
      (Gen.gridExpC gQ)) (fun x => congrArg valOfNat (leaf_qCh_offsets (E.V.q x) (E.V.hq x) (E.V.L x)).2.1.symm)
  let gDataL := congr (iotaRange (addNat gTD (addNat gHC0 gJC0)) (depthBexp gQ) hBexp) (fun x => by
    congr 1; funext b; exact congrArg valOfNat ((leaf_qCh_offsets (E.V.q x) (E.V.hq x) (E.V.L x)).2.2 b).symm)
  let gTmpL := congr (iotaRange (addNat (addNat gCallB (constNat 2)) gKL) gTL hTL) (fun x => by
    congr 1; funext t; exact congrArg valOfNat ((leaf_scr_offsets (E.V.q x) (E.V.hq x) (E.V.L x) (τ x) (d x)).2.2.1 t).symm)
  let gPaB := addNat (addNat (addNat gCallB (constNat 2)) gKL) gTL
  let gPa := congr (iotaRange gPaB gWL hWL) (fun x => by
    congr 1; funext t; exact congrArg valOfNat ((leaf_scr_offsets (E.V.q x) (E.V.hq x) (E.V.L x) (τ x) (d x)).2.2.2.1 t).symm)
  let gPb := congr (iotaRange (addNat gPaB gWL) gWL hWL) (fun x => by
    congr 1; funext t; exact congrArg valOfNat ((leaf_scr_offsets (E.V.q x) (E.V.hq x) (E.V.L x) (τ x) (d x)).2.2.2.2.1 t).symm)
  let gIndB := addNat (addNat gPaB gWL) gWL
  let gInd := congr (iotaRange gIndB gPowAl hPowAl) (fun x => by
    congr 1; funext idx; exact congrArg valOfNat ((leaf_scr_offsets (E.V.q x) (E.V.hq x) (E.V.L x) (τ x) (d x)).2.2.2.2.2.1 idx).symm)
  let gW2 := addNat gWL gWL
  let gRes0B := addNat gResB (addNat (mulNat (mulNat (constNat 3) gW2) (mulNat gTau (constNat 2)))
    (mulNat gW2 gD))
  let gRes1B := addNat gResB (addNat (mulNat (mulNat (constNat 3) gW2) (addNat (mulNat gTau (constNat 2)) (constNat 1)))
    (mulNat gW2 gD))
  let gRes0 := congr (iotaRange gRes0B gW2 (Small.add hWL hWL)) (fun x => by
    congr 1; funext β
    exact congrArg valOfNat (Eq.trans (by simp only [Fin.val_zero]; ring)
      (leaf_nw_res (E.V.q x) (E.V.hq x) (E.V.L x) (τ x) (d x) 0 β).symm))
  let gRes1 := congr (iotaRange gRes1B gW2 (Small.add hWL hWL)) (fun x => by
    congr 1; funext β
    exact congrArg valOfNat (Eq.trans (by simp only [Fin.val_one]; ring)
      (leaf_nw_res (E.V.q x) (E.V.hq x) (E.V.L x) (τ x) (d x) 1 β).symm))
  let gGAdj := congr (iotaRange gScrB (mulNat gPowLr gPowLin1) (Small.mul hPowLr hPowLin1)) (fun x => by
    congr 1; funext idx; exact congrArg valOfNat (nw_gAdj (leafNodeWiresAt_matches _ _ _) idx).symm)
  let gExtB := addNat gIndB gPowAl
  let gEc := congr (iotaRange gExtB gPowLc hPowLc) (fun x => by
    congr 1; funext idx; exact congrArg valOfNat ((leaf_scr_offsets (E.V.q x) (E.V.hq x) (E.V.L x) (τ x) (d x)).2.2.2.2.2.2.1 idx).symm)
  let gWorkLen := mulNat gPowLc (addNat gW2 (constNat 1))
  let gWork := congr (iotaRange (addNat gExtB gPowLc) gWorkLen
      (Small.mul hPowLc (Small.add (Small.add hWL hWL) (Small.const 1)))) (fun x => by
    congr 1; funext idx; exact congrArg valOfNat ((leaf_scr_offsets (E.V.q x) (E.V.hq x) (E.V.L x) (τ x) (d x)).2.2.2.2.2.2.2.1 idx).symm)
  let gAccB := addNat (addNat gExtB gPowLc) gWorkLen
  let gAcc := congr gAccB (fun x => congrArg valOfNat
    (leaf_scr_offsets (E.V.q x) (E.V.hq x) (E.V.L x) (τ x) (d x)).2.2.2.2.2.2.2.2.1.symm)
  let gCorrC := congr (iotaRange (addNat gAccB (constNat 1)) gW2 (Small.add hWL hWL)) (fun x => by
    congr 1; funext k; exact congrArg valOfNat ((leaf_scr_offsets (E.V.q x) (E.V.hq x) (E.V.L x) (τ x) (d x)).2.2.2.2.2.2.2.2.2.1 k).symm)
  let gCorrC0 := congr (addNat (addNat gAccB (constNat 1)) gW2) (fun x => congrArg valOfNat
    (leaf_scr_offsets (E.V.q x) (E.V.hq x) (E.V.L x) (τ x) (d x)).2.2.2.2.2.2.2.2.2.2.symm)
  emitLeafSlotCallDesc E.V.hq hq (fun x => wRoot_injective (E.V.q x) (E.V.L x))
    gQ gLr gLc gLin gChAdj gChEn gLabAdj gHi gLo gModeMu gProgK
    gAddrL gFlagL gDataL gTmpL gPa gPb gInd gRes0 gRes1 gGAdj gEc gWork gAcc gCorrC gCorrC0 gQMat

/-- Emit the `(2 ^ hc0) × 3` leaf slot-call `CircuitDesc` array for one leaf path `pi`. -/
private def emitLeafSlotCallsForPi {Γ : GenCtx} (E : Pass3Env Γ)
    {pi : ∀ x, Fin (numPaths (E.V.q x) (Depth.kk (E.V.q x)))}
    (gPi : Gen Γ (fun x => valOfNat (pi x).1)) :
    Gen Γ (fun x =>
      valOfFinVec (fun τ : Fin (2 ^ Round.hcL (E.V.q x) 0) =>
        valOfFinVec (fun d : Fin 3 =>
          descValOf (wRoot (E.V.q x) (E.V.L x))
            ((leafCallWiresOfNodeC (E.V.hq x) (leafNodeWiresAt (E.V.q x) (E.V.hq x) (E.V.L x)) τ d).leafSlotCallDesc
              (leafPathProg (E.V.q x) (E.V.hq x) (E.V.L x) (E.V.xs x) (pi x))
              (Prop21.colAtSlot (E.V.q x) 0 τ))) _root_.id) _root_.id) :=
  let gQ := E.V.gQ
  let gJ := depthKK gQ
  let gLin : Gen Γ (fun x => valOfNat (linAt (E.V.q x) (Depth.kk (E.V.q x)))) :=
    congr (getValD E.gLinTab gJ) (fun x => by rw [valGetD_valOfFinVec _ _ _ (Nat.lt_succ_self _)]; rfl)
  let gWL : Gen Γ (fun x => valOfNat (CompileV3.wLeafC (E.V.q x))) :=
    congr (getValD E.gWLevTab (constNat 0)) (fun x => by
      rw [valGetD_valOfFinVec _ _ 0 (Nat.zero_lt_succ _)]; exact congrArg valOfNat (wLevHC_one (E.V.q x)))
  have hPowHc0 := small_selView_twoPowHc E.V (h := fun _ => 0) (fun _ => Nat.zero_lt_succ _)
  have hHc0 : Small Γ (fun x => Round.hcL (E.V.q x) 0) := Small.mono hPowHc0 (fun _ => le_of_lt Nat.lt_two_pow_self)
  have hPowLin1 := small_selView_twoPowLin1 E.V (j := fun x => Depth.kk (E.V.q x)) (fun _ => le_rfl)
  have hWL := small_selView_wLeafC E.V
  let gPowHc0 : Gen Γ (fun x => valOfNat (2 ^ Round.hcL (E.V.q x) 0)) :=
    congr (shiftLNat (constNat 1) (roundHcL gQ (constNat 0)) hHc0) (fun x => by simp)
  let cT := finArgCtx Γ (fun x => 2 ^ Round.hcL (E.V.q x) 0) hPowHc0
  let ET := E.liftFin (hn := hPowHc0)
  congr
    (tabulate (fun x => 2 ^ Round.hcL (E.V.q x) 0)
      (fun x τ =>
        valOfFinVec (fun d : Fin 3 =>
          descValOf (wRoot (E.V.q x) (E.V.L x))
            ((leafCallWiresOfNodeC (E.V.hq x) (leafNodeWiresAt (E.V.q x) (E.V.hq x) (E.V.L x)) τ d).leafSlotCallDesc
              (leafPathProg (E.V.q x) (E.V.hq x) (E.V.L x) (E.V.xs x) (pi x))
              (Prop21.colAtSlot (E.V.q x) 0 τ))) _root_.id)
      gPowHc0 hPowHc0
      (let gQMat := emitLeafSlotQMat ET.V (pi := fun u => pi u.x) (τ := fun u => ⟨u.i, u.hi⟩)
         (liftFin gLin) (liftFin gWL) (liftFin gPowHc0) (liftFin gPi) finIdx
         ET.gPathSubTab ET.gMatsTab (small_liftFin hPowHc0 hPowLin1) (small_liftFin hPowHc0 hWL)
       bind gQMat <|
         let EB := ET.liftBind (hf₁ := gQMat.small)
         let ED := EB.liftFin (hn := Small.const 3)
         congr
           (tabulate (fun _ => 3)
             (fun u d => descValOf (wRoot (EB.V.q u) (EB.V.L u))
               ((leafCallWiresOfNodeC (EB.V.hq u) (leafNodeWiresAt (EB.V.q u) (EB.V.hq u) (EB.V.L u))
                 ⟨u.i, u.hi⟩ d).leafSlotCallDesc
                 (leafPathProg (EB.V.q u) (EB.V.hq u) (EB.V.L u) (EB.V.xs u) (pi u.x))
                 (Prop21.colAtSlot (EB.V.q u) 0 ⟨u.i, u.hi⟩)))
             (constNat 3) (Small.const 3)
             (emitLeafCallOne ED (pi := fun z => pi z.x.x) (τ := fun z => ⟨z.x.i, z.x.hi⟩)
               (d := fun z => ⟨z.i, z.hi⟩) (liftFin (liftBind finIdx)) finIdx
               (liftFin (bindVal (hf₁ := gQMat.small)))))
           (fun _ => by rw [valOfFinVec_id_left, valOfFinVec_id_eq])))
    (fun x => by rw [valOfFinVec_id_left, valOfFinVec_id_eq])

/-- Emit the leaf height row `descArrRow q hq L xs pub 0` (`m = 0`, depth `j = kk q`). -/
private def emitLeafDescArr {Γ : GenCtx} (E : Pass3Env Γ) :
    Gen Γ (fun x => descArrRow (E.V.q x) (E.V.hq x) (E.V.L x) (E.V.xs x) (E.V.pub x) 0 (Nat.zero_le _)) :=
  have hNP := small_selView_numPaths E.V (j := fun x => Depth.kk (E.V.q x)) (fun _ => le_rfl)
  let gJ := depthKK E.V.gQ
  let gNP : Gen Γ (fun x => valOfNat (numPaths (E.V.q x) (Depth.kk (E.V.q x)))) :=
    congr (getValD E.gNumPathsTab gJ) (fun x => by rw [valGetD_valOfFinVec _ _ _ (Nat.lt_succ_self _)]; rfl)
  let cP := finArgCtx Γ (fun x => numPaths (E.V.q x) (Depth.kk (E.V.q x))) hNP
  let EP := E.liftFin (hn := hNP)
  let gQ := EP.V.gQ
  let gJ_p := depthKK gQ
  let gLr : Gen cP (fun u => valOfNat (selLr (EP.V.L u))) :=
    congr (divNat (addNat EP.V.gL (constNat 1)) (constNat 2)) (fun _ => rfl)
  let gLc : Gen cP (fun u => valOfNat (selLc (EP.V.L u))) :=
    congr (divNat EP.V.gL (constNat 2)) (fun _ => rfl)
  let gLin : Gen cP (fun u => valOfNat (linAt (EP.V.q u) (Depth.kk (EP.V.q u)))) :=
    congr (getValD EP.gLinTab gJ_p) (fun u => by rw [valGetD_valOfFinVec _ _ _ (Nat.lt_succ_self _)]; rfl)
  let gWL : Gen cP (fun u => valOfNat (CompileV3.wLeafC (EP.V.q u))) :=
    congr (getValD EP.gWLevTab (constNat 0)) (fun u => by
      rw [valGetD_valOfFinVec _ _ 0 (Nat.zero_lt_succ _)]; exact congrArg valOfNat (wLevHC_one (EP.V.q u)))
  let gRS0 : Gen cP (fun u => valOfNat (rSeedC (EP.V.q u) (Depth.kk (EP.V.q u) - Depth.kk (EP.V.q u)))) :=
    congr (genRSeedC gQ (constNat 0)) (fun u => congrArg (fun k => valOfNat (rSeedC (EP.V.q u) k)) (Nat.sub_self _).symm)
  let gPreSeed : Gen cP (fun u => valOfZMod2RectMat (Prop21.extMat
      (preSeedTableC (EP.V.hq u) (leafPathProg (EP.V.q u) (EP.V.hq u) (EP.V.L u) (EP.V.xs u) ⟨u.i, u.hi⟩)))) :=
    congr
      (emitSeedMat EP.V EP.hxsArr (j := fun u => Depth.kk (EP.V.q u)) (fun _ => le_rfl)
        (pi := fun u => ⟨u.i, u.hi⟩) false gJ_p gLr gLc gLin gRS0 finIdx EP.gDescTab EP.gPathSubTab
        (small_selView_twoPowLr EP.V) (small_selView_twoPowLc EP.V)
        (small_selView_twoPowLin1 EP.V (fun _ => le_rfl))
        (small_selView_rSeedC EP.V (h := fun u => Depth.kk (EP.V.q u) - Depth.kk (EP.V.q u)) (fun _ => by omega)))
      (fun u => by
        dsimp only; rw [if_neg Bool.false_ne_true]
        refine valOfZMod2RectMat_extMat_preSeed_cast (EP.V.hq u) (Nat.sub_self (Depth.kk (EP.V.q u)))
          (fun r c uB => (castFDesc_trans _ _ _).symm))
  let gPostSeed : Gen cP (fun u => valOfZMod2RectMat (Prop21.extMat
      (postSeedTableC (EP.V.hq u) (leafPathProg (EP.V.q u) (EP.V.hq u) (EP.V.L u) (EP.V.xs u) ⟨u.i, u.hi⟩)))) :=
    congr
      (emitSeedMat EP.V EP.hxsArr (j := fun u => Depth.kk (EP.V.q u)) (fun _ => le_rfl)
        (pi := fun u => ⟨u.i, u.hi⟩) true gJ_p gLr gLc gLin gRS0 finIdx EP.gDescTab EP.gPathSubTab
        (small_selView_twoPowLr EP.V) (small_selView_twoPowLc EP.V)
        (small_selView_twoPowLin1 EP.V (fun _ => le_rfl))
        (small_selView_rSeedC EP.V (h := fun u => Depth.kk (EP.V.q u) - Depth.kk (EP.V.q u)) (fun _ => by omega)))
      (fun u => by
        dsimp only; rw [if_pos rfl]
        refine valOfZMod2RectMat_extMat_postSeed_cast (EP.V.hq u) (Nat.sub_self (Depth.kk (EP.V.q u)))
          (fun r c uB => (castFDesc_trans _ _ _).symm))
  let gPoly : Gen cP (fun u =>
      gateListValOf (wRoot (EP.V.q u) (EP.V.L u))
        ((polyWalshGatesC (EP.V.q u) (EP.V.hq u) 0 (Nat.zero_lt_succ _)).map
          (Gate.map (leafNodeWiresAt (EP.V.q u) (EP.V.hq u) (EP.V.L u)).walshPhi))) :=
    congr (getValD EP.gPolyTab gJ_p) (fun u => (nw_polyWalsh_leaf (EP.V.q u) (EP.V.hq u) (EP.V.L u)).symm)
  let gPrePost := emitNodePrePostFromLayout EP (h := fun _ => 0) (j := fun u => Depth.kk (EP.V.q u))
    (fun _ => Nat.zero_lt_succ _) (fun _ => le_rfl)
    (NW := fun u => leafNodeWiresAt (EP.V.q u) (EP.V.hq u) (EP.V.L u))
    (fun u => leafNodeWiresAt_matches (EP.V.q u) (EP.V.hq u) (EP.V.L u))
    (P := fun u => leafPathProg (EP.V.q u) (EP.V.hq u) (EP.V.L u) (EP.V.xs u) ⟨u.i, u.hi⟩)
    (constNat 0) gJ_p (constNat 2) gWL (Small.const 2) (small_selView_wLeafC EP.V)
    (emitLeafResFlat EP) gPoly gPreSeed gPostSeed
  let gDCall := emitLeafSlotCallsForPi EP (pi := fun u => ⟨u.i, u.hi⟩) finIdx
  let gLoop := emitNodeSlotLoopFromLayout EP (h := fun _ => 0) (j := fun u => Depth.kk (EP.V.q u))
    (fun _ => Nat.zero_lt_succ _) (fun _ => le_rfl)
    (NW := fun u => leafNodeWiresAt (EP.V.q u) (EP.V.hq u) (EP.V.L u))
    (fun u => leafNodeWiresAt_matches (EP.V.q u) (EP.V.hq u) (EP.V.L u))
    (constNat 0) gJ_p gDCall
  let gNode : Emits cP (fun u => wRoot (EP.V.q u) (EP.V.L u))
      (fun u => pathBuildDescAt (EP.V.q u) (EP.V.hq u) (EP.V.L u) (EP.V.xs u) (EP.V.pub u) 0 (Nat.zero_le _) ⟨u.i, u.hi⟩) :=
    congr (emitNodeAssembleFromPrePost EP.V.hq (fun _ => Nat.zero_lt_succ _) gPrePost gLoop)
      (fun u => congrArg (descValOf _) (pathBuildDescAt_zero (EP.V.q u) (EP.V.hq u) (EP.V.L u) (EP.V.xs u) (EP.V.pub u) ⟨u.i, u.hi⟩).symm)
  congr
    (tabulate (fun x => numPaths (E.V.q x) (Depth.kk (E.V.q x)))
      (fun x pi => descValOf (wRoot (E.V.q x) (E.V.L x))
        (pathBuildDescAt (E.V.q x) (E.V.hq x) (E.V.L x) (E.V.xs x) (E.V.pub x) 0 (Nat.zero_le _) pi))
      gNP hNP gNode)
    (fun x => by unfold descArrRow; rw [valOfFinVec_id_left, valOfFinVec_id_eq]; rfl)

/-- Helper: emit hoisted `(hY, fwd)` gate lists ONCE per packed height `m < kk q`. -/
private def emitPackSupplyHYFwd {Γ : GenCtx} (E : Pass3Env Γ)
    {m : Γ.X → ℕ} (hm : ∀ x, m x < Depth.kk (E.V.q x))
    (gM : Gen Γ (fun x => valOfNat (m x))) :
    Gen Γ (fun x =>
      let W0 := (packCallWiresOfNodeC (scrNFn (E.V.q x) (m x))
        (packNodeWiresAt (E.V.q x) (E.V.hq x) (E.V.L x) (m x) (hm x)) 0 0).toSupC
      valOfPair
        (gateListValOf (wRoot (E.V.q x) (E.V.L x)) W0.supWC.hY)
        (gateListValOf (wRoot (E.V.q x) (E.V.L x)) W0.supWC.fwd)) :=
  let gQ := E.V.gQ
  let gH := addNat gM (constNat 1)
  let gJ := subNat (depthKK gQ) gH
  let gLr : Gen Γ (fun x => valOfNat (selLr (E.V.L x))) :=
    congr (divNat (addNat E.V.gL (constNat 1)) (constNat 2)) (fun _ => rfl)
  let gLc : Gen Γ (fun x => valOfNat (selLc (E.V.L x))) :=
    congr (divNat E.V.gL (constNat 2)) (fun _ => rfl)
  let gLin : Gen Γ (fun x => valOfNat (linAt (E.V.q x) (Depth.kk (E.V.q x) - (m x + 1)))) :=
    congr (getValD E.gLinTab gJ) (fun x => by rw [valGetD_valOfFinVec _ _ _ (by have := hm x; omega)]; rfl)
  let gLy : Gen Γ (fun x => levLayoutVal (levLayoutAt (E.V.q x) (E.V.L x) (Depth.kk (E.V.q x) - (m x + 1)))) :=
    congr (getValD E.gLayoutTab gJ) (fun x => by rw [valGetD_valOfFinVec _ _ _ (by have := hm x; omega)]; rfl)
  let gScrB := congr (getValD gLy (constNat 6)) (fun x => (levLayoutVal_getArrD _).2.2.2.2.2.2.1)
  have hq := small_selView_q E.V
  have hj_lt : ∀ x, Depth.kk (E.V.q x) - (m x + 1) < Depth.kk (E.V.q x) := fun x => by have := hm x; omega
  have hLr : Small Γ (fun x => selLr (E.V.L x)) := Small.mono (small_selView_twoPowLr E.V) (fun _ => le_of_lt Nat.lt_two_pow_self)
  have hLc : Small Γ (fun x => selLc (E.V.L x)) := Small.mono (small_selView_twoPowLc E.V) (fun _ => le_of_lt Nat.lt_two_pow_self)
  have hLin : Small Γ (fun x => linAt (E.V.q x) (Depth.kk (E.V.q x) - (m x + 1))) :=
    Small.mono (small_selView_twoPowLin1 E.V (j := fun x => Depth.kk (E.V.q x) - (m x + 1)) (fun _ => Nat.sub_le _ _))
      (fun x => by have := @Nat.lt_two_pow_self (linAt (E.V.q x) (Depth.kk (E.V.q x) - (m x + 1)) + 1); omega)
  have hQS := small_selView_qSz E.V hj_lt
  have hNTr := small_selView_nTrHC E.V (H := fun x => m x + 1) (fun _ => by omega) (fun x => by have := hm x; omega)
  have hW := small_selView_wLevHC E.V (H := fun x => m x + 1) (fun _ => by omega) (fun x => by have := hm x; omega)
  let gQS := Gen.qSz gQ gJ
  let gNTr := genNTrHC gQ gH hq
  let gWW4 : Gen Γ (fun x => valOfNat (ww4Card (CompileV3.gridExpC (E.V.q x)) (Round.hcL (E.V.q x)) (Round.jcL (E.V.q x)) (m x + 1))) :=
    congr (getValD E.gWW4Tab gH) (fun x => by rw [valGetD_valOfFinVec _ _ (m x + 1) (by have := hm x; omega)]; rfl)
  let gW : Gen Γ (fun x => valOfNat (wLevHC (E.V.q x) (m x + 1))) :=
    congr (getValD E.gWLevTab gM) (fun x => by rw [valGetD_valOfFinVec _ _ (m x) (by have := hm x; omega)]; rfl)
  let gCallB := addNat gScrB (genNodeScrNC gQ gH gLr gLc gLin (constNat 0) gWW4 hLr hLc hLin)
  let gQ2 := mulNat gQS gQS
  let gW2 := addNat gW gW
  let gYWB := addNat (addNat gCallB (mulNat (constNat 3) gQ2)) (mulNat (constNat 2) gQS)
  let gSWB := addNat gYWB (mulNat gNTr (mulNat (constNat 3) gW2))
  let gPI := congr (iotaRange gCallB gQ2 (Small.mul hQS hQS)) (fun x => by
    congr 1; funext idx; exact congrArg valOfNat ((pack_sup_scr_offsets (E.V.q x) (E.V.hq x) (E.V.L x) (m x) (hm x) 0 0).1 idx).symm)
  let gRF := congr (iotaRange (addNat gCallB gQ2) gQS hQS) (fun x => by
    congr 1; funext a; exact congrArg valOfNat ((pack_sup_scr_offsets (E.V.q x) (E.V.hq x) (E.V.L x) (m x) (hm x) 0 0).2.1 a).symm)
  let gCF := congr (iotaRange (addNat (addNat gCallB gQ2) gQS) gQS hQS) (fun x => by
    congr 1; funext b; exact congrArg valOfNat ((pack_sup_scr_offsets (E.V.q x) (E.V.hq x) (E.V.L x) (m x) (hm x) 0 0).2.2.1 b).symm)
  let gT1 := congr (iotaRange (addNat (addNat gCallB gQ2) (mulNat (constNat 2) gQS)) gQ2 (Small.mul hQS hQS)) (fun x => by
    congr 1; funext idx; exact congrArg valOfNat ((pack_sup_scr_offsets (E.V.q x) (E.V.hq x) (E.V.L x) (m x) (hm x) 0 0).2.2.2.1 idx).symm)
  let gT2 := congr (iotaRange (addNat (addNat gCallB (mulNat (constNat 2) gQ2)) (mulNat (constNat 2) gQS)) gQ2 (Small.mul hQS hQS)) (fun x => by
    congr 1; funext idx; exact congrArg valOfNat ((pack_sup_scr_offsets (E.V.q x) (E.V.hq x) (E.V.L x) (m x) (hm x) 0 0).2.2.2.2.1 idx).symm)
  let gYW := congr (iotaRange gYWB (mulNat (mulNat gNTr (constNat 3)) gW2)
      (Small.mul (Small.of_le_mul 3 hNTr (fun _ => by omega)) (Small.add hW hW))) (fun x => by
    congr 1; funext idx; exact congrArg valOfNat ((pack_sup_scr_offsets (E.V.q x) (E.V.hq x) (E.V.L x) (m x) (hm x) 0 0).2.2.2.2.2.1 idx).symm)
  let gSW := congr (iotaRange gSWB (mulNat (mulNat gNTr (addNat gQ2 (addNat gQS gQS))) gW2)
      (Small.mul (Small.mul hNTr (Small.add (Small.mul hQS hQS) (Small.add hQS hQS))) (Small.add hW hW))) (fun x => by
    congr 1; funext idx; exact congrArg valOfNat ((pack_sup_scr_offsets (E.V.q x) (E.V.hq x) (E.V.L x) (m x) (hm x) 0 0).2.2.2.2.2.2.1 idx).symm)
  pair (emitSupplyHY gNTr gW hNTr hW gYW) (emitSupplyFwd gQS gNTr gW hQS hNTr hW gPI gRF gCF gT1 gT2 gYW gSW)

private lemma batchW_cast_portA {h M R qt K k1 k2 : ℕ} {w : Fin h → ℕ}
    (hk : k1 = k2) (e : Fin h) (i : Fin (w e)) :
    let b : Bank.BatchW h w M R qt h K (Bank.BatchW.ancN k1 R) := .portA e i
    (hk ▸ b : Bank.BatchW h w M R qt h K (Bank.BatchW.ancN k2 R)) = .portA e i := by
  subst hk; rfl

private lemma batchW_cast_portB {h M R qt K k1 k2 : ℕ} {w : Fin h → ℕ}
    (hk : k1 = k2) (e : Fin h) (i : Fin (w e)) :
    let b : Bank.BatchW h w M R qt h K (Bank.BatchW.ancN k1 R) := .portB e i
    (hk ▸ b : Bank.BatchW h w M R qt h K (Bank.BatchW.ancN k2 R)) = .portB e i := by
  subst hk; rfl

private lemma batchW_cast_ind {h M R qt K k1 k2 : ℕ} {w : Fin h → ℕ}
    (hk : k1 = k2) (a : Fin M) :
    let b : Bank.BatchW h w M R qt h K (Bank.BatchW.ancN k1 R) := .ind a
    (hk ▸ b : Bank.BatchW h w M R qt h K (Bank.BatchW.ancN k2 R)) = .ind a := by
  subst hk; rfl

private lemma batchW_cast_tA {h M R qt K k1 k2 : ℕ} {w : Fin h → ℕ}
    (hk : k1 = k2) (e : Fin h) (i : Fin qt) :
    let b : Bank.BatchW h w M R qt h K (Bank.BatchW.ancN k1 R) := .tA e i
    (hk ▸ b : Bank.BatchW h w M R qt h K (Bank.BatchW.ancN k2 R)) = .tA e i := by
  subst hk; rfl

private lemma batchW_cast_tB {h M R qt K k1 k2 : ℕ} {w : Fin h → ℕ}
    (hk : k1 = k2) (e : Fin h) (i : Fin qt) :
    let b : Bank.BatchW h w M R qt h K (Bank.BatchW.ancN k1 R) := .tB e i
    (hk ▸ b : Bank.BatchW h w M R qt h K (Bank.BatchW.ancN k2 R)) = .tB e i := by
  subst hk; rfl

private lemma batchW_cast_bL {h M R qt K k1 k2 : ℕ} {w : Fin h → ℕ}
    (hk : k1 = k2) (r : Fin R) (i : Fin qt) :
    let b : Bank.BatchW h w M R qt h K (Bank.BatchW.ancN k1 R) := .bL r i
    (hk ▸ b : Bank.BatchW h w M R qt h K (Bank.BatchW.ancN k2 R)) = .bL r i := by
  subst hk; rfl

private lemma batchW_cast_bR {h M R qt K k1 k2 : ℕ} {w : Fin h → ℕ}
    (hk : k1 = k2) (r : Fin R) (i : Fin qt) :
    let b : Bank.BatchW h w M R qt h K (Bank.BatchW.ancN k1 R) := .bR r i
    (hk ▸ b : Bank.BatchW h w M R qt h K (Bank.BatchW.ancN k2 R)) = .bR r i := by
  subst hk; rfl

/-- Named head constants for packed-level supply wires, hoisted gate lists, Q-matrices, and
wrapped child descriptions, keeping `isDefEq` and kernel checking O(1) across `liftFin`/`liftBind`. -/
private def packSupW (q : ℕ) (hq : 4095 ≤ q) (L m : ℕ) (hm : m < Depth.kk q)
    (τ : Fin (2 ^ Round.hcL q (m + 1))) (d : Fin 3) :
    PackSupWiresC q (m + 1) (selLr L) (selLc L) (linAt q (Depth.kk q - (m + 1)) + 1) (SelRWC q L) :=
  (packCallWiresOfNodeC (scrNFn q m) (packNodeWiresAt q hq L m hm) τ d).toSupC

private def bankWireGen {H wd M R qt h K k : ℕ} {ι : Type*} (w : ι → ℕ)
    (rt : Bank.Router R h) (hk : rt.k = k)
    (f : Bank.BatchW H (fun _ => wd) M R qt h K (Bank.BatchW.ancN k R) → ι)
    (b : Bank.BatchW H (fun _ => wd) M R qt h K (Bank.BatchW.ancN rt.k R)) : ℕ :=
  w (f (hk ▸ b))

private def preCompValGen {H wd M R qt h K k : ℕ} {ι : Type*} (w : ι → ℕ)
    (τ : Fin h ≃ Bank.TileIdx (fun _ : Fin H => wd) qt)
    (rt : Bank.Router R h) (hk : rt.k = k)
    (swLIdx swRIdx : Fin M → Fin (k * 2 ^ k) → Bool)
    (enL enR : Fin M → Fin R → Fin 3 → Bool)
    (f : Bank.BatchW H (fun _ => wd) M R qt h K (Bank.BatchW.ancN k R) → ι) : Val :=
  gateListValOf (fun b => w (f (hk ▸ b)))
    (preComp (K := K) τ rt
      (fun a => swOfIdx rt.k (hk ▸ swLIdx a))
      (fun a => swOfIdx rt.k (hk ▸ swRIdx a)) enL enR)

private lemma preCompValGen_congr_f {H wd M R qt h K k : ℕ} {ι : Type*} (w : ι → ℕ)
    (τ : Fin h ≃ Bank.TileIdx (fun _ : Fin H => wd) qt)
    (rt : Bank.Router R h) (hk : rt.k = k)
    (swLIdx swRIdx : Fin M → Fin (k * 2 ^ k) → Bool)
    (enL enR : Fin M → Fin R → Fin 3 → Bool)
    {f₁ f₂ : Bank.BatchW H (fun _ => wd) M R qt h K (Bank.BatchW.ancN k R) → ι}
    (hf : f₁ = f₂) :
    preCompValGen w τ rt hk swLIdx swRIdx enL enR f₁ =
    preCompValGen w τ rt hk swLIdx swRIdx enL enR f₂ := by
  subst hf; rfl

private lemma valOfFinVec_sw_cast {M k1 k2 : ℕ} (hk : k1 = k2) (f : Fin M → Fin (k2 * 2 ^ k2) → Bool) :
    valOfFinVec (fun a => valOfBits (f a)) _root_.id =
    valOfFinVec (fun a => valOfBits (hk ▸ f a : Fin (k1 * 2 ^ k1) → Bool)) _root_.id := by
  subst hk; rfl

private def emitBatchPreCompGen {Γ : GenCtx} {M R qt h K k : Γ.X → ℕ} {ι : Γ.X → Type*}
    (hqt : ∀ x, 0 < qt x)
    {rt : ∀ x, Bank.Router (R x) (h x)} (hk : ∀ x, (rt x).k = k x)
    {swLIdx swRIdx : ∀ x, Fin (M x) → Fin (k x * 2 ^ k x) → Bool}
    {enL enR : ∀ x, Fin (M x) → Fin (R x) → Fin 3 → Bool}
    {w : ∀ x, ι x → ℕ}
    {f : ∀ x, Bank.BatchW (h x) (fun _ => qt x) (M x) (R x) (qt x) (h x) (K x)
        (Bank.BatchW.ancN (k x) (R x)) → ι x}
    (gM : Gen Γ (fun x => valOfNat (M x)))
    (gR : Gen Γ (fun x => valOfNat (R x)))
    (gQt : Gen Γ (fun x => valOfNat (qt x)))
    (gH : Gen Γ (fun x => valOfNat (h x)))
    (gK : Gen Γ (fun x => valOfNat (k x)))
    (hM : Small Γ M) (hR : Small Γ R) (hQt : Small Γ qt) (hH : Small Γ h)
    (hPowK : Small Γ (fun x => 2 ^ k x))
    (gPortA : Gen Γ (fun x =>
      valOfFinVec (fun idx : Fin (h x * qt x) =>
        let p := finProdFinEquiv.symm idx
        valOfNat (bankWireGen (w x) (rt x) (hk x) (f x) (.portA p.1 p.2))) _root_.id))
    (gPortB : Gen Γ (fun x =>
      valOfFinVec (fun idx : Fin (h x * qt x) =>
        let p := finProdFinEquiv.symm idx
        valOfNat (bankWireGen (w x) (rt x) (hk x) (f x) (.portB p.1 p.2))) _root_.id))
    (gInd : Gen Γ (fun x =>
      valOfFinVec (fun a : Fin (M x) => valOfNat (bankWireGen (w x) (rt x) (hk x) (f x) (.ind a))) _root_.id))
    (gTA : Gen Γ (fun x =>
      valOfFinVec (fun idx : Fin (h x * qt x) =>
        let p := finProdFinEquiv.symm idx
        valOfNat (bankWireGen (w x) (rt x) (hk x) (f x) (.tA p.1 p.2))) _root_.id))
    (gTB : Gen Γ (fun x =>
      valOfFinVec (fun idx : Fin (h x * qt x) =>
        let p := finProdFinEquiv.symm idx
        valOfNat (bankWireGen (w x) (rt x) (hk x) (f x) (.tB p.1 p.2))) _root_.id))
    (gBL : Gen Γ (fun x =>
      valOfFinVec (fun idx : Fin (R x * qt x) =>
        let p := finProdFinEquiv.symm idx
        valOfNat (bankWireGen (w x) (rt x) (hk x) (f x) (.bL p.1 p.2))) _root_.id))
    (gBR : Gen Γ (fun x =>
      valOfFinVec (fun idx : Fin (R x * qt x) =>
        let p := finProdFinEquiv.symm idx
        valOfNat (bankWireGen (w x) (rt x) (hk x) (f x) (.bR p.1 p.2))) _root_.id))
    (gAnc : Gen Γ (fun x =>
      valOfFinVec (fun g : Fin (Bank.BatchW.ancN (rt x).k (R x)) =>
        valOfNat (bankWireGen (w x) (rt x) (hk x) (f x) (.anc g))) _root_.id))
    (gSwL : Gen Γ (fun x => valOfFinVec (fun a => valOfBits (swLIdx x a)) _root_.id))
    (gSwR : Gen Γ (fun x => valOfFinVec (fun a => valOfBits (swRIdx x a)) _root_.id))
    (gEnL : Gen Γ (fun x => valOfFinVec (fun a => valOfFinVec (fun r => valOfBits (enL x a r)) _root_.id) _root_.id))
    (gEnR : Gen Γ (fun x => valOfFinVec (fun a => valOfFinVec (fun r => valOfBits (enR x a r)) _root_.id) _root_.id))
    (gNbrIdx : Gen Γ (fun x =>
      valOfFinVec (fun idx : Fin (R x * 3) =>
        let p := finProdFinEquiv.symm idx
        valOfNat (Bank.posIdx (rt x).k ((rt x).nbr p.1 p.2)).1) _root_.id)) :
    Gen Γ (fun x =>
      preCompValGen (w x) (oneTileC (h x) (qt x) (hqt x)) (rt x) (hk x)
        (swLIdx x) (swRIdx x) (enL x) (enR x) (f x)) :=
  emitBatchPreComp (K := K) hqt (rt := rt)
    (swLIdx := fun x a => hk x ▸ swLIdx x a)
    (swRIdx := fun x a => hk x ▸ swRIdx x a)
    (enL := enL) (enR := enR) (w := fun x b => bankWireGen (w x) (rt x) (hk x) (f x) b)
    gM gR gQt gH
    (congr gK (fun x => congrArg valOfNat (hk x).symm))
    hM hR hQt hH
    (Small.mono hPowK (fun x => by rw [hk x]))
    gPortA gPortB gInd gTA gTB gBL gBR gAnc
    (congr gSwL (fun x => valOfFinVec_sw_cast (hk x) (swLIdx x)))
    (congr gSwR (fun x => valOfFinVec_sw_cast (hk x) (swRIdx x)))
    gEnL gEnR gNbrIdx

private def emitPackedSupplyGen {Γ : GenCtx} {ι : Γ.X → Type*} [∀ x, DecidableEq (ι x)]
    {w : ∀ x, ι x → ℕ} {Lx M q H wd H' Rb qt hb Kb k Lr Lc Lin : Γ.X → ℕ}
    {W : ∀ x, Supply.Wires (ι x) (Lx x + M x) (q x) (H x) (wd x)}
    {τ : ∀ x, Fin (hb x) ≃ Bank.TileIdx (fun _ : Fin (H' x) => wd x) (qt x)}
    {rt : ∀ x, Bank.Router (Rb x) (hb x)} (hk : ∀ x, (rt x).k = k x)
    {swLIdx swRIdx : ∀ x, Fin (M x) → Fin (k x * 2 ^ k x) → Bool}
    {enL enR : ∀ x, Fin (M x) → Fin (Rb x) → Fin 3 → Bool}
    {f : ∀ x, Bank.BatchW (H' x) (fun _ => wd x) (M x) (Rb x) (qt x) (hb x) (Kb x)
        (Bank.BatchW.ancN (k x) (Rb x)) → ι x}
    {r : ∀ x, Fin (Rb x * qt x + Rb x * qt x) → ι x}
    {gExt : ∀ x, Bits (Fin (Lr x)) × Bits (Fin (Lin x)) → ι x}
    {lab : ∀ x, Fin (Lr x + Lc x + Lin x) → ι x}
    {ec : ∀ x, Bits (Fin (Lc x)) → ι x}
    {Wext : ∀ x, Bits (Fin (Lc x)) × Fin (Rb x * qt x + Rb x * qt x + 1) → ι x}
    {acc : ∀ x, ι x}
    {c : ∀ x, Fin (Rb x * qt x + Rb x * qt x) → ι x}
    {c₀ : ∀ x, ι x}
    {Q : ∀ x, Bits (Fin (Lr x + Lc x + Lin x)) →
      Matrix (Fin (Rb x * qt x + Rb x * qt x)) (Fin (Rb x * qt x + Rb x * qt x)) (ZMod 2)}
    (gM2 : Gen Γ (fun x => valOfNat (Rb x * qt x + Rb x * qt x)))
    (gLr : Gen Γ (fun x => valOfNat (Lr x)))
    (gLc : Gen Γ (fun x => valOfNat (Lc x)))
    (gLin : Gen Γ (fun x => valOfNat (Lin x)))
    (gHY : Gen Γ (fun x => gateListValOf (w x) (W x).hY))
    (gFwd : Gen Γ (fun x => gateListValOf (w x) (W x).fwd))
    (gPre : Gen Γ (fun x => preCompValGen (w x) (τ x) (rt x) (hk x) (swLIdx x) (swRIdx x) (enL x) (enR x) (f x)))
    (gR : Gen Γ (fun x => valOfFinVec (fun i => valOfNat (w x (r x i))) _root_.id))
    (gBankReg : Gen Γ (fun x => valOfFinVec (fun i => valOfNat (w x (Bank.BatchW.bankReg (f x) i))) _root_.id))
    (ggExt : Gen Γ (fun x => valOfFinVec (fun idx => valOfNat (w x (gExt x (Prop21.eIn (Lr x) (Lin x) idx)))) _root_.id))
    (gLab : Gen Γ (fun x => valOfFinVec (fun i => valOfNat (w x (lab x i))) _root_.id))
    (gec : Gen Γ (fun x => valOfFinVec (fun idx => valOfNat (w x (ec x (Prop21.bitsEquivFin (Lc x) idx)))) _root_.id))
    (gWext : Gen Γ (fun x => valOfFinVec (fun idx => valOfNat (w x (Wext x (Prop21.eOut (Lc x) (Rb x * qt x + Rb x * qt x + 1) idx)))) _root_.id))
    (gAcc : Gen Γ (fun x => valOfNat (w x (acc x))))
    (gC : Gen Γ (fun x => valOfFinVec (fun i => valOfNat (w x (c x i))) _root_.id))
    (gC0 : Gen Γ (fun x => valOfNat (w x (c₀ x))))
    (gQ : Gen Γ (fun x => valOfFinVec (fun idx => valOfZMod2Mat (Q x (Prop21.bitsEquivFin (Lr x + Lc x + Lin x) idx))) _root_.id)) :=
  emitPackedSupplyAssemble hk gM2 gLr gLc gLin gHY gFwd gPre gR gBankReg ggExt gLab gec gWext gAcc gC gC0 gQ

private abbrev packBankW0 (q : ℕ) (hq : 4095 ≤ q) (L m : ℕ) (hm : m < Depth.kk q)
    (b : Bank.BatchW (Prop21.hEv q (Depth.kk q - (m + 1))) (fun _ => wLevHC q (m + 1))
      (Prop21.Mgrp q (Depth.kk q - (m + 1))) (bankRC q (Depth.kk q - (m + 1)))
      (wLevHC q (m + 1)) (Prop21.hEv q (Depth.kk q - (m + 1))) 0
      (Bank.BatchW.ancN (levelRouterC q hq (Depth.kk q - (m + 1)) (by omega)).k
        (bankRC q (Depth.kk q - (m + 1))))) : ℕ :=
  bankWireGen (wRoot q L)
    (levelRouterC q hq (Depth.kk q - (m + 1)) (by omega))
    (levelRouterC_k q hq (Depth.kk q - (m + 1)) (by omega))
    ((packSupW q hq L m hm 0 0).bankMapC hq (by omega) hm) b

private abbrev packPreCompVal (q : ℕ) (hq : 4095 ≤ q) (L m : ℕ) (hm : m < Depth.kk q)
    (pub : PublicLevelData q) : Val :=
  preCompValGen (wRoot q L)
    (oneTileC (Prop21.hEv q (Depth.kk q - (m + 1))) (wLevHC q (m + 1)) (wLevHC_pos hq (m + 1)))
    (levelRouterC q hq (Depth.kk q - (m + 1)) (by omega))
    (levelRouterC_k q hq (Depth.kk q - (m + 1)) (by omega))
    (levelSwLIdxC q hq pub (Depth.kk q - (m + 1)) (by omega))
    (levelSwRIdxC q hq pub (Depth.kk q - (m + 1)) (by omega))
    (levelEnLC q hq pub (Depth.kk q - (m + 1)) (by omega))
    (levelEnRC q hq pub (Depth.kk q - (m + 1)) (by omega))
    ((packSupW q hq L m hm 0 0).bankMapC hq (by omega) hm)

private def packHoistVal (q : ℕ) (hq : 4095 ≤ q) (L m : ℕ) (hm : m < Depth.kk q)
    (pub : PublicLevelData q) : Val :=
  valOfPair
    (valOfPair
      (gateListValOf (wRoot q L) (packSupW q hq L m hm 0 0).supWC.hY)
      (gateListValOf (wRoot q L) (packSupW q hq L m hm 0 0).supWC.fwd))
    (packPreCompVal q hq L m hm pub)

private def packSlotQFn (q : ℕ) (hq : 4095 ≤ q) (L m : ℕ) (hm : m < Depth.kk q)
    (xs : Bits (Fin L) → Round.FDesc (polyWalshFamC q) (Depth.kk q + 1))
    (pub : PublicLevelData q)
    (pi : Fin (numPaths q (Depth.kk q - (m + 1))))
    (τ : Fin (2 ^ Round.hcL q (m + 1)))
    (u : Bits (Fin (selLr L + selLc L + (linAt q (Depth.kk q - (m + 1)) + 1)))) :
    Matrix (Fin (bankRC q (Depth.kk q - (m + 1)) * wLevHC q (m + 1) +
        bankRC q (Depth.kk q - (m + 1)) * wLevHC q (m + 1)))
      (Fin (bankRC q (Depth.kk q - (m + 1)) * wLevHC q (m + 1) +
        bankRC q (Depth.kk q - (m + 1)) * wLevHC q (m + 1))) (ZMod 2) :=
  let ch := descLevel_upto q hq pub (m + 1) (by omega) (by omega)
  Parity.blockQ (packBankMatC q hq pub (by omega) hm
    (packedSlotGC hq hm ch.mat (packPathProg q hq L m hm xs pi) (Prop21.colAtSlot q (m + 1) τ)) u)

private def packSlotQMatVal (q : ℕ) (hq : 4095 ≤ q) (L m : ℕ) (hm : m < Depth.kk q)
    (xs : Bits (Fin L) → Round.FDesc (polyWalshFamC q) (Depth.kk q + 1))
    (pub : PublicLevelData q)
    (pi : Fin (numPaths q (Depth.kk q - (m + 1))))
    (τ : Fin (2 ^ Round.hcL q (m + 1))) : Val :=
  valOfFinVec (fun idx : Fin (2 ^ (selLr L + selLc L + (linAt q (Depth.kk q - (m + 1)) + 1))) =>
    valOfZMod2Mat (packSlotQFn q hq L m hm xs pub pi τ (Prop21.bitsEquivFin _ idx))) _root_.id

private def packSupDesc (q : ℕ) (hq : 4095 ≤ q) (L m : ℕ) (hm : m < Depth.kk q)
    (xs : Bits (Fin L) → Round.FDesc (polyWalshFamC q) (Depth.kk q + 1))
    (pub : PublicLevelData q)
    (pi : Fin (numPaths q (Depth.kk q - (m + 1))))
    (τ : Fin (2 ^ Round.hcL q (m + 1))) (d : Fin 3) : CircuitDesc (SelRWC q L) :=
  let ch := descLevel_upto q hq pub (m + 1) (by omega) (by omega)
  (packSupW q hq L m hm τ d).packedSupplyDescC hq (by omega) hm pub
    (packedSlotGC hq hm ch.mat (packPathProg q hq L m hm xs pi) (Prop21.colAtSlot q (m + 1) τ))

private lemma packSupDesc_eq_idx (q : ℕ) (hq : 4095 ≤ q) (L m : ℕ) (hm : m < Depth.kk q)
    (xs : Bits (Fin L) → Round.FDesc (polyWalshFamC q) (Depth.kk q + 1))
    (pub : PublicLevelData q)
    (pi : Fin (numPaths q (Depth.kk q - (m + 1))))
    (τ : Fin (2 ^ Round.hcL q (m + 1))) (d : Fin 3) :
    packedSupplyDescIdx (packSupW q hq L m hm τ d).supWC
      (oneTileC (Prop21.hEv q (Depth.kk q - (m + 1))) (wLevHC q (m + 1)) (wLevHC_pos hq (m + 1)))
      (levelRouterC q hq (Depth.kk q - (m + 1)) (by omega))
      (levelRouterC_k q hq (Depth.kk q - (m + 1)) (by omega))
      (levelSwLIdxC q hq pub (Depth.kk q - (m + 1)) (by omega))
      (levelSwRIdxC q hq pub (Depth.kk q - (m + 1)) (by omega))
      (levelEnLC q hq pub (Depth.kk q - (m + 1)) (by omega))
      (levelEnRC q hq pub (Depth.kk q - (m + 1)) (by omega))
      ((packSupW q hq L m hm τ d).bankMapC hq (by omega) hm)
      ((packSupW q hq L m hm τ d).rParentBC (by omega) hm)
      (packSupW q hq L m hm τ d).gP
      (packSupW q hq L m hm τ d).labX
      (packSupW q hq L m hm τ d).corrEC
      (packSupW q hq L m hm τ d).corrW
      (packSupW q hq L m hm τ d).corrAcc
      (packSupW q hq L m hm τ d).corrC
      (packSupW q hq L m hm τ d).corrC0
      (packSlotQFn q hq L m hm xs pub pi τ) =
    packSupDesc q hq L m hm xs pub pi τ d := by
  unfold packSupDesc PackSupWiresC.packedSupplyDescC packSlotQFn; rfl

private def packWrapDesc (q : ℕ) (hq : 4095 ≤ q) (L m : ℕ) (hm : m < Depth.kk q)
    (xs : Bits (Fin L) → Round.FDesc (polyWalshFamC q) (Depth.kk q + 1))
    (pub : PublicLevelData q)
    (pi : Fin (numPaths q (Depth.kk q - (m + 1))))
    (τ : Fin (2 ^ Round.hcL q (m + 1))) (d : Fin 3)
    (dChild : CircuitDesc (SelRWC q L)) : CircuitDesc (SelRWC q L) :=
  let ch := descLevel_upto q hq pub (m + 1) (by omega) (by omega)
  (packSupW q hq L m hm τ d).packedChildWrapDesc hq (by omega) hm pub
    (packedSlotGC hq hm ch.mat (packPathProg q hq L m hm xs pi) (Prop21.colAtSlot q (m + 1) τ))
    dChild

/-- Helper: emit `portA` bank wire array for `emitPackBatchPre`. -/
private def emitPackBatchPortA {Γ : GenCtx} (E : Pass3Env Γ)
    {m : Γ.X → ℕ} (hm : ∀ x, m x < Depth.kk (E.V.q x))
    (gW : Gen Γ (fun x => valOfNat (wLevHC (E.V.q x) (m x + 1))))
    (gHEv : Gen Γ (fun x => valOfNat (Prop21.hEv (E.V.q x) (Depth.kk (E.V.q x) - (m x + 1)))))
    (gSWB : Gen Γ (fun x =>
      valOfNat ((levLayoutAt (E.V.q x) (E.V.L x) (Depth.kk (E.V.q x) - (m x + 1))).scrBase +
        nodeScrNC (E.V.q x) (m x + 1) (selLr (E.V.L x)) (selLc (E.V.L x))
          (linAt (E.V.q x) (Depth.kk (E.V.q x) - (m x + 1))) 0 +
        3 * (Prop21.qSz (E.V.q x) (Depth.kk (E.V.q x) - (m x + 1)) *
          Prop21.qSz (E.V.q x) (Depth.kk (E.V.q x) - (m x + 1))) +
        2 * Prop21.qSz (E.V.q x) (Depth.kk (E.V.q x) - (m x + 1)) +
        nTrHC (E.V.q x) (m x + 1) * (3 * (wLevHC (E.V.q x) (m x + 1) + wLevHC (E.V.q x) (m x + 1))))))
    (hHEv : Small Γ (fun x => Prop21.hEv (E.V.q x) (Depth.kk (E.V.q x) - (m x + 1))))
    (hW : Small Γ (fun x => wLevHC (E.V.q x) (m x + 1))) :
    Gen Γ (fun x =>
      valOfFinVec (fun idx : Fin (Prop21.hEv (E.V.q x) (Depth.kk (E.V.q x) - (m x + 1)) * wLevHC (E.V.q x) (m x + 1)) =>
        let p := finProdFinEquiv.symm idx
        valOfNat (packBankW0 (E.V.q x) (E.V.hq x) (E.V.L x) (m x) (hm x) (.portA p.1 p.2))) _root_.id) :=
  let gW2 := addNat gW gW
  let gRaw :=
    tabulate (fun x => Prop21.hEv (E.V.q x) (Depth.kk (E.V.q x) - (m x + 1)) * wLevHC (E.V.q x) (m x + 1))
      (fun x idx =>
        let p := finProdFinEquiv.symm idx
        valOfNat (wRoot (E.V.q x) (E.V.L x)
          ((packCallWiresOfNodeC (scrNFn (E.V.q x) (m x))
            (packNodeWiresAt (E.V.q x) (E.V.hq x) (E.V.L x) (m x) (hm x)) 0 0).toSupC.bankMapC
            (E.V.hq x) (by omega) (by have := hm x; omega) (.portA p.1 p.2))))
      (mulNat gHEv gW) (Small.mul hHEv hW)
      (let gE := divNat finIdx (liftFin gW)
       let gI := modNat finIdx (liftFin gW)
       let gBase := addNat (liftFin gSWB) (mulNat gE (liftFin gW2))
       congr (addNat gBase gI) (fun u =>
         congrArg valOfNat ((pack_sup_scr_offsets (E.V.q u.x) (E.V.hq u.x) (E.V.L u.x)
           (m u.x) (hm u.x) 0 0).2.2.2.2.2.2.2.2.1 ⟨u.i, u.hi⟩).symm))
  congr gRaw (fun x => by
    rw [valOfFinVec_id_left, valOfFinVec_id_eq]
    refine congrArg Val.arr (congrArg List.ofFn (funext fun idx => ?_))
    dsimp only [packBankW0, bankWireGen, packSupW]
    exact congrArg (fun b => valOfNat (wRoot (E.V.q x) (E.V.L x)
      ((packCallWiresOfNodeC (scrNFn (E.V.q x) (m x))
        (packNodeWiresAt (E.V.q x) (E.V.hq x) (E.V.L x) (m x) (hm x)) 0 0).toSupC.bankMapC
        (E.V.hq x) (by omega) (by have := hm x; omega) b)))
      (batchW_cast_portA (w := fun _ => wLevHC (E.V.q x) (m x + 1))
        (levelRouterC_k (E.V.q x) (E.V.hq x) (Depth.kk (E.V.q x) - (m x + 1)) (by have := hm x; omega))
        (finProdFinEquiv.symm idx).1 (finProdFinEquiv.symm idx).2).symm)

/-- Helper: emit `portB` bank wire array for `emitPackBatchPre`. -/
private def emitPackBatchPortB {Γ : GenCtx} (E : Pass3Env Γ)
    {m : Γ.X → ℕ} (hm : ∀ x, m x < Depth.kk (E.V.q x))
    (gW : Gen Γ (fun x => valOfNat (wLevHC (E.V.q x) (m x + 1))))
    (gHEv : Gen Γ (fun x => valOfNat (Prop21.hEv (E.V.q x) (Depth.kk (E.V.q x) - (m x + 1)))))
    (gSWB : Gen Γ (fun x =>
      valOfNat ((levLayoutAt (E.V.q x) (E.V.L x) (Depth.kk (E.V.q x) - (m x + 1))).scrBase +
        nodeScrNC (E.V.q x) (m x + 1) (selLr (E.V.L x)) (selLc (E.V.L x))
          (linAt (E.V.q x) (Depth.kk (E.V.q x) - (m x + 1))) 0 +
        3 * (Prop21.qSz (E.V.q x) (Depth.kk (E.V.q x) - (m x + 1)) *
          Prop21.qSz (E.V.q x) (Depth.kk (E.V.q x) - (m x + 1))) +
        2 * Prop21.qSz (E.V.q x) (Depth.kk (E.V.q x) - (m x + 1)) +
        nTrHC (E.V.q x) (m x + 1) * (3 * (wLevHC (E.V.q x) (m x + 1) + wLevHC (E.V.q x) (m x + 1))))))
    (hHEv : Small Γ (fun x => Prop21.hEv (E.V.q x) (Depth.kk (E.V.q x) - (m x + 1))))
    (hW : Small Γ (fun x => wLevHC (E.V.q x) (m x + 1))) :
    Gen Γ (fun x =>
      valOfFinVec (fun idx : Fin (Prop21.hEv (E.V.q x) (Depth.kk (E.V.q x) - (m x + 1)) * wLevHC (E.V.q x) (m x + 1)) =>
        let p := finProdFinEquiv.symm idx
        valOfNat (packBankW0 (E.V.q x) (E.V.hq x) (E.V.L x) (m x) (hm x) (.portB p.1 p.2))) _root_.id) :=
  let gW2 := addNat gW gW
  let gRaw :=
    tabulate (fun x => Prop21.hEv (E.V.q x) (Depth.kk (E.V.q x) - (m x + 1)) * wLevHC (E.V.q x) (m x + 1))
      (fun x idx =>
        let p := finProdFinEquiv.symm idx
        valOfNat (wRoot (E.V.q x) (E.V.L x)
          ((packCallWiresOfNodeC (scrNFn (E.V.q x) (m x))
            (packNodeWiresAt (E.V.q x) (E.V.hq x) (E.V.L x) (m x) (hm x)) 0 0).toSupC.bankMapC
            (E.V.hq x) (by omega) (by have := hm x; omega) (.portB p.1 p.2))))
      (mulNat gHEv gW) (Small.mul hHEv hW)
      (let gE := divNat finIdx (liftFin gW)
       let gI := modNat finIdx (liftFin gW)
       let gBase := addNat (liftFin gSWB) (mulNat gE (liftFin gW2))
       congr (addNat (addNat gBase (liftFin gW)) gI) (fun u =>
         congrArg valOfNat ((pack_sup_scr_offsets (E.V.q u.x) (E.V.hq u.x) (E.V.L u.x)
           (m u.x) (hm u.x) 0 0).2.2.2.2.2.2.2.2.2.1 ⟨u.i, u.hi⟩).symm))
  congr gRaw (fun x => by
    rw [valOfFinVec_id_left, valOfFinVec_id_eq]
    refine congrArg Val.arr (congrArg List.ofFn (funext fun idx => ?_))
    dsimp only [packBankW0, bankWireGen, packSupW]
    exact congrArg (fun b => valOfNat (wRoot (E.V.q x) (E.V.L x)
      ((packCallWiresOfNodeC (scrNFn (E.V.q x) (m x))
        (packNodeWiresAt (E.V.q x) (E.V.hq x) (E.V.L x) (m x) (hm x)) 0 0).toSupC.bankMapC
        (E.V.hq x) (by omega) (by have := hm x; omega) b)))
      (batchW_cast_portB (w := fun _ => wLevHC (E.V.q x) (m x + 1))
        (levelRouterC_k (E.V.q x) (E.V.hq x) (Depth.kk (E.V.q x) - (m x + 1)) (by have := hm x; omega))
        (finProdFinEquiv.symm idx).1 (finProdFinEquiv.symm idx).2).symm)

/-- Helper: emit `ind` bank wire array for `emitPackBatchPre`. -/
private def emitPackBatchInd {Γ : GenCtx} (E : Pass3Env Γ)
    {m : Γ.X → ℕ} (hm : ∀ x, m x < Depth.kk (E.V.q x))
    (gIndGB : Gen Γ (fun x =>
      valOfNat ((levLayoutAt (E.V.q x) (E.V.L x) (Depth.kk (E.V.q x) - (m x + 1))).scrBase +
        nodeScrNC (E.V.q x) (m x + 1) (selLr (E.V.L x)) (selLc (E.V.L x))
          (linAt (E.V.q x) (Depth.kk (E.V.q x) - (m x + 1))) 0 +
        regNLNC (Prop21.qSz (E.V.q x) (Depth.kk (E.V.q x) - (m x + 1)))
          (nTrHC (E.V.q x) (m x + 1)) (wLevHC (E.V.q x) (m x + 1)))))
    (gM_grp : Gen Γ (fun x => valOfNat (Prop21.Mgrp (E.V.q x) (Depth.kk (E.V.q x) - (m x + 1)))))
    (hM : Small Γ (fun x => Prop21.Mgrp (E.V.q x) (Depth.kk (E.V.q x) - (m x + 1)))) :
    Gen Γ (fun x =>
      valOfFinVec (fun a : Fin (Prop21.Mgrp (E.V.q x) (Depth.kk (E.V.q x) - (m x + 1))) =>
        valOfNat (packBankW0 (E.V.q x) (E.V.hq x) (E.V.L x) (m x) (hm x) (.ind a))) _root_.id) :=
  congr (iotaRange gIndGB gM_grp hM) (fun x =>
    congrArg (fun f => valOfFinVec f _root_.id) (funext fun a => by
      dsimp only [packBankW0, bankWireGen, packSupW]
      exact Eq.trans
        (congrArg valOfNat ((pack_sup_scr_offsets (E.V.q x) (E.V.hq x) (E.V.L x) (m x) (hm x) 0 0).2.2.2.2.2.2.2.1 a).symm)
        (congrArg (fun b => valOfNat (wRoot (E.V.q x) (E.V.L x)
          ((packCallWiresOfNodeC (scrNFn (E.V.q x) (m x))
            (packNodeWiresAt (E.V.q x) (E.V.hq x) (E.V.L x) (m x) (hm x)) 0 0).toSupC.bankMapC
            (E.V.hq x) (by omega) (by have := hm x; omega) b)))
          (batchW_cast_ind (w := fun _ => wLevHC (E.V.q x) (m x + 1))
            (levelRouterC_k (E.V.q x) (E.V.hq x) (Depth.kk (E.V.q x) - (m x + 1)) (by have := hm x; omega)) a).symm)))

/-- Helper: emit `tA` bank wire array for `emitPackBatchPre`. -/
private def emitPackBatchTA {Γ : GenCtx} (E : Pass3Env Γ)
    {m : Γ.X → ℕ} (hm : ∀ x, m x < Depth.kk (E.V.q x))
    (gBankB : Gen Γ (fun x =>
      valOfNat ((levLayoutAt (E.V.q x) (E.V.L x) (Depth.kk (E.V.q x) - (m x + 1))).scrBase +
        nodeScrNC (E.V.q x) (m x + 1) (selLr (E.V.L x)) (selLc (E.V.L x))
          (linAt (E.V.q x) (Depth.kk (E.V.q x) - (m x + 1))) 0 +
        regNLNC (Prop21.qSz (E.V.q x) (Depth.kk (E.V.q x) - (m x + 1)))
          (nTrHC (E.V.q x) (m x + 1)) (wLevHC (E.V.q x) (m x + 1)) +
        Prop21.Mgrp (E.V.q x) (Depth.kk (E.V.q x) - (m x + 1)))))
    (gHW : Gen Γ (fun x => valOfNat (Prop21.hEv (E.V.q x) (Depth.kk (E.V.q x) - (m x + 1)) * wLevHC (E.V.q x) (m x + 1))))
    (hHW : Small Γ (fun x => Prop21.hEv (E.V.q x) (Depth.kk (E.V.q x) - (m x + 1)) * wLevHC (E.V.q x) (m x + 1))) :
    Gen Γ (fun x =>
      valOfFinVec (fun idx : Fin (Prop21.hEv (E.V.q x) (Depth.kk (E.V.q x) - (m x + 1)) * wLevHC (E.V.q x) (m x + 1)) =>
        let p := finProdFinEquiv.symm idx
        valOfNat (packBankW0 (E.V.q x) (E.V.hq x) (E.V.L x) (m x) (hm x) (.tA p.1 p.2))) _root_.id) :=
  congr (iotaRange gBankB gHW hHW) (fun x =>
    congrArg (fun f => valOfFinVec f _root_.id) (funext fun idx => by
      dsimp only [packBankW0, bankWireGen, packSupW]
      exact Eq.trans
        (congrArg valOfNat ((pack_sup_scr_offsets (E.V.q x) (E.V.hq x) (E.V.L x) (m x) (hm x) 0 0).2.2.2.2.2.2.2.2.2.2.1 idx).symm)
        (congrArg (fun b => valOfNat (wRoot (E.V.q x) (E.V.L x)
          ((packCallWiresOfNodeC (scrNFn (E.V.q x) (m x))
            (packNodeWiresAt (E.V.q x) (E.V.hq x) (E.V.L x) (m x) (hm x)) 0 0).toSupC.bankMapC
            (E.V.hq x) (by omega) (by have := hm x; omega) b)))
          (batchW_cast_tA (w := fun _ => wLevHC (E.V.q x) (m x + 1))
            (levelRouterC_k (E.V.q x) (E.V.hq x) (Depth.kk (E.V.q x) - (m x + 1)) (by have := hm x; omega))
            (finProdFinEquiv.symm idx).1 (finProdFinEquiv.symm idx).2).symm)))

/-- Helper: emit `tB` bank wire array for `emitPackBatchPre`. -/
private def emitPackBatchTB {Γ : GenCtx} (E : Pass3Env Γ)
    {m : Γ.X → ℕ} (hm : ∀ x, m x < Depth.kk (E.V.q x))
    (gBankB : Gen Γ (fun x =>
      valOfNat ((levLayoutAt (E.V.q x) (E.V.L x) (Depth.kk (E.V.q x) - (m x + 1))).scrBase +
        nodeScrNC (E.V.q x) (m x + 1) (selLr (E.V.L x)) (selLc (E.V.L x))
          (linAt (E.V.q x) (Depth.kk (E.V.q x) - (m x + 1))) 0 +
        regNLNC (Prop21.qSz (E.V.q x) (Depth.kk (E.V.q x) - (m x + 1)))
          (nTrHC (E.V.q x) (m x + 1)) (wLevHC (E.V.q x) (m x + 1)) +
        Prop21.Mgrp (E.V.q x) (Depth.kk (E.V.q x) - (m x + 1)))))
    (gHW : Gen Γ (fun x => valOfNat (Prop21.hEv (E.V.q x) (Depth.kk (E.V.q x) - (m x + 1)) * wLevHC (E.V.q x) (m x + 1))))
    (hHW : Small Γ (fun x => Prop21.hEv (E.V.q x) (Depth.kk (E.V.q x) - (m x + 1)) * wLevHC (E.V.q x) (m x + 1))) :
    Gen Γ (fun x =>
      valOfFinVec (fun idx : Fin (Prop21.hEv (E.V.q x) (Depth.kk (E.V.q x) - (m x + 1)) * wLevHC (E.V.q x) (m x + 1)) =>
        let p := finProdFinEquiv.symm idx
        valOfNat (packBankW0 (E.V.q x) (E.V.hq x) (E.V.L x) (m x) (hm x) (.tB p.1 p.2))) _root_.id) :=
  congr (iotaRange (addNat gBankB gHW) gHW hHW) (fun x =>
    congrArg (fun f => valOfFinVec f _root_.id) (funext fun idx => by
      dsimp only [packBankW0, bankWireGen, packSupW]
      exact Eq.trans
        (congrArg valOfNat ((pack_sup_scr_offsets (E.V.q x) (E.V.hq x) (E.V.L x) (m x) (hm x) 0 0).2.2.2.2.2.2.2.2.2.2.2.1 idx).symm)
        (congrArg (fun b => valOfNat (wRoot (E.V.q x) (E.V.L x)
          ((packCallWiresOfNodeC (scrNFn (E.V.q x) (m x))
            (packNodeWiresAt (E.V.q x) (E.V.hq x) (E.V.L x) (m x) (hm x)) 0 0).toSupC.bankMapC
            (E.V.hq x) (by omega) (by have := hm x; omega) b)))
          (batchW_cast_tB (w := fun _ => wLevHC (E.V.q x) (m x + 1))
            (levelRouterC_k (E.V.q x) (E.V.hq x) (Depth.kk (E.V.q x) - (m x + 1)) (by have := hm x; omega))
            (finProdFinEquiv.symm idx).1 (finProdFinEquiv.symm idx).2).symm)))

/-- Helper: emit `bL` bank wire array for `emitPackBatchPre`. -/
private def emitPackBatchBL {Γ : GenCtx} (E : Pass3Env Γ)
    {m : Γ.X → ℕ} (hm : ∀ x, m x < Depth.kk (E.V.q x))
    (gBLB : Gen Γ (fun x =>
      valOfNat ((levLayoutAt (E.V.q x) (E.V.L x) (Depth.kk (E.V.q x) - (m x + 1))).scrBase +
        nodeScrNC (E.V.q x) (m x + 1) (selLr (E.V.L x)) (selLc (E.V.L x))
          (linAt (E.V.q x) (Depth.kk (E.V.q x) - (m x + 1))) 0 +
        regNLNC (Prop21.qSz (E.V.q x) (Depth.kk (E.V.q x) - (m x + 1)))
          (nTrHC (E.V.q x) (m x + 1)) (wLevHC (E.V.q x) (m x + 1)) +
        Prop21.Mgrp (E.V.q x) (Depth.kk (E.V.q x) - (m x + 1)) +
        2 * (Prop21.hEv (E.V.q x) (Depth.kk (E.V.q x) - (m x + 1)) * wLevHC (E.V.q x) (m x + 1)))))
    (gRbW : Gen Γ (fun x => valOfNat (bankRC (E.V.q x) (Depth.kk (E.V.q x) - (m x + 1)) * wLevHC (E.V.q x) (m x + 1))))
    (hRbW : Small Γ (fun x => bankRC (E.V.q x) (Depth.kk (E.V.q x) - (m x + 1)) * wLevHC (E.V.q x) (m x + 1))) :
    Gen Γ (fun x =>
      valOfFinVec (fun idx : Fin (bankRC (E.V.q x) (Depth.kk (E.V.q x) - (m x + 1)) * wLevHC (E.V.q x) (m x + 1)) =>
        let p := finProdFinEquiv.symm idx
        valOfNat (packBankW0 (E.V.q x) (E.V.hq x) (E.V.L x) (m x) (hm x) (.bL p.1 p.2))) _root_.id) :=
  congr (iotaRange gBLB gRbW hRbW) (fun x =>
    congrArg (fun f => valOfFinVec f _root_.id) (funext fun idx => by
      dsimp only [packBankW0, bankWireGen, packSupW]
      exact Eq.trans
        (congrArg valOfNat ((pack_sup_scr_offsets (E.V.q x) (E.V.hq x) (E.V.L x) (m x) (hm x) 0 0).2.2.2.2.2.2.2.2.2.2.2.2.1 idx).symm)
        (congrArg (fun b => valOfNat (wRoot (E.V.q x) (E.V.L x)
          ((packCallWiresOfNodeC (scrNFn (E.V.q x) (m x))
            (packNodeWiresAt (E.V.q x) (E.V.hq x) (E.V.L x) (m x) (hm x)) 0 0).toSupC.bankMapC
            (E.V.hq x) (by omega) (by have := hm x; omega) b)))
          (batchW_cast_bL (w := fun _ => wLevHC (E.V.q x) (m x + 1))
            (levelRouterC_k (E.V.q x) (E.V.hq x) (Depth.kk (E.V.q x) - (m x + 1)) (by have := hm x; omega))
            (finProdFinEquiv.symm idx).1 (finProdFinEquiv.symm idx).2).symm)))

/-- Helper: emit `bR` bank wire array for `emitPackBatchPre`. -/
private def emitPackBatchBR {Γ : GenCtx} (E : Pass3Env Γ)
    {m : Γ.X → ℕ} (hm : ∀ x, m x < Depth.kk (E.V.q x))
    (gBLB : Gen Γ (fun x =>
      valOfNat ((levLayoutAt (E.V.q x) (E.V.L x) (Depth.kk (E.V.q x) - (m x + 1))).scrBase +
        nodeScrNC (E.V.q x) (m x + 1) (selLr (E.V.L x)) (selLc (E.V.L x))
          (linAt (E.V.q x) (Depth.kk (E.V.q x) - (m x + 1))) 0 +
        regNLNC (Prop21.qSz (E.V.q x) (Depth.kk (E.V.q x) - (m x + 1)))
          (nTrHC (E.V.q x) (m x + 1)) (wLevHC (E.V.q x) (m x + 1)) +
        Prop21.Mgrp (E.V.q x) (Depth.kk (E.V.q x) - (m x + 1)) +
        2 * (Prop21.hEv (E.V.q x) (Depth.kk (E.V.q x) - (m x + 1)) * wLevHC (E.V.q x) (m x + 1)))))
    (gRbW : Gen Γ (fun x => valOfNat (bankRC (E.V.q x) (Depth.kk (E.V.q x) - (m x + 1)) * wLevHC (E.V.q x) (m x + 1))))
    (hRbW : Small Γ (fun x => bankRC (E.V.q x) (Depth.kk (E.V.q x) - (m x + 1)) * wLevHC (E.V.q x) (m x + 1))) :
    Gen Γ (fun x =>
      valOfFinVec (fun idx : Fin (bankRC (E.V.q x) (Depth.kk (E.V.q x) - (m x + 1)) * wLevHC (E.V.q x) (m x + 1)) =>
        let p := finProdFinEquiv.symm idx
        valOfNat (packBankW0 (E.V.q x) (E.V.hq x) (E.V.L x) (m x) (hm x) (.bR p.1 p.2))) _root_.id) :=
  congr (iotaRange (addNat gBLB gRbW) gRbW hRbW) (fun x =>
    congrArg (fun f => valOfFinVec f _root_.id) (funext fun idx => by
      dsimp only [packBankW0, bankWireGen, packSupW]
      exact Eq.trans
        (congrArg valOfNat ((pack_sup_scr_offsets (E.V.q x) (E.V.hq x) (E.V.L x) (m x) (hm x) 0 0).2.2.2.2.2.2.2.2.2.2.2.2.2.1 idx).symm)
        (congrArg (fun b => valOfNat (wRoot (E.V.q x) (E.V.L x)
          ((packCallWiresOfNodeC (scrNFn (E.V.q x) (m x))
            (packNodeWiresAt (E.V.q x) (E.V.hq x) (E.V.L x) (m x) (hm x)) 0 0).toSupC.bankMapC
            (E.V.hq x) (by omega) (by have := hm x; omega) b)))
          (batchW_cast_bR (w := fun _ => wLevHC (E.V.q x) (m x + 1))
            (levelRouterC_k (E.V.q x) (E.V.hq x) (Depth.kk (E.V.q x) - (m x + 1)) (by have := hm x; omega))
            (finProdFinEquiv.symm idx).1 (finProdFinEquiv.symm idx).2).symm)))

private lemma valOfFinVec_anc_cast {h M R qt K k1 k2 : ℕ} {w : Fin h → ℕ} {ι : Type*}
    (wf : ι → ℕ) (bm : Bank.BatchW h w M R qt h K (Bank.BatchW.ancN k2 R) → ι)
    (hk : k1 = k2) (base : ℕ)
    (hoff : ∀ g : Fin (Bank.BatchW.ancN k2 R), wf (bm (.anc g)) = base + g.1) :
    valOfFinVec (fun g : Fin (Bank.BatchW.ancN k2 R) => valOfNat (base + g.1)) _root_.id =
    valOfFinVec (fun g : Fin (Bank.BatchW.ancN k1 R) =>
      valOfNat (wf (bm (hk ▸ (.anc g : Bank.BatchW h w M R qt h K (Bank.BatchW.ancN k1 R)))))) _root_.id := by
  subst hk
  exact congrArg (fun f => valOfFinVec f _root_.id) (funext fun g => congrArg valOfNat (hoff g).symm)

/-- Helper: emit `anc` bank wire array for `emitPackBatchPre`. -/
private def emitPackBatchAnc {Γ : GenCtx} (E : Pass3Env Γ)
    {m : Γ.X → ℕ} (hm : ∀ x, m x < Depth.kk (E.V.q x))
    (gBLB : Gen Γ (fun x =>
      valOfNat ((levLayoutAt (E.V.q x) (E.V.L x) (Depth.kk (E.V.q x) - (m x + 1))).scrBase +
        nodeScrNC (E.V.q x) (m x + 1) (selLr (E.V.L x)) (selLc (E.V.L x))
          (linAt (E.V.q x) (Depth.kk (E.V.q x) - (m x + 1))) 0 +
        regNLNC (Prop21.qSz (E.V.q x) (Depth.kk (E.V.q x) - (m x + 1)))
          (nTrHC (E.V.q x) (m x + 1)) (wLevHC (E.V.q x) (m x + 1)) +
        Prop21.Mgrp (E.V.q x) (Depth.kk (E.V.q x) - (m x + 1)) +
        2 * (Prop21.hEv (E.V.q x) (Depth.kk (E.V.q x) - (m x + 1)) * wLevHC (E.V.q x) (m x + 1)))))
    (gRbW : Gen Γ (fun x => valOfNat (bankRC (E.V.q x) (Depth.kk (E.V.q x) - (m x + 1)) * wLevHC (E.V.q x) (m x + 1))))
    (gNA : Gen Γ (fun x => valOfNat (Bank.BatchW.ancN (bankKC (E.V.q x) (Depth.kk (E.V.q x) - (m x + 1)))
      (bankRC (E.V.q x) (Depth.kk (E.V.q x) - (m x + 1))))))
    (hNA : Small Γ (fun x => Bank.BatchW.ancN (bankKC (E.V.q x) (Depth.kk (E.V.q x) - (m x + 1)))
      (bankRC (E.V.q x) (Depth.kk (E.V.q x) - (m x + 1))))) :
    Gen Γ (fun x =>
      valOfFinVec (fun g : Fin (Bank.BatchW.ancN (levelRouterC (E.V.q x) (E.V.hq x) (Depth.kk (E.V.q x) - (m x + 1)) (by have := hm x; omega)).k
          (bankRC (E.V.q x) (Depth.kk (E.V.q x) - (m x + 1)))) =>
        valOfNat (packBankW0 (E.V.q x) (E.V.hq x) (E.V.L x) (m x) (hm x) (.anc g))) _root_.id) :=
  congr (iotaRange (addNat gBLB (addNat gRbW gRbW)) gNA hNA) (fun x => by
    unfold packBankW0 bankWireGen packSupW
    exact valOfFinVec_anc_cast (wRoot (E.V.q x) (E.V.L x))
      ((packCallWiresOfNodeC (scrNFn (E.V.q x) (m x))
        (packNodeWiresAt (E.V.q x) (E.V.hq x) (E.V.L x) (m x) (hm x)) 0 0).toSupC.bankMapC
        (E.V.hq x) (by omega) (by have := hm x; omega))
      (levelRouterC_k (E.V.q x) (E.V.hq x) (Depth.kk (E.V.q x) - (m x + 1)) (by have := hm x; omega))
      _
      (pack_sup_scr_offsets (E.V.q x) (E.V.hq x) (E.V.L x) (m x) (hm x) 0 0).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1)

/-- Helper: emit router neighbor index array for `emitPackBatchPre`. -/
private def emitPackNbrIdx {Γ : GenCtx} (E : Pass3Env Γ)
    {m : Γ.X → ℕ} (hm : ∀ x, m x < Depth.kk (E.V.q x))
    (gJ : Gen Γ (fun x => valOfNat (Depth.kk (E.V.q x) - (m x + 1))))
    (gRb : Gen Γ (fun x => valOfNat (bankRC (E.V.q x) (Depth.kk (E.V.q x) - (m x + 1)))))
    (gPowK : Gen Γ (fun x => valOfNat (2 ^ bankKC (E.V.q x) (Depth.kk (E.V.q x) - (m x + 1)))))
    (gHEv : Gen Γ (fun x => valOfNat (Prop21.hEv (E.V.q x) (Depth.kk (E.V.q x) - (m x + 1)))))
    (hRb : Small Γ (fun x => bankRC (E.V.q x) (Depth.kk (E.V.q x) - (m x + 1)))) :
    Gen Γ (fun x =>
      let hj : Depth.kk (E.V.q x) - (m x + 1) < Depth.kk (E.V.q x) := by have := hm x; omega
      valOfFinVec (fun idx : Fin (bankRC (E.V.q x) (Depth.kk (E.V.q x) - (m x + 1)) * 3) =>
        let p := finProdFinEquiv.symm idx
        valOfNat (Bank.posIdx (levelRouterC (E.V.q x) (E.V.hq x) (Depth.kk (E.V.q x) - (m x + 1)) hj).k
          ((levelRouterC (E.V.q x) (E.V.hq x) (Depth.kk (E.V.q x) - (m x + 1)) hj).nbr p.1 p.2)).1) _root_.id) :=
  have hR3 : Small Γ (fun x => bankRC (E.V.q x) (Depth.kk (E.V.q x) - (m x + 1)) * 3) :=
    Small.of_le_mul 3 hRb (fun _ => by omega)
  congr
    (tabulate (fun x => bankRC (E.V.q x) (Depth.kk (E.V.q x) - (m x + 1)) * 3)
      (fun x idx =>
        let hj : Depth.kk (E.V.q x) - (m x + 1) < Depth.kk (E.V.q x) := by have := hm x; omega
        let p := finProdFinEquiv.symm idx
        valOfNat (Bank.posIdx (levelRouterC (E.V.q x) (E.V.hq x) (Depth.kk (E.V.q x) - (m x + 1)) hj).k
          ((levelRouterC (E.V.q x) (E.V.hq x) (Depth.kk (E.V.q x) - (m x + 1)) hj).nbr p.1 p.2)).1)
      (mulNat gRb (constNat 3)) hR3
      (let gR := divNat finIdx (constNat 3)
       let gAbove := leNat (constNat U0_det) (depthUU (liftFin E.V.gQ) (liftFin gJ))
       congr (ite gAbove (modNat gR (liftFin gPowK)) (modNat gR (liftFin gHEv))) (fun u => by
         have hj : Depth.kk (E.V.q u.x) - (m u.x + 1) < Depth.kk (E.V.q u.x) := by have := hm u.x; omega
         have hk := levelRouterC_k (E.V.q u.x) (E.V.hq u.x) (Depth.kk (E.V.q u.x) - (m u.x + 1)) hj
         have hnbr := levelRouterC_nbr_val (E.V.hq u.x) hj
           (finProdFinEquiv.symm (⟨u.i, u.hi⟩ : Fin (bankRC _ _ * 3))).1
           (finProdFinEquiv.symm (⟨u.i, u.hi⟩ : Fin (bankRC _ _ * 3))).2
         have hgen : ∀ (k1 : ℕ) (hk1 : k1 = bankKC (E.V.q u.x) (Depth.kk (E.V.q u.x) - (m u.x + 1)))
             (v : Fin k1 → Bool),
             (Bank.posIdx k1 v).1 = (Bank.posIdx (bankKC (E.V.q u.x) (Depth.kk (E.V.q u.x) - (m u.x + 1))) (hk1 ▸ v)).1 := by
           rintro k1 rfl v; rfl
         have hr : (finProdFinEquiv.symm (⟨u.i, u.hi⟩ : Fin (bankRC (E.V.q u.x) (Depth.kk (E.V.q u.x) - (m u.x + 1)) * 3))).1.1 = u.i / 3 := rfl
         dsimp only
         rw [hgen _ hk, hnbr, hr]
         by_cases hU : U0_det ≤ Depth.uu (E.V.q u.x) (Depth.kk (E.V.q u.x) - (m u.x + 1)) <;> simp [hU])))
    (fun _ => by rw [valOfFinVec_id_left, valOfFinVec_id_eq])

/-- Bundled level-`m` primary generators for packed height `m + 1`, keeping every packed emitter
shallow (≤ 18 `let` bindings). -/
private structure PackLevGens1 {Γ : GenCtx} (E : Pass3Env Γ) (m : Γ.X → ℕ)
    (hm : ∀ x, m x < Depth.kk (E.V.q x)) where
  gH : Gen Γ (fun x => valOfNat (m x + 1))
  gJ : Gen Γ (fun x => valOfNat (Depth.kk (E.V.q x) - (m x + 1)))
  gLr : Gen Γ (fun x => valOfNat (selLr (E.V.L x)))
  gLc : Gen Γ (fun x => valOfNat (selLc (E.V.L x)))
  gLin : Gen Γ (fun x => valOfNat (linAt (E.V.q x) (Depth.kk (E.V.q x) - (m x + 1))))
  gTW : Gen Γ (fun x => valOfNat (levLayoutAt (E.V.q x) (E.V.L x) (Depth.kk (E.V.q x) - (m x + 1))).targWBase)
  gTD : Gen Γ (fun x => valOfNat (levLayoutAt (E.V.q x) (E.V.L x) (Depth.kk (E.V.q x) - (m x + 1))).targDBase)
  gAdj : Gen Γ (fun x => valOfNat (levLayoutAt (E.V.q x) (E.V.L x) (Depth.kk (E.V.q x) - (m x + 1))).adj)
  gResB : Gen Γ (fun x => valOfNat (levLayoutAt (E.V.q x) (E.V.L x) (Depth.kk (E.V.q x) - (m x + 1))).resBase)
  gScrB : Gen Γ (fun x => valOfNat (levLayoutAt (E.V.q x) (E.V.L x) (Depth.kk (E.V.q x) - (m x + 1))).scrBase)
  gLabIn : Gen Γ (fun x => Val.arr ((levLayoutAt (E.V.q x) (E.V.L x) (Depth.kk (E.V.q x) - (m x + 1))).labIn.map valOfNat))
  gRb : Gen Γ (fun x => valOfNat (bankRC (E.V.q x) (Depth.kk (E.V.q x) - (m x + 1))))
  gK : Gen Γ (fun x => valOfNat (bankKC (E.V.q x) (Depth.kk (E.V.q x) - (m x + 1))))
  gSwL : Gen Γ (fun x => valOfFinVec (fun a => valOfBits (levelSwLIdxC (E.V.q x) (E.V.hq x) (E.V.pub x) (Depth.kk (E.V.q x) - (m x + 1)) (by have := hm x; omega) a)) _root_.id)
  gSwR : Gen Γ (fun x => valOfFinVec (fun a => valOfBits (levelSwRIdxC (E.V.q x) (E.V.hq x) (E.V.pub x) (Depth.kk (E.V.q x) - (m x + 1)) (by have := hm x; omega) a)) _root_.id)
  gEnL : Gen Γ (fun x => valOfFinVec (fun a => valOfFinVec (fun r => valOfBits (levelEnLC (E.V.q x) (E.V.hq x) (E.V.pub x) (Depth.kk (E.V.q x) - (m x + 1)) (by have := hm x; omega) a r)) _root_.id) _root_.id)
  gEnR : Gen Γ (fun x => valOfFinVec (fun a => valOfFinVec (fun r => valOfBits (levelEnRC (E.V.q x) (E.V.hq x) (E.V.pub x) (Depth.kk (E.V.q x) - (m x + 1)) (by have := hm x; omega) a r)) _root_.id) _root_.id)
  gW : Gen Γ (fun x => valOfNat (wLevHC (E.V.q x) (m x + 1)))
  gQS : Gen Γ (fun x => valOfNat (Prop21.qSz (E.V.q x) (Depth.kk (E.V.q x) - (m x + 1))))
  gNTr : Gen Γ (fun x => valOfNat (nTrHC (E.V.q x) (m x + 1)))
  gWW4 : Gen Γ (fun x => valOfNat (ww4Card (CompileV3.gridExpC (E.V.q x)) (Round.hcL (E.V.q x)) (Round.jcL (E.V.q x)) (m x + 1)))
  gM_grp : Gen Γ (fun x => valOfNat (Prop21.Mgrp (E.V.q x) (Depth.kk (E.V.q x) - (m x + 1))))
  gHEv : Gen Γ (fun x => valOfNat (Prop21.hEv (E.V.q x) (Depth.kk (E.V.q x) - (m x + 1))))

private def mkPackLevGens1 {Γ : GenCtx} (E : Pass3Env Γ)
    {m : Γ.X → ℕ} (hm : ∀ x, m x < Depth.kk (E.V.q x))
    (gM : Gen Γ (fun x => valOfNat (m x))) : PackLevGens1 E m hm :=
  let gQ := E.V.gQ
  let gH := addNat gM (constNat 1)
  let gJ := subNat (depthKK gQ) gH
  let gLy : Gen Γ (fun x => levLayoutVal (levLayoutAt (E.V.q x) (E.V.L x) (Depth.kk (E.V.q x) - (m x + 1)))) :=
    congr (getValD E.gLayoutTab gJ) (fun x => by rw [valGetD_valOfFinVec _ _ _ (by have := hm x; omega)]; rfl)
  let gBInfo : Gen Γ (fun x => Gen.levelBankInfoVal (E.V.q x) (E.V.hq x) (E.V.pub x)
      (Depth.kk (E.V.q x) - (m x + 1)) (by have := hm x; omega)) :=
    congr (getValD E.gBankTab gJ) (fun x => by
      unfold allBankInfoVal; rw [valGetD_valOfFinVec _ _ _ (by have := hm x; omega)]; rfl)
  have hq := small_selView_q E.V
  have hj : ∀ x, Depth.kk (E.V.q x) - (m x + 1) < Depth.kk (E.V.q x) := fun x => by have := hm x; omega
  have hM := small_selView_Mgrp E.V hj
  { gH := gH
    gJ := gJ
    gLr := congr (divNat (addNat E.V.gL (constNat 1)) (constNat 2)) (fun _ => rfl)
    gLc := congr (divNat E.V.gL (constNat 2)) (fun _ => rfl)
    gLin := congr (getValD E.gLinTab gJ) (fun x => by rw [valGetD_valOfFinVec _ _ _ (by have := hm x; omega)]; rfl)
    gTW := congr (getValD gLy (constNat 0)) (fun x => (levLayoutVal_getArrD _).1)
    gTD := congr (getValD gLy (constNat 1)) (fun x => (levLayoutVal_getArrD _).2.1)
    gAdj := congr (getValD gLy (constNat 3)) (fun x => (levLayoutVal_getArrD _).2.2.2.1)
    gResB := congr (getValD gLy (constNat 5)) (fun x => (levLayoutVal_getArrD _).2.2.2.2.2.1)
    gScrB := congr (getValD gLy (constNat 6)) (fun x => (levLayoutVal_getArrD _).2.2.2.2.2.2.1)
    gLabIn := congr (getValD gLy (constNat 7)) (fun x => (levLayoutVal_getArrD _).2.2.2.2.2.2.2)
    gRb := congr (getValD gBInfo (constNat 0)) (fun x => (levelBankInfoVal_fields (E.V.hq x) (E.V.pub x) (hj x)).1)
    gK := congr (getValD gBInfo (constNat 1)) (fun x => (levelBankInfoVal_fields (E.V.hq x) (E.V.pub x) (hj x)).2.1)
    gSwL := congr (getValD gBInfo (constNat 3)) (fun x => (levelBankInfoVal_fields (E.V.hq x) (E.V.pub x) (hj x)).2.2.1)
    gSwR := congr (getValD gBInfo (constNat 4)) (fun x => (levelBankInfoVal_fields (E.V.hq x) (E.V.pub x) (hj x)).2.2.2.1)
    gEnL := congr (getValD gBInfo (constNat 5)) (fun x => (levelBankInfoVal_fields (E.V.hq x) (E.V.pub x) (hj x)).2.2.2.2.1)
    gEnR := congr (getValD gBInfo (constNat 6)) (fun x => (levelBankInfoVal_fields (E.V.hq x) (E.V.pub x) (hj x)).2.2.2.2.2)
    gW := congr (getValD E.gWLevTab gM) (fun x => by rw [valGetD_valOfFinVec _ _ (m x) (by have := hm x; omega)]; rfl)
    gQS := Gen.qSz gQ gJ
    gNTr := genNTrHC gQ gH hq
    gWW4 := congr (getValD E.gWW4Tab gH) (fun x => by rw [valGetD_valOfFinVec _ _ (m x + 1) (by have := hm x; omega)]; rfl)
    gM_grp := congr (shiftLNat (constNat 1) (Gen.gExp gQ gJ) (Small.mono hM (fun _ => le_of_lt Nat.lt_two_pow_self)))
      (fun x => by simp [Prop21.Mgrp])
    gHEv := Gen.hEv gQ gJ hq }

/-- Bundled level-`m` derived offset generators for packed height `m + 1`. -/
private structure PackLevGens2 {Γ : GenCtx} (E : Pass3Env Γ) (m : Γ.X → ℕ)
    (hm : ∀ x, m x < Depth.kk (E.V.q x)) where
  gRbW : Gen Γ (fun x => valOfNat (bankRC (E.V.q x) (Depth.kk (E.V.q x) - (m x + 1)) * wLevHC (E.V.q x) (m x + 1)))
  gMP : Gen Γ (fun x => valOfNat (bankRC (E.V.q x) (Depth.kk (E.V.q x) - (m x + 1)) * wLevHC (E.V.q x) (m x + 1) +
    bankRC (E.V.q x) (Depth.kk (E.V.q x) - (m x + 1)) * wLevHC (E.V.q x) (m x + 1)))
  gHW : Gen Γ (fun x => valOfNat (Prop21.hEv (E.V.q x) (Depth.kk (E.V.q x) - (m x + 1)) * wLevHC (E.V.q x) (m x + 1)))
  gPowLr : Gen Γ (fun x => valOfNat (2 ^ selLr (E.V.L x)))
  gPowLc : Gen Γ (fun x => valOfNat (2 ^ selLc (E.V.L x)))
  gPowLin1 : Gen Γ (fun x => valOfNat (2 ^ (linAt (E.V.q x) (Depth.kk (E.V.q x) - (m x + 1)) + 1)))
  gPowK : Gen Γ (fun x => valOfNat (2 ^ bankKC (E.V.q x) (Depth.kk (E.V.q x) - (m x + 1))))
  gNA : Gen Γ (fun x => valOfNat (Bank.BatchW.ancN (bankKC (E.V.q x) (Depth.kk (E.V.q x) - (m x + 1)))
    (bankRC (E.V.q x) (Depth.kk (E.V.q x) - (m x + 1)))))
  gCallB : Gen Γ (fun x => valOfNat ((levLayoutAt (E.V.q x) (E.V.L x) (Depth.kk (E.V.q x) - (m x + 1))).scrBase +
    nodeScrNC (E.V.q x) (m x + 1) (selLr (E.V.L x)) (selLc (E.V.L x))
      (linAt (E.V.q x) (Depth.kk (E.V.q x) - (m x + 1))) 0))
  gSWB : Gen Γ (fun x => valOfNat ((levLayoutAt (E.V.q x) (E.V.L x) (Depth.kk (E.V.q x) - (m x + 1))).scrBase +
    nodeScrNC (E.V.q x) (m x + 1) (selLr (E.V.L x)) (selLc (E.V.L x))
      (linAt (E.V.q x) (Depth.kk (E.V.q x) - (m x + 1))) 0 +
    3 * (Prop21.qSz (E.V.q x) (Depth.kk (E.V.q x) - (m x + 1)) * Prop21.qSz (E.V.q x) (Depth.kk (E.V.q x) - (m x + 1))) +
    2 * Prop21.qSz (E.V.q x) (Depth.kk (E.V.q x) - (m x + 1)) +
    nTrHC (E.V.q x) (m x + 1) * (3 * (wLevHC (E.V.q x) (m x + 1) + wLevHC (E.V.q x) (m x + 1)))))
  gIndGB : Gen Γ (fun x => valOfNat ((levLayoutAt (E.V.q x) (E.V.L x) (Depth.kk (E.V.q x) - (m x + 1))).scrBase +
    nodeScrNC (E.V.q x) (m x + 1) (selLr (E.V.L x)) (selLc (E.V.L x))
      (linAt (E.V.q x) (Depth.kk (E.V.q x) - (m x + 1))) 0 +
    regNLNC (Prop21.qSz (E.V.q x) (Depth.kk (E.V.q x) - (m x + 1)))
      (nTrHC (E.V.q x) (m x + 1)) (wLevHC (E.V.q x) (m x + 1))))
  gBankB : Gen Γ (fun x => valOfNat ((levLayoutAt (E.V.q x) (E.V.L x) (Depth.kk (E.V.q x) - (m x + 1))).scrBase +
    nodeScrNC (E.V.q x) (m x + 1) (selLr (E.V.L x)) (selLc (E.V.L x))
      (linAt (E.V.q x) (Depth.kk (E.V.q x) - (m x + 1))) 0 +
    regNLNC (Prop21.qSz (E.V.q x) (Depth.kk (E.V.q x) - (m x + 1)))
      (nTrHC (E.V.q x) (m x + 1)) (wLevHC (E.V.q x) (m x + 1)) +
    Prop21.Mgrp (E.V.q x) (Depth.kk (E.V.q x) - (m x + 1))))
  gBLB : Gen Γ (fun x => valOfNat ((levLayoutAt (E.V.q x) (E.V.L x) (Depth.kk (E.V.q x) - (m x + 1))).scrBase +
    nodeScrNC (E.V.q x) (m x + 1) (selLr (E.V.L x)) (selLc (E.V.L x))
      (linAt (E.V.q x) (Depth.kk (E.V.q x) - (m x + 1))) 0 +
    regNLNC (Prop21.qSz (E.V.q x) (Depth.kk (E.V.q x) - (m x + 1)))
      (nTrHC (E.V.q x) (m x + 1)) (wLevHC (E.V.q x) (m x + 1)) +
    Prop21.Mgrp (E.V.q x) (Depth.kk (E.V.q x) - (m x + 1)) +
    2 * (Prop21.hEv (E.V.q x) (Depth.kk (E.V.q x) - (m x + 1)) * wLevHC (E.V.q x) (m x + 1))))
  gCorrB : Gen Γ (fun x => valOfNat ((levLayoutAt (E.V.q x) (E.V.L x) (Depth.kk (E.V.q x) - (m x + 1))).scrBase +
    nodeScrNC (E.V.q x) (m x + 1) (selLr (E.V.L x)) (selLc (E.V.L x))
      (linAt (E.V.q x) (Depth.kk (E.V.q x) - (m x + 1))) 0 +
    regNLNC (Prop21.qSz (E.V.q x) (Depth.kk (E.V.q x) - (m x + 1)))
      (nTrHC (E.V.q x) (m x + 1)) (wLevHC (E.V.q x) (m x + 1)) +
    Prop21.Mgrp (E.V.q x) (Depth.kk (E.V.q x) - (m x + 1)) +
    packBankScrNC (E.V.q x) (Depth.kk (E.V.q x) - (m x + 1))
      (wLevHC (E.V.q x) (m x + 1)) (bankRC (E.V.q x) (Depth.kk (E.V.q x) - (m x + 1)))
      (Bank.BatchW.ancN (bankKC (E.V.q x) (Depth.kk (E.V.q x) - (m x + 1)))
        (bankRC (E.V.q x) (Depth.kk (E.V.q x) - (m x + 1))))))
  gCorrAccB : Gen Γ (fun x => valOfNat ((levLayoutAt (E.V.q x) (E.V.L x) (Depth.kk (E.V.q x) - (m x + 1))).scrBase +
    nodeScrNC (E.V.q x) (m x + 1) (selLr (E.V.L x)) (selLc (E.V.L x))
      (linAt (E.V.q x) (Depth.kk (E.V.q x) - (m x + 1))) 0 +
    regNLNC (Prop21.qSz (E.V.q x) (Depth.kk (E.V.q x) - (m x + 1)))
      (nTrHC (E.V.q x) (m x + 1)) (wLevHC (E.V.q x) (m x + 1)) +
    Prop21.Mgrp (E.V.q x) (Depth.kk (E.V.q x) - (m x + 1)) +
    packBankScrNC (E.V.q x) (Depth.kk (E.V.q x) - (m x + 1))
      (wLevHC (E.V.q x) (m x + 1)) (bankRC (E.V.q x) (Depth.kk (E.V.q x) - (m x + 1)))
      (Bank.BatchW.ancN (bankKC (E.V.q x) (Depth.kk (E.V.q x) - (m x + 1)))
        (bankRC (E.V.q x) (Depth.kk (E.V.q x) - (m x + 1)))) +
    2 ^ selLc (E.V.L x) +
    2 ^ selLc (E.V.L x) * (bankRC (E.V.q x) (Depth.kk (E.V.q x) - (m x + 1)) * wLevHC (E.V.q x) (m x + 1) +
      bankRC (E.V.q x) (Depth.kk (E.V.q x) - (m x + 1)) * wLevHC (E.V.q x) (m x + 1) + 1)))
  gGChB : Gen Γ (fun x => valOfNat ((levLayoutAt (E.V.q x) (E.V.L x) (Depth.kk (E.V.q x) - (m x + 1))).scrBase +
    nodeScrNC (E.V.q x) (m x + 1) (selLr (E.V.L x)) (selLc (E.V.L x))
      (linAt (E.V.q x) (Depth.kk (E.V.q x) - (m x + 1))) 0 +
    regNLNC (Prop21.qSz (E.V.q x) (Depth.kk (E.V.q x) - (m x + 1)))
      (nTrHC (E.V.q x) (m x + 1)) (wLevHC (E.V.q x) (m x + 1)) +
    Prop21.Mgrp (E.V.q x) (Depth.kk (E.V.q x) - (m x + 1)) +
    packBankScrNC (E.V.q x) (Depth.kk (E.V.q x) - (m x + 1))
      (wLevHC (E.V.q x) (m x + 1)) (bankRC (E.V.q x) (Depth.kk (E.V.q x) - (m x + 1)))
      (Bank.BatchW.ancN (bankKC (E.V.q x) (Depth.kk (E.V.q x) - (m x + 1)))
        (bankRC (E.V.q x) (Depth.kk (E.V.q x) - (m x + 1)))) +
    packCorrScrNC (selLc (E.V.L x))
      (bankRC (E.V.q x) (Depth.kk (E.V.q x) - (m x + 1)) * wLevHC (E.V.q x) (m x + 1) +
       bankRC (E.V.q x) (Depth.kk (E.V.q x) - (m x + 1)) * wLevHC (E.V.q x) (m x + 1))))

private def mkPackLevGens2 {Γ : GenCtx} (E : Pass3Env Γ)
    {m : Γ.X → ℕ} (hm : ∀ x, m x < Depth.kk (E.V.q x))
    (L1 : PackLevGens1 E m hm) : PackLevGens2 E m hm :=
  have hj : ∀ x, Depth.kk (E.V.q x) - (m x + 1) < Depth.kk (E.V.q x) := fun x => by have := hm x; omega
  have hLr : Small Γ (fun x => selLr (E.V.L x)) := Small.mono (small_selView_twoPowLr E.V) (fun _ => le_of_lt Nat.lt_two_pow_self)
  have hLc : Small Γ (fun x => selLc (E.V.L x)) := Small.mono (small_selView_twoPowLc E.V) (fun _ => le_of_lt Nat.lt_two_pow_self)
  have hLin1 : Small Γ (fun x => linAt (E.V.q x) (Depth.kk (E.V.q x) - (m x + 1)) + 1) :=
    Small.mono (small_selView_twoPowLin1 E.V (j := fun x => Depth.kk (E.V.q x) - (m x + 1)) (fun _ => Nat.sub_le _ _))
      (fun _ => le_of_lt Nat.lt_two_pow_self)
  have hLin : Small Γ (fun x => linAt (E.V.q x) (Depth.kk (E.V.q x) - (m x + 1))) := Small.mono hLin1 (fun _ => by omega)
  have hK : Small Γ (fun x => bankKC (E.V.q x) (Depth.kk (E.V.q x) - (m x + 1))) :=
    Small.mono (small_selView_twoPowBankKC E.V hj) (fun _ => le_of_lt Nat.lt_two_pow_self)
  let gRbW := mulNat L1.gRb L1.gW
  let gMP := addNat gRbW gRbW
  let gHW := mulNat L1.gHEv L1.gW
  let gPowLr : Gen Γ (fun x => valOfNat (2 ^ selLr (E.V.L x))) := congr (shiftLNat (constNat 1) L1.gLr hLr) (fun x => by simp)
  let gPowLc : Gen Γ (fun x => valOfNat (2 ^ selLc (E.V.L x))) := congr (shiftLNat (constNat 1) L1.gLc hLc) (fun x => by simp)
  let gPowLin1 : Gen Γ (fun x => valOfNat (2 ^ (linAt (E.V.q x) (Depth.kk (E.V.q x) - (m x + 1)) + 1))) :=
    congr (shiftLNat (constNat 1) (addNat L1.gLin (constNat 1)) hLin1) (fun x => by simp)
  let gPowK : Gen Γ (fun x => valOfNat (2 ^ bankKC (E.V.q x) (Depth.kk (E.V.q x) - (m x + 1)))) :=
    congr (shiftLNat (constNat 1) L1.gK hK) (fun x => by simp)
  let gNA : Gen Γ (fun x => valOfNat (Bank.BatchW.ancN (bankKC (E.V.q x) (Depth.kk (E.V.q x) - (m x + 1)))
      (bankRC (E.V.q x) (Depth.kk (E.V.q x) - (m x + 1))))) :=
    congr (addNat gPowK (mulNat (constNat 2) (addNat (mulNat L1.gK gPowK) (mulNat (constNat 3) L1.gRb)))) (fun _ => rfl)
  let gCallB := addNat L1.gScrB (genNodeScrNC E.V.gQ L1.gH L1.gLr L1.gLc L1.gLin (constNat 0) L1.gWW4 hLr hLc hLin)
  let gQ2 := mulNat L1.gQS L1.gQS
  let gW2 := addNat L1.gW L1.gW
  let gRegLen : Gen Γ (fun x => valOfNat (regNLNC (Prop21.qSz (E.V.q x) (Depth.kk (E.V.q x) - (m x + 1)))
      (nTrHC (E.V.q x) (m x + 1)) (wLevHC (E.V.q x) (m x + 1)))) :=
    congr (addNat gQ2 (addNat L1.gQS (addNat L1.gQS (addNat gQ2 (addNat gQ2
      (addNat (mulNat L1.gNTr (mulNat (constNat 3) gW2))
        (mulNat L1.gNTr (mulNat (addNat gQ2 (addNat L1.gQS L1.gQS)) gW2)))))))) (fun _ => rfl)
  let gIndGB := addNat gCallB gRegLen
  let gBankB := addNat gIndGB L1.gM_grp
  let gBankLen : Gen Γ (fun x => valOfNat (packBankScrNC (E.V.q x) (Depth.kk (E.V.q x) - (m x + 1))
      (wLevHC (E.V.q x) (m x + 1)) (bankRC (E.V.q x) (Depth.kk (E.V.q x) - (m x + 1)))
      (Bank.BatchW.ancN (bankKC (E.V.q x) (Depth.kk (E.V.q x) - (m x + 1)))
        (bankRC (E.V.q x) (Depth.kk (E.V.q x) - (m x + 1)))))) :=
    congr (addNat gHW (addNat gHW (addNat gRbW (addNat gRbW gNA)))) (fun _ => rfl)
  let gCorrB := addNat gBankB gBankLen
  let gCorrLen : Gen Γ (fun x => valOfNat (packCorrScrNC (selLc (E.V.L x))
      (bankRC (E.V.q x) (Depth.kk (E.V.q x) - (m x + 1)) * wLevHC (E.V.q x) (m x + 1) +
       bankRC (E.V.q x) (Depth.kk (E.V.q x) - (m x + 1)) * wLevHC (E.V.q x) (m x + 1)))) :=
    congr (addNat gPowLc (addNat (mulNat gPowLc (addNat gMP (constNat 1)))
      (addNat (constNat 1) (addNat gMP (constNat 1))))) (fun _ => rfl)
  { gRbW := gRbW
    gMP := gMP
    gHW := gHW
    gPowLr := gPowLr
    gPowLc := gPowLc
    gPowLin1 := gPowLin1
    gPowK := gPowK
    gNA := gNA
    gCallB := gCallB
    gSWB := addNat (addNat (addNat gCallB (mulNat (constNat 3) gQ2)) (mulNat (constNat 2) L1.gQS))
      (mulNat L1.gNTr (mulNat (constNat 3) gW2))
    gIndGB := gIndGB
    gBankB := gBankB
    gBLB := addNat gBankB (mulNat (constNat 2) gHW)
    gCorrB := gCorrB
    gCorrAccB := addNat (addNat gCorrB gPowLc) (mulNat gPowLc (addNat gMP (constNat 1)))
    gGChB := addNat gCorrB gCorrLen }

/-- Helper: emit hoisted `preComp (K := 0)` gate list ONCE per packed height `m < kk q`. -/
private def emitPackBatchPre {Γ : GenCtx} (E : Pass3Env Γ)
    {m : Γ.X → ℕ} (hm : ∀ x, m x < Depth.kk (E.V.q x))
    (gM : Gen Γ (fun x => valOfNat (m x))) :
    Gen Γ (fun x => packPreCompVal (E.V.q x) (E.V.hq x) (E.V.L x) (m x) (hm x) (E.V.pub x)) :=
  let L1 := mkPackLevGens1 E hm gM
  let L2 := mkPackLevGens2 E hm L1
  have hj_lt : ∀ x, Depth.kk (E.V.q x) - (m x + 1) < Depth.kk (E.V.q x) := fun x => by have := hm x; omega
  have hW := small_selView_wLevHC E.V (H := fun x => m x + 1) (fun _ => by omega) (fun x => by have := hm x; omega)
  have hM := small_selView_Mgrp E.V hj_lt
  have hHEv := small_selView_hEv E.V hj_lt
  have hRb := small_selView_bankRC E.V hj_lt
  have hPowK := small_selView_twoPowBankKC E.V hj_lt
  have hK : Small Γ (fun x => bankKC (E.V.q x) (Depth.kk (E.V.q x) - (m x + 1))) :=
    Small.mono hPowK (fun _ => le_of_lt Nat.lt_two_pow_self)
  have hNA : Small Γ (fun x => Bank.BatchW.ancN (bankKC (E.V.q x) (Depth.kk (E.V.q x) - (m x + 1)))
      (bankRC (E.V.q x) (Depth.kk (E.V.q x) - (m x + 1)))) := by
    refine Small.mono (Small.add hPowK (Small.of_le_mul 2 (Small.add (Small.mul hK hPowK) (Small.of_le_mul 3 hRb (fun _ => le_rfl))) (fun _ => le_rfl))) fun x => ?_
    unfold Bank.BatchW.ancN; omega
  emitBatchPreCompGen
    (M := fun x => Prop21.Mgrp (E.V.q x) (Depth.kk (E.V.q x) - (m x + 1)))
    (R := fun x => bankRC (E.V.q x) (Depth.kk (E.V.q x) - (m x + 1)))
    (qt := fun x => wLevHC (E.V.q x) (m x + 1))
    (h := fun x => Prop21.hEv (E.V.q x) (Depth.kk (E.V.q x) - (m x + 1)))
    (K := fun _ => 0)
    (k := fun x => bankKC (E.V.q x) (Depth.kk (E.V.q x) - (m x + 1)))
    (ι := fun x => SelRWC (E.V.q x) (E.V.L x))
    (fun x => wLevHC_pos (E.V.hq x) (m x + 1))
    (rt := fun x => levelRouterC (E.V.q x) (E.V.hq x) (Depth.kk (E.V.q x) - (m x + 1)) (hj_lt x))
    (hk := fun x => levelRouterC_k (E.V.q x) (E.V.hq x) (Depth.kk (E.V.q x) - (m x + 1)) (hj_lt x))
    (swLIdx := fun x => levelSwLIdxC (E.V.q x) (E.V.hq x) (E.V.pub x) (Depth.kk (E.V.q x) - (m x + 1)) (hj_lt x))
    (swRIdx := fun x => levelSwRIdxC (E.V.q x) (E.V.hq x) (E.V.pub x) (Depth.kk (E.V.q x) - (m x + 1)) (hj_lt x))
    (enL := fun x => levelEnLC (E.V.q x) (E.V.hq x) (E.V.pub x) (Depth.kk (E.V.q x) - (m x + 1)) (hj_lt x))
    (enR := fun x => levelEnRC (E.V.q x) (E.V.hq x) (E.V.pub x) (Depth.kk (E.V.q x) - (m x + 1)) (hj_lt x))
    (w := fun x => wRoot (E.V.q x) (E.V.L x))
    (f := fun x => (packSupW (E.V.q x) (E.V.hq x) (E.V.L x) (m x) (hm x) 0 0).bankMapC (E.V.hq x) (by omega) (hm x))
    L1.gM_grp L1.gRb L1.gW L1.gHEv L1.gK hM hRb hW hHEv hPowK
    (emitPackBatchPortA E hm L1.gW L1.gHEv L2.gSWB hHEv hW)
    (emitPackBatchPortB E hm L1.gW L1.gHEv L2.gSWB hHEv hW)
    (emitPackBatchInd E hm L2.gIndGB L1.gM_grp hM)
    (emitPackBatchTA E hm L2.gBankB L2.gHW (Small.mul hHEv hW))
    (emitPackBatchTB E hm L2.gBankB L2.gHW (Small.mul hHEv hW))
    (emitPackBatchBL E hm L2.gBLB L2.gRbW (Small.mul hRb hW))
    (emitPackBatchBR E hm L2.gBLB L2.gRbW (Small.mul hRb hW))
    (emitPackBatchAnc E hm L2.gBLB L2.gRbW L2.gNA hNA)
    L1.gSwL L1.gSwR L1.gEnL L1.gEnR
    (emitPackNbrIdx E hm L1.gJ L1.gRb L2.gPowK L1.gHEv hRb)

/-- Hoist `(hY, fwd, preComp)` ONCE per packed height `m < kk q` (independent of `(pi, τ, d)`). -/
private def emitPackHoistedGateLists {Γ : GenCtx} (E : Pass3Env Γ)
    {m : Γ.X → ℕ} (hm : ∀ x, m x < Depth.kk (E.V.q x))
    (gM : Gen Γ (fun x => valOfNat (m x))) :
    Gen Γ (fun x => packHoistVal (E.V.q x) (E.V.hq x) (E.V.L x) (m x) (hm x) (E.V.pub x)) :=
  congr (pair (emitPackSupplyHYFwd E hm gM) (emitPackBatchPre E hm gM)) (fun _ => rfl)

/-- Helper: cast hoisted `preComp` gate list from `(0, 0)` to `(τ, d)`. -/
private def emitPackSupCastPre {Γ : GenCtx} (E : Pass3Env Γ)
    {m : Γ.X → ℕ} (hm : ∀ x, m x < Depth.kk (E.V.q x))
    {τ : ∀ x, Fin (2 ^ Round.hcL (E.V.q x) (m x + 1))}
    {d : ∀ x, Fin 3}
    (gPre0 : Gen Γ (fun x => packPreCompVal (E.V.q x) (E.V.hq x) (E.V.L x) (m x) (hm x) (E.V.pub x))) :
    Gen Γ (fun x =>
      preCompValGen (wRoot (E.V.q x) (E.V.L x))
        (oneTileC (Prop21.hEv (E.V.q x) (Depth.kk (E.V.q x) - (m x + 1))) (wLevHC (E.V.q x) (m x + 1)) (wLevHC_pos (E.V.hq x) (m x + 1)))
        (levelRouterC (E.V.q x) (E.V.hq x) (Depth.kk (E.V.q x) - (m x + 1)) (by have := hm x; omega))
        (levelRouterC_k (E.V.q x) (E.V.hq x) (Depth.kk (E.V.q x) - (m x + 1)) (by have := hm x; omega))
        (levelSwLIdxC (E.V.q x) (E.V.hq x) (E.V.pub x) (Depth.kk (E.V.q x) - (m x + 1)) (by have := hm x; omega))
        (levelSwRIdxC (E.V.q x) (E.V.hq x) (E.V.pub x) (Depth.kk (E.V.q x) - (m x + 1)) (by have := hm x; omega))
        (levelEnLC (E.V.q x) (E.V.hq x) (E.V.pub x) (Depth.kk (E.V.q x) - (m x + 1)) (by have := hm x; omega))
        (levelEnRC (E.V.q x) (E.V.hq x) (E.V.pub x) (Depth.kk (E.V.q x) - (m x + 1)) (by have := hm x; omega))
        ((packSupW (E.V.q x) (E.V.hq x) (E.V.L x) (m x) (hm x) (τ x) (d x)).bankMapC (E.V.hq x) (by omega) (hm x))) :=
  congr gPre0 (fun x =>
    preCompValGen_congr_f (wRoot (E.V.q x) (E.V.L x)) _ _ _ _ _ _ _
      (packCallWiresOfNodeC_bankMapC_eq (E.V.hq x) (by omega) (hm x)
        (packNodeWiresAt (E.V.q x) (E.V.hq x) (E.V.L x) (m x) (hm x)) (τ x) (d x)))

/-- Helper: emit `bankReg` wire array for `emitPackSupplyForCall`. -/
private def emitPackSupBankReg {Γ : GenCtx} (E : Pass3Env Γ)
    {m : Γ.X → ℕ} (hm : ∀ x, m x < Depth.kk (E.V.q x))
    {τ : ∀ x, Fin (2 ^ Round.hcL (E.V.q x) (m x + 1))}
    {d : ∀ x, Fin 3}
    (gBankB : Gen Γ (fun x =>
      valOfNat ((levLayoutAt (E.V.q x) (E.V.L x) (Depth.kk (E.V.q x) - (m x + 1))).scrBase +
        nodeScrNC (E.V.q x) (m x + 1) (selLr (E.V.L x)) (selLc (E.V.L x))
          (linAt (E.V.q x) (Depth.kk (E.V.q x) - (m x + 1))) 0 +
        regNLNC (Prop21.qSz (E.V.q x) (Depth.kk (E.V.q x) - (m x + 1)))
          (nTrHC (E.V.q x) (m x + 1)) (wLevHC (E.V.q x) (m x + 1)) +
        Prop21.Mgrp (E.V.q x) (Depth.kk (E.V.q x) - (m x + 1)))))
    (gHW : Gen Γ (fun x => valOfNat (Prop21.hEv (E.V.q x) (Depth.kk (E.V.q x) - (m x + 1)) * wLevHC (E.V.q x) (m x + 1))))
    (gMP : Gen Γ (fun x => valOfNat (bankRC (E.V.q x) (Depth.kk (E.V.q x) - (m x + 1)) * wLevHC (E.V.q x) (m x + 1) +
      bankRC (E.V.q x) (Depth.kk (E.V.q x) - (m x + 1)) * wLevHC (E.V.q x) (m x + 1))))
    (hMP : Small Γ (fun x => bankRC (E.V.q x) (Depth.kk (E.V.q x) - (m x + 1)) * wLevHC (E.V.q x) (m x + 1) +
      bankRC (E.V.q x) (Depth.kk (E.V.q x) - (m x + 1)) * wLevHC (E.V.q x) (m x + 1))) :
    Gen Γ (fun x =>
      valOfFinVec (fun i => valOfNat (wRoot (E.V.q x) (E.V.L x)
        (Bank.BatchW.bankReg
          ((packSupW (E.V.q x) (E.V.hq x) (E.V.L x) (m x) (hm x) (τ x) (d x)).bankMapC
            (E.V.hq x) (by omega) (hm x)) i))) _root_.id) :=
  congr (iotaRange (addNat gBankB (mulNat (constNat 2) gHW)) gMP hMP) (fun x =>
    congrArg (fun f => valOfFinVec f _root_.id) (funext fun i =>
      congrArg valOfNat ((pack_sup_scr_offsets (E.V.q x) (E.V.hq x) (E.V.L x) (m x) (hm x)
        (τ x) (d x)).2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 i).symm))

/-- Helper: emit `corrEC`, `corrW`, `corrAcc`, `corrC`, `corrC0` packed supply correction wires. -/
private def emitPackSupCorrEC {Γ : GenCtx} (E : Pass3Env Γ)
    {m : Γ.X → ℕ} (hm : ∀ x, m x < Depth.kk (E.V.q x))
    {τ : ∀ x, Fin (2 ^ Round.hcL (E.V.q x) (m x + 1))}
    {d : ∀ x, Fin 3}
    (gCorrB : Gen Γ (fun x =>
      valOfNat ((levLayoutAt (E.V.q x) (E.V.L x) (Depth.kk (E.V.q x) - (m x + 1))).scrBase +
        nodeScrNC (E.V.q x) (m x + 1) (selLr (E.V.L x)) (selLc (E.V.L x))
          (linAt (E.V.q x) (Depth.kk (E.V.q x) - (m x + 1))) 0 +
        regNLNC (Prop21.qSz (E.V.q x) (Depth.kk (E.V.q x) - (m x + 1)))
          (nTrHC (E.V.q x) (m x + 1)) (wLevHC (E.V.q x) (m x + 1)) +
        Prop21.Mgrp (E.V.q x) (Depth.kk (E.V.q x) - (m x + 1)) +
        packBankScrNC (E.V.q x) (Depth.kk (E.V.q x) - (m x + 1))
          (wLevHC (E.V.q x) (m x + 1)) (bankRC (E.V.q x) (Depth.kk (E.V.q x) - (m x + 1)))
          (Bank.BatchW.ancN (bankKC (E.V.q x) (Depth.kk (E.V.q x) - (m x + 1)))
            (bankRC (E.V.q x) (Depth.kk (E.V.q x) - (m x + 1)))))))
    (gPowLc : Gen Γ (fun x => valOfNat (2 ^ selLc (E.V.L x))))
    (hPowLc : Small Γ (fun x => 2 ^ selLc (E.V.L x))) :
    Gen Γ (fun x =>
      valOfFinVec (fun idx => valOfNat (wRoot (E.V.q x) (E.V.L x)
        ((packSupW (E.V.q x) (E.V.hq x) (E.V.L x) (m x) (hm x) (τ x) (d x)).corrEC
          (Prop21.bitsEquivFin (selLc (E.V.L x)) idx)))) _root_.id) :=
  congr (iotaRange gCorrB gPowLc hPowLc) (fun x =>
    congrArg (fun f => valOfFinVec f _root_.id) (funext fun idx =>
      congrArg valOfNat ((pack_sup_scr_offsets (E.V.q x) (E.V.hq x) (E.V.L x) (m x) (hm x)
        (τ x) (d x)).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 idx).symm))

private def emitPackSupCorrW {Γ : GenCtx} (E : Pass3Env Γ)
    {m : Γ.X → ℕ} (hm : ∀ x, m x < Depth.kk (E.V.q x))
    {τ : ∀ x, Fin (2 ^ Round.hcL (E.V.q x) (m x + 1))}
    {d : ∀ x, Fin 3}
    (gCorrB : Gen Γ (fun x =>
      valOfNat ((levLayoutAt (E.V.q x) (E.V.L x) (Depth.kk (E.V.q x) - (m x + 1))).scrBase +
        nodeScrNC (E.V.q x) (m x + 1) (selLr (E.V.L x)) (selLc (E.V.L x))
          (linAt (E.V.q x) (Depth.kk (E.V.q x) - (m x + 1))) 0 +
        regNLNC (Prop21.qSz (E.V.q x) (Depth.kk (E.V.q x) - (m x + 1)))
          (nTrHC (E.V.q x) (m x + 1)) (wLevHC (E.V.q x) (m x + 1)) +
        Prop21.Mgrp (E.V.q x) (Depth.kk (E.V.q x) - (m x + 1)) +
        packBankScrNC (E.V.q x) (Depth.kk (E.V.q x) - (m x + 1))
          (wLevHC (E.V.q x) (m x + 1)) (bankRC (E.V.q x) (Depth.kk (E.V.q x) - (m x + 1)))
          (Bank.BatchW.ancN (bankKC (E.V.q x) (Depth.kk (E.V.q x) - (m x + 1)))
            (bankRC (E.V.q x) (Depth.kk (E.V.q x) - (m x + 1)))))))
    (gPowLc : Gen Γ (fun x => valOfNat (2 ^ selLc (E.V.L x))))
    (gMP : Gen Γ (fun x => valOfNat (bankRC (E.V.q x) (Depth.kk (E.V.q x) - (m x + 1)) * wLevHC (E.V.q x) (m x + 1) +
      bankRC (E.V.q x) (Depth.kk (E.V.q x) - (m x + 1)) * wLevHC (E.V.q x) (m x + 1))))
    (hPowLc : Small Γ (fun x => 2 ^ selLc (E.V.L x)))
    (hMP : Small Γ (fun x => bankRC (E.V.q x) (Depth.kk (E.V.q x) - (m x + 1)) * wLevHC (E.V.q x) (m x + 1) +
      bankRC (E.V.q x) (Depth.kk (E.V.q x) - (m x + 1)) * wLevHC (E.V.q x) (m x + 1))) :
    Gen Γ (fun x =>
      valOfFinVec (fun idx => valOfNat (wRoot (E.V.q x) (E.V.L x)
        ((packSupW (E.V.q x) (E.V.hq x) (E.V.L x) (m x) (hm x) (τ x) (d x)).corrW
          (Prop21.eOut (selLc (E.V.L x))
            (bankRC (E.V.q x) (Depth.kk (E.V.q x) - (m x + 1)) * wLevHC (E.V.q x) (m x + 1) +
             bankRC (E.V.q x) (Depth.kk (E.V.q x) - (m x + 1)) * wLevHC (E.V.q x) (m x + 1) + 1) idx)))) _root_.id) :=
  congr (iotaRange (addNat gCorrB gPowLc) (mulNat gPowLc (addNat gMP (constNat 1)))
      (Small.mul hPowLc (Small.add hMP (Small.const 1)))) (fun x =>
    congrArg (fun f => valOfFinVec f _root_.id) (funext fun idx =>
      congrArg valOfNat ((pack_sup_scr_offsets (E.V.q x) (E.V.hq x) (E.V.L x) (m x) (hm x)
        (τ x) (d x)).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 idx).symm))

private def emitPackSupCorrC {Γ : GenCtx} (E : Pass3Env Γ)
    {m : Γ.X → ℕ} (hm : ∀ x, m x < Depth.kk (E.V.q x))
    {τ : ∀ x, Fin (2 ^ Round.hcL (E.V.q x) (m x + 1))}
    {d : ∀ x, Fin 3}
    (gCorrAccB : Gen Γ (fun x =>
      valOfNat ((levLayoutAt (E.V.q x) (E.V.L x) (Depth.kk (E.V.q x) - (m x + 1))).scrBase +
        nodeScrNC (E.V.q x) (m x + 1) (selLr (E.V.L x)) (selLc (E.V.L x))
          (linAt (E.V.q x) (Depth.kk (E.V.q x) - (m x + 1))) 0 +
        regNLNC (Prop21.qSz (E.V.q x) (Depth.kk (E.V.q x) - (m x + 1)))
          (nTrHC (E.V.q x) (m x + 1)) (wLevHC (E.V.q x) (m x + 1)) +
        Prop21.Mgrp (E.V.q x) (Depth.kk (E.V.q x) - (m x + 1)) +
        packBankScrNC (E.V.q x) (Depth.kk (E.V.q x) - (m x + 1))
          (wLevHC (E.V.q x) (m x + 1)) (bankRC (E.V.q x) (Depth.kk (E.V.q x) - (m x + 1)))
          (Bank.BatchW.ancN (bankKC (E.V.q x) (Depth.kk (E.V.q x) - (m x + 1)))
            (bankRC (E.V.q x) (Depth.kk (E.V.q x) - (m x + 1)))) +
        2 ^ selLc (E.V.L x) +
        2 ^ selLc (E.V.L x) * (bankRC (E.V.q x) (Depth.kk (E.V.q x) - (m x + 1)) * wLevHC (E.V.q x) (m x + 1) +
          bankRC (E.V.q x) (Depth.kk (E.V.q x) - (m x + 1)) * wLevHC (E.V.q x) (m x + 1) + 1))))
    (gMP : Gen Γ (fun x => valOfNat (bankRC (E.V.q x) (Depth.kk (E.V.q x) - (m x + 1)) * wLevHC (E.V.q x) (m x + 1) +
      bankRC (E.V.q x) (Depth.kk (E.V.q x) - (m x + 1)) * wLevHC (E.V.q x) (m x + 1))))
    (hMP : Small Γ (fun x => bankRC (E.V.q x) (Depth.kk (E.V.q x) - (m x + 1)) * wLevHC (E.V.q x) (m x + 1) +
      bankRC (E.V.q x) (Depth.kk (E.V.q x) - (m x + 1)) * wLevHC (E.V.q x) (m x + 1))) :
    Gen Γ (fun x =>
      valOfFinVec (fun i => valOfNat (wRoot (E.V.q x) (E.V.L x)
        ((packSupW (E.V.q x) (E.V.hq x) (E.V.L x) (m x) (hm x) (τ x) (d x)).corrC i))) _root_.id) :=
  congr (iotaRange (addNat gCorrAccB (constNat 1)) gMP hMP) (fun x =>
    congrArg (fun f => valOfFinVec f _root_.id) (funext fun i =>
      congrArg valOfNat ((pack_sup_scr_offsets (E.V.q x) (E.V.hq x) (E.V.L x) (m x) (hm x)
        (τ x) (d x)).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 i).symm))

private def emitPackSupR {Γ : GenCtx} (E : Pass3Env Γ)
    {m : Γ.X → ℕ} (hm : ∀ x, m x < Depth.kk (E.V.q x))
    {τ : ∀ x, Fin (2 ^ Round.hcL (E.V.q x) (m x + 1))}
    {d : ∀ x, Fin 3}
    (gResB : Gen Γ (fun x => valOfNat (levLayoutAt (E.V.q x) (E.V.L x) (Depth.kk (E.V.q x) - (m x + 1))).resBase))
    (gTau : Gen Γ (fun x => valOfNat (τ x).1))
    (gD : Gen Γ (fun x => valOfNat (d x).1))
    (gMP : Gen Γ (fun x => valOfNat (bankRC (E.V.q x) (Depth.kk (E.V.q x) - (m x + 1)) * wLevHC (E.V.q x) (m x + 1) +
      bankRC (E.V.q x) (Depth.kk (E.V.q x) - (m x + 1)) * wLevHC (E.V.q x) (m x + 1))))
    (hMP : Small Γ (fun x => bankRC (E.V.q x) (Depth.kk (E.V.q x) - (m x + 1)) * wLevHC (E.V.q x) (m x + 1) +
      bankRC (E.V.q x) (Depth.kk (E.V.q x) - (m x + 1)) * wLevHC (E.V.q x) (m x + 1))) :
    Gen Γ (fun x =>
      valOfFinVec (fun i => valOfNat (wRoot (E.V.q x) (E.V.L x)
        ((packSupW (E.V.q x) (E.V.hq x) (E.V.L x) (m x) (hm x) (τ x) (d x)).rParentBC
          (by omega) (hm x) i))) _root_.id) :=
  let gRBase := addNat gResB (mulNat (addNat (mulNat gTau (constNat 3)) gD) gMP)
  congr (iotaRange gRBase gMP hMP) (fun x =>
    congrArg (fun f => valOfFinVec f _root_.id) (funext fun i => by
      have hw := wLevHC_succ (q := E.V.q x) (H := m x + 1) (by omega) (hm x)
      exact congrArg valOfNat (Eq.trans
        (by simp only [finCongr_apply, Fin.val_cast]; rw [hw]; ring)
        (pack_nw_res (E.V.q x) (E.V.hq x) (E.V.L x) (m x) (hm x) (τ x) (d x)
          (finCongr (congrArg₂ (· + ·) hw.symm hw.symm) i)).symm)))

private def emitPackSupGP {Γ : GenCtx} (E : Pass3Env Γ)
    {m : Γ.X → ℕ} (hm : ∀ x, m x < Depth.kk (E.V.q x))
    {τ : ∀ x, Fin (2 ^ Round.hcL (E.V.q x) (m x + 1))}
    {d : ∀ x, Fin 3}
    (gScrB : Gen Γ (fun x => valOfNat (levLayoutAt (E.V.q x) (E.V.L x) (Depth.kk (E.V.q x) - (m x + 1))).scrBase))
    (gPowLr : Gen Γ (fun x => valOfNat (2 ^ selLr (E.V.L x))))
    (gPowLin1 : Gen Γ (fun x => valOfNat (2 ^ (linAt (E.V.q x) (Depth.kk (E.V.q x) - (m x + 1)) + 1))))
    (hPowLr : Small Γ (fun x => 2 ^ selLr (E.V.L x)))
    (hPowLin1 : Small Γ (fun x => 2 ^ (linAt (E.V.q x) (Depth.kk (E.V.q x) - (m x + 1)) + 1))) :
    Gen Γ (fun x =>
      valOfFinVec (fun idx => valOfNat (wRoot (E.V.q x) (E.V.L x)
        ((packSupW (E.V.q x) (E.V.hq x) (E.V.L x) (m x) (hm x) (τ x) (d x)).gP
          (Prop21.eIn (selLr (E.V.L x)) (linAt (E.V.q x) (Depth.kk (E.V.q x) - (m x + 1)) + 1) idx)))) _root_.id) :=
  congr (iotaRange gScrB (mulNat gPowLr gPowLin1) (Small.mul hPowLr hPowLin1)) (fun x =>
    congrArg (fun f => valOfFinVec f _root_.id) (funext fun idx =>
      congrArg valOfNat (nw_gAdj (packNodeWiresAt_matches _ _ _ _ _) idx).symm))

private def emitPackSupLabX {Γ : GenCtx} (E : Pass3Env Γ)
    {m : Γ.X → ℕ} (hm : ∀ x, m x < Depth.kk (E.V.q x))
    {τ : ∀ x, Fin (2 ^ Round.hcL (E.V.q x) (m x + 1))}
    {d : ∀ x, Fin 3}
    (gLr : Gen Γ (fun x => valOfNat (selLr (E.V.L x))))
    (gLc : Gen Γ (fun x => valOfNat (selLc (E.V.L x))))
    (gLabIn : Gen Γ (fun x => Val.arr ((levLayoutAt (E.V.q x) (E.V.L x) (Depth.kk (E.V.q x) - (m x + 1))).labIn.map valOfNat)))
    (gAdj : Gen Γ (fun x => valOfNat (levLayoutAt (E.V.q x) (E.V.L x) (Depth.kk (E.V.q x) - (m x + 1))).adj))
    (hLr : Small Γ (fun x => selLr (E.V.L x)))
    (hLc : Small Γ (fun x => selLc (E.V.L x))) :
    Gen Γ (fun x =>
      valOfFinVec (fun i => valOfNat (wRoot (E.V.q x) (E.V.L x)
        ((packSupW (E.V.q x) (E.V.hq x) (E.V.L x) (m x) (hm x) (τ x) (d x)).labX i))) _root_.id) :=
  congr (pushArr (appendArr (iotaRange (constNat 2) (addNat gLr gLc) (Small.add hLr hLc)) gLabIn) gAdj)
    (fun x => by
      have h1 := valOfFinVec_labAdj_eq (packNodeWiresAt_matches (E.V.q x) (E.V.hq x) (E.V.L x) (m x) (hm x))
      have h2 := packCallWiresOfNodeC_labX_eq (chScrN := scrNFn (E.V.q x) (m x))
        (packNodeWiresAt (E.V.q x) (E.V.hq x) (E.V.L x) (m x) (hm x)) (τ x) (d x)
      unfold packSupW; rw [h2]
      exact Eq.trans (by simp only [valOfFinVec, valOfList, List.map_ofFn, Function.comp_def, _root_.id]) h1)

/-- Helper: emit `packedSupplyDescC` for ONE packed call `(pi, τ, d)` given hoisted `(hY, fwd, pre)` and `gQMat`. -/
private def emitPackSupplyForCall {Γ : GenCtx} (E : Pass3Env Γ)
    {m : Γ.X → ℕ} (hm : ∀ x, m x < Depth.kk (E.V.q x))
    {pi : ∀ x, Fin (numPaths (E.V.q x) (Depth.kk (E.V.q x) - (m x + 1)))}
    {τ : ∀ x, Fin (2 ^ Round.hcL (E.V.q x) (m x + 1))}
    {d : ∀ x, Fin 3}
    (gM : Gen Γ (fun x => valOfNat (m x)))
    (gTau : Gen Γ (fun x => valOfNat (τ x).1))
    (gD : Gen Γ (fun x => valOfNat (d x).1))
    (gHoist : Gen Γ (fun x => packHoistVal (E.V.q x) (E.V.hq x) (E.V.L x) (m x) (hm x) (E.V.pub x)))
    (gQMat : Gen Γ (fun x => packSlotQMatVal (E.V.q x) (E.V.hq x) (E.V.L x) (m x) (hm x) (E.V.xs x) (E.V.pub x) (pi x) (τ x))) :
    Emits Γ (fun x => wRoot (E.V.q x) (E.V.L x))
      (fun x => packSupDesc (E.V.q x) (E.V.hq x) (E.V.L x) (m x) (hm x) (E.V.xs x) (E.V.pub x) (pi x) (τ x) (d x)) :=
  let L1 := mkPackLevGens1 E hm gM
  let L2 := mkPackLevGens2 E hm L1
  have hj : ∀ x, Depth.kk (E.V.q x) - (m x + 1) < Depth.kk (E.V.q x) := fun x => by have := hm x; omega
  have hPowLr := small_selView_twoPowLr E.V
  have hPowLc := small_selView_twoPowLc E.V
  have hPowLin1 := small_selView_twoPowLin1 E.V (j := fun x => Depth.kk (E.V.q x) - (m x + 1)) (fun _ => Nat.sub_le _ _)
  have hLr : Small Γ (fun x => selLr (E.V.L x)) := Small.mono hPowLr (fun _ => le_of_lt Nat.lt_two_pow_self)
  have hLc : Small Γ (fun x => selLc (E.V.L x)) := Small.mono hPowLc (fun _ => le_of_lt Nat.lt_two_pow_self)
  have hRb := small_selView_bankRC E.V hj
  have hW := small_selView_wLevHC E.V (H := fun x => m x + 1) (fun _ => by omega) (fun x => by have := hm x; omega)
  have hMP := Small.add (Small.mul hRb hW) (Small.mul hRb hW)
  let gCorrAcc : Gen Γ (fun x => valOfNat (wRoot (E.V.q x) (E.V.L x)
      ((packSupW (E.V.q x) (E.V.hq x) (E.V.L x) (m x) (hm x) (τ x) (d x)).corrAcc))) :=
    congr L2.gCorrAccB (fun x => congrArg valOfNat
      (pack_sup_scr_offsets (E.V.q x) (E.V.hq x) (E.V.L x) (m x) (hm x)
        (τ x) (d x)).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.symm)
  let gCorrC0 : Gen Γ (fun x => valOfNat (wRoot (E.V.q x) (E.V.L x)
      ((packSupW (E.V.q x) (E.V.hq x) (E.V.L x) (m x) (hm x) (τ x) (d x)).corrC0))) :=
    congr (addNat (addNat L2.gCorrAccB (constNat 1)) L2.gMP) (fun x => congrArg valOfNat
      (pack_sup_scr_offsets (E.V.q x) (E.V.hq x) (E.V.L x) (m x) (hm x)
        (τ x) (d x)).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.symm)
  let gHoistPair : Gen Γ (fun x =>
      valOfPair
        (valOfPair
          (gateListValOf (wRoot (E.V.q x) (E.V.L x)) (packSupW (E.V.q x) (E.V.hq x) (E.V.L x) (m x) (hm x) 0 0).supWC.hY)
          (gateListValOf (wRoot (E.V.q x) (E.V.L x)) (packSupW (E.V.q x) (E.V.hq x) (E.V.L x) (m x) (hm x) 0 0).supWC.fwd))
        (packPreCompVal (E.V.q x) (E.V.hq x) (E.V.L x) (m x) (hm x) (E.V.pub x))) :=
    congr gHoist (fun _ => rfl)
  let gHY : Gen Γ (fun x => gateListValOf (wRoot (E.V.q x) (E.V.L x))
      ((packSupW (E.V.q x) (E.V.hq x) (E.V.L x) (m x) (hm x) (τ x) (d x)).supWC.hY)) :=
    congr (fst (fst gHoistPair)) (fun x =>
      congrArg (fun S => gateListValOf (wRoot (E.V.q x) (E.V.L x)) S.hY)
        (packCallWiresOfNodeC_supWC_eq (packNodeWiresAt (E.V.q x) (E.V.hq x) (E.V.L x) (m x) (hm x)) (τ x) (d x)))
  let gFwd : Gen Γ (fun x => gateListValOf (wRoot (E.V.q x) (E.V.L x))
      ((packSupW (E.V.q x) (E.V.hq x) (E.V.L x) (m x) (hm x) (τ x) (d x)).supWC.fwd)) :=
    congr (snd (fst gHoistPair)) (fun x =>
      congrArg (fun S => gateListValOf (wRoot (E.V.q x) (E.V.L x)) S.fwd)
        (packCallWiresOfNodeC_supWC_eq (packNodeWiresAt (E.V.q x) (E.V.hq x) (E.V.L x) (m x) (hm x)) (τ x) (d x)))
  let gQUnf : Gen Γ (fun x =>
      valOfFinVec (fun idx : Fin (2 ^ (selLr (E.V.L x) + selLc (E.V.L x) + (linAt (E.V.q x) (Depth.kk (E.V.q x) - (m x + 1)) + 1))) =>
        valOfZMod2Mat (packSlotQFn (E.V.q x) (E.V.hq x) (E.V.L x) (m x) (hm x) (E.V.xs x) (E.V.pub x) (pi x) (τ x)
          (Prop21.bitsEquivFin _ idx))) _root_.id) :=
    congr gQMat (fun _ => rfl)
  congr
    (emitPackedSupplyGen
      (ι := fun x => SelRWC (E.V.q x) (E.V.L x))
      (w := fun x => wRoot (E.V.q x) (E.V.L x))
      (Lx := fun x => selLr (E.V.L x) + selLc (E.V.L x) + (linAt (E.V.q x) (Depth.kk (E.V.q x) - (m x + 1)) + 1))
      (M := fun x => Prop21.Mgrp (E.V.q x) (Depth.kk (E.V.q x) - (m x + 1)))
      (q := fun x => Prop21.qSz (E.V.q x) (Depth.kk (E.V.q x) - (m x + 1)))
      (H := fun x => nTrHC (E.V.q x) (m x + 1))
      (wd := fun x => wLevHC (E.V.q x) (m x + 1))
      (H' := fun x => Prop21.hEv (E.V.q x) (Depth.kk (E.V.q x) - (m x + 1)))
      (Rb := fun x => bankRC (E.V.q x) (Depth.kk (E.V.q x) - (m x + 1)))
      (qt := fun x => wLevHC (E.V.q x) (m x + 1))
      (hb := fun x => Prop21.hEv (E.V.q x) (Depth.kk (E.V.q x) - (m x + 1)))
      (Kb := fun _ => 0)
      (k := fun x => bankKC (E.V.q x) (Depth.kk (E.V.q x) - (m x + 1)))
      (Lr := fun x => selLr (E.V.L x))
      (Lc := fun x => selLc (E.V.L x))
      (Lin := fun x => linAt (E.V.q x) (Depth.kk (E.V.q x) - (m x + 1)) + 1)
      (W := fun x => (packSupW (E.V.q x) (E.V.hq x) (E.V.L x) (m x) (hm x) (τ x) (d x)).supWC)
      (τ := fun x => oneTileC (Prop21.hEv (E.V.q x) (Depth.kk (E.V.q x) - (m x + 1)))
        (wLevHC (E.V.q x) (m x + 1)) (wLevHC_pos (E.V.hq x) (m x + 1)))
      (rt := fun x => levelRouterC (E.V.q x) (E.V.hq x) (Depth.kk (E.V.q x) - (m x + 1)) (hj x))
      (hk := fun x => levelRouterC_k (E.V.q x) (E.V.hq x) (Depth.kk (E.V.q x) - (m x + 1)) (hj x))
      (swLIdx := fun x => levelSwLIdxC (E.V.q x) (E.V.hq x) (E.V.pub x) (Depth.kk (E.V.q x) - (m x + 1)) (hj x))
      (swRIdx := fun x => levelSwRIdxC (E.V.q x) (E.V.hq x) (E.V.pub x) (Depth.kk (E.V.q x) - (m x + 1)) (hj x))
      (enL := fun x => levelEnLC (E.V.q x) (E.V.hq x) (E.V.pub x) (Depth.kk (E.V.q x) - (m x + 1)) (hj x))
      (enR := fun x => levelEnRC (E.V.q x) (E.V.hq x) (E.V.pub x) (Depth.kk (E.V.q x) - (m x + 1)) (hj x))
      (f := fun x => (packSupW (E.V.q x) (E.V.hq x) (E.V.L x) (m x) (hm x) (τ x) (d x)).bankMapC (E.V.hq x) (by omega) (hm x))
      (r := fun x => (packSupW (E.V.q x) (E.V.hq x) (E.V.L x) (m x) (hm x) (τ x) (d x)).rParentBC (by omega) (hm x))
      (gExt := fun x => (packSupW (E.V.q x) (E.V.hq x) (E.V.L x) (m x) (hm x) (τ x) (d x)).gP)
      (lab := fun x => (packSupW (E.V.q x) (E.V.hq x) (E.V.L x) (m x) (hm x) (τ x) (d x)).labX)
      (ec := fun x => (packSupW (E.V.q x) (E.V.hq x) (E.V.L x) (m x) (hm x) (τ x) (d x)).corrEC)
      (Wext := fun x => (packSupW (E.V.q x) (E.V.hq x) (E.V.L x) (m x) (hm x) (τ x) (d x)).corrW)
      (acc := fun x => (packSupW (E.V.q x) (E.V.hq x) (E.V.L x) (m x) (hm x) (τ x) (d x)).corrAcc)
      (c := fun x => (packSupW (E.V.q x) (E.V.hq x) (E.V.L x) (m x) (hm x) (τ x) (d x)).corrC)
      (c₀ := fun x => (packSupW (E.V.q x) (E.V.hq x) (E.V.L x) (m x) (hm x) (τ x) (d x)).corrC0)
      (Q := fun x => packSlotQFn (E.V.q x) (E.V.hq x) (E.V.L x) (m x) (hm x) (E.V.xs x) (E.V.pub x) (pi x) (τ x))
      L2.gMP L1.gLr L1.gLc (addNat L1.gLin (constNat 1)) gHY gFwd
      (emitPackSupCastPre E hm (τ := τ) (d := d) (snd gHoistPair))
      (emitPackSupR E hm (τ := τ) (d := d) L1.gResB gTau gD L2.gMP hMP)
      (emitPackSupBankReg E hm (τ := τ) (d := d) L2.gBankB L2.gHW L2.gMP hMP)
      (emitPackSupGP E hm (τ := τ) (d := d) L1.gScrB L2.gPowLr L2.gPowLin1 hPowLr hPowLin1)
      (emitPackSupLabX E hm (τ := τ) (d := d) L1.gLr L1.gLc L1.gLabIn L1.gAdj hLr hLc)
      (emitPackSupCorrEC E hm (τ := τ) (d := d) L2.gCorrB L2.gPowLc hPowLc)
      (emitPackSupCorrW E hm (τ := τ) (d := d) L2.gCorrB L2.gPowLc L2.gMP hPowLc hMP)
      gCorrAcc
      (emitPackSupCorrC E hm (τ := τ) (d := d) L2.gCorrAccB L2.gMP hMP)
      gCorrC0 gQUnf)
    (fun x => congrArg (descValOf (wRoot (E.V.q x) (E.V.L x)))
      (packSupDesc_eq_idx (E.V.q x) (E.V.hq x) (E.V.L x) (m x) (hm x) (E.V.xs x) (E.V.pub x) (pi x) (τ x) (d x)))

/-- Helper: emit `packedChildWrapDesc` for ONE packed call `(pi, τ, d)` given hoisted `(hY, fwd, pre)`,
`gQMat`, and child description `gDChild`. -/
private def emitPackWrapForCall {Γ : GenCtx} (E : Pass3Env Γ)
    {m : Γ.X → ℕ} (hm : ∀ x, m x < Depth.kk (E.V.q x))
    {pi : ∀ x, Fin (numPaths (E.V.q x) (Depth.kk (E.V.q x) - (m x + 1)))}
    {τ : ∀ x, Fin (2 ^ Round.hcL (E.V.q x) (m x + 1))}
    {d : ∀ x, Fin 3}
    {dChild : ∀ x, CircuitDesc (SelRWC (E.V.q x) (E.V.L x))}
    (gM : Gen Γ (fun x => valOfNat (m x)))
    (gTau : Gen Γ (fun x => valOfNat (τ x).1))
    (gD : Gen Γ (fun x => valOfNat (d x).1))
    (gHoist : Gen Γ (fun x => packHoistVal (E.V.q x) (E.V.hq x) (E.V.L x) (m x) (hm x) (E.V.pub x)))
    (gQMat : Gen Γ (fun x => packSlotQMatVal (E.V.q x) (E.V.hq x) (E.V.L x) (m x) (hm x) (E.V.xs x) (E.V.pub x) (pi x) (τ x)))
    (gDChild : Emits Γ (fun x => wRoot (E.V.q x) (E.V.L x)) dChild) :
    Emits Γ (fun x => wRoot (E.V.q x) (E.V.L x))
      (fun x => packWrapDesc (E.V.q x) (E.V.hq x) (E.V.L x) (m x) (hm x) (E.V.xs x) (E.V.pub x) (pi x) (τ x) (d x) (dChild x)) :=
  let L1 := mkPackLevGens1 E hm gM
  let L2 := mkPackLevGens2 E hm L1
  have hq := small_selView_q E.V
  have hj : ∀ x, Depth.kk (E.V.q x) - (m x + 1) < Depth.kk (E.V.q x) := fun x => by have := hm x; omega
  have hPowLr := small_selView_twoPowLr E.V
  have hPowLin1 := small_selView_twoPowLin1 E.V (j := fun x => Depth.kk (E.V.q x) - (m x + 1)) (fun _ => Nat.sub_le _ _)
  have hPowLinCh : Small Γ (fun x => 2 ^ (linAt (E.V.q x) (Depth.kk (E.V.q x) - (m x + 1)) + 1 + Prop21.addrExp (E.V.q x) (m x + 1))) := by
    have h0 := small_selView_twoPowLin1 E.V (j := fun x => Depth.kk (E.V.q x) - m x) (fun _ => Nat.sub_le _ _)
    refine Small.mono h0 fun x => ?_
    have hj1 : Depth.kk (E.V.q x) - (m x + 1) + 1 = Depth.kk (E.V.q x) - m x := by have := hm x; omega
    have hH : Depth.kk (E.V.q x) - (Depth.kk (E.V.q x) - (m x + 1)) = m x + 1 := by have := hm x; omega
    have hlin : linAt (E.V.q x) (Depth.kk (E.V.q x) - m x) =
        linAt (E.V.q x) (Depth.kk (E.V.q x) - (m x + 1)) + 1 + Prop21.addrExp (E.V.q x) (m x + 1) := by
      rw [← hj1]; simp [linAt, hH]
    rw [← hlin]; exact Nat.pow_le_pow_right (by omega) (by omega)
  have hLinCh : Small Γ (fun x => linAt (E.V.q x) (Depth.kk (E.V.q x) - (m x + 1)) + 1 + Prop21.addrExp (E.V.q x) (m x + 1)) :=
    Small.mono hPowLinCh (fun _ => le_of_lt Nat.lt_two_pow_self)
  have hAddr : Small Γ (fun x => Prop21.addrExp (E.V.q x) (m x + 1)) := by
    refine Small.mono (Small.add (Small.of_le_mul 3 hq (fun _ => le_rfl)) (Small.const 9)) fun x => ?_
    unfold Prop21.addrExp
    have h1 := hcL_le_c6f (E.V.q x) (m x + 1)
    have h2 := jcL_le_c6f (E.V.q x) (m x + 1); omega
  have hQS := small_selView_qSz E.V hj
  have hM := small_selView_Mgrp E.V hj
  let gPowLinCh : Gen Γ (fun x => valOfNat (2 ^ (linAt (E.V.q x) (Depth.kk (E.V.q x) - (m x + 1)) + 1 + Prop21.addrExp (E.V.q x) (m x + 1)))) :=
    congr (shiftLNat (constNat 1) (addNat (addNat L1.gLin (constNat 1)) (Gen.addrExp E.V.gQ L1.gH)) hLinCh) (fun x => by simp)
  let gHC := roundHcL E.V.gQ L1.gH
  let gJC := roundJcL E.V.gQ L1.gH
  let gAddr : Gen Γ (fun x =>
      valOfFinVec (fun i : Fin (Prop21.addrExp (E.V.q x) (m x + 1)) =>
        valOfNat (wRoot (E.V.q x) (E.V.L x) (Prop21.addrReg (E.V.q x) (m x + 1)
          ((packSupW (E.V.q x) (E.V.hq x) (E.V.L x) (m x) (hm x) (τ x) (d x)).addr) i))) _root_.id) :=
    congr
      (tabulate (fun x => Prop21.addrExp (E.V.q x) (m x + 1))
        (fun x i => valOfNat (wRoot (E.V.q x) (E.V.L x) (Prop21.addrReg (E.V.q x) (m x + 1)
          ((packSupW (E.V.q x) (E.V.hq x) (E.V.L x) (m x) (hm x) (τ x) (d x)).addr) i)))
        (Gen.addrExp E.V.gQ L1.gH) hAddr
        (let gHJ := addNat (liftFin gHC) (liftFin gJC)
         let gLo := addNat (liftFin L1.gTD) finIdx
         let gHi := addNat (addNat (addNat (liftFin L1.gTW) (constNat 9)) (mulNat (constNat 2) (liftFin gHC)))
           (subNat finIdx gHJ)
         congr (ite (ltNat finIdx gHJ) gLo gHi) (fun v => by
           unfold packSupW
           rw [pack_addrReg_offset (E.V.q v.x) (E.V.hq v.x) (E.V.L v.x) (m v.x) (hm v.x)
             (τ v.x) (d v.x) ⟨v.i, v.hi⟩]
           by_cases hlt : v.i < Round.hcL (E.V.q v.x) (m v.x + 1) + Round.jcL (E.V.q v.x) (m v.x + 1) <;>
             simp [hlt])))
      (fun _ => by rw [valOfFinVec_id_left, valOfFinVec_id_eq])
  let gIndG : Gen Γ (fun x =>
      valOfFinVec (fun a => valOfNat (wRoot (E.V.q x) (E.V.L x)
        ((packSupW (E.V.q x) (E.V.hq x) (E.V.L x) (m x) (hm x) (τ x) (d x)).indG a))) _root_.id) :=
    congr (iotaRange L2.gIndGB L1.gM_grp hM) (fun x =>
      congrArg (fun f => valOfFinVec f _root_.id) (funext fun a =>
        congrArg valOfNat ((pack_sup_scr_offsets (E.V.q x) (E.V.hq x) (E.V.L x) (m x) (hm x)
          (τ x) (d x)).2.2.2.2.2.2.2.1 a).symm))
  let gPI : Gen Γ (fun x =>
      valOfFinVec (fun idx => valOfNat (wRoot (E.V.q x) (E.V.L x)
        ((packSupW (E.V.q x) (E.V.hq x) (E.V.L x) (m x) (hm x) (τ x) (d x)).regNL (.inl (finProdFinEquiv.symm idx))))) _root_.id) :=
    congr (iotaRange L2.gCallB (mulNat L1.gQS L1.gQS) (Small.mul hQS hQS)) (fun x =>
      congrArg (fun f => valOfFinVec f _root_.id) (funext fun idx =>
        congrArg valOfNat ((pack_sup_scr_offsets (E.V.q x) (E.V.hq x) (E.V.L x) (m x) (hm x)
          (τ x) (d x)).1 idx).symm))
  let gGP := emitPackSupGP E hm (τ := τ) (d := d) L1.gScrB L2.gPowLr L2.gPowLin1 hPowLr hPowLin1
  let gGChild : Gen Γ (fun x =>
      valOfFinVec (fun idx => valOfNat (wRoot (E.V.q x) (E.V.L x)
        ((packSupW (E.V.q x) (E.V.hq x) (E.V.L x) (m x) (hm x) (τ x) (d x)).gChild
          (Prop21.eIn (selLr (E.V.L x)) (linAt (E.V.q x) (Depth.kk (E.V.q x) - (m x + 1)) + 1 + Prop21.addrExp (E.V.q x) (m x + 1)) idx)))) _root_.id) :=
    congr (iotaRange L2.gGChB (mulNat L2.gPowLr gPowLinCh) (Small.mul hPowLr hPowLinCh)) (fun x =>
      congrArg (fun f => valOfFinVec f _root_.id) (funext fun idx =>
        congrArg valOfNat ((pack_sup_scr_offsets (E.V.q x) (E.V.hq x) (E.V.L x) (m x) (hm x)
          (τ x) (d x)).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 idx).symm))
  let gTmp : Gen Γ (fun x => valOfNat (wRoot (E.V.q x) (E.V.L x)
      ((packSupW (E.V.q x) (E.V.hq x) (E.V.L x) (m x) (hm x) (τ x) (d x)).tmp))) :=
    congr (addNat L2.gGChB (mulNat L2.gPowLr gPowLinCh)) (fun x => congrArg valOfNat
      (pack_sup_scr_offsets (E.V.q x) (E.V.hq x) (E.V.L x) (m x) (hm x)
        (τ x) (d x)).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.symm)
  let gSupply := congr (emitPackSupplyForCall E hm (pi := pi) (τ := τ) (d := d) gM gTau gD gHoist gQMat) (fun _ => rfl)
  congr
    (emitPackedChildWrapDesc E.V.hq (fun _ => by omega) hm
      (W := fun x => packSupW (E.V.q x) (E.V.hq x) (E.V.L x) (m x) (hm x) (τ x) (d x))
      E.V.gQ L1.gH gAddr gIndG gPI gGP gGChild gTmp gSupply gDChild)
    (fun _ => rfl)

/-- Emit the `(2 ^ hc) × 3` packed slot-call `CircuitDesc` array for one packed path `pi` at height `m + 1`,
given hoisted `(hY, fwd, preComp)` and the child-row array `gPrevRow`. -/
private def emitPackSlotCallsForPi {Γ : GenCtx} (E : Pass3Env Γ)
    {m : Γ.X → ℕ} (hm : ∀ x, m x < Depth.kk (E.V.q x))
    {pi : ∀ x, Fin (numPaths (E.V.q x) (Depth.kk (E.V.q x) - (m x + 1)))}
    {dPrev : ∀ x, Fin (numPaths (E.V.q x) (Depth.kk (E.V.q x) - m x)) → CircuitDesc (SelRWC (E.V.q x) (E.V.L x))}
    (gM : Gen Γ (fun x => valOfNat (m x)))
    (gPi : Gen Γ (fun x => valOfNat (pi x).1))
    (gPrevRow : Gen Γ (fun x => valOfFinVec (fun p => descValOf (wRoot (E.V.q x) (E.V.L x)) (dPrev x p)) _root_.id))
    (gHoist : Gen Γ (fun x => packHoistVal (E.V.q x) (E.V.hq x) (E.V.L x) (m x) (hm x) (E.V.pub x))) :
    Gen Γ (fun x =>
      valOfFinVec (fun τ : Fin (2 ^ Round.hcL (E.V.q x) (m x + 1)) =>
        valOfFinVec (fun d : Fin 3 =>
          descValOf (wRoot (E.V.q x) (E.V.L x))
            (packWrapDesc (E.V.q x) (E.V.hq x) (E.V.L x) (m x) (hm x) (E.V.xs x) (E.V.pub x) (pi x) τ d
              (dPrev x (childPathIdx (hm x) (pi x) τ)))) _root_.id) _root_.id) :=
  let gQ := E.V.gQ
  let gH := addNat gM (constNat 1)
  let gJ := subNat (depthKK gQ) gH
  let gLin : Gen Γ (fun x => valOfNat (linAt (E.V.q x) (Depth.kk (E.V.q x) - (m x + 1)))) :=
    congr (getValD E.gLinTab gJ) (fun x => by rw [valGetD_valOfFinVec _ _ _ (by have := hm x; omega)]; rfl)
  let gW : Gen Γ (fun x => valOfNat (wLevHC (E.V.q x) (m x + 1))) :=
    congr (getValD E.gWLevTab gM) (fun x => by rw [valGetD_valOfFinVec _ _ (m x) (by have := hm x; omega)]; rfl)
  let gBInfo : Gen Γ (fun x => Gen.levelBankInfoVal (E.V.q x) (E.V.hq x) (E.V.pub x)
      (Depth.kk (E.V.q x) - (m x + 1)) (by have := hm x; omega)) :=
    congr (getValD E.gBankTab gJ) (fun x => by
      unfold allBankInfoVal; rw [valGetD_valOfFinVec _ _ _ (by have := hm x; omega)]; rfl)
  let gRb := congr (getValD gBInfo (constNat 0)) (fun x => (levelBankInfoVal_fields (E.V.hq x) (E.V.pub x) (by have := hm x; omega)).1)
  let gRbW := mulNat gRb gW
  have hPowHc := small_selView_twoPowHc E.V (h := fun x => m x + 1) (fun x => by have := hm x; omega)
  have hHc : Small Γ (fun x => Round.hcL (E.V.q x) (m x + 1)) := Small.mono hPowHc (fun _ => le_of_lt Nat.lt_two_pow_self)
  have hPowLin1 := small_selView_twoPowLin1 E.V (j := fun x => Depth.kk (E.V.q x) - (m x + 1)) (fun _ => Nat.sub_le _ _)
  have hRb := small_selView_bankRC E.V (j := fun x => Depth.kk (E.V.q x) - (m x + 1)) (fun x => by have := hm x; omega)
  have hW := small_selView_wLevHC E.V (H := fun x => m x + 1) (fun _ => by omega) (fun x => by have := hm x; omega)
  have hRbW := Small.mul hRb hW
  let gPowHc : Gen Γ (fun x => valOfNat (2 ^ Round.hcL (E.V.q x) (m x + 1))) :=
    congr (shiftLNat (constNat 1) (roundHcL gQ gH) hHc) (fun x => by simp)
  let cT := finArgCtx Γ (fun x => 2 ^ Round.hcL (E.V.q x) (m x + 1)) hPowHc
  let ET := E.liftFin (hn := hPowHc)
  congr
    (tabulate (fun x => 2 ^ Round.hcL (E.V.q x) (m x + 1))
      (fun x τ =>
        valOfFinVec (fun d : Fin 3 =>
          descValOf (wRoot (E.V.q x) (E.V.L x))
            (packWrapDesc (E.V.q x) (E.V.hq x) (E.V.L x) (m x) (hm x) (E.V.xs x) (E.V.pub x) (pi x) τ d
              (dPrev x (childPathIdx (hm x) (pi x) τ)))) _root_.id)
      gPowHc hPowHc
      (let gQMat : Gen cT (fun u => packSlotQMatVal (E.V.q u.x) (E.V.hq u.x) (E.V.L u.x) (m u.x) (hm u.x)
           (E.V.xs u.x) (E.V.pub u.x) (pi u.x) ⟨u.i, u.hi⟩) :=
         congr
           (emitPackSlotQMat ET.V (m := fun u => m u.x) (fun u => hm u.x)
             (pi := fun u => pi u.x) (τ := fun u => ⟨u.i, u.hi⟩)
             (liftFin gM) (liftFin gJ) (liftFin gLin) (liftFin gRbW) (liftFin gPowHc) (liftFin gPi) finIdx
             ET.gPathSubTab ET.gMatsTab (small_liftFin hPowHc hPowLin1) (small_liftFin hPowHc hRbW))
           (fun _ => rfl)
       let gChIdx := addNat (mulNat (liftFin gPi) (liftFin gPowHc)) finIdx
       let gDChild : Emits cT (fun u => wRoot (E.V.q u.x) (E.V.L u.x))
           (fun u => dPrev u.x (childPathIdx (hm u.x) (pi u.x) ⟨u.i, u.hi⟩)) :=
         congr (getValD (liftFin gPrevRow) gChIdx) (fun u => by
           have hval := childPathIdx_val (hm u.x) (pi u.x) ⟨u.i, u.hi⟩
           have hlt := (childPathIdx (hm u.x) (pi u.x) ⟨u.i, u.hi⟩).2
           rw [← hval, valGetD_valOfFinVec _ _ _ hlt]; rfl)
       let gPairT := pair gQMat gDChild
       bind gPairT <|
         let EB := ET.liftBind (hf₁ := gPairT.small)
         let ED := EB.liftFin (hn := Small.const 3)
         congr
           (tabulate (Γ := bindCtx cT gPairT.small) (fun _ => 3)
             (fun u d =>
               descValOf (wRoot (E.V.q u.x) (E.V.L u.x))
                 (packWrapDesc (E.V.q u.x) (E.V.hq u.x) (E.V.L u.x) (m u.x) (hm u.x) (E.V.xs u.x) (E.V.pub u.x)
                   (pi u.x) ⟨u.i, u.hi⟩ d
                   (dPrev u.x (childPathIdx (hm u.x) (pi u.x) ⟨u.i, u.hi⟩))))
             (constNat 3) (Small.const 3)
             (emitPackWrapForCall ED (m := fun z => m z.x.x) (fun z => hm z.x.x)
               (pi := fun z => pi z.x.x) (τ := fun z => ⟨z.x.i, z.x.hi⟩) (d := fun z => ⟨z.i, z.hi⟩)
               (dChild := fun z => dPrev z.x.x (childPathIdx (hm z.x.x) (pi z.x.x) ⟨z.x.i, z.x.hi⟩))
               (liftFin (liftBind (liftFin gM))) (liftFin (liftBind finIdx)) finIdx
               (liftFin (liftBind (liftFin gHoist)))
               (liftFin (fst (bindVal (hf₁ := gPairT.small))))
               (liftFin (snd (bindVal (hf₁ := gPairT.small))))))
           (fun _ => by rw [valOfFinVec_id_left, valOfFinVec_id_eq])))
    (fun _ => by rw [valOfFinVec_id_left, valOfFinVec_id_eq])

/-- Helper: emit flattened `resFlat` array for packed level `m + 1`. -/
private def emitPackResFlat {Γ : GenCtx} (E : Pass3Env Γ)
    {m : Γ.X → ℕ} (hm : ∀ x, m x < Depth.kk (E.V.q x))
    (gM : Gen Γ (fun x => valOfNat (m x))) :
    Gen Γ (fun x =>
      valOfFinVec (fun idx : Fin (2 ^ Round.hcL (E.V.q x) (m x + 1) * ((3 * 1) * (wLevHC (E.V.q x) (m x + 2) + wLevHC (E.V.q x) (m x + 2)))) =>
        let p := finProdFinEquiv.symm idx
        let r := finProdFinEquiv.symm p.2
        valOfNat (wRoot (E.V.q x) (E.V.L x) ((packNodeWiresAt (E.V.q x) (E.V.hq x) (E.V.L x) (m x) (hm x)).resFlat p.1 r.1 r.2)))
        _root_.id) :=
  let gQ := E.V.gQ
  let gH := addNat gM (constNat 1)
  let gJ := subNat (depthKK gQ) gH
  let gWP : Gen Γ (fun x => valOfNat (wLevHC (E.V.q x) (m x + 2))) :=
    congr (getValD E.gWLevTab gH) (fun x => by rw [valGetD_valOfFinVec _ _ _ (by have := hm x; omega)]; rfl)
  let gLy : Gen Γ (fun x => levLayoutVal (levLayoutAt (E.V.q x) (E.V.L x) (Depth.kk (E.V.q x) - (m x + 1)))) :=
    congr (getValD E.gLayoutTab gJ) (fun x => by rw [valGetD_valOfFinVec _ _ _ (by have := hm x; omega)]; rfl)
  let gResB := congr (getValD gLy (constNat 5)) (fun x => (levLayoutVal_getArrD _).2.2.2.2.2.1)
  have hPowHc := small_selView_twoPowHc E.V (h := fun x => m x + 1) (fun x => by have := hm x; omega)
  have hHc : Small Γ (fun x => Round.hcL (E.V.q x) (m x + 1)) := Small.mono hPowHc (fun _ => le_of_lt Nat.lt_two_pow_self)
  have hWP := small_selView_wLevHC E.V (H := fun x => m x + 2) (fun _ => by omega) (fun x => by have := hm x; omega)
  let gPowHc : Gen Γ (fun x => valOfNat (2 ^ Round.hcL (E.V.q x) (m x + 1))) :=
    congr (shiftLNat (constNat 1) (roundHcL gQ gH) hHc) (fun x => by simp)
  let gLen := mulNat gPowHc (mulNat (mulNat (constNat 3) (constNat 1)) (addNat gWP gWP))
  congr (iotaRange gResB gLen (Small.mul hPowHc (Small.of_le_mul 3 (Small.add hWP hWP) (fun _ => by omega)))) (fun x => by
    congr 1; funext idx
    set p := finProdFinEquiv.symm idx
    set r := finProdFinEquiv.symm p.2
    set du := finProdFinEquiv.symm r.1
    have hdu2 : du.2 = 0 := Subsingleton.elim _ _
    change valOfNat _ = valOfNat (wRoot _ _ ((packNodeWiresAt _ _ _ _ _).res p.1 du.1 du.2 r.2))
    rw [hdu2, pack_nw_res]
    have h1 := finProd_div_mod_val idx
    have h2 := finProd_div_mod_val p.2
    have h3 := finProd_div_mod_val r.1
    have hdu2v : (finProdFinEquiv.symm r.1).2.1 = 0 := congrArg Fin.val hdu2
    congr 1; nlinarith)

/-- Generic packed-level height step parameterized by ANY child-row `dPrev` / `gPrevRow`.
Used BOTH for the real `Gen.scan` (`dPrev = pathBuildDescAt ... m`) AND for the dummy-child
`descTable_small` size bound (`dPrev = fun _ => .gates []`). -/
private def emitPackedDescStepAux {Γ : GenCtx} (E : Pass3Env Γ)
    {m : Γ.X → ℕ} (hm : ∀ x, m x < Depth.kk (E.V.q x))
    {dPrev : ∀ x, Fin (numPaths (E.V.q x) (Depth.kk (E.V.q x) - m x)) → CircuitDesc (SelRWC (E.V.q x) (E.V.L x))}
    (gM : Gen Γ (fun x => valOfNat (m x)))
    (gPrevRow : Gen Γ (fun x => valOfFinVec (fun p => descValOf (wRoot (E.V.q x) (E.V.L x)) (dPrev x p)) _root_.id)) :
    Gen Γ (fun x =>
      let H := m x + 1
      let ch := descLevel_upto (E.V.q x) (E.V.hq x) (E.V.pub x) H (by omega) (by have := hm x; omega)
      valOfFinVec (fun pi : Fin (numPaths (E.V.q x) (Depth.kk (E.V.q x) - H)) =>
        descValOf (wRoot (E.V.q x) (E.V.L x))
          (nodeAssembleDesc (E.V.q x) (E.V.hq x) H (by have := hm x; omega)
            (packNodeWiresAt (E.V.q x) (E.V.hq x) (E.V.L x) (m x) (hm x))
            (packPathProg (E.V.q x) (E.V.hq x) (E.V.L x) (m x) (hm x) (E.V.xs x) pi)
            (fun τ d =>
              (packCallWiresOfNodeC (scrNFn (E.V.q x) (m x))
                (packNodeWiresAt (E.V.q x) (E.V.hq x) (E.V.L x) (m x) (hm x)) τ d).toSupC.packedChildWrapDesc
                (E.V.hq x) (by omega) (hm x) (E.V.pub x)
                (packedSlotGC (E.V.hq x) (hm x) ch.mat
                  (packPathProg (E.V.q x) (E.V.hq x) (E.V.L x) (m x) (hm x) (E.V.xs x) pi)
                  (Prop21.colAtSlot (E.V.q x) H τ))
                (dPrev x (childPathIdx (hm x) pi τ))))) _root_.id) :=
  let gHoist := emitPackHoistedGateLists E hm gM
  bind gHoist <|
    let EB := E.liftBind (hf₁ := gHoist.small)
    let gM_b := liftBind gM
    let gH_b := addNat gM_b (constNat 1)
    let gJ_b := subNat (depthKK EB.V.gQ) gH_b
    have hNP := small_selView_numPaths EB.V (j := fun x => Depth.kk (EB.V.q x) - (m x + 1)) (fun _ => Nat.sub_le _ _)
    let gNP : Gen (bindCtx Γ gHoist.small) (fun x => valOfNat (numPaths (EB.V.q x) (Depth.kk (EB.V.q x) - (m x + 1)))) :=
      congr (getValD EB.gNumPathsTab gJ_b) (fun x => by rw [valGetD_valOfFinVec _ _ _ (by have := hm x; omega)]; rfl)
    let cP := finArgCtx (bindCtx Γ gHoist.small) (fun x => numPaths (EB.V.q x) (Depth.kk (EB.V.q x) - (m x + 1))) hNP
    let EP := EB.liftFin (hn := hNP)
    let gQ := EP.V.gQ
    let gM_p := liftFin gM_b
    let gH_p := addNat gM_p (constNat 1)
    let gJ_p := subNat (depthKK gQ) gH_p
    let gLr : Gen cP (fun u => valOfNat (selLr (EP.V.L u))) :=
      congr (divNat (addNat EP.V.gL (constNat 1)) (constNat 2)) (fun _ => rfl)
    let gLc : Gen cP (fun u => valOfNat (selLc (EP.V.L u))) :=
      congr (divNat EP.V.gL (constNat 2)) (fun _ => rfl)
    let gLin : Gen cP (fun u => valOfNat (linAt (EP.V.q u) (Depth.kk (EP.V.q u) - (m u.x + 1)))) :=
      congr (getValD EP.gLinTab gJ_p) (fun u => by
        rw [valGetD_valOfFinVec _ _ _ (by have hqeq : EP.V.q u = E.V.q u.x := rfl; rw [hqeq]; have := hm u.x; omega)]; rfl)
    let gWP : Gen cP (fun u => valOfNat (wLevHC (EP.V.q u) (m u.x + 2))) :=
      congr (getValD EP.gWLevTab gH_p) (fun u => by
        rw [valGetD_valOfFinVec _ _ _ (by have hqeq : EP.V.q u = E.V.q u.x := rfl; rw [hqeq]; have := hm u.x; omega)]; rfl)
    have hWP := small_selView_wLevHC EP.V (H := fun u => m u.x + 2) (fun _ => by omega)
      (fun u => by have hqeq : EP.V.q u = E.V.q u.x := rfl; rw [hqeq]; have := hm u.x; omega)
    let gRSH : Gen cP (fun u => valOfNat (rSeedC (EP.V.q u) (Depth.kk (EP.V.q u) - (Depth.kk (EP.V.q u) - (m u.x + 1))))) :=
      congr (genRSeedC gQ gH_p) (fun u => congrArg (fun k => valOfNat (rSeedC (EP.V.q u) k))
        (by have hqeq : EP.V.q u = E.V.q u.x := rfl; rw [hqeq]; have := hm u.x; omega))
    let gPreSeed : Gen cP (fun u => valOfZMod2RectMat (Prop21.extMat
        (preSeedTableC (EP.V.hq u) (packPathProg (EP.V.q u) (EP.V.hq u) (EP.V.L u) (m u.x) (hm u.x) (EP.V.xs u) ⟨u.i, u.hi⟩)))) :=
      congr
        (emitSeedMat EP.V EP.hxsArr (j := fun u => Depth.kk (EP.V.q u) - (m u.x + 1)) (fun _ => Nat.sub_le _ _)
          (pi := fun u => ⟨u.i, u.hi⟩) false gJ_p gLr gLc gLin gRSH finIdx EP.gDescTab EP.gPathSubTab
          (small_selView_twoPowLr EP.V) (small_selView_twoPowLc EP.V)
          (small_selView_twoPowLin1 EP.V (fun _ => Nat.sub_le _ _))
          (small_selView_rSeedC EP.V (h := fun u => Depth.kk (EP.V.q u) - (Depth.kk (EP.V.q u) - (m u.x + 1)))
            (fun u => by have hqeq : EP.V.q u = E.V.q u.x := rfl; rw [hqeq]; have := hm u.x; omega)))
        (fun u => by
          dsimp only; rw [if_neg Bool.false_ne_true]
          refine valOfZMod2RectMat_extMat_preSeed_cast (EP.V.hq u)
            (by have hqeq : EP.V.q u = E.V.q u.x := rfl; rw [hqeq]; have := hm u.x; omega)
            (fun r c uB => (castFDesc_trans _ _ _).symm))
    let gPostSeed : Gen cP (fun u => valOfZMod2RectMat (Prop21.extMat
        (postSeedTableC (EP.V.hq u) (packPathProg (EP.V.q u) (EP.V.hq u) (EP.V.L u) (m u.x) (hm u.x) (EP.V.xs u) ⟨u.i, u.hi⟩)))) :=
      congr
        (emitSeedMat EP.V EP.hxsArr (j := fun u => Depth.kk (EP.V.q u) - (m u.x + 1)) (fun _ => Nat.sub_le _ _)
          (pi := fun u => ⟨u.i, u.hi⟩) true gJ_p gLr gLc gLin gRSH finIdx EP.gDescTab EP.gPathSubTab
          (small_selView_twoPowLr EP.V) (small_selView_twoPowLc EP.V)
          (small_selView_twoPowLin1 EP.V (fun _ => Nat.sub_le _ _))
          (small_selView_rSeedC EP.V (h := fun u => Depth.kk (EP.V.q u) - (Depth.kk (EP.V.q u) - (m u.x + 1)))
            (fun u => by have hqeq : EP.V.q u = E.V.q u.x := rfl; rw [hqeq]; have := hm u.x; omega)))
        (fun u => by
          dsimp only; rw [if_pos rfl]
          refine valOfZMod2RectMat_extMat_postSeed_cast (EP.V.hq u)
            (by have hqeq : EP.V.q u = E.V.q u.x := rfl; rw [hqeq]; have := hm u.x; omega)
            (fun r c uB => (castFDesc_trans _ _ _).symm))
    let gPoly : Gen cP (fun u =>
        gateListValOf (wRoot (EP.V.q u) (EP.V.L u))
          ((polyWalshGatesC (EP.V.q u) (EP.V.hq u) (m u.x + 1)
            (by have hqeq : EP.V.q u = E.V.q u.x := rfl; rw [hqeq]; have := hm u.x; omega)).map
            (Gate.map (packNodeWiresAt (EP.V.q u) (EP.V.hq u) (EP.V.L u) (m u.x) (hm u.x)).walshPhi))) :=
      congr (getValD EP.gPolyTab gJ_p) (fun u => (nw_polyWalsh_pack (EP.V.q u) (EP.V.hq u) (EP.V.L u) (m u.x) (hm u.x)).symm)
    let gResFlat := emitPackResFlat EP (m := fun u => m u.x) (fun u => hm u.x) gM_p
    let gPrePost := emitNodePrePostFromLayout EP (h := fun u => m u.x + 1) (j := fun u => Depth.kk (EP.V.q u) - (m u.x + 1))
      (fun u => by have hqeq : EP.V.q u = E.V.q u.x := rfl; rw [hqeq]; have := hm u.x; omega) (fun _ => Nat.sub_le _ _)
      (NW := fun u => packNodeWiresAt (EP.V.q u) (EP.V.hq u) (EP.V.L u) (m u.x) (hm u.x))
      (fun u => packNodeWiresAt_matches (EP.V.q u) (EP.V.hq u) (EP.V.L u) (m u.x) (hm u.x))
      (P := fun u => packPathProg (EP.V.q u) (EP.V.hq u) (EP.V.L u) (m u.x) (hm u.x) (EP.V.xs u) ⟨u.i, u.hi⟩)
      gH_p gJ_p (constNat 1) gWP (Small.const 1) hWP gResFlat gPoly gPreSeed gPostSeed
    let gDCall := emitPackSlotCallsForPi EP (m := fun u => m u.x) (fun u => hm u.x)
      (pi := fun u => ⟨u.i, u.hi⟩) (dPrev := fun u => dPrev u.x)
      gM_p finIdx (liftFin (liftBind gPrevRow)) (liftFin (bindVal (hf₁ := gHoist.small)))
    let gLoop := emitNodeSlotLoopFromLayout EP (h := fun u => m u.x + 1) (j := fun u => Depth.kk (EP.V.q u) - (m u.x + 1))
      (fun u => by have hqeq : EP.V.q u = E.V.q u.x := rfl; rw [hqeq]; have := hm u.x; omega) (fun _ => Nat.sub_le _ _)
      (NW := fun u => packNodeWiresAt (EP.V.q u) (EP.V.hq u) (EP.V.L u) (m u.x) (hm u.x))
      (fun u => packNodeWiresAt_matches (EP.V.q u) (EP.V.hq u) (EP.V.L u) (m u.x) (hm u.x))
      gH_p gJ_p gDCall
    let gNode := emitNodeAssembleFromPrePost EP.V.hq
      (fun u => by have hqeq : EP.V.q u = E.V.q u.x := rfl; rw [hqeq]; have := hm u.x; omega) gPrePost gLoop
    congr
      (tabulate (Γ := bindCtx Γ gHoist.small) (fun x => numPaths (E.V.q x) (Depth.kk (E.V.q x) - (m x + 1)))
        (fun x pi =>
          descValOf (wRoot (E.V.q x) (E.V.L x))
            (nodeAssembleDesc (E.V.q x) (E.V.hq x) (m x + 1) (by have := hm x; omega)
              (packNodeWiresAt (E.V.q x) (E.V.hq x) (E.V.L x) (m x) (hm x))
              (packPathProg (E.V.q x) (E.V.hq x) (E.V.L x) (m x) (hm x) (E.V.xs x) pi)
              (fun τ d =>
                packWrapDesc (E.V.q x) (E.V.hq x) (E.V.L x) (m x) (hm x) (E.V.xs x) (E.V.pub x) pi τ d
                  (dPrev x (childPathIdx (hm x) pi τ)))))
        gNP hNP gNode)
      (fun _ => by rw [valOfFinVec_id_left, valOfFinVec_id_eq]; rfl)

/-! ### 5.4c: Zero-arithmetic `descTable_small` via linear child-reuse recurrence + `Gen.small` -/

private lemma bitLen_arr_eq_sum (l : List Val) :
    (Val.arr l).bitLen = 1 + (l.map fun v => 1 + v.bitLen).sum :=
  Val.bitLen_arr l

private lemma bitLen_valOfFinVec_eq_sum {n : ℕ} (f : Fin n → Val) :
    (valOfFinVec f _root_.id).bitLen = 1 + ∑ i : Fin n, (1 + (f i).bitLen) := by
  rw [valOfFinVec_id_eq, bitLen_arr_eq_sum, List.map_ofFn, List.sum_ofFn]
  rfl

private lemma bitLen_elem_le_arr {l : List Val} {v : Val} (hv : v ∈ l) :
    v.bitLen ≤ (Val.arr l).bitLen := by
  rw [bitLen_arr_eq_sum]
  have hmem : 1 + v.bitLen ∈ l.map (fun u => 1 + u.bitLen) := List.mem_map.mpr ⟨v, hv, rfl⟩
  have hle := List.le_sum_of_mem hmem
  omega

private lemma bitLen_packedChildWrapDesc_le {q H Lr Lc LinP : ℕ} {ι : Type} [DecidableEq ι]
    (w : ι → ℕ) (W : PackSupWiresC q H Lr Lc LinP ι) (hq : 4095 ≤ q) (hH1 : 1 ≤ H)
    (hH : H ≤ Depth.kk q) (pub : PublicLevelData q)
    (G : Bits (Fin (Lr + Lc + LinP)) → Fin (Prop21.Mgrp q (Depth.kk q - H)) →
      Fin (Prop21.qSz q (Depth.kk q - H)) × Fin (Prop21.qSz q (Depth.kk q - H)) →
      Fin (nTrHC q H) → Matrix (Fin (wLevHC q H)) (Fin (wLevHC q H)) (ZMod 2))
    (dChild : CircuitDesc ι) :
    (descValOf w (W.packedChildWrapDesc hq hH1 hH pub G dChild)).bitLen ≤
      (descValOf w (W.packedChildWrapDesc hq hH1 hH pub G (.gates []))).bitLen +
        (descValOf w dChild).bitLen := by
  unfold PackSupWiresC.packedChildWrapDesc
  simp only [bitLen_descValOf_seq]
  omega

private lemma bitLen_colourStepDesc_le {ι : Type} [DecidableEq ι] {h j nW : ℕ} {CW CD ColAnc : Type}
    (w : ι → ℕ) (W : ColWiresC ι h j nW CW CD ColAnc) (eW : Fin nW ≃ Prog.WN h j CW)
    (prep colQ chMd : List (Gate ι)) (dCall dBase : Fin 3 → CircuitDesc ι) (B : ℕ)
    (hB : ∀ d : Fin 3, (descValOf w (dCall d)).bitLen ≤ (descValOf w (dBase d)).bitLen + B) :
    (descValOf w (colourStepDesc W eW prep colQ chMd dCall)).bitLen ≤
      (descValOf w (colourStepDesc W eW prep colQ chMd dBase)).bitLen + 3 * B := by
  unfold colourStepDesc callStepDesc
  simp only [bitLen_descValOf_seq]
  have h0 := hB 0; have h1 := hB 1; have h2 := hB 2; omega

private lemma bitLen_timeSlotDesc_le {ι : Type} {h nW : ℕ} {W : Type}
    (w : ι → ℕ) (eW : Fin nW ≃ W) (adj en eAnc : ι) (cA : Bool → Fin h → Bool)
    (ts : Fin (h + 1) → ι) (sig : W → ι) (anc : Prop21.TsAnc h nW → ι)
    (dMid dBase : CircuitDesc ι) (B : ℕ)
    (hB : (descValOf w dMid).bitLen ≤ (descValOf w dBase).bitLen + B) :
    (descValOf w (timeSlotDesc eW adj en eAnc cA ts sig anc dMid)).bitLen ≤
      (descValOf w (timeSlotDesc eW adj en eAnc cA ts sig anc dBase)).bitLen + B := by
  unfold timeSlotDesc
  simp only [bitLen_descValOf_seq]
  omega

private lemma bitLen_circSeqFinDesc_le {ι : Type*} (w : ι → ℕ) :
    ∀ {n : ℕ} (d dBase : Fin n → CircuitDesc ι) (B : Fin n → ℕ),
      (∀ i, (descValOf w (d i)).bitLen ≤ (descValOf w (dBase i)).bitLen + B i) →
      (descValOf w (circSeqFinDesc d)).bitLen ≤
        (descValOf w (circSeqFinDesc dBase)).bitLen + ∑ i : Fin n, B i
  | 0, _, _, _, _ => by simp [circSeqFinDesc]
  | n + 1, d, dBase, B, hB => by
      simp only [circSeqFinDesc, bitLen_descValOf_seq, Fin.sum_univ_succ]
      have h0 := hB 0
      have ih := bitLen_circSeqFinDesc_le w (fun i => d i.succ) (fun i => dBase i.succ)
        (fun i => B i.succ) (fun i => hB i.succ)
      omega

private lemma bitLen_nodeAssembleDesc_le {q : ℕ} (hq : 4095 ≤ q) {h : ℕ} (hh : h < Depth.kk q + 1)
    {Lr Lc Lin Kper wP scrCall : ℕ} {ι : Type} [DecidableEq ι] (w : ι → ℕ)
    (W : NodeWiresC q h Lr Lc Lin Kper wP scrCall ι)
    (P : Bits (Fin Lr) → Bits (Fin Lc) → Bits (Fin Lin) → Round.FDesc (polyWalshFamC q) (h + 1))
    (dCall dBase : Fin (2 ^ Round.hcL q h) → Fin 3 → CircuitDesc ι)
    (B : Fin (2 ^ Round.hcL q h) → ℕ)
    (hB : ∀ τ d, (descValOf w (dCall τ d)).bitLen ≤ (descValOf w (dBase τ d)).bitLen + B τ) :
    (descValOf w (nodeAssembleDesc q hq h hh W P dCall)).bitLen ≤
      (descValOf w (nodeAssembleDesc q hq h hh W P dBase)).bitLen + 3 * ∑ τ, B τ := by
  unfold nodeAssembleDesc
  simp only [bitLen_descValOf_seq]
  have hloop := bitLen_circSeqFinDesc_le w
    (fun τ => timeSlotDesc (eWNCompL q h) W.adj W.en W.tsE (Prop21.colAtSlot q h τ) W.ts W.sig W.tsAnc
      (colourStepDesc W.colWiresC (eWNCompL q h)
        (colPrepWC W.colWiresC (Prop21.colAtSlot q h τ))
        (colTestWC W.colWiresC (Prop21.colAtSlot q h τ))
        (colChMdWC W.colWiresC) (dCall τ)))
    (fun τ => timeSlotDesc (eWNCompL q h) W.adj W.en W.tsE (Prop21.colAtSlot q h τ) W.ts W.sig W.tsAnc
      (colourStepDesc W.colWiresC (eWNCompL q h)
        (colPrepWC W.colWiresC (Prop21.colAtSlot q h τ))
        (colTestWC W.colWiresC (Prop21.colAtSlot q h τ))
        (colChMdWC W.colWiresC) (dBase τ)))
    (fun τ => 3 * B τ)
    (fun τ => bitLen_timeSlotDesc_le _ _ _ _ _ _ _ _ _ _ _ _
      (bitLen_colourStepDesc_le _ _ _ _ _ _ _ _ _ (fun d => hB τ d)))
  rw [← Finset.mul_sum] at hloop
  omega

private lemma nodeAssembleDesc_pack_decEq_eq (q : ℕ) (hq : 4095 ≤ q) (L m : ℕ) (hm : m < Depth.kk q)
    (xs : Bits (Fin L) → Round.FDesc (polyWalshFamC q) (Depth.kk q + 1))
    (pub : PublicLevelData q) (pi : Fin (numPaths q (Depth.kk q - (m + 1))))
    (dChild : Fin (2 ^ Round.hcL q (m + 1)) → Fin 3 → CircuitDesc (SelRWC q L))
    (d₁ d₂ : DecidableEq (SelRWC q L)) :
    @nodeAssembleDesc q hq (m + 1) (by omega) _ _ _ _ _ _ (SelRWC q L) d₁
      (packNodeWiresAt q hq L m hm) (packPathProg q hq L m hm xs pi)
      (fun τ d => @PackSupWiresC.packedChildWrapDesc _ _ _ _ _ _
        ((packCallWiresOfNodeC (scrNFn q m) (packNodeWiresAt q hq L m hm) τ d).toSupC) d₁
        hq (by omega) hm pub
        (packedSlotGC hq hm (descLevel_upto q hq pub (m + 1) (by omega) (by omega)).mat
          (packPathProg q hq L m hm xs pi) (Prop21.colAtSlot q (m + 1) τ)) (dChild τ d)) =
    @nodeAssembleDesc q hq (m + 1) (by omega) _ _ _ _ _ _ (SelRWC q L) d₂
      (packNodeWiresAt q hq L m hm) (packPathProg q hq L m hm xs pi)
      (fun τ d => @PackSupWiresC.packedChildWrapDesc _ _ _ _ _ _
        ((packCallWiresOfNodeC (scrNFn q m) (packNodeWiresAt q hq L m hm) τ d).toSupC) d₂
        hq (by omega) hm pub
        (packedSlotGC hq hm (descLevel_upto q hq pub (m + 1) (by omega) (by omega)).mat
          (packPathProg q hq L m hm xs pi) (Prop21.colAtSlot q (m + 1) τ)) (dChild τ d)) := by
  have hd : d₁ = d₂ := Subsingleton.elim d₁ d₂
  subst hd; rfl

private lemma bitLen_nodeAssembleDesc_pack_le (q : ℕ) (hq : 4095 ≤ q) (L m : ℕ) (hm : m < Depth.kk q)
    (xs : Bits (Fin L) → Round.FDesc (polyWalshFamC q) (Depth.kk q + 1))
    (pub : PublicLevelData q)
    (pi : Fin (numPaths q (Depth.kk q - (m + 1)))) :
    let H := m + 1
    let ch := descLevel_upto q hq pub H (by omega) (by omega)
    let NW := packNodeWiresAt q hq L m hm
    let P := packPathProg q hq L m hm xs pi
    let dummyNode := nodeAssembleDesc q hq H (by omega) NW P fun τ d =>
      (packCallWiresOfNodeC (scrNFn q m) NW τ d).toSupC.packedChildWrapDesc hq (by omega) hm pub
        (packedSlotGC hq hm ch.mat P (Prop21.colAtSlot q H τ)) (.gates [])
    (descValOf (wRoot q L) (pathBuildDescAt q hq L xs pub (m + 1) hm pi)).bitLen ≤
      (descValOf (wRoot q L) dummyNode).bitLen +
        3 * ∑ τ : Fin (2 ^ Round.hcL q H),
          (descValOf (wRoot q L) (pathBuildDescAt q hq L xs pub m (le_of_lt hm) (childPathIdx hm pi τ))).bitLen := by
  intro H ch NW P dummyNode
  rw [pathBuildDescAt_succ q hq L xs pub m hm pi]
  rw [nodeAssembleDesc_pack_decEq_eq q hq L m hm xs pub pi
    (fun τ _ => pathBuildDescAt q hq L xs pub m (le_of_lt hm) (childPathIdx hm pi τ))
    _ (instDecEqRootWireC _ _ _ _ _)]
  exact bitLen_nodeAssembleDesc_le hq (by omega) (wRoot q L) NW P _ _ _
    (fun τ d => bitLen_packedChildWrapDesc_le _ _ _ _ _ _ _ _)

/-- Canonical equivalence packaging `childPathIdx hm` as a bijection on path indices. -/
private def childPathEquiv {q m : ℕ} (hm : m < Depth.kk q) :
    Fin (numPaths q (Depth.kk q - (m + 1))) × Fin (2 ^ Round.hcL q (m + 1)) ≃
      Fin (numPaths q (Depth.kk q - m)) :=
  have hj1 : Depth.kk q - (m + 1) + 1 = Depth.kk q - m := by omega
  have hH : Depth.kk q - (Depth.kk q - (m + 1)) = m + 1 := by omega
  (Equiv.prodCongr (Equiv.refl _) (finCongr (congrArg (fun k => 2 ^ Round.hcL q k) hH.symm))).trans
    (finProdFinEquiv.trans (finCongr (by rw [← hj1]; rfl)))

private lemma childPathEquiv_apply {q m : ℕ} (hm : m < Depth.kk q)
    (pi : Fin (numPaths q (Depth.kk q - (m + 1)))) (τ : Fin (2 ^ Round.hcL q (m + 1))) :
    childPathEquiv hm (pi, τ) = childPathIdx hm pi τ := by
  apply Fin.ext
  rw [childPathIdx_val]
  simp only [childPathEquiv, Equiv.trans_apply, Equiv.prodCongr_apply, Equiv.refl_apply,
    Prod.map_apply, finProdFinEquiv_apply_val, finCongr_apply, Fin.val_cast]
  have hH : Depth.kk q - (Depth.kk q - (m + 1)) = m + 1 := by omega
  rw [hH]; ring

private lemma bitLen_descArrRow_succ_le (q : ℕ) (hq : 4095 ≤ q) (L m : ℕ) (hm : m < Depth.kk q)
    (xs : Bits (Fin L) → Round.FDesc (polyWalshFamC q) (Depth.kk q + 1))
    (pub : PublicLevelData q) :
    let H := m + 1
    let ch := descLevel_upto q hq pub H (by omega) (by omega)
    let dummyRow : Val := valOfFinVec (fun pi : Fin (numPaths q (Depth.kk q - H)) =>
      descValOf (wRoot q L)
        (nodeAssembleDesc q hq H (by omega) (packNodeWiresAt q hq L m hm)
          (packPathProg q hq L m hm xs pi)
          (fun τ d =>
            (packCallWiresOfNodeC (scrNFn q m) (packNodeWiresAt q hq L m hm) τ d).toSupC.packedChildWrapDesc
              hq (by omega) hm pub
              (packedSlotGC hq hm ch.mat (packPathProg q hq L m hm xs pi) (Prop21.colAtSlot q H τ))
              (.gates [])))) _root_.id
    (descArrRow q hq L xs pub (m + 1) hm).bitLen ≤
      dummyRow.bitLen + 3 * (descArrRow q hq L xs pub m (le_of_lt hm)).bitLen := by
  intro H ch dummyRow
  unfold descArrRow
  rw [bitLen_valOfFinVec_eq_sum, bitLen_valOfFinVec_eq_sum, bitLen_valOfFinVec_eq_sum]
  have hstep :
      ∑ pi : Fin (numPaths q (Depth.kk q - H)),
        (1 + (descValOf (wRoot q L) (pathBuildDescAt q hq L xs pub (m + 1) hm pi)).bitLen) ≤
      ∑ pi : Fin (numPaths q (Depth.kk q - H)),
        (1 + (descValOf (wRoot q L)
          (nodeAssembleDesc q hq H (by omega) (packNodeWiresAt q hq L m hm)
            (packPathProg q hq L m hm xs pi)
            (fun τ d =>
              (packCallWiresOfNodeC (scrNFn q m) (packNodeWiresAt q hq L m hm) τ d).toSupC.packedChildWrapDesc
                hq (by omega) hm pub
                (packedSlotGC hq hm ch.mat (packPathProg q hq L m hm xs pi) (Prop21.colAtSlot q H τ))
                (.gates [])))).bitLen) +
        3 * ∑ pi : Fin (numPaths q (Depth.kk q - H)),
          ∑ τ : Fin (2 ^ Round.hcL q H),
            (descValOf (wRoot q L) (pathBuildDescAt q hq L xs pub m (le_of_lt hm) (childPathIdx hm pi τ))).bitLen := by
    calc ∑ pi : Fin (numPaths q (Depth.kk q - H)),
          (1 + (descValOf (wRoot q L) (pathBuildDescAt q hq L xs pub (m + 1) hm pi)).bitLen)
        ≤ ∑ pi : Fin (numPaths q (Depth.kk q - H)),
          ((1 + (descValOf (wRoot q L)
            (nodeAssembleDesc q hq H (by omega) (packNodeWiresAt q hq L m hm)
              (packPathProg q hq L m hm xs pi)
              (fun τ d =>
                (packCallWiresOfNodeC (scrNFn q m) (packNodeWiresAt q hq L m hm) τ d).toSupC.packedChildWrapDesc
                  hq (by omega) hm pub
                  (packedSlotGC hq hm ch.mat (packPathProg q hq L m hm xs pi) (Prop21.colAtSlot q H τ))
                  (.gates [])))).bitLen) +
            3 * ∑ τ : Fin (2 ^ Round.hcL q H),
              (descValOf (wRoot q L) (pathBuildDescAt q hq L xs pub m (le_of_lt hm) (childPathIdx hm pi τ))).bitLen) :=
          Finset.sum_le_sum fun pi _ => by
            dsimp only [H, ch]
            have h := bitLen_nodeAssembleDesc_pack_le q hq L m hm xs pub pi
            omega
      _ = _ := by rw [Finset.sum_add_distrib, ← Finset.mul_sum]
  have hbij :
      ∑ pi : Fin (numPaths q (Depth.kk q - H)),
        ∑ τ : Fin (2 ^ Round.hcL q H),
          (descValOf (wRoot q L) (pathBuildDescAt q hq L xs pub m (le_of_lt hm) (childPathIdx hm pi τ))).bitLen =
      ∑ u : Fin (numPaths q (Depth.kk q - m)),
        (descValOf (wRoot q L) (pathBuildDescAt q hq L xs pub m (le_of_lt hm) u)).bitLen := by
    rw [← Fintype.sum_prod_type']
    refine Fintype.sum_equiv (childPathEquiv hm) _ _ (fun p => ?_)
    rw [childPathEquiv_apply]
  have hsum_le :
      ∑ u : Fin (numPaths q (Depth.kk q - m)),
        (descValOf (wRoot q L) (pathBuildDescAt q hq L xs pub m (le_of_lt hm) u)).bitLen ≤
      ∑ u : Fin (numPaths q (Depth.kk q - m)),
        (1 + (descValOf (wRoot q L) (pathBuildDescAt q hq L xs pub m (le_of_lt hm) u)).bitLen) :=
    Finset.sum_le_sum fun _ _ => by omega
  rw [hbij] at hstep
  dsimp only [H, ch] at hstep hsum_le ⊢
  omega

/-- Linear recurrence bound: if `R(0) ≤ a` and `R(m+1) ≤ b + 3 * R(m)`, then
`R(m) ≤ 3 ^ m * (a + m * b)`. -/
private lemma lin_rec_three_bound (R : ℕ → ℕ) (B0 B1 N : ℕ)
    (h0 : R 0 ≤ B0) (hstep : ∀ m < N, R (m + 1) ≤ B1 + 3 * R m) :
    ∀ m ≤ N, R m ≤ 3 ^ m * (B0 + m * B1) := by
  intro m hm
  induction m with
  | zero => simpa using h0
  | succ m ih =>
      have h1 := hstep m (by omega)
      have h2 := ih (by omega)
      have hpos : 1 ≤ 3 ^ (m + 1) := Nat.one_le_pow _ _ (by omega)
      calc R (m + 1)
          ≤ B1 + 3 * R m := h1
        _ ≤ B1 + 3 * (3 ^ m * (B0 + m * B1)) := Nat.add_le_add_left (Nat.mul_le_mul_left 3 h2) B1
        _ ≤ 3 ^ (m + 1) * B1 + 3 ^ (m + 1) * (B0 + m * B1) := by
            have h1' : B1 ≤ 3 ^ (m + 1) * B1 := Nat.le_mul_of_pos_left B1 hpos
            have h2' : 3 * (3 ^ m * (B0 + m * B1)) = 3 ^ (m + 1) * (B0 + m * B1) := by
              rw [pow_succ]; ring
            omega
        _ = 3 ^ (m + 1) * (B0 + (m + 1) * B1) := by ring

/-- **Zero-arithmetic `descTable_small`**: every prefix of the Pass 3 `D_arr` table has bit length
bounded by a uniform polynomial in `Γ.size x`, proved directly from `(emitLeafDescArr E).small` and
`(tabulate emitPackedDescStepAux (dummy := .gates [])).small` plus `3 ^ m ≤ (2 ^ q) ^ 2`. -/
private lemma descTable_small {Γ : GenCtx} (E : Pass3Env Γ) :
    ∃ c, ∀ x t (ht : t ≤ Depth.kk (E.V.q x)),
      (descArrPrefix (E.V.q x) (E.V.hq x) (E.V.L x) (E.V.xs x) (E.V.pub x) (t + 1) (by omega)).bitLen ≤
        polyBd c (Γ.size x) := by
  have hLeafSmall : ∃ c0, ∀ x,
      (descArrRow (E.V.q x) (E.V.hq x) (E.V.L x) (E.V.xs x) (E.V.pub x) 0 (Nat.zero_le _)).bitLen ≤
        polyBd c0 (Γ.size x) := (emitLeafDescArr E).small
  have hKK : Small Γ (fun x => Depth.kk (E.V.q x)) :=
    Small.mono (small_selView_q E.V) (fun x => by have := kk_succ_le (E.V.q x); omega)
  let cM := finArgCtx Γ (fun x => Depth.kk (E.V.q x)) hKK
  let EM := E.liftFin (hn := hKK)
  have hNP_m : Small cM (fun u => numPaths (EM.V.q u) (Depth.kk (EM.V.q u) - u.i)) :=
    small_selView_numPaths EM.V (j := fun u => Depth.kk (EM.V.q u) - u.i) (fun _ => Nat.sub_le _ _)
  let gNP_m : Gen cM (fun u => valOfNat (numPaths (EM.V.q u) (Depth.kk (EM.V.q u) - u.i))) :=
    congr (getValD EM.gNumPathsTab (subNat (depthKK EM.V.gQ) finIdx)) (fun u => by
      rw [valGetD_valOfFinVec _ _ _ (by have := u.hi; omega)]; rfl)
  let gEmptyRow : Gen cM (fun u =>
      valOfFinVec (fun _ : Fin (numPaths (EM.V.q u) (Depth.kk (EM.V.q u) - u.i)) =>
        descValOf (wRoot (EM.V.q u) (EM.V.L u)) (.gates [])) _root_.id) :=
    congr
      (tabulate (fun u => numPaths (EM.V.q u) (Depth.kk (EM.V.q u) - u.i))
        (fun u _ => descValOf (wRoot (EM.V.q u) (EM.V.L u)) (.gates []))
        gNP_m hNP_m (Emits.gates emptyArr))
      (fun _ => by rw [valOfFinVec_id_left, valOfFinVec_id_eq])
  let gDummyTab :=
    tabulate (fun x => Depth.kk (E.V.q x))
      (fun x m =>
        let H := m.1 + 1
        let ch := descLevel_upto (E.V.q x) (E.V.hq x) (E.V.pub x) H (by omega) (by omega)
        valOfFinVec (fun pi : Fin (numPaths (E.V.q x) (Depth.kk (E.V.q x) - H)) =>
          descValOf (wRoot (E.V.q x) (E.V.L x))
            (nodeAssembleDesc (E.V.q x) (E.V.hq x) H (by omega)
              (packNodeWiresAt (E.V.q x) (E.V.hq x) (E.V.L x) m.1 m.2)
              (packPathProg (E.V.q x) (E.V.hq x) (E.V.L x) m.1 m.2 (E.V.xs x) pi)
              (fun τ d =>
                (packCallWiresOfNodeC (scrNFn (E.V.q x) m.1)
                  (packNodeWiresAt (E.V.q x) (E.V.hq x) (E.V.L x) m.1 m.2) τ d).toSupC.packedChildWrapDesc
                  (E.V.hq x) (by omega) m.2 (E.V.pub x)
                  (packedSlotGC (E.V.hq x) m.2 ch.mat
                    (packPathProg (E.V.q x) (E.V.hq x) (E.V.L x) m.1 m.2 (E.V.xs x) pi)
                    (Prop21.colAtSlot (E.V.q x) H τ))
                  (.gates [])))) _root_.id)
      (depthKK E.V.gQ) hKK
      (emitPackedDescStepAux EM (m := fun u => u.i) (fun u => u.hi)
        (dPrev := fun _ _ => .gates []) finIdx gEmptyRow)
  obtain ⟨c0, hc0⟩ := hLeafSmall
  obtain ⟨c1, hc1⟩ := gDummyTab.small
  have hDummyElem : ∀ x (m : ℕ) (hm : m < Depth.kk (E.V.q x)),
      let H := m + 1
      let ch := descLevel_upto (E.V.q x) (E.V.hq x) (E.V.pub x) H (by omega) (by omega)
      (valOfFinVec (fun pi : Fin (numPaths (E.V.q x) (Depth.kk (E.V.q x) - H)) =>
        descValOf (wRoot (E.V.q x) (E.V.L x))
          (nodeAssembleDesc (E.V.q x) (E.V.hq x) H (by omega)
            (packNodeWiresAt (E.V.q x) (E.V.hq x) (E.V.L x) m hm)
            (packPathProg (E.V.q x) (E.V.hq x) (E.V.L x) m hm (E.V.xs x) pi)
            (fun τ d =>
              (packCallWiresOfNodeC (scrNFn (E.V.q x) m)
                (packNodeWiresAt (E.V.q x) (E.V.hq x) (E.V.L x) m hm) τ d).toSupC.packedChildWrapDesc
                (E.V.hq x) (by omega) hm (E.V.pub x)
                (packedSlotGC (E.V.hq x) hm ch.mat
                  (packPathProg (E.V.q x) (E.V.hq x) (E.V.L x) m hm (E.V.xs x) pi)
                  (Prop21.colAtSlot (E.V.q x) H τ))
                (.gates [])))) _root_.id).bitLen ≤ polyBd c1 (Γ.size x) := fun x m hm => by
    have hmem :
        (valOfFinVec (fun pi : Fin (numPaths (E.V.q x) (Depth.kk (E.V.q x) - (m + 1))) =>
          descValOf (wRoot (E.V.q x) (E.V.L x))
            (nodeAssembleDesc (E.V.q x) (E.V.hq x) (m + 1) (by omega)
              (packNodeWiresAt (E.V.q x) (E.V.hq x) (E.V.L x) m hm)
              (packPathProg (E.V.q x) (E.V.hq x) (E.V.L x) m hm (E.V.xs x) pi)
              (fun τ d =>
                (packCallWiresOfNodeC (scrNFn (E.V.q x) m)
                  (packNodeWiresAt (E.V.q x) (E.V.hq x) (E.V.L x) m hm) τ d).toSupC.packedChildWrapDesc
                  (E.V.hq x) (by omega) hm (E.V.pub x)
                  (packedSlotGC (E.V.hq x) hm
                    (descLevel_upto (E.V.q x) (E.V.hq x) (E.V.pub x) (m + 1) (by omega) (by omega)).mat
                    (packPathProg (E.V.q x) (E.V.hq x) (E.V.L x) m hm (E.V.xs x) pi)
                    (Prop21.colAtSlot (E.V.q x) (m + 1) τ))
                  (.gates [])))) _root_.id) ∈
        (List.ofFn fun m' : Fin (Depth.kk (E.V.q x)) =>
          valOfFinVec (fun pi : Fin (numPaths (E.V.q x) (Depth.kk (E.V.q x) - (m'.1 + 1))) =>
            descValOf (wRoot (E.V.q x) (E.V.L x))
              (nodeAssembleDesc (E.V.q x) (E.V.hq x) (m'.1 + 1) (by omega)
                (packNodeWiresAt (E.V.q x) (E.V.hq x) (E.V.L x) m'.1 m'.2)
                (packPathProg (E.V.q x) (E.V.hq x) (E.V.L x) m'.1 m'.2 (E.V.xs x) pi)
                (fun τ d =>
                  (packCallWiresOfNodeC (scrNFn (E.V.q x) m'.1)
                    (packNodeWiresAt (E.V.q x) (E.V.hq x) (E.V.L x) m'.1 m'.2) τ d).toSupC.packedChildWrapDesc
                    (E.V.hq x) (by omega) m'.2 (E.V.pub x)
                    (packedSlotGC (E.V.hq x) m'.2
                      (descLevel_upto (E.V.q x) (E.V.hq x) (E.V.pub x) (m'.1 + 1) (by omega) (by omega)).mat
                      (packPathProg (E.V.q x) (E.V.hq x) (E.V.L x) m'.1 m'.2 (E.V.xs x) pi)
                      (Prop21.colAtSlot (E.V.q x) (m'.1 + 1) τ))
                    (.gates [])))) _root_.id) :=
      List.mem_ofFn.mpr ⟨⟨m, hm⟩, rfl⟩
    have htab := hc1 x
    dsimp only at htab
    rw [valOfFinVec_id_left] at htab
    exact (bitLen_elem_le_arr hmem).trans htab
  have hRowSmall : Small Γ (fun x =>
      1 + (E.V.q x + 1) * (1 + (2 ^ E.V.q x) ^ 2 * (polyBd c0 (Γ.size x) + E.V.q x * polyBd c1 (Γ.size x)))) :=
    Small.add (Small.const 1)
      (Small.mul (Small.add (small_selView_q E.V) (Small.const 1))
        (Small.add (Small.const 1)
          (Small.mul (Small.pow_const E.V.h2Q 2)
            (Small.add ⟨c0, fun _ => le_rfl⟩ (Small.mul (small_selView_q E.V) ⟨c1, fun _ => le_rfl⟩)))))
  rcases hRowSmall with ⟨c, hc⟩
  refine ⟨c, fun x t ht => ?_⟩
  let R : ℕ → ℕ := fun m =>
    if hm : m ≤ Depth.kk (E.V.q x) then
      (descArrRow (E.V.q x) (E.V.hq x) (E.V.L x) (E.V.xs x) (E.V.pub x) m hm).bitLen
    else 0
  have hR0 : R 0 ≤ polyBd c0 (Γ.size x) := by
    dsimp only [R]; rw [dif_pos (Nat.zero_le _)]; exact hc0 x
  have hRstep : ∀ m < Depth.kk (E.V.q x), R (m + 1) ≤ polyBd c1 (Γ.size x) + 3 * R m := fun m hm => by
    dsimp only [R]; rw [dif_pos (Nat.succ_le_of_lt hm), dif_pos (le_of_lt hm)]
    exact (bitLen_descArrRow_succ_le (E.V.q x) (E.V.hq x) (E.V.L x) m hm (E.V.xs x) (E.V.pub x)).trans
      (Nat.add_le_add_right (hDummyElem x m hm) _)
  have hRbd := lin_rec_three_bound R (polyBd c0 (Γ.size x)) (polyBd c1 (Γ.size x)) (Depth.kk (E.V.q x)) hR0 hRstep
  have hRowLe : ∀ m (hm : m ≤ Depth.kk (E.V.q x)),
      (descArrRow (E.V.q x) (E.V.hq x) (E.V.L x) (E.V.xs x) (E.V.pub x) m hm).bitLen ≤
        (2 ^ E.V.q x) ^ 2 * (polyBd c0 (Γ.size x) + E.V.q x * polyBd c1 (Γ.size x)) := fun m hm => by
    have h1 := hRbd m hm
    dsimp only [R] at h1; rw [dif_pos hm] at h1
    have hmq : m ≤ E.V.q x := le_trans hm (by have := kk_succ_le (E.V.q x); omega)
    have h3m : 3 ^ m ≤ (2 ^ E.V.q x) ^ 2 := by
      calc 3 ^ m ≤ 4 ^ m := Nat.pow_le_pow_left (by omega) m
        _ = (2 ^ m) ^ 2 := by rw [show (4 : ℕ) = 2 ^ 2 from rfl, ← pow_mul, mul_comm, pow_mul]
        _ ≤ (2 ^ E.V.q x) ^ 2 := Nat.pow_le_pow_left (Nat.pow_le_pow_right (by omega) hmq) 2
    exact h1.trans (Nat.mul_le_mul h3m (Nat.add_le_add_left (Nat.mul_le_mul_right _ hmq) _))
  unfold descArrPrefix
  rw [bitLen_arr_eq_sum, List.map_ofFn, List.sum_ofFn]
  have hsum :
      ∑ m : Fin (t + 1), (1 + (descArrRow (E.V.q x) (E.V.hq x) (E.V.L x) (E.V.xs x) (E.V.pub x) m.1 (by omega)).bitLen) ≤
      (t + 1) * (1 + (2 ^ E.V.q x) ^ 2 * (polyBd c0 (Γ.size x) + E.V.q x * polyBd c1 (Γ.size x))) := by
    calc ∑ m : Fin (t + 1), (1 + (descArrRow (E.V.q x) (E.V.hq x) (E.V.L x) (E.V.xs x) (E.V.pub x) m.1 (by omega)).bitLen)
        ≤ ∑ _m : Fin (t + 1), (1 + (2 ^ E.V.q x) ^ 2 * (polyBd c0 (Γ.size x) + E.V.q x * polyBd c1 (Γ.size x))) :=
          Finset.sum_le_sum fun m _ => Nat.add_le_add_left (hRowLe m.1 (by omega)) 1
      _ = (t + 1) * (1 + (2 ^ E.V.q x) ^ 2 * (polyBd c0 (Γ.size x) + E.V.q x * polyBd c1 (Γ.size x))) := by
          simp
  have htq : t + 1 ≤ E.V.q x + 1 := by have := kk_succ_le (E.V.q x); omega
  exact (Nat.add_le_add_left (hsum.trans (Nat.mul_le_mul_right _ htq)) 1).trans (hc x)

/-! ### 5.4d: Pass 3 bottom-up `Gen.scan` emitter `emitDescArr` -/

/-- Pass 3: emit the full `(kk q + 1)`-height bottom-up `CircuitDesc` table `descArrVal`
in `Depth.kk q` `Gen.scan` steps. -/
private def emitDescArr {Γ : GenCtx} (E : Pass3Env Γ) :
    Gen Γ (fun x => descArrVal (E.V.q x) (E.V.hq x) (E.V.L x) (E.V.xs x) (E.V.pub x)) :=
  have hKK : Small Γ (fun x => Depth.kk (E.V.q x)) :=
    Small.mono (small_selView_q E.V) (fun x => by have := kk_succ_le (E.V.q x); omega)
  have hStateSmall : ∃ c, ∀ x m, m ≤ Depth.kk (E.V.q x) →
      (if hm : m ≤ Depth.kk (E.V.q x) then
        descArrPrefix (E.V.q x) (E.V.hq x) (E.V.L x) (E.V.xs x) (E.V.pub x) (m + 1) (by omega)
      else .int 0).bitLen ≤ polyBd c (Γ.size x) := by
    obtain ⟨c, hc⟩ := descTable_small E
    exact ⟨c, fun x m hm => by rw [dif_pos hm]; exact hc x m hm⟩
  let gInit : Gen Γ (fun x =>
      if hm : 0 ≤ Depth.kk (E.V.q x) then
        descArrPrefix (E.V.q x) (E.V.hq x) (E.V.L x) (E.V.xs x) (E.V.pub x) 1 (by omega)
      else .int 0) :=
    congr (arr1 (emitLeafDescArr E)) (fun x => by
      rw [dif_pos (Nat.zero_le _)]
      unfold descArrPrefix
      simp [List.ofFn_succ, List.ofFn_zero])
  let gScan :=
    scan (fun x => Depth.kk (E.V.q x))
      (fun x m =>
        if hm : m ≤ Depth.kk (E.V.q x) then
          descArrPrefix (E.V.q x) (E.V.hq x) (E.V.L x) (E.V.xs x) (E.V.pub x) (m + 1) (by omega)
        else .int 0)
      (depthKK E.V.gQ) hKK gInit hStateSmall
      (let sc := scanStepCtx Γ (fun x => Depth.kk (E.V.q x))
          (fun x m =>
            if hm : m ≤ Depth.kk (E.V.q x) then
              descArrPrefix (E.V.q x) (E.V.hq x) (E.V.L x) (E.V.xs x) (E.V.pub x) (m + 1) (by omega)
            else .int 0) hKK hStateSmall
       let Esc := E.liftScan (hn := hKK) (hs := hStateSmall)
       let gPrevRow : Gen sc (fun z =>
           valOfFinVec (fun p : Fin (numPaths (Esc.V.q z) (Depth.kk (Esc.V.q z) - z.i)) =>
             descValOf (wRoot (Esc.V.q z) (Esc.V.L z))
               (pathBuildDescAt (Esc.V.q z) (Esc.V.hq z) (Esc.V.L z) (Esc.V.xs z) (Esc.V.pub z)
                 z.i (le_of_lt z.hi) p)) _root_.id) :=
         congr (getValD scanState scanIdx) (fun z => by
           rw [dif_pos (le_of_lt z.hi)]
           unfold descArrPrefix descArrRow
           rw [valGetD_arr, List.getD_eq_getElem?_getD,
             List.getElem?_eq_getElem (by simp), Option.getD_some, List.getElem_ofFn])
       let gNextRow : Gen sc (fun z =>
           descArrRow (Esc.V.q z) (Esc.V.hq z) (Esc.V.L z) (Esc.V.xs z) (Esc.V.pub z) (z.i + 1) z.hi) :=
         congr
           (emitPackedDescStepAux Esc (m := fun z => z.i) (fun z => z.hi)
             (dPrev := fun z p => pathBuildDescAt (Esc.V.q z) (Esc.V.hq z) (Esc.V.L z)
               (Esc.V.xs z) (Esc.V.pub z) z.i (le_of_lt z.hi) p)
             scanIdx gPrevRow)
           (fun z => by
             unfold descArrRow
             exact congrArg (fun f => valOfFinVec f _root_.id) (funext fun pi =>
               congrArg (descValOf (wRoot (Esc.V.q z) (Esc.V.L z))) (by
                 rw [pathBuildDescAt_succ (Esc.V.q z) (Esc.V.hq z) (Esc.V.L z) (Esc.V.xs z)
                   (Esc.V.pub z) z.i z.hi pi]
                 exact (nodeAssembleDesc_pack_decEq_eq (Esc.V.q z) (Esc.V.hq z) (Esc.V.L z) z.i z.hi
                   (Esc.V.xs z) (Esc.V.pub z) pi
                   (fun τ _ => pathBuildDescAt (Esc.V.q z) (Esc.V.hq z) (Esc.V.L z) (Esc.V.xs z)
                     (Esc.V.pub z) z.i (le_of_lt z.hi) (childPathIdx z.hi pi τ))
                   _ (instDecEqRootWireC _ _ _ _ _)).symm)))
       congr
         (pushArr (congr scanState (fun z => by rw [dif_pos (le_of_lt z.hi)]; rfl)) gNextRow)
         (fun z => by
           rw [dif_pos (Nat.succ_le_of_lt z.hi)]
           unfold descArrPrefix
           congr 1
           apply List.ext_getElem
           · simp
           · intro i hi1 hi2
             have hi : i < z.i + 2 := by rw [List.length_ofFn] at hi2; exact hi2
             by_cases hlt : i < z.i + 1
             · rw [List.getElem_append_left (by simp [hlt]), List.getElem_ofFn, List.getElem_ofFn]
             · have heq : i = z.i + 1 := by omega
               subst heq
               rw [List.getElem_append_right (by simp), List.getElem_ofFn]
               simp; rfl))
  congr gScan (fun x => by rw [dif_pos le_rfl, descArrPrefix_full])

end Gen

end Pass3DescTable

/-! ## Section 7: Root Wrapper, `emitSelectProg`, `emitSelectProg_runs`, and `compiledSelect_proved` -/

section RootWrapperAndExports

namespace Gen

attribute [local instance 10000] instDecEqRootWireC instFintypeRootWireC

/-- Emit `valOfZMod2RectMat (Prop21.rootGridMat (fun r c => rootLv.mat (rootPC xs r c Fin.elim0) i))`
directly from `allMatsVal[kk q]`. -/
private def emitRootGridMat {Γ : GenCtx} (E : Pass3Env Γ)
    {i : ∀ x, Fin (nTrHC (E.V.q x) (Depth.kk (E.V.q x) + 1))}
    (gI : Gen Γ (fun x => valOfNat (i x).1)) :
    Gen Γ (fun x =>
      let rootLv := descLevel_upto (E.V.q x) (E.V.hq x) (E.V.pub x) (Depth.kk (E.V.q x) + 1) (by omega) le_rfl
      valOfZMod2RectMat (Prop21.rootGridMat (fun r c => rootLv.mat (rootPC (E.V.xs x) r c Fin.elim0) (i x)))) :=
  let gQ := E.V.gQ
  let gKK := depthKK gQ
  let gLr : Gen Γ (fun x => valOfNat (selLr (E.V.L x))) :=
    congr (divNat (addNat E.V.gL (constNat 1)) (constNat 2)) (fun _ => rfl)
  let gLc : Gen Γ (fun x => valOfNat (selLc (E.V.L x))) :=
    congr (divNat E.V.gL (constNat 2)) (fun _ => rfl)
  let gW0 : Gen Γ (fun x => valOfNat (wLevHC (E.V.q x) (Depth.kk (E.V.q x) + 1))) :=
    congr (getValD E.gWLevTab gKK) (fun x => by rw [valGetD_valOfFinVec _ _ _ (Nat.lt_succ_self _)]; rfl)
  have hPowLr := small_selView_twoPowLr E.V
  have hPowLc := small_selView_twoPowLc E.V
  have hLr : Small Γ (fun x => selLr (E.V.L x)) := Small.mono hPowLr (fun _ => le_of_lt Nat.lt_two_pow_self)
  have hLc : Small Γ (fun x => selLc (E.V.L x)) := Small.mono hPowLc (fun _ => le_of_lt Nat.lt_two_pow_self)
  have hW0 := small_selView_wLevHC E.V (H := fun x => Depth.kk (E.V.q x) + 1) (fun _ => by omega) (fun _ => le_rfl)
  have hNR : Small Γ (fun x => 2 ^ selLr (E.V.L x) * wLevHC (E.V.q x) (Depth.kk (E.V.q x) + 1)) :=
    Small.mul hPowLr hW0
  have hNC : Small Γ (fun x => 2 ^ selLc (E.V.L x) * wLevHC (E.V.q x) (Depth.kk (E.V.q x) + 1)) :=
    Small.mul hPowLc hW0
  let gPowLr : Gen Γ (fun x => valOfNat (2 ^ selLr (E.V.L x))) :=
    congr (shiftLNat (constNat 1) gLr hLr) (fun x => by simp)
  let gPowLc : Gen Γ (fun x => valOfNat (2 ^ selLc (E.V.L x))) :=
    congr (shiftLNat (constNat 1) gLc hLc) (fun x => by simp)
  let gNR := mulNat gPowLr gW0
  let gNC := mulNat gPowLc gW0
  let gMatsRoot := getValD E.gMatsTab gKK
  let cR := finArgCtx Γ (fun x => 2 ^ selLr (E.V.L x) * wLevHC (E.V.q x) (Depth.kk (E.V.q x) + 1)) hNR
  let hNC_R := small_liftFin hNR hNC
  congr
    (tabulate (fun x => 2 ^ selLr (E.V.L x) * wLevHC (E.V.q x) (Depth.kk (E.V.q x) + 1))
      (fun x uIdx =>
        let rootLv := descLevel_upto (E.V.q x) (E.V.hq x) (E.V.pub x) (Depth.kk (E.V.q x) + 1) (by omega) le_rfl
        valOfFinVec (fun vIdx : Fin (2 ^ selLc (E.V.L x) * wLevHC (E.V.q x) (Depth.kk (E.V.q x) + 1)) =>
          valOfZMod2 (Prop21.rootGridMat (fun r c => rootLv.mat (rootPC (E.V.xs x) r c Fin.elim0) (i x)) uIdx vIdx))
          _root_.id)
      gNR hNR
      (congr
        (tabulate (Γ := cR) (fun u => 2 ^ selLc (E.V.L u.x) * wLevHC (E.V.q u.x) (Depth.kk (E.V.q u.x) + 1))
          (fun u vIdx =>
            let rootLv := descLevel_upto (E.V.q u.x) (E.V.hq u.x) (E.V.pub u.x) (Depth.kk (E.V.q u.x) + 1) (by omega) le_rfl
            valOfZMod2 (Prop21.rootGridMat (fun r c => rootLv.mat (rootPC (E.V.xs u.x) r c Fin.elim0) (i u.x))
              ⟨u.i, u.hi⟩ vIdx))
          (liftFin gNC) hNC_R
          (let gW0_2 := liftFin (liftFin gW0)
           let gPowLc_2 := liftFin (liftFin gPowLc)
           let gR := divNat (liftFin finIdx) gW0_2
           let gA := modNat (liftFin finIdx) gW0_2
           let gC := divNat finIdx gW0_2
           let gB := modNat finIdx gW0_2
           let gY := addNat (mulNat gR gPowLc_2) gC
           let gMat := getValD (getValD (getValD (liftFin (liftFin gMatsRoot)) gY) (constNat 0)) (liftFin (liftFin gI))
           congr (getValD (getValD gMat gA) gB) (fun z => by
             set x := z.x.x
             have hWpos : 0 < wLevHC (E.V.q x) (Depth.kk (E.V.q x) + 1) := wLevHC_pos (E.V.hq x) _
             have hrLt : z.x.i / wLevHC (E.V.q x) (Depth.kk (E.V.q x) + 1) < 2 ^ selLr (E.V.L x) :=
               Nat.div_lt_of_lt_mul (by rw [mul_comm]; exact z.x.hi)
             have haLt : z.x.i % wLevHC (E.V.q x) (Depth.kk (E.V.q x) + 1) < wLevHC (E.V.q x) (Depth.kk (E.V.q x) + 1) :=
               Nat.mod_lt _ hWpos
             have hcLt : z.i / wLevHC (E.V.q x) (Depth.kk (E.V.q x) + 1) < 2 ^ selLc (E.V.L x) :=
               Nat.div_lt_of_lt_mul (by rw [mul_comm]; exact z.hi)
             have hbLt : z.i % wLevHC (E.V.q x) (Depth.kk (E.V.q x) + 1) < wLevHC (E.V.q x) (Depth.kk (E.V.q x) + 1) :=
               Nat.mod_lt _ hWpos
             have hyLt : z.x.i / wLevHC (E.V.q x) (Depth.kk (E.V.q x) + 1) * 2 ^ selLc (E.V.L x) +
                 z.i / wLevHC (E.V.q x) (Depth.kk (E.V.q x) + 1) < 2 ^ E.V.L x := by
               have hsum : selLr (E.V.L x) + selLc (E.V.L x) = E.V.L x := by unfold selLr selLc; omega
               have hpow : 2 ^ E.V.L x = 2 ^ selLr (E.V.L x) * 2 ^ selLc (E.V.L x) := by
                 conv_lhs => rw [← hsum, pow_add]
               have h1 := Nat.mul_le_mul_right (2 ^ selLc (E.V.L x)) hrLt
               rw [Nat.succ_mul] at h1; omega
             have hMatEq : valGetD (valGetD (valGetD (valGetD (allMatsVal (E.V.q x) (E.V.hq x) (E.V.L x) (E.V.xs x) (E.V.pub x))
                 (Depth.kk (E.V.q x)))
                 (z.x.i / wLevHC (E.V.q x) (Depth.kk (E.V.q x) + 1) * 2 ^ selLc (E.V.L x) +
                   z.i / wLevHC (E.V.q x) (Depth.kk (E.V.q x) + 1))) 0) (i x).1 =
               valOfZMod2Mat ((descLevel_upto (E.V.q x) (E.V.hq x) (E.V.pub x) (Depth.kk (E.V.q x) + 1) (by omega) le_rfl).mat
                 (rootPC (E.V.xs x)
                   (Prop21.bitsEquivFin (selLr (E.V.L x)) ⟨z.x.i / wLevHC (E.V.q x) (Depth.kk (E.V.q x) + 1), hrLt⟩)
                   (Prop21.bitsEquivFin (selLc (E.V.L x)) ⟨z.i / wLevHC (E.V.q x) (Depth.kk (E.V.q x) + 1), hcLt⟩)
                   Fin.elim0) (i x)) := by
               unfold allMatsVal
               rw [valGetD_valOfFinVec _ _ (Depth.kk (E.V.q x)) (Nat.lt_succ_self _)]
               dsimp only [_root_.id]; unfold allMatsRow
               rw [valGetD_valOfFinVec _ _ _ hyLt]; dsimp only [_root_.id]
               have h0 : Depth.kk (E.V.q x) - Depth.kk (E.V.q x) = 0 := Nat.sub_self _
               have hs0 : 0 < subCount (E.V.q x) (Depth.kk (E.V.q x) - Depth.kk (E.V.q x)) := by
                 rw [h0]; simp [subCount]
               rw [valGetD_valOfFinVec _ _ 0 hs0]; dsimp only [_root_.id]
               rw [valGetD_valOfFinVec _ _ (i x).1 (i x).2]; dsimp only [_root_.id]
               rw [rootPC_bitsEquivFin]
               congr 2
               have hgen : ∀ (j : ℕ) (hj0 : j = 0) (hj : j ≤ Depth.kk (E.V.q x))
                   (hH1 : Depth.kk (E.V.q x) + 1 - j = Depth.kk (E.V.q x) + 1)
                   (s : Fin (subCount (E.V.q x) j)),
                   castFDesc hH1 (subDescAt (E.V.q x) (E.V.hq x)
                     (E.V.xs x (Prop21.bitsEquivFin (E.V.L x) ⟨_, hyLt⟩)) j hj s) =
                   E.V.xs x (Prop21.bitsEquivFin (E.V.L x) ⟨_, hyLt⟩) := by
                 intro j hj0; subst hj0; intro _ _ _; rfl
               exact hgen _ h0 _ _ _
             rw [hMatEq]
             unfold valOfZMod2Mat
             rw [valGetD_valOfFinVec _ _ _ haLt]; dsimp only [_root_.id]
             rw [valGetD_valOfFinVec _ _ _ hbLt]; dsimp only [_root_.id]
             dsimp only [x]
             simp only [Prop21.rootGridMat, Matrix.of_apply,
               eOut_eq_div_mod ((E.V.L z.x.x + 1) / 2) (wLevHC (E.V.q z.x.x) (Depth.kk (E.V.q z.x.x) + 1)) hWpos,
               eOut_eq_div_mod (E.V.L z.x.x / 2) (wLevHC (E.V.q z.x.x) (Depth.kk (E.V.q z.x.x) + 1)) hWpos]; rfl)))
        (fun _ => by rw [valOfFinVec_id_left, valOfFinVec_id_eq])))
    (fun x => by
      rw [valOfFinVec_id_left]
      simp only [valOfZMod2RectMat, valOfFinVec, valOfList, List.map_ofFn, Function.comp_def, _root_.id])

/-- Helper: emit `rootGridPrepAllC` gate list for `emitRootAssembly`. -/
private def emitRootGridPrepAll {Γ : GenCtx} (E : Pass3Env Γ)
    (gW0 : Gen Γ (fun x => valOfNat (wLevHC (E.V.q x) (Depth.kk (E.V.q x) + 1))))
    (gNTr0 : Gen Γ (fun x => valOfNat (nTrHC (E.V.q x) (Depth.kk (E.V.q x) + 1))))
    (gEr : Gen Γ (fun x =>
      let scrR := (descLevel_upto (E.V.q x) (E.V.hq x) (E.V.pub x) (Depth.kk (E.V.q x) + 1) (by omega) le_rfl).scrN
        (selLr (E.V.L x)) (selLc (E.V.L x)) 0
      valOfFinVec (fun idx : Fin (2 ^ selLr (E.V.L x)) =>
        valOfNat (selWireIdx (E.V.q x) (E.V.L x) (rootTmpNC (E.V.q x) (selLr (E.V.L x)) (selLc (E.V.L x)) scrR)
          (rootWireMapC (E.V.q x) (E.V.L x) (selLr (E.V.L x)) (selLc (E.V.L x)) scrR
            (rwErC (Prop21.bitsEquivFin (selLr (E.V.L x)) idx))))) _root_.id))
    (gEc : Gen Γ (fun x =>
      let scrR := (descLevel_upto (E.V.q x) (E.V.hq x) (E.V.pub x) (Depth.kk (E.V.q x) + 1) (by omega) le_rfl).scrN
        (selLr (E.V.L x)) (selLc (E.V.L x)) 0
      valOfFinVec (fun idx : Fin (2 ^ selLc (E.V.L x)) =>
        valOfNat (selWireIdx (E.V.q x) (E.V.L x) (rootTmpNC (E.V.q x) (selLr (E.V.L x)) (selLc (E.V.L x)) scrR)
          (rootWireMapC (E.V.q x) (E.V.L x) (selLr (E.V.L x)) (selLc (E.V.L x)) scrR
            (rwEcC (Prop21.bitsEquivFin (selLc (E.V.L x)) idx))))) _root_.id))
    (gBa : Gen Γ (fun x =>
      let scrR := (descLevel_upto (E.V.q x) (E.V.hq x) (E.V.pub x) (Depth.kk (E.V.q x) + 1) (by omega) le_rfl).scrN
        (selLr (E.V.L x)) (selLc (E.V.L x)) 0
      valOfFinVec (fun idx : Fin (2 ^ selLr (E.V.L x) * wLevHC (E.V.q x) (Depth.kk (E.V.q x) + 1)) =>
        valOfNat (selWireIdx (E.V.q x) (E.V.L x) (rootTmpNC (E.V.q x) (selLr (E.V.L x)) (selLc (E.V.L x)) scrR)
          (rootWireMapC (E.V.q x) (E.V.L x) (selLr (E.V.L x)) (selLc (E.V.L x)) scrR
            (rwBaC (Prop21.eOut (selLr (E.V.L x)) (wLevHC (E.V.q x) (Depth.kk (E.V.q x) + 1)) idx))))) _root_.id))
    (gBb : Gen Γ (fun x =>
      let scrR := (descLevel_upto (E.V.q x) (E.V.hq x) (E.V.pub x) (Depth.kk (E.V.q x) + 1) (by omega) le_rfl).scrN
        (selLr (E.V.L x)) (selLc (E.V.L x)) 0
      valOfFinVec (fun idx : Fin (2 ^ selLc (E.V.L x) * wLevHC (E.V.q x) (Depth.kk (E.V.q x) + 1)) =>
        valOfNat (selWireIdx (E.V.q x) (E.V.L x) (rootTmpNC (E.V.q x) (selLr (E.V.L x)) (selLc (E.V.L x)) scrR)
          (rootWireMapC (E.V.q x) (E.V.L x) (selLr (E.V.L x)) (selLc (E.V.L x)) scrR
            (rwBbC (Prop21.eOut (selLc (E.V.L x)) (wLevHC (E.V.q x) (Depth.kk (E.V.q x) + 1)) idx))))) _root_.id))
    (gAcc : Gen Γ (fun x =>
      let scrR := (descLevel_upto (E.V.q x) (E.V.hq x) (E.V.pub x) (Depth.kk (E.V.q x) + 1) (by omega) le_rfl).scrN
        (selLr (E.V.L x)) (selLc (E.V.L x)) 0
      valOfNat (selWireIdx (E.V.q x) (E.V.L x) (rootTmpNC (E.V.q x) (selLr (E.V.L x)) (selLc (E.V.L x)) scrR)
        (rootWireMapC (E.V.q x) (E.V.L x) (selLr (E.V.L x)) (selLc (E.V.L x)) scrR rwAccC))))
    (gResB : Gen Γ (fun x =>
      valOfNat (2 + E.V.L x + E.V.q x + CompileV3.concWorkC (E.V.q x) + 3 +
        2 ^ selLr (E.V.L x) + 2 ^ selLc (E.V.L x) +
        2 ^ selLr (E.V.L x) * wLevHC (E.V.q x) (Depth.kk (E.V.q x) + 1) +
        2 ^ selLc (E.V.L x) * wLevHC (E.V.q x) (Depth.kk (E.V.q x) + 1)))) :
    Gen Γ (fun x =>
      let rootLv := descLevel_upto (E.V.q x) (E.V.hq x) (E.V.pub x) (Depth.kk (E.V.q x) + 1) (by omega) le_rfl
      let scrR := rootLv.scrN (selLr (E.V.L x)) (selLc (E.V.L x)) 0
      gateListValOf (fun v => selWireIdx (E.V.q x) (E.V.L x) (rootTmpNC (E.V.q x) (selLr (E.V.L x)) (selLc (E.V.L x)) scrR)
        (rootWireMapC (E.V.q x) (E.V.L x) (selLr (E.V.L x)) (selLc (E.V.L x)) scrR v))
        (rootGridPrepAllC (q := E.V.q x) (L := E.V.L x) (scrRoot := scrR) rootLv.mat (E.V.xs x))) :=
  have hW0 := small_selView_wLevHC E.V (H := fun x => Depth.kk (E.V.q x) + 1) (fun _ => by omega) (fun _ => le_rfl)
  have hNTr0 := small_selView_nTrHC E.V (H := fun x => Depth.kk (E.V.q x) + 1) (fun _ => by omega) (fun _ => le_rfl)
  have hNTr3 : Small Γ (fun x => nTrHC (E.V.q x) (Depth.kk (E.V.q x) + 1) * 3) :=
    Small.of_le_mul 3 hNTr0 (fun _ => by omega)
  let gW02 := addNat gW0 gW0
  let cG := finArgCtx Γ (fun x => nTrHC (E.V.q x) (Depth.kk (E.V.q x) + 1) * 3) hNTr3
  let EG := E.liftFin (hn := hNTr3)
  let gI : Gen cG (fun u => valOfNat (finProdFinEquiv.symm (⟨u.i, u.hi⟩ : Fin (nTrHC (E.V.q u.x) (Depth.kk (E.V.q u.x) + 1) * 3))).1.1) :=
    divNat finIdx (constNat 3)
  let gD : Gen cG (fun u => valOfNat (finProdFinEquiv.symm (⟨u.i, u.hi⟩ : Fin (nTrHC (E.V.q u.x) (Depth.kk (E.V.q u.x) + 1) * 3))).2.1) :=
    modNat finIdx (constNat 3)
  let gW02_g := liftFin gW02
  let gResIDBase := addNat (liftFin gResB)
    (addNat (mulNat (mulNat (constNat 3) gW02_g) gI) (mulNat gW02_g gD))
  let gResID : Gen cG (fun u =>
      let scrR := (descLevel_upto (E.V.q u.x) (E.V.hq u.x) (E.V.pub u.x) (Depth.kk (E.V.q u.x) + 1) (by omega) le_rfl).scrN
        (selLr (E.V.L u.x)) (selLc (E.V.L u.x)) 0
      valOfFinVec (fun β : Fin (wLevHC (E.V.q u.x) (Depth.kk (E.V.q u.x) + 1) + wLevHC (E.V.q u.x) (Depth.kk (E.V.q u.x) + 1)) =>
        let p := finProdFinEquiv.symm (⟨u.i, u.hi⟩ : Fin (nTrHC (E.V.q u.x) (Depth.kk (E.V.q u.x) + 1) * 3))
        valOfNat (selWireIdx (E.V.q u.x) (E.V.L u.x) (rootTmpNC (E.V.q u.x) (selLr (E.V.L u.x)) (selLc (E.V.L u.x)) scrR)
          (rootWireMapC (E.V.q u.x) (E.V.L u.x) (selLr (E.V.L u.x)) (selLc (E.V.L u.x)) scrR
            (rwResC p.1 p.2 β)))) _root_.id) :=
    congr (iotaRange gResIDBase gW02_g (small_liftFin hNTr3 (Small.add hW0 hW0))) (fun u => by
      congr 1; funext β
      exact congrArg valOfNat (by simp only [selWireIdx_rwResC]; ring))
  let gFBig := emitRootGridMat EG
    (i := fun u => (finProdFinEquiv.symm (⟨u.i, u.hi⟩ : Fin (nTrHC (E.V.q u.x) (Depth.kk (E.V.q u.x) + 1) * 3))).1)
    gI
  congr
    (flatMapArr (fun x => nTrHC (E.V.q x) (Depth.kk (E.V.q x) + 1) * 3)
      (fun x idx =>
        let rootLv := descLevel_upto (E.V.q x) (E.V.hq x) (E.V.pub x) (Depth.kk (E.V.q x) + 1) (by omega) le_rfl
        let scrR := rootLv.scrN (selLr (E.V.L x)) (selLc (E.V.L x)) 0
        let p := finProdFinEquiv.symm idx
        (Prop21.rootGridPrep rwErC rwEcC rwBaC rwBbC rwAccC (rwResC p.1 p.2)
          (fun r c => rootLv.mat (rootPC (E.V.xs x) r c Fin.elim0) p.1)).map
          (gateValOf (fun v => selWireIdx (E.V.q x) (E.V.L x) (rootTmpNC (E.V.q x) (selLr (E.V.L x)) (selLc (E.V.L x)) scrR)
            (rootWireMapC (E.V.q x) (E.V.L x) (selLr (E.V.L x)) (selLc (E.V.L x)) scrR v))))
      (mulNat gNTr0 (constNat 3)) hNTr3
      (emitRootGridPrep (liftFin gW0) (liftFin gEr) (liftFin gEc) (liftFin gBa) (liftFin gBb)
        (liftFin gAcc) gResID gFBig))
    (fun x => by
      unfold rootGridPrepAllC gateListValOf valOfList
      congr 1; rw [List.map_flatMap]
      change (List.finRange (nTrHC (E.V.q x) (Depth.kk (E.V.q x) + 1) * 3)).flatMap _ =
        ((List.finRange (nTrHC (E.V.q x) (Depth.kk (E.V.q x) + 1))).flatMap fun a =>
          (List.finRange 3).map fun b => (a, b)).flatMap _
      rw [flatMap_finRange_eq_ofFn, List.ofFn_eq_map, List.flatMap_map])

/-- Root linear wire-index map on `RootWireC q L (selLr L) (selLc L) scrR`. -/
private def rootWm (q : ℕ) (hq : 4095 ≤ q) (L : ℕ) (pub : PublicLevelData q) :
    RootWireC q L (selLr L) (selLc L)
      ((descLevel_upto q hq pub (Depth.kk q + 1) (by omega) le_rfl).scrN (selLr L) (selLc L) 0) → ℕ :=
  let scrR := (descLevel_upto q hq pub (Depth.kk q + 1) (by omega) le_rfl).scrN (selLr L) (selLc L) 0
  fun v => selWireIdx q L (rootTmpNC q (selLr L) (selLc L) scrR)
    (rootWireMapC q L (selLr L) (selLc L) scrR v)

/-- Helper: emit `(rootPreBaseC, rootDecCC, rootGridPrepAllC)` gate lists for `emitRootAssembly`. -/
private def emitRootPreDecGrid {Γ : GenCtx} (E : Pass3Env Γ) :
    Gen Γ (fun x =>
      let rootLv := descLevel_upto (E.V.q x) (E.V.hq x) (E.V.pub x) (Depth.kk (E.V.q x) + 1) (by omega) le_rfl
      let scrR := rootLv.scrN (selLr (E.V.L x)) (selLc (E.V.L x)) 0
      let wm := rootWm (E.V.q x) (E.V.hq x) (E.V.L x) (E.V.pub x)
      valOfPair
        (valOfPair
          (gateListValOf wm (rootPreBaseC (q := E.V.q x) (L := E.V.L x) (scrRoot := scrR)))
          (gateListValOf wm (rootDecCC (q := E.V.q x) (L := E.V.L x) (scrRoot := scrR))))
        (gateListValOf wm (rootGridPrepAllC (q := E.V.q x) (L := E.V.L x) (scrRoot := scrR) rootLv.mat (E.V.xs x)))) :=
  let gQ := E.V.gQ
  let gL := E.V.gL
  let gKK := depthKK gQ
  let gLr : Gen Γ (fun x => valOfNat (selLr (E.V.L x))) :=
    congr (divNat (addNat gL (constNat 1)) (constNat 2)) (fun _ => rfl)
  let gLc : Gen Γ (fun x => valOfNat (selLc (E.V.L x))) :=
    congr (divNat gL (constNat 2)) (fun _ => rfl)
  let gW0 : Gen Γ (fun x => valOfNat (wLevHC (E.V.q x) (Depth.kk (E.V.q x) + 1))) :=
    congr (getValD E.gWLevTab gKK) (fun x => by rw [valGetD_valOfFinVec _ _ _ (Nat.lt_succ_self _)]; rfl)
  have hq := small_selView_q E.V
  have hPowLr := small_selView_twoPowLr E.V
  have hPowLc := small_selView_twoPowLc E.V
  have hLr : Small Γ (fun x => selLr (E.V.L x)) := Small.mono hPowLr (fun _ => le_of_lt Nat.lt_two_pow_self)
  have hLc : Small Γ (fun x => selLc (E.V.L x)) := Small.mono hPowLc (fun _ => le_of_lt Nat.lt_two_pow_self)
  have hW0 := small_selView_wLevHC E.V (H := fun x => Depth.kk (E.V.q x) + 1) (fun _ => by omega) (fun _ => le_rfl)
  let gNTr0 := genNTrHC gQ (addNat gKK (constNat 1)) hq
  let gPowLr : Gen Γ (fun x => valOfNat (2 ^ selLr (E.V.L x))) :=
    congr (shiftLNat (constNat 1) gLr hLr) (fun x => by simp)
  let gPowLc : Gen Γ (fun x => valOfNat (2 ^ selLc (E.V.L x))) :=
    congr (shiftLNat (constNat 1) gLc hLc) (fun x => by simp)
  let gBase0 := addNat (addNat (addNat (constNat 2) gL) gQ) (Gen.concWorkC gQ)
  let gMu : Gen Γ (fun x => valOfFinVec (fun b : Fin 2 =>
      valOfNat (rootWm (E.V.q x) (E.V.hq x) (E.V.L x) (E.V.pub x) (rwMuC b))) _root_.id) :=
    congr (iotaRange (constNat 0) (constNat 2) (Small.const 2)) (fun _ =>
      congrArg (fun f => valOfFinVec f _root_.id) (funext fun b => congrArg valOfNat (by simp [rootWm, selWireIdx_rwMuC])))
  let gLabR : Gen Γ (fun x => valOfFinVec (fun i : Fin (selLr (E.V.L x)) =>
      valOfNat (rootWm (E.V.q x) (E.V.hq x) (E.V.L x) (E.V.pub x) (rwLabRC i))) _root_.id) :=
    congr (iotaRange (constNat 2) gLr hLr) (fun _ =>
      congrArg (fun f => valOfFinVec f _root_.id) (funext fun i => congrArg valOfNat (by simp [rootWm, selWireIdx_rwLabRC])))
  let gLabC : Gen Γ (fun x => valOfFinVec (fun j : Fin (selLc (E.V.L x)) =>
      valOfNat (rootWm (E.V.q x) (E.V.hq x) (E.V.L x) (E.V.pub x) (rwLabCC j))) _root_.id) :=
    congr (iotaRange (addNat (constNat 2) gLr) gLc hLc) (fun _ =>
      congrArg (fun f => valOfFinVec f _root_.id) (funext fun j => congrArg valOfNat (by simp [rootWm, selWireIdx_rwLabCC])))
  let gAdj : Gen Γ (fun x => valOfNat (rootWm (E.V.q x) (E.V.hq x) (E.V.L x) (E.V.pub x) rwAdjC)) :=
    congr gBase0 (fun _ => congrArg valOfNat (by simp [rootWm, selWireIdx_rwAdjC]))
  let gEn : Gen Γ (fun x => valOfNat (rootWm (E.V.q x) (E.V.hq x) (E.V.L x) (E.V.pub x) rwEnC)) :=
    congr (addNat gBase0 (constNat 1)) (fun _ => congrArg valOfNat (by simp [rootWm, selWireIdx_rwEnC]))
  let gAcc : Gen Γ (fun x => valOfNat (rootWm (E.V.q x) (E.V.hq x) (E.V.L x) (E.V.pub x) rwAccC)) :=
    congr (addNat gBase0 (constNat 2)) (fun _ => congrArg valOfNat (by simp [rootWm, selWireIdx_rwAccC]))
  let gEr : Gen Γ (fun x =>
      valOfFinVec (fun idx : Fin (2 ^ selLr (E.V.L x)) =>
        valOfNat (rootWm (E.V.q x) (E.V.hq x) (E.V.L x) (E.V.pub x) (rwErC (Prop21.bitsEquivFin (selLr (E.V.L x)) idx)))) _root_.id) :=
    congr (iotaRange (addNat gBase0 (constNat 3)) gPowLr hPowLr) (fun _ =>
      congrArg (fun f => valOfFinVec f _root_.id) (funext fun idx => congrArg valOfNat (by simp [rootWm, selWireIdx_rwErC])))
  let gEc : Gen Γ (fun x =>
      valOfFinVec (fun idx : Fin (2 ^ selLc (E.V.L x)) =>
        valOfNat (rootWm (E.V.q x) (E.V.hq x) (E.V.L x) (E.V.pub x) (rwEcC (Prop21.bitsEquivFin (selLc (E.V.L x)) idx)))) _root_.id) :=
    congr (iotaRange (addNat (addNat gBase0 (constNat 3)) gPowLr) gPowLc hPowLc) (fun _ =>
      congrArg (fun f => valOfFinVec f _root_.id) (funext fun idx => congrArg valOfNat (by simp [rootWm, selWireIdx_rwEcC])))
  let gBaB := addNat (addNat (addNat gBase0 (constNat 3)) gPowLr) gPowLc
  let gBa : Gen Γ (fun x =>
      valOfFinVec (fun idx : Fin (2 ^ selLr (E.V.L x) * wLevHC (E.V.q x) (Depth.kk (E.V.q x) + 1)) =>
        valOfNat (rootWm (E.V.q x) (E.V.hq x) (E.V.L x) (E.V.pub x)
          (rwBaC (Prop21.eOut (selLr (E.V.L x)) (wLevHC (E.V.q x) (Depth.kk (E.V.q x) + 1)) idx)))) _root_.id) :=
    congr (iotaRange gBaB (mulNat gPowLr gW0) (Small.mul hPowLr hW0)) (fun x =>
      congrArg (fun f => valOfFinVec f _root_.id) (funext fun idx => by
        have hWpos := wLevHC_pos (E.V.hq x) (Depth.kk (E.V.q x) + 1)
        have hdm := Nat.div_add_mod idx.1 (wLevHC (E.V.q x) (Depth.kk (E.V.q x) + 1))
        exact congrArg valOfNat (by
          rw [eOut_eq_div_mod _ _ hWpos]
          simp only [rootWm, selWireIdx_rwBaC, Equiv.symm_apply_apply]
          unfold selLr selLc; omega)))
  let gBb : Gen Γ (fun x =>
      valOfFinVec (fun idx : Fin (2 ^ selLc (E.V.L x) * wLevHC (E.V.q x) (Depth.kk (E.V.q x) + 1)) =>
        valOfNat (rootWm (E.V.q x) (E.V.hq x) (E.V.L x) (E.V.pub x)
          (rwBbC (Prop21.eOut (selLc (E.V.L x)) (wLevHC (E.V.q x) (Depth.kk (E.V.q x) + 1)) idx)))) _root_.id) :=
    congr (iotaRange (addNat gBaB (mulNat gPowLr gW0)) (mulNat gPowLc gW0) (Small.mul hPowLc hW0)) (fun x =>
      congrArg (fun f => valOfFinVec f _root_.id) (funext fun idx => by
        have hWpos := wLevHC_pos (E.V.hq x) (Depth.kk (E.V.q x) + 1)
        have hdm := Nat.div_add_mod idx.1 (wLevHC (E.V.q x) (Depth.kk (E.V.q x) + 1))
        exact congrArg valOfNat (by
          rw [eOut_eq_div_mod _ _ hWpos]
          simp only [rootWm, selWireIdx_rwBbC, Equiv.symm_apply_apply]
          unfold selLr selLc; omega)))
  let gResB := addNat (addNat gBaB (mulNat gPowLr gW0)) (mulNat gPowLc gW0)
  let gPreB : Gen Γ (fun x => gateListValOf (rootWm (E.V.q x) (E.V.hq x) (E.V.L x) (E.V.pub x))
      (rootPreBaseC (q := E.V.q x) (L := E.V.L x)
        (scrRoot := (descLevel_upto (E.V.q x) (E.V.hq x) (E.V.pub x) (Depth.kk (E.V.q x) + 1) (by omega) le_rfl).scrN
          (selLr (E.V.L x)) (selLc (E.V.L x)) 0))) :=
    congr (appendArr (emitModeConv gMu gAdj gEn) (emitDecoder gLr gLabR gEr)) (fun _ => by
      unfold rootPreBaseC gateListValOf valOfList; simp only [List.map_append])
  let gDecC : Gen Γ (fun x => gateListValOf (rootWm (E.V.q x) (E.V.hq x) (E.V.L x) (E.V.pub x))
      (rootDecCC (q := E.V.q x) (L := E.V.L x)
        (scrRoot := (descLevel_upto (E.V.q x) (E.V.hq x) (E.V.pub x) (Depth.kk (E.V.q x) + 1) (by omega) le_rfl).scrN
          (selLr (E.V.L x)) (selLc (E.V.L x)) 0))) :=
    congr (emitDecoder gLc gLabC gEc) (fun _ => rfl)
  let gGridP : Gen Γ (fun x =>
      let rootLv := descLevel_upto (E.V.q x) (E.V.hq x) (E.V.pub x) (Depth.kk (E.V.q x) + 1) (by omega) le_rfl
      let scrR := rootLv.scrN (selLr (E.V.L x)) (selLc (E.V.L x)) 0
      gateListValOf (rootWm (E.V.q x) (E.V.hq x) (E.V.L x) (E.V.pub x))
        (rootGridPrepAllC (q := E.V.q x) (L := E.V.L x) (scrRoot := scrR) rootLv.mat (E.V.xs x))) :=
    congr (emitRootGridPrepAll E gW0 gNTr0 gEr gEc gBa gBb gAcc gResB) (fun _ => rfl)
  pair (pair gPreB gDecC) gGridP

/-- Root assembly emitter: given `E : Pass3Env Γ`, `gScrNTab`, and `gDescArr` (`descArrVal`),
emits `valOfPair (valOfNat r.1) (descValOf (selWireIdx q L r.1) r.2)` for `r = rootSelectDesc q hq L xs pub`. -/
private def emitRootAssembly {Γ : GenCtx} (E : Pass3Env Γ)
    (gScrNTab : Gen Γ (fun x =>
      valOfFinVec (fun k : Fin (Depth.kk (E.V.q x) + 1) =>
        valOfNat (scrNFn (E.V.q x) k.1 (selLr (E.V.L x)) (selLc (E.V.L x))
          (linAt (E.V.q x) (Depth.kk (E.V.q x) - k.1)))) _root_.id))
    (gDescArr : Gen Γ (fun x => descArrVal (E.V.q x) (E.V.hq x) (E.V.L x) (E.V.xs x) (E.V.pub x))) :
    Gen Γ (fun x =>
      let r := rootSelectDesc (E.V.q x) (E.V.hq x) (E.V.L x) (E.V.xs x) (E.V.pub x)
      valOfPair (valOfNat r.1) (descValOf (selWireIdx (E.V.q x) (E.V.L x) r.1) r.2)) :=
  let gQ := E.V.gQ
  let gL := E.V.gL
  let gKK := depthKK gQ
  let gLr : Gen Γ (fun x => valOfNat (selLr (E.V.L x))) :=
    congr (divNat (addNat gL (constNat 1)) (constNat 2)) (fun _ => rfl)
  let gLc : Gen Γ (fun x => valOfNat (selLc (E.V.L x))) :=
    congr (divNat gL (constNat 2)) (fun _ => rfl)
  let gW0 : Gen Γ (fun x => valOfNat (wLevHC (E.V.q x) (Depth.kk (E.V.q x) + 1))) :=
    congr (getValD E.gWLevTab gKK) (fun x => by rw [valGetD_valOfFinVec _ _ _ (Nat.lt_succ_self _)]; rfl)
  have hq := small_selView_q E.V
  have hLr : Small Γ (fun x => selLr (E.V.L x)) := Small.mono (small_selView_twoPowLr E.V) (fun _ => le_of_lt Nat.lt_two_pow_self)
  have hLc : Small Γ (fun x => selLc (E.V.L x)) := Small.mono (small_selView_twoPowLc E.V) (fun _ => le_of_lt Nat.lt_two_pow_self)
  let gNTr0 := genNTrHC gQ (addNat gKK (constNat 1)) hq
  let gPowLr : Gen Γ (fun x => valOfNat (2 ^ selLr (E.V.L x))) :=
    congr (shiftLNat (constNat 1) gLr hLr) (fun x => by simp)
  let gPowLc : Gen Γ (fun x => valOfNat (2 ^ selLc (E.V.L x))) :=
    congr (shiftLNat (constNat 1) gLc hLc) (fun x => by simp)
  let gW02 := addNat gW0 gW0
  let gScrR : Gen Γ (fun x =>
      valOfNat ((descLevel_upto (E.V.q x) (E.V.hq x) (E.V.pub x) (Depth.kk (E.V.q x) + 1) (by omega) le_rfl).scrN
        (selLr (E.V.L x)) (selLc (E.V.L x)) 0)) :=
    congr (getValD gScrNTab gKK) (fun x => by
      rw [valGetD_valOfFinVec _ _ _ (Nat.lt_succ_self _)]
      dsimp only [_root_.id]
      rw [Nat.sub_self, show linAt (E.V.q x) 0 = 0 from rfl,
        descLevel_upto_scrN (E.V.q x) (E.V.hq x) (E.V.pub x) (Depth.kk (E.V.q x)) le_rfl])
  let gT : Gen Γ (fun x => valOfNat (rootSelectDesc (E.V.q x) (E.V.hq x) (E.V.L x) (E.V.xs x) (E.V.pub x)).1) :=
    congr
      (addNat (addNat (constNat 3) (addNat gPowLr gPowLc))
        (addNat (addNat (mulNat gPowLr gW0) (mulNat gPowLc gW0))
          (addNat (mulNat gNTr0 (mulNat (constNat 3) gW02)) gScrR)))
      (fun _ => rfl)
  let gDRoot : Emits Γ (fun x => rootWm (E.V.q x) (E.V.hq x) (E.V.L x) (E.V.pub x)) (fun x =>
      let rootLv := descLevel_upto (E.V.q x) (E.V.hq x) (E.V.pub x) (Depth.kk (E.V.q x) + 1) (by omega) le_rfl
      rootLv.buildDesc (selLr (E.V.L x)) (selLc (E.V.L x)) 0 (rootPC (E.V.xs x)) (rootLevWiresC (E.V.hq x))) :=
    congr (getValD (getValD gDescArr gKK) (constNat 0)) (fun x => by
      unfold descArrVal
      rw [valGetD_valOfFinVec _ _ _ (Nat.lt_succ_self _)]
      dsimp only [_root_.id]; unfold descArrRow
      have h0 : 0 < numPaths (E.V.q x) (Depth.kk (E.V.q x) - Depth.kk (E.V.q x)) := by
        rw [Nat.sub_self]; simp [numPaths]
      rw [valGetD_valOfFinVec _ _ 0 h0]; dsimp only [_root_.id]
      exact descValOf_pathBuildDescAt_root (E.V.q x) (E.V.hq x) (E.V.L x) (E.V.xs x) (E.V.pub x))
  let gPDG := emitRootPreDecGrid E
  bind gPDG <|
    let vPreB := fst (fst (bindVal (hf₁ := gPDG.small)))
    let vDecC := snd (fst (bindVal (hf₁ := gPDG.small)))
    let vGridP := snd (bindVal (hf₁ := gPDG.small))
    let vPreAll : Gen (bindCtx Γ gPDG.small) (fun x =>
        let rootLv := descLevel_upto (E.V.q x) (E.V.hq x) (E.V.pub x) (Depth.kk (E.V.q x) + 1) (by omega) le_rfl
        let scrR := rootLv.scrN (selLr (E.V.L x)) (selLc (E.V.L x)) 0
        gateListValOf (rootWm (E.V.q x) (E.V.hq x) (E.V.L x) (E.V.pub x))
          (rootPreBaseC (q := E.V.q x) (L := E.V.L x) (scrRoot := scrR) ++
           rootDecCC (q := E.V.q x) (L := E.V.L x) (scrRoot := scrR) ++
           rootGridPrepAllC (q := E.V.q x) (L := E.V.L x) (scrRoot := scrR) rootLv.mat (E.V.xs x) ++
           (rootDecCC (q := E.V.q x) (L := E.V.L x) (scrRoot := scrR)).reverse)) :=
      congr
        (appendArr (appendArr (appendArr vPreB vDecC) vGridP)
          (congr (reverseArr vDecC) (fun x => arr_reverse_gateListValOf (rootWm (E.V.q x) (E.V.hq x) (E.V.L x) (E.V.pub x)) _)))
        (fun _ => by simp only [gateListValOf, valOfList, List.map_append])
    let vPostB := congr (reverseArr vPreB)
      (fun x => arr_reverse_gateListValOf (rootWm (E.V.q x) (E.V.hq x) (E.V.L x) (E.V.pub x)) _)
    let vDesc : Gen (bindCtx Γ gPDG.small) (fun x =>
        let r := rootSelectDesc (E.V.q x) (E.V.hq x) (E.V.L x) (E.V.xs x) (E.V.pub x)
        descValOf (selWireIdx (E.V.q x) (E.V.L x) r.1) r.2) :=
      congr
        (Emits.seq (Emits.gates vPreAll) (Emits.seq (liftBind gDRoot) (Emits.gates vPostB)))
        (fun x => by
          dsimp only [rootSelectDesc, rootSelectDescRaw, rootWm]
          exact (descValOf_map
            (selWireIdx (E.V.q x) (E.V.L x) (rootTmpNC (E.V.q x) (selLr (E.V.L x)) (selLc (E.V.L x))
              ((descLevel_upto (E.V.q x) (E.V.hq x) (E.V.pub x) (Depth.kk (E.V.q x) + 1) (by omega) le_rfl).scrN
                (selLr (E.V.L x)) (selLc (E.V.L x)) 0)))
            (rootWireMapC (E.V.q x) (E.V.L x) (selLr (E.V.L x)) (selLc (E.V.L x))
              ((descLevel_upto (E.V.q x) (E.V.hq x) (E.V.pub x) (Depth.kk (E.V.q x) + 1) (by omega) le_rfl).scrN
                (selLr (E.V.L x)) (selLc (E.V.L x)) 0))
            _).symm)
    pair (liftBind gT) vDesc

private def emitSelectTables {Γ : GenCtx} (P : SelParam Γ) :=
  let gBank := emitAllBankInfo P
  let gWW4 := genWW4Table (selQ P) (small_selQ P)
  let gLin := emitLinTable P
  let gWLev := emitWLevTable P gBank
  let gScrN := emitScrNTable P gBank gWW4 gLin gWLev
  let gLayout := emitLayoutTable P gBank gWW4 gLin gWLev
  let gPoly := emitAllPolyWalsh P gLin gLayout
  let gDescs := emitAllDescs P
  let gNP := emitNumPathsTable P
  let gPathSub := emitPathSubIdx P gLin gNP
  let gMats := emitAllMats P gBank gWLev gDescs
  pair
    (pair (pair gBank gWW4) (pair gLin gWLev))
    (pair (pair gScrN gLayout) (pair (pair gPoly gDescs) (pair (pair gNP gPathSub) gMats)))

private def pass3EnvOfTables {Γ : GenCtx} (P : SelParam Γ) :
    Pass3Env (bindCtx Γ (emitSelectTables P).small) :=
  let vb := bindVal (hf₁ := (emitSelectTables P).small)
  { V := (SelView.ofParam P).liftBind (hf₁ := (emitSelectTables P).small)
    xsArr := P.xsArr
    hxsArr := P.hxsArr
    gBankTab := fst (fst (fst vb))
    gWW4Tab := snd (fst (fst vb))
    gLinTab := fst (snd (fst vb))
    gWLevTab := snd (snd (fst vb))
    gLayoutTab := snd (fst (snd vb))
    gPolyTab := fst (fst (snd (snd vb)))
    gDescTab := snd (fst (snd (snd vb)))
    gNumPathsTab := fst (fst (snd (snd (snd vb))))
    gPathSubTab := snd (fst (snd (snd (snd vb))))
    gMatsTab := snd (snd (snd (snd vb))) }

/-- **Full polymorphic 4-pass selection-circuit emitter** (`100%` computable, context-independent
`BitWhile.DetProg`). Runs Passes 0–2, packs all 11 precomputed tables via a single `Gen.bind`,
runs Pass 3 (`emitDescArr`), and wraps with `emitRootAssembly`. -/
def emitSelectGen {Γ : GenCtx} (P : SelParam Γ) :
    Gen Γ (fun x =>
      let r := rootSelectDesc (P.q x) (P.hq x) (P.L x) (P.xs x) (P.pub x)
      valOfPair (valOfNat r.1) (descValOf (selWireIdx (P.q x) (P.L x) r.1) r.2)) :=
  let gTables := emitSelectTables P
  bind gTables <|
    let vb := bindVal (hf₁ := gTables.small)
    let E := pass3EnvOfTables P
    let gScrN_b := fst (fst (snd vb))
    let gDescArr := emitDescArr E
    emitRootAssembly E gScrN_b gDescArr

end Gen

/-! ### Headline Exports (`emitSelectProg`, `emitSelectProg_runs`, `compiledSelect_proved`) -/

/-- **100% computable deterministic `BitWhile.DetProg` emitting `SelectDesc.rootSelectDesc`**.
Instantiated directly on the computable context `selCtxParamC` (zero noncomputable references in
computational positions). -/
def emitSelectProg : BitWhile.DetProg :=
  (Gen.emitSelectGen selCtxParamC).prog

/-- **Polynomial-time correctness theorem for `emitSelectProg`**: for every valid selection input
`(q, L, xs, pub)` with `4095 ≤ q` and `pub.banks j hj = none` below `U0_det`, running `emitSelectProg`
on `selInputVal q L xs pub` halts in `polyBd k_emit (2 ^ q + 2 ^ L)` steps and outputs
`valOfPair (valOfNat r.1) (descValOf (selWireIdx q L r.1) r.2)` for `r = rootSelectDesc q hq L xs pub`. -/
theorem emitSelectProg_runs :
    ∃ k_emit : ℕ, ∀ (q : ℕ) (hq : 4095 ≤ q) (L : ℕ)
      (xs : Bits (Fin L) → Round.FDesc (polyWalshFamC q) (Depth.kk q + 1))
      (pub : PublicLevelData q), pub.Valid hq →
      (∀ (j : ℕ) (hj : j < Depth.kk q), Depth.uu q j < U0_det → pub.banks j hj = none) →
      let r := rootSelectDesc q hq L xs pub
      BitWhile.Runs emitSelectProg (selInputVal q L xs pub)
        (valOfPair (valOfNat r.1) (descValOf (selWireIdx q L r.1) r.2))
        (polyBd k_emit (2 ^ q + 2 ^ L)) := by
  let g := Gen.emitSelectGen selCtxParamC
  refine ⟨g.k, fun q hq L xs pub hpub hnone => ?_⟩
  exact g.runs ⟨⟨q, hq, L, xs, pub, hpub, hnone⟩,
    valOfFinVec (valOfFDesc (Depth.kk q + 1)) (xs ∘ Prop21.bitsEquivFin L), rfl,
    selInputVal q L xs pub, rfl⟩

/-- **Unconditional constructive `CompiledSelect` instantiation** combining the computable emitter
`emitSelectProg` (`emitSelectProg_runs`) with the resource/correctness theorem `rootSelectDesc_spec`. -/
noncomputable def compiledSelect_proved : CompiledSelect where
  emit := emitSelectProg
  C_sel := Classical.choose rootSelectDesc_spec
  one_le_C_sel := (Classical.choose_spec rootSelectDesc_spec).1
  k_emit := Classical.choose emitSelectProg_runs
  spec := fun q hq L xs pub hpub hnone =>
    let hS := (Classical.choose_spec rootSelectDesc_spec).2 q hq L xs pub hpub
    let hR := Classical.choose_spec emitSelectProg_runs q hq L xs pub hpub hnone
    ⟨(rootSelectDesc q hq L xs pub).1, (rootSelectDesc q hq L xs pub).2,
      hS.1, hR, hS.2.1, hS.2.2.1, hS.2.2.2.1, hS.2.2.2.2.1, hS.2.2.2.2.2⟩

@[simp] lemma compiledSelect_proved_emit : compiledSelect_proved.emit = emitSelectProg := rfl

end RootWrapperAndExports

end Graded.CompileV3
