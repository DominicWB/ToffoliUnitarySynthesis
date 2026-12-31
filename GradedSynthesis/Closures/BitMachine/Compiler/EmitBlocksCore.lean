import GradedSynthesis.Closures.BitMachine.Compiler.EmitKit
import GradedSynthesis.Closures.BitMachine.Compiler.CanonLayout
import GradedSynthesis.Closures.BitMachine.Compiler.PolyWalshSel
import GradedSynthesis.Closures.BitMachine.Select.RootGrid
import GradedSynthesis.Closures.BitMachine.Select.SwapPend
import GradedSynthesis.Closures.BitMachine.Select.WalshWrap
import GradedSynthesis.Closures.BitMachine.Select.BankChoice
import GradedSynthesis.Closures.BitMachine.Select.TsSwap
import GradedSynthesis.Closures.BitMachine.Select.ColPrep
import GradedSynthesis.Closures.BitMachine.Select.ColourCore
import GradedSynthesis.Closures.BitMachine.Select.NodeAssemble
import GradedSynthesis.Closures.BitMachine.Select.LeafLevel
import GradedSynthesis.Closures.BitMachine.Select.PackedCall
import GradedSynthesis.Micro.Flag
import GradedSynthesis.Micro.InterpB

/-!
# Certified Core Block Emitters for Proposition 3.1

Uniform `BitWhile` generators (`EmitKit.Gen`) for:

1. **Schedule arithmetic** (`Gen.depthLL`, `Gen.depthKK`, `Gen.depthBexp`, `Gen.depthPre`,
   `Gen.depthUU`, `Gen.depthFF`, `Gen.depthZexp`, `Gen.roundUB`, `Gen.roundBB`, `Gen.roundHcL`,
   `Gen.roundJcL`, `Gen.roundTW`, `Gen.roundKL`, `Gen.roundMkExp`, `Gen.aExp`, `Gen.qSz`,
   `Gen.gExp`, `Gen.mgrp`, `Gen.hTr`, `Gen.hEv`, `Gen.addrExp`, `Gen.gridExpC`, `Gen.concWorkC`,
   `Gen.leastAlK`, `Gen.alKC`, `Gen.ahKC`, `Gen.wLeafC`, `Gen.colAtSlot`).
2. **Straight-line Boolean program (`BProg`) emitters and zero-test emitter**
   (`Gen.emitSLPFwd`, `Gen.emitSLPCompileOf`, `Gen.emitDecP7Fwd`, `Gen.emitDecP7CompileOf`,
   `Gen.emitFlagPFwd`, `Gen.emitFlagPCompileOf`, `Gen.emitBrQ`, `Gen.emitAndQ`, `Gen.emitColP`,
   `Gen.emitNodeZt`).
3. **Emitters for unitary gate lists** (`Gen.emitModeConv`, `Gen.emitPreGrade`,
   `Gen.emitPostGrade`, `Gen.emitSelSignFlag`, `Gen.emitChMd`, `Gen.emitLeafModeBridge`,
   `Gen.emitFanout`, `Gen.emitPrepLG`, `Gen.emitColQG`, `Gen.emitGSplitAdj`,
   `Gen.emitRevSwapPend`, `Gen.emitAddrDecoders`, `Gen.emitGChildBuild`,
   `Gen.emitGChildBuildGE`, `Gen.emitRootGridPrep`, `Gen.emitPolyFullWRaw`, `Gen.emitPolyFullW`,
   `Gen.emitPolyFullWFin`).

Every emitter is parametric in arbitrary wire-index functions supplied as `Gen`s over an arbitrary
`GenCtx`, with computable `DetProg` and zero manual register framing.
-/

set_option linter.unusedSectionVars false
set_option synthInstance.maxSize 2048

namespace Graded.CompileV3

open BitWhile

/-! ## Part 1: Schedule Arithmetic `Gen`s -/

section ScheduleHelpers

private lemma lt_two_pow_size (n : ℕ) : n < 2 ^ n.size :=
  Nat.size_le.mp le_rfl

private lemma nat_size_add_le (a b : ℕ) : (a + b).size ≤ a.size + b.size + 1 := by
  apply Nat.size_le.mpr
  have ha : a < 2 ^ a.size := lt_two_pow_size a
  have hb : b < 2 ^ b.size := lt_two_pow_size b
  have h1 : 2 ^ a.size ≤ 2 ^ (a.size + b.size) :=
    Nat.pow_le_pow_right (by decide) (Nat.le_add_right _ _)
  have h2 : 2 ^ b.size ≤ 2 ^ (a.size + b.size) :=
    Nat.pow_le_pow_right (by decide) (Nat.le_add_left _ _)
  rw [pow_succ, mul_two]
  omega

private lemma nat_size_mul_le (a b : ℕ) : (a * b).size ≤ a.size + b.size := by
  apply Nat.size_le.mpr
  have ha : a < 2 ^ a.size := lt_two_pow_size a
  have hb : b < 2 ^ b.size := lt_two_pow_size b
  rw [pow_add]
  exact Nat.mul_lt_mul'' ha hb

private lemma nat_log_two_le_size (n : ℕ) : Nat.log 2 n ≤ n.size := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  · have h1 : 2 ^ Nat.log 2 n ≤ n := Nat.pow_log_le_self 2 hn.ne'
    have h2 : n < 2 ^ n.size := lt_two_pow_size n
    have hlt : 2 ^ Nat.log 2 n < 2 ^ n.size := lt_of_le_of_lt h1 h2
    exact le_of_lt ((Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp hlt)

private lemma nat_clog_two_le_size (n : ℕ) : Nat.clog 2 n ≤ n.size :=
  (Nat.clog_le_iff_le_pow (by decide : 1 < 2)).mpr (le_of_lt (lt_two_pow_size n))

private lemma depth_kk_le_bitLen (q : ℕ) : Depth.kk q ≤ (valOfNat q).bitLen := by
  have h1 : 1 + Depth.LL q / 36 ≤ q + 1 := by
    unfold Depth.LL; omega
  have h2 : Depth.kk q ≤ Nat.log 2 (q + 1) := Nat.log_mono_right h1
  have h3 : Nat.log 2 (q + 1) ≤ (q + 1).size := nat_log_two_le_size (q + 1)
  have h4 : (q + 1).size ≤ q.size + 1 := by
    apply Nat.size_le.mpr
    have hq : q < 2 ^ q.size := lt_two_pow_size q
    have hp : 1 ≤ 2 ^ q.size := Nat.one_le_two_pow
    rw [pow_succ, mul_two]; omega
  simp only [bitLen_valOfNat]; omega

private lemma depth_bexp_le_bitLen (q : ℕ) : Depth.bexp q ≤ 5 * (valOfNat q).bitLen := by
  unfold Depth.bexp
  rw [Nat.clog_le_iff_le_pow (by decide : 1 < 2)]
  have hq : q + 1 ≤ 2 ^ (q.size + 1) := by
    have := lt_two_pow_size q
    have : 1 ≤ 2 ^ q.size := Nat.one_le_two_pow
    rw [pow_succ, mul_two]; omega
  calc (q + 1) ^ 5 ≤ (2 ^ (q.size + 1)) ^ 5 := Nat.pow_le_pow_left hq 5
    _ = 2 ^ (5 * (q.size + 1)) := by rw [← pow_mul, mul_comm]
    _ ≤ 2 ^ (5 * (valOfNat q).bitLen) := by
        apply Nat.pow_le_pow_right (by decide)
        simp only [bitLen_valOfNat]; omega

private lemma depth_pre_le_LL (q j : ℕ) (hj : j ≤ Depth.kk q) : Depth.pre q j ≤ Depth.LL q := by
  unfold Depth.pre
  rcases Nat.eq_zero_or_pos (Depth.kk q) with hk | hk
  · have hj0 : j = 0 := by omega
    subst hj0; simp
  · have hpos : 0 < 2 ^ Depth.kk q - 1 := by
      have h2 : 2 ≤ 2 ^ Depth.kk q := by
        calc 2 = 2 ^ 1 := by norm_num
          _ ≤ 2 ^ Depth.kk q := Nat.pow_le_pow_right (by decide) hk
      omega
    have hle : 2 ^ j - 1 ≤ 2 ^ Depth.kk q - 1 :=
      Nat.sub_le_sub_right (Nat.pow_le_pow_right (by decide) hj) 1
    exact Nat.div_le_of_le_mul (by
      rw [mul_comm (2 ^ Depth.kk q - 1)]
      exact Nat.mul_le_mul_left (Depth.LL q) hle)

private lemma depth_uu_le (q j : ℕ) : Depth.uu q j ≤ q := by
  unfold Depth.uu
  split_ifs with hj
  · have h1 := depth_pre_le_LL q (j + 1) hj
    have h2 : Depth.LL q ≤ q := by unfold Depth.LL; omega
    omega
  · omega

private lemma depth_ff_le (u : ℕ) : Depth.ff u ≤ u + 9 := by
  unfold Depth.ff; omega

private lemma prop21_aExp_le_bitLen (q j : ℕ) : Prop21.aExp q j ≤ 2 * (valOfNat q).bitLen := by
  unfold Prop21.aExp
  rw [Nat.clog_le_iff_le_pow (by decide : 1 < 2)]
  have hu : Depth.uu q j ≤ q := depth_uu_le q j
  have hq : q < 2 ^ q.size := lt_two_pow_size q
  calc Depth.uu q j ^ 2 ≤ q ^ 2 := Nat.pow_le_pow_left hu 2
    _ ≤ (2 ^ q.size) ^ 2 := Nat.pow_le_pow_left (le_of_lt hq) 2
    _ = 2 ^ (2 * q.size) := by rw [← pow_mul, mul_comm]
    _ ≤ 2 ^ (2 * (valOfNat q).bitLen) := by
        apply Nat.pow_le_pow_right (by decide)
        simp only [bitLen_valOfNat]; omega

private lemma lamSqDenExpC_le (q i : ℕ) :
    lamSqDenExpC (Depth.uu q) i ≤ 20 + i * (2 * q + 18) := by
  induction i with
  | zero => simp [lamSqDenExpC]
  | succ i ih =>
      simp only [lamSqDenExpC]
      have hu : Depth.uu q i ≤ q := depth_uu_le q i
      have hf : Depth.ff (Depth.uu q i) ≤ Depth.uu q i + 9 := depth_ff_le _
      rw [Nat.add_mul, one_mul]
      omega

private lemma ww4Card_le (q m i : ℕ) :
    ww4Card m (Round.hcL q) (Round.jcL q) i ≤ m + 1 + i * (3 * q + 28) := by
  induction i with
  | zero => simp [ww4Card]
  | succ i ih =>
      simp only [ww4Card]
      have hu : Depth.uu q (Depth.kk q - i) ≤ q := depth_uu_le q _
      have hf : Round.hcL q i ≤ q + 9 := by
        show Depth.ff (Depth.uu q (Depth.kk q - i)) ≤ q + 9
        have := depth_ff_le (Depth.uu q (Depth.kk q - i)); omega
      have hj : Round.jcL q i ≤ q := by
        unfold Round.jcL; omega
      rw [Nat.add_mul, one_mul]
      omega

/-- One step of the iterative search for the least `a ≤ n` with `lhs ≤ 2 * K * 4 ^ a`. -/
def alKIterStep (lhs : ℕ) (st : ℕ × ℕ) : ℕ × ℕ :=
  if lhs ≤ st.2 then st else (st.1 + 1, 4 * st.2)

/-- `i` iterations of `alKIterStep` starting from `(0, 2 * K)`. -/
def alKIter (lhs K : ℕ) : ℕ → ℕ × ℕ
  | 0 => (0, 2 * K)
  | i + 1 => alKIterStep lhs (alKIter lhs K i)

private lemma alKIter_inv (lhs K : ℕ) :
    ∀ i : ℕ,
      let st := alKIter lhs K i
      st.1 ≤ i ∧
      st.2 = 2 * K * 4 ^ st.1 ∧
      (∀ a' < st.1, 2 * K * 4 ^ a' < lhs) ∧
      ((∃ a ≤ i, lhs ≤ 2 * K * 4 ^ a) → lhs ≤ st.2)
  | 0 => by
      refine ⟨le_rfl, by simp [alKIter], fun a' ha' => absurd ha' (Nat.not_lt_zero _), ?_⟩
      rintro ⟨a, ha, hsat⟩
      have ha0 : a = 0 := by omega
      subst ha0; simpa [alKIter] using hsat
  | i + 1 => by
      have ih := alKIter_inv lhs K i
      dsimp only at ih ⊢
      simp only [alKIter, alKIterStep]
      split_ifs with hle
      · exact ⟨by omega, ih.2.1, ih.2.2.1, fun _ => hle⟩
      · refine ⟨by omega, ?_, ?_, ?_⟩
        · dsimp only; rw [ih.2.1, pow_succ]; ring
        · intro a' ha'
          dsimp only at ha'
          rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ ha') with hlt | rfl
          · exact ih.2.2.1 a' hlt
          · rw [← ih.2.1]; omega
        · rintro ⟨a, ha, hsat⟩
          by_cases hai : a ≤ i
          · exact absurd (ih.2.2.2 ⟨a, hai, hsat⟩) hle
          · have haeq : a = i + 1 := by omega
            subst haeq
            have hlem : ∀ m, ¬ lhs ≤ (alKIter lhs K m).2 → (alKIter lhs K m).1 = m := by
              intro m
              induction m with
              | zero => intro _; rfl
              | succ m ihm =>
                  intro hnot
                  simp only [alKIter, alKIterStep] at hnot ⊢
                  split_ifs at hnot with hm
                  · exact absurd hm hnot
                  · rw [if_neg hm]; dsimp only; rw [ihm hm]
            have hst1 : (alKIter lhs K i).1 = i := hlem i hle
            dsimp only
            rw [ih.2.1, hst1]
            simpa [pow_succ, mul_comm, mul_left_comm, mul_assoc] using hsat

private lemma alKIter_eq_alK {q : ℕ} (hq : 4095 ≤ q) :
    (alKIter (2 ^ Round.MkExp q) (Round.KL q) (Round.MkExp q)).1 = Prop21.alK hq := by
  have hinv := alKIter_inv (2 ^ Round.MkExp q) (Round.KL q) (Round.MkExp q)
  have hsatK : 2 ^ Round.MkExp q ≤ 2 * Round.KL q * 4 ^ Prop21.alK hq :=
    (Prop21.leafSplit hq).2.2.1
  have hminK : ∀ a' < Prop21.alK hq, 2 * Round.KL q * 4 ^ a' < 2 ^ Round.MkExp q :=
    (Prop21.leafSplit hq).2.2.2.1
  have hsatR : 2 ^ Round.MkExp q ≤
      2 * Round.KL q * 4 ^ (alKIter (2 ^ Round.MkExp q) (Round.KL q) (Round.MkExp q)).1 := by
    rw [← hinv.2.1]
    exact hinv.2.2.2 ⟨Prop21.alK hq, Prop21.alK_le_Mk hq, hsatK⟩
  rcases lt_trichotomy
      (alKIter (2 ^ Round.MkExp q) (Round.KL q) (Round.MkExp q)).1 (Prop21.alK hq) with
    hlt | heq | hgt
  · have := hminK _ hlt; omega
  · exact heq
  · have := hinv.2.2.1 _ hgt; omega

/-- Pure computable low-address bit count at depth `kk q` (least `a ≤ MkExp q` with
`2 ^ MkExp q ≤ 2 * KL q * 4 ^ a`). -/
def alKVal (q : ℕ) : ℕ :=
  (alKIter (2 ^ Round.MkExp q) (Round.KL q) (Round.MkExp q)).1

/-- Pure computable high-address bit count `MkExp q - alKVal q`. -/
def ahKVal (q : ℕ) : ℕ := Round.MkExp q - alKVal q

/-- Pure computable leaf lookup width `LeafCall.wd (ahKVal q) (alKVal q) (Round.KL q)`. -/
def wLeafVal (q : ℕ) : ℕ := LeafCall.wd (ahKVal q) (alKVal q) (Round.KL q)

theorem alKVal_eq_alK {q : ℕ} (hq : 4095 ≤ q) : alKVal q = Prop21.alK hq :=
  alKIter_eq_alK hq

theorem ahKVal_eq_ahK {q : ℕ} (hq : 4095 ≤ q) : ahKVal q = Prop21.ahK hq := by
  unfold ahKVal Prop21.ahK; rw [alKVal_eq_alK hq]

theorem wLeafVal_eq_wLeaf {q : ℕ} (hq : 4095 ≤ q) : wLeafVal q = Prop21.wLeaf hq := by
  unfold wLeafVal Prop21.wLeaf; rw [ahKVal_eq_ahK hq, alKVal_eq_alK hq]

private lemma cval_lt_two_pow : ∀ {k : ℕ} (c : Fin k → Bool), Sec2.cval c < 2 ^ k
  | 0, c => by simp [Sec2.cval]
  | k + 1, c => by
      rw [← Sec2.csnoc_init_last c, Sec2.cval_csnoc]
      have ih := cval_lt_two_pow (fun j : Fin k => c j.castSucc)
      rw [pow_succ, mul_two]
      cases c (Fin.last k) <;> simp <;> omega

private lemma cval_testBit : ∀ {k : ℕ} (c : Fin k → Bool) (i : Fin k),
    (Sec2.cval c).testBit i.1 = c i
  | 0, _, i => i.elim0
  | k + 1, c, i => by
      have hdecomp : Sec2.cval c =
          Sec2.cval (fun j : Fin k => c j.castSucc) + if c (Fin.last k) then 2 ^ k else 0 := by
        conv_lhs => rw [← Sec2.csnoc_init_last c]
        exact Sec2.cval_csnoc _ _
      have hlt : Sec2.cval (fun j : Fin k => c j.castSucc) < 2 ^ k := cval_lt_two_pow _
      rw [hdecomp]
      refine Fin.lastCases ?_ (fun j => ?_) i
      · simp only [Fin.val_last, Nat.testBit_eq_decide_div_mod_eq]
        cases hv : c (Fin.last k)
        · simp only [Bool.false_eq_true, ↓reduceIte, add_zero, Nat.div_eq_of_lt hlt]
          rfl
        · simp only [↓reduceIte, Nat.add_div_right _ (Nat.two_pow_pos k), Nat.div_eq_of_lt hlt]
          rfl
      · simp only [Fin.val_castSucc]
        cases hv : c (Fin.last k)
        · simp only [Bool.false_eq_true, ↓reduceIte, add_zero]
          exact cval_testBit (fun r : Fin k => c r.castSucc) j
        · simp only [↓reduceIte]
          have hmod : (Sec2.cval (fun r : Fin k => c r.castSucc) + 2 ^ k) % 2 ^ k =
              Sec2.cval (fun r : Fin k => c r.castSucc) := by
            rw [Nat.add_mod_right, Nat.mod_eq_of_lt hlt]
          have htb := Nat.testBit_mod_two_pow
            (Sec2.cval (fun r : Fin k => c r.castSucc) + 2 ^ k) k j.1
          rw [hmod] at htb
          simp only [j.2, decide_true, Bool.true_and] at htb
          rw [← htb]
          exact cval_testBit (fun r : Fin k => c r.castSucc) j

private lemma testBit_two_pow_sub_one_sub :
    ∀ (k t : ℕ), t < 2 ^ k → ∀ i < k, (2 ^ k - 1 - t).testBit i = !t.testBit i
  | 0, _, _, _, hi => absurd hi (Nat.not_lt_zero _)
  | k + 1, t, ht, i, hi => by
      have hq : t / 2 < 2 ^ k := by rw [pow_succ] at ht; omega
      have hpow : 1 ≤ 2 ^ k := Nat.one_le_two_pow
      have hmod : t % 2 < 2 := Nat.mod_lt t (by decide)
      have heq : 2 ^ (k + 1) - 1 - t = 2 * (2 ^ k - 1 - t / 2) + (1 - t % 2) := by
        rw [pow_succ]; omega
      rw [heq]
      cases i with
      | zero =>
          simp only [Nat.testBit_zero]
          have h0 : (2 * (2 ^ k - 1 - t / 2) + (1 - t % 2)) % 2 = 1 - t % 2 := by
            rw [Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
          rw [h0]
          have hcases : t % 2 = 0 ∨ t % 2 = 1 := by omega
          rcases hcases with h | h <;> simp [h]
      | succ j =>
          rw [Nat.testBit_succ, Nat.testBit_succ]
          have hdiv : (2 * (2 ^ k - 1 - t / 2) + (1 - t % 2)) / 2 = 2 ^ k - 1 - t / 2 := by
            rw [Nat.mul_add_div (by decide : 0 < 2), Nat.div_eq_of_lt (show 1 - t % 2 < 2 by omega),
              add_zero]
          rw [hdiv]
          exact testBit_two_pow_sub_one_sub k (t / 2) hq j (by omega)

/-- Closed-form bitwise formula for `Prop21.colAtSlot`: bit `i` is `xor adj (τ.1.testBit i.1)`. -/
lemma colAtSlot_apply (q h : ℕ) (τ : Fin (2 ^ Round.hcL q h)) (adj : Bool)
    (i : Fin (Round.hcL q h)) :
    Prop21.colAtSlot q h τ adj i = xor adj (τ.1.testBit i.1) := by
  have hmap : ((Sec2.colList (Round.hcL q h)).reverse).map Sec2.cval =
      List.range (2 ^ Round.hcL q h) := by
    rw [List.map_reverse, Sec2.colList_cval, List.reverse_reverse]
  have hlen : (Sec2.colList (Round.hcL q h)).reverse.length = 2 ^ Round.hcL q h :=
    Prop21.length_colList_rev (Round.hcL q h)
  have hcval : ∀ idx : Fin (2 ^ Round.hcL q h),
      Sec2.cval ((Sec2.colList (Round.hcL q h)).reverse.get (Fin.cast hlen.symm idx)) = idx.1 := by
    intro idx
    have hget := congrArg (fun l => l[idx.1]?) hmap
    have hlt1 : idx.1 < ((Sec2.colList (Round.hcL q h)).reverse.map Sec2.cval).length := by
      rw [List.length_map, hlen]; exact idx.2
    have hlt2 : idx.1 < (List.range (2 ^ Round.hcL q h)).length := by simp [idx.2]
    rw [List.getElem?_eq_getElem hlt1, List.getElem?_eq_getElem hlt2] at hget
    injection hget with hget'
    simpa [List.getElem_map, List.getElem_range] using hget'
  unfold Prop21.colAtSlot Node.colAtG
  cases adj
  · simp only [Bool.false_eq_true, ↓reduceIte, Bool.false_xor]
    rw [← cval_testBit ((Sec2.colList (Round.hcL q h)).reverse.get (Fin.cast hlen.symm τ)) i,
      hcval τ]
  · simp only [↓reduceIte, Bool.true_xor]
    have hcast : (Fin.cast hlen.symm τ).rev = Fin.cast hlen.symm τ.rev := by
      ext; simp [Fin.val_rev, hlen]
    have hsub : 2 ^ Round.hcL q h - (τ.1 + 1) = 2 ^ Round.hcL q h - 1 - τ.1 := by omega
    rw [hcast, ← cval_testBit ((Sec2.colList (Round.hcL q h)).reverse.get (Fin.cast hlen.symm τ.rev)) i,
      hcval τ.rev, Fin.val_rev, hsub]
    exact testBit_two_pow_sub_one_sub (Round.hcL q h) τ.1 τ.2 i.1 i.2

end ScheduleHelpers

namespace Gen

/-- Natural number equality test `decide (a x = b x)`. -/
def eqNat {Γ : GenCtx} {a b : Γ.X → ℕ}
    (ga : Gen Γ (fun x => valOfNat (a x))) (gb : Gen Γ (fun x => valOfNat (b x))) :
    Gen Γ (fun x => valOfBool (decide (a x = b x))) :=
  congr (eqVal ga gb) (fun x => by congr 1; simp [valOfNat_inj.eq_iff])

/-- Conditional branch returning a `valOfNat` natural number. -/
def iteNat {Γ : GenCtx} {c : Γ.X → Bool} {a b : Γ.X → ℕ}
    (cond : Gen Γ (fun x => valOfBool (c x)))
    (ga : Gen Γ (fun x => valOfNat (a x))) (gb : Gen Γ (fun x => valOfNat (b x))) :
    Gen Γ (fun x => valOfNat (if c x then a x else b x)) :=
  congr (ite cond ga gb) (fun x => by cases c x <;> rfl)

/-- Generate `valOfNat (Depth.LL (q x))`. -/
def depthLL {Γ : GenCtx} {q : Γ.X → ℕ}
    (gQ : Gen Γ (fun x => valOfNat (q x))) :
    Gen Γ (fun x => valOfNat (Depth.LL (q x))) :=
  congr (divNat (mulNat (constNat 49) gQ) (constNat 100)) (fun _ => rfl)

/-- Generate `valOfNat (Depth.kk (q x))`. -/
def depthKK {Γ : GenCtx} {q : Γ.X → ℕ}
    (gQ : Gen Γ (fun x => valOfNat (q x))) :
    Gen Γ (fun x => valOfNat (Depth.kk (q x))) :=
  congr (log2 (addNat (constNat 1) (divNat (depthLL gQ) (constNat 36)))) (fun _ => rfl)

/-- Generate `valOfNat (Depth.bexp (q x))`. -/
def depthBexp {Γ : GenCtx} {q : Γ.X → ℕ}
    (gQ : Gen Γ (fun x => valOfNat (q x))) :
    Gen Γ (fun x => valOfNat (Depth.bexp (q x))) :=
  let gN := addNat gQ (constNat 1)
  let gN2 := mulNat gN gN
  let gN4 := mulNat gN2 gN2
  congr (clog2 (mulNat gN4 gN)) (fun x => by
    unfold Depth.bexp
    congr 2; ring)

/-- Generate `valOfNat (Depth.pre (q x) (j x))`. -/
def depthPre {Γ : GenCtx} {q j : Γ.X → ℕ}
    (gQ : Gen Γ (fun x => valOfNat (q x)))
    (gJ : Gen Γ (fun x => valOfNat (j x)))
    (hJ : Small Γ j) :
    Gen Γ (fun x => valOfNat (Depth.pre (q x) (j x))) :=
  have hKK : Small Γ (fun x => Depth.kk (q x)) :=
    Small.mono gQ.small (fun x => depth_kk_le_bitLen (q x))
  let gPowJ : Gen Γ (fun x => valOfNat (2 ^ j x)) :=
    congr (shiftLNat (constNat 1) gJ hJ) (fun x => by simp)
  let gPowK : Gen Γ (fun x => valOfNat (2 ^ Depth.kk (q x))) :=
    congr (shiftLNat (constNat 1) (depthKK gQ) hKK) (fun x => by simp)
  congr
    (divNat (mulNat (depthLL gQ) (subNat gPowJ (constNat 1))) (subNat gPowK (constNat 1)))
    (fun _ => rfl)

/-- Generate `valOfNat (Depth.uu (q x) (j x))` (no `Small` hypothesis needed). -/
def depthUU {Γ : GenCtx} {q j : Γ.X → ℕ}
    (gQ : Gen Γ (fun x => valOfNat (q x)))
    (gJ : Gen Γ (fun x => valOfNat (j x))) :
    Gen Γ (fun x => valOfNat (Depth.uu (q x) (j x))) :=
  let cond := ltNat gJ (depthKK gQ)
  let subT := subCtx Γ (fun x => decide (j x < Depth.kk (q x)) = true)
  have hJ1 : Small subT (fun z => j z.1 + 1) :=
    Small.mono (liftSub gQ).small (fun z => by
      have hlt : j z.1 < Depth.kk (q z.1) := of_decide_eq_true z.2
      exact le_trans hlt (depth_kk_le_bitLen (q z.1)))
  have hJ0 : Small subT (fun z => j z.1) := Small.mono hJ1 (fun z => by omega)
  let gt : Gen subT (fun z => valOfNat (Depth.uu (q z.1) (j z.1))) :=
    congr
      (subNat (depthPre (liftSub gQ) (addNat (liftSub gJ) (constNat 1)) hJ1)
        (depthPre (liftSub gQ) (liftSub gJ) hJ0))
      (fun z => by
        have hlt : j z.1 < Depth.kk (q z.1) := of_decide_eq_true z.2
        simp [Depth.uu, hlt])
  let subF := subCtx Γ (fun x => decide (j x < Depth.kk (q x)) = false)
  let gf : Gen subF (fun z => valOfNat (Depth.uu (q z.1) (j z.1))) :=
    congr
      (subNat (subNat (liftSub gQ) (depthLL (liftSub gQ))) (depthBexp (liftSub gQ)))
      (fun z => by
        have hge : ¬ (j z.1 < Depth.kk (q z.1)) := of_decide_eq_false z.2
        simp [Depth.uu, hge])
  iteDep cond gt gf

/-- Generate `valOfNat (Depth.ff (u x))`. -/
def depthFF {Γ : GenCtx} {u : Γ.X → ℕ}
    (gU : Gen Γ (fun x => valOfNat (u x))) :
    Gen Γ (fun x => valOfNat (Depth.ff (u x))) :=
  congr (addNat (constNat 8) (divNat (addNat (mulNat (constNat 9) gU) (constNat 13)) (constNat 14)))
    (fun _ => rfl)

/-- Generate `valOfNat (Depth.zexp (q x) (j x))` (no `Small` hypothesis needed). -/
def depthZexp {Γ : GenCtx} {q j : Γ.X → ℕ}
    (gQ : Gen Γ (fun x => valOfNat (q x)))
    (gJ : Gen Γ (fun x => valOfNat (j x))) :
    Gen Γ (fun x => valOfNat (Depth.zexp (q x) (j x))) :=
  let cond := leNat gJ (depthKK gQ)
  let subT := subCtx Γ (fun x => decide (j x ≤ Depth.kk (q x)) = true)
  have hJ : Small subT (fun z => j z.1) :=
    Small.mono (liftSub gQ).small (fun z => by
      have hle : j z.1 ≤ Depth.kk (q z.1) := of_decide_eq_true z.2
      exact le_trans hle (depth_kk_le_bitLen (q z.1)))
  let gt : Gen subT (fun z => valOfNat (Depth.zexp (q z.1) (j z.1))) :=
    congr (subNat (liftSub gQ) (depthPre (liftSub gQ) (liftSub gJ) hJ))
      (fun z => by
        have hle : j z.1 ≤ Depth.kk (q z.1) := of_decide_eq_true z.2
        simp [Depth.zexp, hle])
  let subF := subCtx Γ (fun x => decide (j x ≤ Depth.kk (q x)) = false)
  let gf : Gen subF (fun z => valOfNat (Depth.zexp (q z.1) (j z.1))) :=
    congr (depthBexp (liftSub gQ))
      (fun z => by
        have hgt : ¬ (j z.1 ≤ Depth.kk (q z.1)) := of_decide_eq_false z.2
        simp [Depth.zexp, hgt])
  iteDep cond gt gf

/-- Generate `valOfNat (Round.uB (q x) (h x))`. -/
def roundUB {Γ : GenCtx} {q h : Γ.X → ℕ}
    (gQ : Gen Γ (fun x => valOfNat (q x)))
    (gH : Gen Γ (fun x => valOfNat (h x))) :
    Gen Γ (fun x => valOfNat (Round.uB (q x) (h x))) :=
  depthUU gQ (subNat (depthKK gQ) gH)

/-- Generate `valOfNat (Round.bB (q x) (h x))`. -/
def roundBB {Γ : GenCtx} {q h : Γ.X → ℕ}
    (gQ : Gen Γ (fun x => valOfNat (q x)))
    (gH : Gen Γ (fun x => valOfNat (h x))) :
    Gen Γ (fun x => valOfNat (Round.bB (q x) (h x))) :=
  depthZexp gQ (subNat (addNat (depthKK gQ) (constNat 1)) gH)

/-- Generate `valOfNat (Round.hcL (q x) (h x))`. -/
def roundHcL {Γ : GenCtx} {q h : Γ.X → ℕ}
    (gQ : Gen Γ (fun x => valOfNat (q x)))
    (gH : Gen Γ (fun x => valOfNat (h x))) :
    Gen Γ (fun x => valOfNat (Round.hcL (q x) (h x))) :=
  congr (depthFF (roundUB gQ gH)) (fun _ => rfl)

/-- Generate `valOfNat (Round.jcL (q x) (h x))`. -/
def roundJcL {Γ : GenCtx} {q h : Γ.X → ℕ}
    (gQ : Gen Γ (fun x => valOfNat (q x)))
    (gH : Gen Γ (fun x => valOfNat (h x))) :
    Gen Γ (fun x => valOfNat (Round.jcL (q x) (h x))) :=
  congr (subNat (roundUB gQ gH) (roundHcL gQ gH)) (fun _ => rfl)

/-- Generate `valOfNat (Round.tW (q x))`. -/
def roundTW {Γ : GenCtx} {q : Γ.X → ℕ}
    (gQ : Gen Γ (fun x => valOfNat (q x))) :
    Gen Γ (fun x => valOfNat (Round.tW (q x))) :=
  congr (mulNat (constNat 2) (addNat gQ (constNat 1))) (fun _ => rfl)

/-- Generate `valOfNat (Round.KL (q x))` (no `Small` hypothesis needed). -/
def roundKL {Γ : GenCtx} {q : Γ.X → ℕ}
    (gQ : Gen Γ (fun x => valOfNat (q x))) :
    Gen Γ (fun x => valOfNat (Round.KL (q x))) :=
  have hB : Small Γ (fun x => Depth.bexp (q x)) :=
    Small.of_le_mul 5 gQ.small (fun x => depth_bexp_le_bitLen (q x))
  let gB : Gen Γ (fun x => valOfNat (2 ^ Depth.bexp (q x))) :=
    congr (shiftLNat (constNat 1) (depthBexp gQ) hB) (fun x => by simp)
  congr (mulNat (constNat 21) (mulNat gB gB)) (fun x => by
    unfold Round.KL; congr 1; ring)

/-- Generate `valOfNat (Round.MkExp (q x))`. -/
def roundMkExp {Γ : GenCtx} {q : Γ.X → ℕ}
    (gQ : Gen Γ (fun x => valOfNat (q x))) :
    Gen Γ (fun x => valOfNat (Round.MkExp (q x))) :=
  let gUk := depthUU gQ (depthKK gQ)
  congr (subNat (mulNat (constNat 2) gUk) (depthFF gUk)) (fun _ => rfl)

/-- Generate `valOfNat (Prop21.aExp (q x) (j x))`. -/
def aExp {Γ : GenCtx} {q j : Γ.X → ℕ}
    (gQ : Gen Γ (fun x => valOfNat (q x)))
    (gJ : Gen Γ (fun x => valOfNat (j x))) :
    Gen Γ (fun x => valOfNat (Prop21.aExp (q x) (j x))) :=
  let gU := depthUU gQ gJ
  congr (clog2 (mulNat gU gU)) (fun x => by
    unfold Prop21.aExp; congr 2; ring)

/-- Generate `valOfNat (Prop21.qSz (q x) (j x))` (no `Small` hypothesis needed). -/
def qSz {Γ : GenCtx} {q j : Γ.X → ℕ}
    (gQ : Gen Γ (fun x => valOfNat (q x)))
    (gJ : Gen Γ (fun x => valOfNat (j x))) :
    Gen Γ (fun x => valOfNat (Prop21.qSz (q x) (j x))) :=
  have hA : Small Γ (fun x => Prop21.aExp (q x) (j x)) :=
    Small.of_le_mul 2 gQ.small (fun x => prop21_aExp_le_bitLen (q x) (j x))
  congr (shiftLNat (constNat 1) (aExp gQ gJ) hA) (fun x => by
    simp [Prop21.qSz])

/-- Generate `valOfNat (Prop21.gExp (q x) (j x))`. -/
def gExp {Γ : GenCtx} {q j : Γ.X → ℕ}
    (gQ : Gen Γ (fun x => valOfNat (q x)))
    (gJ : Gen Γ (fun x => valOfNat (j x))) :
    Gen Γ (fun x => valOfNat (Prop21.gExp (q x) (j x))) :=
  let gU := depthUU gQ gJ
  congr (subNat (subNat (mulNat (constNat 2) gU) (depthFF gU))
    (mulNat (constNat 2) (aExp gQ gJ))) (fun _ => rfl)

/-- Generate `valOfNat (Prop21.Mgrp (q x) (j x))`. -/
def mgrp {Γ : GenCtx} {q j : Γ.X → ℕ}
    (gQ : Gen Γ (fun x => valOfNat (q x)))
    (gJ : Gen Γ (fun x => valOfNat (j x)))
    (hqSmall : Small Γ q) :
    Gen Γ (fun x => valOfNat (Prop21.Mgrp (q x) (j x))) :=
  have hG : Small Γ (fun x => Prop21.gExp (q x) (j x)) :=
    Small.of_le_mul 2 hqSmall (fun x => by
      have := depth_uu_le (q x) (j x)
      unfold Prop21.gExp; omega)
  congr (shiftLNat (constNat 1) (gExp gQ gJ) hG) (fun x => by
    simp [Prop21.Mgrp])

/-- Generate `valOfNat (Prop21.Htr (q x) (j x))`. -/
def hTr {Γ : GenCtx} {q j : Γ.X → ℕ}
    (gQ : Gen Γ (fun x => valOfNat (q x)))
    (gJ : Gen Γ (fun x => valOfNat (j x)))
    (hqSmall : Small Γ q) :
    Gen Γ (fun x => valOfNat (Prop21.Htr (q x) (j x))) :=
  have hFk : Small Γ (fun x => Depth.ff (Depth.uu (q x) (Depth.kk (q x)))) :=
    Small.mono (Small.add hqSmall (Small.const 9)) (fun x => by
      have := depth_uu_le (q x) (Depth.kk (q x))
      have := depth_ff_le (Depth.uu (q x) (Depth.kk (q x))); omega)
  have hFj : Small Γ (fun x => Depth.ff (Depth.uu (q x) (j x + 1))) :=
    Small.mono (Small.add hqSmall (Small.const 9)) (fun x => by
      have := depth_uu_le (q x) (j x + 1)
      have := depth_ff_le (Depth.uu (q x) (j x + 1)); omega)
  let gJ1 := addNat gJ (constNat 1)
  let gCond := eqNat gJ1 (depthKK gQ)
  let gTrue : Gen Γ (fun x => valOfNat (2 * 2 ^ Depth.ff (Depth.uu (q x) (Depth.kk (q x))))) :=
    shiftLNat (constNat 2) (depthFF (depthUU gQ (depthKK gQ))) hFk
  let gFalse : Gen Γ (fun x => valOfNat (2 ^ Depth.ff (Depth.uu (q x) (j x + 1)))) :=
    congr (shiftLNat (constNat 1) (depthFF (depthUU gQ gJ1)) hFj) (fun x => by simp)
  congr (iteNat gCond gTrue gFalse) (fun x => by
    unfold Prop21.Htr
    by_cases h : j x + 1 = Depth.kk (q x) <;> simp [h])

/-- Generate `valOfNat (Prop21.hEv (q x) (j x))`. -/
def hEv {Γ : GenCtx} {q j : Γ.X → ℕ}
    (gQ : Gen Γ (fun x => valOfNat (q x)))
    (gJ : Gen Γ (fun x => valOfNat (j x)))
    (hqSmall : Small Γ q) :
    Gen Γ (fun x => valOfNat (Prop21.hEv (q x) (j x))) :=
  let gQs := qSz gQ gJ
  congr (mulNat (hTr gQ gJ hqSmall) (addNat (mulNat gQs gQs) (addNat gQs gQs))) (fun _ => rfl)

/-- Generate `valOfNat (Prop21.addrExp (q x) (H x))`. -/
def addrExp {Γ : GenCtx} {q H : Γ.X → ℕ}
    (gQ : Gen Γ (fun x => valOfNat (q x)))
    (gH : Gen Γ (fun x => valOfNat (H x))) :
    Gen Γ (fun x => valOfNat (Prop21.addrExp (q x) (H x))) :=
  congr (addNat (roundHcL gQ gH) (mulNat (constNat 2) (roundJcL gQ gH))) (fun _ => rfl)

/-- Generate `valOfNat (gridExpC (q x))` (no `Small` hypothesis needed). -/
def gridExpC {Γ : GenCtx} {q : Γ.X → ℕ}
    (gQ : Gen Γ (fun x => valOfNat (q x))) :
    Gen Γ (fun x => valOfNat (CompileV3.gridExpC (q x))) :=
  let n : Γ.X → ℕ := fun x => Depth.kk (q x) + 1
  have hn : Small Γ n :=
    Small.mono (Small.add gQ.small (Small.const 1)) (fun x => by
      have := depth_kk_le_bitLen (q x); dsimp only [n]; omega)
  let s : Γ.X → ℕ → Val := fun x i => valOfNat (lamSqDenExpC (Depth.uu (q x)) i)
  have hStateSmall : ∃ k, ∀ x i, i ≤ n x → (s x i).bitLen ≤ polyBd k (Γ.size x) := by
    have hbd : Small Γ (fun x => 2 * (valOfNat (q x)).bitLen + 20) :=
      Small.add (Small.of_le_mul 2 gQ.small (fun _ => le_rfl)) (Small.const 20)
    rcases hbd with ⟨k, hk⟩
    refine ⟨k, fun x i hi => ?_⟩
    have h1 := lamSqDenExpC_le (q x) i
    have h2 : (lamSqDenExpC (Depth.uu (q x)) i).size ≤ (20 + i * (2 * q x + 18)).size :=
      nat_size_mono h1
    have h3 : (20 + i * (2 * q x + 18)).size ≤ (20 : ℕ).size + (i * (2 * q x + 18)).size + 1 :=
      nat_size_add_le _ _
    have h4 : (i * (2 * q x + 18)).size ≤ i.size + (2 * q x + 18).size :=
      nat_size_mul_le _ _
    have h5 : (2 * q x + 18).size ≤ (2 * q x).size + (18 : ℕ).size + 1 :=
      nat_size_add_le _ _
    have h6 : (2 * q x).size ≤ (2 : ℕ).size + (q x).size := nat_size_mul_le _ _
    have hi_sz : i.size ≤ (valOfNat (q x)).bitLen + 1 := by
      have hkk := depth_kk_le_bitLen (q x)
      have his := nat_size_le_self i
      dsimp only [n] at hi; omega
    have h20 : (20 : ℕ).size = 5 := by decide
    have h18 : (18 : ℕ).size = 5 := by decide
    have h2s : (2 : ℕ).size = 2 := by decide
    have hhk := hk x
    dsimp only [s]
    simp only [bitLen_valOfNat] at hi_sz hhk ⊢
    omega
  let gStep : Gen (scanStepCtx Γ n s hn hStateSmall) (fun z => s z.x (z.i + 1)) :=
    let gU := depthUU (liftScan gQ) scanIdx
    let gDelta := subNat (subNat (mulNat (constNat 2) (depthFF gU)) gU) (constNat 4)
    congr (addNat scanState gDelta) (fun _ => rfl)
  let gLam : Gen Γ (fun x => valOfNat (lamSqDenExpC (Depth.uu (q x)) (Depth.kk (q x) + 1))) :=
    scan n s (addNat (depthKK gQ) (constNat 1)) hn (constNat 20) hStateSmall gStep
  congr
    (divNat (addNat (addNat (addNat gLam (constNat 12)) (depthBexp gQ)) (constNat 1)) (constNat 2))
    (fun _ => rfl)

/-- Generate `valOfNat (concWorkC (q x))` (no `Small` hypothesis needed). -/
def concWorkC {Γ : GenCtx} {q : Γ.X → ℕ}
    (gQ : Gen Γ (fun x => valOfNat (q x))) :
    Gen Γ (fun x => valOfNat (CompileV3.concWorkC (q x))) :=
  let gGrid := gridExpC gQ
  let n : Γ.X → ℕ := fun x => Depth.kk (q x) + 1
  have hn : Small Γ n :=
    Small.mono (Small.add gQ.small (Small.const 1)) (fun x => by
      have := depth_kk_le_bitLen (q x); dsimp only [n]; omega)
  let s : Γ.X → ℕ → Val := fun x i =>
    valOfNat (ww4Card (CompileV3.gridExpC (q x)) (Round.hcL (q x)) (Round.jcL (q x)) i)
  have hStateSmall : ∃ k, ∀ x i, i ≤ n x → (s x i).bitLen ≤ polyBd k (Γ.size x) := by
    have hbd : Small Γ (fun x => (valOfNat (CompileV3.gridExpC (q x))).bitLen +
        2 * (valOfNat (q x)).bitLen + 25) :=
      Small.add (Small.add gGrid.small (Small.of_le_mul 2 gQ.small (fun _ => le_rfl)))
        (Small.const 25)
    rcases hbd with ⟨k, hk⟩
    refine ⟨k, fun x i hi => ?_⟩
    have h1 := ww4Card_le (q x) (CompileV3.gridExpC (q x)) i
    have h2 : (ww4Card (CompileV3.gridExpC (q x)) (Round.hcL (q x)) (Round.jcL (q x)) i).size ≤
        (CompileV3.gridExpC (q x) + 1 + i * (3 * q x + 28)).size := nat_size_mono h1
    have h3 := nat_size_add_le (CompileV3.gridExpC (q x) + 1) (i * (3 * q x + 28))
    have h4 := nat_size_add_le (CompileV3.gridExpC (q x)) 1
    have h5 := nat_size_mul_le i (3 * q x + 28)
    have h6 := nat_size_add_le (3 * q x) 28
    have h7 := nat_size_mul_le 3 (q x)
    have hi_sz : i.size ≤ (valOfNat (q x)).bitLen + 1 := by
      have hkk := depth_kk_le_bitLen (q x)
      have his := nat_size_le_self i
      dsimp only [n] at hi; omega
    have h1s : (1 : ℕ).size = 1 := by decide
    have h3s : (3 : ℕ).size = 2 := by decide
    have h28s : (28 : ℕ).size = 5 := by decide
    have hhk := hk x
    dsimp only [s]
    simp only [bitLen_valOfNat] at hi_sz hhk ⊢
    omega
  let gStep : Gen (scanStepCtx Γ n s hn hStateSmall) (fun z => s z.x (z.i + 1)) :=
    let gHc := roundHcL (liftScan gQ) scanIdx
    let gJc := roundJcL (liftScan gQ) scanIdx
    let gW : Gen (scanStepCtx Γ n s hn hStateSmall)
        (fun z => valOfNat (ww4Card (CompileV3.gridExpC (q z.x)) (Round.hcL (q z.x))
          (Round.jcL (q z.x)) z.i)) := scanState
    congr
      (addNat (constNat 4) (addNat (constNat 1) (addNat (addNat gHc (constNat 1))
        (addNat (addNat (constNat 2) (addNat (constNat 1)
          (addNat (addNat gHc gJc) gW))) (constNat 1)))))
      (fun _ => rfl)
  let gWW := scan n s (addNat (depthKK gQ) (constNat 1)) hn
    (addNat gGrid (constNat 1)) hStateSmall gStep
  congr (ite (leNat (constNat 4095) gQ) gWW (constNat 0)) (fun x => by
    unfold CompileV3.concWorkC
    by_cases h : 4095 ≤ q x <;> simp [h, s, n])

/-- General iterative search for the least `a ≤ n x` with `2 ^ n x ≤ 2 * K x * 4 ^ a`
(returns `(alKIter (2 ^ n x) (K x) (n x)).1`). -/
def leastAlK {Γ : GenCtx} {n K : Γ.X → ℕ}
    (gN : Gen Γ (fun x => valOfNat (n x)))
    (gK : Gen Γ (fun x => valOfNat (K x)))
    (hN : Small Γ n) :
    Gen Γ (fun x => valOfNat (alKIter (2 ^ n x) (K x) (n x)).1) :=
  let s : Γ.X → ℕ → Val := fun x i =>
    let st := alKIter (2 ^ n x) (K x) i
    valOfPair (valOfNat st.1) (valOfNat st.2)
  have hStateSmall : ∃ k, ∀ x i, i ≤ n x → (s x i).bitLen ≤ polyBd k (Γ.size x) := by
    have hbd : Small Γ (fun x => 4 * n x + (valOfNat (K x)).bitLen + 20) :=
      Small.add (Small.add (Small.of_le_mul 4 hN (fun _ => le_rfl)) gK.small) (Small.const 20)
    rcases hbd with ⟨k, hk⟩
    refine ⟨k, fun x i hi => ?_⟩
    have hinv := alKIter_inv (2 ^ n x) (K x) i
    have h1 : (alKIter (2 ^ n x) (K x) i).1 ≤ n x := le_trans hinv.1 hi
    have h1s : (alKIter (2 ^ n x) (K x) i).1.size ≤ n x :=
      le_trans (nat_size_le_self _) h1
    have h2 : (alKIter (2 ^ n x) (K x) i).2 ≤ 2 * K x * 4 ^ n x := by
      rw [hinv.2.1]
      exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) h1)
    have h2s : (alKIter (2 ^ n x) (K x) i).2.size ≤ (2 * K x * 4 ^ n x).size := nat_size_mono h2
    have h2m1 := nat_size_mul_le (2 * K x) (4 ^ n x)
    have h2m2 := nat_size_mul_le 2 (K x)
    have h4p : (4 ^ n x).size ≤ 2 * n x + 1 := by
      apply Nat.size_le.mpr
      have h4eq : 4 ^ n x = 2 ^ (2 * n x) := by
        rw [show (4 : ℕ) = 2 ^ 2 by norm_num, ← pow_mul]
      rw [h4eq]
      exact Nat.pow_lt_pow_right (by decide) (by omega)
    have h2sz : (2 : ℕ).size = 2 := by decide
    have hhk := hk x
    dsimp only [s]
    simp only [bitLen_valOfPair, bitLen_valOfNat] at hhk ⊢
    omega
  let gLhs : Gen Γ (fun x => valOfNat (2 ^ n x)) :=
    congr (shiftLNat (constNat 1) gN hN) (fun x => by simp)
  let gStep : Gen (scanStepCtx Γ n s hN hStateSmall) (fun z => s z.x (z.i + 1)) :=
    let gCur : Gen (scanStepCtx Γ n s hN hStateSmall)
        (fun z => valOfNat (alKIter (2 ^ n z.x) (K z.x) z.i).1) := fst scanState
    let gRhs : Gen (scanStepCtx Γ n s hN hStateSmall)
        (fun z => valOfNat (alKIter (2 ^ n z.x) (K z.x) z.i).2) := snd scanState
    congr
      (ite (leNat (liftScan gLhs) gRhs)
        scanState
        (pair (addNat gCur (constNat 1)) (mulNat (constNat 4) gRhs)))
      (fun z => by
        simp only [s, alKIter, alKIterStep]
        by_cases h : 2 ^ n z.x ≤ (alKIter (2 ^ n z.x) (K z.x) z.i).2 <;> simp [h])
  fst (scan n s gN hN (pair (constNat 0) (mulNat (constNat 2) gK)) hStateSmall gStep)

/-- Generate `valOfNat (alKVal (q x))` (least `a ≤ Round.MkExp q` with
`2 ^ Round.MkExp q ≤ 2 * Round.KL q * 4 ^ a`; equals `Prop21.alK hq` by `alKVal_eq_alK`). -/
def alKC {Γ : GenCtx} {q : Γ.X → ℕ}
    (gQ : Gen Γ (fun x => valOfNat (q x)))
    (hqSmall : Small Γ q) :
    Gen Γ (fun x => valOfNat (alKVal (q x))) :=
  have hMk : Small Γ (fun x => Round.MkExp (q x)) :=
    Small.of_le_mul 2 hqSmall (fun x => by
      have := depth_uu_le (q x) (Depth.kk (q x))
      unfold Round.MkExp; omega)
  congr (leastAlK (roundMkExp gQ) (roundKL gQ) hMk) (fun _ => rfl)

/-- Generate `valOfNat (ahKVal (q x))` (equals `Prop21.ahK hq` by `ahKVal_eq_ahK`). -/
def ahKC {Γ : GenCtx} {q : Γ.X → ℕ}
    (gQ : Gen Γ (fun x => valOfNat (q x)))
    (hqSmall : Small Γ q) :
    Gen Γ (fun x => valOfNat (ahKVal (q x))) :=
  congr (subNat (roundMkExp gQ) (alKC gQ hqSmall)) (fun _ => rfl)

/-- Generate `valOfNat (wLeafVal (q x))` (equals `Prop21.wLeaf hq` by `wLeafVal_eq_wLeaf`). -/
def wLeafC {Γ : GenCtx} {q : Γ.X → ℕ}
    (gQ : Gen Γ (fun x => valOfNat (q x)))
    (hqSmall : Small Γ q) :
    Gen Γ (fun x => valOfNat (wLeafVal (q x))) :=
  have hAh : Small Γ (fun x => ahKVal (q x)) :=
    Small.of_le_mul 2 hqSmall (fun x => by
      have := depth_uu_le (q x) (Depth.kk (q x))
      unfold ahKVal Round.MkExp; omega)
  have hAl : Small Γ (fun x => alKVal (q x)) :=
    Small.of_le_mul 2 hqSmall (fun x => by
      have h1 : alKVal (q x) ≤ Round.MkExp (q x) := (alKIter_inv _ _ _).1
      have h2 := depth_uu_le (q x) (Depth.kk (q x))
      unfold Round.MkExp at h1; omega)
  let gA : Gen Γ (fun x => valOfNat (2 ^ ahKVal (q x))) :=
    congr (shiftLNat (constNat 1) (ahKC gQ hqSmall) hAh) (fun x => by simp)
  let gB : Gen Γ (fun x => valOfNat (2 ^ alKVal (q x) * Round.KL (q x))) :=
    mulNat (congr (shiftLNat (constNat 1) (alKC gQ hqSmall) hAl) (fun x => by simp))
      (roundKL gQ)
  congr (iteNat (leNat gA gB) gB gA) (fun x => by
    unfold wLeafVal LeafCall.wd
    by_cases h : 2 ^ ahKVal (q x) ≤ 2 ^ alKVal (q x) * Round.KL (q x)
    · simp [h]
    · simp [h, max_eq_left (le_of_not_ge h)])

/-- Generate `valOfBits (Prop21.colAtSlot (q x) (h x) (τ x) (adj x))`. -/
def colAtSlot {Γ : GenCtx} {q h : Γ.X → ℕ}
    {τ : ∀ x, Fin (2 ^ Round.hcL (q x) (h x))} {adj : Γ.X → Bool}
    (gQ : Gen Γ (fun x => valOfNat (q x)))
    (gH : Gen Γ (fun x => valOfNat (h x)))
    (gTau : Gen Γ (fun x => valOfNat (τ x).1))
    (gAdj : Gen Γ (fun x => valOfBool (adj x)))
    (hHc : Small Γ (fun x => Round.hcL (q x) (h x))) :
    Gen Γ (fun x => valOfBits (Prop21.colAtSlot (q x) (h x) (τ x) (adj x))) :=
  congr
    (tabulate (fun x => Round.hcL (q x) (h x))
      (fun x i => valOfBool (Prop21.colAtSlot (q x) (h x) (τ x) (adj x) i))
      (roundHcL gQ gH) hHc
      (congr (boolXor (liftFin gAdj) (testBitNat (liftFin gTau) finIdx)) (fun z => by
        rw [colAtSlot_apply])))
    (fun x => by
      simp [valOfBits, valOfFinVec, valOfList, List.map_ofFn, Function.comp_def])

end Gen

/-! ## Part 2: Generic `BProg` Row Producers & `Node.zt` Emitter -/

section BProgHelpers

/-- Encode a straight-line Boolean gate `Micro.SLP.G` as `[a, b, c0, c1, c2, c3]`. -/
def slpGateVal (g : Micro.SLP.G) : Val :=
  .arr [valOfNat g.a, valOfNat g.b, valOfBool g.c₀, valOfBool g.c₁, valOfBool g.c₂, valOfBool g.c₃]

/-- Transport wire indices across `BProg.castN`. -/
def castBW {I O : Type*} {n n' : ℕ} (h : n = n') : BW I n O → BW I n' O
  | .inl i => .inl i
  | .inr (.inl j) => .inr (.inl (finCongr h j))
  | .inr (.inr o) => .inr (.inr o)

lemma gateListValOf_castN_fwd {I O : Type*} {n n' : ℕ} (h : n = n')
    (P : BProg I n O) (w : BW I n' O → ℕ) :
    gateListValOf w (P.castN h).fwd = gateListValOf (w ∘ castBW h) P.fwd := by
  subst h
  have hcb : castBW rfl = (_root_.id : BW I n O → BW I n O) := by
    funext u; rcases u with i | j | o <;> rfl
  simp [BProg.castN, hcb]

lemma gateListValOf_castN_compileOf {I O : Type*} {n n' : ℕ} (h : n = n')
    (P : BProg I n O) (outs : List O) (w : BW I n' O → ℕ) :
    gateListValOf w ((P.castN h).compileOf outs) =
      gateListValOf (w ∘ castBW h) (P.compileOf outs) := by
  subst h
  have hcb : castBW rfl = (_root_.id : BW I n O → BW I n O) := by
    funext u; rcases u with i | j | o <;> rfl
  simp [BProg.castN, hcb]

/-- Canonical explicit output ordering of `Micro.DecO bexp`. -/
def decOuts (bexp : ℕ) : List (Micro.DecO bexp) :=
  [.inl ()] ++ (List.finRange (Prog.k2 bexp)).map (fun i => .inr (.inl i)) ++ [.inr (.inr ())]

lemma length_decOuts (bexp : ℕ) : (decOuts bexp).length = 2 * bexp + 3 := by
  simp [decOuts, Prog.k2]

lemma decOuts_nodup (bexp : ℕ) : (decOuts bexp).Nodup := by
  unfold decOuts
  rw [List.nodup_append, List.nodup_append]
  refine ⟨⟨List.nodup_singleton _,
    (List.nodup_finRange _).map (fun a b h => by cases h; rfl), ?_⟩,
    List.nodup_singleton _, ?_⟩
  · intro a ha b hb hab
    simp only [List.mem_singleton] at ha
    simp only [List.mem_map] at hb
    obtain ⟨_, -, rfl⟩ := hb
    subst ha; cases hab
  · intro a ha b hb hab
    simp only [List.mem_singleton] at hb
    subst hb; subst hab
    simp only [List.mem_append, List.mem_singleton, List.mem_map] at ha
    rcases ha with h | ⟨_, -, h⟩ <;> cases h

lemma mem_decOuts (bexp : ℕ) (o : Micro.DecO bexp) : o ∈ decOuts bexp := by
  unfold decOuts
  rcases o with ⟨⟩ | i | ⟨⟩
  · simp
  · exact List.mem_append_left _ (List.mem_append_right _ (List.mem_map_of_mem (List.mem_finRange i)))
  · simp

/-- Exact equality `P.compileOf [0] = P.compile` for any `Fin 1`-output Boolean program. -/
lemma compileOf_finOne_eq_compile {I : Type*} {ng : ℕ} (P : BProg I ng (Fin 1)) :
    P.compileOf [0] = P.compile := by
  have he : (Enum.elems : List (Fin 1)) = [0] := by rw [Enum.elems_eq]; rfl
  simp only [BProg.compileOf, BProg.compile, BProg.copyOutOf, BProg.copyOut, he]

/-- Exact equality `P.compileOf [()] = P.compile` for any `Unit`-output Boolean program. -/
lemma compileOf_unit_eq_compile {I : Type*} {ng : ℕ} (P : BProg I ng Unit) :
    P.compileOf [()] = P.compile := by
  have he : (Enum.elems : List Unit) = [()] := by rw [Enum.elems_eq]; rfl
  simp only [BProg.compileOf, BProg.compile, BProg.copyOutOf, BProg.copyOut, he]

/-- Encode a decoder signal state `Micro.SLP.SS` (for `B = 7`) as a 7-element array
`[mArr(9), pArr(k2), sg, rArr(m), fd, obArr(k2), os]`. -/
def ssVal7 (k2 m : ℕ) (s : Micro.SLP.SS) : Val :=
  .arr [
    valOfFinVec (fun i : Fin 9 => valOfNat (s.m i.1)) id,
    valOfFinVec (fun i : Fin k2 => valOfNat (s.p i.1)) id,
    valOfNat s.sg,
    valOfFinVec (fun i : Fin m => valOfNat (s.r i.1)) id,
    valOfNat s.fd,
    valOfFinVec (fun i : Fin k2 => valOfNat (s.ob i.1)) id,
    valOfNat s.os
  ]

private lemma scanB_iter_bound (B k2 w f0 n₀ : ℕ) (s₀ : Micro.SLP.SS)
    (hs₀ : Micro.SLP.SSLt B k2 w s₀ n₀) (hf0 : f0 < n₀) :
    ∀ t : ℕ,
      let st := Micro.SLP.scanB B k2 w f0 id n₀ s₀ t
      st.1.length = Micro.SLP.stepLen k2 w * t ∧
      Micro.SLP.SSLt B k2 w st.2 (n₀ + Micro.SLP.stepLen k2 w * t) ∧
      (∀ g ∈ st.1, g.a < n₀ + Micro.SLP.stepLen k2 w * t ∧ g.b < n₀ + Micro.SLP.stepLen k2 w * t) := by
  intro t
  induction t with
  | zero =>
      refine ⟨by simp [Micro.SLP.scanB, Micro.SLP.iterB], by simpa [Micro.SLP.scanB, Micro.SLP.iterB] using hs₀,
        fun g hg => by simp [Micro.SLP.scanB, Micro.SLP.iterB] at hg⟩
  | succ t ih =>
      obtain ⟨hlen, hslt, hmem⟩ := ih
      set prev := Micro.SLP.scanB B k2 w f0 id n₀ s₀ t with hprev
      have hcur_eq : Micro.SLP.scanB B k2 w f0 id n₀ s₀ (t + 1) =
          (prev.1 ++ (Micro.SLP.scanStep B k2 w f0 id t (n₀ + prev.1.length) prev.2).1,
           (Micro.SLP.scanStep B k2 w f0 id t (n₀ + prev.1.length) prev.2).2) := rfl
      rw [hcur_eq]
      set n := n₀ + Micro.SLP.stepLen k2 w * t with hn_def
      have hn_eq : n₀ + prev.1.length = n := by rw [hlen]
      have hlen' : (prev.1 ++ (Micro.SLP.scanStep B k2 w f0 id t (n₀ + prev.1.length) prev.2).1).length =
          Micro.SLP.stepLen k2 w * (t + 1) := by
        simp only [List.length_append, hlen, Micro.SLP.scanStep, Micro.SLP.length_stepG]; ring
      have hslt' : Micro.SLP.SSLt B k2 w
          (Micro.SLP.scanStep B k2 w f0 id t (n₀ + prev.1.length) prev.2).2
          (n₀ + Micro.SLP.stepLen k2 w * (t + 1)) := by
        rw [hn_eq]
        have := Micro.SLP.stepS_lt B k2 w n prev.2 hslt
        have hadd : n + Micro.SLP.stepLen k2 w = n₀ + Micro.SLP.stepLen k2 w * (t + 1) := by
          dsimp only [n]; ring
        rwa [hadd] at this
      have hstep_bound : ∀ (hx : t < n) (g : Micro.SLP.G),
          g ∈ Micro.SLP.stepG B k2 w f0 n prev.2 t →
          g.a < n + Micro.SLP.stepLen k2 w ∧ g.b < n + Micro.SLP.stepLen k2 w := by
        intro hx g hg
        obtain ⟨hm, hp, hsg, hr, hfd, hob, hos⟩ := hslt
        have hd_lt : ∀ i, Micro.SLP.dsig B f0 prev.2.m i < n := by
          intro i; unfold Micro.SLP.dsig; split_ifs with h1
          · exact hm (i + 1) (by omega)
          · omega
        unfold Micro.SLP.stepG at hg
        simp only [List.mem_append] at hg
        rcases hg with hg | hg | hg | hg | hg | hg | hg | hg | hg
        · -- modeB
          simp only [Micro.SLP.modeB, List.mem_cons, List.not_mem_nil, or_false] at hg
          rcases hg with rfl | rfl | rfl <;>
            simp only [Micro.SLP.gAndN_a, Micro.SLP.gAndN_b, Micro.SLP.gAnd_a, Micro.SLP.gAnd_b,
              Micro.SLP.gOr_a, Micro.SLP.gOr_b, Micro.SLP.stepLen]
          · have := hm (B + 1) le_rfl; omega
          · have := hm (B + 1) le_rfl; omega
          · have := hm B (by omega); omega
        · -- flag1B
          simp only [Micro.SLP.flag1B, List.mem_cons, List.not_mem_nil, or_false] at hg
          rcases hg with rfl | rfl <;>
            simp only [Micro.SLP.gAndN_a, Micro.SLP.gAndN_b, Micro.SLP.stepLen]
          · have := hm 0 (by omega); omega
          · omega
        · -- nltB
          simp only [Micro.SLP.nltB, List.mem_flatMap, List.mem_range] at hg
          obtain ⟨i, hi, hg⟩ := hg
          simp only [Micro.SLP.nltGates, List.mem_cons, List.not_mem_nil, or_false] at hg
          rcases hg with rfl | rfl | rfl <;>
            simp only [Micro.SLP.gOr_a, Micro.SLP.gOr_b, Micro.SLP.gAnd_a, Micro.SLP.gAnd_b,
              Micro.SLP.stepLen]
          · have := hd_lt i; split_ifs <;> omega
          · have := hr i hi; omega
          · split_ifs <;> omega
        · -- flag2B
          simp only [Micro.SLP.flag2B, List.mem_cons, List.not_mem_nil, or_false] at hg
          have hno : Micro.SLP.nltOut (n + 3 + 2) f0 w < n + 3 + 2 + 3 * w :=
            Micro.SLP.nltOut_lt (by omega)
          rcases hg with rfl | rfl | rfl <;>
            simp only [Micro.SLP.gAndN_a, Micro.SLP.gAndN_b, Micro.SLP.gAnd_a, Micro.SLP.gAnd_b,
              Micro.SLP.gOr_a, Micro.SLP.gOr_b, Micro.SLP.stepLen] <;> omega
        · -- decB
          simp only [Micro.SLP.decB, List.mem_flatMap, List.mem_range] at hg
          obtain ⟨i, hi, hg⟩ := hg
          simp only [Micro.SLP.decGates, List.mem_cons, List.not_mem_nil, or_false] at hg
          rcases hg with rfl | rfl | rfl | rfl <;>
            simp only [Micro.SLP.gAndN_a, Micro.SLP.gAndN_b, Micro.SLP.gOr_a, Micro.SLP.gOr_b,
              Micro.SLP.gAnd_a, Micro.SLP.gAnd_b, Micro.SLP.gXor_a, Micro.SLP.gXor_b,
              Micro.SLP.stepLen]
          · split_ifs with h0
            · omega
            · have := hr (i - 1) (by omega); omega
          · have := hd_lt i; omega
          · omega
          · have := hr i hi; omega
        · -- incB
          simp only [Micro.SLP.incB, List.mem_flatMap, List.mem_range] at hg
          obtain ⟨i, hi, hg⟩ := hg
          simp only [Micro.SLP.incGates, List.mem_cons, List.not_mem_nil, or_false] at hg
          rcases hg with rfl | rfl <;>
            simp only [Micro.SLP.gXor_a, Micro.SLP.gXor_b, Micro.SLP.gAnd_a, Micro.SLP.gAnd_b,
              Micro.SLP.stepLen] <;> (have := hp i hi; split_ifs <;> omega)
        · -- muxB
          simp only [Micro.SLP.muxB, List.mem_cons, List.not_mem_nil, or_false] at hg
          rcases hg with rfl | rfl | rfl <;>
            simp only [Micro.SLP.gXor_a, Micro.SLP.gXor_b, Micro.SLP.gAnd_a, Micro.SLP.gAnd_b,
              Micro.SLP.stepLen]
          · omega
          · have := hm 0 (by omega); omega
          · omega
        · -- outB
          simp only [Micro.SLP.outB, List.mem_flatMap, List.mem_range] at hg
          obtain ⟨i, hi, hg⟩ := hg
          simp only [Micro.SLP.outGates, List.mem_cons, List.not_mem_nil, or_false] at hg
          rcases hg with rfl | rfl <;>
            simp only [Micro.SLP.gAnd_a, Micro.SLP.gAnd_b, Micro.SLP.gXor_a, Micro.SLP.gXor_b,
              Micro.SLP.stepLen]
          · have := hp i hi; omega
          · have := hob i hi; omega
        · -- osB
          simp only [Micro.SLP.osB, List.mem_cons, List.not_mem_nil, or_false] at hg
          rcases hg with rfl | rfl <;>
            simp only [Micro.SLP.gAnd_a, Micro.SLP.gAnd_b, Micro.SLP.gXor_a, Micro.SLP.gXor_b,
              Micro.SLP.stepLen] <;> omega
      have hmem' : ∀ g ∈ prev.1 ++ (Micro.SLP.scanStep B k2 w f0 id t (n₀ + prev.1.length) prev.2).1,
          g.a < n₀ + Micro.SLP.stepLen k2 w * (t + 1) ∧
          g.b < n₀ + Micro.SLP.stepLen k2 w * (t + 1) := by
        intro g hg
        rcases List.mem_append.mp hg with hg | hg
        · have ⟨ha, hb⟩ := hmem g hg
          have hle : n₀ + Micro.SLP.stepLen k2 w * t ≤ n₀ + Micro.SLP.stepLen k2 w * (t + 1) := by
            rw [Nat.mul_succ]; omega
          exact ⟨lt_of_lt_of_le ha hle, lt_of_lt_of_le hb hle⟩
        · rw [hn_eq] at hg
          have hadd : n + Micro.SLP.stepLen k2 w = n₀ + Micro.SLP.stepLen k2 w * (t + 1) := by
            dsimp only [n]; ring
          have ht_lt : t < n := by
            dsimp only [n, Micro.SLP.stepLen]; nlinarith
          rw [← hadd]
          exact hstep_bound ht_lt g hg
      exact ⟨hlen', hslt', hmem'⟩

private lemma bitLen_slpGateVal_le (B : ℕ) (g : Micro.SLP.G) (ha : g.a < B) (hb : g.b < B) :
    (slpGateVal g).bitLen ≤ 2 * B.size + 25 := by
  have hsa : g.a.size ≤ B.size := nat_size_mono (le_of_lt ha)
  have hsb : g.b.size ≤ B.size := nat_size_mono (le_of_lt hb)
  have hc0 := bitLen_valOfBool_le g.c₀
  have hc1 := bitLen_valOfBool_le g.c₁
  have hc2 := bitLen_valOfBool_le g.c₂
  have hc3 := bitLen_valOfBool_le g.c₃
  simp only [slpGateVal, Val.bitLen_arr, List.map_cons, List.map_nil, List.sum_cons,
    List.sum_nil, bitLen_valOfNat]
  omega

private lemma bitLen_ssVal7_le (k2 m B : ℕ) (s : Micro.SLP.SS)
    (hs : Micro.SLP.SSLt 7 k2 m s B) :
    (ssVal7 k2 m s).bitLen ≤ (12 + 2 * k2 + m) * (B.size + 3) + 20 := by
  obtain ⟨hm, hp, hsg, hr, hfd, hob, hos⟩ := hs
  have hfin : ∀ {d : ℕ} (f : Fin d → ℕ), (∀ i, f i < B) →
      (valOfFinVec (fun i => valOfNat (f i)) id).bitLen ≤ 1 + d * (B.size + 3) := by
    intro d f hf
    have h := bitLen_valOfFinVec_le (enc := fun i : Fin d => valOfNat (f i)) (f := id)
      (B := B.size + 2) (fun i => by
        simp only [bitLen_valOfNat]; exact Nat.add_le_add_right (nat_size_mono (le_of_lt (hf i))) 2)
    have h13 : 1 + (B.size + 2) = B.size + 3 := by omega
    rwa [h13] at h
  have hM := hfin (fun i : Fin 9 => s.m i.1) (fun i => hm i.1 (by omega))
  have hP := hfin (fun i : Fin k2 => s.p i.1) (fun i => hp i.1 i.2)
  have hR := hfin (fun i : Fin m => s.r i.1) (fun i => hr i.1 i.2)
  have hO := hfin (fun i : Fin k2 => s.ob i.1) (fun i => hob i.1 i.2)
  have hSg : (valOfNat s.sg).bitLen ≤ B.size + 2 := by
    simp only [bitLen_valOfNat]; exact Nat.add_le_add_right (nat_size_mono (le_of_lt hsg)) 2
  have hFd : (valOfNat s.fd).bitLen ≤ B.size + 2 := by
    simp only [bitLen_valOfNat]; exact Nat.add_le_add_right (nat_size_mono (le_of_lt hfd)) 2
  have hOs : (valOfNat s.os).bitLen ≤ B.size + 2 := by
    simp only [bitLen_valOfNat]; exact Nat.add_le_add_right (nat_size_mono (le_of_lt hos)) 2
  simp only [ssVal7, Val.bitLen_arr, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have hsum : (12 + 2 * k2 + m) * (B.size + 3) =
      9 * (B.size + 3) + k2 * (B.size + 3) + m * (B.size + 3) + k2 * (B.size + 3) +
      3 * (B.size + 3) := by ring
  rw [hsum]; omega

private lemma list_getD_valOfList_slp (gs : List Micro.SLP.G) {i : ℕ} (hi : i < gs.length) :
    (gs.map slpGateVal).getD i (.int 0) = slpGateVal gs[i] := by
  simp [List.getD_eq_getElem?_getD, hi]

end BProgHelpers

namespace Gen

/-- Pack a straight-line Boolean gate `Micro.SLP.G` as `slpGateVal g`. -/
def mkSlpGate {Γ : GenCtx} {a b : Γ.X → ℕ} {c0 c1 c2 c3 : Γ.X → Bool}
    (ga : Gen Γ (fun x => valOfNat (a x))) (gb : Gen Γ (fun x => valOfNat (b x)))
    (gc0 : Gen Γ (fun x => valOfBool (c0 x))) (gc1 : Gen Γ (fun x => valOfBool (c1 x)))
    (gc2 : Gen Γ (fun x => valOfBool (c2 x))) (gc3 : Gen Γ (fun x => valOfBool (c3 x))) :
    Gen Γ (fun x => slpGateVal ⟨a x, b x, c0 x, c1 x, c2 x, c3 x⟩) :=
  congr (pushArr (arr5 ga gb gc0 gc1 gc2) gc3) (fun _ => rfl)

/-- Generic forward emitter for any `Micro.SLP.toBProg` straight-line Boolean program. -/
def emitSLPFwd {Γ : GenCtx} {nin : Γ.X → ℕ} {gs : Γ.X → List Micro.SLP.G}
    {O : Γ.X → Type*} {out : ∀ x, O x → ℕ}
    {hout : ∀ x (o : O x), out x o < nin x + (gs x).length}
    {w : ∀ x, BW (Fin (nin x)) (gs x).length (O x) → ℕ}
    (gNin : Gen Γ (fun x => valOfNat (nin x)))
    (gWIn : Gen Γ (fun x => valOfFinVec (fun i : Fin (nin x) => valOfNat (w x (.inl i))) _root_.id))
    (gWWork : Gen Γ (fun x =>
      valOfFinVec (fun j : Fin (gs x).length => valOfNat (w x (.inr (.inl j)))) _root_.id))
    (gGs : Gen Γ (fun x => valOfList slpGateVal (gs x))) :
    Gen Γ (fun x => gateListValOf (w x) (Micro.SLP.toBProg (nin x) (gs x) (out x) (hout x)).fwd) :=
  let gPack := pair (pair gNin gGs) (pair gWIn gWWork)
  bind gPack (
    let BΓ := bindCtx Γ gPack.small
    let gNinB : Gen BΓ (fun x => valOfNat (nin x)) := fst (fst bindVal)
    let gGsB : Gen BΓ (fun x => valOfList slpGateVal (gs x)) := snd (fst bindVal)
    let gWInB : Gen BΓ (fun x =>
        valOfFinVec (fun i : Fin (nin x) => valOfNat (w x (.inl i))) _root_.id) :=
      fst (snd bindVal)
    let gWWorkB : Gen BΓ (fun x =>
        valOfFinVec (fun j : Fin (gs x).length => valOfNat (w x (.inr (.inl j)))) _root_.id) :=
      snd (snd bindVal)
    have hNg : Small BΓ (fun x => (gs x).length) :=
      Small.mono (Small.length_of_arr gGsB.small) (fun x => by simp)
    let gNg : Gen BΓ (fun x => valOfNat (gs x).length) :=
      congr (lenArr gGsB) (fun x => by simp)
    let rowCtx := finArgCtx BΓ (fun x => (gs x).length) hNg
    let gGateArr : Gen rowCtx (fun z => Val.arr [
        valOfNat ((gs z.x)[z.i]'z.hi).a, valOfNat ((gs z.x)[z.i]'z.hi).b,
        valOfBool ((gs z.x)[z.i]'z.hi).c₀, valOfBool ((gs z.x)[z.i]'z.hi).c₁,
        valOfBool ((gs z.x)[z.i]'z.hi).c₂, valOfBool ((gs z.x)[z.i]'z.hi).c₃]) :=
      congr (getArrD (liftFin gGsB) finIdx) (fun z => list_getD_valOfList_slp (gs z.x) z.hi)
    let gRow : Gen rowCtx (fun z =>
        bGateRowVal (w z.x) (Micro.SLP.toBProg (nin z.x) (gs z.x) (out z.x) (hout z.x)) ⟨z.i, z.hi⟩) :=
      bind gGateArr (
        let RΓ := bindCtx rowCtx gGateArr.small
        let gaSig : Gen RΓ (fun z => valOfNat ((gs z.x)[z.i]'z.hi).a) :=
          congr (getArrD bindVal (constNat 0)) (fun _ => rfl)
        let gbSig : Gen RΓ (fun z => valOfNat ((gs z.x)[z.i]'z.hi).b) :=
          congr (getArrD bindVal (constNat 1)) (fun _ => rfl)
        let gc0 : Gen RΓ (fun z => valOfBool ((gs z.x)[z.i]'z.hi).c₀) :=
          congr (getArrD bindVal (constNat 2)) (fun _ => rfl)
        let gc1 : Gen RΓ (fun z => valOfBool ((gs z.x)[z.i]'z.hi).c₁) :=
          congr (getArrD bindVal (constNat 3)) (fun _ => rfl)
        let gc2 : Gen RΓ (fun z => valOfBool ((gs z.x)[z.i]'z.hi).c₂) :=
          congr (getArrD bindVal (constNat 4)) (fun _ => rfl)
        let gc3 : Gen RΓ (fun z => valOfBool ((gs z.x)[z.i]'z.hi).c₃) :=
          congr (getArrD bindVal (constNat 5)) (fun _ => rfl)
        let resolveSig (sig : RΓ.X → ℕ) (gSig : Gen RΓ (fun z => valOfNat (sig z))) :
            Gen RΓ (fun z => valOfNat (w z.x (BProg.sigW
              (Micro.SLP.trI (nin z.x) ⟨z.i, z.hi⟩ (sig z))))) :=
          bind gSig (
            let gNin' := liftBind (liftBind (liftFin gNinB))
            let gWIn' := liftBind (liftBind (liftFin gWInB))
            let gWWork' := liftBind (liftBind (liftFin gWWorkB))
            let gI' := liftBind (liftBind finIdx)
            let gOff := subNat bindVal gNin'
            congr
              (ite (ltNat bindVal gNin')
                (getArrD gWIn' bindVal)
                (ite (ltNat gOff gI') (getArrD gWWork' gOff) (getArrD gWWork' gI')))
              (fun z => by
                unfold Micro.SLP.trI
                by_cases h1 : sig z < nin z.x
                · rw [if_pos (by simp [h1]), dif_pos h1]
                  exact list_getD_valOfFinVec (fun i : Fin (nin z.x) => valOfNat (w z.x (.inl i))) _root_.id h1
                · rw [if_neg (by simp [h1]), dif_neg h1]
                  by_cases h2 : sig z - nin z.x < z.i
                  · rw [if_pos (by simp [h2]), dif_pos h2]
                    exact list_getD_valOfFinVec
                      (fun j : Fin (gs z.x).length => valOfNat (w z.x (.inr (.inl j)))) _root_.id
                      (lt_trans h2 z.hi)
                  · rw [if_neg (by simp [h2]), dif_neg h2]
                    exact list_getD_valOfFinVec
                      (fun j : Fin (gs z.x).length => valOfNat (w z.x (.inr (.inl j)))) _root_.id z.hi))
        let gaW := resolveSig _ gaSig
        let gbW := resolveSig _ gbSig
        let gtW : Gen RΓ (fun z => valOfNat (w z.x (.inr (.inl ⟨z.i, z.hi⟩)))) :=
          getFinVec (liftBind (liftFin gWWorkB)) (liftBind finIdx) (fun z => z.hi)
        congr (pushArr (pushArr (arr5 gaW gbW gtW gc0 gc1) gc2) gc3) (fun _ => rfl))
    emitBProgFwd gNg hNg gRow)

/-- Bind-guarded array append: evaluates `gy` once before appending. -/
private def appendArrB {Γ : GenCtx} {xs ys : Γ.X → List Val}
    (gx : Gen Γ (fun x => Val.arr (xs x))) (gy : Gen Γ (fun x => Val.arr (ys x))) :
    Gen Γ (fun x => Val.arr (xs x ++ ys x)) :=
  bind gy (appendArr (liftBind gx) bindVal)

/-- Bind-guarded `flatMapArr`: evaluates each chunk `elem` once per index instead of once per
output element of that chunk. -/
private def flatMapArrB {Γ : GenCtx} (n : Γ.X → ℕ) (f : ∀ x, Fin (n x) → List Val)
    (count : Gen Γ (fun x => valOfNat (n x)))
    (countSmall : Small Γ n)
    (elem : Gen (finArgCtx Γ n countSmall) (fun z => Val.arr (f z.x ⟨z.i, z.hi⟩))) :
    Gen Γ (fun x => Val.arr ((List.finRange (n x)).flatMap (f x))) :=
  let pref : Γ.X → ℕ → List Val := fun x i =>
    ((List.finRange (n x)).take i).flatMap (f x)
  let s : Γ.X → ℕ → Val := fun x i => Val.arr (pref x i)
  have hStateSmall : ∃ k, ∀ x i, i ≤ n x → (s x i).bitLen ≤ polyBd k (Γ.size x) := by
    rcases elem.small with ⟨ke, hke⟩
    rcases Small.add (Small.const 1) (Small.mul countSmall ⟨ke, fun _ => le_rfl⟩) with ⟨k, hk⟩
    refine ⟨k, fun x i hi => ?_⟩
    have haux : ∀ (l : List (Fin (n x))),
        (Val.arr (l.flatMap (f x))).bitLen ≤ 1 + l.length * polyBd ke (Γ.size x) := by
      intro l
      induction l with
      | nil => simp
      | cons a l ih =>
          rw [List.flatMap_cons, Val.bitLen_arr_append, List.length_cons, Nat.succ_mul]
          have ha : (Val.arr (f x a)).bitLen ≤ polyBd ke (Γ.size x) := hke ⟨x, a.1, a.2⟩
          have h1 := one_le_bitLen (Val.arr (f x a))
          omega
    have htake : ((List.finRange (n x)).take i).length ≤ n x := by simp
    have h1 := haux ((List.finRange (n x)).take i)
    exact le_trans h1 (le_trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ htake) 1) (hk x))
  let step : Gen (scanStepCtx Γ n s countSmall hStateSmall) (fun z => s z.x (z.i + 1)) :=
    congr
      (appendArrB (Γ := scanStepCtx Γ n s countSmall hStateSmall)
        (xs := fun z => pref z.x z.i) (ys := fun z => f z.x ⟨z.i, z.hi⟩)
        scanState
        (precomp (Γ₁ := scanStepCtx Γ n s countSmall hStateSmall)
          (Γ₂ := finArgCtx Γ n countSmall) (h := _root_.id)
          (pair scanOrig scanIdx) Small.size elem))
      (fun z => by
        simp only [s, pref]
        have hlt : z.i < (List.finRange (n z.x)).length := by
          rw [List.length_finRange]; exact z.hi
        rw [List.take_succ_eq_append_getElem hlt, List.flatMap_append, List.flatMap_cons,
          List.flatMap_nil, List.append_nil]
        congr 2
        simp [List.getElem_finRange])
  congr (scan n s count countSmall (congr emptyArr (fun x => by simp [s, pref])) hStateSmall step)
    (fun x => by simp [s, pref, List.take_of_length_le])

/-- Generic full reversible compilation emitter (`compileOf outs`) for any `Micro.SLP.toBProg`. -/
def emitSLPCompileOf {Γ : GenCtx} {nin : Γ.X → ℕ} {gs : Γ.X → List Micro.SLP.G}
    {O : Γ.X → Type*} {out : ∀ x, O x → ℕ}
    {hout : ∀ x (o : O x), out x o < nin x + (gs x).length}
    {w : ∀ x, BW (Fin (nin x)) (gs x).length (O x) → ℕ}
    {outs : ∀ x, List (O x)}
    (gNin : Gen Γ (fun x => valOfNat (nin x)))
    (gWIn : Gen Γ (fun x => valOfFinVec (fun i : Fin (nin x) => valOfNat (w x (.inl i))) _root_.id))
    (gWWork : Gen Γ (fun x =>
      valOfFinVec (fun j : Fin (gs x).length => valOfNat (w x (.inr (.inl j)))) _root_.id))
    (gWOut : Gen Γ (fun x =>
      valOfFinVec (fun k : Fin (outs x).length =>
        valOfNat (w x (.inr (.inr ((outs x)[k.1]'k.2))))) _root_.id))
    (gOutSig : Gen Γ (fun x =>
      valOfFinVec (fun k : Fin (outs x).length =>
        valOfNat (out x ((outs x)[k.1]'k.2))) _root_.id))
    (gGs : Gen Γ (fun x => valOfList slpGateVal (gs x))) :
    Gen Γ (fun x => gateListValOf (w x)
      ((Micro.SLP.toBProg (nin x) (gs x) (out x) (hout x)).compileOf (outs x))) :=
  have hNOut : Small Γ (fun x => (outs x).length) :=
    Small.mono (Small.length_of_arr gWOut.small) (fun x => by simp)
  let gNOut : Gen Γ (fun x => valOfNat (outs x).length) :=
    congr (lenArr gWOut) (fun x => by simp)
  let outCtx := finArgCtx Γ (fun x => (outs x).length) hNOut
  let gSig : Gen outCtx (fun z => valOfNat (out z.x ((outs z.x)[z.i]'z.hi))) :=
    getFinVec (liftFin gOutSig) finIdx (fun z => z.hi)
  let gNin' := liftFin gNin
  let gSrc : Gen outCtx (fun z =>
      valOfNat (w z.x (BProg.sigW
        ((Micro.SLP.toBProg (nin z.x) (gs z.x) (out z.x) (hout z.x)).out ((outs z.x)[z.i]'z.hi))))) :=
    congr
      (ite (ltNat gSig gNin')
        (getArrD (liftFin gWIn) gSig)
        (getArrD (liftFin gWWork) (subNat gSig gNin')))
      (fun z => by
        simp only [Micro.SLP.toBProg]
        by_cases h1 : out z.x ((outs z.x)[z.i]'z.hi) < nin z.x
        · rw [if_pos (by simp [h1]), dif_pos h1]
          exact list_getD_valOfFinVec (fun i : Fin (nin z.x) => valOfNat (w z.x (.inl i))) _root_.id h1
        · rw [if_neg (by simp [h1]), dif_neg h1]
          have hlt := hout z.x ((outs z.x)[z.i]'z.hi)
          exact list_getD_valOfFinVec
            (fun j : Fin (gs z.x).length => valOfNat (w z.x (.inr (.inl j)))) _root_.id (by omega))
  let gDst : Gen outCtx (fun z => valOfNat (w z.x (.inr (.inr ((outs z.x)[z.i]'z.hi))))) :=
    getFinVec (liftFin gWOut) finIdx (fun z => z.hi)
  let gFwd := emitSLPFwd (out := out) (hout := hout) gNin gWIn gWWork gGs
  let gCopy := emitBProgCopyOut
    (P := fun x => Micro.SLP.toBProg (nin x) (gs x) (out x) (hout x))
    gNOut hNOut (pair gSrc gDst)
  bind gFwd (
    congr (appendArrB (appendArrB bindVal (liftBind gCopy)) (reverseArr bindVal)) (fun x => by
      simp [BProg.compileOf, gateListValOf, valOfList]))

/-- Emit the SLP gate list `Micro.flagGates (bexp x)` as `valOfList slpGateVal`. -/
def emitFlagGates {Γ : GenCtx} {bexp : Γ.X → ℕ}
    (gBexp : Gen Γ (fun x => valOfNat (bexp x)))
    (hBexp : Small Γ bexp) :
    Gen Γ (fun x => valOfList slpGateVal (Micro.flagGates (bexp x))) :=
  let gXnor := tabulate bexp
    (fun x b => slpGateVal (Micro.xnorG (1 + b.1) (1 + bexp x + b.1)))
    gBexp hBexp
    (mkSlpGate (addNat (constNat 1) finIdx)
      (addNat (addNat (constNat 1) (liftFin gBexp)) finIdx)
      (constBool true) (constBool true) (constBool true) (constBool false))
  let gAcc := tabulate bexp
    (fun x b => slpGateVal (Micro.SLP.gAnd (Micro.accIdx (bexp x) b.1) (1 + 2 * bexp x + b.1)))
    gBexp hBexp
    (let gB := liftFin gBexp
     let gA : Gen (finArgCtx Γ bexp hBexp) (fun z => valOfNat (Micro.accIdx (bexp z.x) z.i)) :=
       congr
         (ite (eqVal finIdx (constNat 0)) (constNat 0)
           (addNat (addNat (addNat (constNat 1) (mulNat (constNat 2) gB)) gB)
             (subNat finIdx (constNat 1))))
         (fun z => by
           cases hi : z.i with
           | zero => simp [Micro.accIdx]
           | succ k =>
               have hne : valOfNat (k + 1) ≠ valOfNat 0 := fun h => by
                 have := valOfNat_inj h; omega
               simp [Micro.accIdx, hne])
     mkSlpGate gA (addNat (addNat (constNat 1) (mulNat (constNat 2) gB)) finIdx)
       (constBool false) (constBool false) (constBool false) (constBool true))
  congr (appendArr gXnor gAcc) (fun x => by
    simp only [Micro.flagGates, valOfList, List.map_append, List.map_map,
      List.ofFn_eq_map]
    congr 1; congr 1
    · have hrg : List.range (bexp x) = (List.finRange (bexp x)).map Fin.val := by
        apply List.ext_getElem <;> simp
      rw [hrg, List.map_map]; rfl
    · have hrg : List.range (bexp x) = (List.finRange (bexp x)).map Fin.val := by
        apply List.ext_getElem <;> simp
      rw [hrg, List.map_map]; rfl)

/-- Emit `gateListValOf (w x) (Micro.flagP (bexp x)).fwd`. -/
def emitFlagPFwd {Γ : GenCtx} {bexp : Γ.X → ℕ}
    {w : ∀ x, BW (Fin (1 + 2 * bexp x)) (Micro.flagGates (bexp x)).length Unit → ℕ}
    (gBexp : Gen Γ (fun x => valOfNat (bexp x)))
    (gWIn : Gen Γ (fun x =>
      valOfFinVec (fun i : Fin (1 + 2 * bexp x) => valOfNat (w x (.inl i))) _root_.id))
    (gWWork : Gen Γ (fun x =>
      valOfFinVec (fun j : Fin (Micro.flagGates (bexp x)).length =>
        valOfNat (w x (.inr (.inl j)))) _root_.id)) :
    Gen Γ (fun x => gateListValOf (w x) (Micro.flagP (bexp x)).fwd) :=
  have hBexp : Small Γ bexp :=
    Small.mono (Small.length_of_arr gWIn.small) (fun x => by simp; omega)
  emitSLPFwd
    (out := fun x _ => Micro.accIdx (bexp x) (bexp x))
    (hout := fun x _ => by
      rw [Micro.length_flagGates]
      cases bexp x with
      | zero => simp [Micro.accIdx]
      | succ b => simp only [Micro.accIdx]; omega)
    (addNat (constNat 1) (mulNat (constNat 2) gBexp)) gWIn gWWork
    (emitFlagGates gBexp hBexp)

/-- Emit `gateListValOf (w x) ((Micro.flagP (bexp x)).compileOf [()])`
(which equals `gateListValOf (w x) (Micro.flagP (bexp x)).compile`). -/
def emitFlagPCompileOf {Γ : GenCtx} {bexp : Γ.X → ℕ}
    {w : ∀ x, BW (Fin (1 + 2 * bexp x)) (Micro.flagGates (bexp x)).length Unit → ℕ}
    (gBexp : Gen Γ (fun x => valOfNat (bexp x)))
    (gWIn : Gen Γ (fun x =>
      valOfFinVec (fun i : Fin (1 + 2 * bexp x) => valOfNat (w x (.inl i))) _root_.id))
    (gWWork : Gen Γ (fun x =>
      valOfFinVec (fun j : Fin (Micro.flagGates (bexp x)).length =>
        valOfNat (w x (.inr (.inl j)))) _root_.id))
    (gWOut : Gen Γ (fun x => valOfNat (w x (.inr (.inr ()))))) :
    Gen Γ (fun x => gateListValOf (w x) ((Micro.flagP (bexp x)).compileOf [()])) :=
  have hBexp : Small Γ bexp :=
    Small.mono (Small.length_of_arr gWIn.small) (fun x => by simp; omega)
  let gOutIdx : Gen Γ (fun x => valOfNat (Micro.accIdx (bexp x) (bexp x))) :=
    congr
      (ite (eqVal gBexp (constNat 0)) (constNat 0)
        (addNat (addNat (addNat (constNat 1) (mulNat (constNat 2) gBexp)) gBexp)
          (subNat gBexp (constNat 1))))
      (fun x => by
        cases hb : bexp x with
        | zero => simp [Micro.accIdx]
        | succ k =>
            have hne : valOfNat (k + 1) ≠ valOfNat 0 := fun h => by
              have := valOfNat_inj h; omega
            simp [Micro.accIdx, hne])
  emitSLPCompileOf (outs := fun _ => [()])
    (addNat (constNat 1) (mulNat (constNat 2) gBexp)) gWIn gWWork
    (congr (arr1 gWOut) (fun x => by simp [valOfFinVec, valOfList]))
    (congr (arr1 gOutIdx) (fun x => by simp [valOfFinVec, valOfList]))
    (emitFlagGates gBexp hBexp)

/-- Emit `gateListValOf (w x) ((Colour.brQ (df x)).compileOf (List.finRange 6))`. -/
def emitBrQ {Γ : GenCtx} {df : Γ.X → Bool}
    {w : ∀ x, BW (Fin 8) (Colour.brGates (df x)).length (Fin 6) → ℕ}
    (gDf : Gen Γ (fun x => valOfBool (df x)))
    (gWIn : Gen Γ (fun x =>
      valOfFinVec (fun i : Fin 8 => valOfNat (w x (.inl i))) _root_.id))
    (gWWork : Gen Γ (fun x =>
      valOfFinVec (fun j : Fin (Colour.brGates (df x)).length =>
        valOfNat (w x (.inr (.inl j)))) _root_.id))
    (gWOut : Gen Γ (fun x =>
      valOfFinVec (fun o : Fin 6 => valOfNat (w x (.inr (.inr o)))) _root_.id)) :
    Gen Γ (fun x => gateListValOf (w x) ((Colour.brQ (df x)).compileOf (List.finRange 6))) :=
  let gGs : Gen Γ (fun x => valOfList slpGateVal (Colour.brGates (df x))) :=
    congr
      (ite gDf (const (valOfList slpGateVal (Colour.brGates true)))
        (const (valOfList slpGateVal (Colour.brGates false))))
      (fun x => by cases df x <;> rfl)
  let gOutSig : Gen Γ (fun x =>
      valOfFinVec (fun k : Fin (List.finRange 6).length =>
        valOfNat (Colour.brOut ((List.finRange 6)[k.1]'k.2))) _root_.id) :=
    const (valOfFinVec (fun k : Fin (List.finRange 6).length =>
      valOfNat (Colour.brOut ((List.finRange 6)[k.1]'k.2))) _root_.id)
  emitSLPCompileOf (outs := fun _ => List.finRange 6)
    (constNat 8) gWIn gWWork
    (congr gWOut (fun x => by simp [valOfFinVec, valOfList]))
    gOutSig gGs

/-- Emit `gateListValOf (w x) ((Colour.andQ (n x)).compileOf [0])`
(which equals `gateListValOf (w x) (Colour.andQ (n x)).compile`). -/
def emitAndQ {Γ : GenCtx} {n : Γ.X → ℕ}
    {w : ∀ x, BW (Fin (1 + n x)) (Colour.andGates (n x)).length (Fin 1) → ℕ}
    (gN : Gen Γ (fun x => valOfNat (n x)))
    (gWIn : Gen Γ (fun x =>
      valOfFinVec (fun i : Fin (1 + n x) => valOfNat (w x (.inl i))) _root_.id))
    (gWWork : Gen Γ (fun x =>
      valOfFinVec (fun j : Fin (Colour.andGates (n x)).length =>
        valOfNat (w x (.inr (.inl j)))) _root_.id))
    (gWOut : Gen Γ (fun x => valOfNat (w x (.inr (.inr 0))))) :
    Gen Γ (fun x => gateListValOf (w x) ((Colour.andQ (n x)).compileOf [0])) :=
  have hN : Small Γ n :=
    Small.mono (Small.length_of_arr gWIn.small) (fun x => by simp)
  let gGs : Gen Γ (fun x => valOfList slpGateVal (Colour.andGates (n x))) :=
    congr
      (tabulate n (fun x i => slpGateVal (Micro.SLP.gAndN (Colour.accA (n x) i.1) (1 + i.1)))
        gN hN
        (let gAcc : Gen (finArgCtx Γ n hN) (fun z => valOfNat (Colour.accA (n z.x) z.i)) :=
           congr
             (iteNat (eqNat finIdx (constNat 0)) (constNat 0)
               (addNat (addNat (constNat 1) (liftFin gN)) (subNat finIdx (constNat 1))))
             (fun z => by
               cases hi : z.i with
               | zero => simp [Colour.accA]
               | succ k => simp [Colour.accA])
         mkSlpGate gAcc (addNat (constNat 1) finIdx)
           (constBool false) (constBool true) (constBool false) (constBool true)))
      (fun x => by
        simp only [Colour.andGates, valOfFinVec, valOfList, List.ofFn_eq_map, List.map_id]
        congr 1
        have hrg : List.range (n x) = (List.finRange (n x)).map Fin.val := by
          apply List.ext_getElem <;> simp
        rw [hrg, List.map_map, List.map_map]; rfl)
  let gOutIdx : Gen Γ (fun x => valOfNat (Colour.accA (n x) (n x))) :=
    congr
      (ite (eqVal gN (constNat 0)) (constNat 0)
        (addNat (addNat (constNat 1) gN) (subNat gN (constNat 1))))
      (fun x => by
        cases hn : n x with
        | zero => simp [Colour.accA]
        | succ k =>
            have hne : valOfNat (k + 1) ≠ valOfNat 0 := fun h => by
              have := valOfNat_inj h; omega
            simp [Colour.accA, hne])
  emitSLPCompileOf (outs := fun _ => [0])
    (addNat (constNat 1) gN) gWIn gWWork
    (congr (arr1 gWOut) (fun x => by simp [valOfFinVec, valOfList]))
    (congr (arr1 gOutIdx) (fun x => by simp [valOfFinVec, valOfList]))
    gGs

/-- Emit the SLP gate list `Node.colGates (h x) (cA x)` as `valOfList slpGateVal`. -/
def emitColGates {Γ : GenCtx} {h : Γ.X → ℕ} {cA : ∀ x, Bool → Fin (h x) → Bool}
    (gH : Gen Γ (fun x => valOfNat (h x)))
    (gCA0 : Gen Γ (fun x => valOfBits (cA x false)))
    (gCA1 : Gen Γ (fun x => valOfBits (cA x true))) :
    Gen Γ (fun x => valOfList slpGateVal (Node.colGates (h x) (cA x))) :=
  have hH : Small Γ h := Small.mono (Small.length_of_arr gCA0.small) (fun x => by simp)
  let gNC : Gen Γ (fun x => valOfNat (Node.nC (h x))) :=
    congr (addNat (mulNat (constNat 2) gH) (constNat 4)) (fun _ => rfl)
  let gXors := tabulate h
    (fun x i => slpGateVal (Micro.SLP.gXor (4 + i.1) (4 + h x + i.1)))
    gH hH
    (mkSlpGate (addNat (constNat 4) finIdx)
      (addNat (addNat (constNat 4) (liftFin gH)) finIdx)
      (constBool false) (constBool true) (constBool true) (constBool false))
  let gCmps := tabulate h
    (fun x i => slpGateVal (Node.cmpG (h x) (cA x) (Node.nC (h x) + i.1) 0 i.1))
    gH hH
    (let gb0 : Gen (finArgCtx Γ h hH) (fun z => valOfBool (cA z.x false ⟨z.i, z.hi⟩)) :=
       getFinVec (liftFin gCA0) finIdx (fun z => z.hi)
     let gb1 : Gen (finArgCtx Γ h hH) (fun z => valOfBool (cA z.x true ⟨z.i, z.hi⟩)) :=
       getFinVec (liftFin gCA1) finIdx (fun z => z.hi)
     congr
       (mkSlpGate (addNat (liftFin gNC) finIdx) (constNat 0)
         (boolNot gb0) (constBool true) (boolXor gb0 gb1) (constBool false))
       (fun z => by
         dsimp only [Node.cmpG, Node.cAN, slpGateVal]
         rw [dif_pos z.hi, dif_pos z.hi]))
  let gMid := arr2
    (mkSlpGate (constNat 1) (constNat 2)
      (constBool false) (constBool false) (constBool false) (constBool true))
    (mkSlpGate (addNat gNC (mulNat (constNat 2) gH)) (constNat 3)
      (constBool false) (constBool true) (constBool false) (constBool true))
  let gAnds := tabulate h
    (fun x i => slpGateVal (Micro.SLP.gAnd (Node.accC (h x) i.1) (Node.nC (h x) + h x + i.1)))
    gH hH
    (let gH' := liftFin gH
     let gNC' := liftFin gNC
     let gAcc : Gen (finArgCtx Γ h hH) (fun z => valOfNat (Node.accC (h z.x) z.i)) :=
       congr
         (iteNat (eqNat finIdx (constNat 0))
           (addNat (addNat gNC' (mulNat (constNat 2) gH')) (constNat 1))
           (addNat (addNat (addNat gNC' (mulNat (constNat 2) gH')) (constNat 2))
             (subNat finIdx (constNat 1))))
         (fun z => by
           cases hi : z.i with
           | zero => simp [Node.accC]
           | succ k => simp [Node.accC])
     mkSlpGate gAcc (addNat (addNat gNC' gH') finIdx)
       (constBool false) (constBool false) (constBool false) (constBool true))
  congr (appendArr (appendArr (appendArr gXors gCmps) gMid) gAnds) (fun x => by
    simp only [Node.colGates, valOfList, List.map_append, List.map_cons,
      List.map_nil, List.ofFn_eq_map, List.map_id]
    have hrg : List.range (h x) = (List.finRange (h x)).map Fin.val := by
      apply List.ext_getElem <;> simp
    congr 1; congr 1
    · congr 1
      · congr 1
        · rw [hrg, List.map_map, List.map_map]; rfl
        · rw [hrg, List.map_map, List.map_map]; rfl
    · rw [hrg, List.map_map, List.map_map]; rfl)

/-- Emit `gateListValOf (w x) ((Node.colP (h x) (cA x)).compileOf [0])`
(which equals `gateListValOf (w x) (Node.colP (h x) (cA x)).compile`). -/
def emitColP {Γ : GenCtx} {h : Γ.X → ℕ} {cA : ∀ x, Bool → Fin (h x) → Bool}
    {w : ∀ x, BW (Fin (Node.nC (h x))) (Node.colGates (h x) (cA x)).length (Fin 1) → ℕ}
    (gH : Gen Γ (fun x => valOfNat (h x)))
    (gCA0 : Gen Γ (fun x => valOfBits (cA x false)))
    (gCA1 : Gen Γ (fun x => valOfBits (cA x true)))
    (gWIn : Gen Γ (fun x =>
      valOfFinVec (fun i : Fin (Node.nC (h x)) => valOfNat (w x (.inl i))) _root_.id))
    (gWWork : Gen Γ (fun x =>
      valOfFinVec (fun j : Fin (Node.colGates (h x) (cA x)).length =>
        valOfNat (w x (.inr (.inl j)))) _root_.id))
    (gWOut : Gen Γ (fun x => valOfNat (w x (.inr (.inr 0))))) :
    Gen Γ (fun x => gateListValOf (w x) ((Node.colP (h x) (cA x)).compileOf [0])) :=
  let gNC := addNat (mulNat (constNat 2) gH) (constNat 4)
  let gOutIdx : Gen Γ (fun x => valOfNat (Node.accC (h x) (h x))) :=
    congr
      (ite (eqVal gH (constNat 0))
        (addNat (addNat gNC (mulNat (constNat 2) gH)) (constNat 1))
        (addNat (addNat (addNat gNC (mulNat (constNat 2) gH)) (constNat 2))
          (subNat gH (constNat 1))))
      (fun x => by
        cases hh : h x with
        | zero => simp [Node.accC]
        | succ k =>
            have hne : valOfNat (k + 1) ≠ valOfNat 0 := fun h => by
              have := valOfNat_inj h; omega
            simp [Node.accC, hne])
  emitSLPCompileOf (outs := fun _ => [0])
    gNC gWIn gWWork
    (congr (arr1 gWOut) (fun x => by simp [valOfFinVec, valOfList]))
    (congr (arr1 gOutIdx) (fun x => by simp [valOfFinVec, valOfList]))
    (emitColGates gH gCA0 gCA1)

/-- Emit one decoder scan step `(stepG 7 k2 m f0 n s t, stepS 7 k2 m n s)` on an `ssVal7` state. -/
private def emitDecStep7 {Γ : GenCtx} {k2 m f0 n t : Γ.X → ℕ} {s : Γ.X → Micro.SLP.SS}
    (gK2 : Gen Γ (fun x => valOfNat (k2 x)))
    (gM : Gen Γ (fun x => valOfNat (m x)))
    (gF0 : Gen Γ (fun x => valOfNat (f0 x)))
    (gN : Gen Γ (fun x => valOfNat (n x)))
    (gT : Gen Γ (fun x => valOfNat (t x)))
    (gS : Gen Γ (fun x => ssVal7 (k2 x) (m x) (s x)))
    (hK2 : Small Γ k2) (hM : Small Γ m) :
    Gen Γ (fun x =>
      valOfPair
        (valOfList slpGateVal (Micro.SLP.stepG 7 (k2 x) (m x) (f0 x) (n x) (s x) (t x)))
        (ssVal7 (k2 x) (m x) (Micro.SLP.stepS 7 (k2 x) (m x) (n x) (s x)))) :=
  let gSArr : Gen Γ (fun x => Val.arr [
      valOfFinVec (fun i : Fin 9 => valOfNat ((s x).m i.1)) _root_.id,
      valOfFinVec (fun i : Fin (k2 x) => valOfNat ((s x).p i.1)) _root_.id,
      valOfNat (s x).sg,
      valOfFinVec (fun i : Fin (m x) => valOfNat ((s x).r i.1)) _root_.id,
      valOfNat (s x).fd,
      valOfFinVec (fun i : Fin (k2 x) => valOfNat ((s x).ob i.1)) _root_.id,
      valOfNat (s x).os]) := congr gS (fun _ => rfl)
  let gMArr : Gen Γ (fun x => valOfFinVec (fun i : Fin 9 => valOfNat ((s x).m i.1)) _root_.id) :=
    congr (getArrD gSArr (constNat 0)) (fun _ => rfl)
  let gPArr : Gen Γ (fun x => valOfFinVec (fun i : Fin (k2 x) => valOfNat ((s x).p i.1)) _root_.id) :=
    congr (getArrD gSArr (constNat 1)) (fun _ => rfl)
  let gSg : Gen Γ (fun x => valOfNat (s x).sg) :=
    congr (getArrD gSArr (constNat 2)) (fun _ => rfl)
  let gRArr : Gen Γ (fun x => valOfFinVec (fun i : Fin (m x) => valOfNat ((s x).r i.1)) _root_.id) :=
    congr (getArrD gSArr (constNat 3)) (fun _ => rfl)
  let gFd : Gen Γ (fun x => valOfNat (s x).fd) :=
    congr (getArrD gSArr (constNat 4)) (fun _ => rfl)
  let gObArr : Gen Γ (fun x => valOfFinVec (fun i : Fin (k2 x) => valOfNat ((s x).ob i.1)) _root_.id) :=
    congr (getArrD gSArr (constNat 5)) (fun _ => rfl)
  let gOs : Gen Γ (fun x => valOfNat (s x).os) :=
    congr (getArrD gSArr (constNat 6)) (fun _ => rfl)
  let gm0 := getFinVec gMArr (constNat 0) (fun _ => by decide)
  let gm7 := getFinVec gMArr (constNat 7) (fun _ => by decide)
  let gm8 := getFinVec gMArr (constNat 8) (fun _ => by decide)
  -- Block 1: modeB n (s.m 8) (s.m 7) t
  let gMode := arr3
    (mkSlpGate gm8 gT (constBool false) (constBool true) (constBool false) (constBool true))
    (mkSlpGate gm8 gT (constBool false) (constBool false) (constBool false) (constBool true))
    (mkSlpGate gm7 (addNat gN (constNat 1))
      (constBool false) (constBool true) (constBool true) (constBool true))
  -- Block 2: flag1B (n + 3) t (s.m 0) s.fd
  let gN3 := addNat gN (constNat 3)
  let gFlag1 := arr2
    (mkSlpGate gT gm0 (constBool false) (constBool true) (constBool false) (constBool true))
    (mkSlpGate gN3 gFd (constBool false) (constBool true) (constBool false) (constBool true))
  -- Block 3: nltB (n + 5) (dsig 7 f0 s.m) s.r f0 m
  let gN5 := addNat gN3 (constNat 2)
  let gNlt := flatMapArr m
    (fun x i => (Micro.SLP.nltGates (n x + 3 + 2)
      (Micro.SLP.dsig 7 (f0 x) (s x).m) (s x).r (f0 x) i.1).map slpGateVal)
    gM hM
    (let gI := finIdx
     let gF0' := liftFin gF0
     let gN5' := liftFin gN5
     let gD : Gen (finArgCtx Γ m hM) (fun z => valOfNat (Micro.SLP.dsig 7 (f0 z.x) (s z.x).m z.i)) :=
       congr
         (ite (leNat gI (constNat 7))
           (getArrD (liftFin gMArr) (addNat gI (constNat 1))) gF0')
         (fun z => by
           unfold Micro.SLP.dsig
           by_cases h7 : z.i ≤ 7
           · rw [if_pos (by simp [h7]), if_pos h7]
             exact list_getD_valOfFinVec
               (fun k : Fin 9 => valOfNat ((s z.x).m k.1)) _root_.id (by omega)
           · rw [if_neg (by simp [h7]), if_neg h7])
     let gR := getFinVec (liftFin gRArr) gI (fun z => z.hi)
     let gPrev0 := iteNat (eqNat gI (constNat 0)) gF0'
       (addNat gN5' (mulNat (constNat 3) (subNat gI (constNat 1))))
     let gPrev2 := iteNat (eqNat gI (constNat 0)) gF0'
       (addNat (addNat gN5' (mulNat (constNat 3) (subNat gI (constNat 1)))) (constNat 2))
     let gBase := addNat gN5' (mulNat (constNat 3) gI)
     congr
       (arr3
         (mkSlpGate gPrev0 gD (constBool false) (constBool true) (constBool true) (constBool true))
         (mkSlpGate gBase gR (constBool false) (constBool false) (constBool false) (constBool true))
         (mkSlpGate gPrev2 (addNat gBase (constNat 1))
           (constBool false) (constBool true) (constBool true) (constBool true)))
       (fun z => by
         simp only [Micro.SLP.nltGates, Micro.SLP.gOr, Micro.SLP.gAnd, List.map_cons,
           List.map_nil, slpGateVal]
         by_cases h0 : z.i = 0 <;> simp [h0]))
  -- Block 4: flag2B (n + 5 + 3 * m) (n + 4) (nltOut (n + 5) f0 m) s.fd
  let gN5_3m := addNat gN5 (mulNat (constNat 3) gM)
  let gNltOut : Gen Γ (fun x => valOfNat (Micro.SLP.nltOut (n x + 3 + 2) (f0 x) (m x))) :=
    congr
      (iteNat (eqNat gM (constNat 0)) gF0
        (addNat (addNat gN5 (mulNat (constNat 3) (subNat gM (constNat 1)))) (constNat 2)))
      (fun x => by
        unfold Micro.SLP.nltOut
        by_cases h0 : m x = 0 <;> simp [h0])
  let gFlag2 := arr3
    (mkSlpGate (addNat gN3 (constNat 1)) gNltOut
      (constBool false) (constBool true) (constBool false) (constBool true))
    (mkSlpGate (addNat gN3 (constNat 1)) gNltOut
      (constBool false) (constBool false) (constBool false) (constBool true))
    (mkSlpGate gFd gN5_3m
      (constBool false) (constBool true) (constBool true) (constBool true))
  -- Block 5: decB (n + 8 + 3 * m) (dsig 7 f0 s.m) s.r (n + 6 + 3 * m) f0 m
  let gN8_3m := addNat gN5_3m (constNat 3)
  let gDec := flatMapArr m
    (fun x i => (Micro.SLP.decGates (n x + 3 + 2 + 3 * m x + 3)
      (Micro.SLP.dsig 7 (f0 x) (s x).m) (s x).r (n x + 3 + 2 + 3 * m x + 1) (f0 x) i.1).map slpGateVal)
    gM hM
    (let gI := finIdx
     let gF0' := liftFin gF0
     let gBase0 := liftFin gN8_3m
     let gD : Gen (finArgCtx Γ m hM) (fun z => valOfNat (Micro.SLP.dsig 7 (f0 z.x) (s z.x).m z.i)) :=
       congr
         (ite (leNat gI (constNat 7))
           (getArrD (liftFin gMArr) (addNat gI (constNat 1))) gF0')
         (fun z => by
           unfold Micro.SLP.dsig
           by_cases h7 : z.i ≤ 7
           · rw [if_pos (by simp [h7]), if_pos h7]
             exact list_getD_valOfFinVec
               (fun k : Fin 9 => valOfNat ((s z.x).m k.1)) _root_.id (by omega)
           · rw [if_neg (by simp [h7]), if_neg h7])
     let gR := getFinVec (liftFin gRArr) gI (fun z => z.hi)
     let gPrevZ := iteNat (eqNat gI (constNat 0)) gF0'
       (addNat (addNat gBase0 (mulNat (constNat 4) (subNat gI (constNat 1)))) (constNat 1))
     let gPrevR : Gen (finArgCtx Γ m hM)
         (fun z => valOfNat (if z.i = 0 then f0 z.x else (s z.x).r (z.i - 1))) :=
       congr
         (ite (eqNat gI (constNat 0)) gF0' (getArrD (liftFin gRArr) (subNat gI (constNat 1))))
         (fun z => by
           by_cases h0 : z.i = 0
           · simp [h0]
           · rw [if_neg (by simp [h0]), if_neg h0]
             exact list_getD_valOfFinVec
               (fun k : Fin (m z.x) => valOfNat ((s z.x).r k.1)) _root_.id (by have := z.hi; omega))
     let gBase := addNat gBase0 (mulNat (constNat 4) gI)
     let gDecSig := addNat (liftFin gN5_3m) (constNat 1)
     congr
       (arr4
         (mkSlpGate gPrevZ gPrevR (constBool false) (constBool true) (constBool false) (constBool true))
         (mkSlpGate gD gBase (constBool false) (constBool true) (constBool true) (constBool true))
         (mkSlpGate gDecSig (addNat gBase (constNat 1))
           (constBool false) (constBool false) (constBool false) (constBool true))
         (mkSlpGate gR (addNat gBase (constNat 2))
           (constBool false) (constBool true) (constBool true) (constBool false)))
       (fun z => by
         simp only [Micro.SLP.decGates, Micro.SLP.gAndN, Micro.SLP.gOr, Micro.SLP.gAnd,
           Micro.SLP.gXor, List.map_cons, List.map_nil, slpGateVal]
         by_cases h0 : z.i = 0 <;> simp [h0]))
  -- Block 6: incB (n + 8 + 7 * m) s.p n k2
  let gN8_7m := addNat gN8_3m (mulNat (constNat 4) gM)
  let gInc := flatMapArr k2
    (fun x i => (Micro.SLP.incGates (n x + 3 + 2 + 3 * m x + 3 + 4 * m x)
      (s x).p (n x) i.1).map slpGateVal)
    gK2 hK2
    (let gI := finIdx
     let gP := getFinVec (liftFin gPArr) gI (fun z => z.hi)
     let gC := iteNat (eqNat gI (constNat 0)) (liftFin gN)
       (addNat (addNat (liftFin gN8_7m) (mulNat (constNat 2) (subNat gI (constNat 1)))) (constNat 1))
     congr
       (arr2
         (mkSlpGate gP gC (constBool false) (constBool true) (constBool true) (constBool false))
         (mkSlpGate gP gC (constBool false) (constBool false) (constBool false) (constBool true)))
       (fun z => by
         simp only [Micro.SLP.incGates, Micro.SLP.gXor, Micro.SLP.gAnd, List.map_cons,
           List.map_nil, slpGateVal]
         by_cases h0 : z.i = 0 <;> simp [h0]))
  -- Block 7: muxB (n + 8 + 7 * m + 2 * k2) (s.m 0) t s.sg
  let gN8_7m_2k := addNat gN8_7m (mulNat (constNat 2) gK2)
  let gMux := arr3
    (mkSlpGate gT gSg (constBool false) (constBool true) (constBool true) (constBool false))
    (mkSlpGate gm0 gN8_7m_2k (constBool false) (constBool false) (constBool false) (constBool true))
    (mkSlpGate gSg (addNat gN8_7m_2k (constNat 1))
      (constBool false) (constBool true) (constBool true) (constBool false))
  -- Block 8: outB (n + 11 + 7 * m + 2 * k2) (n + 5 + 3 * m) s.p s.ob k2
  let gN11_7m_2k := addNat gN8_7m_2k (constNat 3)
  let gOut := flatMapArr k2
    (fun x i => (Micro.SLP.outGates (n x + 3 + 2 + 3 * m x + 3 + 4 * m x + 2 * k2 x + 3)
      (n x + 3 + 2 + 3 * m x) (s x).p (s x).ob i.1).map slpGateVal)
    gK2 hK2
    (let gI := finIdx
     let gP := getFinVec (liftFin gPArr) gI (fun z => z.hi)
     let gOb := getFinVec (liftFin gObArr) gI (fun z => z.hi)
     let gHit := liftFin gN5_3m
     let gBase := addNat (liftFin gN11_7m_2k) (mulNat (constNat 2) gI)
     congr
       (arr2
         (mkSlpGate gHit gP (constBool false) (constBool false) (constBool false) (constBool true))
         (mkSlpGate gOb gBase (constBool false) (constBool true) (constBool true) (constBool false)))
       (fun _ => rfl))
  -- Block 9: osB (n + 11 + 7 * m + 4 * k2) (n + 5 + 3 * m) s.sg s.os
  let gN11_7m_4k := addNat gN11_7m_2k (mulNat (constNat 2) gK2)
  let gOsB := arr2
    (mkSlpGate gN5_3m gSg (constBool false) (constBool false) (constBool false) (constBool true))
    (mkSlpGate gOs gN11_7m_4k (constBool false) (constBool true) (constBool true) (constBool false))
  let gAllGates : Gen Γ (fun x =>
      valOfList slpGateVal (Micro.SLP.stepG 7 (k2 x) (m x) (f0 x) (n x) (s x) (t x))) :=
    congr
      (appendArr gMode (appendArr gFlag1 (appendArr gNlt (appendArr gFlag2
        (appendArr gDec (appendArr gInc (appendArr gMux (appendArr gOut gOsB))))))))
      (fun x => by
        have hrgM : List.range (m x) = (List.finRange (m x)).map Fin.val := by
          apply List.ext_getElem <;> simp
        have hrgK : List.range (k2 x) = (List.finRange (k2 x)).map Fin.val := by
          apply List.ext_getElem <;> simp
        simp only [Micro.SLP.stepG, Micro.SLP.modeB, Micro.SLP.flag1B, Micro.SLP.nltB,
          Micro.SLP.flag2B, Micro.SLP.decB, Micro.SLP.incB, Micro.SLP.muxB, Micro.SLP.outB,
          Micro.SLP.osB, valOfList, List.map_append, List.map_flatMap,
          List.map_cons, List.map_nil, hrgM, hrgK, List.flatMap_map]
        rfl)
  -- Next state `stepS 7 k2 m n s`
  let gmNext : Gen Γ (fun x =>
      valOfFinVec (fun i : Fin 9 => valOfNat ((Micro.SLP.stepS 7 (k2 x) (m x) (n x) (s x)).m i.1))
        _root_.id) :=
    let g1 := arr5 gN
      (getFinVec gMArr (constNat 0) (fun _ => by decide))
      (getFinVec gMArr (constNat 1) (fun _ => by decide))
      (getFinVec gMArr (constNat 2) (fun _ => by decide))
      (getFinVec gMArr (constNat 3) (fun _ => by decide))
    let g2 := arr4
      (getFinVec gMArr (constNat 4) (fun _ => by decide))
      (getFinVec gMArr (constNat 5) (fun _ => by decide))
      (getFinVec gMArr (constNat 6) (fun _ => by decide))
      (addNat gN (constNat 2))
    congr (appendArr g1 g2) (fun x => by
      simp [Micro.SLP.stepS, valOfFinVec, valOfList, List.ofFn_succ])
  let gpNext := tabulate k2
    (fun x i => valOfNat ((Micro.SLP.stepS 7 (k2 x) (m x) (n x) (s x)).p i.1))
    gK2 hK2
    (congr (addNat (liftFin gN8_7m) (mulNat (constNat 2) finIdx)) (fun _ => rfl))
  let gsgNext : Gen Γ (fun x => valOfNat (Micro.SLP.stepS 7 (k2 x) (m x) (n x) (s x)).sg) :=
    congr (addNat gN8_7m_2k (constNat 2)) (fun _ => rfl)
  let grNext := tabulate m
    (fun x i => valOfNat ((Micro.SLP.stepS 7 (k2 x) (m x) (n x) (s x)).r i.1))
    gM hM
    (congr (addNat (addNat (liftFin gN8_3m) (mulNat (constNat 4) finIdx)) (constNat 3))
      (fun _ => rfl))
  let gfdNext : Gen Γ (fun x => valOfNat (Micro.SLP.stepS 7 (k2 x) (m x) (n x) (s x)).fd) :=
    congr (addNat gN5_3m (constNat 2)) (fun _ => rfl)
  let gobNext := tabulate k2
    (fun x i => valOfNat ((Micro.SLP.stepS 7 (k2 x) (m x) (n x) (s x)).ob i.1))
    gK2 hK2
    (congr (addNat (addNat (liftFin gN11_7m_2k) (mulNat (constNat 2) finIdx)) (constNat 1))
      (fun _ => rfl))
  let gosNext : Gen Γ (fun x => valOfNat (Micro.SLP.stepS 7 (k2 x) (m x) (n x) (s x)).os) :=
    congr (addNat gN11_7m_4k (constNat 1)) (fun _ => rfl)
  let gNextS : Gen Γ (fun x => ssVal7 (k2 x) (m x) (Micro.SLP.stepS 7 (k2 x) (m x) (n x) (s x))) :=
    congr (pushArr (pushArr (arr5 gmNext gpNext gsgNext grNext gfdNext) gobNext) gosNext)
      (fun x => by
        simp [ssVal7, valOfFinVec, valOfList, List.map_ofFn])
  pair gAllGates gNextS

/-- Emit `(valOfList slpGateVal (decGatesB 7 bexp m K), ssVal7 (k2 bexp) m (decLookB 7 bexp m K).2)`. -/
def emitDec7Pair {Γ : GenCtx} {bexp m K : Γ.X → ℕ}
    (gBexp : Gen Γ (fun x => valOfNat (bexp x)))
    (gM : Gen Γ (fun x => valOfNat (m x)))
    (gK : Gen Γ (fun x => valOfNat (K x)))
    (hBexp : Small Γ bexp) (hM : Small Γ m) (hK : Small Γ K) :
    Gen Γ (fun x =>
      valOfPair
        (valOfList slpGateVal (Micro.decGatesB 7 (bexp x) (m x) (K x)))
        (ssVal7 (Prog.k2 (bexp x)) (m x) (Micro.decLookB 7 (bexp x) (m x) (K x)).2)) :=
  let k2 : Γ.X → ℕ := fun x => Prog.k2 (bexp x)
  have hK2 : Small Γ k2 :=
    Small.add (Small.of_le_mul 2 hBexp (fun _ => le_rfl)) (Small.const 1)
  let gK2 : Gen Γ (fun x => valOfNat (k2 x)) :=
    congr (addNat (mulNat (constNat 2) gBexp) (constNat 1)) (fun _ => rfl)
  let s₀ : Γ.X → Micro.SLP.SS := fun x =>
    Micro.SLP.initSS (K x + m x) (K x + m x + 1) (fun j => K x + j)
  let st : Γ.X → ℕ → List Micro.SLP.G × Micro.SLP.SS := fun x t =>
    Micro.SLP.scanB 7 (k2 x) (m x) (K x + m x) _root_.id (K x + m x + 2) (s₀ x) t
  let s : Γ.X → ℕ → Val := fun x t =>
    valOfPair (valOfList slpGateVal (st x t).1) (ssVal7 (k2 x) (m x) (st x t).2)
  have hs₀Lt : ∀ x, Micro.SLP.SSLt 7 (k2 x) (m x) (s₀ x) (K x + m x + 2) := fun x => by
    refine ⟨fun i _ => ?_, fun _ _ => by simp [s₀, Micro.SLP.initSS],
      by simp [s₀, Micro.SLP.initSS],
      fun i hi => by simp [s₀, Micro.SLP.initSS]; omega,
      by simp [s₀, Micro.SLP.initSS],
      fun _ _ => by simp [s₀, Micro.SLP.initSS],
      by simp [s₀, Micro.SLP.initSS]⟩
    simp only [s₀, Micro.SLP.initSS]; split_ifs <;> omega
  have hStateSmall : ∃ k, ∀ x t, t ≤ K x → (s x t).bitLen ≤ polyBd k (Γ.size x) := by
    let B : Γ.X → ℕ := fun x => K x + m x + 2 + Micro.SLP.stepLen (k2 x) (m x) * K x
    have hStepL : Small Γ (fun x => Micro.SLP.stepLen (k2 x) (m x)) :=
      Small.add (Small.add (Small.const 13) (Small.of_le_mul 7 hM (fun _ => le_rfl)))
        (Small.of_le_mul 4 hK2 (fun _ => le_rfl))
    have hB : Small Γ B :=
      Small.add (Small.add (Small.add hK hM) (Small.const 2)) (Small.mul hStepL hK)
    have hBsz : Small Γ (fun x => (B x).size) := Small.natSize hB
    have hTot : Small Γ (fun x =>
        1 + (Micro.SLP.stepLen (k2 x) (m x) * K x) * (1 + (2 * (B x).size + 25)) +
        ((12 + 2 * k2 x + m x) * ((B x).size + 3) + 20) + 3) :=
      Small.add
        (Small.add
          (Small.add (Small.const 1)
            (Small.mul (Small.mul hStepL hK)
              (Small.add (Small.const 1) (Small.add (Small.of_le_mul 2 hBsz (fun _ => le_rfl)) (Small.const 25)))))
          (Small.add
            (Small.mul
              (Small.add (Small.add (Small.const 12) (Small.of_le_mul 2 hK2 (fun _ => le_rfl))) hM)
              (Small.add hBsz (Small.const 3)))
            (Small.const 20)))
        (Small.const 3)
    rcases hTot with ⟨k, hk⟩
    refine ⟨k, fun x t ht => ?_⟩
    have hbd := scanB_iter_bound 7 (k2 x) (m x) (K x + m x) (K x + m x + 2) (s₀ x)
      (hs₀Lt x) (by omega) t
    have hleB : K x + m x + 2 + Micro.SLP.stepLen (k2 x) (m x) * t ≤ B x := by
      dsimp only [B]; exact Nat.add_le_add_left (Nat.mul_le_mul_left _ ht) _
    have hlist : (valOfList slpGateVal (st x t).1).bitLen ≤
        1 + (Micro.SLP.stepLen (k2 x) (m x) * K x) * (1 + (2 * (B x).size + 25)) := by
      have h1 := bitLen_valOfList_le (enc := slpGateVal) (xs := (st x t).1)
        (B := 2 * (B x).size + 25) (fun g hg => by
          have ⟨ha, hb⟩ := hbd.2.2 g hg
          exact bitLen_slpGateVal_le (B x) g (lt_of_lt_of_le ha hleB) (lt_of_lt_of_le hb hleB))
      have hlen : (st x t).1.length ≤ Micro.SLP.stepLen (k2 x) (m x) * K x := by
        rw [hbd.1]; exact Nat.mul_le_mul_left _ ht
      exact le_trans h1 (Nat.add_le_add_left (Nat.mul_le_mul_right _ hlen) 1)
    have hss : (ssVal7 (k2 x) (m x) (st x t).2).bitLen ≤
        (12 + 2 * k2 x + m x) * ((B x).size + 3) + 20 := by
      apply bitLen_ssVal7_le
      obtain ⟨hm, hp, hsg, hr, hfd, hob, hos⟩ := hbd.2.1
      exact ⟨fun i hi => lt_of_lt_of_le (hm i hi) hleB,
        fun i hi => lt_of_lt_of_le (hp i hi) hleB,
        lt_of_lt_of_le hsg hleB,
        fun i hi => lt_of_lt_of_le (hr i hi) hleB,
        lt_of_lt_of_le hfd hleB,
        fun i hi => lt_of_lt_of_le (hob i hi) hleB,
        lt_of_lt_of_le hos hleB⟩
    have hhk : 1 + (Micro.SLP.stepLen (k2 x) (m x) * K x) * (1 + (2 * (B x).size + 25)) +
        ((12 + 2 * k2 x + m x) * ((B x).size + 3) + 20) + 3 ≤ polyBd k (Γ.size x) := hk x
    dsimp only [s]
    rw [bitLen_valOfPair]
    omega
  let gF0 := addNat gK gM
  let gT1 := addNat gF0 (constNat 1)
  let gInitM : Gen Γ (fun x => valOfFinVec (fun i : Fin 9 => valOfNat ((s₀ x).m i.1)) _root_.id) :=
    congr (appendArr (arr5 gT1 gF0 gF0 gF0 gF0) (arr4 gF0 gF0 gF0 gF0)) (fun x => by
      simp [s₀, Micro.SLP.initSS, valOfFinVec, valOfList, List.ofFn_succ])
  let gInitP := tabulate k2 (fun x i => valOfNat ((s₀ x).p i.1)) gK2 hK2 (liftFin gF0)
  let gInitR := tabulate m (fun x i => valOfNat ((s₀ x).r i.1)) gM hM (addNat (liftFin gK) finIdx)
  let gInitS : Gen Γ (fun x => ssVal7 (k2 x) (m x) (s₀ x)) :=
    congr (pushArr (pushArr (arr5 gInitM gInitP gF0 gInitR gF0) gInitP) gF0) (fun x => by
      simp [ssVal7, s₀, Micro.SLP.initSS, valOfFinVec, valOfList, List.map_ofFn,
        Function.comp_def])
  let gInit : Gen Γ (fun x => s x 0) :=
    congr (pair emptyArr gInitS) (fun x => by simp [s, st, Micro.SLP.scanB, Micro.SLP.iterB, valOfList])
  let stepCtx := scanStepCtx Γ K s hK hStateSmall
  have hK2' : Small stepCtx (fun z => k2 z.x) := by
    rcases hK2 with ⟨k, hk⟩; exact ⟨k, fun z => hk z.x⟩
  have hM' : Small stepCtx (fun z => m z.x) := by
    rcases hM with ⟨k, hk⟩; exact ⟨k, fun z => hk z.x⟩
  let gK2' := liftScan gK2
  let gM' := liftScan gM
  let gF0' := liftScan gF0
  let gStepLen : Gen stepCtx (fun z => valOfNat (Micro.SLP.stepLen (k2 z.x) (m z.x))) :=
    congr (addNat (addNat (constNat 13) (mulNat (constNat 7) gM')) (mulNat (constNat 4) gK2'))
      (fun _ => rfl)
  let gCurN : Gen stepCtx (fun z => valOfNat (K z.x + m z.x + 2 + (st z.x z.i).1.length)) :=
    congr (addNat (addNat gF0' (constNat 2)) (mulNat gStepLen scanIdx)) (fun z => by
      simp [st, Micro.SLP.length_scanB])
  let gStepRes := emitDecStep7 gK2' gM' gF0' gCurN scanIdx
    (snd (Γ := stepCtx) (f₁ := fun z => valOfList slpGateVal (st z.x z.i).1)
      (f₂ := fun z => ssVal7 (k2 z.x) (m z.x) (st z.x z.i).2) scanState)
    hK2' hM'
  let gStep : Gen stepCtx (fun z => s z.x (z.i + 1)) :=
    congr
      (pair
        (appendArr
          (fst (Γ := stepCtx) (f₁ := fun z => valOfList slpGateVal (st z.x z.i).1)
            (f₂ := fun z => ssVal7 (k2 z.x) (m z.x) (st z.x z.i).2) scanState)
          (fst gStepRes))
        (snd gStepRes))
      (fun z => by
        simp only [s, st, Micro.SLP.scanB, Micro.SLP.iterB, Micro.SLP.scanStep, valOfList,
          List.map_append]
        rfl)
  let gScan := scan K s gK hK gInit hStateSmall gStep
  let gPrefix := arr2
    (mkSlpGate (constNat 0) (constNat 0)
      (constBool false) (constBool false) (constBool false) (constBool false))
    (mkSlpGate (constNat 0) (constNat 0)
      (constBool true) (constBool false) (constBool false) (constBool false))
  congr (pair (appendArr gPrefix (fst gScan)) (snd gScan)) (fun x => by
    have hlook : Micro.decLookB 7 (bexp x) (m x) (K x) = st x (K x) := by
      apply Prod.ext <;>
        (simp [Micro.decLookB, Micro.SLP.lookB, Micro.SLP.shB, Micro.SLP.iterB, st, s₀, k2]; rfl)
    simp only [Micro.decGatesB, hlook, valOfList, valOfPair, List.map_append, List.map_cons,
      List.map_nil]
    rfl)

/-- Emit `gateListValOf (w x) (Micro.decP7 (bexp x) (m x) (K x)).fwd`. -/
def emitDecP7Fwd {Γ : GenCtx} {bexp m K : Γ.X → ℕ}
    {w : ∀ x, BW (Fin (K x + m x)) (Micro.nD (bexp x) (m x) (K x)) (Micro.DecO (bexp x)) → ℕ}
    (gBexp : Gen Γ (fun x => valOfNat (bexp x)))
    (gM : Gen Γ (fun x => valOfNat (m x)))
    (gK : Gen Γ (fun x => valOfNat (K x)))
    (hBexp : Small Γ bexp)
    (gWIn : Gen Γ (fun x =>
      valOfFinVec (fun i : Fin (K x + m x) => valOfNat (w x (.inl i))) _root_.id))
    (gWWork : Gen Γ (fun x =>
      valOfFinVec (fun j : Fin (Micro.nD (bexp x) (m x) (K x)) =>
        valOfNat (w x (.inr (.inl j)))) _root_.id)) :
    Gen Γ (fun x => gateListValOf (w x) (Micro.decP7 (bexp x) (m x) (K x)).fwd) :=
  have hKm : Small Γ (fun x => K x + m x) :=
    Small.mono (Small.length_of_arr gWIn.small) (fun x => by simp)
  have hK : Small Γ K := Small.mono hKm (fun x => by omega)
  have hM : Small Γ m := Small.mono hKm (fun x => by omega)
  let gPair := emitDec7Pair gBexp gM gK hBexp hM hK
  let w' : ∀ x, BW (Fin (K x + m x)) (Micro.decGatesB 7 (bexp x) (m x) (K x)).length
      (Micro.DecO (bexp x)) → ℕ :=
    fun x => w x ∘ castBW (Micro.length_decGatesB 7 (bexp x) (m x) (K x))
  let gWIn' : Gen Γ (fun x =>
      valOfFinVec (fun i : Fin (K x + m x) => valOfNat (w' x (.inl i))) _root_.id) :=
    congr gWIn (fun _ => rfl)
  let gWWork' : Gen Γ (fun x =>
      valOfFinVec (fun j : Fin (Micro.decGatesB 7 (bexp x) (m x) (K x)).length =>
        valOfNat (w' x (.inr (.inl j)))) _root_.id) :=
    congr gWWork (fun x => by
      have hlen := Micro.length_decGatesB 7 (bexp x) (m x) (K x)
      simp only [valOfFinVec, valOfList]
      congr 1
      apply List.ext_getElem
      · simp [hlen.symm]
      · intro i hi₁ hi₂
        simp only [List.getElem_map, List.getElem_ofFn, w', Function.comp_apply, castBW,
          finCongr_apply, Fin.cast_mk, id_eq])
  congr (emitSLPFwd (out := fun x => Micro.decOutIdxB 7 (bexp x) (m x) (K x))
      (hout := fun x => Micro.decOutIdxB_lt 7 (bexp x) (m x) (K x))
      (addNat gK gM) gWIn' gWWork' (fst gPair)) (fun x => by
    exact (gateListValOf_castN_fwd (Micro.length_decGatesB 7 (bexp x) (m x) (K x)) _ (w x)).symm)

/-- Emit `gateListValOf (w x) ((Micro.decP7 (bexp x) (m x) (K x)).compileOf (decOuts (bexp x)))`. -/
def emitDecP7CompileOf {Γ : GenCtx} {bexp m K : Γ.X → ℕ}
    {w : ∀ x, BW (Fin (K x + m x)) (Micro.nD (bexp x) (m x) (K x)) (Micro.DecO (bexp x)) → ℕ}
    (gBexp : Gen Γ (fun x => valOfNat (bexp x)))
    (gM : Gen Γ (fun x => valOfNat (m x)))
    (gK : Gen Γ (fun x => valOfNat (K x)))
    (gWIn : Gen Γ (fun x =>
      valOfFinVec (fun i : Fin (K x + m x) => valOfNat (w x (.inl i))) _root_.id))
    (gWWork : Gen Γ (fun x =>
      valOfFinVec (fun j : Fin (Micro.nD (bexp x) (m x) (K x)) =>
        valOfNat (w x (.inr (.inl j)))) _root_.id))
    (gWOut : Gen Γ (fun x =>
      valOfFinVec (fun k : Fin (decOuts (bexp x)).length =>
        valOfNat (w x (.inr (.inr ((decOuts (bexp x))[k.1]'k.2))))) _root_.id)) :
    Gen Γ (fun x => gateListValOf (w x)
      ((Micro.decP7 (bexp x) (m x) (K x)).compileOf (decOuts (bexp x)))) :=
  have hBexp : Small Γ bexp :=
    Small.mono (Small.length_of_arr gWOut.small) (fun x => by
      simp [length_decOuts]; omega)
  have hKm : Small Γ (fun x => K x + m x) :=
    Small.mono (Small.length_of_arr gWIn.small) (fun x => by simp)
  have hK : Small Γ K := Small.mono hKm (fun x => by omega)
  have hM : Small Γ m := Small.mono hKm (fun x => by omega)
  let gPair := emitDec7Pair gBexp gM gK hBexp hM hK
  let gSS : Gen Γ (fun x => Val.arr [
      valOfFinVec (fun i : Fin 9 => valOfNat ((Micro.decLookB 7 (bexp x) (m x) (K x)).2.m i.1)) _root_.id,
      valOfFinVec (fun i : Fin (Prog.k2 (bexp x)) =>
        valOfNat ((Micro.decLookB 7 (bexp x) (m x) (K x)).2.p i.1)) _root_.id,
      valOfNat (Micro.decLookB 7 (bexp x) (m x) (K x)).2.sg,
      valOfFinVec (fun i : Fin (m x) =>
        valOfNat ((Micro.decLookB 7 (bexp x) (m x) (K x)).2.r i.1)) _root_.id,
      valOfNat (Micro.decLookB 7 (bexp x) (m x) (K x)).2.fd,
      valOfFinVec (fun i : Fin (Prog.k2 (bexp x)) =>
        valOfNat ((Micro.decLookB 7 (bexp x) (m x) (K x)).2.ob i.1)) _root_.id,
      valOfNat (Micro.decLookB 7 (bexp x) (m x) (K x)).2.os]) :=
    congr (snd gPair) (fun _ => rfl)
  let gFd : Gen Γ (fun x => valOfNat (Micro.decLookB 7 (bexp x) (m x) (K x)).2.fd) :=
    congr (getArrD gSS (constNat 4)) (fun _ => rfl)
  let gOb : Gen Γ (fun x =>
      valOfFinVec (fun i : Fin (Prog.k2 (bexp x)) =>
        valOfNat ((Micro.decLookB 7 (bexp x) (m x) (K x)).2.ob i.1)) _root_.id) :=
    congr (getArrD gSS (constNat 5)) (fun _ => rfl)
  let gOs : Gen Γ (fun x => valOfNat (Micro.decLookB 7 (bexp x) (m x) (K x)).2.os) :=
    congr (getArrD gSS (constNat 6)) (fun _ => rfl)
  let gOutSig : Gen Γ (fun x =>
      valOfFinVec (fun k : Fin (decOuts (bexp x)).length =>
        valOfNat (Micro.decOutIdxB 7 (bexp x) (m x) (K x) ((decOuts (bexp x))[k.1]'k.2))) _root_.id) :=
    congr (appendArr (appendArr (arr1 gFd) gOb) (arr1 gOs)) (fun x => by
      have hmap_out :
          (decOuts (bexp x)).map (fun o => valOfNat (Micro.decOutIdxB 7 (bexp x) (m x) (K x) o)) =
          [valOfNat (Micro.decLookB 7 (bexp x) (m x) (K x)).2.fd] ++
          (List.ofFn (fun i : Fin (Prog.k2 (bexp x)) =>
            valOfNat ((Micro.decLookB 7 (bexp x) (m x) (K x)).2.ob i.1))) ++
          [valOfNat (Micro.decLookB 7 (bexp x) (m x) (K x)).2.os] := by
        simp only [decOuts, List.map_append, List.map_cons, List.map_nil, List.map_map,
          Micro.decOutIdxB, List.ofFn_eq_map, Function.comp_def]
      have hofFn :
          (List.ofFn (fun k : Fin (decOuts (bexp x)).length =>
            valOfNat (Micro.decOutIdxB 7 (bexp x) (m x) (K x) ((decOuts (bexp x))[k.1]'k.2)))) =
          (decOuts (bexp x)).map (fun o => valOfNat (Micro.decOutIdxB 7 (bexp x) (m x) (K x) o)) := by
        apply List.ext_getElem <;> simp
      simp only [valOfFinVec, valOfList, List.map_ofFn, Function.comp_def, id_eq]
      rw [hofFn, hmap_out])
  let w' : ∀ x, BW (Fin (K x + m x)) (Micro.decGatesB 7 (bexp x) (m x) (K x)).length
      (Micro.DecO (bexp x)) → ℕ :=
    fun x => w x ∘ castBW (Micro.length_decGatesB 7 (bexp x) (m x) (K x))
  let gWIn' : Gen Γ (fun x =>
      valOfFinVec (fun i : Fin (K x + m x) => valOfNat (w' x (.inl i))) _root_.id) :=
    congr gWIn (fun _ => rfl)
  let gWWork' : Gen Γ (fun x =>
      valOfFinVec (fun j : Fin (Micro.decGatesB 7 (bexp x) (m x) (K x)).length =>
        valOfNat (w' x (.inr (.inl j)))) _root_.id) :=
    congr gWWork (fun x => by
      have hlen := Micro.length_decGatesB 7 (bexp x) (m x) (K x)
      simp only [valOfFinVec, valOfList]
      congr 1
      apply List.ext_getElem
      · simp [hlen.symm]
      · intro i hi₁ hi₂
        simp only [List.getElem_map, List.getElem_ofFn, w', Function.comp_apply, castBW,
          finCongr_apply, Fin.cast_mk, id_eq])
  let gWOut' : Gen Γ (fun x =>
      valOfFinVec (fun k : Fin (decOuts (bexp x)).length =>
        valOfNat (w' x (.inr (.inr ((decOuts (bexp x))[k.1]'k.2))))) _root_.id) :=
    congr gWOut (fun _ => rfl)
  congr
    (emitSLPCompileOf (outs := fun x => decOuts (bexp x))
      (addNat gK gM) gWIn' gWWork' gWOut' gOutSig (fst gPair))
    (fun x => by
      exact (gateListValOf_castN_compileOf
        (Micro.length_decGatesB 7 (bexp x) (m x) (K x)) _ (decOuts (bexp x)) (w x)).symm)

private lemma map_andChain {α β : Type*} (f : α → β) :
    ∀ (prev : α) (ws as : List α),
      (Circ.andChain prev ws as).map (Gate.map f) =
        Circ.andChain (f prev) (ws.map f) (as.map f)
  | _, [], _ => by cases ‹List α› <;> rfl
  | _, _ :: _, [] => rfl
  | prev, w :: ws, a :: as => by
      simp only [Circ.andChain, List.map_cons, Gate.map, map_andChain f a ws as]

private lemma andChain_eq_ofFn {ι : Type*} (prev : ι) (ws as : List ι) (hlen : ws.length = as.length) :
    Circ.andChain prev ws as =
      List.ofFn (fun i : Fin ws.length =>
        Gate.toffoli
          (if _ : i.1 = 0 then prev else as[i.1 - 1]'(by omega))
          (ws[i.1]'i.2)
          (as[i.1]'(by omega))) := by
  induction ws generalizing prev as with
  | nil =>
      cases as with
      | nil => simp [Circ.andChain]
      | cons _ _ => simp at hlen
  | cons w ws ih =>
      cases as with
      | nil => simp at hlen
      | cons a as =>
          simp only [Circ.andChain, List.length_cons] at hlen ⊢
          rw [ih a as (by omega), List.ofFn_succ]
          congr 1
          apply List.ext_getElem
          · simp
          · intro j hj₁ hj₂
            simp only [List.getElem_ofFn, Fin.val_succ]
            cases j with
            | zero => simp
            | succ j' => simp

/-- General `Node.zt` emitter for any list `ts : List (P x)` given wire arrays for `ts`,
output wire `out`, the two extra clean ancillas `(a0, a1)`, and the ladder ancillas. -/
def emitNodeZt {Γ : GenCtx} {P : Γ.X → Type}
    [∀ x, Fintype (P x)] [∀ x, DecidableEq (P x)]
    {ts : ∀ x, List (P x)}
    {w : ∀ x, P x ⊕ (Fin 1 ⊕ Node.ZS (ts x)) → ℕ}
    (gTs : Gen Γ (fun x => valOfList (fun p => valOfNat (w x (.inl p))) (ts x)))
    (gOut : Gen Γ (fun x => valOfNat (w x (Node.ztOut (ts x)))))
    (gA0 : Gen Γ (fun x => valOfNat (w x (.inr (.inr (.inl 0))))))
    (gA1 : Gen Γ (fun x => valOfNat (w x (.inr (.inr (.inl 1))))))
    (gLad : Gen Γ (fun x =>
      valOfFinVec (fun k : Fin (AmpRefl.rest (ts x)).length =>
        valOfNat (w x (.inr (.inr (.inr k))))) _root_.id)) :
    Gen Γ (fun x => gateListValOf (w x) (Node.zt (ts x))) :=
  have hLen : Small Γ (fun x => (ts x).length) :=
    Small.mono (Small.length_of_arr gTs.small) (fun x => by simp)
  let gLen : Gen Γ (fun x => valOfNat (ts x).length) :=
    congr (lenArr gTs) (fun x => by simp)
  let gXTs := tabulate (fun x => (ts x).length)
    (fun x i => gateValOf (w x) (Gate.x (.inl ((ts x)[i.1]'i.2))))
    gLen hLen
    (gateX (congr (getArrD (liftFin gTs) finIdx) (fun z => by
      dsimp only [valOfList]
      rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem z.hi]
      rfl)))
  let gXPart := appendArr (arr2 (gateX gA0) (gateX gA1)) gXTs
  let gTof0 := arr1 (gateTof gA0 gA1
    (getFinVec gLad (constNat 0) (fun x => by simp [AmpRefl.length_rest])))
  let gTofRest := tabulate (fun x => (ts x).length)
    (fun x i => gateValOf (w x)
      (Gate.toffoli
        (.inr (.inr (.inr ⟨i.1, by simp [AmpRefl.length_rest]⟩)))
        (.inl ((ts x)[i.1]'i.2))
        (.inr (.inr (.inr ⟨i.1 + 1, by simp [AmpRefl.length_rest]⟩)))))
    gLen hLen
    (gateTof
      (getFinVec (liftFin gLad) finIdx (fun z => by
        simp [AmpRefl.length_rest]; have := z.hi; omega))
      (congr (getArrD (liftFin gTs) finIdx) (fun z => by
        dsimp only [valOfList]
        rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem z.hi]
        rfl))
      (getFinVec (liftFin gLad) (addNat finIdx (constNat 1)) (fun z => by
        simp [AmpRefl.length_rest]; have := z.hi; omega)))
  let gFwd : Gen Γ (fun x => gateListValOf (w x) (Node.ztF (ts x))) :=
    congr (appendArr gXPart (appendArr gTof0 gTofRest)) (fun x => by
      have hztF : Node.ztF (ts x) =
          ([Gate.x (.inr (.inr (.inl 0))), Gate.x (.inr (.inr (.inl 1)))] ++
            List.ofFn (fun i : Fin (ts x).length => Gate.x (.inl ((ts x)[i.1]'i.2)))) ++
          ([Gate.toffoli (.inr (.inr (.inl 0))) (.inr (.inr (.inl 1)))
              (.inr (.inr (.inr ⟨0, by simp [AmpRefl.length_rest]⟩)))] ++
            List.ofFn (fun i : Fin (ts x).length =>
              Gate.toffoli
                (.inr (.inr (.inr ⟨i.1, by simp [AmpRefl.length_rest]⟩)))
                (.inl ((ts x)[i.1]'i.2))
                (.inr (.inr (.inr ⟨i.1 + 1, by simp [AmpRefl.length_rest]⟩))))) := by
        unfold Node.ztF ReflGadget.fwd
        rw [List.map_append, map_andChain]
        congr 1
        · simp only [AmpRefl.rest, List.map_cons, List.map_map, Function.comp_def, Gate.map,
            Node.ztφ, List.cons_append, List.nil_append]
          congr 2
          apply List.ext_getElem <;> simp
        · set L := (AmpRefl.rest (ts x)).length with hL
          have hL_eq : L = (ts x).length + 1 := AmpRefl.length_rest (ts x)
          have hws : ((AmpRefl.rest (ts x)).map Sum.inl).map (Node.ztφ (ts x)) =
              Sum.inr (Sum.inr (Sum.inl 1)) :: (ts x).map Sum.inl := by
            simp only [AmpRefl.rest, List.map_cons, List.map_map, Function.comp_def, Node.ztφ]
            rfl
          have has : ((List.finRange L).map Sum.inr).map (Node.ztφ (ts x)) =
              List.ofFn (fun k : Fin L =>
                (Sum.inr (Sum.inr (Sum.inr k)) : P x ⊕ (Fin 1 ⊕ Node.ZS (ts x)))) := by
            simp [List.ofFn_eq_map, List.map_map, Function.comp_def, Node.ztφ]
          rw [hws, has]
          have hlen_c : (Sum.inr (Sum.inr (Sum.inl 1)) :: (ts x).map Sum.inl :
              List (P x ⊕ (Fin 1 ⊕ Node.ZS (ts x)))).length =
              (List.ofFn (fun k : Fin L =>
                (Sum.inr (Sum.inr (Sum.inr k)) : P x ⊕ (Fin 1 ⊕ Node.ZS (ts x))))).length := by
            simp [hL_eq]
          rw [andChain_eq_ofFn _ _ _ hlen_c]
          apply List.ext_getElem
          · simp
          · intro i hi₁ hi₂
            simp only [List.getElem_ofFn, List.cons_append, List.nil_append]
            cases i with
            | zero => simp [Node.ztφ]
            | succ j =>
                simp only [List.getElem_cons_succ, List.getElem_ofFn, List.getElem_map,
                  Nat.succ_ne_zero, ↓reduceDIte, Nat.add_sub_cancel]
      rw [hztF]
      simp [gateListValOf, valOfList, List.map_ofFn, Function.comp_def])
  let gLast := getFinVec gLad gLen (fun x => by simp [AmpRefl.length_rest])
  let gMid := arr1 (gateCnot gLast gOut)
  congr (appendArr (appendArr gFwd gMid) (reverseArr gFwd)) (fun x => by
    simp only [Node.zt, ReflGadget.lastAnc, gateListValOf, valOfList, List.map_append,
      List.map_cons, List.map_nil, List.map_reverse, Node.ztφ]
    congr 1; congr 1; congr 1; congr 1
    simp [AmpRefl.length_rest])

end Gen

/-! ## Part 3: Emitting unitary gate lists -/

section UnitaryHelpers

/-- Computable raw coherent colour-test gate list (identical to `Prop21.colQGRaw`). -/
def colQGRawC {ι : Type} {h : ℕ} (cA : Bool → Fin h → Bool) (adj qEn : ι)
    (pG rG : Fin h → ι) (out : ι) (anc : Prop21.ColAnc h → ι) : List (Gate ι) :=
  [Gate.x (anc (.inl 0))] ++
    ((Node.colP h cA).compileOf [0]).map (Gate.map (Prop21.colQPlace cA adj qEn pG rG out anc)) ++
    [Gate.x (anc (.inl 0))]

/-- Computable elementary coherent colour test (literally equal to `Prop21.colQG`). -/
def colQGC {ι : Type} [DecidableEq ι] {h : ℕ} (cA : Bool → Fin h → Bool) (adj qEn : ι)
    (pG rG : Fin h → ι) (out : ι) (anc : Prop21.ColAnc h → ι) : List (Gate ι) :=
  Prop21.legalClass (colQGRawC cA adj qEn pG rG out anc)

theorem colQGC_eq_colQG {ι : Type} [Fintype ι] [DecidableEq ι] {h : ℕ}
    (cA : Bool → Fin h → Bool) (adj qEn : ι)
    (pG rG : Fin h → ι) (out : ι) (anc : Prop21.ColAnc h → ι) :
    colQGC cA adj qEn pG rG out anc = Prop21.colQG cA adj qEn pG rG out anc := by
  unfold colQGC Prop21.colQG colQGRawC Prop21.colQGRaw
  rw [compileOf_finOne_eq_compile]

private lemma list_filter_map_eq_flatMap {α β : Type*} (l : List α) (p : α → Bool) (f : α → β) :
    (l.filter p).map f = l.flatMap (fun a => if p a then [f a] else []) := by
  induction l with
  | nil => rfl
  | cons a l ih =>
      simp only [List.filter_cons, List.flatMap_cons]
      cases p a <;> simp [ih]

private lemma list_ofFn_colQInp {ι : Type} {h : ℕ} (adj qEn : ι) (pG rG : Fin h → ι)
    (anc : Prop21.ColAnc h → ι) :
    List.ofFn (Prop21.colQInp adj qEn pG rG anc) =
      [adj, qEn, anc (.inl 0), anc (.inl 1)] ++ List.ofFn pG ++ List.ofFn rG := by
  apply List.ext_getElem
  · simp [Node.nC]; omega
  · intro i hi₁ hi₂
    simp only [List.length_ofFn, Node.nC] at hi₁
    simp only [List.getElem_ofFn]
    have hinv : ∀ (u : Fin 1 ⊕ ((Fin 1 ⊕ Fin 2) ⊕ (Fin h ⊕ Fin h))),
        (Node.eIC h u).1 = i →
        Prop21.colQInp adj qEn pG rG anc ⟨i, hi₁⟩ =
          (Sum.elim (fun _ : Fin 1 => adj)
            (Sum.elim (Sum.elim (fun _ : Fin 1 => qEn) (fun c : Fin 2 => anc (.inl c)))
              (Sum.elim pG rG))) u := by
      intro u hu
      have hfin : Node.eIC h u = ⟨i, hi₁⟩ := Fin.ext hu
      simp only [Prop21.colQInp, Function.comp_apply, ← hfin, Equiv.symm_apply_apply]
    by_cases h0 : i = 0
    · subst h0
      rw [hinv (.inl 0) (Node.val_eIC_a h)]
      rfl
    · by_cases h1 : i = 1
      · subst h1
        rw [hinv (.inr (.inl (.inl 0))) (Node.val_eIC_en h)]
        rfl
      · by_cases h2 : i = 2
        · subst h2
          rw [hinv (.inr (.inl (.inr 0))) (Node.val_eIC_c h 0)]
          rfl
        · by_cases h3 : i = 3
          · subst h3
            rw [hinv (.inr (.inl (.inr 1))) (Node.val_eIC_c h 1)]
            rfl
          · by_cases hp : i < 4 + h
            · have hk : i - 4 < h := by omega
              rw [hinv (.inr (.inr (.inl ⟨i - 4, hk⟩))) (by
                rw [Node.val_eIC_p]; simp; omega)]
              rw [List.getElem_append_left (by simp; omega),
                List.getElem_append_right (by simp; omega)]
              simp
            · have hk : i - (4 + h) < h := by omega
              rw [hinv (.inr (.inr (.inr ⟨i - (4 + h), hk⟩))) (by
                rw [Node.val_eIC_r]; simp; omega)]
              rw [List.getElem_append_right (by simp; omega)]
              simp only [List.getElem_ofFn, List.length_append, List.length_cons, List.length_nil,
                List.length_ofFn]
              congr 1

private lemma list_product_ofFn {α β : Type*} {m n : ℕ} (f : Fin m → α) (g : Fin n → β) :
    List.product (List.ofFn f) (List.ofFn g) =
      List.ofFn (fun idx : Fin (m * n) =>
        (f (finProdFinEquiv.symm idx).1, g (finProdFinEquiv.symm idx).2)) := by
  have hlen_prod : ∀ (l₁ : List α) (l₂ : List β), (List.product l₁ l₂).length = l₁.length * l₂.length := by
    intro l₁ l₂
    induction l₁ with
    | nil => simp [List.product]
    | cons _ _ ih => simp [List.product, Nat.succ_mul, Nat.add_comm]
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [List.product]
  · apply List.ext_getElem
    · rw [hlen_prod]; simp
    · intro k hk₁ hk₂
      simp only [List.length_ofFn] at hk₂
      simp only [List.getElem_ofFn, finProdFinEquiv_symm_apply]
      have hlen : (List.ofFn f).length = m := List.length_ofFn
      have hlen2 : (List.ofFn g).length = n := List.length_ofFn
      have hprod : ∀ (l₁ : List α) (l₂ : List β) (k : ℕ) (hk : k < l₁.length * l₂.length)
          (hl₂ : 0 < l₂.length),
          (List.product l₁ l₂)[k]'(by rw [hlen_prod]; exact hk) =
            (l₁[k / l₂.length]'(Nat.div_lt_of_lt_mul (by rwa [mul_comm])),
             l₂[k % l₂.length]'(Nat.mod_lt _ hl₂)) := by
        intro l₁ l₂
        induction l₁ with
        | nil => intro k hk _; simp at hk
        | cons a l₁ ih =>
            intro k hk hl₂
            simp only [List.product, List.flatMap_cons]
            by_cases hlt : k < l₂.length
            · rw [List.getElem_append_left (by simp [hlt]), List.getElem_map]
              have hdiv : k / l₂.length = 0 := Nat.div_eq_of_lt hlt
              have hmod : k % l₂.length = k := Nat.mod_eq_of_lt hlt
              simp [hdiv, hmod]
            · rw [List.getElem_append_right (by simp; omega)]
              have hk' : k - l₂.length < l₁.length * l₂.length := by
                simp only [List.length_cons, Nat.add_mul, one_mul] at hk; omega
              have hrec := ih (k - l₂.length) hk' hl₂
              simp only [List.length_map]
              simp only [List.product] at hrec
              rw [hrec]
              have hdiv : k / l₂.length = (k - l₂.length) / l₂.length + 1 := by
                rw [Nat.div_eq_sub_div hl₂ (by omega)]
              have hmod : k % l₂.length = (k - l₂.length) % l₂.length := by
                rw [Nat.mod_eq_sub_mod (by omega)]
              simp [hdiv, hmod]
      rw [hprod (List.ofFn f) (List.ofFn g) k (by simpa [hlen, hlen2] using hk₂) (by simpa using hn)]
      simp only [List.getElem_ofFn, hlen2]
      exact Prod.ext
        (congrArg f (Fin.ext (by simp [Fin.divNat])))
        (congrArg g (Fin.ext (by simp [Fin.modNat])))

private lemma product_allBits_eq_ofFn_eIn (Lr Lin : ℕ) :
    (allBits Lr ×ˢ allBits Lin) = List.ofFn (Prop21.eIn Lr Lin) := by
  rw [allBits_eq_ofFn_bitsEquivFin, allBits_eq_ofFn_bitsEquivFin]
  exact list_product_ofFn (Prop21.bitsEquivFin Lr) (Prop21.bitsEquivFin Lin)

private lemma bitsEquivFin_snoc (k : ℕ) (a : Fin (2 ^ k)) (b : Bool) :
    Fin.snoc (Prop21.bitsEquivFin k a) b =
      Prop21.bitsEquivFin (k + 1) ⟨2 * a.1 + b.toNat, by
        rw [pow_succ]; cases b <;> simp <;> omega⟩ := by
  funext i
  rw [bitsEquivFin_apply]
  refine Fin.lastCases ?_ (fun j => ?_) i
  · simp only [Fin.snoc_last, Fin.val_last, Nat.add_sub_cancel, Nat.sub_self, Nat.testBit_zero]
    have hmod : (2 * a.1 + b.toNat) % 2 = b.toNat := by
      rw [Nat.mul_add_mod]; cases b <;> decide
    rw [hmod]; cases b <;> rfl
  · simp only [Fin.snoc_castSucc, Fin.val_castSucc, bitsEquivFin_apply]
    have hsub : k + 1 - 1 - j.1 = (k - 1 - j.1) + 1 := by omega
    rw [hsub, Nat.testBit_succ]
    have hdiv : (2 * a.1 + b.toNat) / 2 = a.1 := by
      rw [Nat.mul_add_div (by decide : 0 < 2)]
      cases b <;> simp
    rw [hdiv]

private lemma eIn_snoc (Lr Lin : ℕ) (idx : Fin (2 ^ Lr * 2 ^ Lin)) (b : Bool) :
    ((Prop21.eIn Lr Lin idx).1, Fin.snoc (Prop21.eIn Lr Lin idx).2 b) =
      Prop21.eIn Lr (Lin + 1) ⟨2 * idx.1 + b.toNat, by
        have h1 : 2 ^ Lr * 2 ^ (Lin + 1) = 2 * (2 ^ Lr * 2 ^ Lin) := by rw [pow_succ]; ring
        rw [h1]; cases b <;> (simp only [Bool.toNat_true, Bool.toNat_false]; omega)⟩ := by
  rw [eIn_eq_div_mod, eIn_eq_div_mod]
  have hpow : 2 ^ (Lin + 1) = 2 * 2 ^ Lin := by rw [pow_succ, mul_comm]
  have hbt : b.toNat < 2 := by cases b <;> decide
  have hrem_lt : 2 * (idx.1 % 2 ^ Lin) + b.toNat < 2 ^ (Lin + 1) := by
    have hmod := Nat.mod_lt idx.1 (Nat.two_pow_pos Lin)
    rw [hpow]; omega
  have hsplit : 2 * idx.1 + b.toNat =
      (idx.1 / 2 ^ Lin) * 2 ^ (Lin + 1) + (2 * (idx.1 % 2 ^ Lin) + b.toNat) := by
    have hdm := Nat.div_add_mod idx.1 (2 ^ Lin)
    rw [hpow]; linarith
  apply Prod.ext
  · dsimp only
    congr 1
    apply Fin.ext
    dsimp only
    rw [hsplit, mul_comm (idx.1 / 2 ^ Lin), Nat.mul_add_div (Nat.two_pow_pos (Lin + 1)),
      Nat.div_eq_of_lt hrem_lt, add_zero]
  · dsimp only
    rw [bitsEquivFin_snoc]
    congr 1
    apply Fin.ext
    dsimp only
    rw [hsplit, Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hrem_lt]

private lemma finRange_filter_low (S : ℕ) :
    (List.finRange S).filter (fun i => decide (2 * i.1 + 1 < S)) =
      List.ofFn (fun i : Fin (S / 2) => (⟨i.1, by omega⟩ : Fin S)) := by
  have haux : ∀ m (hm : m ≤ S),
      ((List.finRange S).take m).filter (fun i => decide (2 * i.1 + 1 < S)) =
        List.ofFn (fun i : Fin (min m (S / 2)) => (⟨i.1, by omega⟩ : Fin S)) := by
    intro m
    induction m with
    | zero => intro _; simp
    | succ m ih =>
        intro hm
        have hlt : m < (List.finRange S).length := by simp; omega
        rw [List.take_succ_eq_append_getElem hlt, List.filter_append, ih (by omega)]
        simp only [List.getElem_finRange]
        change List.ofFn _ ++
          List.filter (fun i : Fin S => decide (2 * i.1 + 1 < S)) [⟨m, Nat.lt_of_succ_le hm⟩] = _
        rw [List.filter_cons, List.filter_nil]
        by_cases hcond : 2 * m + 1 < S
        · have hmin1 : min m (S / 2) = m := min_eq_left (by omega)
          have hmin2 : min (m + 1) (S / 2) = m + 1 := min_eq_left (by omega)
          simp only [hcond, decide_true, ↓reduceIte]
          apply List.ext_getElem
          · simp [hmin1, hmin2]
          · intro k hk₁ hk₂
            simp only [List.length_append, List.length_ofFn, List.length_singleton, hmin1] at hk₁
            rw [List.getElem_ofFn]
            by_cases hk : k < m
            · rw [List.getElem_append_left (by simp [hmin1, hk]), List.getElem_ofFn]
            · have hke : k = m := by omega
              subst hke
              rw [List.getElem_append_right (by simp [hmin1])]
              simp [hmin1]
        · have hmin : min (m + 1) (S / 2) = min m (S / 2) := by omega
          simp only [hcond, decide_false, Bool.false_eq_true, ↓reduceIte, List.append_nil]
          apply List.ext_getElem
          · simp [hmin]
          · intro k hk₁ hk₂; simp
  simpa [List.take_of_length_le, min_eq_right (Nat.div_le_self S 2)] using haux S le_rfl

private lemma eAddrGE_symm_inl {l H : ℕ} (hl : 4095 ≤ l) (hH : H ≤ Depth.kk l)
    (i : Fin (Prop21.gExp l (Depth.kk l - H))) :
    (Prop21.eAddrGE hl hH).symm (.inl i) =
      (Prop21.eAddrFin l H).symm ⟨i.1, by
        have h := Prop21.gExp_add_two_aExp_eq_addrExp hl hH; omega⟩ := by
  simp only [Prop21.eAddrGE, Prop21.eAddrSplit, Equiv.symm_trans_apply, Equiv.sumCongr_symm,
    Equiv.sumCongr_apply, Sum.map_inl, Equiv.symm_symm, Equiv.refl_symm, Equiv.refl_apply,
    finCongr_symm]
  congr 1

private lemma eAddrGE_symm_inr {l H : ℕ} (hl : 4095 ≤ l) (hH : H ≤ Depth.kk l)
    (i : Fin (2 * Prop21.aExp l (Depth.kk l - H))) :
    (Prop21.eAddrGE hl hH).symm (.inr i) =
      (Prop21.eAddrFin l H).symm ⟨Prop21.gExp l (Depth.kk l - H) + i.1, by
        have h := Prop21.gExp_add_two_aExp_eq_addrExp hl hH; omega⟩ := by
  simp only [Prop21.eAddrGE, Prop21.eAddrSplit, Equiv.symm_trans_apply, Equiv.sumCongr_symm,
    Equiv.sumCongr_apply, Sum.map_inr, Equiv.symm_symm, Equiv.refl_symm,
    finCongr_symm, Equiv.apply_symm_apply]
  congr 1

private lemma encEnt_bitsEquivFin (l j : ℕ) (idx : Fin (2 ^ (2 * Prop21.aExp l j))) :
    Prop21.encEnt l j (Prop21.bitsEquivFin (2 * Prop21.aExp l j) idx) =
      finProdFinEquiv.symm
        (finCongr (by rw [Prop21.qSz, ← pow_add, ← two_mul]) idx) := by
  let a := Prop21.aExp l j
  have hpow : 2 ^ (2 * a) = 2 ^ a * 2 ^ a := by rw [two_mul, pow_add]
  have h1 : idx.1 / 2 ^ a < 2 ^ a :=
    Nat.div_lt_of_lt_mul (by rw [← hpow]; exact idx.2)
  have h2 : idx.1 % 2 ^ a < 2 ^ a := Nat.mod_lt _ (Nat.two_pow_pos a)
  have hsplit : Prop21.bitsEquivFin (2 * a) idx =
      (Fin.append (Prop21.bitsEquivFin a ⟨idx.1 / 2 ^ a, h1⟩)
        (Prop21.bitsEquivFin a ⟨idx.1 % 2 ^ a, h2⟩)) ∘ finCongr (two_mul a) := by
    funext k
    simp only [Function.comp_apply]
    have happ := congrFun (bitsEquivFin_append a a ⟨idx.1 / 2 ^ a, h1⟩ ⟨idx.1 % 2 ^ a, h2⟩)
      (finCongr (two_mul a) k)
    have hval : (idx.1 / 2 ^ a) * 2 ^ a + idx.1 % 2 ^ a = idx.1 := by
      rw [mul_comm]; exact Nat.div_add_mod idx.1 (2 ^ a)
    rw [← happ]
    simp only [bitsEquivFin_apply, finCongr_apply, Fin.val_cast, hval]
    congr 1; omega
  have hfst : (Prop21.bitsEquivFin a).symm (fun k : Fin a =>
      Prop21.bitsEquivFin (2 * a) idx
        ((finCongr (two_mul a)).symm (finSumFinEquiv (.inl k)))) = ⟨idx.1 / 2 ^ a, h1⟩ := by
    rw [Equiv.symm_apply_eq]
    funext k
    rw [hsplit]
    simp [Fin.append_left]
  have hsnd : (Prop21.bitsEquivFin a).symm (fun k : Fin a =>
      Prop21.bitsEquivFin (2 * a) idx
        ((finCongr (two_mul a)).symm (finSumFinEquiv (.inr k)))) = ⟨idx.1 % 2 ^ a, h2⟩ := by
    rw [Equiv.symm_apply_eq]
    funext k
    rw [hsplit]
    simp only [Function.comp_apply, Equiv.apply_symm_apply, finSumFinEquiv_apply_right,
      Fin.append_right]
  apply Prod.ext
  · change (Prop21.bitsEquivFin a).symm (fun k : Fin a =>
        Prop21.bitsEquivFin (2 * a) idx
          ((finCongr (two_mul a)).symm (finSumFinEquiv (.inl k)))) = _
    rw [hfst]
    apply Fin.ext
    rw [finProdFinEquiv_symm_apply]
    simp only [Fin.divNat, Prop21.qSz, a]
    rfl
  · change (Prop21.bitsEquivFin a).symm (fun k : Fin a =>
        Prop21.bitsEquivFin (2 * a) idx
          ((finCongr (two_mul a)).symm (finSumFinEquiv (.inr k)))) = _
    rw [hsnd]
    apply Fin.ext
    rw [finProdFinEquiv_symm_apply]
    simp only [Fin.modNat, Prop21.qSz, a]
    rfl

private lemma bitsToGE_bitsEquivFin_aux {l H : ℕ} (hl : 4095 ≤ l) (hH : H ≤ Depth.kk l)
    (k : Fin (2 ^ Prop21.addrExp l H)) :
    (Prop21.bitsToGE hl hH (Prop21.bitsEquivFin (Prop21.addrExp l H) k)).1.1 =
      k.1 / (Prop21.qSz l (Depth.kk l - H) * Prop21.qSz l (Depth.kk l - H)) ∧
    (finProdFinEquiv (Prop21.bitsToGE hl hH (Prop21.bitsEquivFin (Prop21.addrExp l H) k)).2).1 =
      k.1 % (Prop21.qSz l (Depth.kk l - H) * Prop21.qSz l (Depth.kk l - H)) := by
  set j := Depth.kk l - H
  set g := Prop21.gExp l j
  set a := Prop21.aExp l j
  have hsum : g + 2 * a = Prop21.addrExp l H := Prop21.gExp_add_two_aExp_eq_addrExp hl hH
  have hQ2 : Prop21.qSz l j * Prop21.qSz l j = 2 ^ (2 * a) := by
    dsimp only [Prop21.qSz, a]; rw [← pow_add, ← two_mul]
  have hk1 : k.1 / 2 ^ (2 * a) < 2 ^ g := by
    apply Nat.div_lt_of_lt_mul
    rw [mul_comm, ← pow_add, hsum]; exact k.2
  have hk2 : k.1 % 2 ^ (2 * a) < 2 ^ (2 * a) := Nat.mod_lt _ (Nat.two_pow_pos _)
  have hsplit : Prop21.bitsEquivFin (Prop21.addrExp l H) k =
      (Fin.append (Prop21.bitsEquivFin g ⟨k.1 / 2 ^ (2 * a), hk1⟩)
        (Prop21.bitsEquivFin (2 * a) ⟨k.1 % 2 ^ (2 * a), hk2⟩)) ∘ finCongr hsum.symm := by
    funext i
    simp only [Function.comp_apply]
    have happ := congrFun
      (bitsEquivFin_append g (2 * a) ⟨k.1 / 2 ^ (2 * a), hk1⟩ ⟨k.1 % 2 ^ (2 * a), hk2⟩)
      (finCongr hsum.symm i)
    have hval : (k.1 / 2 ^ (2 * a)) * 2 ^ (2 * a) + k.1 % 2 ^ (2 * a) = k.1 := by
      rw [mul_comm]; exact Nat.div_add_mod k.1 (2 ^ (2 * a))
    rw [← happ]
    simp only [bitsEquivFin_apply, finCongr_apply, Fin.val_cast, hval]
    congr 1; omega
  have hsymm_inl : ∀ i : Fin g,
      ((Prop21.eAddrFin l H).symm.trans (Prop21.eAddrGE hl hH)).symm (.inl i) =
        finCongr hsum (Fin.castAdd (2 * a) i) := by
    intro i
    simp only [Equiv.symm_trans_apply, Equiv.symm_symm, eAddrGE_symm_inl,
      Equiv.apply_symm_apply]
    rfl
  have hsymm_inr : ∀ i : Fin (2 * a),
      ((Prop21.eAddrFin l H).symm.trans (Prop21.eAddrGE hl hH)).symm (.inr i) =
        finCongr hsum (Fin.natAdd g i) := by
    intro i
    simp only [Equiv.symm_trans_apply, Equiv.symm_symm, eAddrGE_symm_inr,
      Equiv.apply_symm_apply]
    rfl
  have hfst : (Prop21.bitsToGE hl hH (Prop21.bitsEquivFin (Prop21.addrExp l H) k)).1 =
      ⟨k.1 / 2 ^ (2 * a), hk1⟩ := by
    change (Prop21.bitsEquivFin g).symm (fun i : Fin g =>
      Prop21.bitsEquivFin (Prop21.addrExp l H) k
        (((Prop21.eAddrFin l H).symm.trans (Prop21.eAddrGE hl hH)).symm (.inl i))) =
      ⟨k.1 / 2 ^ (2 * a), hk1⟩
    rw [Equiv.symm_apply_eq]
    funext i
    simp only [hsymm_inl, hsplit, Function.comp_apply, finCongr_apply, Fin.cast_cast,
      Fin.cast_eq_self, Fin.append_left]
  have hsnd : (Prop21.bitsToGE hl hH (Prop21.bitsEquivFin (Prop21.addrExp l H) k)).2 =
      Prop21.encEnt l j (Prop21.bitsEquivFin (2 * a) ⟨k.1 % 2 ^ (2 * a), hk2⟩) := by
    change Prop21.encEnt l j (fun i : Fin (2 * a) =>
      Prop21.bitsEquivFin (Prop21.addrExp l H) k
        (((Prop21.eAddrFin l H).symm.trans (Prop21.eAddrGE hl hH)).symm (.inr i))) = _
    congr 1
    funext i
    simp only [hsymm_inr, hsplit, Function.comp_apply, finCongr_apply, Fin.cast_cast,
      Fin.cast_eq_self, Fin.append_right]
  constructor
  · rw [hfst]; simp only [← hQ2, j]
  · rw [hsnd, encEnt_bitsEquivFin, Equiv.apply_symm_apply]
    simp only [finCongr_apply, Fin.val_cast, ← hQ2, j]

private lemma gChildBuild_index_split (Lr LinP K_addr : ℕ)
    (idx : Fin (2 ^ Lr * 2 ^ (LinP + K_addr))) :
    let ry := Prop21.eIn Lr (LinP + K_addr) idx
    (ry.1, (fun i : Fin LinP => ry.2 (Fin.castAdd K_addr i))) =
      Prop21.eIn Lr LinP ⟨idx.1 / 2 ^ K_addr, by
        have h1 : 2 ^ Lr * 2 ^ (LinP + K_addr) = 2 ^ K_addr * (2 ^ Lr * 2 ^ LinP) := by
          rw [pow_add]; ring
        have hidx : idx.1 < 2 ^ K_addr * (2 ^ Lr * 2 ^ LinP) := h1 ▸ idx.2
        exact Nat.div_lt_of_lt_mul hidx⟩ ∧
    (fun i : Fin K_addr => ry.2 (Fin.natAdd LinP i)) =
      Prop21.bitsEquivFin K_addr ⟨idx.1 % 2 ^ K_addr, Nat.mod_lt _ (Nat.two_pow_pos K_addr)⟩ := by
  set P := 2 ^ K_addr
  set L := 2 ^ LinP
  have hPpos : 0 < P := Nat.two_pow_pos K_addr
  have hLpos : 0 < L := Nat.two_pow_pos LinP
  have hLP : 2 ^ (LinP + K_addr) = L * P := by rw [pow_add]
  have hdiv_r : (idx.1 / P) / L = idx.1 / 2 ^ (LinP + K_addr) := by
    rw [Nat.div_div_eq_div_mul, mul_comm P L, ← hLP]
  have hmod_y : idx.1 % 2 ^ (LinP + K_addr) = ((idx.1 / P) % L) * P + idx.1 % P := by
    have h1 := Nat.div_add_mod idx.1 (L * P)
    have h2 := Nat.div_add_mod idx.1 P
    have h3 := Nat.div_add_mod (idx.1 / P) L
    have h4 : idx.1 / (L * P) = (idx.1 / P) / L := by rw [← hLP, hdiv_r]
    have h5 : P * (L * ((idx.1 / P) / L) + (idx.1 / P) % L) + idx.1 % P =
        L * P * (idx.1 / (L * P)) + (((idx.1 / P) % L) * P + idx.1 % P) := by
      rw [h4]; ring
    rw [h3] at h5
    have hrem : idx.1 % (L * P) = ((idx.1 / P) % L) * P + idx.1 % P := by linarith
    simpa [hLP] using hrem
  have happ : Prop21.bitsEquivFin (LinP + K_addr)
      ⟨idx.1 % 2 ^ (LinP + K_addr), Nat.mod_lt _ (Nat.two_pow_pos _)⟩ =
      Fin.append
        (Prop21.bitsEquivFin LinP ⟨(idx.1 / P) % L, Nat.mod_lt _ hLpos⟩)
        (Prop21.bitsEquivFin K_addr ⟨idx.1 % P, Nat.mod_lt _ hPpos⟩) := by
    rw [← bitsEquivFin_append]
    congr 1; apply Fin.ext; exact hmod_y
  dsimp only
  rw [eIn_eq_div_mod, eIn_eq_div_mod]
  constructor
  · apply Prod.ext
    · dsimp only; congr 1; apply Fin.ext; exact hdiv_r.symm
    · funext i
      dsimp only
      rw [happ, Fin.append_left]
  · funext i
    dsimp only
    rw [happ, Fin.append_right]

private lemma polyEvL_eq_flatMap {ι : Type*} [Fintype ι] [DecidableEq ι] {q : ℕ}
    (x : Fin q → ι) : ∀ (m : ℕ) (A : Fin m → Fin q → ι)
    (H : Fin (m + 1) → Fin q → ι) (C : Fin m → Fin (q + q) → ι),
    polyEvL x m A H C =
      (List.finRange m).flatMap fun step =>
        let j : Fin m := ⟨m - 1 - step.1, by omega⟩
        polyMulAddL x (H ⟨j.1 + 1, by omega⟩) (C j) (H ⟨j.1, by omega⟩) (A j)
  | 0, _, _, _ => rfl
  | m + 1, A, H, C => by
      rw [polyEvL, polyEvL_eq_flatMap x m (A ∘ Fin.succ) (H ∘ Fin.succ) (C ∘ Fin.succ)]
      have hfin : List.finRange (m + 1) =
          (List.finRange m).map Fin.castSucc ++ [Fin.last m] := by
        apply List.ext_getElem
        · simp
        · intro i hi₁ hi₂
          simp only [List.length_finRange] at hi₁
          by_cases hlt : i < m
          · rw [List.getElem_append_left (by simp [hlt])]; simp
          · have heq : i = m := by omega
            subst heq
            rw [List.getElem_append_right (by simp)]
            simp only [List.getElem_finRange, List.length_map, List.length_finRange, Nat.sub_self,
              List.getElem_cons_zero]
            apply Fin.ext; rfl
      rw [hfin, List.flatMap_append, List.flatMap_map, List.flatMap_singleton]
      congr 1
      · apply List.flatMap_congr
        intro step _
        have hsub : m + 1 - 1 - step.1 = (m - 1 - step.1) + 1 := by omega
        simp only [Function.comp_apply, Fin.val_castSucc]
        congr 1
        · congr 1; apply Fin.ext; simp only [Fin.val_succ]; omega
        · congr 1; apply Fin.ext; simp only [Fin.val_succ]; omega
        · congr 1; apply Fin.ext; simp only [Fin.val_succ]; omega
        · congr 1; apply Fin.ext; simp only [Fin.val_succ]; omega
      · simp only [Fin.val_last, Nat.add_sub_cancel, Nat.sub_self]
        rfl

private lemma zigC_of_succ {ι : Type*} (hs : List (Gate ι)) :
    ∀ {N : ℕ} (f : Fin (N + 1) → List (Gate ι)),
      Walsh.zigC hs ((List.finRange (N + 1)).map f) =
        f 0 ++ (List.finRange N).flatMap (fun i => hs ++ f i.succ)
  | 0, f => by simp [Walsh.zigC, List.finRange_succ]
  | N + 1, f => by
      have h0 : (List.finRange (N + 2)).map f =
          f 0 :: f 1 :: ((List.finRange N).map (fun i => f i.succ.succ)) := by
        rw [List.finRange_succ, List.finRange_succ]
        simp [List.map_map, Function.comp_def]
      have h1 : (List.finRange (N + 1)).map (fun i => f i.succ) =
          f 1 :: ((List.finRange N).map (fun i => f i.succ.succ)) := by
        rw [List.finRange_succ]
        simp [List.map_map, Function.comp_def]
      rw [h0, Walsh.zigC, ← h1, zigC_of_succ hs (fun i => f i.succ),
        List.finRange_succ, List.flatMap_cons]
      simp [List.append_assoc, List.flatMap_map]

end UnitaryHelpers

namespace Gen

/-! ### Constant-size and linear unitary gadgets -/

/-- Emit `gateListValOf (w x) (Prop21.modeConvG (μ x) (adj x) (en x))`. -/
def emitModeConv {Γ : GenCtx} {ι : Γ.X → Type}
    [∀ x, Fintype (ι x)] [∀ x, DecidableEq (ι x)]
    {w : ∀ x, ι x → ℕ} {μ : ∀ x, Fin 2 → ι x} {adj en : ∀ x, ι x}
    (gMu : Gen Γ (fun x => valOfFinVec (fun i : Fin 2 => valOfNat (w x (μ x i))) _root_.id))
    (gAdj : Gen Γ (fun x => valOfNat (w x (adj x))))
    (gEn : Gen Γ (fun x => valOfNat (w x (en x)))) :
    Gen Γ (fun x => gateListValOf (w x) (Prop21.modeConvG (μ x) (adj x) (en x))) :=
  let gm0 := getFinVec gMu (constNat 0) (fun _ => by decide)
  let gm1 := getFinVec gMu (constNat 1) (fun _ => by decide)
  congr (arr3 (gateCnot gm1 gAdj) (gateCnot gm0 gEn) (gateCnot gm1 gEn)) (fun _ => rfl)

/-- Emit `gateListValOf (w x) (Prop21.preGradeG (adj x) (en x) (g x) (a1 x) (a2 x))`. -/
def emitPreGrade {Γ : GenCtx} {ι : Γ.X → Type}
    [∀ x, Fintype (ι x)] [∀ x, DecidableEq (ι x)]
    {w : ∀ x, ι x → ℕ} {adj en g a1 a2 : ∀ x, ι x}
    (gAdj : Gen Γ (fun x => valOfNat (w x (adj x))))
    (gEn : Gen Γ (fun x => valOfNat (w x (en x))))
    (gG : Gen Γ (fun x => valOfNat (w x (g x))))
    (gA1 : Gen Γ (fun x => valOfNat (w x (a1 x))))
    (gA2 : Gen Γ (fun x => valOfNat (w x (a2 x)))) :
    Gen Γ (fun x => gateListValOf (w x) (Prop21.preGradeG (adj x) (en x) (g x) (a1 x) (a2 x))) :=
  let gPre := arr3 (gateX gAdj) (gateTof gEn gAdj gG) (gateX gAdj)
  let gFwd := arr3 (gateTof gEn gAdj gA1) (gateX gG) (gateTof gA1 gG gA2)
  congr (appendArr (appendArr (appendArr gPre gFwd) (arr1 (gateS gA2))) (reverseArr gFwd))
    (fun _ => rfl)

/-- Emit `gateListValOf (w x) (Prop21.postGradeG (adj x) (en x) (g x) (a1 x) (a2 x))`. -/
def emitPostGrade {Γ : GenCtx} {ι : Γ.X → Type}
    [∀ x, Fintype (ι x)] [∀ x, DecidableEq (ι x)]
    {w : ∀ x, ι x → ℕ} {adj en g a1 a2 : ∀ x, ι x}
    (gAdj : Gen Γ (fun x => valOfNat (w x (adj x))))
    (gEn : Gen Γ (fun x => valOfNat (w x (en x))))
    (gG : Gen Γ (fun x => valOfNat (w x (g x))))
    (gA1 : Gen Γ (fun x => valOfNat (w x (a1 x))))
    (gA2 : Gen Γ (fun x => valOfNat (w x (a2 x)))) :
    Gen Γ (fun x => gateListValOf (w x) (Prop21.postGradeG (adj x) (en x) (g x) (a1 x) (a2 x))) :=
  let gPre := arr1 (gateTof gEn gAdj gG)
  let gFwd := arr4 (gateX gAdj) (gateTof gEn gAdj gA1) (gateX gG) (gateTof gA1 gG gA2)
  congr (appendArr (appendArr (appendArr gPre gFwd) (arr1 (gateSdg gA2))) (reverseArr gFwd))
    (fun _ => rfl)

/-- Emit `gateListValOf (w x) (Prop21.selSignFlagG (en x) (sel x) (flag x) (a0 x) (a1 x) (a2 x))`. -/
def emitSelSignFlag {Γ : GenCtx} {ι : Γ.X → Type}
    [∀ x, Fintype (ι x)] [∀ x, DecidableEq (ι x)]
    {w : ∀ x, ι x → ℕ} {en : ∀ x, ι x} {sel : ∀ x, Fin 4 → ι x} {flag a0 a1 a2 : ∀ x, ι x}
    (gEn : Gen Γ (fun x => valOfNat (w x (en x))))
    (gSel : Gen Γ (fun x => valOfFinVec (fun i : Fin 4 => valOfNat (w x (sel x i))) _root_.id))
    (gFlag : Gen Γ (fun x => valOfNat (w x (flag x))))
    (gA0 : Gen Γ (fun x => valOfNat (w x (a0 x))))
    (gA1 : Gen Γ (fun x => valOfNat (w x (a1 x))))
    (gA2 : Gen Γ (fun x => valOfNat (w x (a2 x)))) :
    Gen Γ (fun x =>
      gateListValOf (w x) (Prop21.selSignFlagG (en x) (sel x) (flag x) (a0 x) (a1 x) (a2 x))) :=
  let gs0 := getFinVec gSel (constNat 0) (fun _ => by decide)
  let gs1 := getFinVec gSel (constNat 1) (fun _ => by decide)
  let gs2 := getFinVec gSel (constNat 2) (fun _ => by decide)
  let gs3 := getFinVec gSel (constNat 3) (fun _ => by decide)
  let gFwd := arr3 (gateTof gs0 gs1 gA0) (gateTof gEn gA0 gA1) (gateTof gs2 gs3 gA2)
  let gMid := arr5 (gateZ gA1) (gateH gA2) (gateCnot gA1 gA2) (gateH gA2) (gateTof gA1 gA2 gFlag)
  congr (appendArr (appendArr gFwd gMid) (reverseArr gFwd)) (fun _ => rfl)

/-- Emit `gateListValOf (w x) (Prop21.chMdG (e_col x) (g x) (chAdj x) (chEn x))`. -/
def emitChMd {Γ : GenCtx} {ι : Γ.X → Type}
    [∀ x, Fintype (ι x)] [∀ x, DecidableEq (ι x)]
    {w : ∀ x, ι x → ℕ} {e_col g chAdj chEn : ∀ x, ι x}
    (gEcol : Gen Γ (fun x => valOfNat (w x (e_col x))))
    (gG : Gen Γ (fun x => valOfNat (w x (g x))))
    (gChAdj : Gen Γ (fun x => valOfNat (w x (chAdj x))))
    (gChEn : Gen Γ (fun x => valOfNat (w x (chEn x)))) :
    Gen Γ (fun x => gateListValOf (w x) (Prop21.chMdG (e_col x) (g x) (chAdj x) (chEn x))) :=
  congr (arr3 (gateCnot gEcol gChEn) (gateX gChAdj) (gateCnot gG gChAdj)) (fun _ => rfl)

/-- Emit `gateListValOf (w x) (Prop21.leafModeBridge (chAdj x) (chEn x) (μ x))`. -/
def emitLeafModeBridge {Γ : GenCtx} {ι : Γ.X → Type}
    [∀ x, Fintype (ι x)] [∀ x, DecidableEq (ι x)]
    {w : ∀ x, ι x → ℕ} {chAdj chEn : ∀ x, ι x} {μ : ∀ x, Fin 2 → ι x}
    (gChAdj : Gen Γ (fun x => valOfNat (w x (chAdj x))))
    (gChEn : Gen Γ (fun x => valOfNat (w x (chEn x))))
    (gMu : Gen Γ (fun x => valOfFinVec (fun i : Fin 2 => valOfNat (w x (μ x i))) _root_.id)) :
    Gen Γ (fun x => gateListValOf (w x) (Prop21.leafModeBridge (chAdj x) (chEn x) (μ x))) :=
  let gm0 := getFinVec gMu (constNat 0) (fun _ => by decide)
  let gm1 := getFinVec gMu (constNat 1) (fun _ => by decide)
  congr (arr3 (gateCnot gChEn gm0) (gateTof gChEn gChAdj gm0) (gateTof gChEn gChAdj gm1))
    (fun _ => rfl)

/-- Emit `gateListValOf (w x) (Prop21.fanout (t x) (ts x))`. -/
def emitFanout {Γ : GenCtx} {ι : Γ.X → Type}
    [∀ x, Fintype (ι x)] [∀ x, DecidableEq (ι x)]
    {w : ∀ x, ι x → ℕ} {h : Γ.X → ℕ}
    {t : ∀ x, Fin (h x) → Bool} {ts : ∀ x, Fin (h x + 1) → ι x}
    (gT : Gen Γ (fun x => valOfBits (t x)))
    (gTs : Gen Γ (fun x => valOfFinVec (fun k : Fin (h x + 1) => valOfNat (w x (ts x k))) _root_.id)) :
    Gen Γ (fun x => gateListValOf (w x) (Prop21.fanout (t x) (ts x))) :=
  have hH : Small Γ h := Small.mono (Small.length_of_arr gT.small) (fun x => by simp)
  let gH : Gen Γ (fun x => valOfNat (h x)) := congr (lenArr gT) (fun x => by simp)
  congr
    (flatMapArr h
      (fun x i => if t x i then [gateValOf (w x) (Gate.cnot (ts x 0) (ts x i.succ))] else [])
      gH hH
      (let gb : Gen (finArgCtx Γ h hH) (fun z => valOfBool (t z.x ⟨z.i, z.hi⟩)) :=
         getFinVec (liftFin gT) finIdx (fun z => z.hi)
       let gTs0 := getFinVec (liftFin gTs) (constNat 0) (fun _ => Nat.zero_lt_succ _)
       let gTsI := getFinVec (liftFin gTs) (addNat finIdx (constNat 1)) (fun z => by
         have := z.hi; omega)
       congr (ite gb (arr1 (gateCnot gTs0 gTsI)) emptyArr) (fun z => by
         cases t z.x ⟨z.i, z.hi⟩ <;> rfl)))
    (fun x => by
      simp only [Prop21.fanout, Prop21.fanoutPairs, gateListValOf, valOfList, List.map_map,
        Function.comp_def, Circ.cnotOf]
      rw [list_filter_map_eq_flatMap])

/-- Emit `gateListValOf (w x) (Prop21.prepLG (cA x) (adj x) (g x) (pG x) (rG x) (pI x) (rI x))`. -/
def emitPrepLG {Γ : GenCtx} {ι : Γ.X → Type}
    [∀ x, Fintype (ι x)] [∀ x, DecidableEq (ι x)]
    {w : ∀ x, ι x → ℕ} {h j : Γ.X → ℕ}
    {cA : ∀ x, Bool → Fin (h x) → Bool} {adj g : ∀ x, ι x}
    {pG rG : ∀ x, Fin (h x) → ι x} {pI rI : ∀ x, Fin (j x) → ι x}
    (gCA0 : Gen Γ (fun x => valOfBits (cA x false)))
    (gCA1 : Gen Γ (fun x => valOfBits (cA x true)))
    (gAdj : Gen Γ (fun x => valOfNat (w x (adj x))))
    (gG : Gen Γ (fun x => valOfNat (w x (g x))))
    (gPG : Gen Γ (fun x => valOfFinVec (fun i : Fin (h x) => valOfNat (w x (pG x i))) _root_.id))
    (gRG : Gen Γ (fun x => valOfFinVec (fun i : Fin (h x) => valOfNat (w x (rG x i))) _root_.id))
    (gPI : Gen Γ (fun x => valOfFinVec (fun k : Fin (j x) => valOfNat (w x (pI x k))) _root_.id))
    (gRI : Gen Γ (fun x => valOfFinVec (fun k : Fin (j x) => valOfNat (w x (rI x k))) _root_.id)) :
    Gen Γ (fun x =>
      gateListValOf (w x) (Prop21.prepLG (cA x) (adj x) (g x) (pG x) (rG x) (pI x) (rI x))) :=
  have hH : Small Γ h := Small.mono (Small.length_of_arr gCA0.small) (fun x => by simp)
  have hJ : Small Γ j := Small.mono (Small.length_of_arr gPI.small) (fun x => by simp)
  let gH : Gen Γ (fun x => valOfNat (h x)) := congr (lenArr gCA0) (fun x => by simp)
  let gJ : Gen Γ (fun x => valOfNat (j x)) := congr (lenArr gPI) (fun x => by simp)
  let gCx := cxReg gPG gRG
  let gXAdj : Gen Γ (fun x => gateListValOf (w x) (Prop21.xAdjLayer (cA x) (adj x) (rG x))) :=
    congr
      (flatMapArr h
        (fun x i => (Prop21.xAdjGate (cA x) (adj x) (rG x) i).map (gateValOf (w x)))
        gH hH
        (let gb0 := getFinVec (liftFin gCA0) finIdx (fun z => z.hi)
         let gb1 := getFinVec (liftFin gCA1) finIdx (fun z => z.hi)
         let gR := getFinVec (liftFin gRG) finIdx (fun z => z.hi)
         let gA := liftFin gAdj
         congr
           (ite gb0
             (ite gb1 (arr1 (gateX gR)) (arr2 (gateX gR) (gateCnot gA gR)))
             (ite gb1 (arr1 (gateCnot gA gR)) emptyArr))
           (fun z => by
             unfold Prop21.xAdjGate
             cases cA z.x false ⟨z.i, z.hi⟩ <;> cases cA z.x true ⟨z.i, z.hi⟩ <;> rfl)))
      (fun x => by simp [Prop21.xAdjLayer, gateListValOf, valOfList, List.map_flatMap])
  let gHr := hReg gRI
  let gSwapH := flatMapArr h
    (fun x i => (Node.cswap (g x) (pG x i) (rG x i)).map (gateValOf (w x)))
    gH hH
    (congr
      (fred (liftFin gG)
        (getFinVec (liftFin gPG) finIdx (fun z => z.hi))
        (getFinVec (liftFin gRG) finIdx (fun z => z.hi)))
      (fun _ => rfl))
  let gSwapJ := flatMapArr j
    (fun x k => (Node.cswap (g x) (pI x k) (rI x k)).map (gateValOf (w x)))
    gJ hJ
    (congr
      (fred (liftFin gG)
        (getFinVec (liftFin gPI) finIdx (fun z => z.hi))
        (getFinVec (liftFin gRI) finIdx (fun z => z.hi)))
      (fun _ => rfl))
  let gSwap : Gen Γ (fun x =>
      gateListValOf (w x) (Prop21.cswapReg (g x) (pG x) (rG x) (pI x) (rI x))) :=
    congr (appendArr gSwapH gSwapJ) (fun x => by
      simp [Prop21.cswapReg, Prop21.cswapRegList, Node.cswapL, gateListValOf, valOfList,
        List.map_flatMap, List.flatMap_map, Function.comp_def])
  congr (appendArr (appendArr (appendArr gCx gXAdj) gHr) gSwap) (fun x => by
    simp [Prop21.prepLG, gateListValOf, valOfList])

/-- Emit `gateListValOf (w x) (colQGC (cA x) (adj x) (qEn x) (pG x) (rG x) (out x) (anc x))`
(literally equal to `Prop21.colQG` by `colQGC_eq_colQG`). -/
def emitColQG {Γ : GenCtx} {ι : Γ.X → Type}
    [∀ x, Fintype (ι x)] [∀ x, DecidableEq (ι x)]
    {w : ∀ x, ι x → ℕ} (hw : ∀ x, Function.Injective (w x))
    {h : Γ.X → ℕ} {cA : ∀ x, Bool → Fin (h x) → Bool}
    {adj qEn : ∀ x, ι x} {pG rG : ∀ x, Fin (h x) → ι x}
    {out : ∀ x, ι x} {anc : ∀ x, Prop21.ColAnc (h x) → ι x}
    (gH : Gen Γ (fun x => valOfNat (h x)))
    (gCA0 : Gen Γ (fun x => valOfBits (cA x false)))
    (gCA1 : Gen Γ (fun x => valOfBits (cA x true)))
    (gAdj : Gen Γ (fun x => valOfNat (w x (adj x))))
    (gQEn : Gen Γ (fun x => valOfNat (w x (qEn x))))
    (gPG : Gen Γ (fun x => valOfFinVec (fun i : Fin (h x) => valOfNat (w x (pG x i))) _root_.id))
    (gRG : Gen Γ (fun x => valOfFinVec (fun i : Fin (h x) => valOfNat (w x (rG x i))) _root_.id))
    (gOut : Gen Γ (fun x => valOfNat (w x (out x))))
    (gAnc0 : Gen Γ (fun x => valOfNat (w x (anc x (.inl 0)))))
    (gAnc1 : Gen Γ (fun x => valOfNat (w x (anc x (.inl 1)))))
    (gAncWork : Gen Γ (fun x =>
      valOfFinVec (fun k : Fin (3 * h x + 2) => valOfNat (w x (anc x (.inr k)))) _root_.id)) :
    Gen Γ (fun x =>
      gateListValOf (w x) (colQGC (cA x) (adj x) (qEn x) (pG x) (rG x) (out x) (anc x))) :=
  let wB : ∀ x, BW (Fin (Node.nC (h x))) (Node.colGates (h x) (cA x)).length (Fin 1) → ℕ :=
    fun x u => w x (Prop21.colQPlace (cA x) (adj x) (qEn x) (pG x) (rG x) (out x) (anc x) u)
  let gWIn : Gen Γ (fun x =>
      valOfFinVec (fun i : Fin (Node.nC (h x)) => valOfNat (wB x (.inl i))) _root_.id) :=
    congr (appendArr (appendArr (arr4 gAdj gQEn gAnc0 gAnc1) gPG) gRG) (fun x => by
      have hin := list_ofFn_colQInp (adj x) (qEn x) (pG x) (rG x) (anc x)
      have hmap := congrArg (List.map (fun v => valOfNat (w x v))) hin
      simp only [valOfFinVec, valOfList, List.map_ofFn, List.map_append, List.map_cons,
        List.map_nil, Function.comp_def, id_eq] at hmap ⊢
      congr 1
      have hwB : (fun i : Fin (Node.nC (h x)) => valOfNat (wB x (.inl i))) =
          (fun i => valOfNat (w x (Prop21.colQInp (adj x) (qEn x) (pG x) (rG x) (anc x) i))) := rfl
      rw [hwB]
      exact hmap.symm)
  let gWWork : Gen Γ (fun x =>
      valOfFinVec (fun j : Fin (Node.colGates (h x) (cA x)).length =>
        valOfNat (wB x (.inr (.inl j)))) _root_.id) :=
    congr gAncWork (fun x => by
      have hlen := Node.length_colGates (h x) (cA x)
      simp only [valOfFinVec, valOfList]
      congr 1
      apply List.ext_getElem
      · simp [hlen]
      · intro i hi₁ hi₂
        simp only [List.getElem_map, List.getElem_ofFn, wB, Prop21.colQPlace, Prop21.colQOutW,
          Node.φB, Function.comp_apply, Sum.elim_inr, finCongr_apply, Fin.cast_mk, id_eq])
  let gWOut : Gen Γ (fun x => valOfNat (wB x (.inr (.inr 0)))) :=
    congr gOut (fun _ => rfl)
  let gCore := emitColP (w := wB) gH gCA0 gCA1 gWIn gWWork gWOut
  let gRaw : Gen Γ (fun x =>
      gateListValOf (w x) (colQGRawC (cA x) (adj x) (qEn x) (pG x) (rG x) (out x) (anc x))) :=
    congr (appendArrB (appendArrB (arr1 (gateX gAnc0)) gCore) (arr1 (gateX gAnc0))) (fun x => by
      have hg : gateValOf (w x) ∘ Gate.map (Prop21.colQPlace (cA x) (adj x) (qEn x) (pG x) (rG x) (out x) (anc x)) =
          gateValOf (wB x) := funext fun g => by cases g <;> rfl
      simp only [colQGRawC, gateListValOf, valOfList, List.map_append,
        List.map_cons, List.map_nil, List.map_map, hg])
  bind gRaw (legalClassList (Γ := bindCtx Γ gRaw.small) hw bindVal)

/-! ### Indexed loop unitary gadgets -/

/-- Emit `gateListValOf (w x) (Prop21.gSplitAdj (gIn x) (adj x) (gAdj x))`. -/
def emitGSplitAdj {Γ : GenCtx} {ι : Γ.X → Type}
    [∀ x, Fintype (ι x)] [∀ x, DecidableEq (ι x)]
    {w : ∀ x, ι x → ℕ} {Lr Lin : Γ.X → ℕ}
    {gIn : ∀ x, Bits (Fin (Lr x)) × Bits (Fin (Lin x)) → ι x}
    {adj : ∀ x, ι x}
    {gAdj : ∀ x, Bits (Fin (Lr x)) × Bits (Fin (Lin x + 1)) → ι x}
    (gInArr : Gen Γ (fun x =>
      valOfFinVec (fun idx : Fin (2 ^ Lr x * 2 ^ Lin x) =>
        valOfNat (w x (gIn x (Prop21.eIn (Lr x) (Lin x) idx)))) _root_.id))
    (gAdjW : Gen Γ (fun x => valOfNat (w x (adj x))))
    (gAdjArr : Gen Γ (fun x =>
      valOfFinVec (fun idx : Fin (2 ^ Lr x * 2 ^ (Lin x + 1)) =>
        valOfNat (w x (gAdj x (Prop21.eIn (Lr x) (Lin x + 1) idx)))) _root_.id)) :
    Gen Γ (fun x => gateListValOf (w x) (Prop21.gSplitAdj (gIn x) (adj x) (gAdj x))) :=
  have hN : Small Γ (fun x => 2 ^ Lr x * 2 ^ Lin x) :=
    Small.mono (Small.length_of_arr gInArr.small) (fun x => by simp)
  let gN : Gen Γ (fun x => valOfNat (2 ^ Lr x * 2 ^ Lin x)) :=
    congr (lenArr gInArr) (fun x => by simp)
  congr
    (flatMapArr (fun x => 2 ^ Lr x * 2 ^ Lin x)
      (fun x idx => (Prop21.gSplitPair (gIn x) (adj x) (gAdj x)
        (Prop21.eIn (Lr x) (Lin x) idx)).map (gateValOf (w x)))
      gN hN
      (let gWIn := getFinVec (liftFin gInArr) finIdx (fun z => z.hi)
       let gI2 := mulNat (constNat 2) finIdx
       let gWF := getFinVec (liftFin gAdjArr) gI2 (fun z => by
         have h1 : 2 ^ Lr z.x * 2 ^ (Lin z.x + 1) = 2 * (2 ^ Lr z.x * 2 ^ Lin z.x) := by
           rw [pow_succ]; ring
         have := z.hi; omega)
       let gWT := getFinVec (liftFin gAdjArr) (addNat gI2 (constNat 1)) (fun z => by
         have h1 : 2 ^ Lr z.x * 2 ^ (Lin z.x + 1) = 2 * (2 ^ Lr z.x * 2 ^ Lin z.x) := by
           rw [pow_succ]; ring
         have := z.hi; omega)
       let gA := liftFin gAdjW
       congr (arr3 (gateTof gWIn gA gWT) (gateCnot gWIn gWF) (gateCnot gWT gWF)) (fun z => by
         have ht := eIn_snoc (Lr z.x) (Lin z.x) ⟨z.i, z.hi⟩ true
         have hf := eIn_snoc (Lr z.x) (Lin z.x) ⟨z.i, z.hi⟩ false
         simp only [Bool.toNat_true, Bool.toNat_false, add_zero] at ht hf
         simp only [Prop21.gSplitPair, List.map_cons, List.map_nil, ht, hf, id_eq])))
    (fun x => by
      simp only [Prop21.gSplitAdj, product_allBits_eq_ofFn_eIn, gateListValOf, valOfList,
        List.map_flatMap, List.ofFn_eq_map, List.flatMap_map])

private def emitRevSwapPendSlot {Γ : GenCtx} {ι : Γ.X → Type}
    [∀ x, Fintype (ι x)] [∀ x, DecidableEq (ι x)]
    {wm : ∀ x, ι x → ℕ} {S K w : Γ.X → ℕ}
    {idxI : ∀ x, Fin (S x)}
    {adj : ∀ x, ι x} {res : ∀ x, Fin (S x) → Fin (K x) → Fin (w x + w x) → ι x}
    (gS : Gen Γ (fun x => valOfNat (S x)))
    (gK : Gen Γ (fun x => valOfNat (K x)))
    (gW : Gen Γ (fun x => valOfNat (w x)))
    (hK : Small Γ K) (hW : Small Γ w)
    (gI : Gen Γ (fun x => valOfNat (idxI x).1))
    (gAdj : Gen Γ (fun x => valOfNat (wm x (adj x))))
    (gRes : Gen Γ (fun x =>
      valOfFinVec (fun idx : Fin (S x * (K x * (w x + w x))) =>
        let p := finProdFinEquiv.symm idx
        let q := finProdFinEquiv.symm p.2
        valOfNat (wm x (res x p.1 q.1 q.2))) _root_.id)) :
    Gen Γ (fun x =>
      Val.arr ((List.finRange (K x)).flatMap fun k =>
        (List.finRange (w x + w x)).flatMap fun β =>
          (Node.cswap (adj x) (res x (idxI x) k β) (res x (idxI x).rev k β)).map
            (gateValOf (wm x)))) :=
  let c1 := finArgCtx Γ K hK
  have hW2 : Small c1 (fun z => w z.x + w z.x) := by
    rcases Small.add hW hW with ⟨k, hk⟩; exact ⟨k, fun z => hk z.x⟩
  let c2 := finArgCtx c1 (fun z => w z.x + w z.x) hW2
  let gW2 : Gen c1 (fun z => valOfNat (w z.x + w z.x)) := addNat (liftFin gW) (liftFin gW)
  flatMapArr K
    (fun x k => (List.finRange (w x + w x)).flatMap fun β =>
      (Node.cswap (adj x) (res x (idxI x) k β) (res x (idxI x).rev k β)).map (gateValOf (wm x)))
    gK hK
    (flatMapArr (Γ := c1) (fun z => w z.x + w z.x)
      (fun z β =>
        (Node.cswap (adj z.x) (res z.x (idxI z.x) ⟨z.i, z.hi⟩ β)
          (res z.x (idxI z.x).rev ⟨z.i, z.hi⟩ β)).map (gateValOf (wm z.x)))
      gW2 hW2
      (let gS2 := liftFin (liftFin gS)
       let gK2 := liftFin (liftFin gK)
       let gW2' := liftFin (liftFin gW)
       let gM2 := addNat gW2' gW2'
       let gKM2 := mulNat gK2 gM2
       let gI2 := liftFin (liftFin gI)
       let gIrev2 := subNat (subNat gS2 (constNat 1)) gI2
       let gOff2 := addNat (mulNat (liftFin finIdx) gM2) finIdx
       let gIdx1 := addNat (mulNat gI2 gKM2) gOff2
       let gIdx2 := addNat (mulNat gIrev2 gKM2) gOff2
       have hlt1 : ∀ v : c2.X,
           (idxI v.x.x).1 * (K v.x.x * (w v.x.x + w v.x.x)) +
             (v.x.i * (w v.x.x + w v.x.x) + v.i) <
             S v.x.x * (K v.x.x * (w v.x.x + w v.x.x)) := fun v => by
         have hi : (idxI v.x.x).1 < S v.x.x := (idxI v.x.x).2
         have hk : v.x.i < K v.x.x := v.x.hi
         have hb : v.i < w v.x.x + w v.x.x := v.hi
         have hkm : v.x.i * (w v.x.x + w v.x.x) + v.i < K v.x.x * (w v.x.x + w v.x.x) := by
           have hm := Nat.mul_le_mul_right (w v.x.x + w v.x.x) hk
           rw [Nat.succ_mul] at hm; omega
         have hsm := Nat.mul_le_mul_right (K v.x.x * (w v.x.x + w v.x.x)) hi
         rw [Nat.succ_mul] at hsm; omega
       have hlt2 : ∀ v : c2.X,
           (S v.x.x - 1 - (idxI v.x.x).1) * (K v.x.x * (w v.x.x + w v.x.x)) +
             (v.x.i * (w v.x.x + w v.x.x) + v.i) <
             S v.x.x * (K v.x.x * (w v.x.x + w v.x.x)) := fun v => by
         have hi : S v.x.x - 1 - (idxI v.x.x).1 < S v.x.x := by have := (idxI v.x.x).2; omega
         have hk : v.x.i < K v.x.x := v.x.hi
         have hb : v.i < w v.x.x + w v.x.x := v.hi
         have hkm : v.x.i * (w v.x.x + w v.x.x) + v.i < K v.x.x * (w v.x.x + w v.x.x) := by
           have hm := Nat.mul_le_mul_right (w v.x.x + w v.x.x) hk
           rw [Nat.succ_mul] at hm; omega
         have hsm := Nat.mul_le_mul_right (K v.x.x * (w v.x.x + w v.x.x)) hi
         rw [Nat.succ_mul] at hsm; omega
       let gR1 := getFinVec (liftFin (liftFin gRes)) gIdx1 hlt1
       let gR2 := getFinVec (liftFin (liftFin gRes)) gIdx2 hlt2
       let gA2 := liftFin (liftFin gAdj)
       congr (fred gA2 gR1 gR2) (fun v => by
         have hdec : ∀ (ii : Fin (S v.x.x)) (kk : Fin (K v.x.x)) (bb : Fin (w v.x.x + w v.x.x))
             (hlt : ii.1 * (K v.x.x * (w v.x.x + w v.x.x)) +
               (kk.1 * (w v.x.x + w v.x.x) + bb.1) <
               S v.x.x * (K v.x.x * (w v.x.x + w v.x.x))),
             let p := finProdFinEquiv.symm
               (⟨ii.1 * (K v.x.x * (w v.x.x + w v.x.x)) +
                 (kk.1 * (w v.x.x + w v.x.x) + bb.1), hlt⟩ :
                 Fin (S v.x.x * (K v.x.x * (w v.x.x + w v.x.x))))
             let q := finProdFinEquiv.symm p.2
             p.1 = ii ∧ q.1 = kk ∧ q.2 = bb := by
           intro ii kk bb hlt
           have heq : (⟨ii.1 * (K v.x.x * (w v.x.x + w v.x.x)) +
                 (kk.1 * (w v.x.x + w v.x.x) + bb.1), hlt⟩ :
                 Fin (S v.x.x * (K v.x.x * (w v.x.x + w v.x.x)))) =
               finProdFinEquiv (ii, finProdFinEquiv (kk, bb)) := by
             apply Fin.ext; simp [finProdFinEquiv_apply_val]; ring
           dsimp only
           rw [heq, Equiv.symm_apply_apply, Equiv.symm_apply_apply]
           exact ⟨rfl, rfl, rfl⟩
         obtain ⟨h1a, h1b, h1c⟩ := hdec (idxI v.x.x) ⟨v.x.i, v.x.hi⟩ ⟨v.i, v.hi⟩ (hlt1 v)
         obtain ⟨h2a, h2b, h2c⟩ := hdec ⟨S v.x.x - 1 - (idxI v.x.x).1, by have := (idxI v.x.x).2; omega⟩
           ⟨v.x.i, v.x.hi⟩ ⟨v.i, v.hi⟩ (hlt2 v)
         have hrev : (idxI v.x.x).rev =
             ⟨S v.x.x - 1 - (idxI v.x.x).1, by have := (idxI v.x.x).2; omega⟩ := by
           apply Fin.ext; simp [Fin.val_rev]; omega
         simp only [Bank.fred, Node.cswap, gateListValOf, valOfList, List.map_cons, List.map_nil,
           id_eq, h1a, h1b, h1c, h2a, h2b, h2c, hrev])))

/-- Emit `gateListValOf (w x) (Prop21.revSwapPend (adj x) (res x))` given `res` as a flat
`Fin (S * (K * (w + w)))` wire array in lexicographic `(i, (k, β))` order. -/
def emitRevSwapPend {Γ : GenCtx} {ι : Γ.X → Type}
    [∀ x, Fintype (ι x)] [∀ x, DecidableEq (ι x)]
    {wm : ∀ x, ι x → ℕ} {S K w : Γ.X → ℕ}
    {adj : ∀ x, ι x} {res : ∀ x, Fin (S x) → Fin (K x) → Fin (w x + w x) → ι x}
    (gS : Gen Γ (fun x => valOfNat (S x)))
    (gK : Gen Γ (fun x => valOfNat (K x)))
    (gW : Gen Γ (fun x => valOfNat (w x)))
    (hS : Small Γ S) (hK : Small Γ K) (hW : Small Γ w)
    (gAdj : Gen Γ (fun x => valOfNat (wm x (adj x))))
    (gRes : Gen Γ (fun x =>
      valOfFinVec (fun idx : Fin (S x * (K x * (w x + w x))) =>
        let p := finProdFinEquiv.symm idx
        let q := finProdFinEquiv.symm p.2
        valOfNat (wm x (res x p.1 q.1 q.2))) _root_.id)) :
    Gen Γ (fun x => gateListValOf (wm x) (Prop21.revSwapPend (adj x) (res x))) :=
  have hS2 : Small Γ (fun x => S x / 2) := Small.mono hS (fun x => Nat.div_le_self _ _)
  let gS2 : Gen Γ (fun x => valOfNat (S x / 2)) := divNat gS (constNat 2)
  let c1 := finArgCtx Γ (fun x => S x / 2) hS2
  have hK1 : Small c1 (fun z => K z.x) := by rcases hK with ⟨k, hk⟩; exact ⟨k, fun z => hk z.x⟩
  have hW1 : Small c1 (fun z => w z.x) := by rcases hW with ⟨k, hk⟩; exact ⟨k, fun z => hk z.x⟩
  congr
    (flatMapArr (fun x => S x / 2)
      (fun x i => (List.finRange (K x)).flatMap fun k =>
        (List.finRange (w x + w x)).flatMap fun β =>
          (Node.cswap (adj x)
            (res x ⟨i.1, by omega⟩ k β)
            (res x (⟨i.1, by omega⟩ : Fin (S x)).rev k β)).map (gateValOf (wm x)))
      gS2 hS2
      (emitRevSwapPendSlot (Γ := c1) (idxI := fun z => ⟨z.i, by have := z.hi; omega⟩)
        (liftFin gS) (liftFin gK) (liftFin gW) hK1 hW1 finIdx (liftFin gAdj) (liftFin gRes)))
    (fun x => by
      simp only [Prop21.revSwapPend, Prop21.revSwapPairs, Prop21.lowSwapIdx, Node.cswapL,
        finRange_filter_low, gateListValOf, valOfList, List.product, List.map_flatMap,
        List.flatMap_map, List.ofFn_eq_map, List.flatMap_assoc])

/-- Emit `gateListValOf (w x) (Prop21.addrDecoders (hl x) (hH x) (addrW x) (indG x) (pI x))`. -/
def emitAddrDecoders {Γ : GenCtx} {ι : Γ.X → Type*} {w : ∀ x, ι x → ℕ}
    {q H : Γ.X → ℕ} (hl : ∀ x, 4095 ≤ q x) (hH : ∀ x, H x ≤ Depth.kk (q x))
    {addrW : ∀ x, Prog.FW (Round.hcL (q x) (H x)) (Round.jcL (q x) (H x)) ⊕
      Fin (Round.jcL (q x) (H x)) → ι x}
    {indG : ∀ x, Fin (Prop21.Mgrp (q x) (Depth.kk (q x) - H x)) → ι x}
    {pI : ∀ x, Fin (Prop21.qSz (q x) (Depth.kk (q x) - H x)) ×
      Fin (Prop21.qSz (q x) (Depth.kk (q x) - H x)) → ι x}
    (gQ : Gen Γ (fun x => valOfNat (q x)))
    (gH : Gen Γ (fun x => valOfNat (H x)))
    (gAddr : Gen Γ (fun x =>
      valOfFinVec (fun i : Fin (Prop21.addrExp (q x) (H x)) =>
        valOfNat (w x (Prop21.addrReg (q x) (H x) (addrW x) i))) _root_.id))
    (gIndG : Gen Γ (fun x =>
      valOfFinVec (fun a : Fin (Prop21.Mgrp (q x) (Depth.kk (q x) - H x)) =>
        valOfNat (w x (indG x a))) _root_.id))
    (gPI : Gen Γ (fun x =>
      valOfFinVec (fun idx : Fin (Prop21.qSz (q x) (Depth.kk (q x) - H x) *
          Prop21.qSz (q x) (Depth.kk (q x) - H x)) =>
        valOfNat (w x (pI x (finProdFinEquiv.symm idx)))) _root_.id)) :
    Gen Γ (fun x =>
      gateListValOf (w x) (Prop21.addrDecoders (hl x) (hH x) (addrW x) (indG x) (pI x))) :=
  have hAddrS : Small Γ (fun x => Prop21.addrExp (q x) (H x)) :=
    Small.mono (Small.length_of_arr gAddr.small) (fun x => by simp)
  let gJ := subNat (depthKK gQ) gH
  let gGExp := gExp gQ gJ
  let gA2 := mulNat (constNat 2) (aExp gQ gJ)
  have hGExp : Small Γ (fun x => Prop21.gExp (q x) (Depth.kk (q x) - H x)) :=
    Small.mono hAddrS (fun x => by
      have := Prop21.gExp_add_two_aExp_eq_addrExp (hl x) (hH x); omega)
  have hA2 : Small Γ (fun x => 2 * Prop21.aExp (q x) (Depth.kk (q x) - H x)) :=
    Small.mono hAddrS (fun x => by
      have := Prop21.gExp_add_two_aExp_eq_addrExp (hl x) (hH x); omega)
  let gGrpW : Gen Γ (fun x =>
      valOfFinVec (fun i : Fin (Prop21.gExp (q x) (Depth.kk (q x) - H x)) =>
        valOfNat (w x (Prop21.grpReg (hl x) (hH x) (addrW x) i))) _root_.id) :=
    congr
      (tabulate (fun x => Prop21.gExp (q x) (Depth.kk (q x) - H x))
        (fun x i => valOfNat (w x (Prop21.grpReg (hl x) (hH x) (addrW x) i)))
        gGExp hGExp
        (congr (getFinVec (liftFin gAddr) finIdx (fun z => by
          have := Prop21.gExp_add_two_aExp_eq_addrExp (hl z.x) (hH z.x)
          have := z.hi; omega)) (fun z => by
          simp only [Prop21.grpReg, Prop21.addrReg, eAddrGE_symm_inl, id_eq])))
      (fun x => by simp [valOfFinVec, valOfList])
  let gEntW : Gen Γ (fun x =>
      valOfFinVec (fun i : Fin (2 * Prop21.aExp (q x) (Depth.kk (q x) - H x)) =>
        valOfNat (w x (Prop21.entReg (hl x) (hH x) (addrW x) i))) _root_.id) :=
    congr
      (tabulate (fun x => 2 * Prop21.aExp (q x) (Depth.kk (q x) - H x))
        (fun x i => valOfNat (w x (Prop21.entReg (hl x) (hH x) (addrW x) i)))
        gA2 hA2
        (congr (getFinVec (liftFin gAddr) (addNat (liftFin gGExp) finIdx) (fun z => by
          have := Prop21.gExp_add_two_aExp_eq_addrExp (hl z.x) (hH z.x)
          have := z.hi; omega)) (fun z => by
          simp only [Prop21.entReg, Prop21.addrReg, eAddrGE_symm_inr, id_eq])))
      (fun x => by simp [valOfFinVec, valOfList])
  let gIndG' : Gen Γ (fun x =>
      valOfFinVec (fun idx : Fin (2 ^ Prop21.gExp (q x) (Depth.kk (q x) - H x)) =>
        valOfNat (w x ((indG x ∘ Prop21.encGrp (q x) (Depth.kk (q x) - H x))
          (Prop21.bitsEquivFin (Prop21.gExp (q x) (Depth.kk (q x) - H x)) idx)))) _root_.id) :=
    congr gIndG (fun x => by
      simp only [valOfFinVec, valOfList]
      congr 1
      apply List.ext_getElem
      · simp [Prop21.Mgrp]
      · intro i hi₁ hi₂
        simp only [List.getElem_map, List.getElem_ofFn, Function.comp_apply, id_eq]
        congr 2
        have h : Prop21.encGrp (q x) (Depth.kk (q x) - H x)
            (Prop21.bitsEquivFin (Prop21.gExp (q x) (Depth.kk (q x) - H x))
              ⟨i, by simpa using hi₂⟩) =
            ⟨i, by simpa [Prop21.Mgrp] using hi₁⟩ := by
          apply Fin.ext
          change ((Prop21.bitsEquivFin (Prop21.gExp (q x) (Depth.kk (q x) - H x))).symm
            (Prop21.bitsEquivFin (Prop21.gExp (q x) (Depth.kk (q x) - H x)) ⟨i, _⟩)).1 = i
          rw [Equiv.symm_apply_apply]
        exact congrArg (indG x) h.symm)
  let gPI' : Gen Γ (fun x =>
      valOfFinVec (fun idx : Fin (2 ^ (2 * Prop21.aExp (q x) (Depth.kk (q x) - H x))) =>
        valOfNat (w x ((pI x ∘ Prop21.encEnt (q x) (Depth.kk (q x) - H x))
          (Prop21.bitsEquivFin (2 * Prop21.aExp (q x) (Depth.kk (q x) - H x)) idx)))) _root_.id) :=
    congr gPI (fun x => by
      have hpow : Prop21.qSz (q x) (Depth.kk (q x) - H x) *
          Prop21.qSz (q x) (Depth.kk (q x) - H x) =
          2 ^ (2 * Prop21.aExp (q x) (Depth.kk (q x) - H x)) := by
        simp only [Prop21.qSz, ← pow_add, two_mul]
      simp only [valOfFinVec, valOfList]
      congr 1
      apply List.ext_getElem
      · simp [hpow]
      · intro i hi₁ hi₂
        simp only [List.getElem_map, List.getElem_ofFn, Function.comp_apply, id_eq,
          encEnt_bitsEquivFin]
        rfl)
  congr (appendArr (emitDecoder gGExp gGrpW gIndG') (emitDecoder gA2 gEntW gPI')) (fun x => by
    simp [Prop21.addrDecoders, gateListValOf, valOfList])

/-- General `Prop21.gChildBuild` emitter for any `eAddr : Bits (Fin K_addr) ≃ Fin M × (Fin q × Fin q)`
supplied via an index generator `gEAddr` mapping `k < 2 ^ K_addr` to `(a, sFlat)`. -/
def emitGChildBuild {Γ : GenCtx} {ι : Γ.X → Type*} {w : ∀ x, ι x → ℕ}
    {Lr LinP K_addr M q : Γ.X → ℕ}
    {gP : ∀ x, Bits (Fin (Lr x)) × Bits (Fin (LinP x)) → ι x}
    {indG : ∀ x, Fin (M x) → ι x}
    {pI : ∀ x, Fin (q x) × Fin (q x) → ι x}
    {gChild : ∀ x, Bits (Fin (Lr x)) × Bits (Fin (LinP x + K_addr x)) → ι x}
    {tmp : ∀ x, ι x}
    {eAddr : ∀ x, Bits (Fin (K_addr x)) ≃ Fin (M x) × (Fin (q x) × Fin (q x))}
    (gKAddr : Gen Γ (fun x => valOfNat (K_addr x)))
    (gPArr : Gen Γ (fun x =>
      valOfFinVec (fun idx : Fin (2 ^ Lr x * 2 ^ LinP x) =>
        valOfNat (w x (gP x (Prop21.eIn (Lr x) (LinP x) idx)))) _root_.id))
    (gIndG : Gen Γ (fun x =>
      valOfFinVec (fun a : Fin (M x) => valOfNat (w x (indG x a))) _root_.id))
    (gPI : Gen Γ (fun x =>
      valOfFinVec (fun idx : Fin (q x * q x) =>
        valOfNat (w x (pI x (finProdFinEquiv.symm idx)))) _root_.id))
    (gChildArr : Gen Γ (fun x =>
      valOfFinVec (fun idx : Fin (2 ^ Lr x * 2 ^ (LinP x + K_addr x)) =>
        valOfNat (w x (gChild x (Prop21.eIn (Lr x) (LinP x + K_addr x) idx)))) _root_.id))
    (gTmp : Gen Γ (fun x => valOfNat (w x (tmp x))))
    (hPowK : Small Γ (fun x => 2 ^ K_addr x))
    (gEAddr : Gen (finArgCtx Γ (fun x => 2 ^ K_addr x) hPowK) (fun z =>
      let as := eAddr z.x (Prop21.bitsEquivFin (K_addr z.x) ⟨z.i, z.hi⟩)
      valOfPair (valOfNat as.1.1) (valOfNat (finProdFinEquiv as.2).1))) :
    Gen Γ (fun x =>
      gateListValOf (w x) (Prop21.gChildBuild (gP x) (indG x) (pI x) (gChild x) (tmp x) (eAddr x))) :=
  have hTot : Small Γ (fun x => 2 ^ Lr x * 2 ^ (LinP x + K_addr x)) :=
    Small.mono (Small.length_of_arr gChildArr.small) (fun x => by simp)
  have hKSmall : Small Γ K_addr :=
    Small.mono hPowK (fun x => le_of_lt Nat.lt_two_pow_self)
  let gTot : Gen Γ (fun x => valOfNat (2 ^ Lr x * 2 ^ (LinP x + K_addr x))) :=
    congr (lenArr gChildArr) (fun x => by simp)
  let gPowK : Gen Γ (fun x => valOfNat (2 ^ K_addr x)) :=
    congr (shiftLNat (constNat 1) gKAddr hKSmall) (fun x => by simp)
  let ctx := finArgCtx Γ (fun x => 2 ^ Lr x * 2 ^ (LinP x + K_addr x)) hTot
  let gPIdx : Gen ctx (fun z => valOfNat (z.i / 2 ^ K_addr z.x)) := divNat finIdx (liftFin gPowK)
  let gKIdx : Gen ctx (fun z => valOfNat (z.i % 2 ^ K_addr z.x)) := modNat finIdx (liftFin gPowK)
  let gAS : Gen ctx (fun z =>
      let as := eAddr z.x (Prop21.bitsEquivFin (K_addr z.x)
        ⟨z.i % 2 ^ K_addr z.x, Nat.mod_lt _ (Nat.two_pow_pos _)⟩)
      valOfPair (valOfNat as.1.1) (valOfNat (finProdFinEquiv as.2).1)) :=
    precomp (Γ₁ := ctx) (Γ₂ := finArgCtx Γ (fun x => 2 ^ K_addr x) hPowK)
      (h := fun z => ⟨z.x, z.i % 2 ^ K_addr z.x, Nat.mod_lt _ (Nat.two_pow_pos _)⟩)
      (pair finOrig gKIdx) Small.size gEAddr
  let gWGP := getFinVec (liftFin gPArr) gPIdx (fun z => by
    have h1 : 2 ^ Lr z.x * 2 ^ (LinP z.x + K_addr z.x) =
        (2 ^ Lr z.x * 2 ^ LinP z.x) * 2 ^ K_addr z.x := by rw [pow_add]; ring
    exact Nat.div_lt_of_lt_mul (by rw [mul_comm, ← h1]; exact z.hi))
  let gWIndG := getFinVec (liftFin gIndG) (fst gAS) (fun z =>
    (eAddr z.x (Prop21.bitsEquivFin (K_addr z.x)
      ⟨z.i % 2 ^ K_addr z.x, Nat.mod_lt _ (Nat.two_pow_pos _)⟩)).1.2)
  let gWPI := getFinVec (liftFin gPI) (snd gAS) (fun z =>
    (finProdFinEquiv (eAddr z.x (Prop21.bitsEquivFin (K_addr z.x)
      ⟨z.i % 2 ^ K_addr z.x, Nat.mod_lt _ (Nat.two_pow_pos _)⟩)).2).2)
  let gWCh := getFinVec (liftFin gChildArr) finIdx (fun z => z.hi)
  let gWTmp := liftFin gTmp
  congr
    (flatMapArr (fun x => 2 ^ Lr x * 2 ^ (LinP x + K_addr x))
      (fun x idx => (Prop21.gChildBlock (gP x) (indG x) (pI x) (gChild x) (tmp x) (eAddr x)
        (Prop21.eIn (Lr x) (LinP x + K_addr x) idx)).map (gateValOf (w x)))
      gTot hTot
      (congr
        (arr3 (gateTof gWGP gWIndG gWTmp) (gateTof gWTmp gWPI gWCh) (gateTof gWGP gWIndG gWTmp))
        (fun z => by
          have ⟨h1, h2⟩ := gChildBuild_index_split (Lr z.x) (LinP z.x) (K_addr z.x) ⟨z.i, z.hi⟩
          simp only [Prop21.gChildBlock, List.map_cons, List.map_nil, id_eq, h1, h2,
            Fin.eta, Equiv.symm_apply_apply])))
    (fun x => by
      simp only [Prop21.gChildBuild, product_allBits_eq_ofFn_eIn, gateListValOf, valOfList,
        List.map_flatMap, List.ofFn_eq_map, List.flatMap_map])

private def qSzSq {Γ : GenCtx} {q j : Γ.X → ℕ}
    (gQ : Gen Γ (fun x => valOfNat (q x)))
    (gJ : Gen Γ (fun x => valOfNat (j x))) :
    Gen Γ (fun x => valOfNat (Prop21.qSz (q x) (j x) * Prop21.qSz (q x) (j x))) :=
  have h2A : Small Γ (fun x => 2 * Prop21.aExp (q x) (j x)) :=
    Small.of_le_mul 4 gQ.small (fun x => by
      have := prop21_aExp_le_bitLen (q x) (j x); omega)
  congr (shiftLNat (constNat 1) (mulNat (constNat 2) (aExp gQ gJ)) h2A) (fun x => by
    simp [Prop21.qSz, two_mul, pow_add])

private def emitBitsToGEIdx {Γ : GenCtx} {q H : Γ.X → ℕ}
    (hl : ∀ x, 4095 ≤ q x) (hH : ∀ x, H x ≤ Depth.kk (q x))
    (gQ2 : Gen Γ (fun x =>
      valOfNat (Prop21.qSz (q x) (Depth.kk (q x) - H x) *
        Prop21.qSz (q x) (Depth.kk (q x) - H x))))
    (hPowK : Small Γ (fun x => 2 ^ Prop21.addrExp (q x) (H x))) :
    Gen (finArgCtx Γ (fun x => 2 ^ Prop21.addrExp (q x) (H x)) hPowK) (fun z =>
      let as := Prop21.bitsToGE (hl z.x) (hH z.x)
        (Prop21.bitsEquivFin (Prop21.addrExp (q z.x) (H z.x)) ⟨z.i, z.hi⟩)
      valOfPair (valOfNat as.1.1) (valOfNat (finProdFinEquiv as.2).1)) :=
  bind (liftFin gQ2) (
    congr (pair (divNat (liftBind finIdx) bindVal) (modNat (liftBind finIdx) bindVal)) (fun z => by
      obtain ⟨h1, h2⟩ := bitsToGE_bitsEquivFin_aux (hl z.x) (hH z.x) ⟨z.i, z.hi⟩
      simp only [h1, h2]))

/-- Specialized `Prop21.gChildBuild` emitter for `eAddr = Prop21.bitsToGE hl hH`. -/
def emitGChildBuildGE {Γ : GenCtx} {ι : Γ.X → Type*} {w : ∀ x, ι x → ℕ}
    {q H Lr LinP : Γ.X → ℕ} (hl : ∀ x, 4095 ≤ q x) (hH : ∀ x, H x ≤ Depth.kk (q x))
    {gP : ∀ x, Bits (Fin (Lr x)) × Bits (Fin (LinP x)) → ι x}
    {indG : ∀ x, Fin (Prop21.Mgrp (q x) (Depth.kk (q x) - H x)) → ι x}
    {pI : ∀ x, Fin (Prop21.qSz (q x) (Depth.kk (q x) - H x)) ×
      Fin (Prop21.qSz (q x) (Depth.kk (q x) - H x)) → ι x}
    {gChild : ∀ x, Bits (Fin (Lr x)) × Bits (Fin (LinP x + Prop21.addrExp (q x) (H x))) → ι x}
    {tmp : ∀ x, ι x}
    (gQ : Gen Γ (fun x => valOfNat (q x)))
    (gH : Gen Γ (fun x => valOfNat (H x)))
    (gPArr : Gen Γ (fun x =>
      valOfFinVec (fun idx : Fin (2 ^ Lr x * 2 ^ LinP x) =>
        valOfNat (w x (gP x (Prop21.eIn (Lr x) (LinP x) idx)))) _root_.id))
    (gIndG : Gen Γ (fun x =>
      valOfFinVec (fun a : Fin (Prop21.Mgrp (q x) (Depth.kk (q x) - H x)) =>
        valOfNat (w x (indG x a))) _root_.id))
    (gPI : Gen Γ (fun x =>
      valOfFinVec (fun idx : Fin (Prop21.qSz (q x) (Depth.kk (q x) - H x) *
          Prop21.qSz (q x) (Depth.kk (q x) - H x)) =>
        valOfNat (w x (pI x (finProdFinEquiv.symm idx)))) _root_.id))
    (gChildArr : Gen Γ (fun x =>
      valOfFinVec (fun idx : Fin (2 ^ Lr x * 2 ^ (LinP x + Prop21.addrExp (q x) (H x))) =>
        valOfNat (w x (gChild x (Prop21.eIn (Lr x) (LinP x + Prop21.addrExp (q x) (H x)) idx))))
          _root_.id))
    (gTmp : Gen Γ (fun x => valOfNat (w x (tmp x)))) :
    Gen Γ (fun x =>
      gateListValOf (w x)
        (Prop21.gChildBuild (gP x) (indG x) (pI x) (gChild x) (tmp x)
          (Prop21.bitsToGE (hl x) (hH x)))) :=
  have hPowK : Small Γ (fun x => 2 ^ Prop21.addrExp (q x) (H x)) :=
    Small.mono (Small.length_of_arr gChildArr.small) (fun x => by
      simp only [List.length_map, List.length_ofFn]
      have h1 : 1 ≤ 2 ^ Lr x := Nat.one_le_two_pow
      have h2 : 1 ≤ 2 ^ LinP x := Nat.one_le_two_pow
      rw [pow_add]
      calc 2 ^ Prop21.addrExp (q x) (H x)
          = 1 * (1 * 2 ^ Prop21.addrExp (q x) (H x)) := by ring
        _ ≤ 2 ^ Lr x * (2 ^ LinP x * 2 ^ Prop21.addrExp (q x) (H x)) :=
            Nat.mul_le_mul h1 (Nat.mul_le_mul_right _ h2))
  emitGChildBuild
    (K_addr := fun x => Prop21.addrExp (q x) (H x))
    (M := fun x => Prop21.Mgrp (q x) (Depth.kk (q x) - H x))
    (q := fun x => Prop21.qSz (q x) (Depth.kk (q x) - H x))
    (eAddr := fun x => Prop21.bitsToGE (hl x) (hH x))
    (addrExp gQ gH) gPArr gIndG gPI gChildArr gTmp hPowK
    (emitBitsToGEIdx hl hH (qSzSq gQ (subNat (depthKK gQ) gH)) hPowK)

private def emitRootCopyA {Γ : GenCtx} {ι : Γ.X → Type*} {wm : ∀ x, ι x → ℕ}
    {Lr w : Γ.X → ℕ}
    {er : ∀ x, Bits (Fin (Lr x)) → ι x}
    {ba : ∀ x, Bits (Fin (Lr x)) × Fin (w x) → ι x}
    {r : ∀ x, Fin (w x + w x) → ι x}
    (gW : Gen Γ (fun x => valOfNat (w x)))
    (gEr : Gen Γ (fun x =>
      valOfFinVec (fun i : Fin (2 ^ Lr x) =>
        valOfNat (wm x (er x (Prop21.bitsEquivFin (Lr x) i)))) _root_.id))
    (gBa : Gen Γ (fun x =>
      valOfFinVec (fun idx : Fin (2 ^ Lr x * w x) =>
        valOfNat (wm x (ba x (Prop21.eOut (Lr x) (w x) idx)))) _root_.id))
    (gR : Gen Γ (fun x =>
      valOfFinVec (fun t : Fin (w x + w x) => valOfNat (wm x (r x t))) _root_.id)) :
    Gen Γ (fun x => gateListValOf (wm x) (Prop21.rootCopyA (er x) (ba x) (r x))) :=
  have hPowLr : Small Γ (fun x => 2 ^ Lr x) :=
    Small.mono (Small.length_of_arr gEr.small) (fun x => by simp)
  have hW : Small Γ w := Small.mono (Small.length_of_arr gR.small) (fun x => by simp)
  let gPowLr : Gen Γ (fun x => valOfNat (2 ^ Lr x)) := congr (lenArr gEr) (fun x => by simp)
  let ctxA := finArgCtx Γ (fun x => 2 ^ Lr x) hPowLr
  have hWA : Small ctxA (fun z => w z.x) := by rcases hW with ⟨k, hk⟩; exact ⟨k, fun z => hk z.x⟩
  congr
    (flatMapArr (fun x => 2 ^ Lr x)
      (fun x i => (List.finRange (w x)).map fun k =>
        gateValOf (wm x) (Gate.toffoli (er x (Prop21.bitsEquivFin (Lr x) i))
          (r x (Fin.castAdd (w x) k)) (ba x (Prop21.bitsEquivFin (Lr x) i, k))))
      gPowLr hPowLr
      (congr
        (tabulate (Γ := ctxA) (fun z => w z.x)
          (fun z k => gateValOf (wm z.x) (Gate.toffoli
            (er z.x (Prop21.bitsEquivFin (Lr z.x) ⟨z.i, z.hi⟩))
            (r z.x (Fin.castAdd (w z.x) k))
            (ba z.x (Prop21.bitsEquivFin (Lr z.x) ⟨z.i, z.hi⟩, k))))
          (liftFin gW) hWA
          (let gErW := getFinVec (liftFin (liftFin gEr)) (liftFin finIdx) (fun u => u.x.hi)
           let gRW := getFinVec (liftFin (liftFin gR)) finIdx (fun u => by have := u.hi; omega)
           let gBaIdx := addNat (mulNat (liftFin finIdx) (liftFin (liftFin gW))) finIdx
           have hBaLt : ∀ u : (finArgCtx ctxA (fun z => w z.x) hWA).X,
               u.x.i * w u.x.x + u.i < 2 ^ Lr u.x.x * w u.x.x := fun u => by
             have h1 := Nat.mul_le_mul_right (w u.x.x) u.x.hi
             rw [Nat.succ_mul] at h1; have := u.hi; omega
           let gBaW := getFinVec (liftFin (liftFin gBa)) gBaIdx hBaLt
           congr (gateTof gErW gRW gBaW) (fun u => by
             have hWpos : 0 < w u.x.x := Nat.lt_of_le_of_lt (Nat.zero_le _) u.hi
             rw [eOut_eq_div_mod (Lr u.x.x) (w u.x.x) hWpos]
             have hdiv : (u.x.i * w u.x.x + u.i) / w u.x.x = u.x.i := by
               rw [Nat.add_comm, Nat.add_mul_div_right _ _ hWpos, Nat.div_eq_of_lt u.hi, zero_add]
             have hmod : (u.x.i * w u.x.x + u.i) % w u.x.x = u.i := by
               rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt u.hi]
             simp only [id_eq, Fin.castAdd_mk]
             congr 2; apply congrArg (ba u.x.x)
             exact Prod.ext (congrArg (Prop21.bitsEquivFin (Lr u.x.x)) (Fin.ext hdiv))
               (Fin.ext hmod))))
        (fun z => by simp [valOfFinVec, valOfList, List.ofFn_eq_map])))
    (fun x => by
      simp only [Prop21.rootCopyA, Prop21.rootCopyATriples, allBits_eq_ofFn_bitsEquivFin,
        gateListValOf, valOfList, List.ofFn_eq_map, List.map_map, List.map_flatMap,
        List.flatMap_map, Function.comp_def, Circ.tofOf])

private def emitRootCopyB {Γ : GenCtx} {ι : Γ.X → Type*} {wm : ∀ x, ι x → ℕ}
    {Lc w : Γ.X → ℕ}
    {ec : ∀ x, Bits (Fin (Lc x)) → ι x}
    {bb : ∀ x, Bits (Fin (Lc x)) × Fin (w x) → ι x}
    {r : ∀ x, Fin (w x + w x) → ι x}
    (gW : Gen Γ (fun x => valOfNat (w x)))
    (gEc : Gen Γ (fun x =>
      valOfFinVec (fun j : Fin (2 ^ Lc x) =>
        valOfNat (wm x (ec x (Prop21.bitsEquivFin (Lc x) j)))) _root_.id))
    (gBb : Gen Γ (fun x =>
      valOfFinVec (fun idx : Fin (2 ^ Lc x * w x) =>
        valOfNat (wm x (bb x (Prop21.eOut (Lc x) (w x) idx)))) _root_.id))
    (gR : Gen Γ (fun x =>
      valOfFinVec (fun t : Fin (w x + w x) => valOfNat (wm x (r x t))) _root_.id)) :
    Gen Γ (fun x => gateListValOf (wm x) (Prop21.rootCopyB (ec x) (bb x) (r x))) :=
  have hPowLc : Small Γ (fun x => 2 ^ Lc x) :=
    Small.mono (Small.length_of_arr gEc.small) (fun x => by simp)
  have hW : Small Γ w := Small.mono (Small.length_of_arr gR.small) (fun x => by simp)
  let gPowLc : Gen Γ (fun x => valOfNat (2 ^ Lc x)) := congr (lenArr gEc) (fun x => by simp)
  let ctxB := finArgCtx Γ (fun x => 2 ^ Lc x) hPowLc
  have hWB : Small ctxB (fun z => w z.x) := by rcases hW with ⟨k, hk⟩; exact ⟨k, fun z => hk z.x⟩
  congr
    (flatMapArr (fun x => 2 ^ Lc x)
      (fun x j => (List.finRange (w x)).map fun l =>
        gateValOf (wm x) (Gate.toffoli (ec x (Prop21.bitsEquivFin (Lc x) j))
          (r x (Fin.natAdd (w x) l)) (bb x (Prop21.bitsEquivFin (Lc x) j, l))))
      gPowLc hPowLc
      (congr
        (tabulate (Γ := ctxB) (fun z => w z.x)
          (fun z l => gateValOf (wm z.x) (Gate.toffoli
            (ec z.x (Prop21.bitsEquivFin (Lc z.x) ⟨z.i, z.hi⟩))
            (r z.x (Fin.natAdd (w z.x) l))
            (bb z.x (Prop21.bitsEquivFin (Lc z.x) ⟨z.i, z.hi⟩, l))))
          (liftFin gW) hWB
          (let gEcW := getFinVec (liftFin (liftFin gEc)) (liftFin finIdx) (fun u => u.x.hi)
           let gRW := getFinVec (liftFin (liftFin gR))
             (addNat (liftFin (liftFin gW)) finIdx) (fun u => by have := u.hi; omega)
           let gBbIdx := addNat (mulNat (liftFin finIdx) (liftFin (liftFin gW))) finIdx
           have hBbLt : ∀ u : (finArgCtx ctxB (fun z => w z.x) hWB).X,
               u.x.i * w u.x.x + u.i < 2 ^ Lc u.x.x * w u.x.x := fun u => by
             have h1 := Nat.mul_le_mul_right (w u.x.x) u.x.hi
             rw [Nat.succ_mul] at h1; have := u.hi; omega
           let gBbW := getFinVec (liftFin (liftFin gBb)) gBbIdx hBbLt
           congr (gateTof gEcW gRW gBbW) (fun u => by
             have hWpos : 0 < w u.x.x := Nat.lt_of_le_of_lt (Nat.zero_le _) u.hi
             rw [eOut_eq_div_mod (Lc u.x.x) (w u.x.x) hWpos]
             have hdiv : (u.x.i * w u.x.x + u.i) / w u.x.x = u.x.i := by
               rw [Nat.add_comm, Nat.add_mul_div_right _ _ hWpos, Nat.div_eq_of_lt u.hi, zero_add]
             have hmod : (u.x.i * w u.x.x + u.i) % w u.x.x = u.i := by
               rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt u.hi]
             simp only [id_eq, Fin.natAdd_mk]
             congr 2; apply congrArg (bb u.x.x)
             exact Prod.ext (congrArg (Prop21.bitsEquivFin (Lc u.x.x)) (Fin.ext hdiv))
               (Fin.ext hmod))))
        (fun z => by simp [valOfFinVec, valOfList, List.ofFn_eq_map])))
    (fun x => by
      simp only [Prop21.rootCopyB, Prop21.rootCopyBTriples, allBits_eq_ofFn_bitsEquivFin,
        gateListValOf, valOfList, List.ofFn_eq_map, List.map_map, List.map_flatMap,
        List.flatMap_map, Function.comp_def, Circ.tofOf])

/-- Emit `gateListValOf (w x) (Prop21.rootGridPrep (er x) (ec x) (ba x) (bb x) (acc x) (r x) (F x))`
using `EmitKit.Gen.emitDfsPhase`, `Gen.hReg`, and `Gen.reverseArr`. -/
def emitRootGridPrep {Γ : GenCtx} {ι : Γ.X → Type*} {wm : ∀ x, ι x → ℕ}
    {Lr Lc w : Γ.X → ℕ}
    {er : ∀ x, Bits (Fin (Lr x)) → ι x} {ec : ∀ x, Bits (Fin (Lc x)) → ι x}
    {ba : ∀ x, Bits (Fin (Lr x)) × Fin (w x) → ι x}
    {bb : ∀ x, Bits (Fin (Lc x)) × Fin (w x) → ι x}
    {acc : ∀ x, ι x} {r : ∀ x, Fin (w x + w x) → ι x}
    {F : ∀ x, Bits (Fin (Lr x)) → Bits (Fin (Lc x)) → Matrix (Fin (w x)) (Fin (w x)) (ZMod 2)}
    (gW : Gen Γ (fun x => valOfNat (w x)))
    (gEr : Gen Γ (fun x =>
      valOfFinVec (fun i : Fin (2 ^ Lr x) =>
        valOfNat (wm x (er x (Prop21.bitsEquivFin (Lr x) i)))) _root_.id))
    (gEc : Gen Γ (fun x =>
      valOfFinVec (fun j : Fin (2 ^ Lc x) =>
        valOfNat (wm x (ec x (Prop21.bitsEquivFin (Lc x) j)))) _root_.id))
    (gBa : Gen Γ (fun x =>
      valOfFinVec (fun idx : Fin (2 ^ Lr x * w x) =>
        valOfNat (wm x (ba x (Prop21.eOut (Lr x) (w x) idx)))) _root_.id))
    (gBb : Gen Γ (fun x =>
      valOfFinVec (fun idx : Fin (2 ^ Lc x * w x) =>
        valOfNat (wm x (bb x (Prop21.eOut (Lc x) (w x) idx)))) _root_.id))
    (gAcc : Gen Γ (fun x => valOfNat (wm x (acc x))))
    (gR : Gen Γ (fun x =>
      valOfFinVec (fun t : Fin (w x + w x) => valOfNat (wm x (r x t))) _root_.id))
    (gFBig : Gen Γ (fun x => valOfZMod2RectMat (Prop21.rootGridMat (F x)))) :
    Gen Γ (fun x =>
      gateListValOf (wm x) (Prop21.rootGridPrep (er x) (ec x) (ba x) (bb x) (acc x) (r x) (F x))) :=
  let gCopy : Gen Γ (fun x =>
      gateListValOf (wm x) (Prop21.rootCopy (er x) (ec x) (ba x) (bb x) (r x))) :=
    congr (appendArr (emitRootCopyA gW gEr gBa gR) (emitRootCopyB gW gEc gBb gR)) (fun x => by
      simp [Prop21.rootCopy, gateListValOf, valOfList])
  let gHr := hReg gR
  let gA : Gen Γ (fun x => valOfNat (2 ^ Lr x * w x)) := congr (lenArr gBa) (fun x => by simp)
  let gB : Gen Γ (fun x => valOfNat (2 ^ Lc x * w x)) := congr (lenArr gBb) (fun x => by simp)
  let gPhase := emitDfsPhase gA gB gBa gBb gAcc gFBig
  bind gCopy (
    congr (appendArrB (appendArrB (appendArrB (liftBind gHr) bindVal) (liftBind gPhase))
      (reverseArr bindVal)) (fun x => by
      simp [Prop21.rootGridPrep, gateListValOf, valOfList, Function.comp_def]))

private def emitPolyConvStep {Γ : GenCtx} {u β t : Γ.X → ℕ}
    {w : ∀ x, Walsh.WG.Ww (u x) (β x) (t x) → ℕ}
    {j : ∀ x, Fin (2 * t x)}
    (gQ : Gen Γ (fun x => valOfNat (u x + β x)))
    (hQ : Small Γ (fun x => u x + β x))
    (gJ : Gen Γ (fun x => valOfNat (j x).1))
    (gData : Gen Γ (fun x =>
      valOfFinVec (fun b : Fin (u x + β x) =>
        valOfNat (w x (Walsh.WG.dataW (u x) (β x) (t x) b))) _root_.id))
    (gH : Gen Γ (fun x =>
      valOfFinVec (fun idx : Fin ((2 * t x + 1) * (u x + β x)) =>
        let p := finProdFinEquiv.symm idx
        valOfNat (w x (Walsh.WG.hW (u x) (β x) (t x) p.1 p.2))) _root_.id))
    (gC : Gen Γ (fun x =>
      valOfFinVec (fun idx : Fin ((2 * t x) * ((u x + β x) + (u x + β x))) =>
        let p := finProdFinEquiv.symm idx
        valOfNat (w x (Walsh.WG.cW (u x) (β x) (t x) p.1 p.2))) _root_.id)) :
    Gen Γ (fun x =>
      gateListValOf (w x) (Walsh.convL (Walsh.WG.dataW (u x) (β x) (t x))
        (Walsh.WG.hW (u x) (β x) (t x) ⟨(j x).1 + 1, by omega⟩)
        (Walsh.WG.cW (u x) (β x) (t x) (j x)))) :=
  let cI := finArgCtx Γ (fun x => u x + β x) hQ
  have hQI : Small cI (fun z => u z.x + β z.x) := by
    rcases hQ with ⟨k, hk⟩; exact ⟨k, fun z => hk z.x⟩
  let gQ2 := addNat gQ gQ
  congr
    (flatMapArrB (fun x => u x + β x)
      (fun x i => (List.finRange (u x + β x)).map fun j' =>
        gateValOf (w x) (Gate.toffoli
          (Walsh.WG.dataW (u x) (β x) (t x) i)
          (Walsh.WG.hW (u x) (β x) (t x) ⟨(j x).1 + 1, by omega⟩ j')
          (Walsh.WG.cW (u x) (β x) (t x) (j x) (Walsh.kIdx' i j'))))
      gQ hQ
      (congr
        (tabulate (Γ := cI) (fun z => u z.x + β z.x)
          (fun z j' =>
            gateValOf (w z.x) (Gate.toffoli
              (Walsh.WG.dataW (u z.x) (β z.x) (t z.x) ⟨z.i, z.hi⟩)
              (Walsh.WG.hW (u z.x) (β z.x) (t z.x) ⟨(j z.x).1 + 1, by omega⟩ j')
              (Walsh.WG.cW (u z.x) (β z.x) (t z.x) (j z.x) (Walsh.kIdx' ⟨z.i, z.hi⟩ j'))))
          (liftFin gQ) hQI
          (let gX := getFinVec (liftFin (liftFin gData)) (liftFin finIdx) (fun r => r.x.hi)
           let gHIdx := addNat (mulNat (addNat (liftFin (liftFin gJ)) (constNat 1))
             (liftFin (liftFin gQ))) finIdx
           have hHLt : ∀ r : (finArgCtx cI (fun z => u z.x + β z.x) hQI).X,
               ((j r.x.x).1 + 1) * (u r.x.x + β r.x.x) + r.i <
                 (2 * t r.x.x + 1) * (u r.x.x + β r.x.x) := fun r => by
             have h1 : (j r.x.x).1 + 1 < 2 * t r.x.x + 1 := Nat.succ_lt_succ (j r.x.x).2
             have hm := Nat.mul_le_mul_right (u r.x.x + β r.x.x) h1
             rw [Nat.succ_mul] at hm; have := r.hi; omega
           let gHW := getFinVec (liftFin (liftFin gH)) gHIdx hHLt
           let gCIdx := addNat (mulNat (liftFin (liftFin gJ)) (liftFin (liftFin gQ2)))
             (addNat (liftFin finIdx) finIdx)
           have hCLt : ∀ r : (finArgCtx cI (fun z => u z.x + β z.x) hQI).X,
               (j r.x.x).1 * ((u r.x.x + β r.x.x) + (u r.x.x + β r.x.x)) + (r.x.i + r.i) <
                 2 * t r.x.x * ((u r.x.x + β r.x.x) + (u r.x.x + β r.x.x)) := fun r => by
             have hm := Nat.mul_le_mul_right ((u r.x.x + β r.x.x) + (u r.x.x + β r.x.x)) (j r.x.x).2
             rw [Nat.succ_mul] at hm; have := r.x.hi; have := r.hi; omega
           let gCW := getFinVec (liftFin (liftFin gC)) gCIdx hCLt
           congr (gateTof gX gHW gCW) (fun r => by
             have hheq : (⟨((j r.x.x).1 + 1) * (u r.x.x + β r.x.x) + r.i, hHLt r⟩ :
                   Fin ((2 * t r.x.x + 1) * (u r.x.x + β r.x.x))) =
                 finProdFinEquiv (⟨(j r.x.x).1 + 1, Nat.succ_lt_succ (j r.x.x).2⟩, ⟨r.i, r.hi⟩) := by
               apply Fin.ext; simp [finProdFinEquiv_apply_val]; ring
             have hceq : (⟨(j r.x.x).1 * ((u r.x.x + β r.x.x) + (u r.x.x + β r.x.x)) +
                   (r.x.i + r.i), hCLt r⟩ :
                   Fin (2 * t r.x.x * ((u r.x.x + β r.x.x) + (u r.x.x + β r.x.x)))) =
                 finProdFinEquiv (j r.x.x, ⟨r.x.i + r.i, by have := r.x.hi; have := r.hi; omega⟩) := by
               apply Fin.ext; simp [finProdFinEquiv_apply_val]; ring
             simp only [id_eq, hheq, hceq, Equiv.symm_apply_apply, Walsh.kIdx'])))
        (fun z => by simp [valOfFinVec, valOfList, List.ofFn_eq_map])))
    (fun x => by
      simp [Walsh.convL, gateListValOf, valOfList, List.map_flatMap, List.map_map,
        Function.comp_def])

private def emitPolyRedStep {Γ : GenCtx} {u β t : Γ.X → ℕ}
    {w : ∀ x, Walsh.WG.Ww (u x) (β x) (t x) → ℕ}
    {j : ∀ x, Fin (2 * t x)}
    (gQ : Gen Γ (fun x => valOfNat (u x + β x)))
    (hQ : Small Γ (fun x => u x + β x))
    (gJ : Gen Γ (fun x => valOfNat (j x).1))
    (gRedMasks : Gen Γ (fun x =>
      valOfFinVec (fun k : Fin ((u x + β x) + (u x + β x)) =>
        valOfNat (CompilerMath.polyModMask (1 <<< k.1)
          (CompilerMath.minIrredMask (u x + β x)))) _root_.id))
    (gH : Gen Γ (fun x =>
      valOfFinVec (fun idx : Fin ((2 * t x + 1) * (u x + β x)) =>
        let p := finProdFinEquiv.symm idx
        valOfNat (w x (Walsh.WG.hW (u x) (β x) (t x) p.1 p.2))) _root_.id))
    (gC : Gen Γ (fun x =>
      valOfFinVec (fun idx : Fin ((2 * t x) * ((u x + β x) + (u x + β x))) =>
        let p := finProdFinEquiv.symm idx
        valOfNat (w x (Walsh.WG.cW (u x) (β x) (t x) p.1 p.2))) _root_.id)) :
    Gen Γ (fun x =>
      gateListValOf (w x) (polyRedL
        (Walsh.WG.cW (u x) (β x) (t x) (j x))
        (Walsh.WG.hW (u x) (β x) (t x) ⟨(j x).1, by omega⟩))) :=
  have hQ2 : Small Γ (fun x => (u x + β x) + (u x + β x)) := Small.add hQ hQ
  let gQ2 := addNat gQ gQ
  let rK := finArgCtx Γ (fun x => (u x + β x) + (u x + β x)) hQ2
  have hQK : Small rK (fun z => u z.x + β z.x) := by
    rcases hQ with ⟨k, hk⟩; exact ⟨k, fun z => hk z.x⟩
  congr
    (flatMapArrB (fun x => (u x + β x) + (u x + β x))
      (fun x k => (List.finRange (u x + β x)).flatMap fun b =>
        if CompilerMath.kfRedCol (u x + β x) b k then
          [gateValOf (w x) (Gate.cnot
            (Walsh.WG.cW (u x) (β x) (t x) (j x) k)
            (Walsh.WG.hW (u x) (β x) (t x) ⟨(j x).1, by omega⟩ b))]
        else [])
      gQ2 hQ2
      (flatMapArrB (Γ := rK) (fun z => u z.x + β z.x)
        (fun z b =>
          if CompilerMath.kfRedCol (u z.x + β z.x) b ⟨z.i, z.hi⟩ then
            [gateValOf (w z.x) (Gate.cnot
              (Walsh.WG.cW (u z.x) (β z.x) (t z.x) (j z.x) ⟨z.i, z.hi⟩)
              (Walsh.WG.hW (u z.x) (β z.x) (t z.x) ⟨(j z.x).1, by omega⟩ b))]
          else [])
        (liftFin gQ) hQK
        (let gMask := getFinVec (liftFin (liftFin gRedMasks)) (liftFin finIdx) (fun r => r.x.hi)
         let gBit := testBitNat gMask finIdx
         let gCIdx := addNat (mulNat (liftFin (liftFin gJ)) (liftFin (liftFin gQ2)))
           (liftFin finIdx)
         have hCLt : ∀ r : (finArgCtx rK (fun z => u z.x + β z.x) hQK).X,
             (j r.x.x).1 * ((u r.x.x + β r.x.x) + (u r.x.x + β r.x.x)) + r.x.i <
               2 * t r.x.x * ((u r.x.x + β r.x.x) + (u r.x.x + β r.x.x)) := fun r => by
           have hm := Nat.mul_le_mul_right ((u r.x.x + β r.x.x) + (u r.x.x + β r.x.x)) (j r.x.x).2
           rw [Nat.succ_mul] at hm; have := r.x.hi; omega
         let gHIdx := addNat (mulNat (liftFin (liftFin gJ)) (liftFin (liftFin gQ))) finIdx
         have hHLt : ∀ r : (finArgCtx rK (fun z => u z.x + β z.x) hQK).X,
             (j r.x.x).1 * (u r.x.x + β r.x.x) + r.i <
               (2 * t r.x.x + 1) * (u r.x.x + β r.x.x) := fun r => by
           have h1 : (j r.x.x).1 < 2 * t r.x.x + 1 := Nat.lt_succ_of_lt (j r.x.x).2
           have hm := Nat.mul_le_mul_right (u r.x.x + β r.x.x) h1
           rw [Nat.succ_mul] at hm; have := r.hi; omega
         let gCW := getFinVec (liftFin (liftFin gC)) gCIdx hCLt
         let gHW := getFinVec (liftFin (liftFin gH)) gHIdx hHLt
         congr (ite gBit (arr1 (gateCnot gCW gHW)) emptyArr) (fun r => by
           have hceq : (⟨(j r.x.x).1 * ((u r.x.x + β r.x.x) + (u r.x.x + β r.x.x)) + r.x.i,
                 hCLt r⟩ : Fin (2 * t r.x.x * ((u r.x.x + β r.x.x) + (u r.x.x + β r.x.x)))) =
               finProdFinEquiv (j r.x.x, ⟨r.x.i, r.x.hi⟩) := by
             apply Fin.ext; simp [finProdFinEquiv_apply_val]; ring
           have hheq : (⟨(j r.x.x).1 * (u r.x.x + β r.x.x) + r.i, hHLt r⟩ :
                 Fin ((2 * t r.x.x + 1) * (u r.x.x + β r.x.x))) =
               finProdFinEquiv (⟨(j r.x.x).1, Nat.lt_succ_of_lt (j r.x.x).2⟩, ⟨r.i, r.hi⟩) := by
             apply Fin.ext; simp [finProdFinEquiv_apply_val]; ring
           simp only [CompilerMath.kfRedCol, id_eq, hceq, hheq, Equiv.symm_apply_apply]
           split_ifs <;> rfl))))
    (fun x => by
      simp only [polyRedL, gateListValOf, valOfList, List.map_flatMap]
      congr 1; apply List.flatMap_congr; intro k _
      apply List.flatMap_congr; intro b _
      cases CompilerMath.kfRedCol (u x + β x) b k <;> rfl)

private def emitPolyAddStep {Γ : GenCtx} {u β t : Γ.X → ℕ}
    {w : ∀ x, Walsh.WG.Ww (u x) (β x) (t x) → ℕ}
    {ℓ : ∀ x, Fin (8 * t x + 1)} {j : ∀ x, Fin (2 * t x)}
    (gQ : Gen Γ (fun x => valOfNat (u x + β x)))
    (hQ : Small Γ (fun x => u x + β x))
    (g2T : Gen Γ (fun x => valOfNat (2 * t x)))
    (gEll : Gen Γ (fun x => valOfNat (ℓ x).1))
    (gJ : Gen Γ (fun x => valOfNat (j x).1))
    (gSeed : Gen Γ (fun x =>
      valOfFinVec (fun i : Fin (Walsh.WG.rW (u x) (β x) (t x)) =>
        valOfNat (w x (.inl (.inr (.inl i))))) _root_.id))
    (gH : Gen Γ (fun x =>
      valOfFinVec (fun idx : Fin ((2 * t x + 1) * (u x + β x)) =>
        let p := finProdFinEquiv.symm idx
        valOfNat (w x (Walsh.WG.hW (u x) (β x) (t x) p.1 p.2))) _root_.id)) :
    Gen Γ (fun x =>
      gateListValOf (w x) (Walsh.addL
        (Walsh.WG.seedW (u x) (β x) (t x) (ℓ x) (j x))
        (Walsh.WG.hW (u x) (β x) (t x) ⟨(j x).1, by omega⟩))) :=
  congr
    (tabulate (fun x => u x + β x)
      (fun x b =>
        gateValOf (w x) (Gate.cnot
          (Walsh.WG.seedW (u x) (β x) (t x) (ℓ x) (j x) b)
          (Walsh.WG.hW (u x) (β x) (t x) ⟨(j x).1, by omega⟩ b)))
      gQ hQ
      (let gSIdx := addNat
         (addNat (mulNat (liftFin gEll) (mulNat (liftFin g2T) (liftFin gQ)))
           (mulNat (liftFin gJ) (liftFin gQ)))
         finIdx
       have hSLt : ∀ r : (finArgCtx Γ (fun x => u x + β x) hQ).X,
           (ℓ r.x).1 * (2 * t r.x * (u r.x + β r.x)) +
             (j r.x).1 * (u r.x + β r.x) + r.i <
             Walsh.WG.rW (u r.x) (β r.x) (t r.x) := fun r => by
         let b : Fin (u r.x + β r.x) := ⟨r.i, r.hi⟩
         have hv := Walsh.seedIdx_val (ℓ r.x) (j r.x) b
         have hlt := (Walsh.seedIdx (ℓ r.x) (j r.x) b).2
         simpa [Walsh.WG.rW, b, hv] using hlt
       let gSW := getFinVec (liftFin gSeed) gSIdx hSLt
       let gHIdx := addNat (mulNat (liftFin gJ) (liftFin gQ)) finIdx
       have hHLt : ∀ r : (finArgCtx Γ (fun x => u x + β x) hQ).X,
           (j r.x).1 * (u r.x + β r.x) + r.i < (2 * t r.x + 1) * (u r.x + β r.x) := fun r => by
         have h1 : (j r.x).1 < 2 * t r.x + 1 := Nat.lt_succ_of_lt (j r.x).2
         have hm := Nat.mul_le_mul_right (u r.x + β r.x) h1
         rw [Nat.succ_mul] at hm; have := r.hi; omega
       let gHW := getFinVec (liftFin gH) gHIdx hHLt
       congr (gateCnot gSW gHW) (fun r => by
         let b : Fin (u r.x + β r.x) := ⟨r.i, r.hi⟩
         have hseq : (⟨(ℓ r.x).1 * (2 * t r.x * (u r.x + β r.x)) +
               (j r.x).1 * (u r.x + β r.x) + r.i, hSLt r⟩ :
               Fin (Walsh.WG.rW (u r.x) (β r.x) (t r.x))) =
             Walsh.seedIdx (ℓ r.x) (j r.x) b := by
           apply Fin.ext; simpa [b] using (Walsh.seedIdx_val (ℓ r.x) (j r.x) b).symm
         have hheq : (⟨(j r.x).1 * (u r.x + β r.x) + r.i, hHLt r⟩ :
               Fin ((2 * t r.x + 1) * (u r.x + β r.x))) =
             finProdFinEquiv (⟨(j r.x).1, Nat.lt_succ_of_lt (j r.x).2⟩, b) := by
           apply Fin.ext; simp [finProdFinEquiv_apply_val, b]; ring
         simp only [Walsh.WG.seedW, id_eq, hseq, hheq, Equiv.symm_apply_apply, b])))
    (fun x => by
      simp [Walsh.addL, gateListValOf, valOfFinVec, valOfList, List.ofFn_eq_map,
        List.map_map, Function.comp_def])

private def emitPolyEvLayer {Γ : GenCtx} {u β t : Γ.X → ℕ}
    {w : ∀ x, Walsh.WG.Ww (u x) (β x) (t x) → ℕ}
    {ℓ : ∀ x, Fin (8 * t x + 1)}
    (gQ : Gen Γ (fun x => valOfNat (u x + β x)))
    (hQ : Small Γ (fun x => u x + β x))
    (g2T : Gen Γ (fun x => valOfNat (2 * t x)))
    (h2T : Small Γ (fun x => 2 * t x))
    (gEll : Gen Γ (fun x => valOfNat (ℓ x).1))
    (gRedMasks : Gen Γ (fun x =>
      valOfFinVec (fun k : Fin ((u x + β x) + (u x + β x)) =>
        valOfNat (CompilerMath.polyModMask (1 <<< k.1)
          (CompilerMath.minIrredMask (u x + β x)))) _root_.id))
    (gSeed : Gen Γ (fun x =>
      valOfFinVec (fun i : Fin (Walsh.WG.rW (u x) (β x) (t x)) =>
        valOfNat (w x (.inl (.inr (.inl i))))) _root_.id))
    (gData : Gen Γ (fun x =>
      valOfFinVec (fun b : Fin (u x + β x) =>
        valOfNat (w x (Walsh.WG.dataW (u x) (β x) (t x) b))) _root_.id))
    (gH : Gen Γ (fun x =>
      valOfFinVec (fun idx : Fin ((2 * t x + 1) * (u x + β x)) =>
        let p := finProdFinEquiv.symm idx
        valOfNat (w x (Walsh.WG.hW (u x) (β x) (t x) p.1 p.2))) _root_.id))
    (gC : Gen Γ (fun x =>
      valOfFinVec (fun idx : Fin ((2 * t x) * ((u x + β x) + (u x + β x))) =>
        let p := finProdFinEquiv.symm idx
        valOfNat (w x (Walsh.WG.cW (u x) (β x) (t x) p.1 p.2))) _root_.id)) :
    Gen Γ (fun x => gateListValOf (w x) (CompileV3.polyEvW (u x) (β x) (t x) (ℓ x))) :=
  let stepCtx := finArgCtx Γ (fun x => 2 * t x) h2T
  have hQS : Small stepCtx (fun z => u z.x + β z.x) := by
    rcases hQ with ⟨k, hk⟩; exact ⟨k, fun z => hk z.x⟩
  let jFn : ∀ z : stepCtx.X, Fin (2 * t z.x) := fun z => ⟨2 * t z.x - 1 - z.i, by have := z.hi; omega⟩
  let gJ : Gen stepCtx (fun z => valOfNat (jFn z).1) :=
    subNat (subNat (liftFin g2T) (constNat 1)) finIdx
  let gConv := emitPolyConvStep (Γ := stepCtx) (j := jFn)
    (liftFin gQ) hQS gJ (liftFin gData) (liftFin gH) (liftFin gC)
  let gRed := emitPolyRedStep (Γ := stepCtx) (j := jFn)
    (liftFin gQ) hQS gJ (liftFin gRedMasks) (liftFin gH) (liftFin gC)
  let gAdd := emitPolyAddStep (Γ := stepCtx) (ℓ := fun z => ℓ z.x) (j := jFn)
    (liftFin gQ) hQS (liftFin g2T) (liftFin gEll) gJ (liftFin gSeed) (liftFin gH)
  congr
    (flatMapArrB (fun x => 2 * t x)
      (fun x step =>
        let j : Fin (2 * t x) := ⟨2 * t x - 1 - step.1, by omega⟩
        (polyMulAddL (Walsh.WG.dataW (u x) (β x) (t x))
          (Walsh.WG.hW (u x) (β x) (t x) ⟨j.1 + 1, by omega⟩)
          (Walsh.WG.cW (u x) (β x) (t x) j)
          (Walsh.WG.hW (u x) (β x) (t x) ⟨j.1, by omega⟩)
          (Walsh.WG.seedW (u x) (β x) (t x) (ℓ x) j)).map (gateValOf (w x)))
      g2T h2T
      (congr (appendArrB gConv (appendArrB gRed gAdd)) (fun z => by
        simp [polyMulAddL, jFn])))
    (fun x => by
      simp only [CompileV3.polyEvW, polyEvL_eq_flatMap, gateListValOf, valOfList,
        List.map_flatMap])

private def emitPolySgW {Γ : GenCtx} {u β t : Γ.X → ℕ} (hq : ∀ x, u x + β x ≠ 0)
    {w : ∀ x, Walsh.WG.Ww (u x) (β x) (t x) → ℕ}
    {ℓ : ∀ x, Fin (8 * t x + 1)} (k : Fin 2)
    (gQ : Gen Γ (fun x => valOfNat (u x + β x)))
    (hQ : Small Γ (fun x => u x + β x))
    (g2T : Gen Γ (fun x => valOfNat (2 * t x)))
    (h2T : Small Γ (fun x => 2 * t x))
    (gEll : Gen Γ (fun x => valOfNat (ℓ x).1))
    (gRedMasks : Gen Γ (fun x =>
      valOfFinVec (fun r : Fin ((u x + β x) + (u x + β x)) =>
        valOfNat (CompilerMath.polyModMask (1 <<< r.1)
          (CompilerMath.minIrredMask (u x + β x)))) _root_.id))
    (gSeed : Gen Γ (fun x =>
      valOfFinVec (fun i : Fin (Walsh.WG.rW (u x) (β x) (t x)) =>
        valOfNat (w x (.inl (.inr (.inl i))))) _root_.id))
    (gData : Gen Γ (fun x =>
      valOfFinVec (fun b : Fin (u x + β x) =>
        valOfNat (w x (Walsh.WG.dataW (u x) (β x) (t x) b))) _root_.id))
    (gEn : Gen Γ (fun x =>
      valOfFinVec (fun m : Fin 2 => valOfNat (w x (Walsh.WG.enW (u x) (β x) (t x) m))) _root_.id))
    (gH : Gen Γ (fun x =>
      valOfFinVec (fun idx : Fin ((2 * t x + 1) * (u x + β x)) =>
        let p := finProdFinEquiv.symm idx
        valOfNat (w x (Walsh.WG.hW (u x) (β x) (t x) p.1 p.2))) _root_.id))
    (gC : Gen Γ (fun x =>
      valOfFinVec (fun idx : Fin ((2 * t x) * ((u x + β x) + (u x + β x))) =>
        let p := finProdFinEquiv.symm idx
        valOfNat (w x (Walsh.WG.cW (u x) (β x) (t x) p.1 p.2))) _root_.id)) :
    Gen Γ (fun x => gateListValOf (w x) (CompileV3.polySgW (u x) (β x) (t x) (hq x) (ℓ x) k)) :=
  let gEv := emitPolyEvLayer (ℓ := ℓ) gQ hQ g2T h2T gEll gRedMasks gSeed gData gH gC
  let gEnK : Gen Γ (fun x => valOfNat (w x (Walsh.WG.enW (u x) (β x) (t x) k))) :=
    congr (getFinVec gEn (constNat k.1) (fun _ => k.2)) (fun _ => by simp)
  let gH00 : Gen Γ (fun x =>
      valOfNat (w x (Walsh.WG.hW (u x) (β x) (t x) 0 (Walsh.WG.bit0 (u x) (β x) (hq x))))) :=
    congr
      (getFinVec gH (constNat 0) (fun x =>
        Nat.mul_pos (Nat.succ_pos _) (Nat.pos_of_ne_zero (hq x))))
      (fun x => by
        have h0 : (⟨0, Nat.mul_pos (Nat.succ_pos _) (Nat.pos_of_ne_zero (hq x))⟩ :
              Fin ((2 * t x + 1) * (u x + β x))) =
            finProdFinEquiv (0, Walsh.WG.bit0 (u x) (β x) (hq x)) := by
          apply Fin.ext; simp [finProdFinEquiv_apply_val, Walsh.WG.bit0]
        simp only [id_eq, h0, Equiv.symm_apply_apply])
  bind gEv (
    congr (appendArrB (appendArrB bindVal (arr1 (gateCz (liftBind gEnK) (liftBind gH00))))
      (reverseArr bindVal)) (fun x => by
      simp [CompileV3.polySgW, gateListValOf, valOfList]))

private def emitPolyStepW {Γ : GenCtx} {u β t : Γ.X → ℕ} (hq : ∀ x, u x + β x ≠ 0)
    {w : ∀ x, Walsh.WG.Ww (u x) (β x) (t x) → ℕ}
    {ℓ : ∀ x, Fin (8 * t x + 1)}
    (gQ : Gen Γ (fun x => valOfNat (u x + β x)))
    (hQ : Small Γ (fun x => u x + β x))
    (g2T : Gen Γ (fun x => valOfNat (2 * t x)))
    (h2T : Small Γ (fun x => 2 * t x))
    (g8T : Gen Γ (fun x => valOfNat (8 * t x)))
    (gEll : Gen Γ (fun x => valOfNat (ℓ x).1))
    (gRedMasks : Gen Γ (fun x =>
      valOfFinVec (fun r : Fin ((u x + β x) + (u x + β x)) =>
        valOfNat (CompilerMath.polyModMask (1 <<< r.1)
          (CompilerMath.minIrredMask (u x + β x)))) _root_.id))
    (gSeed : Gen Γ (fun x =>
      valOfFinVec (fun i : Fin (Walsh.WG.rW (u x) (β x) (t x)) =>
        valOfNat (w x (.inl (.inr (.inl i))))) _root_.id))
    (gData : Gen Γ (fun x =>
      valOfFinVec (fun b : Fin (u x + β x) =>
        valOfNat (w x (Walsh.WG.dataW (u x) (β x) (t x) b))) _root_.id))
    (gEn : Gen Γ (fun x =>
      valOfFinVec (fun m : Fin 2 => valOfNat (w x (Walsh.WG.enW (u x) (β x) (t x) m))) _root_.id))
    (gH : Gen Γ (fun x =>
      valOfFinVec (fun idx : Fin ((2 * t x + 1) * (u x + β x)) =>
        let p := finProdFinEquiv.symm idx
        valOfNat (w x (Walsh.WG.hW (u x) (β x) (t x) p.1 p.2))) _root_.id))
    (gC : Gen Γ (fun x =>
      valOfFinVec (fun idx : Fin ((2 * t x) * ((u x + β x) + (u x + β x))) =>
        let p := finProdFinEquiv.symm idx
        valOfNat (w x (Walsh.WG.cW (u x) (β x) (t x) p.1 p.2))) _root_.id)) :
    Gen Γ (fun x => gateListValOf (w x) (CompileV3.polyStepW (u x) (β x) (t x) (hq x) (ℓ x))) :=
  let gRevEll : Gen Γ (fun x => valOfNat (ℓ x).rev.1) :=
    congr (subNat g8T gEll) (fun x => by simp [Fin.val_rev])
  let gSg0 := emitPolySgW hq (ℓ := ℓ) 0 gQ hQ g2T h2T gEll gRedMasks gSeed gData gEn gH gC
  let gSg1 := emitPolySgW hq (ℓ := fun x => (ℓ x).rev) 1 gQ hQ g2T h2T gRevEll
    gRedMasks gSeed gData gEn gH gC
  congr (appendArrB gSg0 gSg1) (fun x => by
    simp [CompileV3.polyStepW, gateListValOf, valOfList])

/-- Raw `CompileV3.polyFullW` emitter on arbitrary wire map `w : Walsh.WG.Ww u β t → ℕ`,
taking `irredMask = CompilerMath.minIrredMask (u + β)` as input and precomputing the
`2 * (u + β)` reduction masks once via `EmitKit.Gen.polyModMask`. -/
def emitPolyFullWRaw {Γ : GenCtx} {u β t : Γ.X → ℕ} (hq : ∀ x, u x + β x ≠ 0)
    {w : ∀ x, Walsh.WG.Ww (u x) (β x) (t x) → ℕ}
    (gU : Gen Γ (fun x => valOfNat (u x)))
    (gBeta : Gen Γ (fun x => valOfNat (β x)))
    (gT : Gen Γ (fun x => valOfNat (t x)))
    (hT : Small Γ t)
    (gIrredMask : Gen Γ (fun x => valOfNat (CompilerMath.minIrredMask (u x + β x))))
    (gMu : Gen Γ (fun x =>
      valOfFinVec (fun k : Fin 2 => valOfNat (w x (Walsh.WG.muW (u x) (β x) (t x) k))) _root_.id))
    (gSeed : Gen Γ (fun x =>
      valOfFinVec (fun i : Fin (Walsh.WG.rW (u x) (β x) (t x)) =>
        valOfNat (w x (.inl (.inr (.inl i))))) _root_.id))
    (gData : Gen Γ (fun x =>
      valOfFinVec (fun b : Fin (u x + β x) =>
        valOfNat (w x (Walsh.WG.dataW (u x) (β x) (t x) b))) _root_.id))
    (gEn : Gen Γ (fun x =>
      valOfFinVec (fun k : Fin 2 => valOfNat (w x (Walsh.WG.enW (u x) (β x) (t x) k))) _root_.id))
    (gH : Gen Γ (fun x =>
      valOfFinVec (fun idx : Fin ((2 * t x + 1) * (u x + β x)) =>
        let p := finProdFinEquiv.symm idx
        valOfNat (w x (Walsh.WG.hW (u x) (β x) (t x) p.1 p.2))) _root_.id))
    (gC : Gen Γ (fun x =>
      valOfFinVec (fun idx : Fin ((2 * t x) * ((u x + β x) + (u x + β x))) =>
        let p := finProdFinEquiv.symm idx
        valOfNat (w x (Walsh.WG.cW (u x) (β x) (t x) p.1 p.2))) _root_.id)) :
    Gen Γ (fun x => gateListValOf (w x) (CompileV3.polyFullW (u x) (β x) (t x) (hq x))) :=
  have hQ : Small Γ (fun x => u x + β x) :=
    Small.mono (Small.length_of_arr gData.small) (fun x => by simp)
  have hQ2 : Small Γ (fun x => (u x + β x) + (u x + β x)) := Small.add hQ hQ
  let gQ : Gen Γ (fun x => valOfNat (u x + β x)) := addNat gU gBeta
  let gQ2 : Gen Γ (fun x => valOfNat ((u x + β x) + (u x + β x))) := addNat gQ gQ
  let redCtx := finArgCtx Γ (fun x => (u x + β x) + (u x + β x)) hQ2
  have hKSmall : Small redCtx (fun z => z.i) := by
    rcases hQ2 with ⟨k, hk⟩; exact ⟨k, fun z => le_trans (le_of_lt z.hi) (hk z.x)⟩
  let gRedMasks : Gen Γ (fun x =>
      valOfFinVec (fun k : Fin ((u x + β x) + (u x + β x)) =>
        valOfNat (CompilerMath.polyModMask (1 <<< k.1)
          (CompilerMath.minIrredMask (u x + β x)))) _root_.id) :=
    congr
      (tabulate (fun x => (u x + β x) + (u x + β x))
        (fun x k => valOfNat (CompilerMath.polyModMask (1 <<< k.1)
          (CompilerMath.minIrredMask (u x + β x))))
        gQ2 hQ2
        (congr
          (polyModMask (shiftLNat (constNat 1) finIdx hKSmall) (liftFin gIrredMask))
          (fun z => by simp [Nat.shiftLeft_eq])))
      (fun x => by simp [valOfFinVec, valOfList])
  let gPack := pair (pair gRedMasks gSeed) (pair gData (pair gH gC))
  bind gPack (
    let BΓ := bindCtx Γ gPack.small
    have hQB : Small BΓ (fun x => u x + β x) := by rcases hQ with ⟨k, hk⟩; exact ⟨k, fun x => hk x⟩
    have hTB : Small BΓ t := by rcases hT with ⟨k, hk⟩; exact ⟨k, fun x => hk x⟩
    have h2TB : Small BΓ (fun x => 2 * t x) := Small.of_le_mul 2 hTB (fun _ => le_rfl)
    have h8TB : Small BΓ (fun x => 8 * t x) := Small.of_le_mul 8 hTB (fun _ => le_rfl)
    let gQB := liftBind gQ
    let gTB := liftBind gT
    let g2TB := mulNat (constNat 2) gTB
    let g8TB := mulNat (constNat 8) gTB
    let gMuB := liftBind gMu
    let gEnB := liftBind gEn
    let gRedB : Gen BΓ (fun x =>
        valOfFinVec (fun k : Fin ((u x + β x) + (u x + β x)) =>
          valOfNat (CompilerMath.polyModMask (1 <<< k.1)
            (CompilerMath.minIrredMask (u x + β x)))) _root_.id) := fst (fst bindVal)
    let gSeedB : Gen BΓ (fun x =>
        valOfFinVec (fun i : Fin (Walsh.WG.rW (u x) (β x) (t x)) =>
          valOfNat (w x (.inl (.inr (.inl i))))) _root_.id) := snd (fst bindVal)
    let gDataB : Gen BΓ (fun x =>
        valOfFinVec (fun b : Fin (u x + β x) =>
          valOfNat (w x (Walsh.WG.dataW (u x) (β x) (t x) b))) _root_.id) := fst (snd bindVal)
    let gHB : Gen BΓ (fun x =>
        valOfFinVec (fun idx : Fin ((2 * t x + 1) * (u x + β x)) =>
          let p := finProdFinEquiv.symm idx
          valOfNat (w x (Walsh.WG.hW (u x) (β x) (t x) p.1 p.2))) _root_.id) := fst (snd (snd bindVal))
    let gCB : Gen BΓ (fun x =>
        valOfFinVec (fun idx : Fin ((2 * t x) * ((u x + β x) + (u x + β x))) =>
          let p := finProdFinEquiv.symm idx
          valOfNat (w x (Walsh.WG.cW (u x) (β x) (t x) p.1 p.2))) _root_.id) := snd (snd (snd bindVal))
    let gStep0 := emitPolyStepW (Γ := BΓ) hq (ℓ := fun _ => 0)
      gQB hQB g2TB h2TB g8TB (constNat 0) gRedB gSeedB gDataB gEnB gHB gCB
    let gHData := hReg gDataB
    let tailCtx := finArgCtx BΓ (fun x => 8 * t x) h8TB
    have hQT : Small tailCtx (fun z => u z.x + β z.x) := by
      rcases hQB with ⟨k, hk⟩; exact ⟨k, fun z => hk z.x⟩
    have h2TT : Small tailCtx (fun z => 2 * t z.x) := by
      rcases h2TB with ⟨k, hk⟩; exact ⟨k, fun z => hk z.x⟩
    let gStepSucc := emitPolyStepW (Γ := tailCtx) (fun z => hq z.x)
      (ℓ := fun z => (⟨z.i, z.hi⟩ : Fin (8 * t z.x)).succ)
      (liftFin gQB) hQT (liftFin g2TB) h2TT (liftFin g8TB) (addNat finIdx (constNat 1))
      (liftFin gRedB) (liftFin gSeedB) (liftFin gDataB) (liftFin gEnB) (liftFin gHB) (liftFin gCB)
    let gBodyTail := flatMapArrB (Γ := BΓ) (fun x => 8 * t x)
      (fun x i => (Circ.hReg (Walsh.WG.dataW (u x) (β x) (t x)) ++
        CompileV3.polyStepW (u x) (β x) (t x) (hq x) i.succ).map (gateValOf (w x)))
      g8TB h8TB
      (congr (appendArrB (liftFin gHData) gStepSucc) (fun z => by
        simp))
    let gBody : Gen BΓ (fun x =>
        gateListValOf (w x) (CompileV3.polyBodyW (u x) (β x) (t x) (hq x))) :=
      congr (appendArrB gStep0 gBodyTail) (fun x => by
        simp only [CompileV3.polyBodyW, zigC_of_succ, gateListValOf, valOfList, List.map_append,
          List.map_flatMap])
    let gm0 := getFinVec gMuB (constNat 0) (fun _ => by decide)
    let gm1 := getFinVec gMuB (constNat 1) (fun _ => by decide)
    let ge0 := getFinVec gEnB (constNat 0) (fun _ => by decide)
    let ge1 := getFinVec gEnB (constNat 1) (fun _ => by decide)
    let gEnc : Gen BΓ (fun x =>
        gateListValOf (w x) (Walsh.WG.encW (u x) (β x) (t x))) :=
      congr (arr4 (gateCnot gm0 ge0) (gateTof gm0 gm1 ge0)
        (gateCnot gm1 ge1) (gateTof gm0 gm1 ge1)) (fun _ => rfl)
    congr (appendArrB (appendArrB gEnc gBody) (reverseArr gEnc)) (fun x => by
      simp [CompileV3.polyFullW, gateListValOf, valOfList]))

/-- Emit `gateListValOf (w x) (((CompileV3.polyFullW (u x) (β x) (t x) (hq x)).map (Gate.map (φ x))).flatMap Gate.legal)`
for any ambient wire type `ι x`, placement `φ x : Walsh.WG.Ww (u x) (β x) (t x) → ι x`, and
injective wire numbering `w x : ι x → ℕ`. -/
def emitPolyFullW {Γ : GenCtx} {ι : Γ.X → Type*} [∀ x, DecidableEq (ι x)]
    {w : ∀ x, ι x → ℕ} (hw : ∀ x, Function.Injective (w x))
    {u β t : Γ.X → ℕ} (hq : ∀ x, u x + β x ≠ 0)
    (φ : ∀ x, Walsh.WG.Ww (u x) (β x) (t x) → ι x)
    (gU : Gen Γ (fun x => valOfNat (u x)))
    (gBeta : Gen Γ (fun x => valOfNat (β x)))
    (gT : Gen Γ (fun x => valOfNat (t x)))
    (hT : Small Γ t)
    (gIrredMask : Gen Γ (fun x => valOfNat (CompilerMath.minIrredMask (u x + β x))))
    (gMu : Gen Γ (fun x =>
      valOfFinVec (fun k : Fin 2 =>
        valOfNat (w x (φ x (Walsh.WG.muW (u x) (β x) (t x) k)))) _root_.id))
    (gSeed : Gen Γ (fun x =>
      valOfFinVec (fun i : Fin (Walsh.WG.rW (u x) (β x) (t x)) =>
        valOfNat (w x (φ x (.inl (.inr (.inl i)))))) _root_.id))
    (gData : Gen Γ (fun x =>
      valOfFinVec (fun b : Fin (u x + β x) =>
        valOfNat (w x (φ x (Walsh.WG.dataW (u x) (β x) (t x) b)))) _root_.id))
    (gEn : Gen Γ (fun x =>
      valOfFinVec (fun k : Fin 2 =>
        valOfNat (w x (φ x (Walsh.WG.enW (u x) (β x) (t x) k)))) _root_.id))
    (gH : Gen Γ (fun x =>
      valOfFinVec (fun idx : Fin ((2 * t x + 1) * (u x + β x)) =>
        let p := finProdFinEquiv.symm idx
        valOfNat (w x (φ x (Walsh.WG.hW (u x) (β x) (t x) p.1 p.2)))) _root_.id))
    (gC : Gen Γ (fun x =>
      valOfFinVec (fun idx : Fin ((2 * t x) * ((u x + β x) + (u x + β x))) =>
        let p := finProdFinEquiv.symm idx
        valOfNat (w x (φ x (Walsh.WG.cW (u x) (β x) (t x) p.1 p.2)))) _root_.id)) :
    Gen Γ (fun x =>
      gateListValOf (w x)
        (((CompileV3.polyFullW (u x) (β x) (t x) (hq x)).map (Gate.map (φ x))).flatMap Gate.legal)) :=
  let gRaw : Gen Γ (fun x =>
      gateListValOf (w x) ((CompileV3.polyFullW (u x) (β x) (t x) (hq x)).map (Gate.map (φ x)))) :=
    congr
      (emitPolyFullWRaw (w := fun x v => w x (φ x v)) hq gU gBeta gT hT gIrredMask
        gMu gSeed gData gEn gH gC)
      (fun x => (gateListValOf_map (w x) (φ x) _).symm)
  bind gRaw (legalList (Γ := bindCtx Γ gRaw.small) hw bindVal)

/-- Emit `gateListValOf (w x) (CompileV3.polyFullWFin (u x) (β x) (t x) (hq x))` directly on
`Walsh.WG.Pw u β t ⊕ Fin ((6 * t + 1) * (u + β) + 2)` by slicing the `Fin` scratch array. -/
def emitPolyFullWFin {Γ : GenCtx} {u β t : Γ.X → ℕ} (hq : ∀ x, u x + β x ≠ 0)
    {w : ∀ x, Walsh.WG.Pw (u x) (β x) (t x) ⊕ Fin ((6 * t x + 1) * (u x + β x) + 2) → ℕ}
    (hw : ∀ x, Function.Injective (w x))
    (gU : Gen Γ (fun x => valOfNat (u x)))
    (gBeta : Gen Γ (fun x => valOfNat (β x)))
    (gT : Gen Γ (fun x => valOfNat (t x)))
    (hT : Small Γ t)
    (gIrredMask : Gen Γ (fun x => valOfNat (CompilerMath.minIrredMask (u x + β x))))
    (gMu : Gen Γ (fun x =>
      valOfFinVec (fun k : Fin 2 => valOfNat (w x (.inl (.inl k)))) _root_.id))
    (gSeed : Gen Γ (fun x =>
      valOfFinVec (fun i : Fin (Walsh.WG.rW (u x) (β x) (t x)) =>
        valOfNat (w x (.inl (.inr (.inl i))))) _root_.id))
    (gData : Gen Γ (fun x =>
      valOfFinVec (fun b : Fin (u x + β x) =>
        valOfNat (w x (.inl (Walsh.WG.dataP (u x) (β x) (t x) b)))) _root_.id))
    (gSw : Gen Γ (fun x =>
      valOfFinVec (fun s : Fin ((6 * t x + 1) * (u x + β x) + 2) =>
        valOfNat (w x (.inr s))) _root_.id)) :
    Gen Γ (fun x => gateListValOf (w x) (CompileV3.polyFullWFin (u x) (β x) (t x) (hq x))) :=
  let φ : ∀ x, Walsh.WG.Ww (u x) (β x) (t x) →
      Walsh.WG.Pw (u x) (β x) (t x) ⊕ Fin ((6 * t x + 1) * (u x + β x) + 2) :=
    fun x => Sum.map _root_.id (polySwEquiv (u x) (β x) (t x))
  have hQ : Small Γ (fun x => u x + β x) :=
    Small.mono (Small.length_of_arr gData.small) (fun x => by simp)
  have hHS : Small Γ (fun x => (2 * t x + 1) * (u x + β x)) :=
    Small.mul (Small.add (Small.of_le_mul 2 hT (fun _ => le_rfl)) (Small.const 1)) hQ
  have hCS : Small Γ (fun x => (2 * t x) * ((u x + β x) + (u x + β x))) :=
    Small.mul (Small.of_le_mul 2 hT (fun _ => le_rfl)) (Small.add hQ hQ)
  let gQ := addNat gU gBeta
  let g2T1Q := mulNat (addNat (mulNat (constNat 2) gT) (constNat 1)) gQ
  let g2T2Q := mulNat (mulNat (constNat 2) gT) (addNat gQ gQ)
  let gEn : Gen Γ (fun x =>
      valOfFinVec (fun k : Fin 2 =>
        valOfNat (w x (φ x (Walsh.WG.enW (u x) (β x) (t x) k)))) _root_.id) :=
    congr
      (arr2 (getFinVec gSw (constNat 0) (fun x => by omega))
        (getFinVec gSw (constNat 1) (fun x => by omega)))
      (fun x => by
        simp only [valOfFinVec, valOfList, List.ofFn_succ, List.ofFn_zero,
          List.map_cons, List.map_nil, id_eq]
        congr 1)
  let gH : Gen Γ (fun x =>
      valOfFinVec (fun idx : Fin ((2 * t x + 1) * (u x + β x)) =>
        let p := finProdFinEquiv.symm idx
        valOfNat (w x (φ x (Walsh.WG.hW (u x) (β x) (t x) p.1 p.2)))) _root_.id) :=
    congr
      (tabulate (fun x => (2 * t x + 1) * (u x + β x))
        (fun x idx =>
          let p := finProdFinEquiv.symm idx
          valOfNat (w x (φ x (Walsh.WG.hW (u x) (β x) (t x) p.1 p.2))))
        g2T1Q hHS
        (congr (getFinVec (liftFin gSw) (addNat (constNat 2) finIdx) (fun z => by
          have := z.hi; nlinarith)) (fun z => by
          simp only [φ, Walsh.WG.hW, Sum.map_inr, id_eq]
          congr 3; apply Fin.ext
          rw [polySwEquiv_h_val]
          have hdm := Nat.div_add_mod z.i (u z.x + β z.x)
          simp only [finProdFinEquiv_symm_apply, Fin.divNat, Fin.modNat, Fin.val_mk]
          linarith)))
      (fun x => by simp [valOfFinVec, valOfList])
  let gC : Gen Γ (fun x =>
      valOfFinVec (fun idx : Fin ((2 * t x) * ((u x + β x) + (u x + β x))) =>
        let p := finProdFinEquiv.symm idx
        valOfNat (w x (φ x (Walsh.WG.cW (u x) (β x) (t x) p.1 p.2)))) _root_.id) :=
    congr
      (tabulate (fun x => (2 * t x) * ((u x + β x) + (u x + β x)))
        (fun x idx =>
          let p := finProdFinEquiv.symm idx
          valOfNat (w x (φ x (Walsh.WG.cW (u x) (β x) (t x) p.1 p.2))))
        g2T2Q hCS
        (congr (getFinVec (liftFin gSw) (addNat (addNat (constNat 2) (liftFin g2T1Q)) finIdx)
          (fun z => by have := z.hi; nlinarith)) (fun z => by
          simp only [φ, Walsh.WG.cW, Sum.map_inr, id_eq]
          congr 3; apply Fin.ext
          rw [polySwEquiv_c_val]
          have hdm := Nat.div_add_mod z.i ((u z.x + β z.x) + (u z.x + β z.x))
          simp only [finProdFinEquiv_symm_apply, Fin.divNat, Fin.modNat, Fin.val_mk]
          linarith)))
      (fun x => by simp [valOfFinVec, valOfList])
  emitPolyFullW hw hq φ gU gBeta gT hT gIrredMask gMu gSeed gData gEn gH gC

end Gen

end Graded.CompileV3
