import GradedSynthesis.Closures.PaidCost.SizeCharge

/-!
# Explicit payment for every operation on the output record

The package's unmodified controller pays for the construction of the correction list.
A separate output pass can charge the same word rate to every operation, including
the corrections. The zero-rate run still pays the rule computation and all node ticks.
-/

open Matrix
open scoped Matrix.Norms.L2Operator

namespace Graded.Algo.X.SizeCount

open Exec Gen

lemma flatMap_length_le_cost {α β : Type} (f : α → Cnt (List β)) (xs : List α) :
    (flatMapC f xs).val.length ≤ (flatMapC f xs).cost := by
  induction xs with
  | nil => simp [flatMapC]
  | cons x xs ih =>
    simp only [flatMapC, cost_bind, val_bind, appendC_val, appendC_cost, List.length_append]
    omega

/-- Both the word correction and its legalised version pay at least one unit per gate. -/
theorem corrC_length_le_cost (x : LRule) (s : Bits (Fin (LRule.sem.m x))) :
    (LRule.sem.corrC x s).val.length ≤ (LRule.sem.corrC x s).cost := by
  change (LRule.corrC x s).val.length ≤ (LRule.corrC x s).cost
  by_cases h : x.1 = true
  · simp only [LRule.corrC, h, if_true, cost_bind, val_bind]
    exact (flatMap_length_le_cost _ _).trans (Nat.le_add_left _ _)
  · simp only [LRule.corrC, h, Bool.false_eq_true, if_false, CRule.corrC, wordCorrR, val_bind, cost_bind,
      reverseC_cost, reverseC_val, appendC_val, appendC_cost, List.length_append,
      List.length_reverse]
    omega

/-- The original execution budget covers one unit per returned action and also covers
the zero-rate run. These are separate lower bounds on the same budget. -/
theorem exec_floor (w : ℕ) (hw : 1 ≤ w) : ∀ (d : Prg LRule ℕ) (ω : List Bool),
    (Prg.exec LRule.sem 0 d ω).cost ≤ (Prg.exec LRule.sem w d ω).cost ∧
    (Prg.exec LRule.sem 0 d ω).val.1.length ≤ (Prg.exec LRule.sem w d ω).cost
  | .gates gs, ω => by
    simp only [Prg.exec, Prg.emit, val_bind, val_pure, cost_bind, cost_tick,
      cost_pure, zero_mul, List.length_map]
    have := Nat.mul_le_mul_right gs.length hw
    omega
  | .feed r o x, ω => by
    by_cases h : r.length = LRule.sem.m x ∧ o.length = LRule.sem.m x
    · simp only [Prg.exec, dif_pos h, Prg.emit, val_bind, val_pure, cost_bind, cost_tick,
        cost_pure, zero_mul, List.length_append, List.length_map]
      have hc := corrC_length_le_cost x (Circ.regBits (LRule.sem.m x) ω)
      have ha := Nat.mul_le_mul_right
        (Circ.cxReg (Prg.reg o h.2) (Prg.reg r h.1)).length hw
      have hb := Nat.mul_le_mul_right (Circ.regOps (Prg.reg r h.1) ω).length hw
      omega
    · simp [Prg.exec, dif_neg h]
  | .seq a b, ω => by
    have eq : (Prg.exec LRule.sem w a ω).val = (Prg.exec LRule.sem 0 a ω).val := by
      rw [Prg.exec_val, Prg.exec_val]
    have ha := exec_floor w hw a ω
    have hb := exec_floor w hw b (Prg.exec LRule.sem 0 a ω).val.2
    simp only [Prg.exec, cost_bind, cost_tick, cost_pure, val_bind, val_pure, eq,
      List.length_append]
    omega
  | .rep n a, ω => by
    simp only [Prg.exec]
    induction n generalizing ω with
    | zero => simp [Prg.repC]
    | succ n ih =>
      have eq : (Prg.exec LRule.sem w a ω).val = (Prg.exec LRule.sem 0 a ω).val := by
        rw [Prg.exec_val, Prg.exec_val]
      have ha := exec_floor w hw a ω
      have hb := ih (Prg.exec LRule.sem 0 a ω).val.2
      simp only [Prg.repC, cost_bind, cost_tick, cost_pure, val_bind, val_pure, eq,
        List.length_append]
      omega

def execPaid (w : ℕ) (d : Prg LRule ℕ) (ω : List Bool) : Cnt (List (Act ℕ) × List Bool) := do
  let r ← Prg.exec LRule.sem 0 d ω
  let out ← Prg.emit w r.1
  pure (out, r.2)

theorem execPaid_val (w : ℕ) (d : Prg LRule ℕ) (ω : List Bool) :
    (execPaid w d ω).val = (Prg.circ LRule.sem d).run ω :=
  Prg.exec_val LRule.sem 0 d ω

theorem execPaid_cost (w : ℕ) (d : Prg LRule ℕ) (ω : List Bool) :
    (execPaid w d ω).cost = (Prg.exec LRule.sem 0 d ω).cost +
      w * ((Prg.circ LRule.sem d).run ω).1.length := by
  simp only [execPaid, cost_bind, Prg.emit, cost_pure, Nat.add_zero, Prg.exec_val]

theorem execPaid_le (w : ℕ) (hw : 1 ≤ w) (d : Prg LRule ℕ) (ω : List Bool) :
    (execPaid w d ω).cost ≤ (w + 1) * (Prg.exec LRule.sem w d ω).cost := by
  obtain ⟨h₁, h₂⟩ := exec_floor w hw d ω
  simp only [execPaid, cost_bind, Prg.emit, cost_pure, Nat.add_zero]
  rw [Nat.succ_mul, Nat.add_comm]
  exact Nat.add_le_add (Nat.mul_le_mul_left w h₂) h₁

/-- All returned descriptions, every measurement record and every compatible input. -/
def PaidExecNP (alg : ImplAlg) (wc : ℕ → ℕ → ℕ) : Prop :=
  ∃ (C : ℝ) (k : ℕ), 0 < C ∧
    ∀ (N p : ℕ) (M : InMat N), 2 ≤ N → 1 ≤ p →
    ∀ U ∈ Matrix.unitaryGroup (Fin N) ℂ, ‖M.val - U‖ ≤ (1 / 2 : ℝ) ^ (p + 6) →
    ∀ r d, Rnd.Outs (alg N p M r) (some d) → ∀ ω,
      ((execPaid (wc N p) d ω).cost : ℝ) ≤ C * ((N + p + 2 : ℕ) : ℝ) ^ k

lemma paidExecNP_of (alg : ImplAlg) (wc : ℕ → ℕ → ℕ)
    (hw : ∀ N p, 1 ≤ wc N p) (hpw : PolyNP wc) {C : ℝ} {k : ℕ} (hc : 0 < C)
    (h : ∀ (N p : ℕ) (M : InMat N), 2 ≤ N → 1 ≤ p →
      ∀ U ∈ Matrix.unitaryGroup (Fin N) ℂ, ‖M.val - U‖ ≤ (1 / 2 : ℝ) ^ (p + 6) →
      ∀ r d, Rnd.Outs (alg N p M r) (some d) → ∀ ω,
        ((Prg.exec LRule.sem (wc N p) d ω).cost : ℝ) ≤ C * ((N + p + 2 : ℕ) : ℝ) ^ k) :
    PaidExecNP alg wc := by
  obtain ⟨D, j, hd, H⟩ := (hpw.add (PolyNP.const 1)).real
  refine ⟨(D + 1) * C, j + k, by positivity, ?_⟩
  intro N p M hN hp U hU hM r d hr ω
  have hw' := H N p 0 hN hp
  simp only [Nat.add_zero] at hw'
  have hb := h N p M hN hp U hU hM r d hr ω
  have hle := Nat.cast_le (α := ℝ) |>.mpr (execPaid_le _ (hw N p) d ω)
  rw [Nat.cast_mul] at hle
  refine hle.trans ?_
  rw [pow_add, mul_mul_mul_comm]
  exact mul_le_mul (hw'.trans (mul_le_mul_of_nonneg_right (by linarith) (by positivity)))
    hb (by positivity) (by positivity)

theorem implXS_paid : ImplSpecNP (implXS rkIX) wcX ∧ PaidExecNP (implXS rkIX) wcX := by
  refine ⟨implXS_specNP, ?_⟩
  obtain ⟨C, _, k, hc, _, h⟩ := implXS_specNP
  exact paidExecNP_of _ _ (fun _ _ => by unfold wcX; omega) wcX_poly (k := k) hc
    fun N p M hN hp U hU hM r d hr => ((h N p M hN hp U hU hM).2.2.2 r d hr).2.1

theorem implTS_paid :
    ImplTradeSpec (implTS rkIX) BatchD.wcT tBat batX BatchD.numBat ∧
      PaidExecNP (implTS rkIX) BatchD.wcT := by
  refine ⟨implTS_spec, ?_⟩
  obtain ⟨C, _, k, hc, _, h⟩ := implTS_spec.2
  exact paidExecNP_of _ _ (fun _ _ => by unfold BatchD.wcT; omega) BatchD.poly_wcT (k := k) hc
    fun N p M hN hp U hU hM r d hr => ((h N p M hN hp U hU hM).2.2.2 r d hr).2.1

open Gen.BinSel Upper

/-- The same final output pass works for the binary selector. -/
theorem genBinL_paid : ∃ C K : ℕ, ∀ (N k m : ℕ) (xs : Out N)
    (μ : Fin m → Bits (Fin k) → Bits (Fin 2)), 2 ≤ N → ∀ ω,
      (execPaid (wcBL N k m) (genBinL N k m μ xs).val ω).cost ≤
        C * (2 ^ qOf N + m + 2 ^ k + 2) ^ K := by
  obtain ⟨C, K, h⟩ := genBinL_spec
  obtain ⟨D, J, hw⟩ := PolyB.add poly_wcB (PolyB.const 1)
  refine ⟨D * 3 ^ J * C, J + K, ?_⟩
  intro N k m xs μ hN ω
  have hbase : N + BinSel.pB (labB m) + 2 ^ k + m ≤ 3 * (2 ^ qOf N + m + 2 ^ k + 2) := by
    have h1 := BinSel.le_two_pow_qOf N
    have h2 := two_pow_labB_le m
    have h3 : BinSel.pB (labB m) ≤ 2 ^ (labB m + 1) := Nat.sub_le _ _
    have h4 : 1 ≤ 2 ^ qOf N := Nat.one_le_two_pow
    have h5 : 1 ≤ 2 ^ k := Nat.one_le_two_pow
    omega
  have hrate := hw N (BinSel.pB (labB m)) k m 0 hN (one_le_pB (one_le_labB m))
  simp only [Nat.add_zero] at hrate
  have hrate' := hrate.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hbase J))
  rw [mul_pow, ← mul_assoc] at hrate'
  have hb := (h N k m xs μ hN).2.2.2.2.2.2 ω
  have hw1 : 1 ≤ wcBL N k m := by unfold wcBL wcB; omega
  refine (execPaid_le _ hw1 _ _).trans ?_
  rw [pow_add, mul_mul_mul_comm]
  exact Nat.mul_le_mul hrate' hb

end Graded.Algo.X.SizeCount
