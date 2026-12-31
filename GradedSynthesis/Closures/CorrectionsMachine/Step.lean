import GradedSynthesis.Closures.CorrectionsMachine.WellFormedOutput

/-!
# One step of the successive corrections

The registers of `progCorrections` hold the dimension, the number of corrections, the target `R_j`
and the lists of the programs, blocks and targets found so far (`Regs`). We prove what one step
does to them (`progUpdate_spec`, `progStep_spec`): the search for a program is called for the
target, and the program, its clean block and the new target are appended to the lists. All bounds on
the cost are in terms of one bound `L` for the bit length of every register.
-/

open Matrix
open Graded.BitWhile Graded.CompileV3
open scoped Matrix.Norms.L2Operator

namespace Graded.Paper.CorrectionsMachine

/-- The contents of the registers between two steps: the dimension, the number of corrections, the
target and the three lists. -/
def Regs (vq vm vR lω lB lR : Val) (e : ℕ → Val) : Prop :=
  e 2 = vq ∧ e 3 = vm ∧ e 4 = vR ∧ e 5 = lω ∧ e 11 = lB ∧ e 12 = lR

variable {vq vm vR lω lB lR : Val}

lemma Regs.frame {e e' : ℕ → Val} (h : Regs vq vm vR lω lB lR e)
    (hf : ∀ r < 13, r ≠ 6 → r ≠ 7 → r ≠ 8 → r ≠ 9 → r ≠ 10 → e' r = e r) :
    Regs vq vm vR lω lB lR e' := by
  obtain ⟨h2, h3, h4, h5, h11, h12⟩ := h
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    rw [hf _ (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)] <;> assumption

lemma Regs.set {e : ℕ → Val} (h : Regs vq vm vR lω lB lR e) {r : ℕ} (hr : 6 ≤ r ∧ r ≤ 10)
    (v : Val) : Regs vq vm vR lω lB lR (envSet e r v) :=
  h.frame fun s _ _ _ _ _ _ => envSet_ne _ (by omega) v

/-- **The update at the end of a step.** Here `vω` and `vB` are the program and its clean block and
`vR'` is the new target. -/
theorem progUpdate_spec {xs ys zs : List Val} {vω vB vR' : Val} {L K : ℕ}
    (hR : DetSpec progResidStep (fun e => e 0 = valOfPair vR vB) (fun _ e' => e' 1 = vR')
      (fun _ => K))
    (h4 : vR.bitLen ≤ L) (h5 : (Val.arr xs).bitLen ≤ L) (h11 : (Val.arr ys).bitLen ≤ L)
    (h12 : (Val.arr zs).bitLen ≤ L) (hω : vω.bitLen ≤ L) (hB : vB.bitLen ≤ L)
    (hR' : vR'.bitLen ≤ L) :
    DetSpec progUpdate
      (fun e => Regs vq vm vR (.arr xs) (.arr ys) (.arr zs) e ∧ e 8 = valOfPair vω vB)
      (fun _ e' => Regs vq vm vR' (.arr (xs ++ [vω])) (.arr (ys ++ [vB])) (.arr (zs ++ [vR'])) e')
      (fun _ => 30 * L + 50 + K) := by
  have h1s : (1 : ℕ).size = 1 := by decide
  have hp : (valOfPair vω vB).bitLen ≤ 2 * L + 3 := by rw [bitLen_valOfPair]; omega
  have hp' : (valOfPair vR vB).bitLen ≤ 2 * L + 3 := by rw [bitLen_valOfPair]; omega
  have s7 : DetSpec (.assign 12 (.push (.var 12) (.var 4)))
      (Regs vq vm vR' (.arr (xs ++ [vω])) (.arr (ys ++ [vB])) (.arr zs))
      (fun _ e' => Regs vq vm vR' (.arr (xs ++ [vω])) (.arr (ys ++ [vB]))
        (.arr (zs ++ [vR'])) e')
      (fun _ => 4 * L) :=
    detSpec_last_assign fun e ⟨e2, e3, e4, e5, e11, e12⟩ => by
      simp only [evalExpr, e12, e4]
      exact ⟨by simp [Regs, envSet, e2, e3, e4, e5, e11], by omega⟩
  have s6 := detSpec_step
    (detSpec_weaken (Pre' := fun e => Regs vq vm vR (.arr (xs ++ [vω])) (.arr (ys ++ [vB]))
        (.arr zs) e ∧ e 7 = valOfPair vR vB)
      (callProg_spec hR 7 4 13) (fun _ h => h.2) (fun _ _ _ hq _ => hq) (fun _ _ => le_rfl))
    (fun e e' ⟨⟨e2, e3, e4, e5, e11, e12⟩, _⟩ ⟨h, hf⟩ _ =>
      ⟨(hf 2 (by omega) (by omega)).trans e2, (hf 3 (by omega) (by omega)).trans e3, h,
        (hf 5 (by omega) (by omega)).trans e5, (hf 11 (by omega) (by omega)).trans e11,
        (hf 12 (by omega) (by omega)).trans e12⟩) s7
  have s5 : DetSpec _
      (fun e => Regs vq vm vR (.arr (xs ++ [vω])) (.arr (ys ++ [vB])) (.arr zs) e ∧ e 10 = vB)
      _ _ :=
    detSpec_step_assign (dst := 7) (e := ePair (.var 4) (.var 10)) (B₁ := 5 * L + 4)
      (fun e ⟨h, e10⟩ => by
        have e4 := h.2.2.1
        refine ⟨⟨h.set (by omega) _, ?_⟩, ?_⟩
        · simp [ePair, evalExpr, e4, e10, valOfPair]
        · simp only [ePair, evalExpr, e4, e10, Val.bitLen_arr, List.map_nil, List.sum_nil,
            List.nil_append, List.map_cons, List.sum_cons, add_zero]
          omega) s6
  have s4 : DetSpec _
      (fun e => Regs vq vm vR (.arr (xs ++ [vω])) (.arr ys) (.arr zs) e ∧ e 10 = vB) _ _ :=
    detSpec_step_assign (dst := 11) (e := .push (.var 11) (.var 10)) (B₁ := 4 * L)
      (fun e ⟨⟨e2, e3, e4, e5, e11, e12⟩, e10⟩ => by
        simp only [evalExpr, e11, e10]
        exact ⟨by simp [Regs, envSet, e2, e3, e4, e5, e12, e10], by omega⟩) s5
  have s3 : DetSpec _
      (fun e => Regs vq vm vR (.arr xs) (.arr ys) (.arr zs) e ∧ e 9 = vω ∧ e 10 = vB) _ _ :=
    detSpec_step_assign (dst := 5) (e := .push (.var 5) (.var 9)) (B₁ := 4 * L)
      (fun e ⟨⟨e2, e3, e4, e5, e11, e12⟩, e9, e10⟩ => by
        simp only [evalExpr, e5, e9]
        exact ⟨by simp [Regs, envSet, e2, e3, e4, e11, e12, e10], by omega⟩) s4
  have s2 : DetSpec _
      (fun e => Regs vq vm vR (.arr xs) (.arr ys) (.arr zs) e ∧ e 8 = valOfPair vω vB ∧ e 9 = vω)
      _ _ :=
    detSpec_step_assign (dst := 10) (e := .get (.var 8) (.const 1)) (B₁ := 4 * L + 12)
      (fun e ⟨h, e8, e9⟩ => by
        refine ⟨⟨h.set (by omega) _, ?_, ?_⟩, ?_⟩
        · simp [envSet, e9]
        · simp [evalExpr, e8, valOfPair]
        · have h1 : (evalExpr e (.get (.var 8) (.const 1))).2 =
              2 * (valOfPair vω vB).bitLen + 6 := by
            simp only [evalExpr, e8, valOfPair, Val.bitLen_int, Int.natAbs_one, h1s]
            omega
          omega) s3
  have s1 : DetSpec _
      (fun e => Regs vq vm vR (.arr xs) (.arr ys) (.arr zs) e ∧ e 8 = valOfPair vω vB) _ _ :=
    detSpec_step_assign (dst := 9) (e := .get (.var 8) (.const 0)) (B₁ := 4 * L + 12)
      (fun e ⟨h, e8⟩ => by
        refine ⟨⟨h.set (by omega) _, ?_, ?_⟩, ?_⟩
        · simp [envSet, e8]
        · simp [evalExpr, e8, valOfPair]
        · have h1 : (evalExpr e (.get (.var 8) (.const 0))).2 =
              2 * (valOfPair vω vB).bitLen + 4 := by
            simp only [evalExpr, e8, valOfPair, Val.bitLen_int, Int.natAbs_zero, Nat.size_zero]
            omega
          omega) s2
  exact detSpec_weaken_const s1 (by omega)

/-- **One step.** The search finds a well-formed program for the target `R` and its clean block `B`,
and the step appends them and the new target `2 (R - B)` to the lists. -/
theorem progStep_spec (SP : CompiledSingleProg) (hSP : ReturnsWellFormed SP) {q : ℕ}
    (hq : 4095 ≤ q) {R : DyadicMat (2 ^ q)} (hR : ‖R.toMat‖ ≤ (2⁻¹ : ℝ) ^ 10)
    {xs ys zs : List Val} {L K : ℕ} {E : ENNReal}
    (hE : (polyBd SP.k_sp (2 ^ q + R.maxBitLen) : ENNReal) ≤ E)
    (hq' : (valOfNat q).bitLen ≤ L) (h4 : (valOfDyadicMat R).bitLen ≤ L)
    (h5 : (Val.arr xs).bitLen ≤ L) (h11 : (Val.arr ys).bitLen ≤ L) (h12 : (Val.arr zs).bitLen ≤ L)
    (hω : ∀ ω : Program q, (programVal ω).bitLen ≤ L)
    (hB : ∀ B : DyadicMat (2 ^ q), B.maxBitLen ≤ SP.C_b * (2 ^ q + 1) ^ 2 →
      ‖B.toMat - R.toMat‖ ≤ (2⁻¹ : ℝ) ^ 10 / 4 → (valOfDyadicMat B).bitLen ≤ L ∧
        (valOfDyadicMat (residStepD R B)).bitLen ≤ L ∧
        polyBd genResidStep.k (2 ^ q + max R.maxBitLen B.maxBitLen + 2) ≤ K) :
    LVSpec (progStep SP)
      (Regs (valOfNat q) vm (valOfDyadicMat R) (.arr xs) (.arr ys) (.arr zs))
      (fun _ e' => ∃ (ω : Program q) (B : DyadicMat (2 ^ q)),
        Algo.X.WFDesc _ ω ∧ B.toOpFin q = cleanBlock ω ∧
        ‖B.toMat - R.toMat‖ ≤ (2⁻¹ : ℝ) ^ 10 / 4 ∧
        B.maxBitLen ≤ SP.C_b * (2 ^ q + 1) ^ 2 ∧
        Regs (valOfNat q) vm (valOfDyadicMat (residStepD R B)) (.arr (xs ++ [programVal ω]))
          (.arr (ys ++ [valOfDyadicMat B])) (.arr (zs ++ [valOfDyadicMat (residStepD R B)])) e')
      (fun _ => ((50 * L + 100 + 3 * max 2 (stmtMaxReg SP.prog) + K : ℕ) : ENNReal) + E) := by
  obtain ⟨ht, hc, hy⟩ := SP.spec q hq R hR
  have hinp : (progInputVal q R).bitLen ≤ 2 * L + 3 := by
    rw [progInputVal, bitLen_valOfPair]; omega
  have call := callRandProg_spec (Q := fun y => ∃ (ω : Program q) (B : DyadicMat (2 ^ q)),
      y = progOutputVal ω B ∧ Algo.X.WFDesc _ ω ∧ B.toOpFin q = cleanBlock ω ∧
      ‖B.toMat - R.toMat‖ ≤ (2⁻¹ : ℝ) ^ 10 / 4 ∧ B.maxBitLen ≤ SP.C_b * (2 ^ q + 1) ^ 2)
    (B_out := 2 * L + 3) ht (hc.trans hE)
    (fun y h => by
      obtain ⟨ω, B, rfl, h1, h2, h3⟩ := hy y h
      refine ⟨⟨ω, B, rfl, hSP q R hq hR ω B h, h1, h2, h3⟩, ?_⟩
      have h5 : (valOfFDesc (Depth.kk q + 1) ω).bitLen ≤ L := hω ω
      have h6 := (hB B h3 h2).1
      rw [progOutputVal, bitLen_valOfPair]
      omega) 7 8 13 (by omega)
  let Post : (ℕ → Val) → Prop := fun e' => ∃ (ω : Program q) (B : DyadicMat (2 ^ q)),
    Algo.X.WFDesc _ ω ∧ B.toOpFin q = cleanBlock ω ∧ ‖B.toMat - R.toMat‖ ≤ (2⁻¹ : ℝ) ^ 10 / 4 ∧
    B.maxBitLen ≤ SP.C_b * (2 ^ q + 1) ^ 2 ∧
    Regs (valOfNat q) vm (valOfDyadicMat (residStepD R B)) (.arr (xs ++ [programVal ω]))
      (.arr (ys ++ [valOfDyadicMat B])) (.arr (zs ++ [valOfDyadicMat (residStepD R B)])) e'
  have s3 : LVSpec progUpdate.lift
      (fun e => Regs (valOfNat q) vm (valOfDyadicMat R) (.arr xs) (.arr ys) (.arr zs) e ∧
        ∃ (ω : Program q) (B : DyadicMat (2 ^ q)),
          e 8 = progOutputVal ω B ∧ Algo.X.WFDesc _ ω ∧ B.toOpFin q = cleanBlock ω ∧
          ‖B.toMat - R.toMat‖ ≤ (2⁻¹ : ℝ) ^ 10 / 4 ∧ B.maxBitLen ≤ SP.C_b * (2 ^ q + 1) ^ 2)
      (fun _ e' => Post e') (fun _ => ((30 * L + 50 + K : ℕ) : ENNReal)) := by
    rintro e ⟨he, ω, B, e8, hω', h1, h2, h3⟩
    obtain ⟨b1, b2, b3⟩ := hB B h3 h2
    exact lvSpec_weaken (Post' := fun _ e' => Post e') (lvSpec_of_det (progUpdate_spec
        (detSpec_weaken_const (progResidStep_spec R B) b3) h4 h5 h11 h12 (hω ω) b1 b2))
      (fun _ h => h) (fun _ _ _ h _ => ⟨ω, B, hω', h1, h2, h3, h⟩) (fun _ _ => le_rfl) e ⟨he, e8⟩
  have s2 := lvSpec_step
    (lvSpec_weaken (Pre' := fun e => Regs (valOfNat q) vm (valOfDyadicMat R) (.arr xs) (.arr ys)
        (.arr zs) e ∧ e 7 = progInputVal q R)
      call (fun _ h => h.2) (fun _ _ _ h _ => h) (fun _ _ => le_rfl))
    (fun e e' ⟨he, _⟩ ⟨hQ, _, hf⟩ _ => ⟨he.frame fun r h1 _ _ h3 _ _ => hf r h1 h3, hQ⟩) s3
  have s1 : LVSpec (progStep SP)
      (Regs (valOfNat q) vm (valOfDyadicMat R) (.arr xs) (.arr ys) (.arr zs)) _ _ :=
    lvSpec_step_assign (dst := 7) (e := ePair (.var 2) (.var 4)) (B₁ := 5 * L + 4)
      (fun e h => by
        have e2 := h.1
        have e4 := h.2.2.1
        refine ⟨⟨h.set (by omega) _, ?_⟩, ?_⟩
        · simp [ePair, evalExpr, e2, e4, valOfPair, progInputVal]
        · simp only [ePair, evalExpr, e2, e4, Val.bitLen_arr, List.map_nil, List.sum_nil,
            List.nil_append, List.map_cons, List.sum_cons, add_zero]
          omega) s2
  refine lvSpec_weaken_const s1 ?_
  have hn : 1 + (5 * L + 4) + (1 + (3 * max 2 (stmtMaxReg SP.prog) + 4 + (progInputVal q R).bitLen +
      (2 * L + 3)) + (30 * L + 50 + K)) ≤
      50 * L + 100 + 3 * max 2 (stmtMaxReg SP.prog) + K := by omega
  refine le_of_eq_of_le ?_ (add_le_add (Nat.cast_le (α := ENNReal).2 hn) le_rfl)
  push_cast
  ring

end Graded.Paper.CorrectionsMachine
