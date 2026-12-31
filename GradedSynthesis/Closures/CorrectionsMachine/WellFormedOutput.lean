import GradedSynthesis.Closures.CorrectionsMachine.Program
import GradedSynthesis.Closures.SuppliedListMachine.WellFormed

/-!
# The programs found by the search are well formed

Propositions 3.1(iii) and 8.2(ii) take a list of programs of the family of Proposition 3.1. In a
program of this family the coefficients of every leaf fit into the leaf circuit
(`Algo.X.WFDesc`). We show that every program that the search on the bit machine returns with
positive probability has this property. The search calculates its result from bases that passed
the test of the Frobenius norms at the leaves, and `SuppliedListMachine.wfDesc_genDC` then gives
the claim for every rounding of the leaves.

* `Returns`: every state in which a program with random bits can halt satisfies a condition;
* `ReturnsWellFormed`: every program returned by a given search is well formed;
* `compiledSingleProg_wellFormed`: the search that we construct has this property.
-/

open Matrix
open Graded.BitWhile Graded.CompileV3
open scoped Matrix.Norms.L2Operator

open private leafTau_of_root from GradedSynthesis.Closures.BitMachine.Compiler.SingleProg

namespace Graded.Paper.CorrectionsMachine

/-! ### The states in which a program can halt -/

/-- Every state in which `P` can halt when it starts from a state with `Pre` satisfies `Post`. -/
def Returns (P : RandomProg) (Pre Post : (ℕ → Val) → Prop) : Prop :=
  ∀ e, Pre e → ∀ e', ReachHalted P e e' → Post e'

namespace Returns

variable {s t : RandomProg} {Pre Mid Post : (ℕ → Val) → Prop}

lemma of_lvSpec {Q : (ℕ → Val) → (ℕ → Val) → Prop} {B : (ℕ → Val) → ENNReal}
    (h : LVSpec s Pre Q B)
    (hQ : ∀ e e', Pre e → Q e e' → (∀ r ∉ s.mods, e' r = e r) → Post e') : Returns s Pre Post :=
  fun e he e' hr => hQ e e' he ((h e he).2.1 e' hr).1 ((h e he).2.1 e' hr).2

lemma seq (hs : Returns s Pre Mid) (ht : Returns t Mid Post) : Returns (.seq s t) Pre Post := by
  classical
  intro e he e' hr
  rw [reachHalted_iff_haltE_pos, haltE_seq, haltE_pos_iff_reach] at hr
  obtain ⟨n, c, hc, hd, hpos⟩ := hr
  exact ht c.env (hs e he _ ⟨n, c, hc, hd, rfl⟩) e' ((reachHalted_iff_haltE_pos _ _ _).2 hpos)

lemma assign {dst : ℕ} {x : Expr}
    (h : ∀ e, Pre e → Post (envSet e dst (evalExpr e x).1)) : Returns (.assign dst x) Pre Post :=
  of_lvSpec (lvSpec_of_det (detSpec_assign dst x Pre)) fun e e' he h1 _ => by
    have h2 : e' = envSet e dst (evalExpr e x).1 := h1
    exact h2 ▸ h e he

end Returns

/-! ### The search for one program

The registers are those of `progCompileSingle`: the dimension and the target in registers 2 and 3,
the result in registers 4 and 5, and the working registers from register 6 on. -/

variable {q : ℕ}

/-- The target in the order of the recursion. -/
noncomputable abbrev target (hq : 4095 ≤ q) (A : DyadicMat (2 ^ q)) :
    Sec5.Mat (Round.shp q) (Depth.kk q + 1) :=
  matToIx hq le_rfl (DyadicMat.toMat (Matrix.reindex
    (finCongr (congrArg (2 ^ ·) (bB_root q).symm))
    (finCongr (congrArg (2 ^ ·) (bB_root q).symm)) A))

/-- The registers after the bases have been found: they hold the target, the schedule, the table of
field polynomials, the bases and the matrices at the leaves. The bases are unitary, every internal
node satisfies the bound on the operator norm (`Round.Fixed`) and every leaf the bound on the
Frobenius norm (`Round.LeafTau`). -/
def Ready (hq : 4095 ≤ q) (A : DyadicMat (2 ^ q)) (e : ℕ → Val) : Prop :=
  ∃ (seeds : SeedLevels q)
    (leaves : Fin (nodeCnt q (Depth.kk q + 1)) → DyadicMat (2 ^ Depth.bexp q)),
    e 3 = valOfDyadicMat A ∧ e 6 = valOfSchedule q ∧ e 9 = valOfIrredTable q ∧
    e 10 = valOfSeedLevels seeds ∧ e 11 = valOfFinVec valOfDyadicMat leaves ∧
    Round.Fixed (Round.alS q) (Round.aS q) (Depth.kk q + 1)
      (basesTC hq (Depth.kk q + 1) (rootSTree seeds)) (target hq A) ∧
    Round.LeafTau (Round.alS q) (2 * Round.lamS q 0) (Depth.kk q + 1)
      (basesTC hq (Depth.kk q + 1) (rootSTree seeds)) (target hq A) ∧
    ∀ k : Fin (nodeCnt q (Depth.kk q + 1)),
      matToIx hq (Nat.zero_le _) (DyadicMat.toMat (Matrix.reindex
        (finCongr (congrArg (2 ^ ·) (bB_zero q).symm))
        (finCongr (congrArg (2 ^ ·) (bB_zero q).symm)) (leaves k))) =
        nodeTgtAt hq seeds (target hq A) (Depth.kk q + 1) 0 (by omega) k ∧
      (leaves k).maxBitLen ≤ bTop q A.maxBitLen

lemma Ready.frame {hq : 4095 ≤ q} {A : DyadicMat (2 ^ q)} {e e' : ℕ → Val} (h : Ready hq A e)
    (hf : ∀ r, r = 3 ∨ r = 6 ∨ r = 9 ∨ r = 10 ∨ r = 11 → e' r = e r) : Ready hq A e' := by
  obtain ⟨seeds, leaves, h3, h6, h9, h10, h11, h⟩ := h
  exact ⟨seeds, leaves, (hf 3 (by simp)).trans h3, (hf 6 (by simp)).trans h6,
    (hf 9 (by simp)).trans h9, (hf 10 (by simp)).trans h10, (hf 11 (by simp)).trans h11, h⟩

/-- Register 4 holds a well-formed program. -/
def Good (q : ℕ) (e : ℕ → Val) : Prop :=
  ∃ x : Program q, e 4 = programVal x ∧ Algo.X.WFDesc _ x

/-- One rounding of the leaves gives a well-formed program, whether or not it passes the test at
the root. -/
lemma returns_attempt (hq : 4095 ≤ q) (A : DyadicMat (2 ^ q)) :
    Returns (progRoundAndEvalAttempt 3 6 9 10 11 4 5 12 13) (Ready hq A) (Good q) := by
  rintro e ⟨seeds, leaves, -, h6, h9, h10, h11, -, hT, hL⟩
  have hTk := fun k => leafTau_of_root hq seeds (target hq A) (Depth.kk q + 1) 0 (by omega) hT k
  let T := fun k => matToIx hq (Nat.zero_le _) (DyadicMat.toMat (Matrix.reindex
    (finCongr (congrArg (2 ^ ·) (bB_zero q).symm))
    (finCongr (congrArg (2 ^ ·) (bB_zero q).symm)) (leaves k)))
  have hTk' : ∀ k, Round.tau (Round.shp q).b (T k) ≤ 2 * Round.lamS q 0 := fun k => by
    rw [show T k = _ from (hL k).1]; exact hTk k
  let Fix : (ℕ → Val) → Prop := fun e => e 6 = valOfSchedule q ∧ e 9 = valOfIrredTable q ∧
    e 10 = valOfSeedLevels seeds ∧ e 11 = valOfFinVec valOfDyadicMat leaves
  obtain ⟨xs, hxs, hxs4, hxs11⟩ : ∃ xs : List Val, valOfSchedule q = .arr xs ∧
      xs.getD 4 (.int 0) = valOfNat (gridExpC q) ∧
      xs.getD 11 (.int 0) =
        valOfFinVec valOfNat (fun j : Fin (Depth.kk q + 2) => 2 ^ Round.bB q j.val) :=
    ⟨_, rfl, rfl, rfl⟩
  have s5 : Returns (progRootTest 3 5 12 17).lift (Good q) (Good q) := fun e ⟨x, h4, hx⟩ e' hr => by
    refine ⟨x, (reachHalted_frame hr 4 fun hm => ?_).trans h4, hx⟩
    rw [Stmt.mods_lift] at hm
    rcases progRootTest_mods _ _ _ _ 4 hm with h | ⟨h, _⟩ <;> omega
  have s4 := Returns.seq (Pre := fun e => Fix e ∧
      ∃ ωs : Fin (nodeCnt q (Depth.kk q + 1)) → (Sec5.LQ (Round.shp q) → Bool),
        e 15 = valOfFinVec valOfBits (fun k => Micro.encLB 7 (Depth.bexp q) (Round.KL q)
          (Round.nqG (enc0LC q) (Round.gS q) (T k) (ωs k))) ∧
        e 16 = valOfFinVec valOfDyadicMat (fun k =>
          leafMatOfInts (2 ^ Depth.bexp q) (Round.gridExp q) fun p =>
            Round.nqG (enc0LC q) (Round.gS q) (T k) (ωs k) (Prog.coordOf (Depth.bexp q) p.val)))
    (fun e ⟨⟨e6, e9, e10, _⟩, ωs, hD, hM⟩ e' hr => by
      obtain ⟨⟨B, h4, _⟩, _⟩ := (lvSpec_of_det (progEvalBottomUp_spec hq 6 9 10 15 16 4 5 17 seeds A
        leaves ωs hT (fun k => (hL k).1) hTk' (Or.inl (by omega)) (Or.inl (by omega))
        (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega))
        (by omega)) e ⟨e6, e9, e10, hD, hM⟩).2.1 e' hr
      exact ⟨_, h4, SuppliedListMachine.wfDesc_genDC hq _ (rootSTree seeds) (target hq A) hT _⟩) s5
  have s3 := Returns.seq (Returns.of_lvSpec
    (lvSpec_weaken (Pre' := fun e => Fix e ∧ e 13 = valOfNat (2 ^ Depth.bexp q) ∧
        e 14 = valOfNat (Round.gridExp q))
      (progRoundAllLeaves_lv_spec hq 13 14 11 15 16 17 A.maxBitLen leaves hTk'
        (fun k => (hL k).2) (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega))
        (Or.inl (by omega)) (Or.inl (by omega)) (by omega))
      (fun _ h => ⟨h.2.1, h.2.2, h.1.2.2.2⟩) (fun _ _ _ h _ => h) (fun _ _ => le_rfl))
    fun e e' ⟨⟨e6, e9, e10, e11⟩, _⟩ hω hf => by
      have hn : ∀ r < 13, e' r = e r := fun r hr => hf r fun hm => by
        rcases progRoundAllLeaves_mods _ _ _ _ _ _ r hm with h | h | ⟨h, _⟩ <;> omega
      exact ⟨⟨(hn 6 (by omega)).trans e6, (hn 9 (by omega)).trans e9,
        (hn 10 (by omega)).trans e10, (hn 11 (by omega)).trans e11⟩, hω⟩) s4
  have s2 := Returns.seq (Returns.assign (dst := 14) (x := .get (.var 6) (.const 4))
    (Pre := fun e => Fix e ∧ e 13 = valOfNat (2 ^ Depth.bexp q))
    fun e ⟨⟨e6, e9, e10, e11⟩, e13⟩ => by
      have h := (evalExpr_get_arr e (.var 6) (.const 4) xs 4 (by simp [evalExpr, e6, hxs]) rfl).1
      rw [hxs4, gridExpC_eq] at h
      exact ⟨⟨e6, e9, e10, e11⟩, e13, h⟩) s3
  have s1 := Returns.seq (Returns.assign (dst := 13)
    (x := .get (.get (.var 6) (.const 11)) (.const 0)) (Pre := Fix)
    fun e ⟨e6, e9, e10, e11⟩ => by
      have h := (evalExpr_get_arr e (.var 6) (.const 11) xs 11
        (by simp [evalExpr, e6, hxs]) rfl).1
      rw [hxs11] at h
      have h' := (evalExpr_get_valOfFinVec valOfNat _ e _ (.const 0) (Nat.zero_lt_succ _) h rfl).1
      rw [bB_zero] at h'
      exact ⟨⟨e6, e9, e10, e11⟩, h'⟩) s2
  intro e' hr
  unfold progRoundAndEvalAttempt at hr
  exact s1 e ⟨h6, h9, h10, h11⟩ e' hr

/-- The search for the bases and the repeated roundings of the leaves give a well-formed program. -/
lemma returns_body (hq : 4095 ≤ q) {A : DyadicMat (2 ^ q)} (hA : ‖A.toMat‖ ≤ (2⁻¹ : ℝ) ^ 10) :
    Returns (progCompileSingleBody 2 3 4 5 6)
      (fun e => e 2 = valOfNat q ∧ e 3 = valOfDyadicMat A) (Good q) := by
  obtain ⟨xs, hxs, hxs2, hxs7⟩ : ∃ xs : List Val, valOfSchedule q = .arr xs ∧
      xs.getD 2 (.int 0) = valOfNat (Depth.kk q) ∧
      xs.getD 7 (.int 0) = valOfFinVec valOfNat
        (fun h : Fin (Depth.kk q + 1) => Round.uB q h.val + Round.bB q h.val) :=
    ⟨_, rfl, rfl, rfl⟩
  let Inv : (ℕ → Val) → Prop := fun e => Ready hq A e ∧ (e 12 = .int 1 → Good q e)
  have attempt : ∀ e, Ready hq A e → _ := fun e ⟨seeds, leaves, h3, h6, h9, h10, h11, hF, hT, hL⟩ =>
    have h := progRoundAndEvalAttempt_spec_and_prob hq 3 6 9 10 11 4 5 12 13 A seeds leaves hF hT hL
      (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega))
      (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega))
      (by omega) (by omega) (by omega) (by omega) (by omega)
    And.intro (h.1 e ⟨h3, h6, h9, h10, h11⟩) (h.2 e ⟨h3, h6, h9, h10, h11⟩)
  have s7 := lvSpec_retry 12 (progRoundAndEvalAttempt 3 6 9 10 11 4 5 12 13) Inv
    (costRoundAndEvalAttempt q A.maxBitLen)
    (fun e ⟨⟨hR, _⟩, _⟩ => by
      obtain ⟨ht, hp, hc⟩ := (attempt e hR).1
      refine ⟨ht, fun e' hr => ?_, hc⟩
      obtain ⟨⟨x, B, _, _, _, _, hb⟩, hf⟩ := hp e' hr
      refine ⟨⟨⟨hR.frame fun r hr' => hf r fun hm => ?_, fun _ => returns_attempt hq A e hR e' hr⟩,
        hb.1.symm⟩, hf⟩
      rcases progRoundAndEvalAttempt_mods _ _ _ _ _ _ _ _ _ r hm with h | h | h | ⟨h, _⟩ <;> omega)
    (fun e ⟨hR, _⟩ _ => (attempt e hR).2)
  have s6 := Returns.seq (Returns.assign (dst := 12) (x := .const 0) (Pre := Ready hq A)
    fun e h => (⟨⟨h.frame fun r hr => envSet_ne _ (by omega) _, fun h1 => by
      rw [envSet_self] at h1; injection h1 with h1; omega⟩, Or.inl (envSet_self _ _ _)⟩ :
        Inv _ ∧ _)) (Returns.of_lvSpec s7 fun _ _ _ h _ => h.1.2 h.2)
  have s5 := Returns.seq (Returns.of_lvSpec (progBuildTree_spec hq 2 3 6 9 10 11 13 A hA
      (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega))
      (Or.inl (by omega)) (by omega))
    fun e e' ⟨_, h3, h6, h9⟩ ⟨seeds, leaves, h⟩ hf => by
      have hn : ∀ r < 10, e' r = e r := fun r hr => hf r fun hm => by
        rcases progBuildTree_mods _ _ _ _ _ _ _ r hm with h | h | ⟨h, _⟩ <;> omega
      exact (⟨seeds, leaves, (hn 3 (by omega)).trans h3, (hn 6 (by omega)).trans h6,
        (hn 9 (by omega)).trans h9, h⟩ : Ready hq A e')) s6
  have s4 := Returns.seq (Returns.of_lvSpec (lvSpec_weaken
      (Pre' := fun e => (e 2 = valOfNat q ∧ e 3 = valOfDyadicMat A ∧ e 6 = valOfSchedule q) ∧
        e 7 = valOfFinVec valOfNat
          (fun h : Fin (Depth.kk q + 1) => Round.uB q h.val + Round.bB q h.val) ∧
        e 8 = valOfNat (Depth.kk q + 1))
      (lvSpec_of_det (progBuildIrredTable_spec 7 8 9 13 q hq (Or.inl (by omega))
        (Or.inl (by omega)))) (fun _ h => h.2) (fun _ _ _ h _ => h) (fun _ _ => le_rfl))
    fun e e' ⟨⟨h2, h3, h6⟩, _⟩ h9 hf => by
      have hn : ∀ r < 9, e' r = e r := fun r hr => hf r fun hm => by
        rw [Stmt.mods_lift] at hm
        rcases progBuildIrredTable_mods _ _ _ _ r hm with h | ⟨h, _⟩ <;> omega
      exact ⟨(hn 2 (by omega)).trans h2, (hn 3 (by omega)).trans h3,
        (hn 6 (by omega)).trans h6, h9⟩) s5
  have s3 := Returns.seq (Returns.assign (dst := 8)
    (x := .add (.get (.var 6) (.const 2)) (.const 1))
    (Pre := fun e => (e 2 = valOfNat q ∧ e 3 = valOfDyadicMat A ∧ e 6 = valOfSchedule q) ∧
      e 7 = valOfFinVec valOfNat
        (fun h : Fin (Depth.kk q + 1) => Round.uB q h.val + Round.bB q h.val))
    fun e ⟨⟨h2, h3, h6⟩, h7⟩ => by
      have h := (evalExpr_get_arr e (.var 6) (.const 2) xs 2 (by simp [evalExpr, h6, hxs]) rfl).1
      rw [hxs2] at h
      exact ⟨⟨h2, h3, h6⟩, h7, (evalExpr_add_nat e _ (.const 1) (Depth.kk q) 1 h rfl).1⟩) s4
  have s2 := Returns.seq (Returns.assign (dst := 7) (x := .get (.var 6) (.const 7))
    (Pre := fun e => e 2 = valOfNat q ∧ e 3 = valOfDyadicMat A ∧ e 6 = valOfSchedule q)
    fun e ⟨h2, h3, h6⟩ => by
      have h := (evalExpr_get_arr e (.var 6) (.const 7) xs 7 (by simp [evalExpr, h6, hxs]) rfl).1
      rw [hxs7] at h
      exact ⟨⟨h2, h3, h6⟩, h⟩) s3
  have s1 := Returns.seq (Returns.of_lvSpec (lvSpec_weaken
      (Pre' := fun e => e 2 = valOfNat q ∧ e 3 = valOfDyadicMat A)
      (lvSpec_of_det (progSchedule_spec 2 6 13 q hq)) (fun _ h => h.1) (fun _ _ _ h _ => h)
      (fun _ _ => le_rfl))
    fun e e' ⟨h2, h3⟩ h6 hf => by
      have hn : ∀ r < 6, e' r = e r := fun r hr => hf r fun hm => by
        rw [Stmt.mods_lift] at hm
        rcases progSchedule_mods _ _ _ r hm with h | ⟨h, _⟩ <;> omega
      exact ⟨(hn 2 (by omega)).trans h2, (hn 3 (by omega)).trans h3, h6⟩) s2
  intro e he e' hr
  unfold progCompileSingleBody at hr
  exact s1 e he e' hr

/-! ### Every program that the search returns is well formed -/

/-- **Every program that the search returns is well formed**: for every admissible target, a
program that is part of an output with positive probability belongs to the family of
Proposition 3.1. -/
def ReturnsWellFormed (SP : CompiledSingleProg) : Prop :=
  ∀ (q : ℕ) (A : DyadicMat (2 ^ q)), 4095 ≤ q → ‖A.toMat‖ ≤ (2⁻¹ : ℝ) ^ 10 →
    ∀ (ω : Program q) (B : DyadicMat (2 ^ q)),
      0 < haltProb SP.prog (progInputVal q A) (progOutputVal ω B) → Algo.X.WFDesc _ ω

/-- The search constructed for Proposition 3.1(iii) returns only well-formed programs. -/
theorem compiledSingleProg_wellFormed : ReturnsWellFormed compiledSingleProg_proved := by
  intro q A hq hA ω B hy
  obtain ⟨e', hr, h1⟩ := (haltProb_pos_iff _ _ _).1 hy
  have s4 : Returns (.assign 1 (.push (.push .emptyArr (.var 4)) (.var 5))) (Good q)
      (fun e => ∃ (x : Program q) (v : Val), e 1 = .arr [programVal x, v] ∧ Algo.X.WFDesc _ x) :=
    Returns.assign fun e ⟨x, h4, hx⟩ => ⟨x, e 5, by simp [envSet, evalExpr, h4], hx⟩
  have s2 := Returns.seq (Returns.assign (dst := 3) (x := .get (.var 0) (.const 1))
    (Pre := fun e => e 0 = progInputVal q A ∧ e 2 = valOfNat q) fun e ⟨h0, h2⟩ =>
      ⟨h2, by simp [envSet, evalExpr, h0, progInputVal, valOfPair]⟩)
    (Returns.seq (returns_body hq hA) s4)
  have s1 := Returns.seq (Returns.assign (dst := 2) (x := .get (.var 0) (.const 0))
    (Pre := fun e => e 0 = progInputVal q A) fun e h0 =>
      ⟨h0, by simp [envSet, evalExpr, h0, progInputVal, valOfPair]⟩) s2
  obtain ⟨x, v, hx, hw⟩ := s1 (initEnv (progInputVal q A)) rfl e' hr
  have h : programVal ω = programVal x := by
    have := h1.symm.trans hx
    simp only [progOutputVal, valOfPair, Val.arr.injEq, List.cons.injEq] at this
    exact this.1
  exact (valOfFDesc_inj _ h) ▸ hw

end Graded.Paper.CorrectionsMachine
