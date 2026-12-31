import GradedSynthesis.Closures.BitMachine.Language.BitLib
import GradedSynthesis.Closures.BitMachine.Language.DyadicMach
import GradedSynthesis.Closures.BitMachine.Compiler.CanonLayout

/-!
# Randomized `BitWhile` combinators, schedule tables, cell extraction, and exact leaf rounding

Provides certified `BitWhile` primitives and exact distributional theorems for the single-program
compiler:

* **Hoare/cost stepping and randomized loop combinators**: `detSpec_step`, `detSpec_step_assign`,
  `lvSpec_step`, `haltE_assign`, `haltE_ite`, `progForLV`, exact step-by-step distributional
  unrolling (`haltE_whileForR_done`, `haltE_whileForR_step`), and per-step expected cost Hoare
  rule (`lvSpec_forR`, `lvSpec_forR_const`).
* **Exact uniform coin samplers**: `progRandNat` (uniform on `0 .. 2^r - 1`) and `progRandBits`
  (exact `bitsLaw r` and product `(bitsLaw r).prod (bitsLaw r)`).
* **Schedule tables**: `valOfSchedule` and certified deterministic `progSchedule` computing
  `bexp`, `LL`, `kk`, `tW`, `gridExpC`, and level tables `uB`, `bB`, `uB + bB`, `hcL`, `jcL`,
  `R`, `dim`, and `polyWalshFamC.r`.
* **Scaled cell extraction**: `extractScaledCellD` and certified deterministic
  `progExtractScaledCell`, matching `Round.tgt` through `matToIx`.
* **Exact finite-coin leaf rounding**: `progSampleLeafCoords`, deterministic `progEncodeLeaf`,
  and combined `progRoundLeaf`, matching `Sec5.leafLaw (Round.gS q)`, `Micro.encLB 7`, and
  `Sec5.rnd (Round.gS q)` exactly.
-/

open Matrix Finset
open scoped BigOperators Matrix.Norms.L2Operator

set_option linter.unusedSectionVars false
set_option synthInstance.maxSize 2048

namespace Graded.CompileV3

open BitWhile

/-! ## Section 1: Stepping helpers and randomized `BitWhile` combinators -/

section RandCombinators

private lemma int_natAbs_ofNat_eq (n : ℕ) :
    (OfNat.ofNat n : ℤ).natAbs = n := by
  cases n <;> rfl

private lemma int_natAbs_ofNat_mul (n a : ℕ) :
    ((OfNat.ofNat n : ℤ) * (a : ℤ)).natAbs = n * a := by
  change ((n : ℤ) * (a : ℤ)).natAbs = n * a
  exact int_natAbs_natCast_mul n a

private lemma int_natAbs_add_ofNat (a n : ℕ) :
    ((a : ℤ) + (OfNat.ofNat n : ℤ)).natAbs = a + n := by
  change ((a : ℤ) + (n : ℤ)).natAbs = a + n
  exact int_natAbs_natCast_add a n

private lemma int_natAbs_natCast_ediv (a b : ℕ) :
    ((a : ℤ) / (b : ℤ)).natAbs = a / b := by
  rw [← Int.natCast_ediv, Int.natAbs_natCast]

private lemma int_natAbs_ediv_ofNat (a n : ℕ) :
    ((a : ℤ) / (OfNat.ofNat n : ℤ)).natAbs = a / n := by
  change ((a : ℤ) / (n : ℤ)).natAbs = a / n
  exact int_natAbs_natCast_ediv a n

/-- Constant-cost weakening helper for `DetSpec` chains. -/
lemma detSpec_weaken_const {s : DetProg} {P : (ℕ → Val) → Prop} {Q : (ℕ → Val) → (ℕ → Val) → Prop}
    {B₁ B₂ : ℕ} (h : DetSpec s P Q (fun _ => B₁)) (hB : B₁ ≤ B₂) :
    DetSpec s P Q (fun _ => B₂) :=
  detSpec_weaken h (fun _ hp => hp) (fun _ _ _ hq _ => hq) (fun _ _ => hB)

/-- Constant-cost weakening helper for `LVSpec` chains. -/
lemma lvSpec_weaken_const {s : RandomProg} {P : (ℕ → Val) → Prop}
    {Q : (ℕ → Val) → (ℕ → Val) → Prop} {B₁ B₂ : ENNReal}
    (h : LVSpec s P Q (fun _ => B₁)) (hB : B₁ ≤ B₂) :
    LVSpec s P Q (fun _ => B₂) :=
  lvSpec_weaken h (fun _ hp => hp) (fun _ _ _ hq _ => hq) (fun _ _ => hB)

/-- Reusable bit-length upper bound for `valOfDyadicMat M`. -/
lemma bitLen_valOfDyadicMat_le {N : ℕ} (M : DyadicMat N) :
    (valOfDyadicMat M).bitLen ≤ 1 + N * (2 + N * (3 * M.maxBitLen + 8)) := by
  have hrow : ∀ r : Fin N,
      (valOfFinVec valOfDyadicC (M r)).bitLen ≤ 1 + N * (3 * M.maxBitLen + 8) := fun r => by
    have h := bitLen_valOfFinVec_le (fun c => by
      have h1 := bitLen_valOfDyadicC_le (M r c)
      have h2 : (M r c).coordBitLen ≤ M.maxBitLen :=
        Finset.le_sup (f := fun p : Fin N × Fin N => (M p.1 p.2).coordBitLen) (Finset.mem_univ (r, c))
      exact le_trans h1 (by omega : 3 * (M r c).coordBitLen + 7 ≤ 3 * M.maxBitLen + 7))
    rwa [show 1 + (3 * M.maxBitLen + 7) = 3 * M.maxBitLen + 8 by omega] at h
  have hmat := bitLen_valOfFinVec_le (enc := fun i : Fin N => valOfFinVec valOfDyadicC (M i))
    (f := id) hrow
  have h1 : 1 + (1 + N * (3 * M.maxBitLen + 8)) = 2 + N * (3 * M.maxBitLen + 8) := by omega
  rw [h1] at hmat
  exact hmat

lemma detSpec_step {s rest : DetProg} {Pre : (ℕ → Val) → Prop}
    {Post₁ : (ℕ → Val) → (ℕ → Val) → Prop} {Mid Post : (ℕ → Val) → Prop} {B₁ B₂ : ℕ}
    (hs : DetSpec s Pre Post₁ (fun _ => B₁))
    (hMid : ∀ env env₁, Pre env → Post₁ env env₁ → (∀ r ∉ s.mods, env₁ r = env r) → Mid env₁)
    (hRest : DetSpec rest Mid (fun _ env' => Post env') (fun _ => B₂)) :
    DetSpec (s ;; rest) Pre (fun _ env' => Post env') (fun _ => 1 + B₁ + B₂) :=
  detSpec_seq_const hs hRest hMid (fun _ _ _ _ _ hp₂ _ _ => hp₂)

lemma detSpec_step_assign {dst : ℕ} {e : Expr} {rest : DetProg}
    {Pre Mid Post : (ℕ → Val) → Prop} {B₁ B₂ : ℕ}
    (hStep : ∀ env, Pre env → Mid (envSet env dst (evalExpr env e).1) ∧ (evalExpr env e).2 ≤ B₁)
    (hRest : DetSpec rest Mid (fun _ env' => Post env') (fun _ => B₂)) :
    DetSpec (.assign dst e ;; rest) Pre (fun _ env' => Post env') (fun _ => 1 + B₁ + B₂) :=
  detSpec_step
    (detSpec_assign_const dst e Pre (fun env => (evalExpr env e).1) B₁
      (fun _ _ => rfl) (fun env hP => (hStep env hP).2))
    (fun env _ hP h1 _ => by rw [h1]; exact (hStep env hP).1)
    hRest

lemma detSpec_last_assign {dst : ℕ} {e : Expr} {Pre Post : (ℕ → Val) → Prop} {B : ℕ}
    (hStep : ∀ env, Pre env → Post (envSet env dst (evalExpr env e).1) ∧ (evalExpr env e).2 ≤ B) :
    DetSpec (.assign dst e) Pre (fun _ env' => Post env') (fun _ => B) :=
  detSpec_weaken
    (detSpec_assign_const dst e Pre (fun env => (evalExpr env e).1) B
      (fun _ _ => rfl) (fun env hP => (hStep env hP).2))
    (fun _ h => h)
    (fun env _ hP h1 _ => by rw [h1]; exact (hStep env hP).1)
    (fun _ _ => le_rfl)

lemma lvSpec_step {s rest : RandomProg} {Pre : (ℕ → Val) → Prop}
    {Post₁ : (ℕ → Val) → (ℕ → Val) → Prop} {Mid Post : (ℕ → Val) → Prop} {B₁ B₂ : ENNReal}
    (hs : LVSpec s Pre Post₁ (fun _ => B₁))
    (hMid : ∀ env env₁, Pre env → Post₁ env env₁ → (∀ r ∉ s.mods, env₁ r = env r) → Mid env₁)
    (hRest : LVSpec rest Mid (fun _ env' => Post env') (fun _ => B₂)) :
    LVSpec (.seq s rest) Pre (fun _ env' => Post env') (fun _ => 1 + B₁ + B₂) :=
  lvSpec_seq_const hs hRest hMid (fun _ _ _ _ _ hp₂ _ _ => hp₂) (fun _ _ _ _ _ => le_rfl)

lemma lvSpec_assign_const (dst : ℕ) (e : Expr) (Pre : (ℕ → Val) → Prop)
    (val : (ℕ → Val) → Val) (B : ℕ)
    (hval : ∀ env, Pre env → (evalExpr env e).1 = val env)
    (hB : ∀ env, Pre env → (evalExpr env e).2 ≤ B) :
    LVSpec (.assign dst e) Pre (fun env env' => env' = envSet env dst (val env))
      (fun _ => (B : ENNReal)) :=
  lvSpec_of_det (detSpec_assign_const dst e Pre val B hval hB)

lemma lvSpec_step_assign {dst : ℕ} {e : Expr} {rest : RandomProg}
    {Pre Mid Post : (ℕ → Val) → Prop} {B₁ : ℕ} {B₂ : ENNReal}
    (hStep : ∀ env, Pre env → Mid (envSet env dst (evalExpr env e).1) ∧ (evalExpr env e).2 ≤ B₁)
    (hRest : LVSpec rest Mid (fun _ env' => Post env') (fun _ => B₂)) :
    LVSpec (.seq (.assign dst e) rest) Pre (fun _ env' => Post env')
      (fun _ => 1 + (B₁ : ENNReal) + B₂) :=
  lvSpec_step
    (lvSpec_assign_const dst e Pre (fun env => (evalExpr env e).1) B₁
      (fun _ _ => rfl) (fun env hP => (hStep env hP).2))
    (fun env _ hP h1 _ => by rw [h1]; exact (hStep env hP).1)
    hRest

lemma lvSpec_skip (Pre : (ℕ → Val) → Prop) :
    LVSpec (.skip : RandomProg) Pre (fun env env' => env' = env) (fun _ => 1) := by
  simpa [Stmt.lift] using lvSpec_of_det (detSpec_skip Pre)

lemma lvSpec_ite_const {cond : Expr} {t f : RandomProg}
    {Pre : (ℕ → Val) → Prop} {Post : (ℕ → Val) → (ℕ → Val) → Prop}
    {Bg : ℕ} {Bt Bf : ENNReal}
    (hg : ∀ env, Pre env → (evalExpr env cond).2 ≤ Bg)
    (ht : LVSpec t (fun env => Pre env ∧ (evalExpr env cond).1.toBool = true) Post (fun _ => Bt))
    (hf : LVSpec f (fun env => Pre env ∧ (evalExpr env cond).1.toBool = false) Post (fun _ => Bf)) :
    LVSpec (.ite cond t f) Pre Post (fun _ => (Bg : ENNReal) + max Bt Bf) := by
  refine lvSpec_weaken (lvSpec_ite ht hf) (fun _ h => h) (fun _ _ _ hp _ => hp) ?_
  intro env hP
  refine add_le_add (Nat.cast_le.mpr (hg env hP)) ?_
  split_ifs
  · exact le_max_left Bt Bf
  · exact le_max_right Bt Bf

lemma haltE_skip (env : ℕ → Val) (f : (ℕ → Val) → ℕ → ENNReal) :
    haltE ⟨env, [.skip], 0⟩ f = f env 1 := by
  rw [haltE_step]
  simp only [stepRand, FDist.E_enn_dirac, zero_add]
  exact haltE_done (c := ⟨env, [], 1⟩) rfl f

lemma haltE_assign (dst : ℕ) (e : Expr) (env : ℕ → Val) (f : (ℕ → Val) → ℕ → ENNReal) :
    haltE ⟨env, [.assign dst e], 0⟩ f =
      f (envSet env dst (evalExpr env e).1) (evalExpr env e).2 := by
  rw [haltE_step]
  simp only [stepRand, FDist.E_enn_dirac, zero_add]
  exact haltE_done (c := ⟨envSet env dst (evalExpr env e).1, [], (evalExpr env e).2⟩) rfl f

lemma haltE_ite (cond : Expr) (t f : RandomProg) (env : ℕ → Val)
    (g : (ℕ → Val) → ℕ → ENNReal) :
    haltE ⟨env, [.ite cond t f], 0⟩ g =
      haltE ⟨env, [if (evalExpr env cond).1.toBool then t else f], 0⟩
        (fun env' k => g env' (k + (evalExpr env cond).2)) := by
  rw [haltE_step]
  simp only [stepRand, FDist.E_enn_dirac, zero_add]
  have hcfg :
      (⟨env, [if (evalExpr env cond).1.toBool then t else f], (evalExpr env cond).2⟩ : Cfg true) =
      (⟨env, [if (evalExpr env cond).1.toBool then t else f], 0⟩ : Cfg true).addCost
        (evalExpr env cond).2 := by
    simp [Cfg.addCost]
  rw [hcfg, haltE_addCost]

lemma haltE_seq_const (s₁ s₂ : RandomProg) (env : ℕ → Val) (g : (ℕ → Val) → ENNReal) :
    haltE ⟨env, [.seq s₁ s₂], 0⟩ (fun e _ => g e) =
      haltE ⟨env, [s₁], 0⟩ (fun e₁ _ => haltE ⟨e₁, [s₂], 0⟩ (fun e₂ _ => g e₂)) :=
  haltE_seq s₁ s₂ env (fun e _ => g e)

lemma haltE_ite_const (cond : Expr) (t f : RandomProg) (env : ℕ → Val)
    (g : (ℕ → Val) → ENNReal) :
    haltE ⟨env, [.ite cond t f], 0⟩ (fun e _ => g e) =
      haltE ⟨env, [if (evalExpr env cond).1.toBool then t else f], 0⟩ (fun e _ => g e) :=
  haltE_ite cond t f env (fun e _ => g e)

lemma haltE_lift_det_const {P : DetProg} {Pre : (ℕ → Val) → Prop}
    {Post : (ℕ → Val) → (ℕ → Val) → Prop} {B : (ℕ → Val) → ℕ}
    (hP : DetSpec P Pre Post B) {env : ℕ → Val} (hPre : Pre env)
    (f : (ℕ → Val) → (ℕ → Val))
    (hf : ∀ env', Post env env' → (∀ r ∉ P.mods, env' r = env r) → env' = f env)
    (g : (ℕ → Val) → ENNReal) :
    haltE ⟨env, [P.lift], 0⟩ (fun e _ => g e) = g (f env) := by
  obtain ⟨n, hd, hpost, hfr, _⟩ := hP env hPre
  rw [haltE_lift_of_done hd, hf _ hpost hfr]

/-- While-loop core of a counted randomized `for` loop. -/
def whileForR (idx lim : ℕ) (body : RandomProg) : RandomProg :=
  .while (eLt (.var idx) (.var lim))
    (.seq body (.assign idx (.add (.var idx) (.const 1))))

/-- Counted randomized `for` loop `idx := 0; while idx < lim { body; idx := idx + 1 }`. -/
def progForLV (idx lim : ℕ) (body : RandomProg) : RandomProg :=
  .seq (.assign idx (.const 0)) (whileForR idx lim body)

lemma whileForR_mods (idx lim : ℕ) (body : RandomProg) :
    (whileForR idx lim body).mods = body.mods ∪ {idx} := by
  simp [whileForR, Stmt.mods]

lemma progForLV_mods (idx lim : ℕ) (body : RandomProg) :
    (progForLV idx lim body).mods = {idx} ∪ body.mods := by
  ext r
  simp [progForLV, whileForR, Stmt.mods, or_comm]

private lemma eLt_var_nat_eval (env : ℕ → Val) (idx lim i n : ℕ)
    (hi : i ≤ n) (hix : env idx = valOfNat i) (hlm : env lim = valOfNat n) :
    (evalExpr env (eLt (.var idx) (.var lim))).1 = .int (if i < n then 1 else 0) ∧
    (evalExpr env (eLt (.var idx) (.var lim))).2 ≤ 5 * n.size + 17 := by
  have h1 : (1 : ℕ).size = 1 := nat_size_one
  have hsi : i.size ≤ n.size := nat_size_mono hi
  have hsi1 : (i + 1).size ≤ n.size + 1 := le_trans (nat_size_succ_le i) (by omega)
  have h1z : ((i : ℤ) + 1 ≤ (n : ℤ)) ↔ i < n := by omega
  simp only [eLt, evalExpr, hix, hlm, valOfNat, Val.bitLen_int, Int.natAbs_natCast,
    Int.natAbs_one, int_natAbs_natCast_add_one, h1]
  constructor
  · by_cases hlt : i < n
    · rw [if_pos hlt, if_pos (h1z.2 hlt)]
    · rw [if_neg hlt, if_neg (fun h => hlt (h1z.1 h))]
  · omega

lemma haltE_whileForR_done (idx lim n : ℕ) (body : RandomProg) (env : ℕ → Val)
    (hix : env idx = valOfNat n) (hlm : env lim = valOfNat n)
    (g : (ℕ → Val) → ENNReal) :
    haltE ⟨env, [whileForR idx lim body], 0⟩ (fun e _ => g e) = g env := by
  obtain ⟨hval, _⟩ := eLt_var_nat_eval env idx lim n n le_rfl hix hlm
  rw [if_neg (lt_irrefl n)] at hval
  rw [haltE_step]
  simp only [whileForR, stepRand, hval, Val.toBool_int_zero, Bool.false_eq_true, ↓reduceIte,
    FDist.E_enn_dirac]
  exact haltE_done (c := ⟨env, [], 0 + (evalExpr env (eLt (.var idx) (.var lim))).2⟩) rfl _

lemma haltE_whileForR_step (idx lim i n : ℕ) (body : RandomProg) (env : ℕ → Val)
    (hi : i < n) (hidx_notin : idx ∉ body.mods)
    (hix : env idx = valOfNat i) (hlm : env lim = valOfNat n)
    (g : (ℕ → Val) → ENNReal) :
    haltE ⟨env, [whileForR idx lim body], 0⟩ (fun e _ => g e) =
      haltE ⟨env, [body], 0⟩ (fun e₁ _ =>
        haltE ⟨envSet e₁ idx (valOfNat (i + 1)), [whileForR idx lim body], 0⟩ (fun e₂ _ => g e₂)) := by
  obtain ⟨hval, _⟩ := eLt_var_nat_eval env idx lim i n (le_of_lt hi) hix hlm
  rw [if_pos hi] at hval
  rw [haltE_step]
  simp only [whileForR, stepRand, hval, Val.toBool_int_one, ↓reduceIte, FDist.E_enn_dirac]
  set c_g := (evalExpr env (eLt (.var idx) (.var lim))).2
  set stepStmt : RandomProg := .seq body (.assign idx (.add (.var idx) (.const 1)))
  have hcfg1 : (⟨env, [stepStmt, whileForR idx lim body], 0 + c_g⟩ : Cfg true) =
      ((⟨env, [stepStmt], 0⟩ : Cfg true).addCost c_g).pushTodo [whileForR idx lim body] := by
    simp [Cfg.addCost, Cfg.pushTodo, whileForR, stepStmt]
  change haltE ⟨env, [stepStmt, whileForR idx lim body], 0 + c_g⟩ (fun e _ => g e) = _
  rw [hcfg1, haltE_pushTodo, haltE_addCost]
  have hcfg2 : ∀ (e₁ : ℕ → Val) (k₁ : ℕ),
      haltE ⟨e₁, [whileForR idx lim body], k₁ + c_g⟩ (fun e₂ _ => g e₂) =
        haltE ⟨e₁, [whileForR idx lim body], 0⟩ (fun e₂ _ => g e₂) := by
    intro e₁ k₁
    have hc : (⟨e₁, [whileForR idx lim body], k₁ + c_g⟩ : Cfg true) =
        (⟨e₁, [whileForR idx lim body], 0⟩ : Cfg true).addCost (k₁ + c_g) := by
      simp [Cfg.addCost]
    rw [hc, haltE_addCost]
  simp_rw [hcfg2]
  rw [haltE_seq_const]
  refine haltE_congr_reach fun e₁ hr₁ _ => ?_
  rw [haltE_assign]
  have he1_idx : e₁ idx = valOfNat i := by
    rw [reachHalted_frame hr₁ idx hidx_notin, hix]
  have hinc : (evalExpr e₁ (.add (.var idx) (.const 1))).1 = valOfNat (i + 1) := by
    simp [evalExpr, he1_idx, valOfNat]
  rw [hinc]
  rfl

/-- Per-step Hoare + expected-cost rule for the randomized counted `for` loop `progForLV`. -/
theorem lvSpec_forR (idx lim n : ℕ) (body : RandomProg)
    (Inv : ℕ → (ℕ → Val) → Prop) (B_step : ℕ → ENNReal)
    (hidx_ne_lim : idx ≠ lim)
    (hidx_notin : idx ∉ body.mods)
    (hlim_notin : lim ∉ body.mods)
    (hInv_idx : ∀ i env v, Inv i env → Inv i (envSet env idx v))
    (hBody : ∀ i, i < n →
      LVSpec body
        (fun env => Inv i env ∧ env idx = valOfNat i ∧ env lim = valOfNat n)
        (fun _ env' => Inv (i + 1) env')
        (fun _ => B_step i)) :
    LVSpec (progForLV idx lim body)
      (fun env => Inv 0 env ∧ env lim = valOfNat n)
      (fun _ env' => Inv n env' ∧ env' idx = valOfNat n ∧ env' lim = valOfNat n)
      (fun _ => ((1 + 2 + (5 * n.size + 17) : ℕ) : ENNReal) +
        ∑ i ∈ Finset.range n,
          (B_step i + ((5 * n.size + 17 + 1 + (2 * n.size + 10) : ℕ) : ENNReal))) := by
  set G : ℕ := 5 * n.size + 17
  set I : ℕ := 2 * n.size + 10
  have hWhile : ∀ k i env, i + k = n → Inv i env → env idx = valOfNat i → env lim = valOfNat n →
      termProb_env (whileForR idx lim body) env = 1 ∧
      (∀ env', ReachHalted (whileForR idx lim body) env env' →
        (Inv n env' ∧ env' idx = valOfNat n ∧ env' lim = valOfNat n) ∧
        ∀ r ∉ (whileForR idx lim body).mods, env' r = env r) ∧
      expectedCost_env (whileForR idx lim body) env ≤
        (G : ENNReal) + ∑ j ∈ Finset.range k, (B_step (i + j) + ((G + 1 + I : ℕ) : ENNReal)) := by
    intro k
    induction k with
    | zero =>
      intro i env hik hInv hix hlm
      have hin : i = n := by omega
      subst hin
      obtain ⟨hval, hcost_g⟩ := eLt_var_nat_eval env idx lim i i le_rfl hix hlm
      rw [if_neg (lt_irrefl i)] at hval
      have hterm : termProb_env (whileForR idx lim body) env = 1 := by
        unfold termProb_env
        exact haltE_whileForR_done idx lim i body env hix hlm (fun _ => 1)
      refine ⟨hterm, ?_, ?_⟩
      · intro env' hreach
        classical
        refine ⟨?_, reachHalted_frame hreach⟩
        rw [reachHalted_iff_haltE_pos] at hreach
        have heq := haltE_whileForR_done idx lim i body env hix hlm
          (fun e => if e = env' then 1 else 0)
        rw [heq] at hreach
        have h' : env = env' := by
          by_contra hne; simp [hne] at hreach
        subst h'
        exact ⟨hInv, hix, hlm⟩
      · rw [expectedCost_env_eq_haltE _ env hterm, haltE_step]
        simp only [whileForR, stepRand, hval, Val.toBool_int_zero, Bool.false_eq_true,
          ↓reduceIte, FDist.E_enn_dirac, zero_add]
        rw [haltE_done (c := ⟨env, [], (evalExpr env (eLt (.var idx) (.var lim))).2⟩) rfl]
        simp only [Finset.range_zero, Finset.sum_empty, add_zero]
        exact Nat.cast_le.mpr hcost_g
    | succ k ih =>
      intro i env hik hInv hix hlm
      have hlt : i < n := by omega
      obtain ⟨hval, hcost_g⟩ := eLt_var_nat_eval env idx lim i n (le_of_lt hlt) hix hlm
      rw [if_pos hlt] at hval
      set c_g := (evalExpr env (eLt (.var idx) (.var lim))).2
      set stepStmt : RandomProg := .seq body (.assign idx (.add (.var idx) (.const 1)))
      have hInc : LVSpec (.assign idx (.add (.var idx) (.const 1)))
          (fun e => Inv (i + 1) e ∧ e idx = valOfNat i ∧ e lim = valOfNat n)
          (fun e e' => e' = envSet e idx (valOfNat (i + 1)))
          (fun _ => (I : ENNReal)) := by
        refine lvSpec_assign_const idx (.add (.var idx) (.const 1)) _
          (fun _ => valOfNat (i + 1)) I ?_ ?_
        · intro e ⟨_, heix, _⟩; simp [evalExpr, heix, valOfNat]
        · intro e ⟨_, heix, _⟩
          have h1 : (1 : ℕ).size = 1 := nat_size_one
          have hsi : i.size ≤ n.size := nat_size_mono (le_of_lt hlt)
          simp only [evalExpr, heix, valOfNat, Val.bitLen_int, Int.natAbs_natCast,
            Int.natAbs_one, h1, I]
          omega
      have hStep : LVSpec stepStmt
          (fun e => Inv i e ∧ e idx = valOfNat i ∧ e lim = valOfNat n)
          (fun _ e' => Inv (i + 1) e' ∧ e' idx = valOfNat (i + 1) ∧ e' lim = valOfNat n)
          (fun _ => 1 + B_step i + (I : ENNReal)) :=
        lvSpec_seq_const (hBody i hlt) hInc
          (fun e e₁ ⟨_, heix, helm⟩ hp₁ hfr₁ =>
            ⟨hp₁, by rw [hfr₁ idx hidx_notin]; exact heix,
             by rw [hfr₁ lim hlim_notin]; exact helm⟩)
          (fun e e₁ e₂ ⟨_, _, helm⟩ hp₁ hp₂ hfr₁ _ => by
            refine ⟨?_, ?_, ?_⟩
            · rw [hp₂]; exact hInv_idx (i + 1) e₁ (valOfNat (i + 1)) hp₁
            · rw [hp₂, envSet_self]
            · rw [hp₂, envSet_ne _ hidx_ne_lim.symm, hfr₁ lim hlim_notin, helm])
          (fun _ _ _ _ _ => le_rfl)
      obtain ⟨htS, hpS, hcS⟩ := hStep env ⟨hInv, hix, hlm⟩
      have hunfold : ∀ f : (ℕ → Val) → ℕ → ENNReal,
          haltE ⟨env, [whileForR idx lim body], 0⟩ f =
            haltE ⟨env, [stepStmt], 0⟩ (fun e₁ k₁ =>
              haltE ⟨e₁, [whileForR idx lim body], 0⟩ (fun e₂ k₂ => f e₂ (k₂ + (k₁ + c_g)))) := by
        intro f
        rw [haltE_step]
        simp only [whileForR, stepRand, hval, Val.toBool_int_one, ↓reduceIte, FDist.E_enn_dirac]
        have hcfg1 : (⟨env, [stepStmt, whileForR idx lim body], 0 + c_g⟩ : Cfg true) =
            ((⟨env, [stepStmt], 0⟩ : Cfg true).addCost c_g).pushTodo [whileForR idx lim body] := by
          simp [Cfg.addCost, Cfg.pushTodo, whileForR, stepStmt]
        change haltE ⟨env, [stepStmt, whileForR idx lim body], 0 + c_g⟩ f = _
        rw [hcfg1, haltE_pushTodo, haltE_addCost]
        refine congrArg (haltE ⟨env, [stepStmt], 0⟩) ?_
        funext e₁ k₁
        have hcfg2 : (⟨e₁, [whileForR idx lim body], k₁ + c_g⟩ : Cfg true) =
            (⟨e₁, [whileForR idx lim body], 0⟩ : Cfg true).addCost (k₁ + c_g) := by
          simp [Cfg.addCost]
        rw [hcfg2, haltE_addCost]
        rfl
      have hterm : termProb_env (whileForR idx lim body) env = 1 := by
        unfold termProb_env
        rw [hunfold]
        calc haltE ⟨env, [stepStmt], 0⟩ (fun e₁ _ => termProb_env (whileForR idx lim body) e₁)
            = haltE ⟨env, [stepStmt], 0⟩ (fun _ _ => 1) := by
              refine haltE_congr_reach fun e₁ hr₁ _ => ?_
              obtain ⟨⟨hI1, hix1, hlm1⟩, _⟩ := hpS e₁ hr₁
              exact (ih (i + 1) e₁ (by omega) hI1 hix1 hlm1).1
          _ = 1 := htS
      refine ⟨hterm, ?_, ?_⟩
      · intro env' hreach
        classical
        refine ⟨?_, reachHalted_frame hreach⟩
        rw [reachHalted_iff_haltE_pos, hunfold, haltE_pos_iff_reach] at hreach
        obtain ⟨n₁, c₁, hc₁supp, hd₁, hpos₂⟩ := hreach
        have hr₁ : ReachHalted stepStmt env c₁.env := ⟨n₁, c₁, hc₁supp, hd₁, rfl⟩
        obtain ⟨⟨hI1, hix1, hlm1⟩, _⟩ := hpS c₁.env hr₁
        have hr₂ : ReachHalted (whileForR idx lim body) c₁.env env' :=
          (reachHalted_iff_haltE_pos _ c₁.env env').mpr hpos₂
        exact ((ih (i + 1) c₁.env (by omega) hI1 hix1 hlm1).2.1 env' hr₂).1
      · rw [expectedCost_env_eq_haltE _ env hterm, hunfold]
        set tailB : ENNReal :=
          (G : ENNReal) + ∑ j ∈ Finset.range k, (B_step (i + 1 + j) + ((G + 1 + I : ℕ) : ENNReal))
        have hstep1 : haltE ⟨env, [stepStmt], 0⟩ (fun e₁ k₁ =>
              haltE ⟨e₁, [whileForR idx lim body], 0⟩
                (fun _ k₂ => ((k₂ + (k₁ + c_g) : ℕ) : ENNReal))) ≤
            haltE ⟨env, [stepStmt], 0⟩ (fun _ k₁ => tailB + ((k₁ : ENNReal) + (c_g : ENNReal))) := by
          refine haltE_mono_reach fun e₁ hr₁ k₁ => ?_
          obtain ⟨⟨hI1, hix1, hlm1⟩, _⟩ := hpS e₁ hr₁
          obtain ⟨ht2, _, hc2⟩ := ih (i + 1) e₁ (by omega) hI1 hix1 hlm1
          have hcast : ∀ k₂ : ℕ, ((k₂ + (k₁ + c_g) : ℕ) : ENNReal) =
              (k₂ : ENNReal) + ((k₁ : ENNReal) + (c_g : ENNReal)) := by
            intro k₂; push_cast; rfl
          simp_rw [hcast]
          rw [haltE_add]
          have hconst : haltE ⟨e₁, [whileForR idx lim body], 0⟩
              (fun _ _ => (k₁ : ENNReal) + (c_g : ENNReal)) =
              (k₁ : ENNReal) + (c_g : ENNReal) := by
            have h1 := haltE_const_mul ⟨e₁, [whileForR idx lim body], 0⟩
              ((k₁ : ENNReal) + (c_g : ENNReal)) (fun _ _ => 1)
            have ht2' : haltE ⟨e₁, [whileForR idx lim body], 0⟩ (fun _ _ => 1) = 1 := ht2
            simpa [ht2'] using h1
          rw [hconst, ← expectedCost_env_eq_haltE _ e₁ ht2]
          exact add_le_add hc2 le_rfl
        have hsum_shift :
            (G : ENNReal) + ∑ j ∈ Finset.range (k + 1),
              (B_step (i + j) + ((G + 1 + I : ℕ) : ENNReal)) =
            tailB + ((1 + B_step i + (I : ENNReal)) + (G : ENNReal)) := by
          rw [Finset.sum_range_succ']
          simp only [tailB, add_zero, Nat.cast_add, Nat.cast_one]
          have hcongr : ∑ j ∈ Finset.range k,
              (B_step (i + (j + 1)) + ((G : ENNReal) + 1 + (I : ENNReal))) =
            ∑ j ∈ Finset.range k,
              (B_step (i + 1 + j) + ((G : ENNReal) + 1 + (I : ENNReal))) :=
            Finset.sum_congr rfl fun j _ => by rw [show i + (j + 1) = i + 1 + j by omega]
          rw [hcongr]
          ring
        calc haltE ⟨env, [stepStmt], 0⟩ (fun e₁ k₁ =>
                haltE ⟨e₁, [whileForR idx lim body], 0⟩
                  (fun _ k₂ => ((k₂ + (k₁ + c_g) : ℕ) : ENNReal)))
            ≤ haltE ⟨env, [stepStmt], 0⟩
                (fun _ k₁ => tailB + ((k₁ : ENNReal) + (c_g : ENNReal))) := hstep1
          _ = tailB + (expectedCost_env stepStmt env + (c_g : ENNReal)) := by
              rw [haltE_add (f := fun _ _ => tailB) (g := fun _ k₁ => (k₁ : ENNReal) + (c_g : ENNReal)),
                haltE_add (f := fun _ k₁ => (k₁ : ENNReal)) (g := fun _ _ => (c_g : ENNReal)),
                ← expectedCost_env_eq_haltE stepStmt env htS]
              have h1 := haltE_const_mul ⟨env, [stepStmt], 0⟩ tailB (fun _ _ => 1)
              have h2 := haltE_const_mul ⟨env, [stepStmt], 0⟩ (c_g : ENNReal) (fun _ _ => 1)
              have htS' : haltE ⟨env, [stepStmt], 0⟩ (fun _ _ => 1) = 1 := htS
              simp only [mul_one, htS'] at h1 h2
              rw [h1, h2]
          _ ≤ tailB + ((1 + B_step i + (I : ENNReal)) + (G : ENNReal)) :=
              add_le_add le_rfl (add_le_add hcS (Nat.cast_le.mpr hcost_g))
          _ = (G : ENNReal) + ∑ j ∈ Finset.range (k + 1),
                (B_step (i + j) + ((G + 1 + I : ℕ) : ENNReal)) := hsum_shift.symm
  have hInit : LVSpec (.assign idx (.const 0))
      (fun env => Inv 0 env ∧ env lim = valOfNat n)
      (fun env env' => env' = envSet env idx (valOfNat 0))
      (fun _ => (2 : ENNReal)) :=
    lvSpec_assign_const idx (.const 0) _ (fun _ => valOfNat 0) 2
      (fun _ _ => rfl) (fun _ _ => by simp [evalExpr])
  have hWhileSpec : LVSpec (whileForR idx lim body)
      (fun env => Inv 0 env ∧ env idx = valOfNat 0 ∧ env lim = valOfNat n)
      (fun _ env' => Inv n env' ∧ env' idx = valOfNat n ∧ env' lim = valOfNat n)
      (fun _ => (G : ENNReal) + ∑ i ∈ Finset.range n,
        (B_step i + ((G + 1 + I : ℕ) : ENNReal))) := by
    intro env ⟨hI0, hix0, hlm⟩
    simpa [Nat.zero_add] using hWhile n 0 env (Nat.zero_add n) hI0 hix0 hlm
  refine lvSpec_weaken (lvSpec_seq_const hInit hWhileSpec ?_ ?_ (fun _ _ _ _ _ => le_rfl))
    (fun _ h => h) (fun _ _ _ hp _ => hp) ?_
  · intro env env₁ ⟨hI0, hlm⟩ h1 _
    refine ⟨?_, ?_, ?_⟩
    · rw [h1]; exact hInv_idx 0 env (valOfNat 0) hI0
    · rw [h1, envSet_self]
    · rw [h1, envSet_ne _ hidx_ne_lim.symm, hlm]
  · intro _ _ _ _ _ hp₂ _ _; exact hp₂
  · intro _ _
    exact le_of_eq (by simp only [G, I]; push_cast; ring)

/-- Constant-step-cost corollary of `lvSpec_forR`. -/
theorem lvSpec_forR_const (idx lim n : ℕ) (body : RandomProg)
    (Inv : ℕ → (ℕ → Val) → Prop) (B_body : ENNReal)
    (hidx_ne_lim : idx ≠ lim)
    (hidx_notin : idx ∉ body.mods)
    (hlim_notin : lim ∉ body.mods)
    (hInv_idx : ∀ i env v, Inv i env → Inv i (envSet env idx v))
    (hBody : ∀ i, i < n →
      LVSpec body
        (fun env => Inv i env ∧ env idx = valOfNat i ∧ env lim = valOfNat n)
        (fun _ env' => Inv (i + 1) env')
        (fun _ => B_body)) :
    LVSpec (progForLV idx lim body)
      (fun env => Inv 0 env ∧ env lim = valOfNat n)
      (fun _ env' => Inv n env' ∧ env' idx = valOfNat n ∧ env' lim = valOfNat n)
      (fun _ => ((1 + 2 + (5 * n.size + 17) : ℕ) : ENNReal) +
        (n : ENNReal) * (B_body + ((5 * n.size + 17 + 1 + (2 * n.size + 10) : ℕ) : ENNReal))) := by
  have h := lvSpec_forR idx lim n body Inv (fun _ => B_body) hidx_ne_lim hidx_notin hlim_notin
    hInv_idx hBody
  simpa only [Finset.sum_const, Finset.card_range, nsmul_eq_mul] using h

end RandCombinators

/-! ## Section 3: Exact uniform coin samplers (`progRandNat`, `progRandBits`) -/

section UniformSamplers

/-- Draw a uniform natural number in `0 .. 2^r - 1` using `r` fair coins.
Scratch block: `[base, base + 2)`. -/
def progRandNat (rReg dst base : ℕ) : RandomProg :=
  let rIdx := base
  let rBit := base + 1
  .seq (.assign dst (.const 0))
    (progForLV rIdx rReg
      (.seq (.coin rBit rfl)
        (.assign dst (.add (.mul (.const 2) (.var dst)) (.var rBit)))))

lemma progRandNat_mods (rReg dst base : ℕ) :
    (progRandNat rReg dst base).mods = {dst, base, base + 1} := by
  ext r
  simp [progRandNat, progForLV_mods, Stmt.mods]
  tauto

/-- Bit-cost upper bound for `progRandNat`. -/
def costRandNat (r : ℕ) : ℕ := 30 * (r + 1) ^ 2 + 40

theorem progRandNat_spec (rReg dst base r : ℕ)
    (hdst_ne_r : dst ≠ rReg) (hr_out : OutBlock rReg base 2) (hdst_out : OutBlock dst base 2) :
    LVSpec (progRandNat rReg dst base)
      (fun env => env rReg = valOfNat r)
      (fun _ env' => ∃ u < 2 ^ r, env' dst = valOfNat u)
      (fun _ => (costRandNat r : ENNReal)) := by
  have hidx_ne_r : base ≠ rReg := (outBlock_ne_inBlock hr_out ⟨le_rfl, by omega⟩).symm
  have hbit_ne_r : base + 1 ≠ rReg := (outBlock_ne_inBlock hr_out ⟨by omega, by omega⟩).symm
  have hidx_ne_dst : base ≠ dst := (outBlock_ne_inBlock hdst_out ⟨le_rfl, by omega⟩).symm
  have hbit_ne_dst : base + 1 ≠ dst := (outBlock_ne_inBlock hdst_out ⟨by omega, by omega⟩).symm
  set body : RandomProg :=
    .seq (.coin (base + 1) rfl) (.assign dst (.add (.mul (.const 2) (.var dst)) (.var (base + 1))))
  have hidx_notin : base ∉ body.mods := by
    simp only [body, Stmt.mods, Finset.mem_union, Finset.mem_singleton]; omega
  have hr_notin : rReg ∉ body.mods := by
    simp only [body, Stmt.mods, Finset.mem_union, Finset.mem_singleton]; omega
  set Inv : ℕ → (ℕ → Val) → Prop := fun i env => ∃ u < 2 ^ i, env dst = valOfNat u
  have hBody : ∀ i, i < r →
      LVSpec body
        (fun env => Inv i env ∧ env base = valOfNat i ∧ env rReg = valOfNat r)
        (fun _ env' => Inv (i + 1) env')
        (fun _ => ((1 + 1 + (8 * r + 30) : ℕ) : ENNReal)) := by
    intro i hi
    have hCoin : LVSpec (.coin (base + 1) rfl)
        (fun env => Inv i env ∧ env base = valOfNat i ∧ env rReg = valOfNat r)
        (fun env env' => env' = envSet env (base + 1) (.int 0) ∨
          env' = envSet env (base + 1) (.int 1))
        (fun _ => (1 : ENNReal)) := lvSpec_coin (base + 1) _
    have hUpd : LVSpec (.assign dst (.add (.mul (.const 2) (.var dst)) (.var (base + 1))))
        (fun env => ∃ u < 2 ^ i, ∃ b ≤ 1, env dst = valOfNat u ∧ env (base + 1) = valOfNat b)
        (fun _ env' => Inv (i + 1) env')
        (fun _ => ((8 * r + 30 : ℕ) : ENNReal)) := by
      refine lvSpec_weaken (lvSpec_of_det (detSpec_assign dst
        (.add (.mul (.const 2) (.var dst)) (.var (base + 1))) _))
        (fun _ h => h) ?_ ?_
      · intro env env' ⟨u, hu, b, hb, hud, hbd⟩ heq _
        refine ⟨2 * u + b, ?_, ?_⟩
        · rw [pow_succ']; omega
        · rw [heq, envSet_self]
          simp [evalExpr, hud, hbd, valOfNat]
      · intro env ⟨u, hu, b, hb, hud, hbd⟩
        have h2s : (2 : ℕ).size = 2 := nat_size_two
        have hus : u.size ≤ r := Nat.size_le.mpr (lt_of_lt_of_le hu
          (Nat.pow_le_pow_right (by norm_num) (le_of_lt hi)))
        have hbs : b.size ≤ 1 := Nat.size_le.mpr (by omega)
        have h2us : (2 * u).size ≤ r + 1 := le_trans (nat_size_two_mul_le u) (by omega)
        have h2a : (2 : ℤ).natAbs = 2 := rfl
        have h2ua : ((2 : ℤ) * (u : ℤ)).natAbs = 2 * u := by
          rw [Int.natAbs_mul, h2a, Int.natAbs_natCast]
        have hnat_le : (evalExpr env (.add (.mul (.const 2) (.var dst)) (.var (base + 1)))).2 ≤
            8 * r + 30 := by
          simp only [evalExpr, hud, hbd, valOfNat, Val.bitLen_int, Int.natAbs_natCast,
            h2a, h2ua, h2s]
          omega
        exact Nat.cast_le.mpr hnat_le
    refine lvSpec_weaken (lvSpec_seq_const hCoin hUpd ?_ ?_ (fun _ _ _ _ _ => le_rfl))
      (fun _ h => h) (fun _ _ _ hp _ => hp) ?_
    · intro env env₁ ⟨⟨u, hu, hud⟩, _, _⟩ h1 _
      rcases h1 with rfl | rfl
      · exact ⟨u, hu, 0, by omega, by rw [envSet_ne _ hbit_ne_dst.symm, hud], envSet_self _ _ _⟩
      · exact ⟨u, hu, 1, by omega, by rw [envSet_ne _ hbit_ne_dst.symm, hud], envSet_self _ _ _⟩
    · intro _ _ _ _ _ hp₂ _ _; exact hp₂
    · intro _ _; norm_cast
  have hLoop := lvSpec_forR_const base rReg r body Inv
    ((1 + 1 + (8 * r + 30) : ℕ) : ENNReal) hidx_ne_r hidx_notin hr_notin
    (fun i env v ⟨u, hu, hud⟩ => ⟨u, hu, by rw [envSet_ne _ hidx_ne_dst.symm, hud]⟩)
    hBody
  have hInit : LVSpec (.assign dst (.const 0)) (fun env => env rReg = valOfNat r)
      (fun env env' => env' = envSet env dst (valOfNat 0)) (fun _ => (2 : ENNReal)) :=
    lvSpec_assign_const dst (.const 0) _ (fun _ => valOfNat 0) 2
      (fun _ _ => rfl) (fun _ _ => by simp [evalExpr])
  refine lvSpec_weaken (lvSpec_seq_const hInit hLoop ?_ ?_ (fun _ _ _ _ _ => le_rfl))
    (fun _ h => h) (fun _ _ _ hp _ => hp) ?_
  · intro env env₁ hr h1 _
    exact ⟨⟨0, by positivity, by rw [h1, envSet_self]⟩,
      by rw [h1, envSet_ne _ hdst_ne_r.symm, hr]⟩
  · intro _ _ _ _ _ ⟨hIn, _, _⟩ _ _; exact hIn
  · intro _ _
    have hrs : r.size ≤ r := nat_size_le_self r
    have hnat : 1 + 2 + ((1 + 2 + (5 * r.size + 17)) +
        r * ((1 + 1 + (8 * r + 30)) + (5 * r.size + 17 + 1 + (2 * r.size + 10)))) ≤
        costRandNat r := by
      unfold costRandNat
      nlinarith
    have hcast : (1 : ENNReal) + 2 + (((1 + 2 + (5 * r.size + 17) : ℕ) : ENNReal) +
        (r : ENNReal) * (((1 + 1 + (8 * r + 30) : ℕ) : ENNReal) +
          ((5 * r.size + 17 + 1 + (2 * r.size + 10) : ℕ) : ENNReal))) =
        ((1 + 2 + ((1 + 2 + (5 * r.size + 17)) +
          r * ((1 + 1 + (8 * r + 30)) + (5 * r.size + 17 + 1 + (2 * r.size + 10)))) : ℕ) :
          ENNReal) := by
      push_cast; ring
    rw [hcast]
    exact Nat.cast_le.mpr hnat

lemma haltE_progRandNat (rReg dst base r : ℕ) (env : ℕ → Val)
    (hdst_ne_r : dst ≠ rReg) (hr_out : OutBlock rReg base 2) (hdst_out : OutBlock dst base 2)
    (hr : env rReg = valOfNat r) (g : (ℕ → Val) → ENNReal)
    (hg_inv : ∀ e v₁ v₂, g (envSet (envSet e base v₁) (base + 1) v₂) = g e) :
    haltE ⟨env, [progRandNat rReg dst base], 0⟩ (fun e _ => g e) =
      (2⁻¹ : ENNReal) ^ r * ∑ u ∈ Finset.range (2 ^ r), g (envSet env dst (valOfNat u)) := by
  have hidx_ne_r : base ≠ rReg := (outBlock_ne_inBlock hr_out ⟨le_rfl, by omega⟩).symm
  have hbit_ne_r : base + 1 ≠ rReg := (outBlock_ne_inBlock hr_out ⟨by omega, by omega⟩).symm
  have hidx_ne_dst : base ≠ dst := (outBlock_ne_inBlock hdst_out ⟨le_rfl, by omega⟩).symm
  have hbit_ne_dst : base + 1 ≠ dst := (outBlock_ne_inBlock hdst_out ⟨by omega, by omega⟩).symm
  have hg_idx : ∀ e v, g (envSet e base v) = g e := by
    intro e v
    have h1 := hg_inv e v (e (base + 1))
    have h2 : envSet (envSet e base v) (base + 1) (e (base + 1)) = envSet e base v := by
      funext x; by_cases hx : x = base + 1 <;> simp [envSet, hx]
    rw [h2] at h1; exact h1
  set body : RandomProg :=
    .seq (.coin (base + 1) rfl) (.assign dst (.add (.mul (.const 2) (.var dst)) (.var (base + 1))))
  have hidx_notin : base ∉ body.mods := by
    simp only [body, Stmt.mods, Finset.mem_union, Finset.mem_singleton]; omega
  have hhalf : ENNReal.ofReal (1 / 2) = (2⁻¹ : ENNReal) := by
    rw [one_div, ENNReal.ofReal_inv_of_pos (by norm_num), ENNReal.ofReal_ofNat]
  have haux : ∀ k i a e, i + k = r → e base = valOfNat i → e rReg = valOfNat r →
      e dst = valOfNat a →
      haltE ⟨e, [whileForR base rReg body], 0⟩ (fun e' _ => g e') =
        (2⁻¹ : ENNReal) ^ k * ∑ u ∈ Finset.range (2 ^ k),
          g (envSet e dst (valOfNat (a * 2 ^ k + u))) := by
    intro k
    induction k with
    | zero =>
      intro i a e hik hix hlm hdst
      have hin : i = r := by omega
      subst hin
      rw [haltE_whileForR_done base rReg i body e hix hlm]
      simp only [pow_zero, one_mul, Finset.range_one, Finset.sum_singleton, mul_one, add_zero]
      have heq : envSet e dst (valOfNat a) = e := by
        funext x; by_cases hx : x = dst <;> simp [envSet, hx, hdst]
      rw [heq]
    | succ k ih =>
      intro i a e hik hix hlm hdst
      rw [haltE_whileForR_step base rReg i r body e (by omega) hidx_notin hix hlm]
      rw [haltE_seq_const, haltE_coin]
      simp only [haltE_assign, hhalf]
      have heval : ∀ b : ℕ,
          (evalExpr (envSet e (base + 1) (valOfNat b))
            (.add (.mul (.const 2) (.var dst)) (.var (base + 1)))).1 =
          valOfNat (2 * a + b) := by
        intro b
        simp [evalExpr, envSet_ne _ hbit_ne_dst.symm, hdst, envSet_self, valOfNat]
      have hbranch : ∀ b : ℕ,
          haltE ⟨envSet (envSet (envSet e (base + 1) (valOfNat b)) dst
              (evalExpr (envSet e (base + 1) (valOfNat b))
                (.add (.mul (.const 2) (.var dst)) (.var (base + 1)))).1)
              base (valOfNat (i + 1)), [whileForR base rReg body], 0⟩ (fun e' _ => g e') =
            (2⁻¹ : ENNReal) ^ k * ∑ u ∈ Finset.range (2 ^ k),
              g (envSet e dst (valOfNat ((2 * a + b) * 2 ^ k + u))) := by
        intro b
        rw [heval b]
        set e_b := envSet (envSet (envSet e (base + 1) (valOfNat b)) dst (valOfNat (2 * a + b)))
          base (valOfNat (i + 1))
        rw [ih (i + 1) (2 * a + b) e_b (by omega)
          (by simp [e_b])
          (by simp [e_b, hidx_ne_r.symm, hdst_ne_r.symm, hbit_ne_r.symm, hlm])
          (by simp [e_b, hidx_ne_dst.symm])]
        congr 1
        refine Finset.sum_congr rfl fun u _ => ?_
        have hcomm : envSet e_b dst (valOfNat ((2 * a + b) * 2 ^ k + u)) =
            envSet (envSet (envSet e dst (valOfNat ((2 * a + b) * 2 ^ k + u)))
              base (valOfNat (i + 1))) (base + 1) (valOfNat b) := by
          funext x
          by_cases hx1 : x = dst
          · subst x; simp [e_b, envSet, hidx_ne_dst.symm, hbit_ne_dst.symm]
          · by_cases hx2 : x = base
            · subst x; simp [e_b, envSet, hx1, show base ≠ base + 1 by omega]
            · by_cases hx3 : x = base + 1
              · subst x; simp [e_b, envSet, hx1, hx2]
              · simp [e_b, envSet, hx1, hx2, hx3]
        rw [hcomm, hg_inv]
      change (2⁻¹ : ENNReal) *
          haltE ⟨envSet (envSet (envSet e (base + 1) (valOfNat 0)) dst
            (evalExpr (envSet e (base + 1) (valOfNat 0))
              (.add (.mul (.const 2) (.var dst)) (.var (base + 1)))).1)
            base (valOfNat (i + 1)), [whileForR base rReg body], 0⟩ (fun e' _ => g e') +
        (2⁻¹ : ENNReal) *
          haltE ⟨envSet (envSet (envSet e (base + 1) (valOfNat 1)) dst
            (evalExpr (envSet e (base + 1) (valOfNat 1))
              (.add (.mul (.const 2) (.var dst)) (.var (base + 1)))).1)
            base (valOfNat (i + 1)), [whileForR base rReg body], 0⟩ (fun e' _ => g e') = _
      rw [hbranch 0, hbranch 1, ← mul_assoc, ← mul_assoc, ← mul_add, ← pow_succ']
      congr 1
      have hsplit : 2 ^ (k + 1) = 2 ^ k + 2 ^ k := by rw [pow_succ', two_mul]
      rw [hsplit, Finset.sum_range_add]
      congr 1
      · refine Finset.sum_congr rfl fun u _ => ?_; congr 3; ring
      · refine Finset.sum_congr rfl fun u _ => ?_; congr 3; ring
  unfold progRandNat progForLV
  rw [haltE_seq_const, haltE_assign, haltE_seq_const, haltE_assign]
  simp only [evalExpr]
  set e₀ := envSet (envSet env dst (valOfNat 0)) base (valOfNat 0)
  change haltE ⟨e₀, [whileForR base rReg body], 0⟩ (fun e' _ => g e') = _
  rw [haux r 0 0 e₀ (Nat.zero_add r)
    (by simp [e₀])
    (by simp [e₀, hidx_ne_r.symm, hdst_ne_r.symm, hr])
    (by simp [e₀, hidx_ne_dst.symm])]
  congr 1
  refine Finset.sum_congr rfl fun u _ => ?_
  have hcomm : envSet e₀ dst (valOfNat (0 * 2 ^ r + u)) =
      envSet (envSet env dst (valOfNat u)) base (valOfNat 0) := by
    funext x
    by_cases hx1 : x = dst
    · subst x; simp [e₀, envSet, hidx_ne_dst.symm]
    · by_cases hx2 : x = base
      · subst x; simp [e₀, envSet, hx1]
      · simp [e₀, envSet, hx1, hx2]
  rw [hcomm, hg_idx]

/-- Draw a uniform bitstring of length `r` (`valOfBits ω`) using `r` fair coins.
Scratch block: `[base, base + 2)`. -/
def progRandBits (rReg dst base : ℕ) : RandomProg :=
  let rIdx := base
  let rBit := base + 1
  .seq (.assign dst .emptyArr)
    (progForLV rIdx rReg
      (.seq (.coin rBit rfl)
        (.assign dst (.push (.var dst) (.var rBit)))))

lemma progRandBits_mods (rReg dst base : ℕ) :
    (progRandBits rReg dst base).mods = {dst, base, base + 1} := by
  ext r
  simp [progRandBits, progForLV_mods, Stmt.mods]
  tauto

/-- Bit-cost upper bound for `progRandBits`. -/
def costRandBits (r : ℕ) : ℕ := 30 * (r + 1) ^ 2 + 40

lemma valOfBits_snoc {i : ℕ} (ω : Bits (Fin i)) (b : Bool) :
    Val.arr (((List.ofFn ω).map valOfBool) ++ [valOfBool b]) =
      valOfBits (Fin.snoc (α := fun _ => Bool) ω b) := by
  simp only [valOfBits, valOfFinVec]
  congr 1
  rw [← List.map_singleton, ← List.map_append]
  congr 1
  apply List.ext_getElem
  · simp
  · intro k hk1 hk2
    have hk2' : k < i + 1 := by simpa using hk2
    rw [List.getElem_ofFn]
    by_cases hki : k < i
    · rw [List.getElem_append_left (by simp [hki]), List.getElem_ofFn]
      simp [Fin.snoc, hki]
    · simp only [List.length_ofFn, List.length_append, List.length_singleton] at hk1
      have hkeq : k = i := by omega
      subst k
      rw [List.getElem_append_right (by simp)]
      simp [List.length_ofFn, Fin.snoc]

theorem progRandBits_spec (rReg dst base r : ℕ)
    (hdst_ne_r : dst ≠ rReg) (hr_out : OutBlock rReg base 2) (hdst_out : OutBlock dst base 2) :
    LVSpec (progRandBits rReg dst base)
      (fun env => env rReg = valOfNat r)
      (fun _ env' => ∃ ω : Bits (Fin r), env' dst = valOfBits ω)
      (fun _ => (costRandBits r : ENNReal)) := by
  have hidx_ne_r : base ≠ rReg := (outBlock_ne_inBlock hr_out ⟨le_rfl, by omega⟩).symm
  have hbit_ne_r : base + 1 ≠ rReg := (outBlock_ne_inBlock hr_out ⟨by omega, by omega⟩).symm
  have hidx_ne_dst : base ≠ dst := (outBlock_ne_inBlock hdst_out ⟨le_rfl, by omega⟩).symm
  have hbit_ne_dst : base + 1 ≠ dst := (outBlock_ne_inBlock hdst_out ⟨by omega, by omega⟩).symm
  set body : RandomProg :=
    .seq (.coin (base + 1) rfl) (.assign dst (.push (.var dst) (.var (base + 1))))
  have hidx_notin : base ∉ body.mods := by
    simp only [body, Stmt.mods, Finset.mem_union, Finset.mem_singleton]; omega
  have hr_notin : rReg ∉ body.mods := by
    simp only [body, Stmt.mods, Finset.mem_union, Finset.mem_singleton]; omega
  set Inv : ℕ → (ℕ → Val) → Prop := fun i env => ∃ ω : Bits (Fin i), env dst = valOfBits ω
  have hBody : ∀ i, i < r →
      LVSpec body
        (fun env => Inv i env ∧ env base = valOfNat i ∧ env rReg = valOfNat r)
        (fun _ env' => Inv (i + 1) env')
        (fun _ => ((1 + 1 + (8 * r + 15) : ℕ) : ENNReal)) := by
    intro i hi
    have hCoin : LVSpec (.coin (base + 1) rfl)
        (fun env => Inv i env ∧ env base = valOfNat i ∧ env rReg = valOfNat r)
        (fun env env' => env' = envSet env (base + 1) (valOfBool false) ∨
          env' = envSet env (base + 1) (valOfBool true))
        (fun _ => (1 : ENNReal)) := lvSpec_coin (base + 1) _
    have hUpd : LVSpec (.assign dst (.push (.var dst) (.var (base + 1))))
        (fun env => ∃ (ω : Bits (Fin i)) (b : Bool),
          env dst = valOfBits ω ∧ env (base + 1) = valOfBool b)
        (fun _ env' => Inv (i + 1) env')
        (fun _ => ((8 * r + 15 : ℕ) : ENNReal)) := by
      refine lvSpec_weaken (lvSpec_of_det (detSpec_assign dst
        (.push (.var dst) (.var (base + 1))) _))
        (fun _ h => h) ?_ ?_
      · intro env env' ⟨ω, b, hω, hb⟩ heq _
        refine ⟨Fin.snoc (α := fun _ => Bool) ω b, ?_⟩
        rw [heq, envSet_self]
        obtain ⟨hv, _⟩ := evalExpr_push_arr env (.var dst) (.var (base + 1))
          ((List.ofFn ω).map valOfBool) hω
        rw [hv]
        simp only [evalExpr, hb]
        exact valOfBits_snoc ω b
      · intro env ⟨ω, b, hω, hb⟩
        obtain ⟨_, hc⟩ := evalExpr_push_arr env (.var dst) (.var (base + 1))
          ((List.ofFn ω).map valOfBool) hω
        have hbl1 : (valOfBits ω).bitLen ≤ 1 + 4 * i := bitLen_valOfBits_le ω
        have hbl2 : (valOfBool b).bitLen ≤ 3 := bitLen_valOfBool_le b
        have hnat_le : (evalExpr env (.push (.var dst) (.var (base + 1)))).2 ≤ 8 * r + 15 := by
          rw [hc]
          simp only [evalExpr, hω, hb]
          change (valOfBits ω).bitLen + (valOfBool b).bitLen + (valOfBits ω).bitLen +
            (valOfBool b).bitLen ≤ 8 * r + 15
          omega
        exact Nat.cast_le.mpr hnat_le
    refine lvSpec_weaken (lvSpec_seq_const hCoin hUpd ?_ ?_ (fun _ _ _ _ _ => le_rfl))
      (fun _ h => h) (fun _ _ _ hp _ => hp) ?_
    · intro env env₁ ⟨⟨ω, hω⟩, _, _⟩ h1 _
      rcases h1 with rfl | rfl
      · exact ⟨ω, false, by rw [envSet_ne _ hbit_ne_dst.symm, hω], envSet_self _ _ _⟩
      · exact ⟨ω, true, by rw [envSet_ne _ hbit_ne_dst.symm, hω], envSet_self _ _ _⟩
    · intro _ _ _ _ _ hp₂ _ _; exact hp₂
    · intro _ _; norm_cast
  have hLoop := lvSpec_forR_const base rReg r body Inv
    ((1 + 1 + (8 * r + 15) : ℕ) : ENNReal) hidx_ne_r hidx_notin hr_notin
    (fun i env v ⟨ω, hω⟩ => ⟨ω, by rw [envSet_ne _ hidx_ne_dst.symm, hω]⟩)
    hBody
  have hInit : LVSpec (.assign dst .emptyArr) (fun env => env rReg = valOfNat r)
      (fun env env' => env' = envSet env dst (.arr [])) (fun _ => ((1 : ℕ) : ENNReal)) :=
    lvSpec_assign_const dst .emptyArr _ (fun _ => .arr []) 1
      (fun _ _ => rfl) (fun _ _ => by simp [evalExpr])
  refine lvSpec_weaken (lvSpec_seq_const hInit hLoop ?_ ?_ (fun _ _ _ _ _ => le_rfl))
    (fun _ h => h) (fun _ _ _ hp _ => hp) ?_
  · intro env env₁ hr h1 _
    refine ⟨⟨fun j => j.elim0, ?_⟩, by rw [h1, envSet_ne _ hdst_ne_r.symm, hr]⟩
    rw [h1, envSet_self]
    simp [valOfBits, valOfFinVec, valOfList]
  · intro _ _ _ _ _ ⟨hIn, _, _⟩ _ _; exact hIn
  · intro _ _
    have hrs : r.size ≤ r := nat_size_le_self r
    have hnat : 1 + 1 + ((1 + 2 + (5 * r.size + 17)) +
        r * ((1 + 1 + (8 * r + 15)) + (5 * r.size + 17 + 1 + (2 * r.size + 10)))) ≤
        costRandBits r := by
      unfold costRandBits
      nlinarith
    have hcast : (1 : ENNReal) + 1 + (((1 + 2 + (5 * r.size + 17) : ℕ) : ENNReal) +
        (r : ENNReal) * (((1 + 1 + (8 * r + 15) : ℕ) : ENNReal) +
          ((5 * r.size + 17 + 1 + (2 * r.size + 10) : ℕ) : ENNReal))) =
        ((1 + 1 + ((1 + 2 + (5 * r.size + 17)) +
          r * ((1 + 1 + (8 * r + 15)) + (5 * r.size + 17 + 1 + (2 * r.size + 10)))) : ℕ) :
          ENNReal) := by
      push_cast; ring
    simp only [Nat.cast_one]
    rw [hcast]
    exact Nat.cast_le.mpr hnat

lemma haltE_progRandBits (rReg dst base r : ℕ) (env : ℕ → Val)
    (hdst_ne_r : dst ≠ rReg) (hr_out : OutBlock rReg base 2) (hdst_out : OutBlock dst base 2)
    (hr : env rReg = valOfNat r) (g : (ℕ → Val) → ENNReal)
    (hg_inv : ∀ e v₁ v₂, g (envSet (envSet e base v₁) (base + 1) v₂) = g e) :
    haltE ⟨env, [progRandBits rReg dst base], 0⟩ (fun e _ => g e) =
      (2⁻¹ : ENNReal) ^ r * ∑ ω : Bits (Fin r), g (envSet env dst (valOfBits ω)) := by
  have hidx_ne_r : base ≠ rReg := (outBlock_ne_inBlock hr_out ⟨le_rfl, by omega⟩).symm
  have hbit_ne_r : base + 1 ≠ rReg := (outBlock_ne_inBlock hr_out ⟨by omega, by omega⟩).symm
  have hidx_ne_dst : base ≠ dst := (outBlock_ne_inBlock hdst_out ⟨le_rfl, by omega⟩).symm
  have hbit_ne_dst : base + 1 ≠ dst := (outBlock_ne_inBlock hdst_out ⟨by omega, by omega⟩).symm
  have hg_idx : ∀ e v, g (envSet e base v) = g e := by
    intro e v
    have h1 := hg_inv e v (e (base + 1))
    have h2 : envSet (envSet e base v) (base + 1) (e (base + 1)) = envSet e base v := by
      funext x; by_cases hx : x = base + 1 <;> simp [envSet, hx]
    rw [h2] at h1; exact h1
  set body : RandomProg :=
    .seq (.coin (base + 1) rfl) (.assign dst (.push (.var dst) (.var (base + 1))))
  have hidx_notin : base ∉ body.mods := by
    simp only [body, Stmt.mods, Finset.mem_union, Finset.mem_singleton]; omega
  have hhalf : ENNReal.ofReal (1 / 2) = (2⁻¹ : ENNReal) := by
    rw [one_div, ENNReal.ofReal_inv_of_pos (by norm_num), ENNReal.ofReal_ofNat]
  have haux : ∀ k i (pre : Bits (Fin i)) e, i + k = r → e base = valOfNat i →
      e rReg = valOfNat r → e dst = valOfBits pre →
      haltE ⟨e, [whileForR base rReg body], 0⟩ (fun e' _ => g e') =
        (2⁻¹ : ENNReal) ^ k * ∑ suf : Bits (Fin k),
          g (envSet e dst (valOfBits (Fin.append pre suf))) := by
    intro k
    induction k with
    | zero =>
      intro i pre e hik hix hlm hdst
      have hin : i = r := by omega
      subst hin
      rw [haltE_whileForR_done base rReg i body e hix hlm]
      simp only [pow_zero, one_mul, Finset.univ_unique, Finset.sum_singleton]
      have happ : ∀ d : Bits (Fin 0), Fin.append pre d = pre := by
        intro d; funext j; simp [Fin.append, Fin.addCases]; rfl
      rw [happ]
      have heq : envSet e dst (valOfBits pre) = e := by
        funext x; by_cases hx : x = dst <;> simp [envSet, hx, hdst]
      rw [heq]
    | succ k ih =>
      intro i pre e hik hix hlm hdst
      rw [haltE_whileForR_step base rReg i r body e (by omega) hidx_notin hix hlm]
      rw [haltE_seq_const, haltE_coin]
      simp only [haltE_assign, hhalf]
      have heval : ∀ b : Bool,
          (evalExpr (envSet e (base + 1) (valOfBool b))
            (.push (.var dst) (.var (base + 1)))).1 =
          valOfBits (Fin.snoc (α := fun _ => Bool) pre b) := by
        intro b
        have hdst' : (evalExpr (envSet e (base + 1) (valOfBool b)) (.var dst)).1 =
            valOfBits pre := by
          simp [evalExpr, envSet_ne _ hbit_ne_dst.symm, hdst]
        obtain ⟨hv, _⟩ := evalExpr_push_arr _ (.var dst) (.var (base + 1))
          ((List.ofFn pre).map valOfBool) hdst'
        rw [hv]
        simp only [evalExpr, envSet_self]
        exact valOfBits_snoc pre b
      have hbranch : ∀ b : Bool,
          haltE ⟨envSet (envSet (envSet e (base + 1) (valOfBool b)) dst
              (evalExpr (envSet e (base + 1) (valOfBool b))
                (.push (.var dst) (.var (base + 1)))).1)
              base (valOfNat (i + 1)), [whileForR base rReg body], 0⟩ (fun e' _ => g e') =
            (2⁻¹ : ENNReal) ^ k * ∑ suf : Bits (Fin k),
              g (envSet e dst (valOfBits (Fin.append (Fin.snoc (α := fun _ => Bool) pre b) suf))) := by
        intro b
        rw [heval b]
        set pre' := Fin.snoc (α := fun _ => Bool) pre b
        set e_b := envSet (envSet (envSet e (base + 1) (valOfBool b)) dst (valOfBits pre'))
          base (valOfNat (i + 1))
        rw [ih (i + 1) pre' e_b (by omega)
          (by simp [e_b])
          (by simp [e_b, hidx_ne_r.symm, hdst_ne_r.symm, hbit_ne_r.symm, hlm])
          (by simp [e_b, hidx_ne_dst.symm])]
        congr 1
        refine Finset.sum_congr rfl fun suf _ => ?_
        have hcomm : envSet e_b dst (valOfBits (Fin.append pre' suf)) =
            envSet (envSet (envSet e dst (valOfBits (Fin.append pre' suf)))
              base (valOfNat (i + 1))) (base + 1) (valOfBool b) := by
          funext x
          by_cases hx1 : x = dst
          · subst x; simp [e_b, envSet, hidx_ne_dst.symm, hbit_ne_dst.symm]
          · by_cases hx2 : x = base
            · subst x; simp [e_b, envSet, hx1, show base ≠ base + 1 by omega]
            · by_cases hx3 : x = base + 1
              · subst x; simp [e_b, envSet, hx1, hx2]
              · simp [e_b, envSet, hx1, hx2, hx3]
        rw [hcomm, hg_inv]
      change (2⁻¹ : ENNReal) *
          haltE ⟨envSet (envSet (envSet e (base + 1) (valOfBool false)) dst
            (evalExpr (envSet e (base + 1) (valOfBool false))
              (.push (.var dst) (.var (base + 1)))).1)
            base (valOfNat (i + 1)), [whileForR base rReg body], 0⟩ (fun e' _ => g e') +
        (2⁻¹ : ENNReal) *
          haltE ⟨envSet (envSet (envSet e (base + 1) (valOfBool true)) dst
            (evalExpr (envSet e (base + 1) (valOfBool true))
              (.push (.var dst) (.var (base + 1)))).1)
            base (valOfNat (i + 1)), [whileForR base rReg body], 0⟩ (fun e' _ => g e') = _
      rw [hbranch false, hbranch true, ← mul_assoc, ← mul_assoc, ← mul_add, ← pow_succ']
      congr 1
      have hcast_eq : ∀ (b : Bool) (suf : Bits (Fin k)),
          valOfBits (Fin.append (Fin.snoc (α := fun _ => Bool) pre b) suf) =
            valOfBits (Fin.append pre (Fin.cons (α := fun _ => Bool) b suf)) := by
        intro b suf
        simp only [valOfBits, valOfFinVec, valOfList]
        congr 1; congr 1
        apply List.ext_getElem
        · simp [Nat.add_assoc, Nat.add_comm]
        · intro m hm1 hm2
          have hm1' : m < i + 1 + k := by simpa only [List.length_ofFn] using hm1
          have hm2' : m < i + (k + 1) := by simpa only [List.length_ofFn] using hm2
          simp only [List.getElem_ofFn]
          by_cases hmi : m < i
          · have h1 : (⟨m, hm1'⟩ : Fin (i + 1 + k)) =
                Fin.castAdd k (⟨m, by omega⟩ : Fin (i + 1)) := rfl
            have h2 : (⟨m, hm2'⟩ : Fin (i + (k + 1))) =
                Fin.castAdd (k + 1) ⟨m, hmi⟩ := rfl
            rw [h1, h2, Fin.append_left, Fin.append_left]
            simp [Fin.snoc, hmi]
          · by_cases hmeq : m = i
            · subst m
              have h1 : (⟨i, hm1'⟩ : Fin (i + 1 + k)) =
                  Fin.castAdd k (Fin.last i) := rfl
              have h2 : (⟨i, hm2'⟩ : Fin (i + (k + 1))) =
                  Fin.natAdd i (0 : Fin (k + 1)) := by
                ext; simp
              rw [h1, h2, Fin.append_left, Fin.append_right]
              simp
            · have h1 : (⟨m, hm1'⟩ : Fin (i + 1 + k)) =
                  Fin.natAdd (i + 1) ⟨m - (i + 1), by omega⟩ := by ext; simp; omega
              have h2 : (⟨m, hm2'⟩ : Fin (i + (k + 1))) =
                  Fin.natAdd i (Fin.succ ⟨m - (i + 1), by omega⟩) := by ext; simp; omega
              rw [h1, h2, Fin.append_right, Fin.append_right, Fin.cons_succ]
      simp_rw [hcast_eq]
      symm
      rw [← Equiv.sum_comp (Fin.consEquiv (fun _ : Fin (k + 1) => Bool))]
      rw [Fintype.sum_prod_type]
      simp [Fintype.sum_bool, add_comm]
      rfl
  unfold progRandBits progForLV
  rw [haltE_seq_const, haltE_assign, haltE_seq_const, haltE_assign]
  simp only [evalExpr]
  set pre0 : Bits (Fin 0) := fun j => j.elim0
  set e₀ := envSet (envSet env dst (valOfBits pre0)) base (valOfNat 0)
  have hempty : Val.arr [] = valOfBits pre0 := by simp [valOfBits, valOfFinVec, valOfList]
  rw [hempty]
  change haltE ⟨e₀, [whileForR base rReg body], 0⟩ (fun e' _ => g e') = _
  rw [haux r 0 pre0 e₀ (Nat.zero_add r)
    (by simp [e₀])
    (by simp [e₀, hidx_ne_r.symm, hdst_ne_r.symm, hr])
    (by simp [e₀, hidx_ne_dst.symm])]
  congr 1
  refine Finset.sum_congr rfl fun ω _ => ?_
  have happ : valOfBits (Fin.append pre0 ω) = valOfBits ω := by
    simp only [valOfBits, valOfFinVec, valOfList]
    congr 1; congr 1
    apply List.ext_getElem
    · simp
    · intro m hm1 hm2
      simp only [List.getElem_ofFn]
      have h1 : (⟨m, by simpa using hm1⟩ : Fin (0 + r)) =
          Fin.natAdd 0 ⟨m, by simpa using hm2⟩ := by ext; simp
      rw [h1, Fin.append_right]
  rw [happ]
  have hcomm : envSet e₀ dst (valOfBits ω) =
      envSet (envSet env dst (valOfBits ω)) base (valOfNat 0) := by
    funext x
    by_cases hx1 : x = dst
    · subst x; simp [e₀, envSet, hidx_ne_dst.symm]
    · by_cases hx2 : x = base
      · subst x; simp [e₀, envSet, hx1]
      · simp [e₀, envSet, hx1, hx2]
  rw [hcomm, hg_idx]

lemma ennreal_ofReal_bitsLaw_P {r : ℕ} (S : Set (Bits (Fin r))) :
    ENNReal.ofReal ((bitsLaw r).P S) =
      by classical exact (2⁻¹ : ENNReal) ^ r * ∑ ω : Bits (Fin r), if ω ∈ S then 1 else 0 := by
  classical
  unfold FinLaw.P
  simp only [bitsLaw]
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, ENNReal.ofReal_mul (Nat.cast_nonneg _)]
  have hpow : ENNReal.ofReal (1 / 2 ^ r) = (2⁻¹ : ENNReal) ^ r := by
    rw [one_div, ENNReal.ofReal_inv_of_pos (by positivity), ENNReal.ofReal_pow (by norm_num),
      ENNReal.ofReal_ofNat, ENNReal.inv_pow]
  rw [hpow, ENNReal.ofReal_natCast, mul_comm]
  congr 1
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]

lemma ennreal_ofReal_bitsLaw_prod_P {r : ℕ} (S : Set (Bits (Fin r) × Bits (Fin r))) :
    ENNReal.ofReal (((bitsLaw r).prod (bitsLaw r)).P S) =
      by classical exact
        (2⁻¹ : ENNReal) ^ r * ∑ ω₁ : Bits (Fin r),
          ((2⁻¹ : ENNReal) ^ r * ∑ ω₂ : Bits (Fin r), if (ω₁, ω₂) ∈ S then 1 else 0) := by
  classical
  unfold FinLaw.P
  simp only [FinLaw.prod, bitsLaw]
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, ENNReal.ofReal_mul (Nat.cast_nonneg _),
    ENNReal.ofReal_mul (by positivity)]
  have hpow : ENNReal.ofReal (1 / 2 ^ r) = (2⁻¹ : ENNReal) ^ r := by
    rw [one_div, ENNReal.ofReal_inv_of_pos (by positivity), ENNReal.ofReal_pow (by norm_num),
      ENNReal.ofReal_ofNat, ENNReal.inv_pow]
  rw [hpow, ENNReal.ofReal_natCast]
  have hsum :
      (Finset.univ.filter (fun p : Bits (Fin r) × Bits (Fin r) => p ∈ S)).card =
        ∑ ω₁ : Bits (Fin r), ∑ ω₂ : Bits (Fin r), (if (ω₁, ω₂) ∈ S then (1 : ℕ) else 0) := by
    rw [← Fintype.sum_prod_type', ← Finset.sum_filter, Finset.sum_const, smul_eq_mul, mul_one]
  rw [hsum]
  push_cast
  simp_rw [← Finset.mul_sum]
  ring

end UniformSamplers

/-! ## Section 4: Schedule tables (`valOfSchedule`, `progSchedule`) -/

section ScheduleTables

/-- Schedule array packed into a single `BitWhile.Val` of length 13:
`[bexp, LL, kk, tW, gridExpC, uArr, bArr, qArr, hcArr, jcArr, rArr, nArr, slArr]`.
Here `bArr` and `nArr` have length `kk + 2` (heights `0 .. kk + 1`) and the remaining six arrays
have length `kk + 1` (heights `0 .. kk`). -/
def valOfSchedule (q : ℕ) : Val :=
  let kk := Depth.kk q
  .arr [
    valOfNat (Depth.bexp q),
    valOfNat (Depth.LL q),
    valOfNat kk,
    valOfNat (Round.tW q),
    valOfNat (gridExpC q),
    valOfFinVec valOfNat (fun h : Fin (kk + 1) => Round.uB q h.val),
    valOfFinVec valOfNat (fun h : Fin (kk + 2) => Round.bB q h.val),
    valOfFinVec valOfNat (fun h : Fin (kk + 1) => Round.uB q h.val + Round.bB q h.val),
    valOfFinVec valOfNat (fun h : Fin (kk + 1) => Round.hcL q h.val),
    valOfFinVec valOfNat (fun h : Fin (kk + 1) => Round.jcL q h.val),
    valOfFinVec valOfNat (fun h : Fin (kk + 1) => (Round.shp q).R h.val),
    valOfFinVec valOfNat (fun h : Fin (kk + 2) => 2 ^ Round.bB q h.val),
    valOfFinVec valOfNat (fun h : Fin (kk + 1) =>
      Walsh.seedLen (8 * Round.tW q) (2 * Round.tW q) (Round.uB q h.val + Round.bB q h.val))
  ]

lemma bitLen_valOfSchedule_le {q : ℕ} (hq : 4095 ≤ q) :
    (valOfSchedule q).bitLen ≤ 300 * (q + 2) ^ 2 := by
  have hkk : Depth.kk q + 1 ≤ q + 1 := kk_succ_le q
  have hbexp : Depth.bexp q ≤ q := by have := Depth.bexp_lt hq; omega
  have hLL : Depth.LL q ≤ q := by have := Depth.LL_le q; omega
  have hgrid : gridExpC q ≤ 76 + 49 * (Depth.kk q + 1) + q := by
    rw [gridExpC_eq]; exact Round.gridExp_le hq
  have hq_cube : 50 * (q + 1) + 76 ≤ 68 * (q + 1) ^ 3 := by
    have hsq : q + 1 ≤ (q + 1) ^ 2 := Nat.le_self_pow (by decide) _
    have hcb : (q + 1) ^ 2 ≤ (q + 1) ^ 3 := Nat.pow_le_pow_right (by omega) (by decide)
    omega
  have hsz : ∀ m : ℕ, m ≤ 68 * (q + 1) ^ 3 → (valOfNat m).bitLen ≤ 3 * q + 20 := by
    intro m hm
    have hq1 : (q + 1).size ≤ q + 1 := nat_size_le_self (q + 1)
    have hm_le : m.size ≤ 3 * q + 18 := by
      have h1 : m.size ≤ (68 * (q + 1) ^ 3).size := nat_size_mono hm
      have h2 : (68 * (q + 1) ^ 3).size ≤ (68 : ℕ).size + ((q + 1) ^ 3).size :=
        nat_size_mul_le _ _
      have h3 : ((q + 1) ^ 3).size ≤ 3 * (q + 1).size + 1 := nat_size_pow_le _ _
      have h68 : (68 : ℕ).size = 7 := by decide
      omega
    simp only [bitLen_valOfNat]; omega
  have hpow_sz : ∀ e : ℕ, e ≤ q → (valOfNat (2 ^ e)).bitLen ≤ q + 3 := by
    intro e he; simp only [bitLen_valOfNat, nat_size_two_pow]; omega
  have hvec1 : ∀ (f : Fin (Depth.kk q + 1) → ℕ),
      (∀ h, (valOfNat (f h)).bitLen ≤ 3 * q + 20) →
      (valOfFinVec valOfNat f).bitLen ≤ 1 + (q + 1) * (3 * q + 21) := fun f hf =>
    le_trans (bitLen_valOfFinVec_le hf) (by
      have h1 : 1 + (3 * q + 20) = 3 * q + 21 := by omega
      rw [h1]
      have := Nat.mul_le_mul_right (3 * q + 21) hkk; omega)
  have hvec2 : ∀ (f : Fin (Depth.kk q + 2) → ℕ),
      (∀ h, (valOfNat (f h)).bitLen ≤ 3 * q + 20) →
      (valOfFinVec valOfNat f).bitLen ≤ 1 + (q + 2) * (3 * q + 21) := fun f hf =>
    le_trans (bitLen_valOfFinVec_le hf) (by
      have h1 : 1 + (3 * q + 20) = 3 * q + 21 := by omega
      rw [h1]
      have hkk2 : Depth.kk q + 2 ≤ q + 2 := by omega
      have := Nat.mul_le_mul_right (3 * q + 21) hkk2; omega)
  have h1 : (valOfNat (Depth.bexp q)).bitLen ≤ 3 * q + 20 := hsz _ (by omega)
  have h2 : (valOfNat (Depth.LL q)).bitLen ≤ 3 * q + 20 := hsz _ (by omega)
  have h3 : (valOfNat (Depth.kk q)).bitLen ≤ 3 * q + 20 := hsz _ (by omega)
  have h4 : (valOfNat (Round.tW q)).bitLen ≤ 3 * q + 20 :=
    hsz _ (by unfold Round.tW; omega)
  have h5 : (valOfNat (gridExpC q)).bitLen ≤ 3 * q + 20 := hsz _ (by omega)
  have h6 : (valOfFinVec valOfNat (fun h : Fin (Depth.kk q + 1) => Round.uB q h.val)).bitLen ≤
      1 + (q + 1) * (3 * q + 21) :=
    hvec1 _ fun h => hsz _ (by have := uB_le_l hq h.isLt; omega)
  have h7 : (valOfFinVec valOfNat (fun h : Fin (Depth.kk q + 2) => Round.bB q h.val)).bitLen ≤
      1 + (q + 2) * (3 * q + 21) :=
    hvec2 _ fun h => hsz _ (by have := bB_le_l hq h.val; omega)
  have h8 : (valOfFinVec valOfNat (fun h : Fin (Depth.kk q + 1) =>
      Round.uB q h.val + Round.bB q h.val)).bitLen ≤ 1 + (q + 1) * (3 * q + 21) :=
    hvec1 _ fun h => hsz _ (by have := uB_add_bB_le_l hq h.isLt; omega)
  have h9 : (valOfFinVec valOfNat (fun h : Fin (Depth.kk q + 1) => Round.hcL q h.val)).bitLen ≤
      1 + (q + 1) * (3 * q + 21) :=
    hvec1 _ fun h => hsz _ (by
      have h1 := Round.hc_add_jc hq h.val; have h2 := uB_le_l hq h.isLt
      simp only [Round.uB] at h2; omega)
  have h10 : (valOfFinVec valOfNat (fun h : Fin (Depth.kk q + 1) => Round.jcL q h.val)).bitLen ≤
      1 + (q + 1) * (3 * q + 21) :=
    hvec1 _ fun h => hsz _ (by
      have h1 := Round.hc_add_jc hq h.val; have h2 := uB_le_l hq h.isLt
      simp only [Round.uB] at h2; omega)
  have h11 : (valOfFinVec valOfNat (fun h : Fin (Depth.kk q + 1) =>
      (Round.shp q).R h.val)).bitLen ≤ 1 + (q + 1) * (3 * q + 21) :=
    hvec1 _ fun h => le_trans (hpow_sz _ (uB_le_l hq h.isLt)) (by omega)
  have h12 : (valOfFinVec valOfNat (fun h : Fin (Depth.kk q + 2) =>
      2 ^ Round.bB q h.val)).bitLen ≤ 1 + (q + 2) * (3 * q + 21) :=
    hvec2 _ fun h => le_trans (hpow_sz _ (bB_le_l hq h.val)) (by omega)
  have h13 : (valOfFinVec valOfNat (fun h : Fin (Depth.kk q + 1) =>
      Walsh.seedLen (8 * Round.tW q) (2 * Round.tW q)
        (Round.uB q h.val + Round.bB q h.val))).bitLen ≤ 1 + (q + 1) * (3 * q + 21) :=
    hvec1 _ fun h => hsz _ (by
      rw [← polyWalshFamC_r hq h.val]; exact polyWalshFamC_r_le hq h.isLt)
  unfold valOfSchedule
  simp only [Val.bitLen_arr, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  nlinarith

private lemma lamSqDenExpC_eq_sum (u : ℕ → ℕ) :
    ∀ n : ℕ, lamSqDenExpC u n = 20 + ∑ j ∈ Finset.range n, (2 * Depth.ff (u j) - u j - 4)
  | 0 => by simp [lamSqDenExpC]
  | n + 1 => by
    rw [lamSqDenExpC, lamSqDenExpC_eq_sum u n, Finset.sum_range_succ]
    omega

private lemma lamSqDenExpC_eq_rev_sum {q : ℕ} :
    lamSqDenExpC (Depth.uu q) (Depth.kk q + 1) =
      20 + ∑ h ∈ Finset.range (Depth.kk q + 1), (2 * Round.hcL q h - Round.uB q h - 4) := by
  rw [lamSqDenExpC_eq_sum]
  congr 1
  have e : ∀ h, 2 * Round.hcL q h - Round.uB q h - 4 =
      2 * Depth.ff (Depth.uu q (Depth.kk q + 1 - 1 - h)) -
        Depth.uu q (Depth.kk q + 1 - 1 - h) - 4 := fun h => by
    simp [Round.hcL, Round.cbS, Round.uB]
  simp_rw [e]
  exact (Finset.sum_range_reflect (fun j => 2 * Depth.ff (Depth.uu q j) - Depth.uu q j - 4)
    (Depth.kk q + 1)).symm

/-- Deterministic schedule computation `progSchedule (qReg dst base)`.
Computes `valOfSchedule q` into `dst`. Uses 30 scratch registers `[base, base + 30)`. -/
def progSchedule (qReg dst base : ℕ) : DetProg :=
  let rQ := base
  let rQ1 := base + 1
  let rPow5 := base + 2
  let rBexp := base + 3
  let rLL := base + 4
  let rLogArg := base + 5
  let rKk := base + 6
  let rKk1 := base + 7
  let rTW := base + 8
  let rDen := base + 9
  let rLamAcc := base + 10
  let rGrid := base + 11
  let rUArr := base + 12
  let rBArr := base + 13
  let rQArr := base + 14
  let rHcArr := base + 15
  let rJcArr := base + 16
  let rRArr := base + 17
  let rNArr := base + 18
  let rSlArr := base + 19
  let rH := base + 20
  let rCurB := base + 21
  let rU := base + 22
  let rHc := base + 23
  let rJc := base + 24
  let rQH := base + 25
  let rJ := base + 26
  let subBase := base + 27
  let p1 :=
    .assign rQ (.var qReg) ;;
    .assign rQ1 (.add (.var rQ) (.const 1)) ;;
    .assign rPow5 (.mul (.mul (.var rQ1) (.var rQ1))
      (.mul (.mul (.var rQ1) (.var rQ1)) (.var rQ1))) ;;
    progClog2 rPow5 rBexp subBase ;;
    .assign rLL (.div (.mul (.const 49) (.var rQ)) (.const 100)) ;;
    .assign rLogArg (.add (.const 1) (.div (.var rLL) (.const 36))) ;;
    progLog2 rLogArg rKk subBase ;;
    .assign rKk1 (.add (.var rKk) (.const 1)) ;;
    .assign rTW (.mul (.const 2) (.var rQ1)) ;;
    .assign rDen (.sub (.shiftL (.const 1) (.var rKk)) (.const 1)) ;;
    .assign rLamAcc (.const 20) ;;
    .assign rUArr .emptyArr ;;
    .assign rBArr (.push .emptyArr (.var rBexp)) ;;
    .assign rQArr .emptyArr ;;
    .assign rHcArr .emptyArr ;;
    .assign rJcArr .emptyArr ;;
    .assign rRArr .emptyArr ;;
    .assign rNArr (.push .emptyArr (.shiftL (.const 1) (.var rBexp))) ;;
    .assign rSlArr .emptyArr ;;
    .assign rCurB (.var rBexp)
  let loopPart1 :=
    .ite (.eq (.var rH) (.const 0))
      (.assign rU (.sub (.sub (.var rQ) (.var rLL)) (.var rBexp)))
      (.assign rJ (.sub (.var rKk) (.var rH)) ;;
       .assign rU (.sub
         (.div (.mul (.var rLL) (.sub (.shiftL (.const 1) (.add (.var rJ) (.const 1))) (.const 1)))
           (.var rDen))
         (.div (.mul (.var rLL) (.sub (.shiftL (.const 1) (.var rJ)) (.const 1))) (.var rDen)))) ;;
    .assign rHc (.add (.const 8) (.div (.add (.mul (.const 9) (.var rU)) (.const 13)) (.const 14))) ;;
    .assign rJc (.sub (.var rU) (.var rHc)) ;;
    .assign rQH (.add (.var rU) (.var rCurB)) ;;
    .assign rLamAcc (.sub (.sub (.add (.var rLamAcc) (.mul (.const 2) (.var rHc))) (.var rU))
      (.const 4))
  let loopPart2 :=
    .assign rUArr (.push (.var rUArr) (.var rU)) ;;
    .assign rBArr (.push (.var rBArr) (.var rQH)) ;;
    .assign rQArr (.push (.var rQArr) (.var rQH)) ;;
    .assign rHcArr (.push (.var rHcArr) (.var rHc)) ;;
    .assign rJcArr (.push (.var rJcArr) (.var rJc)) ;;
    .assign rRArr (.push (.var rRArr) (.shiftL (.const 1) (.var rU))) ;;
    .assign rNArr (.push (.var rNArr) (.shiftL (.const 1) (.var rQH))) ;;
    .assign rSlArr (.push (.var rSlArr)
      (.mul (.add (.mul (.const 8) (.var rTW)) (.const 1))
        (.mul (.mul (.const 2) (.var rTW)) (.var rQH)))) ;;
    .assign rCurB (.var rQH)
  let loopBody := loopPart1 ;; loopPart2
  let p3 :=
    .assign rGrid (.div (.add (.add (.add (.var rLamAcc) (.const 12)) (.var rBexp)) (.const 1))
      (.const 2)) ;;
    .assign dst
      (.push (.push (.push (.push (.push (.push (.push (.push (.push (.push (.push (.push
        (.push .emptyArr (.var rBexp))
        (.var rLL)) (.var rKk)) (.var rTW)) (.var rGrid))
        (.var rUArr)) (.var rBArr)) (.var rQArr)) (.var rHcArr))
        (.var rJcArr)) (.var rRArr)) (.var rNArr)) (.var rSlArr))
  p1 ;; progFor rH rKk1 loopBody ;; p3

lemma progSchedule_mods (qReg dst base : ℕ) :
    ∀ r ∈ (progSchedule qReg dst base).mods, r = dst ∨ InBlock r base 30 := by
  have hclog := progClog2_mods (base + 2) (base + 3) (base + 27)
  have hlog := progLog2_mods (base + 5) (base + 6) (base + 27)
  intro r hr
  revert r hr
  simp only [progSchedule, progFor_mods, Stmt.mods, Finset.mem_union, Finset.mem_singleton,
    or_imp, forall_and, forall_eq]
  repeat' (apply And.intro)
  all_goals try exact Or.inl trivial
  all_goals try exact Or.inl rfl
  all_goals try exact Or.inr ⟨by omega, by omega⟩
  · intro r h; rcases hclog r h with rfl | ⟨h1, h2⟩ <;> exact Or.inr ⟨by omega, by omega⟩
  · intro r h; rcases hlog r h with rfl | ⟨h1, h2⟩ <;> exact Or.inr ⟨by omega, by omega⟩

/-- Bit-cost upper bound for `progSchedule`. -/
def costSchedule (q : ℕ) : ℕ := 200000 * (q + 2) ^ 4

private lemma evalExpr_push_const_list (env : ℕ → Val) (xs : List Val) (a e : Expr) (v : Val)
    (ha : (evalExpr env a).1 = .arr xs) (he : (evalExpr env e).1 = v) :
    (evalExpr env (.push a e)).1 = .arr (xs ++ [v]) ∧
    (evalExpr env (.push a e)).2 = (evalExpr env a).2 + (evalExpr env e).2 +
      (Val.arr xs).bitLen + v.bitLen := by
  obtain ⟨hv, hc⟩ := evalExpr_push_arr env a e xs ha
  rw [he] at hv hc
  exact ⟨hv, hc⟩

private def schedInv (q base i : ℕ) (env : ℕ → Val) : Prop :=
  let kk := Depth.kk q
  let fU : Fin (kk + 1) → Val := fun h => valOfNat (Round.uB q h.val)
  let fB : Fin (kk + 2) → Val := fun h => valOfNat (Round.bB q h.val)
  let fQ : Fin (kk + 1) → Val := fun h => valOfNat (Round.uB q h.val + Round.bB q h.val)
  let fHc : Fin (kk + 1) → Val := fun h => valOfNat (Round.hcL q h.val)
  let fJc : Fin (kk + 1) → Val := fun h => valOfNat (Round.jcL q h.val)
  let fR : Fin (kk + 1) → Val := fun h => valOfNat ((Round.shp q).R h.val)
  let fN : Fin (kk + 2) → Val := fun h => valOfNat (2 ^ Round.bB q h.val)
  let fSl : Fin (kk + 1) → Val := fun h => valOfNat
    (Walsh.seedLen (8 * Round.tW q) (2 * Round.tW q) (Round.uB q h.val + Round.bB q h.val))
  ∃ (hi : i ≤ kk + 1),
    env base = valOfNat q ∧
    env (base + 3) = valOfNat (Depth.bexp q) ∧
    env (base + 4) = valOfNat (Depth.LL q) ∧
    env (base + 6) = valOfNat kk ∧
    env (base + 7) = valOfNat (kk + 1) ∧
    env (base + 8) = valOfNat (Round.tW q) ∧
    env (base + 9) = valOfNat (2 ^ kk - 1) ∧
    env (base + 10) = valOfNat (20 + ∑ h ∈ Finset.range i,
      (2 * Round.hcL q h - Round.uB q h - 4)) ∧
    env (base + 12) = partialRow fU i hi ∧
    env (base + 13) = partialRow fB (i + 1) (by omega) ∧
    env (base + 14) = partialRow fQ i hi ∧
    env (base + 15) = partialRow fHc i hi ∧
    env (base + 16) = partialRow fJc i hi ∧
    env (base + 17) = partialRow fR i hi ∧
    env (base + 18) = partialRow fN (i + 1) (by omega) ∧
    env (base + 19) = partialRow fSl i hi ∧
    env (base + 21) = valOfNat (Round.bB q i)

private lemma schedInv_envSet {q base i r : ℕ} {env : ℕ → Val} {v : Val}
    (h : schedInv q base i env)
    (hr : r = base + 20 ∨ base + 22 ≤ r) :
    schedInv q base i (envSet env r v) := by
  rcases h with ⟨hii, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17⟩
  exact ⟨hii,
    by rw [envSet_ne _ (by omega), h1],
    by rw [envSet_ne _ (by omega), h2],
    by rw [envSet_ne _ (by omega), h3],
    by rw [envSet_ne _ (by omega), h4],
    by rw [envSet_ne _ (by omega), h5],
    by rw [envSet_ne _ (by omega), h6],
    by rw [envSet_ne _ (by omega), h7],
    by rw [envSet_ne _ (by omega), h8],
    by rw [envSet_ne _ (by omega), h9],
    by rw [envSet_ne _ (by omega), h10],
    by rw [envSet_ne _ (by omega), h11],
    by rw [envSet_ne _ (by omega), h12],
    by rw [envSet_ne _ (by omega), h13],
    by rw [envSet_ne _ (by omega), h14],
    by rw [envSet_ne _ (by omega), h15],
    by rw [envSet_ne _ (by omega), h16],
    by rw [envSet_ne _ (by omega), h17]⟩

private lemma progSchedule_phase1_spec (qReg base q : ℕ) (hq : 4095 ≤ q) :
    let rQ := base; let rQ1 := base + 1; let rPow5 := base + 2; let rBexp := base + 3
    let rLL := base + 4; let rLogArg := base + 5; let rKk := base + 6; let rKk1 := base + 7
    let rTW := base + 8; let rDen := base + 9; let rLamAcc := base + 10
    let rUArr := base + 12; let rBArr := base + 13; let rQArr := base + 14; let rHcArr := base + 15
    let rJcArr := base + 16; let rRArr := base + 17; let rNArr := base + 18; let rSlArr := base + 19
    let rCurB := base + 21; let subBase := base + 27
    DetSpec
      (.assign rQ (.var qReg) ;;
       .assign rQ1 (.add (.var rQ) (.const 1)) ;;
       .assign rPow5 (.mul (.mul (.var rQ1) (.var rQ1))
         (.mul (.mul (.var rQ1) (.var rQ1)) (.var rQ1))) ;;
       progClog2 rPow5 rBexp subBase ;;
       .assign rLL (.div (.mul (.const 49) (.var rQ)) (.const 100)) ;;
       .assign rLogArg (.add (.const 1) (.div (.var rLL) (.const 36))) ;;
       progLog2 rLogArg rKk subBase ;;
       .assign rKk1 (.add (.var rKk) (.const 1)) ;;
       .assign rTW (.mul (.const 2) (.var rQ1)) ;;
       .assign rDen (.sub (.shiftL (.const 1) (.var rKk)) (.const 1)) ;;
       .assign rLamAcc (.const 20) ;;
       .assign rUArr .emptyArr ;;
       .assign rBArr (.push .emptyArr (.var rBexp)) ;;
       .assign rQArr .emptyArr ;;
       .assign rHcArr .emptyArr ;;
       .assign rJcArr .emptyArr ;;
       .assign rRArr .emptyArr ;;
       .assign rNArr (.push .emptyArr (.shiftL (.const 1) (.var rBexp))) ;;
       .assign rSlArr .emptyArr ;;
       .assign rCurB (.var rBexp))
      (fun env => env qReg = valOfNat q)
      (fun _ env' => schedInv q base 0 env' ∧ env' rKk1 = valOfNat (Depth.kk q + 1))
      (fun _ => 20000 * (q + 2) ^ 3) := by
    intro rQ rQ1 rPow5 rBexp rLL rLogArg rKk rKk1 rTW rDen rLamAcc
      rUArr rBArr rQArr rHcArr rJcArr rRArr rNArr rSlArr rCurB subBase
    set kk := Depth.kk q
    have hkk_le : kk + 1 ≤ q + 1 := kk_succ_le q
    have hkk_pos : 1 ≤ kk := by
      have hLL : 2006 ≤ Depth.LL q := by unfold Depth.LL; omega
      exact Nat.le_log_of_pow_le (by norm_num) (show 2 ^ 1 ≤ 1 + Depth.LL q / 36 by omega)
    have h2kk_ge : 2 ≤ 2 ^ kk := by
      calc 2 = 2 ^ 1 := by norm_num
        _ ≤ 2 ^ kk := Nat.pow_le_pow_right (by norm_num) hkk_pos
    have hbexp_le : Depth.bexp q ≤ q := by have := Depth.bexp_lt hq; omega
    have hLL_le : Depth.LL q ≤ q := by have := Depth.LL_le q; omega
    have hqsz : q.size ≤ q := nat_size_le_self q
    have hq1sz : (q + 1).size ≤ q + 1 := nat_size_le_self (q + 1)
    have hpow5_sz : ((q + 1) ^ 5).size ≤ 5 * q + 6 := by
      have := nat_size_pow_le (q + 1) 5; omega
    let fU : Fin (kk + 1) → Val := fun h => valOfNat (Round.uB q h.val)
    let fB : Fin (kk + 2) → Val := fun h => valOfNat (Round.bB q h.val)
    let fQ : Fin (kk + 1) → Val := fun h => valOfNat (Round.uB q h.val + Round.bB q h.val)
    let fHc : Fin (kk + 1) → Val := fun h => valOfNat (Round.hcL q h.val)
    let fJc : Fin (kk + 1) → Val := fun h => valOfNat (Round.jcL q h.val)
    let fR : Fin (kk + 1) → Val := fun h => valOfNat ((Round.shp q).R h.val)
    let fN : Fin (kk + 2) → Val := fun h => valOfNat (2 ^ Round.bB q h.val)
    let fSl : Fin (kk + 1) → Val := fun h => valOfNat
      (Walsh.seedLen (8 * Round.tW q) (2 * Round.tW q) (Round.uB q h.val + Round.bB q h.val))
    apply detSpec_weaken_const
    · apply detSpec_step_assign (B₁ := q + 4)
        (Mid := fun e => e rQ = valOfNat q)
      · intro e h; refine ⟨by simp [evalExpr, h], ?_⟩; simp [evalExpr, h]; omega
      apply detSpec_step_assign (B₁ := 2 * q + 10)
        (Mid := fun e => e rQ = valOfNat q ∧ e rQ1 = valOfNat (q + 1))
      · intro e h
        refine ⟨⟨by simp [envSet_ne _ (by omega : rQ ≠ rQ1), h],
          by simp [evalExpr, h, valOfNat]⟩, ?_⟩
        simp [evalExpr, h, valOfNat, nat_size_one]; omega
      apply detSpec_step_assign (B₁ := 200 * (q + 2) ^ 2)
        (Mid := fun e => e rQ = valOfNat q ∧ e rQ1 = valOfNat (q + 1) ∧
          e rPow5 = valOfNat ((q + 1) ^ 5))
      · intro e ⟨hQ, hQ1⟩
        have hval : (evalExpr e (.mul (.mul (.var rQ1) (.var rQ1))
            (.mul (.mul (.var rQ1) (.var rQ1)) (.var rQ1)))).1 = valOfNat ((q + 1) ^ 5) := by
          simp [evalExpr, hQ1, valOfNat]; ring
        refine ⟨⟨by simp [envSet_ne _ (by omega : rQ ≠ rPow5), hQ],
          by simp [envSet_ne _ (by omega : rQ1 ≠ rPow5), hQ1], by simp [hval]⟩, ?_⟩
        have hs2 : ((q + 1) * (q + 1)).size ≤ 2 * (q + 1) := by
          have := nat_size_mul_le (q + 1) (q + 1); omega
        have hs3 : ((q + 1) * (q + 1) * (q + 1)).size ≤ 3 * (q + 1) := by
          have := nat_size_mul_le ((q + 1) * (q + 1)) (q + 1); omega
        simp only [evalExpr, hQ1, valOfNat, Val.bitLen_int, Int.natAbs_natCast,
          Int.natAbs_mul, int_natAbs_natCast_mul]
        nlinarith
      apply detSpec_step (detSpec_weaken (progClog2_spec rPow5 rBexp subBase ((q + 1) ^ 5))
          (fun _ h => h.2.2) (fun _ _ _ h _ => h) (fun _ _ => le_rfl))
        (Mid := fun e => e rQ = valOfNat q ∧ e rQ1 = valOfNat (q + 1) ∧
          e rBexp = valOfNat (Depth.bexp q))
      · intro e e₁ ⟨hQ, hQ1, _⟩ hBexp hfr
        have hno : ∀ r, r < rBexp → r ∉ (progClog2 rPow5 rBexp subBase).mods := fun r hr hmem => by
          rcases progClog2_mods rPow5 rBexp subBase r hmem with rfl | ⟨h1, _⟩ <;> omega
        exact ⟨by rw [hfr rQ (hno rQ (by omega)), hQ],
          by rw [hfr rQ1 (hno rQ1 (by omega)), hQ1], hBexp⟩
      apply detSpec_step_assign (B₁ := 40 * (q + 2))
        (Mid := fun e => e rQ = valOfNat q ∧ e rQ1 = valOfNat (q + 1) ∧
          e rBexp = valOfNat (Depth.bexp q) ∧ e rLL = valOfNat (Depth.LL q))
      · intro e ⟨hQ, hQ1, hBexp⟩
        have hval : (evalExpr e (.div (.mul (.const 49) (.var rQ)) (.const 100))).1 =
            valOfNat (Depth.LL q) := by
          simp only [evalExpr, hQ, valOfNat, Depth.LL]
          rfl
        refine ⟨⟨by simp [envSet_ne _ (by omega : rQ ≠ rLL), hQ],
          by simp [envSet_ne _ (by omega : rQ1 ≠ rLL), hQ1],
          by simp [envSet_ne _ (by omega : rBexp ≠ rLL), hBexp], by simp [hval]⟩, ?_⟩
        have h49 : (49 : ℕ).size = 6 := by decide
        have h100 : (100 : ℕ).size = 7 := by decide
        have h49i : (Int.natAbs 49).size = 6 := by decide
        have h100i : (Int.natAbs 100).size = 7 := by decide
        have h49qi : ((49 : ℤ) * (q : ℤ)).natAbs = 49 * q := by
          change ((49 : ℕ) * (q : ℕ) : ℤ).natAbs = 49 * q
          exact Int.natAbs_natCast _
        have h49q : (49 * q).size ≤ 6 + q := by
          have := nat_size_mul_le 49 q; omega
        simp only [evalExpr, hQ, valOfNat, Val.bitLen_int, Int.natAbs_natCast,
          int_natAbs_ofNat_eq, int_natAbs_ofNat_mul, h49, h100, h49i, h100i, h49qi]
        omega
      apply detSpec_step_assign (B₁ := 40 * (q + 2))
        (Mid := fun e => e rQ = valOfNat q ∧ e rQ1 = valOfNat (q + 1) ∧
          e rBexp = valOfNat (Depth.bexp q) ∧ e rLL = valOfNat (Depth.LL q) ∧
          e rLogArg = valOfNat (1 + Depth.LL q / 36))
      · intro e ⟨hQ, hQ1, hBexp, hLL⟩
        have hval : (evalExpr e (.add (.const 1) (.div (.var rLL) (.const 36)))).1 =
            valOfNat (1 + Depth.LL q / 36) := by
          simp only [evalExpr, hLL, valOfNat]; rfl
        refine ⟨⟨by simp [envSet_ne _ (by omega : rQ ≠ rLogArg), hQ],
          by simp [envSet_ne _ (by omega : rQ1 ≠ rLogArg), hQ1],
          by simp [envSet_ne _ (by omega : rBexp ≠ rLogArg), hBexp],
          by simp [envSet_ne _ (by omega : rLL ≠ rLogArg), hLL], by simp [hval]⟩, ?_⟩
        have h36 : (36 : ℕ).size = 6 := by decide
        have h36i : (Int.natAbs 36).size = 6 := by decide
        have h1s : (1 : ℕ).size = 1 := nat_size_one
        have hLLs : (Depth.LL q).size ≤ q := le_trans (nat_size_mono hLL_le) hqsz
        have hdiv : (Depth.LL q / 36).size ≤ q :=
          le_trans (nat_size_mono (Nat.div_le_self _ _)) hLLs
        have hedi : ((Depth.LL q : ℤ) / 36).natAbs = Depth.LL q / 36 := by
          change ((Depth.LL q : ℤ) / (36 : ℕ)).natAbs = _
          exact int_natAbs_natCast_ediv _ 36
        simp only [evalExpr, hLL, valOfNat, Val.bitLen_int, Int.natAbs_natCast, Int.natAbs_one,
          int_natAbs_ofNat_eq, hedi, h36, h36i, h1s]
        omega
      apply detSpec_step (detSpec_weaken (progLog2_spec rLogArg rKk subBase (1 + Depth.LL q / 36))
          (fun _ h => h.2.2.2.2) (fun _ _ _ h _ => h) (fun _ _ => le_rfl))
        (Mid := fun e => e rQ = valOfNat q ∧ e rQ1 = valOfNat (q + 1) ∧
          e rBexp = valOfNat (Depth.bexp q) ∧ e rLL = valOfNat (Depth.LL q) ∧
          e rKk = valOfNat kk)
      · intro e e₁ ⟨hQ, hQ1, hBexp, hLL, _⟩ hKk hfr
        have hno : ∀ r, r < rKk → r ∉ (progLog2 rLogArg rKk subBase).mods := fun r hr hmem => by
          rcases progLog2_mods rLogArg rKk subBase r hmem with rfl | ⟨h1, _⟩ <;> omega
        exact ⟨by rw [hfr rQ (hno rQ (by omega)), hQ],
          by rw [hfr rQ1 (hno rQ1 (by omega)), hQ1],
          by rw [hfr rBexp (hno rBexp (by omega)), hBexp],
          by rw [hfr rLL (hno rLL (by omega)), hLL], hKk⟩
      apply detSpec_step_assign (B₁ := 4 * q + 20)
        (Mid := fun e => e rQ = valOfNat q ∧ e rQ1 = valOfNat (q + 1) ∧
          e rBexp = valOfNat (Depth.bexp q) ∧ e rLL = valOfNat (Depth.LL q) ∧
          e rKk = valOfNat kk ∧ e rKk1 = valOfNat (kk + 1))
      · intro e ⟨hQ, hQ1, hBexp, hLL, hKk⟩
        have hkks : kk.size ≤ q := le_trans (nat_size_mono (by omega)) hqsz
        refine ⟨⟨by simp [envSet_ne _ (by omega : rQ ≠ rKk1), hQ],
          by simp [envSet_ne _ (by omega : rQ1 ≠ rKk1), hQ1],
          by simp [envSet_ne _ (by omega : rBexp ≠ rKk1), hBexp],
          by simp [envSet_ne _ (by omega : rLL ≠ rKk1), hLL],
          by simp [envSet_ne _ (by omega : rKk ≠ rKk1), hKk],
          by simp [evalExpr, hKk, valOfNat]⟩, ?_⟩
        simp [evalExpr, hKk, valOfNat, nat_size_one]; omega
      apply detSpec_step_assign (B₁ := 10 * q + 30)
        (Mid := fun e => e rQ = valOfNat q ∧ e rBexp = valOfNat (Depth.bexp q) ∧
          e rLL = valOfNat (Depth.LL q) ∧ e rKk = valOfNat kk ∧
          e rKk1 = valOfNat (kk + 1) ∧ e rTW = valOfNat (Round.tW q))
      · intro e ⟨hQ, hQ1, hBexp, hLL, hKk, hKk1⟩
        refine ⟨⟨by simp [envSet_ne _ (by omega : rQ ≠ rTW), hQ],
          by simp [envSet_ne _ (by omega : rBexp ≠ rTW), hBexp],
          by simp [envSet_ne _ (by omega : rLL ≠ rTW), hLL],
          by simp [envSet_ne _ (by omega : rKk ≠ rTW), hKk],
          by simp [envSet_ne _ (by omega : rKk1 ≠ rTW), hKk1],
          by simp [evalExpr, hQ1, valOfNat, Round.tW]⟩, ?_⟩
        simp [evalExpr, hQ1, valOfNat, nat_size_two]; omega
      apply detSpec_step_assign (B₁ := 10 * q + 40)
        (Mid := fun e => e rQ = valOfNat q ∧ e rBexp = valOfNat (Depth.bexp q) ∧
          e rLL = valOfNat (Depth.LL q) ∧ e rKk = valOfNat kk ∧
          e rKk1 = valOfNat (kk + 1) ∧ e rTW = valOfNat (Round.tW q) ∧
          e rDen = valOfNat (2 ^ kk - 1))
      · intro e ⟨hQ, hBexp, hLL, hKk, hKk1, hTW⟩
        have hsh : (evalExpr e (.shiftL (.const 1) (.var rKk))).1 = valOfNat (2 ^ kk) := by
          simp [evalExpr, hKk, valOfNat]
        have hsub : (evalExpr e (.sub (.shiftL (.const 1) (.var rKk)) (.const 1))).1 =
            valOfNat (2 ^ kk - 1) := by
          exact (evalExpr_sub_nat e _ (.const 1) (2 ^ kk) 1 (by omega) hsh rfl).1
        refine ⟨⟨by simp [envSet_ne _ (by omega : rQ ≠ rDen), hQ],
          by simp [envSet_ne _ (by omega : rBexp ≠ rDen), hBexp],
          by simp [envSet_ne _ (by omega : rLL ≠ rDen), hLL],
          by simp [envSet_ne _ (by omega : rKk ≠ rDen), hKk],
          by simp [envSet_ne _ (by omega : rKk1 ≠ rDen), hKk1],
          by simp [envSet_ne _ (by omega : rTW ≠ rDen), hTW], by simp [hsub]⟩, ?_⟩
        have hkks : kk.size ≤ q := le_trans (nat_size_mono (by omega)) hqsz
        have hsh_c := (evalExpr_shiftL_int e (.const 1) (.var rKk) 1 kk rfl hKk).2
        have hsub_c := (evalExpr_sub_nat e _ (.const 1) (2 ^ kk) 1 (by omega) hsh rfl).2
        rw [hsub_c, hsh_c]
        simp only [evalExpr, hKk, valOfInt, valOfNat, Val.bitLen_int, Int.natAbs_one,
          Int.natAbs_natCast, nat_size_one, nat_size_two_pow]
        omega
      apply detSpec_step_assign (B₁ := 10)
        (Mid := fun e => e rQ = valOfNat q ∧ e rBexp = valOfNat (Depth.bexp q) ∧
          e rLL = valOfNat (Depth.LL q) ∧ e rKk = valOfNat kk ∧
          e rKk1 = valOfNat (kk + 1) ∧ e rTW = valOfNat (Round.tW q) ∧
          e rDen = valOfNat (2 ^ kk - 1) ∧ e rLamAcc = valOfNat 20)
      · intro e ⟨hQ, hBexp, hLL, hKk, hKk1, hTW, hDen⟩
        refine ⟨⟨by simp [envSet_ne _ (by omega : rQ ≠ rLamAcc), hQ],
          by simp [envSet_ne _ (by omega : rBexp ≠ rLamAcc), hBexp],
          by simp [envSet_ne _ (by omega : rLL ≠ rLamAcc), hLL],
          by simp [envSet_ne _ (by omega : rKk ≠ rLamAcc), hKk],
          by simp [envSet_ne _ (by omega : rKk1 ≠ rLamAcc), hKk1],
          by simp [envSet_ne _ (by omega : rTW ≠ rLamAcc), hTW],
          by simp [envSet_ne _ (by omega : rDen ≠ rLamAcc), hDen], by simp [evalExpr, valOfNat]⟩,
          by simp [evalExpr]; decide⟩
      apply detSpec_step_assign (B₁ := 2)
        (Mid := fun e => e rQ = valOfNat q ∧ e rBexp = valOfNat (Depth.bexp q) ∧
          e rLL = valOfNat (Depth.LL q) ∧ e rKk = valOfNat kk ∧
          e rKk1 = valOfNat (kk + 1) ∧ e rTW = valOfNat (Round.tW q) ∧
          e rDen = valOfNat (2 ^ kk - 1) ∧ e rLamAcc = valOfNat 20 ∧
          e rUArr = partialRow fU 0 (Nat.zero_le _))
      · intro e ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩
        refine ⟨⟨by simp [envSet_ne _ (by omega : rQ ≠ rUArr), h1],
          by simp [envSet_ne _ (by omega : rBexp ≠ rUArr), h2],
          by simp [envSet_ne _ (by omega : rLL ≠ rUArr), h3],
          by simp [envSet_ne _ (by omega : rKk ≠ rUArr), h4],
          by simp [envSet_ne _ (by omega : rKk1 ≠ rUArr), h5],
          by simp [envSet_ne _ (by omega : rTW ≠ rUArr), h6],
          by simp [envSet_ne _ (by omega : rDen ≠ rUArr), h7],
          by simp [envSet_ne _ (by omega : rLamAcc ≠ rUArr), h8],
          by simp [evalExpr, partialRow]⟩, by simp [evalExpr]⟩
      apply detSpec_step_assign (B₁ := 4 * q + 20)
        (Mid := fun e => e rQ = valOfNat q ∧ e rBexp = valOfNat (Depth.bexp q) ∧
          e rLL = valOfNat (Depth.LL q) ∧ e rKk = valOfNat kk ∧
          e rKk1 = valOfNat (kk + 1) ∧ e rTW = valOfNat (Round.tW q) ∧
          e rDen = valOfNat (2 ^ kk - 1) ∧ e rLamAcc = valOfNat 20 ∧
          e rUArr = partialRow fU 0 (Nat.zero_le _) ∧
          e rBArr = partialRow fB 1 (by omega))
      · intro e ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩
        have hb0 : valOfNat (Depth.bexp q) = fB ⟨0, by omega⟩ := by simp [fB, bB_zero]
        have hpB : (evalExpr e (.push .emptyArr (.var rBexp))).1 = partialRow fB 1 (by omega) := by
          simp [evalExpr, h2, partialRow, hb0]
        refine ⟨⟨by simp [envSet_ne _ (by omega : rQ ≠ rBArr), h1],
          by simp [envSet_ne _ (by omega : rBexp ≠ rBArr), h2],
          by simp [envSet_ne _ (by omega : rLL ≠ rBArr), h3],
          by simp [envSet_ne _ (by omega : rKk ≠ rBArr), h4],
          by simp [envSet_ne _ (by omega : rKk1 ≠ rBArr), h5],
          by simp [envSet_ne _ (by omega : rTW ≠ rBArr), h6],
          by simp [envSet_ne _ (by omega : rDen ≠ rBArr), h7],
          by simp [envSet_ne _ (by omega : rLamAcc ≠ rBArr), h8],
          by simp [envSet_ne _ (by omega : rUArr ≠ rBArr), h9], by simp [hpB]⟩, ?_⟩
        have hbs : (Depth.bexp q).size ≤ q := le_trans (nat_size_mono hbexp_le) hqsz
        simp [evalExpr, h2, bitLen_valOfNat]; omega
      apply detSpec_step_assign (B₁ := 2)
        (Mid := fun e => e rQ = valOfNat q ∧ e rBexp = valOfNat (Depth.bexp q) ∧
          e rLL = valOfNat (Depth.LL q) ∧ e rKk = valOfNat kk ∧
          e rKk1 = valOfNat (kk + 1) ∧ e rTW = valOfNat (Round.tW q) ∧
          e rDen = valOfNat (2 ^ kk - 1) ∧ e rLamAcc = valOfNat 20 ∧
          e rUArr = partialRow fU 0 (Nat.zero_le _) ∧
          e rBArr = partialRow fB 1 (by omega) ∧
          e rQArr = partialRow fQ 0 (Nat.zero_le _))
      · intro e ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩
        refine ⟨⟨by simp [envSet_ne _ (by omega : rQ ≠ rQArr), h1],
          by simp [envSet_ne _ (by omega : rBexp ≠ rQArr), h2],
          by simp [envSet_ne _ (by omega : rLL ≠ rQArr), h3],
          by simp [envSet_ne _ (by omega : rKk ≠ rQArr), h4],
          by simp [envSet_ne _ (by omega : rKk1 ≠ rQArr), h5],
          by simp [envSet_ne _ (by omega : rTW ≠ rQArr), h6],
          by simp [envSet_ne _ (by omega : rDen ≠ rQArr), h7],
          by simp [envSet_ne _ (by omega : rLamAcc ≠ rQArr), h8],
          by simp [envSet_ne _ (by omega : rUArr ≠ rQArr), h9],
          by simp [envSet_ne _ (by omega : rBArr ≠ rQArr), h10],
          by simp [evalExpr, partialRow]⟩, by simp [evalExpr]⟩
      apply detSpec_step_assign (B₁ := 2)
        (Mid := fun e => e rQ = valOfNat q ∧ e rBexp = valOfNat (Depth.bexp q) ∧
          e rLL = valOfNat (Depth.LL q) ∧ e rKk = valOfNat kk ∧
          e rKk1 = valOfNat (kk + 1) ∧ e rTW = valOfNat (Round.tW q) ∧
          e rDen = valOfNat (2 ^ kk - 1) ∧ e rLamAcc = valOfNat 20 ∧
          e rUArr = partialRow fU 0 (Nat.zero_le _) ∧
          e rBArr = partialRow fB 1 (by omega) ∧
          e rQArr = partialRow fQ 0 (Nat.zero_le _) ∧
          e rHcArr = partialRow fHc 0 (Nat.zero_le _))
      · intro e ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11⟩
        refine ⟨⟨by simp [envSet_ne _ (by omega : rQ ≠ rHcArr), h1],
          by simp [envSet_ne _ (by omega : rBexp ≠ rHcArr), h2],
          by simp [envSet_ne _ (by omega : rLL ≠ rHcArr), h3],
          by simp [envSet_ne _ (by omega : rKk ≠ rHcArr), h4],
          by simp [envSet_ne _ (by omega : rKk1 ≠ rHcArr), h5],
          by simp [envSet_ne _ (by omega : rTW ≠ rHcArr), h6],
          by simp [envSet_ne _ (by omega : rDen ≠ rHcArr), h7],
          by simp [envSet_ne _ (by omega : rLamAcc ≠ rHcArr), h8],
          by simp [envSet_ne _ (by omega : rUArr ≠ rHcArr), h9],
          by simp [envSet_ne _ (by omega : rBArr ≠ rHcArr), h10],
          by simp [envSet_ne _ (by omega : rQArr ≠ rHcArr), h11],
          by simp [evalExpr, partialRow]⟩, by simp [evalExpr]⟩
      apply detSpec_step_assign (B₁ := 2)
        (Mid := fun e => e rQ = valOfNat q ∧ e rBexp = valOfNat (Depth.bexp q) ∧
          e rLL = valOfNat (Depth.LL q) ∧ e rKk = valOfNat kk ∧
          e rKk1 = valOfNat (kk + 1) ∧ e rTW = valOfNat (Round.tW q) ∧
          e rDen = valOfNat (2 ^ kk - 1) ∧ e rLamAcc = valOfNat 20 ∧
          e rUArr = partialRow fU 0 (Nat.zero_le _) ∧
          e rBArr = partialRow fB 1 (by omega) ∧
          e rQArr = partialRow fQ 0 (Nat.zero_le _) ∧
          e rHcArr = partialRow fHc 0 (Nat.zero_le _) ∧
          e rJcArr = partialRow fJc 0 (Nat.zero_le _))
      · intro e ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12⟩
        refine ⟨⟨by simp [envSet_ne _ (by omega : rQ ≠ rJcArr), h1],
          by simp [envSet_ne _ (by omega : rBexp ≠ rJcArr), h2],
          by simp [envSet_ne _ (by omega : rLL ≠ rJcArr), h3],
          by simp [envSet_ne _ (by omega : rKk ≠ rJcArr), h4],
          by simp [envSet_ne _ (by omega : rKk1 ≠ rJcArr), h5],
          by simp [envSet_ne _ (by omega : rTW ≠ rJcArr), h6],
          by simp [envSet_ne _ (by omega : rDen ≠ rJcArr), h7],
          by simp [envSet_ne _ (by omega : rLamAcc ≠ rJcArr), h8],
          by simp [envSet_ne _ (by omega : rUArr ≠ rJcArr), h9],
          by simp [envSet_ne _ (by omega : rBArr ≠ rJcArr), h10],
          by simp [envSet_ne _ (by omega : rQArr ≠ rJcArr), h11],
          by simp [envSet_ne _ (by omega : rHcArr ≠ rJcArr), h12],
          by simp [evalExpr, partialRow]⟩, by simp [evalExpr]⟩
      apply detSpec_step_assign (B₁ := 2)
        (Mid := fun e => e rQ = valOfNat q ∧ e rBexp = valOfNat (Depth.bexp q) ∧
          e rLL = valOfNat (Depth.LL q) ∧ e rKk = valOfNat kk ∧
          e rKk1 = valOfNat (kk + 1) ∧ e rTW = valOfNat (Round.tW q) ∧
          e rDen = valOfNat (2 ^ kk - 1) ∧ e rLamAcc = valOfNat 20 ∧
          e rUArr = partialRow fU 0 (Nat.zero_le _) ∧
          e rBArr = partialRow fB 1 (by omega) ∧
          e rQArr = partialRow fQ 0 (Nat.zero_le _) ∧
          e rHcArr = partialRow fHc 0 (Nat.zero_le _) ∧
          e rJcArr = partialRow fJc 0 (Nat.zero_le _) ∧
          e rRArr = partialRow fR 0 (Nat.zero_le _))
      · intro e ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13⟩
        refine ⟨⟨by simp [envSet_ne _ (by omega : rQ ≠ rRArr), h1],
          by simp [envSet_ne _ (by omega : rBexp ≠ rRArr), h2],
          by simp [envSet_ne _ (by omega : rLL ≠ rRArr), h3],
          by simp [envSet_ne _ (by omega : rKk ≠ rRArr), h4],
          by simp [envSet_ne _ (by omega : rKk1 ≠ rRArr), h5],
          by simp [envSet_ne _ (by omega : rTW ≠ rRArr), h6],
          by simp [envSet_ne _ (by omega : rDen ≠ rRArr), h7],
          by simp [envSet_ne _ (by omega : rLamAcc ≠ rRArr), h8],
          by simp [envSet_ne _ (by omega : rUArr ≠ rRArr), h9],
          by simp [envSet_ne _ (by omega : rBArr ≠ rRArr), h10],
          by simp [envSet_ne _ (by omega : rQArr ≠ rRArr), h11],
          by simp [envSet_ne _ (by omega : rHcArr ≠ rRArr), h12],
          by simp [envSet_ne _ (by omega : rJcArr ≠ rRArr), h13],
          by simp [evalExpr, partialRow]⟩, by simp [evalExpr]⟩
      apply detSpec_step_assign (B₁ := 6 * q + 30)
        (Mid := fun e => e rQ = valOfNat q ∧ e rBexp = valOfNat (Depth.bexp q) ∧
          e rLL = valOfNat (Depth.LL q) ∧ e rKk = valOfNat kk ∧
          e rKk1 = valOfNat (kk + 1) ∧ e rTW = valOfNat (Round.tW q) ∧
          e rDen = valOfNat (2 ^ kk - 1) ∧ e rLamAcc = valOfNat 20 ∧
          e rUArr = partialRow fU 0 (Nat.zero_le _) ∧
          e rBArr = partialRow fB 1 (by omega) ∧
          e rQArr = partialRow fQ 0 (Nat.zero_le _) ∧
          e rHcArr = partialRow fHc 0 (Nat.zero_le _) ∧
          e rJcArr = partialRow fJc 0 (Nat.zero_le _) ∧
          e rRArr = partialRow fR 0 (Nat.zero_le _) ∧
          e rNArr = partialRow fN 1 (by omega))
      · intro e ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14⟩
        have hsh : (evalExpr e (.shiftL (.const 1) (.var rBexp))).1 = valOfNat (2 ^ Depth.bexp q) := by
          simp [evalExpr, h2, valOfNat]
        have hn0 : valOfNat (2 ^ Depth.bexp q) = fN ⟨0, by omega⟩ := by simp [fN, bB_zero]
        have hpN : (evalExpr e (.push .emptyArr (.shiftL (.const 1) (.var rBexp)))).1 =
            partialRow fN 1 (by omega) := by
          obtain ⟨hv, _⟩ := evalExpr_push_arr e .emptyArr (.shiftL (.const 1) (.var rBexp)) [] rfl
          rw [hv, hsh, hn0]; simp [partialRow]
        refine ⟨⟨by simp [envSet_ne _ (by omega : rQ ≠ rNArr), h1],
          by simp [envSet_ne _ (by omega : rBexp ≠ rNArr), h2],
          by simp [envSet_ne _ (by omega : rLL ≠ rNArr), h3],
          by simp [envSet_ne _ (by omega : rKk ≠ rNArr), h4],
          by simp [envSet_ne _ (by omega : rKk1 ≠ rNArr), h5],
          by simp [envSet_ne _ (by omega : rTW ≠ rNArr), h6],
          by simp [envSet_ne _ (by omega : rDen ≠ rNArr), h7],
          by simp [envSet_ne _ (by omega : rLamAcc ≠ rNArr), h8],
          by simp [envSet_ne _ (by omega : rUArr ≠ rNArr), h9],
          by simp [envSet_ne _ (by omega : rBArr ≠ rNArr), h10],
          by simp [envSet_ne _ (by omega : rQArr ≠ rNArr), h11],
          by simp [envSet_ne _ (by omega : rHcArr ≠ rNArr), h12],
          by simp [envSet_ne _ (by omega : rJcArr ≠ rNArr), h13],
          by simp [envSet_ne _ (by omega : rRArr ≠ rNArr), h14], by simp [hpN]⟩, ?_⟩
        obtain ⟨_, hc⟩ := evalExpr_push_arr e .emptyArr (.shiftL (.const 1) (.var rBexp)) [] rfl
        have hsh_c := (evalExpr_shiftL_int e (.const 1) (.var rBexp) 1 (Depth.bexp q) rfl h2).2
        have hbs : (Depth.bexp q).size ≤ q := le_trans (nat_size_mono hbexp_le) hqsz
        rw [hc, hsh, hsh_c]
        simp only [evalExpr, h2, valOfInt, valOfNat, Val.bitLen_int, Val.bitLen_arr,
          List.map_nil, List.sum_nil, Int.natAbs_one, Int.natAbs_natCast, nat_size_one,
          nat_size_two_pow]
        omega
      apply detSpec_step_assign (B₁ := 2)
        (Mid := fun e => e rQ = valOfNat q ∧ e rBexp = valOfNat (Depth.bexp q) ∧
          e rLL = valOfNat (Depth.LL q) ∧ e rKk = valOfNat kk ∧
          e rKk1 = valOfNat (kk + 1) ∧ e rTW = valOfNat (Round.tW q) ∧
          e rDen = valOfNat (2 ^ kk - 1) ∧ e rLamAcc = valOfNat 20 ∧
          e rUArr = partialRow fU 0 (Nat.zero_le _) ∧
          e rBArr = partialRow fB 1 (by omega) ∧
          e rQArr = partialRow fQ 0 (Nat.zero_le _) ∧
          e rHcArr = partialRow fHc 0 (Nat.zero_le _) ∧
          e rJcArr = partialRow fJc 0 (Nat.zero_le _) ∧
          e rRArr = partialRow fR 0 (Nat.zero_le _) ∧
          e rNArr = partialRow fN 1 (by omega) ∧
          e rSlArr = partialRow fSl 0 (Nat.zero_le _))
      · intro e ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15⟩
        refine ⟨⟨by simp [envSet_ne _ (by omega : rQ ≠ rSlArr), h1],
          by simp [envSet_ne _ (by omega : rBexp ≠ rSlArr), h2],
          by simp [envSet_ne _ (by omega : rLL ≠ rSlArr), h3],
          by simp [envSet_ne _ (by omega : rKk ≠ rSlArr), h4],
          by simp [envSet_ne _ (by omega : rKk1 ≠ rSlArr), h5],
          by simp [envSet_ne _ (by omega : rTW ≠ rSlArr), h6],
          by simp [envSet_ne _ (by omega : rDen ≠ rSlArr), h7],
          by simp [envSet_ne _ (by omega : rLamAcc ≠ rSlArr), h8],
          by simp [envSet_ne _ (by omega : rUArr ≠ rSlArr), h9],
          by simp [envSet_ne _ (by omega : rBArr ≠ rSlArr), h10],
          by simp [envSet_ne _ (by omega : rQArr ≠ rSlArr), h11],
          by simp [envSet_ne _ (by omega : rHcArr ≠ rSlArr), h12],
          by simp [envSet_ne _ (by omega : rJcArr ≠ rSlArr), h13],
          by simp [envSet_ne _ (by omega : rRArr ≠ rSlArr), h14],
          by simp [envSet_ne _ (by omega : rNArr ≠ rSlArr), h15],
          by simp [evalExpr, partialRow]⟩, by simp [evalExpr]⟩
      refine detSpec_last_assign (B := q + 4) ?_
      intro e ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16⟩
      have hbs : (Depth.bexp q).size ≤ q := le_trans (nat_size_mono hbexp_le) hqsz
      refine ⟨⟨⟨Nat.zero_le _,
        by rw [envSet_ne _ (by omega : rQ ≠ rCurB), h1],
        by rw [envSet_ne _ (by omega : rBexp ≠ rCurB), h2],
        by rw [envSet_ne _ (by omega : rLL ≠ rCurB), h3],
        by rw [envSet_ne _ (by omega : rKk ≠ rCurB), h4],
        by rw [envSet_ne _ (by omega : rKk1 ≠ rCurB), h5],
        by rw [envSet_ne _ (by omega : rTW ≠ rCurB), h6],
        by rw [envSet_ne _ (by omega : rDen ≠ rCurB), h7],
        by rw [envSet_ne _ (by omega : rLamAcc ≠ rCurB), h8]; rfl,
        by rw [envSet_ne _ (by omega : rUArr ≠ rCurB), h9],
        by rw [envSet_ne _ (by omega : rBArr ≠ rCurB), h10],
        by rw [envSet_ne _ (by omega : rQArr ≠ rCurB), h11],
        by rw [envSet_ne _ (by omega : rHcArr ≠ rCurB), h12],
        by rw [envSet_ne _ (by omega : rJcArr ≠ rCurB), h13],
        by rw [envSet_ne _ (by omega : rRArr ≠ rCurB), h14],
        by rw [envSet_ne _ (by omega : rNArr ≠ rCurB), h15],
        by rw [envSet_ne _ (by omega : rSlArr ≠ rCurB), h16],
        by change envSet e rCurB _ rCurB = _; simp [evalExpr, h2, bB_zero]⟩,
        by simp [envSet_ne _ (by omega : rKk1 ≠ rCurB), h5]⟩, ?_⟩
      simp [evalExpr, h2]; omega
    · have hclog_bd : costClog2 ((q + 1) ^ 5) ≤ 10000 * (q + 2) ^ 2 := by
        unfold costClog2 costBitLen
        have h1 : (((q + 1) ^ 5 - 1)).size ≤ 5 * q + 6 :=
          le_trans (nat_size_mono (Nat.sub_le _ _)) hpow5_sz
        nlinarith
      have hlog_bd : costLog2 (1 + Depth.LL q / 36) ≤ 5000 * (q + 2) ^ 2 := by
        unfold costLog2 costBitLen
        have h1 : (1 + Depth.LL q / 36).size ≤ q + 1 :=
          le_trans (nat_size_mono (by omega)) hq1sz
        nlinarith
      nlinarith only [hclog_bd, hlog_bd, hq]

private def schedMid (q base i : ℕ) (env : ℕ → Val) : Prop :=
  let kk := Depth.kk q
  let fU : Fin (kk + 1) → Val := fun h => valOfNat (Round.uB q h.val)
  let fB : Fin (kk + 2) → Val := fun h => valOfNat (Round.bB q h.val)
  let fQ : Fin (kk + 1) → Val := fun h => valOfNat (Round.uB q h.val + Round.bB q h.val)
  let fHc : Fin (kk + 1) → Val := fun h => valOfNat (Round.hcL q h.val)
  let fJc : Fin (kk + 1) → Val := fun h => valOfNat (Round.jcL q h.val)
  let fR : Fin (kk + 1) → Val := fun h => valOfNat ((Round.shp q).R h.val)
  let fN : Fin (kk + 2) → Val := fun h => valOfNat (2 ^ Round.bB q h.val)
  let fSl : Fin (kk + 1) → Val := fun h => valOfNat
    (Walsh.seedLen (8 * Round.tW q) (2 * Round.tW q) (Round.uB q h.val + Round.bB q h.val))
  ∃ (hi : i < kk + 1),
    env base = valOfNat q ∧
    env (base + 3) = valOfNat (Depth.bexp q) ∧
    env (base + 4) = valOfNat (Depth.LL q) ∧
    env (base + 6) = valOfNat kk ∧
    env (base + 7) = valOfNat (kk + 1) ∧
    env (base + 8) = valOfNat (Round.tW q) ∧
    env (base + 9) = valOfNat (2 ^ kk - 1) ∧
    env (base + 10) = valOfNat (20 + ∑ h ∈ Finset.range (i + 1),
      (2 * Round.hcL q h - Round.uB q h - 4)) ∧
    env (base + 12) = partialRow fU i (le_of_lt hi) ∧
    env (base + 13) = partialRow fB (i + 1) (by omega) ∧
    env (base + 14) = partialRow fQ i (le_of_lt hi) ∧
    env (base + 15) = partialRow fHc i (le_of_lt hi) ∧
    env (base + 16) = partialRow fJc i (le_of_lt hi) ∧
    env (base + 17) = partialRow fR i (le_of_lt hi) ∧
    env (base + 18) = partialRow fN (i + 1) (by omega) ∧
    env (base + 19) = partialRow fSl i (le_of_lt hi) ∧
    env (base + 22) = valOfNat (Round.uB q i) ∧
    env (base + 23) = valOfNat (Round.hcL q i) ∧
    env (base + 24) = valOfNat (Round.jcL q i) ∧
    env (base + 25) = valOfNat (Round.uB q i + Round.bB q i)

private lemma progSchedule_loopBody_part1_spec (base q i : ℕ) (hq : 4095 ≤ q)
    (hi : i < Depth.kk q + 1) :
    let rQ := base; let rBexp := base + 3; let rLL := base + 4; let rKk := base + 6
    let rKk1 := base + 7; let rTW := base + 8; let rDen := base + 9; let rLamAcc := base + 10
    let rUArr := base + 12; let rBArr := base + 13; let rQArr := base + 14; let rHcArr := base + 15
    let rJcArr := base + 16; let rRArr := base + 17; let rNArr := base + 18; let rSlArr := base + 19
    let rH := base + 20; let rCurB := base + 21; let rU := base + 22; let rHc := base + 23
    let rJc := base + 24; let rQH := base + 25; let rJ := base + 26
    let part1 : DetProg :=
      .ite (.eq (.var rH) (.const 0))
        (.assign rU (.sub (.sub (.var rQ) (.var rLL)) (.var rBexp)))
        (.assign rJ (.sub (.var rKk) (.var rH)) ;;
         .assign rU (.sub
           (.div (.mul (.var rLL) (.sub (.shiftL (.const 1) (.add (.var rJ) (.const 1))) (.const 1)))
             (.var rDen))
           (.div (.mul (.var rLL) (.sub (.shiftL (.const 1) (.var rJ)) (.const 1))) (.var rDen)))) ;;
      .assign rHc (.add (.const 8) (.div (.add (.mul (.const 9) (.var rU)) (.const 13)) (.const 14))) ;;
      .assign rJc (.sub (.var rU) (.var rHc)) ;;
      .assign rQH (.add (.var rU) (.var rCurB)) ;;
      .assign rLamAcc (.sub (.sub (.add (.var rLamAcc) (.mul (.const 2) (.var rHc))) (.var rU))
        (.const 4))
    DetSpec part1
      (fun env => schedInv q base i env ∧ env rH = valOfNat i ∧ env rKk1 = valOfNat (Depth.kk q + 1))
      (fun _ env' => schedMid q base i env')
      (fun _ => 400 * (q + 2) ^ 2) := by
    intro rQ rBexp rLL rKk rKk1 rTW rDen rLamAcc
      rUArr rBArr rQArr rHcArr rJcArr rRArr rNArr rSlArr rH rCurB rU rHc rJc rQH rJ part1
    set kk := Depth.kk q
    have hkk_le : kk + 1 ≤ q + 1 := kk_succ_le q
    have hkk_pos : 1 ≤ kk := by
      have hLL : 2006 ≤ Depth.LL q := by unfold Depth.LL; omega
      exact Nat.le_log_of_pow_le (by norm_num) (show 2 ^ 1 ≤ 1 + Depth.LL q / 36 by omega)
    have h2kk_le : 2 ^ kk ≤ q + 1 := Depth.two_pow_kk_le q
    have h2kk_ge : 2 ≤ 2 ^ kk := by
      calc 2 = 2 ^ 1 := by norm_num
        _ ≤ 2 ^ kk := Nat.pow_le_pow_right (by norm_num) hkk_pos
    have hbexp_le : Depth.bexp q ≤ q := by have := Depth.bexp_lt hq; omega
    have hLL_le : Depth.LL q ≤ q := by have := Depth.LL_le q; omega
    have hq_cube : 50 * (q + 1) + 76 ≤ 68 * (q + 1) ^ 3 := by
      have hsq : q + 1 ≤ (q + 1) ^ 2 := Nat.le_self_pow (by decide) _
      have hcb : (q + 1) ^ 2 ≤ (q + 1) ^ 3 := Nat.pow_le_pow_right (by omega) (by decide)
      omega
    have hqsz : q.size ≤ q := nat_size_le_self q
    have hq1sz : (q + 1).size ≤ q + 1 := nat_size_le_self (q + 1)
    have hsz_nat : ∀ m : ℕ, m ≤ 68 * (q + 1) ^ 3 → m.size ≤ 3 * q + 18 := by
      intro m hm
      have h1 : m.size ≤ (68 * (q + 1) ^ 3).size := nat_size_mono hm
      have h2 : (68 * (q + 1) ^ 3).size ≤ (68 : ℕ).size + ((q + 1) ^ 3).size := nat_size_mul_le _ _
      have h3 : ((q + 1) ^ 3).size ≤ 3 * (q + 1).size + 1 := nat_size_pow_le _ _
      have hq1sz : (q + 1).size ≤ q + 1 := nat_size_le_self (q + 1)
      have h68 : (68 : ℕ).size = 7 := by decide
      omega
    let fU : Fin (kk + 1) → Val := fun h => valOfNat (Round.uB q h.val)
    let fB : Fin (kk + 2) → Val := fun h => valOfNat (Round.bB q h.val)
    let fQ : Fin (kk + 1) → Val := fun h => valOfNat (Round.uB q h.val + Round.bB q h.val)
    let fHc : Fin (kk + 1) → Val := fun h => valOfNat (Round.hcL q h.val)
    let fJc : Fin (kk + 1) → Val := fun h => valOfNat (Round.jcL q h.val)
    let fR : Fin (kk + 1) → Val := fun h => valOfNat ((Round.shp q).R h.val)
    let fN : Fin (kk + 2) → Val := fun h => valOfNat (2 ^ Round.bB q h.val)
    let fSl : Fin (kk + 1) → Val := fun h => valOfNat
      (Walsh.seedLen (8 * Round.tW q) (2 * Round.tW q) (Round.uB q h.val + Round.bB q h.val))
    have hf_bl : ∀ {m : ℕ} (f : Fin m → Val), (∀ j, (f j).bitLen ≤ 3 * q + 20) →
        ∀ k (hk : k ≤ m), (partialRow f k hk).bitLen ≤ 1 + k * (3 * q + 21) := by
      intro m f hf k hk
      have h1 := bitLen_partialRow_le f k hk hf
      have h2 : 1 + (3 * q + 20) = 3 * q + 21 := by omega
      rwa [h2] at h1
    have hbl_fU : ∀ j, (fU j).bitLen ≤ 3 * q + 20 := fun j => by
      simp only [fU, bitLen_valOfNat]; have := uB_le_l hq j.isLt
      have := hsz_nat (Round.uB q j.val) (by omega); omega
    have hbl_fB : ∀ j, (fB j).bitLen ≤ 3 * q + 20 := fun j => by
      simp only [fB, bitLen_valOfNat]; have := bB_le_l hq j.val
      have := hsz_nat (Round.bB q j.val) (by omega); omega
    have hbl_fQ : ∀ j, (fQ j).bitLen ≤ 3 * q + 20 := fun j => by
      simp only [fQ, bitLen_valOfNat]; have := uB_add_bB_le_l hq j.isLt
      have := hsz_nat (Round.uB q j.val + Round.bB q j.val) (by omega); omega
    have hbl_fHc : ∀ j, (fHc j).bitLen ≤ 3 * q + 20 := fun j => by
      simp only [fHc, bitLen_valOfNat]
      have h1 := Round.hc_add_jc hq j.val; have h2 := uB_le_l hq j.isLt
      simp only [Round.uB] at h2
      have := hsz_nat (Round.hcL q j.val) (by omega); omega
    have hbl_fJc : ∀ j, (fJc j).bitLen ≤ 3 * q + 20 := fun j => by
      simp only [fJc, bitLen_valOfNat]
      have h1 := Round.hc_add_jc hq j.val; have h2 := uB_le_l hq j.isLt
      simp only [Round.uB] at h2
      have := hsz_nat (Round.jcL q j.val) (by omega); omega
    have hbl_fR : ∀ j, (fR j).bitLen ≤ 3 * q + 20 := fun j => by
      simp only [fR, Round.shp, bitLen_valOfNat, nat_size_two_pow]
      have := uB_le_l hq j.isLt; simp only [Round.uB] at this; omega
    have hbl_fN : ∀ j, (fN j).bitLen ≤ 3 * q + 20 := fun j => by
      simp only [fN, bitLen_valOfNat, nat_size_two_pow]
      have := bB_le_l hq j.val; omega
    have hbl_fSl : ∀ j, (fSl j).bitLen ≤ 3 * q + 20 := fun j => by
      simp only [fSl, bitLen_valOfNat]
      have h1 : Walsh.seedLen (8 * Round.tW q) (2 * Round.tW q) (Round.uB q j.val + Round.bB q j.val) ≤
          68 * (q + 1) ^ 3 := by
        rw [← polyWalshFamC_r hq j.val]; exact polyWalshFamC_r_le hq j.isLt
      have := hsz_nat _ h1; omega
    let Inv : ℕ → (ℕ → Val) → Prop := schedInv q base
    set u_i := Round.uB q i
    set hc_i := Round.hcL q i
    set jc_i := Round.jcL q i
    set qH_i := Round.uB q i + Round.bB q i
    have hqH_eq : qH_i = Round.bB q (i + 1) := bB_succ hq hi
    have hu_le : u_i ≤ q := uB_le_l hq hi
    have hhc_le : hc_i ≤ u_i := Round.ff_le_uu hq i
    have hqH_le : qH_i ≤ q := uB_add_bB_le_l hq hi
    have h2hc_ge : u_i + 4 ≤ 2 * hc_i := two_mul_ff_ge u_i
    have hlam_le : 20 + ∑ h ∈ Finset.range i, (2 * Round.hcL q h - Round.uB q h - 4) ≤
        20 + 2 * (kk + 1) * q := by
      have hterm : ∀ h ∈ Finset.range i, 2 * Round.hcL q h - Round.uB q h - 4 ≤ 2 * q := fun h hh => by
        have h1 := Round.hc_add_jc hq h
        have h2 := uB_le_l hq (show h < kk + 1 by simp only [Finset.mem_range] at hh; omega)
        simp only [Round.uB] at h2
        omega
      calc 20 + ∑ h ∈ Finset.range i, (2 * Round.hcL q h - Round.uB q h - 4)
          ≤ 20 + ∑ _h ∈ Finset.range i, (2 * q) := Nat.add_le_add_left (Finset.sum_le_sum hterm) 20
        _ = 20 + i * (2 * q) := by simp
        _ ≤ 20 + (kk + 1) * (2 * q) := by gcongr
        _ = 20 + 2 * (kk + 1) * q := by ring
    have hlam_cube : 20 + ∑ h ∈ Finset.range i, (2 * Round.hcL q h - Round.uB q h - 4) ≤
        68 * (q + 1) ^ 3 := by
      have h1 : 20 + 2 * (kk + 1) * q ≤ 20 + 2 * (q + 1) ^ 2 := by nlinarith
      have h2 : (q + 1) ^ 2 ≤ (q + 1) ^ 3 := Nat.pow_le_pow_right (by omega) (by decide)
      omega
    have hlam_sz : (20 + ∑ h ∈ Finset.range i, (2 * Round.hcL q h - Round.uB q h - 4)).size ≤
        3 * q + 18 := hsz_nat _ hlam_cube
    -- Step 2a: compute `rU = valOfNat u_i`
    have hIteU : DetSpec
        (.ite (.eq (.var rH) (.const 0))
          (.assign rU (.sub (.sub (.var rQ) (.var rLL)) (.var rBexp)))
          (.assign rJ (.sub (.var rKk) (.var rH)) ;;
           .assign rU (.sub
             (.div (.mul (.var rLL) (.sub (.shiftL (.const 1) (.add (.var rJ) (.const 1))) (.const 1)))
               (.var rDen))
             (.div (.mul (.var rLL) (.sub (.shiftL (.const 1) (.var rJ)) (.const 1))) (.var rDen)))))
        (fun env => Inv i env ∧ env rH = valOfNat i ∧ env rKk1 = valOfNat (kk + 1))
        (fun _ env' => Inv i env' ∧ env' rU = valOfNat u_i)
        (fun _ => 200 * (q + 2) ^ 2) := by
      refine detSpec_weaken_const
        (detSpec_ite_const (Bg := 2 * q + 10) (Bt := 20 * (q + 2))
          (Bf := 1 + 10 * (q + 2) + 150 * (q + 2) ^ 2) ?_ ?_ ?_)
        (by rw [Nat.max_def]; split_ifs <;> nlinarith)
      · intro env ⟨_, hH, _⟩
        have his : i.size ≤ q := le_trans (nat_size_mono (by omega)) hqsz
        simp [evalExpr, hH, valOfNat]; omega
      · -- Branch `i = 0`
        refine detSpec_last_assign (B := 20 * (q + 2)) ?_
        intro env ⟨⟨hInv, hH, _⟩, hcond⟩
        have hi0 : i = 0 := by
          simp only [evalExpr, hH, valOfNat] at hcond
          split_ifs at hcond with heq
          · exact Int.ofNat_inj.mp (Val.int.inj heq)
          · simp at hcond
        rcases hInv with ⟨hii, hQ, hBexp, hLL, hKk, hKk1, hTW, hDen, hLam, hU, hB, hQA, hHc, hJc, hR, hN, hSl, hCurB⟩
        have hqge : Depth.LL q + Depth.bexp q ≤ q := by
          have := (Depth.ratios hq).le kk le_rfl
          unfold Depth.uu at this
          rw [if_neg (lt_irrefl kk)] at this
          omega
        have hsub1 := evalExpr_sub_nat env (.var rQ) (.var rLL) q (Depth.LL q) hLL_le hQ hLL
        have hsub2 := evalExpr_sub_nat env (.sub (.var rQ) (.var rLL)) (.var rBexp)
          (q - Depth.LL q) (Depth.bexp q) (by omega) hsub1.1 hBexp
        have hu0 : q - Depth.LL q - Depth.bexp q = u_i := by
          subst hi0; simp [u_i, Round.uB, Depth.uu]
        refine ⟨⟨schedInv_envSet ⟨hii, hQ, hBexp, hLL, hKk, hKk1, hTW, hDen, hLam, hU, hB, hQA, hHc, hJc, hR, hN, hSl, hCurB⟩ (by omega),
          by simp [hsub2.1, hu0]⟩, ?_⟩
        rw [hsub2.2, hsub1.2]
        have h1 : (Depth.LL q).size ≤ q := le_trans (nat_size_mono hLL_le) hqsz
        have h2 : (Depth.bexp q).size ≤ q := le_trans (nat_size_mono hbexp_le) hqsz
        have h3 : (q - Depth.LL q).size ≤ q := le_trans (nat_size_mono (Nat.sub_le _ _)) hqsz
        simp only [evalExpr]
        rw [hQ, hLL, hBexp]
        simp only [bitLen_valOfNat]
        omega
      · -- Branch `i ≠ 0`
        apply detSpec_step_assign (B₁ := 10 * (q + 2))
          (Mid := fun e => Inv i e ∧ i ≠ 0 ∧ e rJ = valOfNat (kk - i))
        · intro env ⟨⟨hInv, hH, _⟩, hcond⟩
          have hi0 : i ≠ 0 := by
            intro h0; subst h0
            simp [evalExpr, hH, valOfNat] at hcond
          rcases hInv with ⟨hii, hQ, hBexp, hLL, hKk, hKk1, hTW, hDen, hLam, hU, hB, hQA, hHc, hJc, hR, hN, hSl, hCurB⟩
          have hsub := evalExpr_sub_nat env (.var rKk) (.var rH) kk i (by omega) hKk hH
          refine ⟨⟨schedInv_envSet ⟨hii, hQ, hBexp, hLL, hKk, hKk1, hTW, hDen, hLam, hU, hB, hQA, hHc, hJc, hR, hN, hSl, hCurB⟩ (by omega),
            hi0, by simp [hsub.1]⟩, ?_⟩
          rw [hsub.2]
          have h1 : kk.size ≤ q := le_trans (nat_size_mono (by omega)) hqsz
          have h2 : i.size ≤ q := le_trans (nat_size_mono (by omega)) hqsz
          change env rKk = valOfNat kk at hKk
          simp only [evalExpr]
          rw [hKk, hH]
          simp only [bitLen_valOfNat]
          omega
        refine detSpec_last_assign (B := 150 * (q + 2) ^ 2) ?_
        intro env ⟨hInv, hi0, hJ⟩
        rcases hInv with ⟨hii, hQ, hBexp, hLL, hKk, hKk1, hTW, hDen, hLam, hU, hB, hQA, hHc, hJc, hR, hN, hSl, hCurB⟩
        set j := kk - i
        have hj_lt : j < kk := by omega
        have h2j1_ge : 1 ≤ 2 ^ (j + 1) := Nat.one_le_two_pow
        have h2j_ge : 1 ≤ 2 ^ j := Nat.one_le_two_pow
        have hpre_le : Depth.pre q j ≤ Depth.pre q (j + 1) := Depth.pre_mono q (by omega)
        have haddJ := evalExpr_add_nat env (.var rJ) (.const 1) j 1 hJ rfl
        have hsh1 := evalExpr_shiftL_int env (.const 1) (.add (.var rJ) (.const 1)) 1 (j + 1) rfl haddJ.1
        have hsh1' : (evalExpr env (.shiftL (.const 1) (.add (.var rJ) (.const 1)))).1 =
            valOfNat (2 ^ (j + 1)) := by simpa [valOfInt, valOfNat] using hsh1.1
        have hsub1 := evalExpr_sub_nat env _ (.const 1) (2 ^ (j + 1)) 1 h2j1_ge hsh1' rfl
        have hmul1_p := evalExpr_mul_int env (.var rLL) _
          (Depth.LL q : ℕ) (2 ^ (j + 1) - 1 : ℕ) hLL hsub1.1
        have hmul1 : (evalExpr env (.mul (.var rLL)
            (.sub (.shiftL (.const 1) (.add (.var rJ) (.const 1))) (.const 1)))).1 =
            valOfNat (Depth.LL q * (2 ^ (j + 1) - 1)) := by
          simpa [valOfInt, valOfNat] using hmul1_p.1
        have hdiv1_p := evalExpr_div_int env _ (.var rDen)
          (Depth.LL q * (2 ^ (j + 1) - 1) : ℕ) (2 ^ kk - 1 : ℕ) hmul1 hDen
        have hdiv1 : (evalExpr env (.div (.mul (.var rLL)
            (.sub (.shiftL (.const 1) (.add (.var rJ) (.const 1))) (.const 1))) (.var rDen))).1 =
            valOfNat (Depth.pre q (j + 1)) := by
          simpa [valOfInt, valOfNat, Depth.pre] using hdiv1_p.1
        have hsh0 := evalExpr_shiftL_int env (.const 1) (.var rJ) 1 j rfl hJ
        have hsh0' : (evalExpr env (.shiftL (.const 1) (.var rJ))).1 = valOfNat (2 ^ j) := by
          simpa [valOfInt, valOfNat] using hsh0.1
        have hsub0 := evalExpr_sub_nat env _ (.const 1) (2 ^ j) 1 h2j_ge hsh0' rfl
        have hmul0_p := evalExpr_mul_int env (.var rLL) _
          (Depth.LL q : ℕ) (2 ^ j - 1 : ℕ) hLL hsub0.1
        have hmul0 : (evalExpr env (.mul (.var rLL)
            (.sub (.shiftL (.const 1) (.var rJ)) (.const 1)))).1 =
            valOfNat (Depth.LL q * (2 ^ j - 1)) := by
          simpa [valOfInt, valOfNat] using hmul0_p.1
        have hdiv0_p := evalExpr_div_int env _ (.var rDen)
          (Depth.LL q * (2 ^ j - 1) : ℕ) (2 ^ kk - 1 : ℕ) hmul0 hDen
        have hdiv0 : (evalExpr env (.div (.mul (.var rLL)
            (.sub (.shiftL (.const 1) (.var rJ)) (.const 1))) (.var rDen))).1 =
            valOfNat (Depth.pre q j) := by
          simpa [valOfInt, valOfNat, Depth.pre] using hdiv0_p.1
        have hsubU := evalExpr_sub_nat env _ _ (Depth.pre q (j + 1)) (Depth.pre q j) hpre_le hdiv1 hdiv0
        have hu_eq : Depth.pre q (j + 1) - Depth.pre q j = u_i := by
          have hkk_gt : 0 < Depth.kk q := by omega
          have hi_gt : 0 < i := by omega
          simp [u_i, Round.uB, Depth.uu, j, kk, hkk_gt, hi_gt]
        refine ⟨⟨schedInv_envSet ⟨hii, hQ, hBexp, hLL, hKk, hKk1, hTW, hDen, hLam, hU, hB, hQA, hHc, hJc, hR, hN, hSl, hCurB⟩ (by omega),
          by simp [hsubU.1, hu_eq]⟩, ?_⟩
        -- Loose quadratic cost bound for `rU` expression
        have hjs : j.size ≤ q := le_trans (nat_size_mono (by omega)) hqsz
        have hLLs : (Depth.LL q).size ≤ q := le_trans (nat_size_mono hLL_le) hqsz
        have hDens : (2 ^ kk - 1).size ≤ q + 1 :=
          le_trans (nat_size_mono (Nat.sub_le _ _)) (by rw [nat_size_two_pow]; omega)
        have h2j1s : (2 ^ (j + 1) - 1).size ≤ q + 1 :=
          le_trans (nat_size_mono (Nat.sub_le _ _)) (by rw [nat_size_two_pow]; omega)
        have h2js : (2 ^ j - 1).size ≤ q + 1 :=
          le_trans (nat_size_mono (Nat.sub_le _ _)) (by rw [nat_size_two_pow]; omega)
        have hm1s : (Depth.LL q * (2 ^ (j + 1) - 1)).size ≤ 2 * q + 1 := by
          have := nat_size_mul_le (Depth.LL q) (2 ^ (j + 1) - 1); omega
        have hm0s : (Depth.LL q * (2 ^ j - 1)).size ≤ 2 * q + 1 := by
          have := nat_size_mul_le (Depth.LL q) (2 ^ j - 1); omega
        have hp1s : (Depth.pre q (j + 1)).size ≤ 2 * q + 1 :=
          le_trans (nat_size_mono (Nat.div_le_self _ _)) hm1s
        have hp0s : (Depth.pre q j).size ≤ 2 * q + 1 :=
          le_trans (nat_size_mono (Nat.div_le_self _ _)) hm0s
        have hc_ll : (evalExpr env (.var rLL)).2 = (Depth.LL q).size + 2 := by
          simp only [evalExpr]; rw [hLL]; exact bitLen_valOfNat _
        have hc_den : (evalExpr env (.var rDen)).2 = (2 ^ kk - 1).size + 2 := by
          simp only [evalExpr]; rw [hDen]; exact bitLen_valOfNat _
        have hc_j : (evalExpr env (.var rJ)).2 = j.size + 2 := by
          simp only [evalExpr]; rw [hJ]; exact bitLen_valOfNat _
        have hc_1 : (evalExpr env (.const 1)).2 = 3 := by
          simp [evalExpr, nat_size_one]
        rw [hsubU.2, hdiv1_p.2, hdiv0_p.2, hmul1_p.2, hmul0_p.2, hsub1.2, hsub0.2,
          hsh1.2, hsh0.2, haddJ.2, hc_ll, hc_den, hc_j, hc_1]
        simp only [bitLen_valOfNat, bitLen_valOfInt, Int.natAbs_natCast, Int.natAbs_one,
          nat_size_one, nat_size_two_pow, Int.natAbs_mul, int_natAbs_natCast_mul]
        nlinarith only [hj_lt, hkk_le, hjs, hLLs, hDens, h2j1s, h2js, hm1s, hm0s, hp1s, hp0s, hq]
    -- Compose `hIteU` with the remaining straight-line pushes of `loopBody`
    apply detSpec_weaken_const
    apply detSpec_step hIteU (Mid := fun e => Inv i e ∧ e rU = valOfNat u_i)
      (fun _ _ _ hp _ => hp)
    apply detSpec_step_assign (B₁ := 30 * (q + 2))
      (Mid := fun e => Inv i e ∧ e rU = valOfNat u_i ∧ e rHc = valOfNat hc_i)
    · intro e ⟨hInv, hU⟩
      have hval : (evalExpr e (.add (.const 8)
          (.div (.add (.mul (.const 9) (.var rU)) (.const 13)) (.const 14)))).1 =
          valOfNat hc_i := by
        simp only [evalExpr, hU, valOfNat, hc_i, Round.hcL, Round.cbS, Depth.ff, u_i, Round.uB]
        rfl
      refine ⟨⟨schedInv_envSet hInv (by omega),
        by simp [envSet_ne _ (by omega : rU ≠ rHc), hU], by simp [hval]⟩, ?_⟩
      have hus : u_i.size ≤ q := le_trans (nat_size_mono hu_le) hqsz
      have h8s : (8 : ℕ).size = 4 := by decide
      have h9s : (9 : ℕ).size = 4 := by decide
      have h13s : (13 : ℕ).size = 4 := by decide
      have h14s : (14 : ℕ).size = 4 := by decide
      have h8i : (Int.natAbs 8).size = 4 := by decide
      have h9i : (Int.natAbs 9).size = 4 := by decide
      have h13i : (Int.natAbs 13).size = 4 := by decide
      have h14i : (Int.natAbs 14).size = 4 := by decide
      have h9u : (9 * u_i).size ≤ 4 + q := by have := nat_size_mul_le 9 u_i; omega
      have h9u13 : (9 * u_i + 13).size ≤ 5 + q := by
        have := nat_size_add_le (9 * u_i) 13; omega
      have hdiv : ((9 * u_i + 13) / 14).size ≤ 5 + q :=
        le_trans (nat_size_mono (Nat.div_le_self _ _)) h9u13
      have h9ui : ((9 : ℤ) * (u_i : ℤ)).natAbs = 9 * u_i := by
        change ((9 : ℕ) * (u_i : ℕ) : ℤ).natAbs = _; exact Int.natAbs_natCast _
      have h9u13i : ((9 : ℤ) * (u_i : ℤ) + 13).natAbs = 9 * u_i + 13 := by
        change (((9 * u_i + 13 : ℕ) : ℤ)).natAbs = _; exact Int.natAbs_natCast _
      have hdivi : (((9 : ℤ) * (u_i : ℤ) + 13) / 14).natAbs = (9 * u_i + 13) / 14 := by
        change (((9 * u_i + 13 : ℕ) : ℤ) / (14 : ℕ)).natAbs = _; exact int_natAbs_natCast_ediv _ 14
      simp only [evalExpr, hU, valOfNat, Val.bitLen_int, Int.natAbs_natCast, int_natAbs_ofNat_eq,
        h9ui, h9u13i, hdivi, h8s, h9s, h13s, h14s, h8i, h9i, h13i, h14i]
      omega
    apply detSpec_step_assign (B₁ := 6 * q + 20)
      (Mid := fun e => Inv i e ∧ e rU = valOfNat u_i ∧ e rHc = valOfNat hc_i ∧
        e rJc = valOfNat jc_i)
    · intro e ⟨hInv, hU, hHc⟩
      have hsub := evalExpr_sub_nat e (.var rU) (.var rHc) u_i hc_i hhc_le hU hHc
      have hjc_eq : u_i - hc_i = jc_i := rfl
      refine ⟨⟨schedInv_envSet hInv (by omega),
        by simp [envSet_ne _ (by omega : rU ≠ rJc), hU],
        by simp [envSet_ne _ (by omega : rHc ≠ rJc), hHc],
        by simp [hsub.1, hjc_eq]⟩, ?_⟩
      rw [hsub.2]
      have h1s : u_i.size ≤ q := le_trans (nat_size_mono hu_le) hqsz
      have h2s : hc_i.size ≤ q := le_trans (nat_size_mono (le_trans hhc_le hu_le)) hqsz
      simp only [evalExpr, hU, hHc, bitLen_valOfNat]; omega
    apply detSpec_step_assign (B₁ := 6 * q + 20)
      (Mid := fun e => Inv i e ∧ e rU = valOfNat u_i ∧ e rHc = valOfNat hc_i ∧
        e rJc = valOfNat jc_i ∧ e rQH = valOfNat qH_i)
    · intro e ⟨hInv, hU, hHc, hJc⟩
      have h17 := hInv.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
      have hadd := evalExpr_add_nat e (.var rU) (.var rCurB) u_i (Round.bB q i) hU h17
      refine ⟨⟨schedInv_envSet hInv (by omega),
        by simp [envSet_ne _ (by omega : rU ≠ rQH), hU],
        by simp [envSet_ne _ (by omega : rHc ≠ rQH), hHc],
        by simp [envSet_ne _ (by omega : rJc ≠ rQH), hJc],
        by rw [envSet_self, hadd.1]⟩, ?_⟩
      rw [hadd.2]
      have h1s : u_i.size ≤ q := le_trans (nat_size_mono hu_le) hqsz
      have h2s : (Round.bB q i).size ≤ q := le_trans (nat_size_mono (bB_le_l hq i)) hqsz
      simp only [evalExpr]
      rw [hU, h17]
      simp only [bitLen_valOfNat]
      omega
    -- Update `rLamAcc` (last step of part1)
    set S_i := 20 + ∑ h ∈ Finset.range i, (2 * Round.hcL q h - Round.uB q h - 4)
    set S_i1 := 20 + ∑ h ∈ Finset.range (i + 1), (2 * Round.hcL q h - Round.uB q h - 4)
    have hS_eq : S_i + 2 * hc_i - u_i - 4 = S_i1 := by
      simp only [S_i, S_i1, Finset.sum_range_succ]; omega
    refine detSpec_last_assign (B := 30 * (q + 2)) ?_
    · intro e ⟨hInv, hU, hHc, hJc, hQH⟩
      rcases hInv with ⟨_, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, _⟩
      have hmul2 : (evalExpr e (.mul (.const 2) (.var rHc))).1 = valOfNat (2 * hc_i) := by
        simp [evalExpr, hHc, valOfNat]
      have hadd := evalExpr_add_nat e (.var rLamAcc) (.mul (.const 2) (.var rHc))
        S_i (2 * hc_i) h8 hmul2
      have hsub1 := evalExpr_sub_nat e _ (.var rU) (S_i + 2 * hc_i) u_i (by omega) hadd.1 hU
      have hsub2 := evalExpr_sub_nat e _ (.const 4) (S_i + 2 * hc_i - u_i) 4 (by omega) hsub1.1 rfl
      refine ⟨⟨hi,
        by rw [envSet_ne _ (by omega : rQ ≠ rLamAcc), h1],
        by rw [envSet_ne _ (by omega : rBexp ≠ rLamAcc), h2],
        by rw [envSet_ne _ (by omega : rLL ≠ rLamAcc), h3],
        by rw [envSet_ne _ (by omega : rKk ≠ rLamAcc), h4],
        by rw [envSet_ne _ (by omega : rKk1 ≠ rLamAcc), h5],
        by rw [envSet_ne _ (by omega : rTW ≠ rLamAcc), h6],
        by rw [envSet_ne _ (by omega : rDen ≠ rLamAcc), h7],
        by change envSet e rLamAcc _ rLamAcc = _; simp [hsub2.1, hS_eq, S_i1],
        by rw [envSet_ne _ (by omega : rUArr ≠ rLamAcc), h9],
        by rw [envSet_ne _ (by omega : rBArr ≠ rLamAcc), h10],
        by rw [envSet_ne _ (by omega : rQArr ≠ rLamAcc), h11],
        by rw [envSet_ne _ (by omega : rHcArr ≠ rLamAcc), h12],
        by rw [envSet_ne _ (by omega : rJcArr ≠ rLamAcc), h13],
        by rw [envSet_ne _ (by omega : rRArr ≠ rLamAcc), h14],
        by rw [envSet_ne _ (by omega : rNArr ≠ rLamAcc), h15],
        by rw [envSet_ne _ (by omega : rSlArr ≠ rLamAcc), h16],
        by rw [envSet_ne _ (by omega : rU ≠ rLamAcc), hU],
        by rw [envSet_ne _ (by omega : rHc ≠ rLamAcc), hHc],
        by rw [envSet_ne _ (by omega : rJc ≠ rLamAcc), hJc],
        by rw [envSet_ne _ (by omega : rQH ≠ rLamAcc), hQH]⟩, ?_⟩
      rw [hsub2.2, hsub1.2, hadd.2]
      have h4s : (4 : ℕ).size = 3 := by decide
      have h4i : (Int.natAbs 4).size = 3 := by decide
      have h2s : (2 : ℕ).size = 2 := nat_size_two
      have h2i : (Int.natAbs 2).size = 2 := by decide
      have hhs : hc_i.size ≤ q := le_trans (nat_size_mono (le_trans hhc_le hu_le)) hqsz
      have hus : u_i.size ≤ q := le_trans (nat_size_mono hu_le) hqsz
      have h2hs : (2 * hc_i).size ≤ q + 1 := le_trans (nat_size_two_mul_le hc_i) (by omega)
      have ha_s : (S_i + 2 * hc_i).size ≤ 3 * q + 19 :=
        le_trans (nat_size_add_le S_i (2 * hc_i)) (by omega)
      have hs1_s : (S_i + 2 * hc_i - u_i).size ≤ 3 * q + 19 :=
        le_trans (nat_size_mono (Nat.sub_le _ _)) ha_s
      have h2hci : ((2 : ℤ) * (hc_i : ℤ)).natAbs = 2 * hc_i := by
        change ((2 : ℕ) * (hc_i : ℕ) : ℤ).natAbs = _; exact Int.natAbs_natCast _
      simp only [evalExpr]
      rw [h8, hHc, hU]
      simp only [valOfNat, Val.bitLen_int, Int.natAbs_natCast,
        int_natAbs_ofNat_eq, h2hci, h2s, h2i, h4s, h4i]
      omega
    nlinarith only [hq]

private lemma progSchedule_loopBody_part2_spec (base q i : ℕ) (hq : 4095 ≤ q)
    (hi : i < Depth.kk q + 1) :
    let rUArr := base + 12; let rBArr := base + 13; let rQArr := base + 14; let rHcArr := base + 15
    let rJcArr := base + 16; let rRArr := base + 17; let rNArr := base + 18; let rSlArr := base + 19
    let rTW := base + 8; let rCurB := base + 21; let rU := base + 22; let rHc := base + 23
    let rJc := base + 24; let rQH := base + 25
    let part2 : DetProg :=
      .assign rUArr (.push (.var rUArr) (.var rU)) ;;
      .assign rBArr (.push (.var rBArr) (.var rQH)) ;;
      .assign rQArr (.push (.var rQArr) (.var rQH)) ;;
      .assign rHcArr (.push (.var rHcArr) (.var rHc)) ;;
      .assign rJcArr (.push (.var rJcArr) (.var rJc)) ;;
      .assign rRArr (.push (.var rRArr) (.shiftL (.const 1) (.var rU))) ;;
      .assign rNArr (.push (.var rNArr) (.shiftL (.const 1) (.var rQH))) ;;
      .assign rSlArr (.push (.var rSlArr)
        (.mul (.add (.mul (.const 8) (.var rTW)) (.const 1))
          (.mul (.mul (.const 2) (.var rTW)) (.var rQH)))) ;;
      .assign rCurB (.var rQH)
    DetSpec part2
      (fun env => schedMid q base i env)
      (fun _ env' => schedInv q base (i + 1) env')
      (fun _ => 1500 * (q + 2) ^ 2) := by
    intro rUArr rBArr rQArr rHcArr rJcArr rRArr rNArr rSlArr rTW rCurB rU rHc rJc rQH part2
    set rQ := base; set rBexp := base + 3; set rLL := base + 4; set rKk := base + 6
    set rKk1 := base + 7; set rDen := base + 9; set rLamAcc := base + 10
    set kk := Depth.kk q
    have hkk_le : kk + 1 ≤ q + 1 := kk_succ_le q
    have hqsz : q.size ≤ q := nat_size_le_self q
    have hq1sz : (q + 1).size ≤ q + 1 := nat_size_le_self (q + 1)
    have hq_cube : 50 * (q + 1) + 76 ≤ 68 * (q + 1) ^ 3 := by
      have hsq : q + 1 ≤ (q + 1) ^ 2 := Nat.le_self_pow (by decide) _
      have hcb : (q + 1) ^ 2 ≤ (q + 1) ^ 3 := Nat.pow_le_pow_right (by omega) (by decide)
      omega
    have hsz_nat : ∀ m : ℕ, m ≤ 68 * (q + 1) ^ 3 → m.size ≤ 3 * q + 18 := by
      intro m hm
      have h1 : m.size ≤ (68 * (q + 1) ^ 3).size := nat_size_mono hm
      have h2 : (68 * (q + 1) ^ 3).size ≤ (68 : ℕ).size + ((q + 1) ^ 3).size := nat_size_mul_le _ _
      have h3 : ((q + 1) ^ 3).size ≤ 3 * (q + 1).size + 1 := nat_size_pow_le _ _
      have h68 : (68 : ℕ).size = 7 := by decide
      omega
    let fU : Fin (kk + 1) → Val := fun h => valOfNat (Round.uB q h.val)
    let fB : Fin (kk + 2) → Val := fun h => valOfNat (Round.bB q h.val)
    let fQ : Fin (kk + 1) → Val := fun h => valOfNat (Round.uB q h.val + Round.bB q h.val)
    let fHc : Fin (kk + 1) → Val := fun h => valOfNat (Round.hcL q h.val)
    let fJc : Fin (kk + 1) → Val := fun h => valOfNat (Round.jcL q h.val)
    let fR : Fin (kk + 1) → Val := fun h => valOfNat ((Round.shp q).R h.val)
    let fN : Fin (kk + 2) → Val := fun h => valOfNat (2 ^ Round.bB q h.val)
    let fSl : Fin (kk + 1) → Val := fun h => valOfNat
      (Walsh.seedLen (8 * Round.tW q) (2 * Round.tW q) (Round.uB q h.val + Round.bB q h.val))
    have hf_bl : ∀ {m : ℕ} (f : Fin m → Val), (∀ j, (f j).bitLen ≤ 3 * q + 20) →
        ∀ k (hk : k ≤ m), (partialRow f k hk).bitLen ≤ 1 + k * (3 * q + 21) := by
      intro m f hf k hk
      have h1 := bitLen_partialRow_le f k hk hf
      have h2 : 1 + (3 * q + 20) = 3 * q + 21 := by omega
      rwa [h2] at h1
    have hbl_fU : ∀ j, (fU j).bitLen ≤ 3 * q + 20 := fun j => by
      simp only [fU, bitLen_valOfNat]; have := uB_le_l hq j.isLt
      have := hsz_nat (Round.uB q j.val) (by omega); omega
    have hbl_fB : ∀ j, (fB j).bitLen ≤ 3 * q + 20 := fun j => by
      simp only [fB, bitLen_valOfNat]; have := bB_le_l hq j.val
      have := hsz_nat (Round.bB q j.val) (by omega); omega
    have hbl_fQ : ∀ j, (fQ j).bitLen ≤ 3 * q + 20 := fun j => by
      simp only [fQ, bitLen_valOfNat]; have := uB_add_bB_le_l hq j.isLt
      have := hsz_nat (Round.uB q j.val + Round.bB q j.val) (by omega); omega
    have hbl_fHc : ∀ j, (fHc j).bitLen ≤ 3 * q + 20 := fun j => by
      simp only [fHc, bitLen_valOfNat]
      have h1 := Round.hc_add_jc hq j.val; have h2 := uB_le_l hq j.isLt
      simp only [Round.uB] at h2
      have := hsz_nat (Round.hcL q j.val) (by omega); omega
    have hbl_fJc : ∀ j, (fJc j).bitLen ≤ 3 * q + 20 := fun j => by
      simp only [fJc, bitLen_valOfNat]
      have h1 := Round.hc_add_jc hq j.val; have h2 := uB_le_l hq j.isLt
      simp only [Round.uB] at h2
      have := hsz_nat (Round.jcL q j.val) (by omega); omega
    have hbl_fR : ∀ j, (fR j).bitLen ≤ 3 * q + 20 := fun j => by
      simp only [fR, Round.shp, bitLen_valOfNat, nat_size_two_pow]
      have := uB_le_l hq j.isLt; simp only [Round.uB] at this; omega
    have hbl_fN : ∀ j, (fN j).bitLen ≤ 3 * q + 20 := fun j => by
      simp only [fN, bitLen_valOfNat, nat_size_two_pow]
      have := bB_le_l hq j.val; omega
    have hbl_fSl : ∀ j, (fSl j).bitLen ≤ 3 * q + 20 := fun j => by
      simp only [fSl, bitLen_valOfNat]
      have h1 : Walsh.seedLen (8 * Round.tW q) (2 * Round.tW q) (Round.uB q j.val + Round.bB q j.val) ≤
          68 * (q + 1) ^ 3 := by
        rw [← polyWalshFamC_r hq j.val]; exact polyWalshFamC_r_le hq j.isLt
      have := hsz_nat _ h1; omega
    set u_i := Round.uB q i
    set hc_i := Round.hcL q i
    set jc_i := Round.jcL q i
    set qH_i := Round.uB q i + Round.bB q i
    set S_i1 := 20 + ∑ h ∈ Finset.range (i + 1), (2 * Round.hcL q h - Round.uB q h - 4)
    have hqH_eq : qH_i = Round.bB q (i + 1) := bB_succ hq hi
    have hu_le : u_i ≤ q := uB_le_l hq hi
    have hqH_le : qH_i ≤ q := uB_add_bB_le_l hq hi
    -- Push `rUArr`, `rBArr`, `rQArr`, `rHcArr`, `rJcArr`, `rRArr`, `rNArr`, `rSlArr`, then `rCurB`
    have hpush_bd : ∀ {m : ℕ} (f : Fin m → Val) (hf : ∀ j, (f j).bitLen ≤ 3 * q + 20)
        (k : ℕ) (hk : k < m) (hm : m ≤ q + 2),
        2 * (partialRow f k (le_of_lt hk)).bitLen + 2 * (f ⟨k, hk⟩).bitLen + 20 ≤
          10 * (q + 2) ^ 2 + 100 * (q + 2) := fun f hf k hk hm => by
      have h1 := hf_bl f hf k (le_of_lt hk)
      have h2 := hf ⟨k, hk⟩
      have hk_le : k ≤ q + 2 := by omega
      nlinarith only [h1, h2, hk_le]
    apply detSpec_weaken_const
    apply detSpec_step_assign (B₁ := 10 * (q + 2) ^ 2 + 100 * (q + 2))
      (Mid := fun e =>
        e rQ = valOfNat q ∧ e rBexp = valOfNat (Depth.bexp q) ∧
        e rLL = valOfNat (Depth.LL q) ∧ e rKk = valOfNat kk ∧
        e rKk1 = valOfNat (kk + 1) ∧ e rTW = valOfNat (Round.tW q) ∧
        e rDen = valOfNat (2 ^ kk - 1) ∧ e rLamAcc = valOfNat S_i1 ∧
        e rUArr = partialRow fU (i + 1) hi ∧
        e rBArr = partialRow fB (i + 1) (by omega) ∧
        e rQArr = partialRow fQ i (by omega) ∧
        e rHcArr = partialRow fHc i (by omega) ∧
        e rJcArr = partialRow fJc i (by omega) ∧
        e rRArr = partialRow fR i (by omega) ∧
        e rNArr = partialRow fN (i + 1) (by omega) ∧
        e rSlArr = partialRow fSl i (by omega) ∧
        e rU = valOfNat u_i ∧ e rHc = valOfNat hc_i ∧
        e rJc = valOfNat jc_i ∧ e rQH = valOfNat qH_i)
    · intro e ⟨_, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, hU, hHc, hJc, hQH⟩
      change e rQ = valOfNat q at h1; change e rBexp = valOfNat (Depth.bexp q) at h2
      change e rLL = valOfNat (Depth.LL q) at h3; change e rKk = valOfNat kk at h4
      change e rKk1 = valOfNat (kk + 1) at h5; change e rTW = valOfNat (Round.tW q) at h6
      change e rDen = valOfNat (2 ^ kk - 1) at h7; change e rLamAcc = valOfNat S_i1 at h8
      change e rUArr = partialRow fU i (le_of_lt hi) at h9
      change e rBArr = partialRow fB (i + 1) (by omega) at h10
      change e rQArr = partialRow fQ i (le_of_lt hi) at h11
      change e rHcArr = partialRow fHc i (le_of_lt hi) at h12
      change e rJcArr = partialRow fJc i (le_of_lt hi) at h13
      change e rRArr = partialRow fR i (le_of_lt hi) at h14
      change e rNArr = partialRow fN (i + 1) (by omega) at h15
      change e rSlArr = partialRow fSl i (le_of_lt hi) at h16
      change e rU = valOfNat u_i at hU; change e rHc = valOfNat hc_i at hHc
      change e rJc = valOfNat jc_i at hJc; change e rQH = valOfNat qH_i at hQH
      obtain ⟨hv, hc⟩ := evalExpr_push_partialRow fU hi e (.var rUArr) (.var rU) h9 hU
      refine ⟨⟨by simp [envSet_ne _ (by omega : rQ ≠ rUArr), h1],
        by simp [envSet_ne _ (by omega : rBexp ≠ rUArr), h2],
        by simp [envSet_ne _ (by omega : rLL ≠ rUArr), h3],
        by simp [envSet_ne _ (by omega : rKk ≠ rUArr), h4],
        by simp [envSet_ne _ (by omega : rKk1 ≠ rUArr), h5],
        by simp [envSet_ne _ (by omega : rTW ≠ rUArr), h6],
        by simp [envSet_ne _ (by omega : rDen ≠ rUArr), h7],
        by simp [envSet_ne _ (by omega : rLamAcc ≠ rUArr), h8],
        by simp [hv],
        by simp [envSet_ne _ (by omega : rBArr ≠ rUArr), h10],
        by simp [envSet_ne _ (by omega : rQArr ≠ rUArr), h11],
        by simp [envSet_ne _ (by omega : rHcArr ≠ rUArr), h12],
        by simp [envSet_ne _ (by omega : rJcArr ≠ rUArr), h13],
        by simp [envSet_ne _ (by omega : rRArr ≠ rUArr), h14],
        by simp [envSet_ne _ (by omega : rNArr ≠ rUArr), h15],
        by simp [envSet_ne _ (by omega : rSlArr ≠ rUArr), h16],
        by simp [envSet_ne _ (by omega : rU ≠ rUArr), hU],
        by simp [envSet_ne _ (by omega : rHc ≠ rUArr), hHc],
        by simp [envSet_ne _ (by omega : rJc ≠ rUArr), hJc],
        by simp [envSet_ne _ (by omega : rQH ≠ rUArr), hQH]⟩, ?_⟩
      rw [hc]; simp only [evalExpr, h9, hU, fU, u_i]
      have := hpush_bd fU hbl_fU i hi (by omega); simp only [fU] at this; omega
    apply detSpec_step_assign (B₁ := 10 * (q + 2) ^ 2 + 100 * (q + 2))
      (Mid := fun e =>
        e rQ = valOfNat q ∧ e rBexp = valOfNat (Depth.bexp q) ∧
        e rLL = valOfNat (Depth.LL q) ∧ e rKk = valOfNat kk ∧
        e rKk1 = valOfNat (kk + 1) ∧ e rTW = valOfNat (Round.tW q) ∧
        e rDen = valOfNat (2 ^ kk - 1) ∧ e rLamAcc = valOfNat S_i1 ∧
        e rUArr = partialRow fU (i + 1) hi ∧
        e rBArr = partialRow fB (i + 2) (by omega) ∧
        e rQArr = partialRow fQ i (by omega) ∧
        e rHcArr = partialRow fHc i (by omega) ∧
        e rJcArr = partialRow fJc i (by omega) ∧
        e rRArr = partialRow fR i (by omega) ∧
        e rNArr = partialRow fN (i + 1) (by omega) ∧
        e rSlArr = partialRow fSl i (by omega) ∧
        e rU = valOfNat u_i ∧ e rHc = valOfNat hc_i ∧
        e rJc = valOfNat jc_i ∧ e rQH = valOfNat qH_i)
    · intro e ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, hU, hHc, hJc, hQH⟩
      have hQH' : (evalExpr e (.var rQH)).1 = fB ⟨i + 1, by omega⟩ := by simp [evalExpr, hQH, fB, hqH_eq]
      obtain ⟨hv, hc⟩ := evalExpr_push_partialRow fB (by omega : i + 1 < kk + 2) e (.var rBArr) (.var rQH) h10 hQH'
      refine ⟨⟨by simp [envSet_ne _ (by omega : rQ ≠ rBArr), h1],
        by simp [envSet_ne _ (by omega : rBexp ≠ rBArr), h2],
        by simp [envSet_ne _ (by omega : rLL ≠ rBArr), h3],
        by simp [envSet_ne _ (by omega : rKk ≠ rBArr), h4],
        by simp [envSet_ne _ (by omega : rKk1 ≠ rBArr), h5],
        by simp [envSet_ne _ (by omega : rTW ≠ rBArr), h6],
        by simp [envSet_ne _ (by omega : rDen ≠ rBArr), h7],
        by simp [envSet_ne _ (by omega : rLamAcc ≠ rBArr), h8],
        by simp [envSet_ne _ (by omega : rUArr ≠ rBArr), h9],
        by simp [hv],
        by simp [envSet_ne _ (by omega : rQArr ≠ rBArr), h11],
        by simp [envSet_ne _ (by omega : rHcArr ≠ rBArr), h12],
        by simp [envSet_ne _ (by omega : rJcArr ≠ rBArr), h13],
        by simp [envSet_ne _ (by omega : rRArr ≠ rBArr), h14],
        by simp [envSet_ne _ (by omega : rNArr ≠ rBArr), h15],
        by simp [envSet_ne _ (by omega : rSlArr ≠ rBArr), h16],
        by simp [envSet_ne _ (by omega : rU ≠ rBArr), hU],
        by simp [envSet_ne _ (by omega : rHc ≠ rBArr), hHc],
        by simp [envSet_ne _ (by omega : rJc ≠ rBArr), hJc],
        by simp [envSet_ne _ (by omega : rQH ≠ rBArr), hQH]⟩, ?_⟩
      rw [hc]; simp only [evalExpr, h10, hQH, hqH_eq, fB]
      have := hpush_bd fB hbl_fB (i + 1) (by omega) (by omega); simp only [fB] at this; omega
    apply detSpec_step_assign (B₁ := 10 * (q + 2) ^ 2 + 100 * (q + 2))
      (Mid := fun e =>
        e rQ = valOfNat q ∧ e rBexp = valOfNat (Depth.bexp q) ∧
        e rLL = valOfNat (Depth.LL q) ∧ e rKk = valOfNat kk ∧
        e rKk1 = valOfNat (kk + 1) ∧ e rTW = valOfNat (Round.tW q) ∧
        e rDen = valOfNat (2 ^ kk - 1) ∧ e rLamAcc = valOfNat S_i1 ∧
        e rUArr = partialRow fU (i + 1) hi ∧
        e rBArr = partialRow fB (i + 2) (by omega) ∧
        e rQArr = partialRow fQ (i + 1) hi ∧
        e rHcArr = partialRow fHc i (by omega) ∧
        e rJcArr = partialRow fJc i (by omega) ∧
        e rRArr = partialRow fR i (by omega) ∧
        e rNArr = partialRow fN (i + 1) (by omega) ∧
        e rSlArr = partialRow fSl i (by omega) ∧
        e rU = valOfNat u_i ∧ e rHc = valOfNat hc_i ∧
        e rJc = valOfNat jc_i ∧ e rQH = valOfNat qH_i)
    · intro e ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, hU, hHc, hJc, hQH⟩
      obtain ⟨hv, hc⟩ := evalExpr_push_partialRow fQ hi e (.var rQArr) (.var rQH) h11 hQH
      refine ⟨⟨by simp [envSet_ne _ (by omega : rQ ≠ rQArr), h1],
        by simp [envSet_ne _ (by omega : rBexp ≠ rQArr), h2],
        by simp [envSet_ne _ (by omega : rLL ≠ rQArr), h3],
        by simp [envSet_ne _ (by omega : rKk ≠ rQArr), h4],
        by simp [envSet_ne _ (by omega : rKk1 ≠ rQArr), h5],
        by simp [envSet_ne _ (by omega : rTW ≠ rQArr), h6],
        by simp [envSet_ne _ (by omega : rDen ≠ rQArr), h7],
        by simp [envSet_ne _ (by omega : rLamAcc ≠ rQArr), h8],
        by simp [envSet_ne _ (by omega : rUArr ≠ rQArr), h9],
        by simp [envSet_ne _ (by omega : rBArr ≠ rQArr), h10],
        by simp [hv],
        by simp [envSet_ne _ (by omega : rHcArr ≠ rQArr), h12],
        by simp [envSet_ne _ (by omega : rJcArr ≠ rQArr), h13],
        by simp [envSet_ne _ (by omega : rRArr ≠ rQArr), h14],
        by simp [envSet_ne _ (by omega : rNArr ≠ rQArr), h15],
        by simp [envSet_ne _ (by omega : rSlArr ≠ rQArr), h16],
        by simp [envSet_ne _ (by omega : rU ≠ rQArr), hU],
        by simp [envSet_ne _ (by omega : rHc ≠ rQArr), hHc],
        by simp [envSet_ne _ (by omega : rJc ≠ rQArr), hJc],
        by simp [envSet_ne _ (by omega : rQH ≠ rQArr), hQH]⟩, ?_⟩
      rw [hc]; simp only [evalExpr, h11, hQH, fQ, qH_i]
      have := hpush_bd fQ hbl_fQ i hi (by omega); simp only [fQ] at this; omega
    apply detSpec_step_assign (B₁ := 10 * (q + 2) ^ 2 + 100 * (q + 2))
      (Mid := fun e =>
        e rQ = valOfNat q ∧ e rBexp = valOfNat (Depth.bexp q) ∧
        e rLL = valOfNat (Depth.LL q) ∧ e rKk = valOfNat kk ∧
        e rKk1 = valOfNat (kk + 1) ∧ e rTW = valOfNat (Round.tW q) ∧
        e rDen = valOfNat (2 ^ kk - 1) ∧ e rLamAcc = valOfNat S_i1 ∧
        e rUArr = partialRow fU (i + 1) hi ∧
        e rBArr = partialRow fB (i + 2) (by omega) ∧
        e rQArr = partialRow fQ (i + 1) hi ∧
        e rHcArr = partialRow fHc (i + 1) hi ∧
        e rJcArr = partialRow fJc i (by omega) ∧
        e rRArr = partialRow fR i (by omega) ∧
        e rNArr = partialRow fN (i + 1) (by omega) ∧
        e rSlArr = partialRow fSl i (by omega) ∧
        e rU = valOfNat u_i ∧ e rJc = valOfNat jc_i ∧ e rQH = valOfNat qH_i)
    · intro e ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, hU, hHc, hJc, hQH⟩
      obtain ⟨hv, hc⟩ := evalExpr_push_partialRow fHc hi e (.var rHcArr) (.var rHc) h12 hHc
      refine ⟨⟨by simp [envSet_ne _ (by omega : rQ ≠ rHcArr), h1],
        by simp [envSet_ne _ (by omega : rBexp ≠ rHcArr), h2],
        by simp [envSet_ne _ (by omega : rLL ≠ rHcArr), h3],
        by simp [envSet_ne _ (by omega : rKk ≠ rHcArr), h4],
        by simp [envSet_ne _ (by omega : rKk1 ≠ rHcArr), h5],
        by simp [envSet_ne _ (by omega : rTW ≠ rHcArr), h6],
        by simp [envSet_ne _ (by omega : rDen ≠ rHcArr), h7],
        by simp [envSet_ne _ (by omega : rLamAcc ≠ rHcArr), h8],
        by simp [envSet_ne _ (by omega : rUArr ≠ rHcArr), h9],
        by simp [envSet_ne _ (by omega : rBArr ≠ rHcArr), h10],
        by simp [envSet_ne _ (by omega : rQArr ≠ rHcArr), h11],
        by simp [hv],
        by simp [envSet_ne _ (by omega : rJcArr ≠ rHcArr), h13],
        by simp [envSet_ne _ (by omega : rRArr ≠ rHcArr), h14],
        by simp [envSet_ne _ (by omega : rNArr ≠ rHcArr), h15],
        by simp [envSet_ne _ (by omega : rSlArr ≠ rHcArr), h16],
        by simp [envSet_ne _ (by omega : rU ≠ rHcArr), hU],
        by simp [envSet_ne _ (by omega : rJc ≠ rHcArr), hJc],
        by simp [envSet_ne _ (by omega : rQH ≠ rHcArr), hQH]⟩, ?_⟩
      rw [hc]; simp only [evalExpr, h12, hHc, fHc, hc_i]
      have := hpush_bd fHc hbl_fHc i hi (by omega); simp only [fHc] at this; omega
    apply detSpec_step_assign (B₁ := 10 * (q + 2) ^ 2 + 100 * (q + 2))
      (Mid := fun e =>
        e rQ = valOfNat q ∧ e rBexp = valOfNat (Depth.bexp q) ∧
        e rLL = valOfNat (Depth.LL q) ∧ e rKk = valOfNat kk ∧
        e rKk1 = valOfNat (kk + 1) ∧ e rTW = valOfNat (Round.tW q) ∧
        e rDen = valOfNat (2 ^ kk - 1) ∧ e rLamAcc = valOfNat S_i1 ∧
        e rUArr = partialRow fU (i + 1) hi ∧
        e rBArr = partialRow fB (i + 2) (by omega) ∧
        e rQArr = partialRow fQ (i + 1) hi ∧
        e rHcArr = partialRow fHc (i + 1) hi ∧
        e rJcArr = partialRow fJc (i + 1) hi ∧
        e rRArr = partialRow fR i (by omega) ∧
        e rNArr = partialRow fN (i + 1) (by omega) ∧
        e rSlArr = partialRow fSl i (by omega) ∧
        e rU = valOfNat u_i ∧ e rQH = valOfNat qH_i)
    · intro e ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, hU, hJc, hQH⟩
      obtain ⟨hv, hc⟩ := evalExpr_push_partialRow fJc hi e (.var rJcArr) (.var rJc) h13 hJc
      refine ⟨⟨by simp [envSet_ne _ (by omega : rQ ≠ rJcArr), h1],
        by simp [envSet_ne _ (by omega : rBexp ≠ rJcArr), h2],
        by simp [envSet_ne _ (by omega : rLL ≠ rJcArr), h3],
        by simp [envSet_ne _ (by omega : rKk ≠ rJcArr), h4],
        by simp [envSet_ne _ (by omega : rKk1 ≠ rJcArr), h5],
        by simp [envSet_ne _ (by omega : rTW ≠ rJcArr), h6],
        by simp [envSet_ne _ (by omega : rDen ≠ rJcArr), h7],
        by simp [envSet_ne _ (by omega : rLamAcc ≠ rJcArr), h8],
        by simp [envSet_ne _ (by omega : rUArr ≠ rJcArr), h9],
        by simp [envSet_ne _ (by omega : rBArr ≠ rJcArr), h10],
        by simp [envSet_ne _ (by omega : rQArr ≠ rJcArr), h11],
        by simp [envSet_ne _ (by omega : rHcArr ≠ rJcArr), h12],
        by simp [hv],
        by simp [envSet_ne _ (by omega : rRArr ≠ rJcArr), h14],
        by simp [envSet_ne _ (by omega : rNArr ≠ rJcArr), h15],
        by simp [envSet_ne _ (by omega : rSlArr ≠ rJcArr), h16],
        by simp [envSet_ne _ (by omega : rU ≠ rJcArr), hU],
        by simp [envSet_ne _ (by omega : rQH ≠ rJcArr), hQH]⟩, ?_⟩
      rw [hc]; simp only [evalExpr, h13, hJc, fJc, jc_i]
      have := hpush_bd fJc hbl_fJc i hi (by omega); simp only [fJc] at this; omega
    apply detSpec_step_assign (B₁ := 10 * (q + 2) ^ 2 + 120 * (q + 2))
      (Mid := fun e =>
        e rQ = valOfNat q ∧ e rBexp = valOfNat (Depth.bexp q) ∧
        e rLL = valOfNat (Depth.LL q) ∧ e rKk = valOfNat kk ∧
        e rKk1 = valOfNat (kk + 1) ∧ e rTW = valOfNat (Round.tW q) ∧
        e rDen = valOfNat (2 ^ kk - 1) ∧ e rLamAcc = valOfNat S_i1 ∧
        e rUArr = partialRow fU (i + 1) hi ∧
        e rBArr = partialRow fB (i + 2) (by omega) ∧
        e rQArr = partialRow fQ (i + 1) hi ∧
        e rHcArr = partialRow fHc (i + 1) hi ∧
        e rJcArr = partialRow fJc (i + 1) hi ∧
        e rRArr = partialRow fR (i + 1) hi ∧
        e rNArr = partialRow fN (i + 1) (by omega) ∧
        e rSlArr = partialRow fSl i (by omega) ∧
        e rQH = valOfNat qH_i)
    · intro e ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, hU, hQH⟩
      have hsh := evalExpr_shiftL_int e (.const 1) (.var rU) 1 u_i rfl hU
      have hsh' : (evalExpr e (.shiftL (.const 1) (.var rU))).1 = fR ⟨i, hi⟩ := by
        simpa [fR, Round.shp, u_i, Round.uB, valOfInt, valOfNat] using hsh.1
      obtain ⟨hv, hc⟩ := evalExpr_push_partialRow fR hi e (.var rRArr)
        (.shiftL (.const 1) (.var rU)) h14 hsh'
      refine ⟨⟨by simp [envSet_ne _ (by omega : rQ ≠ rRArr), h1],
        by simp [envSet_ne _ (by omega : rBexp ≠ rRArr), h2],
        by simp [envSet_ne _ (by omega : rLL ≠ rRArr), h3],
        by simp [envSet_ne _ (by omega : rKk ≠ rRArr), h4],
        by simp [envSet_ne _ (by omega : rKk1 ≠ rRArr), h5],
        by simp [envSet_ne _ (by omega : rTW ≠ rRArr), h6],
        by simp [envSet_ne _ (by omega : rDen ≠ rRArr), h7],
        by simp [envSet_ne _ (by omega : rLamAcc ≠ rRArr), h8],
        by simp [envSet_ne _ (by omega : rUArr ≠ rRArr), h9],
        by simp [envSet_ne _ (by omega : rBArr ≠ rRArr), h10],
        by simp [envSet_ne _ (by omega : rQArr ≠ rRArr), h11],
        by simp [envSet_ne _ (by omega : rHcArr ≠ rRArr), h12],
        by simp [envSet_ne _ (by omega : rJcArr ≠ rRArr), h13],
        by simp [hv],
        by simp [envSet_ne _ (by omega : rNArr ≠ rRArr), h15],
        by simp [envSet_ne _ (by omega : rSlArr ≠ rRArr), h16],
        by simp [envSet_ne _ (by omega : rQH ≠ rRArr), hQH]⟩, ?_⟩
      rw [hc, hsh.2]
      have hus : u_i.size ≤ q := le_trans (nat_size_mono hu_le) hqsz
      have hpb := hpush_bd fR hbl_fR i hi (by omega)
      simp only [evalExpr, h14, hU, valOfInt, valOfNat, Val.bitLen_int, Int.natAbs_one,
        Int.natAbs_natCast, nat_size_one]
      omega
    apply detSpec_step_assign (B₁ := 10 * (q + 2) ^ 2 + 120 * (q + 2))
      (Mid := fun e =>
        e rQ = valOfNat q ∧ e rBexp = valOfNat (Depth.bexp q) ∧
        e rLL = valOfNat (Depth.LL q) ∧ e rKk = valOfNat kk ∧
        e rKk1 = valOfNat (kk + 1) ∧ e rTW = valOfNat (Round.tW q) ∧
        e rDen = valOfNat (2 ^ kk - 1) ∧ e rLamAcc = valOfNat S_i1 ∧
        e rUArr = partialRow fU (i + 1) hi ∧
        e rBArr = partialRow fB (i + 2) (by omega) ∧
        e rQArr = partialRow fQ (i + 1) hi ∧
        e rHcArr = partialRow fHc (i + 1) hi ∧
        e rJcArr = partialRow fJc (i + 1) hi ∧
        e rRArr = partialRow fR (i + 1) hi ∧
        e rNArr = partialRow fN (i + 2) (by omega) ∧
        e rSlArr = partialRow fSl i (by omega) ∧
        e rQH = valOfNat qH_i)
    · intro e ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, hQH⟩
      have hsh := evalExpr_shiftL_int e (.const 1) (.var rQH) 1 qH_i rfl hQH
      have hsh' : (evalExpr e (.shiftL (.const 1) (.var rQH))).1 = fN ⟨i + 1, by omega⟩ := by
        simpa [fN, hqH_eq, valOfInt, valOfNat] using hsh.1
      obtain ⟨hv, hc⟩ := evalExpr_push_partialRow fN (by omega : i + 1 < kk + 2) e (.var rNArr)
        (.shiftL (.const 1) (.var rQH)) h15 hsh'
      refine ⟨⟨by simp [envSet_ne _ (by omega : rQ ≠ rNArr), h1],
        by simp [envSet_ne _ (by omega : rBexp ≠ rNArr), h2],
        by simp [envSet_ne _ (by omega : rLL ≠ rNArr), h3],
        by simp [envSet_ne _ (by omega : rKk ≠ rNArr), h4],
        by simp [envSet_ne _ (by omega : rKk1 ≠ rNArr), h5],
        by simp [envSet_ne _ (by omega : rTW ≠ rNArr), h6],
        by simp [envSet_ne _ (by omega : rDen ≠ rNArr), h7],
        by simp [envSet_ne _ (by omega : rLamAcc ≠ rNArr), h8],
        by simp [envSet_ne _ (by omega : rUArr ≠ rNArr), h9],
        by simp [envSet_ne _ (by omega : rBArr ≠ rNArr), h10],
        by simp [envSet_ne _ (by omega : rQArr ≠ rNArr), h11],
        by simp [envSet_ne _ (by omega : rHcArr ≠ rNArr), h12],
        by simp [envSet_ne _ (by omega : rJcArr ≠ rNArr), h13],
        by simp [envSet_ne _ (by omega : rRArr ≠ rNArr), h14],
        by simp [hv],
        by simp [envSet_ne _ (by omega : rSlArr ≠ rNArr), h16],
        by simp [envSet_ne _ (by omega : rQH ≠ rNArr), hQH]⟩, ?_⟩
      rw [hc, hsh.2]
      have hqhs : qH_i.size ≤ q := le_trans (nat_size_mono hqH_le) hqsz
      have hpb := hpush_bd fN hbl_fN (i + 1) (by omega) (by omega)
      simp only [evalExpr, h15, hQH, valOfInt, valOfNat, Val.bitLen_int, Int.natAbs_one,
        Int.natAbs_natCast, nat_size_one]
      omega
    apply detSpec_step_assign (B₁ := 30 * (q + 2) ^ 2 + 200 * (q + 2))
      (Mid := fun e =>
        e rQ = valOfNat q ∧ e rBexp = valOfNat (Depth.bexp q) ∧
        e rLL = valOfNat (Depth.LL q) ∧ e rKk = valOfNat kk ∧
        e rKk1 = valOfNat (kk + 1) ∧ e rTW = valOfNat (Round.tW q) ∧
        e rDen = valOfNat (2 ^ kk - 1) ∧ e rLamAcc = valOfNat S_i1 ∧
        e rUArr = partialRow fU (i + 1) hi ∧
        e rBArr = partialRow fB (i + 2) (by omega) ∧
        e rQArr = partialRow fQ (i + 1) hi ∧
        e rHcArr = partialRow fHc (i + 1) hi ∧
        e rJcArr = partialRow fJc (i + 1) hi ∧
        e rRArr = partialRow fR (i + 1) hi ∧
        e rNArr = partialRow fN (i + 2) (by omega) ∧
        e rSlArr = partialRow fSl (i + 1) hi ∧
        e rQH = valOfNat qH_i)
    · intro e ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, hQH⟩
      have hm8 := evalExpr_mul_int e (.const 8) (.var rTW) 8 (Round.tW q : ℕ) rfl h6
      have hm8' : (evalExpr e (.mul (.const 8) (.var rTW))).1 = valOfNat (8 * Round.tW q) := by
        simpa [valOfInt, valOfNat] using hm8.1
      have ha1 := evalExpr_add_nat e (.mul (.const 8) (.var rTW)) (.const 1)
        (8 * Round.tW q) 1 hm8' rfl
      have hm2 := evalExpr_mul_int e (.const 2) (.var rTW) 2 (Round.tW q : ℕ) rfl h6
      have hm2' : (evalExpr e (.mul (.const 2) (.var rTW))).1 = valOfNat (2 * Round.tW q) := by
        simpa [valOfInt, valOfNat] using hm2.1
      have hm2q := evalExpr_mul_int e (.mul (.const 2) (.var rTW)) (.var rQH)
        (2 * Round.tW q : ℕ) (qH_i : ℕ) hm2' hQH
      have hm2q' : (evalExpr e (.mul (.mul (.const 2) (.var rTW)) (.var rQH))).1 =
          valOfNat (2 * Round.tW q * qH_i) := by
        simpa [valOfInt, valOfNat] using hm2q.1
      have hmSl := evalExpr_mul_int e (.add (.mul (.const 8) (.var rTW)) (.const 1))
        (.mul (.mul (.const 2) (.var rTW)) (.var rQH))
        (8 * Round.tW q + 1 : ℕ) (2 * Round.tW q * qH_i : ℕ) ha1.1 hm2q'
      have hsl : (evalExpr e (.mul (.add (.mul (.const 8) (.var rTW)) (.const 1))
          (.mul (.mul (.const 2) (.var rTW)) (.var rQH)))).1 = fSl ⟨i, hi⟩ := by
        simpa [valOfInt, valOfNat, fSl, Walsh.seedLen, qH_i] using hmSl.1
      obtain ⟨hv, hc⟩ := evalExpr_push_partialRow fSl hi e (.var rSlArr)
        (.mul (.add (.mul (.const 8) (.var rTW)) (.const 1))
          (.mul (.mul (.const 2) (.var rTW)) (.var rQH))) h16 hsl
      refine ⟨⟨by simp [envSet_ne _ (by omega : rQ ≠ rSlArr), h1],
        by simp [envSet_ne _ (by omega : rBexp ≠ rSlArr), h2],
        by simp [envSet_ne _ (by omega : rLL ≠ rSlArr), h3],
        by simp [envSet_ne _ (by omega : rKk ≠ rSlArr), h4],
        by simp [envSet_ne _ (by omega : rKk1 ≠ rSlArr), h5],
        by simp [envSet_ne _ (by omega : rTW ≠ rSlArr), h6],
        by simp [envSet_ne _ (by omega : rDen ≠ rSlArr), h7],
        by simp [envSet_ne _ (by omega : rLamAcc ≠ rSlArr), h8],
        by simp [envSet_ne _ (by omega : rUArr ≠ rSlArr), h9],
        by simp [envSet_ne _ (by omega : rBArr ≠ rSlArr), h10],
        by simp [envSet_ne _ (by omega : rQArr ≠ rSlArr), h11],
        by simp [envSet_ne _ (by omega : rHcArr ≠ rSlArr), h12],
        by simp [envSet_ne _ (by omega : rJcArr ≠ rSlArr), h13],
        by simp [envSet_ne _ (by omega : rRArr ≠ rSlArr), h14],
        by simp [envSet_ne _ (by omega : rNArr ≠ rSlArr), h15],
        by simp [hv],
        by simp [envSet_ne _ (by omega : rQH ≠ rSlArr), hQH]⟩, ?_⟩
      have htws : (Round.tW q).size ≤ q + 2 := by
        unfold Round.tW
        have := nat_size_two_mul_le (q + 1)
        omega
      have hqhs : qH_i.size ≤ q := le_trans (nat_size_mono hqH_le) hqsz
      have h8s : (8 : ℕ).size = 4 := by decide
      have h8tw : (8 * Round.tW q).size ≤ q + 6 := by
        have := nat_size_mul_le 8 (Round.tW q)
        omega
      have h8tw1 : (8 * Round.tW q + 1).size ≤ q + 7 :=
        le_trans (nat_size_succ_le _) (by omega)
      have h2tw : (2 * Round.tW q).size ≤ q + 3 :=
        le_trans (nat_size_two_mul_le _) (by omega)
      have h2twq : (2 * Round.tW q * qH_i).size ≤ 2 * q + 3 := by
        have := nat_size_mul_le (2 * Round.tW q) qH_i
        omega
      have hpb := hpush_bd fSl hbl_fSl i hi (by omega)
      have h8i : (Int.natAbs 8).size = 4 := by decide
      have h2i : (Int.natAbs 2).size = 2 := by decide
      have h1i : (Int.natAbs 1).size = 1 := by decide
      have h1s : (1 : ℕ).size = 1 := nat_size_one
      have hc_arr : (evalExpr e (.var rSlArr)).2 = (partialRow fSl i (by omega)).bitLen := by
        simp [evalExpr, h16]
      have hc_tw : (evalExpr e (.var rTW)).2 = (Round.tW q).size + 2 := by
        simp [evalExpr, h6, bitLen_valOfNat]
      have hc_qh : (evalExpr e (.var rQH)).2 = qH_i.size + 2 := by
        simp [evalExpr, hQH, bitLen_valOfNat]
      have hc_8 : (evalExpr e (.const 8)).2 = 6 := by simp [evalExpr]; decide
      have hc_2 : (evalExpr e (.const 2)).2 = 4 := by simp [evalExpr]; decide
      have hc_1 : (evalExpr e (.const 1)).2 = 3 := by simp [evalExpr]
      rw [hc, hmSl.2, ha1.2, hm8.2, hm2q.2, hm2.2, hc_arr, hc_tw, hc_qh, hc_8, hc_2, hc_1]
      simp only [bitLen_valOfInt, bitLen_valOfNat, Int.natAbs_natCast, h8i, h2i, h1i, h1s]
      nlinarith only [htws, hqhs, h8tw, h8tw1, h2tw, h2twq, hpb]
    refine detSpec_last_assign (B := q + 4) ?_
    intro e ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, hQH⟩
    have hqhs : qH_i.size ≤ q := le_trans (nat_size_mono hqH_le) hqsz
    refine ⟨⟨hi,
      by rw [envSet_ne _ (by omega : rQ ≠ rCurB), h1],
      by rw [envSet_ne _ (by omega : rBexp ≠ rCurB), h2],
      by rw [envSet_ne _ (by omega : rLL ≠ rCurB), h3],
      by rw [envSet_ne _ (by omega : rKk ≠ rCurB), h4],
      by rw [envSet_ne _ (by omega : rKk1 ≠ rCurB), h5],
      by rw [envSet_ne _ (by omega : rTW ≠ rCurB), h6],
      by rw [envSet_ne _ (by omega : rDen ≠ rCurB), h7],
      by rw [envSet_ne _ (by omega : rLamAcc ≠ rCurB), h8],
      by rw [envSet_ne _ (by omega : rUArr ≠ rCurB), h9],
      by rw [envSet_ne _ (by omega : rBArr ≠ rCurB), h10],
      by rw [envSet_ne _ (by omega : rQArr ≠ rCurB), h11],
      by rw [envSet_ne _ (by omega : rHcArr ≠ rCurB), h12],
      by rw [envSet_ne _ (by omega : rJcArr ≠ rCurB), h13],
      by rw [envSet_ne _ (by omega : rRArr ≠ rCurB), h14],
      by rw [envSet_ne _ (by omega : rNArr ≠ rCurB), h15],
      by rw [envSet_ne _ (by omega : rSlArr ≠ rCurB), h16],
      by change envSet e rCurB _ rCurB = _; simp [evalExpr, hQH, hqH_eq]⟩, ?_⟩
    simp [evalExpr, hQH]; omega
    nlinarith only [hq]

private lemma progSchedule_loopBody_spec (base q i : ℕ) (hq : 4095 ≤ q) (hi : i < Depth.kk q + 1) :
    let rQ := base; let rBexp := base + 3; let rLL := base + 4; let rKk := base + 6
    let rKk1 := base + 7; let rTW := base + 8; let rDen := base + 9; let rLamAcc := base + 10
    let rUArr := base + 12; let rBArr := base + 13; let rQArr := base + 14; let rHcArr := base + 15
    let rJcArr := base + 16; let rRArr := base + 17; let rNArr := base + 18; let rSlArr := base + 19
    let rH := base + 20; let rCurB := base + 21; let rU := base + 22; let rHc := base + 23
    let rJc := base + 24; let rQH := base + 25; let rJ := base + 26
    let loopPart1 : DetProg :=
      .ite (.eq (.var rH) (.const 0))
        (.assign rU (.sub (.sub (.var rQ) (.var rLL)) (.var rBexp)))
        (.assign rJ (.sub (.var rKk) (.var rH)) ;;
         .assign rU (.sub
           (.div (.mul (.var rLL) (.sub (.shiftL (.const 1) (.add (.var rJ) (.const 1))) (.const 1)))
             (.var rDen))
           (.div (.mul (.var rLL) (.sub (.shiftL (.const 1) (.var rJ)) (.const 1))) (.var rDen)))) ;;
      .assign rHc (.add (.const 8) (.div (.add (.mul (.const 9) (.var rU)) (.const 13)) (.const 14))) ;;
      .assign rJc (.sub (.var rU) (.var rHc)) ;;
      .assign rQH (.add (.var rU) (.var rCurB)) ;;
      .assign rLamAcc (.sub (.sub (.add (.var rLamAcc) (.mul (.const 2) (.var rHc))) (.var rU))
        (.const 4))
    let loopPart2 : DetProg :=
      .assign rUArr (.push (.var rUArr) (.var rU)) ;;
      .assign rBArr (.push (.var rBArr) (.var rQH)) ;;
      .assign rQArr (.push (.var rQArr) (.var rQH)) ;;
      .assign rHcArr (.push (.var rHcArr) (.var rHc)) ;;
      .assign rJcArr (.push (.var rJcArr) (.var rJc)) ;;
      .assign rRArr (.push (.var rRArr) (.shiftL (.const 1) (.var rU))) ;;
      .assign rNArr (.push (.var rNArr) (.shiftL (.const 1) (.var rQH))) ;;
      .assign rSlArr (.push (.var rSlArr)
        (.mul (.add (.mul (.const 8) (.var rTW)) (.const 1))
          (.mul (.mul (.const 2) (.var rTW)) (.var rQH)))) ;;
      .assign rCurB (.var rQH)
    DetSpec (loopPart1 ;; loopPart2)
      (fun env => schedInv q base i env ∧ env rH = valOfNat i ∧ env rKk1 = valOfNat (Depth.kk q + 1))
      (fun _ env' => schedInv q base (i + 1) env')
      (fun _ => 2000 * (q + 2) ^ 2) := by
  intro rQ rBexp rLL rKk rKk1 rTW rDen rLamAcc
    rUArr rBArr rQArr rHcArr rJcArr rRArr rNArr rSlArr rH rCurB rU rHc rJc rQH rJ loopPart1 loopPart2
  have h1 := progSchedule_loopBody_part1_spec base q i hq hi
  have h2 := progSchedule_loopBody_part2_spec base q i hq hi
  exact detSpec_weaken_const (detSpec_step h1 (fun _ _ _ hp _ => hp) h2) (by nlinarith only [hq])

private lemma evalExpr_pack13 (e : ℕ → Val)
    (r1 r2 r3 r4 r5 r6 r7 r8 r9 r10 r11 r12 r13 : ℕ) :
    let expr := .push (.push (.push (.push (.push (.push (.push (.push (.push (.push (.push (.push
      (.push .emptyArr (.var r1)) (.var r2)) (.var r3)) (.var r4)) (.var r5))
      (.var r6)) (.var r7)) (.var r8)) (.var r9)) (.var r10)) (.var r11)) (.var r12)) (.var r13)
    (evalExpr e expr).1 =
      .arr [e r1, e r2, e r3, e r4, e r5, e r6, e r7, e r8, e r9, e r10, e r11, e r12, e r13] ∧
    (evalExpr e expr).2 ≤
      15 * ((Val.arr [e r1, e r2, e r3, e r4, e r5, e r6, e r7, e r8, e r9, e r10, e r11, e r12,
        e r13]).bitLen) + 200 := by
  intro expr
  have hpack : ∀ (xs : List Val) (a b : Expr) (v : Val),
      (evalExpr e a).1 = .arr xs → (evalExpr e b).1 = v →
      (evalExpr e (.push a b)).1 = .arr (xs ++ [v]) ∧
      (evalExpr e (.push a b)).2 = (evalExpr e a).2 + (evalExpr e b).2 +
        (Val.arr xs).bitLen + v.bitLen :=
    fun xs a b v ha hb => evalExpr_push_const_list e xs a b v ha hb
  obtain ⟨p1v, p1c⟩ := hpack [] .emptyArr (.var r1) (e r1) rfl rfl
  obtain ⟨p2v, p2c⟩ := hpack [e r1] _ (.var r2) (e r2) p1v rfl
  obtain ⟨p3v, p3c⟩ := hpack [e r1, e r2] _ (.var r3) (e r3) p2v rfl
  obtain ⟨p4v, p4c⟩ := hpack [e r1, e r2, e r3] _ (.var r4) (e r4) p3v rfl
  obtain ⟨p5v, p5c⟩ := hpack [e r1, e r2, e r3, e r4] _ (.var r5) (e r5) p4v rfl
  obtain ⟨p6v, p6c⟩ := hpack [e r1, e r2, e r3, e r4, e r5] _ (.var r6) (e r6) p5v rfl
  obtain ⟨p7v, p7c⟩ := hpack [e r1, e r2, e r3, e r4, e r5, e r6] _ (.var r7) (e r7) p6v rfl
  obtain ⟨p8v, p8c⟩ := hpack [e r1, e r2, e r3, e r4, e r5, e r6, e r7] _ (.var r8) (e r8) p7v rfl
  obtain ⟨p9v, p9c⟩ := hpack [e r1, e r2, e r3, e r4, e r5, e r6, e r7, e r8] _ (.var r9) (e r9) p8v rfl
  obtain ⟨p10v, p10c⟩ := hpack [e r1, e r2, e r3, e r4, e r5, e r6, e r7, e r8, e r9] _ (.var r10) (e r10) p9v rfl
  obtain ⟨p11v, p11c⟩ := hpack [e r1, e r2, e r3, e r4, e r5, e r6, e r7, e r8, e r9, e r10] _ (.var r11) (e r11) p10v rfl
  obtain ⟨p12v, p12c⟩ := hpack [e r1, e r2, e r3, e r4, e r5, e r6, e r7, e r8, e r9, e r10, e r11] _ (.var r12) (e r12) p11v rfl
  obtain ⟨p13v, p13c⟩ := hpack [e r1, e r2, e r3, e r4, e r5, e r6, e r7, e r8, e r9, e r10, e r11, e r12] _ (.var r13) (e r13) p12v rfl
  refine ⟨p13v, ?_⟩
  rw [p13c, p12c, p11c, p10c, p9c, p8c, p7c, p6c, p5c, p4c, p3c, p2c, p1c]
  simp only [evalExpr, Val.bitLen_arr, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  omega

private lemma progSchedule_phase3_spec (dst base q : ℕ) (hq : 4095 ≤ q) :
    let rBexp := base + 3; let rLL := base + 4; let rKk := base + 6; let rTW := base + 8
    let rLamAcc := base + 10; let rGrid := base + 11; let rUArr := base + 12; let rBArr := base + 13
    let rQArr := base + 14; let rHcArr := base + 15; let rJcArr := base + 16; let rRArr := base + 17
    let rNArr := base + 18; let rSlArr := base + 19
    DetSpec
      (.assign rGrid (.div (.add (.add (.add (.var rLamAcc) (.const 12)) (.var rBexp)) (.const 1))
        (.const 2)) ;;
       .assign dst
         (.push (.push (.push (.push (.push (.push (.push (.push (.push (.push (.push (.push
           (.push .emptyArr (.var rBexp))
           (.var rLL)) (.var rKk)) (.var rTW)) (.var rGrid))
           (.var rUArr)) (.var rBArr)) (.var rQArr)) (.var rHcArr))
           (.var rJcArr)) (.var rRArr)) (.var rNArr)) (.var rSlArr)))
      (fun e => schedInv q base (Depth.kk q + 1) e)
      (fun _ e' => e' dst = valOfSchedule q)
      (fun _ => 20000 * (q + 2) ^ 2) := by
  intro rBexp rLL rKk rTW rLamAcc rGrid rUArr rBArr rQArr rHcArr rJcArr rRArr rNArr rSlArr
  set kk := Depth.kk q
  have hkk_le : kk + 1 ≤ q + 1 := kk_succ_le q
  have hbexp_le : Depth.bexp q ≤ q := by have := Depth.bexp_lt hq; omega
  have hqsz : q.size ≤ q := nat_size_le_self q
  have hq1sz : (q + 1).size ≤ q + 1 := nat_size_le_self (q + 1)
  have hsz_nat : ∀ m : ℕ, m ≤ 68 * (q + 1) ^ 3 → m.size ≤ 3 * q + 18 := by
    intro m hm
    have h1 : m.size ≤ (68 * (q + 1) ^ 3).size := nat_size_mono hm
    have h2 : (68 * (q + 1) ^ 3).size ≤ (68 : ℕ).size + ((q + 1) ^ 3).size := nat_size_mul_le _ _
    have h3 : ((q + 1) ^ 3).size ≤ 3 * (q + 1).size + 1 := nat_size_pow_le _ _
    have h68 : (68 : ℕ).size = 7 := by decide
    omega
  apply detSpec_weaken_const
  · apply detSpec_step_assign (B₁ := 40 * (q + 2))
      (Mid := fun e =>
        e rBexp = valOfNat (Depth.bexp q) ∧ e rLL = valOfNat (Depth.LL q) ∧
        e rKk = valOfNat (Depth.kk q) ∧ e rTW = valOfNat (Round.tW q) ∧
        e rGrid = valOfNat (gridExpC q) ∧
        e rUArr = valOfFinVec valOfNat (fun h : Fin (Depth.kk q + 1) => Round.uB q h.val) ∧
        e rBArr = valOfFinVec valOfNat (fun h : Fin (Depth.kk q + 2) => Round.bB q h.val) ∧
        e rQArr = valOfFinVec valOfNat (fun h : Fin (Depth.kk q + 1) =>
          Round.uB q h.val + Round.bB q h.val) ∧
        e rHcArr = valOfFinVec valOfNat (fun h : Fin (Depth.kk q + 1) => Round.hcL q h.val) ∧
        e rJcArr = valOfFinVec valOfNat (fun h : Fin (Depth.kk q + 1) => Round.jcL q h.val) ∧
        e rRArr = valOfFinVec valOfNat (fun h : Fin (Depth.kk q + 1) => (Round.shp q).R h.val) ∧
        e rNArr = valOfFinVec valOfNat (fun h : Fin (Depth.kk q + 2) => 2 ^ Round.bB q h.val) ∧
        e rSlArr = valOfFinVec valOfNat (fun h : Fin (Depth.kk q + 1) =>
          Walsh.seedLen (8 * Round.tW q) (2 * Round.tW q) (Round.uB q h.val + Round.bB q h.val)))
    · intro e ⟨_, _, h2, h3, h4, _, h6, _, h8, h9, h10, h11, h12, h13, h14, h15, h16, _⟩
      change e rBexp = _ at h2; change e rLL = _ at h3; change e rKk = _ at h4
      change e rTW = _ at h6; change e rLamAcc = _ at h8
      change e rUArr = _ at h9; change e rBArr = _ at h10; change e rQArr = _ at h11
      change e rHcArr = _ at h12; change e rJcArr = _ at h13; change e rRArr = _ at h14
      change e rNArr = _ at h15; change e rSlArr = _ at h16
      have hlam_eq : e rLamAcc = valOfNat (lamSqDenExpC (Depth.uu q) (Depth.kk q + 1)) := by
        rw [h8, lamSqDenExpC_eq_rev_sum]
      have hgrid_val : (evalExpr e (.div (.add (.add (.add (.var rLamAcc) (.const 12))
          (.var rBexp)) (.const 1)) (.const 2))).1 = valOfNat (gridExpC q) := by
        simp only [evalExpr, hlam_eq, h2, valOfNat, gridExpC]; rfl
      have hpr : ∀ {m : ℕ} (f : Fin m → ℕ) (hm : m ≤ m),
          partialRow (fun h : Fin m => valOfNat (f h)) m hm = valOfFinVec valOfNat f := by
        intro m f hm
        simp only [partialRow, valOfFinVec]
        congr 1
        apply List.ext_getElem <;> simp
      refine ⟨⟨by rw [envSet_ne _ (by omega : rBexp ≠ rGrid), h2],
        by rw [envSet_ne _ (by omega : rLL ≠ rGrid), h3],
        by rw [envSet_ne _ (by omega : rKk ≠ rGrid), h4],
        by rw [envSet_ne _ (by omega : rTW ≠ rGrid), h6],
        by rw [envSet_self, hgrid_val],
        by rw [envSet_ne _ (by omega : rUArr ≠ rGrid), h9]; exact hpr _ _,
        by rw [envSet_ne _ (by omega : rBArr ≠ rGrid), h10]; exact hpr _ _,
        by rw [envSet_ne _ (by omega : rQArr ≠ rGrid), h11]; exact hpr _ _,
        by rw [envSet_ne _ (by omega : rHcArr ≠ rGrid), h12]; exact hpr _ _,
        by rw [envSet_ne _ (by omega : rJcArr ≠ rGrid), h13]; exact hpr _ _,
        by rw [envSet_ne _ (by omega : rRArr ≠ rGrid), h14]; exact hpr _ _,
        by rw [envSet_ne _ (by omega : rNArr ≠ rGrid), h15]; exact hpr _ _,
        by rw [envSet_ne _ (by omega : rSlArr ≠ rGrid), h16]; exact hpr _ _⟩, ?_⟩
      set L0 := lamSqDenExpC (Depth.uu q) (Depth.kk q + 1)
      have hlam_bd : L0 ≤ 20 + 2 * (kk + 1) * q := by
        dsimp only [L0]; rw [lamSqDenExpC_eq_rev_sum]
        have hterm : ∀ h ∈ Finset.range (kk + 1), 2 * Round.hcL q h - Round.uB q h - 4 ≤ 2 * q := by
          intro h hh
          have h1 := Round.hc_add_jc hq h
          have h2' := uB_le_l hq (Finset.mem_range.1 hh)
          simp only [Round.uB] at h2'
          omega
        calc 20 + ∑ h ∈ Finset.range (kk + 1), (2 * Round.hcL q h - Round.uB q h - 4)
            ≤ 20 + ∑ _h ∈ Finset.range (kk + 1), (2 * q) :=
              Nat.add_le_add_left (Finset.sum_le_sum hterm) 20
          _ = 20 + 2 * (kk + 1) * q := by simp; ring
      have hlam_cube : L0 ≤ 68 * (q + 1) ^ 3 := by
        have h1 : 20 + 2 * (kk + 1) * q ≤ 20 + 2 * (q + 1) ^ 2 := by nlinarith only [hkk_le]
        have h2 : (q + 1) ^ 2 ≤ (q + 1) ^ 3 := Nat.pow_le_pow_right (by omega) (by decide)
        have h3 : 1 ≤ (q + 1) ^ 3 := Nat.one_le_pow _ _ (by omega)
        omega
      have hls : L0.size ≤ 3 * q + 18 := hsz_nat _ hlam_cube
      have hbs : (Depth.bexp q).size ≤ q := le_trans (nat_size_mono hbexp_le) hqsz
      have h12s : (12 : ℕ).size = 4 := by decide
      have h1s : (1 : ℕ).size = 1 := nat_size_one
      have h2s : (2 : ℕ).size = 2 := nat_size_two
      have h12i : (Int.natAbs 12).size = 4 := by decide
      have h1i : (Int.natAbs 1).size = 1 := by decide
      have h2i : (Int.natAbs 2).size = 2 := by decide
      have hs1 : (L0 + 12).size ≤ 3 * q + 19 := le_trans (nat_size_add_le _ _) (by omega)
      have hs2 : (L0 + 12 + Depth.bexp q).size ≤ 3 * q + 20 := le_trans (nat_size_add_le _ _) (by omega)
      have hs3 : (L0 + 12 + Depth.bexp q + 1).size ≤ 3 * q + 21 := le_trans (nat_size_succ_le _) (by omega)
      have ha1 := evalExpr_add_nat e (.var rLamAcc) (.const 12) L0 12 hlam_eq rfl
      have ha2 := evalExpr_add_nat e (.add (.var rLamAcc) (.const 12)) (.var rBexp)
        (L0 + 12) (Depth.bexp q) ha1.1 h2
      have ha3 := evalExpr_add_nat e _ (.const 1) (L0 + 12 + Depth.bexp q) 1 ha2.1 rfl
      have hd2 := evalExpr_div_int e _ (.const 2) (L0 + 12 + Depth.bexp q + 1 : ℕ) (2 : ℕ) ha3.1 rfl
      have hc_l : (evalExpr e (.var rLamAcc)).2 = L0.size + 2 := by
        simp [evalExpr, hlam_eq, bitLen_valOfNat]
      have hc_b : (evalExpr e (.var rBexp)).2 = (Depth.bexp q).size + 2 := by
        simp [evalExpr, h2, bitLen_valOfNat]
      have hc_12 : (evalExpr e (.const 12)).2 = 6 := by simp [evalExpr]; decide
      have hc_1 : (evalExpr e (.const 1)).2 = 3 := by simp [evalExpr]
      have hc_2 : (evalExpr e (.const 2)).2 = 4 := by simp [evalExpr]; decide
      rw [hd2.2, ha3.2, ha2.2, ha1.2, hc_l, hc_b, hc_12, hc_1, hc_2]
      simp only [bitLen_valOfNat, bitLen_valOfInt, Int.natAbs_natCast, h12s, h1s, h2s, h12i, h1i, h2i]
      omega
    refine detSpec_last_assign (B := 15000 * (q + 2) ^ 2) ?_
    intro e ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13⟩
    obtain ⟨hv, hc⟩ := evalExpr_pack13 e rBexp rLL rKk rTW rGrid rUArr rBArr rQArr
      rHcArr rJcArr rRArr rNArr rSlArr
    have hval_eq : Val.arr [e rBexp, e rLL, e rKk, e rTW, e rGrid, e rUArr, e rBArr, e rQArr,
        e rHcArr, e rJcArr, e rRArr, e rNArr, e rSlArr] = valOfSchedule q := by
      rw [h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13]; rfl
    have hS_bl : (valOfSchedule q).bitLen ≤ 300 * (q + 2) ^ 2 := bitLen_valOfSchedule_le hq
    refine ⟨by rw [envSet_self, hv, hval_eq], ?_⟩
    rw [hval_eq] at hc
    have hq2 : 1 ≤ (q + 2) ^ 2 := Nat.one_le_of_lt (by positivity)
    omega
  · nlinarith only [hq]

theorem progSchedule_spec (qReg dst base q : ℕ) (hq : 4095 ≤ q) :
    DetSpec (progSchedule qReg dst base)
      (fun env => env qReg = valOfNat q)
      (fun _ env' => env' dst = valOfSchedule q)
      (fun _ => costSchedule q) := by
  set rQ := base; set rBexp := base + 3; set rLL := base + 4; set rKk := base + 6
  set rKk1 := base + 7; set rTW := base + 8; set rDen := base + 9; set rLamAcc := base + 10
  set rUArr := base + 12; set rBArr := base + 13; set rQArr := base + 14; set rHcArr := base + 15
  set rJcArr := base + 16; set rRArr := base + 17; set rNArr := base + 18; set rSlArr := base + 19
  set rH := base + 20; set rCurB := base + 21; set rU := base + 22; set rHc := base + 23
  set rJc := base + 24; set rQH := base + 25; set rJ := base + 26
  set kk := Depth.kk q
  have hkk_le : kk + 1 ≤ q + 1 := kk_succ_le q
  have hq1sz : (q + 1).size ≤ q + 1 := nat_size_le_self (q + 1)
  let Inv : ℕ → (ℕ → Val) → Prop := schedInv q base
  have hp1 := progSchedule_phase1_spec qReg base q hq
  let loopPart1 : DetProg :=
    .ite (.eq (.var rH) (.const 0))
      (.assign rU (.sub (.sub (.var rQ) (.var rLL)) (.var rBexp)))
      (.assign rJ (.sub (.var rKk) (.var rH)) ;;
       .assign rU (.sub
         (.div (.mul (.var rLL) (.sub (.shiftL (.const 1) (.add (.var rJ) (.const 1))) (.const 1)))
           (.var rDen))
         (.div (.mul (.var rLL) (.sub (.shiftL (.const 1) (.var rJ)) (.const 1))) (.var rDen)))) ;;
    .assign rHc (.add (.const 8) (.div (.add (.mul (.const 9) (.var rU)) (.const 13)) (.const 14))) ;;
    .assign rJc (.sub (.var rU) (.var rHc)) ;;
    .assign rQH (.add (.var rU) (.var rCurB)) ;;
    .assign rLamAcc (.sub (.sub (.add (.var rLamAcc) (.mul (.const 2) (.var rHc))) (.var rU))
      (.const 4))
  let loopPart2 : DetProg :=
    .assign rUArr (.push (.var rUArr) (.var rU)) ;;
    .assign rBArr (.push (.var rBArr) (.var rQH)) ;;
    .assign rQArr (.push (.var rQArr) (.var rQH)) ;;
    .assign rHcArr (.push (.var rHcArr) (.var rHc)) ;;
    .assign rJcArr (.push (.var rJcArr) (.var rJc)) ;;
    .assign rRArr (.push (.var rRArr) (.shiftL (.const 1) (.var rU))) ;;
    .assign rNArr (.push (.var rNArr) (.shiftL (.const 1) (.var rQH))) ;;
    .assign rSlArr (.push (.var rSlArr)
      (.mul (.add (.mul (.const 8) (.var rTW)) (.const 1))
        (.mul (.mul (.const 2) (.var rTW)) (.var rQH)))) ;;
    .assign rCurB (.var rQH)
  let loopBody : DetProg := loopPart1 ;; loopPart2
  have hBodySpec : ∀ i, i < kk + 1 →
      DetSpec loopBody
        (fun env => Inv i env ∧ env rH = valOfNat i ∧ env rKk1 = valOfNat (kk + 1))
        (fun _ env' => Inv (i + 1) env')
        (fun _ => 2000 * (q + 2) ^ 2) := fun i hi => progSchedule_loopBody_spec base q i hq hi
  have hrH_notin : rH ∉ loopBody.mods := by
    simp only [loopBody, loopPart1, loopPart2, Stmt.mods, Finset.mem_union, Finset.mem_singleton]
    omega
  have hrKk1_notin : rKk1 ∉ loopBody.mods := by
    simp only [loopBody, loopPart1, loopPart2, Stmt.mods, Finset.mem_union, Finset.mem_singleton]
    omega
  have hInv_rH : ∀ i env v, Inv i env → Inv i (envSet env rH v) :=
    fun _ _ _ h => schedInv_envSet h (by omega)
  have hp2 := detSpec_for rH rKk1 (kk + 1) loopBody Inv (2000 * (q + 2) ^ 2)
    (by omega) hrH_notin hrKk1_notin hInv_rH hBodySpec
  have hp3 := progSchedule_phase3_spec dst base q hq
  -- Combine Phases 1, 2, 3
  unfold progSchedule
  refine detSpec_weaken
    (detSpec_step hp1 (fun _ _ _ h _ => h)
      (detSpec_step hp2 (fun _ _ _ h _ => h.1) hp3))
    (fun _ h => h) (fun _ _ _ hp _ => hp) ?_
  intro _ _
  have hkk1s : (kk + 1).size ≤ q + 1 := le_trans (nat_size_mono hkk_le) hq1sz
  have hloop : (kk + 1) * (5 * (kk + 1).size + 17 + (1 + 2000 * (q + 2) ^ 2 + (2 * (kk + 1).size + 10))) ≤
      2010 * (q + 2) ^ 3 := by
    calc (kk + 1) * (5 * (kk + 1).size + 17 + (1 + 2000 * (q + 2) ^ 2 + (2 * (kk + 1).size + 10)))
        ≤ (q + 2) * (2010 * (q + 2) ^ 2) := Nat.mul_le_mul (by omega) (by nlinarith only [hkk1s, hq])
      _ = 2010 * (q + 2) ^ 3 := by ring
  have hq23 : (q + 2) ^ 2 ≤ (q + 2) ^ 3 := Nat.pow_le_pow_right (by omega) (by decide)
  have hq34 : (q + 2) ^ 3 ≤ (q + 2) ^ 4 := Nat.pow_le_pow_right (by omega) (by decide)
  have hq14 : q + 2 ≤ (q + 2) ^ 4 := Nat.le_self_pow (by decide) (q + 2)
  unfold costSchedule
  omega

end ScheduleTables

/-! ## Section 5: Downward scaled cell extraction (`extractScaledCellD`, `progExtractScaledCell`) -/

section ScaledCellExtraction

lemma valOfDyadicMat_finCongr {m n : ℕ} (h : m = n) (M : DyadicMat m) :
    valOfDyadicMat (Matrix.reindex (finCongr h) (finCongr h) M) = valOfDyadicMat M := by
  subst h; rfl

/-- Exact index arithmetic: `i + x * R < R * N` when `i < R` and `x < N`. -/
lemma cellIdx_lt {R N : ℕ} (i : Fin R) (x : Fin N) : i.val + x.val * R < R * N := by
  have hx : x.val + 1 ≤ N := x.isLt
  have h1 : (x.val + 1) * R ≤ N * R := Nat.mul_le_mul_right R hx
  have h2 : i.val < R := i.isLt
  nlinarith

/-- Extract cell `(i, j)` of `M : DyadicMat (R * N)` and scale by `2 ^ sh` exactly. -/
def extractScaledCellD {R N : ℕ} (M : DyadicMat (R * N)) (i j : Fin R) (sh : ℕ) : DyadicMat N :=
  fun x y =>
    let c := M ⟨i.val + x.val * R, cellIdx_lt i x⟩ ⟨j.val + y.val * R, cellIdx_lt j y⟩
    if sh ≤ c.e then ⟨c.re, c.im, c.e - sh⟩
    else ⟨c.re * (2 : ℤ) ^ (sh - c.e), c.im * (2 : ℤ) ^ (sh - c.e), 0⟩

lemma extractScaledCellD_toComplex {R N : ℕ} (M : DyadicMat (R * N)) (i j : Fin R) (sh : ℕ)
    (x y : Fin N) :
    (extractScaledCellD M i j sh x y).toComplex =
      (2 : ℂ) ^ sh * (M ⟨i.val + x.val * R, cellIdx_lt i x⟩
        ⟨j.val + y.val * R, cellIdx_lt j y⟩).toComplex := by
  unfold extractScaledCellD
  dsimp only
  set c := M ⟨i.val + x.val * R, cellIdx_lt i x⟩ ⟨j.val + y.val * R, cellIdx_lt j y⟩
  split_ifs with h
  · unfold DyadicC.toComplex
    have hp : (2 : ℂ) ^ c.e = (2 : ℂ) ^ sh * (2 : ℂ) ^ (c.e - sh) := by
      rw [← pow_add, Nat.add_sub_of_le h]
    have h1 : (2 : ℂ) ^ sh ≠ 0 := pow_ne_zero _ (by norm_num)
    have h2 : (2 : ℂ) ^ (c.e - sh) ≠ 0 := pow_ne_zero _ (by norm_num)
    rw [hp]; field_simp [h1, h2]
  · unfold DyadicC.toComplex
    have hlt : c.e ≤ sh := by omega
    have hp : (2 : ℂ) ^ sh = (2 : ℂ) ^ c.e * (2 : ℂ) ^ (sh - c.e) := by
      rw [← pow_add, Nat.add_sub_of_le hlt]
    have h1 : (2 : ℂ) ^ c.e ≠ 0 := pow_ne_zero _ (by norm_num)
    rw [pow_zero, div_one, hp]
    push_cast
    field_simp [h1]

lemma extractScaledCellD_e_of_le {R N : ℕ} (M : DyadicMat (R * N)) (i j : Fin R) (sh E : ℕ)
    (hE : ∀ r c, (M r c).e = E) (hsh : sh ≤ E) (x y : Fin N) :
    (extractScaledCellD M i j sh x y).e = E - sh := by
  unfold extractScaledCellD
  simp only [hE, hsh, ↓reduceIte]

lemma extractScaledCellD_maxBitLen_le {R N : ℕ} (M : DyadicMat (R * N)) (i j : Fin R) (sh : ℕ) :
    (extractScaledCellD M i j sh).maxBitLen ≤ M.maxBitLen + sh := by
  change Finset.univ.sup (fun p : Fin N × Fin N => (extractScaledCellD M i j sh p.1 p.2).coordBitLen) ≤
    M.maxBitLen + sh
  refine Finset.sup_le fun p _ => ?_
  unfold extractScaledCellD DyadicC.coordBitLen
  dsimp only
  set c := M ⟨i.val + p.1.val * R, cellIdx_lt i p.1⟩ ⟨j.val + p.2.val * R, cellIdx_lt j p.2⟩
  have hcle : c.coordBitLen ≤ M.maxBitLen :=
    Finset.le_sup (f := fun q : Fin (R * N) × Fin (R * N) => (M q.1 q.2).coordBitLen)
      (Finset.mem_univ (⟨i.val + p.1.val * R, cellIdx_lt i p.1⟩,
        ⟨j.val + p.2.val * R, cellIdx_lt j p.2⟩))
  have hre := dyadicC_re_size_le c
  have him := dyadicC_im_size_le c
  have he := dyadicC_e_le c
  split_ifs with h
  · simp only [max_le_iff]; omega
  · have hr' := int_natAbs_mul_two_pow_size_le c.re (sh - c.e)
    have hi' := int_natAbs_mul_two_pow_size_le c.im (sh - c.e)
    simp only [max_le_iff]; omega

/-- Bridge: `extractScaledCellD` of `M` (representing `nd.V * A * nd.Wᴴ`) equals `Round.tgt`
through `matToIx`. -/
theorem extractScaledCellD_tgt {q h : ℕ} (hq : 4095 ≤ q) (hh : h < Depth.kk q + 1)
    (M : DyadicMat (2 ^ Round.bB q (h + 1)))
    (nd : Round.Node (Round.shp q) (Round.cbS q) h) (A : Sec5.Mat (Round.shp q) (h + 1))
    (hM : matToIx hq hh M.toMat = nd.V * A * nd.Wᴴ) (i j : Fin ((Round.shp q).R h)) :
    let hdim : 2 ^ Round.bB q (h + 1) = (Round.shp q).R h * 2 ^ Round.bB q h := by
      rw [← bB_succ hq hh, pow_add]; rfl
    matToIx hq (Nat.le_of_lt hh)
        (extractScaledCellD (Matrix.reindex (finCongr hdim) (finCongr hdim) M)
          i j (Round.jcL q h + 2)).toMat =
      Round.tgt (Round.alS q) nd A (i, j) := by
  intro hdim
  unfold Round.tgt
  rw [← hM, blkOf_matToIx hq hh M.toMat (i, j), ← matToIx_smul]
  congr 1
  ext x y
  simp only [DyadicMat.toMat, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul,
    extractScaledCellD_toComplex, Matrix.reindex_apply, Matrix.submatrix_apply, finCongr_symm,
    finCongr_apply, Fin.val_cast]
  have hal : ((Round.alS q h : ℂ)⁻¹) = (2 : ℂ) ^ (Round.jcL q h + 2) := by
    rw [Round.alS_eq hq h]
    push_cast
    rw [← inv_pow]
    norm_num
  rw [hal]
  rfl

/-- Certified `DetProg` computing `extractScaledCellD M i j sh` into `dst`.
Scratch block: `[base, base + 14)`. -/
def progExtractScaledCell (mReg rReg nReg iReg jReg shReg dst base : ℕ) : DetProg :=
  let rX := base
  let rY := base + 1
  let rRowM := base + 2
  let rRowOut := base + 3
  let rEnt := base + 4
  let rRe := base + 5
  let rIm := base + 6
  let rE := base + 7
  let rD := base + 8
  let rOut := base + 9
  let rRowIdx := base + 10
  let rColIdx := base + 11
  let rNewE := base + 12
  let rCell := base + 13
  let innerLoad : DetProg :=
    .assign rColIdx (.add (.var jReg) (.mul (.var rY) (.var rReg))) ;;
    .assign rEnt (.get (.var rRowM) (.var rColIdx)) ;;
    .assign rRe (.get (.var rEnt) (.const 0)) ;;
    .assign rIm (.get (.var rEnt) (.const 1)) ;;
    .assign rE (.get (.var rEnt) (.const 2))
  let innerShiftPush : DetProg :=
    .ite (.le (.var shReg) (.var rE))
      (.assign rNewE (.sub (.var rE) (.var shReg)))
      (.assign rD (.sub (.var shReg) (.var rE)) ;;
       .assign rRe (.shiftL (.var rRe) (.var rD)) ;;
       .assign rIm (.shiftL (.var rIm) (.var rD)) ;;
       .assign rNewE (.const 0)) ;;
    .assign rCell (eTriple (.var rRe) (.var rIm) (.var rNewE)) ;;
    .assign rRowOut (.push (.var rRowOut) (.var rCell))
  let innerBody : DetProg := innerLoad ;; innerShiftPush
  let outerBody : DetProg :=
    .assign rRowIdx (.add (.var iReg) (.mul (.var rX) (.var rReg))) ;;
    .assign rRowM (.get (.var mReg) (.var rRowIdx)) ;;
    .assign rRowOut .emptyArr ;;
    progFor rY nReg innerBody ;;
    .assign rOut (.push (.var rOut) (.var rRowOut))
  .assign rOut .emptyArr ;;
  progFor rX nReg outerBody ;;
  .assign dst (.var rOut)

lemma progExtractScaledCell_mods (mReg rReg nReg iReg jReg shReg dst base : ℕ) :
    ∀ r ∈ (progExtractScaledCell mReg rReg nReg iReg jReg shReg dst base).mods,
      r = dst ∨ InBlock r base 14 := by
  intro r hr
  revert r hr
  simp only [progExtractScaledCell, progFor_mods, Stmt.mods, Finset.mem_union,
    Finset.mem_singleton, or_imp, forall_and, forall_eq]
  repeat' (apply And.intro)
  all_goals first | exact Or.inl trivial | exact Or.inl rfl | exact Or.inr ⟨by omega, by omega⟩

/-- Polynomial bit-cost bound for `progExtractScaledCell`. -/
def costExtractScaledCell (R N b sh : ℕ) : ℕ :=
  600 * (N + 1) ^ 2 * (R * N + 1) * (b + sh + R + N + 10) +
  200 * (N + 1) * (R * N + 1) ^ 2 * (b + 10)

private lemma row_bitLen_poly_le (x y : ℕ) :
    1 + x * (3 * y + 8) ≤ 3 * (x + 1) * (y + 10) := by nlinarith

private lemma mat_bitLen_poly_le (x y : ℕ) :
    1 + x * (2 + x * (3 * y + 8)) ≤ 3 * (x + 1) ^ 2 * (y + 10) := by
  have h1 : 2 + x * (3 * y + 8) ≤ 3 * (x + 1) * (y + 10) := by nlinarith
  have h2 : x * (2 + x * (3 * y + 8)) ≤ x * (3 * (x + 1) * (y + 10)) :=
    Nat.mul_le_mul_left x h1
  nlinarith only [h2]

private lemma push_partialRow_cost_le (N S a b : ℕ) (hS : 1 ≤ S)
    (ha : a ≤ 1 + 4 * N * S) (hb : b ≤ 4 * S) :
    a + b + a + b ≤ 10 * (N + 1) * S := by
  have h1 : 10 * (N + 1) * S = 10 * (N * S) + 10 * S := by ring
  have h2 : 4 * N * S = 4 * (N * S) := by ring
  omega

private lemma innerShiftPush_total_cost_le (R N b sh : ℕ) (hR : 1 ≤ R) :
    1 + 20 * (b + sh + 10) + (1 + 15 * (b + sh + 4) + 10 * (N + 1) * (b + sh + 10)) ≤
      90 * (R * N + 1) * (b + sh + R + N + 10) := by
  have hNR : N + 1 ≤ R * N + 1 := by
    have := Nat.le_mul_of_pos_left N hR; omega
  set U := (R * N + 1) * (b + sh + R + N + 10)
  have h3 : 10 * (N + 1) * (b + sh + 10) ≤ 10 * U := by
    have hm := Nat.mul_le_mul (Nat.mul_le_mul_left 10 hNR) (by omega : b + sh + 10 ≤ b + sh + R + N + 10)
    have h10 : 10 * (R * N + 1) * (b + sh + R + N + 10) = 10 * U := by dsimp only [U]; ring
    omega
  have h4 : b + sh + R + N + 10 ≤ U := Nat.le_mul_of_pos_left _ (by omega)
  have h90 : 90 * (R * N + 1) * (b + sh + R + N + 10) = 90 * U := by dsimp only [U]; ring
  omega

private lemma outer_getRow_cost_le (R N b v r : ℕ)
    (hv : v ≤ 3 * (R * N + 1) ^ 2 * (b + 10)) (hr : r ≤ R + N) :
    v + (r + 2) + v + (r + 2) ≤ 10 * (R * N + 1) ^ 2 * (b + 10) + 4 * (R + N + 4) := by
  have h10 : 10 * (R * N + 1) ^ 2 * (b + 10) = 10 * ((R * N + 1) ^ 2 * (b + 10)) := by ring
  have h3 : 3 * (R * N + 1) ^ 2 * (b + 10) = 3 * ((R * N + 1) ^ 2 * (b + 10)) := by ring
  omega

private lemma outer_pushRow_cost_le (N b sh po ro : ℕ) (hN : 1 ≤ N)
    (hpo : po ≤ 3 * (N + 1) ^ 2 * (b + sh + 10)) (hro : ro ≤ 3 * (N + 1) * (b + sh + 10)) :
    po + ro + po + ro ≤ 10 * (N + 1) ^ 2 * (b + sh + 10) := by
  set X := (N + 1) ^ 2 * (b + sh + 10)
  have h2N : 2 * (N + 1) ≤ (N + 1) ^ 2 := by nlinarith only [hN]
  have h2ro : 2 * (3 * (N + 1) * (b + sh + 10)) ≤ 3 * X := by
    calc 2 * (3 * (N + 1) * (b + sh + 10))
        = 3 * ((2 * (N + 1)) * (b + sh + 10)) := by ring
      _ ≤ 3 * ((N + 1) ^ 2 * (b + sh + 10)) :=
          Nat.mul_le_mul_left 3 (Nat.mul_le_mul_right _ h2N)
      _ = 3 * X := rfl
  have h3X : 3 * (N + 1) ^ 2 * (b + sh + 10) = 3 * X := by dsimp only [X]; ring
  have h10X : 10 * (N + 1) ^ 2 * (b + sh + 10) = 10 * X := by dsimp only [X]; ring
  omega

private lemma outer_total_cost_le (R N b sh ns : ℕ) (hR : 1 ≤ R) (hN : 1 ≤ N) (hns : ns ≤ N) :
    1 + 10 * (R + N + 2) ^ 2 +
      (1 + (10 * (R * N + 1) ^ 2 * (b + 10) + 4 * (R + N + 4)) +
        (1 + 2 +
          (1 + (1 + 2 + (N * (5 * ns + 17 + (1 + 200 * (R * N + 1) * (b + sh + R + N + 10) +
            (2 * ns + 10))) + (5 * ns + 17))) +
            10 * (N + 1) ^ 2 * (b + sh + 10)))) ≤
      400 * (N + 1) * (R * N + 1) * (b + sh + R + N + 10) + 100 * (R * N + 1) ^ 2 * (b + 10) := by
  have hRN_ge : R + N ≤ R * N + 1 := by nlinarith only [hR, hN]
  have hN_le_RN : N + 1 ≤ R * N + 1 := by
    have := Nat.le_mul_of_pos_left N hR; omega
  set P := (N + 1) * (R * N + 1) * (b + sh + R + N + 10)
  set Q := (R * N + 1) ^ 2 * (b + 10)
  have hRN_b_le_P : (R * N + 1) * (b + sh + R + N + 10) ≤ P := by
    calc (R * N + 1) * (b + sh + R + N + 10)
        = 1 * (R * N + 1) * (b + sh + R + N + 10) := by ring
      _ ≤ (N + 1) * (R * N + 1) * (b + sh + R + N + 10) :=
          Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by omega))
  have hsq1 : 10 * (R + N + 2) ^ 2 ≤ 30 * P := by
    have ha : R + N + 2 ≤ 3 * (R * N + 1) := by omega
    have hb : R + N + 2 ≤ b + sh + R + N + 10 := by omega
    have hm := Nat.mul_le_mul ha hb
    have heq : (R + N + 2) ^ 2 = (R + N + 2) * (R + N + 2) := sq _
    have hm3 : (3 * (R * N + 1)) * (b + sh + R + N + 10) =
        3 * ((R * N + 1) * (b + sh + R + N + 10)) := by ring
    omega
  have hlin1 : 4 * (R + N + 4) ≤ 16 * P := by
    have h1 : R + N + 4 ≤ b + sh + R + N + 10 := by omega
    have h2 : b + sh + R + N + 10 ≤ (R * N + 1) * (b + sh + R + N + 10) :=
      Nat.le_mul_of_pos_left _ (by omega)
    omega
  have hN2_le_P : (N + 1) ^ 2 * (b + sh + 10) ≤ P := by
    have h1 : (N + 1) ^ 2 = (N + 1) * (N + 1) := sq _
    rw [h1]
    exact Nat.mul_le_mul (Nat.mul_le_mul_left (N + 1) hN_le_RN) (by omega)
  have hstep_le : 5 * ns + 17 + (1 + 200 * (R * N + 1) * (b + sh + R + N + 10) + (2 * ns + 10)) ≤
      220 * (R * N + 1) * (b + sh + R + N + 10) := by
    set G := (R * N + 1) * (b + sh + R + N + 10)
    have h1 : 7 * ns + 28 ≤ 20 * (b + sh + R + N + 10) := by omega
    have h2 : b + sh + R + N + 10 ≤ G := Nat.le_mul_of_pos_left _ (by omega)
    have h200 : 200 * (R * N + 1) * (b + sh + R + N + 10) = 200 * G := by dsimp only [G]; ring
    have h220 : 220 * (R * N + 1) * (b + sh + R + N + 10) = 220 * G := by dsimp only [G]; ring
    omega
  have hloop_le : N * (5 * ns + 17 + (1 + 200 * (R * N + 1) * (b + sh + R + N + 10) +
      (2 * ns + 10))) ≤ 220 * P := by
    calc N * (5 * ns + 17 + (1 + 200 * (R * N + 1) * (b + sh + R + N + 10) + (2 * ns + 10)))
        ≤ (N + 1) * (220 * (R * N + 1) * (b + sh + R + N + 10)) :=
          Nat.mul_le_mul (by omega) hstep_le
      _ = 220 * P := by dsimp only [P]; ring
  have htail_le : 5 * ns + 17 ≤ 10 * P := by
    have h1 : 5 * ns + 17 ≤ 10 * (b + sh + R + N + 10) := by omega
    have h2 : b + sh + R + N + 10 ≤ (R * N + 1) * (b + sh + R + N + 10) :=
      Nat.le_mul_of_pos_left _ (by omega)
    omega
  have hP1 : 1 ≤ P := Nat.one_le_of_lt (Nat.mul_pos (Nat.mul_pos (by omega) (by omega)) (by omega))
  have hQ1 : 10 * (R * N + 1) ^ 2 * (b + 10) = 10 * Q := by dsimp only [Q]; ring
  have hQ100 : 100 * (R * N + 1) ^ 2 * (b + 10) = 100 * Q := by dsimp only [Q]; ring
  have hP400 : 400 * (N + 1) * (R * N + 1) * (b + sh + R + N + 10) = 400 * P := by
    dsimp only [P]; ring
  have h10N2 : 10 * (N + 1) ^ 2 * (b + sh + 10) = 10 * ((N + 1) ^ 2 * (b + sh + 10)) := by ring
  omega

private lemma inner_total_cost_le (R N b sh : ℕ) :
    1 + 100 * (R * N + 1) * (b + sh + R + N + 10) + 90 * (R * N + 1) * (b + sh + R + N + 10) ≤
      200 * (R * N + 1) * (b + sh + R + N + 10) := by
  set U := (R * N + 1) * (b + sh + R + N + 10)
  have hpos : 1 ≤ U := Nat.one_le_of_lt (Nat.mul_pos (by omega) (by omega))
  have h100 : 100 * (R * N + 1) * (b + sh + R + N + 10) = 100 * U := by dsimp only [U]; ring
  have h90 : 90 * (R * N + 1) * (b + sh + R + N + 10) = 90 * U := by dsimp only [U]; ring
  have h200 : 200 * (R * N + 1) * (b + sh + R + N + 10) = 200 * U := by dsimp only [U]; ring
  omega

private lemma bitLen_extractScaledCellD_entry_le {R N : ℕ} (M : DyadicMat (R * N))
    (i j : Fin R) (sh : ℕ) (x y : Fin N) :
    (valOfDyadicC (extractScaledCellD M i j sh x y)).bitLen ≤ 3 * (M.maxBitLen + sh) + 7 := by
  have h1 := bitLen_valOfDyadicC_le (extractScaledCellD M i j sh x y)
  have h2 : (extractScaledCellD M i j sh x y).coordBitLen ≤ (extractScaledCellD M i j sh).maxBitLen :=
    Finset.le_sup (f := fun p : Fin N × Fin N => (extractScaledCellD M i j sh p.1 p.2).coordBitLen)
      (Finset.mem_univ (x, y))
  have h3 := extractScaledCellD_maxBitLen_le M i j sh
  omega

private lemma progExtractScaledCell_shift_spec (shReg rRe rIm rE rD rNewE : ℕ)
    (sh b : ℕ) (ent : DyadicC) (hb : ent.coordBitLen ≤ b)
    (P : (ℕ → Val) → Prop)
    (hP_set : ∀ e r v, (r = rD ∨ r = rRe ∨ r = rIm ∨ r = rNewE) → P e → P (envSet e r v))
    (hP_sh : ∀ e, P e → e shReg = valOfNat sh)
    (hre_ne : rRe ≠ rD ∧ rRe ≠ rIm ∧ rRe ≠ rNewE)
    (him_ne : rIm ≠ rD ∧ rIm ≠ rNewE)
    (hd_ne : rD ≠ rNewE) :
    let cell : DyadicC :=
      if sh ≤ ent.e then ⟨ent.re, ent.im, ent.e - sh⟩
      else ⟨ent.re * (2 : ℤ) ^ (sh - ent.e), ent.im * (2 : ℤ) ^ (sh - ent.e), 0⟩
    DetSpec
      (.ite (.le (.var shReg) (.var rE))
        (.assign rNewE (.sub (.var rE) (.var shReg)))
        (.assign rD (.sub (.var shReg) (.var rE)) ;;
         .assign rRe (.shiftL (.var rRe) (.var rD)) ;;
         .assign rIm (.shiftL (.var rIm) (.var rD)) ;;
         .assign rNewE (.const 0)))
      (fun e => P e ∧ e rRe = valOfInt ent.re ∧ e rIm = valOfInt ent.im ∧ e rE = valOfNat ent.e)
      (fun _ e' => P e' ∧ e' rRe = valOfInt cell.re ∧ e' rIm = valOfInt cell.im ∧
        e' rNewE = valOfNat cell.e)
      (fun _ => 20 * (b + sh + 10)) := by
  intro cell
  have hshs : sh.size ≤ sh := nat_size_le_self sh
  have hent_re : ent.re.natAbs.size + 1 ≤ b := le_trans (dyadicC_re_size_le ent) hb
  have hent_im : ent.im.natAbs.size + 1 ≤ b := le_trans (dyadicC_im_size_le ent) hb
  have hent_e : ent.e + 1 ≤ b := le_trans (dyadicC_e_le ent) hb
  have hent_es : ent.e.size + 1 ≤ b := le_trans (dyadicC_e_size_le ent) hb
  apply detSpec_weaken_const
  · apply detSpec_ite_const (Bg := 4 * (b + sh + 4))
    · intro e ⟨hP, _, _, hE⟩
      rw [(evalExpr_le_nat e (.var shReg) (.var rE) sh ent.e (hP_sh e hP) hE).2]
      simp only [evalExpr, hP_sh e hP, hE, bitLen_valOfNat]; omega
    · refine detSpec_last_assign (B := 4 * (b + sh + 4)) ?_
      intro e ⟨⟨hP, hRe, hIm, hE⟩, hcond⟩
      have hle : sh ≤ ent.e := by
        rw [(evalExpr_le_nat e (.var shReg) (.var rE) sh ent.e (hP_sh e hP) hE).1] at hcond
        split_ifs at hcond with h
        · exact h
        · simp at hcond
      obtain ⟨hv, hc⟩ := evalExpr_sub_nat e (.var rE) (.var shReg) ent.e sh hle hE (hP_sh e hP)
      have hcell_eq : cell = ⟨ent.re, ent.im, ent.e - sh⟩ := by simp [cell, hle]
      refine ⟨⟨hP_set e rNewE _ (Or.inr (Or.inr (Or.inr rfl))) hP,
        by rw [envSet_ne _ hre_ne.2.2, hRe, hcell_eq],
        by rw [envSet_ne _ him_ne.2, hIm, hcell_eq],
        by rw [envSet_self, hv, hcell_eq]⟩, ?_⟩
      rw [hc]; simp only [evalExpr, hE, hP_sh e hP, bitLen_valOfNat]; omega
    · apply detSpec_step_assign (B₁ := 4 * (b + sh + 4))
        (Mid := fun e => P e ∧ e rRe = valOfInt ent.re ∧ e rIm = valOfInt ent.im ∧
          ¬ sh ≤ ent.e ∧ e rD = valOfNat (sh - ent.e))
      · intro e ⟨⟨hP, hRe, hIm, hE⟩, hcond⟩
        have hnot : ¬ sh ≤ ent.e := by
          rw [(evalExpr_le_nat e (.var shReg) (.var rE) sh ent.e (hP_sh e hP) hE).1] at hcond
          split_ifs at hcond with h
          · simp at hcond
          · exact h
        obtain ⟨hv, hc⟩ := evalExpr_sub_nat e (.var shReg) (.var rE) sh ent.e
          (by omega) (hP_sh e hP) hE
        refine ⟨⟨hP_set e rD _ (Or.inl rfl) hP,
          by rw [envSet_ne _ hre_ne.1, hRe],
          by rw [envSet_ne _ him_ne.1, hIm], hnot, by rw [envSet_self, hv]⟩, ?_⟩
        rw [hc]; simp only [evalExpr, hE, hP_sh e hP, bitLen_valOfNat]; omega
      apply detSpec_step_assign (B₁ := 4 * (b + sh + 4))
        (Mid := fun e => P e ∧ e rRe = valOfInt (ent.re * (2 : ℤ) ^ (sh - ent.e)) ∧
          e rIm = valOfInt ent.im ∧ ¬ sh ≤ ent.e ∧ e rD = valOfNat (sh - ent.e))
      · intro e ⟨hP, hRe, hIm, hnot, hD⟩
        obtain ⟨hv, hc⟩ := evalExpr_shiftL_int e (.var rRe) (.var rD) ent.re (sh - ent.e) hRe hD
        refine ⟨⟨hP_set e rRe _ (Or.inr (Or.inl rfl)) hP,
          by rw [envSet_self, hv],
          by rw [envSet_ne _ hre_ne.2.1.symm, hIm], hnot,
          by rw [envSet_ne _ hre_ne.1.symm, hD]⟩, ?_⟩
        have hds : (sh - ent.e).size ≤ sh := le_trans (nat_size_mono (Nat.sub_le _ _)) hshs
        rw [hc]; simp only [evalExpr, hRe, hD, bitLen_valOfInt, bitLen_valOfNat]; omega
      apply detSpec_step_assign (B₁ := 4 * (b + sh + 4))
        (Mid := fun e => P e ∧ e rRe = valOfInt (ent.re * (2 : ℤ) ^ (sh - ent.e)) ∧
          e rIm = valOfInt (ent.im * (2 : ℤ) ^ (sh - ent.e)) ∧ ¬ sh ≤ ent.e)
      · intro e ⟨hP, hRe, hIm, hnot, hD⟩
        obtain ⟨hv, hc⟩ := evalExpr_shiftL_int e (.var rIm) (.var rD) ent.im (sh - ent.e) hIm hD
        refine ⟨⟨hP_set e rIm _ (Or.inr (Or.inr (Or.inl rfl))) hP,
          by rw [envSet_ne _ hre_ne.2.1, hRe], by rw [envSet_self, hv], hnot⟩, ?_⟩
        have hds : (sh - ent.e).size ≤ sh := le_trans (nat_size_mono (Nat.sub_le _ _)) hshs
        rw [hc]; simp only [evalExpr, hIm, hD, bitLen_valOfInt, bitLen_valOfNat]; omega
      refine detSpec_last_assign (B := 2) ?_
      intro e ⟨hP, hRe, hIm, hnot⟩
      have hcell_eq : cell = ⟨ent.re * (2 : ℤ) ^ (sh - ent.e),
          ent.im * (2 : ℤ) ^ (sh - ent.e), 0⟩ := by simp [cell, hnot]
      refine ⟨⟨hP_set e rNewE _ (Or.inr (Or.inr (Or.inr rfl))) hP,
        by rw [envSet_ne _ hre_ne.2.2, hRe, hcell_eq],
        by rw [envSet_ne _ him_ne.2, hIm, hcell_eq],
        by rw [envSet_self, hcell_eq]; rfl⟩, by simp [evalExpr]⟩
  · rw [Nat.max_def]; split_ifs <;> omega

private lemma progExtractScaledCell_innerLoad_spec (mReg rReg nReg iReg jReg shReg base R N : ℕ)
    (M : DyadicMat (R * N)) (i j : Fin R) (sh x y : ℕ) (hx : x < N) (hy : y < N)
    (hm_out : OutBlock mReg base 14) (hr_out : OutBlock rReg base 14)
    (hn_out : OutBlock nReg base 14) (hi_out : OutBlock iReg base 14)
    (hj_out : OutBlock jReg base 14) (hsh_out : OutBlock shReg base 14) :
    let rY := base + 1; let rRowM := base + 2; let rRowOut := base + 3
    let rEnt := base + 4; let rRe := base + 5; let rIm := base + 6; let rE := base + 7
    let rOut := base + 9; let rColIdx := base + 11
    let b := M.maxBitLen
    let C := extractScaledCellD M i j sh
    let Fix : (ℕ → Val) → Prop := fun env =>
      env mReg = valOfDyadicMat M ∧ env rReg = valOfNat R ∧ env nReg = valOfNat N ∧
      env iReg = valOfNat i.val ∧ env jReg = valOfNat j.val ∧ env shReg = valOfNat sh
    let fx : Fin N := ⟨x, hx⟩
    let fy : Fin N := ⟨y, hy⟩
    let rIdx : Fin (R * N) := ⟨i.val + x * R, cellIdx_lt i fx⟩
    let cIdx : Fin (R * N) := ⟨j.val + y * R, cellIdx_lt j fy⟩
    let ent := M rIdx cIdx
    let fRows : Fin N → Val := fun r => valOfFinVec valOfDyadicC (C r)
    let fCols : Fin N → Val := fun c => valOfDyadicC (C fx c)
    let innerLoad : DetProg :=
      .assign rColIdx (.add (.var jReg) (.mul (.var rY) (.var rReg))) ;;
      .assign rEnt (.get (.var rRowM) (.var rColIdx)) ;;
      .assign rRe (.get (.var rEnt) (.const 0)) ;;
      .assign rIm (.get (.var rEnt) (.const 1)) ;;
      .assign rE (.get (.var rEnt) (.const 2))
    DetSpec innerLoad
      (fun env => (Fix env ∧ env rOut = partialRow fRows x (le_of_lt hx) ∧
          env rRowM = valOfFinVec valOfDyadicC (M rIdx) ∧
          env rRowOut = partialRow fCols y (le_of_lt hy)) ∧
        env rY = valOfNat y ∧ env nReg = valOfNat N)
      (fun _ env' => Fix env' ∧ env' rOut = partialRow fRows x (le_of_lt hx) ∧
        env' rRowM = valOfFinVec valOfDyadicC (M rIdx) ∧
        env' rRowOut = partialRow fCols y (le_of_lt hy) ∧
        env' rRe = valOfInt ent.re ∧ env' rIm = valOfInt ent.im ∧ env' rE = valOfNat ent.e)
      (fun _ => 100 * (R * N + 1) * (b + sh + R + N + 10)) := by
  intro rY rRowM rRowOut rEnt rRe rIm rE rOut rColIdx b C Fix fx fy rIdx cIdx ent fRows fCols innerLoad
  have hrowM_bl : (valOfFinVec valOfDyadicC (M rIdx)).bitLen ≤ 1 + (R * N) * (3 * b + 8) := by
    have h := bitLen_valOfFinVec_le (fun c => by
      have h1 := bitLen_valOfDyadicC_le (M rIdx c)
      have h2 : (M rIdx c).coordBitLen ≤ b :=
        Finset.le_sup (f := fun p : Fin (R * N) × Fin (R * N) => (M p.1 p.2).coordBitLen)
          (Finset.mem_univ (rIdx, c))
      exact le_trans h1 (by omega : 3 * (M rIdx c).coordBitLen + 7 ≤ 3 * b + 7))
    rwa [show 1 + (3 * b + 7) = 3 * b + 8 by omega] at h
  have hRs : R.size ≤ R := nat_size_le_self R
  have hNs : N.size ≤ N := nat_size_le_self N
  have hjs : j.val.size ≤ R := le_trans (nat_size_mono (le_of_lt j.isLt)) hRs
  have hRN_sz : ∀ k, k < R * N → k.size ≤ R + N := fun k hk =>
    le_trans (nat_size_mono (le_of_lt hk)) (le_trans (nat_size_mul_le R N) (by omega))
  have hne : ∀ (reg : ℕ), OutBlock reg base 14 → ∀ off < 14, reg ≠ base + off :=
    fun reg hout off hoff => outBlock_ne_inBlock hout ⟨by omega, by omega⟩
  have hFix_set : ∀ env off, off < 14 → ∀ v, Fix env → Fix (envSet env (base + off) v) := by
    intro env off hoff v ⟨h1, h2, h3, h4, h5, h6⟩
    exact ⟨by simp [envSet_ne _ (hne mReg hm_out off hoff), h1],
      by simp [envSet_ne _ (hne rReg hr_out off hoff), h2],
      by simp [envSet_ne _ (hne nReg hn_out off hoff), h3],
      by simp [envSet_ne _ (hne iReg hi_out off hoff), h4],
      by simp [envSet_ne _ (hne jReg hj_out off hoff), h5],
      by simp [envSet_ne _ (hne shReg hsh_out off hoff), h6]⟩
  have hent_b : ent.coordBitLen ≤ b :=
    Finset.le_sup (f := fun p : Fin (R * N) × Fin (R * N) => (M p.1 p.2).coordBitLen)
      (Finset.mem_univ (rIdx, cIdx))
  have hent_bl : (valOfDyadicC ent).bitLen ≤ 3 * b + 7 := by
    have := bitLen_valOfDyadicC_le ent; omega
  apply detSpec_weaken_const
  · apply detSpec_step_assign (B₁ := 10 * (R + N + 2) ^ 2)
      (Mid := fun e => Fix e ∧ e rOut = partialRow fRows x (le_of_lt hx) ∧
        e rRowM = valOfFinVec valOfDyadicC (M rIdx) ∧
        e rRowOut = partialRow fCols y (le_of_lt hy) ∧
        e rColIdx = valOfNat cIdx.val)
    · intro e ⟨⟨hF, hOut, hRM, hRO⟩, hY, _⟩
      have hval : (evalExpr e (.add (.var jReg) (.mul (.var rY) (.var rReg)))).1 =
          valOfNat cIdx.val := by
        simp [evalExpr, hF.2.2.2.2.1, hY, hF.2.1, valOfNat, cIdx]
      refine ⟨⟨hFix_set e 11 (by omega) _ hF,
        by simp [envSet_ne _ (by omega : rOut ≠ rColIdx), hOut],
        by simp [envSet_ne _ (by omega : rRowM ≠ rColIdx), hRM],
        by simp [envSet_ne _ (by omega : rRowOut ≠ rColIdx), hRO],
        by simp [hval]⟩, ?_⟩
      have hys : y.size ≤ N := le_trans (nat_size_mono (le_of_lt hy)) hNs
      have hyRs : (y * R).size ≤ N + R := by have := nat_size_mul_le y R; omega
      simp only [evalExpr, hF.2.2.2.2.1, hY, hF.2.1, valOfNat, Val.bitLen_int,
        Int.natAbs_natCast, int_natAbs_natCast_mul]
      nlinarith only [hjs, hys, hRs, hyRs]
    apply detSpec_step_assign (B₁ := 10 * (R * N + 1) * (b + 10) + 4 * (R + N + 4))
      (Mid := fun e => Fix e ∧ e rOut = partialRow fRows x (le_of_lt hx) ∧
        e rRowM = valOfFinVec valOfDyadicC (M rIdx) ∧
        e rRowOut = partialRow fCols y (le_of_lt hy) ∧
        e rEnt = valOfDyadicC ent)
    · intro e ⟨hF, hOut, hRM, hRO, hCI⟩
      obtain ⟨hv, hc⟩ := evalExpr_get_valOfFinVec valOfDyadicC (M rIdx) e
        (.var rRowM) (.var rColIdx) cIdx.isLt hRM hCI
      refine ⟨⟨hFix_set e 4 (by omega) _ hF,
        by simp [envSet_ne _ (by omega : rOut ≠ rEnt), hOut],
        by simp [envSet_ne _ (by omega : rRowM ≠ rEnt), hRM],
        by simp [envSet_ne _ (by omega : rRowOut ≠ rEnt), hRO],
        by simp [hv, ent]⟩, ?_⟩
      rw [hc]
      have hcs : cIdx.val.size ≤ R + N := hRN_sz _ cIdx.isLt
      simp only [evalExpr, hRM, hCI, bitLen_valOfNat]
      nlinarith only [hrowM_bl, hcs]
    apply detSpec_step_assign (B₁ := 6 * b + 20)
      (Mid := fun e => Fix e ∧ e rOut = partialRow fRows x (le_of_lt hx) ∧
        e rRowM = valOfFinVec valOfDyadicC (M rIdx) ∧
        e rRowOut = partialRow fCols y (le_of_lt hy) ∧
        e rEnt = valOfDyadicC ent ∧ e rRe = valOfInt ent.re)
    · intro e ⟨hF, hOut, hRM, hRO, hEnt⟩
      obtain ⟨hv, hc⟩ := evalExpr_get_valOfDyadicC_0 e (.var rEnt) ent hEnt
      refine ⟨⟨hFix_set e 5 (by omega) _ hF,
        by simp [envSet_ne _ (by omega : rOut ≠ rRe), hOut],
        by simp [envSet_ne _ (by omega : rRowM ≠ rRe), hRM],
        by simp [envSet_ne _ (by omega : rRowOut ≠ rRe), hRO],
        by simp [envSet_ne _ (by omega : rEnt ≠ rRe), hEnt], by simp [hv]⟩, ?_⟩
      rw [hc]; simp only [evalExpr, hEnt]; omega
    apply detSpec_step_assign (B₁ := 6 * b + 22)
      (Mid := fun e => Fix e ∧ e rOut = partialRow fRows x (le_of_lt hx) ∧
        e rRowM = valOfFinVec valOfDyadicC (M rIdx) ∧
        e rRowOut = partialRow fCols y (le_of_lt hy) ∧
        e rEnt = valOfDyadicC ent ∧ e rRe = valOfInt ent.re ∧ e rIm = valOfInt ent.im)
    · intro e ⟨hF, hOut, hRM, hRO, hEnt, hRe⟩
      obtain ⟨hv, hc⟩ := evalExpr_get_valOfDyadicC_1 e (.var rEnt) ent hEnt
      refine ⟨⟨hFix_set e 6 (by omega) _ hF,
        by simp [envSet_ne _ (by omega : rOut ≠ rIm), hOut],
        by simp [envSet_ne _ (by omega : rRowM ≠ rIm), hRM],
        by simp [envSet_ne _ (by omega : rRowOut ≠ rIm), hRO],
        by simp [envSet_ne _ (by omega : rEnt ≠ rIm), hEnt],
        by simp [envSet_ne _ (by omega : rRe ≠ rIm), hRe], by simp [hv]⟩, ?_⟩
      rw [hc]; simp only [evalExpr, hEnt]; omega
    refine detSpec_last_assign (B := 6 * b + 24) ?_
    intro e ⟨hF, hOut, hRM, hRO, hEnt, hRe, hIm⟩
    obtain ⟨hv, hc⟩ := evalExpr_get_valOfDyadicC_2 e (.var rEnt) ent hEnt
    refine ⟨⟨hFix_set e 7 (by omega) _ hF,
      by simp [envSet_ne _ (by omega : rOut ≠ rE), hOut],
      by simp [envSet_ne _ (by omega : rRowM ≠ rE), hRM],
      by simp [envSet_ne _ (by omega : rRowOut ≠ rE), hRO],
      by simp [envSet_ne _ (by omega : rRe ≠ rE), hRe],
      by simp [envSet_ne _ (by omega : rIm ≠ rE), hIm], by simp [hv]⟩, ?_⟩
    rw [hc]; simp only [evalExpr, hEnt]; omega
  · have hR1 : 1 ≤ R := (Fin.pos i)
    have hN1 : 1 ≤ N := by omega
    have hRN_ge : R + N ≤ R * N + 1 := by nlinarith only [hR1, hN1]
    set U := (R * N + 1) * (b + sh + R + N + 10)
    have hsq : 10 * (R + N + 2) ^ 2 ≤ 30 * U := by
      have ha : R + N + 2 ≤ 3 * (R * N + 1) := by omega
      have hb : R + N + 2 ≤ b + sh + R + N + 10 := by omega
      have h3 : (R + N + 2) * (R + N + 2) ≤ (3 * (R * N + 1)) * (b + sh + R + N + 10) :=
        Nat.mul_le_mul ha hb
      have hsqeq : (R + N + 2) ^ 2 = (R + N + 2) * (R + N + 2) := sq _
      have hmul3 : 10 * ((3 * (R * N + 1)) * (b + sh + R + N + 10)) = 30 * U := by
        dsimp only [U]; ring
      omega
    have h2 : 10 * (R * N + 1) * (b + 10) ≤ 10 * U := by
      have h2a := Nat.mul_le_mul_left (10 * (R * N + 1)) (by omega : b + 10 ≤ b + sh + R + N + 10)
      have h2b : 10 * (R * N + 1) * (b + sh + R + N + 10) = 10 * U := by dsimp only [U]; ring
      omega
    have h4 : b + sh + R + N + 10 ≤ U := Nat.le_mul_of_pos_left _ (by omega)
    have h100 : 100 * (R * N + 1) * (b + sh + R + N + 10) = 100 * U := by dsimp only [U]; ring
    omega

private lemma progExtractScaledCell_innerShiftPush_spec (shReg base R N b : ℕ)
    (hR1 : 1 ≤ R) (sh y : ℕ) (hy : y < N) (ent cell : DyadicC)
    (hent_b : ent.coordBitLen ≤ b) (hcell_b : cell.coordBitLen ≤ b + sh)
    (hcell_eq : (if sh ≤ ent.e then ⟨ent.re, ent.im, ent.e - sh⟩
      else ⟨ent.re * (2 : ℤ) ^ (sh - ent.e), ent.im * (2 : ℤ) ^ (sh - ent.e), 0⟩ : DyadicC) = cell)
    (fCols : Fin N → Val) (hfCols_y : fCols ⟨y, hy⟩ = valOfDyadicC cell)
    (hfCols_bl : ∀ c : Fin N, (fCols c).bitLen ≤ 3 * (b + sh) + 7)
    (P : (ℕ → Val) → Prop)
    (hP_sh : ∀ e, P e → e shReg = valOfNat sh)
    (hP_set : ∀ e off, (off = 3 ∨ off = 5 ∨ off = 6 ∨ off = 8 ∨ off = 12 ∨ off = 13) →
      ∀ v, P e → P (envSet e (base + off) v)) :
    let rRowOut := base + 3
    let rRe := base + 5; let rIm := base + 6; let rE := base + 7
    let rD := base + 8; let rNewE := base + 12; let rCell := base + 13
    let innerShiftPush : DetProg :=
      .ite (.le (.var shReg) (.var rE))
        (.assign rNewE (.sub (.var rE) (.var shReg)))
        (.assign rD (.sub (.var shReg) (.var rE)) ;;
         .assign rRe (.shiftL (.var rRe) (.var rD)) ;;
         .assign rIm (.shiftL (.var rIm) (.var rD)) ;;
         .assign rNewE (.const 0)) ;;
      .assign rCell (eTriple (.var rRe) (.var rIm) (.var rNewE)) ;;
      .assign rRowOut (.push (.var rRowOut) (.var rCell))
    DetSpec innerShiftPush
      (fun env => P env ∧ env rRowOut = partialRow fCols y (le_of_lt hy) ∧
        env rRe = valOfInt ent.re ∧ env rIm = valOfInt ent.im ∧ env rE = valOfNat ent.e)
      (fun _ env' => P env' ∧ env' rRowOut = partialRow fCols (y + 1) hy)
      (fun _ => 90 * (R * N + 1) * (b + sh + R + N + 10)) := by
  intro rRowOut rRe rIm rE rD rNewE rCell innerShiftPush
  have hcell_re : cell.re.natAbs.size + 1 ≤ b + sh := le_trans (dyadicC_re_size_le cell) hcell_b
  have hcell_im : cell.im.natAbs.size + 1 ≤ b + sh := le_trans (dyadicC_im_size_le cell) hcell_b
  have hcell_es : cell.e.size + 1 ≤ b + sh := le_trans (dyadicC_e_size_le cell) hcell_b
  let Pmid : (ℕ → Val) → Prop := fun e => P e ∧ e rRowOut = partialRow fCols y (le_of_lt hy)
  have hIteSh := progExtractScaledCell_shift_spec shReg rRe rIm rE rD rNewE sh b ent hent_b Pmid
    (fun e r v hr ⟨hP, hRO⟩ => by
      rcases hr with rfl | rfl | rfl | rfl
      · exact ⟨hP_set e 8 (by omega) v hP, by rw [envSet_ne _ (by omega : rRowOut ≠ rD), hRO]⟩
      · exact ⟨hP_set e 5 (by omega) v hP, by rw [envSet_ne _ (by omega : rRowOut ≠ rRe), hRO]⟩
      · exact ⟨hP_set e 6 (by omega) v hP, by rw [envSet_ne _ (by omega : rRowOut ≠ rIm), hRO]⟩
      · exact ⟨hP_set e 12 (by omega) v hP, by rw [envSet_ne _ (by omega : rRowOut ≠ rNewE), hRO]⟩)
    (fun e hP => hP_sh e hP.1)
    ⟨by omega, by omega, by omega⟩ ⟨by omega, by omega⟩ (by omega)
  have hIteSh' : DetSpec
      (.ite (.le (.var shReg) (.var rE))
        (.assign rNewE (.sub (.var rE) (.var shReg)))
        (.assign rD (.sub (.var shReg) (.var rE)) ;;
         .assign rRe (.shiftL (.var rRe) (.var rD)) ;;
         .assign rIm (.shiftL (.var rIm) (.var rD)) ;;
         .assign rNewE (.const 0)))
      (fun e => P e ∧ e rRowOut = partialRow fCols y (le_of_lt hy) ∧
        e rRe = valOfInt ent.re ∧ e rIm = valOfInt ent.im ∧ e rE = valOfNat ent.e)
      (fun _ e' => P e' ∧ e' rRowOut = partialRow fCols y (le_of_lt hy) ∧
        e' rRe = valOfInt cell.re ∧ e' rIm = valOfInt cell.im ∧ e' rNewE = valOfNat cell.e)
      (fun _ => 20 * (b + sh + 10)) :=
    detSpec_weaken hIteSh
      (fun _ ⟨h1, h2, h3, h4, h5⟩ => ⟨⟨h1, h2⟩, h3, h4, h5⟩)
      (fun _ _ _ ⟨⟨h1, h2⟩, h3, h4, h5⟩ _ =>
        ⟨h1, h2, by rwa [hcell_eq] at h3, by rwa [hcell_eq] at h4, by rwa [hcell_eq] at h5⟩)
      (fun _ _ => le_rfl)
  apply detSpec_weaken_const
  · apply detSpec_step hIteSh'
      (Mid := fun e => P e ∧ e rRowOut = partialRow fCols y (le_of_lt hy) ∧
        e rRe = valOfInt cell.re ∧ e rIm = valOfInt cell.im ∧ e rNewE = valOfNat cell.e)
      (fun _ _ _ hp _ => hp)
    apply detSpec_step_assign (B₁ := 15 * (b + sh + 4))
      (Mid := fun e => P e ∧ e rRowOut = partialRow fCols y (le_of_lt hy) ∧
        e rCell = fCols ⟨y, hy⟩)
    · intro e ⟨hP, hRO, hRe, hIm, hNE⟩
      obtain ⟨hv, hc⟩ := evalExpr_eTriple e (.var rRe) (.var rIm) (.var rNewE)
        (valOfInt cell.re) (valOfInt cell.im) (valOfNat cell.e) hRe hIm hNE
      refine ⟨⟨hP_set e 13 (by omega) _ hP,
        by rw [envSet_ne _ (by omega : rRowOut ≠ rCell), hRO],
        by rw [envSet_self, hv, hfCols_y]; rfl⟩, ?_⟩
      rw [hc]; simp only [evalExpr, hRe, hIm, hNE, bitLen_valOfInt, bitLen_valOfNat]; omega
    refine detSpec_last_assign (B := 10 * (N + 1) * (b + sh + 10)) ?_
    intro e ⟨hP, hRO, hCell⟩
    obtain ⟨hv, hc⟩ := evalExpr_push_partialRow fCols hy e (.var rRowOut) (.var rCell) hRO hCell
    refine ⟨⟨hP_set e 3 (by omega) _ hP, by rw [envSet_self, hv]⟩, ?_⟩
    rw [hc]
    have hpro := bitLen_partialRow_le fCols y (le_of_lt hy) hfCols_bl
    have hcl := hfCols_bl ⟨y, hy⟩
    set S := b + sh + 10
    have hpro_le : (partialRow fCols y (le_of_lt hy)).bitLen ≤ 1 + 4 * N * S := by
      have h1 : y * (1 + (3 * (b + sh) + 7)) ≤ N * (4 * S) :=
        Nat.mul_le_mul (le_of_lt hy) (by dsimp only [S]; omega)
      have h2 : N * (4 * S) = 4 * N * S := by ring
      omega
    have hcl_le : (fCols ⟨y, hy⟩).bitLen ≤ 4 * S := by dsimp only [S]; omega
    simp only [evalExpr, hRO, hCell]
    exact push_partialRow_cost_le N S _ _ (by dsimp only [S]; omega) hpro_le hcl_le
  · exact innerShiftPush_total_cost_le R N b sh hR1

private lemma progExtractScaledCell_inner_spec (mReg rReg nReg iReg jReg shReg base R N : ℕ)
    (M : DyadicMat (R * N)) (i j : Fin R) (sh x y : ℕ) (hx : x < N) (hy : y < N)
    (hm_out : OutBlock mReg base 14) (hr_out : OutBlock rReg base 14)
    (hn_out : OutBlock nReg base 14) (hi_out : OutBlock iReg base 14)
    (hj_out : OutBlock jReg base 14) (hsh_out : OutBlock shReg base 14) :
    let rY := base + 1; let rRowM := base + 2; let rRowOut := base + 3
    let rEnt := base + 4; let rRe := base + 5; let rIm := base + 6; let rE := base + 7
    let rD := base + 8; let rOut := base + 9; let rColIdx := base + 11
    let rNewE := base + 12; let rCell := base + 13
    let b := M.maxBitLen
    let C := extractScaledCellD M i j sh
    let Fix : (ℕ → Val) → Prop := fun env =>
      env mReg = valOfDyadicMat M ∧ env rReg = valOfNat R ∧ env nReg = valOfNat N ∧
      env iReg = valOfNat i.val ∧ env jReg = valOfNat j.val ∧ env shReg = valOfNat sh
    let fx : Fin N := ⟨x, hx⟩
    let rIdx : Fin (R * N) := ⟨i.val + x * R, cellIdx_lt i fx⟩
    let fRows : Fin N → Val := fun r => valOfFinVec valOfDyadicC (C r)
    let fCols : Fin N → Val := fun c => valOfDyadicC (C fx c)
    let innerLoad : DetProg :=
      .assign rColIdx (.add (.var jReg) (.mul (.var rY) (.var rReg))) ;;
      .assign rEnt (.get (.var rRowM) (.var rColIdx)) ;;
      .assign rRe (.get (.var rEnt) (.const 0)) ;;
      .assign rIm (.get (.var rEnt) (.const 1)) ;;
      .assign rE (.get (.var rEnt) (.const 2))
    let innerShiftPush : DetProg :=
      .ite (.le (.var shReg) (.var rE))
        (.assign rNewE (.sub (.var rE) (.var shReg)))
        (.assign rD (.sub (.var shReg) (.var rE)) ;;
         .assign rRe (.shiftL (.var rRe) (.var rD)) ;;
         .assign rIm (.shiftL (.var rIm) (.var rD)) ;;
         .assign rNewE (.const 0)) ;;
      .assign rCell (eTriple (.var rRe) (.var rIm) (.var rNewE)) ;;
      .assign rRowOut (.push (.var rRowOut) (.var rCell))
    DetSpec (innerLoad ;; innerShiftPush)
      (fun env => (Fix env ∧ env rOut = partialRow fRows x (le_of_lt hx) ∧
          env rRowM = valOfFinVec valOfDyadicC (M rIdx) ∧
          env rRowOut = partialRow fCols y (le_of_lt hy)) ∧
        env rY = valOfNat y ∧ env nReg = valOfNat N)
      (fun _ env' => Fix env' ∧ env' rOut = partialRow fRows x (le_of_lt hx) ∧
        env' rRowM = valOfFinVec valOfDyadicC (M rIdx) ∧
        env' rRowOut = partialRow fCols (y + 1) hy)
      (fun _ => 200 * (R * N + 1) * (b + sh + R + N + 10)) := by
  intro rY rRowM rRowOut rEnt rRe rIm rE rD rOut rColIdx rNewE rCell b C Fix fx rIdx fRows fCols innerLoad innerShiftPush
  have h1 := progExtractScaledCell_innerLoad_spec mReg rReg nReg iReg jReg shReg base R N M i j sh x y hx hy
    hm_out hr_out hn_out hi_out hj_out hsh_out
  have hR1 : 1 ≤ R := (Fin.pos i)
  have hne : ∀ (reg : ℕ), OutBlock reg base 14 → ∀ off < 14, reg ≠ base + off :=
    fun reg hout off hoff => outBlock_ne_inBlock hout ⟨by omega, by omega⟩
  have hFix_set : ∀ env off, off < 14 → ∀ v, Fix env → Fix (envSet env (base + off) v) := by
    intro env off hoff v ⟨h1, h2, h3, h4, h5, h6⟩
    exact ⟨by simp [envSet_ne _ (hne mReg hm_out off hoff), h1],
      by simp [envSet_ne _ (hne rReg hr_out off hoff), h2],
      by simp [envSet_ne _ (hne nReg hn_out off hoff), h3],
      by simp [envSet_ne _ (hne iReg hi_out off hoff), h4],
      by simp [envSet_ne _ (hne jReg hj_out off hoff), h5],
      by simp [envSet_ne _ (hne shReg hsh_out off hoff), h6]⟩
  let cIdx : Fin (R * N) := ⟨j.val + y * R, cellIdx_lt j ⟨y, hy⟩⟩
  have hCb : C.maxBitLen ≤ b + sh := extractScaledCellD_maxBitLen_le M i j sh
  have hent_b : (M rIdx cIdx).coordBitLen ≤ b :=
    Finset.le_sup (f := fun p : Fin (R * N) × Fin (R * N) => (M p.1 p.2).coordBitLen)
      (Finset.mem_univ (rIdx, cIdx))
  have hcell_b : (C fx ⟨y, hy⟩).coordBitLen ≤ b + sh :=
    le_trans (DyadicMat.coordBitLen_le_maxBitLen C fx ⟨y, hy⟩) hCb
  have hfCols_bl : ∀ c : Fin N, (fCols c).bitLen ≤ 3 * (b + sh) + 7 := fun c =>
    bitLen_extractScaledCellD_entry_le M i j sh fx c
  let P0 : (ℕ → Val) → Prop := fun e =>
    Fix e ∧ e rOut = partialRow fRows x (le_of_lt hx) ∧ e rRowM = valOfFinVec valOfDyadicC (M rIdx)
  have h2 := progExtractScaledCell_innerShiftPush_spec shReg base R N b hR1 sh y hy
    (M rIdx cIdx) (C fx ⟨y, hy⟩) hent_b hcell_b rfl fCols rfl hfCols_bl P0
    (fun e hP => hP.1.2.2.2.2.2)
    (fun e off hoff v ⟨hF, hOut, hRM⟩ =>
      ⟨hFix_set e off (by omega) v hF,
       by rw [envSet_ne _ (by omega : rOut ≠ base + off), hOut],
       by rw [envSet_ne _ (by omega : rRowM ≠ base + off), hRM]⟩)
  have h2' : DetSpec innerShiftPush
      (fun env => (Fix env ∧ env rOut = partialRow fRows x (le_of_lt hx) ∧
          env rRowM = valOfFinVec valOfDyadicC (M rIdx) ∧
          env rRowOut = partialRow fCols y (le_of_lt hy)) ∧
        env rRe = valOfInt (M rIdx cIdx).re ∧ env rIm = valOfInt (M rIdx cIdx).im ∧
        env rE = valOfNat (M rIdx cIdx).e)
      (fun _ env' => Fix env' ∧ env' rOut = partialRow fRows x (le_of_lt hx) ∧
        env' rRowM = valOfFinVec valOfDyadicC (M rIdx) ∧
        env' rRowOut = partialRow fCols (y + 1) hy)
      (fun _ => 90 * (R * N + 1) * (b + sh + R + N + 10)) :=
    detSpec_weaken h2
      (fun _ ⟨⟨h1, h2, h3, h4⟩, h5, h6, h7⟩ => ⟨⟨h1, h2, h3⟩, h4, h5, h6, h7⟩)
      (fun _ _ _ ⟨⟨h1, h2, h3⟩, h4⟩ _ => ⟨h1, h2, h3, h4⟩) (fun _ _ => le_rfl)
  have h1' : DetSpec innerLoad
      (fun env => (Fix env ∧ env rOut = partialRow fRows x (le_of_lt hx) ∧
          env rRowM = valOfFinVec valOfDyadicC (M rIdx) ∧
          env rRowOut = partialRow fCols y (le_of_lt hy)) ∧
        env rY = valOfNat y ∧ env nReg = valOfNat N)
      (fun _ env' => (Fix env' ∧ env' rOut = partialRow fRows x (le_of_lt hx) ∧
          env' rRowM = valOfFinVec valOfDyadicC (M rIdx) ∧
          env' rRowOut = partialRow fCols y (le_of_lt hy)) ∧
        env' rRe = valOfInt (M rIdx cIdx).re ∧ env' rIm = valOfInt (M rIdx cIdx).im ∧
        env' rE = valOfNat (M rIdx cIdx).e)
      (fun _ => 100 * (R * N + 1) * (b + sh + R + N + 10)) :=
    detSpec_weaken h1 (fun _ h => h)
      (fun _ _ _ ⟨h1, h2, h3, h4, h5, h6, h7⟩ _ => ⟨⟨h1, h2, h3, h4⟩, h5, h6, h7⟩)
      (fun _ _ => le_rfl)
  exact detSpec_weaken_const (detSpec_step h1' (fun _ _ _ hp _ => hp) h2')
    (inner_total_cost_le R N b sh)

private lemma progExtractScaledCell_outer_spec (mReg rReg nReg iReg jReg shReg base R N b : ℕ)
    (M : DyadicMat (R * N)) (hb : M.maxBitLen = b) (i j : Fin R) (sh x : ℕ) (hx : x < N)
    (hm_out : OutBlock mReg base 14) (hr_out : OutBlock rReg base 14)
    (hn_out : OutBlock nReg base 14) (hi_out : OutBlock iReg base 14)
    (hj_out : OutBlock jReg base 14) (hsh_out : OutBlock shReg base 14) :
    let rX := base; let rY := base + 1; let rRowM := base + 2; let rRowOut := base + 3
    let rEnt := base + 4; let rRe := base + 5; let rIm := base + 6; let rE := base + 7
    let rD := base + 8; let rOut := base + 9; let rRowIdx := base + 10; let rColIdx := base + 11
    let rNewE := base + 12; let rCell := base + 13
    let C := extractScaledCellD M i j sh
    let Fix : (ℕ → Val) → Prop := fun env =>
      env mReg = valOfDyadicMat M ∧ env rReg = valOfNat R ∧ env nReg = valOfNat N ∧
      env iReg = valOfNat i.val ∧ env jReg = valOfNat j.val ∧ env shReg = valOfNat sh
    let fRows : Fin N → Val := fun r => valOfFinVec valOfDyadicC (C r)
    let innerLoad : DetProg :=
      .assign rColIdx (.add (.var jReg) (.mul (.var rY) (.var rReg))) ;;
      .assign rEnt (.get (.var rRowM) (.var rColIdx)) ;;
      .assign rRe (.get (.var rEnt) (.const 0)) ;;
      .assign rIm (.get (.var rEnt) (.const 1)) ;;
      .assign rE (.get (.var rEnt) (.const 2))
    let innerShiftPush : DetProg :=
      .ite (.le (.var shReg) (.var rE))
        (.assign rNewE (.sub (.var rE) (.var shReg)))
        (.assign rD (.sub (.var shReg) (.var rE)) ;;
         .assign rRe (.shiftL (.var rRe) (.var rD)) ;;
         .assign rIm (.shiftL (.var rIm) (.var rD)) ;;
         .assign rNewE (.const 0)) ;;
      .assign rCell (eTriple (.var rRe) (.var rIm) (.var rNewE)) ;;
      .assign rRowOut (.push (.var rRowOut) (.var rCell))
    let outerBody : DetProg :=
      .assign rRowIdx (.add (.var iReg) (.mul (.var rX) (.var rReg))) ;;
      .assign rRowM (.get (.var mReg) (.var rRowIdx)) ;;
      .assign rRowOut .emptyArr ;;
      progFor rY nReg (innerLoad ;; innerShiftPush) ;;
      .assign rOut (.push (.var rOut) (.var rRowOut))
    DetSpec outerBody
      (fun env => (Fix env ∧ env rOut = partialRow fRows x (le_of_lt hx)) ∧
        env rX = valOfNat x ∧ env nReg = valOfNat N)
      (fun _ env' => Fix env' ∧ env' rOut = partialRow fRows (x + 1) hx)
      (fun _ => 400 * (N + 1) * (R * N + 1) * (b + sh + R + N + 10) +
        100 * (R * N + 1) ^ 2 * (b + 10)) := by
  intro rX rY rRowM rRowOut rEnt rRe rIm rE rD rOut rRowIdx rColIdx rNewE rCell C Fix fRows
    innerLoad innerShiftPush outerBody
  have hM_bl : (valOfDyadicMat M).bitLen ≤ 1 + (R * N) * (2 + (R * N) * (3 * b + 8)) :=
    hb ▸ bitLen_valOfDyadicMat_le M
  have hC_row_bl : ∀ r : Fin N, (valOfFinVec valOfDyadicC (C r)).bitLen ≤
      1 + N * (3 * (b + sh) + 8) := fun r => by
    have h := bitLen_valOfFinVec_le (fun c => hb ▸ bitLen_extractScaledCellD_entry_le M i j sh r c)
    rw [show 1 + (3 * (b + sh) + 7) = 3 * (b + sh) + 8 by omega] at h
    exact h
  have hRs : R.size ≤ R := nat_size_le_self R
  have hNs : N.size ≤ N := nat_size_le_self N
  have his : i.val.size ≤ R := le_trans (nat_size_mono (le_of_lt i.isLt)) hRs
  have hRN_sz : ∀ k, k < R * N → k.size ≤ R + N := fun k hk =>
    le_trans (nat_size_mono (le_of_lt hk)) (le_trans (nat_size_mul_le R N) (by omega))
  have hne : ∀ (reg : ℕ), OutBlock reg base 14 → ∀ off < 14, reg ≠ base + off :=
    fun reg hout off hoff => outBlock_ne_inBlock hout ⟨by omega, by omega⟩
  have hFix_set : ∀ env off, off < 14 → ∀ v, Fix env → Fix (envSet env (base + off) v) := by
    intro env off hoff v ⟨h1, h2, h3, h4, h5, h6⟩
    exact ⟨by simp [envSet_ne _ (hne mReg hm_out off hoff), h1],
      by simp [envSet_ne _ (hne rReg hr_out off hoff), h2],
      by simp [envSet_ne _ (hne nReg hn_out off hoff), h3],
      by simp [envSet_ne _ (hne iReg hi_out off hoff), h4],
      by simp [envSet_ne _ (hne jReg hj_out off hoff), h5],
      by simp [envSet_ne _ (hne shReg hsh_out off hoff), h6]⟩
  set fx : Fin N := ⟨x, hx⟩
  set rIdx : Fin (R * N) := ⟨i.val + x * R, cellIdx_lt i fx⟩
  let fCols : Fin N → Val := fun y => valOfDyadicC (C fx y)
  set B_in : ℕ := 200 * (R * N + 1) * (b + sh + R + N + 10)
  have hrY_notin : rY ∉ (innerLoad ;; innerShiftPush).mods := by
    simp only [innerLoad, innerShiftPush, Stmt.mods, Finset.mem_union, Finset.mem_singleton]; omega
  have hn_notin : nReg ∉ (innerLoad ;; innerShiftPush).mods := by
    simp only [innerLoad, innerShiftPush, Stmt.mods, Finset.mem_union, Finset.mem_singleton]
    rcases hn_out with hlt | hge <;> omega
  have hInner := detSpec_for rY nReg N (innerLoad ;; innerShiftPush)
    (fun y e => ∃ hy : y ≤ N, Fix e ∧ e rOut = partialRow fRows x (le_of_lt hx) ∧
      e rRowM = valOfFinVec valOfDyadicC (M rIdx) ∧
      e rRowOut = partialRow fCols y hy)
    B_in (hne nReg hn_out 1 (by omega)).symm hrY_notin hn_notin
    (fun _ e v ⟨hy, hF, hOut, hRM, hRO⟩ =>
      ⟨hy, hFix_set e 1 (by omega) v hF,
       by simp [envSet_ne _ (by omega : rOut ≠ rY), hOut],
       by simp [envSet_ne _ (by omega : rRowM ≠ rY), hRM],
       by simp [envSet_ne _ (by omega : rRowOut ≠ rY), hRO]⟩)
    (fun y hy => detSpec_weaken
      (progExtractScaledCell_inner_spec mReg rReg nReg iReg jReg shReg base R N M i j sh x y hx hy
        hm_out hr_out hn_out hi_out hj_out hsh_out)
      (fun _ ⟨⟨_, h1, h2, h3, h4⟩, h5, h6⟩ => ⟨⟨h1, h2, h3, h4⟩, h5, h6⟩)
      (fun _ _ _ ⟨h1, h2, h3, h4⟩ _ => ⟨hy, h1, h2, h3, h4⟩)
      (fun _ _ => by dsimp only [B_in]; rw [hb]))
  apply detSpec_weaken_const
  · apply detSpec_step_assign (B₁ := 10 * (R + N + 2) ^ 2)
      (Mid := fun e => Fix e ∧ e rOut = partialRow fRows x (le_of_lt hx) ∧
        e rRowIdx = valOfNat rIdx.val)
    · intro e ⟨⟨hF, hOut⟩, hX, _⟩
      have hval : (evalExpr e (.add (.var iReg) (.mul (.var rX) (.var rReg)))).1 =
          valOfNat rIdx.val := by
        simp [evalExpr, hF.2.2.2.1, hX, hF.2.1, valOfNat, rIdx]
      refine ⟨⟨hFix_set e 10 (by omega) _ hF,
        by simp [envSet_ne _ (by omega : rOut ≠ rRowIdx), hOut], by simp [hval]⟩, ?_⟩
      have hxs : x.size ≤ N := le_trans (nat_size_mono (le_of_lt hx)) hNs
      have hxRs : (x * R).size ≤ N + R := by have := nat_size_mul_le x R; omega
      simp only [evalExpr, hF.2.2.2.1, hX, hF.2.1, valOfNat, Val.bitLen_int,
        Int.natAbs_natCast, int_natAbs_natCast_mul]
      nlinarith only [his, hxs, hRs, hxRs]
    apply detSpec_step_assign (B₁ := 10 * (R * N + 1) ^ 2 * (b + 10) + 4 * (R + N + 4))
      (Mid := fun e => Fix e ∧ e rOut = partialRow fRows x (le_of_lt hx) ∧
        e rRowM = valOfFinVec valOfDyadicC (M rIdx))
    · intro e ⟨hF, hOut, hRI⟩
      obtain ⟨hv, hc⟩ := evalExpr_get_valOfDyadicMat M e (.var mReg) (.var rRowIdx)
        rIdx.isLt hF.1 hRI
      refine ⟨⟨hFix_set e 2 (by omega) _ hF,
        by simp [envSet_ne _ (by omega : rOut ≠ rRowM), hOut], by simp [hv]⟩, ?_⟩
      rw [hc]
      have hrs : rIdx.val.size ≤ R + N := hRN_sz _ rIdx.isLt
      have hM_le2 : (valOfDyadicMat M).bitLen ≤ 3 * (R * N + 1) ^ 2 * (b + 10) :=
        le_trans hM_bl (mat_bitLen_poly_le (R * N) b)
      simp only [evalExpr, hF.1, hRI, bitLen_valOfNat]
      exact outer_getRow_cost_le R N b _ _ hM_le2 hrs
    apply detSpec_step_assign (B₁ := 2)
      (Mid := fun e => (∃ hy : 0 ≤ N, Fix e ∧ e rOut = partialRow fRows x (le_of_lt hx) ∧
        e rRowM = valOfFinVec valOfDyadicC (M rIdx) ∧
        e rRowOut = partialRow fCols 0 hy) ∧ e nReg = valOfNat N)
    · intro e ⟨hF, hOut, hRM⟩
      refine ⟨⟨⟨Nat.zero_le N, hFix_set e 3 (by omega) _ hF,
        by simp [envSet_ne _ (by omega : rOut ≠ rRowOut), hOut],
        by simp [envSet_ne _ (by omega : rRowM ≠ rRowOut), hRM],
        by simp [evalExpr, partialRow]⟩,
        by rw [envSet_ne _ (hne nReg hn_out 3 (by omega)), hF.2.2.1]⟩, by simp [evalExpr]⟩
    apply detSpec_step hInner
      (Mid := fun e => Fix e ∧ e rOut = partialRow fRows x (le_of_lt hx) ∧
        e rRowOut = fRows fx)
      (fun _ _ _ ⟨⟨_, hF, hOut, _, hRO⟩, _, _⟩ _ => ⟨hF, hOut, by
        rw [hRO]; exact partialRow_valOfFinVec valOfDyadicC (C fx)⟩)
    refine detSpec_last_assign (B := 10 * (N + 1) ^ 2 * (b + sh + 10)) ?_
    intro e ⟨hF, hOut, hRO⟩
    obtain ⟨hv, hc⟩ := evalExpr_push_partialRow fRows hx e (.var rOut) (.var rRowOut) hOut hRO
    refine ⟨⟨hFix_set e 9 (by omega) _ hF, by rw [envSet_self, hv]⟩, ?_⟩
    rw [hc]
    have hpo := bitLen_partialRow_le fRows x (le_of_lt hx) (fun k => hC_row_bl k)
    have hro := hC_row_bl fx
    have hro_le : (fRows fx).bitLen ≤ 3 * (N + 1) * (b + sh + 10) :=
      le_trans hro (row_bitLen_poly_le N (b + sh))
    have hpo_le : (partialRow fRows x (le_of_lt hx)).bitLen ≤ 3 * (N + 1) ^ 2 * (b + sh + 10) := by
      have h2 : x * (2 + N * (3 * (b + sh) + 8)) ≤ N * (2 + N * (3 * (b + sh) + 8)) :=
        Nat.mul_le_mul_right _ (le_of_lt hx)
      rw [show 1 + (1 + N * (3 * (b + sh) + 8)) = 2 + N * (3 * (b + sh) + 8) by omega] at hpo
      exact le_trans hpo (le_trans (Nat.add_le_add_left h2 1) (mat_bitLen_poly_le N (b + sh)))
    simp only [evalExpr, hOut, hRO]
    exact outer_pushRow_cost_le N b sh _ _ (by omega) hpo_le hro_le
  · exact outer_total_cost_le R N b sh N.size
      ((Fin.pos i)) (by omega) hNs

theorem progExtractScaledCell_spec (mReg rReg nReg iReg jReg shReg dst base R N : ℕ)
    (M : DyadicMat (R * N)) (i j : Fin R) (sh : ℕ)
    (hm_out : OutBlock mReg base 14) (hr_out : OutBlock rReg base 14)
    (hn_out : OutBlock nReg base 14) (hi_out : OutBlock iReg base 14)
    (hj_out : OutBlock jReg base 14) (hsh_out : OutBlock shReg base 14) :
    DetSpec (progExtractScaledCell mReg rReg nReg iReg jReg shReg dst base)
      (fun env => env mReg = valOfDyadicMat M ∧ env rReg = valOfNat R ∧
        env nReg = valOfNat N ∧ env iReg = valOfNat i.val ∧
        env jReg = valOfNat j.val ∧ env shReg = valOfNat sh)
      (fun _ env' => env' dst = valOfDyadicMat (extractScaledCellD M i j sh))
      (fun _ => costExtractScaledCell R N M.maxBitLen sh) := by
  unfold progExtractScaledCell
  let rX := base; set rY := base + 1; set rRowM := base + 2; set rRowOut := base + 3
  set rEnt := base + 4; set rRe := base + 5; set rIm := base + 6; set rE := base + 7
  set rD := base + 8; set rOut := base + 9; set rRowIdx := base + 10; set rColIdx := base + 11
  set rNewE := base + 12; set rCell := base + 13
  set b := M.maxBitLen
  set C := extractScaledCellD M i j sh
  have hCb : C.maxBitLen ≤ b + sh := extractScaledCellD_maxBitLen_le M i j sh
  have hC_mat_bl : (valOfDyadicMat C).bitLen ≤ 1 + N * (2 + N * (3 * (b + sh) + 8)) := by
    have h := bitLen_valOfDyadicMat_le C
    have h1 : 3 * C.maxBitLen + 8 ≤ 3 * (b + sh) + 8 := by omega
    have h2 : N * (3 * C.maxBitLen + 8) ≤ N * (3 * (b + sh) + 8) := Nat.mul_le_mul_left N h1
    have h3 : N * (2 + N * (3 * C.maxBitLen + 8)) ≤ N * (2 + N * (3 * (b + sh) + 8)) :=
      Nat.mul_le_mul_left N (Nat.add_le_add_left h2 2)
    omega
  have hNs : N.size ≤ N := nat_size_le_self N
  have hne : ∀ (reg : ℕ), OutBlock reg base 14 → ∀ off < 14, reg ≠ base + off :=
    fun reg hout off hoff => outBlock_ne_inBlock hout ⟨by omega, by omega⟩
  let Fix : (ℕ → Val) → Prop := fun env =>
    env mReg = valOfDyadicMat M ∧ env rReg = valOfNat R ∧ env nReg = valOfNat N ∧
    env iReg = valOfNat i.val ∧ env jReg = valOfNat j.val ∧ env shReg = valOfNat sh
  have hFix_set : ∀ env off, off < 14 → ∀ v, Fix env → Fix (envSet env (base + off) v) := by
    intro env off hoff v ⟨h1, h2, h3, h4, h5, h6⟩
    exact ⟨by simp [envSet_ne _ (hne mReg hm_out off hoff), h1],
      by simp [envSet_ne _ (hne rReg hr_out off hoff), h2],
      by simp [envSet_ne _ (hne nReg hn_out off hoff), h3],
      by simp [envSet_ne _ (hne iReg hi_out off hoff), h4],
      by simp [envSet_ne _ (hne jReg hj_out off hoff), h5],
      by simp [envSet_ne _ (hne shReg hsh_out off hoff), h6]⟩
  let fRows : Fin N → Val := fun x => valOfFinVec valOfDyadicC (C x)
  let innerLoad : DetProg :=
    .assign rColIdx (.add (.var jReg) (.mul (.var rY) (.var rReg))) ;;
    .assign rEnt (.get (.var rRowM) (.var rColIdx)) ;;
    .assign rRe (.get (.var rEnt) (.const 0)) ;;
    .assign rIm (.get (.var rEnt) (.const 1)) ;;
    .assign rE (.get (.var rEnt) (.const 2))
  let innerShiftPush : DetProg :=
    .ite (.le (.var shReg) (.var rE))
      (.assign rNewE (.sub (.var rE) (.var shReg)))
      (.assign rD (.sub (.var shReg) (.var rE)) ;;
       .assign rRe (.shiftL (.var rRe) (.var rD)) ;;
       .assign rIm (.shiftL (.var rIm) (.var rD)) ;;
       .assign rNewE (.const 0)) ;;
    .assign rCell (eTriple (.var rRe) (.var rIm) (.var rNewE)) ;;
    .assign rRowOut (.push (.var rRowOut) (.var rCell))
  let innerBody : DetProg := innerLoad ;; innerShiftPush
  let outerBody : DetProg :=
    .assign rRowIdx (.add (.var iReg) (.mul (.var rX) (.var rReg))) ;;
    .assign rRowM (.get (.var mReg) (.var rRowIdx)) ;;
    .assign rRowOut .emptyArr ;;
    progFor rY nReg innerBody ;;
    .assign rOut (.push (.var rOut) (.var rRowOut))
  have hrX_notin : rX ∉ outerBody.mods := by
    simp only [outerBody, innerBody, innerLoad, innerShiftPush, progFor_mods, Stmt.mods, Finset.mem_union,
      Finset.mem_singleton]; omega
  have hn_notin_out : nReg ∉ outerBody.mods := by
    simp only [outerBody, innerBody, innerLoad, innerShiftPush, progFor_mods, Stmt.mods, Finset.mem_union,
      Finset.mem_singleton]
    rcases hn_out with hlt | hge <;> omega
  have hOuter := detSpec_for rX nReg N outerBody
    (fun x e => ∃ hx : x ≤ N, Fix e ∧ e rOut = partialRow fRows x hx)
    (400 * (N + 1) * (R * N + 1) * (b + sh + R + N + 10) + 100 * (R * N + 1) ^ 2 * (b + 10))
    (hne nReg hn_out 0 (by omega)).symm hrX_notin hn_notin_out
    (fun _ e v ⟨hx, hF, hOut⟩ =>
      ⟨hx, hFix_set e 0 (by omega) v hF, by simp [envSet_ne _ (by omega : rOut ≠ rX), hOut]⟩)
    (fun x hx => detSpec_weaken
      (progExtractScaledCell_outer_spec mReg rReg nReg iReg jReg shReg base R N b M rfl i j sh x hx
        hm_out hr_out hn_out hi_out hj_out hsh_out)
      (fun _ ⟨⟨_, h1, h2⟩, h3, h4⟩ => ⟨⟨h1, h2⟩, h3, h4⟩)
      (fun _ _ _ ⟨h1, h2⟩ _ => ⟨hx, h1, h2⟩)
      (fun _ _ => le_rfl))
  apply detSpec_weaken_const
  · apply detSpec_step_assign (B₁ := 2)
      (Mid := fun e => (∃ hx : 0 ≤ N, Fix e ∧ e rOut = partialRow fRows 0 hx) ∧
        e nReg = valOfNat N)
    · intro e hF
      refine ⟨⟨⟨Nat.zero_le N, hFix_set e 9 (by omega) _ hF, by simp [evalExpr, partialRow]⟩,
        by rw [envSet_ne _ (hne nReg hn_out 9 (by omega)), hF.2.2.1]⟩, by simp [evalExpr]⟩
    apply detSpec_step hOuter
      (Mid := fun e => e rOut = valOfDyadicMat C)
      (fun _ _ _ ⟨⟨_, _, hOut⟩, _, _⟩ _ => by
        rw [hOut]
        simp only [partialRow, fRows, valOfDyadicMat, valOfFinVec]
        congr 1; apply List.ext_getElem <;> simp)
    refine detSpec_last_assign (B := 10 * (N + 1) ^ 2 * (b + sh + 10)) ?_
    intro e hOut
    refine ⟨by simp [evalExpr, hOut], ?_⟩
    have hC_le : (valOfDyadicMat C).bitLen ≤ 4 * (N + 1) ^ 2 * (b + sh + 10) :=
      le_trans hC_mat_bl (le_trans (mat_bitLen_poly_le N (b + sh))
        (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by decide))))
    set X := (N + 1) ^ 2 * (b + sh + 10)
    have h4X : 4 * (N + 1) ^ 2 * (b + sh + 10) = 4 * X := by dsimp only [X]; ring
    have h10X : 10 * (N + 1) ^ 2 * (b + sh + 10) = 10 * X := by dsimp only [X]; ring
    simp only [evalExpr, hOut]
    omega
  · unfold costExtractScaledCell
    have hR1 : 1 ≤ R := (Fin.pos i)
    have hN_le_RN : N + 1 ≤ R * N + 1 := by
      have := Nat.le_mul_of_pos_left N hR1; omega
    set P1 := (N + 1) * (R * N + 1) * (b + sh + R + N + 10)
    set P2 := (N + 1) ^ 2 * (R * N + 1) * (b + sh + R + N + 10)
    set Q2 := (N + 1) * (R * N + 1) ^ 2 * (b + 10)
    have hP2_1 : 1 ≤ P2 := Nat.one_le_of_lt
      (Nat.mul_pos (Nat.mul_pos (Nat.pow_pos (by omega)) (by omega)) (by omega))
    have hbody_le : 5 * N.size + 17 + (1 + (400 * (N + 1) * (R * N + 1) * (b + sh + R + N + 10) +
        100 * (R * N + 1) ^ 2 * (b + 10)) + (2 * N.size + 10)) ≤
        420 * (N + 1) * (R * N + 1) * (b + sh + R + N + 10) + 100 * (R * N + 1) ^ 2 * (b + 10) := by
      have h1 : 7 * N.size + 28 ≤ 20 * (b + sh + R + N + 10) := by omega
      have h2 : b + sh + R + N + 10 ≤ P1 :=
        Nat.le_mul_of_pos_left _ (Nat.mul_pos (by omega) (by omega))
      have h400 : 400 * (N + 1) * (R * N + 1) * (b + sh + R + N + 10) = 400 * P1 := by
        dsimp only [P1]; ring
      have h420 : 420 * (N + 1) * (R * N + 1) * (b + sh + R + N + 10) = 420 * P1 := by
        dsimp only [P1]; ring
      omega
    have hloop_le : N * (5 * N.size + 17 + (1 + (400 * (N + 1) * (R * N + 1) * (b + sh + R + N + 10) +
        100 * (R * N + 1) ^ 2 * (b + 10)) + (2 * N.size + 10))) ≤ 420 * P2 + 100 * Q2 := by
      calc N * (5 * N.size + 17 + (1 + (400 * (N + 1) * (R * N + 1) * (b + sh + R + N + 10) +
              100 * (R * N + 1) ^ 2 * (b + 10)) + (2 * N.size + 10)))
          ≤ (N + 1) * (420 * (N + 1) * (R * N + 1) * (b + sh + R + N + 10) +
              100 * (R * N + 1) ^ 2 * (b + 10)) := Nat.mul_le_mul (by omega) hbody_le
        _ = 420 * P2 + 100 * Q2 := by dsimp only [P2, Q2]; ring
    have htail_le : 5 * N.size + 17 ≤ 10 * P2 := by
      have h1 : 5 * N.size + 17 ≤ 10 * (b + sh + R + N + 10) := by omega
      have h2 : b + sh + R + N + 10 ≤ P2 :=
        Nat.le_mul_of_pos_left _ (Nat.mul_pos (Nat.pow_pos (by omega)) (by omega))
      omega
    have hlast_le : 10 * (N + 1) ^ 2 * (b + sh + 10) ≤ 10 * P2 := by
      have h0 : (N + 1) ^ 2 * (b + sh + 10) ≤ P2 := by
        dsimp only [P2]
        calc (N + 1) ^ 2 * (b + sh + 10)
            = (N + 1) ^ 2 * 1 * (b + sh + 10) := by ring
          _ ≤ (N + 1) ^ 2 * (R * N + 1) * (b + sh + R + N + 10) :=
              Nat.mul_le_mul (Nat.mul_le_mul_left _ (by omega)) (by omega)
      have h1 : 10 * (N + 1) ^ 2 * (b + sh + 10) = 10 * ((N + 1) ^ 2 * (b + sh + 10)) := by ring
      omega
    have hP600 : 600 * (N + 1) ^ 2 * (R * N + 1) * (b + sh + R + N + 10) = 600 * P2 := by
      dsimp only [P2]; ring
    have hQ200 : 200 * (N + 1) * (R * N + 1) ^ 2 * (b + 10) = 200 * Q2 := by
      dsimp only [Q2]; ring
    omega

end ScaledCellExtraction

/-! ## Section 6: Exact finite-coin leaf rounding (`progRoundLeaf`) -/

section LeafRounding

/-- Bijection between flat coordinate index `p < 2 * (2 ^ bexp)^2` and `Sec5.LQ (Round.shp q)`
in exact `Prog.coordOf` order. -/
def lqOfFin (q : ℕ) (p : Fin (2 * (2 ^ Depth.bexp q) ^ 2)) : Sec5.LQ (Round.shp q) :=
  let c := Prog.coordOf (Depth.bexp q) p.val
  (enc0LC q c.1, enc0LC q c.2.1, c.2.2)

lemma k2_pow_eq (bexp : ℕ) : 2 ^ Prog.k2 bexp = 2 * (2 ^ bexp) ^ 2 := by
  rw [Prog.k2, pow_succ, ← pow_mul]; ring

/-- Inverse of `lqOfFin`. -/
def finOfLQ (q : ℕ) (x : Sec5.LQ (Round.shp q)) : Fin (2 * (2 ^ Depth.bexp q) ^ 2) :=
  ⟨Prog.idxOf ((enc0LC q).symm x.1, (enc0LC q).symm x.2.1, x.2.2), by
    rw [← k2_pow_eq]; exact Prog.idxOf_lt _⟩

/-- Exact equivalence `Fin (2 * (2 ^ bexp q)^2) ≃ Sec5.LQ (Round.shp q)`. -/
def lqEquiv (q : ℕ) : Fin (2 * (2 ^ Depth.bexp q) ^ 2) ≃ Sec5.LQ (Round.shp q) where
  toFun := lqOfFin q
  invFun := finOfLQ q
  left_inv p := by
    apply Fin.ext
    simp only [finOfLQ, lqOfFin, Equiv.symm_apply_apply]
    exact Prog.idxOf_coordOf (by rw [k2_pow_eq]; exact p.isLt)
  right_inv x := by
    rcases x with ⟨r, c, part⟩
    simp only [lqOfFin, finOfLQ, Prog.coordOf_idxOf, Equiv.apply_symm_apply]

lemma lqOfFin_coords (q : ℕ) (p : Fin (2 * (2 ^ Depth.bexp q) ^ 2)) :
    let b := 2 ^ Depth.bexp q
    (lqOfFin q p).1.val = p.val % b ∧
    (lqOfFin q p).2.1.val = (p.val / b) % b ∧
    (lqOfFin q p).2.2 = decide (p.val / (b * b) ≠ 0) := by
  let bexp := Depth.bexp q
  let b := 2 ^ bexp
  have hb_pos : 0 < b := by positivity
  have hp : p.val < 2 * (b * b) := by simpa [b, bexp, pow_two] using p.isLt
  have h1 : (enc0LC q (Prog.coordOf bexp p.val).1).val = p.val % b := by
    show BitWhile.binDec bexp (fun i : Fin bexp => p.val.testBit i.val) = p.val % 2 ^ bexp
    have hlt : p.val % 2 ^ bexp < 2 ^ bexp := Nat.mod_lt _ hb_pos
    have hbits : (fun i : Fin bexp => p.val.testBit i.val) =
        BitWhile.finBitsEquiv bexp ⟨p.val % 2 ^ bexp, hlt⟩ := by
      funext i
      simp [BitWhile.finBitsEquiv, Graded.binEnc, Nat.testBit_mod_two_pow, i.isLt]
    rw [hbits]
    exact BitWhile.binDec_binEnc bexp ⟨p.val % 2 ^ bexp, hlt⟩
  have h2 : (enc0LC q (Prog.coordOf bexp p.val).2.1).val = (p.val / b) % b := by
    show BitWhile.binDec bexp (fun i : Fin bexp => p.val.testBit (bexp + i.val)) =
      (p.val / 2 ^ bexp) % 2 ^ bexp
    have hlt : (p.val / 2 ^ bexp) % 2 ^ bexp < 2 ^ bexp := Nat.mod_lt _ hb_pos
    have hbits : (fun i : Fin bexp => p.val.testBit (bexp + i.val)) =
        BitWhile.finBitsEquiv bexp ⟨(p.val / 2 ^ bexp) % 2 ^ bexp, hlt⟩ := by
      funext i
      simp only [BitWhile.finBitsEquiv, Equiv.coe_fn_mk, Graded.binEnc,
        Nat.testBit_mod_two_pow, i.isLt, decide_true, Bool.true_and,
        Nat.testBit_div_two_pow, Nat.add_comm]
    rw [hbits]
    exact BitWhile.binDec_binEnc bexp ⟨(p.val / 2 ^ bexp) % 2 ^ bexp, hlt⟩
  have h3 : (Prog.coordOf bexp p.val).2.2 = decide (p.val / (b * b) ≠ 0) := by
    simp only [Prog.coordOf, Nat.testBit_eq_decide_div_mod_eq]
    have hpow : 2 ^ (2 * bexp) = b * b := by dsimp only [b]; rw [two_mul, pow_add]
    rw [hpow]
    have hdiv_lt : p.val / (b * b) < 2 := by
      rw [Nat.div_lt_iff_lt_mul (by positivity)]
      linarith
    have hcases : p.val / (b * b) = 0 ∨ p.val / (b * b) = 1 := by
      have : ∀ d : ℕ, d < 2 → d = 0 ∨ d = 1 := by omega
      exact this _ hdiv_lt
    rcases hcases with h0 | h0 <;> simp [h0]
  dsimp only [lqOfFin]
  exact ⟨h1, h2, h3⟩

/-- Rounded leaf dyadic matrix built from the `2 * b^2` integer coefficients on grid `2^{-m}`. -/
def leafMatOfInts (b m : ℕ) (ns : Fin (2 * b ^ 2) → ℤ) : DyadicMat b :=
  fun i j =>
    ⟨ns ⟨i.val + j.val * b, by
        have hi := i.isLt; have hj := j.isLt
        have h1 : (j.val + 1) * b ≤ b * b := Nat.mul_le_mul_right b hj
        nlinarith [pow_two b]⟩,
     ns ⟨b * b + (i.val + j.val * b), by
        have hi := i.isLt; have hj := j.isLt
        have h1 : (j.val + 1) * b ≤ b * b := Nat.mul_le_mul_right b hj
        nlinarith [pow_two b]⟩,
     m⟩

lemma leafMatOfInts_e (b m : ℕ) (ns : Fin (2 * b ^ 2) → ℤ) (i j : Fin b) :
    (leafMatOfInts b m ns i j).e = m := rfl

lemma leafMatOfInts_toMat {q : ℕ} (hq : 4095 ≤ q) (T : DyadicMat (2 ^ Depth.bexp q))
    (ω : Sec5.LQ (Round.shp q) → Bool) :
    let T' : DyadicMat (2 ^ Round.bB q 0) :=
      Matrix.reindex (finCongr (congrArg (2 ^ ·) (bB_zero q).symm))
        (finCongr (congrArg (2 ^ ·) (bB_zero q).symm)) T
    let ns : Fin (2 * (2 ^ Depth.bexp q) ^ 2) → ℤ := fun p =>
      Round.nqG (enc0LC q) (Round.gS q) (matToIx hq (Nat.zero_le _) T'.toMat) ω
        (Prog.coordOf (Depth.bexp q) p.val)
    let C : DyadicMat (2 ^ Depth.bexp q) := leafMatOfInts (2 ^ Depth.bexp q) (Round.gridExp q) ns
    let C' : DyadicMat (2 ^ Round.bB q 0) :=
      Matrix.reindex (finCongr (congrArg (2 ^ ·) (bB_zero q).symm))
        (finCongr (congrArg (2 ^ ·) (bB_zero q).symm)) C
    matToIx hq (Nat.zero_le _) C'.toMat =
      Sec5.rnd (Round.gS q) (matToIx hq (Nat.zero_le _) T'.toMat) ω := by
  intro T' ns C C'
  let b := 2 ^ Depth.bexp q
  ext a₁ a₂
  simp only [matToIx_apply, DyadicMat.toMat, Matrix.reindex_apply, Matrix.submatrix_apply,
    Matrix.of_apply, finCongr_symm, finCongr_apply, Sec5.rnd]
  let i : Fin b := ⟨((ixFin hq 0 (Nat.zero_le _)).symm a₁).val, by
    dsimp only [b]; rw [← bB_zero q]; exact ((ixFin hq 0 (Nat.zero_le _)).symm a₁).isLt⟩
  let j : Fin b := ⟨((ixFin hq 0 (Nat.zero_le _)).symm a₂).val, by
    dsimp only [b]; rw [← bB_zero q]; exact ((ixFin hq 0 (Nat.zero_le _)).symm a₂).isLt⟩
  have hi_eq : i = a₁ := Fin.ext (ixFin_symm_zero_val hq a₁)
  have hj_eq : j = a₂ := Fin.ext (ixFin_symm_zero_val hq a₂)
  have hpair : ∀ (part : Bool),
      let p : Fin (2 * b ^ 2) := ⟨(if part then b * b else 0) + (i.val + j.val * b), by
        have hi := i.isLt; have hj := j.isLt
        have h1 : (j.val + 1) * b ≤ b * b := Nat.mul_le_mul_right b hj
        cases part <;> simp <;> nlinarith [pow_two b]⟩
      lqOfFin q p = (a₁, a₂, part) := by
    intro part p
    obtain ⟨h1, h2, h3⟩ := lqOfFin_coords q p
    have hbb : 0 < b := by positivity
    have hlt1 : i.val + j.val * b < b * b := by
      have h1' : (j.val + 1) * b ≤ b * b := Nat.mul_le_mul_right b j.isLt
      nlinarith [i.isLt]
    have hmod : p.val % b = i.val := by
      cases part <;> simp only [p, ↓reduceIte, Bool.false_eq_true, zero_add]
      · rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt i.isLt]
      · rw [show b * b + (i.val + j.val * b) = i.val + (b + j.val) * b by ring,
          Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt i.isLt]
    have hdiv : (p.val / b) % b = j.val := by
      cases part <;> simp only [p, ↓reduceIte, Bool.false_eq_true, zero_add]
      · rw [Nat.add_mul_div_right _ _ hbb, Nat.div_eq_of_lt i.isLt, zero_add,
          Nat.mod_eq_of_lt j.isLt]
      · rw [show b * b + (i.val + j.val * b) = i.val + (j.val + b) * b by ring,
          Nat.add_mul_div_right _ _ hbb, Nat.div_eq_of_lt i.isLt, zero_add,
          Nat.add_mod_right, Nat.mod_eq_of_lt j.isLt]
    have hpart : decide (p.val / (b * b) ≠ 0) = part := by
      have hbb2 : 0 < b * b := by positivity
      cases part <;> simp only [p, ↓reduceIte, Bool.false_eq_true, zero_add]
      · rw [Nat.div_eq_of_lt hlt1]; decide
      · rw [show b * b + (i.val + j.val * b) = (i.val + j.val * b) + 1 * (b * b) by ring,
          Nat.add_mul_div_right _ _ hbb2, Nat.div_eq_of_lt hlt1]; decide
    refine Prod.ext (Fin.ext (by rw [h1, hmod, hi_eq]))
      (Prod.ext (Fin.ext (by rw [h2, hdiv, hj_eq])) (by rw [h3, hpart]))
  have hre_p := hpair false
  have him_p := hpair true
  have hre_ns : (C i j).re =
      ⌊(matToIx hq (Nat.zero_le _) T'.toMat a₁ a₂).re / Round.gS q⌋ +
        if ω (a₁, a₂, false) then 1 else 0 := by
    change Round.nqG (enc0LC q) (Round.gS q) (matToIx hq (Nat.zero_le _) T'.toMat) ω
      (Prog.coordOf (Depth.bexp q) (i.val + j.val * b)) = _
    unfold Round.nqG
    have hq0 : (enc0LC q (Prog.coordOf (Depth.bexp q) (i.val + j.val * b)).1,
        enc0LC q (Prog.coordOf (Depth.bexp q) (i.val + j.val * b)).2.1,
        (Prog.coordOf (Depth.bexp q) (i.val + j.val * b)).2.2) = (a₁, a₂, false) := by
      simpa [lqOfFin] using hre_p
    rw [hq0]; rfl
  have him_ns : (C i j).im =
      ⌊(matToIx hq (Nat.zero_le _) T'.toMat a₁ a₂).im / Round.gS q⌋ +
        if ω (a₁, a₂, true) then 1 else 0 := by
    change Round.nqG (enc0LC q) (Round.gS q) (matToIx hq (Nat.zero_le _) T'.toMat) ω
      (Prog.coordOf (Depth.bexp q) (b * b + (i.val + j.val * b))) = _
    unfold Round.nqG
    have hq1 : (enc0LC q (Prog.coordOf (Depth.bexp q) (b * b + (i.val + j.val * b))).1,
        enc0LC q (Prog.coordOf (Depth.bexp q) (b * b + (i.val + j.val * b))).2.1,
        (Prog.coordOf (Depth.bexp q) (b * b + (i.val + j.val * b))).2.2) = (a₁, a₂, true) := by
      simpa [lqOfFin] using him_p
    rw [hq1]; rfl
  have hci : C' ((ixFin hq 0 (Nat.zero_le _)).symm a₁) ((ixFin hq 0 (Nat.zero_le _)).symm a₂) =
      C i j := rfl
  rw [hci]
  conv_lhs => unfold DyadicC.toComplex
  have he : (C i j).e = Round.gridExp q := rfl
  rw [he, hre_ns, him_ns]
  unfold Sec5.rv
  have hcast2 : ((2 : ℂ) ^ Round.gridExp q) = (((2 : ℝ) ^ Round.gridExp q : ℝ) : ℂ) := by
    push_cast; rfl
  have hg_inv : ((2 : ℝ) ^ Round.gridExp q)⁻¹ = Round.gS q := by
    unfold Round.gS; rw [_root_.one_div_pow, one_div]
  apply Complex.ext
  · rw [hcast2, Complex.div_ofReal_re, Complex.add_re, Complex.intCast_re, Complex.mul_re,
      Complex.intCast_re, Complex.intCast_im, Complex.I_re, Complex.I_im]
    simp only [mul_zero, sub_zero, add_zero, div_eq_mul_inv, hg_inv, matToIx_apply,
      DyadicMat.toMat, Matrix.of_apply]
    rw [mul_comm (T' ((ixFin hq 0 (Nat.zero_le _)).symm a₁)
        ((ixFin hq 0 (Nat.zero_le _)).symm a₂)).toComplex.re (Round.gS q)⁻¹]
    push_cast
    split_ifs <;> ring
  · rw [hcast2, Complex.div_ofReal_im, Complex.add_im, Complex.intCast_im, Complex.mul_im,
      Complex.intCast_re, Complex.intCast_im, Complex.I_re, Complex.I_im]
    simp only [mul_one, mul_zero, zero_add, add_zero, div_eq_mul_inv, hg_inv, matToIx_apply,
      DyadicMat.toMat, Matrix.of_apply]
    rw [mul_comm (T' ((ixFin hq 0 (Nat.zero_le _)).symm a₁)
        ((ixFin hq 0 (Nat.zero_le _)).symm a₂)).toComplex.im (Round.gS q)⁻¹]
    push_cast
    split_ifs <;> ring

/-- Every rounded leaf matrix fitting its address budget has operator norm `≤ 1`. -/
lemma leafMatOfInts_norm_le_one {q : ℕ} (hq : 4095 ≤ q) (T : DyadicMat (2 ^ Depth.bexp q))
    (ω : Sec5.LQ (Round.shp q) → Bool)
    (htot : Prog.tot (Round.nqG (enc0LC q) (Round.gS q)
      (matToIx hq (Nat.zero_le _)
        (DyadicMat.toMat (Matrix.reindex (finCongr (congrArg (2 ^ ·) (bB_zero q).symm))
          (finCongr (congrArg (2 ^ ·) (bB_zero q).symm)) T))) ω) ≤ 2 ^ Round.gridExp q) :
    let T' : DyadicMat (2 ^ Round.bB q 0) :=
      Matrix.reindex (finCongr (congrArg (2 ^ ·) (bB_zero q).symm))
        (finCongr (congrArg (2 ^ ·) (bB_zero q).symm)) T
    let ns : Fin (2 * (2 ^ Depth.bexp q) ^ 2) → ℤ := fun p =>
      Round.nqG (enc0LC q) (Round.gS q) (matToIx hq (Nat.zero_le _) T'.toMat) ω
        (Prog.coordOf (Depth.bexp q) p.val)
    ‖(leafMatOfInts (2 ^ Depth.bexp q) (Round.gridExp q) ns).toMat‖ ≤ 1 := by
  intro T' ns
  let b := 2 ^ Depth.bexp q
  let m := Round.gridExp q
  let C := leafMatOfInts b m ns
  have hfn : fnorm C.toMat ≤ 1 := by
    have h2m : (0 : ℝ) < (2 : ℝ) ^ m := by positivity
    have hsum_sq : ∑ i : Fin b, ∑ j : Fin b, ‖C.toMat i j‖ ^ 2 ≤
        ((∑ p : Fin (2 * b ^ 2), ((ns p).natAbs : ℝ)) / (2 : ℝ) ^ m) ^ 2 := by
      have hentry : ∀ i j : Fin b, ‖C.toMat i j‖ ^ 2 =
          (((C i j).re.natAbs : ℝ) ^ 2 + ((C i j).im.natAbs : ℝ) ^ 2) / ((2 : ℝ) ^ m) ^ 2 := by
        intro i j
        change ‖(C i j).toComplex‖ ^ 2 = _
        rw [← Complex.normSq_eq_norm_sq]
        have hce : (C i j).e = m := rfl
        simp only [DyadicC.toComplex, hce]
        have hcast : ((2 : ℂ) ^ m) = (((2 : ℝ) ^ m : ℝ) : ℂ) := by push_cast; rfl
        rw [hcast, map_div₀, Complex.normSq_ofReal,
          ← Complex.ofReal_intCast, ← Complex.ofReal_intCast, Complex.normSq_add_mul_I]
        simp only [Nat.cast_natAbs, Int.cast_abs, sq_abs]
        ring
      simp_rw [hentry, ← Finset.sum_div, div_pow]
      gcongr
      have hsq_eq : ∑ i : Fin b, ∑ j : Fin b,
            (((C i j).re.natAbs : ℝ) ^ 2 + ((C i j).im.natAbs : ℝ) ^ 2) =
          ∑ p : Fin (2 * b ^ 2), ((ns p).natAbs : ℝ) ^ 2 := by
        simp_rw [Finset.sum_add_distrib]
        have hsum_split : ∑ p : Fin (2 * b ^ 2), ((ns p).natAbs : ℝ) ^ 2 =
            ∑ i : Fin b, ∑ j : Fin b, ((C i j).re.natAbs : ℝ) ^ 2 +
            ∑ i : Fin b, ∑ j : Fin b, ((C i j).im.natAbs : ℝ) ^ 2 := by
          have heq : 2 * b ^ 2 = b * b + b * b := by ring
          let f : ℕ → ℝ := fun k => if h : k < 2 * b ^ 2 then ((ns ⟨k, h⟩).natAbs : ℝ) ^ 2 else 0
          have hfin : ∑ p : Fin (2 * b ^ 2), ((ns p).natAbs : ℝ) ^ 2 =
              ∑ k ∈ Finset.range (b * b), f k +
              ∑ k ∈ Finset.range (b * b), f (b * b + k) := by
            have h1 : ∑ p : Fin (2 * b ^ 2), ((ns p).natAbs : ℝ) ^ 2 =
                ∑ p : Fin (2 * b ^ 2), f p.val :=
              Finset.sum_congr rfl fun p _ => by simp [f, p.isLt]
            rw [h1, Fin.sum_univ_eq_sum_range f, heq, Finset.sum_range_add]
          rw [hfin]
          have hgrid : ∀ (g : ℕ → ℝ),
              ∑ k ∈ Finset.range (b * b), g k =
                ∑ i : Fin b, ∑ j : Fin b, g (i.val + j.val * b) := by
            intro g
            symm
            rw [← Fintype.sum_prod_type']
            refine Finset.sum_bij (fun p : Fin b × Fin b => fun _ => p.1.val + p.2.val * b) ?_ ?_ ?_ ?_
            · intro p _
              rw [Finset.mem_range]
              have h1 : (p.2.val + 1) * b ≤ b * b := Nat.mul_le_mul_right b p.2.isLt
              nlinarith [p.1.isLt]
            · intro p₁ _ p₂ _ he
              have hbpos : 0 < b := by positivity
              have hm : (p₁.1.val + p₁.2.val * b) % b = (p₂.1.val + p₂.2.val * b) % b := by rw [he]
              have hd : (p₁.1.val + p₁.2.val * b) / b = (p₂.1.val + p₂.2.val * b) / b := by rw [he]
              rw [Nat.add_mul_mod_self_right, Nat.add_mul_mod_self_right,
                Nat.mod_eq_of_lt p₁.1.isLt, Nat.mod_eq_of_lt p₂.1.isLt] at hm
              rw [Nat.add_mul_div_right _ _ hbpos, Nat.add_mul_div_right _ _ hbpos,
                Nat.div_eq_of_lt p₁.1.isLt, Nat.div_eq_of_lt p₂.1.isLt, zero_add, zero_add] at hd
              exact Prod.ext (Fin.ext hm) (Fin.ext hd)
            · intro k hk
              have hk' := Finset.mem_range.1 hk
              have hbpos : 0 < b := by positivity
              refine ⟨(⟨k % b, Nat.mod_lt _ hbpos⟩, ⟨k / b, Nat.div_lt_of_lt_mul (by linarith)⟩),
                Finset.mem_univ _, ?_⟩
              simp [mul_comm (k / b) b, Nat.mod_add_div]
            · intro _ _; rfl
          congr 1
          · rw [hgrid f]
            refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
            have hlt : i.val + j.val * b < 2 * b ^ 2 := by
              have h1 : (j.val + 1) * b ≤ b * b := Nat.mul_le_mul_right b j.isLt
              nlinarith [i.isLt, pow_two b]
            simp [f, hlt, C, leafMatOfInts]
          · rw [hgrid (fun k => f (b * b + k))]
            refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
            have hlt : b * b + (i.val + j.val * b) < 2 * b ^ 2 := by
              have h1 : (j.val + 1) * b ≤ b * b := Nat.mul_le_mul_right b j.isLt
              nlinarith [i.isLt, pow_two b]
            simp [f, hlt, C, leafMatOfInts]
        exact hsum_split.symm
      rw [hsq_eq]
      exact Finset.sum_sq_le_sq_sum_of_nonneg fun _ _ => Nat.cast_nonneg _
    have htot_eq : ∑ p : Fin (2 * b ^ 2), (ns p).natAbs =
        Prog.tot (Round.nqG (enc0LC q) (Round.gS q) (matToIx hq (Nat.zero_le _) T'.toMat) ω) := by
      unfold Prog.tot
      rw [← Prog.sum_coordOf, k2_pow_eq]
      let g : ℕ → ℕ := fun p => if h : p < 2 * b ^ 2 then (ns ⟨p, h⟩).natAbs else 0
      have hsum_cast : ∑ p : Fin (2 * b ^ 2), (ns p).natAbs = ∑ p : Fin (2 * b ^ 2), g p.val :=
        Finset.sum_congr rfl fun p _ => by simp [g, p.isLt]
      rw [hsum_cast, Fin.sum_univ_eq_sum_range g]
      refine Finset.sum_congr rfl fun p hp => ?_
      have hp' : p < 2 * b ^ 2 := Finset.mem_range.1 hp
      simp only [g, dif_pos hp']
      rfl
    have hdiv_le : (∑ p : Fin (2 * b ^ 2), ((ns p).natAbs : ℝ)) / (2 : ℝ) ^ m ≤ 1 := by
      rw [div_le_one h2m]
      have hcast : ∑ p : Fin (2 * b ^ 2), ((ns p).natAbs : ℝ) =
          ((∑ p : Fin (2 * b ^ 2), (ns p).natAbs : ℕ) : ℝ) := by push_cast; rfl
      rw [hcast, htot_eq]
      exact_mod_cast htot
    unfold fnorm
    calc Real.sqrt (∑ i : Fin b, ∑ j : Fin b, ‖C.toMat i j‖ ^ 2)
        ≤ Real.sqrt (((∑ p : Fin (2 * b ^ 2), ((ns p).natAbs : ℝ)) / (2 : ℝ) ^ m) ^ 2) :=
          Real.sqrt_le_sqrt hsum_sq
      _ = (∑ p : Fin (2 * b ^ 2), ((ns p).natAbs : ℝ)) / (2 : ℝ) ^ m :=
          Real.sqrt_sq (div_nonneg (Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _) h2m.le)
      _ ≤ 1 := hdiv_le
  exact (Net.norm_le_fnorm C.toMat).trans hfn

/-- Sample all `2 * b^2` leaf integer coordinates in `Prog.coordOf` order using exact unbiased
dyadic coin flips. Scratch block: `[base, base + 15)`. -/
def progSampleLeafCoords (bReg mReg tgtReg dstNArr base : ℕ) : RandomProg :=
  let rLim := base
  let rP := base + 1
  let rB2 := base + 2
  let rRow := base + 3
  let rCol := base + 4
  let rPart := base + 5
  let rEnt := base + 6
  let rA := base + 7
  let rE := base + 8
  let rR := base + 9
  let rQ := base + 10
  let rRem := base + 11
  let rU := base + 12
  let randBase := base + 13 -- width 2: base+13, base+14
  let body : RandomProg :=
    .seq (.assign rRow (.mod (.var rP) (.var bReg)))
    (.seq (.assign rCol (.mod (.div (.var rP) (.var bReg)) (.var bReg)))
    (.seq (.assign rPart (.div (.var rP) (.var rB2)))
    (.seq (.assign rEnt (.get (.get (.var tgtReg) (.var rRow)) (.var rCol)))
    (.seq (.ite (.eq (.var rPart) (.const 0))
            (.assign rA (.get (.var rEnt) (.const 0)))
            (.assign rA (.get (.var rEnt) (.const 1))))
    (.seq (.assign rE (.get (.var rEnt) (.const 2)))
    (.seq (.ite (.le (.var rE) (.var mReg))
            (.assign rQ (.shiftL (.var rA) (.sub (.var mReg) (.var rE))))
            (.seq (.assign rR (.sub (.var rE) (.var mReg)))
            (.seq (.assign rQ (.shiftR (.var rA) (.var rR)))
            (.seq (.assign rRem (.sub (.var rA) (.shiftL (.var rQ) (.var rR))))
            (.seq (progRandNat rR rU randBase)
            (.ite (eLt (.var rU) (.var rRem))
              (.assign rQ (.add (.var rQ) (.const 1)))
              .skip))))))
    (.assign dstNArr (.push (.var dstNArr) (.var rQ)))))))))
  .seq (.assign rB2 (.mul (.var bReg) (.var bReg)))
  (.seq (.assign rLim (.mul (.const 2) (.var rB2)))
  (.seq (.assign dstNArr .emptyArr)
    (progForLV rP rLim body)))

lemma progSampleLeafCoords_mods (bReg mReg tgtReg dstNArr base : ℕ) :
    ∀ r ∈ (progSampleLeafCoords bReg mReg tgtReg dstNArr base).mods,
      r = dstNArr ∨ InBlock r base 15 := by
  intro r hr
  revert r hr
  simp only [progSampleLeafCoords, progForLV_mods, progRandNat_mods, Stmt.mods,
    Finset.mem_union, Finset.mem_singleton, Finset.mem_insert, Finset.notMem_empty,
    or_imp, forall_and, forall_eq, IsEmpty.forall_iff, and_true, true_and]
  repeat' (apply And.intro)
  all_goals first | exact Or.inl trivial | exact Or.inl rfl | exact Or.inr ⟨by omega, by omega⟩

/-- Polynomial bit-cost upper bound for `progSampleLeafCoords`. -/
def costSampleLeafCoords (b m bt : ℕ) : ℕ :=
  500 * (b + 1) ^ 4 * (bt + m + 10) + 500 * (b + 1) ^ 2 * (bt + m + 10) ^ 2

private lemma div_two_pow_sub_mul_eq_mod (a : ℤ) (r : ℕ) :
    a - (a / (2 : ℤ) ^ r) * (2 : ℤ) ^ r = a % (2 : ℤ) ^ r := by
  have h := Int.mul_ediv_add_emod a ((2 : ℤ) ^ r)
  linarith

private lemma int_ediv_two_pow_natAbs_le (a : ℤ) (r : ℕ) :
    (a / (2 : ℤ) ^ r).natAbs ≤ a.natAbs := by
  have hpos : (0 : ℤ) < (2 : ℤ) ^ r := by positivity
  have hle1 : (1 : ℤ) ≤ (2 : ℤ) ^ r := by omega
  by_cases hnn : 0 ≤ a
  · have hq0 : 0 ≤ a / (2 : ℤ) ^ r := Int.ediv_nonneg hnn hpos.le
    have hqle : a / (2 : ℤ) ^ r ≤ a := Int.ediv_le_self _ hnn
    omega
  · have hneg : a < 0 := by omega
    have h2' : a ≤ (a / (2 : ℤ) ^ r) * (2 : ℤ) ^ r + (2 : ℤ) ^ r - 1 := by
      have hm := Int.mul_ediv_add_emod a ((2 : ℤ) ^ r)
      have hlt2 := Int.emod_lt_of_pos a hpos
      linarith
    have hqneg : a / (2 : ℤ) ^ r ≤ -1 := by
      by_contra hge
      have hge0 : 0 ≤ a / (2 : ℤ) ^ r := by omega
      have h1' : (a / (2 : ℤ) ^ r) * (2 : ℤ) ^ r ≤ a := by
        have hm := Int.mul_ediv_add_emod a ((2 : ℤ) ^ r)
        have hnn2 := Int.emod_nonneg a (ne_of_gt hpos)
        linarith
      have := mul_nonneg hge0 hpos.le
      linarith
    have hqge : a ≤ a / (2 : ℤ) ^ r := by nlinarith only [h2', hqneg, hle1]
    omega

private lemma progSampleLeafCoords_rnd_lv_spec (mReg base : ℕ) (a : ℤ) (e_v m bt : ℕ)
    (ha_sz : a.natAbs.size + 1 ≤ bt) (he_le : e_v + 1 ≤ bt) (he_sz : e_v.size + 1 ≤ bt)
    (hm_out : OutBlock mReg base 15)
    (P : (ℕ → Val) → Prop)
    (hP_set : ∀ e off, 9 ≤ off → off < 15 → ∀ v, P e → P (envSet e (base + off) v))
    (hP_m : ∀ e, P e → e mReg = valOfNat m) :
    let rA := base + 7; let rE := base + 8; let rR := base + 9; let rQ := base + 10
    let rRem := base + 11; let rU := base + 12; let randBase := base + 13
    LVSpec
      (.ite (.le (.var rE) (.var mReg))
        (.assign rQ (.shiftL (.var rA) (.sub (.var mReg) (.var rE))))
        (.seq (.assign rR (.sub (.var rE) (.var mReg)))
        (.seq (.assign rQ (.shiftR (.var rA) (.var rR)))
        (.seq (.assign rRem (.sub (.var rA) (.shiftL (.var rQ) (.var rR))))
        (.seq (progRandNat rR rU randBase)
        (.ite (eLt (.var rU) (.var rRem))
          (.assign rQ (.add (.var rQ) (.const 1)))
          .skip))))))
      (fun e => P e ∧ e rA = valOfInt a ∧ e rE = valOfNat e_v)
      (fun _ e' => P e' ∧ ∃ up : Bool,
        e' rQ = valOfInt (dyadicFloorOnGrid a e_v m + if up then 1 else 0))
      (fun _ => ((80 * (bt + m + 10) ^ 2 : ℕ) : ENNReal)) := by
  intro rA rE rR rQ rRem rU randBase
  have hms : m.size ≤ m := nat_size_le_self m
  have hmono : Monotone (Nat.cast : ℕ → ENNReal) := fun _ _ h => Nat.cast_le.mpr h
  refine lvSpec_weaken (lvSpec_ite_const (Bg := 4 * (bt + m + 4))
      (Bt := ((10 * (bt + m + 10) : ℕ) : ENNReal))
      (Bf := ((50 * (bt + m + 10) ^ 2 : ℕ) : ENNReal)) ?_ ?_ ?_)
    (fun _ h => h) (fun _ _ _ hp _ => hp) ?_
  · intro e ⟨hP, _, hE⟩
    rw [(evalExpr_le_nat e (.var rE) (.var mReg) e_v m hE (hP_m e hP)).2]
    simp only [evalExpr, hE, hP_m e hP, bitLen_valOfNat]; omega
  · refine lvSpec_of_det (detSpec_last_assign (B := 10 * (bt + m + 10)) ?_)
    intro e ⟨⟨hP, hA, hE⟩, hcond⟩
    have hle : e_v ≤ m := by
      rw [(evalExpr_le_nat e (.var rE) (.var mReg) e_v m hE (hP_m e hP)).1] at hcond
      split_ifs at hcond with h
      · exact h
      · simp at hcond
    obtain ⟨hsub_v, hsub_c⟩ := evalExpr_sub_nat e (.var mReg) (.var rE) m e_v hle (hP_m e hP) hE
    obtain ⟨hsh_v, hsh_c⟩ := evalExpr_shiftL_int e (.var rA) (.sub (.var mReg) (.var rE))
      a (m - e_v) hA hsub_v
    refine ⟨⟨hP_set e 10 (by omega) (by omega) _ hP,
      false, by simp [hsh_v, dyadicFloorOnGrid, hle]⟩, ?_⟩
    rw [hsh_c, hsub_c]
    simp only [evalExpr, hA, hE, hP_m e hP, bitLen_valOfInt, bitLen_valOfNat]; omega
  · apply lvSpec_weaken_const
    · apply lvSpec_step_assign (B₁ := 4 * (bt + m + 4))
        (Mid := fun e => P e ∧ e rA = valOfInt a ∧ ¬ e_v ≤ m ∧ e rR = valOfNat (e_v - m))
      · intro e ⟨⟨hP, hA, hE⟩, hcond⟩
        have hnot : ¬ e_v ≤ m := by
          rw [(evalExpr_le_nat e (.var rE) (.var mReg) e_v m hE (hP_m e hP)).1] at hcond
          split_ifs at hcond with h
          · simp at hcond
          · exact h
        obtain ⟨hv, hc⟩ := evalExpr_sub_nat e (.var rE) (.var mReg) e_v m (by omega) hE (hP_m e hP)
        refine ⟨⟨hP_set e 9 (by omega) (by omega) _ hP,
          by simp [envSet_ne _ (by omega : rA ≠ rR), hA], hnot, by simp [hv]⟩, ?_⟩
        rw [hc]; simp only [evalExpr, hE, hP_m e hP, bitLen_valOfNat]; omega
      apply lvSpec_step_assign (B₁ := 4 * (bt + m + 4))
        (Mid := fun e => P e ∧ e rA = valOfInt a ∧ ¬ e_v ≤ m ∧ e rR = valOfNat (e_v - m) ∧
          e rQ = valOfInt (dyadicFloorOnGrid a e_v m))
      · intro e ⟨hP, hA, hnot, hR⟩
        have hqv : (evalExpr e (.shiftR (.var rA) (.var rR))).1 =
            valOfInt (dyadicFloorOnGrid a e_v m) := by
          simp [evalExpr, hA, hR, valOfInt, valOfNat, dyadicFloorOnGrid, hnot]
        refine ⟨⟨hP_set e 10 (by omega) (by omega) _ hP,
          by simp [envSet_ne _ (by omega : rA ≠ rQ), hA], hnot,
          by simp [envSet_ne _ (by omega : rR ≠ rQ), hR], by simp [hqv]⟩, ?_⟩
        have hrs : (e_v - m).size ≤ bt := le_trans (nat_size_mono (Nat.sub_le _ _)) (by omega)
        simp only [evalExpr, hA, hR, valOfInt, valOfNat, Val.bitLen_int, Int.natAbs_natCast]
        omega
      apply lvSpec_step_assign (B₁ := 10 * (bt + m + 10))
        (Mid := fun e => P e ∧ ¬ e_v ≤ m ∧ e rR = valOfNat (e_v - m) ∧
          e rQ = valOfInt (dyadicFloorOnGrid a e_v m) ∧
          e rRem = valOfNat (dyadicRemOnGrid a e_v m))
      · intro e ⟨hP, hA, hnot, hR, hQ⟩
        set r := e_v - m
        set qv := dyadicFloorOnGrid a e_v m
        have hsh := evalExpr_shiftL_int e (.var rQ) (.var rR) qv r hQ hR
        have hsub := evalExpr_sub_int e (.var rA) (.shiftL (.var rQ) (.var rR))
          a (qv * (2 : ℤ) ^ r) hA hsh.1
        have hrem_eq : a - qv * (2 : ℤ) ^ r = ((dyadicRemOnGrid a e_v m : ℕ) : ℤ) := by
          have hpos : (0 : ℤ) < (2 : ℤ) ^ r := by positivity
          have hnn := Int.emod_nonneg a (ne_of_gt hpos)
          simp only [qv, dyadicFloorOnGrid, dyadicRemOnGrid, hnot, ↓reduceIte]
          rw [div_two_pow_sub_mul_eq_mod, Int.toNat_of_nonneg hnn]
        refine ⟨⟨hP_set e 11 (by omega) (by omega) _ hP, hnot,
          by simp [envSet_ne _ (by omega : rR ≠ rRem), hR],
          by simp [envSet_ne _ (by omega : rQ ≠ rRem), hQ],
          by simp [hsub.1, hrem_eq, valOfInt, valOfNat]⟩, ?_⟩
        rw [hsub.2, hsh.2]
        have hqsz : qv.natAbs.size ≤ bt := by
          have h1 := int_ediv_two_pow_natAbs_le a r
          simp only [qv, dyadicFloorOnGrid, hnot, ↓reduceIte]
          exact le_trans (nat_size_mono h1) (by omega)
        have hqsh : (qv * (2 : ℤ) ^ r).natAbs.size ≤ bt + r := by
          have := int_natAbs_mul_two_pow_size_le qv r; omega
        have hrs : r.size ≤ bt := le_trans (nat_size_mono (Nat.sub_le _ _)) (by omega)
        simp only [evalExpr, hA, hQ, hR, bitLen_valOfInt, bitLen_valOfNat]
        omega
      have hRN := progRandNat_spec rR rU randBase (e_v - m)
        (by omega) (Or.inl (by omega)) (Or.inl (by omega))
      apply lvSpec_step (lvSpec_weaken hRN (fun _ h => h.2.2.1) (fun _ _ _ hp _ => hp) (fun _ _ => le_rfl))
        (Mid := fun e => P e ∧ ¬ e_v ≤ m ∧ e rQ = valOfInt (dyadicFloorOnGrid a e_v m) ∧
          e rRem = valOfNat (dyadicRemOnGrid a e_v m) ∧
          ∃ u < 2 ^ (e_v - m), e rU = valOfNat u)
        (fun e e₁ ⟨hP, hnot, _, hQ, hRem⟩ ⟨u, hu, hU⟩ hfr => by
          have hnotM : ∀ reg, reg ≠ rU → reg ≠ randBase → reg ≠ randBase + 1 →
              reg ∉ (progRandNat rR rU randBase).mods := by
            intro reg h1 h2 h3 hmem
            rw [progRandNat_mods] at hmem
            simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
            omega
          have he₁_eq : e₁ = envSet (envSet (envSet e rU (e₁ rU)) randBase (e₁ randBase))
              (randBase + 1) (e₁ (randBase + 1)) := by
            funext reg
            by_cases h3 : reg = randBase + 1
            · subst h3; simp
            · by_cases h2 : reg = randBase
              · subst h2; simp [envSet_ne _ h3]
              · by_cases h1 : reg = rU
                · subst h1; simp [envSet_ne _ h3, envSet_ne _ h2]
                · rw [envSet_ne _ h3, envSet_ne _ h2, envSet_ne _ h1]
                  exact hfr reg (hnotM reg h1 h2 h3)
          have hP' : P e₁ := by
            rw [he₁_eq]
            exact hP_set _ 14 (by omega) (by omega) _
              (hP_set _ 13 (by omega) (by omega) _ (hP_set _ 12 (by omega) (by omega) _ hP))
          exact ⟨hP', hnot,
            by rw [hfr rQ (hnotM rQ (by omega) (by omega) (by omega)), hQ],
            by rw [hfr rRem (hnotM rRem (by omega) (by omega) (by omega)), hRem], u, hu, hU⟩)
      refine lvSpec_weaken (lvSpec_ite_const (Bg := 10 * (bt + 10))
          (Bt := ((4 * (bt + 10) : ℕ) : ENNReal)) (Bf := ((1 : ℕ) : ENNReal)) ?_ ?_ ?_)
        (fun _ h => h) (fun _ _ _ hp _ => hp) (fun _ _ => le_rfl)
      · intro e ⟨_, _, _, hRem, u, hu, hU⟩
        have hus : u.size ≤ bt := Nat.size_le.mpr (lt_of_lt_of_le hu
          (Nat.pow_le_pow_right (by norm_num) (by omega)))
        have hrems : (dyadicRemOnGrid a e_v m).size ≤ bt :=
          Nat.size_le.mpr (lt_of_lt_of_le (dyadicRemOnGrid_lt a e_v m)
            (Nat.pow_le_pow_right (by norm_num) (by omega)))
        have hu1s : (u + 1).size ≤ bt + 1 := le_trans (nat_size_succ_le u) (by omega)
        simp only [eLt, evalExpr, hU, hRem, valOfNat, Val.bitLen_int, Int.natAbs_natCast,
          Int.natAbs_one, int_natAbs_natCast_add_one, nat_size_one]
        omega
      · refine lvSpec_of_det (detSpec_last_assign (B := 4 * (bt + 10)) ?_)
        intro e ⟨⟨hP, hnot, hQ, _, _, _, _⟩, _⟩
        have hqsz : (dyadicFloorOnGrid a e_v m).natAbs.size ≤ bt := by
          have h1 := int_ediv_two_pow_natAbs_le a (e_v - m)
          simp only [dyadicFloorOnGrid, hnot, ↓reduceIte]
          exact le_trans (nat_size_mono h1) (by omega)
        refine ⟨⟨hP_set e 10 (by omega) (by omega) _ hP,
          true, by simp [evalExpr, hQ, valOfInt]⟩, ?_⟩
        simp only [evalExpr, hQ, valOfInt, Val.bitLen_int, Int.natAbs_one, nat_size_one]
        omega
      · refine lvSpec_weaken (lvSpec_skip _) (fun _ h => h) ?_ (fun _ _ => by simp)
        intro e _ ⟨⟨hPre, _, hQ, _, _, _, _⟩, _⟩ rfl _
        exact ⟨hPre, false, by simpa using hQ⟩
    · have hcr : costRandNat (e_v - m) ≤ 30 * (bt + 1) ^ 2 + 40 := by
        unfold costRandNat
        have : e_v - m ≤ bt := by omega
        nlinarith only [this]
      have hnat : 1 + 4 * (bt + m + 4) + (1 + 4 * (bt + m + 4) +
          (1 + 10 * (bt + m + 10) + (1 + costRandNat (e_v - m) +
            (10 * (bt + 10) + max (4 * (bt + 10)) 1)))) ≤ 50 * (bt + m + 10) ^ 2 := by
        have hmx : max (4 * (bt + 10)) 1 ≤ 4 * (bt + 10) + 1 := by omega
        nlinarith only [hcr, hmx]
      have hcast :
          (1 : ENNReal) + ((4 * (bt + m + 4) : ℕ) : ENNReal) +
            (1 + ((4 * (bt + m + 4) : ℕ) : ENNReal) +
              (1 + ((10 * (bt + m + 10) : ℕ) : ENNReal) +
                (1 + (costRandNat (e_v - m) : ENNReal) +
                  (((10 * (bt + 10) : ℕ) : ENNReal) +
                    max ((4 * (bt + 10) : ℕ) : ENNReal) ((1 : ℕ) : ENNReal))))) =
          ((1 + 4 * (bt + m + 4) + (1 + 4 * (bt + m + 4) +
            (1 + 10 * (bt + m + 10) + (1 + costRandNat (e_v - m) +
              (10 * (bt + 10) + max (4 * (bt + 10)) 1)))) : ℕ) : ENNReal) := by
        rw [← hmono.map_max]; push_cast; ring
      rw [hcast]
      exact Nat.cast_le.mpr hnat
  · intro _ _
    have h1 : ((4 * (bt + m + 4) : ℕ) : ENNReal) +
        max ((10 * (bt + m + 10) : ℕ) : ENNReal) ((50 * (bt + m + 10) ^ 2 : ℕ) : ENNReal) =
        ((4 * (bt + m + 4) + max (10 * (bt + m + 10)) (50 * (bt + m + 10) ^ 2) : ℕ) : ENNReal) := by
      rw [← hmono.map_max]; push_cast; rfl
    rw [h1]
    exact Nat.cast_le.mpr (by
      have hmx : max (10 * (bt + m + 10)) (50 * (bt + m + 10) ^ 2) ≤
          50 * (bt + m + 10) ^ 2 + 10 * (bt + m + 10) := by omega
      nlinarith only [hmx])

private lemma progSampleLeafCoords_body_lv_spec {q : ℕ} (hq : 4095 ≤ q)
    (bReg mReg tgtReg dstNArr base k : ℕ) (T : DyadicMat (2 ^ Depth.bexp q))
    (hk : k < 2 * (2 ^ Depth.bexp q) ^ 2)
    (hb_out : OutBlock bReg base 15) (hm_out : OutBlock mReg base 15)
    (ht_out : OutBlock tgtReg base 15) (hd_out : OutBlock dstNArr base 15)
    (hd_ne_b : dstNArr ≠ bReg) (hd_ne_m : dstNArr ≠ mReg) (hd_ne_t : dstNArr ≠ tgtReg) :
    let b := 2 ^ Depth.bexp q
    let m := Round.gridExp q
    let bt := T.maxBitLen
    let N2 := 2 * b ^ 2
    let rLim := base; let rP := base + 1; let rB2 := base + 2; let rRow := base + 3
    let rCol := base + 4; let rPart := base + 5; let rEnt := base + 6; let rA := base + 7
    let rE := base + 8; let rR := base + 9; let rQ := base + 10; let rRem := base + 11
    let rU := base + 12; let randBase := base + 13
    let T' : DyadicMat (2 ^ Round.bB q 0) :=
      Matrix.reindex (finCongr (congrArg (2 ^ ·) (bB_zero q).symm))
        (finCongr (congrArg (2 ^ ·) (bB_zero q).symm)) T
    let nsOf : (Sec5.LQ (Round.shp q) → Bool) → Fin N2 → ℤ := fun ω p =>
      Round.nqG (enc0LC q) (Round.gS q) (matToIx hq (Nat.zero_le _) T'.toMat) ω
        (Prog.coordOf (Depth.bexp q) p.val)
    let body : RandomProg :=
      .seq (.assign rRow (.mod (.var rP) (.var bReg)))
      (.seq (.assign rCol (.mod (.div (.var rP) (.var bReg)) (.var bReg)))
      (.seq (.assign rPart (.div (.var rP) (.var rB2)))
      (.seq (.assign rEnt (.get (.get (.var tgtReg) (.var rRow)) (.var rCol)))
      (.seq (.ite (.eq (.var rPart) (.const 0))
              (.assign rA (.get (.var rEnt) (.const 0)))
              (.assign rA (.get (.var rEnt) (.const 1))))
      (.seq (.assign rE (.get (.var rEnt) (.const 2)))
      (.seq (.ite (.le (.var rE) (.var mReg))
              (.assign rQ (.shiftL (.var rA) (.sub (.var mReg) (.var rE))))
              (.seq (.assign rR (.sub (.var rE) (.var mReg)))
              (.seq (.assign rQ (.shiftR (.var rA) (.var rR)))
              (.seq (.assign rRem (.sub (.var rA) (.shiftL (.var rQ) (.var rR))))
              (.seq (progRandNat rR rU randBase)
              (.ite (eLt (.var rU) (.var rRem))
                (.assign rQ (.add (.var rQ) (.const 1)))
                .skip))))))
      (.assign dstNArr (.push (.var dstNArr) (.var rQ)))))))))
    let Fix : (ℕ → Val) → Prop := fun env =>
      env bReg = valOfNat b ∧ env mReg = valOfNat m ∧ env tgtReg = valOfDyadicMat T ∧
      env rB2 = valOfNat (b * b) ∧ env rLim = valOfNat N2
    let Pref : ℕ → (ℕ → Val) → Prop := fun j env =>
      ∃ (hj : j ≤ N2) (ω : Sec5.LQ (Round.shp q) → Bool),
        Fix env ∧ env dstNArr = partialRow (fun p => valOfInt (nsOf ω p)) j hj
    LVSpec body
      (fun env => Pref k env ∧ env rP = valOfNat k ∧ env rLim = valOfNat N2)
      (fun _ env' => Pref (k + 1) env')
      (fun _ => ((200 * (b + 1) ^ 2 * (bt + m + 10) + 200 * (bt + m + 10) ^ 2 : ℕ) : ENNReal)) := by
  intro b m bt N2 rLim rP rB2 rRow rCol rPart rEnt rA rE rR rQ rRem rU randBase T' nsOf body Fix Pref
  have hb_pos : 0 < b := by positivity
  have hne : ∀ (reg : ℕ), OutBlock reg base 15 → ∀ off < 15, reg ≠ base + off :=
    fun reg hout off hoff => outBlock_ne_inBlock hout ⟨by omega, by omega⟩
  have hrowT_bl : ∀ r : Fin b, (valOfFinVec valOfDyadicC (T r)).bitLen ≤ 1 + b * (3 * bt + 8) := fun r => by
    have h := bitLen_valOfFinVec_le (fun c => by
      have h1 := bitLen_valOfDyadicC_le (T r c)
      have h2 : (T r c).coordBitLen ≤ bt :=
        Finset.le_sup (f := fun p : Fin b × Fin b => (T p.1 p.2).coordBitLen) (Finset.mem_univ (r, c))
      exact le_trans h1 (by omega : 3 * (T r c).coordBitLen + 7 ≤ 3 * bt + 7))
    rwa [show 1 + (3 * bt + 7) = 3 * bt + 8 by omega] at h
  have hT_bl : (valOfDyadicMat T).bitLen ≤ 1 + b * (2 + b * (3 * bt + 8)) :=
    bitLen_valOfDyadicMat_le T
  let rowOf : Fin N2 → Fin b := fun p => ⟨p.val % b, Nat.mod_lt _ hb_pos⟩
  let colOf : Fin N2 → Fin b := fun p => ⟨(p.val / b) % b, Nat.mod_lt _ hb_pos⟩
  let partOf : Fin N2 → Bool := fun p => decide (p.val / (b * b) ≠ 0)
  let intOf : Fin N2 → ℤ := fun p => if partOf p then (T (rowOf p) (colOf p)).im else (T (rowOf p) (colOf p)).re
  let expOf : Fin N2 → ℕ := fun p => (T (rowOf p) (colOf p)).e
  have hcoord_eq : ∀ p : Fin N2,
      Sec5.coord (matToIx hq (Nat.zero_le _) T'.toMat) (lqOfFin q p) =
        (intOf p : ℝ) / (2 : ℝ) ^ (expOf p) := by
    intro p
    obtain ⟨h1, h2, h3⟩ := lqOfFin_coords q p
    have hlq : lqOfFin q p = (rowOf p, colOf p, partOf p) :=
      Prod.ext (Fin.ext h1) (Prod.ext (Fin.ext h2) h3)
    rw [hlq]
    unfold Sec5.coord
    have hent : matToIx hq (Nat.zero_le _) T'.toMat (rowOf p) (colOf p) =
        (T (rowOf p) (colOf p)).toComplex := by
      simp only [matToIx_apply, DyadicMat.toMat, Matrix.reindex_apply, Matrix.submatrix_apply,
        Matrix.of_apply, finCongr_symm, finCongr_apply, T']
      congr 1; congr 1 <;> exact Fin.ext (ixFin_symm_zero_val hq _)
    rw [hent]
    unfold DyadicC.toComplex intOf expOf
    set c := T (rowOf p) (colOf p)
    have hcast2 : ((2 : ℂ) ^ c.e) = (((2 : ℝ) ^ c.e : ℝ) : ℂ) := by push_cast; rfl
    cases partOf p
    · simp only [Bool.false_eq_true, ↓reduceIte, hcast2, Complex.div_ofReal_re, Complex.add_re,
        Complex.intCast_re, Complex.mul_re, Complex.intCast_im, Complex.I_re, Complex.I_im]
      ring
    · simp only [↓reduceIte, hcast2, Complex.div_ofReal_im, Complex.add_im, Complex.intCast_im,
        Complex.mul_im, Complex.intCast_re, Complex.I_re, Complex.I_im]
      ring
  have hnq_eq : ∀ (ω : Sec5.LQ (Round.shp q) → Bool) (p : Fin N2),
      nsOf ω p = dyadicFloorOnGrid (intOf p) (expOf p) m + if ω (lqOfFin q p) then 1 else 0 := by
    intro ω p
    have hfl := (dyadicFloorOnGrid_eq_floor (intOf p) (expOf p) m).1
    rw [← hcoord_eq p] at hfl
    simp only [nsOf, Round.nqG, lqOfFin, Round.gS, hfl]
    rfl
  have hns_sz : ∀ (ω : Sec5.LQ (Round.shp q) → Bool) (p : Fin N2),
      (valOfInt (nsOf ω p)).bitLen ≤ bt + m + 4 := by
    intro ω p
    rw [hnq_eq ω p]
    have hc : (T (rowOf p) (colOf p)).coordBitLen ≤ bt :=
      Finset.le_sup (f := fun x : Fin b × Fin b => (T x.1 x.2).coordBitLen)
        (Finset.mem_univ (rowOf p, colOf p))
    have hre := dyadicC_re_size_le (T (rowOf p) (colOf p))
    have him := dyadicC_im_size_le (T (rowOf p) (colOf p))
    have hint_sz : (intOf p).natAbs.size + 1 ≤ bt := by
      unfold intOf; split_ifs <;> omega
    have hfl_sz : (dyadicFloorOnGrid (intOf p) (expOf p) m).natAbs.size ≤ bt + m := by
      unfold dyadicFloorOnGrid
      split_ifs with hle
      · have := int_natAbs_mul_two_pow_size_le (intOf p) (m - expOf p); omega
      · have h1 := int_ediv_two_pow_natAbs_le (intOf p) (expOf p - m)
        have := nat_size_mono h1; omega
    have hadd_sz := int_natAbs_add_size_le (dyadicFloorOnGrid (intOf p) (expOf p) m)
      (if ω (lqOfFin q p) then 1 else 0)
    have hbit_sz : (if ω (lqOfFin q p) then (1 : ℤ) else 0).natAbs.size ≤ 1 := by
      cases ω (lqOfFin q p) <;> simp [nat_size_one]
    simp only [bitLen_valOfInt]
    omega
  have hFix_set : ∀ env off, 3 ≤ off → off < 15 → ∀ v, Fix env → Fix (envSet env (base + off) v) := by
    intro env off h3 h15 v ⟨h1, h2, h3', h4, h5⟩
    exact ⟨by simp [envSet_ne _ (hne bReg hb_out off h15), h1],
      by simp [envSet_ne _ (hne mReg hm_out off h15), h2],
      by simp [envSet_ne _ (hne tgtReg ht_out off h15), h3'],
      by simp [envSet_ne _ (by omega : rB2 ≠ base + off), h4],
      by simp [envSet_ne _ (by omega : rLim ≠ base + off), h5]⟩
  have hFix_dst : ∀ env v, Fix env → Fix (envSet env dstNArr v) := by
    intro env v ⟨h1, h2, h3', h4, h5⟩
    exact ⟨by simp [envSet_ne _ hd_ne_b.symm, h1],
      by simp [envSet_ne _ hd_ne_m.symm, h2],
      by simp [envSet_ne _ hd_ne_t.symm, h3'],
      by rw [envSet_ne _ (show rB2 ≠ dstNArr from (hne dstNArr hd_out 2 (by omega)).symm)]; exact h4,
      by rw [envSet_ne _ (show rLim ≠ dstNArr from (hne dstNArr hd_out 0 (by omega)).symm)]; exact h5⟩
  set p : Fin N2 := ⟨k, hk⟩
  set ent := T (rowOf p) (colOf p)
  have hent_b : ent.coordBitLen ≤ bt :=
    Finset.le_sup (f := fun x : Fin b × Fin b => (T x.1 x.2).coordBitLen)
      (Finset.mem_univ (rowOf p, colOf p))
  have hent_re : ent.re.natAbs.size + 1 ≤ bt := le_trans (dyadicC_re_size_le ent) hent_b
  have hent_im : ent.im.natAbs.size + 1 ≤ bt := le_trans (dyadicC_im_size_le ent) hent_b
  have hent_e : ent.e + 1 ≤ bt := le_trans (dyadicC_e_le ent) hent_b
  have hent_es : ent.e.size + 1 ≤ bt := le_trans (dyadicC_e_size_le ent) hent_b
  have hent_bl : (valOfDyadicC ent).bitLen ≤ 3 * bt + 7 := by
    have := bitLen_valOfDyadicC_le ent; omega
  have ha_sz : (intOf p).natAbs.size + 1 ≤ bt := by unfold intOf; split_ifs <;> omega
  have hbs : b.size ≤ b := nat_size_le_self b
  have hb2s : (b * b).size ≤ 2 * b := by have := nat_size_mul_le b b; omega
  have hks : k.size ≤ 2 * b + 2 := by
    have h1 : k.size ≤ N2.size := nat_size_mono (le_of_lt hk)
    have h2 : N2.size ≤ 2 * b + 2 := by
      have hN2eq : N2 = 2 * (b * b) := by simp [N2, pow_two]
      rw [hN2eq]; have := nat_size_two_mul_le (b * b); omega
    omega
  have hdiv_s : (k / b).size ≤ 2 * b + 2 := le_trans (nat_size_mono (Nat.div_le_self _ _)) hks
  have hrows : (rowOf p).val.size ≤ b := le_trans (nat_size_mono (le_of_lt (rowOf p).isLt)) hbs
  have hcols : (colOf p).val.size ≤ b := le_trans (nat_size_mono (le_of_lt (colOf p).isLt)) hbs
  have hpart_val : k / (b * b) = if partOf p then 1 else 0 := by
    have hk' : k < 2 * (b * b) := by simpa only [b, sq] using hk
    have hlt : k / (b * b) < 2 := by
      rw [Nat.div_lt_iff_lt_mul (by positivity)]
      omega
    unfold partOf
    have h01 : k / (b * b) = 0 ∨ k / (b * b) = 1 := by
      have : ∀ d : ℕ, d < 2 → d = 0 ∨ d = 1 := by omega
      exact this _ hlt
    rcases h01 with h0 | h0 <;> simp [p, h0]
  have hpart_sz : (k / (b * b)).size ≤ 1 := by
    rw [hpart_val]; split_ifs <;> simp [nat_size_one]
  set B_body : ℕ := 200 * (b + 1) ^ 2 * (bt + m + 10) + 200 * (bt + m + 10) ^ 2
  apply lvSpec_weaken_const
  · apply lvSpec_step_assign (B₁ := 10 * (b + 2) ^ 2)
      (Mid := fun e => Pref k e ∧ e rP = valOfNat k ∧ e rRow = valOfNat (rowOf p).val)
    · intro e ⟨⟨hk', ω, hF, hArr⟩, hP, _⟩
      refine ⟨⟨⟨hk', ω, hFix_set e 3 (by omega) (by omega) _ hF,
          by rw [envSet_ne _ (hne dstNArr hd_out 3 (by omega)), hArr]⟩,
        by simp [envSet_ne _ (by omega : rP ≠ rRow), hP],
        by simp [evalExpr, hP, hF.1, valOfNat, rowOf]; rfl⟩, ?_⟩
      simp only [evalExpr, hP, hF.1, valOfNat, Val.bitLen_int, Int.natAbs_natCast]
      nlinarith only [hks, hbs]
    apply lvSpec_step_assign (B₁ := 20 * (b + 2) ^ 2)
      (Mid := fun e => Pref k e ∧ e rP = valOfNat k ∧ e rRow = valOfNat (rowOf p).val ∧
        e rCol = valOfNat (colOf p).val)
    · intro e ⟨⟨hk', ω, hF, hArr⟩, hP, hRow⟩
      have hcol_v : (evalExpr e (.mod (.div (.var rP) (.var bReg)) (.var bReg))).1 =
          valOfNat (colOf p).val := by
        simp only [evalExpr, hP, hF.1, valOfNat, colOf]; rfl
      refine ⟨⟨⟨hk', ω, hFix_set e 4 (by omega) (by omega) _ hF,
          by rw [envSet_ne _ (hne dstNArr hd_out 4 (by omega)), hArr]⟩,
        by simp [envSet_ne _ (by omega : rP ≠ rCol), hP],
        by simp [envSet_ne _ (by omega : rRow ≠ rCol), hRow], by simp [hcol_v]⟩, ?_⟩
      simp only [evalExpr, hP, hF.1, valOfNat, Val.bitLen_int, Int.natAbs_natCast,
        int_natAbs_natCast_ediv]
      nlinarith only [hks, hbs, hdiv_s]
    apply lvSpec_step_assign (B₁ := 15 * (b + 2) ^ 2)
      (Mid := fun e => Pref k e ∧ e rRow = valOfNat (rowOf p).val ∧
        e rCol = valOfNat (colOf p).val ∧ e rPart = valOfNat (k / (b * b)))
    · intro e ⟨⟨hk', ω, hF, hArr⟩, hP, hRow, hCol⟩
      have hp_v : (evalExpr e (.div (.var rP) (.var rB2))).1 = valOfNat (k / (b * b)) := by
        simp only [evalExpr, hP, hF.2.2.2.1, valOfNat]; rfl
      refine ⟨⟨⟨hk', ω, hFix_set e 5 (by omega) (by omega) _ hF,
          by rw [envSet_ne _ (hne dstNArr hd_out 5 (by omega)), hArr]⟩,
        by simp [envSet_ne _ (by omega : rRow ≠ rPart), hRow],
        by simp [envSet_ne _ (by omega : rCol ≠ rPart), hCol], by simp [hp_v]⟩, ?_⟩
      simp only [evalExpr, hP, hF.2.2.2.1, valOfNat, Val.bitLen_int, Int.natAbs_natCast]
      nlinarith only [hks, hb2s]
    apply lvSpec_step_assign (B₁ := 20 * (b + 1) ^ 2 * (bt + 10))
      (Mid := fun e => Pref k e ∧ e rPart = valOfNat (k / (b * b)) ∧
        e rEnt = valOfDyadicC ent)
    · intro e ⟨⟨hk', ω, hF, hArr⟩, hRow, hCol, hPart⟩
      obtain ⟨hv1, hc1⟩ := evalExpr_get_valOfDyadicMat T e (.var tgtReg) (.var rRow)
        (rowOf p).isLt hF.2.2.1 hRow
      obtain ⟨hv2, hc2⟩ := evalExpr_get_valOfFinVec valOfDyadicC (T (rowOf p)) e
        (.get (.var tgtReg) (.var rRow)) (.var rCol) (colOf p).isLt hv1 hCol
      refine ⟨⟨⟨hk', ω, hFix_set e 6 (by omega) (by omega) _ hF,
          by rw [envSet_ne _ (hne dstNArr hd_out 6 (by omega)), hArr]⟩,
        by simp [envSet_ne _ (by omega : rPart ≠ rEnt), hPart], by simp [hv2, ent]⟩, ?_⟩
      rw [hc2, hc1]
      have hrm := hrowT_bl (rowOf p)
      simp only [evalExpr, hF.2.2.1, hRow, hCol, bitLen_valOfNat]
      nlinarith only [hT_bl, hrm, hrows, hcols]
    have hIteA : LVSpec
        (.ite (.eq (.var rPart) (.const 0))
          (.assign rA (.get (.var rEnt) (.const 0)))
          (.assign rA (.get (.var rEnt) (.const 1))))
        (fun e => Pref k e ∧ e rPart = valOfNat (k / (b * b)) ∧ e rEnt = valOfDyadicC ent)
        (fun _ e' => Pref k e' ∧ e' rEnt = valOfDyadicC ent ∧ e' rA = valOfInt (intOf p))
        (fun _ => ((10 + max (6 * bt + 20) (6 * bt + 22) : ℕ) : ENNReal)) := by
      refine lvSpec_weaken (lvSpec_ite_const (Bg := 10)
          (Bt := ((6 * bt + 20 : ℕ) : ENNReal)) (Bf := ((6 * bt + 22 : ℕ) : ENNReal)) ?_ ?_ ?_)
        (fun _ h => h) (fun _ _ _ hp _ => hp)
        (fun _ _ => by
          rw [← (show Monotone (Nat.cast : ℕ → ENNReal) from fun _ _ h => Nat.cast_le.mpr h).map_max]
          push_cast; rfl)
      · intro e ⟨_, hPart, _⟩
        simp only [evalExpr, hPart, valOfNat, Val.bitLen_int, Int.natAbs_natCast,
          Int.natAbs_zero, Nat.size_zero]
        omega
      · refine lvSpec_of_det (detSpec_last_assign (B := 6 * bt + 20) ?_)
        intro e ⟨⟨⟨hk', ω, hF, hArr⟩, hPart, hEnt⟩, hcond⟩
        have hp0 : partOf p = false := by
          simp only [evalExpr, hPart, valOfNat, hpart_val] at hcond
          cases hpv : partOf p
          · rfl
          · rw [hpv] at hcond; simp at hcond
        obtain ⟨hv, hc⟩ := evalExpr_get_valOfDyadicC_0 e (.var rEnt) ent hEnt
        refine ⟨⟨⟨hk', ω, hFix_set e 7 (by omega) (by omega) _ hF,
            by rw [envSet_ne _ (hne dstNArr hd_out 7 (by omega)), hArr]⟩,
          by simp [envSet_ne _ (by omega : rEnt ≠ rA), hEnt],
          by simp [hv, intOf, ent, hp0]⟩, ?_⟩
        rw [hc]; simp only [evalExpr, hEnt]; omega
      · refine lvSpec_of_det (detSpec_last_assign (B := 6 * bt + 22) ?_)
        intro e ⟨⟨⟨hk', ω, hF, hArr⟩, hPart, hEnt⟩, hcond⟩
        have hp1 : partOf p = true := by
          simp only [evalExpr, hPart, valOfNat, hpart_val] at hcond
          cases hpv : partOf p
          · rw [hpv] at hcond; simp at hcond
          · rfl
        obtain ⟨hv, hc⟩ := evalExpr_get_valOfDyadicC_1 e (.var rEnt) ent hEnt
        refine ⟨⟨⟨hk', ω, hFix_set e 7 (by omega) (by omega) _ hF,
            by rw [envSet_ne _ (hne dstNArr hd_out 7 (by omega)), hArr]⟩,
          by simp [envSet_ne _ (by omega : rEnt ≠ rA), hEnt],
          by simp [hv, intOf, ent, hp1]⟩, ?_⟩
        rw [hc]; simp only [evalExpr, hEnt]; omega
    apply lvSpec_step hIteA
      (Mid := fun e => Pref k e ∧ e rEnt = valOfDyadicC ent ∧ e rA = valOfInt (intOf p))
      (fun _ _ _ hp _ => hp)
    apply lvSpec_step_assign (B₁ := 6 * bt + 24)
      (Mid := fun e => Pref k e ∧ e rA = valOfInt (intOf p) ∧ e rE = valOfNat (expOf p))
    · intro e ⟨⟨hk', ω, hF, hArr⟩, hEnt, hA⟩
      obtain ⟨hv, hc⟩ := evalExpr_get_valOfDyadicC_2 e (.var rEnt) ent hEnt
      refine ⟨⟨⟨hk', ω, hFix_set e 8 (by omega) (by omega) _ hF,
          by rw [envSet_ne _ (hne dstNArr hd_out 8 (by omega)), hArr]⟩,
        by simp [envSet_ne _ (by omega : rA ≠ rE), hA], by simp [hv, expOf, ent]⟩, ?_⟩
      rw [hc]; simp only [evalExpr, hEnt]; omega
    have hIteRnd := progSampleLeafCoords_rnd_lv_spec mReg base (intOf p) (expOf p) m bt
      ha_sz hent_e hent_es hm_out (Pref k)
      (fun e off h9 h15 v ⟨hk', ω, hF, hArr⟩ =>
        ⟨hk', ω, hFix_set e off (by omega) h15 v hF,
         by rw [envSet_ne _ (hne dstNArr hd_out off h15), hArr]⟩)
      (fun e ⟨_, _, hF, _⟩ => hF.2.1)
    apply lvSpec_step hIteRnd
      (Mid := fun e => Pref k e ∧ ∃ up : Bool,
        e rQ = valOfInt (dyadicFloorOnGrid (intOf p) (expOf p) m + if up then 1 else 0))
      (fun _ _ _ hp _ => hp)
    refine lvSpec_of_det (detSpec_last_assign (B := 20 * (b + 1) ^ 2 * (bt + m + 10)) ?_)
    intro e ⟨⟨hk', ω, hF, hArr⟩, up, hQ⟩
    let ω' : Sec5.LQ (Round.shp q) → Bool := Function.update ω (lqOfFin q p) up
    have hagree : partialRow (fun x => valOfInt (nsOf ω x)) k hk' =
        partialRow (fun x => valOfInt (nsOf ω' x)) k hk' := by
      simp only [partialRow]
      congr 1
      apply List.ext_getElem
      · simp
      · intro j hj1 hj2
        have hj : j < k := by simpa using hj1
        have hjN : j < N2 := lt_trans hj hk
        simp only [List.getElem_ofFn]
        have hne_p : (⟨j, hjN⟩ : Fin N2) ≠ p :=
          Fin.ne_of_val_ne (by dsimp only [p]; omega)
        have hlq_ne : lqOfFin q ⟨j, hjN⟩ ≠ lqOfFin q p :=
          fun heq => hne_p ((lqEquiv q).injective heq)
        simp only [hnq_eq, ω', Function.update_of_ne hlq_ne]
    rw [hagree] at hArr
    have hQ' : (evalExpr e (.var rQ)).1 = valOfInt (nsOf ω' p) := by
      simp [evalExpr, hQ, hnq_eq, ω']
    obtain ⟨hv, hc⟩ := evalExpr_push_partialRow (fun x => valOfInt (nsOf ω' x)) hk e
      (.var dstNArr) (.var rQ) hArr hQ'
    refine ⟨⟨hk, ω', hFix_dst e _ hF, by simp [hv]⟩, ?_⟩
    rw [hc]
    have hpr := bitLen_partialRow_le (fun x => valOfInt (nsOf ω' x)) k hk' (hns_sz ω')
    have hql := hns_sz ω' p
    have hk_le : k ≤ 2 * (b + 1) ^ 2 := by
      have hsq : b ^ 2 ≤ (b + 1) ^ 2 := Nat.pow_le_pow_left (by omega) 2
      have hk' : k < 2 * b ^ 2 := hk
      omega
    have hpr_le : (partialRow (fun x => valOfInt (nsOf ω' x)) k hk').bitLen ≤
        1 + 2 * ((b + 1) ^ 2 * (bt + m + 10)) := by
      have hm1 : k * (1 + (bt + m + 4)) ≤ (2 * (b + 1) ^ 2) * (bt + m + 10) :=
        Nat.mul_le_mul hk_le (by omega)
      have heq : (2 * (b + 1) ^ 2) * (bt + m + 10) = 2 * ((b + 1) ^ 2 * (bt + m + 10)) := by ring
      omega
    have hql_le : (valOfInt (nsOf ω' p)).bitLen ≤ (b + 1) ^ 2 * (bt + m + 10) := by
      have h1 : bt + m + 4 ≤ bt + m + 10 := by omega
      have h2 : bt + m + 10 ≤ (b + 1) ^ 2 * (bt + m + 10) :=
        Nat.le_mul_of_pos_left _ (Nat.pow_pos (Nat.succ_pos b))
      omega
    have hpos1 : 1 ≤ (b + 1) ^ 2 * (bt + m + 10) :=
      Nat.one_le_of_lt (Nat.mul_pos (Nat.pow_pos (Nat.succ_pos b)) (by omega))
    have hQ'' : e rQ = valOfInt (nsOf ω' p) := hQ'
    have hp_eq : (⟨k, hk⟩ : Fin N2) = p := rfl
    have h20M : 20 * (b + 1) ^ 2 * (bt + m + 10) = 20 * ((b + 1) ^ 2 * (bt + m + 10)) := by ring
    simp only [evalExpr, hArr, hQ'', hp_eq]
    omega
  · have hnat : 1 + 10 * (b + 2) ^ 2 + (1 + 20 * (b + 2) ^ 2 + (1 + 15 * (b + 2) ^ 2 +
        (1 + 20 * (b + 1) ^ 2 * (bt + 10) + (1 + (10 + max (6 * bt + 20) (6 * bt + 22)) +
          (1 + (6 * bt + 24) + (1 + 80 * (bt + m + 10) ^ 2 +
            20 * (b + 1) ^ 2 * (bt + m + 10))))))) ≤ B_body := by
      have hmx : max (6 * bt + 20) (6 * bt + 22) = 6 * bt + 22 := by omega
      set P1 := (b + 1) ^ 2 * (bt + m + 10)
      set P2 := (bt + m + 10) ^ 2
      have hb2 : (b + 2) ^ 2 ≤ 4 * (b + 1) ^ 2 := by
        have hle : b + 2 ≤ 2 * (b + 1) := by omega
        calc (b + 2) ^ 2 ≤ (2 * (b + 1)) ^ 2 := Nat.pow_le_pow_left hle 2
          _ = 4 * (b + 1) ^ 2 := by ring
      have h45 : 45 * (b + 2) ^ 2 ≤ 18 * P1 := by
        have h1 : 45 * (b + 2) ^ 2 ≤ 180 * (b + 1) ^ 2 := by omega
        have h2 : 10 * (b + 1) ^ 2 ≤ P1 := by
          dsimp only [P1]; rw [mul_comm]; exact Nat.mul_le_mul_left _ (by omega)
        omega
      have h20 : (b + 1) ^ 2 * (bt + 10) ≤ P1 := Nat.mul_le_mul_left _ (by omega)
      have hbt1 : 12 * bt + 62 ≤ 12 * P1 := by
        have : bt + m + 10 ≤ P1 := Nat.le_mul_of_pos_left _ (Nat.pow_pos (Nat.succ_pos b))
        omega
      have hP1 : 1 ≤ P1 :=
        Nat.one_le_of_lt (Nat.mul_pos (Nat.pow_pos (Nat.succ_pos b)) (by omega))
      dsimp only [B_body]
      have hB : 200 * (b + 1) ^ 2 * (bt + m + 10) + 200 * (bt + m + 10) ^ 2 =
          200 * P1 + 200 * P2 := by dsimp only [P1, P2]; ring
      have h20a : 20 * (b + 1) ^ 2 * (bt + 10) ≤ 20 * P1 := by
        have : 20 * (b + 1) ^ 2 * (bt + 10) = 20 * ((b + 1) ^ 2 * (bt + 10)) := by ring
        omega
      have h20b : 20 * (b + 1) ^ 2 * (bt + m + 10) = 20 * P1 := by dsimp only [P1]; ring
      have h80 : 80 * (bt + m + 10) ^ 2 = 80 * P2 := rfl
      omega
    have hcast_tot :
        (1 : ENNReal) + ((10 * (b + 2) ^ 2 : ℕ) : ENNReal) +
          (1 + ((20 * (b + 2) ^ 2 : ℕ) : ENNReal) +
            (1 + ((15 * (b + 2) ^ 2 : ℕ) : ENNReal) +
              (1 + ((20 * (b + 1) ^ 2 * (bt + 10) : ℕ) : ENNReal) +
                (1 + ((10 + max (6 * bt + 20) (6 * bt + 22) : ℕ) : ENNReal) +
                  (1 + ((6 * bt + 24 : ℕ) : ENNReal) +
                    (1 + ((80 * (bt + m + 10) ^ 2 : ℕ) : ENNReal) +
                      ((20 * (b + 1) ^ 2 * (bt + m + 10) : ℕ) : ENNReal))))))) =
        ((1 + 10 * (b + 2) ^ 2 + (1 + 20 * (b + 2) ^ 2 + (1 + 15 * (b + 2) ^ 2 +
          (1 + 20 * (b + 1) ^ 2 * (bt + 10) + (1 + (10 + max (6 * bt + 20) (6 * bt + 22)) +
            (1 + (6 * bt + 24) + (1 + 80 * (bt + m + 10) ^ 2 +
              20 * (b + 1) ^ 2 * (bt + m + 10))))))) : ℕ) : ENNReal) := by
      push_cast; rfl
    rw [hcast_tot]
    exact Nat.cast_le.mpr hnat

private lemma progSampleLeafCoords_lv_spec {q : ℕ} (hq : 4095 ≤ q)
    (bReg mReg tgtReg dstNArr base : ℕ) (T : DyadicMat (2 ^ Depth.bexp q))
    (hb_out : OutBlock bReg base 15) (hm_out : OutBlock mReg base 15)
    (ht_out : OutBlock tgtReg base 15) (hd_out : OutBlock dstNArr base 15)
    (hd_ne_b : dstNArr ≠ bReg) (hd_ne_m : dstNArr ≠ mReg) (hd_ne_t : dstNArr ≠ tgtReg) :
    let b := 2 ^ Depth.bexp q
    let m := Round.gridExp q
    let T' : DyadicMat (2 ^ Round.bB q 0) :=
      Matrix.reindex (finCongr (congrArg (2 ^ ·) (bB_zero q).symm))
        (finCongr (congrArg (2 ^ ·) (bB_zero q).symm)) T
    let nsOf : (Sec5.LQ (Round.shp q) → Bool) → Fin (2 * b ^ 2) → ℤ := fun ω p =>
      Round.nqG (enc0LC q) (Round.gS q) (matToIx hq (Nat.zero_le _) T'.toMat) ω
        (Prog.coordOf (Depth.bexp q) p.val)
    LVSpec (progSampleLeafCoords bReg mReg tgtReg dstNArr base)
      (fun env => env bReg = valOfNat b ∧ env mReg = valOfNat m ∧ env tgtReg = valOfDyadicMat T)
      (fun _ env' => ∃ ω : Sec5.LQ (Round.shp q) → Bool,
        env' dstNArr = valOfFinVec valOfInt (nsOf ω))
      (fun _ => (costSampleLeafCoords b m T.maxBitLen : ENNReal)) := by
  intro b m T' nsOf
  unfold progSampleLeafCoords
  let rLim := base; set rP := base + 1; set rB2 := base + 2; set rRow := base + 3
  set rCol := base + 4; set rPart := base + 5; set rEnt := base + 6; set rA := base + 7
  set rE := base + 8; set rR := base + 9; set rQ := base + 10; set rRem := base + 11
  set rU := base + 12; set randBase := base + 13
  set bt := T.maxBitLen
  let N2 := 2 * b ^ 2
  have hb_pos : 0 < b := Nat.pow_pos (by decide)
  have hne : ∀ (reg : ℕ), OutBlock reg base 15 → ∀ off < 15, reg ≠ base + off :=
    fun reg hout off hoff => outBlock_ne_inBlock hout ⟨by omega, by omega⟩
  set body : RandomProg :=
    .seq (.assign rRow (.mod (.var rP) (.var bReg)))
    (.seq (.assign rCol (.mod (.div (.var rP) (.var bReg)) (.var bReg)))
    (.seq (.assign rPart (.div (.var rP) (.var rB2)))
    (.seq (.assign rEnt (.get (.get (.var tgtReg) (.var rRow)) (.var rCol)))
    (.seq (.ite (.eq (.var rPart) (.const 0))
            (.assign rA (.get (.var rEnt) (.const 0)))
            (.assign rA (.get (.var rEnt) (.const 1))))
    (.seq (.assign rE (.get (.var rEnt) (.const 2)))
    (.seq (.ite (.le (.var rE) (.var mReg))
            (.assign rQ (.shiftL (.var rA) (.sub (.var mReg) (.var rE))))
            (.seq (.assign rR (.sub (.var rE) (.var mReg)))
            (.seq (.assign rQ (.shiftR (.var rA) (.var rR)))
            (.seq (.assign rRem (.sub (.var rA) (.shiftL (.var rQ) (.var rR))))
            (.seq (progRandNat rR rU randBase)
            (.ite (eLt (.var rU) (.var rRem))
              (.assign rQ (.add (.var rQ) (.const 1)))
              .skip))))))
    (.assign dstNArr (.push (.var dstNArr) (.var rQ)))))))))
  set Fix : (ℕ → Val) → Prop := fun env =>
    env bReg = valOfNat b ∧ env mReg = valOfNat m ∧ env tgtReg = valOfDyadicMat T ∧
    env rB2 = valOfNat (b * b) ∧ env rLim = valOfNat N2
  have hFix_dst : ∀ env v, Fix env → Fix (envSet env dstNArr v) := by
    intro env v ⟨h1, h2, h3', h4, h5⟩
    exact ⟨by simp [envSet_ne _ hd_ne_b.symm, h1],
      by simp [envSet_ne _ hd_ne_m.symm, h2],
      by simp [envSet_ne _ hd_ne_t.symm, h3'],
      by rw [envSet_ne _ (show rB2 ≠ dstNArr from (hne dstNArr hd_out 2 (by omega)).symm)]; exact h4,
      by rw [envSet_ne _ (show rLim ≠ dstNArr from (hne dstNArr hd_out 0 (by omega)).symm)]; exact h5⟩
  set Pref : ℕ → (ℕ → Val) → Prop := fun k env =>
    ∃ (hk : k ≤ N2) (ω : Sec5.LQ (Round.shp q) → Bool),
      Fix env ∧ env dstNArr = partialRow (fun p => valOfInt (nsOf ω p)) k hk
  set B_body : ℕ := 200 * (b + 1) ^ 2 * (bt + m + 10) + 200 * (bt + m + 10) ^ 2
  have hBodyLV : ∀ k, k < N2 →
      LVSpec body
        (fun env => Pref k env ∧ env rP = valOfNat k ∧ env rLim = valOfNat N2)
        (fun _ env' => Pref (k + 1) env')
        (fun _ => (B_body : ENNReal)) := fun k hk =>
    progSampleLeafCoords_body_lv_spec hq bReg mReg tgtReg dstNArr base k T hk
      hb_out hm_out ht_out hd_out hd_ne_b hd_ne_m hd_ne_t
  -- Complete `LVSpec` proof for `progSampleLeafCoords`
  have hrP_notin : rP ∉ body.mods := by
    intro hmem
    have hdn := hne dstNArr hd_out 1 (by omega)
    simp only [body, progRandNat_mods, Stmt.mods, Finset.mem_union, Finset.mem_singleton,
      Finset.mem_insert, Finset.notMem_empty, or_false, false_or] at hmem
    omega
  have hrLim_notin : rLim ∉ body.mods := by
    intro hmem
    have hdn := hne dstNArr hd_out 0 (by omega)
    simp only [body, progRandNat_mods, Stmt.mods, Finset.mem_union, Finset.mem_singleton,
      Finset.mem_insert, Finset.notMem_empty, or_false, false_or] at hmem
    omega
  have hPref_rP : ∀ i env v, Pref i env → Pref i (envSet env rP v) := by
    intro i env v ⟨hi, ω, ⟨h1, h2, h3, h4, h5⟩, hArr⟩
    exact ⟨hi, ω, ⟨by rw [envSet_ne _ (hne bReg hb_out 1 (by omega)), h1],
      by rw [envSet_ne _ (hne mReg hm_out 1 (by omega)), h2],
      by rw [envSet_ne _ (hne tgtReg ht_out 1 (by omega)), h3],
      by simp [envSet_ne _ (by omega : rB2 ≠ rP), h4],
      by simp [envSet_ne _ (by omega : rLim ≠ rP), h5]⟩,
      by rw [envSet_ne _ (hne dstNArr hd_out 1 (by omega)), hArr]⟩
  have hForLV := lvSpec_forR_const rP rLim N2 body Pref (B_body : ENNReal)
    (by omega) hrP_notin hrLim_notin hPref_rP hBodyLV
  apply lvSpec_weaken_const
  · apply lvSpec_step_assign (B₁ := 4 * (b + 2) ^ 2)
      (Mid := fun e => e bReg = valOfNat b ∧ e mReg = valOfNat m ∧ e tgtReg = valOfDyadicMat T ∧
        e rB2 = valOfNat (b * b))
    · intro e ⟨h1, h2, h3⟩
      have hbs : b.size ≤ b := nat_size_le_self b
      refine ⟨⟨by rw [envSet_ne _ (hne bReg hb_out 2 (by omega)), h1],
        by rw [envSet_ne _ (hne mReg hm_out 2 (by omega)), h2],
        by rw [envSet_ne _ (hne tgtReg ht_out 2 (by omega)), h3],
        by rw [envSet_self]; simp [evalExpr, h1, valOfNat]⟩, ?_⟩
      simp only [evalExpr, h1, valOfNat, Val.bitLen_int, Int.natAbs_natCast]
      nlinarith only [hbs]
    apply lvSpec_step_assign (B₁ := 10 * (b + 2))
      (Mid := fun e => Fix e)
    · intro e ⟨h1, h2, h3, h4⟩
      have hb2s : (b * b).size ≤ 2 * b := by have := nat_size_mul_le b b; have := nat_size_le_self b; omega
      have h2i : (Int.natAbs 2).size = 2 := by decide
      have hb0 : bReg ≠ rLim := by have := hne bReg hb_out 0 (by omega); omega
      have hm0 : mReg ≠ rLim := by have := hne mReg hm_out 0 (by omega); omega
      have ht0 : tgtReg ≠ rLim := by have := hne tgtReg ht_out 0 (by omega); omega
      refine ⟨⟨by rw [envSet_ne _ hb0, h1],
        by rw [envSet_ne _ hm0, h2],
        by rw [envSet_ne _ ht0, h3],
        by rw [envSet_ne _ (by omega : rB2 ≠ rLim), h4],
        by rw [envSet_self]; simp [evalExpr, h4, valOfNat, N2, pow_two]⟩, ?_⟩
      simp only [evalExpr, h4, valOfNat, Val.bitLen_int, Int.natAbs_natCast,
        int_natAbs_ofNat_eq, nat_size_two, h2i]; omega
    apply lvSpec_step_assign (B₁ := 2)
      (Mid := fun e => Pref 0 e ∧ e rLim = valOfNat N2)
    · intro e hF
      have hd0 : dstNArr ≠ rLim := hne dstNArr hd_out 0 (by omega)
      refine ⟨⟨⟨Nat.zero_le _, fun _ => false, hFix_dst e _ hF, by simp [evalExpr, partialRow]⟩,
        by rw [envSet_ne _ hd0.symm, hF.2.2.2.2]⟩,
        by simp [evalExpr]⟩
    refine lvSpec_weaken hForLV (fun _ h => h) ?_ (fun _ _ => le_rfl)
    intro _ e' _ ⟨⟨_, ω, _, hArr⟩, _, _⟩ _
    refine ⟨ω, ?_⟩
    rw [hArr]
    simp only [partialRow, valOfFinVec, N2]
    congr 1; apply List.ext_getElem <;> simp
  · have hN2s : N2.size ≤ 2 * b + 2 := by
      have hN2eq : N2 = 2 * (b * b) := by simp [N2, pow_two]
      have hb2s : (b * b).size ≤ 2 * b := by have := nat_size_mul_le b b; have := nat_size_le_self b; omega
      rw [hN2eq]; have := nat_size_two_mul_le (b * b); omega
    have hnat : 1 + 4 * (b + 2) ^ 2 + (1 + 10 * (b + 2) + (1 + 2 +
        ((1 + 2 + (5 * N2.size + 17)) +
          N2 * (B_body + (5 * N2.size + 17 + 1 + (2 * N2.size + 10)))))) ≤
        costSampleLeafCoords b m bt := by
      set P1 := (b + 1) ^ 2 * (bt + m + 10)
      set Q1 := (b + 1) ^ 4 * (bt + m + 10)
      set Q2 := (b + 1) ^ 2 * (bt + m + 10) ^ 2
      have hN2_le : N2 ≤ 2 * (b + 1) ^ 2 := by
        have h1 : b ^ 2 ≤ (b + 1) ^ 2 := Nat.pow_le_pow_left (by omega) 2
        dsimp only [N2]; omega
      have hstep : B_body + (5 * N2.size + 17 + 1 + (2 * N2.size + 10)) ≤
          220 * (b + 1) ^ 2 * (bt + m + 10) + 200 * (bt + m + 10) ^ 2 := by
        have h1 : 7 * N2.size + 28 ≤ 20 * (b + 1) ^ 2 :=
          (fun x y (hx : 0 < x) (hy : y ≤ 2 * x + 2) => by nlinarith only [hx, hy] :
            ∀ x y : ℕ, 0 < x → y ≤ 2 * x + 2 → 7 * y + 28 ≤ 20 * (x + 1) ^ 2) b N2.size hb_pos hN2s
        have h2 : (b + 1) ^ 2 ≤ P1 := Nat.le_mul_of_pos_right _ (by omega)
        have h200 : 200 * (b + 1) ^ 2 * (bt + m + 10) = 200 * P1 := by dsimp only [P1]; ring
        have h220 : 220 * (b + 1) ^ 2 * (bt + m + 10) = 220 * P1 := by dsimp only [P1]; ring
        dsimp only [B_body]; omega
      have hmul : N2 * (B_body + (5 * N2.size + 17 + 1 + (2 * N2.size + 10))) ≤
          440 * Q1 + 400 * Q2 := by
        calc N2 * (B_body + (5 * N2.size + 17 + 1 + (2 * N2.size + 10)))
            ≤ (2 * (b + 1) ^ 2) * (220 * (b + 1) ^ 2 * (bt + m + 10) + 200 * (bt + m + 10) ^ 2) :=
              Nat.mul_le_mul hN2_le hstep
          _ = 440 * Q1 + 400 * Q2 := by dsimp only [Q1, Q2]; ring
      have hmisc : 1 + 4 * (b + 2) ^ 2 + (1 + 10 * (b + 2) + (1 + 2 + (1 + 2 + (5 * N2.size + 17)))) ≤
          60 * Q1 := by
        have h2 : 1 + 4 * (b + 2) ^ 2 + (1 + 10 * (b + 2) + (1 + 2 + (1 + 2 + (5 * N2.size + 17)))) ≤
            60 * (b + 1) ^ 2 :=
          (fun x y (hx : 0 < x) (hy : y ≤ 2 * x + 2) => by nlinarith only [hx, hy] :
            ∀ x y : ℕ, 0 < x → y ≤ 2 * x + 2 →
              1 + 4 * (x + 2) ^ 2 + (1 + 10 * (x + 2) + (1 + 2 + (1 + 2 + (5 * y + 17)))) ≤
                60 * (x + 1) ^ 2) b N2.size hb_pos hN2s
        have h3 : (b + 1) ^ 2 ≤ (b + 1) ^ 4 := Nat.pow_le_pow_right (by omega) (by decide)
        have h4 : (b + 1) ^ 4 ≤ Q1 := Nat.le_mul_of_pos_right _ (by omega)
        omega
      unfold costSampleLeafCoords
      have hC : 500 * (b + 1) ^ 4 * (bt + m + 10) + 500 * (b + 1) ^ 2 * (bt + m + 10) ^ 2 =
          500 * Q1 + 500 * Q2 := by dsimp only [Q1, Q2]; ring
      omega
    have hcast_end :
        (1 : ENNReal) + ((4 * (b + 2) ^ 2 : ℕ) : ENNReal) +
          (1 + ((10 * (b + 2) : ℕ) : ENNReal) + (1 + ((2 : ℕ) : ENNReal) +
            (((1 + 2 + (5 * N2.size + 17) : ℕ) : ENNReal) +
              (N2 : ENNReal) * ((B_body : ENNReal) +
                ((5 * N2.size + 17 + 1 + (2 * N2.size + 10) : ℕ) : ENNReal))))) =
        ((1 + 4 * (b + 2) ^ 2 + (1 + 10 * (b + 2) + (1 + 2 +
          ((1 + 2 + (5 * N2.size + 17)) +
            N2 * (B_body + (5 * N2.size + 17 + 1 + (2 * N2.size + 10)))))) : ℕ) : ENNReal) := by
      push_cast; ring
    rw [hcast_end]
    exact Nat.cast_le.mpr hnat

private lemma progSampleLeafCoords_body_haltE {q : ℕ} (hq : 4095 ≤ q)
    (bReg mReg tgtReg dstNArr base k : ℕ) (T : DyadicMat (2 ^ Depth.bexp q))
    (hk : k < 2 * (2 ^ Depth.bexp q) ^ 2)
    (hb_out : OutBlock bReg base 15) (hm_out : OutBlock mReg base 15)
    (ht_out : OutBlock tgtReg base 15) (hd_out : OutBlock dstNArr base 15) :
    let b := 2 ^ Depth.bexp q
    let m := Round.gridExp q
    let N2 := 2 * b ^ 2
    let rLim := base; let rP := base + 1; let rB2 := base + 2; let rRow := base + 3
    let rCol := base + 4; let rPart := base + 5; let rEnt := base + 6; let rA := base + 7
    let rE := base + 8; let rR := base + 9; let rQ := base + 10; let rRem := base + 11
    let rU := base + 12; let randBase := base + 13
    let T' : DyadicMat (2 ^ Round.bB q 0) :=
      Matrix.reindex (finCongr (congrArg (2 ^ ·) (bB_zero q).symm))
        (finCongr (congrArg (2 ^ ·) (bB_zero q).symm)) T
    let rowOf : Fin N2 → Fin b := fun p => ⟨p.val % b, Nat.mod_lt _ (by positivity)⟩
    let colOf : Fin N2 → Fin b := fun p => ⟨(p.val / b) % b, Nat.mod_lt _ (by positivity)⟩
    let partOf : Fin N2 → Bool := fun p => decide (p.val / (b * b) ≠ 0)
    let intOf : Fin N2 → ℤ := fun p => if partOf p then (T (rowOf p) (colOf p)).im else (T (rowOf p) (colOf p)).re
    let expOf : Fin N2 → ℕ := fun p => (T (rowOf p) (colOf p)).e
    let body : RandomProg :=
      .seq (.assign rRow (.mod (.var rP) (.var bReg)))
      (.seq (.assign rCol (.mod (.div (.var rP) (.var bReg)) (.var bReg)))
      (.seq (.assign rPart (.div (.var rP) (.var rB2)))
      (.seq (.assign rEnt (.get (.get (.var tgtReg) (.var rRow)) (.var rCol)))
      (.seq (.ite (.eq (.var rPart) (.const 0))
              (.assign rA (.get (.var rEnt) (.const 0)))
              (.assign rA (.get (.var rEnt) (.const 1))))
      (.seq (.assign rE (.get (.var rEnt) (.const 2)))
      (.seq (.ite (.le (.var rE) (.var mReg))
              (.assign rQ (.shiftL (.var rA) (.sub (.var mReg) (.var rE))))
              (.seq (.assign rR (.sub (.var rE) (.var mReg)))
              (.seq (.assign rQ (.shiftR (.var rA) (.var rR)))
              (.seq (.assign rRem (.sub (.var rA) (.shiftL (.var rQ) (.var rR))))
              (.seq (progRandNat rR rU randBase)
              (.ite (eLt (.var rU) (.var rRem))
                (.assign rQ (.add (.var rQ) (.const 1)))
                .skip))))))
      (.assign dstNArr (.push (.var dstNArr) (.var rQ)))))))))
    let Fix : (ℕ → Val) → Prop := fun env =>
      env bReg = valOfNat b ∧ env mReg = valOfNat m ∧ env tgtReg = valOfDyadicMat T ∧
      env rB2 = valOfNat (b * b) ∧ env rLim = valOfNat N2
    ∀ (xs : List Val) (e : ℕ → Val),
      Fix e → e rP = valOfNat k → e dstNArr = .arr xs →
      ∀ (f : (ℕ → Val) → ENNReal) (F : Bool → ENNReal),
        (∀ (bit : Bool) (e₁ : ℕ → Val),
          (∀ r, r ≠ dstNArr → ¬ (base + 3 ≤ r ∧ r < base + 15) → e₁ r = e r) →
          e₁ dstNArr = .arr (xs ++ [valOfInt (dyadicFloorOnGrid (intOf ⟨k, hk⟩) (expOf ⟨k, hk⟩) m +
            if bit then 1 else 0)]) →
          f e₁ = F bit) →
        let p : Fin N2 := ⟨k, hk⟩
        let law_p := bern (Int.fract (Sec5.coord (matToIx hq (Nat.zero_le _) T'.toMat) (lqOfFin q p) / Round.gS q))
        haltE ⟨e, [body], 0⟩ (fun e' _ => f e') =
          ENNReal.ofReal (law_p.w false) * F false + ENNReal.ofReal (law_p.w true) * F true := by
  intro b m N2 rLim rP rB2 rRow rCol rPart rEnt rA rE rR rQ rRem rU randBase
    T' rowOf colOf partOf intOf expOf body Fix xs e hF hP hArr f F hf p law_p
  have hb_pos : 0 < b := by positivity
  have hne : ∀ (reg : ℕ), OutBlock reg base 15 → ∀ off < 15, reg ≠ base + off :=
    fun reg hout off hoff => outBlock_ne_inBlock hout ⟨by omega, by omega⟩
  have hcoord_eq : Sec5.coord (matToIx hq (Nat.zero_le _) T'.toMat) (lqOfFin q p) =
      (intOf p : ℝ) / (2 : ℝ) ^ (expOf p) := by
    obtain ⟨h1, h2, h3⟩ := lqOfFin_coords q p
    have hlq : lqOfFin q p = (rowOf p, colOf p, partOf p) :=
      Prod.ext (Fin.ext h1) (Prod.ext (Fin.ext h2) h3)
    rw [hlq]
    unfold Sec5.coord
    have hent : matToIx hq (Nat.zero_le _) T'.toMat (rowOf p) (colOf p) =
        (T (rowOf p) (colOf p)).toComplex := by
      simp only [matToIx_apply, DyadicMat.toMat, Matrix.reindex_apply, Matrix.submatrix_apply,
        Matrix.of_apply, finCongr_symm, finCongr_apply, T']
      congr 1; congr 1 <;> exact Fin.ext (ixFin_symm_zero_val hq _)
    rw [hent]
    unfold DyadicC.toComplex intOf expOf
    set c := T (rowOf p) (colOf p)
    have hcast2 : ((2 : ℂ) ^ c.e) = (((2 : ℝ) ^ c.e : ℝ) : ℂ) := by push_cast; rfl
    cases partOf p
    · simp only [Bool.false_eq_true, ↓reduceIte, hcast2, Complex.div_ofReal_re, Complex.add_re,
        Complex.intCast_re, Complex.mul_re, Complex.intCast_im, Complex.I_re, Complex.I_im]
      ring
    · simp only [↓reduceIte, hcast2, Complex.div_ofReal_im, Complex.add_im, Complex.intCast_im,
        Complex.mul_im, Complex.intCast_re, Complex.I_re, Complex.I_im]
      ring
  set ent := T (rowOf p) (colOf p)
  have hpart_val : k / (b * b) = if partOf p then 1 else 0 := by
    have hk' : k < 2 * (b * b) := by simpa only [b, sq] using hk
    have hlt : k / (b * b) < 2 := Nat.div_lt_of_lt_mul (by omega)
    unfold partOf
    by_cases hge : b * b ≤ k
    · have h1 : k / (b * b) = 1 := by
        have : 1 ≤ k / (b * b) := (Nat.le_div_iff_mul_le (by positivity)).2 (by omega)
        omega
      simp [p, h1]
    · have h0 : k / (b * b) = 0 := Nat.div_eq_of_lt (by omega)
      simp [p, h0]
  dsimp only [body]
  rw [haltE_seq_const, haltE_assign, haltE_seq_const, haltE_assign,
      haltE_seq_const, haltE_assign, haltE_seq_const, haltE_assign]
  have h1 : (evalExpr e (.mod (.var rP) (.var bReg))).1 = valOfNat (rowOf p).val := by
    simp only [evalExpr, hP, hF.1, valOfNat, rowOf]; rfl
  rw [h1]
  set e1 := envSet e rRow (valOfNat (rowOf p).val)
  have h2 : (evalExpr e1 (.mod (.div (.var rP) (.var bReg)) (.var bReg))).1 =
      valOfNat (colOf p).val := by
    have hp1 : e1 rP = valOfNat k := by dsimp only [e1]; rw [envSet_ne _ (by omega : rP ≠ rRow), hP]
    have hb1 : e1 bReg = valOfNat b := by
      dsimp only [e1]; rw [envSet_ne _ (hne bReg hb_out 3 (by omega) : bReg ≠ rRow), hF.1]
    simp only [evalExpr, hp1, hb1, valOfNat, colOf]; rfl
  rw [h2]
  set e2 := envSet e1 rCol (valOfNat (colOf p).val)
  have h3 : (evalExpr e2 (.div (.var rP) (.var rB2))).1 = valOfNat (k / (b * b)) := by
    have hp2 : e2 rP = valOfNat k := by
      dsimp only [e2, e1]; rw [envSet_ne _ (by omega : rP ≠ rCol), envSet_ne _ (by omega : rP ≠ rRow), hP]
    have hb2 : e2 rB2 = valOfNat (b * b) := by
      dsimp only [e2, e1]
      rw [envSet_ne _ (by omega : rB2 ≠ rCol), envSet_ne _ (by omega : rB2 ≠ rRow), hF.2.2.2.1]
    simp only [evalExpr, hp2, hb2, valOfNat]; rfl
  rw [h3]
  set e3 := envSet e2 rPart (valOfNat (k / (b * b)))
  have h4 : (evalExpr e3 (.get (.get (.var tgtReg) (.var rRow)) (.var rCol))).1 =
      valOfDyadicC ent := by
    have ht3 : e3 tgtReg = valOfDyadicMat T := by
      dsimp only [e3, e2, e1]
      rw [envSet_ne _ (hne tgtReg ht_out 5 (by omega) : tgtReg ≠ rPart),
        envSet_ne _ (hne tgtReg ht_out 4 (by omega) : tgtReg ≠ rCol),
        envSet_ne _ (hne tgtReg ht_out 3 (by omega) : tgtReg ≠ rRow), hF.2.2.1]
    have hr3 : e3 rRow = valOfNat (rowOf p).val := by
      simp [e3, e2, e1, envSet_ne _ (by omega : rRow ≠ rPart),
        envSet_ne _ (by omega : rRow ≠ rCol)]
    have hc3 : e3 rCol = valOfNat (colOf p).val := by
      simp [e3, e2, envSet_ne _ (by omega : rCol ≠ rPart)]
    obtain ⟨hv1, _⟩ := evalExpr_get_valOfDyadicMat T e3 (.var tgtReg) (.var rRow)
      (rowOf p).isLt ht3 hr3
    obtain ⟨hv2, _⟩ := evalExpr_get_valOfFinVec valOfDyadicC (T (rowOf p)) e3
      (.get (.var tgtReg) (.var rRow)) (.var rCol) (colOf p).isLt hv1 hc3
    exact hv2
  rw [h4]
  set e4 := envSet e3 rEnt (valOfDyadicC ent)
  rw [haltE_seq_const, haltE_ite_const]
  have h5_cond : (evalExpr e4 (.eq (.var rPart) (.const 0))).1.toBool = !(partOf p) := by
    have hp4 : e4 rPart = valOfNat (k / (b * b)) := by
      simp [e4, e3, envSet_ne _ (by omega : rPart ≠ rEnt)]
    simp only [evalExpr, hp4, valOfNat, hpart_val]
    cases partOf p <;> simp
  have h5_branch : haltE ⟨e4, [if (evalExpr e4 (.eq (.var rPart) (.const 0))).1.toBool
        then .assign rA (.get (.var rEnt) (.const 0))
        else .assign rA (.get (.var rEnt) (.const 1))], 0⟩
      (fun e5 _ => haltE ⟨e5, [.seq (.assign rE (.get (.var rEnt) (.const 2)))
        (.seq (.ite (.le (.var rE) (.var mReg))
          (.assign rQ (.shiftL (.var rA) (.sub (.var mReg) (.var rE))))
          (.seq (.assign rR (.sub (.var rE) (.var mReg)))
          (.seq (.assign rQ (.shiftR (.var rA) (.var rR)))
          (.seq (.assign rRem (.sub (.var rA) (.shiftL (.var rQ) (.var rR))))
          (.seq (progRandNat rR rU randBase)
          (.ite (eLt (.var rU) (.var rRem))
            (.assign rQ (.add (.var rQ) (.const 1)))
            .skip))))))
        (.assign dstNArr (.push (.var dstNArr) (.var rQ))))], 0⟩ (fun e' _ => f e')) =
      haltE ⟨envSet e4 rA (valOfInt (intOf p)),
        [.seq (.assign rE (.get (.var rEnt) (.const 2)))
        (.seq (.ite (.le (.var rE) (.var mReg))
          (.assign rQ (.shiftL (.var rA) (.sub (.var mReg) (.var rE))))
          (.seq (.assign rR (.sub (.var rE) (.var mReg)))
          (.seq (.assign rQ (.shiftR (.var rA) (.var rR)))
          (.seq (.assign rRem (.sub (.var rA) (.shiftL (.var rQ) (.var rR))))
          (.seq (progRandNat rR rU randBase)
          (.ite (eLt (.var rU) (.var rRem))
            (.assign rQ (.add (.var rQ) (.const 1)))
            .skip))))))
        (.assign dstNArr (.push (.var dstNArr) (.var rQ))))], 0⟩ (fun e' _ => f e') := by
    rw [h5_cond]
    have hent4 : e4 rEnt = valOfDyadicC ent := by simp [e4]
    cases hp : partOf p
    · simp only [Bool.not_false, ↓reduceIte, haltE_assign]
      rw [(evalExpr_get_valOfDyadicC_0 e4 (.var rEnt) ent hent4).1]
      simp [intOf, ent, hp]
    · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, haltE_assign]
      rw [(evalExpr_get_valOfDyadicC_1 e4 (.var rEnt) ent hent4).1]
      simp [intOf, ent, hp]
  rw [h5_branch]
  set e5 := envSet e4 rA (valOfInt (intOf p))
  rw [haltE_seq_const, haltE_assign]
  have hent5 : e5 rEnt = valOfDyadicC ent := by
    simp [e5, e4, envSet_ne _ (by omega : rEnt ≠ rA)]
  rw [(evalExpr_get_valOfDyadicC_2 e5 (.var rEnt) ent hent5).1]
  set e6 := envSet e5 rE (valOfNat (expOf p))
  have he6_agr : ∀ r, ¬ (base + 3 ≤ r ∧ r < base + 15) → e6 r = e r := by
    intro r hr
    dsimp only [e6, e5, e4, e3, e2, e1]
    rw [envSet_ne _ (by omega : r ≠ rE), envSet_ne _ (by omega : r ≠ rA),
      envSet_ne _ (by omega : r ≠ rEnt), envSet_ne _ (by omega : r ≠ rPart),
      envSet_ne _ (by omega : r ≠ rCol), envSet_ne _ (by omega : r ≠ rRow)]
  have hm6 : e6 mReg = valOfNat m := by
    rw [he6_agr mReg (fun ⟨h1, h2⟩ => hne mReg hm_out (mReg - base) (by omega) (by omega)), hF.2.1]
  have hA6 : e6 rA = valOfInt (intOf p) := by simp [e6, e5, envSet_ne _ (by omega : rA ≠ rE)]
  have hE6 : e6 rE = valOfNat (expOf p) := by simp [e6]
  have hArr6 : e6 dstNArr = .arr xs := by
    rw [he6_agr dstNArr (fun ⟨h1, h2⟩ => hne dstNArr hd_out (dstNArr - base) (by omega) (by omega)),
      hArr]
  have hfr := (dyadicFloorOnGrid_eq_floor (intOf p) (expOf p) m).2
  have hlaw_eq : Int.fract (Sec5.coord (matToIx hq (Nat.zero_le _) T'.toMat) (lqOfFin q p) / Round.gS q) =
      (dyadicRemOnGrid (intOf p) (expOf p) m : ℝ) / (2 : ℝ) ^ (expOf p - m) := by
    rw [hcoord_eq, ← hfr]
  rw [haltE_seq_const, haltE_ite_const]
  have hcond6 := (evalExpr_le_nat e6 (.var rE) (.var mReg) (expOf p) m hE6 hm6).1
  by_cases hle : expOf p ≤ m
  · have hct : (evalExpr e6 (.le (.var rE) (.var mReg))).1.toBool = true := by
      rw [hcond6, if_pos hle]; rfl
    rw [hct, if_pos rfl, haltE_assign, haltE_assign]
    obtain ⟨hsub_v, _⟩ := evalExpr_sub_nat e6 (.var mReg) (.var rE) m (expOf p) hle hm6 hE6
    obtain ⟨hsh_v, _⟩ := evalExpr_shiftL_int e6 (.var rA) (.sub (.var mReg) (.var rE))
      (intOf p) (m - expOf p) hA6 hsub_v
    rw [hsh_v]
    set e7 := envSet e6 rQ (valOfInt (intOf p * (2 : ℤ) ^ (m - expOf p)))
    have hpush7 : (evalExpr e7 (.push (.var dstNArr) (.var rQ))).1 =
        .arr (xs ++ [valOfInt (dyadicFloorOnGrid (intOf p) (expOf p) m)]) := by
      have ha7 : e7 dstNArr = .arr xs := by
        dsimp only [e7]; rw [envSet_ne _ (hne dstNArr hd_out 10 (by omega) : dstNArr ≠ rQ), hArr6]
      obtain ⟨hv, _⟩ := evalExpr_push_arr e7 (.var dstNArr) (.var rQ) xs ha7
      rw [hv]; simp [e7, evalExpr, dyadicFloorOnGrid, hle]
    rw [hpush7]
    have hf_eq := hf false (envSet e7 dstNArr
        (.arr (xs ++ [valOfInt (dyadicFloorOnGrid (intOf p) (expOf p) m)])))
      (fun r hr1 hr2 => by
        rw [envSet_ne _ hr1]; dsimp only [e7]; rw [envSet_ne _ (by omega : r ≠ rQ)]
        exact he6_agr r hr2)
      (by simp [p])
    rw [hf_eq]
    have hrem0 : dyadicRemOnGrid (intOf p) (expOf p) m = 0 := by simp [dyadicRemOnGrid, hle]
    have hlp_f : law_p.w false = 1 := by
      simp only [law_p, hlaw_eq, hrem0, Nat.cast_zero, zero_div]
      rw [bern_w_false le_rfl zero_le_one]; norm_num
    have hlp_t : law_p.w true = 0 := by
      simp only [law_p, hlaw_eq, hrem0, Nat.cast_zero, zero_div]
      exact bern_w_true le_rfl zero_le_one
    rw [hlp_f, hlp_t, ENNReal.ofReal_one, ENNReal.ofReal_zero, one_mul, zero_mul, add_zero]
  · have hcf : (evalExpr e6 (.le (.var rE) (.var mReg))).1.toBool = false := by
      rw [hcond6, if_neg hle]; rfl
    rw [hcf, if_neg Bool.false_ne_true]
    set r := expOf p - m
    set qv := dyadicFloorOnGrid (intOf p) (expOf p) m
    set rem := dyadicRemOnGrid (intOf p) (expOf p) m
    have hrem_lt : rem < 2 ^ r := dyadicRemOnGrid_lt (intOf p) (expOf p) m
    rw [haltE_seq_const, haltE_assign, haltE_seq_const, haltE_assign,
        haltE_seq_const, haltE_assign, haltE_seq_const]
    obtain ⟨hR_v, _⟩ := evalExpr_sub_nat e6 (.var rE) (.var mReg) (expOf p) m (by omega) hE6 hm6
    rw [hR_v]
    set e7 := envSet e6 rR (valOfNat r)
    have hQ_v : (evalExpr e7 (.shiftR (.var rA) (.var rR))).1 = valOfInt qv := by
      simp [e7, evalExpr, envSet_ne _ (by omega : rA ≠ rR), hA6, valOfInt, valOfNat,
        qv, dyadicFloorOnGrid, hle, r]
    rw [hQ_v]
    set e8 := envSet e7 rQ (valOfInt qv)
    have hRem_v : (evalExpr e8 (.sub (.var rA) (.shiftL (.var rQ) (.var rR)))).1 =
        valOfNat rem := by
      have hA8 : e8 rA = valOfInt (intOf p) := by
        simp [e8, e7, envSet_ne _ (by omega : rA ≠ rQ), envSet_ne _ (by omega : rA ≠ rR), hA6]
      have hQ8 : e8 rQ = valOfInt qv := by simp [e8]
      have hR8 : e8 rR = valOfNat r := by simp [e8, e7, envSet_ne _ (by omega : rR ≠ rQ)]
      obtain ⟨hsh, _⟩ := evalExpr_shiftL_int e8 (.var rQ) (.var rR) qv r hQ8 hR8
      obtain ⟨hsub, _⟩ := evalExpr_sub_int e8 (.var rA) (.shiftL (.var rQ) (.var rR))
        (intOf p) (qv * (2 : ℤ) ^ r) hA8 hsh
      rw [hsub]
      have hpos : (0 : ℤ) < (2 : ℤ) ^ r := by positivity
      have hnn := Int.emod_nonneg (intOf p) (ne_of_gt hpos)
      simp only [qv, rem, dyadicFloorOnGrid, dyadicRemOnGrid, hle, ↓reduceIte, valOfInt, valOfNat]
      rw [div_two_pow_sub_mul_eq_mod, Int.toNat_of_nonneg hnn]
    rw [hRem_v]
    set e9 := envSet e8 rRem (valOfNat rem)
    have he9_agr : ∀ reg, ¬ (base + 3 ≤ reg ∧ reg < base + 15) → e9 reg = e reg := by
      intro reg hreg
      dsimp only [e9, e8, e7]
      rw [envSet_ne _ (by omega : reg ≠ rRem), envSet_ne _ (by omega : reg ≠ rQ),
        envSet_ne _ (by omega : reg ≠ rR)]
      exact he6_agr reg hreg
    have hR9 : e9 rR = valOfNat r := by
      simp [e9, e8, e7, envSet_ne _ (by omega : rR ≠ rRem), envSet_ne _ (by omega : rR ≠ rQ)]
    have hQ9 : e9 rQ = valOfInt qv := by simp [e9, e8, envSet_ne _ (by omega : rQ ≠ rRem)]
    have hRem9 : e9 rRem = valOfNat rem := by simp [e9]
    have hArr9 : e9 dstNArr = .arr xs := by
      rw [he9_agr dstNArr (fun ⟨h1, h2⟩ => hne dstNArr hd_out (dstNArr - base) (by omega) (by omega)),
        hArr]
    set G_pure : (ℕ → Val) → ENNReal := fun e10 =>
      match natOfVal (e10 rU) with
      | some u => if u < rem then F true else F false
      | none => 0
    have hG_inv : ∀ e' v₁ v₂, G_pure (envSet (envSet e' randBase v₁) (randBase + 1) v₂) = G_pure e' := by
      intro e' v₁ v₂
      simp [G_pure, envSet_ne _ (by omega : rU ≠ randBase + 1),
        envSet_ne _ (by omega : rU ≠ randBase)]
    have hcongr_rand : haltE ⟨e9, [progRandNat rR rU randBase], 0⟩ (fun e10 _ =>
          haltE ⟨e10, [.ite (eLt (.var rU) (.var rRem))
            (.assign rQ (.add (.var rQ) (.const 1))) .skip], 0⟩
            (fun e11 _ => haltE ⟨e11, [.assign dstNArr (.push (.var dstNArr) (.var rQ))], 0⟩
              (fun e12 _ => f e12))) =
        haltE ⟨e9, [progRandNat rR rU randBase], 0⟩ (fun e10 _ => G_pure e10) := by
      refine haltE_congr_reach fun e10 hr10 _ => ?_
      have hfr10 := reachHalted_frame hr10
      have hspec10 := ((progRandNat_spec rR rU randBase r (by omega) (Or.inl (by omega))
        (Or.inl (by omega))) e9 hR9).2.1 e10 hr10
      obtain ⟨u, _, hU10⟩ := hspec10.1
      have hnotM : ∀ reg, reg ≠ rU → reg ≠ randBase → reg ≠ randBase + 1 →
          reg ∉ (progRandNat rR rU randBase).mods := by
        intro reg h1 h2 h3 hmem
        rw [progRandNat_mods] at hmem
        simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
        omega
      have hQ10 : e10 rQ = valOfInt qv := by
        rw [hfr10 rQ (hnotM rQ (by omega) (by omega) (by omega)), hQ9]
      have hRem10 : e10 rRem = valOfNat rem := by
        rw [hfr10 rRem (hnotM rRem (by omega) (by omega) (by omega)), hRem9]
      have hArr10 : e10 dstNArr = .arr xs := by
        rw [hfr10 dstNArr (hnotM dstNArr (hne dstNArr hd_out 12 (by omega))
          (hne dstNArr hd_out 13 (by omega)) (hne dstNArr hd_out 14 (by omega))), hArr9]
      have he10_agr : ∀ reg, ¬ (base + 3 ≤ reg ∧ reg < base + 15) → e10 reg = e reg := by
        intro reg hreg
        rw [hfr10 reg (hnotM reg (by omega) (by omega) (by omega))]
        exact he9_agr reg hreg
      have hcond10 : (evalExpr e10 (eLt (.var rU) (.var rRem))).1 =
          .int (if u < rem then 1 else 0) := by
        have h1z : ((u : ℤ) + 1 ≤ (rem : ℤ)) ↔ u < rem := by omega
        simp only [eLt, evalExpr, hU10, hRem10, valOfNat]
        by_cases hlt : u < rem
        · rw [if_pos hlt, if_pos (h1z.2 hlt)]
        · rw [if_neg hlt, if_neg (fun h => hlt (h1z.1 h))]
      rw [haltE_ite_const, hcond10]
      simp only [G_pure, hU10, natOfVal_valOfNat]
      by_cases hlt : u < rem
      · simp only [hlt, ↓reduceIte, Val.toBool_int_one, haltE_assign]
        have hadd : (evalExpr e10 (.add (.var rQ) (.const 1))).1 = valOfInt (qv + 1) := by
          simp [evalExpr, hQ10, valOfInt]
        rw [hadd]
        have hArr11 : (envSet e10 rQ (valOfInt (qv + 1))) dstNArr = .arr xs := by
          rw [envSet_ne _ (hne dstNArr hd_out 10 (by omega)), hArr10]
        obtain ⟨hv, _⟩ := evalExpr_push_arr (envSet e10 rQ (valOfInt (qv + 1)))
          (.var dstNArr) (.var rQ) xs hArr11
        rw [hv]; simp only [evalExpr, envSet_self]
        exact hf true _
          (fun reg h1 h2 => by
            rw [envSet_ne _ h1, envSet_ne _ (show reg ≠ base + 10 by omega)]
            exact he10_agr reg h2)
          (by simp [qv])
      · simp only [hlt, ↓reduceIte, Val.toBool_int_zero, Bool.false_eq_true, haltE_skip, haltE_assign]
        obtain ⟨hv, _⟩ := evalExpr_push_arr e10 (.var dstNArr) (.var rQ) xs hArr10
        rw [hv]; simp only [evalExpr, hQ10]
        exact hf false _
          (fun reg h1 h2 => by rw [envSet_ne _ h1]; exact he10_agr reg h2)
          (by simp [qv])
    rw [hcongr_rand, haltE_progRandNat rR rU randBase r e9 (by omega) (Or.inl (by omega))
      (Or.inl (by omega)) hR9 G_pure hG_inv]
    have hsum_split :
        ∑ u ∈ Finset.range (2 ^ r), G_pure (envSet e9 rU (valOfNat u)) =
          ((2 ^ r - rem : ℕ) : ENNReal) * F false + (rem : ENNReal) * F true := by
      have hcongr : ∑ u ∈ Finset.range (2 ^ r), G_pure (envSet e9 rU (valOfNat u)) =
          ∑ u ∈ Finset.range (2 ^ r), (if u < rem then F true else F false) :=
        Finset.sum_congr rfl fun u _ => by simp [G_pure]
      rw [hcongr]
      have hsplit : 2 ^ r = rem + (2 ^ r - rem) := by omega
      conv_lhs => rw [hsplit, Finset.sum_range_add]
      have h1 : ∑ u ∈ Finset.range rem, (if u < rem then F true else F false) =
          (rem : ENNReal) * F true := by
        rw [Finset.sum_congr rfl fun u hu => if_pos (Finset.mem_range.1 hu)]; simp
      have h2 : ∑ u ∈ Finset.range (2 ^ r - rem), (if rem + u < rem then F true else F false) =
          ((2 ^ r - rem : ℕ) : ENNReal) * F false := by
        rw [Finset.sum_congr rfl fun u _ => if_neg (by omega)]; simp
      rw [h1, h2, add_comm]
    rw [hsum_split, mul_add]
    have hpow_enn : (2⁻¹ : ENNReal) ^ r = ENNReal.ofReal ((2 : ℝ) ^ r)⁻¹ := by
      rw [ENNReal.ofReal_inv_of_pos (by positivity), ENNReal.ofReal_pow (by norm_num),
        ENNReal.ofReal_ofNat, ENNReal.inv_pow]
    have hrem_div_le : (rem : ℝ) / (2 : ℝ) ^ r ≤ 1 := by
      rw [div_le_one (by positivity)]; exact_mod_cast le_of_lt hrem_lt
    have hw_t : (2⁻¹ : ENNReal) ^ r * (rem : ENNReal) = ENNReal.ofReal (law_p.w true) := by
      rw [hpow_enn, ← ENNReal.ofReal_natCast rem, ← ENNReal.ofReal_mul (by positivity)]
      congr 1
      simp only [law_p, hlaw_eq]
      rw [bern_w_true (by positivity) hrem_div_le, div_eq_mul_inv, mul_comm]
    have hw_f : (2⁻¹ : ENNReal) ^ r * ((2 ^ r - rem : ℕ) : ENNReal) =
        ENNReal.ofReal (law_p.w false) := by
      rw [hpow_enn, ← ENNReal.ofReal_natCast (2 ^ r - rem), ← ENNReal.ofReal_mul (by positivity)]
      congr 1
      simp only [law_p, hlaw_eq]
      rw [bern_w_false (by positivity) hrem_div_le]
      have hcast : ((2 ^ r - rem : ℕ) : ℝ) = (2 : ℝ) ^ r - (rem : ℝ) := by
        rw [Nat.cast_sub (le_of_lt hrem_lt)]; push_cast; rfl
      have h2r : (2 : ℝ) ^ r ≠ 0 := by positivity
      rw [hcast]; field_simp [h2r]
    rw [← mul_assoc, ← mul_assoc, hw_f, hw_t]

private lemma sum_bits_cons_step {N2 remN k : ℕ} (hsum : k + (remN + 1) = N2)
    (pre : Bits (Fin k)) (w : Fin N2 → FinLaw Bool)
    (f : Fin N2 → Bool → Val) (g : Val → ENNReal) :
    ENNReal.ofReal ((w ⟨k, by omega⟩).w false) *
      (∑ suf : Bits (Fin remN),
        (∏ j : Fin remN, ENNReal.ofReal ((w ⟨k + 1 + j.val, by omega⟩).w (suf j))) *
          g (.arr (List.ofFn fun j : Fin N2 =>
            f j (Fin.append (Fin.snoc (α := fun _ => Bool) pre false) suf
              (Fin.cast (by omega : N2 = (k + 1) + remN) j))))) +
    ENNReal.ofReal ((w ⟨k, by omega⟩).w true) *
      (∑ suf : Bits (Fin remN),
        (∏ j : Fin remN, ENNReal.ofReal ((w ⟨k + 1 + j.val, by omega⟩).w (suf j))) *
          g (.arr (List.ofFn fun j : Fin N2 =>
            f j (Fin.append (Fin.snoc (α := fun _ => Bool) pre true) suf
              (Fin.cast (by omega : N2 = (k + 1) + remN) j))))) =
    ∑ suf : Bits (Fin (remN + 1)),
      (∏ j : Fin (remN + 1), ENNReal.ofReal ((w ⟨k + j.val, by omega⟩).w (suf j))) *
        g (.arr (List.ofFn fun j : Fin N2 =>
          f j (Fin.append pre suf (Fin.cast hsum.symm j)))) := by
  have hcons_eq : ∀ (bit : Bool) (suf : Bits (Fin remN)) (j : Fin N2),
      Fin.append (Fin.snoc (α := fun _ => Bool) pre bit) suf
        (Fin.cast (by omega : N2 = (k + 1) + remN) j) =
      Fin.append pre (Fin.cons (α := fun _ => Bool) bit suf) (Fin.cast hsum.symm j) := by
    intro bit suf j
    by_cases hjk : j.val < k
    · have h1 : Fin.cast (by omega : N2 = (k + 1) + remN) j =
          Fin.castAdd remN (⟨j.val, by omega⟩ : Fin (k + 1)) := by ext; simp
      have h2 : Fin.cast hsum.symm j = Fin.castAdd (remN + 1) ⟨j.val, hjk⟩ := by ext; simp
      rw [h1, h2, Fin.append_left, Fin.append_left]
      simp [Fin.snoc, hjk]
    · by_cases hjeq : j.val = k
      · have h1 : Fin.cast (by omega : N2 = (k + 1) + remN) j =
            Fin.castAdd remN (Fin.last k) := by ext; simp [hjeq]
        have h2 : Fin.cast hsum.symm j = Fin.natAdd k (0 : Fin (remN + 1)) := by ext; simp [hjeq]
        rw [h1, h2, Fin.append_left, Fin.append_right]; simp
      · have h1 : Fin.cast (by omega : N2 = (k + 1) + remN) j =
            Fin.natAdd (k + 1) (⟨j.val - (k + 1), by omega⟩ : Fin remN) := by ext; simp; omega
        have h2 : Fin.cast hsum.symm j =
            Fin.natAdd k (Fin.succ (⟨j.val - (k + 1), by omega⟩ : Fin remN)) := by ext; simp; omega
        rw [h1, h2, Fin.append_right, Fin.append_right]
        simp only [Fin.cons_succ]
  have hbranch : ∀ bit : Bool,
      ENNReal.ofReal ((w ⟨k, by omega⟩).w bit) *
        (∑ suf : Bits (Fin remN),
          (∏ j : Fin remN, ENNReal.ofReal ((w ⟨k + 1 + j.val, by omega⟩).w (suf j))) *
            g (.arr (List.ofFn fun j : Fin N2 =>
              f j (Fin.append (Fin.snoc (α := fun _ => Bool) pre bit) suf
                (Fin.cast (by omega : N2 = (k + 1) + remN) j))))) =
      ∑ suf : Bits (Fin remN),
        (∏ j : Fin (remN + 1),
          ENNReal.ofReal ((w ⟨k + j.val, by omega⟩).w
            ((Fin.consEquiv (fun _ : Fin (remN + 1) => Bool) (bit, suf)) j))) *
        g (.arr (List.ofFn fun j : Fin N2 =>
          f j (Fin.append pre (Fin.consEquiv (fun _ : Fin (remN + 1) => Bool) (bit, suf))
            (Fin.cast hsum.symm j)))) := by
    intro bit
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun suf _ => ?_
    have hce : Fin.consEquiv (fun _ : Fin (remN + 1) => Bool) (bit, suf) =
        Fin.cons (α := fun _ => Bool) bit suf := rfl
    rw [Fin.prod_univ_succ, hce]
    simp only [Fin.cons_zero, Fin.cons_succ, Fin.val_zero, Fin.val_succ, add_zero, mul_assoc]
    congr 1
    congr 1
    · refine Finset.prod_congr rfl fun j _ => ?_
      have hidx : (⟨k + 1 + j.val, by omega⟩ : Fin N2) = ⟨k + (j.val + 1), by omega⟩ := by
        ext; simp; omega
      rw [hidx]
    · congr 2
      apply List.ext_getElem
      · simp
      · intro idx h1 h2
        simp only [List.getElem_ofFn]
        rw [hcons_eq]
  symm
  rw [← Equiv.sum_comp (Fin.consEquiv (fun _ : Fin (remN + 1) => Bool))]
  rw [Fintype.sum_prod_type, Fintype.sum_bool, add_comm]
  exact congrArg₂ (· + ·) (hbranch false).symm (hbranch true).symm

private lemma progSampleLeafCoords_haltE {q : ℕ} (hq : 4095 ≤ q)
    (bReg mReg tgtReg dstNArr base : ℕ) (T : DyadicMat (2 ^ Depth.bexp q))
    (hb_out : OutBlock bReg base 15) (hm_out : OutBlock mReg base 15)
    (ht_out : OutBlock tgtReg base 15) (hd_out : OutBlock dstNArr base 15)
    (hd_ne_b : dstNArr ≠ bReg) (hd_ne_m : dstNArr ≠ mReg) (hd_ne_t : dstNArr ≠ tgtReg) :
    let b := 2 ^ Depth.bexp q
    let m := Round.gridExp q
    let T' : DyadicMat (2 ^ Round.bB q 0) :=
      Matrix.reindex (finCongr (congrArg (2 ^ ·) (bB_zero q).symm))
        (finCongr (congrArg (2 ^ ·) (bB_zero q).symm)) T
    let nsOf : (Sec5.LQ (Round.shp q) → Bool) → Fin (2 * b ^ 2) → ℤ := fun ω p =>
      Round.nqG (enc0LC q) (Round.gS q) (matToIx hq (Nat.zero_le _) T'.toMat) ω
        (Prog.coordOf (Depth.bexp q) p.val)
    ∀ (env : ℕ → Val) (g : (ℕ → Val) → ENNReal),
      env bReg = valOfNat b → env mReg = valOfNat m → env tgtReg = valOfDyadicMat T →
      (∀ e r, InBlock r base 15 → ∀ v, g (envSet e r v) = g e) →
      haltE ⟨env, [progSampleLeafCoords bReg mReg tgtReg dstNArr base], 0⟩ (fun e _ => g e) =
        ∑ ω : Sec5.LQ (Round.shp q) → Bool,
          ENNReal.ofReal ((Sec5.leafLaw (Round.gS q) (matToIx hq (Nat.zero_le _) T'.toMat)).w ω) *
            g (envSet env dstNArr (valOfFinVec valOfInt (nsOf ω))) := by
    intro b m T' nsOf env g hb_e hm_e ht_e hg_inv
    let rLim := base; set rP := base + 1; set rB2 := base + 2; set rRow := base + 3
    set rCol := base + 4; set rPart := base + 5; set rEnt := base + 6; set rA := base + 7
    set rE := base + 8; set rR := base + 9; set rQ := base + 10; set rRem := base + 11
    set rU := base + 12; set randBase := base + 13
    let N2 := 2 * b ^ 2
    have hb_pos : 0 < b := Nat.pow_pos (by decide)
    have hne : ∀ (reg : ℕ), OutBlock reg base 15 → ∀ off < 15, reg ≠ base + off :=
      fun reg hout off hoff => outBlock_ne_inBlock hout ⟨by omega, by omega⟩
    let rowOf : Fin N2 → Fin b := fun p => ⟨p.val % b, Nat.mod_lt _ hb_pos⟩
    let colOf : Fin N2 → Fin b := fun p => ⟨(p.val / b) % b, Nat.mod_lt _ hb_pos⟩
    let partOf : Fin N2 → Bool := fun p => decide (p.val / (b * b) ≠ 0)
    let intOf : Fin N2 → ℤ := fun p => if partOf p then (T (rowOf p) (colOf p)).im else (T (rowOf p) (colOf p)).re
    let expOf : Fin N2 → ℕ := fun p => (T (rowOf p) (colOf p)).e
    have hcoord_eq : ∀ p : Fin N2,
        Sec5.coord (matToIx hq (Nat.zero_le _) T'.toMat) (lqOfFin q p) =
          (intOf p : ℝ) / (2 : ℝ) ^ (expOf p) := by
      intro p
      obtain ⟨h1, h2, h3⟩ := lqOfFin_coords q p
      have hlq : lqOfFin q p = (rowOf p, colOf p, partOf p) :=
        Prod.ext (Fin.ext h1) (Prod.ext (Fin.ext h2) h3)
      rw [hlq]
      unfold Sec5.coord
      have hent : matToIx hq (Nat.zero_le _) T'.toMat (rowOf p) (colOf p) =
          (T (rowOf p) (colOf p)).toComplex := by
        simp only [matToIx_apply, DyadicMat.toMat, Matrix.reindex_apply, Matrix.submatrix_apply,
          Matrix.of_apply, finCongr_symm, finCongr_apply, T']
        congr 1; congr 1 <;> exact Fin.ext (ixFin_symm_zero_val hq _)
      rw [hent]
      unfold DyadicC.toComplex intOf expOf
      set c := T (rowOf p) (colOf p)
      have hcast2 : ((2 : ℂ) ^ c.e) = (((2 : ℝ) ^ c.e : ℝ) : ℂ) := by push_cast; rfl
      cases partOf p
      · simp only [Bool.false_eq_true, ↓reduceIte, hcast2, Complex.div_ofReal_re, Complex.add_re,
          Complex.intCast_re, Complex.mul_re, Complex.intCast_im, Complex.I_re, Complex.I_im]
        ring
      · simp only [↓reduceIte, hcast2, Complex.div_ofReal_im, Complex.add_im, Complex.intCast_im,
          Complex.mul_im, Complex.intCast_re, Complex.I_re, Complex.I_im]
        ring
    have hnq_eq : ∀ (ω : Sec5.LQ (Round.shp q) → Bool) (p : Fin N2),
        nsOf ω p = dyadicFloorOnGrid (intOf p) (expOf p) m + if ω (lqOfFin q p) then 1 else 0 := by
      intro ω p
      have hfl := (dyadicFloorOnGrid_eq_floor (intOf p) (expOf p) m).1
      rw [← hcoord_eq p] at hfl
      simp only [nsOf, Round.nqG, lqOfFin, Round.gS, hfl]
      rfl
    set body : RandomProg :=
      .seq (.assign rRow (.mod (.var rP) (.var bReg)))
      (.seq (.assign rCol (.mod (.div (.var rP) (.var bReg)) (.var bReg)))
      (.seq (.assign rPart (.div (.var rP) (.var rB2)))
      (.seq (.assign rEnt (.get (.get (.var tgtReg) (.var rRow)) (.var rCol)))
      (.seq (.ite (.eq (.var rPart) (.const 0))
              (.assign rA (.get (.var rEnt) (.const 0)))
              (.assign rA (.get (.var rEnt) (.const 1))))
      (.seq (.assign rE (.get (.var rEnt) (.const 2)))
      (.seq (.ite (.le (.var rE) (.var mReg))
              (.assign rQ (.shiftL (.var rA) (.sub (.var mReg) (.var rE))))
              (.seq (.assign rR (.sub (.var rE) (.var mReg)))
              (.seq (.assign rQ (.shiftR (.var rA) (.var rR)))
              (.seq (.assign rRem (.sub (.var rA) (.shiftL (.var rQ) (.var rR))))
              (.seq (progRandNat rR rU randBase)
              (.ite (eLt (.var rU) (.var rRem))
                (.assign rQ (.add (.var rQ) (.const 1)))
                .skip))))))
      (.assign dstNArr (.push (.var dstNArr) (.var rQ)))))))))
    set Fix : (ℕ → Val) → Prop := fun env =>
      env bReg = valOfNat b ∧ env mReg = valOfNat m ∧ env tgtReg = valOfDyadicMat T ∧
      env rB2 = valOfNat (b * b) ∧ env rLim = valOfNat N2
    have hg_set_off : ∀ e off, off < 15 → ∀ v, g (envSet e (base + off) v) = g e :=
      fun e off hoff v => hg_inv e (base + off) ⟨by omega, by omega⟩ v
    have hrP_notin : rP ∉ body.mods := by
      intro hmem
      have hdn := hne dstNArr hd_out 1 (by omega)
      simp only [body, progRandNat_mods, Stmt.mods, Finset.mem_union, Finset.mem_singleton,
        Finset.mem_insert, Finset.notMem_empty, or_false, false_or] at hmem
      omega
    -- Induct over the remaining `N2 - k` steps of `whileForR`
    let lawAt : Fin N2 → FinLaw Bool := fun p =>
      bern (Int.fract (Sec5.coord (matToIx hq (Nat.zero_le _) T'.toMat) (lqOfFin q p) / Round.gS q))
    have hwhile : ∀ (remN k : ℕ) (hsum : k + remN = N2) (pre : Bits (Fin k)) (e : ℕ → Val),
        Fix e → e rP = valOfNat k →
        e dstNArr = .arr (List.ofFn (fun j : Fin k =>
          valOfInt (dyadicFloorOnGrid (intOf ⟨j.val, by omega⟩) (expOf ⟨j.val, by omega⟩) m +
            if pre j then 1 else 0))) →
        haltE ⟨e, [whileForR rP rLim body], 0⟩ (fun e' _ => g e') =
          ∑ suf : Bits (Fin remN),
            (∏ j : Fin remN, ENNReal.ofReal ((lawAt ⟨k + j.val, by omega⟩).w (suf j))) *
              g (envSet e dstNArr (.arr (List.ofFn (fun j : Fin N2 =>
                valOfInt (dyadicFloorOnGrid (intOf j) (expOf j) m +
                  if Fin.append pre suf (Fin.cast hsum.symm j) then 1 else 0))))) := by
      intro remN
      induction remN with
      | zero =>
        intro k hsum pre e hF hP hArr
        have hkeq : k = N2 := by omega
        subst hkeq
        rw [haltE_whileForR_done rP rLim N2 body e hP hF.2.2.2.2]
        simp only [Finset.univ_unique, Finset.sum_singleton, Fin.prod_univ_zero, one_mul]
        have hlist : ∀ z : Bits (Fin 0),
            List.ofFn (fun j : Fin N2 =>
              valOfInt (dyadicFloorOnGrid (intOf ⟨j.val, by omega⟩) (expOf ⟨j.val, by omega⟩) m +
                if pre j then 1 else 0)) =
            List.ofFn (fun j : Fin N2 =>
              valOfInt (dyadicFloorOnGrid (intOf j) (expOf j) m +
                if Fin.append pre z (Fin.cast hsum.symm j) then 1 else 0)) := by
          intro z
          apply List.ext_getElem
          · simp
          · intro i hi1 hi2
            simp only [List.getElem_ofFn]
            have hiN : i < N2 := by simpa using hi1
            have hcast : Fin.cast hsum.symm (⟨i, hiN⟩ : Fin N2) =
                Fin.castAdd 0 (⟨i, hiN⟩ : Fin N2) := by ext; simp
            rw [hcast, Fin.append_left]
        rw [← hlist _, ← hArr]
        have heq : envSet e dstNArr (e dstNArr) = e := by
          funext x; by_cases hx : x = dstNArr <;> simp [envSet, hx]
        rw [heq]
      | succ remN ih =>
        intro k hsum pre e hF hP hArr
        have hk : k < N2 := by omega
        rw [haltE_whileForR_step rP rLim k N2 body e hk hrP_notin hP hF.2.2.2.2]
        set xs := List.ofFn (fun j : Fin k =>
          valOfInt (dyadicFloorOnGrid (intOf ⟨j.val, by omega⟩) (expOf ⟨j.val, by omega⟩) m +
            if pre j then 1 else 0))
        let F : Bool → ENNReal := fun bit =>
          ∑ suf : Bits (Fin remN),
            (∏ j : Fin remN, ENNReal.ofReal ((lawAt ⟨k + 1 + j.val, by omega⟩).w (suf j))) *
              g (envSet e dstNArr (.arr (List.ofFn (fun j : Fin N2 =>
                valOfInt (dyadicFloorOnGrid (intOf j) (expOf j) m +
                  if Fin.append (Fin.snoc (α := fun _ => Bool) pre bit) suf
                    (Fin.cast (by omega : N2 = (k + 1) + remN) j) then 1 else 0)))))
        have hstep := progSampleLeafCoords_body_haltE hq bReg mReg tgtReg dstNArr base k T hk
          hb_out hm_out ht_out hd_out xs e hF hP hArr
          (fun e₁ => haltE ⟨envSet e₁ rP (valOfNat (k + 1)), [whileForR rP rLim body], 0⟩
            (fun e₂ _ => g e₂))
          F
          (fun bit e₁ hagr hArr1 => by
            set e₁' := envSet e₁ rP (valOfNat (k + 1))
            have hF1 : Fix e₁' := by
              have ha : ∀ reg, reg ≠ dstNArr → ¬ (base + 3 ≤ reg ∧ reg < base + 15) → reg ≠ rP →
                  e₁' reg = e reg := fun reg h1 h2 h3 => by
                simp only [e₁', envSet_ne _ h3]; exact hagr reg h1 h2
              exact ⟨by rw [ha bReg hd_ne_b.symm (fun ⟨h1, h2⟩ => hne bReg hb_out (bReg - base) (by omega) (by omega))
                      (hne bReg hb_out 1 (by omega)), hF.1],
                by rw [ha mReg hd_ne_m.symm (fun ⟨h1, h2⟩ => hne mReg hm_out (mReg - base) (by omega) (by omega))
                      (hne mReg hm_out 1 (by omega)), hF.2.1],
                by rw [ha tgtReg hd_ne_t.symm (fun ⟨h1, h2⟩ => hne tgtReg ht_out (tgtReg - base) (by omega) (by omega))
                      (hne tgtReg ht_out 1 (by omega)), hF.2.2.1],
                by rw [ha rB2 (hne dstNArr hd_out 2 (by omega)).symm (by omega) (by omega), hF.2.2.2.1],
                by rw [ha rLim (hne dstNArr hd_out 0 (by omega)).symm (by omega) (by omega), hF.2.2.2.2]⟩
            have hArr1' : e₁' dstNArr = .arr (List.ofFn (fun j : Fin (k + 1) =>
                valOfInt (dyadicFloorOnGrid (intOf ⟨j.val, by omega⟩) (expOf ⟨j.val, by omega⟩) m +
                  if Fin.snoc (α := fun _ => Bool) pre bit j then 1 else 0))) := by
              change e₁ dstNArr = .arr (xs ++ [valOfInt (dyadicFloorOnGrid (intOf ⟨k, hk⟩) (expOf ⟨k, hk⟩) m +
                if bit then 1 else 0)]) at hArr1
              rw [show e₁' dstNArr = e₁ dstNArr from
                envSet_ne e₁ (hne dstNArr hd_out 1 (by omega) : dstNArr ≠ rP) _, hArr1]
              congr 1
              apply List.ext_getElem
              · simp [xs]
              · intro idx h1 h2
                have h2' : idx < k + 1 := by simpa using h2
                rw [List.getElem_ofFn]
                by_cases hlt : idx < k
                · rw [List.getElem_append_left (by simp [xs, hlt]), List.getElem_ofFn]
                  simp [Fin.snoc, hlt]
                · simp only [xs, List.length_append, List.length_ofFn, List.length_singleton] at h1
                  have heq : idx = k := by omega
                  subst idx
                  rw [List.getElem_append_right (by simp [xs])]
                  have hc : (⟨k, h2'⟩ : Fin (k + 1)) = Fin.last k := rfl
                  rw [hc]; simp
            rw [ih (k + 1) (by omega) (Fin.snoc (α := fun _ => Bool) pre bit) e₁' hF1 (by simp [e₁']) hArr1']
            refine Finset.sum_congr rfl fun suf _ => ?_
            congr 1
            have hg_eq : ∀ (v : Val), g (envSet e₁' dstNArr v) = g (envSet e dstNArr v) := by
              intro v
              have hclr : ∀ (n : ℕ) (hn : n ≤ 15) (a b : ℕ → Val),
                  (∀ r, ¬ (base ≤ r ∧ r < base + n) → a r = b r) → g a = g b := by
                intro n
                induction n with
                | zero =>
                  intro _ a b hab
                  have : a = b := funext fun r => hab r (by omega)
                  rw [this]
                | succ n ihn =>
                  intro hn a b hab
                  have h1 : g a = g (envSet a (base + n) (b (base + n))) :=
                    (hg_set_off a n (by omega) _).symm
                  rw [h1]
                  exact ihn (by omega) _ b (fun r hr => by
                    by_cases hrn : r = base + n
                    · subst hrn; simp
                    · rw [envSet_ne _ hrn]; exact hab r (by omega))
              refine hclr 15 le_rfl _ _ fun r hr => ?_
              by_cases hrd : r = dstNArr
              · subst hrd; simp
              · rw [envSet_ne _ hrd, envSet_ne _ hrd]
                dsimp only [e₁']
                rw [envSet_ne _ (by omega : r ≠ rP)]
                exact hagr r hrd (by omega)
            rw [hg_eq])
        rw [hstep]
        exact sum_bits_cons_step hsum pre lawAt
          (fun j bit => valOfInt (dyadicFloorOnGrid (intOf j) (expOf j) m + if bit then 1 else 0))
          (fun v => g (envSet e dstNArr v))
    -- Unroll the 3 initial assigns of `progSampleLeafCoords` and invoke `hwhile`
    unfold progSampleLeafCoords progForLV
    rw [haltE_seq_const, haltE_assign, haltE_seq_const, haltE_assign,
        haltE_seq_const, haltE_assign, haltE_seq_const, haltE_assign]
    have hinit1 : (evalExpr env (.mul (.var bReg) (.var bReg))).1 = valOfNat (b * b) := by
      simp [evalExpr, hb_e, valOfNat]
    rw [hinit1]
    set eA := envSet env rB2 (valOfNat (b * b))
    have hinit2 : (evalExpr eA (.mul (.const 2) (.var rB2))).1 = valOfNat N2 := by
      simp [eA, evalExpr, valOfNat, N2, pow_two]
    rw [hinit2]
    set eB := envSet eA rLim (valOfNat N2)
    simp only [evalExpr]
    set eC := envSet (envSet eB dstNArr (.arr [])) rP (valOfNat 0)
    have hb0 : bReg ≠ rLim := by have := hne bReg hb_out 0 (by omega); omega
    have hm0 : mReg ≠ rLim := by have := hne mReg hm_out 0 (by omega); omega
    have ht0 : tgtReg ≠ rLim := by have := hne tgtReg ht_out 0 (by omega); omega
    have hd0 : dstNArr ≠ rLim := by have := hne dstNArr hd_out 0 (by omega); omega
    have hFC : Fix eC := ⟨
      by dsimp only [eC, eB, eA]
         rw [envSet_ne _ (hne bReg hb_out 1 (by omega) : bReg ≠ rP), envSet_ne _ hd_ne_b.symm,
           envSet_ne _ hb0,
           envSet_ne _ (hne bReg hb_out 2 (by omega) : bReg ≠ rB2), hb_e],
      by dsimp only [eC, eB, eA]
         rw [envSet_ne _ (hne mReg hm_out 1 (by omega) : mReg ≠ rP), envSet_ne _ hd_ne_m.symm,
           envSet_ne _ hm0,
           envSet_ne _ (hne mReg hm_out 2 (by omega) : mReg ≠ rB2), hm_e],
      by dsimp only [eC, eB, eA]
         rw [envSet_ne _ (hne tgtReg ht_out 1 (by omega) : tgtReg ≠ rP), envSet_ne _ hd_ne_t.symm,
           envSet_ne _ ht0,
           envSet_ne _ (hne tgtReg ht_out 2 (by omega) : tgtReg ≠ rB2), ht_e],
      by dsimp only [eC, eB, eA]
         rw [envSet_ne _ (by omega : rB2 ≠ rP),
           envSet_ne _ (hne dstNArr hd_out 2 (by omega) : dstNArr ≠ rB2).symm,
           envSet_ne _ (by omega : rB2 ≠ rLim), envSet_self],
      by dsimp only [eC, eB]
         rw [envSet_ne _ (by omega : rLim ≠ rP),
           envSet_ne _ hd0.symm, envSet_self]⟩
    have hArrC : eC dstNArr = .arr (List.ofFn (fun j : Fin 0 =>
        valOfInt (dyadicFloorOnGrid (intOf ⟨j.val, by omega⟩) (expOf ⟨j.val, by omega⟩) m +
          if (fun i : Fin 0 => (i.elim0 : Bool)) j then 1 else 0))) := by
      dsimp only [eC]
      rw [envSet_ne _ (hne dstNArr hd_out 1 (by omega) : dstNArr ≠ rP), envSet_self]
      rfl
    change haltE ⟨eC, [whileForR rP rLim body], 0⟩ (fun e' _ => g e') = _
    rw [hwhile N2 0 (Nat.zero_add N2) (fun i => (i.elim0 : Bool)) eC hFC (by simp [eC]) hArrC]
    -- Reindex `Bits (Fin N2)` to `Sec5.LQ (Round.shp q) → Bool` via `lqEquiv q`
    symm
    rw [← Equiv.sum_comp (Equiv.arrowCongr (lqEquiv q) (Equiv.refl Bool))]
    refine Finset.sum_congr rfl fun suf _ => ?_
    refine congrArg₂ (· * ·) ?_ ?_
    · -- Product of `ENNReal.ofReal` equals `ENNReal.ofReal` of product (`FinLaw.pi`)
      have hnn : ∀ j : Fin N2, 0 ≤ (lawAt j).w (suf j) := fun j =>
        (lawAt j).nonneg (suf j)
      have hprod_ofReal : ∏ j : Fin N2, ENNReal.ofReal ((lawAt j).w (suf j)) =
          ENNReal.ofReal (∏ j : Fin N2, (lawAt j).w (suf j)) :=
        (ENNReal.ofReal_prod_of_nonneg (fun j _ => hnn j)).symm
      have hprod_eq : ∏ j : Fin N2, ENNReal.ofReal ((lawAt ⟨0 + j.val, by omega⟩).w (suf j)) =
          ∏ j : Fin N2, ENNReal.ofReal ((lawAt j).w (suf j)) :=
        Finset.prod_congr rfl fun j _ => by
          have hidx : (⟨0 + j.val, by omega⟩ : Fin N2) = j := by ext; simp
          rw [hidx]
      rw [hprod_eq, hprod_ofReal]
      refine congrArg ENNReal.ofReal ?_
      unfold Sec5.leafLaw FinLaw.pi
      dsimp only
      symm
      rw [← Equiv.prod_comp (lqEquiv q)]
      refine Finset.prod_congr rfl fun j _ => ?_
      have hfl : finOfLQ q (lqOfFin q j) = j := (lqEquiv q).symm_apply_apply j
      simp [lawAt, Equiv.arrowCongr, lqEquiv, hfl]
    · -- Match `g (envSet env dstNArr ...)` and `g (envSet eC dstNArr ...)`
      have hvec_eq : Val.arr (List.ofFn (fun j : Fin N2 =>
            valOfInt (dyadicFloorOnGrid (intOf j) (expOf j) m +
              if Fin.append (fun i : Fin 0 => i.elim0) suf (Fin.cast (Nat.zero_add N2).symm j)
              then 1 else 0))) =
          valOfFinVec valOfInt (nsOf (Equiv.arrowCongr (lqEquiv q) (Equiv.refl Bool) suf)) := by
        simp only [valOfFinVec, valOfList, List.map_ofFn]
        refine congrArg Val.arr (congrArg List.ofFn (funext fun j => ?_))
        dsimp only [Function.comp_apply]
        rw [hnq_eq]
        have hcast : Fin.cast (Nat.zero_add N2).symm j = Fin.natAdd 0 j := Fin.ext (by simp)
        have hfl : finOfLQ q (lqOfFin q j) = j := (lqEquiv q).symm_apply_apply j
        rw [hcast, Fin.append_right]
        simp [Equiv.arrowCongr, lqEquiv, hfl]
      rw [hvec_eq]
      set v := valOfFinVec valOfInt (nsOf (Equiv.arrowCongr (lqEquiv q) (Equiv.refl Bool) suf))
      have hdP : dstNArr ≠ rP := hne dstNArr hd_out 1 (by omega)
      have hdB : dstNArr ≠ rB2 := hne dstNArr hd_out 2 (by omega)
      have hcomm : envSet eC dstNArr v =
          envSet (envSet (envSet (envSet env dstNArr v) rB2 (valOfNat (b * b)))
            rLim (valOfNat N2)) rP (valOfNat 0) := by
        funext x
        simp only [eC, eB, eA, envSet]
        split_ifs <;> first | rfl | omega
      rw [hcomm, hg_inv _ rP ⟨by omega, by omega⟩, hg_inv _ rLim ⟨by omega, by omega⟩,
        hg_inv _ rB2 ⟨by omega, by omega⟩]

/-- One coordinate step of `progSampleLeafCoords` produces exact `bern (Int.fract (x / g))`
expectation and runs within the polynomial cost bound. -/
theorem progSampleLeafCoords_spec_and_haltE {q : ℕ} (hq : 4095 ≤ q)
    (bReg mReg tgtReg dstNArr base : ℕ) (T : DyadicMat (2 ^ Depth.bexp q))
    (hb_out : OutBlock bReg base 15) (hm_out : OutBlock mReg base 15)
    (ht_out : OutBlock tgtReg base 15) (hd_out : OutBlock dstNArr base 15)
    (hd_ne_b : dstNArr ≠ bReg) (hd_ne_m : dstNArr ≠ mReg) (hd_ne_t : dstNArr ≠ tgtReg) :
    let b := 2 ^ Depth.bexp q
    let m := Round.gridExp q
    let T' : DyadicMat (2 ^ Round.bB q 0) :=
      Matrix.reindex (finCongr (congrArg (2 ^ ·) (bB_zero q).symm))
        (finCongr (congrArg (2 ^ ·) (bB_zero q).symm)) T
    let nsOf : (Sec5.LQ (Round.shp q) → Bool) → Fin (2 * b ^ 2) → ℤ := fun ω p =>
      Round.nqG (enc0LC q) (Round.gS q) (matToIx hq (Nat.zero_le _) T'.toMat) ω
        (Prog.coordOf (Depth.bexp q) p.val)
    LVSpec (progSampleLeafCoords bReg mReg tgtReg dstNArr base)
      (fun env => env bReg = valOfNat b ∧ env mReg = valOfNat m ∧ env tgtReg = valOfDyadicMat T)
      (fun _ env' => ∃ ω : Sec5.LQ (Round.shp q) → Bool,
        env' dstNArr = valOfFinVec valOfInt (nsOf ω))
      (fun _ => (costSampleLeafCoords b m T.maxBitLen : ENNReal)) ∧
    ∀ (env : ℕ → Val) (g : (ℕ → Val) → ENNReal),
      env bReg = valOfNat b → env mReg = valOfNat m → env tgtReg = valOfDyadicMat T →
      (∀ e r, InBlock r base 15 → ∀ v, g (envSet e r v) = g e) →
      haltE ⟨env, [progSampleLeafCoords bReg mReg tgtReg dstNArr base], 0⟩ (fun e _ => g e) =
        ∑ ω : Sec5.LQ (Round.shp q) → Bool,
          ENNReal.ofReal ((Sec5.leafLaw (Round.gS q) (matToIx hq (Nat.zero_le _) T'.toMat)).w ω) *
            g (envSet env dstNArr (valOfFinVec valOfInt (nsOf ω))) :=
  ⟨progSampleLeafCoords_lv_spec hq bReg mReg tgtReg dstNArr base T
     hb_out hm_out ht_out hd_out hd_ne_b hd_ne_m hd_ne_t,
   progSampleLeafCoords_haltE hq bReg mReg tgtReg dstNArr base T
     hb_out hm_out ht_out hd_out hd_ne_b hd_ne_m hd_ne_t⟩

/-- Push the 7 LSB remainder bits of `remReg` onto `arrReg`. Modifies only `arrReg`. -/
def progPush7Bits (arrReg remReg : ℕ) : DetProg :=
  .assign arrReg (.push (.var arrReg) (.mod (.var remReg) (.const 2))) ;;
  .assign arrReg (.push (.var arrReg) (.mod (.div (.var remReg) (.const 2)) (.const 2))) ;;
  .assign arrReg (.push (.var arrReg) (.mod (.div (.var remReg) (.const 4)) (.const 2))) ;;
  .assign arrReg (.push (.var arrReg) (.mod (.div (.var remReg) (.const 8)) (.const 2))) ;;
  .assign arrReg (.push (.var arrReg) (.mod (.div (.var remReg) (.const 16)) (.const 2))) ;;
  .assign arrReg (.push (.var arrReg) (.mod (.div (.var remReg) (.const 32)) (.const 2))) ;;
  .assign arrReg (.push (.var arrReg) (.mod (.div (.var remReg) (.const 64)) (.const 2)))

lemma progPush7Bits_mods (arrReg remReg : ℕ) :
    (progPush7Bits arrReg remReg).mods = {arrReg} := by
  ext r; simp [progPush7Bits, Stmt.mods]

private lemma rem_div_pow_mod_two_eq_valOfBool (rem k : ℕ) :
    Val.int (((rem : ℤ) / ((2 ^ k : ℕ) : ℤ)) % 2) = valOfBool (rem.testBit k) := by
  have hcast : ((rem : ℤ) / ((2 ^ k : ℕ) : ℤ)) % 2 = (((rem / 2 ^ k) % 2 : ℕ) : ℤ) := rfl
  rw [hcast, Nat.testBit_eq_decide_div_mod_eq]
  rcases Nat.mod_two_eq_zero_or_one (rem / 2 ^ k) with h0 | h1
  · simp [h0, valOfBool]
  · simp [h1, valOfBool]

lemma progPush7Bits_spec (arrReg remReg : ℕ) (hne : arrReg ≠ remReg) (xs : List Bool) (rem : ℕ)
    (hrem : rem < 128) :
    DetSpec (progPush7Bits arrReg remReg)
      (fun env => env arrReg = valOfBitList xs ∧ env remReg = valOfNat rem)
      (fun _ env' => env' arrReg = valOfBitList (xs ++ (List.range 7).map rem.testBit) ∧
        env' remReg = valOfNat rem)
      (fun _ => 60 * (xs.length + 40)) := by
  have h1 : ∀ (ys : List Bool) (k : ℕ) (hk : k < 7),
      DetSpec (.assign arrReg (.push (.var arrReg)
          (if k = 0 then .mod (.var remReg) (.const 2)
           else .mod (.div (.var remReg) (.const (2 ^ k : ℕ))) (.const 2))))
        (fun e => e arrReg = valOfBitList ys ∧ e remReg = valOfNat rem)
        (fun _ e' => e' arrReg = valOfBitList (ys ++ [rem.testBit k]) ∧ e' remReg = valOfNat rem)
        (fun _ => 8 * ys.length + 200) := by
    intro ys k hk
    refine detSpec_last_assign (B := 8 * ys.length + 200) ?_
    intro e ⟨hA, hR⟩
    set bitE : Expr := if k = 0 then .mod (.var remReg) (.const 2)
      else .mod (.div (.var remReg) (.const (2 ^ k : ℕ))) (.const 2)
    have hbit : (evalExpr e bitE).1 = valOfBool (rem.testBit k) := by
      dsimp only [bitE]
      split_ifs with hk0
      · subst hk0
        have := rem_div_pow_mod_two_eq_valOfBool rem 0
        simpa [evalExpr, hR, valOfNat] using this
      · have := rem_div_pow_mod_two_eq_valOfBool rem k
        simpa [evalExpr, hR, valOfNat] using this
    have hpush := evalExpr_push_arr e (.var arrReg) bitE (ys.map valOfBool) hA
    have hbl_ys := bitLen_valOfBitList_le ys
    have hbl_ys' : (Val.arr (ys.map valOfBool)).bitLen ≤ 1 + 4 * ys.length := hbl_ys
    have hrems : rem.size ≤ 7 := Nat.size_le.mpr (by omega)
    have h2ks : (2 ^ k).size ≤ 7 := by rw [nat_size_two_pow]; omega
    have hdivs : (rem / 2 ^ k).size ≤ 7 := le_trans (nat_size_mono (Nat.div_le_self _ _)) hrems
    have h2s : (2 : ℕ).size = 2 := nat_size_two
    have hbl_bit : (valOfBool (rem.testBit k)).bitLen ≤ 3 := bitLen_valOfBool_le _
    refine ⟨⟨?_, by simp [envSet_ne _ hne.symm, hR]⟩, ?_⟩
    · simp only [envSet_self, hpush.1, hbit, valOfBitList, valOfList, List.map_append,
        List.map_singleton]
    · rw [hpush.2, hbit]
      simp only [evalExpr, hA]
      dsimp only [bitE]
      have h2i : (Int.natAbs 2).size = 2 := by decide
      split_ifs
      · simp only [evalExpr, hR, valOfNat, Val.bitLen_int, Int.natAbs_natCast,
          int_natAbs_ofNat_eq, h2s, h2i]
        nlinarith only [hbl_ys, hbl_ys', hrems, hbl_bit]
      · simp only [evalExpr, hR, valOfNat, Val.bitLen_int, Int.natAbs_natCast,
          int_natAbs_ofNat_eq, int_natAbs_natCast_ediv, h2s, h2i]
        nlinarith only [hbl_ys, hbl_ys', hrems, h2ks, hdivs, hbl_bit]
  have hstep : ∀ k (hk : k < 7),
      DetSpec (.assign arrReg (.push (.var arrReg)
          (if k = 0 then .mod (.var remReg) (.const 2)
           else .mod (.div (.var remReg) (.const (2 ^ k : ℕ))) (.const 2))))
        (fun e => e arrReg = valOfBitList (xs ++ (List.range k).map rem.testBit) ∧
          e remReg = valOfNat rem)
        (fun _ e' => e' arrReg = valOfBitList (xs ++ (List.range (k + 1)).map rem.testBit) ∧
          e' remReg = valOfNat rem)
        (fun _ => 8 * (xs.length + 7) + 200) := by
    intro k hk
    refine detSpec_weaken (h1 (xs ++ (List.range k).map rem.testBit) k hk)
      (fun _ h => h) ?_ (fun _ _ => by simp; omega)
    intro _ e' _ ⟨hA, hR⟩ _
    refine ⟨?_, hR⟩
    rw [hA, List.range_succ, List.map_append, List.map_singleton, List.append_assoc]
  have s0 := hstep 0 (by omega)
  have s1 := hstep 1 (by omega)
  have s2 := hstep 2 (by omega)
  have s3 := hstep 3 (by omega)
  have s4 := hstep 4 (by omega)
  have s5 := hstep 5 (by omega)
  have s6 := hstep 6 (by omega)
  unfold progPush7Bits
  refine detSpec_weaken
    (detSpec_step s0 (fun _ _ _ h _ => h)
      (detSpec_step s1 (fun _ _ _ h _ => h)
        (detSpec_step s2 (fun _ _ _ h _ => h)
          (detSpec_step s3 (fun _ _ _ h _ => h)
            (detSpec_step s4 (fun _ _ _ h _ => h)
              (detSpec_step s5 (fun _ _ _ h _ => h) s6))))))
    (fun e h => by simpa using h)
    (fun _ _ _ h _ => h)
    (fun _ _ => by omega)

/-- Deterministic leaf encoder: given the `2 * b^2` sampled integer coordinates in `nArrReg`,
produces both the padded `21 * b^2`-bit leaf code (`Micro.encLB 7`) in `outBitsReg` and the
rounded leaf `DyadicMat b` in `outMatReg`. Scratch block: `[base, base + 12)`. -/
def progEncodeLeaf (bReg mReg nArrReg outBitsReg outMatReg base : ℕ) : DetProg :=
  let rB2 := base
  let rLim := base + 1
  let rP := base + 2
  let rN := base + 3
  let rMag := base + 4
  let rRem := base + 5
  let rQuot := base + 6
  let rJ := base + 7
  let rPad := base + 8
  let rI := base + 9
  let rRow := base + 10
  let rIdx := base + 11
  let encBody : DetProg :=
    .assign rN (.get (.var nArrReg) (.var rP)) ;;
    .ite (eLt (.var rN) (.const 0))
      (.assign outBitsReg (.push (.var outBitsReg) (.const 1)) ;;
       .assign rMag (eNeg (.var rN)))
      (.assign outBitsReg (.push (.var outBitsReg) (.const 0)) ;;
       .assign rMag (.var rN)) ;;
    .assign rRem (.mod (.var rMag) (.const 128)) ;;
    .assign rQuot (.div (.var rMag) (.const 128)) ;;
    progPush7Bits outBitsReg rRem ;;
    progFor rJ rQuot (.assign outBitsReg (.push (.var outBitsReg) (.const 1))) ;;
    .assign outBitsReg (.push (.var outBitsReg) (.const 0))
  let matInner : DetProg :=
    .assign rIdx (.add (.var rI) (.mul (.var rJ) (.var bReg))) ;;
    .assign rRow (.push (.var rRow)
      (eTriple (.get (.var nArrReg) (.var rIdx))
        (.get (.var nArrReg) (.add (.var rB2) (.var rIdx)))
        (.var mReg)))
  let matOuter : DetProg :=
    .assign rRow .emptyArr ;;
    progFor rJ bReg matInner ;;
    .assign outMatReg (.push (.var outMatReg) (.var rRow))
  .assign rB2 (.mul (.var bReg) (.var bReg)) ;;
  .assign rLim (.mul (.const 2) (.var rB2)) ;;
  .assign outBitsReg .emptyArr ;;
  progFor rP rLim encBody ;;
  .assign rPad (.sub (.mul (.const 21) (.var rB2)) (.len (.var outBitsReg))) ;;
  progFor rJ rPad (.assign outBitsReg (.push (.var outBitsReg) (.const 0))) ;;
  .assign outMatReg .emptyArr ;;
  progFor rI bReg matOuter

lemma progEncodeLeaf_mods (bReg mReg nArrReg outBitsReg outMatReg base : ℕ) :
    ∀ r ∈ (progEncodeLeaf bReg mReg nArrReg outBitsReg outMatReg base).mods,
      r = outBitsReg ∨ r = outMatReg ∨ InBlock r base 12 := by
  intro r hr
  revert r hr
  simp only [progEncodeLeaf, progFor_mods, progPush7Bits_mods, Stmt.mods, Finset.mem_union,
    Finset.mem_singleton, or_imp, forall_and, forall_eq]
  repeat' (apply And.intro)
  all_goals first
    | exact Or.inl trivial
    | exact Or.inl rfl
    | exact Or.inr (Or.inl trivial)
    | exact Or.inr (Or.inl rfl)
    | exact Or.inr (Or.inr ⟨by omega, by omega⟩)

/-- Polynomial bit-cost upper bound for `progEncodeLeaf`. -/
def costEncodeLeaf (b m : ℕ) : ℕ :=
  100000 * (b + 1) ^ 6 * (b + m + 20)

private lemma progEncodeLeaf_matOuter_spec (bexp m : ℕ)
    (bReg mReg nArrReg outBitsReg outMatReg base : ℕ)
    (nq : Prog.LQb bexp → ℤ) (htot : Prog.tot nq ≤ 384 * (2 ^ bexp) ^ 2)
    (hb_out : OutBlock bReg base 12) (hm_out : OutBlock mReg base 12)
    (hn_out : OutBlock nArrReg base 12) (hob_out : OutBlock outBitsReg base 12)
    (hom_out : OutBlock outMatReg base 12)
    (hob_ne_om : outBitsReg ≠ outMatReg)
    (hom_ne_b : outMatReg ≠ bReg) (hom_ne_m : outMatReg ≠ mReg) (hom_ne_n : outMatReg ≠ nArrReg)
    (i : ℕ) (hi : i < 2 ^ bexp) :
    let b := 2 ^ bexp
    let N2 := 2 * b ^ 2
    let KL := 21 * b ^ 2
    let ns : Fin N2 → ℤ := fun p => nq (Prog.coordOf bexp p.val)
    let C := leafMatOfInts b m ns
    let fRows : Fin b → Val := fun r => valOfFinVec valOfDyadicC (C r)
    let rB2 := base; let rLim := base + 1; let rJ := base + 7
    let rI := base + 9; let rRow := base + 10; let rIdx := base + 11
    let Fix : (ℕ → Val) → Prop := fun env =>
      env bReg = valOfNat b ∧ env mReg = valOfNat m ∧ env nArrReg = valOfFinVec valOfInt ns ∧
      env rB2 = valOfNat (b * b) ∧ env rLim = valOfNat N2
    let matInner : DetProg :=
      .assign rIdx (.add (.var rI) (.mul (.var rJ) (.var bReg))) ;;
      .assign rRow (.push (.var rRow)
        (eTriple (.get (.var nArrReg) (.var rIdx))
          (.get (.var nArrReg) (.add (.var rB2) (.var rIdx)))
          (.var mReg)))
    let matOuter : DetProg :=
      .assign rRow .emptyArr ;;
      progFor rJ bReg matInner ;;
      .assign outMatReg (.push (.var outMatReg) (.var rRow))
    DetSpec matOuter
      (fun e => (Fix e ∧ e outBitsReg = valOfBits (Micro.encLB 7 bexp KL nq) ∧
          e outMatReg = partialRow fRows i (le_of_lt hi)) ∧
        e rI = valOfNat i ∧ e bReg = valOfNat b)
      (fun _ e' => Fix e' ∧ e' outBitsReg = valOfBits (Micro.encLB 7 bexp KL nq) ∧
        e' outMatReg = partialRow fRows (i + 1) hi)
      (fun _ => 200 * (b + 1) ^ 3 * (b + m + 20)) := by
  intro b N2 KL ns C fRows rB2 rLim rJ rI rRow rIdx Fix matInner matOuter
  have hb_pos : 0 < b := by positivity
  have hne : ∀ (reg : ℕ), OutBlock reg base 12 → ∀ off < 12, reg ≠ base + off :=
    fun reg hout off hoff => outBlock_ne_inBlock hout ⟨by omega, by omega⟩
  have hmag_le : ∀ p : Fin N2, (ns p).natAbs ≤ 384 * b ^ 2 := fun p =>
    le_trans (Finset.single_le_sum (f := fun q : Prog.LQb bexp => (nq q).natAbs)
      (fun _ _ => Nat.zero_le _) (Finset.mem_univ (Prog.coordOf bexp p.val))) htot
  have hbs : b.size ≤ b := nat_size_le_self b
  have hms : m.size ≤ m := nat_size_le_self m
  have hb2s : (b * b).size ≤ 2 * b := by have := nat_size_mul_le b b; omega
  have hN2s : N2.size ≤ 2 * b + 2 := by
    have h1 : N2 = 2 * (b * b) := by simp [N2, pow_two]
    rw [h1]; have := nat_size_two_mul_le (b * b); omega
  have hns_sz : ∀ p : Fin N2, (ns p).natAbs.size ≤ 2 * b + 10 := fun p => by
    have h1 : (ns p).natAbs.size ≤ (384 * b ^ 2).size := nat_size_mono (hmag_le p)
    have h2 := nat_size_mul_le 384 (b ^ 2)
    have h3 := nat_size_pow_le b 2
    have h384 : (384 : ℕ).size = 9 := by decide
    omega
  have hnArr_bl : (valOfFinVec valOfInt ns).bitLen ≤ 1 + N2 * (2 * b + 13) := by
    have h := bitLen_valOfFinVec_le (fun p =>
      (by have h1 := bitLen_valOfInt (ns p); have h2 := hns_sz p; omega :
        (valOfInt (ns p)).bitLen ≤ 2 * b + 12))
    rwa [show 1 + (2 * b + 12) = 2 * b + 13 by omega] at h
  have hFix_set : ∀ env off, 2 ≤ off → off < 12 → ∀ v, Fix env → Fix (envSet env (base + off) v) := by
    intro env off h2 h12 v ⟨h1, h2', h3, h4, h5⟩
    exact ⟨by simp [envSet_ne _ (hne bReg hb_out off h12), h1],
      by simp [envSet_ne _ (hne mReg hm_out off h12), h2'],
      by simp [envSet_ne _ (hne nArrReg hn_out off h12), h3],
      by simp [envSet_ne _ (by omega : rB2 ≠ base + off), h4],
      by simp [envSet_ne _ (by omega : rLim ≠ base + off), h5]⟩
  have hFix_om : ∀ env v, Fix env → Fix (envSet env outMatReg v) := by
    intro env v ⟨h1, h2, h3, h4, h5⟩
    exact ⟨by simp [envSet_ne _ hom_ne_b.symm, h1],
      by simp [envSet_ne _ hom_ne_m.symm, h2],
      by simp [envSet_ne _ hom_ne_n.symm, h3],
      by rw [envSet_ne _ (show rB2 ≠ outMatReg from (hne outMatReg hom_out 0 (by omega)).symm)]; exact h4,
      by rw [envSet_ne _ (show rLim ≠ outMatReg from (hne outMatReg hom_out 1 (by omega)).symm)]; exact h5⟩
  have hC_ent_bl : ∀ r c : Fin b, (valOfDyadicC (C r c)).bitLen ≤ 4 * b + m + 40 := fun r c => by
    have h1 := bitLen_valOfDyadicC (C r c)
    have hre := hns_sz ⟨r.val + c.val * b, by
      have h1' : (c.val + 1) * b ≤ b * b := Nat.mul_le_mul_right b c.isLt
      dsimp only [N2]; nlinarith only [h1', r.isLt, pow_two b]⟩
    have him := hns_sz ⟨b * b + (r.val + c.val * b), by
      have h1' : (c.val + 1) * b ≤ b * b := Nat.mul_le_mul_right b c.isLt
      dsimp only [N2]; nlinarith only [h1', r.isLt, pow_two b]⟩
    rw [h1]; simp only [C, leafMatOfInts]; omega
  have hC_row_bl : ∀ r : Fin b, (fRows r).bitLen ≤ 1 + b * (4 * b + m + 41) := fun r => by
    have h := bitLen_valOfFinVec_le (fun c => hC_ent_bl r c)
    rwa [show 1 + (4 * b + m + 40) = 4 * b + m + 41 by omega] at h
  set fi : Fin b := ⟨i, hi⟩
  set fCols : Fin b → Val := fun j => valOfDyadicC (C fi j)
  set U2 := (b + 1) ^ 2 * (b + m + 20)
  set U3 := (b + 1) ^ 3 * (b + m + 20)
  have hU2_pos : 1 ≤ U2 := Nat.one_le_of_lt (by dsimp only [U2]; positivity)
  have hU3_pos : 1 ≤ U3 := Nat.one_le_of_lt (by dsimp only [U3]; positivity)
  have hna_le : (valOfFinVec valOfInt ns).bitLen ≤ 1 + 4 * U2 := by
    have h1 : N2 ≤ 2 * (b + 1) ^ 2 := by
      have hsq : b ^ 2 ≤ (b + 1) ^ 2 := Nat.pow_le_pow_left (by omega) 2
      dsimp only [N2]; omega
    have h2 : N2 * (2 * b + 13) ≤ (2 * (b + 1) ^ 2) * (2 * (b + m + 20)) :=
      Nat.mul_le_mul h1 (by omega)
    have h3 : (2 * (b + 1) ^ 2) * (2 * (b + m + 20)) = 4 * U2 := by dsimp only [U2]; ring
    omega
  have hi_b : i < b := hi
  have hMatInner : ∀ j (hj : j < b),
      DetSpec matInner
        (fun e => (Fix e ∧ e outBitsReg = valOfBits (Micro.encLB 7 bexp KL nq) ∧
            e outMatReg = partialRow fRows i (le_of_lt hi) ∧
            e rI = valOfNat i ∧ e rRow = partialRow fCols j (le_of_lt hj)) ∧
          e rJ = valOfNat j ∧ e bReg = valOfNat b)
        (fun _ e' => Fix e' ∧ e' outBitsReg = valOfBits (Micro.encLB 7 bexp KL nq) ∧
          e' outMatReg = partialRow fRows i (le_of_lt hi) ∧
          e' rI = valOfNat i ∧ e' rRow = partialRow fCols (j + 1) hj)
        (fun _ => 100 * U2) := by
    intro j hj
    set fj : Fin b := ⟨j, hj⟩
    have hidx_lt : i + j * b < b * b := by
      have h1' : (j + 1) * b ≤ b * b := Nat.mul_le_mul_right b hj
      nlinarith only [h1', hi_b]
    have hidx1_lt : i + j * b < N2 := by dsimp only [N2]; nlinarith only [hidx_lt, pow_two b]
    have hidx2_lt : b * b + (i + j * b) < N2 := by dsimp only [N2]; nlinarith only [hidx_lt, pow_two b]
    apply detSpec_weaken_const
    · apply detSpec_step_assign (B₁ := 10 * (b + 2) ^ 2)
        (Mid := fun e => Fix e ∧ e outBitsReg = valOfBits (Micro.encLB 7 bexp KL nq) ∧
          e outMatReg = partialRow fRows i (le_of_lt hi) ∧
          e rI = valOfNat i ∧ e rRow = partialRow fCols j (le_of_lt hj) ∧
          e rIdx = valOfNat (i + j * b))
      · intro e ⟨⟨hF, hOB, hOM, hI, hRow⟩, hJ, _⟩
        have hval : (evalExpr e (.add (.var rI) (.mul (.var rJ) (.var bReg)))).1 =
            valOfNat (i + j * b) := by
          simp [evalExpr, hI, hJ, hF.1, valOfNat]
        refine ⟨⟨hFix_set e 11 (by omega) (by omega) _ hF,
          by rw [envSet_ne _ (hne outBitsReg hob_out 11 (by omega)), hOB],
          by rw [envSet_ne _ (hne outMatReg hom_out 11 (by omega)), hOM],
          by simp [envSet_ne _ (by omega : rI ≠ rIdx), hI],
          by simp [envSet_ne _ (by omega : rRow ≠ rIdx), hRow], by simp [hval]⟩, ?_⟩
        have his : i.size ≤ b := le_trans (nat_size_mono (le_of_lt hi)) hbs
        have hjs : j.size ≤ b := le_trans (nat_size_mono (le_of_lt hj)) hbs
        have hjbs : (j * b).size ≤ 2 * b := by have := nat_size_mul_le j b; omega
        simp only [evalExpr, hI, hJ, hF.1, valOfNat, Val.bitLen_int, Int.natAbs_natCast,
          int_natAbs_natCast_mul]
        nlinarith only [his, hjs, hbs, hjbs]
      refine detSpec_last_assign (B := 60 * U2) ?_
      intro e ⟨hF, hOB, hOM, hI, hRow, hIdx⟩
      obtain ⟨hadd_v, hadd_c⟩ := evalExpr_add_nat e (.var rB2) (.var rIdx) (b * b) (i + j * b)
        hF.2.2.2.1 hIdx
      obtain ⟨hg1_v, hg1_c⟩ := evalExpr_get_valOfFinVec valOfInt ns e (.var nArrReg) (.var rIdx)
        hidx1_lt hF.2.2.1 hIdx
      obtain ⟨hg2_v, hg2_c⟩ := evalExpr_get_valOfFinVec valOfInt ns e (.var nArrReg)
        (.add (.var rB2) (.var rIdx)) hidx2_lt hF.2.2.1 hadd_v
      obtain ⟨ht_v, ht_c⟩ := evalExpr_eTriple e (.get (.var nArrReg) (.var rIdx))
        (.get (.var nArrReg) (.add (.var rB2) (.var rIdx))) (.var mReg)
        (valOfInt (ns ⟨i + j * b, hidx1_lt⟩)) (valOfInt (ns ⟨b * b + (i + j * b), hidx2_lt⟩))
        (valOfNat m) hg1_v hg2_v hF.2.1
      have htri_eq : (evalExpr e (eTriple (.get (.var nArrReg) (.var rIdx))
          (.get (.var nArrReg) (.add (.var rB2) (.var rIdx))) (.var mReg))).1 = fCols fj := by
        rw [ht_v]; rfl
      obtain ⟨hp_v, hp_c⟩ := evalExpr_push_partialRow fCols hj e (.var rRow) _ hRow htri_eq
      refine ⟨⟨hFix_set e 10 (by omega) (by omega) _ hF,
        by rw [envSet_ne _ (hne outBitsReg hob_out 10 (by omega)), hOB],
        by rw [envSet_ne _ (hne outMatReg hom_out 10 (by omega)), hOM],
        by simp [envSet_ne _ (by omega : rI ≠ rRow), hI], by simp [hp_v]⟩, ?_⟩
      rw [hp_c, ht_c, hg1_c, hg2_c, hadd_c]
      have hidxs : (i + j * b).size ≤ 2 * b + 2 := le_trans (nat_size_mono (le_of_lt hidx1_lt)) hN2s
      have hidx2s : (b * b + (i + j * b)).size ≤ 2 * b + 2 :=
        le_trans (nat_size_mono (le_of_lt hidx2_lt)) hN2s
      have hns1 := hns_sz ⟨i + j * b, hidx1_lt⟩
      have hns2 := hns_sz ⟨b * b + (i + j * b), hidx2_lt⟩
      have hpr := bitLen_partialRow_le fCols j (le_of_lt hj) (fun k => hC_ent_bl fi k)
      have hcl : (fCols ⟨j, hj⟩).bitLen ≤ 4 * b + m + 40 := hC_ent_bl fi fj
      have hpr_le : (partialRow fCols j (le_of_lt hj)).bitLen ≤ 1 + 4 * U2 := by
        have h1 : j * (1 + (4 * b + m + 40)) ≤ (b + 1) ^ 2 * (4 * (b + m + 20)) :=
          Nat.mul_le_mul (le_trans (le_of_lt hj) (le_trans (by omega) (Nat.le_self_pow (by decide) (b + 1))))
            (by omega)
        have h2 : (b + 1) ^ 2 * (4 * (b + m + 20)) = 4 * U2 := by dsimp only [U2]; ring
        omega
      have hlin_U2 : b + m + 20 ≤ U2 := Nat.le_mul_of_pos_left _ (by positivity)
      simp only [evalExpr, hRow, hF.2.2.1, hF.2.2.2.1, hF.2.1, hIdx, bitLen_valOfInt,
        bitLen_valOfNat]
      omega
    · have hb2 : (b + 2) ^ 2 ≤ 4 * (b + 1) ^ 2 := by nlinarith only [hb_pos]
      have h1 : 10 * (b + 2) ^ 2 ≤ 4 * U2 := by
        have h2 : 10 * (b + 1) ^ 2 ≤ U2 := by
          dsimp only [U2]; rw [mul_comm]; exact Nat.mul_le_mul_left _ (by omega)
        omega
      omega
  have hrJ_notin : rJ ∉ matInner.mods := by
    simp only [matInner, Stmt.mods, Finset.mem_union, Finset.mem_singleton]; omega
  have hb_notin : bReg ∉ matInner.mods := by
    simp only [matInner, Stmt.mods, Finset.mem_union, Finset.mem_singleton]
    rcases hb_out with hlt | hge <;> omega
  have hForJ := detSpec_for rJ bReg b matInner
    (fun j e => ∃ hj : j ≤ b, Fix e ∧ e outBitsReg = valOfBits (Micro.encLB 7 bexp KL nq) ∧
      e outMatReg = partialRow fRows i (le_of_lt hi) ∧
      e rI = valOfNat i ∧ e rRow = partialRow fCols j hj)
    (100 * U2)
    (hne bReg hb_out 7 (by omega)).symm hrJ_notin hb_notin
    (fun _ e v ⟨hj, hF, hOB, hOM, hI, hRow⟩ =>
      ⟨hj, hFix_set e 7 (by omega) (by omega) v hF,
       by rw [envSet_ne _ (hne outBitsReg hob_out 7 (by omega)), hOB],
       by rw [envSet_ne _ (hne outMatReg hom_out 7 (by omega)), hOM],
       by simp [envSet_ne _ (by omega : rI ≠ rJ), hI],
       by simp [envSet_ne _ (by omega : rRow ≠ rJ), hRow]⟩)
    (fun j hj => detSpec_weaken (hMatInner j hj)
      (fun _ ⟨⟨_, h1, h2, h3, h4, h5⟩, h6, h7⟩ => ⟨⟨h1, h2, h3, h4, h5⟩, h6, h7⟩)
      (fun _ _ _ ⟨h1, h2, h3, h4, h5⟩ _ => ⟨hj, h1, h2, h3, h4, h5⟩)
      (fun _ _ => le_rfl))
  apply detSpec_weaken_const
  · apply detSpec_step_assign (B₁ := 2)
      (Mid := fun e => (∃ hj : 0 ≤ b, Fix e ∧ e outBitsReg = valOfBits (Micro.encLB 7 bexp KL nq) ∧
        e outMatReg = partialRow fRows i (le_of_lt hi) ∧
        e rI = valOfNat i ∧ e rRow = partialRow fCols 0 hj) ∧ e bReg = valOfNat b)
    · intro e ⟨⟨hF, hOB, hOM⟩, hI, _⟩
      refine ⟨⟨⟨Nat.zero_le b, hFix_set e 10 (by omega) (by omega) _ hF,
        by rw [envSet_ne _ (hne outBitsReg hob_out 10 (by omega)), hOB],
        by rw [envSet_ne _ (hne outMatReg hom_out 10 (by omega)), hOM],
        by simp [envSet_ne _ (by omega : rI ≠ rRow), hI], by simp [evalExpr, partialRow]⟩,
        by rw [envSet_ne _ (hne bReg hb_out 10 (by omega)), hF.1]⟩, by simp [evalExpr]⟩
    apply detSpec_step hForJ
      (Mid := fun e => Fix e ∧ e outBitsReg = valOfBits (Micro.encLB 7 bexp KL nq) ∧
        e outMatReg = partialRow fRows i (le_of_lt hi) ∧ e rRow = fRows fi)
      (fun _ _ _ ⟨⟨_, hF, hOB, hOM, _, hRow⟩, _, _⟩ _ => ⟨hF, hOB, hOM, by
        rw [hRow]; simp only [partialRow, fRows, fCols, valOfFinVec]
        congr 1; apply List.ext_getElem <;> simp⟩)
    refine detSpec_last_assign (B := 20 * U2) ?_
    intro e ⟨hF, hOB, hOM, hRow⟩
    obtain ⟨hv, hc⟩ := evalExpr_push_partialRow fRows hi e (.var outMatReg) (.var rRow) hOM hRow
    refine ⟨⟨hFix_om e _ hF, by simp [envSet_ne _ hob_ne_om, hOB], by simp [hv]⟩, ?_⟩
    rw [hc]
    have hpo := bitLen_partialRow_le fRows i (le_of_lt hi) hC_row_bl
    have hro := hC_row_bl fi
    have hro_le : (fRows ⟨i, hi⟩).bitLen ≤ 1 + 4 * U2 := by
      have h1 : b * (4 * b + m + 41) ≤ (b + 1) ^ 2 * (4 * (b + m + 20)) :=
        Nat.mul_le_mul (le_trans (by omega) (Nat.le_self_pow (by decide) (b + 1))) (by omega)
      have h2 : (b + 1) ^ 2 * (4 * (b + m + 20)) = 4 * U2 := by dsimp only [U2]; ring
      change (fRows fi).bitLen ≤ 1 + 4 * U2; omega
    have hpo_le : (partialRow fRows i (le_of_lt hi)).bitLen ≤ 1 + 5 * U2 := by
      have h1 : 1 + (1 + b * (4 * b + m + 41)) ≤ (b + 1) * (5 * (b + m + 20)) := by nlinarith only [hb_pos]
      have h2 : i * (1 + (1 + b * (4 * b + m + 41))) ≤ (b + 1) * ((b + 1) * (5 * (b + m + 20))) :=
        Nat.mul_le_mul (by omega) h1
      have h3 : (b + 1) * ((b + 1) * (5 * (b + m + 20))) = 5 * U2 := by dsimp only [U2]; ring
      omega
    have hro_fi : (fRows fi).bitLen = (fRows ⟨i, hi⟩).bitLen := rfl
    have hU2_ge : 20 ≤ U2 :=
      le_trans (by omega : 20 ≤ b + m + 20) (Nat.le_mul_of_pos_left _ (by positivity))
    simp only [evalExpr, hOM, hRow, hro_fi]
    omega
  · have hstep : 5 * b.size + 17 + (1 + 100 * U2 + (2 * b.size + 10)) ≤ 120 * U2 := by
      have h1 : 7 * b.size + 28 ≤ 20 * (b + m + 20) := by omega
      have h2 : b + m + 20 ≤ U2 := Nat.le_mul_of_pos_left _ (by positivity)
      omega
    have hloop : b * (5 * b.size + 17 + (1 + 100 * U2 + (2 * b.size + 10))) ≤ 120 * U3 := by
      calc b * (5 * b.size + 17 + (1 + 100 * U2 + (2 * b.size + 10)))
          ≤ (b + 1) * (120 * U2) := Nat.mul_le_mul (by omega) hstep
        _ = 120 * U3 := by dsimp only [U2, U3]; ring
    have hU2_U3 : U2 ≤ U3 := Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by omega) (by decide))
    have htail : 5 * b.size + 17 ≤ 10 * U3 := by
      have h1 : 5 * b.size + 17 ≤ 10 * (b + m + 20) := by omega
      have h2 : b + m + 20 ≤ U3 := Nat.le_mul_of_pos_left _ (by positivity)
      omega
    have h200 : 200 * (b + 1) ^ 3 * (b + m + 20) = 200 * U3 := by dsimp only [U3]; ring
    omega

theorem progEncodeLeaf_spec (bexp m : ℕ) (bReg mReg nArrReg outBitsReg outMatReg base : ℕ)
    (nq : Prog.LQb bexp → ℤ) (htot : Prog.tot nq ≤ 384 * (2 ^ bexp) ^ 2)
    (hb_out : OutBlock bReg base 12) (hm_out : OutBlock mReg base 12)
    (hn_out : OutBlock nArrReg base 12) (hob_out : OutBlock outBitsReg base 12)
    (hom_out : OutBlock outMatReg base 12)
    (hob_ne_b : outBitsReg ≠ bReg) (hob_ne_m : outBitsReg ≠ mReg)
    (hob_ne_n : outBitsReg ≠ nArrReg) (hob_ne_om : outBitsReg ≠ outMatReg)
    (hom_ne_b : outMatReg ≠ bReg) (hom_ne_m : outMatReg ≠ mReg)
    (hom_ne_n : outMatReg ≠ nArrReg) :
    let b := 2 ^ bexp
    let ns : Fin (2 * b ^ 2) → ℤ := fun p => nq (Prog.coordOf bexp p.val)
    DetSpec (progEncodeLeaf bReg mReg nArrReg outBitsReg outMatReg base)
      (fun env => env bReg = valOfNat b ∧ env mReg = valOfNat m ∧
        env nArrReg = valOfFinVec valOfInt ns)
      (fun _ env' =>
        env' outBitsReg = valOfBits (Micro.encLB 7 bexp (21 * b ^ 2) nq) ∧
        env' outMatReg = valOfDyadicMat (leafMatOfInts b m ns))
      (fun _ => costEncodeLeaf b m) := by
  intro b ns
  set rB2 := base; set rLim := base + 1; set rP := base + 2; set rN := base + 3
  set rMag := base + 4; set rRem := base + 5; set rQuot := base + 6; set rJ := base + 7
  set rPad := base + 8; set rI := base + 9; set rRow := base + 10; set rIdx := base + 11
  let N2 := 2 * b ^ 2
  set KL := 21 * b ^ 2
  have hb_pos : 0 < b := by positivity
  have hne : ∀ (reg : ℕ), OutBlock reg base 12 → ∀ off < 12, reg ≠ base + off :=
    fun reg hout off hoff => outBlock_ne_inBlock hout ⟨by omega, by omega⟩
  have hlen_full : (Micro.encListB 7 bexp nq).length ≤ KL :=
    Micro.length_encListB_le bexp nq htot
  -- Prefix of `Micro.blocks` up to index `p`
  let prefBits : ℕ → List Bool := fun p =>
    Micro.blocks 7 (Prog.sgnL nq) (fun i => Prog.mag nq i % 2 ^ 7)
      (fun i => Prog.mag nq i / 2 ^ 7) p
  have hpref_full : prefBits N2 = Micro.encListB 7 bexp nq := by
    simp [prefBits, Micro.encListB, N2, k2_pow_eq, b]
  have hpref_le : ∀ p, p ≤ N2 → (prefBits p).length ≤ KL := by
    intro p hp
    have hsplit : prefBits N2 = prefBits p ++
        ((List.range (N2 - p)).map (· + p)).flatMap (fun i =>
          Micro.blk 7 (Prog.sgnL nq i) (Prog.mag nq i % 2 ^ 7) (Prog.mag nq i / 2 ^ 7)) := by
      unfold prefBits Micro.blocks
      have hr : List.range N2 = List.range p ++ (List.range (N2 - p)).map (· + p) := by
        have h1 : N2 = p + (N2 - p) := by omega
        conv_lhs => rw [h1, List.range_add]
        congr 1; exact List.map_congr_left fun x _ => Nat.add_comm p x
      rw [hr, List.flatMap_append]
    have hle : (prefBits p).length ≤ (prefBits N2).length := by
      rw [hsplit, List.length_append]; omega
    exact le_trans hle (hpref_full ▸ hlen_full)
  have hmag_le : ∀ p : Fin N2, (ns p).natAbs ≤ 384 * b ^ 2 := by
    intro p
    exact le_trans (Finset.single_le_sum (f := fun q : Prog.LQb bexp => (nq q).natAbs)
      (fun _ _ => Nat.zero_le _) (Finset.mem_univ (Prog.coordOf bexp p.val))) htot
  have hbs : b.size ≤ b := nat_size_le_self b
  have hms : m.size ≤ m := nat_size_le_self m
  have hb2s : (b * b).size ≤ 2 * b := by have := nat_size_mul_le b b; omega
  have hN2s : N2.size ≤ 2 * b + 2 := by
    have h1 : N2 = 2 * (b * b) := by simp [N2, pow_two]
    rw [h1]; have := nat_size_two_mul_le (b * b); omega
  have hns_sz : ∀ p : Fin N2, (ns p).natAbs.size ≤ 2 * b + 10 := fun p => by
    have h1 : (ns p).natAbs.size ≤ (384 * b ^ 2).size := nat_size_mono (hmag_le p)
    have h2 := nat_size_mul_le 384 (b ^ 2)
    have h3 := nat_size_pow_le b 2
    have h384 : (384 : ℕ).size = 9 := by decide
    omega
  have hnArr_bl : (valOfFinVec valOfInt ns).bitLen ≤ 1 + N2 * (2 * b + 13) := by
    have h := bitLen_valOfFinVec_le (fun p =>
      (by have h1 := bitLen_valOfInt (ns p); have h2 := hns_sz p; omega :
        (valOfInt (ns p)).bitLen ≤ 2 * b + 12))
    rwa [show 1 + (2 * b + 12) = 2 * b + 13 by omega] at h
  set Fix : (ℕ → Val) → Prop := fun env =>
    env bReg = valOfNat b ∧ env mReg = valOfNat m ∧ env nArrReg = valOfFinVec valOfInt ns ∧
    env rB2 = valOfNat (b * b) ∧ env rLim = valOfNat N2
  have hFix_set : ∀ env off, 2 ≤ off → off < 12 → ∀ v, Fix env → Fix (envSet env (base + off) v) := by
    intro env off h2 h12 v ⟨h1, h2', h3, h4, h5⟩
    exact ⟨by simp [envSet_ne _ (hne bReg hb_out off h12), h1],
      by simp [envSet_ne _ (hne mReg hm_out off h12), h2'],
      by simp [envSet_ne _ (hne nArrReg hn_out off h12), h3],
      by simp [envSet_ne _ (by omega : rB2 ≠ base + off), h4],
      by simp [envSet_ne _ (by omega : rLim ≠ base + off), h5]⟩
  have hFix_ob : ∀ env v, Fix env → Fix (envSet env outBitsReg v) := by
    intro env v ⟨h1, h2, h3, h4, h5⟩
    exact ⟨by simp [envSet_ne _ hob_ne_b.symm, h1],
      by simp [envSet_ne _ hob_ne_m.symm, h2],
      by simp [envSet_ne _ hob_ne_n.symm, h3],
      by rw [envSet_ne _ (show rB2 ≠ outBitsReg from (hne outBitsReg hob_out 0 (by omega)).symm)]; exact h4,
      by rw [envSet_ne _ (show rLim ≠ outBitsReg from (hne outBitsReg hob_out 1 (by omega)).symm)]; exact h5⟩
  have hFix_om : ∀ env v, Fix env → Fix (envSet env outMatReg v) := by
    intro env v ⟨h1, h2, h3, h4, h5⟩
    exact ⟨by simp [envSet_ne _ hom_ne_b.symm, h1],
      by simp [envSet_ne _ hom_ne_m.symm, h2],
      by simp [envSet_ne _ hom_ne_n.symm, h3],
      by rw [envSet_ne _ (show rB2 ≠ outMatReg from (hne outMatReg hom_out 0 (by omega)).symm)]; exact h4,
      by rw [envSet_ne _ (show rLim ≠ outMatReg from (hne outMatReg hom_out 1 (by omega)).symm)]; exact h5⟩
  -- Part A: Encode all `N2` coordinates into `Micro.encListB 7 bexp nq`
  set encBody : DetProg :=
    .assign rN (.get (.var nArrReg) (.var rP)) ;;
    .ite (eLt (.var rN) (.const 0))
      (.assign outBitsReg (.push (.var outBitsReg) (.const 1)) ;;
       .assign rMag (eNeg (.var rN)))
      (.assign outBitsReg (.push (.var outBitsReg) (.const 0)) ;;
       .assign rMag (.var rN)) ;;
    .assign rRem (.mod (.var rMag) (.const 128)) ;;
    .assign rQuot (.div (.var rMag) (.const 128)) ;;
    progPush7Bits outBitsReg rRem ;;
    progFor rJ rQuot (.assign outBitsReg (.push (.var outBitsReg) (.const 1))) ;;
    .assign outBitsReg (.push (.var outBitsReg) (.const 0))
  have hEncBody : ∀ p, p < N2 →
      DetSpec encBody
        (fun env => (Fix env ∧ env outBitsReg = valOfBitList (prefBits p)) ∧
          env rP = valOfNat p ∧ env rLim = valOfNat N2)
        (fun _ env' => Fix env' ∧ env' outBitsReg = valOfBitList (prefBits (p + 1)))
        (fun _ => 2000 * (b + 1) ^ 2 * (b + 20) + 1000 * (Prog.mag nq p / 128) * (b + 1) ^ 2) := by
    intro p hp
    set fp : Fin N2 := ⟨p, hp⟩
    set nval : ℤ := ns fp
    set sgn : Bool := Prog.sgnL nq p
    set mag : ℕ := Prog.mag nq p
    set rem : ℕ := mag % 128
    set quot : ℕ := mag / 128
    have hmag_eq : mag = nval.natAbs := rfl
    have hsgn_eq : sgn = decide (nval < 0) := rfl
    have hmag_bd : mag ≤ 384 * b ^ 2 := hmag_le fp
    have hquot_bd : quot ≤ 3 * b ^ 2 := by omega
    have hpref_succ : prefBits (p + 1) = prefBits p ++ Micro.blk 7 sgn rem quot := by
      simp only [prefBits, Micro.blocks, List.range_succ, List.flatMap_append,
        List.flatMap_singleton]
      rfl
    have hlen_p1 : (prefBits p).length + (7 + 2 + quot) ≤ KL := by
      have h1 := hpref_le (p + 1) (by omega)
      rw [hpref_succ, List.length_append, Micro.length_blk] at h1
      exact h1
    have hlen_p : (prefBits p).length ≤ KL := by omega
    apply detSpec_weaken_const
    · apply detSpec_step_assign (B₁ := 10 * (b + 1) ^ 2 * (b + 10))
        (Mid := fun e => Fix e ∧ e outBitsReg = valOfBitList (prefBits p) ∧
          e rN = valOfInt nval)
      · intro e ⟨⟨hF, hOB⟩, hP, _⟩
        obtain ⟨hv, hc⟩ := evalExpr_get_valOfFinVec valOfInt ns e (.var nArrReg) (.var rP)
          hp hF.2.2.1 hP
        refine ⟨⟨hFix_set e 3 (by omega) (by omega) _ hF,
          by rw [envSet_ne _ (hne outBitsReg hob_out 3 (by omega)), hOB],
          by simp [hv, nval, fp]⟩, ?_⟩
        rw [hc]
        have hps : p.size ≤ 2 * b + 2 := le_trans (nat_size_mono (le_of_lt hp)) hN2s
        have hna : (valOfFinVec valOfInt ns).bitLen ≤ 1 + 2 * b ^ 2 * (2 * b + 13) := hnArr_bl
        simp only [evalExpr, hF.2.2.1, hP, bitLen_valOfNat]
        nlinarith only [hna, hps, hb_pos]
      -- `if rN < 0`
      have hIteSgn : DetSpec
          (.ite (eLt (.var rN) (.const 0))
            (.assign outBitsReg (.push (.var outBitsReg) (.const 1)) ;;
             .assign rMag (eNeg (.var rN)))
            (.assign outBitsReg (.push (.var outBitsReg) (.const 0)) ;;
             .assign rMag (.var rN)))
          (fun e => Fix e ∧ e outBitsReg = valOfBitList (prefBits p) ∧ e rN = valOfInt nval)
          (fun _ e' => Fix e' ∧ e' outBitsReg = valOfBitList (prefBits p ++ [sgn]) ∧
            e' rMag = valOfNat mag)
          (fun _ => 200 * (b + 1) ^ 2 + 20 * (b + 10)) := by
        apply detSpec_weaken_const
        · apply detSpec_ite_const (Bg := 10 * (b + 10))
          · intro e ⟨_, _, hN⟩
            have hns : nval.natAbs.size ≤ 2 * b + 10 := hns_sz fp
            have hns1 : (nval + 1).natAbs.size ≤ 2 * b + 11 :=
              le_trans (int_natAbs_add_size_le nval 1) (by simp [nat_size_one]; omega)
            simp only [eLt, evalExpr, hN, valOfInt, Val.bitLen_int, Int.natAbs_one, Int.natAbs_zero,
              Nat.size_zero, nat_size_one]
            omega
          · -- `nval < 0`
            apply detSpec_step_assign (B₁ := 170 * (b + 1) ^ 2 + 20)
              (Mid := fun e => Fix e ∧ e outBitsReg = valOfBitList (prefBits p ++ [sgn]) ∧
                e rN = valOfInt nval ∧ nval < 0)
            · intro e ⟨⟨hF, hOB, hN⟩, hcond⟩
              have hneg : nval < 0 := by
                simp only [eLt, evalExpr, hN, valOfInt] at hcond
                split_ifs at hcond with hle
                · omega
                · simp at hcond
              have hsgn_t : sgn = true := by simp [hsgn_eq, hneg]
              obtain ⟨hv, hc⟩ := evalExpr_push_arr e (.var outBitsReg) (.const 1)
                ((prefBits p).map valOfBool) hOB
              refine ⟨⟨hFix_ob e _ hF, ?_,
                by rw [envSet_ne _ (hne outBitsReg hob_out 3 (by omega)).symm, hN], hneg⟩, ?_⟩
              · rw [envSet_self, hv]
                simp [evalExpr, hsgn_t, valOfBitList, valOfList, valOfBool]
              · rw [hc]
                have hbl : (Val.arr ((prefBits p).map valOfBool)).bitLen ≤ 1 + 4 * (prefBits p).length :=
                  bitLen_valOfBitList_le (prefBits p)
                have hlp : (prefBits p).length ≤ 21 * b ^ 2 := hlen_p
                have hsq : b ^ 2 ≤ (b + 1) ^ 2 := Nat.pow_le_pow_left (by omega) 2
                simp only [evalExpr, hOB, valOfBitList, valOfList, Val.bitLen_int, Int.natAbs_one,
                  nat_size_one]
                omega
            refine detSpec_last_assign (B := 6 * b + 40) ?_
            intro e ⟨hF, hOB, hN, hneg⟩
            have hmag_n : -nval = (mag : ℤ) := by
              rw [hmag_eq]; omega
            refine ⟨⟨hFix_set e 4 (by omega) (by omega) _ hF,
              by rw [envSet_ne _ (hne outBitsReg hob_out 4 (by omega)), hOB],
              by simp [eNeg, evalExpr, hN, valOfInt, valOfNat, hmag_n]⟩, ?_⟩
            have hns : nval.natAbs.size ≤ 2 * b + 10 := hns_sz fp
            simp only [eNeg, evalExpr, hN, valOfInt, Val.bitLen_int, Int.natAbs_zero, Nat.size_zero]
            omega
          · -- `0 ≤ nval`
            apply detSpec_step_assign (B₁ := 170 * (b + 1) ^ 2 + 20)
              (Mid := fun e => Fix e ∧ e outBitsReg = valOfBitList (prefBits p ++ [sgn]) ∧
                e rN = valOfInt nval ∧ 0 ≤ nval)
            · intro e ⟨⟨hF, hOB, hN⟩, hcond⟩
              have hnn : 0 ≤ nval := by
                simp only [eLt, evalExpr, hN, valOfInt] at hcond
                split_ifs at hcond with hle
                · simp at hcond
                · omega
              have hsgn_f : sgn = false := by
                simp only [hsgn_eq, decide_eq_false_iff_not, not_lt]; exact hnn
              obtain ⟨hv, hc⟩ := evalExpr_push_arr e (.var outBitsReg) (.const 0)
                ((prefBits p).map valOfBool) hOB
              refine ⟨⟨hFix_ob e _ hF, ?_,
                by rw [envSet_ne _ (hne outBitsReg hob_out 3 (by omega)).symm, hN], hnn⟩, ?_⟩
              · rw [envSet_self, hv]
                simp [evalExpr, hsgn_f, valOfBitList, valOfList, valOfBool]
              · rw [hc]
                have hbl : (Val.arr ((prefBits p).map valOfBool)).bitLen ≤ 1 + 4 * (prefBits p).length :=
                  bitLen_valOfBitList_le (prefBits p)
                have hlp : (prefBits p).length ≤ 21 * b ^ 2 := hlen_p
                have hsq : b ^ 2 ≤ (b + 1) ^ 2 := Nat.pow_le_pow_left (by omega) 2
                simp only [evalExpr, hOB, valOfBitList, valOfList, Val.bitLen_int, Int.natAbs_zero,
                  Nat.size_zero]
                omega
            refine detSpec_last_assign (B := 2 * b + 20) ?_
            intro e ⟨hF, hOB, hN, hnn⟩
            have hmag_n : nval = (mag : ℤ) := by rw [hmag_eq]; omega
            refine ⟨⟨hFix_set e 4 (by omega) (by omega) _ hF,
              by rw [envSet_ne _ (hne outBitsReg hob_out 4 (by omega)), hOB],
              by simp [evalExpr, hN, valOfInt, valOfNat, hmag_n]⟩, ?_⟩
            have hns : nval.natAbs.size ≤ 2 * b + 10 := hns_sz fp
            simp only [evalExpr, hN, valOfInt, Val.bitLen_int]; omega
        · rw [Nat.max_def]; split_ifs <;> nlinarith
      apply detSpec_step hIteSgn
        (Mid := fun e => Fix e ∧ e outBitsReg = valOfBitList (prefBits p ++ [sgn]) ∧
          e rMag = valOfNat mag)
        (fun _ _ _ hp _ => hp)
      apply detSpec_step_assign (B₁ := 30 * (b + 10))
        (Mid := fun e => Fix e ∧ e outBitsReg = valOfBitList (prefBits p ++ [sgn]) ∧
          e rMag = valOfNat mag ∧ e rRem = valOfNat rem)
      · intro e ⟨hF, hOB, hMag⟩
        have hv : (evalExpr e (.mod (.var rMag) (.const 128))).1 = valOfNat rem := by
          simp only [evalExpr, hMag, valOfNat, rem]; rfl
        refine ⟨⟨hFix_set e 5 (by omega) (by omega) _ hF,
          by rw [envSet_ne _ (hne outBitsReg hob_out 5 (by omega)), hOB],
          by simp [envSet_ne _ (by omega : rMag ≠ rRem), hMag], by simp [hv]⟩, ?_⟩
        have hmags : mag.size ≤ 2 * b + 10 := hns_sz fp
        have h128 : (128 : ℕ).size = 8 := by decide
        have h128i : (Int.natAbs 128).size = 8 := by decide
        simp only [evalExpr, hMag, valOfNat, Val.bitLen_int, Int.natAbs_natCast,
          int_natAbs_ofNat_eq, h128, h128i]
        omega
      apply detSpec_step_assign (B₁ := 30 * (b + 10))
        (Mid := fun e => Fix e ∧ e outBitsReg = valOfBitList (prefBits p ++ [sgn]) ∧
          e rRem = valOfNat rem ∧ e rQuot = valOfNat quot)
      · intro e ⟨hF, hOB, hMag, hRem⟩
        have hv : (evalExpr e (.div (.var rMag) (.const 128))).1 = valOfNat quot := by
          simp only [evalExpr, hMag, valOfNat, quot]; rfl
        refine ⟨⟨hFix_set e 6 (by omega) (by omega) _ hF,
          by rw [envSet_ne _ (hne outBitsReg hob_out 6 (by omega)), hOB],
          by simp [envSet_ne _ (by omega : rRem ≠ rQuot), hRem], by simp [hv]⟩, ?_⟩
        have hmags : mag.size ≤ 2 * b + 10 := hns_sz fp
        have h128 : (128 : ℕ).size = 8 := by decide
        have h128i : (Int.natAbs 128).size = 8 := by decide
        simp only [evalExpr, hMag, valOfNat, Val.bitLen_int, Int.natAbs_natCast,
          int_natAbs_ofNat_eq, h128, h128i]
        omega
      -- Push 7 remainder bits
      have hPush7 := progPush7Bits_spec outBitsReg rRem (hne outBitsReg hob_out 5 (by omega))
        (prefBits p ++ [sgn]) rem (Nat.mod_lt _ (by norm_num))
      apply detSpec_step (detSpec_weaken (detSpec_frame hPush7 (F := fun e => Fix e ∧ e rQuot = valOfNat quot)
          (fun e e' hfr ⟨hF, hQ⟩ => by
            have hnot : ∀ reg, reg ≠ outBitsReg → reg ∉ (progPush7Bits outBitsReg rRem).mods := by
              intro reg hr; rw [progPush7Bits_mods]; simp [hr]
            exact ⟨⟨by rw [hfr bReg (hnot bReg hob_ne_b.symm), hF.1],
              by rw [hfr mReg (hnot mReg hob_ne_m.symm), hF.2.1],
              by rw [hfr nArrReg (hnot nArrReg hob_ne_n.symm), hF.2.2.1],
              by rw [hfr rB2 (hnot rB2 (hne outBitsReg hob_out 0 (by omega)).symm), hF.2.2.2.1],
              by rw [hfr rLim (hnot rLim (hne outBitsReg hob_out 1 (by omega)).symm), hF.2.2.2.2]⟩,
              by rw [hfr rQuot (hnot rQuot (hne outBitsReg hob_out 6 (by omega)).symm), hQ]⟩))
          (fun _ ⟨hF, hOB, hRem, hQ⟩ => ⟨⟨hOB, hRem⟩, ⟨hF, hQ⟩⟩)
          (fun _ _ _ h _ => h) (fun _ _ => le_rfl))
        (Mid := fun e => (Fix e ∧ e outBitsReg =
            valOfBitList ((prefBits p ++ [sgn] ++ (List.range 7).map rem.testBit) ++
              List.replicate 0 true)) ∧ e rQuot = valOfNat quot)
        (fun _ _ _ ⟨⟨hOB, _⟩, hF, hQ⟩ _ => ⟨⟨hF, by simpa [List.append_assoc] using hOB⟩, hQ⟩)
      -- Push `quot` ones
      set baseBits := prefBits p ++ [sgn] ++ (List.range 7).map rem.testBit
      have hlen_base : baseBits.length = (prefBits p).length + 8 := by
        simp [baseBits]
      have hPush1 : ∀ j, j < quot →
          DetSpec (.assign outBitsReg (.push (.var outBitsReg) (.const 1)))
            (fun e => (Fix e ∧ e outBitsReg = valOfBitList (baseBits ++ List.replicate j true)) ∧
              e rJ = valOfNat j ∧ e rQuot = valOfNat quot)
            (fun _ e' => Fix e' ∧ e' outBitsReg =
              valOfBitList (baseBits ++ List.replicate (j + 1) true))
            (fun _ => 170 * (b + 1) ^ 2 + 20) := by
        intro j hj
        refine detSpec_last_assign (B := 170 * (b + 1) ^ 2 + 20) ?_
        intro e ⟨⟨hF, hOB⟩, _, _⟩
        obtain ⟨hv, hc⟩ := evalExpr_push_arr e (.var outBitsReg) (.const 1)
          ((baseBits ++ List.replicate j true).map valOfBool) hOB
        refine ⟨⟨hFix_ob e _ hF, ?_⟩, ?_⟩
        · rw [envSet_self, hv]
          simp [evalExpr, valOfBitList, valOfList, List.replicate_succ', ← List.append_assoc,
            valOfBool]
        · rw [hc]
          have hbl : (Val.arr ((baseBits ++ List.replicate j true).map valOfBool)).bitLen ≤
              1 + 4 * (baseBits ++ List.replicate j true).length :=
            bitLen_valOfBitList_le (baseBits ++ List.replicate j true)
          have hlen_j : (baseBits ++ List.replicate j true).length ≤ 21 * b ^ 2 := by
            simp only [List.length_append, hlen_base, List.length_replicate]; dsimp only [KL] at hlen_p1; omega
          have hsq : b ^ 2 ≤ (b + 1) ^ 2 := Nat.pow_le_pow_left (by omega) 2
          simp only [evalExpr, hOB, valOfBitList, valOfList, Val.bitLen_int, Int.natAbs_one,
            nat_size_one]
          omega
      have hForQuot := detSpec_for rJ rQuot quot
        (.assign outBitsReg (.push (.var outBitsReg) (.const 1)))
        (fun j e => Fix e ∧ e outBitsReg = valOfBitList (baseBits ++ List.replicate j true))
        (170 * (b + 1) ^ 2 + 20)
        (by omega)
        (by simp [Stmt.mods]; exact (hne outBitsReg hob_out 7 (by omega)).symm)
        (by simp [Stmt.mods]; exact (hne outBitsReg hob_out 6 (by omega)).symm)
        (fun _ e v ⟨hF, hOB⟩ =>
          ⟨hFix_set e 7 (by omega) (by omega) v hF,
           by rw [envSet_ne _ (hne outBitsReg hob_out 7 (by omega)), hOB]⟩)
        hPush1
      apply detSpec_step hForQuot
        (Mid := fun e => Fix e ∧ e outBitsReg =
          valOfBitList (baseBits ++ List.replicate quot true))
        (fun _ _ _ ⟨h, _, _⟩ _ => h)
      -- Push trailing separator `0`
      refine detSpec_last_assign (B := 170 * (b + 1) ^ 2 + 20) ?_
      intro e ⟨hF, hOB⟩
      obtain ⟨hv, hc⟩ := evalExpr_push_arr e (.var outBitsReg) (.const 0)
        ((baseBits ++ List.replicate quot true).map valOfBool) hOB
      refine ⟨⟨hFix_ob e _ hF, ?_⟩, ?_⟩
      · have heq_list : (baseBits ++ List.replicate quot true) ++ [false] = prefBits (p + 1) := by
          rw [hpref_succ]
          simp [baseBits, Micro.blk, List.append_assoc]
        rw [envSet_self, hv, ← heq_list]
        simp [evalExpr, valOfBitList, valOfList, valOfBool]
      · rw [hc]
        have hbl : (Val.arr ((baseBits ++ List.replicate quot true).map valOfBool)).bitLen ≤
            1 + 4 * (baseBits ++ List.replicate quot true).length :=
          bitLen_valOfBitList_le (baseBits ++ List.replicate quot true)
        have hlen_q : (baseBits ++ List.replicate quot true).length ≤ 21 * b ^ 2 := by
          simp only [List.length_append, hlen_base, List.length_replicate]; dsimp only [KL] at hlen_p1; omega
        have hsq : b ^ 2 ≤ (b + 1) ^ 2 := Nat.pow_le_pow_left (by omega) 2
        simp only [evalExpr, hOB, valOfBitList, valOfList, Val.bitLen_int, Int.natAbs_zero,
          Nat.size_zero]
        omega
    · have hqs : quot.size ≤ 2 * b + 10 := le_trans (nat_size_mono (Nat.div_le_self _ _)) (hns_sz fp)
      have hblp : (prefBits p ++ [sgn]).length ≤ 21 * b ^ 2 + 1 := by
        simp; dsimp only [KL] at hlen_p; omega
      nlinarith only [hqs, hblp, hquot_bd]
  have hEncBody_unif : ∀ p, p < N2 →
      DetSpec encBody
        (fun env => (Fix env ∧ env outBitsReg = valOfBitList (prefBits p)) ∧
          env rP = valOfNat p ∧ env rLim = valOfNat N2)
        (fun _ env' => Fix env' ∧ env' outBitsReg = valOfBitList (prefBits (p + 1)))
        (fun _ => 5000 * (b + 1) ^ 4 * (b + 20)) := by
    intro p hp
    refine detSpec_weaken (hEncBody p hp) (fun _ h => h) (fun _ _ _ h _ => h) (fun _ _ => ?_)
    have hqle : Prog.mag nq p / 128 ≤ 3 * b ^ 2 := by
      have hm : Prog.mag nq p ≤ 384 * b ^ 2 := hmag_le ⟨p, hp⟩
      omega
    have h1 : b ^ 2 ≤ (b + 1) ^ 2 := Nat.pow_le_pow_left (by omega) 2
    have h3 : 1000 * (Prog.mag nq p / 128) * (b + 1) ^ 2 ≤ 3000 * (b + 1) ^ 4 := by
      calc 1000 * (Prog.mag nq p / 128) * (b + 1) ^ 2
          ≤ 1000 * (3 * b ^ 2) * (b + 1) ^ 2 := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hqle)
        _ ≤ 1000 * (3 * (b + 1) ^ 2) * (b + 1) ^ 2 :=
            Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ h1))
        _ = 3000 * (b + 1) ^ 4 := by ring
    have h4 : (b + 1) ^ 2 ≤ (b + 1) ^ 4 := Nat.pow_le_pow_right (by omega) (by decide)
    set X := (b + 1) ^ 4 * (b + 20)
    have h5 : 2000 * (b + 1) ^ 2 * (b + 20) ≤ 2000 * X := by
      calc 2000 * (b + 1) ^ 2 * (b + 20) = 2000 * ((b + 1) ^ 2 * (b + 20)) := by ring
        _ ≤ 2000 * X := Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ h4)
    have h6 : 3000 * (b + 1) ^ 4 ≤ 3000 * X := by
      calc 3000 * (b + 1) ^ 4 = 3000 * ((b + 1) ^ 4 * 1) := by ring
        _ ≤ 3000 * X := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (by omega))
    have h7 : 5000 * (b + 1) ^ 4 * (b + 20) = 5000 * X := by dsimp only [X]; ring
    omega
  have hrP_notin : rP ∉ encBody.mods := by
    simp only [encBody, progPush7Bits_mods, progFor_mods, Stmt.mods, Finset.mem_union,
      Finset.mem_singleton]
    have := hne outBitsReg hob_out 2 (by omega)
    omega
  have hrLim_notin : rLim ∉ encBody.mods := by
    simp only [encBody, progPush7Bits_mods, progFor_mods, Stmt.mods, Finset.mem_union,
      Finset.mem_singleton]
    have := hne outBitsReg hob_out 1 (by omega)
    omega
  have hForEnc := detSpec_for rP rLim N2 encBody
    (fun p e => Fix e ∧ e outBitsReg = valOfBitList (prefBits p))
    (5000 * (b + 1) ^ 4 * (b + 20))
    (by omega) hrP_notin hrLim_notin
    (fun _ e v ⟨hF, hOB⟩ =>
      ⟨hFix_set e 2 (by omega) (by omega) v hF,
       by rw [envSet_ne _ (hne outBitsReg hob_out 2 (by omega)), hOB]⟩)
    hEncBody_unif
  -- Padding loop: pad `Micro.encListB 7 bexp nq` with `padLen = KL - len` zeros
  set encList := Micro.encListB 7 bexp nq
  set padLen := KL - encList.length
  have hPadStep : ∀ j, j < padLen →
      DetSpec (.assign outBitsReg (.push (.var outBitsReg) (.const 0)))
        (fun e => (Fix e ∧ e outBitsReg = valOfBitList (encList ++ List.replicate j false)) ∧
          e rJ = valOfNat j ∧ e rPad = valOfNat padLen)
        (fun _ e' => Fix e' ∧ e' outBitsReg =
          valOfBitList (encList ++ List.replicate (j + 1) false))
        (fun _ => 170 * (b + 1) ^ 2 + 20) := by
    intro j hj
    refine detSpec_last_assign (B := 170 * (b + 1) ^ 2 + 20) ?_
    intro e ⟨⟨hF, hOB⟩, _, _⟩
    obtain ⟨hv, hc⟩ := evalExpr_push_arr e (.var outBitsReg) (.const 0)
      ((encList ++ List.replicate j false).map valOfBool) hOB
    refine ⟨⟨hFix_ob e _ hF, ?_⟩, ?_⟩
    · rw [envSet_self, hv]
      simp [evalExpr, valOfBitList, valOfList, List.replicate_succ', ← List.append_assoc, valOfBool]
    · rw [hc]
      have hbl : (Val.arr ((encList ++ List.replicate j false).map valOfBool)).bitLen ≤
          1 + 4 * (encList ++ List.replicate j false).length :=
        bitLen_valOfBitList_le (encList ++ List.replicate j false)
      have hlj : (encList ++ List.replicate j false).length ≤ 21 * b ^ 2 := by
        simp only [List.length_append, List.length_replicate]; dsimp only [KL] at hlen_full; omega
      have hsq : b ^ 2 ≤ (b + 1) ^ 2 := Nat.pow_le_pow_left (by omega) 2
      simp only [evalExpr, hOB, valOfBitList, valOfList, Val.bitLen_int, Int.natAbs_zero,
        Nat.size_zero]
      omega
  have hForPad := detSpec_for rJ rPad padLen
    (.assign outBitsReg (.push (.var outBitsReg) (.const 0)))
    (fun j e => Fix e ∧ e outBitsReg = valOfBitList (encList ++ List.replicate j false))
    (170 * (b + 1) ^ 2 + 20)
    (by omega)
    (by simp [Stmt.mods]; exact (hne outBitsReg hob_out 7 (by omega)).symm)
    (by simp [Stmt.mods]; exact (hne outBitsReg hob_out 8 (by omega)).symm)
    (fun _ e v ⟨hF, hOB⟩ =>
      ⟨hFix_set e 7 (by omega) (by omega) v hF,
       by rw [envSet_ne _ (hne outBitsReg hob_out 7 (by omega)), hOB]⟩)
    hPadStep
  have hBits_eq : valOfBitList (encList ++ List.replicate padLen false) =
      valOfBits (Micro.encLB 7 bexp KL nq) := by
    simp only [valOfBitList, valOfList, valOfBits, valOfFinVec]
    congr 2
    have hp := Micro.pbits_encLB 7 bexp KL nq hlen_full
    rw [← hp]
    apply List.ext_getElem
    · simp [Micro.pbits]
    · intro k h1 h2
      simp only [Micro.pbits, List.getElem_map, List.getElem_range, List.getElem_ofFn]
      have hk : k < KL := by simpa [Micro.pbits] using h1
      simp [hk]
  -- Part B: Build `leafMatOfInts b m ns` into `outMatReg`
  set C := leafMatOfInts b m ns
  set fRows : Fin b → Val := fun i => valOfFinVec valOfDyadicC (C i)
  set matInner : DetProg :=
    .assign rIdx (.add (.var rI) (.mul (.var rJ) (.var bReg))) ;;
    .assign rRow (.push (.var rRow)
      (eTriple (.get (.var nArrReg) (.var rIdx))
        (.get (.var nArrReg) (.add (.var rB2) (.var rIdx)))
        (.var mReg)))
  set matOuter : DetProg :=
    .assign rRow .emptyArr ;;
    progFor rJ bReg matInner ;;
    .assign outMatReg (.push (.var outMatReg) (.var rRow))
  have hMatOuter : ∀ i (hi : i < b),
      DetSpec matOuter
        (fun e => (Fix e ∧ e outBitsReg = valOfBits (Micro.encLB 7 bexp KL nq) ∧
            e outMatReg = partialRow fRows i (le_of_lt hi)) ∧
          e rI = valOfNat i ∧ e bReg = valOfNat b)
        (fun _ e' => Fix e' ∧ e' outBitsReg = valOfBits (Micro.encLB 7 bexp KL nq) ∧
          e' outMatReg = partialRow fRows (i + 1) hi)
        (fun _ => 200 * (b + 1) ^ 3 * (b + m + 20)) := fun i hi =>
    progEncodeLeaf_matOuter_spec bexp m bReg mReg nArrReg outBitsReg outMatReg base nq htot
      hb_out hm_out hn_out hob_out hom_out hob_ne_om hom_ne_b hom_ne_m hom_ne_n i hi
  have hrI_notin : rI ∉ matOuter.mods := by
    simp only [matOuter, matInner, progFor_mods, Stmt.mods, Finset.mem_union, Finset.mem_singleton]
    have := hne outMatReg hom_out 9 (by omega); omega
  have hb_notin_out : bReg ∉ matOuter.mods := by
    simp only [matOuter, matInner, progFor_mods, Stmt.mods, Finset.mem_union, Finset.mem_singleton]
    have h1 := hom_ne_b
    rcases hb_out with hlt | hge <;> omega
  have hForMat := detSpec_for rI bReg b matOuter
    (fun i e => ∃ hi : i ≤ b, Fix e ∧ e outBitsReg = valOfBits (Micro.encLB 7 bexp KL nq) ∧
      e outMatReg = partialRow fRows i hi)
    (200 * (b + 1) ^ 3 * (b + m + 20))
    (hne bReg hb_out 9 (by omega)).symm hrI_notin hb_notin_out
    (fun _ e v ⟨hi, hF, hOB, hOM⟩ =>
      ⟨hi, hFix_set e 9 (by omega) (by omega) v hF,
       by rw [envSet_ne _ (hne outBitsReg hob_out 9 (by omega)), hOB],
       by rw [envSet_ne _ (hne outMatReg hom_out 9 (by omega)), hOM]⟩)
    (fun i hi => detSpec_weaken (hMatOuter i hi)
      (fun _ ⟨⟨_, h1, h2, h3⟩, h4, h5⟩ => ⟨⟨h1, h2, h3⟩, h4, h5⟩)
      (fun _ _ _ ⟨h1, h2, h3⟩ _ => ⟨hi, h1, h2, h3⟩)
      (fun _ _ => le_rfl))
  -- Compose the full `progEncodeLeaf`
  unfold progEncodeLeaf
  apply detSpec_weaken_const
  · apply detSpec_step_assign (B₁ := 4 * (b + 2) ^ 2)
      (Mid := fun e => e bReg = valOfNat b ∧ e mReg = valOfNat m ∧
        e nArrReg = valOfFinVec valOfInt ns ∧ e rB2 = valOfNat (b * b))
    · intro e ⟨h1, h2, h3⟩
      have hb0 : bReg ≠ rB2 := hne bReg hb_out 0 (by omega)
      have hm0 : mReg ≠ rB2 := hne mReg hm_out 0 (by omega)
      have hn0 : nArrReg ≠ rB2 := hne nArrReg hn_out 0 (by omega)
      refine ⟨⟨by rw [envSet_ne _ hb0, h1],
        by rw [envSet_ne _ hm0, h2],
        by rw [envSet_ne _ hn0, h3],
        by rw [envSet_self]; simp [evalExpr, h1, valOfNat]⟩, ?_⟩
      simp only [evalExpr, h1, valOfNat, Val.bitLen_int, Int.natAbs_natCast]; nlinarith only [hbs]
    apply detSpec_step_assign (B₁ := 10 * (b + 2))
      (Mid := fun e => Fix e)
    · intro e ⟨h1, h2, h3, h4⟩
      have h2i : (Int.natAbs 2).size = 2 := by decide
      refine ⟨⟨by rw [envSet_ne _ (hne bReg hb_out 1 (by omega) : bReg ≠ rLim), h1],
        by rw [envSet_ne _ (hne mReg hm_out 1 (by omega) : mReg ≠ rLim), h2],
        by rw [envSet_ne _ (hne nArrReg hn_out 1 (by omega) : nArrReg ≠ rLim), h3],
        by simp [envSet_ne _ (by omega : rB2 ≠ rLim), h4],
        by rw [envSet_self]; simp [evalExpr, h4, valOfNat, N2, pow_two]⟩, ?_⟩
      simp only [evalExpr, h4, valOfNat, Val.bitLen_int, Int.natAbs_natCast,
        int_natAbs_ofNat_eq, nat_size_two, h2i]; omega
    apply detSpec_step_assign (B₁ := 2)
      (Mid := fun e => (Fix e ∧ e outBitsReg = valOfBitList (prefBits 0)) ∧ e rLim = valOfNat N2)
    · intro e hF
      refine ⟨⟨⟨hFix_ob e _ hF, by simp [evalExpr, prefBits, Micro.blocks, valOfBitList, valOfList]⟩,
        by rw [envSet_ne _ (hne outBitsReg hob_out 1 (by omega)).symm, hF.2.2.2.2]⟩,
        by simp [evalExpr]⟩
    apply detSpec_step hForEnc
      (Mid := fun e => Fix e ∧ e outBitsReg = valOfBitList encList)
      (fun _ _ _ ⟨⟨hF, hOB⟩, _, _⟩ _ => ⟨hF, by rwa [hpref_full] at hOB⟩)
    apply detSpec_step_assign (B₁ := 200 * (b + 1) ^ 2 + 40 * (b + 2))
      (Mid := fun e => (Fix e ∧ e outBitsReg = valOfBitList (encList ++ List.replicate 0 false)) ∧
        e rPad = valOfNat padLen)
    · intro e ⟨hF, hOB⟩
      have hmul : (evalExpr e (.mul (.const 21) (.var rB2))).1 = valOfNat KL := by
        simp [evalExpr, hF.2.2.2.1, valOfNat, KL, pow_two]
      obtain ⟨hlen_v, hlen_c⟩ := evalExpr_len_arr e (.var outBitsReg) (encList.map valOfBool) hOB
      have hlen_v' : (evalExpr e (.len (.var outBitsReg))).1 = valOfNat encList.length := by
        simpa using hlen_v
      obtain ⟨hsub_v, hsub_c⟩ := evalExpr_sub_nat e _ _ KL encList.length hlen_full hmul hlen_v'
      refine ⟨⟨⟨hFix_set e 8 (by omega) (by omega) _ hF,
          by rw [envSet_ne _ (hne outBitsReg hob_out 8 (by omega)), hOB]; simp⟩,
        by rw [envSet_self, hsub_v]⟩, ?_⟩
      rw [hsub_c, hlen_c]
      have h21s : (21 : ℕ).size = 5 := by decide
      have h21i : (Int.natAbs 21).size = 5 := by decide
      have hKLs : KL.size ≤ 2 * b + 6 := by
        dsimp only [KL]
        have h1 := nat_size_mul_le 21 (b ^ 2); have h2 := nat_size_pow_le b 2; omega
      have hels : encList.length.size ≤ 2 * b + 6 := le_trans (nat_size_mono hlen_full) hKLs
      have hbl : (Val.arr (encList.map valOfBool)).bitLen ≤ 1 + 4 * encList.length :=
        bitLen_valOfBitList_le encList
      have hel : encList.length ≤ 21 * b ^ 2 := hlen_full
      simp only [evalExpr, hF.2.2.2.1, hOB, valOfBitList, valOfList, valOfNat, Val.bitLen_int,
        Int.natAbs_natCast, int_natAbs_ofNat_eq, int_natAbs_ofNat_mul, h21s, h21i]
      nlinarith only [hbl, hel, hb2s, hKLs, hels]
    apply detSpec_step hForPad
      (Mid := fun e => Fix e ∧ e outBitsReg = valOfBits (Micro.encLB 7 bexp KL nq))
      (fun _ _ _ ⟨⟨hF, hOB⟩, _, _⟩ _ => ⟨hF, by rwa [hBits_eq] at hOB⟩)
    apply detSpec_step_assign (B₁ := 2)
      (Mid := fun e => (∃ hi : 0 ≤ b, Fix e ∧ e outBitsReg = valOfBits (Micro.encLB 7 bexp KL nq) ∧
        e outMatReg = partialRow fRows 0 hi) ∧ e bReg = valOfNat b)
    · intro e ⟨hF, hOB⟩
      refine ⟨⟨⟨Nat.zero_le b, hFix_om e _ hF, by simp [envSet_ne _ hob_ne_om, hOB],
          by simp [evalExpr, partialRow]⟩,
        by simp [envSet_ne _ hom_ne_b.symm, hF.1]⟩, by simp [evalExpr]⟩
    refine detSpec_weaken hForMat (fun _ h => h) ?_ (fun _ _ => le_rfl)
    intro _ e' _ ⟨⟨_, _, hOB, hOM⟩, _, _⟩ _
    refine ⟨hOB, ?_⟩
    rw [hOM]
    simp only [partialRow, fRows, valOfDyadicMat, valOfFinVec]
    congr 1; apply List.ext_getElem <;> simp
  · have hpads : padLen.size ≤ 2 * b + 6 := by
      have h1 : padLen ≤ KL := Nat.sub_le _ _
      have hKLs : KL.size ≤ 2 * b + 6 := by
        dsimp only [KL]
        have h2 := nat_size_mul_le 21 (b ^ 2); have h3 := nat_size_pow_le b 2
        have h21s : (21 : ℕ).size = 5 := by decide
        omega
      exact le_trans (nat_size_mono h1) hKLs
    have hpad_le : padLen ≤ 21 * (b + 1) ^ 2 := by
      have h1 : padLen ≤ KL := Nat.sub_le _ _
      have h2 : b ^ 2 ≤ (b + 1) ^ 2 := Nat.pow_le_pow_left (by omega) 2
      dsimp only [KL] at h1; omega
    set W6 := (b + 1) ^ 6 * (b + m + 20)
    have hW6_pos : 1 ≤ W6 := Nat.one_le_of_lt (by dsimp only [W6]; positivity)
    have hN2_le : N2 ≤ 2 * (b + 1) ^ 2 := by
      have h2 : b ^ 2 ≤ (b + 1) ^ 2 := Nat.pow_le_pow_left (by omega) 2
      dsimp only [N2]; omega
    have hbp24 : (b + 1) ^ 2 ≤ (b + 1) ^ 4 := Nat.pow_le_pow_right (by omega) (by decide)
    have hbp46 : (b + 1) ^ 4 ≤ (b + 1) ^ 6 := Nat.pow_le_pow_right (by omega) (by decide)
    have hbp26 : (b + 1) ^ 2 ≤ (b + 1) ^ 6 := le_trans hbp24 hbp46
    have hbm_W6 : b + m + 20 ≤ W6 := Nat.le_mul_of_pos_left _ (by positivity)
    have h1_step : 5 * N2.size + 17 + (1 + 5000 * (b + 1) ^ 4 * (b + 20) + (2 * N2.size + 10)) ≤
        5100 * (b + 1) ^ 4 * (b + m + 20) := by
      set Y4 := (b + 1) ^ 4 * (b + m + 20)
      have ha : 7 * N2.size + 28 ≤ 100 * (b + 20) := by omega
      have hb : 100 * (b + 20) ≤ 100 * Y4 :=
        Nat.mul_le_mul_left 100 (le_trans (by omega) (Nat.le_mul_of_pos_left _ (by positivity)))
      have hc : 5000 * (b + 1) ^ 4 * (b + 20) ≤ 5000 * Y4 := by
        calc 5000 * (b + 1) ^ 4 * (b + 20) = 5000 * ((b + 1) ^ 4 * (b + 20)) := by ring
          _ ≤ 5000 * Y4 := Nat.mul_le_mul_left 5000 (Nat.mul_le_mul_left _ (by omega))
      have hd : 5100 * (b + 1) ^ 4 * (b + m + 20) = 5100 * Y4 := by dsimp only [Y4]; ring
      omega
    have hL_enc : N2 * (5 * N2.size + 17 + (1 + 5000 * (b + 1) ^ 4 * (b + 20) + (2 * N2.size + 10))) ≤
        10200 * W6 := by
      calc N2 * (5 * N2.size + 17 + (1 + 5000 * (b + 1) ^ 4 * (b + 20) + (2 * N2.size + 10)))
          ≤ (2 * (b + 1) ^ 2) * (5100 * (b + 1) ^ 4 * (b + m + 20)) := Nat.mul_le_mul hN2_le h1_step
        _ = 10200 * W6 := by dsimp only [W6]; ring
    have h2_step : 5 * padLen.size + 17 + (1 + (170 * (b + 1) ^ 2 + 20) + (2 * padLen.size + 10)) ≤
        200 * (b + 1) ^ 2 * (b + m + 20) := by
      set Y2 := (b + 1) ^ 2 * (b + m + 20)
      have ha : 7 * padLen.size + 48 ≤ 30 * (b + m + 20) := by omega
      have hb : 30 * (b + m + 20) ≤ 30 * Y2 :=
        Nat.mul_le_mul_left 30 (Nat.le_mul_of_pos_left _ (by positivity))
      have hc : 170 * (b + 1) ^ 2 ≤ 170 * Y2 :=
        Nat.mul_le_mul_left 170 (Nat.le_mul_of_pos_right _ (by omega))
      have hd : 200 * (b + 1) ^ 2 * (b + m + 20) = 200 * Y2 := by dsimp only [Y2]; ring
      omega
    have hL_pad : padLen * (5 * padLen.size + 17 + (1 + (170 * (b + 1) ^ 2 + 20) + (2 * padLen.size + 10))) ≤
        4200 * W6 := by
      calc padLen * (5 * padLen.size + 17 + (1 + (170 * (b + 1) ^ 2 + 20) + (2 * padLen.size + 10)))
          ≤ (21 * (b + 1) ^ 2) * (200 * (b + 1) ^ 2 * (b + m + 20)) := Nat.mul_le_mul hpad_le h2_step
        _ = 4200 * ((b + 1) ^ 4 * (b + m + 20)) := by ring
        _ ≤ 4200 * W6 := Nat.mul_le_mul_left 4200 (Nat.mul_le_mul_right _ hbp46)
    have h3_step : 5 * b.size + 17 + (1 + 200 * (b + 1) ^ 3 * (b + m + 20) + (2 * b.size + 10)) ≤
        220 * (b + 1) ^ 3 * (b + m + 20) := by
      set Y3 := (b + 1) ^ 3 * (b + m + 20)
      have ha : 7 * b.size + 28 ≤ 20 * (b + m + 20) := by omega
      have hb : 20 * (b + m + 20) ≤ 20 * Y3 :=
        Nat.mul_le_mul_left 20 (Nat.le_mul_of_pos_left _ (by positivity))
      have h200 : 200 * (b + 1) ^ 3 * (b + m + 20) = 200 * Y3 := by dsimp only [Y3]; ring
      have h220 : 220 * (b + 1) ^ 3 * (b + m + 20) = 220 * Y3 := by dsimp only [Y3]; ring
      omega
    have hL_mat : b * (5 * b.size + 17 + (1 + 200 * (b + 1) ^ 3 * (b + m + 20) + (2 * b.size + 10))) ≤
        220 * W6 := by
      calc b * (5 * b.size + 17 + (1 + 200 * (b + 1) ^ 3 * (b + m + 20) + (2 * b.size + 10)))
          ≤ (b + 1) * (220 * (b + 1) ^ 3 * (b + m + 20)) := Nat.mul_le_mul (by omega) h3_step
        _ = 220 * ((b + 1) ^ 4 * (b + m + 20)) := by ring
        _ ≤ 220 * W6 := Nat.mul_le_mul_left 220 (Nat.mul_le_mul_right _ hbp46)
    have hmisc : 4 * (b + 2) ^ 2 + 10 * (b + 2) + (200 * (b + 1) ^ 2 + 40 * (b + 2)) +
        (5 * N2.size + 17) + (5 * padLen.size + 17) + (5 * b.size + 17) + 40 ≤ 500 * W6 := by
      have hb2 : (b + 2) ^ 2 ≤ 4 * (b + 1) ^ 2 := by
        have hle : b + 2 ≤ 2 * (b + 1) := by omega
        calc (b + 2) ^ 2 ≤ (2 * (b + 1)) ^ 2 := Nat.pow_le_pow_left hle 2
          _ = 4 * (b + 1) ^ 2 := by ring
      have h1 : (b + 1) ^ 2 ≤ W6 := le_trans hbp26 (Nat.le_mul_of_pos_right _ (by omega))
      have h2 : b + 2 ≤ W6 := by
        have : b + 2 ≤ b + m + 20 := by omega
        exact le_trans this hbm_W6
      omega
    unfold costEncodeLeaf
    have hC : 100000 * (b + 1) ^ 6 * (b + m + 20) = 100000 * W6 := by dsimp only [W6]; ring
    omega

/-- Complete finite-coin unbiased leaf rounding program: samples the `2 * b^2` coordinates in
`Prog.coordOf` order and deterministically encodes both the `21 * b^2`-bit leaf code
(`Micro.encLB 7`) into `outBitsReg` and the rounded `DyadicMat b` into `outMatReg`.
Scratch block: `[base, base + 16)`. -/
def progRoundLeaf (bReg mReg tgtReg outBitsReg outMatReg base : ℕ) : RandomProg :=
  let rNArr := base
  let subBase := base + 1
  .seq (progSampleLeafCoords bReg mReg tgtReg rNArr subBase)
    (progEncodeLeaf bReg mReg rNArr outBitsReg outMatReg subBase).lift

lemma progRoundLeaf_mods (bReg mReg tgtReg outBitsReg outMatReg base : ℕ) :
    ∀ r ∈ (progRoundLeaf bReg mReg tgtReg outBitsReg outMatReg base).mods,
      r = outBitsReg ∨ r = outMatReg ∨ InBlock r base 16 := by
  intro r hr
  simp only [progRoundLeaf, Stmt.mods, Stmt.mods_lift, Finset.mem_union] at hr
  rcases hr with h1 | h2
  · rcases progSampleLeafCoords_mods bReg mReg tgtReg base (base + 1) r h1 with rfl | ⟨ha, hb⟩
    · exact Or.inr (Or.inr ⟨le_rfl, by omega⟩)
    · exact Or.inr (Or.inr ⟨by omega, by omega⟩)
  · rcases progEncodeLeaf_mods bReg mReg base outBitsReg outMatReg (base + 1) r h2 with
      rfl | rfl | ⟨ha, hb⟩
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr ⟨by omega, by omega⟩)

/-- Polynomial bit-cost upper bound for `progRoundLeaf`. -/
def costRoundLeaf (b m bt : ℕ) : ℕ :=
  1 + costSampleLeafCoords b m bt + costEncodeLeaf b m

/-- Combined Las Vegas correctness, expected cost, and exact `Sec5.leafLaw` distribution of
`progRoundLeaf`. -/
theorem progRoundLeaf_spec_and_haltE {q : ℕ} (hq : 4095 ≤ q)
    (bReg mReg tgtReg outBitsReg outMatReg base : ℕ) (T : DyadicMat (2 ^ Depth.bexp q))
    (hTau : Round.tau (Round.shp q).b
      (matToIx hq (Nat.zero_le _)
        (DyadicMat.toMat (Matrix.reindex (finCongr (congrArg (2 ^ ·) (bB_zero q).symm))
          (finCongr (congrArg (2 ^ ·) (bB_zero q).symm)) T))) ≤ 2 * Round.lamS q 0)
    (hb_out : OutBlock bReg base 16) (hm_out : OutBlock mReg base 16)
    (ht_out : OutBlock tgtReg base 16) (hob_out : OutBlock outBitsReg base 16)
    (hom_out : OutBlock outMatReg base 16)
    (hob_ne_b : outBitsReg ≠ bReg) (hob_ne_m : outBitsReg ≠ mReg)
    (hob_ne_t : outBitsReg ≠ tgtReg) (hob_ne_om : outBitsReg ≠ outMatReg)
    (hom_ne_b : outMatReg ≠ bReg) (hom_ne_m : outMatReg ≠ mReg)
    (hom_ne_t : outMatReg ≠ tgtReg) :
    let b := 2 ^ Depth.bexp q
    let m := Round.gridExp q
    let T' : DyadicMat (2 ^ Round.bB q 0) :=
      Matrix.reindex (finCongr (congrArg (2 ^ ·) (bB_zero q).symm))
        (finCongr (congrArg (2 ^ ·) (bB_zero q).symm)) T
    let matOf : (Sec5.LQ (Round.shp q) → Bool) → DyadicMat b := fun ω =>
      leafMatOfInts b m (fun p =>
        Round.nqG (enc0LC q) (Round.gS q) (matToIx hq (Nat.zero_le _) T'.toMat) ω
          (Prog.coordOf (Depth.bexp q) p.val))
    let bitsOf : (Sec5.LQ (Round.shp q) → Bool) → Bits (Fin (Round.KL q)) := fun ω =>
      Micro.encLB 7 (Depth.bexp q) (Round.KL q)
        (Round.nqG (enc0LC q) (Round.gS q) (matToIx hq (Nat.zero_le _) T'.toMat) ω)
    LVSpec (progRoundLeaf bReg mReg tgtReg outBitsReg outMatReg base)
      (fun env => env bReg = valOfNat b ∧ env mReg = valOfNat m ∧ env tgtReg = valOfDyadicMat T)
      (fun _ env' => ∃ ω : Sec5.LQ (Round.shp q) → Bool,
        env' outBitsReg = valOfBits (bitsOf ω) ∧ env' outMatReg = valOfDyadicMat (matOf ω))
      (fun _ => (costRoundLeaf b m T.maxBitLen : ENNReal)) ∧
    ∀ (env : ℕ → Val) (g : (ℕ → Val) → ENNReal),
      env bReg = valOfNat b → env mReg = valOfNat m → env tgtReg = valOfDyadicMat T →
      (∀ e r, InBlock r base 16 → ∀ v, g (envSet e r v) = g e) →
      haltE ⟨env, [progRoundLeaf bReg mReg tgtReg outBitsReg outMatReg base], 0⟩ (fun e _ => g e) =
        ∑ ω : Sec5.LQ (Round.shp q) → Bool,
          ENNReal.ofReal ((Sec5.leafLaw (Round.gS q) (matToIx hq (Nat.zero_le _) T'.toMat)).w ω) *
            g (envSet (envSet env outBitsReg (valOfBits (bitsOf ω)))
              outMatReg (valOfDyadicMat (matOf ω))) := by
  intro b m T' matOf bitsOf
  have hb_s15 : OutBlock bReg (base + 1) 15 := outBlock_sub hb_out (by omega)
  have hm_s15 : OutBlock mReg (base + 1) 15 := outBlock_sub hm_out (by omega)
  have ht_s15 : OutBlock tgtReg (base + 1) 15 := outBlock_sub ht_out (by omega)
  have hb_s12 : OutBlock bReg (base + 1) 12 := outBlock_sub hb_out (by omega)
  have hm_s12 : OutBlock mReg (base + 1) 12 := outBlock_sub hm_out (by omega)
  have hob_s12 : OutBlock outBitsReg (base + 1) 12 := outBlock_sub hob_out (by omega)
  have hom_s12 : OutBlock outMatReg (base + 1) 12 := outBlock_sub hom_out (by omega)
  have hbase_s15 : OutBlock base (base + 1) 15 := Or.inl (by omega)
  have hbase_s12 : OutBlock base (base + 1) 12 := Or.inl (by omega)
  have hbase_ne_b : base ≠ bReg := (outBlock_ne_inBlock hb_out ⟨le_rfl, by omega⟩).symm
  have hbase_ne_m : base ≠ mReg := (outBlock_ne_inBlock hm_out ⟨le_rfl, by omega⟩).symm
  have hbase_ne_t : base ≠ tgtReg := (outBlock_ne_inBlock ht_out ⟨le_rfl, by omega⟩).symm
  have hob_ne_base : outBitsReg ≠ base := outBlock_ne_inBlock hob_out ⟨le_rfl, by omega⟩
  have hom_ne_base : outMatReg ≠ base := outBlock_ne_inBlock hom_out ⟨le_rfl, by omega⟩
  obtain ⟨hSampLV, hSampE⟩ := progSampleLeafCoords_spec_and_haltE hq bReg mReg tgtReg base
    (base + 1) T hb_s15 hm_s15 ht_s15 hbase_s15 hbase_ne_b hbase_ne_m hbase_ne_t
  let nsOf : (Sec5.LQ (Round.shp q) → Bool) → Fin (2 * b ^ 2) → ℤ := fun ω p =>
    Round.nqG (enc0LC q) (Round.gS q) (matToIx hq (Nat.zero_le _) T'.toMat) ω
      (Prog.coordOf (Depth.bexp q) p.val)
  have hEncSpec : ∀ ω : Sec5.LQ (Round.shp q) → Bool,
      DetSpec (progEncodeLeaf bReg mReg base outBitsReg outMatReg (base + 1))
        (fun e => e bReg = valOfNat b ∧ e mReg = valOfNat m ∧ e base = valOfFinVec valOfInt (nsOf ω))
        (fun _ e' => e' outBitsReg = valOfBits (bitsOf ω) ∧ e' outMatReg = valOfDyadicMat (matOf ω))
        (fun _ => costEncodeLeaf b m) := fun ω =>
    progEncodeLeaf_spec (Depth.bexp q) m bReg mReg base outBitsReg outMatReg (base + 1)
      (Round.nqG (enc0LC q) (Round.gS q) (matToIx hq (Nat.zero_le _) T'.toMat) ω)
      (tot_le_384_C (matToIx hq (Nat.zero_le _) T'.toMat) hTau ω)
      hb_s12 hm_s12 hbase_s12 hob_s12 hom_s12
      hob_ne_b hob_ne_m hob_ne_base hob_ne_om hom_ne_b hom_ne_m hom_ne_base
  constructor
  · -- Part 1: `LVSpec`
    have hEncLV : LVSpec (progEncodeLeaf bReg mReg base outBitsReg outMatReg (base + 1)).lift
        (fun e => e bReg = valOfNat b ∧ e mReg = valOfNat m ∧
          ∃ ω, e base = valOfFinVec valOfInt (nsOf ω))
        (fun _ e' => ∃ ω, e' outBitsReg = valOfBits (bitsOf ω) ∧ e' outMatReg = valOfDyadicMat (matOf ω))
        (fun _ => (costEncodeLeaf b m : ENNReal)) := by
      intro e ⟨hb1, hm1, ω, hω⟩
      obtain ⟨ht, hpost, hc⟩ := lvSpec_of_det (hEncSpec ω) e ⟨hb1, hm1, hω⟩
      exact ⟨ht, fun e' hr => let ⟨hp, hfr⟩ := hpost e' hr; ⟨⟨ω, hp⟩, hfr⟩, hc⟩
    unfold progRoundLeaf
    refine lvSpec_weaken (lvSpec_step hSampLV
        (Mid := fun e => e bReg = valOfNat b ∧ e mReg = valOfNat m ∧
          ∃ ω, e base = valOfFinVec valOfInt (nsOf ω))
        (fun e e₁ ⟨hb1, hm1, _⟩ ⟨ω, hω⟩ hfr => by
          have hnot : ∀ reg, OutBlock reg base 16 →
              reg ∉ (progSampleLeafCoords bReg mReg tgtReg base (base + 1)).mods := by
            intro reg hout hmem
            rcases progSampleLeafCoords_mods bReg mReg tgtReg base (base + 1) reg hmem with rfl | ⟨h1, h2⟩
            · exact outBlock_ne_inBlock hout ⟨le_rfl, by omega⟩ rfl
            · exact outBlock_ne_inBlock hout ⟨by omega, by omega⟩ rfl
          exact ⟨by rw [hfr bReg (hnot bReg hb_out), hb1],
            by rw [hfr mReg (hnot mReg hm_out), hm1], ω, hω⟩)
        hEncLV)
      (fun _ h => h) (fun _ _ _ h _ => h) (fun _ _ => by unfold costRoundLeaf; push_cast; rfl)
  · -- Part 2: Exact `haltE`
    intro env g hb_e hm_e ht_e hg_inv
    unfold progRoundLeaf
    rw [haltE_seq_const]
    have hcongr_samp :
        haltE ⟨env, [progSampleLeafCoords bReg mReg tgtReg base (base + 1)], 0⟩
          (fun e₁ _ => haltE ⟨e₁, [(progEncodeLeaf bReg mReg base outBitsReg outMatReg (base + 1)).lift], 0⟩
            (fun e₂ _ => g e₂)) =
        haltE ⟨env, [progSampleLeafCoords bReg mReg tgtReg base (base + 1)], 0⟩
          (fun e₁ _ =>
            match e₁ base with
            | v =>
              if h : ∃ ω, v = valOfFinVec valOfInt (nsOf ω) then
                g (envSet (envSet env outBitsReg (valOfBits (bitsOf h.choose)))
                  outMatReg (valOfDyadicMat (matOf h.choose)))
              else 0) := by
      classical
      refine haltE_congr_reach fun e₁ hr₁ _ => ?_
      have hspec1 := (hSampLV env ⟨hb_e, hm_e, ht_e⟩).2.1 e₁ hr₁
      obtain ⟨ω, hω⟩ := hspec1.1
      have hfr1 := hspec1.2
      have hnotS : ∀ reg, OutBlock reg base 16 →
          reg ∉ (progSampleLeafCoords bReg mReg tgtReg base (base + 1)).mods := by
        intro reg hout hmem
        rcases progSampleLeafCoords_mods bReg mReg tgtReg base (base + 1) reg hmem with rfl | ⟨h1, h2⟩
        · exact outBlock_ne_inBlock hout ⟨le_rfl, by omega⟩ rfl
        · exact outBlock_ne_inBlock hout ⟨by omega, by omega⟩ rfl
      have hb1 : e₁ bReg = valOfNat b := by rw [hfr1 bReg (hnotS bReg hb_out), hb_e]
      have hm1 : e₁ mReg = valOfNat m := by rw [hfr1 mReg (hnotS mReg hm_out), hm_e]
      obtain ⟨n, hd, ⟨hOB2, hOM2⟩, hfr2, _⟩ := hEncSpec ω e₁ ⟨hb1, hm1, hω⟩
      rw [haltE_lift_of_done hd]
      have hex : ∃ ω', e₁ base = valOfFinVec valOfInt (nsOf ω') := ⟨ω, hω⟩
      rw [dif_pos hex]
      -- Note `nsOf` determines `ω`? Wait: if `expOf p ≤ m`, `nsOf` doesn't depend on `ω`,
      -- wait: `nsOf ω = nsOf ω'` implies `bitsOf ω = bitsOf ω'` AND `matOf ω = matOf ω'`!!
      have hns_eq : nsOf hex.choose = nsOf ω :=
        valOfFinVec_inj valOfInt_inj (hex.choose_spec.symm.trans hω)
      have hmat_eq : matOf hex.choose = matOf ω := by
        change leafMatOfInts b m (nsOf hex.choose) = leafMatOfInts b m (nsOf ω)
        rw [hns_eq]
      have hbits_eq : bitsOf hex.choose = bitsOf ω := by
        have hnq_eq : Round.nqG (enc0LC q) (Round.gS q) (matToIx hq (Nat.zero_le _) T'.toMat) hex.choose =
            Round.nqG (enc0LC q) (Round.gS q) (matToIx hq (Nat.zero_le _) T'.toMat) ω := by
          funext c
          have hidx := Prog.coordOf_idxOf c
          have hlt : Prog.idxOf c < 2 * b ^ 2 := by rw [← k2_pow_eq]; exact Prog.idxOf_lt c
          have hc := congrFun hns_eq ⟨Prog.idxOf c, hlt⟩
          simpa [nsOf, hidx] using hc
        simp only [bitsOf, hnq_eq]
      rw [hbits_eq, hmat_eq]
      -- Erase scratch registers `[base, base + 16)` using `hg_inv`
      set e₂ := (stepDet^[n] ⟨e₁, [progEncodeLeaf bReg mReg base outBitsReg outMatReg (base + 1)], 0⟩).env
      have hclr : ∀ (k : ℕ) (hk : k ≤ 16) (a c : ℕ → Val),
          (∀ r, ¬ (base ≤ r ∧ r < base + k) → a r = c r) → g a = g c := by
        intro k
        induction k with
        | zero => intro _ a c hac; rw [funext fun r => hac r (by omega)]
        | succ k ihk =>
          intro hk a c hac
          rw [← hg_inv a (base + k) ⟨by omega, by omega⟩ (c (base + k))]
          exact ihk (by omega) _ c fun r hr => by
            by_cases hrk : r = base + k
            · subst hrk; simp
            · rw [envSet_ne _ hrk]; exact hac r (by omega)
      refine hclr 16 le_rfl e₂ _ fun r hr => ?_
      by_cases hrom : r = outMatReg
      · subst hrom; simp [hOM2]
      · by_cases hrob : r = outBitsReg
        · subst hrob; simp [hOB2, hob_ne_om]
        · rw [envSet_ne _ hrom, envSet_ne _ hrob]
          have hnotE : r ∉ (progEncodeLeaf bReg mReg base outBitsReg outMatReg (base + 1)).mods := by
            intro hmem
            rcases progEncodeLeaf_mods bReg mReg base outBitsReg outMatReg (base + 1) r hmem with
              rfl | rfl | ⟨h1, h2⟩
            · exact hrob rfl
            · exact hrom rfl
            · omega
          have hnotS' : r ∉ (progSampleLeafCoords bReg mReg tgtReg base (base + 1)).mods := by
            intro hmem
            rcases progSampleLeafCoords_mods bReg mReg tgtReg base (base + 1) r hmem with rfl | ⟨h1, h2⟩ <;> omega
          rw [hfr2 r hnotE, hfr1 r hnotS']
    rw [hcongr_samp]
    rw [hSampE env _ hb_e hm_e ht_e (fun e r ⟨h1, h2⟩ v => by
      simp [envSet_ne _ (show base ≠ r by omega)])]
    refine Finset.sum_congr rfl fun ω _ => ?_
    refine congrArg (ENNReal.ofReal ((Sec5.leafLaw (Round.gS q) (matToIx hq (Nat.zero_le _) T'.toMat)).w ω) * ·) ?_
    classical
    simp only [envSet_self]
    have hex : ∃ ω', valOfFinVec valOfInt (nsOf ω) = valOfFinVec valOfInt (nsOf ω') := ⟨ω, rfl⟩
    rw [dif_pos hex]
    have hns_eq : nsOf hex.choose = nsOf ω :=
      valOfFinVec_inj valOfInt_inj hex.choose_spec.symm
    have hmat_eq : matOf hex.choose = matOf ω := by
      change leafMatOfInts b m (nsOf hex.choose) = leafMatOfInts b m (nsOf ω)
      rw [hns_eq]
    have hbits_eq : bitsOf hex.choose = bitsOf ω := by
      have hnq_eq : Round.nqG (enc0LC q) (Round.gS q) (matToIx hq (Nat.zero_le _) T'.toMat) hex.choose =
          Round.nqG (enc0LC q) (Round.gS q) (matToIx hq (Nat.zero_le _) T'.toMat) ω := by
        funext c
        have hidx := Prog.coordOf_idxOf c
        have hlt : Prog.idxOf c < 2 * b ^ 2 := by rw [← k2_pow_eq]; exact Prog.idxOf_lt c
        have hc := congrFun hns_eq ⟨Prog.idxOf c, hlt⟩
        simpa [nsOf, hidx] using hc
      simp only [bitsOf, hnq_eq]
    rw [hbits_eq, hmat_eq]

end LeafRounding

end Graded.CompileV3

