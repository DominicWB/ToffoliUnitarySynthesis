import GradedSynthesis.Compile.Run

/-!
# Theorem 2.2: one run of the compiler

One run of the compiler of Theorem 2.2 (Sections 8 and 9) on a dyadic input `M` is modelled by one
finite law: the `P + 1` dependent stages of `Compile.compiler_stages`, started at the target
`Y₀ = Xt (X₀)` of the dyadic root target `A₀ = c̃ (1 − ρ₀) M̄`, each with at most `m` independent
root attempts (a table of accepted word pairs and a program sample) stopped at the first
accepted one, the next target being the residual of the accepted actual block. From an outcome
`h` of this law, the accepted attempt of every stage gives the stage data `runθ h`, `runω h`
(the words read from the accepted table and the accepted sample).

* `stageAt`, `outAt`: the state before stage `j` and the outcome of stage `j`;
  `stageAt_succ`, `stageAt_mem`, `not_fail_at`;
* **`run_identify`**: on every returned outcome (no stage exhausts its attempts), the targets of
  the circuit's programs are the targets visited by the run (`Xt (runX j) = Y_j`), every stage
  program uses the words and the sample of the accepted attempt of its stage, and its clean
  block passes `‖B_j − c X_j‖ ≤ c/4`;
* **`one_run`** (Theorem 2.2 for one run): for every `N ≥ 2`, every dyadic `M` (exponent `eM`,
  width `wM`) within `ρ₀` of a unitary, all public data and every gap root test, the **same**
  law satisfies
  - the run fails to return with probability at most `(P + 1) 2^{−m}`;
  - its expected bit cost (`bitProfile` at the root sizes `(runE, runW)`) is at most
    `(P + 1) · 8n (n + 1) 4^n BitsMax (runE, runW)`, polynomial in `2^n = 2d` and the input sizes;
  - every visited root target `c Y` has exponent `runE` and width at most `runW` (so the operand
    sizes of the bit profile are those of the run's own residuals, `compiler_stages_exact`);
  - on **every** returned outcome `h`, the circuit assembled from the stage programs of `h`
    implements `Vrun (runθ h) (runω h)` exactly, has `T, W ≤ CrunT ε₀ · N` and a description of
    size at most `CrunD ε₀ · N⁴`, and is `ε₀`-close to the ideal clean output of every unitary
    within `ρ₀` of `M`.

**Not formalised.** Lean has no model of computation: the bit cost is the cost model of
`Exact/Cost.lean` (with certified operand sizes), the description is shown to exist with the
stated size but its writing is not costed, and the routing graphs are drawn separately
(`Compile.RoutingGraphs`): the circuit is a witness of an existential statement, and only its
logical unitary is pinned to the run.

Section, lemma and equation numbers in this module refer to the paper; the construction with a
cubic amplification step is described in docs/CUBIC_CONSTRUCTION.md.
-/

open Matrix Filter
open scoped Matrix.Norms.L2Operator

set_option linter.unusedSectionVars false
set_option synthInstance.maxSize 4096

namespace Graded

/-! ### The state and the outcome of stage `j` -/

section StageAt

variable {X Ω : Type}

/-- **The state before stage `j`** of an outcome of dependent stages. -/
def stageAt (nxt : X → Ω → X) : X → (P : ℕ) → Att Ω P → ℕ → X
  | x, 0, _, _ => x
  | x, _ + 1, _, 0 => x
  | x, P + 1, h, j + 1 => stageAt nxt (nxt x h.1) P h.2 j

/-- **The outcome of stage `j`** (a default beyond the last stage). -/
def outAt (d : Ω) : (P : ℕ) → Att Ω P → ℕ → Ω
  | 0, _, _ => d
  | _ + 1, h, 0 => h.1
  | P + 1, h, j + 1 => outAt d P h.2 j

lemma stageAt_zero (nxt : X → Ω → X) (x : X) : ∀ (P : ℕ) (h : Att Ω P), stageAt nxt x P h 0 = x
  | 0, _ => rfl
  | _ + 1, _ => rfl

lemma stageAt_succ (nxt : X → Ω → X) (d : Ω) :
    ∀ (P : ℕ) (x : X) (h : Att Ω P) (j : ℕ), j < P →
      stageAt nxt x P h (j + 1) = nxt (stageAt nxt x P h j) (outAt d P h j)
  | 0, _, _, _, hj => absurd hj (Nat.not_lt_zero _)
  | P + 1, x, h, 0, _ => by
    show stageAt nxt (nxt x h.1) P h.2 0 = nxt x h.1
    exact stageAt_zero nxt _ P h.2
  | P + 1, x, h, j + 1, hj => by
    show stageAt nxt (nxt x h.1) P h.2 (j + 1) = nxt (stageAt nxt (nxt x h.1) P h.2 j)
      (outAt d P h.2 j)
    exact stageAt_succ nxt d P (nxt x h.1) h.2 j (by omega)

lemma stageAt_mem (nxt : X → Ω → X) :
    ∀ (P : ℕ) (x : X) (h : Att Ω P) (j : ℕ), j < P →
      stageAt nxt x P h j ∈ stageStates nxt x P h
  | 0, _, _, _, hj => absurd hj (Nat.not_lt_zero _)
  | P + 1, x, h, 0, _ => by simp [stageAt, stageStates]
  | P + 1, x, h, j + 1, hj => by
    simp only [stageAt, stageStates, List.mem_cons]
    exact Or.inr (stageAt_mem nxt P (nxt x h.1) h.2 j (by omega))

lemma not_fail_at (nxt : X → Ω → X) (fail : X → Ω → Prop) (d : Ω) :
    ∀ (P : ℕ) (x : X) (h : Att Ω P), ¬ stageFail nxt fail x P h →
      ∀ j < P, ¬ fail (stageAt nxt x P h j) (outAt d P h j)
  | 0, _, _, _, _, hj => absurd hj (Nat.not_lt_zero _)
  | P + 1, x, h, hf, 0, _ => by
    simp only [stageFail, not_or] at hf
    exact hf.1
  | P + 1, x, h, hf, j + 1, hj => by
    simp only [stageFail, not_or] at hf
    exact not_fail_at nxt fail d P (nxt x h.1) h.2 hf.2 j (by omega)

end StageAt

/-- A finite law lives on a nonempty type. -/
lemma FinLaw.nonempty {Ω : Type} [Fintype Ω] (μ : FinLaw Ω) : Nonempty Ω := by
  by_contra h
  rw [not_nonempty_iff] at h
  have := μ.sum_one
  rw [Finset.univ_eq_empty, Finset.sum_empty] at this
  exact zero_ne_one this

/-- A default outcome of `m` attempts. -/
def attD {Ω : Type} (d : Ω) : (m : ℕ) → Att Ω m
  | 0 => ()
  | m + 1 => (d, attD d m)

/-- Not all attempts fail: some attempt is accepted. -/
lemma firstAcc_of_not_allFail {Ω : Type} (acc : Ω → Prop) [DecidablePred acc] :
    ∀ (m : ℕ) (a : Att Ω m), ¬ allFail acc m a → ∃ p, firstAcc acc m a = some p
  | 0, _, h => absurd trivial h
  | m + 1, a, h => by
    simp only [allFail, not_and_or, not_not] at h
    simp only [firstAcc]
    by_cases h1 : acc a.1
    · exact ⟨_, if_pos h1⟩
    · rw [if_neg h1]
      rcases h with h | h
      · exact absurd h h1
      · obtain ⟨p, hp⟩ := firstAcc_of_not_allFail acc m a.2 h
        exact ⟨_, by rw [hp]; rfl⟩

namespace Compile

open Prog Root Count Sec4 Sec5 Layout Exact

/-! ### The target transport -/

section Transport

variable {D : Type} [Fintype D] [DecidableEq D] (hS : (Sq (Fintype.card D)).OK)

lemma Xt_sub (A B : Matrix (Bits D) (Bits D) ℂ) : Xt hS (A - B) = Xt hS A - Xt hS B := by
  unfold Xt
  rw [show Matrix.reindex (ρE hS).symm (ρE hS).symm (A - B) =
    Matrix.reindex (ρE hS).symm (ρE hS).symm A - Matrix.reindex (ρE hS).symm (ρE hS).symm B by
      ext i j; simp [Matrix.reindex_apply], map_sub]

lemma Xt_smul (z : ℂ) (A : Matrix (Bits D) (Bits D) ℂ) : Xt hS (z • A) = z • Xt hS A := by
  unfold Xt
  rw [show Matrix.reindex (ρE hS).symm (ρE hS).symm (z • A) =
    z • Matrix.reindex (ρE hS).symm (ρE hS).symm A by
      ext i j; simp [Matrix.reindex_apply], map_smul]

lemma MatRE_Xt {e w : ℕ} {A : Matrix (Bits D) (Bits D) ℂ} (hA : MatRE e w A) :
    MatRE e w (Xt hS A) := by
  have h := (hA.reindex (ρE hS).symm (ρE hS).symm).reindex
    (encI (enc0S (Sq (Fintype.card D))) (encBS hS) (Sq (Fintype.card D)).L)
    (encI (enc0S (Sq (Fintype.card D))) (encBS hS) (Sq (Fintype.card D)).L)
  exact h

end Transport

/-! ### The data of a run -/

section RunData

variable {q : ℕ} (hS : (Sq (Fintype.card (Fin q))).OK) (τ : ℕ → ℝ)
  (wt : (Sq (Fintype.card (Fin q))).WordTests cC) (K : Finset (Sq (Fintype.card (Fin q))).Key)
  (accM : Mat (Sq (Fintype.card (Fin q))).shape (Sq (Fintype.card (Fin q))).L → Prop)
  [DecidablePred accM] (m : ℕ) (Y₀ : Mat (Sq (Fintype.card (Fin q))).shape (Sq (Fintype.card (Fin q))).L)
  (P : ℕ)

/-- A default root attempt. -/
noncomputable def dPair : (Sq (Fintype.card (Fin q))).Tab K ×
    Sec5.Samp (Sq (Fintype.card (Fin q))).shape (Sq (Fintype.card (Fin q))).L :=
  Classical.choice (FinLaw.nonempty ((Sq (Fintype.card (Fin q))).rootLaw wt (σC hS τ) K 0))

/-- **The accepted attempt of stage `j`** of an outcome of the run (a default if none). -/
noncomputable def runPair
    (h : Att (Att ((Sq (Fintype.card (Fin q))).Tab K ×
      Sec5.Samp (Sq (Fintype.card (Fin q))).shape (Sq (Fintype.card (Fin q))).L) m) P) (j : ℕ) :
    (Sq (Fintype.card (Fin q))).Tab K ×
      Sec5.Samp (Sq (Fintype.card (Fin q))).shape (Sq (Fintype.card (Fin q))).L :=
  (firstAcc (accR accM (σC hS τ) wt K
      (stageAt (nextTgt accM (σC hS τ) wt K m) Y₀ P h j)) m
    (outAt (attD (dPair hS τ wt K) m) P h j)).elim (dPair hS τ wt K) Prod.snd

/-- **The words of stage `j`**: read from the accepted table. -/
noncomputable def runθ
    (h : Att (Att ((Sq (Fintype.card (Fin q))).Tab K ×
      Sec5.Samp (Sq (Fintype.card (Fin q))).shape (Sq (Fintype.card (Fin q))).L) m) P) (j : ℕ) :
    (Sq (Fintype.card (Fin q))).WC :=
  (Sq (Fintype.card (Fin q))).tabWC wt (σC hS τ) K (runPair hS τ wt K accM m Y₀ P h j).1

/-- **The sample of stage `j`**: the accepted program sample. -/
noncomputable def runω
    (h : Att (Att ((Sq (Fintype.card (Fin q))).Tab K ×
      Sec5.Samp (Sq (Fintype.card (Fin q))).shape (Sq (Fintype.card (Fin q))).L) m) P) (j : ℕ) :
    Sec5.Samp (Sq (Fintype.card (Fin q))).shape (Sq (Fintype.card (Fin q))).L :=
  (runPair hS τ wt K accM m Y₀ P h j).2

end RunData

/-! ### The circuit's programs are the run's programs -/

/-- The next target after an accepted attempt. -/
lemma nextTgt_of_firstAcc {e₀ k n : ℕ}
    (accM : Mat (sched e₀ n).shape (sched e₀ n).L → Prop) [DecidablePred accM]
    (σf : (sched e₀ n).SigmaF) (wt : (sched e₀ n).WordTests (cAmp k))
    (K : Finset (sched e₀ n).Key) (m : ℕ) (X : Mat (sched e₀ n).shape (sched e₀ n).L)
    (a : Att ((sched e₀ n).Tab K × Samp (sched e₀ n).shape (sched e₀ n).L) m)
    (p : ℕ × ((sched e₀ n).Tab K × Samp (sched e₀ n).shape (sched e₀ n).L))
    (hp : firstAcc (accR accM σf wt K X) m a = some p) :
    nextTgt accM σf wt K m X a =
      (((2 / cAmp k : ℝ)) : ℂ) • (((cAmp k : ℝ) : ℂ) • X - accBlk σf wt K X p.2) := by
  unfold nextTgt
  rw [hp]

set_option maxHeartbeats 1000000 in
/-- **The identification of a returned outcome with the circuit's programs.** On every outcome
of `P` stages in which no stage exhausts its attempts, for every stage `j < P`: the target of
the circuit's program `j` is the target visited by the run (`Xt (runX j) = Y_j`), the stage's
attempt is accepted with the table and the sample that the program uses, and the program's
clean block passes `‖B_j − c X_j‖ ≤ c/4`. -/
theorem run_identify {q : ℕ} (hS : (Sq (Fintype.card (Fin q))).OK)
    (hqb : QbE ≤ Fintype.card (Fin q)) (τ : ℕ → ℝ)
    (wt : (Sq (Fintype.card (Fin q))).WordTests cC) (K : Finset (Sq (Fintype.card (Fin q))).Key)
    (accM : Mat (Sq (Fintype.card (Fin q))).shape (Sq (Fintype.card (Fin q))).L → Prop)
    [DecidablePred accM] (m : ℕ) (X₀ : Op (Fin q)) (P : ℕ)
    (h : Att (Att ((Sq (Fintype.card (Fin q))).Tab K ×
      Sec5.Samp (Sq (Fintype.card (Fin q))).shape (Sq (Fintype.card (Fin q))).L) m) P)
    (hret : ¬ stageFail (nextTgt accM (σC hS τ) wt K m)
      (fun X => allFail (accR accM (σC hS τ) wt K X) m) (Xt hS X₀) P h)
    (hθ : ∀ T : (Sq (Fintype.card (Fin q))).Tab K,
      (Sq (Fintype.card (Fin q))).WordsOK (σC hS τ) ((Sq (Fintype.card (Fin q))).tabWC wt
        (σC hS τ) K T) cC)
    (hcontr : ∀ Y ∈ stageStates (nextTgt accM (σC hS τ) wt K m) (Xt hS X₀) P h, ‖Y‖ ≤ 1)
    (hsound : ∀ Y ∈ stageStates (nextTgt accM (σC hS τ) wt K m) (Xt hS X₀) P h,
      ∀ a p, firstAcc (accR accM (σC hS τ) wt K Y) m a = some p →
        ‖accBlk (σC hS τ) wt K Y p.2 - ((cC : ℝ) : ℂ) • Y‖ ≤ cC / 4) :
    ∀ j < P,
      Xt hS (runX hS τ (runθ hS τ wt K accM m (Xt hS X₀) P h)
          (runω hS τ wt K accM m (Xt hS X₀) P h) X₀ j) =
        stageAt (nextTgt accM (σC hS τ) wt K m) (Xt hS X₀) P h j ∧
      (∃ i, firstAcc (accR accM (σC hS τ) wt K
          (stageAt (nextTgt accM (σC hS τ) wt K m) (Xt hS X₀) P h j)) m
          (outAt (attD (dPair hS τ wt K) m) P h j) =
          some (i, runPair hS τ wt K accM m (Xt hS X₀) P h j)) ∧
      ‖cblk (runProg hS τ (runθ hS τ wt K accM m (Xt hS X₀) P h)
          (runω hS τ wt K accM m (Xt hS X₀) P h) X₀ j) -
        ((cC : ℝ) : ℂ) • runX hS τ (runθ hS τ wt K accM m (Xt hS X₀) P h)
          (runω hS τ wt K accM m (Xt hS X₀) P h) X₀ j‖ ≤ cC / 4 := by
  have hc : 0 < cC := cAmp_pos kStart
  have hc0 : (cC : ℂ) ≠ 0 := by exact_mod_cast hc.ne'
  -- abbreviations of the run's data (as functions, so that no local definition enters a type)
  have hBE := sampProg_block_eq.choose_spec (Fin q) hqb hS τ
  -- the accepted attempt of stage `j`
  have hacc : ∀ j < P, ∃ i, firstAcc (accR accM (σC hS τ) wt K
      (stageAt (nextTgt accM (σC hS τ) wt K m) (Xt hS X₀) P h j)) m
      (outAt (attD (dPair hS τ wt K) m) P h j) =
      some (i, runPair hS τ wt K accM m (Xt hS X₀) P h j) := by
    intro j hj
    have hnf := not_fail_at (nextTgt accM (σC hS τ) wt K m)
      (fun X => allFail (accR accM (σC hS τ) wt K X) m) (attD (dPair hS τ wt K) m) P
      (Xt hS X₀) h hret j hj
    obtain ⟨p, hp⟩ := firstAcc_of_not_allFail _ m _ hnf
    refine ⟨p.1, ?_⟩
    rw [hp]
    unfold runPair
    rw [hp]
    rfl
  -- the clean block of the stage program is the accepted actual block
  have hblk : ∀ j < P,
      Xt hS (runX hS τ (runθ hS τ wt K accM m (Xt hS X₀) P h)
          (runω hS τ wt K accM m (Xt hS X₀) P h) X₀ j) =
        stageAt (nextTgt accM (σC hS τ) wt K m) (Xt hS X₀) P h j →
      Xt hS (cblk (runProg hS τ (runθ hS τ wt K accM m (Xt hS X₀) P h)
          (runω hS τ wt K accM m (Xt hS X₀) P h) X₀ j)) =
        accBlk (σC hS τ) wt K (stageAt (nextTgt accM (σC hS τ) wt K m) (Xt hS X₀) P h j)
          (runPair hS τ wt K accM m (Xt hS X₀) P h j) := by
    intro j hj hX
    have hY1 : ‖stageAt (nextTgt accM (σC hS τ) wt K m) (Xt hS X₀) P h j‖ ≤ 1 :=
      hcontr _ (stageAt_mem _ P _ h j hj)
    have hX1 : ‖runX hS τ (runθ hS τ wt K accM m (Xt hS X₀) P h)
        (runω hS τ wt K accM m (Xt hS X₀) P h) X₀ j‖ ≤ 1 := by
      rw [← norm_Xt hS, hX]; exact hY1
    have e := hBE (runθ hS τ wt K accM m (Xt hS X₀) P h j) (hθ _) _ hX1
      (runω hS τ wt K accM m (Xt hS X₀) P h j)
    unfold runProg cblk
    rw [show ιQ = cleanEmb (Fin q) (Fin (concWork (Fintype.card (Fin q)))) from rfl, e, hX]
    rfl
  -- induction on the stage
  have key : ∀ j < P,
      Xt hS (runX hS τ (runθ hS τ wt K accM m (Xt hS X₀) P h)
          (runω hS τ wt K accM m (Xt hS X₀) P h) X₀ j) =
        stageAt (nextTgt accM (σC hS τ) wt K m) (Xt hS X₀) P h j := by
    intro j
    induction j with
    | zero => intro _; rw [stageAt_zero]; rfl
    | succ j ih =>
      intro hj
      have hX := ih (by omega)
      have hB := hblk j (by omega) hX
      obtain ⟨i, hi⟩ := hacc j (by omega)
      have e := stageAt_succ (nextTgt accM (σC hS τ) wt K m) (attD (dPair hS τ wt K) m) P
        (Xt hS X₀) h j (by omega)
      have e2 := nextTgt_of_firstAcc accM (σC hS τ) wt K m _ _ _ hi
      have e3 : Xt hS (runX hS τ (runθ hS τ wt K accM m (Xt hS X₀) P h)
          (runω hS τ wt K accM m (Xt hS X₀) P h) X₀ (j + 1)) =
          (((2 / cAmp kStart : ℝ)) : ℂ) • (((cAmp kStart : ℝ) : ℂ) •
            stageAt (nextTgt accM (σC hS τ) wt K m) (Xt hS X₀) P h j -
            accBlk (σC hS τ) wt K (stageAt (nextTgt accM (σC hS τ) wt K m) (Xt hS X₀) P h j)
              (runPair hS τ wt K accM m (Xt hS X₀) P h j)) := by
        show Xt hS ((2 : ℂ) • (runX hS τ (runθ hS τ wt K accM m (Xt hS X₀) P h)
            (runω hS τ wt K accM m (Xt hS X₀) P h) X₀ j - ((cC⁻¹ : ℝ) : ℂ) •
            cblk (runProg hS τ (runθ hS τ wt K accM m (Xt hS X₀) P h)
              (runω hS τ wt K accM m (Xt hS X₀) P h) X₀ j))) = _
        rw [Xt_smul, Xt_sub, Xt_smul, hX, hB, smul_sub, smul_sub, smul_smul, smul_smul]
        have hc' : ((cAmp kStart : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (cAmp_pos kStart).ne'
        congr 1
        · congr 1
          push_cast
          field_simp
        · congr 1
          push_cast
          field_simp
      exact e3.trans (e2.symm.trans e.symm)
  intro j hj
  refine ⟨key j hj, hacc j hj, ?_⟩
  obtain ⟨i, hi⟩ := hacc j hj
  have hY := stageAt_mem (nextTgt accM (σC hS τ) wt K m) P (Xt hS X₀) h j hj
  have hs := hsound _ hY _ _ hi
  rw [← norm_Xt hS, Xt_sub, Xt_smul, hblk j hj (key j hj), key j hj]
  exact hs

/-! ### One run -/

section OneRun

variable (ε₀ : ℝ) {N : ℕ} (M : Matrix (Fin N) (Fin N) ℂ) (τ : ℕ → ℝ)
  (wt : (Sq (Fintype.card (Fin (qRun N)))).WordTests cC)
  (K : Finset (Sq (Fintype.card (Fin (qRun N)))).Key)
  (accM : Mat (Sq (Fintype.card (Fin (qRun N)))).shape (Sq (Fintype.card (Fin (qRun N)))).L → Prop)
  [DecidablePred accM] (m : ℕ)

/-- **The first target of a run** on the data index of the program sampler. -/
noncomputable def runY0 : Mat (Sq (Fintype.card (Fin (qRun N)))).shape
    (Sq (Fintype.card (Fin (qRun N)))).L :=
  Xt (hSrun N) (X0 ε₀ (qRun N) M)

/-- **The law of one run**: `P + 1` dependent stages of at most `m` independent root attempts,
started at the dyadic first target. -/
noncomputable def runLaw :=
  stageLaw (fun Y => attLaw ((Sq (Fintype.card (Fin (qRun N)))).rootLaw wt (σC (hSrun N) τ) K
      (((cC : ℝ) : ℂ) • Y)) m)
    (nextTgt accM (σC (hSrun N) τ) wt K m) (runY0 ε₀ M) (PofG kStart ε₀ + 1)

/-- **The run fails to return**: some stage has `m` rejected attempts. -/
def RunFails (h : Att (Att ((Sq (Fintype.card (Fin (qRun N)))).Tab K ×
    Samp (Sq (Fintype.card (Fin (qRun N)))).shape (Sq (Fintype.card (Fin (qRun N)))).L) m)
    (PofG kStart ε₀ + 1)) : Prop :=
  stageFail (nextTgt accM (σC (hSrun N) τ) wt K m)
    (fun X => allFail (accR accM (σC (hSrun N) τ) wt K X) m) (runY0 ε₀ M) (PofG kStart ε₀ + 1) h

/-- The exponent of the root targets of a run. -/
noncomputable def runE (eM : ℕ) : ℕ :=
  max (sExp ε₀ + eM) (Eb (Sq (Fintype.card (Fin (qRun N)))) cC (Sq (Fintype.card (Fin (qRun N)))).L)

/-- The width of the first root target of a run (at the exponent `runE`). -/
noncomputable def runW0 (eM wM : ℕ) : ℕ :=
  max (sExp ε₀ + wM + eM + 2 * Nat.clog 2 N + 9 + (runE ε₀ (N := N) eM - (sExp ε₀ + eM)))
    (Wb (Sq (Fintype.card (Fin (qRun N)))) cC (Sq (Fintype.card (Fin (qRun N)))).L +
      (runE ε₀ (N := N) eM - Eb (Sq (Fintype.card (Fin (qRun N)))) cC
        (Sq (Fintype.card (Fin (qRun N)))).L))

/-- **The width bound of the root targets of a run**: two bits per stage. -/
noncomputable def runW (eM wM : ℕ) : ℕ := runW0 ε₀ (N := N) eM wM + 2 * (PofG kStart ε₀ + 1)

/-- **The bit cost of a run** in the cost model of `Exact/Cost.lean`, at the root sizes
`(runE, runW)`: the trials, word proposals and leaves of every attempt up to the accepted one,
in every stage. -/
noncomputable def runCost (eM wM : ℕ) (h : Att (Att ((Sq (Fintype.card (Fin (qRun N)))).Tab K ×
    Samp (Sq (Fintype.card (Fin (qRun N)))).shape (Sq (Fintype.card (Fin (qRun N)))).L) m)
    (PofG kStart ε₀ + 1)) : ℝ :=
  stageCost (nextTgt accM (σC (hSrun N) τ) wt K m)
    (fun X => retryCost (fun x => cost (fun h => (bitProfile (Sq (Fintype.card (Fin (qRun N))))
      cC (runE ε₀ (N := N) eM) (runW ε₀ (N := N) eM wM) h : ℝ))
      (Sq (Fintype.card (Fin (qRun N)))).L x.2) (accR accM (σC (hSrun N) τ) wt K X) m)
    (runY0 ε₀ M) (PofG kStart ε₀ + 1) h

end OneRun

set_option maxHeartbeats 2000000 in
/-- **Theorem 2.2 for one run of the compiler.** For every `ε₀ ∈ (0, 1/2]`, every `N ≥ 2`, every
`N × N` matrix `M` with dyadic coordinates of exponent `eM` and width `wM` within the dyadic
radius `ρ₀` of a unitary, all public data (clip thresholds `τ`, word tests `wt`, keys `K`), every
root test with the gap `[7c/40, c/4]` and every cap `m` on the attempts per stage, the law
`runLaw` of one run satisfies:

1. the run fails to return with probability at most `(P + 1) 2^{−m}`;
2. its expected bit cost is at most `(P + 1) · 8n (n + 1) 4^n BitsMax (runE, runW)`, where
   `n = qRun N + 1` and `BitsMax` is polynomial in `2^n = 2d` and the root sizes;
3. on every outcome, every visited target `Y` is a contraction whose root target `c Y` has
   exponent `runE` and width at most `runW` (the sizes of the cost model);
4. on every returned outcome `h`, for every stage `j ≤ P` the attempt `runPair h j` is the
   first accepted attempt of stage `j` and the target of the circuit's program `j` is the
   target `Y_j` visited by the run; and the circuit assembled from the stage programs of `h`
   (the words of its accepted tables and its accepted samples, `runθ h`, `runω h`) implements
   `Vrun (runθ h) (runω h)` exactly, has worst-record non-Clifford count and width at most
   `CrunT ε₀ · N` and a description of size at most `CrunD ε₀ · N⁴`, and is `ε₀`-close to the
   ideal clean output of every unitary `U` with `‖M − U‖ ≤ ρ₀`. -/
theorem one_run {ε₀ : ℝ} (hε0 : 0 < ε₀) (hε : ε₀ ≤ 1 / 2) {N : ℕ} (hN : 2 ≤ N) {eM wM : ℕ}
    (M : Matrix (Fin N) (Fin N) ℂ) (hMd : MatRE eM wM M)
    (hM : ∃ U₀ ∈ Matrix.unitaryGroup (Fin N) ℂ, ‖M - U₀‖ ≤ rhoD ε₀) (τ : ℕ → ℝ)
    (wt : (Sq (Fintype.card (Fin (qRun N)))).WordTests cC)
    (K : Finset (Sq (Fintype.card (Fin (qRun N)))).Key)
    (accM : Mat (Sq (Fintype.card (Fin (qRun N)))).shape (Sq (Fintype.card (Fin (qRun N)))).L →
      Prop) [DecidablePred accM] (hT : GapTest (7 * cC / 40) (cC / 4) accM) (m : ℕ) :
    (runLaw ε₀ M τ wt K accM m).P {h | RunFails ε₀ M τ wt K accM m h} ≤
      (PofG kStart ε₀ + 1 : ℕ) * (1 / 2) ^ m ∧
    (runLaw ε₀ M τ wt K accM m).E (runCost ε₀ M τ wt K accM m eM wM) ≤
      (PofG kStart ε₀ + 1 : ℕ) * (8 * (Fintype.card (Fin (qRun N)) + 1 : ℕ) *
        (((Fintype.card (Fin (qRun N)) + 1 : ℕ) : ℝ) + 1) * 4 ^ (Fintype.card (Fin (qRun N)) + 1) *
        BitsMax (Sq (Fintype.card (Fin (qRun N)))) cC (runE ε₀ (N := N) eM)
          (runW ε₀ (N := N) eM wM)) ∧
    (∀ h, ∀ Y ∈ stageStates (nextTgt accM (σC (hSrun N) τ) wt K m) (runY0 ε₀ M)
        (PofG kStart ε₀ + 1) h,
      ‖Y‖ ≤ 1 ∧ MatRE (runE ε₀ (N := N) eM) (runW ε₀ (N := N) eM wM) (((cC : ℝ) : ℂ) • Y)) ∧
    ∀ h, ¬ RunFails ε₀ M τ wt K accM m h →
      (∀ j ≤ PofG kStart ε₀,
        Xt (hSrun N) (runX (hSrun N) τ
            (runθ (hSrun N) τ wt K accM m (runY0 ε₀ M) (PofG kStart ε₀ + 1) h)
            (runω (hSrun N) τ wt K accM m (runY0 ε₀ M) (PofG kStart ε₀ + 1) h)
            (X0 ε₀ (qRun N) M) j) =
          stageAt (nextTgt accM (σC (hSrun N) τ) wt K m) (runY0 ε₀ M) (PofG kStart ε₀ + 1) h j ∧
        ∃ i, firstAcc (accR accM (σC (hSrun N) τ) wt K
            (stageAt (nextTgt accM (σC (hSrun N) τ) wt K m) (runY0 ε₀ M) (PofG kStart ε₀ + 1) h j))
            m (outAt (attD (dPair (hSrun N) τ wt K) m) (PofG kStart ε₀ + 1) h j) =
          some (i, runPair (hSrun N) τ wt K accM m (runY0 ε₀ M) (PofG kStart ε₀ + 1) h j)) ∧
      ∃ (t : ℕ) (circ : Circ ((Fin (qRun N) ⊕ Anc (PofG kStart ε₀)
          (concWork (Fintype.card (Fin (qRun N))))) ⊕
          Tmp (PofG kStart ε₀) (LofG kStart ε₀) t (concWork (Fintype.card (Fin (qRun N)))))),
        Implements circ (cleanEmb _ _) (Vrun (hSrun N) τ
          (runθ (hSrun N) τ wt K accM m (runY0 ε₀ M) (PofG kStart ε₀ + 1) h)
          (runω (hSrun N) τ wt K accM m (runY0 ε₀ M) (PofG kStart ε₀ + 1) h)
          (X0 ε₀ (qRun N) M) ε₀) ∧
        (circ.tcount : ℝ) ≤ CrunT ε₀ * N ∧
        (Fintype.card ((Fin (qRun N) ⊕ Anc (PofG kStart ε₀)
          (concWork (Fintype.card (Fin (qRun N))))) ⊕
          Tmp (PofG kStart ε₀) (LofG kStart ε₀) t (concWork (Fintype.card (Fin (qRun N))))) : ℝ) ≤
          CrunT ε₀ * N ∧
        Nonempty (Describes circ (CrunD ε₀ * N ^ 4)) ∧
        ∀ U ∈ Matrix.unitaryGroup (Fin N) ℂ, ‖M - U‖ ≤ rhoD ε₀ →
          DiamondLE (Vrun (hSrun N) τ
              (runθ (hSrun N) τ wt K accM m (runY0 ε₀ M) (PofG kStart ε₀ + 1) h)
              (runω (hSrun N) τ wt K accM m (runY0 ε₀ M) (PofG kStart ε₀ + 1) h)
              (X0 ε₀ (qRun N) M) ε₀ *
              dataEmb N (qRun N) (Anc (PofG kStart ε₀) (concWork (Fintype.card (Fin (qRun N))))))
            (dataEmb N (qRun N) (Anc (PofG kStart ε₀) (concWork (Fintype.card (Fin (qRun N))))) *
              U) ε₀ := by
  have hqr := Qrun_le N
  have hst : Qst ≤ Fintype.card (Fin (qRun N)) + 1 := by unfold Qrun at hqr; omega
  have hqb : QbE ≤ Fintype.card (Fin (qRun N)) := by unfold Qrun at hqr; omega
  have hqt : Qtab ≤ Fintype.card (Fin (qRun N)) := by unfold Qrun at hqr; omega
  obtain ⟨U₀, hU₀, hMU₀⟩ := hM
  have hNk := (Params.clog_facts hN).1
  have hNq : N ≤ 2 ^ qRun N := hNk.trans (Nat.pow_le_pow_right (by norm_num) (le_max_left _ _))
  -- the first target
  have hY₀ : ‖runY0 ε₀ M‖ ≤ 1 := by
    unfold runY0
    rw [norm_Xt]
    exact (X0_facts (q := qRun N) hε0 hε hNq (M := M)).1 U₀ hU₀ hMU₀
  have hA₀ : MatRE (runE ε₀ (N := N) eM) (runW0 ε₀ (N := N) eM wM)
      (((cC : ℝ) : ℂ) • runY0 ε₀ M) := by
    unfold runY0
    rw [← Xt_smul]
    have h1 := MatRE_Xt (hSrun N) (X0_exact ε₀ (q := qRun N) hMd)
    have h2 := h1.lift_le (le_max_left (sExp ε₀ + eM) (Eb (Sq (Fintype.card (Fin (qRun N)))) cC
      (Sq (Fintype.card (Fin (qRun N)))).L))
    exact h2.mono (le_max_left _ _)
  have hE : Eb (Sq (Fintype.card (Fin (qRun N)))) cC (Sq (Fintype.card (Fin (qRun N)))).L ≤
      runE ε₀ (N := N) eM := le_max_right _ _
  have hw : Wb (Sq (Fintype.card (Fin (qRun N)))) cC (Sq (Fintype.card (Fin (qRun N)))).L +
      (runE ε₀ (N := N) eM - Eb (Sq (Fintype.card (Fin (qRun N)))) cC
        (Sq (Fintype.card (Fin (qRun N)))).L) ≤ runW0 ε₀ (N := N) eM wM := le_max_right _ _
  -- the stages with certified sizes
  obtain ⟨h1, h2, h3⟩ := (compiler_stages_exact eStart_ge kStart_ge kStart_spec).choose_spec
    (Fintype.card (Fin (qRun N)) + 1) hst (σC (hSrun N) τ) wt K accM hT (PofG kStart ε₀ + 1) m
    (runE ε₀ (N := N) eM) (runW0 ε₀ (N := N) eM wM) hE hw (runY0 ε₀ M) hY₀ hA₀
  refine ⟨h2, h1, fun h Y hY => ⟨(h3 h Y hY).1, (h3 h Y hY).2.1⟩, fun h hret => ?_⟩
  -- the circuit of a returned outcome
  have hθ : ∀ T : (Sq (Fintype.card (Fin (qRun N)))).Tab K,
      (Sq (Fintype.card (Fin (qRun N)))).WordsOK (σC (hSrun N) τ)
        ((Sq (Fintype.card (Fin (qRun N)))).tabWC wt (σC (hSrun N) τ) K T) cC :=
    fun T => wordsOK_tab_Sq.choose_spec _ hqt _ wt K T
  have hid := run_identify (hSrun N) hqb τ wt K accM m (X0 ε₀ (qRun N) M) (PofG kStart ε₀ + 1) h
    hret hθ (fun Y hY => (h3 h Y hY).1) (fun Y hY => (h3 h Y hY).2.2.2)
  obtain ⟨t, circ, -, hc⟩ := compile_run hε0 hε hN M ⟨U₀, hU₀, hMU₀⟩ τ
    (runθ (hSrun N) τ wt K accM m (runY0 ε₀ M) (PofG kStart ε₀ + 1) h)
    (fun j => hθ _)
    (runω (hSrun N) τ wt K accM m (runY0 ε₀ M) (PofG kStart ε₀ + 1) h)
    (fun j hj => (hid j (by omega)).2.2)
  exact ⟨fun j hj => ⟨(hid j (by omega)).1, (hid j (by omega)).2.1⟩, t, circ, hc⟩

end Compile

end Graded
