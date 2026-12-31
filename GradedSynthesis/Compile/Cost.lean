import GradedSynthesis.Exact.Cost
import GradedSynthesis.Prob.Stages

/-!
# Theorem 2.2: the `P` programs of the circuit, their cost and the return of the compiler

The compiler compiles the programs of the root targets `X₀, X₁, …, X_{P−1}` one after the
other: for the target `X_q` it runs independent root attempts (a table of accepted pairs of basis
words, then a sample of the program sampler) until the root test accepts one, at most `m` of
them, and continues with the residual `X_{q+1} = 2 (X_q − B_q / c)` of the accepted actual block
`B_q` (as in Eq. (250) for `R_q = c X_q`). These are dependent stages (`stageLaw`): the state
is the current target.

* `accBlk`, `accR`: the actual block of an attempt and its root test; `nextTgt`: the residual of
  the first accepted attempt (the zero matrix if none was accepted, which ends the run);
* **`compiler_stages`**: for all large `n`, every root test with the gap `[7c/40, c/4]`, every
  number `P` of programs, every cap `m` on the attempts per program and every starting
  contraction `X₀`:
  - the expected bit cost of the `P` stages is at most `P · 8n (n + 1) 4^n BitsMax`
    (`expected_bits` for each stage, `E_stageCost_le`);
  - the compiler fails to return (some stage has `m` rejected attempts) with probability at most
    `P 2^{−m}` (`root_words`, `P_stageFail_le`), so it returns almost surely as `m → ∞`;
  - on **every** outcome all targets are contractions, and every accepted block satisfies
    `‖B_q − c X_q‖ ≤ c/4` (the soundness of the root test), which is what the circuit of
    `Compile.compile_fixed_error` needs.

Section, lemma and equation numbers in this module refer to the paper; the construction with a
cubic amplification step is described in docs/CUBIC_CONSTRUCTION.md.
-/

open Finset Filter
open scoped Matrix.Norms.L2Operator

namespace Graded.Compile

open Sec4 Sec4.Sched Sec5 Exact

lemma firstAcc_acc {Ω : Type} [Fintype Ω] (acc : Ω → Prop) [DecidablePred acc] :
    ∀ (m : ℕ) (a : Att Ω m) (p : ℕ × Ω), firstAcc acc m a = some p → acc p.2
  | 0, _, p, h => by simp [firstAcc] at h
  | m + 1, a, p, h => by
    simp only [firstAcc] at h
    split_ifs at h with h1
    · cases h; exact h1
    · obtain ⟨q, hq, rfl⟩ := Option.map_eq_some_iff.1 h
      exact firstAcc_acc acc m a.2 q hq

variable {e₀ k n : ℕ}

/-- The actual block of a root attempt `(T, ω)` (table, program sample) for the target `X`. -/
noncomputable def accBlk (σf : (sched e₀ n).SigmaF) (wt : (sched e₀ n).WordTests (cAmp k))
    (K : Finset (sched e₀ n).Key) (X : Mat (sched e₀ n).shape (sched e₀ n).L)
    (x : (sched e₀ n).Tab K × Samp (sched e₀ n).shape (sched e₀ n).L) :
    Mat (sched e₀ n).shape (sched e₀ n).L :=
  blk ((sched e₀ n).dataW σf ((sched e₀ n).tabWC wt σf K x.1) (cAmp k)) (sched e₀ n).L
    (((cAmp k : ℝ) : ℂ) • X) x.2

/-- The root test of an attempt. -/
def accR (accM : Mat (sched e₀ n).shape (sched e₀ n).L → Prop) (σf : (sched e₀ n).SigmaF)
    (wt : (sched e₀ n).WordTests (cAmp k)) (K : Finset (sched e₀ n).Key)
    (X : Mat (sched e₀ n).shape (sched e₀ n).L)
    (x : (sched e₀ n).Tab K × Samp (sched e₀ n).shape (sched e₀ n).L) : Prop :=
  accM (accBlk σf wt K X x - ((cAmp k : ℝ) : ℂ) • X)

noncomputable instance (accM : Mat (sched e₀ n).shape (sched e₀ n).L → Prop) [DecidablePred accM]
    (σf : (sched e₀ n).SigmaF) (wt : (sched e₀ n).WordTests (cAmp k))
    (K : Finset (sched e₀ n).Key) (X : Mat (sched e₀ n).shape (sched e₀ n).L) :
    DecidablePred (accR accM σf wt K X) := fun x => by unfold accR; infer_instance

/-- **The next target**: the residual `2 (X − B / c)` of the first accepted attempt. -/
noncomputable def nextTgt (accM : Mat (sched e₀ n).shape (sched e₀ n).L → Prop) [DecidablePred accM]
    (σf : (sched e₀ n).SigmaF) (wt : (sched e₀ n).WordTests (cAmp k))
    (K : Finset (sched e₀ n).Key) (m : ℕ) (X : Mat (sched e₀ n).shape (sched e₀ n).L)
    (a : Att ((sched e₀ n).Tab K × Samp (sched e₀ n).shape (sched e₀ n).L) m) :
    Mat (sched e₀ n).shape (sched e₀ n).L :=
  match firstAcc (accR accM σf wt K X) m a with
  | some p => (((2 / cAmp k : ℝ)) : ℂ) • (((cAmp k : ℝ) : ℂ) • X - accBlk σf wt K X p.2)
  | none => 0

/-- **The `P` programs of the circuit** (Section 8.3): expected bit cost, return, and the
soundness of every returned run. -/
theorem compiler_stages (he : 179 ≤ e₀) (hk : 12 ≤ k)
    (hck : 600 * ((e₀ : ℝ) + 41) * cAmp k ≤ 1) :
    ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ (eR wR : ℕ) (σf : (sched e₀ n).SigmaF)
      (wt : (sched e₀ n).WordTests (cAmp k)) (K : Finset (sched e₀ n).Key)
      (accM : Mat (sched e₀ n).shape (sched e₀ n).L → Prop) [DecidablePred accM],
      GapTest (7 * cAmp k / 40) (cAmp k / 4) accM → ∀ (P m : ℕ)
      (X₀ : Mat (sched e₀ n).shape (sched e₀ n).L), ‖X₀‖ ≤ 1 →
        (stageLaw (fun X => attLaw ((sched e₀ n).rootLaw wt σf K (((cAmp k : ℝ) : ℂ) • X)) m)
            (nextTgt accM σf wt K m) X₀ P).E
          (stageCost (nextTgt accM σf wt K m)
            (fun X => retryCost (fun x => cost (fun h => (bitProfile (sched e₀ n) (cAmp k) eR wR h :
              ℝ)) (sched e₀ n).L x.2) (accR accM σf wt K X) m) X₀ P) ≤
          P * (8 * n * ((n : ℝ) + 1) * 4 ^ n * BitsMax (sched e₀ n) (cAmp k) eR wR) ∧
        (stageLaw (fun X => attLaw ((sched e₀ n).rootLaw wt σf K (((cAmp k : ℝ) : ℂ) • X)) m)
            (nextTgt accM σf wt K m) X₀ P).P
          {h | stageFail (nextTgt accM σf wt K m) (fun X => allFail (accR accM σf wt K X) m) X₀ P h}
          ≤ P * (1 / 2) ^ m ∧
        ∀ h, ∀ Y ∈ stageStates (nextTgt accM σf wt K m) X₀ P h, ‖Y‖ ≤ 1 ∧
          ∀ a : Att ((sched e₀ n).Tab K × Samp (sched e₀ n).shape (sched e₀ n).L) m,
          ∀ p, firstAcc (accR accM σf wt K Y) m a = some p →
            ‖accBlk σf wt K Y p.2 - ((cAmp k : ℝ) : ℂ) • Y‖ ≤ cAmp k / 4 := by
  obtain ⟨n₁, hn₁⟩ := root_words he hk hck
  obtain ⟨n₂, hn₂⟩ := expected_bits he hk hck
  refine ⟨max n₁ n₂, fun n hn eR wR σf wt K accM _ hT P m X₀ hX₀ => ?_⟩
  have hc : 0 < cAmp k := cAmp_pos k
  -- soundness of the root test for every contraction
  have hsound : ∀ X : Mat (sched e₀ n).shape (sched e₀ n).L, ‖X‖ ≤ 1 →
      ∀ x, accR accM σf wt K X x →
        ‖accBlk σf wt K X x - ((cAmp k : ℝ) : ℂ) • X‖ ≤ cAmp k / 4 :=
    fun X hX x hx => (hn₁ n (by omega) σf wt K X hX accM hT).1 x.1 x.2 hx
  -- the next target is a contraction
  have hnext : ∀ X : Mat (sched e₀ n).shape (sched e₀ n).L, ‖X‖ ≤ 1 →
      ∀ a, ‖nextTgt accM σf wt K m X a‖ ≤ 1 := by
    intro X hX a
    unfold nextTgt
    split
    · rename_i p hp
      have hacc := firstAcc_acc _ m a p hp
      have hb := hsound X hX p.2 hacc
      have h2 : ‖((2 / cAmp k : ℝ) : ℂ)‖ = 2 / cAmp k := by
        rw [Complex.norm_real, Real.norm_of_nonneg (by positivity)]
      rw [norm_smul, h2, norm_sub_rev]
      calc 2 / cAmp k * ‖accBlk σf wt K X p.2 - ((cAmp k : ℝ) : ℂ) • X‖ ≤
          2 / cAmp k * (cAmp k / 4) := by gcongr
        _ = 1 / 2 := by field_simp; ring
        _ ≤ 1 := by norm_num
    · simp
  set S : Set (Mat (sched e₀ n).shape (sched e₀ n).L) := {X | ‖X‖ ≤ 1} with hSdef
  have hS : ∀ X ∈ S, ∀ a,
      (attLaw ((sched e₀ n).rootLaw wt σf K (((cAmp k : ℝ) : ℂ) • X)) m).w a ≠ 0 →
      nextTgt accM σf wt K m X a ∈ S := fun X hX a _ => hnext X hX a
  refine ⟨?_, ?_, ?_⟩
  · refine E_stageCost_le _ _ _ S (fun X hX => ?_) hS P X₀ hX₀
    exact hn₂ n (by omega) eR wR σf wt K X hX accM hT m
  · refine P_stageFail_le _ _ _ S (fun X hX => ?_) hS P X₀ hX₀
    exact ((hn₁ n (by omega) σf wt K X hX accM hT).2.2.2 (fun _ => 0) (fun _ => le_rfl) m).2
  · intro h Y hY
    have hY1 := stageStates_mem (nextTgt accM σf wt K m) S (fun X hX a => hnext X hX a) P X₀ hX₀
      h Y hY
    exact ⟨hY1, fun a p hp => hsound Y hY1 p.2 (firstAcc_acc _ m a p hp)⟩

end Graded.Compile
