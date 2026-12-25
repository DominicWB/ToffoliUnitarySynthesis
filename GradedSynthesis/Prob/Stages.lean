import GradedSynthesis.Prob.Accept

/-!
# Dependent stages (Theorem 1.2: `P` programmes compiled one after the other)

The compiler of Theorem 1.2 compiles `P` programmes in sequence: the target of stage `q + 1` is
computed from the outcome of stage `q` (the residual of its accepted block). `stageLaw μ nxt x P`
is the law of the outcomes of `P` stages started in the state `x`: stage `0` draws `ω ~ μ x`,
the state moves to `nxt x ω`, and so on (outcomes in the nested product `Att Ω P`, as for
`attLaw`, which is the case of a constant kernel).

* **`E_stageCost_le`**: if every stage started in a state of `S` costs at most `C` in
  expectation and stays in `S`, the `P` stages cost at most `P C` in expectation. No independence
  between the cost of a stage and the next state is needed.
* **`P_stageFail_le`**: if every stage started in `S` fails with probability at most `δ`, some
  stage fails with probability at most `P δ` (union bound along the stages).
-/

open Finset

namespace Graded

variable {X Ω : Type} [Fintype Ω]

/-- **The law of `P` dependent stages** started in the state `x`. -/
noncomputable def stageLaw (μ : X → FinLaw Ω) (nxt : X → Ω → X) : X → (P : ℕ) → FinLaw (Att Ω P)
  | _, 0 => FinLaw.dirac ()
  | x, P + 1 => FinLaw.bind (μ x) fun ω => stageLaw μ nxt (nxt x ω) P

/-- The total cost of the stages. -/
def stageCost (nxt : X → Ω → X) (cost : X → Ω → ℝ) : X → (P : ℕ) → Att Ω P → ℝ
  | _, 0, _ => 0
  | x, P + 1, h => cost x h.1 + stageCost nxt cost (nxt x h.1) P h.2

/-- Some stage fails. -/
def stageFail (nxt : X → Ω → X) (fail : X → Ω → Prop) : X → (P : ℕ) → Att Ω P → Prop
  | _, 0, _ => False
  | x, P + 1, h => fail x h.1 ∨ stageFail nxt fail (nxt x h.1) P h.2

/-- The states visited by the stages (the state before each stage). -/
def stageStates (nxt : X → Ω → X) : X → (P : ℕ) → Att Ω P → List X
  | _, 0, _ => []
  | x, P + 1, h => x :: stageStates nxt (nxt x h.1) P h.2

lemma E_dirac_unit (f : Att Ω 0 → ℝ) : (FinLaw.dirac (() : Att Ω 0)).E f = f () := by
  unfold FinLaw.E FinLaw.dirac
  simp

/-- **The expected cost of `P` dependent stages.** -/
theorem E_stageCost_le (μ : X → FinLaw Ω) (nxt : X → Ω → X) (cost : X → Ω → ℝ) (S : Set X)
    {C : ℝ} (hC : ∀ x ∈ S, (μ x).E (cost x) ≤ C)
    (hS : ∀ x ∈ S, ∀ ω, (μ x).w ω ≠ 0 → nxt x ω ∈ S) :
    ∀ (P : ℕ) (x : X), x ∈ S → (stageLaw μ nxt x P).E (stageCost nxt cost x P) ≤ P * C
  | 0, x, _ => by
    simp only [stageLaw, stageCost, Nat.cast_zero, zero_mul]
    rw [E_dirac_unit]
  | P + 1, x, hx => by
    rw [stageLaw, FinLaw.E_bind]
    simp only [stageCost]
    have h1 : (fun ω => (stageLaw μ nxt (nxt x ω) P).E
        (fun b => cost x ω + stageCost nxt cost (nxt x ω) P b)) =
        fun ω => cost x ω + (stageLaw μ nxt (nxt x ω) P).E (stageCost nxt cost (nxt x ω) P) := by
      funext ω
      rw [FinLaw.E_add' _ (fun _ => cost x ω), FinLaw.E_const]
    rw [h1]
    calc (μ x).E (fun ω => cost x ω + (stageLaw μ nxt (nxt x ω) P).E
          (stageCost nxt cost (nxt x ω) P))
        ≤ (μ x).E (fun ω => cost x ω + P * C) :=
          FinLaw.E_mono _ fun ω hω =>
            add_le_add_right (E_stageCost_le μ nxt cost S hC hS P (nxt x ω) (hS x hx ω hω)) _
      _ = (μ x).E (cost x) + P * C := by rw [FinLaw.E_add' _ (cost x), FinLaw.E_const]
      _ ≤ C + P * C := by linarith [hC x hx]
      _ = ((P + 1 : ℕ) : ℝ) * C := by push_cast; ring

/-- **Some stage fails with probability at most `P δ`.** -/
theorem P_stageFail_le (μ : X → FinLaw Ω) (nxt : X → Ω → X) (fail : X → Ω → Prop) (S : Set X)
    {δ : ℝ} (hδ : ∀ x ∈ S, (μ x).P {ω | fail x ω} ≤ δ)
    (hS : ∀ x ∈ S, ∀ ω, (μ x).w ω ≠ 0 → nxt x ω ∈ S) :
    ∀ (P : ℕ) (x : X), x ∈ S → (stageLaw μ nxt x P).P {h | stageFail nxt fail x P h} ≤ P * δ
  | 0, x, _ => by
    simp only [stageFail, Set.setOf_false, P_empty, Nat.cast_zero, zero_mul, le_refl]
  | P + 1, x, hx => by
    classical
    rw [stageLaw, FinLaw.P_bind]
    simp only [stageFail, Set.mem_setOf_eq]
    have h1 : ∀ ω, (μ x).w ω ≠ 0 →
        (stageLaw μ nxt (nxt x ω) P).P {b | fail x ω ∨ stageFail nxt fail (nxt x ω) P b} ≤
          (if fail x ω then 1 else 0) + P * δ := by
      intro ω hω
      by_cases hf : fail x ω
      · simp only [hf, true_or, Set.setOf_true, FinLaw.P_univ, if_true]
        have : (0 : ℝ) ≤ P * δ := by
          have hδ0 : 0 ≤ δ := (FinLaw.P_nonneg _ _).trans (hδ x hx)
          positivity
        linarith
      · simp only [hf, false_or, if_false, zero_add]
        exact P_stageFail_le μ nxt fail S hδ hS P (nxt x ω) (hS x hx ω hω)
    calc (μ x).E (fun ω => (stageLaw μ nxt (nxt x ω) P).P
          {b | fail x ω ∨ stageFail nxt fail (nxt x ω) P b})
        ≤ (μ x).E (fun ω => (if fail x ω then 1 else 0) + P * δ) := FinLaw.E_mono _ h1
      _ = (μ x).P {ω | fail x ω} + P * δ := by
          rw [FinLaw.E_add' _ (fun ω => if fail x ω then (1 : ℝ) else 0), FinLaw.E_const,
            FinLaw.P_eq_E]
          rfl
      _ ≤ δ + P * δ := by linarith [hδ x hx]
      _ = ((P + 1 : ℕ) : ℝ) * δ := by push_cast; ring

/-- **The visited states stay in `S`** on every outcome (when the transitions do). -/
theorem stageStates_mem (nxt : X → Ω → X) (S : Set X) (hS : ∀ x ∈ S, ∀ ω, nxt x ω ∈ S) :
    ∀ (P : ℕ) (x : X), x ∈ S → ∀ h : Att Ω P, ∀ y ∈ stageStates nxt x P h, y ∈ S
  | 0, _, _, _, y, hy => by simp [stageStates] at hy
  | P + 1, x, hx, h, y, hy => by
    simp only [stageStates, List.mem_cons] at hy
    rcases hy with rfl | hy
    · exact hx
    · exact stageStates_mem nxt S hS P (nxt x h.1) (hS x hx h.1) h.2 y hy

end Graded
