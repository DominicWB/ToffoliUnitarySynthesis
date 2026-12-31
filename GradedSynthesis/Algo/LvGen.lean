import GradedSynthesis.Algo.Restart

/-!
# Restarts with an emitted description (Theorem 2.2)

The compiler of Theorem 2.2 restarts one capped trial with fresh coins until it succeeds, and on
success **emits** a description computed from the trial's output by a counted generator. Here the
emission is part of the trial: `withGen trial gen` runs the trial and, on success `a`, charges the
cost of the counted generator `gen a` and returns its value; the procedure is the truncation
`lvTrunc S (withGen trial gen) (fun _ => 0) r` of Algo/Restart.lean (`lvGen`).

* `prob_withGen_none`, `ecost_withGen_le`, `outs_withGen`, `depth_withGen_le`: the emission does not
  change the failure probability, adds at most a uniform bound `Eg` on the generator's cost to
  the expected cost, outputs only generated descriptions of successful trials, and reads no
  coins.
* **`lvGen_spec`**: for a trial failing with probability at most `1/2`, the truncation after `r`
  trials fails with probability at most `2^{−r}`, has expected cost at most
  `S + 2 (E[cost of a trial] + Eg + 1)` for every `r`, returns only generated descriptions of
  outputs of one trial, and the truncations form one procedure (`lvGen_succ`).
-/

namespace Graded

namespace Algo

namespace Rnd

variable {α β : Type}

/-- **A trial with the emission of a generated description**: on success `a`, the counted
generator `gen a` is charged and its value returned. -/
def genEmit (gen : α → Exec.Cnt β) : Option α → Rnd (Option β)
  | some a => tick (gen a).cost (ret (some (gen a).val))
  | none => ret none

/-- The trial followed by the emission of the generated description. -/
def withGen (trial : Rnd (Option α)) (gen : α → Exec.Cnt β) : Rnd (Option β) :=
  bind trial (genEmit gen)

/-- **The procedure with emission**: the truncation after `r` trials, the setup `S` charged
once. -/
def lvGen (S : ℕ) (trial : Rnd (Option α)) (gen : α → Exec.Cnt β) (r : ℕ) : Rnd (Option β) :=
  lvTrunc S (withGen trial gen) (fun _ => 0) r

lemma prob_withGen_none (trial : Rnd (Option α)) (gen : α → Exec.Cnt β) :
    prob (withGen trial gen) (fun o => o = none) = prob trial (fun o => o = none) := by
  classical
  unfold withGen
  rw [prob_bind, prob_eq trial]
  refine ex_congr _ fun o _ => ?_
  cases o with
  | none => simp [genEmit, prob_eq]
  | some a => simp [genEmit, prob_eq]

lemma ecost_withGen_le (trial : Rnd (Option α)) (gen : α → Exec.Cnt β) {Eg : ℕ}
    (hEg : ∀ a, Outs trial (some a) → (gen a).cost ≤ Eg) :
    ecost (withGen trial gen) ≤ ecost trial + Eg := by
  unfold withGen
  rw [ecost_bind]
  have : ex trial (fun o => ecost (genEmit gen o)) ≤ Eg := by
    refine ex_le_of_outs _ fun o ho => ?_
    cases o with
    | none => simp only [genEmit, ecost_ret]; positivity
    | some a =>
      simp only [genEmit, ecost_tick, ecost_ret, add_zero]
      exact_mod_cast hEg a ho
  linarith

lemma outs_withGen (trial : Rnd (Option α)) (gen : α → Exec.Cnt β) {b : β}
    (h : Outs (withGen trial gen) (some b)) : ∃ a, Outs trial (some a) ∧ b = (gen a).val := by
  unfold withGen at h
  rw [outs_bind] at h
  obtain ⟨o, ho, h2⟩ := h
  cases o with
  | none => simp [genEmit] at h2
  | some a =>
    simp only [genEmit, outs_tick, outs_ret, Option.some.injEq] at h2
    exact ⟨a, ho, h2⟩

lemma depth_withGen_le (trial : Rnd (Option α)) (gen : α → Exec.Cnt β) :
    depth (withGen trial gen) ≤ depth trial := by
  unfold withGen
  have := depth_bind_le trial (genEmit gen) (D := 0) fun o => by
    cases o <;> simp [genEmit]
  simpa using this

/-- The truncations with emission form one procedure. -/
theorem lvGen_succ (S : ℕ) (trial : Rnd (Option α)) (gen : α → Exec.Cnt β) (r : ℕ) :
    lvGen S trial gen (r + 1) =
      bind (lvGen S trial gen r)
        (lvCont (tick 1 (bind (withGen trial gen) (lvEmit fun _ => 0)))) :=
  lvTrunc_succ S _ _ r

/-- **The restarts with emission.** -/
theorem lvGen_spec (S : ℕ) (trial : Rnd (Option α)) (gen : α → Exec.Cnt β)
    (htrial : prob trial (fun o => o = none) ≤ 1 / 2) {Eg : ℕ}
    (hEg : ∀ a, Outs trial (some a) → (gen a).cost ≤ Eg) :
    (∀ r, prob (lvGen S trial gen r) (fun o => o = none) ≤ (1 / 2) ^ r) ∧
    (∀ r, ecost (lvGen S trial gen r) ≤ S + 2 * (ecost trial + Eg + 1)) ∧
    (∀ r b, Outs (lvGen S trial gen r) (some b) → ∃ a, Outs trial (some a) ∧ b = (gen a).val) := by
  have ht' : prob (withGen trial gen) (fun o => o = none) ≤ 1 / 2 := by
    rw [prob_withGen_none]; exact htrial
  refine ⟨fun r => prob_lvTrunc_none S _ _ ht' r, fun r => ?_, fun r b hb =>
    outs_withGen trial gen (outs_lvTrunc S _ _ r hb)⟩
  have h1 := ecost_lvTrunc_le S (withGen trial gen) (fun _ => 0) ht' (E := 0)
    (fun _ _ => le_rfl) r
  have h2 := ecost_withGen_le trial gen hEg
  push_cast at h1
  show ecost (lvTrunc S (withGen trial gen) (fun _ => 0) r) ≤ _
  linarith

end Rnd

end Algo

end Graded
