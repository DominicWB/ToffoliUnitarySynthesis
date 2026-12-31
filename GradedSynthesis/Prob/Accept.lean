import GradedSynthesis.Prob.Sampler

/-!
# Accepted proposals: the law of the first passing draw (Section 8.1)

The compiler of Section 8 draws a pair of basis words from a finite law `μ` and keeps drawing until
a pair passes its tests (`acc`). This file identifies the outcome with a finite law, so that the
probability analysis never has to carry unbounded histories of rejected proposals.

* `FinLaw.condLaw μ acc`: `μ` conditioned on the event `acc` (and `μ` itself if that event has
  probability zero). If `P(acc) > 0`, its support lies in the event (`condLaw_acc`), and
  `condLaw_w`: its weight at an accepted outcome is `μ(ω)/P(acc)`.
* `firstAcc acc m x`: the index and the value of the first accepted attempt among `m` independent
  attempts (`attLaw μ m`), if any.
* **`P_firstAcc`**: `P(firstAcc = (k, ω)) = q^k μ(ω) [acc ω]` for `k < m`, with
  `q = P(¬ acc)`; equivalently (`P_firstAcc_cond`) `= (q^k p) · condLaw(ω)` with `p = P(acc)`.
  For `p > 0`, among `m` attempts and for `k < m`, this is the joint mass of `k` rejections
  followed by the accepted value `ω`; hence, conditional on a pass among them (`m ≥ 1`), the
  number of rejected attempts and the accepted value are independent, the former with weights
  `q^k p/(1 − q^m)` (`k < m`) and the latter distributed by `condLaw μ acc`. This is the law
  `P(D = m, B = w) = (1 − p)^{m−1} ν(w) 1_E(w)` of the draw number `D` and the accepted value `B`
  of the repeated draws of Section 8.1.
* `P_firstAcc_none`: no attempt is accepted with probability exactly `q^m`.
* `E_attempts_le`: for `p > 0` and every cap `m`, the expected number of attempts among at most
  `m`, stopped earlier at the first accepted one, is at most `1/p` (at most `2` when `p ≥ 1/2`).
* `E_attempts_eq`, `tendsto_E_attempts`: it is exactly `(1 − (1 − p)^m)/p`, and it tends to
  `1/p` as `m → ∞`.
* `hasSum_draws`: the draw number `D` of the first accepted attempt has the mean `1/p`,
  `∑_{m ≥ 1} m · P(D = m) = 1/p`, with `P(D = m) = (1 − p)^{m−1} p` among `m` attempts.
-/

namespace Graded

namespace FinLaw

variable {Ω : Type*} [Fintype Ω]

lemma P_univ (μ : FinLaw Ω) : μ.P Set.univ = 1 := by
  classical
  rw [P_eq_sum]
  simp [μ.sum_one]

lemma P_compl_eq (μ : FinLaw Ω) (acc : Ω → Prop) :
    μ.P {ω | ¬ acc ω} = 1 - μ.P {ω | acc ω} := by
  classical
  rw [P_eq_sum, P_eq_sum, ← μ.sum_one, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun ω _ => ?_
  by_cases h : acc ω <;> simp [h]

/-- An event of the first coordinate of `bind`. -/
lemma P_fst {α β : Type*} [Fintype α] [Fintype β] (μ : FinLaw α) (ν : α → FinLaw β)
    (Q : α → Prop) : (FinLaw.bind μ ν).P {x | Q x.1} = μ.P {a | Q a} := by
  classical
  rw [FinLaw.P_bind, FinLaw.P_eq_E μ {a | Q a}]
  refine congrArg _ (funext fun a => ?_)
  rw [FinLaw.P_eq_sum]
  by_cases h : Q a
  · simp [h, (ν a).sum_one]
  · simp [h]

/-- **The law `μ` conditioned on the event `acc`** (the law of an accepted proposal); `μ` itself
if the event has probability zero. -/
noncomputable def condLaw (μ : FinLaw Ω) (acc : Ω → Prop) [DecidablePred acc] : FinLaw Ω :=
  if h : 0 < μ.P {ω | acc ω} then
    { w := fun ω => (if acc ω then μ.w ω else 0) / μ.P {ω | acc ω}
      nonneg := fun ω => div_nonneg (by split_ifs; exacts [μ.nonneg ω, le_rfl]) h.le
      sum_one := by
        classical
        rw [← Finset.sum_div, div_eq_one_iff_eq h.ne', P_eq_sum]
        refine Finset.sum_congr rfl fun ω _ => ?_
        by_cases ha : acc ω <;> simp [ha] }
  else μ

lemma condLaw_w (μ : FinLaw Ω) (acc : Ω → Prop) [DecidablePred acc]
    (h : 0 < μ.P {ω | acc ω}) (ω : Ω) :
    (condLaw μ acc).w ω = (if acc ω then μ.w ω else 0) / μ.P {ω | acc ω} := by
  unfold condLaw
  rw [dif_pos h]

/-- **The support of the accepted-proposal law lies in the accepted set** if that set has positive
probability. -/
lemma condLaw_acc (μ : FinLaw Ω) (acc : Ω → Prop) [DecidablePred acc]
    (h : 0 < μ.P {ω | acc ω}) {ω : Ω} (hω : (condLaw μ acc).w ω ≠ 0) : acc ω := by
  rw [condLaw_w μ acc h] at hω
  by_contra ha
  rw [if_neg ha, zero_div] at hω
  exact hω rfl

end FinLaw

section First

variable {Ω : Type} [Fintype Ω]

/-- The index and the value of the first accepted attempt among `m` attempts, if any. -/
def firstAcc (acc : Ω → Prop) [DecidablePred acc] : (m : ℕ) → Att Ω m → Option (ℕ × Ω)
  | 0, _ => none
  | m + 1, x => if acc x.1 then some (0, x.1) else (firstAcc acc m x.2).map fun p => (p.1 + 1, p.2)

/-- **The law of the first accepted attempt.** For `k < m`, the first accepted attempt is the
`k`-th one (counting from `0`) and equals `a` with probability `q^k μ(a) [acc a]`,
`q = P(¬ acc)`. -/
theorem P_firstAcc (μ : FinLaw Ω) (acc : Ω → Prop) [DecidablePred acc] :
    ∀ (m k : ℕ) (a : Ω), (attLaw μ m).P {x | firstAcc acc m x = some (k, a)} =
      if k < m ∧ acc a then μ.P {ω | ¬ acc ω} ^ k * μ.w a else 0
  | 0, k, a => by
    have : {x : Att Ω 0 | firstAcc acc 0 x = some (k, a)} = ∅ := by
      ext x; simp [firstAcc]
    rw [this, P_empty, if_neg (fun h => absurd h.1 (Nat.not_lt_zero k))]
  | m + 1, k, a => by
    classical
    have e : (attLaw μ (m + 1)).P {x | firstAcc acc (m + 1) x = some (k, a)} =
        (FinLaw.bind μ (fun _ => attLaw μ m)).P
          {x : Ω × Att Ω m | firstAcc acc (m + 1) x = some (k, a)} := rfl
    rw [e, FinLaw.P_bind]
    have hin : ∀ b : Ω, (attLaw μ m).P
        {y | (b, y) ∈ {x : Ω × Att Ω m | firstAcc acc (m + 1) x = some (k, a)}} =
        (if acc b then (if k = 0 ∧ b = a then 1 else 0) else
          (if k = 0 then 0 else (attLaw μ m).P {y | firstAcc acc m y = some (k - 1, a)})) := by
      intro b
      by_cases hb : acc b
      · rw [if_pos hb]
        by_cases hk : k = 0 ∧ b = a
        · rw [if_pos hk]
          obtain ⟨rfl, rfl⟩ := hk
          have : {y : Att Ω m | (b, y) ∈ {x : Ω × Att Ω m |
              firstAcc acc (m + 1) x = some (0, b)}} = Set.univ := by
            ext y; simp [firstAcc, hb]
          rw [this, FinLaw.P_univ]
        · rw [if_neg hk]
          have : {y : Att Ω m | (b, y) ∈ {x : Ω × Att Ω m |
              firstAcc acc (m + 1) x = some (k, a)}} = ∅ := by
            ext y
            simp only [firstAcc, hb, if_true, Set.mem_setOf_eq, Option.some.injEq, Prod.mk.injEq,
              Set.mem_empty_iff_false, iff_false]
            rintro ⟨h1, h2⟩
            exact hk ⟨h1.symm, h2⟩
          rw [this, P_empty]
      · rw [if_neg hb]
        by_cases hk : k = 0
        · rw [if_pos hk]
          have : {y : Att Ω m | (b, y) ∈ {x : Ω × Att Ω m |
              firstAcc acc (m + 1) x = some (k, a)}} = ∅ := by
            ext y
            simp only [firstAcc, hb, if_false, Set.mem_setOf_eq, Set.mem_empty_iff_false,
              iff_false, Option.map_eq_some_iff, not_exists, not_and]
            intro p _ hp
            rw [Prod.mk.injEq] at hp
            omega
          rw [this, P_empty]
        · rw [if_neg hk]
          congr 1
          ext y
          simp only [firstAcc, hb, if_false, Set.mem_setOf_eq, Option.map_eq_some_iff]
          constructor
          · rintro ⟨p, hp, he⟩
            rw [Prod.mk.injEq] at he
            have : p = (k - 1, a) := Prod.ext (by omega) he.2
            rw [← this]; exact hp
          · intro h
            exact ⟨(k - 1, a), h, Prod.ext (by simp; omega) rfl⟩
    rw [funext hin]
    unfold FinLaw.E
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · -- the first attempt
      simp only [true_and, if_true, pow_zero, one_mul, Nat.zero_lt_succ]
      rw [Finset.sum_eq_single a]
      · by_cases ha : acc a <;> simp [ha]
      · intro b _ hba
        by_cases hb : acc b <;> simp [hb, hba]
      · simp
    · -- a later attempt
      have hk0 : k ≠ 0 := by omega
      have ih := P_firstAcc μ acc m (k - 1) a
      simp only [hk0, false_and, if_false]
      have e2 : ∀ b, μ.w b * (if acc b then (0 : ℝ) else
          (attLaw μ m).P {y | firstAcc acc m y = some (k - 1, a)}) =
          (if acc b then 0 else μ.w b) * (attLaw μ m).P {y | firstAcc acc m y = some (k - 1, a)} := by
        intro b; by_cases hb : acc b <;> simp [hb]
      rw [Finset.sum_congr rfl fun b _ => e2 b, ← Finset.sum_mul, ih]
      have hq : ∑ b, (if acc b then (0 : ℝ) else μ.w b) = μ.P {ω | ¬ acc ω} := by
        rw [FinLaw.P_eq_sum]
        refine Finset.sum_congr rfl fun b _ => ?_
        by_cases hb : acc b <;> simp [hb]
      rw [hq]
      by_cases hc : k - 1 < m ∧ acc a
      · rw [if_pos hc, if_pos ⟨by omega, hc.2⟩]
        rw [show k = (k - 1) + 1 by omega, pow_succ]
        simp only [Nat.add_sub_cancel]
        ring
      · rw [if_neg hc, if_neg (fun h => hc ⟨by omega, h.2⟩), mul_zero]

/-- **The accepted value has the accepted-proposal law** on a pass, for `p > 0`: among `m`
attempts, for `k < m`, the first accepted one is the `(k+1)`-th and equals `a` with probability
`P(firstAcc = (k, a)) = (q^k p) · condLaw(a)`; hence, conditional on a pass among them
(`m ≥ 1`), the accepted value has the law `condLaw`, independently of the number of rejected
attempts. -/
theorem P_firstAcc_cond (μ : FinLaw Ω) (acc : Ω → Prop) [DecidablePred acc]
    (h : 0 < μ.P {ω | acc ω}) {m k : ℕ} (hk : k < m) (a : Ω) :
    (attLaw μ m).P {x | firstAcc acc m x = some (k, a)} =
      (μ.P {ω | ¬ acc ω} ^ k * μ.P {ω | acc ω}) * (FinLaw.condLaw μ acc).w a := by
  rw [P_firstAcc, FinLaw.condLaw_w μ acc h]
  by_cases ha : acc a
  · rw [if_pos ⟨hk, ha⟩, if_pos ha]
    field_simp
  · rw [if_neg (fun h' => ha h'.2), if_neg ha]
    simp

/-- **No attempt is accepted** with probability exactly `q^m`. -/
theorem P_firstAcc_none (μ : FinLaw Ω) (acc : Ω → Prop) [DecidablePred acc] :
    ∀ m : ℕ, (attLaw μ m).P {x | firstAcc acc m x = none} = μ.P {ω | ¬ acc ω} ^ m
  | 0 => by
    have : {x : Att Ω 0 | firstAcc acc 0 x = none} = Set.univ := by
      ext x; simp [firstAcc]
    rw [this, FinLaw.P_univ, pow_zero]
  | m + 1 => by
    classical
    have e : (attLaw μ (m + 1)).P {x | firstAcc acc (m + 1) x = none} =
        (FinLaw.bind μ (fun _ => attLaw μ m)).P
          {x : Ω × Att Ω m | firstAcc acc (m + 1) x = none} := rfl
    rw [e, FinLaw.P_bind]
    have hin : ∀ b : Ω, (attLaw μ m).P
        {y | (b, y) ∈ {x : Ω × Att Ω m | firstAcc acc (m + 1) x = none}} =
        (if acc b then 0 else 1) * (attLaw μ m).P {y | firstAcc acc m y = none} := by
      intro b
      by_cases hb : acc b
      · have : {y : Att Ω m | (b, y) ∈ {x : Ω × Att Ω m | firstAcc acc (m + 1) x = none}} = ∅ := by
          ext y; simp [firstAcc, hb]
        rw [this, P_empty, if_pos hb, zero_mul]
      · have : {y : Att Ω m | (b, y) ∈ {x : Ω × Att Ω m | firstAcc acc (m + 1) x = none}} =
            {y | firstAcc acc m y = none} := by
          ext y; simp [firstAcc, hb]
        rw [this, if_neg hb, one_mul]
    rw [funext hin]
    have e3 : μ.E (fun b => (if acc b then (0 : ℝ) else 1) *
        (attLaw μ m).P {y | firstAcc acc m y = none}) =
        (attLaw μ m).P {y | firstAcc acc m y = none} * μ.E (fun b => if acc b then (0 : ℝ) else 1) := by
      rw [← FinLaw.E_const_mul]
      congr 1
      funext b
      ring
    rw [e3, E_reject, P_firstAcc_none μ acc m, pow_succ]

/-- The expected cost of at most `m` attempts satisfies `e_{m+1} = E cost + q e_m`. -/
lemma E_retryCost_succ (μ : FinLaw Ω) (cost : Ω → ℝ) (acc : Ω → Prop) [DecidablePred acc]
    (m : ℕ) :
    (attLaw μ (m + 1)).E (retryCost cost acc (m + 1)) =
      μ.E cost + μ.P {ω | ¬ acc ω} * (attLaw μ m).E (retryCost cost acc m) := by
  have e : (attLaw μ (m + 1)).E (retryCost cost acc (m + 1)) =
      (FinLaw.bind μ (fun _ => attLaw μ m)).E
        (fun x => cost x.1 + if acc x.1 then 0 else retryCost cost acc m x.2) := rfl
  rw [e, FinLaw.E_bind]
  have hin : ∀ a : Ω, (attLaw μ m).E
      (fun b => cost (a, b).1 + if acc (a, b).1 then 0 else retryCost cost acc m (a, b).2) =
      cost a + (if acc a then (0 : ℝ) else 1) * (attLaw μ m).E (retryCost cost acc m) := by
    intro a
    by_cases h : acc a
    · simp only [h, if_true, add_zero, zero_mul]
      rw [FinLaw.E_const]
    · simp only [h, if_false, one_mul]
      rw [FinLaw.E_add', FinLaw.E_const]
  rw [funext hin, FinLaw.E_add']
  have e3 : μ.E (fun a => (if acc a then (0 : ℝ) else 1) *
      (attLaw μ m).E (retryCost cost acc m)) =
      (attLaw μ m).E (retryCost cost acc m) * μ.E (fun a => if acc a then (0 : ℝ) else 1) := by
    rw [← FinLaw.E_const_mul]
    congr 1
    funext a
    ring
  rw [e3, E_reject]
  ring

/-- **The expected number of attempts is at most `1/p`**, `p = P(acc) > 0`: the number of attempts
of the loop stopped at the first accepted one, among at most `m`. -/
theorem E_attempts_le (μ : FinLaw Ω) (acc : Ω → Prop) [DecidablePred acc]
    (h : 0 < μ.P {ω | acc ω}) :
    ∀ m : ℕ, (attLaw μ m).E (retryCost (fun _ => 1) acc m) ≤ 1 / μ.P {ω | acc ω}
  | 0 => by
    have : retryCost (fun _ : Ω => (1 : ℝ)) acc 0 = fun _ => 0 := by funext x; rfl
    rw [this, FinLaw.E_const]
    positivity
  | m + 1 => by
    rw [E_retryCost_succ, FinLaw.E_const, FinLaw.P_compl_eq]
    have ih := E_attempts_le μ acc h m
    have hp1 : μ.P {ω | acc ω} ≤ 1 := FinLaw.P_le_one _ _
    have hq : 0 ≤ 1 - μ.P {ω | acc ω} := by linarith
    calc 1 + (1 - μ.P {ω | acc ω}) * (attLaw μ m).E (retryCost (fun _ => 1) acc m)
        ≤ 1 + (1 - μ.P {ω | acc ω}) * (1 / μ.P {ω | acc ω}) := by gcongr
      _ = 1 / μ.P {ω | acc ω} := by field_simp; ring

/-- **The exact expected number of attempts**, `p = P(acc) > 0`: among at most `m` attempts,
stopped earlier at the first accepted one, it is `(1 − (1 − p)^m)/p = ∑_{i < m} (1 − p)^i`, the
mean of `min(D, m)` for the draw number `D` of the first accepted attempt. -/
theorem E_attempts_eq (μ : FinLaw Ω) (acc : Ω → Prop) [DecidablePred acc]
    (h : 0 < μ.P {ω | acc ω}) (m : ℕ) :
    (attLaw μ m).E (retryCost (fun _ => 1) acc m) =
      (1 - (1 - μ.P {ω | acc ω}) ^ m) / μ.P {ω | acc ω} := by
  induction m with
  | zero =>
    have : retryCost (fun _ : Ω => (1 : ℝ)) acc 0 = fun _ => 0 := by funext x; rfl
    rw [this, FinLaw.E_const]
    simp
  | succ m ih =>
    rw [E_retryCost_succ, FinLaw.E_const, FinLaw.P_compl_eq, ih]
    field_simp
    ring

/-- **The capped means tend to `1/p`**, `p = P(acc) > 0`: the expected number of attempts among
at most `m`, stopped earlier at the first accepted one, tends to `1/p` as the cap `m` grows; `1/p`
is the mean of the draw number (`hasSum_draws`). -/
theorem tendsto_E_attempts (μ : FinLaw Ω) (acc : Ω → Prop) [DecidablePred acc]
    (h : 0 < μ.P {ω | acc ω}) :
    Filter.Tendsto (fun m : ℕ => (attLaw μ m).E (retryCost (fun _ => 1) acc m)) Filter.atTop
      (nhds (1 / μ.P {ω | acc ω})) := by
  rw [funext (E_attempts_eq μ acc h)]
  have hp1 : μ.P {ω | acc ω} ≤ 1 := FinLaw.P_le_one _ _
  have h0 : Filter.Tendsto (fun m : ℕ => (1 - μ.P {ω | acc ω}) ^ m) Filter.atTop (nhds 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by linarith) (by linarith)
  simpa using (h0.const_sub 1).div_const (μ.P {ω | acc ω})

/-- **The mean of the draw number is `1/p`**, `p = P(acc) > 0`. Let `D` be the draw number of the
first accepted attempt (`D = j + 1` when `firstAcc` returns the index `j`). The event `D = j + 1`
depends on the first `j + 1` attempts only; among `j + 1` attempts its probability is
`∑_a P(firstAcc = (j, a)) = (1 − p)^j p` (`P_firstAcc_cond`, the same among any number of attempts
above `j`). The series `∑_{j ≥ 0} (j + 1) · P(D = j + 1)`, the mean of `D`, has the sum `1/p`. -/
theorem hasSum_draws (μ : FinLaw Ω) (acc : Ω → Prop) [DecidablePred acc]
    (h : 0 < μ.P {ω | acc ω}) :
    HasSum (fun j : ℕ => ((j : ℝ) + 1) *
      ∑ a, (attLaw μ (j + 1)).P {x | firstAcc acc (j + 1) x = some (j, a)})
      (1 / μ.P {ω | acc ω}) := by
  have key : ∀ j : ℕ, ∑ a, (attLaw μ (j + 1)).P {x | firstAcc acc (j + 1) x = some (j, a)} =
      (1 - μ.P {ω | acc ω}) ^ j * μ.P {ω | acc ω} := by
    intro j
    simp_rw [P_firstAcc_cond μ acc h (Nat.lt_succ_self j), ← Finset.mul_sum,
      (FinLaw.condLaw μ acc).sum_one, mul_one, FinLaw.P_compl_eq]
  simp_rw [key]
  set p := μ.P {ω | acc ω} with hp
  have hp1 : p ≤ 1 := FinLaw.P_le_one _ _
  have hq0 : (0 : ℝ) ≤ 1 - p := by linarith
  have hq1 : 1 - p < 1 := by linarith
  have hn : ‖1 - p‖ < 1 := by rw [Real.norm_eq_abs, abs_lt]; constructor <;> linarith
  have h1 := (hasSum_coe_mul_geometric_of_norm_lt_one hn).mul_right p
  have h2 := (hasSum_geometric_of_lt_one hq0 hq1).mul_right p
  have h3 := h1.add h2
  have hval : (1 - p) / (1 - (1 - p)) ^ 2 * p + (1 - (1 - p))⁻¹ * p = 1 / p := by
    have e : 1 - (1 - p) = p := by ring
    have : p ≠ 0 := h.ne'
    rw [e]
    field_simp
    ring
  rw [hval] at h3
  have hf : (fun j : ℕ => ((j : ℝ) + 1) * ((1 - p) ^ j * p)) =
      fun b : ℕ => (b : ℝ) * (1 - p) ^ b * p + (1 - p) ^ b * p := by
    funext j
    ring
  rw [hf]
  exact h3

end First

end Graded
