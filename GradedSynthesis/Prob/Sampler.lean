import GradedSynthesis.Prob.RandMat

/-!
# The pilot sampler: a centred correction from discarded trials

The construction with a cubic amplification step (docs/CUBIC_CONSTRUCTION.md) needs, at a node, a
random correction `S` of the prescribed target whose mean cancels the mean of the node's local
nonlinear remainder. The remainder of a trial can be computed from the trial itself, so its mean
need not be known: the sampler runs trials one after the other and stops by a capped fair-coin rule.

* A **trial** at correction `S` draws a sample `ω ∼ kern S` and has (clipped) remainder
  `rem S ω`.
* Trial `0` has correction `0`. After trial `t` a fair coin is tossed: heads keeps the trial;
  tails discards it (it becomes a *pilot*) and the next trial has correction
  `-(gr H t) • rem S_t ω_t`, where `gr H t = 2`, except that the correction entering the last
  allowed trial `H` has multiplier `1`. Trial `H`, if reached, is kept without a coin.
* The kept trial has index `K ≤ H` with weights `gw H K = 2^{-(K+1)}` (`K < H`), `2^{-H}`
  (`K = H`); the multipliers are the ratios `gw H t / gw H (t+1)` (`gw_step`).

`Chain Tr t` is the type of histories of `t` pilots, `Pil Tr H` the pilot data `⟨K, history⟩` of a
kept trial, `shiftSeq` the correction after a history, `chainLaw` and `pilLaw` the laws.

**Cancellation** (`EM_vterm`): the *virtual birth*
`S_K + [K < H] · rem S_K ω` of the kept trial has mean exactly zero. The proof is the telescoping
`∑_{K<H} (a_K - a_{K+1}) + a_H = a_0 = 0` for `a_K = gw H K • 𝔼 S_K`: by the definition of the next
correction, `gw H K • 𝔼 rem S_K ω_K = - a_{K+1}`. No expectation is ever computed by the sampler,
and the law is finitely supported.

**Counts**: the kept index is `H` with probability `2^{-H}` (`P_pil_last`); the expected number of
trials is `2 - 2^{-H}` (`sum_gw_trials`), and the expected and worst-case costs of a node are
bounded in `E_nodeCost_le`, `nodeCost_le`.

**Retries** (`retry_cost_le`, `retry_fail`): independent attempts with success probability `≥ 1/2`
cost at most twice one attempt in expectation, and `m` attempts all fail with probability at most
`2^{-m}`.
-/

open Matrix
open scoped BigOperators

namespace Graded

/-! ### Pilot histories -/

/-- Histories of `t` discarded trials with samples in `Tr` (the latest trial is outermost). -/
abbrev Chain (Tr : Type) : ℕ → Type
  | 0 => Unit
  | t + 1 => Chain Tr t × Tr

/-- `Fintype` instance for histories (by recursion on the length). -/
@[reducible] def Chain.instFintype (Tr : Type) [Fintype Tr] : (t : ℕ) → Fintype (Chain Tr t)
  | 0 => inferInstanceAs (Fintype Unit)
  | t + 1 =>
    letI := Chain.instFintype Tr t
    inferInstanceAs (Fintype (Chain Tr t × Tr))

instance (Tr : Type) [Fintype Tr] (t : ℕ) : Fintype (Chain Tr t) := Chain.instFintype Tr t

/-- The pilot data of a kept trial: its index `K ≤ H` and the `K` pilots before it. -/
abbrev Pil (Tr : Type) (H : ℕ) := Σ K : Fin (H + 1), Chain Tr K

/-! ### The stopping weights -/

/-- Weights of the capped fair-coin rule: `2^{-(K+1)}` for `K < H` and `2^{-H}` for `K = H`. -/
noncomputable def gw (H K : ℕ) : ℝ := if K < H then (1 / 2) ^ (K + 1) else (1 / 2) ^ H

/-- Multiplier of the correction entering trial `t + 1`: the ratio `gw H t / gw H (t + 1)`. -/
noncomputable def gr (H t : ℕ) : ℝ := if t + 1 < H then 2 else 1

lemma gw_nonneg (H K : ℕ) : 0 ≤ gw H K := by
  unfold gw; split_ifs <;> positivity

lemma gr_pos (H t : ℕ) : 0 < gr H t := by
  unfold gr; split_ifs <;> norm_num

lemma gr_le_two (H t : ℕ) : gr H t ≤ 2 := by
  unfold gr; split_ifs <;> norm_num

lemma gw_step {H t : ℕ} (ht : t < H) : gw H t = gr H t * gw H (t + 1) := by
  unfold gw gr
  rw [if_pos ht]
  by_cases h : t + 1 < H
  · rw [if_pos h, if_pos h]; ring
  · have e : t + 1 = H := by omega
    rw [if_neg h, if_neg h, one_mul, e]

lemma gw_last (H : ℕ) : gw H H = (1 / 2) ^ H := by
  unfold gw; rw [if_neg (lt_irrefl H)]

lemma gw_of_lt {H K : ℕ} (h : K < H) : gw H K = (1 / 2) ^ (K + 1) := by
  unfold gw; rw [if_pos h]

lemma geom_half (H : ℕ) : ∑ K ∈ Finset.range H, (1 / 2 : ℝ) ^ (K + 1) = 1 - (1 / 2) ^ H := by
  induction H with
  | zero => simp
  | succ H ih => rw [Finset.sum_range_succ, ih]; ring

lemma sum_range_gw (H : ℕ) : ∑ K ∈ Finset.range (H + 1), gw H K = 1 := by
  rw [Finset.sum_range_succ, gw_last]
  have h : ∑ K ∈ Finset.range H, gw H K = ∑ K ∈ Finset.range H, (1 / 2 : ℝ) ^ (K + 1) :=
    Finset.sum_congr rfl fun K hK => gw_of_lt (Finset.mem_range.1 hK)
  rw [h, geom_half]; ring

lemma sum_gw (H : ℕ) : ∑ K : Fin (H + 1), gw H K = 1 := by
  rw [Fin.sum_univ_eq_sum_range (fun K => gw H K) (H + 1)]
  exact sum_range_gw H

lemma geom_half_trials (H : ℕ) :
    ∑ K ∈ Finset.range H, (1 / 2 : ℝ) ^ (K + 1) * ((K : ℝ) + 1) = 2 - (1 / 2) ^ H * (H + 2) := by
  induction H with
  | zero => simp
  | succ H ih => rw [Finset.sum_range_succ, ih]; push_cast; ring

/-- **The expected number of trials** is `2 - 2^{-H}`. -/
lemma sum_gw_trials (H : ℕ) :
    ∑ K : Fin (H + 1), gw H K * (((K : ℕ) : ℝ) + 1) = 2 - (1 / 2) ^ H := by
  rw [Fin.sum_univ_eq_sum_range (fun K => gw H K * ((K : ℝ) + 1)) (H + 1),
    Finset.sum_range_succ, gw_last]
  have h : ∑ K ∈ Finset.range H, gw H K * ((K : ℝ) + 1) =
      ∑ K ∈ Finset.range H, (1 / 2 : ℝ) ^ (K + 1) * ((K : ℝ) + 1) :=
    Finset.sum_congr rfl fun K hK => by rw [gw_of_lt (Finset.mem_range.1 hK)]
  rw [h, geom_half_trials]; ring

/-- The expected number of trials, `2 - 2^{-H}` (`1` when no pilot is allowed). -/
noncomputable def trials (H : ℕ) : ℝ := 2 - (1 / 2) ^ H

lemma trials_le_two (H : ℕ) : trials H ≤ 2 := by
  unfold trials; have : (0 : ℝ) ≤ (1 / 2) ^ H := by positivity
  linarith

lemma one_le_trials (H : ℕ) : 1 ≤ trials H := by
  unfold trials
  have : (1 / 2 : ℝ) ^ H ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  linarith

@[simp] lemma trials_zero : trials 0 = 1 := by unfold trials; norm_num

/-- The law of the index of the kept trial. -/
noncomputable def geoLaw (H : ℕ) : FinLaw (Fin (H + 1)) where
  w K := gw H K
  nonneg K := gw_nonneg H K
  sum_one := sum_gw H

/-- Telescoping. -/
lemma sum_tele {G : Type*} [AddCommGroup G] (a : ℕ → G) (H : ℕ) :
    ∑ K ∈ Finset.range H, (a K - a (K + 1)) + a H = a 0 := by
  induction H with
  | zero => simp
  | succ H ih =>
    rw [Finset.sum_range_succ]
    have e : ∑ K ∈ Finset.range H, (a K - a (K + 1)) + (a H - a (H + 1)) + a (H + 1) =
        ∑ K ∈ Finset.range H, (a K - a (K + 1)) + a H := by abel
    rw [e, ih]

/-! ### Corrections and laws along a history -/

section Chain

variable {Tr : Type} [Fintype Tr] {m n : Type*}

/-- The correction after a history: `S_0 = 0` and `S_{t+1} = -(gr H t) • rem S_t ω_t`. -/
noncomputable def shiftSeq (rem : Matrix m n ℂ → Tr → Matrix m n ℂ) (H : ℕ) :
    (t : ℕ) → Chain Tr t → Matrix m n ℂ
  | 0, _ => 0
  | t + 1, π => -(((gr H t : ℝ) : ℂ) • rem (shiftSeq rem H t π.1) π.2)

/-- The law of histories: each pilot is drawn from the kernel at the current correction. -/
noncomputable def chainLaw (kern : Matrix m n ℂ → FinLaw Tr)
    (rem : Matrix m n ℂ → Tr → Matrix m n ℂ) (H : ℕ) : (t : ℕ) → FinLaw (Chain Tr t)
  | 0 => FinLaw.dirac ()
  | t + 1 => FinLaw.bind (chainLaw kern rem H t) (fun π => kern (shiftSeq rem H t π))

/-- **The law of the pilot data** of the kept trial. -/
noncomputable def pilLaw (kern : Matrix m n ℂ → FinLaw Tr)
    (rem : Matrix m n ℂ → Tr → Matrix m n ℂ) (H : ℕ) : FinLaw (Pil Tr H) where
  w κ := gw H κ.1 * (chainLaw kern rem H κ.1).w κ.2
  nonneg κ := mul_nonneg (gw_nonneg _ _) (FinLaw.nonneg _ _)
  sum_one := by
    rw [Fintype.sum_sigma]
    have h : ∀ K : Fin (H + 1),
        ∑ π : Chain Tr K, gw H K * (chainLaw kern rem H K).w π = gw H K := by
      intro K
      rw [← Finset.mul_sum, (chainLaw kern rem H K).sum_one, mul_one]
    rw [Finset.sum_congr rfl fun K _ => h K]
    exact sum_gw H

variable (kern : Matrix m n ℂ → FinLaw Tr) (rem : Matrix m n ℂ → Tr → Matrix m n ℂ) (H : ℕ)

lemma pilLaw_mk (K : Fin (H + 1)) (π : Chain Tr K) :
    (pilLaw kern rem H).w ⟨K, π⟩ = gw H K * (chainLaw kern rem H K).w π := rfl

/-- Expectations under the pilot law: a sum over the index of the kept trial. -/
lemma E_pilLaw (f : Pil Tr H → ℝ) :
    (pilLaw kern rem H).E f =
      ∑ K : Fin (H + 1), gw H K * (chainLaw kern rem H K).E (fun π => f ⟨K, π⟩) := by
  unfold FinLaw.E
  rw [Fintype.sum_sigma]
  refine Finset.sum_congr rfl fun K _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun π _ => ?_
  rw [pilLaw_mk]; ring

lemma EM_pilLaw {p q : Type*} (f : Pil Tr H → Matrix p q ℂ) :
    (pilLaw kern rem H).EM f =
      ∑ K : Fin (H + 1), ((gw H K : ℝ) : ℂ) • (chainLaw kern rem H K).EM (fun π => f ⟨K, π⟩) := by
  unfold FinLaw.EM
  rw [Fintype.sum_sigma]
  refine Finset.sum_congr rfl fun K _ => ?_
  rw [Finset.smul_sum]
  refine Finset.sum_congr rfl fun π _ => ?_
  rw [pilLaw_mk, Complex.ofReal_mul, mul_smul]

/-- A function of the index alone has the law `geoLaw`. -/
lemma E_pilLaw_index (g : ℕ → ℝ) :
    (pilLaw kern rem H).E (fun κ => g κ.1) = ∑ K : Fin (H + 1), gw H K * g K := by
  rw [E_pilLaw]
  refine Finset.sum_congr rfl fun K _ => ?_
  show gw H K * (chainLaw kern rem H K).E (fun _ => g K) = _
  rw [FinLaw.E_const]

/-- **The kept trial is the last allowed one with probability `2^{-H}`.** -/
lemma P_pil_last : (pilLaw kern rem H).P {κ | ¬ ((κ.1 : ℕ) < H)} = (1 / 2) ^ H := by
  classical
  rw [FinLaw.P_eq_E]
  have e : (fun κ : Pil Tr H => if κ ∈ {κ : Pil Tr H | ¬ ((κ.1 : ℕ) < H)} then (1 : ℝ) else 0) =
      fun κ => (fun K : ℕ => if K < H then (0 : ℝ) else 1) κ.1 := by
    funext κ
    by_cases h : (κ.1 : ℕ) < H <;> simp [h]
  rw [e, E_pilLaw_index kern rem H (fun K : ℕ => if K < H then (0 : ℝ) else 1),
    Fin.sum_univ_eq_sum_range (fun K => gw H K * (if K < H then (0 : ℝ) else 1)) (H + 1),
    Finset.sum_range_succ, gw_last, if_neg (lt_irrefl H), mul_one]
  have h0 : ∑ K ∈ Finset.range H, gw H K * (if K < H then (0 : ℝ) else 1) = 0 :=
    Finset.sum_eq_zero fun K hK => by rw [if_pos (Finset.mem_range.1 hK), mul_zero]
  rw [h0, zero_add]

/-! ### The cancellation -/

/-- The mean correction after `t` pilots. -/
noncomputable def meanShift (t : ℕ) : Matrix m n ℂ :=
  (chainLaw kern rem H t).EM (shiftSeq rem H t)

lemma meanShift_zero : meanShift kern rem H 0 = 0 := by
  unfold meanShift
  have : shiftSeq rem H 0 = fun _ : Chain Tr 0 => (0 : Matrix m n ℂ) := by
    funext π; rfl
  rw [this, FinLaw.EM_const]

/-- The mean remainder of trial `t` is minus the mean of the next correction, up to the
multiplier. -/
lemma meanShift_succ (t : ℕ) :
    meanShift kern rem H (t + 1) = -(((gr H t : ℝ) : ℂ) •
      (chainLaw kern rem H t).EM (fun π =>
        (kern (shiftSeq rem H t π)).EM (fun ω => rem (shiftSeq rem H t π) ω))) := by
  unfold meanShift
  have e : (chainLaw kern rem H (t + 1)).EM (shiftSeq rem H (t + 1)) =
      (FinLaw.bind (chainLaw kern rem H t) (fun π => kern (shiftSeq rem H t π))).EM
        (fun x => -(((gr H t : ℝ) : ℂ) • rem (shiftSeq rem H t x.1) x.2)) := rfl
  rw [e, FinLaw.EM_bind]
  have h1 : ∀ π : Chain Tr t, (kern (shiftSeq rem H t π)).EM
      (fun ω => -(((gr H t : ℝ) : ℂ) • rem (shiftSeq rem H t π) ω)) =
      (-((gr H t : ℝ) : ℂ)) • (kern (shiftSeq rem H t π)).EM
        (fun ω => rem (shiftSeq rem H t π) ω) := by
    intro π
    rw [← FinLaw.EM_smul]
    congr 1
    funext ω
    rw [neg_smul]
  simp only [h1]
  rw [FinLaw.EM_smul, neg_smul]

/-- **The virtual birth** of the kept trial `x = (⟨K, history⟩, ω)`: its correction, plus its
remainder unless it is the last allowed trial. -/
noncomputable def vterm (x : Pil Tr H × Tr) : Matrix m n ℂ :=
  shiftSeq rem H x.1.1 x.1.2 +
    if (x.1.1 : ℕ) < H then rem (shiftSeq rem H x.1.1 x.1.2) x.2 else 0

/-- **Cancellation at one node.** Under the sampler's law (pilot data, then a fresh trial at the
resulting correction), the virtual birth has mean exactly zero. -/
theorem EM_vterm :
    (FinLaw.bind (pilLaw kern rem H) (fun κ => kern (shiftSeq rem H κ.1 κ.2))).EM
      (vterm rem H) = 0 := by
  rw [FinLaw.EM_bind, EM_pilLaw]
  -- the inner expectations
  have hin : ∀ (K : Fin (H + 1)) (π : Chain Tr K),
      (kern (shiftSeq rem H K π)).EM (fun ω => vterm rem H (⟨K, π⟩, ω)) =
      shiftSeq rem H K π + if (K : ℕ) < H then
        (kern (shiftSeq rem H K π)).EM (fun ω => rem (shiftSeq rem H K π) ω) else 0 := by
    intro K π
    unfold vterm
    by_cases h : (K : ℕ) < H
    · simp only [h, if_true]
      have e0 : (kern (shiftSeq rem H K π)).EM
          (fun ω => shiftSeq rem H K π + rem (shiftSeq rem H K π) ω) =
          (kern (shiftSeq rem H K π)).EM (fun _ => shiftSeq rem H K π) +
            (kern (shiftSeq rem H K π)).EM (fun ω => rem (shiftSeq rem H K π) ω) :=
        FinLaw.EM_add _ _ _
      rw [e0, FinLaw.EM_const]
    · simp only [h, if_false, add_zero]
      rw [FinLaw.EM_const]
  simp only [hin]
  -- each term in terms of `a K = gw H K • meanShift K`
  set a : ℕ → Matrix m n ℂ := fun K => ((gw H K : ℝ) : ℂ) • meanShift kern rem H K with ha
  have hterm : ∀ K : ℕ, ((gw H K : ℝ) : ℂ) • (chainLaw kern rem H K).EM (fun π =>
      shiftSeq rem H K π + if K < H then
        (kern (shiftSeq rem H K π)).EM (fun ω => rem (shiftSeq rem H K π) ω) else 0) =
      if K < H then a K - a (K + 1) else a K := by
    intro K
    by_cases h : K < H
    · simp only [h, if_true]
      have e1 := FinLaw.EM_add (chainLaw kern rem H K) (shiftSeq rem H K)
        (fun π => (kern (shiftSeq rem H K π)).EM (fun ω => rem (shiftSeq rem H K π) ω))
      have e1' : (chainLaw kern rem H K).EM (fun π => shiftSeq rem H K π +
          (kern (shiftSeq rem H K π)).EM (fun ω => rem (shiftSeq rem H K π) ω)) =
          meanShift kern rem H K + (chainLaw kern rem H K).EM (fun π =>
            (kern (shiftSeq rem H K π)).EM (fun ω => rem (shiftSeq rem H K π) ω)) := e1
      rw [e1', smul_add, ha]
      simp only
      rw [meanShift_succ kern rem H K, smul_neg, sub_neg_eq_add, smul_smul, ← Complex.ofReal_mul,
        mul_comm (gw H (K + 1)) (gr H K), ← gw_step h]
    · simp only [h, if_false, add_zero]
      rfl
  rw [Fin.sum_univ_eq_sum_range (fun K => ((gw H K : ℝ) : ℂ) •
      (chainLaw kern rem H K).EM (fun π => shiftSeq rem H K π + if K < H then
        (kern (shiftSeq rem H K π)).EM (fun ω => rem (shiftSeq rem H K π) ω) else 0)) (H + 1)]
  simp only [hterm]
  rw [Finset.sum_range_succ, if_neg (lt_irrefl H)]
  have h2 : ∑ K ∈ Finset.range H, (if K < H then a K - a (K + 1) else a K) =
      ∑ K ∈ Finset.range H, (a K - a (K + 1)) :=
    Finset.sum_congr rfl fun K hK => by rw [if_pos (Finset.mem_range.1 hK)]
  rw [h2, sum_tele a H, ha]
  simp only
  rw [meanShift_zero, smul_zero]

end Chain

/-! ### Bounds on the corrections -/

section Bounds

open scoped Matrix.Norms.L2Operator

variable {Tr : Type} [Fintype Tr] {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]

omit [Fintype Tr] in
/-- If every remainder has norm at most `r`, every correction has norm at most `2r`. -/
lemma norm_shiftSeq_le (rem : Matrix m n ℂ → Tr → Matrix m n ℂ) (H : ℕ) {r : ℝ} (hr : 0 ≤ r)
    (hrem : ∀ S ω, ‖rem S ω‖ ≤ r) : ∀ (t : ℕ) (π : Chain Tr t), ‖shiftSeq rem H t π‖ ≤ 2 * r
  | 0, _ => by
    rw [show shiftSeq rem H 0 _ = (0 : Matrix m n ℂ) from rfl, norm_zero]; positivity
  | t + 1, π => by
    have e : shiftSeq rem H (t + 1) π =
        -(((gr H t : ℝ) : ℂ) • rem (shiftSeq rem H t π.1) π.2) := rfl
    rw [e, norm_neg, norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (gr_pos H t)]
    calc gr H t * ‖rem (shiftSeq rem H t π.1) π.2‖ ≤ 2 * r :=
      mul_le_mul (gr_le_two H t) (hrem _ _) (norm_nonneg _) (by norm_num)

omit [Fintype Tr] in
/-- The virtual birth has norm at most `3r`. -/
lemma norm_vterm_le (rem : Matrix m n ℂ → Tr → Matrix m n ℂ) (H : ℕ) {r : ℝ} (hr : 0 ≤ r)
    (hrem : ∀ S ω, ‖rem S ω‖ ≤ r) (x : Pil Tr H × Tr) : ‖vterm rem H x‖ ≤ 3 * r := by
  unfold vterm
  have h1 := norm_shiftSeq_le rem H hr hrem x.1.1 x.1.2
  have h2 : ‖(if (x.1.1 : ℕ) < H then rem (shiftSeq rem H x.1.1 x.1.2) x.2 else 0)‖ ≤ r := by
    split_ifs
    · exact hrem _ _
    · rw [norm_zero]; exact hr
  calc _ ≤ ‖shiftSeq rem H x.1.1 x.1.2‖ +
        ‖(if (x.1.1 : ℕ) < H then rem (shiftSeq rem H x.1.1 x.1.2) x.2 else 0)‖ := norm_add_le _ _
    _ ≤ 3 * r := by linarith

/-- Clipping at radius `r`: the matrix itself if its norm is at most `r`, and zero otherwise. -/
noncomputable def clip (r : ℝ) (R : Matrix m n ℂ) : Matrix m n ℂ := by
  classical exact if ‖R‖ ≤ r then R else 0

lemma norm_clip_le {r : ℝ} (hr : 0 ≤ r) (R : Matrix m n ℂ) : ‖clip r R‖ ≤ r := by
  unfold clip
  split_ifs with h
  · exact h
  · rw [norm_zero]; exact hr

lemma clip_of_le {r : ℝ} {R : Matrix m n ℂ} (h : ‖R‖ ≤ r) : clip r R = R := by
  unfold clip; rw [if_pos h]

end Bounds

/-! ### Costs of a node -/

section Cost

variable {Tr : Type} [Fintype Tr] {m n : Type*}

/-- The total cost of the pilots of a history, for a cost `c` per trial sample. -/
noncomputable def chainCost (c : Tr → ℝ) : (t : ℕ) → Chain Tr t → ℝ
  | 0, _ => 0
  | t + 1, π => chainCost c t π.1 + c π.2

variable (kern : Matrix m n ℂ → FinLaw Tr) (rem : Matrix m n ℂ → Tr → Matrix m n ℂ) (H : ℕ)

/-- If each trial costs at most `B` in expectation, `t` pilots cost at most `tB`. -/
lemma E_chainCost_le (c : Tr → ℝ) {B : ℝ} (hB : ∀ S, (kern S).E c ≤ B) :
    ∀ t : ℕ, (chainLaw kern rem H t).E (chainCost c t) ≤ t * B
  | 0 => by
    have : chainCost c 0 = fun _ : Chain Tr 0 => (0 : ℝ) := rfl
    rw [this, FinLaw.E_const]; simp
  | t + 1 => by
    have e : (chainLaw kern rem H (t + 1)).E (chainCost c (t + 1)) =
        (FinLaw.bind (chainLaw kern rem H t) (fun π => kern (shiftSeq rem H t π))).E
          (fun x => chainCost c t x.1 + c x.2) := rfl
    rw [e, FinLaw.E_bind]
    have h1 : ∀ π : Chain Tr t, (kern (shiftSeq rem H t π)).E
        (fun ω => chainCost c t π + c ω) ≤ chainCost c t π + B := by
      intro π
      rw [FinLaw.E_add', FinLaw.E_const]
      linarith [hB (shiftSeq rem H t π)]
    calc (chainLaw kern rem H t).E (fun π => (kern (shiftSeq rem H t π)).E
          (fun ω => chainCost c t π + c ω))
        ≤ (chainLaw kern rem H t).E (fun π => chainCost c t π + B) :=
          FinLaw.E_mono _ fun π _ => h1 π
      _ = (chainLaw kern rem H t).E (chainCost c t) + B := by
          rw [FinLaw.E_add', FinLaw.E_const]
      _ ≤ t * B + B := by linarith [E_chainCost_le c hB t]
      _ = ((t + 1 : ℕ) : ℝ) * B := by push_cast; ring

omit [Fintype Tr] in
/-- If each trial costs at most `B`, `t` pilots cost at most `tB`. -/
lemma chainCost_le (c : Tr → ℝ) {B : ℝ} (hB : ∀ ω, c ω ≤ B) :
    ∀ (t : ℕ) (π : Chain Tr t), chainCost c t π ≤ t * B
  | 0, _ => by
    rw [show chainCost c 0 _ = (0 : ℝ) from rfl]; simp
  | t + 1, π => by
    have e : chainCost c (t + 1) π = chainCost c t π.1 + c π.2 := rfl
    rw [e]
    have := chainCost_le c hB t π.1
    have := hB π.2
    push_cast
    linarith

/-- The cost of generating a kept trial `x = (⟨K, history⟩, ω)`: `a` for each of the `K + 1`
trials, plus the costs `c` of the samples of the pilots and of the kept trial. -/
noncomputable def nodeCost (a : ℝ) (c : Tr → ℝ) (x : Pil Tr H × Tr) : ℝ :=
  a * (((x.1.1 : ℕ) : ℝ) + 1) + chainCost c x.1.1 x.1.2 + c x.2

/-- **The expected cost of a node**: at most `(2 - 2^{-H}) (a + B)`. -/
theorem E_nodeCost_le (a : ℝ) (c : Tr → ℝ) {B : ℝ} (hB : ∀ S, (kern S).E c ≤ B) :
    (FinLaw.bind (pilLaw kern rem H) (fun κ => kern (shiftSeq rem H κ.1 κ.2))).E
      (nodeCost H a c) ≤ trials H * (a + B) := by
  rw [FinLaw.E_bind, E_pilLaw]
  have hK : ∀ K : Fin (H + 1), gw H K * (chainLaw kern rem H K).E (fun π =>
      (kern (shiftSeq rem H K π)).E (fun ω => nodeCost H a c (⟨K, π⟩, ω))) ≤
      gw H K * ((((K : ℕ) : ℝ) + 1) * (a + B)) := by
    intro K
    refine mul_le_mul_of_nonneg_left ?_ (gw_nonneg H K)
    have h1 : ∀ π : Chain Tr K, (kern (shiftSeq rem H K π)).E
        (fun ω => nodeCost H a c (⟨K, π⟩, ω)) ≤
        a * (((K : ℕ) : ℝ) + 1) + chainCost c K π + B := by
      intro π
      show (kern (shiftSeq rem H K π)).E
        (fun ω => (a * (((K : ℕ) : ℝ) + 1) + chainCost c K π) + c ω) ≤ _
      rw [FinLaw.E_add', FinLaw.E_const]
      linarith [hB (shiftSeq rem H K π)]
    calc (chainLaw kern rem H K).E (fun π =>
          (kern (shiftSeq rem H K π)).E (fun ω => nodeCost H a c (⟨K, π⟩, ω)))
        ≤ (chainLaw kern rem H K).E (fun π => a * (((K : ℕ) : ℝ) + 1) + chainCost c K π + B) :=
          FinLaw.E_mono _ fun π _ => h1 π
      _ = a * (((K : ℕ) : ℝ) + 1) + (chainLaw kern rem H K).E (chainCost c K) + B := by
          have e : (fun π : Chain Tr K => a * (((K : ℕ) : ℝ) + 1) + chainCost c K π + B) =
              fun π => (a * (((K : ℕ) : ℝ) + 1) + B) + chainCost c K π := by
            funext π; ring
          rw [e, FinLaw.E_add', FinLaw.E_const]; ring
      _ ≤ a * (((K : ℕ) : ℝ) + 1) + (K : ℕ) * B + B := by
          linarith [E_chainCost_le kern rem H c hB K]
      _ = (((K : ℕ) : ℝ) + 1) * (a + B) := by ring
  calc ∑ K : Fin (H + 1), gw H K * (chainLaw kern rem H K).E (fun π =>
        (kern (shiftSeq rem H K π)).E (fun ω => nodeCost H a c (⟨K, π⟩, ω)))
      ≤ ∑ K : Fin (H + 1), gw H K * ((((K : ℕ) : ℝ) + 1) * (a + B)) :=
        Finset.sum_le_sum fun K _ => hK K
    _ = (∑ K : Fin (H + 1), gw H K * (((K : ℕ) : ℝ) + 1)) * (a + B) := by
        rw [Finset.sum_mul]
        exact Finset.sum_congr rfl fun K _ => by ring
    _ = trials H * (a + B) := by rw [sum_gw_trials]; rfl

omit [Fintype Tr] in
/-- **The worst-case cost of a node**: at most `(H + 1)(a + B)`. -/
theorem nodeCost_le {a : ℝ} (ha : 0 ≤ a) (c : Tr → ℝ) {B : ℝ} (hB0 : 0 ≤ B)
    (hB : ∀ ω, c ω ≤ B) (x : Pil Tr H × Tr) : nodeCost H a c x ≤ ((H : ℝ) + 1) * (a + B) := by
  unfold nodeCost
  have hK : ((x.1.1 : ℕ) : ℝ) ≤ H := by
    exact_mod_cast Nat.lt_succ_iff.1 x.1.1.2
  have h1 := chainCost_le c hB x.1.1 x.1.2
  have h2 := hB x.2
  have h3 : ((x.1.1 : ℕ) : ℝ) * B ≤ (H : ℝ) * B := mul_le_mul_of_nonneg_right hK hB0
  have h4 : a * (((x.1.1 : ℕ) : ℝ) + 1) ≤ a * ((H : ℝ) + 1) :=
    mul_le_mul_of_nonneg_left (by linarith) ha
  nlinarith

end Cost

/-! ### Independent retries -/

section Retry

variable {Ω : Type} [Fintype Ω]

/-- Sequences of `m` attempts (the first attempt is outermost). -/
abbrev Att (Ω : Type) : ℕ → Type
  | 0 => Unit
  | m + 1 => Ω × Att Ω m

/-- `Fintype` instance for sequences of attempts. -/
@[reducible] def Att.instFintype (Ω : Type) [Fintype Ω] : (m : ℕ) → Fintype (Att Ω m)
  | 0 => inferInstanceAs (Fintype Unit)
  | m + 1 =>
    letI := Att.instFintype Ω m
    inferInstanceAs (Fintype (Ω × Att Ω m))

instance (Ω : Type) [Fintype Ω] (m : ℕ) : Fintype (Att Ω m) := Att.instFintype Ω m

/-- The law of `m` independent attempts. -/
noncomputable def attLaw (μ : FinLaw Ω) : (m : ℕ) → FinLaw (Att Ω m)
  | 0 => FinLaw.dirac ()
  | m + 1 => FinLaw.bind μ (fun _ => attLaw μ m)

/-- The cost of at most `m` attempts, stopping at the first accepted one. -/
noncomputable def retryCost (cost : Ω → ℝ) (acc : Ω → Prop) [DecidablePred acc] :
    (m : ℕ) → Att Ω m → ℝ
  | 0, _ => 0
  | m + 1, x => cost x.1 + if acc x.1 then 0 else retryCost cost acc m x.2

/-- No attempt is accepted. -/
def allFail (acc : Ω → Prop) : (m : ℕ) → Att Ω m → Prop
  | 0, _ => True
  | m + 1, x => ¬ acc x.1 ∧ allFail acc m x.2

lemma P_empty (μ : FinLaw Ω) : μ.P (∅ : Set Ω) = 0 := by
  classical
  rw [FinLaw.P_eq_sum]
  simp

/-- The probability of rejection as an expectation. -/
lemma E_reject (μ : FinLaw Ω) (acc : Ω → Prop) [DecidablePred acc] :
    μ.E (fun ω => if acc ω then (0 : ℝ) else 1) = μ.P {ω | ¬ acc ω} := by
  classical
  rw [FinLaw.P_eq_E]
  congr 1
  funext ω
  by_cases h : acc ω <;> simp [h]

omit [Fintype Ω] in
lemma retryCost_nonneg (cost : Ω → ℝ) (hc : ∀ ω, 0 ≤ cost ω) (acc : Ω → Prop)
    [DecidablePred acc] : ∀ (m : ℕ) (x : Att Ω m), 0 ≤ retryCost cost acc m x
  | 0, _ => le_rfl
  | m + 1, x => by
    show 0 ≤ cost x.1 + if acc x.1 then 0 else retryCost cost acc m x.2
    have := hc x.1
    have := retryCost_nonneg cost hc acc m x.2
    split_ifs <;> linarith

/-- **Expected cost of retries.** If one attempt is accepted with probability at least `1/2` and
costs `cost ≥ 0`, then at most `m` independent attempts, stopped at the first accepted one, cost
at most twice the expected cost of one attempt. -/
theorem retry_cost_le (μ : FinLaw Ω) (cost : Ω → ℝ) (hc : ∀ ω, 0 ≤ cost ω) (acc : Ω → Prop)
    [DecidablePred acc] (hacc : μ.P {ω | ¬ acc ω} ≤ 1 / 2) :
    ∀ m : ℕ, (attLaw μ m).E (retryCost cost acc m) ≤ 2 * μ.E cost
  | 0 => by
    have hE0 : 0 ≤ μ.E cost := FinLaw.E_nonneg μ fun ω _ => hc ω
    have : retryCost cost acc 0 = fun _ : Att Ω 0 => (0 : ℝ) := by funext x; rfl
    rw [this, FinLaw.E_const]; linarith
  | m + 1 => by
    have hE0 : 0 ≤ μ.E cost := FinLaw.E_nonneg μ fun ω _ => hc ω
    have hq0 : 0 ≤ μ.P {ω | ¬ acc ω} := FinLaw.P_nonneg _ _
    have ih := retry_cost_le μ cost hc acc hacc m
    have hR0 : 0 ≤ (attLaw μ m).E (retryCost cost acc m) :=
      FinLaw.E_nonneg _ fun x _ => retryCost_nonneg cost hc acc m x
    have e : (attLaw μ (m + 1)).E (retryCost cost acc (m + 1)) =
        (FinLaw.bind μ (fun _ => attLaw μ m)).E
          (fun x => cost x.1 + if acc x.1 then 0 else retryCost cost acc m x.2) := rfl
    rw [e, FinLaw.E_bind]
    have hin : ∀ a : Ω, (attLaw μ m).E
        (fun b => cost a + if acc a then 0 else retryCost cost acc m b) =
        cost a + (if acc a then (0 : ℝ) else 1) * (attLaw μ m).E (retryCost cost acc m) := by
      intro a
      by_cases h : acc a
      · simp only [h, if_true, add_zero, zero_mul]
        rw [FinLaw.E_const]
      · simp only [h, if_false, one_mul]
        rw [FinLaw.E_add', FinLaw.E_const]
    have e2 : μ.E (fun a => (attLaw μ m).E
        (fun b => cost (a, b).1 + if acc (a, b).1 then 0 else retryCost cost acc m (a, b).2)) =
        μ.E cost + μ.P {ω | ¬ acc ω} * (attLaw μ m).E (retryCost cost acc m) := by
      have : (fun a => (attLaw μ m).E
          (fun b => cost (a, b).1 + if acc (a, b).1 then 0 else retryCost cost acc m (a, b).2)) =
          fun a => cost a +
            (if acc a then (0 : ℝ) else 1) * (attLaw μ m).E (retryCost cost acc m) :=
        funext hin
      rw [this, FinLaw.E_add']
      have e3 : μ.E (fun a => (if acc a then (0 : ℝ) else 1) *
          (attLaw μ m).E (retryCost cost acc m)) =
          (attLaw μ m).E (retryCost cost acc m) * μ.E (fun a => if acc a then (0 : ℝ) else 1) := by
        rw [← FinLaw.E_const_mul]
        congr 1
        funext a
        ring
      rw [e3, E_reject]
      ring
    rw [e2]
    nlinarith

/-- **All `m` attempts are rejected with probability at most `2^{-m}`.** -/
theorem retry_fail (μ : FinLaw Ω) (acc : Ω → Prop) [DecidablePred acc]
    (hacc : μ.P {ω | ¬ acc ω} ≤ 1 / 2) :
    ∀ m : ℕ, (attLaw μ m).P {x | allFail acc m x} ≤ (1 / 2) ^ m
  | 0 => by
    rw [pow_zero]; exact FinLaw.P_le_one _ _
  | m + 1 => by
    have hq0 : 0 ≤ μ.P {ω | ¬ acc ω} := FinLaw.P_nonneg _ _
    have ih := retry_fail μ acc hacc m
    have hP0 : 0 ≤ (attLaw μ m).P {x | allFail acc m x} := FinLaw.P_nonneg _ _
    have e : (attLaw μ (m + 1)).P {x | allFail acc (m + 1) x} =
        (FinLaw.bind μ (fun _ => attLaw μ m)).P
          {x : Ω × Att Ω m | ¬ acc x.1 ∧ allFail acc m x.2} := rfl
    rw [e, FinLaw.P_bind]
    have hin : ∀ a : Ω, (attLaw μ m).P
        {b | (a, b) ∈ {x : Ω × Att Ω m | ¬ acc x.1 ∧ allFail acc m x.2}} =
        (if acc a then (0 : ℝ) else 1) * (attLaw μ m).P {x | allFail acc m x} := by
      intro a
      by_cases h : acc a
      · have : {b : Att Ω m | (a, b) ∈ {x : Ω × Att Ω m | ¬ acc x.1 ∧ allFail acc m x.2}} = ∅ := by
          ext b; simp [h]
        rw [this, P_empty, if_pos h, zero_mul]
      · have : {b : Att Ω m | (a, b) ∈ {x : Ω × Att Ω m | ¬ acc x.1 ∧ allFail acc m x.2}} =
            {x | allFail acc m x} := by
          ext b; simp [h]
        rw [this, if_neg h, one_mul]
    rw [funext hin]
    have e3 : μ.E (fun a => (if acc a then (0 : ℝ) else 1) *
        (attLaw μ m).P {x | allFail acc m x}) =
        (attLaw μ m).P {x | allFail acc m x} * μ.E (fun a => if acc a then (0 : ℝ) else 1) := by
      rw [← FinLaw.E_const_mul]
      congr 1
      funext a
      ring
    rw [e3, E_reject, pow_succ]
    nlinarith

end Retry

end Graded
