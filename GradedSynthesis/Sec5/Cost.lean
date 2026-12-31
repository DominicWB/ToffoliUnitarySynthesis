import GradedSynthesis.Sec5.Prop51
import GradedSynthesis.Analysis.TracePower

/-!
# The classical work of the sampler: expected and worst-case numbers of trials

A program sample `ω : Samp sh k` records every trial that the sampler ran to
produce it: at a node of height `k + 1` the `K` discarded pilots (each a full sample of all the
children) and the kept trial. The pilots are classical: they never enter the circuit.

For a work profile `cw : ℕ → ℝ` (`cw 0` per leaf rounding; `cw (k + 1)` per trial of a node of
height `k + 1`, excluding its children), `cost cw k ω` is the total work of generating `ω`.

* `E_cost_le`: for **every** prescribed target (no hypothesis on the target or on the node data),
  `𝔼 cost ≤ ecost`, where `ecost (k + 1) = (2 - 2^{-H_k}) (cw (k + 1) + R_k² · ecost k)`: a node
  runs fewer than two trials in expectation, each with `R_k²` children.
* `cost_le`: on **every** sample, `cost ≤ wcost`, with the factor `H_k + 1` in place of
  `2 - 2^{-H_k}`: the number of trials of a node is bounded by its pilot allowance.
* `ecost_le`: `ecost cw k ≤ (∏_{i<k} (2 - 2^{-H_i})) ∑_{h ≤ k} (z_k/z_h)² cw h`: at most
  `∏ (2 - 2^{-H_i})` expected trials for each of the `(z_k/z_h)²` nodes of height `h`;
  `wcost_le`: the same on every sample with `∏ (H_i + 1)`.
* `retry_block`: independent attempts at the root, stopped at the first one whose actual block
  passes the test `‖C - cX‖ ≤ c/4`, cost at most `2 · ecost` in expectation, and `m` attempts all
  fail with probability at most `2^{-m}` (`Prob/Sampler.lean` with `root_fail`).

This file counts trials with prescribed charges. `Exact/Cost.lean` supplies a bit profile,
and `Compile/LazyOneRun.lean` bounds the expected stage charges for the lazy compiler.
The description of the compiler relates these charges to the work of the implementation.

This module belongs to the construction with a cubic amplification step, described in
docs/CUBIC_CONSTRUCTION.md.
-/

open Matrix
open scoped Matrix.Norms.L2Operator

namespace Graded.Sec5

variable {sh : Shape}

/-- The work of generating a program sample: `cw 0` per leaf; at a node of height `k + 1`,
`cw (k + 1)` for each of its trials (the kept one and the pilots) plus the work of all the
children's samples of all its trials. -/
noncomputable def cost (cw : ℕ → ℝ) : (k : ℕ) → Samp sh k → ℝ
  | 0, _ => cw 0
  | k + 1, ω =>
    nodeCost (sh.H k) (cw (k + 1)) (fun τ : Cell sh k → Samp sh k => ∑ c, cost cw k (τ c)) ω

variable (sh) in
/-- The bound on the expected work. -/
noncomputable def ecost (cw : ℕ → ℝ) : ℕ → ℝ
  | 0 => cw 0
  | k + 1 => trials (sh.H k) * (cw (k + 1) + (sh.R k : ℝ) ^ 2 * ecost cw k)

variable (sh) in
/-- The bound on the work of every sample. -/
noncomputable def wcost (cw : ℕ → ℝ) : ℕ → ℝ
  | 0 => cw 0
  | k + 1 => ((sh.H k : ℝ) + 1) * (cw (k + 1) + (sh.R k : ℝ) ^ 2 * wcost cw k)

lemma card_Cell (k : ℕ) : (Fintype.card (Cell sh k) : ℝ) = (sh.R k : ℝ) ^ 2 := by
  change ((Fintype.card (Fin (sh.R k) × Fin (sh.R k)) : ℕ) : ℝ) = _
  rw [Fintype.card_prod, Fintype.card_fin]
  push_cast
  ring

lemma ecost_nonneg {cw : ℕ → ℝ} (hcw : ∀ h, 0 ≤ cw h) : ∀ k, 0 ≤ ecost sh cw k
  | 0 => hcw 0
  | k + 1 => by
    have := ecost_nonneg hcw k
    have := hcw (k + 1)
    have := one_le_trials (sh.H k)
    show 0 ≤ trials (sh.H k) * (cw (k + 1) + (sh.R k : ℝ) ^ 2 * ecost sh cw k)
    positivity

lemma wcost_nonneg {cw : ℕ → ℝ} (hcw : ∀ h, 0 ≤ cw h) : ∀ k, 0 ≤ wcost sh cw k
  | 0 => hcw 0
  | k + 1 => by
    have := wcost_nonneg hcw k
    have := hcw (k + 1)
    show 0 ≤ ((sh.H k : ℝ) + 1) * (cw (k + 1) + (sh.R k : ℝ) ^ 2 * wcost sh cw k)
    positivity

lemma cost_nonneg {cw : ℕ → ℝ} (hcw : ∀ h, 0 ≤ cw h) : ∀ (k : ℕ) (ω : Samp sh k),
    0 ≤ cost cw k ω
  | 0, _ => hcw 0
  | k + 1, ω => by
    have hc : ∀ τ : Cell sh k → Samp sh k, 0 ≤ ∑ c, cost cw k (τ c) := fun τ =>
      Finset.sum_nonneg fun c _ => cost_nonneg hcw k (τ c)
    have h1 : ∀ (t : ℕ) (π : Chain (Cell sh k → Samp sh k) t),
        0 ≤ chainCost (fun τ : Cell sh k → Samp sh k => ∑ c, cost cw k (τ c)) t π := by
      intro t
      induction t with
      | zero => intro π; exact le_rfl
      | succ t ih =>
        intro π
        have := ih π.1
        have := hc π.2
        show 0 ≤ chainCost _ t π.1 + ∑ c, cost cw k (π.2 c)
        linarith
    have h2 := h1 ω.1.1 ω.1.2
    have h3 := hc ω.2
    have h4 := hcw (k + 1)
    show 0 ≤ cw (k + 1) * (((ω.1.1 : ℕ) : ℝ) + 1) + chainCost _ ω.1.1 ω.1.2 +
      ∑ c, cost cw k (ω.2 c)
    positivity

variable (D : Data sh)

/-- **The expected work of the sampler**, for every prescribed target. -/
theorem E_cost_le (cw : ℕ → ℝ) : ∀ (k : ℕ) (A : Mat sh k),
    (law D k A).E (cost cw k) ≤ ecost sh cw k
  | 0, A => by
    have : cost (sh := sh) cw 0 = fun _ => cw 0 := rfl
    rw [this, FinLaw.E_const]
    exact le_rfl
  | k + 1, A => by
    have hB : ∀ S : Mat sh (k + 1), (kernW D k (law D k) A S).E
        (fun τ : Cell sh k → Samp sh k => ∑ c, cost cw k (τ c)) ≤
        (sh.R k : ℝ) ^ 2 * ecost sh cw k := by
      intro S
      unfold kernW
      rw [FinLaw.E_sum]
      calc ∑ c, (FinLaw.pi fun c => law D k (tgtC D k (A + S) c)).E
            (fun τ : Cell sh k → Samp sh k => cost cw k (τ c))
          = ∑ c, (law D k (tgtC D k (A + S) c)).E (cost cw k) :=
            Finset.sum_congr rfl fun c _ =>
              FinLaw.E_pi_apply (fun c => law D k (tgtC D k (A + S) c)) c (cost cw k)
        _ ≤ ∑ _c : Cell sh k, ecost sh cw k :=
            Finset.sum_le_sum fun c _ => E_cost_le cw k _
        _ = (sh.R k : ℝ) ^ 2 * ecost sh cw k := by
            rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, card_Cell]
    exact E_nodeCost_le (kernW D k (law D k) A) (remW D k (blk D k) A) (sh.H k) (cw (k + 1))
      (fun τ : Cell sh k → Samp sh k => ∑ c, cost cw k (τ c)) hB

/-- **The work of every sample** is bounded by the pilot allowances. -/
theorem cost_le {cw : ℕ → ℝ} (hcw : ∀ h, 0 ≤ cw h) : ∀ (k : ℕ) (ω : Samp sh k),
    cost cw k ω ≤ wcost sh cw k
  | 0, _ => le_rfl
  | k + 1, ω => by
    have hw0 := wcost_nonneg (sh := sh) hcw k
    have hB : ∀ τ : Cell sh k → Samp sh k, ∑ c, cost cw k (τ c) ≤
        (sh.R k : ℝ) ^ 2 * wcost sh cw k := by
      intro τ
      calc ∑ c, cost cw k (τ c) ≤ ∑ _c : Cell sh k, wcost sh cw k :=
            Finset.sum_le_sum fun c _ => cost_le hcw k (τ c)
        _ = (sh.R k : ℝ) ^ 2 * wcost sh cw k := by
            rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, card_Cell]
    exact nodeCost_le (sh.H k) (hcw (k + 1))
      (fun τ : Cell sh k → Samp sh k => ∑ c, cost cw k (τ c)) (by positivity) hB ω

/-! ### Closed forms -/

lemma mult_succ' (H h : ℕ) (hh : h ≤ H) : mult sh (H + 1) h = mult sh H h * sh.R H := by
  unfold mult; rw [Finset.prod_Ico_succ_top hh]

lemma mult_self' (h : ℕ) : mult sh h h = 1 := by simp [mult]

/-- Closed form of a recursion `x (k + 1) = φ k · (cw (k + 1) + R_k² · x k)` with `φ ≥ 1`: each of
the `(z_k/z_h)²` nodes of height `h` is charged at most `∏_{i<k} φ i` times. -/
lemma rec_le {φ cw x : ℕ → ℝ} (hφ : ∀ i, 1 ≤ φ i) (hcw : ∀ h, 0 ≤ cw h) (h0 : x 0 = cw 0)
    (hs : ∀ k, x (k + 1) = φ k * (cw (k + 1) + (sh.R k : ℝ) ^ 2 * x k)) : ∀ k,
    x k ≤ (∏ i ∈ Finset.range k, φ i) *
      ∑ h ∈ Finset.range (k + 1), (mult sh k h : ℝ) ^ 2 * cw h
  | 0 => by
    rw [Finset.sum_range_one, mult_self', h0]
    simp
  | k + 1 => by
    have ih := rec_le hφ hcw h0 hs k
    have ht := hφ k
    have hT : 1 ≤ ∏ i ∈ Finset.range k, φ i :=
      Finset.prod_induction φ (fun y => 1 ≤ y)
        (fun a b ha hb => one_le_mul_of_one_le_of_one_le ha hb) le_rfl (fun i _ => hφ i)
    have hR : (0 : ℝ) ≤ (sh.R k : ℝ) ^ 2 := by positivity
    have hsum : ∑ h ∈ Finset.range (k + 1), (mult sh (k + 1) h : ℝ) ^ 2 * cw h =
        (sh.R k : ℝ) ^ 2 * ∑ h ∈ Finset.range (k + 1), (mult sh k h : ℝ) ^ 2 * cw h := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun h hh => ?_
      rw [mult_succ' k h (Nat.lt_succ_iff.1 (Finset.mem_range.1 hh))]
      push_cast
      ring
    rw [Finset.sum_range_succ, hsum, mult_self', Finset.prod_range_succ, hs k]
    have hc0 := hcw (k + 1)
    set T := ∏ i ∈ Finset.range k, φ i with hTdef
    set S0 := ∑ h ∈ Finset.range (k + 1), (mult sh k h : ℝ) ^ 2 * cw h with hS0
    have h1 : (sh.R k : ℝ) ^ 2 * x k ≤ (sh.R k : ℝ) ^ 2 * (T * S0) :=
      mul_le_mul_of_nonneg_left ih hR
    have h2 : cw (k + 1) ≤ T * cw (k + 1) := le_mul_of_one_le_left hc0 hT
    calc φ k * (cw (k + 1) + (sh.R k : ℝ) ^ 2 * x k)
        ≤ φ k * (T * cw (k + 1) + (sh.R k : ℝ) ^ 2 * (T * S0)) :=
          mul_le_mul_of_nonneg_left (add_le_add h2 h1) (by linarith)
      _ = T * φ k * ((sh.R k : ℝ) ^ 2 * S0 + ((1 : ℕ) : ℝ) ^ 2 * cw (k + 1)) := by
          push_cast; ring

variable (sh) in
/-- The product of the expected numbers of trials of one node at each height below `k`. -/
noncomputable def trialProd (k : ℕ) : ℝ := ∏ i ∈ Finset.range k, trials (sh.H i)

variable (sh) in
/-- The product of the maximal numbers of trials of one node at each height below `k`. -/
noncomputable def pilotProd (k : ℕ) : ℝ := ∏ i ∈ Finset.range k, ((sh.H i : ℝ) + 1)

/-- **Closed form of the expected work**: each of the `(z_k/z_h)²` nodes of height `h` costs at
most `∏_{i<k} (2 - 2^{-H_i})` trials in expectation. -/
theorem ecost_le {cw : ℕ → ℝ} (hcw : ∀ h, 0 ≤ cw h) (k : ℕ) :
    ecost sh cw k ≤ trialProd sh k * ∑ h ∈ Finset.range (k + 1), (mult sh k h : ℝ) ^ 2 * cw h :=
  rec_le (φ := fun i => trials (sh.H i)) (x := ecost sh cw)
    (fun i => one_le_trials (sh.H i)) hcw rfl (fun _ => rfl) k

/-- **Closed form of the worst-case work**: each of the `(z_k/z_h)²` nodes of height `h` costs at
most `∏_{i<k} (H_i + 1)` trials on every sample. -/
theorem wcost_le {cw : ℕ → ℝ} (hcw : ∀ h, 0 ≤ cw h) (k : ℕ) :
    wcost sh cw k ≤ pilotProd sh k * ∑ h ∈ Finset.range (k + 1), (mult sh k h : ℝ) ^ 2 * cw h :=
  rec_le (φ := fun i => (sh.H i : ℝ) + 1) (x := wcost sh cw)
    (fun i => by have : (0 : ℝ) ≤ sh.H i := Nat.cast_nonneg _; linarith) hcw rfl
    (fun _ => rfl) k

/-! ### Retries at the root -/

/-- **The Las Vegas loop with a computable root test.** Let `acc` be any decidable acceptance test
on samples that is *complete* at the margin of the fixed-error proposition: it accepts every sample
whose root block is within `7c/40` of the target. Then one attempt is rejected with probability at
most `e^{-n²}`; the expected work of at most `m` attempts, stopped at the first accepted one, is at
most `2 · ecost`; and all `m` attempts are rejected with probability at most `2^{-m}`. (*Soundness*
— an accepted sample is accurate — is a property of the test alone and is not used here; see
`retry_gaptest`.) -/
theorem retry_test {D : Data sh} {P : Par sh} (hP : Hyp D P) (X : Mat sh P.L) (hX : ‖X‖ ≤ 1)
    (acc : Samp sh P.L → Prop) [DecidablePred acc]
    (hcomp : ∀ ω, ‖blk D P.L (((P.c : ℝ) : ℂ) • X) ω - ((P.c : ℝ) : ℂ) • X‖ ≤ 7 * P.c / 40 →
      acc ω) :
    (law D P.L (((P.c : ℝ) : ℂ) • X)).P {ω | ¬ acc ω} ≤ Real.exp (-(P.n : ℝ) ^ 2) ∧
    ∀ {cw : ℕ → ℝ}, (∀ h, 0 ≤ cw h) → ∀ m : ℕ,
      (attLaw (law D P.L (((P.c : ℝ) : ℂ) • X)) m).E (retryCost (cost cw P.L) acc m) ≤
        2 * ecost sh cw P.L ∧
      (attLaw (law D P.L (((P.c : ℝ) : ℂ) • X)) m).P {x | allFail acc m x} ≤ (1 / 2) ^ m := by
  set μ := law D P.L (((P.c : ℝ) : ℂ) • X) with hμ
  have hrej : μ.P {ω | ¬ acc ω} ≤ Real.exp (-(P.n : ℝ) ^ 2) := by
    refine (FinLaw.P_mono _ ?_).trans (root_fail_strong hP X hX)
    intro ω hω
    show 7 * P.c / 40 < ‖blk D P.L (((P.c : ℝ) : ℂ) • X) ω - ((P.c : ℝ) : ℂ) • X‖
    by_contra h
    exact hω (hcomp ω (not_lt.1 h))
  refine ⟨hrej, fun {cw} hcw m => ?_⟩
  have hn : (2 : ℝ) ≤ P.n := by exact_mod_cast hP.n_ge
  have hhalf : Real.exp (-(P.n : ℝ) ^ 2) ≤ 1 / 2 := by
    have h1 : Real.exp (-(P.n : ℝ) ^ 2) ≤ Real.exp (-1) := Real.exp_le_exp.2 (by nlinarith)
    have h2 : Real.exp (-1) ≤ 1 / 2 := by
      have := Real.exp_one_gt_d9
      rw [Real.exp_neg, inv_le_comm₀ (Real.exp_pos 1) (by norm_num)]
      linarith
    exact h1.trans h2
  have hacc : μ.P {ω | ¬ acc ω} ≤ 1 / 2 := hrej.trans hhalf
  refine ⟨?_, retry_fail μ _ hacc m⟩
  refine (retry_cost_le μ (cost cw P.L) (cost_nonneg hcw P.L) _ hacc m).trans ?_
  have := E_cost_le D cw P.L (((P.c : ℝ) : ℂ) • X)
  linarith

/-- **The Las Vegas loop for one block**, with the exact test `‖C - cX‖ ≤ c/4` (the special case
of `retry_test` for the test that is not computable by exact arithmetic). -/
theorem retry_block {D : Data sh} {P : Par sh} (hP : Hyp D P) (X : Mat sh P.L) (hX : ‖X‖ ≤ 1)
    {cw : ℕ → ℝ} (hcw : ∀ h, 0 ≤ cw h) (m : ℕ) :
    (attLaw (law D P.L (((P.c : ℝ) : ℂ) • X)) m).E
        (retryCost (cost cw P.L) (fun ω =>
          ‖blk D P.L (((P.c : ℝ) : ℂ) • X) ω - ((P.c : ℝ) : ℂ) • X‖ ≤ P.c / 4) m) ≤
      2 * ecost sh cw P.L ∧
    (attLaw (law D P.L (((P.c : ℝ) : ℂ) • X)) m).P
        {x | allFail (fun ω =>
          ‖blk D P.L (((P.c : ℝ) : ℂ) • X) ω - ((P.c : ℝ) : ℂ) • X‖ ≤ P.c / 4) m x} ≤
      (1 / 2) ^ m := by
  have hc := c_pos hP
  exact (retry_test hP X hX
    (fun ω => ‖blk D P.L (((P.c : ℝ) : ℂ) • X) ω - ((P.c : ℝ) : ℂ) • X‖ ≤ P.c / 4)
    (fun ω hω => hω.trans (by linarith))).2 hcw m

/-- **The root test of the compiler**. Let `accM` be a norm test with the gap
`[7c/40, c/4]` on error matrices (`GapTest`) — for instance the exact trace-power comparison
`Tr ((ỸᴴỸ)^p) ≤ τ` of `Analysis/TracePower.lean` (`gapTest_tpow`). Applied to the error
`Y = C_root − cX` of a sample it is

* **sound**: an accepted sample has `‖C_root − cX‖ ≤ c/4`;
* **complete**: every sample with `‖C_root − cX‖ ≤ 7c/40` is accepted;

and therefore a drawn sample is rejected with probability at most `e^{-n²}`, the expected work of
at most `m` attempts stopped at the first accepted one is at most `2 · ecost`, and all `m`
attempts are rejected with probability at most `2^{-m}`. -/
theorem retry_gaptest {D : Data sh} {P : Par sh} (hP : Hyp D P) (X : Mat sh P.L) (hX : ‖X‖ ≤ 1)
    (accM : Mat sh P.L → Prop) [DecidablePred accM]
    (hT : GapTest (7 * P.c / 40) (P.c / 4) accM) :
    (∀ ω, accM (blk D P.L (((P.c : ℝ) : ℂ) • X) ω - ((P.c : ℝ) : ℂ) • X) →
      ‖blk D P.L (((P.c : ℝ) : ℂ) • X) ω - ((P.c : ℝ) : ℂ) • X‖ ≤ P.c / 4) ∧
    (∀ ω, ‖blk D P.L (((P.c : ℝ) : ℂ) • X) ω - ((P.c : ℝ) : ℂ) • X‖ ≤ 7 * P.c / 40 →
      accM (blk D P.L (((P.c : ℝ) : ℂ) • X) ω - ((P.c : ℝ) : ℂ) • X)) ∧
    (law D P.L (((P.c : ℝ) : ℂ) • X)).P
        {ω | ¬ accM (blk D P.L (((P.c : ℝ) : ℂ) • X) ω - ((P.c : ℝ) : ℂ) • X)} ≤
      Real.exp (-(P.n : ℝ) ^ 2) ∧
    ∀ {cw : ℕ → ℝ}, (∀ h, 0 ≤ cw h) → ∀ m : ℕ,
      (attLaw (law D P.L (((P.c : ℝ) : ℂ) • X)) m).E (retryCost (cost cw P.L)
          (fun ω => accM (blk D P.L (((P.c : ℝ) : ℂ) • X) ω - ((P.c : ℝ) : ℂ) • X)) m) ≤
        2 * ecost sh cw P.L ∧
      (attLaw (law D P.L (((P.c : ℝ) : ℂ) • X)) m).P {x | allFail
          (fun ω => accM (blk D P.L (((P.c : ℝ) : ℂ) • X) ω - ((P.c : ℝ) : ℂ) • X)) m x} ≤
        (1 / 2) ^ m := by
  obtain ⟨h3, h4⟩ := retry_test hP X hX
    (fun ω => accM (blk D P.L (((P.c : ℝ) : ℂ) • X) ω - ((P.c : ℝ) : ℂ) • X))
    (fun ω hω => hT.complete _ hω)
  exact ⟨fun ω hω => hT.sound _ hω, fun ω hω => hT.complete _ hω, h3, h4⟩

end Graded.Sec5
