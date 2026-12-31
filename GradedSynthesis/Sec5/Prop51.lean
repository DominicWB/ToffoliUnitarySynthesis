import GradedSynthesis.Sec5.Fail

/-!
# The fixed-error proposition

The program laws of the fixed-error analysis are produced by the sampler of `Prob/Sampler.lean`:
no mean of a clean block is computed and no convex weights are chosen. For these laws:

* the virtual births are **exactly centred** given the prescribed targets (`E_vbirth`);
* for every admissible target at height `j + 1` and **each fixed** pilot data of the kept trial,
  the input failure probability is at most `p(j + 1)` (`fail_all`);
* a program drawn for an admissible target at height `H` has
  `‖C - A‖ ≤ 5δ + 41βλ` except with probability `p(H)` (`node_fail`);
* at the root, for every `‖X‖ ≤ 1`, a program drawn for the target `cX` satisfies
  `‖C_root - cX‖ ≤ 7c/40` with failure probability at most `e^{-n²}`
  (`root_fail_strong`). The proof gives this bound from the root budget `5δ₀ + 41βλ₀ ≤ 7c/40`
  (`Hyp.root_budget`; for the schedule `λ₀ = c` and `5δ₀ + 41βc ≤ 83c/512`,
  `Sec4.Sched.hyp_root_budget`, not the split `c/8 + c/20` of the description). Since
  `7/40 < 1/(4√2)`, the computable trace-power test at radius `c/4`
  (`Analysis/TracePower.lean`), which can overestimate a norm by the factor `√2`, accepts every
  such root. The weaker `‖C_root - cX‖ ≤ c/4` (`root_fail`) is what the circuit
  uses; in particular at least one realised program (of positive weight) satisfies it
  (`centred_tree`).

This module belongs to the construction with a cubic amplification step, described in
docs/CUBIC_CONSTRUCTION.md.
-/

open Matrix
open scoped Matrix.Norms.L2Operator

namespace Graded.Sec5

variable {sh : Shape} {D : Data sh} {P : Par sh}

/-- **The height induction**: fixed-trial failure bounds at all heights. -/
theorem fail_all (hP : Hyp D P) : ∀ k ≤ P.L, ∀ j < k, ∀ A : Mat sh (j + 1), P.Adm (j + 1) A →
    ∀ κ, (kidsLaw D j (tgt D j A κ)).P {ω | ¬ Good D P j A κ ω} ≤ pf P (j + 1)
  | 0, _ => fun j hj => absurd hj (Nat.not_lt_zero j)
  | k + 1, hk => by
    have IHF := fail_all hP k (by omega)
    intro j hj
    rcases Nat.lt_or_ge j k with h1 | h1
    · exact IHF j h1
    · obtain rfl : j = k := by omega
      exact fun A hA κ => fail_step hP (by omega) IHF A hA κ

/-- On a good input the block of a node is within `5δ + 41βλ` of its prescribed target. -/
lemma norm_blk_sub_le_of_good (hP : Hyp D P) {j : ℕ} (hj : j < P.L) {A : Mat sh (j + 1)}
    (hA : P.Adm (j + 1) A) (κ : PIx sh j) {ω : Cell sh j → Samp sh j}
    (hg : Good D P j A κ ω) :
    ‖blk D (j + 1) A (κ, ω) - A‖ ≤ 5 * D.δ (j + 1) + 41 * P.β * P.lam (j + 1) := by
  rw [blk_sub_eq D hP.unit j (hP.ς_pos j).ne' A κ ω]
  have h1 := norm_birth_le_of_good hP hj hA κ hg
  have h2 := norm_conj_le (hP.unit j (cand D j A κ)).1 (hP.unit j (cand D j A κ)).2
    (inErr D j A κ ω)
  unfold Good at hg
  calc ‖birth D (j + 1) A (κ, ω) +
        (D.V j (cand D j A κ))ᴴ * inErr D j A κ ω * D.W j (cand D j A κ)‖
      ≤ ‖birth D (j + 1) A (κ, ω)‖ +
        ‖(D.V j (cand D j A κ))ᴴ * inErr D j A κ ω * D.W j (cand D j A κ)‖ := norm_add_le _ _
    _ ≤ 5 * D.δ (j + 1) + 41 * P.β * P.lam (j + 1) := by linarith

/-- **The failure probability of a drawn program**: for an admissible target at an internal
height `H`, `‖C - A‖ ≤ 5δ + 41βλ` except with probability `p(H)`. -/
theorem node_fail (hP : Hyp D P) : ∀ H, 1 ≤ H → H ≤ P.L → ∀ A : Mat sh H, P.Adm H A →
    (law D H A).P {ω | 5 * D.δ H + 41 * P.β * P.lam H < ‖blk D H A ω - A‖} ≤ pf P H
  | 0, h1, _, _, _ => absurd h1 (by omega)
  | j + 1, _, hH, A, hA => by
    refine (FinLaw.P_mono _ ?_).trans
      (P_not_goodS_le j A (fail_all hP P.L le_rfl j (by omega) A hA))
    rintro ⟨κ, ω⟩ hω hg
    exact absurd (norm_blk_sub_le_of_good hP (by omega) hA κ hg) (not_le.2 hω)

/-- The root amplitude is positive (it dominates the positive root budget). -/
lemma c_pos (hP : Hyp D P) : 0 < P.c := by
  have hL := hP.L_pos
  have h1 := hP.δ_pos (P.L - 1) (by omega)
  rw [show P.L - 1 + 1 = P.L by omega] at h1
  have h2 := mul_pos (mul_pos (by norm_num : (0 : ℝ) < 41) hP.β_pos) (hP.lam_pos P.L le_rfl)
  have := hP.root_budget
  linarith

/-- **The root, with the margin needed by a computable test**: a program drawn for the root
target `cX` misses `‖C_root - cX‖ ≤ 7c/40` with probability at most `e^{-n²}`. -/
theorem root_fail_strong (hP : Hyp D P) (X : Mat sh P.L) (hX : ‖X‖ ≤ 1) :
    (law D P.L (((P.c : ℝ) : ℂ) • X)).P
        {ω | 7 * P.c / 40 < ‖blk D P.L (((P.c : ℝ) : ℂ) • X) ω - ((P.c : ℝ) : ℂ) • X‖} ≤
      Real.exp (-(P.n : ℝ) ^ 2) := by
  refine (FinLaw.P_mono _ ?_).trans
    ((node_fail hP P.L hP.L_pos le_rfl _ (hP.root_adm X hX)).trans (pf_le_exp hP le_rfl))
  intro ω hω
  exact lt_of_le_of_lt hP.root_budget hω

/-- **Root error at the circuit tolerance.** By the failure bound of the fixed-error proposition
(`root_fail_strong`), a draw for the target `cX` misses `‖C_root - cX‖ ≤ c/4` with probability at
most `e^{-n²}`. -/
theorem root_fail (hP : Hyp D P) (X : Mat sh P.L) (hX : ‖X‖ ≤ 1) :
    (law D P.L (((P.c : ℝ) : ℂ) • X)).P
        {ω | P.c / 4 < ‖blk D P.L (((P.c : ℝ) : ℂ) • X) ω - ((P.c : ℝ) : ℂ) • X‖} ≤
      Real.exp (-(P.n : ℝ) ^ 2) := by
  refine (FinLaw.P_mono _ ?_).trans (root_fail_strong hP X hX)
  intro ω hω
  have hc := c_pos hP
  have hω' : P.c / 4 < ‖blk D P.L (((P.c : ℝ) : ℂ) • X) ω - ((P.c : ℝ) : ℂ) • X‖ := hω
  show 7 * P.c / 40 < ‖blk D P.L (((P.c : ℝ) : ℂ) • X) ω - ((P.c : ℝ) : ℂ) • X‖
  linarith

/-- **The fixed-error proposition** (including its failure bound). -/
theorem centred_tree (hP : Hyp D P) :
    (∀ (h : ℕ) (A : Mat sh h), (law D h A).EM (vbirth D h A) = 0) ∧
    (∀ j < P.L, ∀ A : Mat sh (j + 1), P.Adm (j + 1) A → ∀ κ,
      (kidsLaw D j (tgt D j A κ)).P {ω | ¬ Good D P j A κ ω} ≤ pf P (j + 1)) ∧
    (∀ X : Mat sh P.L, ‖X‖ ≤ 1 → (law D P.L (((P.c : ℝ) : ℂ) • X)).P
        {ω | 7 * P.c / 40 < ‖blk D P.L (((P.c : ℝ) : ℂ) • X) ω - ((P.c : ℝ) : ℂ) • X‖} ≤
      Real.exp (-(P.n : ℝ) ^ 2)) ∧
    (∀ X : Mat sh P.L, ‖X‖ ≤ 1 → ∃ ω : Samp sh P.L,
      (law D P.L (((P.c : ℝ) : ℂ) • X)).w ω ≠ 0 ∧
      ‖blk D P.L (((P.c : ℝ) : ℂ) • X) ω - ((P.c : ℝ) : ℂ) • X‖ ≤ P.c / 4) := by
  refine ⟨E_vbirth D, fail_all hP P.L le_rfl, root_fail_strong hP, fun X hX => ?_⟩
  have hn : (0 : ℝ) < (P.n : ℝ) ^ 2 := by
    have : (2 : ℝ) ≤ P.n := by exact_mod_cast hP.n_ge
    positivity
  have hlt := (root_fail hP X hX).trans_lt (Real.exp_lt_one_iff.2 (by linarith))
  obtain ⟨ω, hω, hgood⟩ := FinLaw.exists_good _ _ hlt
  exact ⟨ω, hω, not_lt.1 hgood⟩

end Graded.Sec5
