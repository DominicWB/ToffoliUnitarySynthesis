import GradedSynthesis.Sec5.Induction

/-!
# The fixed-trial failure bound (the fixed-error proposition, the probability of input failure)

`fail_step`: given the fixed-trial bounds at heights `≤ k`, for every admissible target at height
`k + 1` and **each fixed** pilot data `κ` of the kept trial,

`ℙ{‖B̂ - B‖ > 41 βλ} ≤ p(k + 1)`.

On the event that every proper internal descendant is good, that no descendant at a late height
keeps its last allowed trial, that the leaf contribution is at most `40βλ` and that every late sum
of virtual births is below its threshold, the input is good (`gapB`, `sum_gapB_le`: the prefix
sums and the late thresholds total at most `βλ`). The complement has probability at most
`L d² p(k) + L d² e^{-2n²} + e^{-20n²} + k e^{-3n²} ≤ p(k+1)`.

This module belongs to the construction with a cubic amplification step, described in
docs/CUBIC_CONSTRUCTION.md.
-/

open Matrix
open scoped Matrix.Norms.L2Operator

namespace Graded.Sec5

variable {sh : Shape} {D : Data sh} {P : Par sh}

variable (D P) in
/-- The bound for the transported births at gap `g` on the good events. -/
noncomputable def gapB (g k : ℕ) : ℝ :=
  if P.hE ≤ bh g k then sc D g k * m0 sh g k * (5 * D.δ (bh g k)) else lateThr D P g k

/-- **The budget at one node** (the error budget of the schedule): the gap bounds total at most
`βλ`. -/
lemma sum_gapB_le (hP : Hyp D P) {k : ℕ} (hk : k < P.L) :
    ∑ g ∈ Finset.range k, gapB D P g k ≤ P.β * P.lam (k + 1) := by
  classical
  unfold gapB
  rw [Finset.sum_ite]
  have hE : ∑ g ∈ (Finset.range k).filter (fun g => P.hE ≤ bh g k),
      sc D g k * m0 sh g k * (5 * D.δ (bh g k)) ≤ P.β * P.lam (k + 1) / 2 := by
    have e1 : ∑ g ∈ (Finset.range k).filter (fun g => P.hE ≤ bh g k),
        sc D g k * m0 sh g k * (5 * D.δ (bh g k)) =
        ∑ g ∈ (Finset.range k).filter (fun g => P.hE ≤ bh g k),
          (fun h => scal D (k + 1) h * mult sh (k + 1) h * (5 * D.δ h)) (bh g k) := by
      refine Finset.sum_congr rfl fun g hg => ?_
      have hgk : g ≤ k := (Finset.mem_range.1 (Finset.mem_filter.1 hg).1).le
      simp only [sc_eq_scal g k hgk, m0_eq_mult g k hgk]
    rw [e1]
    refine (le_of_eq (sum_gap_reflect k (fun h => P.hE ≤ h)
      (fun h => scal D (k + 1) h * mult sh (k + 1) h * (5 * D.δ h)))).trans ?_
    rw [filter_Ico_early]
    exact hP.early_sum (k + 1) (by omega) (by omega)
  have hL : ∑ g ∈ (Finset.range k).filter (fun g => ¬ P.hE ≤ bh g k), lateThr D P g k ≤
      P.β * P.lam (k + 1) / 4 := by
    have hf : (Finset.range k).filter (fun g => ¬ P.hE ≤ bh g k) =
        (Finset.range k).filter (fun g => bh g k < P.hE) :=
      Finset.filter_congr fun g _ => by omega
    rw [hf]
    have e1 : ∑ g ∈ (Finset.range k).filter (fun g => bh g k < P.hE), lateThr D P g k =
        ∑ g ∈ (Finset.range k).filter (fun g => bh g k < P.hE),
          (fun h => 60 * P.n * (scal D (k + 1) h * Real.sqrt (mult sh (k + 1) h) * D.δ h))
            (bh g k) := by
      refine Finset.sum_congr rfl fun g hg => ?_
      have hgk : g ≤ k := (Finset.mem_range.1 (Finset.mem_filter.1 hg).1).le
      unfold lateThr
      simp only [sc_eq_scal g k hgk, m0_eq_mult g k hgk]
      ring
    rw [e1]
    refine (le_of_eq (sum_gap_reflect k (fun h => h < P.hE)
      (fun h => 60 * P.n * (scal D (k + 1) h * Real.sqrt (mult sh (k + 1) h) * D.δ h)))).trans ?_
    rw [filter_Ico_late]
    exact hP.late_sum (k + 1) (by omega) (by omega)
  have hpos : 0 < P.β * P.lam (k + 1) := mul_pos hP.β_pos (hP.lam_pos (k + 1) (by omega))
  linarith

/-- The numerical recursion
`L d² p(k) + L d² e^{-2n²} + e^{-20n²} + L e^{-3n²} ≤ p(k+1)`. -/
lemma pf_step (hP : Hyp D P) {k : ℕ} (hk : k < P.L) {N₁ N₂ : ℝ}
    (hN₁ : N₁ ≤ P.L * (sh.dim P.L : ℝ) ^ 2) (hN₂ : N₂ ≤ P.L * (sh.dim P.L : ℝ) ^ 2)
    {K : ℝ} (hK : K ≤ P.L) :
    N₁ * pf P k + N₂ * Real.exp (-2 * (P.n : ℝ) ^ 2) + Real.exp (-(20 * (P.n : ℝ) ^ 2)) +
      K * Real.exp (-(3 * (P.n : ℝ) ^ 2)) ≤ pf P (k + 1) := by
  set E := Real.exp (-2 * (P.n : ℝ) ^ 2) with hEdef
  set Kp : ℝ := 2 * P.L * (sh.dim P.L : ℝ) ^ 2 + 2 with hKp
  have hKp1 : 1 ≤ Kp := by
    have : (0 : ℝ) ≤ 2 * P.L * (sh.dim P.L : ℝ) ^ 2 := by positivity
    rw [hKp]; linarith
  have hpow : 1 ≤ Kp ^ k := one_le_pow₀ hKp1
  have hE0 : 0 < E := Real.exp_pos _
  have hn : (2 : ℝ) ≤ P.n := by exact_mod_cast hP.n_ge
  -- `L ≤ e^{n²}`
  have hLn : (P.L : ℝ) ≤ Real.exp ((P.n : ℝ) ^ 2) := by
    have h1 : (P.L : ℝ) ≤ sh.dim P.L := by exact_mod_cast hP.L_le
    have h2 : (sh.dim P.L : ℝ) ≤ 2 ^ P.n := by exact_mod_cast hP.dim_le
    have h3 : (2 : ℝ) ^ P.n ≤ Real.exp P.n := DAux.two_pow_le_exp P.n
    have h4 : Real.exp (P.n : ℝ) ≤ Real.exp ((P.n : ℝ) ^ 2) := Real.exp_le_exp.2 (by nlinarith)
    linarith
  have hK0 : K * Real.exp (-(3 * (P.n : ℝ) ^ 2)) ≤ E := by
    have h5 : K * Real.exp (-(3 * (P.n : ℝ) ^ 2)) ≤
        Real.exp ((P.n : ℝ) ^ 2) * Real.exp (-(3 * (P.n : ℝ) ^ 2)) := by
      rcases le_or_gt 0 K with h | h
      · exact mul_le_mul_of_nonneg_right (hK.trans hLn) (Real.exp_pos _).le
      · have : K * Real.exp (-(3 * (P.n : ℝ) ^ 2)) ≤ 0 :=
          mul_nonpos_of_nonpos_of_nonneg h.le (Real.exp_pos _).le
        exact this.trans (by positivity)
    refine h5.trans (le_of_eq ?_)
    rw [← Real.exp_add, hEdef]; ring_nf
  have h20 : Real.exp (-(20 * (P.n : ℝ) ^ 2)) ≤ E := by
    rw [hEdef]; exact Real.exp_le_exp.2 (by nlinarith)
  have hpf : pf P k = Kp ^ k * E := rfl
  have hpf1 : pf P (k + 1) = Kp ^ (k + 1) * E := rfl
  rw [hpf, hpf1, pow_succ Kp k]
  have hX : E ≤ Kp ^ k * E := le_mul_of_one_le_left hE0.le hpow
  have hLd0 : 0 ≤ (P.L : ℝ) * (sh.dim P.L : ℝ) ^ 2 := by positivity
  have hN₁' : N₁ * (Kp ^ k * E) ≤ (P.L * (sh.dim P.L : ℝ) ^ 2) * (Kp ^ k * E) := by
    rcases le_or_gt 0 N₁ with h | h
    · exact mul_le_mul_of_nonneg_right hN₁ (by positivity)
    · have : N₁ * (Kp ^ k * E) ≤ 0 := mul_nonpos_of_nonpos_of_nonneg h.le (by positivity)
      exact this.trans (by positivity)
  have hN₂' : N₂ * E ≤ (P.L * (sh.dim P.L : ℝ) ^ 2) * (Kp ^ k * E) := by
    rcases le_or_gt 0 N₂ with h | h
    · exact (mul_le_mul_of_nonneg_right hN₂ hE0.le).trans (mul_le_mul_of_nonneg_left hX hLd0)
    · have : N₂ * E ≤ 0 := mul_nonpos_of_nonpos_of_nonneg h.le hE0.le
      exact this.trans (by positivity)
  have e : Kp ^ k * Kp * E =
      2 * ((P.L : ℝ) * (sh.dim P.L : ℝ) ^ 2 * (Kp ^ k * E)) + 2 * (Kp ^ k * E) := by
    rw [hKp]; ring
  linarith

/-- **The fixed-trial failure bound** (the fixed-error proposition). -/
theorem fail_step (hP : Hyp D P) {k : ℕ} (hk : k < P.L)
    (IHF : ∀ j < k, ∀ A : Mat sh (j + 1), P.Adm (j + 1) A → ∀ κ,
      (kidsLaw D j (tgt D j A κ)).P {ω | ¬ Good D P j A κ ω} ≤ pf P (j + 1))
    (A : Mat sh (k + 1)) (hA : P.Adm (k + 1) A) (κ : PIx sh k) :
    (kidsLaw D k (tgt D k A κ)).P {ω | ¬ Good D P k A κ ω} ≤ pf P (k + 1) := by
  classical
  set T := tgt D k A κ with hTdef
  have hT : ∀ c, P.Adm k (T c) := hP.adm_child k hk A hA κ
  set ν := kidsLaw D k T with hν
  set Sbad : (Σ g : Fin k, Pos sh g k) → Set (Cell sh k → Samp sh k) := fun gp =>
    {ω | ¬ GoodS D P (bh gp.1 k) (inp D gp.1 k T (topOf gp.1 k ω) gp.2) (botOf gp.1 k ω gp.2)}
    with hSbad
  set Sfor : (Σ g : Fin k, Pos sh g k) → Set (Cell sh k → Samp sh k) := fun gp =>
    {ω | bh gp.1 k < P.hE ∧ ¬ FreeS sh (bh gp.1 k) (botOf gp.1 k ω gp.2)} with hSfor
  set Sleaf : Set (Cell sh k → Samp sh k) :=
    {ω | 40 * (P.β * P.lam (k + 1)) < ‖∑ p : Pos sh k k, term D k k T ω p‖} with hSleaf
  set Slate : Fin k → Set (Cell sh k → Samp sh k) := fun g =>
    {ω | lateThr D P g k < ‖lateSum D g k T ω‖} with hSlate
  have hcover : {ω | ¬ Good D P k A κ ω} ⊆
      (((⋃ gp, Sbad gp) ∪ ⋃ gp, Sfor gp) ∪ Sleaf) ∪ ⋃ g, Slate g := by
    intro ω hω
    by_contra hcon
    simp only [Set.mem_union, Set.mem_iUnion, not_or, not_exists] at hcon
    obtain ⟨⟨⟨hgd, hfr⟩, hlf⟩, hlt⟩ := hcon
    apply hω
    have hG : ∀ g : Fin k, GdAt D P g k T ω := fun g p => by
      have := hgd ⟨g, p⟩
      simp only [hSbad, Set.mem_setOf_eq, not_not] at this
      exact this
    have hgap : ∀ g ∈ Finset.range k, ‖∑ p : Pos sh g k, term D g k T ω p‖ ≤ gapB D P g k := by
      intro g hg
      have hgk : g < k := Finset.mem_range.1 hg
      unfold gapB
      split_ifs with he
      · exact early_bound hP hgk hk T hT (hG ⟨g, hgk⟩)
      · have hF : FrAt sh g k ω := fun p => by
          have := hfr ⟨⟨g, hgk⟩, p⟩
          simp only [hSfor, Set.mem_setOf_eq, not_and, not_not] at this
          exact this (by omega)
        rw [late_eq hP hgk hk T hT (hG ⟨g, hgk⟩) hF]
        have := hlt ⟨g, hgk⟩
        simp only [hSlate, Set.mem_setOf_eq, not_lt] at this
        exact this
    have hleaf : ‖∑ p : Pos sh k k, term D k k T ω p‖ ≤ 40 * (P.β * P.lam (k + 1)) := by
      simp only [hSleaf, Set.mem_setOf_eq, not_lt] at hlf
      exact hlf
    unfold Good
    rw [inErr_eq_errK, errK_expand D hP.unit (fun j => (hP.ς_pos j).ne') k T ω,
      Finset.sum_range_succ]
    have hsum := sum_gapB_le hP hk
    calc ‖∑ g ∈ Finset.range k, ∑ p : Pos sh g k, term D g k T ω p +
          ∑ p : Pos sh k k, term D k k T ω p‖
        ≤ ∑ g ∈ Finset.range k, ‖∑ p : Pos sh g k, term D g k T ω p‖ +
          ‖∑ p : Pos sh k k, term D k k T ω p‖ :=
          (norm_add_le _ _).trans (add_le_add (norm_sum_le _ _) le_rfl)
      _ ≤ ∑ g ∈ Finset.range k, gapB D P g k + 40 * (P.β * P.lam (k + 1)) :=
          add_le_add (Finset.sum_le_sum hgap) hleaf
      _ ≤ 41 * P.β * P.lam (k + 1) := by linarith
  -- probabilities
  have hbad : ∀ gp, ν.P (Sbad gp) ≤ pf P k := fun gp =>
    P_pos_bad hP hk IHF gp.1.2 T hT gp.2
  have hfor : ∀ gp, ν.P (Sfor gp) ≤ Real.exp (-2 * (P.n : ℝ) ^ 2) := fun gp => by
    by_cases hE : bh gp.1 k < P.hE
    · refine (FinLaw.P_mono ν ?_).trans (P_pos_forced hP gp.1.2 hE T gp.2)
      intro ω hω
      exact hω.2
    · have h0 : Sfor gp = ∅ := by
        ext ω
        simp only [hSfor, Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false, not_and]
        exact fun h => absurd h hE
      rw [h0, P_empty]
      exact (Real.exp_pos _).le
  have hleaf : ν.P Sleaf ≤ Real.exp (-(20 * (P.n : ℝ) ^ 2)) := leaf_tail hP hk T
  have hlate : ∀ g : Fin k, ν.P (Slate g) ≤ Real.exp (-(3 * (P.n : ℝ) ^ 2)) := fun g =>
    late_tail hP g.2 hk T
  have hcard : (Fintype.card (Σ g : Fin k, Pos sh g k) : ℝ) ≤ P.L * (sh.dim P.L : ℝ) ^ 2 := by
    rw [Fintype.card_sigma]
    push_cast
    calc ∑ g : Fin k, (Fintype.card (Pos sh g k) : ℝ) ≤ ∑ _g : Fin k, (sh.dim P.L : ℝ) ^ 2 := by
          refine Finset.sum_le_sum fun g _ => (card_Pos_le g k g.2.le).trans ?_
          have : sh.dim (k + 1) ≤ sh.dim P.L := dim_mono (by omega)
          exact pow_le_pow_left₀ (by positivity) (by exact_mod_cast this) 2
      _ = k * (sh.dim P.L : ℝ) ^ 2 := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      _ ≤ P.L * (sh.dim P.L : ℝ) ^ 2 := by
          gcongr
  calc ν.P {ω | ¬ Good D P k A κ ω}
      ≤ ν.P ((((⋃ gp, Sbad gp) ∪ ⋃ gp, Sfor gp) ∪ Sleaf) ∪ ⋃ g, Slate g) :=
        FinLaw.P_mono _ hcover
    _ ≤ ((ν.P (⋃ gp, Sbad gp) + ν.P (⋃ gp, Sfor gp)) + ν.P Sleaf) + ν.P (⋃ g, Slate g) :=
        (FinLaw.P_union_two _ _ _).trans (add_le_add ((FinLaw.P_union_two _ _ _).trans
          (add_le_add (FinLaw.P_union_two _ _ _) le_rfl)) le_rfl)
    _ ≤ ((∑ gp, ν.P (Sbad gp) + ∑ gp, ν.P (Sfor gp)) + ν.P Sleaf) + ∑ g, ν.P (Slate g) :=
        add_le_add (add_le_add (add_le_add (FinLaw.P_union_le _ _) (FinLaw.P_union_le _ _))
          le_rfl) (FinLaw.P_union_le _ _)
    _ ≤ ((∑ _gp : (Σ g : Fin k, Pos sh g k), pf P k +
          ∑ _gp : (Σ g : Fin k, Pos sh g k), Real.exp (-2 * (P.n : ℝ) ^ 2)) +
          Real.exp (-(20 * (P.n : ℝ) ^ 2))) + ∑ _g : Fin k, Real.exp (-(3 * (P.n : ℝ) ^ 2)) :=
        add_le_add (add_le_add (add_le_add (Finset.sum_le_sum fun gp _ => hbad gp)
          (Finset.sum_le_sum fun gp _ => hfor gp)) hleaf) (Finset.sum_le_sum fun g _ => hlate g)
    _ = (Fintype.card (Σ g : Fin k, Pos sh g k) : ℝ) * pf P k +
          (Fintype.card (Σ g : Fin k, Pos sh g k) : ℝ) * Real.exp (-2 * (P.n : ℝ) ^ 2) +
          Real.exp (-(20 * (P.n : ℝ) ^ 2)) + (k : ℝ) * Real.exp (-(3 * (P.n : ℝ) ^ 2)) := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    _ ≤ pf P (k + 1) := pf_step hP hk hcard hcard (by exact_mod_cast hk.le)

end Graded.Sec5
