import GradedSynthesis.Sec5.LateTail

/-!
# Assembly lemmas for the failure bound of the fixed-error proposition

* `norm_birth_le_of_goodS`: on a good input `‖Y_v‖ ≤ 5δ`;
* `P_pi_apply`: the marginal of a product law;
* `P_bad_le_of_IH`: the bad-input probability of a node, averaged over its pilot data, is at most
  `p(h)` (the induction hypothesis "for each fixed value of the pilot data" persists on mixing);
* `P_pos_bad`: the same for the node at a position below, after averaging over the pilot data
  above it (depth split);
* `P_pos_forced`: at a late height, the node at a position below keeps its last allowed trial
  with probability at most `e^{-2n²}`;
* `sum_gap_reflect`: reindexing sums over gaps `g < k` by the heights `h = k - g`.

This module belongs to the construction with a cubic amplification step, described in
docs/CUBIC_CONSTRUCTION.md.
-/

open Matrix
open scoped Matrix.Norms.L2Operator

namespace Graded.Sec5

variable {sh : Shape} {D : Data sh} {P : Par sh}

lemma norm_birth_le_of_goodS (hP : Hyp D P) : ∀ {h : ℕ}, 1 ≤ h → h ≤ P.L → ∀ {A : Mat sh h},
    P.Adm h A → ∀ {ω : Samp sh h}, GoodS D P h A ω → ‖birth D h A ω‖ ≤ 5 * D.δ h
  | 0, h1, _, _, _, _, _ => absurd h1 (by omega)
  | k + 1, _, hL, A, hA, ω, hg => by
    obtain ⟨κ, ω'⟩ := ω
    exact norm_birth_le_of_good hP (by omega) hA κ hg

/-- The marginal of a product law. -/
lemma P_pi_apply {ι : Type*} [Fintype ι] [DecidableEq ι] {S : ι → Type*} [∀ i, Fintype (S i)]
    (μ : ∀ i, FinLaw (S i)) (i : ι) (Q : S i → Prop) :
    (FinLaw.pi μ).P {β | Q (β i)} = (μ i).P {x | Q x} := by
  classical
  rw [FinLaw.P_eq_E, FinLaw.P_eq_E]
  exact FinLaw.E_pi_apply μ i (fun x => if x ∈ {x | Q x} then 1 else 0)

/-- The bad-input probability of a node of any internal height, from the fixed-trial bound. -/
lemma P_bad_le_of_IH {k : ℕ}
    (IHF : ∀ j < k, ∀ A : Mat sh (j + 1), P.Adm (j + 1) A → ∀ κ,
      (kidsLaw D j (tgt D j A κ)).P {ω | ¬ Good D P j A κ ω} ≤ pf P (j + 1)) :
    ∀ h, 1 ≤ h → h ≤ k → ∀ A : Mat sh h, P.Adm h A →
      (law D h A).P {x | ¬ GoodS D P h A x} ≤ pf P h
  | 0, h1, _, _, _ => absurd h1 (by omega)
  | j + 1, _, hjk, A, hA => P_not_goodS_le j A (IHF j (by omega) A hA)

/-- The bad-input probability at a position below, averaged over the pilot data above it. -/
lemma P_pos_bad (hP : Hyp D P) {k : ℕ} (hk : k < P.L)
    (IHF : ∀ j < k, ∀ A : Mat sh (j + 1), P.Adm (j + 1) A → ∀ κ,
      (kidsLaw D j (tgt D j A κ)).P {ω | ¬ Good D P j A κ ω} ≤ pf P (j + 1))
    {g : ℕ} (hgk : g < k) (T : Cell sh k → Mat sh k) (hT : ∀ c, P.Adm k (T c))
    (p : Pos sh g k) :
    (kidsLaw D k T).P
        {ω | ¬ GoodS D P (bh g k) (inp D g k T (topOf g k ω) p) (botOf g k ω p)} ≤ pf P k := by
  refine P_kidsLaw_le D g k hgk.le T _ fun τ => ?_
  have hev : {β | join g k hgk.le τ β ∈
      {ω | ¬ GoodS D P (bh g k) (inp D g k T (topOf g k ω) p) (botOf g k ω p)}} =
      {β | ¬ GoodS D P (bh g k) (inp D g k T τ p) (β p)} := by
    ext β
    simp only [Set.mem_setOf_eq, topOf_join, botOf_join]
  rw [hev]
  unfold subLaw
  rw [P_pi_apply (fun p => law D (bh g k) (inp D g k T τ p)) p
    (fun x => ¬ GoodS D P (bh g k) (inp D g k T τ p) x)]
  have hb1 : 1 ≤ bh g k := by rw [bh_eq]; omega
  have hbk : bh g k ≤ k := by rw [bh_eq]; omega
  exact (P_bad_le_of_IH IHF (bh g k) hb1 hbk _ (adm_inp hP g k hgk.le hk T hT τ p)).trans
    (pf_mono P hbk)

/-- At a late height, the node at a position below keeps its last allowed trial with probability
at most `e^{-2n²}`. -/
lemma P_pos_forced (hP : Hyp D P) {g k : ℕ} (hgk : g < k) (hE : bh g k < P.hE)
    (T : Cell sh k → Mat sh k) (p : Pos sh g k) :
    (kidsLaw D k T).P {ω | ¬ FreeS sh (bh g k) (botOf g k ω p)} ≤
      Real.exp (-2 * (P.n : ℝ) ^ 2) := by
  refine P_kidsLaw_le D g k hgk.le T _ fun τ => ?_
  have hev : {β | join g k hgk.le τ β ∈ {ω | ¬ FreeS sh (bh g k) (botOf g k ω p)}} =
      {β | ¬ FreeS sh (bh g k) (β p)} := by
    ext β
    simp only [Set.mem_setOf_eq, botOf_join]
  rw [hev]
  unfold subLaw
  rw [P_pi_apply (fun p => law D (bh g k) (inp D g k T τ p)) p
    (fun x => ¬ FreeS sh (bh g k) x)]
  have hb1 : 1 ≤ bh g k := by rw [bh_eq]; omega
  exact P_not_freeS_le hP (bh g k) hb1 hE _

/-- Reindexing sums over gaps by heights. -/
lemma sum_gap_reflect (k : ℕ) (q : ℕ → Prop) [DecidablePred q] (F : ℕ → ℝ) :
    ∑ g ∈ (Finset.range k).filter (fun g => q (bh g k)), F (bh g k) =
      ∑ h ∈ (Finset.Ico 1 (k + 1)).filter q, F h := by
  refine Finset.sum_nbij' (fun g => k - g) (fun h => k - h) ?_ ?_ ?_ ?_ ?_
  · intro g hg
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_range, Finset.mem_Ico] at hg ⊢
    rw [bh_eq] at hg
    exact ⟨⟨by omega, by omega⟩, hg.2⟩
  · intro h hh
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_range, Finset.mem_Ico] at hh ⊢
    rw [bh_eq]
    refine ⟨by omega, ?_⟩
    rw [show k - (k - h) = h by omega]
    exact hh.2
  · intro g hg
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_range] at hg
    omega
  · intro h hh
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_Ico] at hh
    omega
  · intro g _
    rw [bh_eq]

lemma filter_Ico_early (k hE : ℕ) :
    (Finset.Ico 1 (k + 1)).filter (fun h => hE ≤ h) = Finset.Ico (max hE 1) (k + 1) := by
  ext h; simp only [Finset.mem_filter, Finset.mem_Ico]; omega

lemma filter_Ico_late (k hE : ℕ) :
    (Finset.Ico 1 (k + 1)).filter (fun h => h < hE) = Finset.Ico 1 (min hE (k + 1)) := by
  ext h; simp only [Finset.mem_filter, Finset.mem_Ico]; omega

end Graded.Sec5
