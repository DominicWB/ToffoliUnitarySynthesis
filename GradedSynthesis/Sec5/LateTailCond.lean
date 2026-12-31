import GradedSynthesis.Sec5.LateTail

/-!
# The conditional late-depth tail, as the description states it

The late-depth tail of the construction with a cubic amplification step
(docs/CUBIC_CONSTRUCTION.md), with `C₆ = 6`, under `Hyp D P` and for `g < k < L`. Fix the pilot data
strictly above the birth height: the top part `τ` at gap `g`. Given `τ`, the transports `L_p, R_p`
are fixed and the data below has the law `subLaw D g k T τ` (the product of the subtree laws,
`Sec5/Split.lean`). For every `K ≥ 0` and every family `Z_p`, one per position, of functions of that
data which is independent and centred under `subLaw D g k T τ` and has `‖Z_p‖ ≤ Kδ`, the transported
sum satisfies
`ℙ{‖S‖ > 6n · K p √m₀ δ | τ} ≤ e^{-3n²}` (`late_tail_cond`).

The proof is Tropp's matrix Hoeffding inequality (`tropp_rect`, proved from the
published input `tropp_hoeffding`), not the Gaussian trace moments of the description.
`late_tail` is the average of this bound over `τ` for the
virtual births of the sampler (functions of the disjoint subtrees, `K = 10`):
`late_tail_of_cond` derives the statement of `late_tail` from `late_tail_cond` in this way.
-/

open Matrix
open scoped Matrix.Norms.L2Operator

namespace Graded.Sec5

variable {sh : Shape} {D : Data sh} {P : Par sh}

/-- **Conditional late tail** (`C₆ = 6`): under `Hyp D P` and for `g < k < L`, given
the pilot data `τ` strictly above the birth height and for every `K ≥ 0`, any family `Z_p`
of matrices that is independent and centred under the law
given `τ` and has `‖Z_p‖ ≤ Kδ` has transported sum above `6n · K p √m₀ δ` with probability at
most `e^{-3n²}`. -/
theorem late_tail_cond (hP : Hyp D P) {g k : ℕ} (hgk : g < k) (hk : k < P.L)
    (T : Cell sh k → Mat sh k) (τ : Top sh g k)
    (Z : Pos sh g k → (Pos sh g k → Samp sh (bh g k)) → Mat sh (bh g k)) {K : ℝ} (hK : 0 ≤ K)
    (hI : (subLaw D g k T τ).Indep Z) (hE : ∀ p, (subLaw D g k T τ).EM (Z p) = 0)
    (hZ : ∀ p β, ‖Z p β‖ ≤ K * D.δ (bh g k)) :
    (subLaw D g k T τ).P {β | 6 * P.n * (K * sc D g k * Real.sqrt (m0 sh g k) * D.δ (bh g k)) <
      ‖∑ p, ((sc D g k : ℝ) : ℂ) • (trL D g k T τ p * Z p β * (trR D g k T τ p)ᴴ)‖} ≤
      Real.exp (-(3 * (P.n : ℝ) ^ 2)) := by
  have hhL : bh g k ≤ P.L := by rw [bh_eq]; omega
  have hsc := sc_pos hP.ς_pos g k
  have hδ : 0 < D.δ (bh g k) := by
    obtain ⟨h', hh'⟩ : ∃ h', bh g k = h' + 1 := ⟨bh g k - 1, by rw [bh_eq]; omega⟩
    rw [hh']; exact hP.δ_pos h' (by omega)
  have hm0 : 0 < m0 sh g k := by
    have := dim_eq_m0_mul (sh := sh) g k hgk.le
    rcases Nat.eq_zero_or_pos (m0 sh g k) with h0 | h0
    · rw [h0, zero_mul] at this; exact absurd this (dim_pos sh _).ne'
    · exact h0
  set σ : ℝ := sc D g k with hσ
  set Lt := trL D g k T τ with hLt
  set Rt := trR D g k T τ with hRt
  rcases hK.eq_or_lt with hK0 | hKpos
  · -- `K = 0`: every `Z_p` vanishes and the event is empty
    subst hK0
    have hev : {β : Pos sh g k → Samp sh (bh g k) | 6 * P.n * (0 * σ *
        Real.sqrt (m0 sh g k) * D.δ (bh g k)) <
          ‖∑ p, ((σ : ℝ) : ℂ) • (Lt p * Z p β * (Rt p)ᴴ)‖} = ∅ := by
      ext β
      have h0 : ∀ p, Z p β = 0 := fun p =>
        norm_le_zero_iff.mp ((hZ p β).trans (by rw [zero_mul]))
      simp [h0]
    rw [hev, P_empty]
    positivity
  set c : ℝ := σ * (K * D.δ (bh g k)) with hc
  have hc0 : 0 < c := by positivity
  set M : Pos sh g k → (Pos sh g k → Samp sh (bh g k)) → Mat sh (k + 1) :=
    fun p β => ((σ : ℝ) : ℂ) • (Lt p * Z p β * (Rt p)ᴴ) with hM
  have hind : (subLaw D g k T τ).Indep M :=
    hI.comp (fun p (A : Mat sh (bh g k)) => ((σ : ℝ) : ℂ) • (Lt p * A * (Rt p)ᴴ))
  have hcen : ∀ p, Centred (subLaw D g k T τ) (M p) := by
    intro p
    show (subLaw D g k T τ).EM (fun β => ((σ : ℝ) : ℂ) • (Lt p * Z p β * (Rt p)ᴴ)) = 0
    rw [FinLaw.EM_smul, FinLaw.EM_mul_right, FinLaw.EM_mul_left, hE p, Matrix.mul_zero,
      Matrix.zero_mul, smul_zero]
  have hL := trL_isometry hP.unit g k T τ
  have hR := trR_isometry hP.unit g k T τ
  have hsP : ∑ p, ((c ^ 2 : ℝ) : ℂ) • (Lt p * (Lt p)ᴴ) =
      (((c ^ 2 * m0 sh g k : ℝ)) : ℂ) • 1 := by
    rw [← Finset.smul_sum, sum_trL_mul_conj hP.unit g k hgk.le T τ, smul_smul]
    push_cast; ring_nf
  have hsQ : ∑ p, ((c ^ 2 : ℝ) : ℂ) • (Rt p * (Rt p)ᴴ) =
      (((c ^ 2 * m0 sh g k : ℝ)) : ℂ) • 1 := by
    rw [← Finset.smul_sum, sum_trR_mul_conj hP.unit g k hgk.le T τ, smul_smul]
    push_cast; ring_nf
  have hs0 : 0 < c ^ 2 * m0 sh g k := by positivity
  have hthr : 0 ≤ 6 * P.n * (K * σ * Real.sqrt (m0 sh g k) * D.δ (bh g k)) := by
    positivity
  have key := tropp_rect (subLaw D g k T τ) M hind hcen (fun _ => c) (fun _ => hc0.le)
    (fun p => Lt p * (Lt p)ᴴ) (fun p => Rt p * (Rt p)ᴴ)
    (fun p => isHermitian_mul_conj _) (fun p => proj_idem (hL p))
    (fun p => isHermitian_mul_conj _) (fun p => proj_idem (hR p))
    (fun p β _ x => envelope_left (hL p) (hR p) (hZ p β) x)
    (fun p β _ y => envelope_right (hL p) (hR p) (hZ p β) y)
    hs0 hsP hsQ hthr
  refine key.trans ?_
  have hexpo : -((6 * P.n * (K * σ * Real.sqrt (m0 sh g k) * D.δ (bh g k))) ^ 2) /
      (8 * (c ^ 2 * (m0 sh g k : ℝ))) = -(9 / 2 * (P.n : ℝ) ^ 2) := by
    rw [hc, mul_pow, mul_pow, mul_pow, mul_pow, mul_pow, mul_pow, mul_pow,
      Real.sq_sqrt (by positivity)]
    field_simp
    ring
  rw [hexpo, card_Ix]
  have hd : (sh.dim (k + 1) : ℝ) ≤ 2 ^ P.n := by
    have h1 : sh.dim (k + 1) ≤ sh.dim P.L := dim_mono (by omega)
    exact_mod_cast h1.trans hP.dim_le
  exact late_numeric hP.n_ge hd

/-- `late_tail` from `late_tail_cond`, under `Hyp D P` and for `g < k < L`: the virtual births
(functions of the disjoint subtrees, `K = 10`) at each value of the pilot data above, averaged
over that pilot data. -/
theorem late_tail_of_cond (hP : Hyp D P) {g k : ℕ} (hgk : g < k) (hk : k < P.L)
    (T : Cell sh k → Mat sh k) :
    (kidsLaw D k T).P {ω | lateThr D P g k < ‖lateSum D g k T ω‖} ≤
      Real.exp (-(3 * (P.n : ℝ) ^ 2)) := by
  have hh1 : 1 ≤ bh g k := by rw [bh_eq]; omega
  have hhL : bh g k ≤ P.L := by rw [bh_eq]; omega
  refine P_kidsLaw_le D g k hgk.le T _ fun τ => ?_
  have hev : {β | join g k hgk.le τ β ∈ {ω | lateThr D P g k < ‖lateSum D g k T ω‖}} =
      {β | 6 * P.n * (10 * sc D g k * Real.sqrt (m0 sh g k) * D.δ (bh g k)) <
        ‖∑ p, ((sc D g k : ℝ) : ℂ) • (trL D g k T τ p *
          (fun p β => vbirth D (bh g k) (inp D g k T τ p) (β p)) p β *
            (trR D g k T τ p)ᴴ)‖} := by
    ext β
    simp only [Set.mem_setOf_eq, lateSum, lateThr, topOf_join, botOf_join]
  rw [hev]
  refine late_tail_cond hP hgk hk T τ _ (by norm_num)
    ((FinLaw.indep_pi _).comp fun p ω => vbirth D (bh g k) (inp D g k T τ p) ω)
    (fun p => ?_) (fun p β => norm_vbirth_le_ten hP hh1 hhL _ (β p))
  show (subLaw D g k T τ).EM (fun β => vbirth D (bh g k) (inp D g k T τ p) (β p)) = 0
  rw [subLaw, EM_pi_apply (fun p => law D (bh g k) (inp D g k T τ p)) p
    (vbirth D (bh g k) (inp D g k T τ p))]
  exact E_vbirth D (bh g k) (inp D g k T τ p)

end Graded.Sec5
