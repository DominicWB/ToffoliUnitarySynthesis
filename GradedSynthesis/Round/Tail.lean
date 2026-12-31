import GradedSynthesis.Round.Prob

/-!
# Tails, the union bound and the combined rounding estimate (Section 5.5)

* Under the hypotheses of `node_tail`, including `Uni`, positive node scale, the scale identities and `0 < g ≤ λ₀/(64√b)`, `P{‖X‖ > λ/8} ≤ e^{-z}` at an internal node of dimension `z` (Eq. (145)).
* Under the hypotheses of `P_bad_le` with that grid and positive scales, the probability that `‖X‖ ≤ λ/8` fails somewhere below a node is at most `fl h`,
  where `fl 0 = 0` and `fl (h + 1) = e^{-z_{h+1}} + R_h² fl h` (the sum over internal nodes of
  `e^{-z}`).
* `root_within`: under `Scales` at height `1 ≤ h ≤ K` on the same grid, for a fixed tree with unitary bases and the operator
  envelopes, a fresh independent leaf draw gives an actual block within `λ/4` of the target with
  probability at least `1 - fl`.
-/

open Matrix
open scoped Matrix.Norms.L2Operator

namespace Graded

namespace Round

open Sec5

variable {sh : Shape} {cb : ℕ → ℕ}

lemma P_pi_apply' {ι : Type*} [Fintype ι] [DecidableEq ι] {S : ι → Type*} [∀ i, Fintype (S i)]
    (μ : ∀ i, FinLaw (S i)) (i : ι) (Q : S i → Prop) :
    (FinLaw.pi μ).P {β | Q (β i)} = (μ i).P {x | Q x} := by
  classical
  rw [FinLaw.P_eq_E, FinLaw.P_eq_E]
  exact FinLaw.E_pi_apply μ i (fun x => if x ∈ {x | Q x} then 1 else 0)

lemma P_add_compl {Ω : Type*} [Fintype Ω] (μ : FinLaw Ω) (s : Set Ω) : μ.P s + μ.P sᶜ = 1 := by
  classical
  simp only [FinLaw.P_eq_sum]
  rw [← Finset.sum_add_distrib, ← μ.sum_one]
  refine Finset.sum_congr rfl fun ω _ => ?_
  by_cases h : ω ∈ s
  · rw [if_pos h, if_neg (Set.notMem_compl_iff.2 h), add_zero]
  · rw [if_neg h, if_pos (Set.mem_compl h), zero_add]

/-- `|w| ≤ √2 u` when both parts of `w` are below `u`. -/
lemma norm_le_of_parts {w : ℂ} {u : ℝ} (hre : |w.re| < u) (him : |w.im| < u) :
    ‖w‖ ≤ Real.sqrt 2 * u := by
  have hu : 0 ≤ u := (abs_nonneg _).trans hre.le
  have h1 : ‖w‖ ^ 2 ≤ (Real.sqrt 2 * u) ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply, mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    have a1 : w.re * w.re ≤ u ^ 2 := by
      have := sq_le_sq' (neg_le_of_abs_le hre.le) (le_of_abs_le hre.le); nlinarith
    have a2 : w.im * w.im ≤ u ^ 2 := by
      have := sq_le_sq' (neg_le_of_abs_le him.le) (le_of_abs_le him.le); nlinarith
    linarith
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) (by norm_num)).1 h1

lemma exp_arg (lam z : ℝ) (hl : lam ≠ 0) (hz : z ≠ 0) :
    -((3 * lam / (32 * Real.sqrt 2)) ^ 2) / (2 * (lam ^ 2 / (4 * 64 ^ 2 * z))) = -(36 * z) := by
  rw [div_pow, mul_pow, mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  field_simp
  ring

variable {g : ℝ} {al lamH : ℕ → ℝ}

/-- Under the hypotheses of `node_tail`, including `Uni`, the scale conditions and `0 < g ≤ λ₀/(64√b)`, at an internal node of dimension `z`, `P{‖X‖ > λ/8} ≤ e^{-z}`. -/
theorem node_tail (hg : 0 < g) (hgl : g ≤ lamH 0 / (64 * Real.sqrt sh.b)) {h : ℕ}
    (hm : ∀ h' < h + 1, al h' * Real.sqrt (sh.R h') * lamH h' = lamH (h' + 1))
    (hl : 0 < lamH (h + 1)) (B : Bases sh cb (h + 1)) (A : Mat sh (h + 1)) (hU : Uni (h + 1) B) :
    (law g al (h + 1) B A).P {ω | ¬ ‖lx g al (h + 1) B A ω‖ ≤ lamH (h + 1) / 8} ≤
      Real.exp (-(sh.dim (h + 1) : ℝ)) := by
  classical
  set ι := Ix sh (h + 1)
  set z : ℕ := sh.dim (h + 1) with hz
  have hcard : Fintype.card ι = z := card_Ix sh (h + 1)
  have hz1 : 1 ≤ z := dim_pos sh (h + 1)
  set lam := lamH (h + 1)
  set μ := law g al (h + 1) B A
  set u : ℝ := 3 * lam / (32 * Real.sqrt 2) with hu
  set v : ℝ := vH sh lamH (h + 1) with hv
  have hs2 : 0 < Real.sqrt 2 := by positivity
  have hu0 : 0 ≤ u := by positivity
  have hzpos : (0 : ℝ) < z := by exact_mod_cast hz1
  have hv0 : 0 < v := by
    rw [hv]; unfold vH; positivity
  -- the bad event lies in a finite union of test events
  let N := (DAux.netSet ι)
  let E : N × N → Set (Om sh (h + 1)) := fun p =>
    {ω | u ≤ |(tst (lx g al (h + 1) B A ω) (DAux.netVec ι p.1.1) (DAux.netVec ι p.2.1)).re|} ∪
    {ω | u ≤ |(tst (lx g al (h + 1) B A ω) (DAux.netVec ι p.1.1) (DAux.netVec ι p.2.1)).im|}
  have hsub : {ω | ¬ ‖lx g al (h + 1) B A ω‖ ≤ lam / 8} ⊆ ⋃ p, E p := by
    intro ω hω
    by_contra hnot
    simp only [Set.mem_iUnion, not_exists] at hnot
    apply hω
    have hτ : 0 ≤ Real.sqrt 2 * u := by positivity
    have hnet := DAux.opNorm_le_of_netSet_sharp (by rw [hcard]; exact hz1)
      (lx g al (h + 1) B A ω) hτ fun t₁ ht₁ t₂ ht₂ => by
        have hp := hnot (⟨t₁, ht₁⟩, ⟨t₂, ht₂⟩)
        simp only [E, Set.mem_union, Set.mem_setOf_eq, not_or, not_le] at hp
        exact norm_le_of_parts hp.1 hp.2
    have e : 4 / 3 * (Real.sqrt 2 * u) = lam / 8 := by
      rw [hu]; field_simp; ring
    rw [e] at hnet
    exact hnet
  -- each test event is rare
  have hnv : ∀ t ∈ N, nsq (DAux.netVec ι t) ≤ 1 := by
    intro t ht
    have := (Finset.mem_filter.1 ht).2.2
    unfold nsq
    refine le_trans (le_of_eq ?_) this
    exact Finset.sum_congr rfl fun i _ => (Complex.normSq_eq_norm_sq _).symm
  have hexp : 2 * Real.exp (-(u ^ 2) / (2 * v)) = 2 * Real.exp (-(36 * (z : ℝ))) := by
    congr 2
    rw [hu, hv]
    unfold vH
    rw [← hz]
    exact exp_arg lam z hl.ne' hzpos.ne'
  have hE : ∀ p, μ.P (E p) ≤ 4 * Real.exp (-(36 * (z : ℝ))) := by
    intro p
    obtain ⟨hre, him⟩ := subG_lx (cb := cb) (al := al) hg hgl (h + 1) hm B A hU
      (DAux.netVec ι p.1.1) (DAux.netVec ι p.2.1)
    have hle : vH sh lamH (h + 1) * nsq (DAux.netVec ι p.1.1) * nsq (DAux.netVec ι p.2.1) ≤ v := by
      have h1 := hnv _ p.1.2
      have h2 := hnv _ p.2.2
      have h3 := nsq_nonneg (DAux.netVec ι p.1.1)
      have h4 := nsq_nonneg (DAux.netVec ι p.2.1)
      calc vH sh lamH (h + 1) * nsq (DAux.netVec ι p.1.1) * nsq (DAux.netVec ι p.2.1)
          ≤ v * 1 * 1 := by gcongr
        _ = v := by ring
    have t1 := (hre.mono hle).abs_tail hu0 hv0
    have t2 := (him.mono hle).abs_tail hu0 hv0
    rw [hexp] at t1 t2
    calc μ.P (E p) ≤ μ.P _ + μ.P _ := FinLaw.P_union_two μ _ _
      _ ≤ 2 * Real.exp (-(36 * (z : ℝ))) + 2 * Real.exp (-(36 * (z : ℝ))) := add_le_add t1 t2
      _ = 4 * Real.exp (-(36 * (z : ℝ))) := by ring
  have hN : (Fintype.card (N × N) : ℝ) ≤ 2 ^ (40 * z) := by
    rw [Fintype.card_prod, Fintype.card_coe]
    have := DAux.card_netSet_le ι
    rw [hcard] at this
    have h2 : (N.card : ℝ) ≤ 2 ^ (20 * z) := by exact_mod_cast this
    calc ((N.card * N.card : ℕ) : ℝ) = (N.card : ℝ) * N.card := by push_cast; ring
      _ ≤ 2 ^ (20 * z) * 2 ^ (20 * z) := by gcongr
      _ = 2 ^ (40 * z) := by rw [← pow_add]; ring_nf
  calc μ.P {ω | ¬ ‖lx g al (h + 1) B A ω‖ ≤ lam / 8}
      ≤ μ.P (⋃ p, E p) := FinLaw.P_mono μ hsub
    _ ≤ ∑ p, μ.P (E p) := FinLaw.P_union_le μ E
    _ ≤ ∑ _p : N × N, 4 * Real.exp (-(36 * (z : ℝ))) := Finset.sum_le_sum fun p _ => hE p
    _ = (Fintype.card (N × N) : ℝ) * (4 * Real.exp (-(36 * (z : ℝ)))) := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    _ ≤ 2 ^ (40 * z) * (4 * Real.exp (-(36 * (z : ℝ)))) := by gcongr
    _ = 4 * (2 : ℝ) ^ (40 * z) * Real.exp (-(36 * (z : ℝ))) := by ring
    _ ≤ 4 * (9 : ℝ) ^ (4 * z) * Real.exp (-(16 * (z : ℝ))) := net_union_netSet_le z
    _ ≤ Real.exp (-(z : ℝ)) := net_union_le hz1

variable (sh) in
/-- The union bound over the internal nodes of a subtree: `fl 0 = 0` and
`fl (h + 1) = e^{-z_{h+1}} + R_h² fl h`. -/
noncomputable def fl : ℕ → ℝ
  | 0 => 0
  | h + 1 => Real.exp (-(sh.dim (h + 1) : ℝ)) + (sh.R h : ℝ) ^ 2 * fl h

/-- Under the hypotheses of `P_bad_le`, including `Uni`, `h ≤ K`, positive compatible scales and `0 < g ≤ λ₀/(64√b)`, the probability that `‖X‖ ≤ λ/8` fails at some internal node is at most
`fl h`. -/
theorem P_bad_le (hg : 0 < g) (hgl : g ≤ lamH 0 / (64 * Real.sqrt sh.b)) (K : ℕ)
    (hm : ∀ h' < K, al h' * Real.sqrt (sh.R h') * lamH h' = lamH (h' + 1))
    (hl : ∀ h ≤ K, 0 < lamH h) :
    ∀ h ≤ K, ∀ (B : Bases sh cb h) (A : Mat sh h), Uni h B →
      (law g al h B A).P {ω | ¬ Good g al lamH h B A ω} ≤ fl sh h := by
  intro h
  induction h with
  | zero =>
    intro _ B A _
    have : {ω : Om sh 0 | ¬ Good g al lamH 0 B A ω} = ∅ := by
      ext ω; simp [Good]
    rw [this]
    simp [FinLaw.P_eq_sum, fl]
  | succ h ih =>
    intro hK B A hU
    have hsub : {ω : Om sh (h + 1) | ¬ Good g al lamH (h + 1) B A ω} ⊆
        {ω | ¬ ‖lx g al (h + 1) B A ω‖ ≤ lamH (h + 1) / 8} ∪
          ⋃ c : Cell sh h, {ω : Om sh (h + 1) | ¬ Good g al lamH h (B.2 c) (tgt al B.1 A c) (ω c)} := by
      intro ω hω
      simp only [Set.mem_setOf_eq, Good, not_and_or, not_forall] at hω
      rcases hω with h1 | ⟨c, hc⟩
      · exact Or.inl h1
      · exact Or.inr (Set.mem_iUnion.2 ⟨c, hc⟩)
    have hnode := node_tail (cb := cb) hg hgl (fun h' hh' => hm h' (by omega)) (hl _ hK) B A hU
    have hkids : ∀ c : Cell sh h, (law g al (h + 1) B A).P
        {ω : Om sh (h + 1) | ¬ Good g al lamH h (B.2 c) (tgt al B.1 A c) (ω c)} ≤ fl sh h := by
      intro c
      have e := P_pi_apply' (fun c : Cell sh h => law g al h (B.2 c) (tgt al B.1 A c)) c
        (fun x => ¬ Good g al lamH h (B.2 c) (tgt al B.1 A c) x)
      change (FinLaw.pi fun c : Cell sh h => law g al h (B.2 c) (tgt al B.1 A c)).P _ ≤ _
      rw [e]
      exact ih (by omega) (B.2 c) _ (hU.2.2 c)
    calc (law g al (h + 1) B A).P {ω | ¬ Good g al lamH (h + 1) B A ω}
        ≤ (law g al (h + 1) B A).P _ := FinLaw.P_mono _ hsub
      _ ≤ (law g al (h + 1) B A).P {ω | ¬ ‖lx g al (h + 1) B A ω‖ ≤ lamH (h + 1) / 8} +
          (law g al (h + 1) B A).P (⋃ c : Cell sh h,
            {ω : Om sh (h + 1) | ¬ Good g al lamH h (B.2 c) (tgt al B.1 A c) (ω c)}) :=
          FinLaw.P_union_two _ _ _
      _ ≤ Real.exp (-(sh.dim (h + 1) : ℝ)) + ∑ c : Cell sh h, (law g al (h + 1) B A).P
            {ω : Om sh (h + 1) | ¬ Good g al lamH h (B.2 c) (tgt al B.1 A c) (ω c)} :=
          add_le_add hnode (FinLaw.P_union_le _ _)
      _ ≤ Real.exp (-(sh.dim (h + 1) : ℝ)) + ∑ _c : Cell sh h, fl sh h := by
          gcongr with c; exact hkids c
      _ = fl sh (h + 1) := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
          simp only [fl, Fintype.card_prod, Fintype.card_fin]
          push_cast
          ring

/-- With `Scales`, `h + 1 ≤ K` and `0 < g ≤ λ₀/(64√b)`, for unitary bases and the operator envelopes at
every internal node, a fresh independent leaf draw gives an actual block within `λ/4` of the
target with probability at least `1 - fl`. -/
theorem root_within {aH tH : ℕ → ℝ} {K : ℕ} (hS : Scales sh cb al lamH aH tH K)
    (hg : 0 < g) (hgl : g ≤ lamH 0 / (64 * Real.sqrt sh.b)) {h : ℕ} (hK : h + 1 ≤ K)
    (B : Bases sh cb (h + 1)) (A : Mat sh (h + 1)) (hF : Fixed al aH (h + 1) B A) :
    1 - fl sh (h + 1) ≤
      (law g al (h + 1) B A).P {ω | ‖blk g al (h + 1) B A ω - A‖ ≤ lamH (h + 1) / 4} := by
  have hbad := P_bad_le (cb := cb) hg hgl K hS.al_mul hS.lam_pos (h + 1) hK B A hF.uni
  have hsub : {ω | Good g al lamH (h + 1) B A ω} ⊆
      {ω | ‖blk g al (h + 1) B A ω - A‖ ≤ lamH (h + 1) / 4} :=
    fun ω hω => det_block hS hK B A ω hF hω
  have hc := P_add_compl (law g al (h + 1) B A) {ω | Good g al lamH (h + 1) B A ω}
  have e : {ω | Good g al lamH (h + 1) B A ω}ᶜ = {ω | ¬ Good g al lamH (h + 1) B A ω} := rfl
  rw [e] at hc
  have := FinLaw.P_mono (law g al (h + 1) B A) hsub
  linarith

end Round

end Graded
