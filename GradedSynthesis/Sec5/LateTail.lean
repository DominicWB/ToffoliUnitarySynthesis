import GradedSynthesis.Sec5.LeafTail
import GradedSynthesis.Prob.Tropp

/-!
# Errors born at one late depth: Tropp's matrix Hoeffding given the pilot data above

This is the late-depth tail of the construction with a cubic amplification step
(docs/CUBIC_CONSTRUCTION.md).

For terms born at a common internal height `h = k - g` below a node of height `k + 1`, condition
only on the pilot data **strictly above** that height (the top part at gap `g`). Then all
transports `L_p, R_p` are fixed, and the subtrees at the positions are independent with the laws
of their (fixed) prescribed targets (`subLaw`, `Sec5/Split.lean`). The virtual births `Z_v`
(`vbirth`) of the sampler are functions of disjoint subtrees, hence conditionally independent;
they are **exactly centred** given the prescribed targets (`E_vbirth`, the cancellation of
`Prob/Sampler.lean`), with no truncation and no residual mean; and `‖Z_v‖ ≤ 3δ ≤ 10δ`
(`norm_vbirth_le_ten`). The Hermitian dilations `H_v` of `p L_v Z_v R_vᴴ` satisfy
`H_v² ≼ p²(10δ)² diag(L_v L_vᴴ, R_v R_vᴴ)`, whose sum is `a² I` with `a = 10 p √m₀ δ`, by
`∑ L_v L_vᴴ = m₀ I` (`sum_trL_mul_conj`). Tropp's matrix Hoeffding inequality (`tropp_rect`, the
published input) then gives

`ℙ{‖S_{wj}‖ > 6n · a | pilot data above depth j} ≤ 2z e^{-9n²/2} ≤ e^{-3n²}`  (`late_tail`).
-/

open Matrix
open scoped Matrix.Norms.L2Operator

namespace Graded.Sec5

variable {sh : Shape} {D : Data sh} {P : Par sh}

/-- The virtual birth of a node of height `h ≥ 1` has norm at most `10δ` (indeed `3δ`). -/
lemma norm_vbirth_le_ten (hP : Hyp D P) : ∀ {h : ℕ}, 1 ≤ h → h ≤ P.L → ∀ (A : Mat sh h)
    (ω : Samp sh h), ‖vbirth D h A ω‖ ≤ 10 * D.δ h
  | 0, h1, _, _, _ => absurd h1 (by omega)
  | k + 1, _, hL, A, ω => by
    have hδ := hP.δ_pos k (by omega)
    exact (norm_vbirth_le D hδ.le (hP.clip_le k (by omega)) A ω).trans (by linarith)

/-- Admissibility propagates from the children to all positions below. -/
lemma adm_inp (hP : Hyp D P) : ∀ (g k : ℕ), g ≤ k → k < P.L → ∀ (T : Cell sh k → Mat sh k),
    (∀ c, P.Adm k (T c)) → ∀ τ p, P.Adm (bh g k) (inp D g k T τ p)
  | 0, _, _, _, _, hT, _, c => hT c
  | _ + 1, 0, h, _, _, _, _, _ => absurd h (by omega)
  | g + 1, k + 1, h, hk, T, hT, τ, p =>
    adm_inp hP g k (by omega) (by omega) _
      (fun c' => hP.adm_child k (by omega) (T p.1) (hT p.1) (τ p.1).1 c') (τ p.1).2 p.2

/-! ### The projection envelopes -/

lemma isHermitian_mul_conj {m n : Type*} [Fintype n] (L : Matrix m n ℂ) :
    (L * Lᴴ).IsHermitian := Matrix.isHermitian_mul_conjTranspose_self L

lemma proj_idem {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n] {L : Matrix m n ℂ}
    (hL : Lᴴ * L = 1) : L * Lᴴ * (L * Lᴴ) = L * Lᴴ := by
  rw [Matrix.mul_assoc, ← Matrix.mul_assoc Lᴴ, hL, Matrix.one_mul]

lemma sumSq_proj {m n : Type*} [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]
    {L : Matrix m n ℂ} (hL : Lᴴ * L = 1) (x : m → ℂ) :
    ∑ j, ‖((L * Lᴴ) *ᵥ x) j‖ ^ 2 = ∑ j, ‖(Lᴴ *ᵥ x) j‖ ^ 2 := by
  rw [← Matrix.mulVec_mulVec, sumSq_isometry_mulVec hL]

/-- The envelope `‖(pLZRᴴ)ᴴ x‖ ≤ p c ‖L L ᴴ x‖` for isometries `L, R` and `‖Z‖ ≤ c`. -/
lemma envelope_left {m n : Type*} [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]
    {L R : Matrix m n ℂ} (hL : Lᴴ * L = 1) (hR : Rᴴ * R = 1) {Z : Matrix n n ℂ} {c s : ℝ}
    (hZ : ‖Z‖ ≤ c) (x : m → ℂ) :
    ∑ j, ‖((((s : ℝ) : ℂ) • (L * Z * Rᴴ))ᴴ *ᵥ x) j‖ ^ 2 ≤
      (s * c) ^ 2 * ∑ j, ‖((L * Lᴴ) *ᵥ x) j‖ ^ 2 := by
  rw [sumSq_proj hL]
  have e : (((s : ℝ) : ℂ) • (L * Z * Rᴴ))ᴴ *ᵥ x = ((s : ℝ) : ℂ) • (R *ᵥ (Zᴴ *ᵥ (Lᴴ *ᵥ x))) := by
    rw [Matrix.conjTranspose_smul, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
      Matrix.conjTranspose_conjTranspose, Matrix.smul_mulVec, Matrix.mulVec_mulVec,
      Matrix.mulVec_mulVec, Complex.star_def, Complex.conj_ofReal, Matrix.mul_assoc]
  rw [e]
  have h1 : ∑ j, ‖(((s : ℝ) : ℂ) • (R *ᵥ (Zᴴ *ᵥ (Lᴴ *ᵥ x)))) j‖ ^ 2 =
      s ^ 2 * ∑ j, ‖(R *ᵥ (Zᴴ *ᵥ (Lᴴ *ᵥ x))) j‖ ^ 2 := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Pi.smul_apply, smul_eq_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow,
      sq_abs]
  rw [h1, sumSq_isometry_mulVec hR]
  have h2 := sumSq_mulVec_le Zᴴ (Lᴴ *ᵥ x)
  rw [Matrix.l2_opNorm_conjTranspose] at h2
  have hc0 : 0 ≤ c := (norm_nonneg _).trans hZ
  have h3 : ‖Z‖ ^ 2 ≤ c ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hZ 2
  have h0 : 0 ≤ ∑ j, ‖(Lᴴ *ᵥ x) j‖ ^ 2 := Finset.sum_nonneg fun _ _ => by positivity
  calc s ^ 2 * ∑ j, ‖(Zᴴ *ᵥ (Lᴴ *ᵥ x)) j‖ ^ 2 ≤ s ^ 2 * (‖Z‖ ^ 2 * ∑ j, ‖(Lᴴ *ᵥ x) j‖ ^ 2) :=
        mul_le_mul_of_nonneg_left h2 (sq_nonneg s)
    _ ≤ s ^ 2 * (c ^ 2 * ∑ j, ‖(Lᴴ *ᵥ x) j‖ ^ 2) := by gcongr
    _ = (s * c) ^ 2 * ∑ j, ‖(Lᴴ *ᵥ x) j‖ ^ 2 := by ring

lemma envelope_right {m n : Type*} [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]
    {L R : Matrix m n ℂ} (hL : Lᴴ * L = 1) (hR : Rᴴ * R = 1) {Z : Matrix n n ℂ} {c s : ℝ}
    (hZ : ‖Z‖ ≤ c) (y : m → ℂ) :
    ∑ j, ‖((((s : ℝ) : ℂ) • (L * Z * Rᴴ)) *ᵥ y) j‖ ^ 2 ≤
      (s * c) ^ 2 * ∑ j, ‖((R * Rᴴ) *ᵥ y) j‖ ^ 2 := by
  rw [sumSq_proj hR]
  have e : (((s : ℝ) : ℂ) • (L * Z * Rᴴ)) *ᵥ y = ((s : ℝ) : ℂ) • (L *ᵥ (Z *ᵥ (Rᴴ *ᵥ y))) := by
    rw [Matrix.smul_mulVec, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, Matrix.mul_assoc]
  rw [e]
  have h1 : ∑ j, ‖(((s : ℝ) : ℂ) • (L *ᵥ (Z *ᵥ (Rᴴ *ᵥ y)))) j‖ ^ 2 =
      s ^ 2 * ∑ j, ‖(L *ᵥ (Z *ᵥ (Rᴴ *ᵥ y))) j‖ ^ 2 := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Pi.smul_apply, smul_eq_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow,
      sq_abs]
  rw [h1, sumSq_isometry_mulVec hL]
  have h2 := sumSq_mulVec_le Z (Rᴴ *ᵥ y)
  have h3 : ‖Z‖ ^ 2 ≤ c ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hZ 2
  have h0 : 0 ≤ ∑ j, ‖(Rᴴ *ᵥ y) j‖ ^ 2 := Finset.sum_nonneg fun _ _ => by positivity
  calc s ^ 2 * ∑ j, ‖(Z *ᵥ (Rᴴ *ᵥ y)) j‖ ^ 2 ≤ s ^ 2 * (‖Z‖ ^ 2 * ∑ j, ‖(Rᴴ *ᵥ y) j‖ ^ 2) :=
        mul_le_mul_of_nonneg_left h2 (sq_nonneg s)
    _ ≤ s ^ 2 * (c ^ 2 * ∑ j, ‖(Rᴴ *ᵥ y) j‖ ^ 2) := by gcongr
    _ = (s * c) ^ 2 * ∑ j, ‖(Rᴴ *ᵥ y) j‖ ^ 2 := by ring

/-! ### The late tail -/

/-- **Conditional late tail** (generic form): independent centred terms `σ L_p Z_p R_pᴴ` with
isometric transports, `∑ L_p L_pᴴ = ∑ R_p R_pᴴ = m₀ I` and `‖Z_p‖ ≤ z`. -/
theorem late_tail_generic {ι N : Type} [Fintype ι] [DecidableEq ι] [Fintype N] [DecidableEq N]
    {S : Type} [Fintype S] (μ : ι → FinLaw S) (Zf : ι → S → Matrix N N ℂ)
    (L R : ι → Matrix N N ℂ) {Nb : Type} [Fintype Nb] [DecidableEq Nb]
    (Lt Rt : ι → Matrix N Nb ℂ) (Zt : ι → S → Matrix Nb Nb ℂ)
    (hZf : ∀ p ω, Zf p ω = Lt p * Zt p ω * (Rt p)ᴴ)
    (hL : ∀ p, (Lt p)ᴴ * Lt p = 1) (hR : ∀ p, (Rt p)ᴴ * Rt p = 1)
    (hE : ∀ p, (μ p).EM (Zt p) = 0) {z σ : ℝ} (hσ : 0 < σ) (hz : 0 < z)
    (hZ : ∀ p ω, ‖Zt p ω‖ ≤ z) {m₀ : ℕ} (hm : 0 < m₀)
    (hsL : ∑ p, Lt p * (Lt p)ᴴ = ((m₀ : ℕ) : ℂ) • 1)
    (hsR : ∑ p, Rt p * (Rt p)ᴴ = ((m₀ : ℕ) : ℂ) • 1) {t : ℝ} (ht : 0 ≤ t) :
    (FinLaw.pi μ).P {β | t < ‖∑ p, ((σ : ℝ) : ℂ) • Zf p (β p)‖} ≤
      ((Fintype.card N : ℝ) + Fintype.card N) *
        Real.exp (-(t ^ 2) / (8 * ((σ * z) ^ 2 * m₀))) := by
  set c : ℝ := σ * z with hc
  have hc0 : 0 < c := mul_pos hσ hz
  set M : ι → (ι → S) → Matrix N N ℂ := fun p β => ((σ : ℝ) : ℂ) • Zf p (β p) with hM
  have hind : (FinLaw.pi μ).Indep M :=
    (FinLaw.indep_pi μ).comp (fun p (ω : S) => ((σ : ℝ) : ℂ) • Zf p ω)
  have hcen : ∀ p, Centred (FinLaw.pi μ) (M p) := by
    intro p
    show (FinLaw.pi μ).EM (fun β => ((σ : ℝ) : ℂ) • Zf p (β p)) = 0
    rw [EM_pi_apply μ p (fun ω => ((σ : ℝ) : ℂ) • Zf p ω), FinLaw.EM_smul]
    have hZp : Zf p = fun ω => Lt p * Zt p ω * (Rt p)ᴴ := funext (hZf p)
    rw [hZp, FinLaw.EM_mul_right, FinLaw.EM_mul_left, hE p, Matrix.mul_zero, Matrix.zero_mul,
      smul_zero]
  have hsP : ∑ p, ((c ^ 2 : ℝ) : ℂ) • (Lt p * (Lt p)ᴴ) = (((c ^ 2 * m₀ : ℝ)) : ℂ) • 1 := by
    rw [← Finset.smul_sum, hsL, smul_smul]
    push_cast; ring_nf
  have hsQ : ∑ p, ((c ^ 2 : ℝ) : ℂ) • (Rt p * (Rt p)ᴴ) = (((c ^ 2 * m₀ : ℝ)) : ℂ) • 1 := by
    rw [← Finset.smul_sum, hsR, smul_smul]
    push_cast; ring_nf
  have hs0 : 0 < c ^ 2 * m₀ := by positivity
  exact tropp_rect (FinLaw.pi μ) M hind hcen (fun _ => c) (fun _ => hc0.le)
    (fun p => Lt p * (Lt p)ᴴ) (fun p => Rt p * (Rt p)ᴴ)
    (fun p => isHermitian_mul_conj _) (fun p => proj_idem (hL p))
    (fun p => isHermitian_mul_conj _) (fun p => proj_idem (hR p))
    (fun p β _ x => by
      simp only [hM, hZf]
      exact envelope_left (hL p) (hR p) (hZ p (β p)) x)
    (fun p β _ y => by
      simp only [hM, hZf]
      exact envelope_right (hL p) (hR p) (hZ p (β p)) y)
    hs0 hsP hsQ ht

variable (D) in
/-- The transported virtual births at gap `g`. -/
noncomputable def lateSum (g k : ℕ) (T : Cell sh k → Mat sh k) (ω : Cell sh k → Samp sh k) :
    Mat sh (k + 1) :=
  ∑ p, ((sc D g k : ℝ) : ℂ) • (trL D g k T (topOf g k ω) p *
    vbirth D (bh g k) (inp D g k T (topOf g k ω) p) (botOf g k ω p) *
      (trR D g k T (topOf g k ω) p)ᴴ)

variable (D P) in
/-- The late threshold `6n · a` with `a = 10 p √m₀ δ` (`C₆ = 6`, `K = 10`). -/
noncomputable def lateThr (g k : ℕ) : ℝ :=
  6 * P.n * (10 * sc D g k * Real.sqrt (m0 sh g k) * D.δ (bh g k))

/-- The numerical step `2 z e^{-9n²/2} ≤ e^{-3n²}` for `z ≤ 2ⁿ`, `n ≥ 2`. -/
lemma late_numeric {n : ℕ} (hn : 2 ≤ n) {z : ℝ} (hz : z ≤ 2 ^ n) :
    (z + z) * Real.exp (-(9 / 2 * (n : ℝ) ^ 2)) ≤ Real.exp (-(3 * (n : ℝ) ^ 2)) := by
  have h2n : (2 : ℝ) ^ n ≤ Real.exp n := DAux.two_pow_le_exp n
  have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have h4 : (n : ℝ) + -(9 / 2 * (n : ℝ) ^ 2) ≤ -(3 * (n : ℝ) ^ 2) - 1 := by nlinarith
  have he : 2 * Real.exp (-1) ≤ 1 := by
    have := Real.exp_one_gt_d9
    rw [Real.exp_neg, mul_inv_le_iff₀ (Real.exp_pos 1)]
    linarith
  calc (z + z) * Real.exp (-(9 / 2 * (n : ℝ) ^ 2))
      ≤ (2 * Real.exp n) * Real.exp (-(9 / 2 * (n : ℝ) ^ 2)) := by
        gcongr; linarith
    _ = 2 * Real.exp ((n : ℝ) + -(9 / 2 * (n : ℝ) ^ 2)) := by rw [mul_assoc, ← Real.exp_add]
    _ ≤ 2 * Real.exp (-(3 * (n : ℝ) ^ 2) - 1) := by gcongr
    _ = 2 * Real.exp (-1) * Real.exp (-(3 * (n : ℝ) ^ 2)) := by
        rw [show -(3 * (n : ℝ) ^ 2) - 1 = -1 + -(3 * (n : ℝ) ^ 2) by ring, Real.exp_add]
        ring
    _ ≤ 1 * Real.exp (-(3 * (n : ℝ) ^ 2)) := by gcongr
    _ = Real.exp (-(3 * (n : ℝ) ^ 2)) := one_mul _

/-- **The late-depth tail**, proved from Tropp's matrix Hoeffding inequality after
conditioning on the pilot data strictly above the birth depth. -/
theorem late_tail (hP : Hyp D P) {g k : ℕ} (hgk : g < k) (hk : k < P.L)
    (T : Cell sh k → Mat sh k) :
    (kidsLaw D k T).P {ω | lateThr D P g k < ‖lateSum D g k T ω‖} ≤
      Real.exp (-(3 * (P.n : ℝ) ^ 2)) := by
  have hh1 : 1 ≤ bh g k := by rw [bh_eq]; omega
  have hhL : bh g k ≤ P.L := by rw [bh_eq]; omega
  have hsc := sc_pos hP.ς_pos g k
  have hδ : 0 < D.δ (bh g k) := by
    obtain ⟨h', hh'⟩ : ∃ h', bh g k = h' + 1 := ⟨bh g k - 1, by omega⟩
    rw [hh']; exact hP.δ_pos h' (by omega)
  have hm0 : 0 < m0 sh g k := by
    have := dim_eq_m0_mul (sh := sh) g k hgk.le
    rcases Nat.eq_zero_or_pos (m0 sh g k) with h0 | h0
    · rw [h0, zero_mul] at this; exact absurd this (dim_pos sh _).ne'
    · exact h0
  refine P_kidsLaw_le D g k hgk.le T _ fun τ => ?_
  have hev : {β | join g k hgk.le τ β ∈
      {ω | lateThr D P g k < ‖lateSum D g k T ω‖}} =
      {β | lateThr D P g k < ‖∑ p, ((sc D g k : ℝ) : ℂ) •
        ((fun p ω => trL D g k T τ p * vbirth D (bh g k) (inp D g k T τ p) ω *
          (trR D g k T τ p)ᴴ) p (β p))‖} := by
    ext β
    simp only [Set.mem_setOf_eq, lateSum, topOf_join, botOf_join]
  rw [hev]
  have hthr : 0 ≤ lateThr D P g k := by unfold lateThr; positivity
  have key := late_tail_generic (fun p => law D (bh g k) (inp D g k T τ p))
    (fun p ω => trL D g k T τ p * vbirth D (bh g k) (inp D g k T τ p) ω * (trR D g k T τ p)ᴴ)
    (fun _ => 1) (fun _ => 1) (trL D g k T τ) (trR D g k T τ)
    (fun p => vbirth D (bh g k) (inp D g k T τ p)) (fun _ _ => rfl)
    (trL_isometry hP.unit g k T τ) (trR_isometry hP.unit g k T τ)
    (fun p => E_vbirth D (bh g k) (inp D g k T τ p)) hsc
    (by positivity : (0 : ℝ) < 10 * D.δ (bh g k))
    (fun p ω => norm_vbirth_le_ten hP hh1 hhL (inp D g k T τ p) ω) hm0
    (sum_trL_mul_conj hP.unit g k hgk.le T τ) (sum_trR_mul_conj hP.unit g k hgk.le T τ) hthr
  refine key.trans ?_
  have hexpo : -(lateThr D P g k ^ 2) / (8 * ((sc D g k * (10 * D.δ (bh g k))) ^ 2 *
      (m0 sh g k : ℝ))) = -(9 / 2 * (P.n : ℝ) ^ 2) := by
    unfold lateThr
    rw [mul_pow, mul_pow, mul_pow, mul_pow, mul_pow, Real.sq_sqrt (by positivity)]
    field_simp
    ring
  rw [hexpo, card_Ix]
  have hd : (sh.dim (k + 1) : ℝ) ≤ 2 ^ P.n := by
    have h1 : sh.dim (k + 1) ≤ sh.dim P.L := dim_mono (by omega)
    exact_mod_cast h1.trans hP.dim_le
  exact late_numeric hP.n_ge hd

end Graded.Sec5
