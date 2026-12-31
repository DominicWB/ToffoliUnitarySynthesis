import GradedSynthesis.Walsh.SubHaar
import GradedSynthesis.Round.Lemma41

/-!
# One test of Appendix A (Lemma A.3) for the words (A4)

The words are relabelled onto any index set `X` by a bijection `ρ` with the basis of the `q`
qubits.

* `vec_fail`: the vector test `vstat_S(x) ≤ (1 + 1/n) b/z` fails with probability at most
  `2 (12/n²)^n` when `n⁵ ≤ b = |S|` (Markov at order `2n` on (A24) and its transfer).
* `sub_fail`: the subspace test `‖P_S V Π‖ ≤ 16 √(b/z)`, for `Π = U P_E U^†` with `|E| ≤ b`,
  fails with probability at most `2 b (c₀/256)^{2n} + 256^{-2n}` (Markov at order `4n` on the
  statistic `trStat`, its transfer and the Haar estimate (A25)–(A27)).
-/

open Matrix MeasureTheory
open scoped Matrix.Norms.L2Operator

set_option linter.unusedSectionVars false

namespace Graded

namespace Walsh

/-! ### Relabelling the statistics -/

section Transport

variable {I X : Type} [Fintype I] [DecidableEq I] [Fintype X] [DecidableEq X]

lemma mulVec_reindex (ρ : I ≃ X) (V : Matrix I I ℂ) (x : X → ℂ) (a : X) :
    (Matrix.reindex ρ ρ V *ᵥ x) a = (V *ᵥ (x ∘ ρ)) (ρ.symm a) := by
  simp only [Matrix.mulVec, dotProduct, Matrix.reindex_apply, Matrix.submatrix_apply,
    Function.comp]
  rw [← Equiv.sum_comp ρ]
  simp

lemma vstat_reindex (ρ : I ≃ X) (S : Finset X) (x : X → ℂ) (V : Matrix I I ℂ) :
    Sec3.vstat S x (Matrix.reindex ρ ρ V) = Sec3.vstat (S.map ρ.symm.toEmbedding) (x ∘ ρ) V := by
  unfold Sec3.vstat
  rw [Finset.sum_map]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [mulVec_reindex]
  rfl

lemma dproj_reindex (ρ : I ≃ X) (S : Finset X) :
    Matrix.reindex ρ ρ (Sec3.dproj (S.map ρ.symm.toEmbedding)) = Sec3.dproj S := by
  ext a b
  simp only [Sec3.dproj, Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.diagonal_apply,
    EmbeddingLike.apply_eq_iff_eq, Finset.mem_map_equiv, Equiv.symm_symm, Equiv.apply_symm_apply]

lemma reindex_reindex_symm (ρ : I ≃ X) (U : Matrix X X ℂ) :
    Matrix.reindex ρ ρ (Matrix.reindex ρ.symm ρ.symm U) = U := by
  ext a b; simp [Matrix.reindex_apply]

lemma norm_sub_reindex (ρ : I ≃ X) (S E : Finset X) (V : Matrix I I ℂ) (U : Matrix X X ℂ) :
    ‖Sec3.dproj S * Matrix.reindex ρ ρ V * (U * Sec3.dproj E * Uᴴ)‖ =
      ‖Sec3.dproj (S.map ρ.symm.toEmbedding) * V *
        (Matrix.reindex ρ.symm ρ.symm U * Sec3.dproj (E.map ρ.symm.toEmbedding) *
          (Matrix.reindex ρ.symm ρ.symm U)ᴴ)‖ := by
  rw [← Round.normB_reindex ρ]
  congr 1
  have h1 : Matrix.reindex ρ ρ ((Matrix.reindex ρ.symm ρ.symm U)ᴴ) = Uᴴ := by
    rw [← Matrix.conjTranspose_reindex, reindex_reindex_symm]
  rw [← Matrix.coe_reindexRingEquiv ℂ ρ, map_mul, map_mul, map_mul, map_mul]
  simp only [Matrix.coe_reindexRingEquiv, dproj_reindex, reindex_reindex_symm, h1]

end Transport

/-! ### The trace of a projection -/

section Proj

variable {X : Type} [Fintype X] [DecidableEq X]

lemma fnorm_sq_projT {U : Matrix X X ℂ} (hU : U ∈ Matrix.unitaryGroup X ℂ) (E : Finset X) :
    fnorm (U * Sec3.dproj E * Uᴴ) ^ 2 = E.card := by
  have h := Matrix.mem_unitaryGroup_iff'.1 hU
  rw [Matrix.star_eq_conjTranspose] at h
  have h1 := fnorm_sq_eq_trace (U * Sec3.dproj E * Uᴴ)
  rw [projT_conjTranspose, projT_mul_self hU, Matrix.trace_mul_comm, ← Matrix.mul_assoc, h,
    Matrix.one_mul] at h1
  have h2 : Matrix.trace (Sec3.dproj E) = (E.card : ℂ) := by
    simp only [Sec3.dproj, Matrix.trace_diagonal]
    rw [Finset.sum_boole]; simp
  rw [h2] at h1
  exact_mod_cast h1

end Proj

/-! ### The failure probabilities of one test -/

section Fail

variable {X : Type} [Fintype X] [DecidableEq X] {q : ℕ}

lemma card_X_eq (ρ : Bits (Fin q) ≃ X) : (Fintype.card X : ℝ) = (2 : ℝ) ^ q := by
  rw [← Fintype.card_congr ρ]; simp

/-- **One vector test** for the relabelled words (A4) with `t = 2n`. -/
theorem vec_fail (hq : q ≠ 0) {n : ℕ} (hn : 2 ≤ n)
    (hz : (4 * ((2 * n : ℕ) : ℝ) ^ 2) ^ 8 ≤ (2 : ℝ) ^ q) (ρ : Bits (Fin q) ≃ X)
    (S : Finset X) (hS : (n : ℝ) ^ 5 ≤ S.card) {x : X → ℂ} (hx : ∑ j, ‖x j‖ ^ 2 = 1) :
    (bitsLaw (seedLen (8 * (2 * n)) (2 * (2 * n)) q)).P
        {ω | (1 + 1 / (n : ℝ)) * (S.card / Fintype.card X) <
          Sec3.vstat S x (Matrix.reindex ρ ρ (walshWord q hq (2 * n) ω))} ≤
      2 * (12 / (n : ℝ) ^ 2) ^ n := by
  have hn0 : 0 < n := by omega
  have hnr : (2 : ℝ) ≤ n := by exact_mod_cast hn
  set S' := S.map ρ.symm.toEmbedding with hS'
  have hcS : (S'.card : ℝ) = S.card := by rw [hS', Finset.card_map]
  have hx' : ∑ j, ‖(x ∘ ρ) j‖ ^ 2 = 1 := by
    rw [← hx]; exact Equiv.sum_comp ρ (fun j => ‖x j‖ ^ 2)
  have hZ : (Fintype.card X : ℝ) = (2 : ℝ) ^ q := card_X_eq ρ
  have hZ' : (Fintype.card (Bits (Fin q)) : ℝ) = (2 : ℝ) ^ q := by simp
  set Z : ℝ := (2 : ℝ) ^ q with hZdef
  have hZ1 : 1 ≤ Z := one_le_pow₀ (by norm_num)
  have hZ0 : 0 < Z := by positivity
  set b : ℝ := (S.card : ℝ) with hb
  have hb0 : 0 < b := lt_of_lt_of_le (by positivity) hS
  have h4n : 4 * n ≤ S'.card := by
    have : (4 * n : ℝ) ≤ S'.card := by
      rw [hcS]
      refine le_trans ?_ hS
      have h16 : (16 : ℝ) ≤ (n : ℝ) ^ 4 := by
        calc (16 : ℝ) = 2 ^ 4 := by norm_num
          _ ≤ (n : ℝ) ^ 4 := pow_le_pow_left₀ (by norm_num) hnr 4
      nlinarith [show (0 : ℝ) ≤ n by positivity]
    exact_mod_cast this
  set c : ℝ := 1 / (n : ℝ) * (b / Z) with hc
  have hc0 : 0 < c := by positivity
  set f : Bits (Fin (seedLen (8 * (2 * n)) (2 * (2 * n)) q)) → ℝ := fun ω =>
    (Sec3.vstat S' (x ∘ ρ) (walshWord q hq (2 * n) ω) - b / Z) ^ (2 * n) with hf
  have hf0 : ∀ ω, 0 ≤ f ω := fun ω => by
    simp only [hf, pow_mul]; exact pow_nonneg (sq_nonneg _) _
  have hsub : {ω | (1 + 1 / (n : ℝ)) * (S.card / Fintype.card X) <
      Sec3.vstat S x (Matrix.reindex ρ ρ (walshWord q hq (2 * n) ω))} ⊆
      {ω | c ^ (2 * n) ≤ f ω} := by
    intro ω hω
    simp only [Set.mem_setOf_eq] at hω ⊢
    rw [vstat_reindex, hZ] at hω
    simp only [hf]
    apply pow_le_pow_left₀ hc0.le
    rw [hc]
    have : (1 + 1 / (n : ℝ)) * (b / Z) = b / Z + 1 / n * (b / Z) := by ring
    linarith
  refine (FinLaw.P_mono _ hsub).trans ((FinLaw.markov _ f hf0 (by positivity)).trans ?_)
  have hE := walsh_vstat_moment hq hn0 hz S' h4n hx'
  rw [hcS, hZ'] at hE
  -- the two terms against `c^{2n} (12/n²)^n`
  have hcn : c ^ (2 * n) * (12 / (n : ℝ) ^ 2) ^ n = (12 * b ^ 2 / ((n : ℝ) ^ 4 * Z ^ 2)) ^ n := by
    rw [pow_mul, ← mul_pow, hc]; congr 1; field_simp
  have hA1 : (12 * n * b / Z ^ 2) ^ n ≤ c ^ (2 * n) * (12 / (n : ℝ) ^ 2) ^ n := by
    rw [hcn]
    apply pow_le_pow_left₀ (by positivity)
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have : (n : ℝ) ^ 5 * b ≤ b * b := mul_le_mul_of_nonneg_right hS hb0.le
    nlinarith [show (0 : ℝ) < Z ^ 2 by positivity, show (0 : ℝ) ≤ n by positivity]
  have hA2 : Real.sqrt (Z ^ (2 * n)) * (Z ^ (2 * n))⁻¹ ^ 3 ≤
      c ^ (2 * n) * (12 / (n : ℝ) ^ 2) ^ n := by
    have e : Real.sqrt (Z ^ (2 * n)) * (Z ^ (2 * n))⁻¹ ^ 3 = ((Z ^ 5)⁻¹) ^ n := by
      rw [pow_mul, show (Z ^ 2) ^ n = (Z ^ n) ^ 2 by ring, Real.sqrt_sq (by positivity),
        inv_pow, inv_pow, show (Z ^ 5) ^ n = (Z ^ n) ^ 5 by ring]
      have hw : 0 < Z ^ n := by positivity
      generalize Z ^ n = w at hw ⊢
      field_simp
    rw [e, hcn]
    apply pow_le_pow_left₀ (by positivity)
    rw [inv_eq_one_div, div_le_div_iff₀ (by positivity) (by positivity)]
    have h1 : (n : ℝ) ^ 4 ≤ b ^ 2 := by
      have : (n : ℝ) ^ 2 ≤ b := le_trans (pow_le_pow_right₀ (by linarith) (by norm_num)) hS
      nlinarith [show (0 : ℝ) ≤ (n : ℝ) ^ 2 by positivity]
    have h2 : Z ^ 2 ≤ Z ^ 5 := pow_le_pow_right₀ hZ1 (by norm_num)
    calc 1 * ((n : ℝ) ^ 4 * Z ^ 2) ≤ b ^ 2 * Z ^ 2 := by
          rw [one_mul]; exact mul_le_mul_of_nonneg_right h1 (by positivity)
      _ ≤ b ^ 2 * Z ^ 5 := mul_le_mul_of_nonneg_left h2 (by positivity)
      _ ≤ 12 * b ^ 2 * Z ^ 5 := by nlinarith [show (0 : ℝ) ≤ b ^ 2 * Z ^ 5 by positivity]
  have hcpos : 0 < c ^ (2 * n) := by positivity
  rw [div_le_iff₀ hcpos]
  calc _ ≤ _ := hE
    _ ≤ c ^ (2 * n) * (12 / (n : ℝ) ^ 2) ^ n + c ^ (2 * n) * (12 / (n : ℝ) ^ 2) ^ n :=
        add_le_add hA1 hA2
    _ = 2 * (12 / (n : ℝ) ^ 2) ^ n * c ^ (2 * n) := by ring

/-- **One subspace test** for the relabelled words (A4) with `t = 2n`. -/
theorem sub_fail (hq : q ≠ 0) {n : ℕ} (hn0 : 0 < n)
    (hz : (4 * ((2 * n : ℕ) : ℝ) ^ 2) ^ 8 ≤ (2 : ℝ) ^ q) (ρ : Bits (Fin q) ≃ X)
    (S : Finset X) (hS : 0 < S.card) (hnS : 2 * n ≤ 20 * S.card)
    {U : Matrix X X ℂ} (hU : U ∈ Matrix.unitaryGroup X ℂ) (E : Finset X)
    (hE : E.card ≤ S.card) :
    (bitsLaw (seedLen (8 * (2 * n)) (2 * (2 * n)) q)).P
        {ω | 16 * Real.sqrt (S.card / Fintype.card X) <
          ‖Sec3.dproj S * Matrix.reindex ρ ρ (walshWord q hq (2 * n) ω) *
            (U * Sec3.dproj E * Uᴴ)‖} ≤
      2 * S.card * (cSub / 256) ^ (2 * n) + (1 / 256) ^ (2 * n) := by
  obtain ⟨μ, hμ⟩ := ohaar_exists (Bits (Fin q))
  set S' := S.map ρ.symm.toEmbedding with hS'
  set E' := E.map ρ.symm.toEmbedding with hE'
  obtain ⟨U', hU'⟩ : ∃ U', U' = Matrix.reindex ρ.symm ρ.symm U := ⟨_, rfl⟩
  have hU'm : U' ∈ Matrix.unitaryGroup (Bits (Fin q)) ℂ := hU' ▸ Tr.reindex_mem_unitaryGroup ρ.symm hU
  have hcS : S'.card = S.card := Finset.card_map _
  have hcE : E'.card = E.card := Finset.card_map _
  obtain ⟨T, hTdef⟩ : ∃ T, T = U' * Sec3.dproj E' * U'ᴴ := ⟨_, rfl⟩
  have hT : T * T = T := hTdef ▸ projT_mul_self hU'm E'
  have hTh : Tᴴ = T := hTdef ▸ projT_conjTranspose U' E'
  have hZ : (Fintype.card X : ℝ) = (2 : ℝ) ^ q := card_X_eq ρ
  have hZ' : (Fintype.card (Bits (Fin q)) : ℝ) = (2 : ℝ) ^ q := by simp
  set Z : ℝ := (2 : ℝ) ^ q with hZdef
  have hZ1 : 1 ≤ Z := one_le_pow₀ (by norm_num)
  have hZ0 : 0 < Z := by positivity
  set b : ℝ := (S.card : ℝ) with hb
  have hb0 : 0 < b := by rw [hb]; exact_mod_cast hS
  set μ0 : ℝ := b / Z with hμ0
  have hμ00 : 0 < μ0 := by positivity
  set τ : ℝ := (256 * μ0) ^ (2 * n) with hτ
  have hτ0 : 0 < τ := by positivity
  set f : Bits (Fin (seedLen (8 * (2 * n)) (2 * (2 * n)) q)) → ℝ := fun ω =>
    trStat S' T n (walshWord q hq (2 * n) ω) with hf
  have hf0 : ∀ ω, 0 ≤ f ω := fun ω => sq_nonneg _
  have hsub : {ω | 16 * Real.sqrt (S.card / Fintype.card X) <
      ‖Sec3.dproj S * Matrix.reindex ρ ρ (walshWord q hq (2 * n) ω) * (U * Sec3.dproj E * Uᴴ)‖} ⊆
      {ω | τ ≤ f ω} := by
    intro ω hω
    simp only [Set.mem_setOf_eq] at hω ⊢
    rw [norm_sub_reindex, hZ, ← hU', ← hTdef] at hω
    have h1 := norm_pow_le_trStat S' hT hTh (walshWord q hq (2 * n) ω) hn0
    have h2 : (16 * Real.sqrt μ0) ^ (4 * n) ≤
        ‖Sec3.dproj S' * walshWord q hq (2 * n) ω * T‖ ^ (4 * n) :=
      pow_le_pow_left₀ (by positivity) hω.le _
    have h3 : (16 * Real.sqrt μ0) ^ (4 * n) = τ := by
      rw [hτ, show 4 * n = 2 * (2 * n) by ring, pow_mul, mul_pow, Real.sq_sqrt hμ00.le]
      norm_num
    simp only [hf]
    linarith
  refine (FinLaw.P_mono _ hsub).trans ((FinLaw.markov _ f hf0 hτ0).trans ?_)
  have htr := walsh_trStat_transfer hq hn0 hz S' hTh μ hμ
  have hhaar := haar_trStat_le μ hμ S' (by rw [hcS]; exact hS) hU'm E' (by rw [hcS, hcE]; exact hE)
    hn0 (by rw [hcS]; exact hnS)
  rw [← hTdef, hcS, hZ'] at hhaar
  have hfn : fnorm T ^ 2 = E.card := by rw [hTdef, fnorm_sq_projT hU'm E', hcE]
  have herr : Real.sqrt ((S'.card : ℝ) ^ (2 * n)) * (Z ^ (2 * n))⁻¹ ^ 3 *
      Real.sqrt ((fnorm T ^ 2) ^ (2 * n)) ≤ μ0 ^ (2 * n) := by
    have hsq : ∀ x : ℝ, 0 ≤ x → Real.sqrt (x ^ (2 * n)) = x ^ n := fun x hx => by
      rw [show 2 * n = n * 2 by ring, pow_mul, Real.sqrt_sq (pow_nonneg hx n)]
    rw [hcS, hfn, hsq _ (by positivity), hsq _ (by positivity)]
    have hE' : ((E.card : ℝ)) ^ n ≤ b ^ n := pow_le_pow_left₀ (by positivity)
      (by rw [hb]; exact_mod_cast hE) n
    have hZn : 1 ≤ Z ^ (2 * n) := one_le_pow₀ hZ1
    have hinv : (Z ^ (2 * n))⁻¹ ^ 3 ≤ (Z ^ (2 * n))⁻¹ := by
      have h0 : 0 ≤ (Z ^ (2 * n))⁻¹ := by positivity
      have h1 : (Z ^ (2 * n))⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hZn
      calc (Z ^ (2 * n))⁻¹ ^ 3 = (Z ^ (2 * n))⁻¹ * ((Z ^ (2 * n))⁻¹ ^ 2) := by ring
        _ ≤ (Z ^ (2 * n))⁻¹ * 1 := mul_le_mul_of_nonneg_left
            (pow_le_one₀ h0 h1) h0
        _ = _ := mul_one _
    calc b ^ n * (Z ^ (2 * n))⁻¹ ^ 3 * (E.card : ℝ) ^ n ≤ b ^ n * (Z ^ (2 * n))⁻¹ * b ^ n := by
          gcongr
      _ = μ0 ^ (2 * n) := by
          rw [hμ0, div_pow, pow_mul, pow_mul]
          field_simp
          ring
  have e1 : (cSub / 256) ^ (2 * n) * (256 * μ0) ^ (2 * n) = (cSub * μ0) ^ (2 * n) := by
    rw [← mul_pow]; congr 1; ring
  have e2 : (1 / 256 : ℝ) ^ (2 * n) * (256 * μ0) ^ (2 * n) = μ0 ^ (2 * n) := by
    rw [← mul_pow]; congr 1; ring
  rw [div_le_iff₀ hτ0]
  calc (bitsLaw (seedLen (8 * (2 * n)) (2 * (2 * n)) q)).E f
      ≤ ∫ O, trStat S' T n (cplx O) ∂μ + Real.sqrt ((S'.card : ℝ) ^ (2 * n)) *
          (Z ^ (2 * n))⁻¹ ^ 3 * Real.sqrt ((fnorm T ^ 2) ^ (2 * n)) := htr
    _ ≤ 2 * b * (cSub * μ0) ^ (2 * n) + μ0 ^ (2 * n) := add_le_add hhaar herr
    _ = (2 * b * (cSub / 256) ^ (2 * n) + (1 / 256) ^ (2 * n)) * τ := by
        rw [hτ, add_mul, mul_assoc (2 * b), e1, e2]

end Fail

end Walsh

end Graded
