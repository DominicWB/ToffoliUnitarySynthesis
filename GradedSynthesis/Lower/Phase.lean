import GradedSynthesis.Lower.Count

/-!
# A separated family of diagonal phases

For small dimension the column count is too weak, and a one-parameter family suffices. The
diagonal unitaries `diag(z, 1, …, 1)` with `z = (1 + i t)/(1 − i t)`, `t = m/M`, `0 ≤ m < M`, are
pairwise separated: `|tr (Uᴴ U')|² = N² − (N − 1) |z − z'|²` and `|z − z'| ≥ |t − t'|/2`, so
`|tr (Uᴴ U')| < N (1 − ε)` whenever `16 N ε M² < 1` (`phase_separated`). Hence at least `M`
serving matrices are needed (`card_ge_of_phase`).
-/

open Matrix

namespace Graded

namespace Lower

/-- The point `(1 + i t)/(1 − i t)` of the unit circle. -/
noncomputable def cay (t : ℝ) : ℂ := (1 + t * Complex.I) / (1 - t * Complex.I)

lemma one_sub_tI_ne (t : ℝ) : (1 - t * Complex.I) ≠ 0 := by
  intro h
  have := congrArg Complex.re h
  simp at this

lemma norm_one_add_tI (t : ℝ) : ‖1 + t * Complex.I‖ = ‖1 - t * Complex.I‖ := by
  rw [← Complex.norm_conj]
  congr 1
  simp [map_add, map_mul, Complex.conj_ofReal, Complex.conj_I, sub_eq_add_neg]

lemma norm_cay (t : ℝ) : ‖cay t‖ = 1 := by
  rw [cay, norm_div, norm_one_add_tI, div_self]
  exact (norm_ne_zero_iff.2 (one_sub_tI_ne t))

lemma norm_one_sub_tI_le {t : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ 1) : ‖1 - t * Complex.I‖ ≤ 2 := by
  refine (norm_sub_le _ _).trans ?_
  rw [norm_one, norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg h0]
  linarith

/-- Distinct parameters give distinct points: `|z_t − z_s| ≥ |t − s|/2` on `[0, 1]`. -/
lemma norm_cay_sub {t s : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) (hs0 : 0 ≤ s) (hs1 : s ≤ 1) :
    |t - s| / 2 ≤ ‖cay t - cay s‖ := by
  have e : cay t - cay s = 2 * Complex.I * ((t - s : ℝ) : ℂ) /
      ((1 - t * Complex.I) * (1 - s * Complex.I)) := by
    rw [cay, cay, div_sub_div _ _ (one_sub_tI_ne t) (one_sub_tI_ne s)]
    congr 1
    push_cast
    ring_nf
  rw [e, norm_div, norm_mul, norm_mul, norm_mul, Complex.norm_I, Complex.norm_real,
    Real.norm_eq_abs]
  have h2 : ‖(2 : ℂ)‖ = 2 := by simp
  rw [h2]
  have hp : 0 < ‖1 - t * Complex.I‖ * ‖1 - s * Complex.I‖ :=
    mul_pos (norm_pos_iff.2 (one_sub_tI_ne t)) (norm_pos_iff.2 (one_sub_tI_ne s))
  rw [le_div_iff₀ hp]
  have hb : ‖1 - t * Complex.I‖ * ‖1 - s * Complex.I‖ ≤ 4 := by
    have := norm_one_sub_tI_le ht0 ht1
    have := norm_one_sub_tI_le hs0 hs1
    nlinarith [norm_nonneg (1 - t * Complex.I), norm_nonneg (1 - s * Complex.I)]
  have := abs_nonneg (t - s)
  nlinarith

/-- `diag(z, 1, …, 1)`. -/
noncomputable def phaseU {n : ℕ} (z : ℂ) : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ :=
  Matrix.diagonal fun i => if i = 0 then z else 1

lemma phaseU_mem {n : ℕ} {z : ℂ} (hz : ‖z‖ = 1) :
    (phaseU (n := n) z) ∈ Matrix.unitaryGroup (Fin (n + 1)) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff']
  change (phaseU z)ᴴ * phaseU z = 1
  rw [phaseU, diagonal_conjTranspose, diagonal_mul_diagonal, ← diagonal_one]
  congr 1
  funext i
  split_ifs
  · rw [Pi.star_apply, if_pos (by assumption), Complex.star_def, Complex.conj_mul', hz]; simp
  · rw [Pi.star_apply, if_neg (by assumption)]; simp

lemma trace_phaseU {n : ℕ} (z z' : ℂ) :
    ((phaseU (n := n) z)ᴴ * phaseU z').trace = star z * z' + n := by
  rw [phaseU, phaseU, diagonal_conjTranspose, diagonal_mul_diagonal, trace_diagonal,
    Fin.sum_univ_succ]
  simp [Fin.succ_ne_zero]

/-- `|n + w|² = (n + 1)² − n |1 − w|²` for `|w| = 1`. -/
lemma norm_add_unit_sq (n : ℕ) {w : ℂ} (hw : ‖w‖ = 1) :
    ‖(n : ℂ) + w‖ ^ 2 = ((n : ℝ) + 1) ^ 2 - n * ‖1 - w‖ ^ 2 := by
  have h1 : w.re ^ 2 + w.im ^ 2 = 1 := by
    have := hw
    rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, Complex.sq_norm, Complex.normSq_apply] at this
    nlinarith
  rw [Complex.sq_norm, Complex.sq_norm, Complex.normSq_apply, Complex.normSq_apply]
  simp only [Complex.add_re, Complex.natCast_re, Complex.add_im, Complex.natCast_im, zero_add,
    Complex.sub_re, Complex.one_re, Complex.sub_im, Complex.one_im, zero_sub]
  nlinarith

/-- **The phase family is separated** when `16 N ε M² < 1`. -/
theorem phase_separated {n : ℕ} (hn : 1 ≤ n) {ε : ℝ} (hε : 0 ≤ ε) {M : ℕ}
    (hM : 16 * (n + 1 : ℝ) * ε * (M : ℝ) ^ 2 < 1) (m m' : Fin M) (hmm : m ≠ m') :
    ‖((phaseU (n := n) (cay (((m : ℕ) : ℝ) / M)))ᴴ *
        phaseU (cay (((m' : ℕ) : ℝ) / M))).trace‖ < ((n + 1 : ℕ) : ℝ) * (1 - ε) := by
  have hMpos : (0 : ℝ) < M := by
    have : 0 < M := Fin.pos m
    exact_mod_cast this
  set z := cay (((m : ℕ) : ℝ) / M)
  set z' := cay (((m' : ℕ) : ℝ) / M)
  have hz : ‖z‖ = 1 := norm_cay _
  have hz' : ‖z'‖ = 1 := norm_cay _
  rw [trace_phaseU, add_comm]
  -- the norm of the trace
  have hw : ‖star z * z'‖ = 1 := by rw [norm_mul, norm_star, hz, hz', one_mul]
  have hsq := norm_add_unit_sq n hw
  have h1w : ‖1 - star z * z'‖ = ‖z - z'‖ := by
    have : 1 - star z * z' = star z * (z - z') := by
      rw [mul_sub, Complex.star_def, Complex.conj_mul', hz]; simp
    rw [this, norm_mul, norm_star, hz, one_mul]
  rw [h1w] at hsq
  -- the separation of the points
  have hparam : ∀ k : Fin M, 0 ≤ ((k : ℕ) : ℝ) / M ∧ ((k : ℕ) : ℝ) / M ≤ 1 := by
    intro k
    refine ⟨by positivity, ?_⟩
    rw [div_le_one hMpos]
    exact_mod_cast k.2.le
  have hsep : (1 : ℝ) / (2 * M) ≤ ‖z - z'‖ := by
    have h := norm_cay_sub (hparam m).1 (hparam m).2 (hparam m').1 (hparam m').2
    have hne : (m : ℕ) ≠ (m' : ℕ) := fun h => hmm (Fin.ext h)
    have h1 : (1 : ℝ) ≤ |((m : ℕ) : ℝ) - ((m' : ℕ) : ℝ)| := by
      rcases Nat.lt_or_gt_of_ne hne with h' | h'
      · have : ((m : ℕ) : ℝ) + 1 ≤ ((m' : ℕ) : ℝ) := by exact_mod_cast h'
        rw [abs_sub_comm, abs_of_nonneg (by linarith)]; linarith
      · have : ((m' : ℕ) : ℝ) + 1 ≤ ((m : ℕ) : ℝ) := by exact_mod_cast h'
        rw [abs_of_nonneg (by linarith)]; linarith
    have hd : (1 : ℝ) / M ≤ |((m : ℕ) : ℝ) / M - ((m' : ℕ) : ℝ) / M| := by
      rw [← sub_div, abs_div, abs_of_pos hMpos]
      exact div_le_div_of_nonneg_right h1 hMpos.le
    calc (1 : ℝ) / (2 * M) = ((1 : ℝ) / M) / 2 := by field_simp
      _ ≤ |((m : ℕ) : ℝ) / M - ((m' : ℕ) : ℝ) / M| / 2 := by gcongr
      _ ≤ ‖z - z'‖ := h
  have hsep2 : 1 / (4 * (M : ℝ) ^ 2) ≤ ‖z - z'‖ ^ 2 := by
    have h0 : 0 ≤ 1 / (2 * (M : ℝ)) := by positivity
    calc 1 / (4 * (M : ℝ) ^ 2) = ((1 : ℝ) / (2 * M)) ^ 2 := by field_simp; ring
      _ ≤ ‖z - z'‖ ^ 2 := pow_le_pow_left₀ h0 hsep 2
  -- compare squares
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hgap : 2 * ((n : ℝ) + 1) ^ 2 * ε < n * ‖z - z'‖ ^ 2 := by
    have hM2 : 0 < 4 * (M : ℝ) ^ 2 := by positivity
    have : (n : ℝ) * (1 / (4 * (M : ℝ) ^ 2)) ≤ n * ‖z - z'‖ ^ 2 :=
      mul_le_mul_of_nonneg_left hsep2 (by positivity)
    have key : 2 * ((n : ℝ) + 1) ^ 2 * ε < n * (1 / (4 * (M : ℝ) ^ 2)) := by
      rw [mul_one_div, lt_div_iff₀ hM2]
      nlinarith
    linarith
  have hlt : ‖(n : ℂ) + star z * z'‖ ^ 2 < (((n + 1 : ℕ) : ℝ) * (1 - ε)) ^ 2 := by
    rw [hsq]
    push_cast
    nlinarith [sq_nonneg ε]
  have hpos : 0 ≤ ((n + 1 : ℕ) : ℝ) * (1 - ε) := by
    rcases le_or_gt ε 1 with h | h
    · exact mul_nonneg (by positivity) (by linarith)
    · exfalso
      have : (1 : ℝ) < 16 * (n + 1 : ℝ) * ε * (M : ℝ) ^ 2 := by
        have hM1 : (1 : ℝ) ≤ (M : ℝ) ^ 2 := by
          have : (1 : ℝ) ≤ M := by exact_mod_cast Fin.pos m
          nlinarith
        nlinarith
      linarith
  exact lt_of_pow_lt_pow_left₀ 2 hpos hlt

/-- **At least `M` serving matrices** are needed if `16 N ε M² < 1`. -/
theorem card_ge_of_phase {N : ℕ} (hN : 2 ≤ N) {ε : ℝ} (hε : 0 ≤ ε) {M : ℕ}
    (hM : 16 * (N : ℝ) * ε * (M : ℝ) ^ 2 < 1)
    (S : Finset (Matrix (Fin N) (Fin N) ℂ)) (hS : ServesAll N ε S) :
    M ≤ S.card := by
  obtain ⟨n, rfl⟩ : ∃ n, N = n + 1 := ⟨N - 1, by omega⟩
  have hn : 1 ≤ n := by omega
  have := card_le_card_of_separated (Nat.succ_pos n) hε
    (fun m : Fin M => phaseU (n := n) (cay (((m : ℕ) : ℝ) / M)))
    (fun m => phaseU_mem (norm_cay _))
    (fun m m' hmm => phase_separated hn hε (by push_cast at hM ⊢; linarith) m m' hmm) S hS
  simpa using this

end Lower

end Graded
