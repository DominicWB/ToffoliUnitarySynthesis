import GradedSynthesis.Sec5.Expand

/-!
# Transport facts (Section 5, Eqs. (16), (18) and (19))

For the transports `L_p = trL …`, `R_p = trR …` of the positions at gap `g ≤ k` below a node of
height `k + 1` (with unitary basis words):

* `sum_trL_mul_conj`, `sum_trR_mul_conj`: `∑_p L_p L_pᴴ = m₀ I` and `∑_p R_p R_pᴴ = m₀ I`
  (Eq. (18): at a single split each row projection occurs `D` times and the distinct row
  projections sum to `I`; the basis changes do not matter);
* `sum_sumSq_trL_trR`: `∑_p ‖L_pᴴ v‖² ‖R_pᴴ w‖² = ‖v‖² ‖w‖²` (the transport is a Frobenius
  isometry onto the ancestor's matrix space);
* `norm_sum_tr_le`: `‖∑_p L_p X_p R_pᴴ‖ ≤ m₀ · max_p ‖X_p‖` (Eq. (19)).
-/

open Matrix
open scoped Matrix.Norms.L2Operator

namespace Graded.Sec5

variable {sh : Shape} {D : Data sh}

/-! ### Norm-preserving maps -/

lemma sumSq_isometry_mulVec {m n : Type*} [Fintype m] [Fintype n] [DecidableEq m]
    [DecidableEq n] {L : Matrix m n ℂ} (hL : Lᴴ * L = 1) (u : n → ℂ) :
    ∑ i, ‖(L *ᵥ u) i‖ ^ 2 = ∑ j, ‖u j‖ ^ 2 := by
  have hn : ‖L‖ ≤ 1 := norm_le_one_of_isometry hL
  have hn' : ‖Lᴴ‖ ≤ 1 := by rw [Matrix.l2_opNorm_conjTranspose]; exact hn
  apply le_antisymm
  · refine (sumSq_mulVec_le L u).trans ?_
    have h0 : 0 ≤ ∑ j, ‖u j‖ ^ 2 := Finset.sum_nonneg fun _ _ => by positivity
    have : ‖L‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg L]
    nlinarith
  · have h1 : Lᴴ *ᵥ (L *ᵥ u) = u := by rw [Matrix.mulVec_mulVec, hL, Matrix.one_mulVec]
    have h2 := sumSq_mulVec_le Lᴴ (L *ᵥ u)
    rw [h1] at h2
    refine h2.trans ?_
    have h0 : 0 ≤ ∑ i, ‖(L *ᵥ u) i‖ ^ 2 := Finset.sum_nonneg fun _ _ => by positivity
    have : ‖Lᴴ‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg Lᴴ]
    nlinarith

lemma sumSq_unitary_mulVec {n : Type*} [Fintype n] [DecidableEq n] {U : Matrix n n ℂ}
    (hU : U ∈ Matrix.unitaryGroup n ℂ) (u : n → ℂ) :
    ∑ i, ‖(U *ᵥ u) i‖ ^ 2 = ∑ j, ‖u j‖ ^ 2 :=
  sumSq_isometry_mulVec (unitary_conj_mul_self hU) u

lemma sumSq_emb_conj {k : ℕ} (v : Ix sh (k + 1) → ℂ) :
    ∑ i : Fin (sh.R k), ∑ x, ‖((emb i)ᴴ *ᵥ v) x‖ ^ 2 = ∑ p, ‖v p‖ ^ 2 := by
  rw [sumSq_split v]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun x _ => ?_
  rw [emb_conj_mulVec]

lemma trL_succ (g k : ℕ) (T : Cell sh (k + 1) → Mat sh (k + 1)) (τ : Top sh (g + 1) (k + 1))
    (c : Cell sh (k + 1)) (q : Pos sh g k) :
    trL D (g + 1) (k + 1) T τ (c, q) = emb c.1 * (D.V k (cand D k (T c) (τ c).1))ᴴ *
      trL D g k (tgt D k (T c) (τ c).1) (τ c).2 q := rfl

lemma trR_succ (g k : ℕ) (T : Cell sh (k + 1) → Mat sh (k + 1)) (τ : Top sh (g + 1) (k + 1))
    (c : Cell sh (k + 1)) (q : Pos sh g k) :
    trR D (g + 1) (k + 1) T τ (c, q) = emb c.2 * (D.W k (cand D k (T c) (τ c).1))ᴴ *
      trR D g k (tgt D k (T c) (τ c).1) (τ c).2 q := rfl

/-- Algebra of one step of `∑ L Lᴴ`. -/
lemma sum_step {m n l ι : Type*} [Fintype m] [Fintype n] [Fintype l] [Fintype ι] [DecidableEq m]
    [DecidableEq n] [DecidableEq l] (E : Matrix l m ℂ) (V : Matrix m m ℂ) (L : ι → Matrix m n ℂ)
    (a : ℂ) (hV : Vᴴ * V = 1) (hL : ∑ q, L q * (L q)ᴴ = a • 1) :
    ∑ q, E * Vᴴ * L q * (E * Vᴴ * L q)ᴴ = a • (E * Eᴴ) := by
  have e : ∀ q, E * Vᴴ * L q * (E * Vᴴ * L q)ᴴ = E * Vᴴ * (L q * (L q)ᴴ) * (V * Eᴴ) := by
    intro q
    simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
  simp only [e]
  rw [← Matrix.sum_mul, ← Matrix.mul_sum, hL, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one,
    Matrix.mul_assoc, ← Matrix.mul_assoc Vᴴ, hV, Matrix.one_mul]

/-! ### `∑ L_p L_pᴴ = m₀ I` -/

lemma sum_emb_mul_conj_cell {k : ℕ} :
    ∑ c : Cell sh k, emb c.1 * (emb c.1)ᴴ = ((sh.R k : ℕ) : ℂ) • (1 : Mat sh (k + 1)) := by
  rw [Fintype.sum_prod_type]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin]
  rw [← Finset.smul_sum, sum_emb_mul_conj, Nat.cast_smul_eq_nsmul]

lemma sum_emb_mul_conj_cell' {k : ℕ} :
    ∑ c : Cell sh k, emb c.2 * (emb c.2)ᴴ = ((sh.R k : ℕ) : ℂ) • (1 : Mat sh (k + 1)) := by
  rw [Fintype.sum_prod_type, Finset.sum_comm]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin]
  rw [← Finset.smul_sum, sum_emb_mul_conj, Nat.cast_smul_eq_nsmul]

lemma sum_trL_mul_conj (hU : Unitaries D) : ∀ (g k : ℕ), g ≤ k →
    ∀ (T : Cell sh k → Mat sh k) (τ : Top sh g k),
    ∑ p, trL D g k T τ p * (trL D g k T τ p)ᴴ = ((m0 sh g k : ℕ) : ℂ) • 1
  | 0, _, _, _, _ => sum_emb_mul_conj_cell
  | _ + 1, 0, h, _, _ => absurd h (by omega)
  | g + 1, k + 1, h, T, τ => by
    change ∑ q : Cell sh (k + 1) × Pos sh g k, _ = _
    rw [Fintype.sum_prod_type]
    have step : ∀ c : Cell sh (k + 1), ∑ q : Pos sh g k,
        trL D (g + 1) (k + 1) T τ (c, q) * (trL D (g + 1) (k + 1) T τ (c, q))ᴴ =
        ((m0 sh g k : ℕ) : ℂ) • (emb c.1 * (emb c.1)ᴴ) := by
      intro c
      simp only [trL_succ]
      exact sum_step _ _ _ _ (unitary_conj_mul_self (hU k (cand D k (T c) (τ c).1)).1)
        (sum_trL_mul_conj hU g k (by omega) (tgt D k (T c) (τ c).1) (τ c).2)
    simp only [step]
    rw [← Finset.smul_sum, sum_emb_mul_conj_cell, smul_smul]
    simp only [m0]
    push_cast
    ring_nf

lemma sum_trR_mul_conj (hU : Unitaries D) : ∀ (g k : ℕ), g ≤ k →
    ∀ (T : Cell sh k → Mat sh k) (τ : Top sh g k),
    ∑ p, trR D g k T τ p * (trR D g k T τ p)ᴴ = ((m0 sh g k : ℕ) : ℂ) • 1
  | 0, _, _, _, _ => sum_emb_mul_conj_cell'
  | _ + 1, 0, h, _, _ => absurd h (by omega)
  | g + 1, k + 1, h, T, τ => by
    change ∑ q : Cell sh (k + 1) × Pos sh g k, _ = _
    rw [Fintype.sum_prod_type]
    have step : ∀ c : Cell sh (k + 1), ∑ q : Pos sh g k,
        trR D (g + 1) (k + 1) T τ (c, q) * (trR D (g + 1) (k + 1) T τ (c, q))ᴴ =
        ((m0 sh g k : ℕ) : ℂ) • (emb c.2 * (emb c.2)ᴴ) := by
      intro c
      simp only [trR_succ]
      exact sum_step _ _ _ _ (unitary_conj_mul_self (hU k (cand D k (T c) (τ c).1)).2)
        (sum_trR_mul_conj hU g k (by omega) (tgt D k (T c) (τ c).1) (τ c).2)
    simp only [step]
    rw [← Finset.smul_sum, sum_emb_mul_conj_cell', smul_smul]
    simp only [m0]
    push_cast
    ring_nf

/-! ### The Frobenius isometry -/

lemma sum_sumSq_trL_trR (hU : Unitaries D) : ∀ (g k : ℕ), g ≤ k →
    ∀ (T : Cell sh k → Mat sh k) (τ : Top sh g k) (v w : Ix sh (k + 1) → ℂ),
    ∑ p, (∑ x, ‖((trL D g k T τ p)ᴴ *ᵥ v) x‖ ^ 2) * (∑ y, ‖((trR D g k T τ p)ᴴ *ᵥ w) y‖ ^ 2) =
      (∑ x, ‖v x‖ ^ 2) * (∑ y, ‖w y‖ ^ 2)
  | 0, k, _, T, τ, v, w => by
    change ∑ c : Fin (sh.R k) × Fin (sh.R k),
      (∑ x, ‖((emb c.1)ᴴ *ᵥ v) x‖ ^ 2) * (∑ y, ‖((emb c.2)ᴴ *ᵥ w) y‖ ^ 2) = _
    rw [Fintype.sum_prod_type]
    simp only [← Finset.mul_sum, ← Finset.sum_mul]
    rw [sumSq_emb_conj, sumSq_emb_conj]
  | _ + 1, 0, h, _, _, _, _ => absurd h (by omega)
  | g + 1, k + 1, h, T, τ, v, w => by
    change ∑ q : Cell sh (k + 1) × Pos sh g k, _ = _
    rw [Fintype.sum_prod_type]
    have step : ∀ c : Cell sh (k + 1), ∑ q : Pos sh g k,
        (∑ x, ‖((trL D (g + 1) (k + 1) T τ (c, q))ᴴ *ᵥ v) x‖ ^ 2) *
          (∑ y, ‖((trR D (g + 1) (k + 1) T τ (c, q))ᴴ *ᵥ w) y‖ ^ 2) =
        (∑ x, ‖((emb c.1)ᴴ *ᵥ v) x‖ ^ 2) * (∑ y, ‖((emb c.2)ᴴ *ᵥ w) y‖ ^ 2) := by
      intro c
      have hV := (hU k (cand D k (T c) (τ c).1)).1
      have hW := (hU k (cand D k (T c) (τ c).1)).2
      have h0 := sum_sumSq_trL_trR hU g k (by omega) (tgt D k (T c) (τ c).1) (τ c).2
        (D.V k (cand D k (T c) (τ c).1) *ᵥ ((emb c.1)ᴴ *ᵥ v))
        (D.W k (cand D k (T c) (τ c).1) *ᵥ ((emb c.2)ᴴ *ᵥ w))
      rw [sumSq_unitary_mulVec hV, sumSq_unitary_mulVec hW] at h0
      rw [← h0]
      refine Finset.sum_congr rfl fun q _ => ?_
      rw [trL_succ, trR_succ]
      simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
        Matrix.mulVec_mulVec, Matrix.mul_assoc]
    simp only [step]
    change ∑ c : Fin (sh.R (k + 1)) × Fin (sh.R (k + 1)),
      (∑ x, ‖((emb c.1)ᴴ *ᵥ v) x‖ ^ 2) * (∑ y, ‖((emb c.2)ᴴ *ᵥ w) y‖ ^ 2) = _
    rw [Fintype.sum_prod_type]
    simp only [← Finset.mul_sum, ← Finset.sum_mul]
    rw [sumSq_emb_conj, sumSq_emb_conj]

/-! ### The iterated block-row bound -/

lemma norm_sum_tr_le (hU : Unitaries D) : ∀ (g k : ℕ), g ≤ k →
    ∀ (T : Cell sh k → Mat sh k) (τ : Top sh g k) (X : Pos sh g k → Mat sh (bh g k)) {r : ℝ},
    0 ≤ r → (∀ p, ‖X p‖ ≤ r) →
    ‖∑ p, trL D g k T τ p * X p * (trR D g k T τ p)ᴴ‖ ≤ (m0 sh g k : ℝ) * r
  | 0, k, _, T, τ, X, r, hr, hX => by
    have : ∑ p : Pos sh 0 k, trL D 0 k T τ p * X p * (trR D 0 k T τ p)ᴴ = asm X := by
      rw [asm_eq_sum]; rfl
    rw [this]
    exact norm_asm_le X hr hX
  | _ + 1, 0, h, _, _, _, _, _, _ => absurd h (by omega)
  | g + 1, k + 1, h, T, τ, X, r, hr, hX => by
    set Y : Cell sh (k + 1) → Mat sh (k + 1) := fun c =>
      (D.V k (cand D k (T c) (τ c).1))ᴴ *
        (∑ q : Pos sh g k, trL D g k (tgt D k (T c) (τ c).1) (τ c).2 q * X (c, q) *
          (trR D g k (tgt D k (T c) (τ c).1) (τ c).2 q)ᴴ) * D.W k (cand D k (T c) (τ c).1)
      with hY
    have e : ∑ p : Pos sh (g + 1) (k + 1),
        trL D (g + 1) (k + 1) T τ p * X p * (trR D (g + 1) (k + 1) T τ p)ᴴ = asm Y := by
      rw [asm_eq_sum]
      change ∑ q : Cell sh (k + 1) × Pos sh g k, _ = _
      rw [Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun c _ => ?_
      simp only [hY, Matrix.mul_sum, Matrix.sum_mul]
      refine Finset.sum_congr rfl fun q _ => ?_
      rw [trL_succ, trR_succ]
      simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
        Matrix.mul_assoc]
    rw [e]
    have hYle : ∀ c, ‖Y c‖ ≤ (m0 sh g k : ℝ) * r := by
      intro c
      have hV := opNorm_le_one_of_unitary (hU k (cand D k (T c) (τ c).1)).1
      have hW := opNorm_le_one_of_unitary (hU k (cand D k (T c) (τ c).1)).2
      have hVh : ‖(D.V k (cand D k (T c) (τ c).1))ᴴ‖ ≤ 1 := by
        rw [Matrix.l2_opNorm_conjTranspose]; exact hV
      have hS := norm_sum_tr_le hU g k (by omega) (tgt D k (T c) (τ c).1) (τ c).2
        (fun q => X (c, q)) hr (fun q => hX (c, q))
      have h0 : 0 ≤ (m0 sh g k : ℝ) * r := by positivity
      calc ‖Y c‖ ≤ ‖(D.V k (cand D k (T c) (τ c).1))ᴴ‖ *
            ‖∑ q : Pos sh g k, trL D g k (tgt D k (T c) (τ c).1) (τ c).2 q * X (c, q) *
              (trR D g k (tgt D k (T c) (τ c).1) (τ c).2 q)ᴴ‖ *
            ‖D.W k (cand D k (T c) (τ c).1)‖ := by
            simp only [hY]
            exact (Matrix.l2_opNorm_mul _ _).trans
              (mul_le_mul_of_nonneg_right (Matrix.l2_opNorm_mul _ _) (norm_nonneg _))
        _ ≤ 1 * ((m0 sh g k : ℝ) * r) * 1 := by gcongr
        _ = (m0 sh g k : ℝ) * r := by ring
    calc ‖asm Y‖ ≤ sh.R (k + 1) * ((m0 sh g k : ℝ) * r) :=
          norm_asm_le Y (by positivity) hYle
      _ = (m0 sh (g + 1) (k + 1) : ℝ) * r := by
          simp only [m0]; push_cast; ring

end Graded.Sec5
