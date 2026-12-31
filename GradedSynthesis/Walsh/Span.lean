import GradedSynthesis.Walsh.KBound

/-!
# The pairing span is fixed by `K`, and `K^N` converges to it

* `card_Eset_eq_pow`: `|E_π| = z^t` for a pairing of `2t` positions (from the character sums:
  `|E_π|² = Σ_c Σ_{a ∈ E_π} (-1)^{a·c} = z^{2t}`).
* `K_ind`: `K 1_{E_π} = 1_{E_π}`; `Kr_symm`: `K` is symmetric.
* `K_orth`: `K` maps vectors orthogonal to every `1_{E_π}` to such vectors.
* `Kpow_split`: **for `v = u + w` with `u` in the span of the pairing indicators and `w`
  orthogonal to it, `K^N v = u + r` with `‖r‖² ≤ (2η)^{2N} ‖w‖²`.** With `N = 8t` and
  `Walsh.EM_tensPow_walshWord` this is the comparison of `𝔼 V^{⊗2t}` with the orthogonal projection
  onto the pairing span (the Haar orthogonal average of Lemma A.2, by Brauer's description of the
  invariants, which is not formalised here).

`Walsh/Haar.lean` proves the comparison with the actual Haar moment that Lemma 5.2 needs
(`Walsh.walsh_haar_A2_norm`) directly, without formalising the general classification of the
invariants.
-/

open Matrix
open scoped BigOperators

set_option linter.unusedSectionVars false

namespace Graded

namespace Walsh

universe u

section Chars

variable {α : Type u} [Fintype α] [DecidableEq α] {q : ℕ}

lemma rsgn_sum {β : Type*} (s : Finset β) (f : β → ZMod 2) :
    rsgn (∑ i ∈ s, f i) = ∏ i ∈ s, rsgn (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [rsgn]
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.prod_insert ha, rsgn_add, ih]

lemma sum_rsgn_zdot (v : Bits (Fin q)) :
    ∑ x : Bits (Fin q), rsgn (zdot v x) = if v = bzero then (2 : ℝ) ^ q else 0 := by
  have h := sum_sgn_zdot v
  have h2 : ((∑ x : Bits (Fin q), rsgn (zdot v x) : ℝ) : ℂ) =
      ((if v = bzero then (2 : ℝ) ^ q else 0 : ℝ) : ℂ) := by
    push_cast
    simp only [← sgn_eq_rsgn]
    rw [h]
    split_ifs <;> simp
  exact_mod_cast h2

/-- The character sum over all tuples. -/
lemma sum_rsgn_all (a : α → Bits (Fin q)) :
    ∑ c : α → Bits (Fin q), rsgn (ipT a c) =
      if a = (fun _ => bzero) then ((2 : ℝ) ^ q) ^ Fintype.card α else 0 := by
  classical
  have e : ∀ c : α → Bits (Fin q), rsgn (ipT a c) = ∏ s, rsgn (zdot (a s) (c s)) :=
    fun c => rsgn_sum _ _
  simp only [e]
  rw [← Fintype.prod_sum (fun s v => rsgn (zdot (a s) v))]
  simp only [sum_rsgn_zdot]
  split_ifs with h
  · subst h; simp
  · obtain ⟨s, hs⟩ : ∃ s, a s ≠ bzero := by
      by_contra h'
      push Not at h'
      exact h (funext h')
    exact Finset.prod_eq_zero (Finset.mem_univ s) (if_neg hs)

/-- **`|E_π| = z^t`.** -/
lemma card_Eset_eq_pow {t : ℕ} (hα : Fintype.card α = 2 * t) (π : Pairing α) :
    ((Eset (q := q) π.1).card : ℝ) = ((2 : ℝ) ^ q) ^ t := by
  set E := ((Eset (q := q) π.1).card : ℝ)
  have h1 : ∑ c : α → Bits (Fin q), ∑ a ∈ Eset π.1, rsgn (ipT a c) = E * E := by
    simp only [sum_rsgn_compat π]
    rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul]
    rfl
  have h2 : ∑ c : α → Bits (Fin q), ∑ a ∈ Eset π.1, rsgn (ipT a c) =
      ((2 : ℝ) ^ q) ^ (2 * t) := by
    rw [Finset.sum_comm]
    simp only [sum_rsgn_all, hα]
    rw [Finset.sum_ite_eq' (Eset π.1) (fun _ => bzero)]
    have h0 : (fun _ : α => (bzero : Bits (Fin q))) ∈ Eset (q := q) π.1 :=
      mem_Eset.2 fun i => rfl
    rw [if_pos h0]
  have hE : 0 ≤ E := Nat.cast_nonneg _
  have hz : (0 : ℝ) ≤ ((2 : ℝ) ^ q) ^ t := by positivity
  have : E * E = ((2 : ℝ) ^ q) ^ t * ((2 : ℝ) ^ q) ^ t := by
    rw [← h1, h2, two_mul, pow_add]
  nlinarith [sq_nonneg (E - ((2 : ℝ) ^ q) ^ t), sq_nonneg (E + ((2 : ℝ) ^ q) ^ t)]

end Chars

section Span

variable {q t : ℕ}

/-- The indicator `1_{E_π}` as a complex vector. -/
def ind (π : Pairing (Fin (2 * t))) : (Fin (2 * t) → Bits (Fin q)) → ℂ :=
  fun j => if Compat π.1 j then 1 else 0

lemma Kr_symm (i j : Fin (2 * t) → Bits (Fin q)) : Kr q t i j = Kr q t j i := by
  unfold Kr; rw [ipT_comm]; ring

/-- **`K 1_{E_π} = 1_{E_π}`.** -/
lemma K_ind (π : Pairing (Fin (2 * t))) : Kmat q t *ᵥ ind π = ind π := by
  classical
  funext i
  simp only [Matrix.mulVec, dotProduct, K_apply, ind]
  have hZ : (0 : ℝ) < ((2 : ℝ) ^ q) ^ t := by positivity
  have hcard := card_Eset_eq_pow (q := q) (card_fin_two_mul t) π
  -- reduce to the sum over `E_π`
  have e : ∑ j, (Kr q t i j : ℂ) * (if Compat π.1 j then 1 else 0) =
      ((∑ j ∈ Eset π.1, Kr q t i j : ℝ) : ℂ) := by
    push_cast
    rw [← Finset.sum_subset (Finset.subset_univ (Eset π.1))]
    · refine Finset.sum_congr rfl fun j hj => ?_
      rw [if_pos (mem_Eset.1 hj), mul_one]
    · intro j _ hj
      rw [if_neg (fun h => hj (mem_Eset.2 h)), mul_zero]
  rw [e]
  have e2 : ∑ j ∈ Eset π.1, Kr q t i j = (if EvenOcc i then 1 else 0) *
      ((((2 : ℝ) ^ q) ^ t)⁻¹ * ∑ j ∈ Eset π.1, rsgn (ipT j i)) := by
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j hj => ?_
    rw [Kr, if_pos (compat_evenOcc π (mem_Eset.1 hj)), ipT_comm]
    ring
  rw [e2, sum_rsgn_compat π i, hcard]
  by_cases hi : Compat π.1 i
  · rw [if_pos (compat_evenOcc π hi), if_pos hi, if_pos hi, inv_mul_cancel₀ hZ.ne']
    simp
  · rw [if_neg hi, if_neg hi]
    simp

/-- **`K` preserves the orthogonal complement of the pairing span.** -/
lemma K_orth (w : (Fin (2 * t) → Bits (Fin q)) → ℂ)
    (hw : ∀ π : Pairing (Fin (2 * t)), ∑ j ∈ Eset π.1, w j = 0) (π : Pairing (Fin (2 * t))) :
    ∑ j ∈ Eset π.1, (Kmat q t *ᵥ w) j = 0 := by
  classical
  have h1 : ∑ j ∈ Eset π.1, (Kmat q t *ᵥ w) j = ∑ j, ind π j * (Kmat q t *ᵥ w) j := by
    rw [← Finset.sum_subset (Finset.subset_univ (Eset π.1))]
    · refine Finset.sum_congr rfl fun j hj => ?_
      simp [ind, mem_Eset.1 hj]
    · intro j _ hj
      have : ¬Compat π.1 j := fun h => hj (mem_Eset.2 h)
      simp [ind, this]
  rw [h1]
  simp only [Matrix.mulVec, dotProduct, Finset.mul_sum]
  rw [Finset.sum_comm]
  have h2 : ∀ k, ∑ j, ind π j * (Kmat q t j k * w k) = (Kmat q t *ᵥ ind π) k * w k := by
    intro k
    simp only [Matrix.mulVec, dotProduct, Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [K_apply, K_apply, Kr_symm]
    ring
  simp only [h2, K_ind]
  rw [← hw π, ← Finset.sum_subset (Finset.subset_univ (Eset π.1))]
  · refine Finset.sum_congr rfl fun j hj => ?_
    simp [ind, mem_Eset.1 hj]
  · intro j _ hj
    have : ¬Compat π.1 j := fun h => hj (mem_Eset.2 h)
    simp [ind, this]

/-- The squared Euclidean norm. -/
noncomputable def nsq {β : Type*} [Fintype β] (v : β → ℂ) : ℝ := ∑ i, Complex.normSq (v i)

/-- **`K^N` on the pairing span and its complement.** If `u` is a combination of pairing
indicators and `w` is orthogonal to all of them, then `K^N (u + w) = u + r` with
`‖r‖² ≤ (2η)^{2N} ‖w‖²`. -/
theorem Kpow_split (N : ℕ) (cf : Pairing (Fin (2 * t)) → ℂ)
    (w : (Fin (2 * t) → Bits (Fin q)) → ℂ)
    (hw : ∀ π : Pairing (Fin (2 * t)), ∑ j ∈ Eset π.1, w j = 0) :
    ∃ r : (Fin (2 * t) → Bits (Fin q)) → ℂ,
      (Kmat q t ^ N) *ᵥ ((∑ π, cf π • ind π) + w) = (∑ π, cf π • ind π) + r ∧
      (∀ π : Pairing (Fin (2 * t)), ∑ j ∈ Eset π.1, r j = 0) ∧
      nsq r ≤ ((2 * (prodW (2 ^ q) t - 1)) ^ 2) ^ N * nsq w := by
  have hKu : Kmat q t *ᵥ (∑ π, cf π • ind π) = ∑ π, cf π • ind π := by
    rw [Matrix.mulVec_sum]
    refine Finset.sum_congr rfl fun π _ => ?_
    rw [Matrix.mulVec_smul, K_ind]
  induction N with
  | zero => exact ⟨w, by simp, hw, by simp⟩
  | succ N ih =>
    obtain ⟨r, hr, hro, hrn⟩ := ih
    refine ⟨Kmat q t *ᵥ r, ?_, K_orth r hro, ?_⟩
    · rw [pow_succ', ← Matrix.mulVec_mulVec, hr, Matrix.mulVec_add, hKu]
    · have hc := contraction_K r hro
      unfold nsq at hrn ⊢
      have h0 : 0 ≤ (2 * (prodW (2 ^ q) t - 1)) ^ 2 := sq_nonneg _
      calc ∑ i, Complex.normSq ((Kmat q t *ᵥ r) i)
          ≤ (2 * (prodW (2 ^ q) t - 1)) ^ 2 * ∑ i, Complex.normSq (r i) := hc
        _ ≤ (2 * (prodW (2 ^ q) t - 1)) ^ 2 *
              (((2 * (prodW (2 ^ q) t - 1)) ^ 2) ^ N * ∑ i, Complex.normSq (w i)) :=
            mul_le_mul_of_nonneg_left hrn h0
        _ = ((2 * (prodW (2 ^ q) t - 1)) ^ 2) ^ (N + 1) * ∑ i, Complex.normSq (w i) := by
            ring

end Span

end Walsh

end Graded
