import GradedSynthesis.Sec2.Graded
import GradedSynthesis.Sec5.Blocks

/-!
# The node map on the block arrays of Section 4

A node at height `k + 1` has `D = R k` block indices, divided into `s = 2^h` groups of equal size
`D/s` by `grp`. The colour of cell `(i, j)` is `grp i + grp j` (`nodeCol`). For a colour `t`,
every block row and every block column has exactly `D/s` cells of colour `t`.

* `norm_asm_sparse_le` (Schur test for block arrays): if each block row and each block column
  has at most `m` nonzero blocks, each of norm at most `ρ`, the array has norm at most `mρ`.
* `norm_cpart_asm_le`: `‖[C_{ij}]_t‖ ≤ (D/s) max ‖C_{ij}‖`. Hence, for `B̂ = ς[C_{ij}]` with
  `ς = s/(2D)` and contraction children, `‖B̂_t‖ ≤ 1/2` (the clean block of `Q_t` is
  `2H(B̂)_t`).
* `nodeF_contr` (`F_contr` of `Sec5.Hyp`): the node map is a contraction on such inputs.
* `nodeF_rem` (`F_rem` of `Sec5.Hyp`): `‖B‖ ≤ 3a` and `3ra ≤ 1/2` give `‖𝓕(B) − B‖ ≤ δ/2`
  with `δ = 108 r² a³` (`K₁ = 108`).
-/

open Matrix Finset
open scoped Matrix.Norms.L2Operator

namespace Graded.Sec2

open Graded.Sec5

variable {sh : Shape}

/-- The colouring of the data index at height `k + 1` by the group of its block index. -/
def nodeCol {k h : ℕ} (grp : Fin (sh.R k) → Col h) : Ix sh (k + 1) → Col h := fun p => grp p.1

lemma cpart_asm {k h : ℕ} (grp : Fin (sh.R k) → Col h) (t : Col h) (C : Cell sh k → Mat sh k) :
    cpart (nodeCol grp) t (asm C) =
      asm (fun c => if cxor (grp c.1) (grp c.2) = t then C c else 0) := by
  ext p q
  simp only [cpart_apply, asm_apply, nodeCol]
  split_ifs <;> simp

/-- **Schur test for block arrays.** -/
theorem norm_asm_sparse_le {k : ℕ} (C : Cell sh k → Mat sh k) {ρ : ℝ} (hρ : 0 ≤ ρ)
    (hC : ∀ c, ‖C c‖ ≤ ρ) (S : Fin (sh.R k) → Finset (Fin (sh.R k)))
    (hS : ∀ i j, j ∉ S i → C (i, j) = 0) {m : ℕ} (hrow : ∀ i, (S i).card ≤ m)
    (hcol : ∀ j, (Finset.univ.filter fun i => j ∈ S i).card ≤ m) :
    ‖asm C‖ ≤ m * ρ := by
  apply opNorm_le_of_sumSq (by positivity)
  intro v
  set vb : Fin (sh.R k) → Ix sh k → ℂ := fun i y => v (i, y) with hvb
  set n : Fin (sh.R k) → ℝ := fun i => ∑ y, ‖vb i y‖ ^ 2 with hn
  have hn0 : ∀ i, 0 ≤ n i := fun i => Finset.sum_nonneg fun _ _ => by positivity
  have hrow' : ∀ i x, (asm C *ᵥ v) (i, x) = ∑ i', (C (i, i') *ᵥ vb i') x := by
    intro i x
    simp only [mulVec, dotProduct, asm_apply]
    change ∑ q : Fin (sh.R k) × Ix sh k, _ = _
    rw [Fintype.sum_prod_type]
  rw [sumSq_split, sumSq_split]
  have hblock : ∀ i, ∑ x, ‖(asm C *ᵥ v) (i, x)‖ ^ 2 ≤ m * ρ ^ 2 * ∑ i' ∈ S i, n i' := by
    intro i
    simp only [hrow']
    refine (sumSq_sum_le _).trans ?_
    have hz : ∀ i', Real.sqrt (∑ x, ‖(C (i, i') *ᵥ vb i') x‖ ^ 2) ≤
        if i' ∈ S i then ρ * Real.sqrt (n i') else 0 := by
      intro i'
      split_ifs with hi'
      · have h := sumSq_mulVec_le (C (i, i')) (vb i')
        have h' : ∑ x, ‖(C (i, i') *ᵥ vb i') x‖ ^ 2 ≤ (ρ * Real.sqrt (n i')) ^ 2 := by
          rw [mul_pow, Real.sq_sqrt (hn0 i')]
          exact h.trans (mul_le_mul_of_nonneg_right
            (pow_le_pow_left₀ (norm_nonneg _) (hC _) 2) (hn0 i'))
        exact Real.sqrt_le_iff.2 ⟨by positivity, h'⟩
      · rw [hS i i' hi']; simp
    calc (∑ i', Real.sqrt (∑ x, ‖(C (i, i') *ᵥ vb i') x‖ ^ 2)) ^ 2
        ≤ (∑ i', if i' ∈ S i then ρ * Real.sqrt (n i') else 0) ^ 2 :=
          pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ => Real.sqrt_nonneg _)
            (Finset.sum_le_sum fun i' _ => hz i') 2
      _ = (∑ i' ∈ S i, ρ * Real.sqrt (n i')) ^ 2 := by
          rw [Finset.sum_ite_mem, Finset.univ_inter]
      _ ≤ (S i).card * ∑ i' ∈ S i, (ρ * Real.sqrt (n i')) ^ 2 := sq_sum_le_card_mul_sum_sq
      _ = (S i).card * (ρ ^ 2 * ∑ i' ∈ S i, n i') := by
          congr 1
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun i' _ => ?_
          rw [mul_pow, Real.sq_sqrt (hn0 i')]
      _ ≤ m * ρ ^ 2 * ∑ i' ∈ S i, n i' := by
          rw [← mul_assoc]
          refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ?_ (by positivity))
            (Finset.sum_nonneg fun _ _ => hn0 _)
          exact_mod_cast hrow i
  have hswap : ∑ i, ∑ i' ∈ S i, n i' =
      ∑ i', ((Finset.univ.filter fun i => i' ∈ S i).card : ℝ) * n i' := by
    have e1 : ∀ i, ∑ i' ∈ S i, n i' = ∑ i', if i' ∈ S i then n i' else 0 := by
      intro i; rw [Finset.sum_ite_mem, Finset.univ_inter]
    simp only [e1]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i' _ => ?_
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  calc ∑ i, ∑ x, ‖(asm C *ᵥ v) (i, x)‖ ^ 2 ≤ ∑ i, m * ρ ^ 2 * ∑ i' ∈ S i, n i' :=
        Finset.sum_le_sum fun i _ => hblock i
    _ = m * ρ ^ 2 * ∑ i', ((Finset.univ.filter fun i => i' ∈ S i).card : ℝ) * n i' := by
        rw [← Finset.mul_sum, hswap]
    _ ≤ m * ρ ^ 2 * ∑ i', (m : ℝ) * n i' := by
        refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i' _ => ?_) (by positivity)
        exact mul_le_mul_of_nonneg_right (by exact_mod_cast hcol i') (hn0 i')
    _ = (m * ρ) ^ 2 * ∑ i', ∑ y, ‖vb i' y‖ ^ 2 := by
        rw [← Finset.mul_sum]; simp only [hn]; ring

/-- **Each colour part of a block array**: `‖[C_{ij}]_t‖ ≤ (D/s) max ‖C_{ij}‖`. -/
theorem norm_cpart_asm_le {k h : ℕ} (grp : Fin (sh.R k) → Col h) {m : ℕ}
    (hgrp : ∀ c : Col h, (Finset.univ.filter fun i => grp i = c).card = m)
    (C : Cell sh k → Mat sh k) {ρ : ℝ} (hρ : 0 ≤ ρ) (hC : ∀ c, ‖C c‖ ≤ ρ) (t : Col h) :
    ‖cpart (nodeCol grp) t (asm C)‖ ≤ m * ρ := by
  rw [cpart_asm]
  refine norm_asm_sparse_le _ hρ ?_ (fun i => Finset.univ.filter fun j => grp j = cxor (grp i) t)
    ?_ ?_ ?_
  · intro c
    split_ifs
    · exact hC c
    · simpa using hρ
  · intro i j hj
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
    rw [if_neg]
    rwa [cxor_eq_iff]
  · intro i; rw [hgrp]
  · intro j
    have e : (Finset.univ.filter fun i => j ∈ Finset.univ.filter fun j => grp j = cxor (grp i) t) =
        Finset.univ.filter fun i => grp i = cxor (grp j) t := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      rw [← cxor_eq_iff, ← cxor_eq_iff, cxor_comm]
    rw [e, hgrp]

/-- **`F_contr`**: with `ς · (D/s) ≤ 1` and contraction children, the node map is a
contraction. -/
theorem nodeF_contr {k h : ℕ} (grp : Fin (sh.R k) → Col h) {m : ℕ}
    (hgrp : ∀ c : Col h, (Finset.univ.filter fun i => grp i = c).card = m) {ς : ℝ}
    (hς : 0 ≤ ς) (hςm : ς * m ≤ 1) (C : Cell sh k → Mat sh k) (hC : ∀ c, ‖C c‖ ≤ 1) :
    ‖Fmap (nodeCol grp) (((ς : ℝ) : ℂ) • asm C)‖ ≤ 1 := by
  apply norm_Fmap_le_one
  intro t
  rw [cpart_smul, norm_smul, Complex.norm_real, Real.norm_of_nonneg hς]
  calc ς * ‖cpart (nodeCol grp) t (asm C)‖ ≤ ς * (m * 1) :=
        mul_le_mul_of_nonneg_left (norm_cpart_asm_le grp hgrp C zero_le_one hC t) hς
    _ ≤ 1 := by rw [mul_one]; exact hςm

/-- **`F_rem`** (`K₁ = 108`): `‖B‖ ≤ 3a`, `3ra ≤ 1/2` give `‖𝓕(B) − B‖ ≤ δ/2`,
`δ = 108 r² a³`. -/
theorem nodeF_rem {k h : ℕ} (grp : Fin (sh.R k) → Col h) (B : Mat sh (k + 1)) {a : ℝ}
    (ha : 0 ≤ a) (hB : ‖B‖ ≤ 3 * a) (hra : 3 * ((h : ℝ) + 1) * a ≤ 1 / 2) :
    ‖Fmap (nodeCol grp) B - B‖ ≤ (108 * ((h : ℝ) + 1) ^ 2 * a ^ 3) / 2 := by
  have := norm_Fmap_sub_le_of (nodeCol grp) B ha hB hra
  linarith

end Graded.Sec2
