import GradedSynthesis.Sec4.Discharge

/-!
# The envelopes for every candidate within `4δ`

The description of the construction with a cubic amplification step (docs/CUBIC_CONSTRUCTION.md),
in its discussion of the child targets and their envelopes, reserves room for every candidate `A'`
within `4δ_j` of an admissible target `A` and states the two public bounds for the child targets
`T_{ik} = (V A' W†)_{ik}/ς_j` (as in Eq. (94) of the paper) of every such candidate: if
`4δ_j ≤ a_j` then `‖T_{ik}‖ ≤ 4 C a_j/σ_j ≤ a_{j+1}`, and `τ(T_{ik}) ≤ μ_{j+1} λ_{j+1}` with
`μ_{j+1} = (1 + 1/n)(μ_j + 4t_j)`. `Sec4/Discharge.lean` proves these bounds on the narrower range
`2δ_j` (`child_bounds_of_flat`, `pairOK_of_flat`, `wordsOK_wc0`); this file states them on the
range `4δ_j` of the description. The proof of `Graded.Count.graded_uniform` uses the narrower
range.

At Lean's constants `C_op = 2 * 10⁶` and `K_a = 4 C_op = 8 * 10⁶`, the bound `4 C a_j/σ_j` of the
description equals `a_{j+1}`, so the operator envelope is stated as `‖T‖ ≤ a_{j+1}`.
The operator step itself is stated for any parent bound. At a level `k < L` (`j = L − 1 − k`),
with `hcard` the cardinality identity of the word register at height `k + 1` and words `p`
satisfying the balancing bounds (`GoodW`) at `A'`: `norm_ctgtP_le_of_flat` gives
`‖T‖ ≤ 2 C_op ‖A'‖/σ_j`; for every `a` with `‖A‖ ≤ a` and `‖A' − A‖ ≤ a`,
`norm_ctgtP_le_of_flat_of_le` gives `‖T‖ ≤ 4 C_op a/σ_j` and `norm_ctgtP_le_of_flat_of_Ka_le` gives
`‖T‖ ≤ a'` for every `K ≥ 4 C_op` and every `a'` with `K a/σ_j ≤ a'` (the amplitude step
`a_{j+1} = K_a a_j/σ_j` of the description for any `K_a ≥ 4C`); and for every `a`, `a'` with
`4δ_j ≤ a`, `‖A‖ ≤ a`, `‖A' − A‖ ≤ 4δ_j` and `4 C_op a/σ_j ≤ a'`, `norm_ctgtP_le_four_C` gives the
chain `‖T‖ ≤ 4 C_op a/σ_j` and `‖T‖ ≤ a'`.
The threshold `t_0 ≤ β/10` of the schedule corollaries is not sharp. Under `S.OK` and `0 < c`,
`mul_del_le_amp_of_le` gives `m δ_j ≤ a_j` for every `j < L` whenever `m t_0 ≤ 1`, so `t_0 ≤ 1/5`
gives `5δ_j ≤ a_j` for `j < L` (`five_mul_del_le_amp_of_le`), and `t_0 ≤ 1/4` gives the `4δ`
corollaries: `pairOK_of_flat_wide_of_OK_of_le` (for `k < L`, `A` admissible at height `k + 1`,
`‖A' − A‖ ≤ 4δ_j`, `hcard` and words satisfying `GoodW` at `A'`) and `pairOK_wc0_wide_of_le`
(given the conclusion of the balancing lemma at `n`, `h31`).
-/

open Matrix Finset
open scoped Matrix.Norms.L2Operator

namespace Graded.Sec4

open Graded.Sec5

namespace Sched

variable {S : Sched} {σf : S.SigmaF} {θ : S.WC}

/-- **The Frobenius envelope for a candidate within `4δ`** (the envelopes, with the child
targets, the balancing bounds and the scale identity `ς_j √D_j λ_{j+1} = λ_j`; the description:
"Also `τ_{z_j}(A' − A) ≤ ‖A' − A‖ ≤ 4δ_j` … therefore give").
Premises: `0 < c`; `k < L`; `A` admissible at height `k + 1`, that is `‖A‖ ≤ a_j` and
`τ(A) ≤ μ_j λ_j` (`j = L − 1 − k` the depth of the parent); `A'` a candidate with
`‖A' − A‖ ≤ 4δ_j`; `hcard` the cardinality identity of the word register at height `k + 1`; and
words `p` satisfying the balancing bounds (`GoodW`) at `A'`.
Conclusion: every child target `T` has `τ(T) ≤ μ_{j+1} λ_{j+1}`, where
`μ_{j+1} = (1 + 1/n)(μ_j + 4t_j)` is `S.μ` (`Sec4/Sched.lean`). No condition `4δ_j ≤ a_j` is
needed for this half. -/
lemma fnorm_ctgtP_le_of_flat_wide {c : ℝ} (hc : 0 < c) {k : ℕ} (hk : k < S.L)
    {A A' : Mat S.shape (k + 1)} (hA : (S.par c).Adm (k + 1) A)
    (hA' : ‖A' - A‖ ≤ 4 * S.del c (S.L - (k + 1)))
    (hcard : Fintype.card (Bits (Fin (S.qk k + 2))) =
      Fintype.card (Fin (S.shape.R k) × Ix S.shape k))
    {p : S.BW k × S.BW k} (hp : GoodW S.n (σf.σ k hcard) A' p.1.1 p.2.1) (cc : Cell S.shape k) :
    fnorm (S.ctgtP σf k A' p cc) / Real.sqrt (S.shape.dim k) ≤
      S.μ c (S.L - k) * S.lam c (S.L - k) := by
  have hdel : ∀ j, S.del c j = S.tt c j * S.lam c j := fun j => by
    rw [tt, div_mul_cancel₀ _ (lam_pos hc j).ne']
  obtain ⟨-, hAf⟩ := hA
  change fnorm A / Real.sqrt (S.shape.dim (k + 1)) ≤
    S.μ c (S.L - (k + 1)) * S.lam c (S.L - (k + 1)) at hAf
  set j := S.L - 1 - k with hj
  have hj1 : S.L - (k + 1) = j := by omega
  have hj2 : S.L - k = j + 1 := by omega
  rw [hj1] at hAf hA'
  have hz : 0 < Real.sqrt (S.shape.dim (k + 1)) :=
    Real.sqrt_pos.2 (by exact_mod_cast dim_pos _ _)
  have hA'f : fnorm A' / Real.sqrt (S.shape.dim (k + 1)) ≤
      (S.μ c j + 4 * S.tt c j) * S.lam c j := by
    have h1 : fnorm A' ≤ fnorm A + fnorm (A' - A) := by
      have := fnorm_add_le A (A' - A)
      rwa [add_sub_cancel] at this
    have h2 := fnorm_le_sqrt_mul (A' - A)
    rw [card_Ix] at h2
    have h3 : fnorm (A' - A) ≤ Real.sqrt (S.shape.dim (k + 1)) * (4 * S.del c j) :=
      h2.trans (mul_le_mul_of_nonneg_left hA' (Real.sqrt_nonneg _))
    rw [div_le_iff₀ hz] at hAf ⊢
    rw [hdel] at h3
    nlinarith
  set σ := σf.σ k hcard with hσ
  have hvw : S.vwP σf k p = (Matrix.reindex σ σ (Circ.listOp p.1.1),
      Matrix.reindex σ σ (Circ.listOp p.2.1)) := by
    unfold vwP
    rw [dif_pos hcard]
  obtain ⟨-, hg2⟩ := hp cc.1 cc.2
  have hT : S.ctgtP σf k A' p cc = (((S.ςd j)⁻¹ : ℝ) : ℂ) •
      Sec3.cell (Matrix.reindex σ σ (Circ.listOp p.1.1) * A' *
        (Matrix.reindex σ σ (Circ.listOp p.2.1))ᴴ) cc.1 cc.2 := by
    unfold ctgtP
    rw [S.ςh_succ hk, hvw]
    rfl
  set M := Sec3.cell (Matrix.reindex σ σ (Circ.listOp p.1.1) * A' *
        (Matrix.reindex σ σ (Circ.listOp p.2.1))ᴴ) cc.1 cc.2 with hM
  have hςp := S.ςd_pos j
  have hinv : (S.ςd j)⁻¹ / Real.sqrt (2 ^ S.e j) = 2 / S.σ j := S.ςd_inv_div j
  have hRk : (S.shape.R k : ℝ) = 2 ^ S.e j := by rw [S.R_eq hk]; push_cast; rfl
  rw [hRk] at hg2
  have hσp := S.σ_pos j
  rw [hj2, hT, fnorm_smul, Complex.norm_real, Real.norm_of_nonneg (inv_pos.2 hςp).le]
  rw [lam_succ]
  have hdk : (Fintype.card (Ix S.shape k) : ℝ) = S.shape.dim k := by rw [card_Ix]
  have hdk1 : (2 : ℝ) ^ S.e j * (Fintype.card (Ix S.shape k) : ℝ) = S.shape.dim (k + 1) := by
    rw [hdk, ← hRk, show S.shape.dim (k + 1) = S.shape.R k * S.shape.dim k from rfl,
      Nat.cast_mul]
  rw [hdk1, hdk] at hg2
  have hn0 : (0 : ℝ) ≤ 1 + 1 / (S.n : ℝ) := by positivity
  have hμ : S.μ c (j + 1) = (1 + 1 / (S.n : ℝ)) * (S.μ c j + 4 * S.tt c j) := rfl
  rw [hμ]
  calc (S.ςd j)⁻¹ * fnorm M / Real.sqrt (S.shape.dim k)
      = (S.ςd j)⁻¹ * (fnorm M / Real.sqrt (S.shape.dim k)) := by ring
    _ ≤ (S.ςd j)⁻¹ * ((1 + 1 / (S.n : ℝ)) * (fnorm A' / Real.sqrt (S.shape.dim (k + 1))) /
          Real.sqrt (2 ^ S.e j)) := mul_le_mul_of_nonneg_left hg2 (inv_pos.2 hςp).le
    _ = (1 + 1 / (S.n : ℝ)) * (fnorm A' / Real.sqrt (S.shape.dim (k + 1))) *
          ((S.ςd j)⁻¹ / Real.sqrt (2 ^ S.e j)) := by ring
    _ = (1 + 1 / (S.n : ℝ)) * (fnorm A' / Real.sqrt (S.shape.dim (k + 1))) * (2 / S.σ j) := by
        rw [hinv]
    _ ≤ (1 + 1 / (S.n : ℝ)) * ((S.μ c j + 4 * S.tt c j) * S.lam c j) * (2 / S.σ j) := by
        gcongr
    _ = (1 + 1 / (S.n : ℝ)) * (S.μ c j + 4 * S.tt c j) * (S.lam c j * (2 / S.σ j)) := by ring

/-- **The envelopes for a candidate within `4δ`** (with the child targets, the balancing bounds
and the amplitude step; the paragraph of the description from "We reserve room for every candidate
within `4δ_j` of `A`" to the envelopes).
Premises: `0 < c`; `k < L`; `4δ_j ≤ a_j` (`j = L − 1 − k` the depth of the parent, the
condition "If `4δ_j ≤ a_j`" of the description); `A` admissible at height `k + 1`, that is
`‖A‖ ≤ a_j` and `τ(A) ≤ μ_j λ_j`; `A'` a candidate with `‖A' − A‖ ≤ 4δ_j`; `hcard` the cardinality
identity of the word register at height `k + 1`; and words `p` satisfying the balancing bounds
(`GoodW`) at `A'`.
Conclusion: every child target `T` has `‖T‖ ≤ a_{j+1}` (the bound `4 C a_j/σ_j`, equal to
`a_{j+1}` at `K_a = 4 C_op`) and `τ(T) ≤ μ_{j+1} λ_{j+1}` with
`μ_{j+1} = (1 + 1/n)(μ_j + 4t_j)`. The condition `4δ_j ≤ a_j` is used only for the operator
bound (`‖A'‖ ≤ 2a_j`); the Frobenius half alone is `fnorm_ctgtP_le_of_flat_wide`. -/
lemma child_bounds_of_flat_wide {c : ℝ} (hc : 0 < c) {k : ℕ} (hk : k < S.L)
    (hdl : 4 * S.del c (S.L - (k + 1)) ≤ S.amp c (S.L - (k + 1)))
    {A A' : Mat S.shape (k + 1)} (hA : (S.par c).Adm (k + 1) A)
    (hA' : ‖A' - A‖ ≤ 4 * S.del c (S.L - (k + 1)))
    (hcard : Fintype.card (Bits (Fin (S.qk k + 2))) =
      Fintype.card (Fin (S.shape.R k) × Ix S.shape k))
    {p : S.BW k × S.BW k} (hp : GoodW S.n (σf.σ k hcard) A' p.1.1 p.2.1) (cc : Cell S.shape k) :
    ‖S.ctgtP σf k A' p cc‖ ≤ S.amp c (S.L - k) ∧
      fnorm (S.ctgtP σf k A' p cc) / Real.sqrt (S.shape.dim k) ≤
        S.μ c (S.L - k) * S.lam c (S.L - k) := by
  refine ⟨?_, S.fnorm_ctgtP_le_of_flat_wide hc hk hA hA' hcard hp cc⟩
  obtain ⟨hAn, -⟩ := hA
  change ‖A‖ ≤ S.amp c (S.L - (k + 1)) at hAn
  set j := S.L - 1 - k with hj
  have hj1 : S.L - (k + 1) = j := by omega
  have hj2 : S.L - k = j + 1 := by omega
  rw [hj1] at hAn hA' hdl
  have hA'n : ‖A'‖ ≤ 2 * S.amp c j := by
    calc ‖A'‖ = ‖A + (A' - A)‖ := by rw [add_sub_cancel]
      _ ≤ ‖A‖ + ‖A' - A‖ := norm_add_le _ _
      _ ≤ 2 * S.amp c j := by linarith
  set σ := σf.σ k hcard with hσ
  have hvw : S.vwP σf k p = (Matrix.reindex σ σ (Circ.listOp p.1.1),
      Matrix.reindex σ σ (Circ.listOp p.2.1)) := by
    unfold vwP
    rw [dif_pos hcard]
  obtain ⟨hg1, -⟩ := hp cc.1 cc.2
  have hT : S.ctgtP σf k A' p cc = (((S.ςd j)⁻¹ : ℝ) : ℂ) •
      Sec3.cell (Matrix.reindex σ σ (Circ.listOp p.1.1) * A' *
        (Matrix.reindex σ σ (Circ.listOp p.2.1))ᴴ) cc.1 cc.2 := by
    unfold ctgtP
    rw [S.ςh_succ hk, hvw]
    rfl
  set M := Sec3.cell (Matrix.reindex σ σ (Circ.listOp p.1.1) * A' *
        (Matrix.reindex σ σ (Circ.listOp p.2.1))ᴴ) cc.1 cc.2 with hM
  have hςp := S.ςd_pos j
  have hinv : (S.ςd j)⁻¹ / Real.sqrt (2 ^ S.e j) = 2 / S.σ j := S.ςd_inv_div j
  have hRk : (S.shape.R k : ℝ) = 2 ^ S.e j := by rw [S.R_eq hk]; push_cast; rfl
  rw [hRk] at hg1
  have hσp := S.σ_pos j
  rw [hj2, hT, norm_smul, Complex.norm_real, Real.norm_of_nonneg (inv_pos.2 hςp).le]
  rw [amp_succ]
  have hC : 2 * Real.sqrt Net.Cnet = 2 * 10 ^ 6 := Sec3.two_sqrt_Cnet
  rw [hC] at hg1
  have hK : Ka = 8 * 10 ^ 6 := rfl
  calc (S.ςd j)⁻¹ * ‖M‖ ≤ (S.ςd j)⁻¹ * (2 * 10 ^ 6 * ‖A'‖ / Real.sqrt (2 ^ S.e j)) :=
        mul_le_mul_of_nonneg_left hg1 (inv_pos.2 hςp).le
    _ = 2 * 10 ^ 6 * ‖A'‖ * ((S.ςd j)⁻¹ / Real.sqrt (2 ^ S.e j)) := by ring
    _ = 2 * 10 ^ 6 * ‖A'‖ * (2 / S.σ j) := by rw [hinv]
    _ ≤ 2 * 10 ^ 6 * (2 * S.amp c j) * (2 / S.σ j) := by gcongr
    _ = S.amp c j * (Ka / S.σ j) := by rw [hK]; ring

/-- **Flat words are admissible at every candidate within `4δ`** (the envelopes in the
form of the admissibility predicate `Adm`, which is `‖T‖ ≤ a` and `τ(T) ≤ μλ`).
Premises: `0 < c`; `k < L`; `4δ_j ≤ a_j` (`j = L − 1 − k`); `A` admissible at height `k + 1`;
`‖A' − A‖ ≤ 4δ_j`; `hcard` the cardinality identity of the word register at height `k + 1`; and
words `p` satisfying the balancing bounds (`GoodW`) at `A'`.
Conclusion: every child target of `p` at `A'` is admissible at height `k` (`PairOK`). -/
lemma pairOK_of_flat_wide {c : ℝ} (hc : 0 < c) {k : ℕ} (hk : k < S.L)
    (hdl : 4 * S.del c (S.L - (k + 1)) ≤ S.amp c (S.L - (k + 1)))
    {A A' : Mat S.shape (k + 1)} (hA : (S.par c).Adm (k + 1) A)
    (hA' : ‖A' - A‖ ≤ 4 * S.del c (S.L - (k + 1)))
    (hcard : Fintype.card (Bits (Fin (S.qk k + 2))) =
      Fintype.card (Fin (S.shape.R k) × Ix S.shape k))
    {p : S.BW k × S.BW k} (hp : GoodW S.n (σf.σ k hcard) A' p.1.1 p.2.1) :
    S.PairOK σf c k A' p := by
  intro cc
  obtain ⟨h1, h2⟩ := S.child_bounds_of_flat_wide hc hk hdl hA hA' hcard hp cc
  exact ⟨h1, h2⟩

/-- **The operator block estimate divided by `ς_j`** (the child targets with the operator
balancing bound; the description, "dividing the operator block estimate by `ς_j`", before the
envelopes).
Premises: `k < L`; `A'` any matrix at height `k + 1`; `hcard` the cardinality identity of the word
register at height `k + 1`; and words `p` satisfying the balancing bounds (`GoodW`) at `A'`.
Conclusion: every child target `T` of `p` at `A'` has `‖T‖ ≤ 2 C ‖A'‖/σ_j`, where
`C = 2 · 10⁶ = 2 √C_net` is the operator constant of the balancing lemma (`Sec3.two_sqrt_Cnet`) and
`j = L − 1 − k`. No admissible parent, no condition on `c`, no `S.OK`. -/
lemma norm_ctgtP_le_of_flat {k : ℕ} (hk : k < S.L) {A' : Mat S.shape (k + 1)}
    (hcard : Fintype.card (Bits (Fin (S.qk k + 2))) =
      Fintype.card (Fin (S.shape.R k) × Ix S.shape k))
    {p : S.BW k × S.BW k} (hp : GoodW S.n (σf.σ k hcard) A' p.1.1 p.2.1) (cc : Cell S.shape k) :
    ‖S.ctgtP σf k A' p cc‖ ≤ 2 * (2 * 10 ^ 6) * ‖A'‖ / S.σ (S.L - (k + 1)) := by
  set j := S.L - 1 - k with hj
  have hj1 : S.L - (k + 1) = j := by omega
  rw [hj1]
  set σ := σf.σ k hcard with hσ
  have hvw : S.vwP σf k p = (Matrix.reindex σ σ (Circ.listOp p.1.1),
      Matrix.reindex σ σ (Circ.listOp p.2.1)) := by
    unfold vwP
    rw [dif_pos hcard]
  obtain ⟨hg1, -⟩ := hp cc.1 cc.2
  have hT : S.ctgtP σf k A' p cc = (((S.ςd j)⁻¹ : ℝ) : ℂ) •
      Sec3.cell (Matrix.reindex σ σ (Circ.listOp p.1.1) * A' *
        (Matrix.reindex σ σ (Circ.listOp p.2.1))ᴴ) cc.1 cc.2 := by
    unfold ctgtP
    rw [S.ςh_succ hk, hvw]
    rfl
  set M := Sec3.cell (Matrix.reindex σ σ (Circ.listOp p.1.1) * A' *
        (Matrix.reindex σ σ (Circ.listOp p.2.1))ᴴ) cc.1 cc.2 with hM
  have hςp := S.ςd_pos j
  have hinv : (S.ςd j)⁻¹ / Real.sqrt (2 ^ S.e j) = 2 / S.σ j := S.ςd_inv_div j
  have hRk : (S.shape.R k : ℝ) = 2 ^ S.e j := by rw [S.R_eq hk]; push_cast; rfl
  rw [hRk] at hg1
  rw [hT, norm_smul, Complex.norm_real, Real.norm_of_nonneg (inv_pos.2 hςp).le]
  have hC : 2 * Real.sqrt Net.Cnet = 2 * 10 ^ 6 := Sec3.two_sqrt_Cnet
  rw [hC] at hg1
  calc (S.ςd j)⁻¹ * ‖M‖ ≤ (S.ςd j)⁻¹ * (2 * 10 ^ 6 * ‖A'‖ / Real.sqrt (2 ^ S.e j)) :=
        mul_le_mul_of_nonneg_left hg1 (inv_pos.2 hςp).le
    _ = 2 * 10 ^ 6 * ‖A'‖ * ((S.ςd j)⁻¹ / Real.sqrt (2 ^ S.e j)) := by ring
    _ = 2 * 10 ^ 6 * ‖A'‖ * (2 / S.σ j) := by rw [hinv]
    _ = 2 * (2 * 10 ^ 6) * ‖A'‖ / S.σ j := by ring

/-- **The chain `‖T‖ ≤ 4 C a/σ_j ≤ a'`** (the child targets and the operator balancing bound; the
description before the envelopes: "If `4δ_j ≤ a_j`, then `‖A'‖ ≤ 2a_j`; … `‖T_{ik}‖ ≤ 4Ca_j/σ_j
≤ a_{j+1}`"), for any parent bound `a` in place of `a_j` and any successor bound `a'` in place of
`a_{j+1}` (so the amplitude step `a_{j+1} = K_a a_j/σ_j` for any `K_a ≥ 4C`).
Premises: `k < L`; `4δ_j ≤ a` (`j = L − 1 − k`, `δ_j = S.del c j` for any real `c`); `‖A‖ ≤ a`;
`‖A' − A‖ ≤ 4δ_j`; `4 C a/σ_j ≤ a'` with `C = 2 · 10⁶`; `hcard` the cardinality identity of the
word register at height `k + 1`; and words `p` satisfying the balancing bounds (`GoodW`) at `A'`.
Conclusion: every child target `T` of `p` at `A'` has `‖T‖ ≤ 4 C a/σ_j` and `‖T‖ ≤ a'`. -/
lemma norm_ctgtP_le_four_C {c : ℝ} {k : ℕ} (hk : k < S.L) {a a' : ℝ}
    (hdl : 4 * S.del c (S.L - (k + 1)) ≤ a) {A A' : Mat S.shape (k + 1)} (hA : ‖A‖ ≤ a)
    (hA' : ‖A' - A‖ ≤ 4 * S.del c (S.L - (k + 1)))
    (ha' : 4 * (2 * 10 ^ 6) * a / S.σ (S.L - (k + 1)) ≤ a')
    (hcard : Fintype.card (Bits (Fin (S.qk k + 2))) =
      Fintype.card (Fin (S.shape.R k) × Ix S.shape k))
    {p : S.BW k × S.BW k} (hp : GoodW S.n (σf.σ k hcard) A' p.1.1 p.2.1) (cc : Cell S.shape k) :
    ‖S.ctgtP σf k A' p cc‖ ≤ 4 * (2 * 10 ^ 6) * a / S.σ (S.L - (k + 1)) ∧
      ‖S.ctgtP σf k A' p cc‖ ≤ a' := by
  have h := S.norm_ctgtP_le_of_flat hk hcard hp cc
  have hA'n : ‖A'‖ ≤ 2 * a := by
    calc ‖A'‖ = ‖A + (A' - A)‖ := by rw [add_sub_cancel]
      _ ≤ ‖A‖ + ‖A' - A‖ := norm_add_le _ _
      _ ≤ 2 * a := by linarith
  have hσp := S.σ_pos (S.L - (k + 1))
  have h2 : ‖S.ctgtP σf k A' p cc‖ ≤ 4 * (2 * 10 ^ 6) * a / S.σ (S.L - (k + 1)) := by
    refine h.trans ?_
    apply div_le_div_of_nonneg_right _ hσp.le
    linarith
  exact ⟨h2, h2.trans ha'⟩

/-- **The operator estimate preceding the envelopes for any parent bound** (the child targets and
the operator balancing bound; the description before the envelopes: "`‖A'‖ ≤ 2a_j`; dividing the
operator block estimate by `ς_j` gives `‖T_{ik}‖ ≤ 4Ca_j/σ_j`").
Premises: `k < L`; a real `a` with `‖A‖ ≤ a` and `‖A' − A‖ ≤ a` (so `‖A'‖ ≤ 2a`; the conditions
`4δ_j ≤ a_j` and `‖A' − A‖ ≤ 4δ_j` of the description imply the second); `hcard` the cardinality
identity of the word register at height `k + 1`; and words `p` satisfying the balancing bounds
(`GoodW`) at `A'`.
Conclusion: every child target `T` of `p` at `A'` has `‖T‖ ≤ 4 C a/σ_j`, where `C = 2 √C_net`
(`= 2 · 10⁶`, `Sec3.two_sqrt_Cnet`) is the operator constant of the balancing lemma and
`j = L − 1 − k`.
The operator conjunct of `child_bounds_of_flat_wide` is the case `a = a_j`. -/
lemma norm_ctgtP_le_of_flat_of_le {k : ℕ} (hk : k < S.L) {a : ℝ}
    {A A' : Mat S.shape (k + 1)} (hAn : ‖A‖ ≤ a) (hA' : ‖A' - A‖ ≤ a)
    (hcard : Fintype.card (Bits (Fin (S.qk k + 2))) =
      Fintype.card (Fin (S.shape.R k) × Ix S.shape k))
    {p : S.BW k × S.BW k} (hp : GoodW S.n (σf.σ k hcard) A' p.1.1 p.2.1) (cc : Cell S.shape k) :
    ‖S.ctgtP σf k A' p cc‖ ≤ 4 * (2 * Real.sqrt Net.Cnet) * a / S.σ (S.L - (k + 1)) := by
  have h := S.norm_ctgtP_le_of_flat hk hcard hp cc
  have hA'n : ‖A'‖ ≤ 2 * a := by
    calc ‖A'‖ = ‖A + (A' - A)‖ := by rw [add_sub_cancel]
      _ ≤ ‖A‖ + ‖A' - A‖ := norm_add_le _ _
      _ ≤ 2 * a := by linarith
  have hσp := S.σ_pos (S.L - (k + 1))
  rw [Sec3.two_sqrt_Cnet]
  refine h.trans ?_
  apply div_le_div_of_nonneg_right _ hσp.le
  linarith

/-- **The recurrence step for every `K_a ≥ 4C`** (the amplitude step: "fix `K_a ≥ max{2, 4C}`",
`a_{j+1} = K_a a_j/σ_j`; with the child targets, the operator balancing bound and the operator step
before the envelopes: "`‖T_{ik}‖ ≤ 4Ca_j/σ_j ≤ a_{j+1}`").
Premises: `k < L`; a real `K` with `4 C ≤ K`, `C = 2 √C_net` the operator constant of the
balancing lemma; a real `aNext` with `K a/σ_j ≤ aNext` (`j = L − 1 − k`); `‖A‖ ≤ a`;
`‖A' − A‖ ≤ a`; `hcard` the cardinality identity of the word register at height `k + 1`; and
words `p` satisfying the balancing bounds (`GoodW`) at `A'`.
Conclusion: every child target `T` of `p` at `A'` has `‖T‖ ≤ aNext`. The operator conjunct of
`child_bounds_of_flat_wide` is the case `a = a_j`, `K = K_a = 8 · 10⁶`, `aNext = a_{j+1}`. -/
lemma norm_ctgtP_le_of_flat_of_Ka_le {k : ℕ} (hk : k < S.L) {a K aNext : ℝ}
    (hK : 4 * (2 * Real.sqrt Net.Cnet) ≤ K) (hnext : K / S.σ (S.L - (k + 1)) * a ≤ aNext)
    {A A' : Mat S.shape (k + 1)} (hAn : ‖A‖ ≤ a) (hA' : ‖A' - A‖ ≤ a)
    (hcard : Fintype.card (Bits (Fin (S.qk k + 2))) =
      Fintype.card (Fin (S.shape.R k) × Ix S.shape k))
    {p : S.BW k × S.BW k} (hp : GoodW S.n (σf.σ k hcard) A' p.1.1 p.2.1) (cc : Cell S.shape k) :
    ‖S.ctgtP σf k A' p cc‖ ≤ aNext := by
  have h := S.norm_ctgtP_le_of_flat_of_le hk hAn hA' hcard hp cc
  have ha : 0 ≤ a := (norm_nonneg _).trans hAn
  have hσp := S.σ_pos (S.L - (k + 1))
  refine h.trans (le_trans ?_ hnext)
  rw [div_mul_eq_mul_div]
  apply div_le_div_of_nonneg_right _ hσp.le
  nlinarith

/-- **The schedule gives `5δ_j ≤ a_j`** (the description, "Choosing the dimensions and
summing the errors": "we may ensure `5δ_j ≤ a_j`, hence `4δ_j ≤ a_j`").
Premises: `S.OK`; `0 < c`; `t_0 = K₁ r_0² c² ≤ β/10`; `j < L`.
Conclusion: `5δ_j ≤ a_j`. -/
lemma five_mul_del_le_amp (hS : S.OK) {c : ℝ} (hc : 0 < c)
    (ht0 : K₁ * S.rr 0 ^ 2 * c ^ 2 ≤ β / 10) {j : ℕ} (hj : j < S.L) :
    5 * S.del c j ≤ S.amp c j := by
  have ht00 : S.tt c 0 = K₁ * S.rr 0 ^ 2 * c ^ 2 := tt_zero hc
  have h1 : S.tt c j ≤ β / 10 := (tt_le_zero hS hc j hj).trans (ht00 ▸ ht0)
  have hβ : β = 1 / 256 := rfl
  have hdel : S.del c j = S.tt c j * S.lam c j := by
    rw [tt, div_mul_cancel₀ _ (lam_pos hc j).ne']
  rw [hdel]
  have h2 := lam_le_amp (S := S) hc j
  have h3 := lam_pos (S := S) hc j
  have h4 := tt_pos (S := S) hc j
  rw [hβ] at h1
  nlinarith

/-- **The sharp threshold for `5δ_j ≤ a_j`** (the description, "Choosing the dimensions
and summing the errors": "`t_0 = K_1(c r_0)²` may be any prescribed fraction of `β` … Since
`λ_j ≤ a_j` … we may ensure `5δ_j ≤ a_j`").
Premises: `S.OK`; `0 < c`; `t_0 = K₁ r_0² c² ≤ 1/5` (also necessary at `j = 0`, where
`δ_0 = t_0 a_0`); `j < L`.
Conclusion: `5δ_j ≤ a_j`. `five_mul_del_le_amp` is the case `t_0 ≤ β/10`. -/
lemma five_mul_del_le_amp_of_le (hS : S.OK) {c : ℝ} (hc : 0 < c)
    (ht0 : K₁ * S.rr 0 ^ 2 * c ^ 2 ≤ 1 / 5) {j : ℕ} (hj : j < S.L) :
    5 * S.del c j ≤ S.amp c j := by
  have ht00 : S.tt c 0 = K₁ * S.rr 0 ^ 2 * c ^ 2 := tt_zero hc
  have h1 : S.tt c j ≤ 1 / 5 := (tt_le_zero hS hc j hj).trans (ht00 ▸ ht0)
  have hdel : S.del c j = S.tt c j * S.lam c j := by
    rw [tt, div_mul_cancel₀ _ (lam_pos hc j).ne']
  rw [hdel]
  have h2 := lam_le_amp (S := S) hc j
  have h3 := lam_pos (S := S) hc j
  have h4 := tt_pos (S := S) hc j
  nlinarith

/-- **Flat words are admissible at every candidate within `4δ`, for the schedule**
(the envelopes; the description: "This verifies the envelopes for all candidate targets"), the
case of `pairOK_of_flat_wide` in which `4δ_j ≤ a_j` comes from the choice of `c`
(`five_mul_del_le_amp`).
Premises: `S.OK`; `0 < c`; `t_0 = K₁ r_0² c² ≤ β/10`; `k < L`; `A` admissible at height `k + 1`;
`‖A' − A‖ ≤ 4δ_j` (`j = L − 1 − k`); `hcard` the cardinality identity of the word register at
height `k + 1`; and words `p` satisfying the balancing bounds (`GoodW`) at `A'`.
Conclusion: every child target of `p` at `A'` is admissible at height `k` (`PairOK`). -/
lemma pairOK_of_flat_wide_of_OK (hS : S.OK) {c : ℝ} (hc : 0 < c)
    (ht0 : K₁ * S.rr 0 ^ 2 * c ^ 2 ≤ β / 10) {k : ℕ} (hk : k < S.L)
    {A A' : Mat S.shape (k + 1)} (hA : (S.par c).Adm (k + 1) A)
    (hA' : ‖A' - A‖ ≤ 4 * S.del c (S.L - (k + 1)))
    (hcard : Fintype.card (Bits (Fin (S.qk k + 2))) =
      Fintype.card (Fin (S.shape.R k) × Ix S.shape k))
    {p : S.BW k × S.BW k} (hp : GoodW S.n (σf.σ k hcard) A' p.1.1 p.2.1) :
    S.PairOK σf c k A' p := by
  have h5 := S.five_mul_del_le_amp hS hc ht0 (j := S.L - (k + 1)) (by omega)
  have hdp := del_pos (S := S) hc (S.L - (k + 1))
  exact S.pairOK_of_flat_wide hc hk (by linarith) hA hA' hcard hp

/-- **The canonical words are admissible at every candidate within `4δ`** (the envelopes
with the words of the balancing lemma; the description: "This verifies the envelopes for all
candidate targets, including those not used in the final program"), the `4δ` range of
`wordsOK_wc0`.
Premises: `S.OK`; `0 < c`; `t_0 = K₁ r_0² c² ≤ β/10`; and the conclusion of the balancing lemma
at this `n` (`h31`, as in `wordsOK_wc0`).
Conclusion: for every `k < L`, every admissible target `A` at height `k + 1` and every candidate
`A'` with `‖A' − A‖ ≤ 4δ_j` (`j = L − 1 − k`), the canonical words `wc0` at `A'` are admissible
(`PairOK`). -/
lemma pairOK_wc0_wide (hS : S.OK) {c : ℝ} (hc : 0 < c)
    (ht0 : K₁ * S.rr 0 ^ 2 * c ^ 2 ≤ β / 10)
    (h31 : ∀ (q' D : ℕ) (Y : Type) [Fintype Y] [DecidableEq Y]
      (σ : Bits (Fin (q' + 2)) ≃ Fin D × Y),
      5 / 8 * ((S.n : ℝ) - 1) ≤ (q' : ℝ) + 2 → q' + 2 ≤ S.n → (S.n : ℝ) ^ 5 ≤ Fintype.card Y →
      ∀ A : Matrix (Fin D × Y) (Fin D × Y) ℂ, GoodWL S.n σ A) :
    ∀ k < S.L, ∀ A : Mat S.shape (k + 1), (S.par c).Adm (k + 1) A →
      ∀ A' : Mat S.shape (k + 1), ‖A' - A‖ ≤ 4 * S.del c (S.L - (k + 1)) →
        S.PairOK σf c k A' (S.wc0 σf k A') := by
  intro k hk A hA A' hA'
  have hcard := S.card_qk hS hk
  obtain ⟨r1, r2, r3⟩ := S.range_qk hS hk
  have hex : GoodWL S.n (σf.σ k hcard) A' :=
    h31 (S.qk k) (S.shape.R k) (Ix S.shape k) (σf.σ k hcard) r1 r2 r3 A'
  have hθ : S.wc0 σf k A' = (⟨hex.choose, hex.choose_spec.choose_spec.1⟩,
      ⟨hex.choose_spec.choose, hex.choose_spec.choose_spec.2.1⟩) := by
    unfold wc0
    rw [dif_pos hcard, dif_pos hex]
  rw [hθ]
  exact S.pairOK_of_flat_wide_of_OK hS hc ht0 hk hA hA' hcard hex.choose_spec.choose_spec.2.2

/-- **`m δ_j ≤ a_j` whenever `m t_0 ≤ 1`** (the description, "Choosing the dimensions
and summing the errors": "`t_0 = K_1(c r_0)²` may be any prescribed fraction of `β` … Since
`λ_j ≤ a_j` … we may ensure `5δ_j ≤ a_j`, hence `4δ_j ≤ a_j`"; from `t_j ≤ t_0` and `λ_j ≤ a_j`).
Premises: `S.OK`; `0 < c`; a real `m` with `m t_0 ≤ 1`, `t_0 = K₁ r_0² c²`; `j < L`. No sign
condition on `m` (for `m < 0` the bound is trivial).
Conclusion: `m δ_j ≤ a_j`. The cutoff is sharp at `j = 0`, where `λ_0 = a_0 = c` and
`δ_0 = t_0 a_0`. `m = 5`, `t_0 ≤ 1/5` gives `5δ_j ≤ a_j` (`five_mul_del_le_amp_of_le`). -/
lemma mul_del_le_amp_of_le (hS : S.OK) {c m : ℝ} (hc : 0 < c)
    (ht0 : m * (K₁ * S.rr 0 ^ 2 * c ^ 2) ≤ 1) {j : ℕ} (hj : j < S.L) :
    m * S.del c j ≤ S.amp c j := by
  have ht00 : S.tt c 0 = K₁ * S.rr 0 ^ 2 * c ^ 2 := tt_zero hc
  have h1 : S.tt c j ≤ S.tt c 0 := tt_le_zero hS hc j hj
  rw [← ht00] at ht0
  have hdel : S.del c j = S.tt c j * S.lam c j := by
    rw [tt, div_mul_cancel₀ _ (lam_pos hc j).ne']
  rw [hdel]
  have h2 := lam_le_amp (S := S) hc j
  have h3 := lam_pos (S := S) hc j
  have h4 := tt_pos (S := S) hc j
  rcases le_or_gt m 0 with hm | hm
  · have : m * (S.tt c j * S.lam c j) ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg hm (mul_pos h4 h3).le
    linarith
  · have h5 : m * S.tt c j ≤ 1 := (mul_le_mul_of_nonneg_left h1 hm.le).trans ht0
    have h6 : m * S.tt c j * S.lam c j ≤ 1 * S.lam c j :=
      mul_le_mul_of_nonneg_right h5 h3.le
    nlinarith

/-- **Flat words are admissible at every candidate within `4δ`, for the schedule, at the sharp
threshold** (the envelopes; the description: "we may ensure `5δ_j ≤ a_j`, hence
`4δ_j ≤ a_j`"; "This verifies the envelopes for all candidate targets"), the case of
`pairOK_of_flat_wide` in which `4δ_j ≤ a_j` comes from `t_0 ≤ 1/4` (`mul_del_le_amp_of_le`).
Premises: `S.OK`; `0 < c`; `t_0 = K₁ r_0² c² ≤ 1/4`; `k < L`; `A` admissible at height `k + 1`;
`‖A' − A‖ ≤ 4δ_j` (`j = L − 1 − k`); `hcard` the cardinality identity of the word register at
height `k + 1`; and words `p` satisfying the balancing bounds (`GoodW`) at `A'`.
Conclusion: every child target of `p` at `A'` is admissible at height `k` (`PairOK`).
`pairOK_of_flat_wide_of_OK` is the case `t_0 ≤ β/10`. -/
lemma pairOK_of_flat_wide_of_OK_of_le (hS : S.OK) {c : ℝ} (hc : 0 < c)
    (ht0 : K₁ * S.rr 0 ^ 2 * c ^ 2 ≤ 1 / 4) {k : ℕ} (hk : k < S.L)
    {A A' : Mat S.shape (k + 1)} (hA : (S.par c).Adm (k + 1) A)
    (hA' : ‖A' - A‖ ≤ 4 * S.del c (S.L - (k + 1)))
    (hcard : Fintype.card (Bits (Fin (S.qk k + 2))) =
      Fintype.card (Fin (S.shape.R k) × Ix S.shape k))
    {p : S.BW k × S.BW k} (hp : GoodW S.n (σf.σ k hcard) A' p.1.1 p.2.1) :
    S.PairOK σf c k A' p := by
  have h4 := S.mul_del_le_amp_of_le hS (m := 4) hc (by linarith) (j := S.L - (k + 1))
    (by omega)
  exact S.pairOK_of_flat_wide hc hk h4 hA hA' hcard hp

/-- **The canonical words are admissible at every candidate within `4δ`, at the sharp threshold**
(the envelopes with the words of the balancing lemma; the description: "This verifies the
envelopes for all candidate targets, including those not used in the final program").
Premises: `S.OK`; `0 < c`; `t_0 = K₁ r_0² c² ≤ 1/4`; and the conclusion of the balancing lemma
at this `n` (`h31`, as in `wordsOK_wc0`).
Conclusion: for every `k < L`, every admissible target `A` at height `k + 1` and every candidate
`A'` with `‖A' − A‖ ≤ 4δ_j` (`j = L − 1 − k`), the canonical words `wc0` at `A'` are admissible
(`PairOK`). `pairOK_wc0_wide` is the case `t_0 ≤ β/10`. -/
lemma pairOK_wc0_wide_of_le (hS : S.OK) {c : ℝ} (hc : 0 < c)
    (ht0 : K₁ * S.rr 0 ^ 2 * c ^ 2 ≤ 1 / 4)
    (h31 : ∀ (q' D : ℕ) (Y : Type) [Fintype Y] [DecidableEq Y]
      (σ : Bits (Fin (q' + 2)) ≃ Fin D × Y),
      5 / 8 * ((S.n : ℝ) - 1) ≤ (q' : ℝ) + 2 → q' + 2 ≤ S.n → (S.n : ℝ) ^ 5 ≤ Fintype.card Y →
      ∀ A : Matrix (Fin D × Y) (Fin D × Y) ℂ, GoodWL S.n σ A) :
    ∀ k < S.L, ∀ A : Mat S.shape (k + 1), (S.par c).Adm (k + 1) A →
      ∀ A' : Mat S.shape (k + 1), ‖A' - A‖ ≤ 4 * S.del c (S.L - (k + 1)) →
        S.PairOK σf c k A' (S.wc0 σf k A') := by
  intro k hk A hA A' hA'
  have hcard := S.card_qk hS hk
  obtain ⟨r1, r2, r3⟩ := S.range_qk hS hk
  have hex : GoodWL S.n (σf.σ k hcard) A' :=
    h31 (S.qk k) (S.shape.R k) (Ix S.shape k) (σf.σ k hcard) r1 r2 r3 A'
  have hθ : S.wc0 σf k A' = (⟨hex.choose, hex.choose_spec.choose_spec.1⟩,
      ⟨hex.choose_spec.choose, hex.choose_spec.choose_spec.2.1⟩) := by
    unfold wc0
    rw [dif_pos hcard, dif_pos hex]
  rw [hθ]
  exact S.pairOK_of_flat_wide_of_OK_of_le hS hc ht0 hk hA hA' hcard
    hex.choose_spec.choose_spec.2.2

end Sched

end Graded.Sec4
