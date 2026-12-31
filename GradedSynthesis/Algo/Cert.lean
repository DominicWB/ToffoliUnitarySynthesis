import GradedSynthesis.Algo.Final

/-!
# The charged tests decide the compiler's predicates (Section 8)

The charges of `Algo/Compile.lean` are the actual costs of exact tests; this file shows that
these tests **decide exactly** the predicates used by the compiler, equality included:

* `aS_sq`, `tauS_sq`: the squared thresholds `a_h²` and `τ_h²` of the basis search are explicit
  rationals `aNum/aDen` and `tNum/tDen` with power-of-two (times `(n+1)^{2j}`, `(n+2)^{2j}`)
  numerators and denominators;
* `nodeOK_iff_tests`: at every admissible target, **the compiler's local test `NodeOK` holds iff
  for every cell the PSD test of `hintF` succeeds (operator norm) and the integer comparison of
  `frobTest_iff` holds (Frobenius norm)** — the tests charged in `tcC`;
* `rootOK_iff_test`: for every tree passing the compiler's tests and every leaf draw, **the root
  test `‖B − A‖ ≤ c/4` holds iff the PSD test charged in `acC` succeeds** on the actual block.
-/

open Matrix
open scoped Matrix.Norms.L2Operator

set_option synthInstance.maxSize 2048

namespace Graded

namespace Algo

open Round Sec5 Depth Prog Precision Upper

/-- `a_j² = 2^{12 j + Σ u_i} / 2^{20 + 2 Σ f(u_i)}`. -/
lemma aa_sq (u : ℕ → ℕ) : ∀ j, Depth.aa u j ^ 2 =
    (2 : ℝ) ^ (12 * j + ∑ i ∈ Finset.range j, u i) /
      2 ^ (20 + 2 * ∑ i ∈ Finset.range j, ff (u i))
  | 0 => by simp [Depth.aa]; norm_num
  | j + 1 => by
    have ih := aa_sq u j
    have hs := Depth.sg_sq u j
    have hs0 := Depth.sg_pos u j
    show (64 / Depth.sg u j * Depth.aa u j) ^ 2 = _
    rw [mul_pow, div_pow, ih, hs, Finset.sum_range_succ, Finset.sum_range_succ]
    rw [show 12 * (j + 1) + (∑ i ∈ Finset.range j, u i + u j) =
        (12 * j + ∑ i ∈ Finset.range j, u i) + u j + 12 by ring,
      show 20 + 2 * (∑ i ∈ Finset.range j, ff (u i) + ff (u j)) =
        (20 + 2 * ∑ i ∈ Finset.range j, ff (u i)) + 2 * ff (u j) by ring]
    simp only [pow_add]
    field_simp
    norm_num

/-- `λ_j² = 2^{4 j + Σ u_i} / 2^{20 + 2 Σ f(u_i)}`. -/
lemma lam_sq (u : ℕ → ℕ) : ∀ j, Depth.lam u j ^ 2 =
    (2 : ℝ) ^ (4 * j + ∑ i ∈ Finset.range j, u i) /
      2 ^ (20 + 2 * ∑ i ∈ Finset.range j, ff (u i))
  | 0 => by simp [Depth.lam]; norm_num
  | j + 1 => by
    have ih := lam_sq u j
    have hs := Depth.sg_sq u j
    have hs0 := Depth.sg_pos u j
    show (4 / Depth.sg u j * Depth.lam u j) ^ 2 = _
    rw [mul_pow, div_pow, ih, hs, Finset.sum_range_succ, Finset.sum_range_succ]
    rw [show 4 * (j + 1) + (∑ i ∈ Finset.range j, u i + u j) =
        (4 * j + ∑ i ∈ Finset.range j, u i) + u j + 4 by ring,
      show 20 + 2 * (∑ i ∈ Finset.range j, ff (u i) + ff (u j)) =
        (20 + 2 * ∑ i ∈ Finset.range j, ff (u i)) + 2 * ff (u j) by ring]
    simp only [pow_add]
    field_simp
    norm_num

/-- **The squared operator threshold of the search is `aNum / aDen`.** -/
lemma aS_sq (l h : ℕ) : aS l h ^ 2 = (aNum l h : ℝ) / aDen l h := by
  unfold aS aNum aDen sumU sumF
  rw [aa_sq]
  push_cast
  ring

/-- Numerator of `τ_h²`. -/
def tNum (l h : ℕ) : ℕ := (l + 2) ^ (2 * (kk l + 1 - h)) * 2 ^ (4 * (kk l + 1 - h) + sumU l (kk l + 1 - h))

/-- Denominator of `τ_h²`. -/
def tDen (l h : ℕ) : ℕ := (l + 1) ^ (2 * (kk l + 1 - h)) * 2 ^ (20 + 2 * sumF l (kk l + 1 - h))

/-- **The squared Frobenius threshold of the search is `tNum / tDen`.** -/
lemma tauS_sq (l h : ℕ) : tauS l h ^ 2 = (tNum l h : ℝ) / tDen l h := by
  unfold tauS lamS tNum tDen sumU sumF
  rw [mul_pow, lam_sq]
  have hl1 : ((l + 1 : ℕ) : ℝ) ≠ 0 := by positivity
  have e : (1 + 1 / ((l + 1 : ℕ) : ℝ)) = ((l + 2 : ℕ) : ℝ) / ((l + 1 : ℕ) : ℝ) := by
    field_simp; push_cast; ring
  rw [e, ← pow_mul, div_pow]
  push_cast
  rw [mul_comm (kk l + 1 - h) 2]
  field_simp

lemma tauS_nonneg (l h : ℕ) : 0 ≤ tauS l h := by
  unfold tauS lamS
  have := Depth.lam_pos (uu l) (kk l + 1 - h)
  positivity

section Layout

variable {l : ℕ} (hl : 4095 ≤ l)

/-- **The compiler's local test at a node is decided exactly by the charged tests**: for every
admissible target, `NodeOK` holds iff for every cell target the PSD test of `hintF` succeeds and
the integer comparison of the Frobenius sums holds. -/
theorem nodeOK_iff_tests (E h : ℕ) (A : Mat (shp l) (h + 1)) (sd : SeedPair (walshFam l) h)
    (hA : Adm E (h + 1) A) :
    NodeOK hl (walshFam l) A sd ↔ ∀ c : Cell (shp l) h,
      Psd.psdQ _ (Psd.ofInt (hintF (Round.tgt (alS l) (nodeT hl sd) A c) (Et l E h)
        (aNum l h) (aDen l h))) = true ∧
      (tDen l h : ℤ) * ∑ i, ∑ j, ((numRe (Round.tgt (alS l) (nodeT hl sd) A c) (Et l E h) i j) ^ 2 +
        (numIm (Round.tgt (alS l) (nodeT hl sd) A c) (Et l E h) i j) ^ 2) ≤
        ((shp l).dim h : ℤ) * tNum l h * 4 ^ (Et l E h) := by
  obtain ⟨hh, -, -, hA⟩ := hA
  have hY : ∀ c, MGD (Et l E h) (wT l E h) (Round.tgt (alS l) (nodeT hl sd) A c) := by
    intro c
    have := tgt_gd hl (by omega) sd hA c
    rw [Et_succ (by omega)] at this
    exact this
  have haS0 : 0 ≤ aS l h := by
    unfold aS; exact (Depth.aa_pos _ _).le
  have hden : 0 < aDen l h := by unfold aDen; positivity
  have htden : 0 < tDen l h := by unfold tDen; positivity
  have hz : 0 < (shp l).dim h := dim_pos _ h
  unfold NodeOK
  refine forall_congr' fun c => and_congr ?_ ?_
  · exact (normTest_iff _ (hY c) haS0 hden (aS_sq l h)).symm
  · unfold tau
    have := frobTest_iff _ (hY c) ((shp l).dim h) hz (tauS_nonneg l h) htden (tauS_sq l h)
    rw [this]

/-- **The root test is decided exactly by the charged PSD test** on the actual block, for every
tree passing the compiler's tests and every leaf draw, with equality accepted. -/
theorem rootOK_iff_test {E : ℕ} (hE : eB l (kk l + 1) ≤ E) {A : Mat (shp l) (kk l + 1)}
    (hA : Inv E A) (S : STree (walshFam l) (kk l + 1))
    (hF : Fixed (alS l) (aS l) (kk l + 1) (basesT hl _ S) A)
    (hτ : LeafTau (alS l) (2 * lamS l 0) (kk l + 1) (basesT hl _ S) A)
    (ω : Om (shp l) (kk l + 1)) :
    RootOK hl (walshFam l) S A ω ↔ Psd.psdQ _ (Psd.ofInt (hintF
      (blk (gS l) (alS l) (kk l + 1) (basesT hl _ S) A ω - A) E 1 (2 ^ 24))) = true := by
  have hB := blk_gd hl E (kk l + 1) le_rfl S A hF (root_wT hA.2) ω
  have hY := (hB.lift_le hE).sub hA.2
  have hθ : ((2⁻¹ : ℝ) ^ 10 / 4) ^ 2 = ((1 : ℕ) : ℝ) / ((2 ^ 24 : ℕ) : ℝ) := by norm_num
  rw [normTest_iff _ hY (by norm_num) (by positivity) hθ]
  unfold RootOK
  rw [decBlock_genD hl S A hτ ω]

end Layout

end Algo

end Graded
