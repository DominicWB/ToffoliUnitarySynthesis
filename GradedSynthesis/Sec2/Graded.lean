import GradedSynthesis.Sec2.Words
import Mathlib.Data.Matrix.Block
import Mathlib.Algebra.Order.Field.GeomSum

/-!
# The graded local map `𝓕` and its cubic remainder bound (Section 4.2, Eq. (61))

The doubled space `β ⊕ β` carries the grade (`inl`: grade zero, `inr`: grade one). Both grades use
the same colour labels (`gcol`), so `H(B)_t = H(B_t)` (`cpart_gcol_Hd`).

* `Hd B = [[0, B], [Bᴴ, 0]]` is the Hermitian matrix `H(B)`. Each occurrence changes the grade.
* `Fmap γ B = −i [P(H(B)_{s−1}) ⋯ P(H(B)_0)]₀₁` (Eq. (61)). Here `[·]₀₁` is the map from grade
  one to grade zero (`blk01`).

**The cubic remainder bound** (`norm_Fmap_sub_le`). With `r = 1 + h = 1 + log₂ s` and `r‖B‖ < 1`,
`‖𝓕(B) − B‖ ≤ r²‖B‖³ / (1 − r‖B‖)`. Proof: by `oProd_eq_sum` the product is the sum of its
degree-`p` parts. Conjugating by the grade sign `diag(1, −1)` maps `H(B)` to `−H(B)`, so the
degree-`p` part acquires `(−1)^p`. The `01` block of the product is therefore that of its odd
parts (the even parts preserve the grade, `odd_blk01`). The degree-one part is `iH(B)` and gives
`B`. The degree-`p` part has norm at most `r^{p−1}‖B‖^p` (`ML_norm`; this is the degree bound in
the proof of Lemma 4.1), and `geom_tail_le` sums the bounds for `p ≥ 3`.

**Contraction** (`norm_Fmap_le_one`). If every colour part of `B` has norm at most one, every
factor `P(H(B)_t)` is a contraction (`norm_Pp_le_one`), and hence so is `𝓕(B)`. Section 4.1
applies this with `‖B̂_t‖ ≤ 1/2`: the clean block of `Q_t` is `2H(B̂)_t`.
-/

open Matrix Finset
open scoped Matrix.Norms.L2Operator

namespace Graded.Sec2

variable {β : Type*} [Fintype β] [DecidableEq β]

/-- The grade of an index of `β ⊕ β`. -/
def grade : β ⊕ β → Bool := Sum.elim (fun _ => false) (fun _ => true)

/-- `H(B) = [[0, B], [Bᴴ, 0]]`. -/
def Hd (B : Matrix β β ℂ) : Matrix (β ⊕ β) (β ⊕ β) ℂ := fromBlocks 0 B Bᴴ 0

/-- Both grades carry the same colour labels. -/
def gcol {h : ℕ} (γ : β → Col h) : β ⊕ β → Col h := Sum.elim γ γ

/-- `[M]₀₁`: the map from grade one to grade zero. -/
def blk01 (M : Matrix (β ⊕ β) (β ⊕ β) ℂ) : Matrix β β ℂ := M.toBlocks₁₂

/-- **The graded polynomial map** `𝓕(B) = −i [P(H(B)_{s−1}) ⋯ P(H(B)_0)]₀₁` (Eq. (61)). -/
noncomputable def Fmap {h : ℕ} (γ : β → Col h) (B : Matrix β β ℂ) : Matrix β β ℂ :=
  (-Complex.I) • blk01 (oProd h (gcol γ) (Hd B))

/-! ### The dilation and the `01` block -/

lemma Hd_conjTranspose (B : Matrix β β ℂ) : (Hd B)ᴴ = Hd B := by
  simp [Hd, fromBlocks_conjTranspose]

lemma Hd_mulVec (B : Matrix β β ℂ) (v : β ⊕ β → ℂ) :
    Hd B *ᵥ v = Sum.elim (B *ᵥ (v ∘ Sum.inr)) (Bᴴ *ᵥ (v ∘ Sum.inl)) := by
  unfold Hd
  rw [fromBlocks_mulVec]
  simp

lemma norm_Hd_le (B : Matrix β β ℂ) : ‖Hd B‖ ≤ ‖B‖ := by
  apply opNorm_le_of_sumSq (norm_nonneg _)
  intro v
  rw [Hd_mulVec, Fintype.sum_sum_type, Fintype.sum_sum_type]
  simp only [Sum.elim_inl, Sum.elim_inr]
  have h1 := sumSq_mulVec_le B (v ∘ Sum.inr)
  have h2 := sumSq_mulVec_le Bᴴ (v ∘ Sum.inl)
  rw [Matrix.l2_opNorm_conjTranspose] at h2
  simp only [Function.comp] at h1 h2
  linarith

lemma blk01_Hd (B : Matrix β β ℂ) : blk01 (Hd B) = B := by
  simp [blk01, Hd]

lemma blk01_apply (M : Matrix (β ⊕ β) (β ⊕ β) ℂ) (a b : β) :
    blk01 M a b = M (Sum.inl a) (Sum.inr b) := rfl

lemma blk01_sum {ι : Type*} (s : Finset ι) (M : ι → Matrix (β ⊕ β) (β ⊕ β) ℂ) :
    blk01 (∑ i ∈ s, M i) = ∑ i ∈ s, blk01 (M i) := by
  ext a b; simp [blk01_apply, Matrix.sum_apply]

lemma blk01_smul (c : ℂ) (M : Matrix (β ⊕ β) (β ⊕ β) ℂ) : blk01 (c • M) = c • blk01 M := by
  ext a b; simp [blk01_apply]

lemma norm_blk01_le (M : Matrix (β ⊕ β) (β ⊕ β) ℂ) : ‖blk01 M‖ ≤ ‖M‖ := by
  apply opNorm_le_of_sumSq (norm_nonneg _)
  intro v
  set w : β ⊕ β → ℂ := Sum.elim 0 v with hw
  have hv : ∀ a, (blk01 M *ᵥ v) a = (M *ᵥ w) (Sum.inl a) := by
    intro a
    simp [blk01_apply, mulVec, dotProduct, hw, Fintype.sum_sum_type]
  have h1 : ∑ a, ‖(blk01 M *ᵥ v) a‖ ^ 2 ≤ ∑ x, ‖(M *ᵥ w) x‖ ^ 2 := by
    rw [Fintype.sum_sum_type]
    simp only [hv]
    have : 0 ≤ ∑ x, ‖(M *ᵥ w) (Sum.inr x)‖ ^ 2 := Finset.sum_nonneg fun _ _ => by positivity
    linarith
  have h3 : ∑ x, ‖w x‖ ^ 2 = ∑ b, ‖v b‖ ^ 2 := by
    rw [Fintype.sum_sum_type]; simp [hw]
  have h2 := sumSq_mulVec_le M w
  rw [h3] at h2
  exact h1.trans h2

/-- The grade sign `diag(1, −1)` reverses `H(B)`. -/
lemma sgnM_grade_conj_Hd (B : Matrix β β ℂ) :
    sgnM grade * Hd B * sgnM grade = -Hd B := by
  ext i j
  rw [sgnM_conj_apply]
  rcases i with a | a <;> rcases j with b | b <;> simp [Hd, grade]

lemma blk01_sgnM_conj (M : Matrix (β ⊕ β) (β ⊕ β) ℂ) :
    blk01 (sgnM grade * M * sgnM grade) = -blk01 M := by
  ext a b
  simp [blk01_apply, sgnM_conj_apply, grade]

lemma cpart_gcol_Hd {h : ℕ} (γ : β → Col h) (t : Col h) (B : Matrix β β ℂ) :
    cpart (gcol γ) t (Hd B) = Hd (cpart γ t B) := by
  ext i j
  rcases i with a | a <;> rcases j with b | b <;>
    simp [Hd, gcol, cpart_apply, cxor_comm (γ a) (γ b)]
  split_ifs <;> simp

/-! ### The cubic remainder bound -/

/-- The `01` block of the product is that of its odd degree parts. -/
lemma odd_blk01 {h : ℕ} (γ : β → Col h) (B : Matrix β β ℂ) :
    blk01 (oProd h (gcol γ) (Hd B)) = ∑ p ∈ range (2 ^ (h + 2)),
      ((1 - (-1 : ℂ) ^ p) / 2) • blk01 (ML h (gcol γ) p (fun _ => Hd B)) := by
  have hexp := oProd_eq_sum h (gcol γ) (Hd B)
  have hneg : sgnM grade * oProd h (gcol γ) (Hd B) * sgnM grade = ∑ p ∈ range (2 ^ (h + 2)),
      (-1 : ℂ) ^ p • ML h (gcol γ) p (fun _ => Hd B) := by
    rw [← oProd_sgnM_conj, sgnM_grade_conj_Hd, oProd_eq_sum]
    refine Finset.sum_congr rfl fun p _ => ?_
    have := ML_smul h (gcol γ) p (-1) (fun _ => Hd B)
    simpa only [neg_one_smul] using this
  have h1 := blk01_sgnM_conj (oProd h (gcol γ) (Hd B))
  rw [hneg, blk01_sum] at h1
  have h2 : blk01 (oProd h (gcol γ) (Hd B)) =
      ∑ p ∈ range (2 ^ (h + 2)), blk01 (ML h (gcol γ) p (fun _ => Hd B)) := by
    rw [hexp, blk01_sum]
  simp only [blk01_smul] at h1
  have key : (2 : ℂ) • blk01 (oProd h (gcol γ) (Hd B)) = ∑ p ∈ range (2 ^ (h + 2)),
      (1 - (-1 : ℂ) ^ p) • blk01 (ML h (gcol γ) p (fun _ => Hd B)) := by
    simp only [sub_smul, one_smul, Finset.sum_sub_distrib]
    rw [h1, ← h2, two_smul, sub_neg_eq_add]
  calc blk01 (oProd h (gcol γ) (Hd B))
      = (2 : ℂ)⁻¹ • ((2 : ℂ) • blk01 (oProd h (gcol γ) (Hd B))) := by
        rw [smul_smul, inv_mul_cancel₀ two_ne_zero, one_smul]
    _ = _ := by
        rw [key, Finset.smul_sum]
        refine Finset.sum_congr rfl fun p _ => ?_
        rw [smul_smul]; congr 1; ring

/-- `∑_{3 ≤ p < N} r^{p−1} x^p ≤ r² x³ / (1 − r x)`. -/
lemma geom_tail_le {r x : ℝ} (hr : 1 ≤ r) (hx : 0 ≤ x) (hrx : r * x < 1) (N : ℕ) :
    ∑ p ∈ Ico 3 N, r ^ (p - 1) * x ^ p ≤ r ^ 2 * x ^ 3 / (1 - r * x) := by
  have hr0 : 0 < r := by linarith
  have e : ∀ p ∈ Ico 3 N, r ^ (p - 1) * x ^ p = r⁻¹ * (r * x) ^ p := by
    intro p hp
    simp only [Finset.mem_Ico] at hp
    obtain ⟨q, rfl⟩ : ∃ q, p = q + 1 := ⟨p - 1, by omega⟩
    rw [Nat.add_sub_cancel, mul_pow, pow_succ r q]
    field_simp
  rw [Finset.sum_congr rfl e, ← Finset.mul_sum]
  calc r⁻¹ * ∑ p ∈ Ico 3 N, (r * x) ^ p ≤ r⁻¹ * ((r * x) ^ 3 / (1 - r * x)) :=
        mul_le_mul_of_nonneg_left (geom_sum_Ico_le_of_lt_one (by positivity) hrx)
          (inv_nonneg.2 hr0.le)
    _ = r ^ 2 * x ^ 3 / (1 - r * x) := by
        have : (1 - r * x) ≠ 0 := by linarith
        field_simp

/-- **The cubic remainder bound**: `‖𝓕(B) − B‖ ≤ r²‖B‖³/(1 − r‖B‖)` for `r‖B‖ < 1`,
`r = 1 + log₂ s`. -/
theorem norm_Fmap_sub_le {h : ℕ} (γ : β → Col h) (B : Matrix β β ℂ)
    (hr : ((h : ℝ) + 1) * ‖B‖ < 1) :
    ‖Fmap γ B - B‖ ≤ ((h : ℝ) + 1) ^ 2 * ‖B‖ ^ 3 / (1 - ((h : ℝ) + 1) * ‖B‖) := by
  set r : ℝ := (h : ℝ) + 1 with hrdef
  set N := 2 ^ (h + 2) with hN
  set m : ℕ → Matrix β β ℂ := fun p => blk01 (ML h (gcol γ) p (fun _ => Hd B)) with hm
  set c : ℕ → ℂ := fun p => (1 - (-1 : ℂ) ^ p) / 2 with hc
  have hN3 : 3 ≤ N := by
    have : 4 ≤ N := by
      rw [hN, pow_add]; norm_num; exact Nat.one_le_two_pow
    omega
  have hsplit : ∑ p ∈ range N, c p • m p =
      (c 0 • m 0 + c 1 • m 1 + c 2 • m 2) + ∑ p ∈ Ico 3 N, c p • m p := by
    rw [Finset.range_eq_Ico, ← Finset.sum_Ico_consecutive _ (Nat.zero_le 3) hN3]
    congr 1
    rw [← Finset.range_eq_Ico]
    simp [Finset.sum_range_succ]
  have hc0 : c 0 = 0 := by simp [hc]
  have hc1 : c 1 = 1 := by norm_num [hc]
  have hc2 : c 2 = 0 := by simp [hc]
  have hm1 : m 1 = Complex.I • B := by
    simp only [hm]
    rw [ML_one, blk01_smul, blk01_Hd]
  have hF : Fmap γ B - B = (-Complex.I) • ∑ p ∈ Ico 3 N, c p • m p := by
    rw [Fmap, odd_blk01]
    change (-Complex.I) • ∑ p ∈ range N, c p • m p - B = _
    rw [hsplit, hc0, hc1, hc2, hm1]
    simp only [zero_smul, zero_add, add_zero, one_smul]
    rw [smul_add, smul_smul, neg_mul, Complex.I_mul_I, neg_neg, one_smul]
    abel
  rw [hF, norm_smul, norm_neg, Complex.norm_I, one_mul]
  have hc_le : ∀ p, ‖c p‖ ≤ 1 := by
    intro p
    rcases neg_one_pow_eq_or ℂ p with h1 | h1 <;> simp [hc, h1]
  have hY : ∀ p, ‖m p‖ ≤ r ^ (p - 1) * ‖B‖ ^ p := by
    intro p
    refine (norm_blk01_le _).trans ((ML_norm h (gcol γ) p _).trans ?_)
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (norm_Hd_le B) p)
      (by positivity)
  have hr1 : 1 ≤ r := by simp [hrdef]
  calc ‖∑ p ∈ Ico 3 N, c p • m p‖ ≤ ∑ p ∈ Ico 3 N, ‖c p • m p‖ := norm_sum_le _ _
    _ ≤ ∑ p ∈ Ico 3 N, r ^ (p - 1) * ‖B‖ ^ p := by
        refine Finset.sum_le_sum fun p _ => ?_
        rw [norm_smul]
        calc ‖c p‖ * ‖m p‖ ≤ 1 * ‖m p‖ := mul_le_mul_of_nonneg_right (hc_le p) (norm_nonneg _)
          _ ≤ r ^ (p - 1) * ‖B‖ ^ p := by rw [one_mul]; exact hY p
    _ ≤ r ^ 2 * ‖B‖ ^ 3 / (1 - r * ‖B‖) := geom_tail_le hr1 (norm_nonneg _) hr N

/-! ### Contraction -/

/-- **`𝓕(B)` is a contraction** when every colour part of `B` has norm at most one. -/
theorem norm_Fmap_le_one {h : ℕ} (γ : β → Col h) (B : Matrix β β ℂ)
    (hB : ∀ t, ‖cpart γ t B‖ ≤ 1) : ‖Fmap γ B‖ ≤ 1 := by
  have hfac : ∀ t, ‖Pp (cpart (gcol γ) t (Hd B))‖ ≤ 1 := by
    intro t
    rw [cpart_gcol_Hd]
    apply norm_Pp_le_one (Hd_conjTranspose _)
    have h1 := (norm_Hd_le (cpart γ t B)).trans (hB t)
    have h0 := norm_nonneg (Hd (cpart γ t B))
    nlinarith
  have hprod : ∀ l : List (Col h), ‖(l.map fun t => Pp (cpart (gcol γ) t (Hd B))).prod‖ ≤ 1 := by
    intro l
    induction l with
    | nil => simpa using opNorm_one_le
    | cons t l ih =>
      rw [List.map_cons, List.prod_cons]
      calc ‖Pp (cpart (gcol γ) t (Hd B)) * (l.map fun t => Pp (cpart (gcol γ) t (Hd B))).prod‖
          ≤ ‖Pp (cpart (gcol γ) t (Hd B))‖ *
              ‖(l.map fun t => Pp (cpart (gcol γ) t (Hd B))).prod‖ := Matrix.l2_opNorm_mul _ _
        _ ≤ 1 * 1 := mul_le_mul (hfac t) ih (norm_nonneg _) zero_le_one
        _ = 1 := one_mul 1
  unfold Fmap
  rw [norm_smul, norm_neg, Complex.norm_I, one_mul]
  exact (norm_blk01_le _).trans (hprod _)

/-- **The node bound used by the construction with a cubic amplification step**
(docs/CUBIC_CONSTRUCTION.md; `F_rem`, with `K₁ = 108`): if `‖B‖ ≤ 3a` and `3ra ≤ 1/2`, then
`‖𝓕(B) − B‖ ≤ 54 r² a³ = (108 r² a³)/2`. -/
theorem norm_Fmap_sub_le_of {h : ℕ} (γ : β → Col h) (B : Matrix β β ℂ) {a : ℝ} (ha : 0 ≤ a)
    (hB : ‖B‖ ≤ 3 * a) (hra : 3 * ((h : ℝ) + 1) * a ≤ 1 / 2) :
    ‖Fmap γ B - B‖ ≤ 54 * ((h : ℝ) + 1) ^ 2 * a ^ 3 := by
  set r : ℝ := (h : ℝ) + 1 with hrdef
  have hr0 : 0 < r := by positivity
  have hrB : r * ‖B‖ ≤ 1 / 2 := by nlinarith [norm_nonneg B]
  refine (norm_Fmap_sub_le γ B (by linarith)).trans ?_
  have hden : 1 / 2 ≤ 1 - r * ‖B‖ := by linarith
  have hB3 : ‖B‖ ^ 3 ≤ (3 * a) ^ 3 := pow_le_pow_left₀ (norm_nonneg _) hB 3
  calc r ^ 2 * ‖B‖ ^ 3 / (1 - r * ‖B‖) ≤ r ^ 2 * (3 * a) ^ 3 / (1 / 2) := by
        apply div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left hB3 (by positivity))
          (by norm_num) hden
    _ = 54 * r ^ 2 * a ^ 3 := by ring

end Graded.Sec2
