import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.LinearAlgebra.UnitaryGroup
import Mathlib.Algebra.Order.BigOperators.Ring.Finset

/-!
# Vectors, overlaps and counting lemmas for the lower bounds

Vectors are functions `ι → ℂ` on a finite type, with the squared norm `nsq v = ∑ |v_i|²` and the
Hermitian inner product `ip u w = ∑ conj(u_i) w_i`.

* `norm_ip_sq_le`: the Cauchy–Schwarz inequality `|⟨u, w⟩|² ≤ ‖u‖² ‖w‖²`.
* `two_overlap`, `two_overlap_ip`: if two unit vectors `a, b` both have squared overlap at least
  `1 − δ` with a unit vector `ψ`, then `|⟨a, b⟩| ≥ 1 − 2δ`. Write `a = α ψ + a'` and
  `b = β ψ + b'` with `a', b' ⟂ ψ`; then `⟨a, b⟩ = conj(α) β + ⟨a', b'⟩`, `|α β| ≥ 1 − δ` and
  `|⟨a', b'⟩| ≤ ‖a'‖ ‖b'‖ ≤ δ`.
* `nsq_col_unitary`, `ip_mulVec_isometry`: columns of a unitary matrix are unit vectors, and an
  isometry preserves inner products.
* `exists_unitary_firstCol`: every unit vector is the first column of some unitary matrix (extend
  it to an orthonormal basis).
* `card_mul_succ_le_two_sum`: `k` distinct positive integers sum to at least `k (k + 1) / 2`.
* `card_le_of_subset_interval`: a set of natural numbers inside a real interval of length `L` has
  at most `L + 1` elements.
-/

open Matrix

namespace Graded

namespace Lower

section Vec

variable {ι : Type*} [Fintype ι]

/-- The squared Euclidean norm `∑ |v_i|²`. -/
noncomputable def nsq (v : ι → ℂ) : ℝ := ∑ i, ‖v i‖ ^ 2

/-- The Hermitian inner product `∑ conj(u_i) w_i`, conjugate-linear in the first argument. -/
def ip (u w : ι → ℂ) : ℂ := ∑ i, star (u i) * w i

lemma nsq_nonneg (v : ι → ℂ) : 0 ≤ nsq v := Finset.sum_nonneg fun i _ => by positivity

lemma ip_eq_inner (u w : ι → ℂ) :
    ip u w = inner ℂ (WithLp.toLp 2 u : EuclideanSpace ℂ ι) (WithLp.toLp 2 w) := by
  rw [EuclideanSpace.inner_toLp_toLp]
  simp only [ip, dotProduct, Pi.star_apply]
  exact Finset.sum_congr rfl fun i _ => mul_comm _ _

lemma nsq_eq_norm_sq (v : ι → ℂ) :
    nsq v = ‖(WithLp.toLp 2 v : EuclideanSpace ℂ ι)‖ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]
  rfl

/-- `⟨v, v⟩ = ‖v‖²`. -/
lemma ip_self (v : ι → ℂ) : ip v v = (nsq v : ℂ) := by
  rw [ip_eq_inner, inner_self_eq_norm_sq_to_K, nsq_eq_norm_sq]
  norm_cast

lemma star_ip (u w : ι → ℂ) : star (ip u w) = ip w u := by
  simp only [ip, star_sum, star_mul, star_star]

lemma norm_ip_comm (u w : ι → ℂ) : ‖ip u w‖ = ‖ip w u‖ := by
  rw [← star_ip, norm_star]

/-- **Cauchy–Schwarz.** -/
lemma norm_ip_sq_le (u w : ι → ℂ) : ‖ip u w‖ ^ 2 ≤ nsq u * nsq w := by
  rw [ip_eq_inner, nsq_eq_norm_sq, nsq_eq_norm_sq, ← mul_pow]
  exact pow_le_pow_left₀ (norm_nonneg _) (norm_inner_le_norm _ _) 2

/-- Cauchy–Schwarz for unit-bounded vectors. -/
lemma norm_ip_sq_le_one {u w : ι → ℂ} (hu : nsq u ≤ 1) (hw : nsq w ≤ 1) : ‖ip u w‖ ^ 2 ≤ 1 :=
  (norm_ip_sq_le u w).trans (by nlinarith [nsq_nonneg u, nsq_nonneg w])

lemma nsq_eq_zero {v : ι → ℂ} (h : nsq v = 0) : v = 0 := by
  funext i
  have h1 := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => by positivity)).1 h i
    (Finset.mem_univ i)
  simpa using h1

/-- The adjoint relation `⟨M u, w⟩ = ⟨u, Mᴴ w⟩`. -/
lemma ip_mulVec_left {κ : Type*} [Fintype κ] (M : Matrix ι κ ℂ) (u : κ → ℂ) (w : ι → ℂ) :
    ip (M *ᵥ u) w = ip u (Mᴴ *ᵥ w) := by
  simp only [ip, mulVec, dotProduct, conjTranspose_apply, star_sum, star_mul, Finset.sum_mul,
    Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun i _ => by ring

/-- An isometry preserves inner products. -/
lemma ip_mulVec_isometry {κ : Type*} [Fintype κ] [DecidableEq κ] {M : Matrix ι κ ℂ}
    (hM : Mᴴ * M = 1) (u w : κ → ℂ) : ip (M *ᵥ u) (M *ᵥ w) = ip u w := by
  rw [ip_mulVec_left, mulVec_mulVec, hM, one_mulVec]

lemma nsq_mulVec_isometry {κ : Type*} [Fintype κ] [DecidableEq κ] {M : Matrix ι κ ℂ}
    (hM : Mᴴ * M = 1) (w : κ → ℂ) : nsq (M *ᵥ w) = nsq w := by
  have h := ip_mulVec_isometry hM w w
  rw [ip_self, ip_self] at h
  exact_mod_cast h

end Vec

/-! ### Two unit vectors close to a third -/

/-- **Two overlaps.** If the unit vectors `a` and `b` both have squared overlap at least `1 − δ`
with the unit vector `ψ`, then `|⟨a, b⟩| ≥ 1 − 2δ`. -/
theorem two_overlap {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] {a b ψ : E}
    (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) (hψ : ‖ψ‖ = 1) {δ : ℝ} (hδ : 0 ≤ δ)
    (h1 : 1 - δ ≤ ‖inner ℂ ψ a‖ ^ 2) (h2 : 1 - δ ≤ ‖inner ℂ ψ b‖ ^ 2) :
    1 - 2 * δ ≤ ‖inner ℂ a b‖ := by
  set α := inner ℂ ψ a with hα
  set β := inner ℂ ψ b with hβ
  have hψψ : inner ℂ ψ ψ = 1 := by rw [inner_self_eq_norm_sq_to_K, hψ]; simp
  have haψ : inner ℂ a ψ = (starRingEnd ℂ) α := by rw [hα, inner_conj_symm]
  have hbψ : inner ℂ b ψ = (starRingEnd ℂ) β := by rw [hβ, inner_conj_symm]
  have haa : inner ℂ a a = 1 := by rw [inner_self_eq_norm_sq_to_K, ha]; simp
  have hbb : inner ℂ b b = 1 := by rw [inner_self_eq_norm_sq_to_K, hb]; simp
  -- the decomposition of the inner product
  have hab : inner ℂ a b = inner ℂ (a - α • ψ) (b - β • ψ) + (starRingEnd ℂ) α * β := by
    simp only [inner_sub_left, inner_sub_right, inner_smul_left, inner_smul_right, hψψ, haψ,
      ← hβ]
    ring
  -- the perpendicular parts are short
  have hperp : ∀ (x : E) (γ : ℂ), inner ℂ ψ x = γ → inner ℂ x x = 1 →
      ‖x - γ • ψ‖ ^ 2 = 1 - ‖γ‖ ^ 2 := by
    intro x γ hγ hxx
    have hxψ : inner ℂ x ψ = (starRingEnd ℂ) γ := by rw [← hγ, inner_conj_symm]
    have h := inner_self_eq_norm_sq_to_K (𝕜 := ℂ) (x - γ • ψ)
    simp only [inner_sub_left, inner_sub_right, inner_smul_left, inner_smul_right, hψψ, hxψ,
      hγ, hxx] at h
    have hγγ : (starRingEnd ℂ) γ * γ = ((‖γ‖ ^ 2 : ℝ) : ℂ) := by
      rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
    have h' : ((‖x - γ • ψ‖ ^ 2 : ℝ) : ℂ) = ((1 - ‖γ‖ ^ 2 : ℝ) : ℂ) := by
      push_cast
      push_cast at hγγ
      linear_combination (-1 : ℂ) * h - hγγ
    exact_mod_cast h'
  have hpa := hperp a α rfl haa
  have hpb := hperp b β rfl hbb
  have hsa : ‖a - α • ψ‖ ^ 2 ≤ δ := by rw [hpa]; linarith
  have hsb : ‖b - β • ψ‖ ^ 2 ≤ δ := by rw [hpb]; linarith
  have hcross : ‖inner ℂ (a - α • ψ) (b - β • ψ)‖ ≤ δ := by
    refine (norm_inner_le_norm _ _).trans ?_
    have h0 : 0 ≤ ‖a - α • ψ‖ * ‖b - β • ψ‖ := by positivity
    have hsq : (‖a - α • ψ‖ * ‖b - β • ψ‖) ^ 2 ≤ δ ^ 2 := by
      rw [mul_pow]
      calc ‖a - α • ψ‖ ^ 2 * ‖b - β • ψ‖ ^ 2 ≤ δ * δ :=
            mul_le_mul hsa hsb (by positivity) hδ
        _ = δ ^ 2 := by ring
    nlinarith
  have hmain : 1 - δ ≤ ‖(starRingEnd ℂ) α * β‖ := by
    rw [norm_mul, Complex.norm_conj]
    rcases le_or_gt (1 - δ) 0 with h | h
    · exact h.trans (by positivity)
    · have hsq : (1 - δ) ^ 2 ≤ (‖α‖ * ‖β‖) ^ 2 := by
        rw [mul_pow]
        calc (1 - δ) ^ 2 = (1 - δ) * (1 - δ) := by ring
          _ ≤ ‖α‖ ^ 2 * ‖β‖ ^ 2 := mul_le_mul h1 h2 h.le (by positivity)
      nlinarith [norm_nonneg α, norm_nonneg β, mul_nonneg (norm_nonneg α) (norm_nonneg β)]
  rw [hab]
  have := norm_sub_norm_le ((starRingEnd ℂ) α * β) (-inner ℂ (a - α • ψ) (b - β • ψ))
  rw [sub_neg_eq_add, norm_neg, add_comm] at this
  linarith

/-- `two_overlap` for vectors on a finite type. -/
theorem two_overlap_ip {ι : Type*} [Fintype ι] {a b ψ : ι → ℂ} (ha : nsq a = 1)
    (hb : nsq b = 1) (hψ : nsq ψ = 1) {δ : ℝ} (hδ : 0 ≤ δ) (h1 : 1 - δ ≤ ‖ip ψ a‖ ^ 2)
    (h2 : 1 - δ ≤ ‖ip ψ b‖ ^ 2) : 1 - 2 * δ ≤ ‖ip a b‖ := by
  have hn : ∀ v : ι → ℂ, nsq v = 1 → ‖(WithLp.toLp 2 v : EuclideanSpace ℂ ι)‖ = 1 := by
    intro v hv
    have h := nsq_eq_norm_sq v
    rw [hv] at h
    have h0 := norm_nonneg (WithLp.toLp 2 v : EuclideanSpace ℂ ι)
    nlinarith
  rw [ip_eq_inner] at h1 h2 ⊢
  exact two_overlap (hn a ha) (hn b hb) (hn ψ hψ) hδ h1 h2

/-! ### Columns of unitary matrices -/

section Unitary

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The columns of a unitary matrix are unit vectors. -/
lemma nsq_col_unitary {U : Matrix ι ι ℂ} (hU : U ∈ Matrix.unitaryGroup ι ℂ) (j : ι) :
    nsq (fun i => U i j) = 1 := by
  have h : ∑ i, star (U i j) * U i j = 1 := by
    have := congrFun (congrFun ((Matrix.mem_unitaryGroup_iff').1 hU) j) j
    simpa [Matrix.mul_apply, Matrix.star_apply] using this
  have h2 : (∑ i, star (U i j) * U i j) = ((nsq fun i => U i j : ℝ) : ℂ) := by
    rw [← ip_self]; rfl
  rw [h2] at h
  exact_mod_cast h

/-- The rows of a unitary matrix: `Uᴴ` is an isometry. -/
lemma conjTranspose_isometry {U : Matrix ι ι ℂ} (hU : U ∈ Matrix.unitaryGroup ι ℂ) :
    Uᴴᴴ * Uᴴ = 1 := by
  rw [conjTranspose_conjTranspose]
  exact (Matrix.mem_unitaryGroup_iff).1 hU

/-- Every unit vector is the first column of a unitary matrix. -/
lemma exists_unitary_firstCol {d : ℕ} (v : Fin (d + 1) → ℂ) (hv : nsq v = 1) :
    ∃ R ∈ Matrix.unitaryGroup (Fin (d + 1)) ℂ, ∀ i, R i 0 = v i := by
  classical
  set e : EuclideanSpace ℂ (Fin (d + 1)) := WithLp.toLp 2 v with he_def
  have he : ‖e‖ = 1 := by
    have h := nsq_eq_norm_sq v
    rw [hv] at h
    have h0 := norm_nonneg e
    nlinarith
  have hon : Orthonormal ℂ (({0} : Set (Fin (d + 1))).restrict fun _ => e) := by
    rw [orthonormal_subsingleton_iff]
    intro _
    exact he
  obtain ⟨b, hb⟩ := hon.exists_orthonormalBasis_extension_of_card_eq (by simp)
  refine ⟨(EuclideanSpace.basisFun (Fin (d + 1)) ℂ).toBasis.toMatrix b,
    (EuclideanSpace.basisFun _ ℂ).toMatrix_orthonormalBasis_mem_unitary b, fun i => ?_⟩
  rw [Module.Basis.toMatrix_apply, OrthonormalBasis.coe_toBasis_repr_apply,
    EuclideanSpace.basisFun_repr, hb 0 rfl]

end Unitary

/-! ### Counting -/

/-- `k` distinct positive integers sum to at least `k (k + 1) / 2`. -/
lemma card_mul_succ_le_two_sum (s : Finset ℕ) (hs : ∀ x ∈ s, 1 ≤ x) :
    s.card * (s.card + 1) ≤ 2 * ∑ x ∈ s, x := by
  induction s using Finset.induction_on_max with
  | empty => simp
  | insert a t hlt ih =>
    have hat : a ∉ t := fun h => lt_irrefl a (hlt a h)
    have ih' := ih fun x hx => hs x (Finset.mem_insert_of_mem hx)
    -- `t` lies in `[1, a)`, so it has at most `a − 1` elements
    have hsub : t ⊆ Finset.Ico 1 a := by
      intro x hx
      exact Finset.mem_Ico.2 ⟨hs x (Finset.mem_insert_of_mem hx), hlt x hx⟩
    have hcard : t.card ≤ a - 1 := by
      have := Finset.card_le_card hsub
      simpa using this
    have ha1 : 1 ≤ a := hs a (Finset.mem_insert_self a t)
    rw [Finset.card_insert_of_notMem hat, Finset.sum_insert hat]
    have : t.card + 1 ≤ a := by omega
    nlinarith

/-- A set of natural numbers inside a real interval `[α, α + L]` has at most `L + 1`
elements. -/
lemma card_le_of_subset_interval (s : Finset ℕ) {α L : ℝ} (hL : 0 ≤ L)
    (hs : ∀ x ∈ s, α ≤ (x : ℝ) ∧ (x : ℝ) ≤ α + L) : (s.card : ℝ) ≤ L + 1 := by
  rcases s.eq_empty_or_nonempty with h | h
  · rw [h, Finset.card_empty, Nat.cast_zero]
    linarith
  · set m := s.min' h
    set M := s.max' h
    have hsub : s ⊆ Finset.Icc m M := fun x hx =>
      Finset.mem_Icc.2 ⟨s.min'_le x hx, s.le_max' x hx⟩
    have hc := Finset.card_le_card hsub
    rw [Nat.card_Icc] at hc
    have hm := hs m (s.min'_mem h)
    have hM := hs M (s.max'_mem h)
    have hmM : m ≤ M := s.min'_le M (s.max'_mem h)
    have : ((M + 1 - m : ℕ) : ℝ) = (M : ℝ) + 1 - m := by
      rw [Nat.cast_sub (by omega)]
      push_cast
      ring
    calc (s.card : ℝ) ≤ ((M + 1 - m : ℕ) : ℝ) := by exact_mod_cast hc
      _ = (M : ℝ) + 1 - m := this
      _ ≤ L + 1 := by linarith [hm.1, hM.2]

end Lower

end Graded
