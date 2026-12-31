import GradedSynthesis.Walsh.Fourier

/-!
# The contraction of `Π H^{⊗2t} Π` off the pairing span

Positions `α` with `|α| = 2t`, values `q`-bit strings (`z = 2^q`). On real vectors indexed by
tuples, `Π` keeps the tuples with even multiplicities and `H^{⊗2t}` has entries
`z^{-t} (-1)^{i·j}`.

* `schur_bound`: `Σ_{i,j} w_{ij} a_i b_j ≤ η ‖a‖ ‖b‖` for symmetric nonnegative weights with row
  sums at most `η`.
* `bilinear_bound`: **for `x` supported on even tuples and orthogonal to every pairing
  indicator `1_{E_π}`, and any `y` supported on even tuples,
  `|z^{-t} Σ_{i,j} y_i (-1)^{i·j} x_j| ≤ 2η ‖y‖ ‖x‖`** with `η = ∏_{a<t} (1 + 2a/√z) - 1`. Each
  even tuple is assigned to one compatible pairing; the off-diagonal blocks are bounded by
  `block_bound`, the diagonal blocks by the orthogonality, and the weights by `pairing_bounds`.
-/

open scoped BigOperators

set_option linter.unusedSectionVars false

namespace Graded

namespace Walsh

universe u

/-! ### A Schur bound -/

/-- **Schur bound** for symmetric nonnegative weights with row sums at most `η`. -/
lemma schur_bound {ι : Type*} [Fintype ι] (w : ι → ι → ℝ) (hw : ∀ i j, 0 ≤ w i j)
    (hsym : ∀ i j, w i j = w j i) {η : ℝ} (hη : 0 ≤ η) (hrow : ∀ i, ∑ j, w i j ≤ η)
    (a b : ι → ℝ) :
    ∑ i, ∑ j, w i j * a i * b j ≤
      η * Real.sqrt (∑ i, a i ^ 2) * Real.sqrt (∑ j, b j ^ 2) := by
  set S := ∑ i, ∑ j, w i j * a i * b j
  set A := ∑ i, a i ^ 2
  set B := ∑ j, b j ^ 2
  have hA : 0 ≤ A := Finset.sum_nonneg fun i _ => sq_nonneg _
  have hB : 0 ≤ B := Finset.sum_nonneg fun i _ => sq_nonneg _
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (ι × ι))
    (fun p => Real.sqrt (w p.1 p.2) * a p.1) (fun p => Real.sqrt (w p.1 p.2) * b p.2)
  have e1 : ∑ p : ι × ι, Real.sqrt (w p.1 p.2) * a p.1 * (Real.sqrt (w p.1 p.2) * b p.2) = S := by
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    have := Real.mul_self_sqrt (hw i j)
    linear_combination a i * b j * this
  have e2 : ∑ p : ι × ι, (Real.sqrt (w p.1 p.2) * a p.1) ^ 2 ≤ η * A := by
    rw [Fintype.sum_prod_type]
    have : ∀ i, ∑ j, (Real.sqrt (w i j) * a i) ^ 2 = a i ^ 2 * ∑ j, w i j := fun i => by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [mul_pow, Real.sq_sqrt (hw i j)]; ring
    simp only [this]
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun i _ => by
      rw [mul_comm η]; exact mul_le_mul_of_nonneg_left (hrow i) (sq_nonneg _)
  have e3 : ∑ p : ι × ι, (Real.sqrt (w p.1 p.2) * b p.2) ^ 2 ≤ η * B := by
    rw [Fintype.sum_prod_type, Finset.sum_comm]
    have : ∀ j, ∑ i, (Real.sqrt (w i j) * b j) ^ 2 = b j ^ 2 * ∑ i, w j i := fun j => by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [mul_pow, Real.sq_sqrt (hw i j), hsym]; ring
    simp only [this]
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun j _ => by
      rw [mul_comm η]; exact mul_le_mul_of_nonneg_left (hrow j) (sq_nonneg _)
  rw [e1] at hcs
  have hS2 : S ^ 2 ≤ (η * Real.sqrt A * Real.sqrt B) ^ 2 := by
    rw [mul_pow, mul_pow, Real.sq_sqrt hA, Real.sq_sqrt hB]
    have h0 : 0 ≤ ∑ p : ι × ι, (Real.sqrt (w p.1 p.2) * b p.2) ^ 2 :=
      Finset.sum_nonneg fun p _ => sq_nonneg _
    nlinarith [mul_le_mul e2 e3 h0 (mul_nonneg hη hA)]
  have hR : 0 ≤ η * Real.sqrt A * Real.sqrt B := by positivity
  exact abs_le_of_sq_le_sq' hS2 hR |>.2

/-- From `S² ≤ c A B` with nonnegative factors, `|S| ≤ √c √A √B`. -/
lemma abs_le_of_sq_le_mul {S c A B : ℝ} (hc : 0 ≤ c) (hA : 0 ≤ A)
    (h : S ^ 2 ≤ c * A * B) : |S| ≤ Real.sqrt c * Real.sqrt A * Real.sqrt B := by
  rw [← Real.sqrt_mul hc, ← Real.sqrt_mul (mul_nonneg hc hA), ← Real.sqrt_sq_eq_abs]
  exact Real.sqrt_le_sqrt h

lemma inv_mul_sqrt_mul {Z N : ℝ} (hZ : 0 < Z) (hN : 0 ≤ N) :
    Z⁻¹ * Real.sqrt (Z * N) = Real.sqrt (N / Z) := by
  have hs : 0 < Real.sqrt Z := Real.sqrt_pos.2 hZ
  have h2 : Real.sqrt Z * Real.sqrt Z = Z := Real.mul_self_sqrt hZ.le
  have hZ' : Z⁻¹ = (Real.sqrt Z)⁻¹ * (Real.sqrt Z)⁻¹ := by rw [← mul_inv, h2]
  rw [Real.sqrt_mul hZ.le, Real.sqrt_div hN, hZ', div_eq_mul_inv, mul_assoc,
    ← mul_assoc (Real.sqrt Z)⁻¹ (Real.sqrt Z), inv_mul_cancel₀ hs.ne', one_mul, mul_comm]

/-! ### Decomposition by assigned pairings -/

section Main

variable {α : Type u} [Fintype α] [DecidableEq α] {q : ℕ}

/-- `‖f‖₂`. -/
noncomputable def nrm {β : Type*} [Fintype β] (f : β → ℝ) : ℝ := Real.sqrt (∑ i, f i ^ 2)

lemma nrm_nonneg {β : Type*} [Fintype β] (f : β → ℝ) : 0 ≤ nrm f := Real.sqrt_nonneg _

lemma nrm_sq {β : Type*} [Fintype β] (f : β → ℝ) : nrm f ^ 2 = ∑ i, f i ^ 2 :=
  Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)

lemma card_bits (q : ℕ) : Fintype.card (Bits (Fin q)) = 2 ^ q := by simp [Bits]

/-- A choice of compatible pairing for every tuple with even multiplicities. -/
lemma exists_assign {t : ℕ} (hα : Fintype.card α = 2 * t) :
    ∃ τ : (α → Bits (Fin q)) → Pairing α, ∀ i, EvenOcc i → Compat (τ i).1 i := by
  obtain ⟨σ₀, -⟩ := exists_pairing_compat (Fintype.card α) rfl (fun _ : α => (0 : Fin 1)) (by
    intro y
    have : y = 0 := Subsingleton.elim _ _
    subst this
    simp [hα])
  have : ∀ i : α → Bits (Fin q), ∃ σ : Pairing α, EvenOcc i → Compat σ.1 i := fun i => by
    by_cases h : EvenOcc i
    · obtain ⟨σ, hσ⟩ := exists_pairing_compat (Fintype.card α) rfl i h
      exact ⟨σ, fun _ => hσ⟩
    · exact ⟨σ₀, fun h' => absurd h' h⟩
  choose τ hτ using this
  exact ⟨τ, hτ⟩

/-- The part of `x` on the tuples assigned to `π`. -/
def part (τ : (α → Bits (Fin q)) → Pairing α) (x : (α → Bits (Fin q)) → ℝ) (π : Pairing α)
    (i : α → Bits (Fin q)) : ℝ :=
  if τ i = π then x i else 0

lemma sum_part (τ : (α → Bits (Fin q)) → Pairing α) (x : (α → Bits (Fin q)) → ℝ)
    (i : α → Bits (Fin q)) : ∑ π, part τ x π i = x i := by
  simp [part]

lemma sum_sq_part (τ : (α → Bits (Fin q)) → Pairing α) (x : (α → Bits (Fin q)) → ℝ) :
    ∑ π, nrm (part τ x π) ^ 2 = ∑ i, x i ^ 2 := by
  simp only [nrm_sq]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp [part, ite_pow]

lemma part_supp {τ : (α → Bits (Fin q)) → Pairing α} (hτ : ∀ i, EvenOcc i → Compat (τ i).1 i)
    {x : (α → Bits (Fin q)) → ℝ} (hx : ∀ i, ¬EvenOcc i → x i = 0) (π : Pairing α)
    (i : α → Bits (Fin q)) (h : part τ x π i ≠ 0) : Compat π.1 i := by
  unfold part at h
  split_ifs at h with hπ
  · subst hπ
    exact hτ i (by by_contra he; exact h (hx i he))
  · exact absurd rfl h

lemma NN_comm (V : Type*) [Fintype V] [DecidableEq V] (π σ : α → α) :
    NN V π σ = NN V σ π := by
  unfold NN
  congr 1
  ext x
  simp [and_comm]

lemma card_Eset_eq (σ : α → α) : (Eset (q := q) σ).card = NN (Bits (Fin q)) σ σ := by
  unfold Eset NN
  congr 1
  ext x
  simp

end Main

/-! ### The bilinear bound -/

lemma sq_sum_le_card_mul' {ι : Type*} (s : Finset ι) (f : ι → ℝ) :
    (∑ i ∈ s, f i) ^ 2 ≤ s.card * ∑ i ∈ s, f i ^ 2 := by
  have h := Finset.sum_mul_sq_le_sq_mul_sq s f (fun _ => (1 : ℝ))
  simp only [mul_one, one_pow, Finset.sum_const, nsmul_eq_mul] at h
  linarith

section Bound

variable {α : Type u} [Fintype α] [DecidableEq α] {q t : ℕ}

/-- Sums over `E_π` of a vector supported on `E_σ` are sums over `E_π ∩ E_σ`. -/
lemma abs_sum_Eset_le (π σ : Pairing α) (f : (α → Bits (Fin q)) → ℝ)
    (hf : ∀ j, f j ≠ 0 → Compat σ.1 j) :
    |∑ j ∈ Eset π.1, f j| ≤ Real.sqrt (NN (Bits (Fin q)) π.1 σ.1) * nrm f := by
  set S := Finset.univ.filter fun x : α → Bits (Fin q) => Compat π.1 x ∧ Compat σ.1 x
  have e : ∑ j ∈ Eset π.1, f j = ∑ j ∈ S, f j := by
    symm
    apply Finset.sum_subset
    · intro j hj
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hj
      exact mem_Eset.2 hj.1
    · intro j hj hjS
      by_contra h
      apply hjS
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨mem_Eset.1 hj, hf j h⟩
  rw [e]
  have h1 := sq_sum_le_card_mul' S f
  have h2 : ∑ i ∈ S, f i ^ 2 ≤ ∑ i, f i ^ 2 :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun i _ _ => sq_nonneg (f i))
  have h3 : (∑ j ∈ S, f j) ^ 2 ≤ (NN (Bits (Fin q)) π.1 σ.1 : ℝ) * 1 * ∑ i, f i ^ 2 := by
    rw [mul_one]
    exact h1.trans (mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg _))
  have := abs_le_of_sq_le_mul (Nat.cast_nonneg _) zero_le_one h3
  rwa [Real.sqrt_one, mul_one] at this

/-- **The bilinear bound.** For `x` supported on tuples with even multiplicities and orthogonal
to every pairing indicator `1_{E_π}`, and any `y` supported on such tuples,
`|z^{-t} Σ_{i,j} y_i (-1)^{i·j} x_j| ≤ 2 η ‖y‖ ‖x‖` with `η = ∏_{a<t} (1 + 2a/√z) - 1`. -/
theorem bilinear_bound (hα : Fintype.card α = 2 * t) (x y : (α → Bits (Fin q)) → ℝ)
    (hx : ∀ i, ¬EvenOcc i → x i = 0) (hy : ∀ i, ¬EvenOcc i → y i = 0)
    (horth : ∀ π : Pairing α, ∑ j ∈ Eset π.1, x j = 0) :
    |(((2 : ℝ) ^ q) ^ t)⁻¹ * ∑ i, ∑ j, y i * rsgn (ipT i j) * x j| ≤
      2 * (prodW (2 ^ q) t - 1) * nrm y * nrm x := by
  classical
  obtain ⟨Z, hZdef⟩ : ∃ Z : ℝ, Z = ((2 : ℝ) ^ q) ^ t := ⟨_, rfl⟩
  rw [← hZdef]
  have hZ : 0 < Z := by rw [hZdef]; positivity
  obtain ⟨η, hηdef⟩ : ∃ η : ℝ, η = prodW (2 ^ q) t - 1 := ⟨_, rfl⟩
  rw [← hηdef]
  obtain ⟨τ, hτ⟩ := exists_assign (q := q) hα
  obtain ⟨xs, hxsdef⟩ : ∃ xs, xs = part τ x := ⟨_, rfl⟩
  obtain ⟨ys, hysdef⟩ : ∃ ys, ys = part τ y := ⟨_, rfl⟩
  have hxs : ∀ π j, xs π j ≠ 0 → Compat π.1 j := by rw [hxsdef]; exact part_supp hτ hx
  have hys : ∀ σ i, ys σ i ≠ 0 → Compat σ.1 i := by rw [hysdef]; exact part_supp hτ hy
  have sxs : ∀ j, ∑ π, xs π j = x j := by rw [hxsdef]; exact sum_part τ x
  have sys : ∀ i, ∑ σ, ys σ i = y i := by rw [hysdef]; exact sum_part τ y
  have hnorm_y : Real.sqrt (∑ σ, nrm (ys σ) ^ 2) = nrm y := by rw [hysdef, sum_sq_part]; rfl
  have hnorm_x : Real.sqrt (∑ π, nrm (xs π) ^ 2) = nrm x := by rw [hxsdef, sum_sq_part]; rfl
  -- the pairing weights
  have hcardV : (Fintype.card (Bits (Fin q)) : ℝ) = 2 ^ q := by rw [card_bits]; push_cast; rfl
  have hpb := fun π : Pairing α => pairing_bounds (Bits (Fin q)) t hα π
  have hEσ : ∀ σ : Pairing α, ((Eset (q := q) σ.1).card : ℝ) ≤ Z := fun σ => by
    rw [card_Eset_eq, hZdef, ← hcardV]; exact (hpb σ).1
  obtain ⟨W, hWdef⟩ : ∃ W : Pairing α → Pairing α → ℝ, W = fun π σ =>
      if σ = π then 0 else Real.sqrt (NN (Bits (Fin q)) π.1 σ.1 / Z) := ⟨_, rfl⟩
  have hWne : ∀ π σ, σ ≠ π → W π σ = Real.sqrt (NN (Bits (Fin q)) π.1 σ.1 / Z) :=
    fun π σ h => by rw [hWdef]; exact if_neg h
  have hWeq : ∀ π, W π π = 0 := fun π => by rw [hWdef]; exact if_pos rfl
  have hW0 : ∀ π σ, 0 ≤ W π σ := fun π σ => by
    by_cases h : σ = π
    · subst h; rw [hWeq]
    · rw [hWne π σ h]; exact Real.sqrt_nonneg _
  have hWsym : ∀ π σ, W π σ = W σ π := fun π σ => by
    by_cases h : σ = π
    · subst h; rfl
    · rw [hWne π σ h, hWne σ π (Ne.symm h), NN_comm]
  have hη0 : 0 ≤ η := by
    rw [hηdef, prodW, sub_nonneg]
    exact Finset.one_le_prod fun a _ => by
      have : 0 ≤ 2 * (a : ℝ) / Real.sqrt (2 ^ q) := by positivity
      linarith
  have hrow : ∀ π, ∑ σ, W π σ ≤ η := fun π => by
    have h := (hpb π).2
    rw [hcardV, ← hZdef, ← hηdef] at h
    calc ∑ σ, W π σ = ∑ σ ∈ Finset.univ.filter (· ≠ π),
          Real.sqrt (NN (Bits (Fin q)) π.1 σ.1 / Z) := by
          rw [Finset.sum_filter]
          refine Finset.sum_congr rfl fun σ _ => ?_
          by_cases h' : σ = π
          · subst h'; rw [hWeq, if_neg (not_not.2 rfl)]
          · rw [hWne π σ h', if_pos h']
      _ ≤ η := h
  -- expansion into blocks
  obtain ⟨B, hBdef⟩ : ∃ B : Pairing α → Pairing α → ℝ,
      B = fun σ π => ∑ i, ∑ j, ys σ i * rsgn (ipT i j) * xs π j := ⟨_, rfl⟩
  have hexp : ∑ i, ∑ j, y i * rsgn (ipT i j) * x j = ∑ σ, ∑ π, B σ π := by
    have e : ∀ i j, y i * rsgn (ipT i j) * x j =
        ∑ σ, ∑ π, ys σ i * rsgn (ipT i j) * xs π j := fun i j => by
      rw [← sys i, ← sxs j]
      simp only [Finset.sum_mul, Finset.mul_sum]
      exact Finset.sum_comm
    simp only [e, hBdef]
    calc ∑ i, ∑ j, ∑ σ, ∑ π, ys σ i * rsgn (ipT i j) * xs π j =
        ∑ i, ∑ σ, ∑ π, ∑ j, ys σ i * rsgn (ipT i j) * xs π j := by
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun σ _ => ?_
          rw [Finset.sum_comm]
      _ = ∑ σ, ∑ π, ∑ i, ∑ j, ys σ i * rsgn (ipT i j) * xs π j := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun σ _ => ?_
          rw [Finset.sum_comm]
  -- off-diagonal blocks
  have hC1 : ∀ σ π, σ ≠ π → Z⁻¹ * |B σ π| ≤ W π σ * nrm (ys σ) * nrm (xs π) := by
    intro σ π hne
    have hbb := block_bound σ π (xs π) (ys σ) (hys σ) (hxs π)
    have hN0 : (0 : ℝ) ≤ NN (Bits (Fin q)) π.1 σ.1 := Nat.cast_nonneg _
    have h2 : (B σ π) ^ 2 ≤ (Z * NN (Bits (Fin q)) π.1 σ.1) * nrm (ys σ) ^ 2 *
        nrm (xs π) ^ 2 := by
      rw [nrm_sq, nrm_sq, hBdef]
      refine hbb.trans ?_
      have hA0 : 0 ≤ ∑ i, ys σ i ^ 2 := Finset.sum_nonneg fun i _ => sq_nonneg _
      have hC0 : 0 ≤ ∑ j, xs π j ^ 2 := Finset.sum_nonneg fun i _ => sq_nonneg _
      have := mul_le_mul_of_nonneg_right (hEσ σ) (mul_nonneg (mul_nonneg hN0 hA0) hC0)
      nlinarith [this]
    have h3 := abs_le_of_sq_le_mul (mul_nonneg hZ.le hN0) (sq_nonneg _) h2
    rw [Real.sqrt_sq (nrm_nonneg _), Real.sqrt_sq (nrm_nonneg _)] at h3
    have h4 : Z⁻¹ * |B σ π| ≤ Z⁻¹ * (Real.sqrt (Z * NN (Bits (Fin q)) π.1 σ.1) *
        nrm (ys σ) * nrm (xs π)) := mul_le_mul_of_nonneg_left h3 (inv_nonneg.2 hZ.le)
    refine h4.trans (le_of_eq ?_)
    rw [hWne π σ hne, ← mul_assoc, ← mul_assoc, inv_mul_sqrt_mul hZ hN0]
  -- diagonal blocks
  have hC2 : ∀ π, Z⁻¹ * |B π π| ≤ nrm (ys π) * ∑ σ, W π σ * nrm (xs σ) := by
    intro π
    have hB : B π π = (∑ i, ys π i) * ∑ j, xs π j := by
      rw [Finset.sum_mul_sum, hBdef]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      by_cases hi : ys π i = 0
      · simp [hi]
      by_cases hj : xs π j = 0
      · simp [hj]
      rw [ipT_eq_zero_of_compat π (hys π i hi) (hxs π j hj)]
      simp [rsgn]
    -- the sum of `ys π`
    have hYs : |∑ i, ys π i| ≤ Real.sqrt Z * nrm (ys π) := by
      have e : ∑ i, ys π i = ∑ i ∈ Eset π.1, ys π i := by
        apply sum_eq_sum_Eset
        intro i hi; by_contra h; exact hi (hys π i h)
      rw [e]
      have h1 := sq_sum_le_card_mul' (Eset (q := q) π.1) (ys π)
      have h2 : ∑ i ∈ Eset (q := q) π.1, ys π i ^ 2 ≤ ∑ i, ys π i ^ 2 :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
          (fun i _ _ => sq_nonneg _)
      have h3 : (∑ i ∈ Eset (q := q) π.1, ys π i) ^ 2 ≤ Z * 1 * ∑ i, ys π i ^ 2 := by
        rw [mul_one]
        exact h1.trans (mul_le_mul (hEσ π) h2 (Finset.sum_nonneg fun i _ => sq_nonneg _)
          hZ.le)
      have := abs_le_of_sq_le_mul hZ.le zero_le_one h3
      rwa [Real.sqrt_one, mul_one] at this
    -- the sum of `xs π`, by orthogonality
    have hXs : |∑ j, xs π j| ≤ ∑ σ ∈ Finset.univ.filter (· ≠ π),
        Real.sqrt (NN (Bits (Fin q)) π.1 σ.1) * nrm (xs σ) := by
      have e1 : ∑ j, xs π j = ∑ j ∈ Eset π.1, xs π j := by
        apply sum_eq_sum_Eset
        intro j hj; by_contra h; exact hj (hxs π j h)
      have e2 : ∑ j ∈ Eset π.1, x j = ∑ σ, ∑ j ∈ Eset π.1, xs σ j := by
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun j _ => (sxs j).symm
      have e3 : ∑ σ, ∑ j ∈ Eset π.1, xs σ j = ∑ j ∈ Eset π.1, xs π j +
          ∑ σ ∈ Finset.univ.filter (· ≠ π), ∑ j ∈ Eset π.1, xs σ j := by
        rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun σ : Pairing α => σ = π),
          Finset.filter_eq' Finset.univ π, if_pos (Finset.mem_univ π), Finset.sum_singleton]
      have e4 : ∑ j, xs π j = -∑ σ ∈ Finset.univ.filter (· ≠ π), ∑ j ∈ Eset π.1, xs σ j := by
        rw [e1]
        have := horth π
        rw [e2, e3] at this
        linarith
      rw [e4, abs_neg]
      refine (Finset.abs_sum_le_sum_abs _ _).trans
        (Finset.sum_le_sum fun (σ : Pairing α) _ => ?_)
      exact abs_sum_Eset_le π σ (xs σ) (hxs σ)
    rw [hB, abs_mul]
    have hN : ∀ σ : Pairing α, (0 : ℝ) ≤ NN (Bits (Fin q)) π.1 σ.1 := fun σ => Nat.cast_nonneg _
    have hYs0 : 0 ≤ |∑ i, ys π i| := abs_nonneg _
    calc Z⁻¹ * (|∑ i, ys π i| * |∑ j, xs π j|)
        ≤ Z⁻¹ * ((Real.sqrt Z * nrm (ys π)) * ∑ σ ∈ Finset.univ.filter (· ≠ π),
            Real.sqrt (NN (Bits (Fin q)) π.1 σ.1) * nrm (xs σ)) := by
          refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.2 hZ.le)
          exact mul_le_mul hYs hXs (abs_nonneg _)
            (mul_nonneg (Real.sqrt_nonneg _) (nrm_nonneg _))
      _ = nrm (ys π) * ∑ σ ∈ Finset.univ.filter (· ≠ π),
            (Z⁻¹ * Real.sqrt (Z * NN (Bits (Fin q)) π.1 σ.1)) * nrm (xs σ) := by
          rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl fun σ _ => ?_
          rw [Real.sqrt_mul hZ.le]
          ring
      _ = nrm (ys π) * ∑ σ, W π σ * nrm (xs σ) := by
          congr 1
          rw [Finset.sum_filter]
          refine Finset.sum_congr rfl fun σ _ => ?_
          by_cases h : σ = π
          · subst h; rw [hWeq, zero_mul, if_neg (not_not.2 rfl)]
          · rw [if_pos h, hWne π σ h, inv_mul_sqrt_mul hZ (hN σ)]
  -- assembly
  have hS2 := schur_bound W hW0 hWsym hη0 hrow (fun π => nrm (ys π)) (fun σ => nrm (xs σ))
  beta_reduce at hS2
  rw [hnorm_y, hnorm_x] at hS2
  have hterm : ∀ σ π, Z⁻¹ * |B σ π| ≤ W σ π * nrm (ys σ) * nrm (xs π) +
      (if σ = π then nrm (ys σ) * ∑ ρ, W σ ρ * nrm (xs ρ) else 0) := by
    intro σ π
    by_cases h : σ = π
    · subst h
      rw [if_pos rfl, hWeq, zero_mul, zero_mul, zero_add]
      exact hC2 σ
    · rw [if_neg h, add_zero, hWsym]
      exact hC1 σ π h
  have hT2 : ∑ σ, nrm (ys σ) * ∑ ρ, W σ ρ * nrm (xs ρ) =
      ∑ σ, ∑ ρ, W σ ρ * nrm (ys σ) * nrm (xs ρ) := by
    refine Finset.sum_congr rfl fun σ _ => ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun ρ _ => by ring
  rw [hexp]
  calc |Z⁻¹ * ∑ σ, ∑ π, B σ π| = Z⁻¹ * |∑ σ, ∑ π, B σ π| := by
        rw [abs_mul, abs_of_pos (inv_pos.2 hZ)]
    _ ≤ Z⁻¹ * ∑ σ, ∑ π, |B σ π| := by
        refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.2 hZ.le)
        exact (Finset.abs_sum_le_sum_abs _ _).trans
          (Finset.sum_le_sum fun σ _ => Finset.abs_sum_le_sum_abs _ _)
    _ = ∑ σ, ∑ π, Z⁻¹ * |B σ π| := by simp_rw [Finset.mul_sum]
    _ ≤ ∑ σ, ∑ π, (W σ π * nrm (ys σ) * nrm (xs π) +
          (if σ = π then nrm (ys σ) * ∑ ρ, W σ ρ * nrm (xs ρ) else 0)) :=
        Finset.sum_le_sum fun σ _ => Finset.sum_le_sum fun π _ => hterm σ π
    _ = ∑ σ, ∑ π, W σ π * nrm (ys σ) * nrm (xs π) +
          ∑ σ, nrm (ys σ) * ∑ ρ, W σ ρ * nrm (xs ρ) := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun σ _ => ?_
        rw [Finset.sum_add_distrib, Finset.sum_ite_eq, if_pos (Finset.mem_univ σ)]
    _ ≤ η * nrm y * nrm x + η * nrm y * nrm x := by
        rw [hT2]
        exact add_le_add hS2 hS2
    _ = 2 * η * nrm y * nrm x := by ring

end Bound

end Walsh

end Graded
