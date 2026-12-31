import GradedSynthesis.Prob.RandMat
import Mathlib.Algebra.Order.Chebyshev

/-!
# Block structure of the recursion tree

The public dimensions of the tree are encoded by a `Shape`: a leaf dimension `b`, splitting
ratios `R k` and the pilot allowances `H k` of the sampler (`Sec5/Tree.lean`). A node at height `k + 1` has `R k × R k` ordered cells, each holding a matrix of the
dimension of height `k`. Heights count from the leaves: height `0` is the leaf level (depth
`L`), and a node at depth `j` has height `L - j`.

* `Ix sh k`: the data index at height `k`, `Ix 0 = Fin b`, `Ix (k+1) = Fin (R k) × Ix k`;
  `Mat sh k` its square complex matrices, `Cell sh k = Fin (R k) × Fin (R k)`.
* `blkOf M c`: the block of cell `c`; `asm C`: the array assembled from the cell matrices `C c`
  (the array `[C_{ij}]` of Section 4).
* `emb i`: the coordinate isometry onto block row `i`; `asm C = ∑_c emb c.1 · C c · (emb c.2)ᴴ`.
* `norm_asm_le`: a `D × D` array of blocks of norm at most `x` has norm at most `Dx` (the block-row
  Cauchy–Schwarz bound of Section 5.2).
-/

open Matrix
open scoped Matrix.Norms.L2Operator

namespace Graded.Sec5

/-- The public shape of a tree: leaf dimension `b`, the splitting ratio `R k` of a node at
height `k + 1`, and the number `H k` of pilot trials allowed at a node of height `k + 1` in the
classical sampler of the construction with a cubic amplification step (docs/CUBIC_CONSTRUCTION.md;
`H k = 0`: no pilots at that height). -/
structure Shape where
  b : ℕ
  R : ℕ → ℕ
  H : ℕ → ℕ
  hb : 0 < b
  hR : ∀ k, 0 < R k

variable (sh : Shape)

/-- The data index at height `k`. -/
abbrev Ix : ℕ → Type
  | 0 => Fin sh.b
  | k + 1 => Fin (sh.R k) × Ix k

/-- `Fintype` instance for the data index (by recursion on the height). -/
@[reducible] def Ix.instFintype : (k : ℕ) → Fintype (Ix sh k)
  | 0 => inferInstanceAs (Fintype (Fin sh.b))
  | k + 1 =>
    letI := Ix.instFintype k
    inferInstanceAs (Fintype (Fin (sh.R k) × Ix sh k))

/-- `DecidableEq` instance for the data index. -/
@[reducible] def Ix.instDecEq : (k : ℕ) → DecidableEq (Ix sh k)
  | 0 => inferInstanceAs (DecidableEq (Fin sh.b))
  | k + 1 =>
    letI := Ix.instDecEq k
    inferInstanceAs (DecidableEq (Fin (sh.R k) × Ix sh k))

instance (k : ℕ) : Fintype (Ix sh k) := Ix.instFintype sh k
instance (k : ℕ) : DecidableEq (Ix sh k) := Ix.instDecEq sh k

/-- The ordered cells of a node at height `k + 1`. -/
abbrev Cell (k : ℕ) := Fin (sh.R k) × Fin (sh.R k)

/-- Square complex matrices at height `k`. -/
abbrev Mat (k : ℕ) := Matrix (Ix sh k) (Ix sh k) ℂ

/-- The dimension at height `k`. -/
def Shape.dim : ℕ → ℕ
  | 0 => sh.b
  | k + 1 => sh.R k * Shape.dim k

lemma card_Ix (k : ℕ) : Fintype.card (Ix sh k) = sh.dim k := by
  induction k with
  | zero => exact Fintype.card_fin _
  | succ k ih =>
    change Fintype.card (Fin (sh.R k) × Ix sh k) = sh.R k * sh.dim k
    rw [Fintype.card_prod, Fintype.card_fin, ih]

lemma dim_pos (k : ℕ) : 0 < sh.dim k := by
  induction k with
  | zero => exact sh.hb
  | succ k ih => exact Nat.mul_pos (sh.hR k) ih

instance (k : ℕ) : Nonempty (Ix sh k) := by
  rw [← Fintype.card_pos_iff, card_Ix]; exact dim_pos sh k

variable {sh}

/-! ### Blocks and assembly -/

/-- The block of cell `c` of a matrix at height `k + 1`. -/
def blkOf {k : ℕ} (M : Mat sh (k + 1)) (c : Cell sh k) : Mat sh k :=
  Matrix.of fun x y => M (c.1, x) (c.2, y)

/-- The array assembled from cell matrices (the array `[C_{ij}]` of Section 4). -/
def asm {k : ℕ} (C : Cell sh k → Mat sh k) : Mat sh (k + 1) :=
  Matrix.of fun p q => C (p.1, q.1) p.2 q.2

@[simp] lemma asm_apply {k : ℕ} (C : Cell sh k → Mat sh k) (p q : Ix sh (k + 1)) :
    asm C p q = C (p.1, q.1) p.2 q.2 := rfl

@[simp] lemma blkOf_apply {k : ℕ} (M : Mat sh (k + 1)) (c : Cell sh k) (x y : Ix sh k) :
    blkOf M c x y = M (c.1, x) (c.2, y) := rfl

@[simp] lemma asm_blkOf {k : ℕ} (M : Mat sh (k + 1)) : asm (blkOf M) = M := by
  ext p q; rfl

@[simp] lemma blkOf_asm {k : ℕ} (C : Cell sh k → Mat sh k) (c : Cell sh k) :
    blkOf (asm C) c = C c := by
  ext x y; rfl

lemma asm_add {k : ℕ} (C C' : Cell sh k → Mat sh k) :
    asm (fun c => C c + C' c) = asm C + asm C' := by
  ext p q; simp

lemma asm_sub {k : ℕ} (C C' : Cell sh k → Mat sh k) :
    asm (fun c => C c - C' c) = asm C - asm C' := by
  ext p q; simp

lemma asm_smul {k : ℕ} (a : ℂ) (C : Cell sh k → Mat sh k) :
    asm (fun c => a • C c) = a • asm C := by
  ext p q; simp

lemma asm_zero {k : ℕ} : asm (fun _ : Cell sh k => (0 : Mat sh k)) = 0 := by
  ext p q; simp

lemma asm_sum {k : ℕ} {ι : Type*} (s : Finset ι) (C : ι → Cell sh k → Mat sh k) :
    asm (fun c => ∑ i ∈ s, C i c) = ∑ i ∈ s, asm (C i) := by
  ext p q; simp [Matrix.sum_apply]

/-! ### Coordinate embeddings -/

/-- The coordinate isometry of block row (or column) `i`: `x ↦ (i, x)`. -/
def emb {k : ℕ} (i : Fin (sh.R k)) : Matrix (Ix sh (k + 1)) (Ix sh k) ℂ :=
  Matrix.of fun p x => if p = (i, x) then 1 else 0

lemma emb_conj_mulVec {k : ℕ} (i : Fin (sh.R k)) (v : Ix sh (k + 1) → ℂ) :
    (emb i)ᴴ *ᵥ v = fun x => v (i, x) := by
  funext x
  simp only [mulVec, dotProduct, conjTranspose_apply, emb, Matrix.of_apply]
  rw [Finset.sum_eq_single (i, x)]
  · simp
  · intro p _ hp
    simp [hp]
  · intro h; exact absurd (Finset.mem_univ _) h

lemma emb_mulVec {k : ℕ} (i : Fin (sh.R k)) (w : Ix sh k → ℂ) (p : Ix sh (k + 1)) :
    (emb i *ᵥ w) p = if p.1 = i then w p.2 else 0 := by
  simp only [mulVec, dotProduct, emb, Matrix.of_apply]
  obtain ⟨j, y⟩ := p
  by_cases hj : j = i
  · subst hj
    rw [Finset.sum_eq_single y]
    · simp
    · intro x _ hx
      simp [Ne.symm hx]
    · intro h; exact absurd (Finset.mem_univ _) h
  · simp [hj]

lemma emb_conj_mul_emb {k : ℕ} (i i' : Fin (sh.R k)) :
    (emb i)ᴴ * emb i' = if i = i' then (1 : Mat sh k) else 0 := by
  ext x y
  simp only [mul_apply, conjTranspose_apply, emb, Matrix.of_apply]
  rw [Finset.sum_eq_single (i, x)]
  · by_cases h : i = i'
    · subst h; by_cases hxy : x = y <;> simp [hxy, Matrix.one_apply]
    · simp [h]
  · intro p _ hp
    simp [hp]
  · intro h; exact absurd (Finset.mem_univ _) h

lemma emb_isometry {k : ℕ} (i : Fin (sh.R k)) : (emb i)ᴴ * emb i = 1 := by
  rw [emb_conj_mul_emb, if_pos rfl]

lemma sum_emb_mul_conj {k : ℕ} : ∑ i : Fin (sh.R k), emb i * (emb i)ᴴ = (1 : Mat sh (k + 1)) := by
  ext p q
  rw [Matrix.sum_apply]
  have h : ∀ i : Fin (sh.R k), (emb i * (emb i)ᴴ) p q =
      if p.1 = i ∧ q.1 = i ∧ p.2 = q.2 then 1 else 0 := by
    intro i
    simp only [mul_apply, conjTranspose_apply, emb, Matrix.of_apply]
    rw [Finset.sum_eq_single p.2]
    · obtain ⟨j, x⟩ := p
      obtain ⟨j', y⟩ := q
      by_cases h1 : j = i <;> by_cases h2 : j' = i <;> by_cases h3 : x = y <;>
        simp_all [eq_comm]
    · intro x _ hx
      obtain ⟨j, x'⟩ := p
      simp only [Prod.mk.injEq]
      by_cases h1 : j = i
      · simp [h1, Ne.symm hx]
      · simp [h1]
    · intro h; exact absurd (Finset.mem_univ _) h
  simp only [h]
  obtain ⟨j, x⟩ := p
  obtain ⟨j', y⟩ := q
  rw [Finset.sum_eq_single j]
  · by_cases hpq : (j, x) = (j', y)
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj hpq
      simp [Matrix.one_apply]
    · rw [Matrix.one_apply_ne hpq]
      simp only [true_and]
      split_ifs with h1
      · exact absurd (Prod.ext h1.1.symm h1.2) hpq
      · rfl
  · intro i _ hi
    simp [Ne.symm hi]
  · intro h; exact absurd (Finset.mem_univ _) h

/-- `asm C = ∑_c emb c.1 · C c · (emb c.2)ᴴ`. -/
lemma asm_eq_sum {k : ℕ} (C : Cell sh k → Mat sh k) :
    asm C = ∑ c : Cell sh k, emb c.1 * C c * (emb c.2)ᴴ := by
  ext p q
  rw [Matrix.sum_apply]
  obtain ⟨j, x⟩ := p
  obtain ⟨j', y⟩ := q
  rw [Finset.sum_eq_single (j, j')]
  · simp only [mul_apply, conjTranspose_apply, emb, Matrix.of_apply]
    rw [Finset.sum_eq_single y]
    · rw [Finset.sum_eq_single x]
      · simp
      · intro x' _ hx'
        simp [Ne.symm hx']
      · intro h; exact absurd (Finset.mem_univ _) h
    · intro y' _ hy'
      simp [Ne.symm hy']
    · intro h; exact absurd (Finset.mem_univ _) h
  · intro c _ hc
    simp only [mul_apply, conjTranspose_apply, emb, Matrix.of_apply]
    refine Finset.sum_eq_zero fun z _ => ?_
    by_cases h1 : c.1 = j
    · have h2 : c.2 ≠ j' := by
        intro h2; exact hc (Prod.ext h1 h2)
      simp [Ne.symm h2]
    · refine mul_eq_zero_of_left ?_ _
      refine Finset.sum_eq_zero fun w _ => ?_
      simp [Ne.symm h1]
  · intro h; exact absurd (Finset.mem_univ _) h

/-! ### Norms -/

/-- The squared Euclidean norm splits over block rows. -/
lemma sumSq_split {k : ℕ} (v : Ix sh (k + 1) → ℂ) :
    ∑ p, ‖v p‖ ^ 2 = ∑ i : Fin (sh.R k), ∑ x : Ix sh k, ‖v (i, x)‖ ^ 2 := by
  change ∑ p : Fin (sh.R k) × Ix sh k, ‖v p‖ ^ 2 = _
  rw [Fintype.sum_prod_type]

/-- Triangle inequality in `ℓ²` for a finite sum of vectors, squared. -/
lemma sumSq_sum_le {ι κ : Type*} [Fintype ι] [Fintype κ] (w : ι → κ → ℂ) :
    ∑ x, ‖∑ i, w i x‖ ^ 2 ≤ (∑ i, Real.sqrt (∑ x, ‖w i x‖ ^ 2)) ^ 2 := by
  set W : ι → EuclideanSpace ℂ κ := fun i => WithLp.toLp 2 (w i) with hW
  have h1 : ‖∑ i, W i‖ ≤ ∑ i, ‖W i‖ := norm_sum_le _ _
  have h2 : ‖∑ i, W i‖ ^ 2 = ∑ x, ‖∑ i, w i x‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    refine Finset.sum_congr rfl fun x _ => ?_
    simp [hW]
  have h3 : ∀ i, ‖W i‖ = Real.sqrt (∑ x, ‖w i x‖ ^ 2) := by
    intro i
    rw [EuclideanSpace.norm_eq]
  rw [← h2]
  simp only [h3] at h1
  exact pow_le_pow_left₀ (norm_nonneg _) h1 2

/-- **Block-array bound**: a `D × D` array of blocks of norm at most `r` has norm at most `Dr`. -/
lemma norm_asm_le {k : ℕ} (C : Cell sh k → Mat sh k) {r : ℝ} (hr : 0 ≤ r)
    (hC : ∀ c, ‖C c‖ ≤ r) : ‖asm C‖ ≤ sh.R k * r := by
  apply opNorm_le_of_sumSq (by positivity)
  intro v
  set vb : Fin (sh.R k) → Ix sh k → ℂ := fun i y => v (i, y) with hvb
  have hrow : ∀ i : Fin (sh.R k), ∀ x : Ix sh k,
      (asm C *ᵥ v) (i, x) = ∑ i' : Fin (sh.R k), (C (i, i') *ᵥ vb i') x := by
    intro i x
    simp only [mulVec, dotProduct, asm_apply]
    change ∑ q : Fin (sh.R k) × Ix sh k, _ = _
    rw [Fintype.sum_prod_type]
  rw [sumSq_split, sumSq_split]
  have hnb : ∀ i i', Real.sqrt (∑ x, ‖(C (i, i') *ᵥ vb i') x‖ ^ 2) ≤
      r * Real.sqrt (∑ y, ‖vb i' y‖ ^ 2) := by
    intro i i'
    have h := sumSq_mulVec_le (C (i, i')) (vb i')
    have h' : ∑ x, ‖(C (i, i') *ᵥ vb i') x‖ ^ 2 ≤ (r * Real.sqrt (∑ y, ‖vb i' y‖ ^ 2)) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (Finset.sum_nonneg fun _ _ => by positivity)]
      exact h.trans (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) (hC _) 2)
        (Finset.sum_nonneg fun _ _ => by positivity))
    exact Real.sqrt_le_iff.2 ⟨by positivity, h'⟩
  calc ∑ i : Fin (sh.R k), ∑ x, ‖(asm C *ᵥ v) (i, x)‖ ^ 2
      = ∑ i : Fin (sh.R k), ∑ x, ‖∑ i', (C (i, i') *ᵥ vb i') x‖ ^ 2 := by
        simp only [hrow]
    _ ≤ ∑ i : Fin (sh.R k), (∑ i', r * Real.sqrt (∑ y, ‖vb i' y‖ ^ 2)) ^ 2 := by
        refine Finset.sum_le_sum fun i _ => (sumSq_sum_le _).trans ?_
        exact pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ => Real.sqrt_nonneg _)
          (Finset.sum_le_sum fun i' _ => hnb i i') 2
    _ ≤ ∑ i : Fin (sh.R k), (sh.R k : ℝ) * ∑ i', (r * Real.sqrt (∑ y, ‖vb i' y‖ ^ 2)) ^ 2 := by
        refine Finset.sum_le_sum fun i _ => ?_
        have := sq_sum_le_card_mul_sum_sq (s := (Finset.univ : Finset (Fin (sh.R k))))
          (f := fun i' => r * Real.sqrt (∑ y, ‖vb i' y‖ ^ 2))
        simpa using this
    _ = (sh.R k * r) ^ 2 * ∑ i', ∑ y, ‖vb i' y‖ ^ 2 := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        have hsq : ∀ i' : Fin (sh.R k), (r * Real.sqrt (∑ y, ‖vb i' y‖ ^ 2)) ^ 2 =
            r ^ 2 * ∑ y, ‖vb i' y‖ ^ 2 := by
          intro i'
          rw [mul_pow, Real.sq_sqrt (Finset.sum_nonneg fun _ _ => by positivity)]
        simp only [hsq]
        rw [← Finset.mul_sum]
        ring

/-- An isometry (`Lᴴ L = 1`) has norm at most one. -/
lemma norm_le_one_of_isometry {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    {L : Matrix m n ℂ} (hL : Lᴴ * L = 1) : ‖L‖ ≤ 1 := by
  have h1 := Matrix.l2_opNorm_conjTranspose_mul_self L
  rw [hL] at h1
  have h2 : ‖L‖ * ‖L‖ ≤ 1 := h1 ▸ opNorm_one_le
  nlinarith [norm_nonneg L]

end Graded.Sec5
