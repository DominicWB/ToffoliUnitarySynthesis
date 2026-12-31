import GradedSynthesis.Walsh.Pairing

/-!
# Characters on tuples of bit strings and the pairing subspaces

Tuples `x : α → Bits (Fin q)` form an `𝔽₂`-vector space with the inner product
`ipT x y = Σ_s x_s · y_s`. For a pairing `σ`, the tuples constant on its pairs (`E_σ`) form a
subspace that is its own orthogonal complement:

* `ipT_eq_zero_of_compat`: two tuples of `E_σ` are orthogonal.
* `sum_rsgn_compat`: `Σ_{a ∈ E_σ} (-1)^{a·c} = |E_σ| [c ∈ E_σ]`.
* `block_bound`: **the block estimate.** For `y` supported on `E_σ` and `x` supported on `E_π`,
  `(Σ_{i,j} y_i (-1)^{i·j} x_j)² ≤ |E_σ| |E_π ∩ E_σ| ‖y‖² ‖x‖²`.
-/

open scoped BigOperators

set_option linter.unusedSectionVars false

namespace Graded

namespace Walsh

universe u

variable {α : Type u} [Fintype α] [DecidableEq α] {q : ℕ}

/-- The binary inner product of two tuples. -/
def ipT (x y : α → Bits (Fin q)) : ZMod 2 := ∑ s, zdot (x s) (y s)

/-- Pointwise XOR of tuples. -/
def bxT (x y : α → Bits (Fin q)) : α → Bits (Fin q) := fun s => bxor (x s) (y s)

/-- The real sign `(-1)^a`. -/
def rsgn (a : ZMod 2) : ℝ := if a = 0 then 1 else -1

lemma rsgn_add (a b : ZMod 2) : rsgn (a + b) = rsgn a * rsgn b := by
  have h11 : (1 : ZMod 2) + 1 = 0 := by decide
  rcases zmod2_cases a with rfl | rfl <;> rcases zmod2_cases b with rfl | rfl <;>
    simp [rsgn, h11]

lemma rsgn_sq (a : ZMod 2) : rsgn a * rsgn a = 1 := by
  rcases zmod2_cases a with rfl | rfl <;> simp [rsgn]

lemma rsgn_one : rsgn 1 = -1 := by simp [rsgn]

lemma ipT_comm (x y : α → Bits (Fin q)) : ipT x y = ipT y x := by
  unfold ipT; exact Finset.sum_congr rfl fun s _ => zdot_comm _ _

lemma ipT_bxT_right (x y y' : α → Bits (Fin q)) : ipT x (bxT y y') = ipT x y + ipT x y' := by
  unfold ipT bxT
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun s _ => zdot_bxor_right _ _ _

lemma ipT_bxT_left (x x' y : α → Bits (Fin q)) : ipT (bxT x x') y = ipT x y + ipT x' y := by
  rw [ipT_comm, ipT_bxT_right, ipT_comm y, ipT_comm y]

lemma bxT_bxT_cancel (x y : α → Bits (Fin q)) : bxT x (bxT x y) = y := by
  funext s; exact bxor_cancel_left _ _

lemma bxT_comm (x y : α → Bits (Fin q)) : bxT x y = bxT y x := by
  funext s; simp only [bxT]; funext i; exact Bool.xor_comm _ _

lemma compat_bxT {σ : α → α} {x y : α → Bits (Fin q)} (hx : Compat σ x) (hy : Compat σ y) :
    Compat σ (bxT x y) := fun i => by simp only [bxT, hx i, hy i]

/-- **Self-orthogonality**: two tuples constant on the pairs of the same pairing are
orthogonal. -/
lemma ipT_eq_zero_of_compat (σ : Pairing α) {x y : α → Bits (Fin q)} (hx : Compat σ.1 x)
    (hy : Compat σ.1 y) : ipT x y = 0 := by
  unfold ipT
  refine Finset.sum_involution (fun s _ => σ.1 s) (fun s _ => ?_) (fun s _ _ => (σ.2 s).2)
    (fun s _ => Finset.mem_univ _) (fun s _ => (σ.2 s).1)
  rw [hx s, hy s]
  exact ZModModule.add_self _

/-- The pairing subspace `E_σ` as a finite set. -/
def Eset (σ : α → α) : Finset (α → Bits (Fin q)) := Finset.univ.filter (Compat σ)

lemma mem_Eset {σ : α → α} {x : α → Bits (Fin q)} : x ∈ Eset σ ↔ Compat σ x := by
  simp [Eset]

/-- A unit bit string. -/
def unitB (k : Fin q) : Bits (Fin q) := fun b => decide (b = k)

lemma zdot_unitB (k : Fin q) (v : Bits (Fin q)) : zdot (unitB k) v = bv (v k) := by
  unfold zdot unitB
  rw [Finset.sum_eq_single k]
  · simp
  · intro b _ hb; simp [hb]
  · simp

/-- A tuple outside `E_σ` has odd inner product with some tuple of `E_σ`. -/
lemma exists_compat_ip_one (σ : Pairing α) {c : α → Bits (Fin q)} (hc : ¬Compat σ.1 c) :
    ∃ a, Compat σ.1 a ∧ ipT a c = 1 := by
  classical
  unfold Compat at hc
  push Not at hc
  obtain ⟨i, hi⟩ := hc
  obtain ⟨k, hk⟩ : ∃ k, c (σ.1 i) k ≠ c i k := by
    by_contra h
    push Not at h
    exact hi (funext h)
  refine ⟨fun s => if s = i ∨ s = σ.1 i then unitB k else fun _ => false, ?_, ?_⟩
  · intro s
    have e : (σ.1 s = i ∨ σ.1 s = σ.1 i) ↔ (s = i ∨ s = σ.1 i) := by
      constructor
      · rintro (h | h)
        · right; rw [← h, (σ.2 s).1]
        · left; exact σ.2.injective h
      · rintro (h | h)
        · right; rw [h]
        · left; rw [h, (σ.2 i).1]
    simp only [e]
  · unfold ipT
    have hsi : σ.1 i ≠ i := (σ.2 i).2
    rw [← Finset.sum_subset (Finset.subset_univ {i, σ.1 i})]
    · rw [Finset.sum_pair hsi.symm]
      simp only [true_or, or_true, if_true, zdot_unitB]
      rw [← bv_xor]
      cases h1 : c i k <;> cases h2 : c (σ.1 i) k <;> simp_all
    · intro s _ hs
      simp only [Finset.mem_insert, Finset.mem_singleton] at hs
      simp only [hs, if_false]
      simp [zdot]

/-- **The character sum over a pairing subspace.** -/
lemma sum_rsgn_compat (σ : Pairing α) (c : α → Bits (Fin q)) :
    ∑ a ∈ Eset σ.1, rsgn (ipT a c) =
      if Compat σ.1 c then ((Eset (q := q) σ.1).card : ℝ) else 0 := by
  split_ifs with hc
  · rw [Finset.card_eq_sum_ones, Nat.cast_sum]
    refine Finset.sum_congr rfl fun a ha => ?_
    rw [ipT_eq_zero_of_compat σ (mem_Eset.1 ha) hc]
    simp [rsgn]
  · obtain ⟨a₀, ha₀, h1⟩ := exists_compat_ip_one σ hc
    refine Finset.sum_involution (fun a _ => bxT a a₀) (fun a _ => ?_) (fun a _ _ => ?_)
      (fun a ha => mem_Eset.2 (compat_bxT (mem_Eset.1 ha) ha₀)) (fun a _ => ?_)
    · rw [ipT_bxT_left, h1, rsgn_add, rsgn_one]; ring
    · intro h
      have : ipT (bxT a a₀) c = ipT a c := by rw [h]
      rw [ipT_bxT_left, h1] at this
      have h2 : (1 : ZMod 2) = 0 := by
        have := congrArg (fun t => t - ipT a c) this
        simp at this
      exact absurd h2 (by decide)
    · funext s
      simp only [bxT]
      rw [show bxor (bxor (a s) (a₀ s)) (a₀ s) = a s from by
        funext b; simp [bxor]]

/-! ### The block estimate -/

/-- For `j ∈ E_π`, the number of `j' ∈ E_π` with `j ⊕ j' ∈ E_σ` is `|E_π ∩ E_σ|`. -/
lemma card_shift (π σ : Pairing α) {j : α → Bits (Fin q)} (hj : Compat π.1 j) :
    ((Eset π.1).filter fun j' => Compat σ.1 (bxT j j')).card = NN (Bits (Fin q)) π.1 σ.1 := by
  unfold NN
  refine Finset.card_bij (fun j' _ => bxT j j') ?_ ?_ ?_
  · intro j' hj'
    rw [Finset.mem_filter, mem_Eset] at hj'
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨compat_bxT hj hj'.1, hj'.2⟩
  · intro a _ b _ h
    have := congrArg (bxT j) h
    rwa [bxT_bxT_cancel, bxT_bxT_cancel] at this
  · intro d hd
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hd
    refine ⟨bxT j d, ?_, bxT_bxT_cancel j d⟩
    rw [Finset.mem_filter, mem_Eset, bxT_bxT_cancel]
    exact ⟨compat_bxT hj hd.1, hd.2⟩

/-- Sums of a function vanishing off `E_π` reduce to `E_π`. -/
lemma sum_eq_sum_Eset (π : α → α) (f : (α → Bits (Fin q)) → ℝ)
    (hf : ∀ j, ¬Compat π j → f j = 0) : ∑ j, f j = ∑ j ∈ Eset π, f j := by
  symm
  apply Finset.sum_subset (Finset.subset_univ _)
  intro j _ hj
  exact hf j fun h => hj (mem_Eset.2 h)

/-- **The block estimate.** For `y` supported on `E_σ` and `x` supported on `E_π`,
`(Σ_{i,j} y_i (-1)^{i·j} x_j)² ≤ |E_σ| |E_π ∩ E_σ| ‖y‖² ‖x‖²`. -/
theorem block_bound (σ π : Pairing α) (x y : (α → Bits (Fin q)) → ℝ)
    (hy : ∀ i, y i ≠ 0 → Compat σ.1 i) (hx : ∀ j, x j ≠ 0 → Compat π.1 j) :
    (∑ i, ∑ j, y i * rsgn (ipT i j) * x j) ^ 2 ≤
      ((Eset (q := q) σ.1).card : ℝ) * NN (Bits (Fin q)) π.1 σ.1 * (∑ i, y i ^ 2) *
        (∑ j, x j ^ 2) := by
  classical
  set E := (Eset (q := q) σ.1).card with hE
  set F : (α → Bits (Fin q)) → ℝ := fun i => ∑ j, rsgn (ipT i j) * x j with hF
  have hx0 : ∀ j, ¬Compat π.1 j → x j = 0 := fun j h => by
    by_contra h'; exact h (hx j h')
  -- restriction to `E_σ`
  have h1 : ∑ i, ∑ j, y i * rsgn (ipT i j) * x j = ∑ i ∈ Eset σ.1, y i * F i := by
    have e : ∀ i, ∑ j, y i * rsgn (ipT i j) * x j = y i * F i := fun i => by
      rw [hF, Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ => by ring
    simp only [e]
    apply sum_eq_sum_Eset
    intro i hi
    have : y i = 0 := by by_contra h; exact hi (hy i h)
    rw [this, zero_mul]
  -- Cauchy–Schwarz
  have h2 : (∑ i ∈ Eset σ.1, y i * F i) ^ 2 ≤ (∑ i, y i ^ 2) * ∑ i ∈ Eset σ.1, F i ^ 2 := by
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Eset σ.1) y F
    have hsub : ∑ i ∈ Eset σ.1, y i ^ 2 ≤ ∑ i, y i ^ 2 :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun i _ _ => sq_nonneg (y i))
    have hF0 : 0 ≤ ∑ i ∈ Eset σ.1, F i ^ 2 := Finset.sum_nonneg fun i _ => sq_nonneg _
    nlinarith
  -- the squared norm of `F` on `E_σ`
  have h3 : ∑ i ∈ Eset σ.1, F i ^ 2 = ∑ j, ∑ j', x j * x j' *
      (if Compat σ.1 (bxT j j') then (E : ℝ) else 0) := by
    have e : ∀ i, F i ^ 2 = ∑ j, ∑ j', x j * x j' * rsgn (ipT i (bxT j j')) := fun i => by
      rw [hF, sq, Finset.sum_mul_sum]
      refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun j' _ => ?_
      rw [ipT_bxT_right, rsgn_add]; ring
    simp only [e]
    simp_rw [hE, ← sum_rsgn_compat σ, Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun j _ => Finset.sum_comm
  -- the pair sum
  have h4 : ∑ j, ∑ j', x j * x j' * (if Compat σ.1 (bxT j j') then (E : ℝ) else 0) ≤
      E * NN (Bits (Fin q)) π.1 σ.1 * ∑ j, x j ^ 2 := by
    have hc : ∀ j j' : α → Bits (Fin q), (if Compat σ.1 (bxT j j') then (E : ℝ) else 0) =
        E * (if Compat σ.1 (bxT j j') then (1 : ℝ) else 0) := fun j j' => by
      split_ifs <;> simp
    simp only [hc]
    have hred : ∑ j, ∑ j', x j * x j' * (E * (if Compat σ.1 (bxT j j') then (1 : ℝ) else 0)) =
        ∑ j ∈ Eset π.1, ∑ j' ∈ Eset π.1, x j * x j' *
          (E * (if Compat σ.1 (bxT j j') then (1 : ℝ) else 0)) := by
      rw [sum_eq_sum_Eset π.1]
      · refine Finset.sum_congr rfl fun j _ => ?_
        apply sum_eq_sum_Eset π.1
        intro j' hj'; rw [hx0 j' hj', mul_zero, zero_mul]
      · intro j hj
        simp [hx0 j hj]
    rw [hred]
    have hE0 : (0 : ℝ) ≤ E := Nat.cast_nonneg _
    have hle : ∀ j j' : α → Bits (Fin q), x j * x j' * (E * (if Compat σ.1 (bxT j j') then (1 : ℝ) else 0)) ≤
        E * ((x j ^ 2 + x j' ^ 2) / 2 * (if Compat σ.1 (bxT j j') then (1 : ℝ) else 0)) := by
      intro j j'
      have hab : x j * x j' ≤ (x j ^ 2 + x j' ^ 2) / 2 := by nlinarith [sq_nonneg (x j - x j')]
      split_ifs
      · nlinarith
      · simp
    refine (Finset.sum_le_sum fun j _ => Finset.sum_le_sum fun j' _ => hle j j').trans ?_
    -- split the two squares
    have hs : ∀ j j' : α → Bits (Fin q), E * ((x j ^ 2 + x j' ^ 2) / 2 * (if Compat σ.1 (bxT j j') then (1 : ℝ) else 0)) =
        E / 2 * (x j ^ 2 * (if Compat σ.1 (bxT j j') then (1 : ℝ) else 0)) +
          E / 2 * (x j' ^ 2 * (if Compat σ.1 (bxT j' j) then (1 : ℝ) else 0)) := by
      intro j j'
      rw [bxT_comm j' j]; ring
    simp only [hs, Finset.sum_add_distrib, ← Finset.mul_sum]
    have hA : ∑ j ∈ Eset π.1, x j ^ 2 * ∑ j' ∈ Eset π.1,
        (if Compat σ.1 (bxT j j') then (1 : ℝ) else 0) =
          ∑ j ∈ Eset (q := q) π.1, x j ^ 2 * NN (Bits (Fin q)) π.1 σ.1 := by
      refine Finset.sum_congr rfl fun j hj => ?_
      rw [Finset.sum_boole, card_shift π σ (mem_Eset.1 hj)]
    have hB : ∑ j ∈ Eset π.1, ∑ j' ∈ Eset π.1, x j' ^ 2 *
        (if Compat σ.1 (bxT j' j) then (1 : ℝ) else 0) =
          ∑ j ∈ Eset (q := q) π.1, x j ^ 2 * NN (Bits (Fin q)) π.1 σ.1 := by
      rw [Finset.sum_comm]
      simp_rw [← Finset.mul_sum]
      exact hA
    rw [hA, hB]
    have hsub : ∑ j ∈ Eset (q := q) π.1, x j ^ 2 ≤ ∑ j, x j ^ 2 :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun i _ _ => sq_nonneg (x i))
    rw [← Finset.sum_mul]
    have hN0 : (0 : ℝ) ≤ NN (Bits (Fin q)) π.1 σ.1 := Nat.cast_nonneg _
    have := mul_le_mul_of_nonneg_left hsub (mul_nonneg hE0 hN0)
    nlinarith
  calc (∑ i, ∑ j, y i * rsgn (ipT i j) * x j) ^ 2
      ≤ (∑ i, y i ^ 2) * ∑ i ∈ Eset σ.1, F i ^ 2 := by rw [h1]; exact h2
    _ ≤ (∑ i, y i ^ 2) * (E * NN (Bits (Fin q)) π.1 σ.1 * ∑ j, x j ^ 2) := by
        rw [h3]; exact mul_le_mul_of_nonneg_left h4 (Finset.sum_nonneg fun i _ => sq_nonneg _)
    _ = _ := by ring

end Walsh

end Graded
