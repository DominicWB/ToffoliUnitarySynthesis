import GradedSynthesis.Lower.Basic

/-!
# A sequential family of unitaries and the column count

A *code* `C` supplies, for every `a`, a finite set of unit vectors in `ℂ^{a+1}`. The family of
`d × d` unitaries built from `C` is defined recursively: a leaf of depth `d + 1` is a code vector
`v ∈ ℂ^{d+1}` and a leaf of depth `d`, and its unitary is `R(v) · (1 ⊕ W)`, where `R(v)` is a
unitary with first column `v` and `W` is the unitary of the shorter leaf. Hence column `0` is `v`,
and column `j + 1` is `R(v)` applied to column `j` of `W`, placed in the orthogonal complement of
`v`. Column `j` of a depth-`d` unitary is therefore chosen from the code in dimension `d − j`.

* `SeqCode.card_good`: for any targets `w_j` with `‖w_j‖ ≤ 1` and any set `J` of columns, the
  number of leaves whose columns `u_j`, `j ∈ J`, all satisfy `|⟨u_j, w_j⟩|² ≥ τ` is at most
  `∏_{j ∈ J} p_{d−1−j}` times the number of leaves, if in dimension `a + 1` at most the fraction
  `p_a` of the code vectors satisfies `|⟨v, w⟩|² ≥ τ` for each `‖w‖ ≤ 1`. The condition on column
  `j + 1` of `R(v)(1 ⊕ W)` is the condition on column `j` of `W` with the target `R(v)ᴴ w` with
  its first coordinate removed, which again has norm at most one.
* `SeqCode.card_many_good`: if `p_a ≤ K₀ r^{a+1}` with `r ≤ 1`, the leaves with at least `k` such
  columns number at most `2^d K₀^k r^{k(k+1)/2}` times all leaves (a union bound over the sets of
  `k` columns; the dimensions `d − j`, `j ∈ J`, are distinct and positive, so they sum to at least
  `k (k + 1) / 2`).
-/

open Matrix

namespace Graded

namespace Lower

/-! ### The block matrix `1 ⊕ W` -/

/-- `1 ⊕ W` on `Fin (d + 1)`: one on the first index and `W` on the others. -/
def blockOne {d : ℕ} (W : Matrix (Fin d) (Fin d) ℂ) : Matrix (Fin (d + 1)) (Fin (d + 1)) ℂ :=
  Matrix.of fun i j =>
    Fin.cases (motive := fun _ => ℂ) (Fin.cases (motive := fun _ => ℂ) 1 (fun _ => 0) j)
      (fun i' => Fin.cases (motive := fun _ => ℂ) 0 (fun j' => W i' j') j) i

section BlockOne

variable {d : ℕ} (W : Matrix (Fin d) (Fin d) ℂ)

@[simp] lemma blockOne_zero_zero : blockOne W 0 0 = 1 := rfl
@[simp] lemma blockOne_zero_succ (j : Fin d) : blockOne W 0 j.succ = 0 := rfl
@[simp] lemma blockOne_succ_zero (i : Fin d) : blockOne W i.succ 0 = 0 := rfl
@[simp] lemma blockOne_succ_succ (i j : Fin d) : blockOne W i.succ j.succ = W i j := rfl

lemma blockOne_mul (A B : Matrix (Fin d) (Fin d) ℂ) :
    blockOne A * blockOne B = blockOne (A * B) := by
  ext i j
  refine Fin.cases ?_ (fun i' => ?_) i <;> refine Fin.cases ?_ (fun j' => ?_) j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_succ]

lemma blockOne_conjTranspose : (blockOne W)ᴴ = blockOne Wᴴ := by
  ext i j
  refine Fin.cases ?_ (fun i' => ?_) i <;> refine Fin.cases ?_ (fun j' => ?_) j <;>
    simp [conjTranspose_apply]

lemma blockOne_one : blockOne (1 : Matrix (Fin d) (Fin d) ℂ) = 1 := by
  ext i j
  refine Fin.cases ?_ (fun i' => ?_) i <;> refine Fin.cases ?_ (fun j' => ?_) j <;>
    simp [Matrix.one_apply, Fin.succ_ne_zero, (Fin.succ_ne_zero _).symm]

lemma blockOne_mem {W : Matrix (Fin d) (Fin d) ℂ} (hW : W ∈ Matrix.unitaryGroup (Fin d) ℂ) :
    blockOne W ∈ Matrix.unitaryGroup (Fin (d + 1)) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff']
  have h := (Matrix.mem_unitaryGroup_iff').1 hW
  change (blockOne W)ᴴ * blockOne W = 1
  change Wᴴ * W = 1 at h
  rw [blockOne_conjTranspose, blockOne_mul, h, blockOne_one]

end BlockOne

/-! ### Column overlaps -/

/-- The overlap `⟨u_j, w⟩` of column `j` of `U` with a target vector `w`. -/
def colIP {ι : Type*} [Fintype ι] (U : Matrix ι ι ℂ) (j : ι) (w : ι → ℂ) : ℂ :=
  ip (fun i => U i j) w

/-- A vector without its first coordinate. -/
def tailV {d : ℕ} (x : Fin (d + 1) → ℂ) : Fin d → ℂ := fun i => x i.succ

lemma nsq_tailV_le {d : ℕ} (x : Fin (d + 1) → ℂ) : nsq (tailV x) ≤ nsq x := by
  unfold nsq tailV
  rw [Fin.sum_univ_succ]
  have : 0 ≤ ‖x 0‖ ^ 2 := by positivity
  linarith

lemma colIP_mul_blockOne_zero {d : ℕ} (R : Matrix (Fin (d + 1)) (Fin (d + 1)) ℂ)
    (W : Matrix (Fin d) (Fin d) ℂ) (w : Fin (d + 1) → ℂ) :
    colIP (R * blockOne W) 0 w = ip (fun i => R i 0) w := by
  unfold colIP
  congr 1
  funext i
  simp [Matrix.mul_apply, Fin.sum_univ_succ]

lemma colIP_mul_blockOne_succ {d : ℕ} (R : Matrix (Fin (d + 1)) (Fin (d + 1)) ℂ)
    (W : Matrix (Fin d) (Fin d) ℂ) (j : Fin d) (w : Fin (d + 1) → ℂ) :
    colIP (R * blockOne W) j.succ w = colIP W j (tailV (Rᴴ *ᵥ w)) := by
  have hcol : (fun i => (R * blockOne W) i j.succ) = R *ᵥ (fun k => blockOne W k j.succ) := by
    funext i
    simp [Matrix.mul_apply, mulVec, dotProduct]
  unfold colIP
  rw [hcol, ip_mulVec_left]
  simp only [ip, tailV, Fin.sum_univ_succ, blockOne_zero_succ, blockOne_succ_succ, star_zero,
    zero_mul, zero_add]

/-! ### Codes and the sequential family -/

/-- A code for the sequential family: for each `a` a finite set of unit vectors in `ℂ^{a+1}`. -/
structure SeqCode where
  /-- The index set of the code in dimension `a + 1`. -/
  idx : ℕ → Type
  [fin : ∀ a, Fintype (idx a)]
  /-- The code vectors. -/
  vec : ∀ a, idx a → Fin (a + 1) → ℂ
  unit : ∀ a c, nsq (vec a c) = 1

attribute [instance] SeqCode.fin

/-- A unitary with first column `v` (the identity if `v` is not a unit vector). -/
noncomputable def firstColU {d : ℕ} (v : Fin (d + 1) → ℂ) : Matrix (Fin (d + 1)) (Fin (d + 1)) ℂ :=
  if h : nsq v = 1 then Classical.choose (exists_unitary_firstCol v h) else 1

lemma firstColU_mem {d : ℕ} {v : Fin (d + 1) → ℂ} (h : nsq v = 1) :
    firstColU v ∈ Matrix.unitaryGroup (Fin (d + 1)) ℂ := by
  rw [firstColU, dif_pos h]
  exact (Classical.choose_spec (exists_unitary_firstCol v h)).1

lemma firstColU_col {d : ℕ} {v : Fin (d + 1) → ℂ} (h : nsq v = 1) (i : Fin (d + 1)) :
    firstColU v i 0 = v i := by
  rw [firstColU, dif_pos h]
  exact (Classical.choose_spec (exists_unitary_firstCol v h)).2 i

namespace SeqCode

variable (C : SeqCode)

/-- Leaves of depth `d`: one code index in each dimension `d, d − 1, …, 1`. -/
def Leaf : ℕ → Type
  | 0 => Unit
  | d + 1 => C.idx d × Leaf d

/-- The leaves form a finite type. -/
instance leafFintype : (d : ℕ) → Fintype (C.Leaf d)
  | 0 => inferInstanceAs (Fintype Unit)
  | d + 1 => letI := leafFintype d; inferInstanceAs (Fintype (C.idx d × C.Leaf d))

lemma card_leaf_succ (d : ℕ) :
    Fintype.card (C.Leaf (d + 1)) = Fintype.card (C.idx d) * Fintype.card (C.Leaf d) :=
  Fintype.card_prod _ _

/-- The unitary of a leaf. -/
noncomputable def U : (d : ℕ) → C.Leaf d → Matrix (Fin d) (Fin d) ℂ
  | 0, _ => 1
  | d + 1, l => firstColU (C.vec d (Prod.fst (α := C.idx d) (β := C.Leaf d) l)) *
      blockOne (U d (Prod.snd (α := C.idx d) (β := C.Leaf d) l))

lemma U_succ (d : ℕ) (c : C.idx d) (l : C.Leaf d) :
    C.U (d + 1) ((c, l) : C.idx d × C.Leaf d) = firstColU (C.vec d c) * blockOne (C.U d l) :=
  rfl

/-- The family consists of unitaries. -/
theorem U_mem : ∀ (d : ℕ) (l : C.Leaf d), C.U d l ∈ Matrix.unitaryGroup (Fin d) ℂ
  | 0, _ => one_mem _
  | d + 1, _ => Submonoid.mul_mem _ (firstColU_mem (C.unit d _)) (blockOne_mem (U_mem d _))

end SeqCode

/-! ### Counting -/

/-- Counting in a product: if every fibre has at most `B` points, the pairs with first coordinate
in `P` and second coordinate in the fibre number at most `|P| B`. -/
lemma card_filter_prod_le {α β : Type*} [Fintype α] [Fintype β] (P : α → Prop) (Q : α → β → Prop)
    [DecidablePred P] [∀ a, DecidablePred (Q a)] {B : ℝ}
    (hB : ∀ a, ((Finset.univ.filter (Q a)).card : ℝ) ≤ B) :
    ((Finset.univ.filter fun x : α × β => P x.1 ∧ Q x.1 x.2).card : ℝ) ≤
      (Finset.univ.filter P).card * B := by
  classical
  have hB0 : ∀ a, 0 ≤ B := fun a => (Nat.cast_nonneg _).trans (hB a)
  rw [Finset.card_filter, Finset.card_filter]
  push_cast
  rw [Fintype.sum_prod_type, Finset.sum_mul]
  refine Finset.sum_le_sum fun a _ => ?_
  by_cases hP : P a
  · simp only [hP, true_and, if_true, one_mul]
    have := hB a
    rw [Finset.card_filter] at this
    push_cast at this
    exact this
  · simp only [hP, false_and, if_false, zero_mul]
    simp

namespace SeqCode

variable (C : SeqCode)

/-- **The column count.** If in dimension `a + 1` at most the fraction `p a` of the code vectors
has squared overlap at least `τ` with any vector of norm at most one, then the leaves whose
columns `j ∈ J` all have squared overlap at least `τ` with the targets `w j` number at most
`∏_{j ∈ J} p (d − 1 − j)` times all leaves. -/
theorem card_good {τ : ℝ} {p : ℕ → ℝ} (hp0 : ∀ a, 0 ≤ p a)
    (hp : ∀ a (w : Fin (a + 1) → ℂ), nsq w ≤ 1 →
      ((Finset.univ.filter fun c : C.idx a => τ ≤ ‖ip (C.vec a c) w‖ ^ 2).card : ℝ) ≤
        p a * Fintype.card (C.idx a)) :
    ∀ (d : ℕ) (J : Finset (Fin d)) (w : Fin d → Fin d → ℂ), (∀ j, nsq (w j) ≤ 1) →
      ((Finset.univ.filter fun l : C.Leaf d =>
          ∀ j ∈ J, τ ≤ ‖colIP (C.U d l) j (w j)‖ ^ 2).card : ℝ) ≤
        (∏ j : Fin d, if j ∈ J then p (d - 1 - j) else 1) * Fintype.card (C.Leaf d) := by
  classical
  intro d
  induction d with
  | zero =>
    intro J w _
    simp only [Finset.univ_eq_empty, Finset.prod_empty, one_mul]
    exact_mod_cast Finset.card_le_univ _
  | succ d ih =>
    intro J w hw
    -- the targets for the shorter leaf
    set w' : C.idx d → Fin d → Fin d → ℂ :=
      fun c j => tailV ((firstColU (C.vec d c))ᴴ *ᵥ w j.succ) with hw'
    have hw'n : ∀ c j, nsq (w' c j) ≤ 1 := by
      intro c j
      refine (nsq_tailV_le _).trans ?_
      rw [nsq_mulVec_isometry (conjTranspose_isometry (firstColU_mem (C.unit d c)))]
      exact hw _
    set J' : Finset (Fin d) := Finset.univ.filter fun j => j.succ ∈ J with hJ'
    -- rewrite the event on the product of the first code index and the shorter leaf
    have hev : ∀ (c : C.idx d) (l : C.Leaf d),
        (∀ j ∈ J, τ ≤ ‖colIP (C.U (d + 1) ((c, l) : C.idx d × C.Leaf d)) j (w j)‖ ^ 2) ↔
          ((0 : Fin (d + 1)) ∈ J → τ ≤ ‖ip (C.vec d c) (w 0)‖ ^ 2) ∧
            ∀ j ∈ J', τ ≤ ‖colIP (C.U d l) j (w' c j)‖ ^ 2 := by
      intro c l
      rw [U_succ]
      constructor
      · intro h
        refine ⟨fun h0 => ?_, fun j hj => ?_⟩
        · have := h 0 h0
          rwa [colIP_mul_blockOne_zero, show (fun i => firstColU (C.vec d c) i 0) = C.vec d c
            from funext (firstColU_col (C.unit d c))] at this
        · have := h j.succ (by simpa [hJ'] using hj)
          rwa [colIP_mul_blockOne_succ] at this
      · rintro ⟨h0, h1⟩ j hj
        refine Fin.cases (fun hj0 => ?_) (fun j' hj' => ?_) j hj
        · rw [colIP_mul_blockOne_zero, show (fun i => firstColU (C.vec d c) i 0) = C.vec d c
            from funext (firstColU_col (C.unit d c))]
          exact h0 hj0
        · rw [colIP_mul_blockOne_succ]
          exact h1 j' (by simpa [hJ'] using hj')
    -- the bound for the shorter leaves
    set B : ℝ := (∏ j : Fin d, if j ∈ J' then p (d - 1 - j) else 1) * Fintype.card (C.Leaf d)
    have hB : ∀ c, ((Finset.univ.filter fun l : C.Leaf d =>
        ∀ j ∈ J', τ ≤ ‖colIP (C.U d l) j (w' c j)‖ ^ 2).card : ℝ) ≤ B :=
      fun c => ih J' (w' c) (hw'n c)
    have hcount := card_filter_prod_le
      (fun c : C.idx d => ((0 : Fin (d + 1)) ∈ J → τ ≤ ‖ip (C.vec d c) (w 0)‖ ^ 2))
      (fun c (l : C.Leaf d) => ∀ j ∈ J', τ ≤ ‖colIP (C.U d l) j (w' c j)‖ ^ 2) hB
    have heq : (Finset.univ.filter fun l : C.Leaf (d + 1) =>
        ∀ j ∈ J, τ ≤ ‖colIP (C.U (d + 1) l) j (w j)‖ ^ 2).card =
        (Finset.univ.filter fun x : C.idx d × C.Leaf d =>
          ((0 : Fin (d + 1)) ∈ J → τ ≤ ‖ip (C.vec d x.1) (w 0)‖ ^ 2) ∧
            ∀ j ∈ J', τ ≤ ‖colIP (C.U d x.2) j (w' x.1 j)‖ ^ 2).card := by
      change (Finset.univ.filter fun l : C.idx d × C.Leaf d =>
        ∀ j ∈ J, τ ≤ ‖colIP (C.U (d + 1) l) j (w j)‖ ^ 2).card = _
      congr 1
      ext ⟨c, l⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact hev c l
    -- the first code index
    have hfirst : ((Finset.univ.filter fun c : C.idx d =>
        ((0 : Fin (d + 1)) ∈ J → τ ≤ ‖ip (C.vec d c) (w 0)‖ ^ 2)).card : ℝ) ≤
        (if (0 : Fin (d + 1)) ∈ J then p d else 1) * Fintype.card (C.idx d) := by
      by_cases h0 : (0 : Fin (d + 1)) ∈ J
      · simp only [h0, true_implies, if_true]
        exact hp d (w 0) (hw 0)
      · simp only [h0, false_implies, if_false, one_mul, Finset.filter_true]
        exact_mod_cast le_rfl
    have hB0 : 0 ≤ B := by
      refine mul_nonneg (Finset.prod_nonneg fun j _ => ?_) (Nat.cast_nonneg _)
      split_ifs
      · exact hp0 _
      · exact zero_le_one
    rw [heq]
    refine hcount.trans ?_
    calc ((Finset.univ.filter fun c : C.idx d =>
          ((0 : Fin (d + 1)) ∈ J → τ ≤ ‖ip (C.vec d c) (w 0)‖ ^ 2)).card : ℝ) * B
        ≤ ((if (0 : Fin (d + 1)) ∈ J then p d else 1) * Fintype.card (C.idx d)) * B :=
          mul_le_mul_of_nonneg_right hfirst hB0
      _ = (∏ j : Fin (d + 1), if j ∈ J then p (d + 1 - 1 - j) else 1) *
            Fintype.card (C.Leaf (d + 1)) := by
          rw [Fin.prod_univ_succ, card_leaf_succ]
          have hprod : (∏ i : Fin d, if i.succ ∈ J then p (d + 1 - 1 - (i.succ : ℕ)) else 1) =
              ∏ j : Fin d, if j ∈ J' then p (d - 1 - j) else 1 := by
            refine Finset.prod_congr rfl fun i _ => ?_
            simp only [hJ', Finset.mem_filter, Finset.mem_univ, true_and, Fin.val_succ]
            rw [show d + 1 - 1 - ((i : ℕ) + 1) = d - 1 - (i : ℕ) by omega]
          rw [hprod]
          simp only [Fin.val_zero, Nat.sub_zero, Nat.add_sub_cancel]
          push_cast
          ring

/-- The product of the column fractions over a set of `k` columns, if `p a ≤ K₀ r^{a+1}`. -/
lemma prod_col_le {d k : ℕ} {p : ℕ → ℝ} {K₀ r : ℝ} (hp0 : ∀ a, 0 ≤ p a) (hK : 0 ≤ K₀)
    (hr0 : 0 ≤ r) (hr1 : r ≤ 1) (hp : ∀ a, p a ≤ K₀ * r ^ (a + 1)) (J : Finset (Fin d))
    (hJ : J.card = k) :
    (∏ j : Fin d, if j ∈ J then p (d - 1 - j) else 1) ≤ K₀ ^ k * r ^ (k * (k + 1) / 2) := by
  classical
  rw [Fintype.prod_ite_mem]
  calc ∏ j ∈ J, p (d - 1 - j) ≤ ∏ j ∈ J, K₀ * r ^ (d - (j : ℕ)) := by
        refine Finset.prod_le_prod (fun j _ => hp0 _) fun j _ => ?_
        have : d - 1 - (j : ℕ) + 1 = d - (j : ℕ) := by have := j.2; omega
        rw [← this]
        exact hp _
    _ = K₀ ^ k * r ^ (∑ j ∈ J, (d - (j : ℕ))) := by
        rw [Finset.prod_mul_distrib, Finset.prod_const, hJ, Finset.prod_pow_eq_pow_sum]
    _ ≤ K₀ ^ k * r ^ (k * (k + 1) / 2) := by
        refine mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hr0 hr1 ?_) (pow_nonneg hK _)
        -- the values `d − j` are distinct and positive
        have hinj : Set.InjOn (fun j : Fin d => d - (j : ℕ)) J := by
          intro i _ j _ h
          have := i.2; have := j.2
          exact Fin.ext (by simp only at h; omega)
        have hsum : ∑ j ∈ J, (d - (j : ℕ)) = ∑ x ∈ J.image (fun j : Fin d => d - (j : ℕ)), x :=
          (Finset.sum_image (f := fun x => x) hinj).symm
        have hcard : (J.image fun j : Fin d => d - (j : ℕ)).card = k := by
          rw [Finset.card_image_of_injOn hinj, hJ]
        have hpos : ∀ x ∈ J.image (fun j : Fin d => d - (j : ℕ)), 1 ≤ x := by
          intro x hx
          obtain ⟨j, _, rfl⟩ := Finset.mem_image.1 hx
          have := j.2; omega
        have := card_mul_succ_le_two_sum _ hpos
        rw [hcard] at this
        rw [hsum]
        omega

/-- **Many good columns are rare.** If `p a ≤ K₀ r^{a+1}` with `0 ≤ r ≤ 1`, then the leaves with
at least `k` columns of squared overlap at least `τ` with their targets number at most
`2^d K₀^k r^{k(k+1)/2}` times all leaves. -/
theorem card_many_good {τ : ℝ} {p : ℕ → ℝ} {K₀ r : ℝ} (hp0 : ∀ a, 0 ≤ p a) (hK0 : 0 ≤ K₀)
    (hr0 : 0 ≤ r) (hr1 : r ≤ 1) (hpK : ∀ a, p a ≤ K₀ * r ^ (a + 1))
    (hp : ∀ a (w : Fin (a + 1) → ℂ), nsq w ≤ 1 →
      ((Finset.univ.filter fun c : C.idx a => τ ≤ ‖ip (C.vec a c) w‖ ^ 2).card : ℝ) ≤
        p a * Fintype.card (C.idx a))
    (d k : ℕ) (w : Fin d → Fin d → ℂ) (hw : ∀ j, nsq (w j) ≤ 1) :
    ((Finset.univ.filter fun l : C.Leaf d =>
        k ≤ (Finset.univ.filter fun j => τ ≤ ‖colIP (C.U d l) j (w j)‖ ^ 2).card).card : ℝ) ≤
      2 ^ d * (K₀ ^ k * r ^ (k * (k + 1) / 2)) * Fintype.card (C.Leaf d) := by
  classical
  set good : C.Leaf d → Finset (Fin d) :=
    fun l => Finset.univ.filter fun j => τ ≤ ‖colIP (C.U d l) j (w j)‖ ^ 2
  -- every such leaf has a set of exactly `k` good columns
  have hsub : (Finset.univ.filter fun l : C.Leaf d => k ≤ (good l).card) ⊆
      (Finset.powersetCard k (Finset.univ : Finset (Fin d))).biUnion fun J =>
        Finset.univ.filter fun l : C.Leaf d =>
          ∀ j ∈ J, τ ≤ ‖colIP (C.U d l) j (w j)‖ ^ 2 := by
    intro l hl
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hl
    obtain ⟨J, hJs, hJc⟩ := Finset.exists_subset_card_eq hl
    refine Finset.mem_biUnion.2 ⟨J, Finset.mem_powersetCard.2 ⟨Finset.subset_univ _, hJc⟩, ?_⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    intro j hj
    have := hJs hj
    simp only [good, Finset.mem_filter, Finset.mem_univ, true_and] at this
    exact this
  have h1 := Finset.card_le_card hsub
  have h2 := Finset.card_biUnion_le (s := Finset.powersetCard k (Finset.univ : Finset (Fin d)))
    (t := fun J => Finset.univ.filter fun l : C.Leaf d =>
      ∀ j ∈ J, τ ≤ ‖colIP (C.U d l) j (w j)‖ ^ 2)
  have h3 : ((∑ J ∈ Finset.powersetCard k (Finset.univ : Finset (Fin d)),
      (Finset.univ.filter fun l : C.Leaf d =>
        ∀ j ∈ J, τ ≤ ‖colIP (C.U d l) j (w j)‖ ^ 2).card : ℕ) : ℝ) ≤
      ∑ J ∈ Finset.powersetCard k (Finset.univ : Finset (Fin d)),
        (K₀ ^ k * r ^ (k * (k + 1) / 2)) * Fintype.card (C.Leaf d) := by
    push_cast
    refine Finset.sum_le_sum fun J hJ => ?_
    refine (C.card_good hp0 hp d J w hw).trans ?_
    refine mul_le_mul_of_nonneg_right ?_ (Nat.cast_nonneg _)
    exact prod_col_le hp0 hK0 hr0 hr1 hpK J (Finset.mem_powersetCard.1 hJ).2
  have hK : 0 ≤ K₀ ^ k * r ^ (k * (k + 1) / 2) * Fintype.card (C.Leaf d) := by positivity
  calc ((Finset.univ.filter fun l : C.Leaf d => k ≤ (good l).card).card : ℝ)
      ≤ (((Finset.powersetCard k (Finset.univ : Finset (Fin d))).biUnion fun J =>
          Finset.univ.filter fun l : C.Leaf d =>
            ∀ j ∈ J, τ ≤ ‖colIP (C.U d l) j (w j)‖ ^ 2).card : ℝ) := by exact_mod_cast h1
    _ ≤ _ := by exact_mod_cast h2
    _ ≤ _ := h3
    _ = ((Finset.powersetCard k (Finset.univ : Finset (Fin d))).card : ℝ) *
          ((K₀ ^ k * r ^ (k * (k + 1) / 2)) * Fintype.card (C.Leaf d)) := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ 2 ^ d * ((K₀ ^ k * r ^ (k * (k + 1) / 2)) * Fintype.card (C.Leaf d)) := by
        refine mul_le_mul_of_nonneg_right ?_ hK
        rw [Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
        exact_mod_cast (Nat.choose_le_two_pow d k)
    _ = 2 ^ d * (K₀ ^ k * r ^ (k * (k + 1) / 2)) * Fintype.card (C.Leaf d) := by ring

end SeqCode

end Lower

end Graded
