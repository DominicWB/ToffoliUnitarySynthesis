import GradedSynthesis.Sec2.Oprod

/-!
# Multilinear maps of matrix tuples (tools for Lemma 2.1)

`IsML p Φ` says that the `p`-ary matrix map `Φ` is multilinear, in expanded form: substituting
a linear combination in every slot expands into the sum over all choices of one term per slot.

* `isML_oprod`: the ordered product is multilinear.
* Closure: scalar multiples, finite sums, a fixed linear map in every slot (`comp_lin`), and the
  product of two multilinear maps on complementary slot sets `{0,…,k−1}` and `{k,…,p−1}`
  (`mul_split`).
* **The one-bit affine restriction** (`pinch`). For a Boolean label `σ` of the indices, let
  `M^{(v)}` keep the entries `(a, b)` with `σ a ⊕ σ b = v` (`tpB`). If `‖Φ(B)‖ ≤ K ∏ ‖B_j‖`, then
  `‖Φ(A^{(1)}) + Φ(A^{(0)})‖ ≤ K ∏ ‖A_j‖`. This is the sum over the colour words whose labels
  `σ` are all equal. As in the proof of Lemma 2.1, the indicator of this affine restriction is
  an average of characters, and each character turns `M^{(v)}` into a sign conjugation
  `S M S` (`S = diag(±1)`).
-/

open Matrix
open scoped Matrix.Norms.L2Operator

namespace Graded.Sec2

variable {α : Type*} [Fintype α] [DecidableEq α]

/-- **Multilinearity** of a `p`-ary matrix map, in expanded form. -/
def IsML (p : ℕ) (Φ : (Fin p → Matrix α α ℂ) → Matrix α α ℂ) : Prop :=
  ∀ (ι : Type) [Fintype ι] (c : Fin p → ι → ℂ) (g : Fin p → ι → Matrix α α ℂ),
    Φ (fun j => ∑ i, c j i • g j i) = ∑ ε : Fin p → ι, (∏ j, c j (ε j)) • Φ (fun j => g j (ε j))

lemma isML_oprod (p : ℕ) : IsML p (oprod (α := α) p) := by
  intro ι _ c g
  rw [← sum_oprod p (fun j i => c j i • g j i)]
  exact Finset.sum_congr rfl fun ε _ => oprod_smul p (fun j => c j (ε j)) (fun j => g j (ε j))

lemma IsML.const_smul {p : ℕ} {Φ : (Fin p → Matrix α α ℂ) → Matrix α α ℂ} (hΦ : IsML p Φ)
    (a : ℂ) : IsML p (fun A => a • Φ A) := by
  intro ι _ c g
  simp only [hΦ ι c g, Finset.smul_sum]
  exact Finset.sum_congr rfl fun _ _ => smul_comm _ _ _

lemma IsML.sum {κ : Type*} [Fintype κ] {p : ℕ} {Φ : κ → (Fin p → Matrix α α ℂ) → Matrix α α ℂ}
    (hΦ : ∀ k, IsML p (Φ k)) : IsML p (fun A => ∑ k, Φ k A) := by
  intro ι _ c g
  simp only [hΦ _ ι c g, Finset.smul_sum]
  exact Finset.sum_comm

lemma IsML.comp_lin {p : ℕ} {Φ : (Fin p → Matrix α α ℂ) → Matrix α α ℂ} (hΦ : IsML p Φ)
    (L : Matrix α α ℂ →ₗ[ℂ] Matrix α α ℂ) : IsML p (fun A => Φ (fun j => L (A j))) := by
  intro ι _ c g
  have e : (fun j => L (∑ i, c j i • g j i)) = fun j => ∑ i, c j i • L (g j i) := by
    funext j; rw [map_sum]; simp only [map_smul]
  show Φ (fun j => L (∑ i, c j i • g j i)) = _
  rw [e]
  exact hΦ ι c (fun j i => L (g j i))

/-! ### Splitting the slots at `k` -/

/-- `j ↦ j`, from `Fin k` to `Fin p` (`k ≤ p`). -/
def il {p : ℕ} (k : Fin (p + 1)) (j : Fin k) : Fin p :=
  ⟨j, lt_of_lt_of_le j.2 (Nat.lt_succ_iff.1 k.2)⟩

/-- `j ↦ k + j`, from `Fin (p − k)` to `Fin p`. -/
def sh {p : ℕ} (k : Fin (p + 1)) (j : Fin (p - k)) : Fin p :=
  ⟨k + j, by have := j.2; have := k.2; omega⟩

@[simp] lemma il_val {p : ℕ} (k : Fin (p + 1)) (j : Fin k) : (il k j : ℕ) = j := rfl
@[simp] lemma sh_val {p : ℕ} (k : Fin (p + 1)) (j : Fin (p - k)) : (sh k j : ℕ) = k + j := rfl

/-- `Fin p = {0,…,k−1} ⊔ {k,…,p−1}`. -/
def splitEquiv {p : ℕ} (k : Fin (p + 1)) : Fin k ⊕ Fin (p - k) ≃ Fin p :=
  finSumFinEquiv.trans (finCongr (by have := k.2; omega))

@[simp] lemma splitEquiv_inl {p : ℕ} (k : Fin (p + 1)) (j : Fin k) :
    splitEquiv k (Sum.inl j) = il k j := by
  ext; simp [splitEquiv]

@[simp] lemma splitEquiv_inr {p : ℕ} (k : Fin (p + 1)) (j : Fin (p - k)) :
    splitEquiv k (Sum.inr j) = sh k j := by
  ext; simp [splitEquiv]

lemma prod_split {M : Type*} [CommMonoid M] {p : ℕ} (k : Fin (p + 1)) (f : Fin p → M) :
    ∏ j, f j = (∏ j : Fin k, f (il k j)) * ∏ j : Fin (p - k), f (sh k j) := by
  rw [← Fintype.prod_equiv (splitEquiv k) (fun x => f (splitEquiv k x)) f (fun _ => rfl),
    Fintype.prod_sum_type]
  simp

/-- Gluing a choice on `{0,…,k−1}` and one on `{k,…,p−1}`. -/
def glue {ι : Type*} {p : ℕ} (k : Fin (p + 1)) (w : Fin k → ι) (u : Fin (p - k) → ι) :
    Fin p → ι :=
  fun j => Sum.elim w u ((splitEquiv k).symm j)

@[simp] lemma glue_il {ι : Type*} {p : ℕ} (k : Fin (p + 1)) (w : Fin k → ι) (u : Fin (p - k) → ι)
    (j : Fin k) : glue k w u (il k j) = w j := by
  simp only [glue, ← splitEquiv_inl, Equiv.symm_apply_apply, Sum.elim_inl]

@[simp] lemma glue_sh {ι : Type*} {p : ℕ} (k : Fin (p + 1)) (w : Fin k → ι) (u : Fin (p - k) → ι)
    (j : Fin (p - k)) : glue k w u (sh k j) = u j := by
  simp only [glue, ← splitEquiv_inr, Equiv.symm_apply_apply, Sum.elim_inr]

lemma glue_self {ι : Type*} {p : ℕ} (k : Fin (p + 1)) (ε : Fin p → ι) :
    glue k (fun j => ε (il k j)) (fun j => ε (sh k j)) = ε := by
  funext j
  obtain ⟨x, rfl⟩ := (splitEquiv k).surjective j
  rcases x with i | i
  · rw [splitEquiv_inl, glue_il]
  · rw [splitEquiv_inr, glue_sh]

/-- `(Fin p → ι) ≃ (Fin k → ι) × (Fin (p − k) → ι)`. -/
def splitArrow {ι : Type*} {p : ℕ} (k : Fin (p + 1)) :
    (Fin p → ι) ≃ (Fin k → ι) × (Fin (p - k) → ι) where
  toFun ε := (fun j => ε (il k j), fun j => ε (sh k j))
  invFun wu := glue k wu.1 wu.2
  left_inv ε := glue_self k ε
  right_inv wu := by
    obtain ⟨w, u⟩ := wu
    ext j <;> simp

lemma sum_split {M : Type*} [AddCommMonoid M] {ι : Type*} [Fintype ι] {p : ℕ} (k : Fin (p + 1))
    (G : (Fin p → ι) → M) :
    ∑ ε, G ε = ∑ w : Fin k → ι, ∑ u : Fin (p - k) → ι, G (glue k w u) := by
  rw [← Fintype.sum_prod_type']
  refine Fintype.sum_equiv (splitArrow k) _ _ ?_
  intro ε
  show G ε = G (glue k (fun j => ε (il k j)) (fun j => ε (sh k j)))
  rw [glue_self]

/-- **Products on complementary slot sets are multilinear.** -/
lemma IsML.mul_split {p : ℕ} (k : Fin (p + 1)) {Φ₁ : (Fin (p - k) → Matrix α α ℂ) → Matrix α α ℂ}
    {Φ₂ : (Fin k → Matrix α α ℂ) → Matrix α α ℂ} (h₁ : IsML (p - k) Φ₁) (h₂ : IsML k Φ₂) :
    IsML p (fun A => Φ₁ (fun j => A (sh k j)) * Φ₂ (fun j => A (il k j))) := by
  intro ι _ c g
  show Φ₁ (fun j => ∑ i, c (sh k j) i • g (sh k j) i) *
      Φ₂ (fun j => ∑ i, c (il k j) i • g (il k j) i) = _
  rw [h₁ ι (fun j => c (sh k j)) (fun j => g (sh k j)),
    h₂ ι (fun j => c (il k j)) (fun j => g (il k j)), Finset.sum_mul_sum, sum_split k,
    Finset.sum_comm]
  refine Finset.sum_congr rfl fun w _ => Finset.sum_congr rfl fun u _ => ?_
  rw [prod_split k]
  simp only [glue_il, glue_sh]
  rw [smul_mul_smul_comm, mul_comm (∏ j : Fin k, _)]

/-! ### The one-bit affine restriction -/

/-- The sign matrix `S = diag((−1)^{σ a})`. -/
def sgnM (σ : α → Bool) : Matrix α α ℂ := Matrix.diagonal fun a => if σ a then -1 else 1

lemma sgnM_mul_self (σ : α → Bool) : sgnM σ * sgnM σ = 1 := by
  rw [sgnM, Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
  congr 1; funext a; split_ifs <;> norm_num

lemma sgnM_mem_unitary (σ : α → Bool) : sgnM σ ∈ Matrix.unitaryGroup α ℂ := by
  rw [Matrix.mem_unitaryGroup_iff]
  have : star (sgnM σ) = sgnM σ := by
    rw [sgnM, Matrix.star_eq_conjTranspose, Matrix.diagonal_conjTranspose]
    congr 1; funext a; rcases hσ : σ a <;> simp [hσ]
  rw [this, sgnM_mul_self]

lemma sgnM_conj_apply (σ : α → Bool) (M : Matrix α α ℂ) (a b : α) :
    (sgnM σ * M * sgnM σ) a b = (if σ a then -1 else 1) * M a b * (if σ b then -1 else 1) := by
  rw [sgnM, Matrix.mul_diagonal, Matrix.diagonal_mul]

lemma norm_sgnM_conj_le (σ : α → Bool) (M : Matrix α α ℂ) : ‖sgnM σ * M * sgnM σ‖ ≤ ‖M‖ := by
  have h1 := opNorm_le_one_of_unitary (sgnM_mem_unitary σ)
  calc ‖sgnM σ * M * sgnM σ‖ ≤ ‖sgnM σ‖ * ‖M‖ * ‖sgnM σ‖ :=
        (Matrix.l2_opNorm_mul _ _).trans (mul_le_mul_of_nonneg_right (Matrix.l2_opNorm_mul _ _)
          (norm_nonneg _))
    _ ≤ 1 * ‖M‖ * 1 := by gcongr
    _ = ‖M‖ := by ring

/-- The part of `M` with `σ a ⊕ σ b = v`. -/
def tpB (σ : α → Bool) (v : Bool) (M : Matrix α α ℂ) : Matrix α α ℂ :=
  Matrix.of fun a b => if xor (σ a) (σ b) = v then M a b else 0

@[simp] lemma tpB_apply (σ : α → Bool) (v : Bool) (M : Matrix α α ℂ) (a b : α) :
    tpB σ v M a b = if xor (σ a) (σ b) = v then M a b else 0 := rfl

lemma tpB_add_tpB (σ : α → Bool) (M : Matrix α α ℂ) : tpB σ true M + tpB σ false M = M := by
  ext a b
  simp only [Matrix.add_apply, tpB_apply]
  cases xor (σ a) (σ b) <;> simp

/-- `M ↦ M^{(v)}` as a linear map. -/
def tpL (σ : α → Bool) (v : Bool) : Matrix α α ℂ →ₗ[ℂ] Matrix α α ℂ where
  toFun := tpB σ v
  map_add' M N := by ext a b; simp only [tpB_apply, Matrix.add_apply]; split_ifs <;> simp
  map_smul' c M := by
    ext a b; simp only [tpB_apply, Matrix.smul_apply, smul_eq_mul, RingHom.id_apply]
    split_ifs <;> simp

@[simp] lemma tpL_apply (σ : α → Bool) (v : Bool) (M : Matrix α α ℂ) : tpL σ v M = tpB σ v M :=
  rfl

/-- The coefficients of `M^{(v)} = ½ M ± ½ S M S`. -/
noncomputable def cB (v e : Bool) : ℝ := if e then (if v then -1 / 2 else 1 / 2) else 1 / 2

/-- The two terms: `M` and `S M S`. -/
def gB (σ : α → Bool) (e : Bool) (M : Matrix α α ℂ) : Matrix α α ℂ :=
  if e then sgnM σ * M * sgnM σ else M

lemma abs_cB (v e : Bool) : |cB v e| = 1 / 2 := by
  cases v <;> cases e <;> norm_num [cB]

lemma cB_false (e : Bool) : cB false e = 1 / 2 := by
  cases e <;> simp [cB]

lemma tpB_eq_sum (σ : α → Bool) (v : Bool) (M : Matrix α α ℂ) :
    tpB σ v M = ∑ e : Bool, ((cB v e : ℝ) : ℂ) • gB σ e M := by
  ext a b
  rw [Fintype.sum_bool, Matrix.add_apply, Matrix.smul_apply, Matrix.smul_apply]
  simp only [gB, if_true, if_false, sgnM_conj_apply, tpB_apply, cB, smul_eq_mul]
  cases σ a <;> cases σ b <;> cases v <;> simp <;> ring

lemma norm_tpB_le (σ : α → Bool) (v : Bool) (M : Matrix α α ℂ) : ‖tpB σ v M‖ ≤ ‖M‖ := by
  rw [tpB_eq_sum, Fintype.sum_bool]
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul, norm_smul]
  simp only [gB, if_true, Bool.false_eq_true, ↓reduceIte]
  have h1 := norm_sgnM_conj_le σ M
  have hc : ∀ e, ‖((cB v e : ℝ) : ℂ)‖ = 1 / 2 := by
    intro e; rw [Complex.norm_real, Real.norm_eq_abs, abs_cB]
  rw [hc, hc]
  nlinarith [norm_nonneg M]

lemma norm_gB_le (σ : α → Bool) (e : Bool) (M : Matrix α α ℂ) : ‖gB σ e M‖ ≤ ‖M‖ := by
  unfold gB; split_ifs
  · exact norm_sgnM_conj_le σ M
  · exact le_rfl

/-- **The one-bit affine restriction** (the character average in the proof of Lemma 2.1). -/
theorem pinch {p : ℕ} (hp : 1 ≤ p) {Φ : (Fin p → Matrix α α ℂ) → Matrix α α ℂ} (hΦ : IsML p Φ)
    {K : ℝ} (hK : 0 ≤ K) (hb : ∀ B : Fin p → Matrix α α ℂ, ‖Φ B‖ ≤ K * ∏ j, ‖B j‖)
    (σ : α → Bool) (A : Fin p → Matrix α α ℂ) :
    ‖Φ (fun j => tpB σ true (A j)) + Φ (fun j => tpB σ false (A j))‖ ≤ K * ∏ j, ‖A j‖ := by
  have hexp : ∀ v, Φ (fun j => tpB σ v (A j)) =
      ∑ ε : Fin p → Bool, (((∏ j, cB v (ε j) : ℝ)) : ℂ) • Φ (fun j => gB σ (ε j) (A j)) := by
    intro v
    have e : (fun j => tpB σ v (A j)) = fun j => ∑ e : Bool, ((cB v e : ℝ) : ℂ) • gB σ e (A j) := by
      funext j; exact tpB_eq_sum σ v (A j)
    rw [e, hΦ Bool (fun _ e => ((cB v e : ℝ) : ℂ)) (fun j e => gB σ e (A j))]
    push_cast
    rfl
  rw [hexp true, hexp false, ← Finset.sum_add_distrib]
  set w : (Fin p → Bool) → ℝ := fun ε => (∏ j, cB true (ε j)) + ∏ j, cB false (ε j) with hw
  have hw0 : ∀ ε, 0 ≤ w ε := by
    intro ε
    have h1 : |∏ j, cB true (ε j)| = (1 / 2) ^ p := by
      rw [Finset.abs_prod]
      simp [abs_cB]
    have h2 : ∏ j, cB false (ε j) = (1 / 2) ^ p := by
      simp [cB_false]
    have := neg_abs_le (∏ j, cB true (ε j))
    simp only [hw]; rw [h2]; linarith
  have hsum : ∑ ε, w ε = 1 := by
    have hpi : ∀ v, ∑ ε : Fin p → Bool, ∏ j, cB v (ε j) = ∏ _j : Fin p, ∑ e : Bool, cB v e := by
      intro v
      rw [Finset.prod_univ_sum, Fintype.piFinset_univ]
    have h0 : ∑ e : Bool, cB true e = 0 := by rw [Fintype.sum_bool]; norm_num [cB]
    have h1 : ∑ e : Bool, cB false e = 1 := by rw [Fintype.sum_bool]; norm_num [cB]
    rw [show (∑ ε, w ε) = (∑ ε : Fin p → Bool, ∏ j, cB true (ε j)) +
        ∑ ε : Fin p → Bool, ∏ j, cB false (ε j) from Finset.sum_add_distrib, hpi, hpi, h0, h1]
    obtain ⟨q, rfl⟩ : ∃ q, p = q + 1 := ⟨p - 1, by omega⟩
    simp
  have e2 : ∀ ε : Fin p → Bool,
      (((∏ j, cB true (ε j) : ℝ)) : ℂ) • Φ (fun j => gB σ (ε j) (A j)) +
        (((∏ j, cB false (ε j) : ℝ)) : ℂ) • Φ (fun j => gB σ (ε j) (A j)) =
      ((w ε : ℝ) : ℂ) • Φ (fun j => gB σ (ε j) (A j)) := by
    intro ε; rw [← add_smul]; simp only [hw]; push_cast; rfl
  simp only [e2]
  calc ‖∑ ε, ((w ε : ℝ) : ℂ) • Φ (fun j => gB σ (ε j) (A j))‖
      ≤ ∑ ε, ‖((w ε : ℝ) : ℂ) • Φ (fun j => gB σ (ε j) (A j))‖ := norm_sum_le _ _
    _ ≤ ∑ ε, w ε * (K * ∏ j, ‖A j‖) := by
        refine Finset.sum_le_sum fun ε _ => ?_
        rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (hw0 ε)]
        refine mul_le_mul_of_nonneg_left ((hb _).trans ?_) (hw0 ε)
        exact mul_le_mul_of_nonneg_left (Finset.prod_le_prod (fun _ _ => norm_nonneg _)
          (fun j _ => norm_gB_le σ (ε j) (A j))) hK
    _ = K * ∏ j, ‖A j‖ := by rw [← Finset.sum_mul, hsum, one_mul]

end Graded.Sec2
