import GradedSynthesis.Sec5.Split

/-!
# Transport of errors: the expansion of the input error over all depths (Section 5.2)

For a node of height `k + 1` with children targets `T`, the input error `B̂ - B = ς [C_c - T_c]`
(`errK`) expands, by iterating the exact decomposition in Eq. (107)
`Δ_v = 𝒯_v((Δ_{il})) + Y_v`, into transported birth terms of all proper descendants:

`errK k T ω = ∑_{g ≤ k} ∑_{p ∈ Pos g k} p_g · L_p · Y_p · R_pᴴ`

(`errK_expand`), where `Y_p = birth (k - g) …` is the birth term of the node at position `p` (the
rounding error at a leaf), `p_g = sc g k` is the product of the weights `ς` along the path
(Eq. (143)), and `L_p`, `R_p` (`trL`, `trR`) are the products of coordinate embeddings and the
adjoint basis words of the intermediate nodes. Each `L_p` depends only on the pilot data strictly
above the position (the top part of the split).

Transport facts (all proved here, under unitarity of the basis words):
* `trL_isometry`: `L_pᴴ L_p = 1` (products of isometries);
* `sum_trL_mul_conj`: `∑_p L_p L_pᴴ = m₀ I` (`Sec5/Transport.lean`), likewise for `R`;
* `sum_sumSq_trL_trR`: `∑_p ‖L_pᴴ x‖² ‖R_pᴴ y‖² = ‖x‖² ‖y‖²` (the Frobenius isometry used for the
  leaf Hoeffding bound: a unit test has coefficient vector of norm one);
* `norm_sum_tr_le`: `‖∑_p L_p X_p R_pᴴ‖ ≤ m₀ max ‖X_p‖` (iterated block-row bound, Section 5.2).
-/

open Matrix
open scoped Matrix.Norms.L2Operator

namespace Graded.Sec5

variable {sh : Shape} (D : Data sh)

/-- The path scalar `p_g = ς(k+1) ς(k) ⋯ ς(k+1-g)`. -/
noncomputable def sc : ℕ → ℕ → ℝ
  | 0, k => D.ς (k + 1)
  | _ + 1, 0 => 1
  | g + 1, k + 1 => D.ς (k + 2) * sc g k

variable (sh) in
/-- The multiplicity `m₀ = R k ⋯ R (k-g)`: the number of positions per block row. -/
def m0 : ℕ → ℕ → ℕ
  | 0, k => sh.R k
  | _ + 1, 0 => 1
  | g + 1, k + 1 => sh.R (k + 1) * m0 g k

/-- The left transport `L_p` of a position. -/
noncomputable def trL : (g k : ℕ) → (Cell sh k → Mat sh k) → Top sh g k → Pos sh g k →
    Matrix (Ix sh (k + 1)) (Ix sh (bh g k)) ℂ
  | 0, _, _, _, c => emb c.1
  | _ + 1, 0, _, _, p => p.elim
  | g + 1, k + 1, T, τ, p =>
    emb p.1.1 * (D.V k (cand D k (T p.1) (τ p.1).1))ᴴ *
      trL g k (tgt D k (T p.1) (τ p.1).1) (τ p.1).2 p.2

/-- The right transport `R_p` of a position. -/
noncomputable def trR : (g k : ℕ) → (Cell sh k → Mat sh k) → Top sh g k → Pos sh g k →
    Matrix (Ix sh (k + 1)) (Ix sh (bh g k)) ℂ
  | 0, _, _, _, c => emb c.2
  | _ + 1, 0, _, _, p => p.elim
  | g + 1, k + 1, T, τ, p =>
    emb p.1.2 * (D.W k (cand D k (T p.1) (τ p.1).1))ᴴ *
      trR g k (tgt D k (T p.1) (τ p.1).1) (τ p.1).2 p.2

/-- The input error `ς [C_c - T_c]` of a node of height `k + 1` with children targets `T`. -/
noncomputable def errK (k : ℕ) (T : Cell sh k → Mat sh k) (ω : Cell sh k → Samp sh k) :
    Mat sh (k + 1) :=
  ((D.ς (k + 1) : ℝ) : ℂ) • asm (fun c => blk D k (T c) (ω c) - T c)

lemma inErr_eq_errK (k : ℕ) (A : Mat sh (k + 1)) (κ : PIx sh k)
    (ω : Cell sh k → Samp sh k) : inErr D k A κ ω = errK D k (tgt D k A κ) ω := rfl

/-- The transported birth term of a position. -/
noncomputable def term (g k : ℕ) (T : Cell sh k → Mat sh k) (ω : Cell sh k → Samp sh k)
    (p : Pos sh g k) : Mat sh (k + 1) :=
  ((sc D g k : ℝ) : ℂ) • (trL D g k T (topOf g k ω) p *
    birth D (bh g k) (inp D g k T (topOf g k ω) p) (botOf g k ω p) *
      (trR D g k T (topOf g k ω) p)ᴴ)

/-! ### The one-node decomposition -/

/-- Basis words are unitary at every height. -/
def Unitaries (D : Data sh) : Prop :=
  ∀ k (A : Mat sh (k + 1)), D.V k A ∈ Matrix.unitaryGroup (Ix sh (k + 1)) ℂ ∧
    D.W k A ∈ Matrix.unitaryGroup (Ix sh (k + 1)) ℂ

lemma unitary_conj_mul_self {n : Type*} [Fintype n] [DecidableEq n] {U : Matrix n n ℂ}
    (hU : U ∈ Matrix.unitaryGroup n ℂ) : Uᴴ * U = 1 := by
  rw [← Matrix.star_eq_conjTranspose]; exact (Matrix.mem_unitaryGroup_iff').1 hU

lemma unitary_mul_conj_self {n : Type*} [Fintype n] [DecidableEq n] {U : Matrix n n ℂ}
    (hU : U ∈ Matrix.unitaryGroup n ℂ) : U * Uᴴ = 1 := by
  rw [← Matrix.star_eq_conjTranspose]; exact (Matrix.mem_unitaryGroup_iff).1 hU

/-- `ς [T_c] = B`: the child targets reassemble the basis-changed candidate. -/
lemma smul_asm_tgt (k : ℕ) (hς : D.ς (k + 1) ≠ 0) (A : Mat sh (k + 1)) (κ : PIx sh k) :
    ((D.ς (k + 1) : ℝ) : ℂ) • asm (tgt D k A κ) = bmat D k A κ := by
  unfold tgt
  rw [asm_smul, asm_blkOf, smul_smul, ← Complex.ofReal_mul, mul_inv_cancel₀ hς,
    Complex.ofReal_one, one_smul]

/-- `Vᴴ B W = A'`. -/
lemma conj_bmat (hU : Unitaries D) (k : ℕ) (A : Mat sh (k + 1)) (κ : PIx sh k) :
    (D.V k (cand D k A κ))ᴴ * bmat D k A κ * D.W k (cand D k A κ) = cand D k A κ := by
  unfold bmat
  have h1 := unitary_conj_mul_self (hU k (cand D k A κ)).1
  have h2 := unitary_mul_conj_self (hU k (cand D k A κ)).2
  have h2' : (D.W k (cand D k A κ))ᴴ * D.W k (cand D k A κ) = 1 :=
    unitary_conj_mul_self (hU k (cand D k A κ)).2
  simp only [Matrix.mul_assoc]
  rw [← Matrix.mul_assoc (D.V k (cand D k A κ))ᴴ, h1, Matrix.one_mul, h2', Matrix.mul_one]

/-- `B̂ - B` is the input error. -/
lemma bhat_sub_bmat (k : ℕ) (hς : D.ς (k + 1) ≠ 0) (A : Mat sh (k + 1)) (κ : PIx sh k)
    (ω : Cell sh k → Samp sh k) :
    bhat D k (fun c => blk D k (tgt D k A κ c) (ω c)) - bmat D k A κ = inErr D k A κ ω := by
  rw [← smul_asm_tgt D k hς A κ]
  unfold inErr bhat
  rw [asm_sub, smul_sub]

/-- **The exact one-node decomposition** (Eq. (107)): `C_v - A_v = Y_v + Vᴴ (B̂ - B) W`. -/
lemma blk_sub_eq (hU : Unitaries D) (k : ℕ) (hς : D.ς (k + 1) ≠ 0) (A : Mat sh (k + 1))
    (κ : PIx sh k) (ω : Cell sh k → Samp sh k) :
    blk D (k + 1) A (κ, ω) - A = birth D (k + 1) A (κ, ω) +
      (D.V k (cand D k A κ))ᴴ * inErr D k A κ ω * D.W k (cand D k A κ) := by
  rw [← bhat_sub_bmat D k hς A κ ω]
  have hc := conj_bmat D hU k A κ
  simp only [blk_succ, nodeBlk, birth]
  set Vh := (D.V k (cand D k A κ))ᴴ
  set Wm := D.W k (cand D k A κ)
  set Bh := bhat D k (fun c => blk D k (tgt D k A κ c) (ω c))
  set Fb := D.F k Bh
  set Bm := bmat D k A κ
  have e : Vh * (Fb - Bh) * Wm + Vh * (Bh - Bm) * Wm = Vh * Fb * Wm - Vh * Bm * Wm := by
    simp only [Matrix.mul_sub, Matrix.sub_mul]; abel
  rw [add_assoc, e, hc]
  abel

/-- The input error at height `k + 2` in terms of the children's birth terms and input errors. -/
lemma errK_succ (hU : Unitaries D) (hς : ∀ k, D.ς (k + 1) ≠ 0) (k : ℕ)
    (T : Cell sh (k + 1) → Mat sh (k + 1)) (ω : Cell sh (k + 1) → Samp sh (k + 1)) :
    errK D (k + 1) T ω = ((D.ς (k + 2) : ℝ) : ℂ) • asm (fun c =>
      birth D (k + 1) (T c) (ω c) +
        (D.V k (cand D k (T c) (ω c).1))ᴴ * errK D k (tgt D k (T c) (ω c).1) (ω c).2 *
          D.W k (cand D k (T c) (ω c).1)) := by
  unfold errK
  congr 2
  funext c
  have := blk_sub_eq D hU k (hς k) (T c) (ω c).1 (ω c).2
  rw [Prod.mk.eta] at this
  rw [this, inErr_eq_errK]
  rfl

/-! ### The expansion -/

/-- **Expansion of the input error over all depths.** -/
theorem errK_expand (hU : Unitaries D) (hς : ∀ k, D.ς (k + 1) ≠ 0) :
    ∀ (k : ℕ) (T : Cell sh k → Mat sh k) (ω : Cell sh k → Samp sh k),
      errK D k T ω = ∑ g ∈ Finset.range (k + 1), ∑ p : Pos sh g k, term D g k T ω p
  | 0, T, ω => by
    rw [Finset.sum_range_one]
    unfold errK term
    rw [asm_eq_sum, Finset.smul_sum]
    rfl
  | k + 1, T, ω => by
    rw [errK_succ D hU hς k T ω, Finset.sum_range_succ', asm_add, smul_add]
    refine (add_comm _ _).trans ?_
    congr 1
    · -- deeper terms, from the children's expansions
      simp only [errK_expand hU hς k]
      rw [asm_eq_sum, Finset.smul_sum]
      simp only [Matrix.mul_sum, Matrix.sum_mul, Finset.smul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun g _ => ?_
      change _ = ∑ q : Cell sh (k + 1) × Pos sh g k, term D (g + 1) (k + 1) T ω q
      conv_rhs => rw [Fintype.sum_prod_type]
      refine Finset.sum_congr rfl (fun (c : Cell sh (k + 1)) _ =>
        Finset.sum_congr rfl (fun (p : Pos sh g k) _ => ?_))
      simp only [term, sc, trL, trR, topOf, inp, botOf, bh, Matrix.conjTranspose_mul,
        Matrix.conjTranspose_conjTranspose, Matrix.mul_smul, Matrix.smul_mul, Complex.ofReal_mul,
        mul_smul]
      congr 2
      simp only [Matrix.mul_assoc]
    · -- the gap-0 term
      rw [asm_eq_sum, Finset.smul_sum]
      rfl

/-! ### Transport facts -/

variable {D}

lemma iso_step {m n l : Type*} [Fintype m] [Fintype n] [Fintype l] [DecidableEq m]
    [DecidableEq n] [DecidableEq l] (E : Matrix l m ℂ) (V : Matrix m m ℂ) (L : Matrix m n ℂ)
    (hE : Eᴴ * E = 1) (hV : V * Vᴴ = 1) (hL : Lᴴ * L = 1) : (E * Vᴴ * L)ᴴ * (E * Vᴴ * L) = 1 := by
  rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
  calc Lᴴ * (V * Eᴴ) * (E * Vᴴ * L) = Lᴴ * (V * (Eᴴ * E) * Vᴴ) * L := by
        simp only [Matrix.mul_assoc]
    _ = 1 := by rw [hE, Matrix.mul_one, hV, Matrix.mul_one, hL]

lemma trL_isometry (hU : Unitaries D) : ∀ (g k : ℕ) (T : Cell sh k → Mat sh k) (τ : Top sh g k)
    (p : Pos sh g k), (trL D g k T τ p)ᴴ * trL D g k T τ p = 1
  | 0, _, _, _, c => emb_isometry c.1
  | _ + 1, 0, _, _, p => p.elim
  | g + 1, k + 1, T, τ, p =>
    iso_step _ _ _ (emb_isometry _) (unitary_mul_conj_self (hU k _).1)
      (trL_isometry hU g k _ _ _)

lemma trR_isometry (hU : Unitaries D) : ∀ (g k : ℕ) (T : Cell sh k → Mat sh k) (τ : Top sh g k)
    (p : Pos sh g k), (trR D g k T τ p)ᴴ * trR D g k T τ p = 1
  | 0, _, _, _, c => emb_isometry c.2
  | _ + 1, 0, _, _, p => p.elim
  | g + 1, k + 1, T, τ, p =>
    iso_step _ _ _ (emb_isometry _) (unitary_mul_conj_self (hU k _).2)
      (trR_isometry hU g k _ _ _)

end Graded.Sec5
