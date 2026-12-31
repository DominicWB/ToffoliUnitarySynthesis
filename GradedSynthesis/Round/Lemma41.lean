import GradedSynthesis.Round.Exists
import GradedSynthesis.Endpoint.Statements

/-!
# From Lemma 5.2 to a supply of passing bases

`supply_of_balancing` uses `BalancingStatement`, proved by `Round.balancingStatement` in
`Walsh/Lemma41.lean`. The stronger layout and grid clauses are separate. The result gives `BasesSupply l` for every
`l ≥ 4095`. At a node of height `h + 1` (depth `j = k - h`) the qubit cells of Lemma 5.2 on
`u = u_j` block bits and `β = log z_{j+1}` child bits are identified with the cells of the data
index (`blkOf_reindex`); both tests are invariant under this relabelling, and positive
probability gives a passing pair (`FinLaw.exists_good`).

`exists_accepted_of_balancing`: hence, **conditional on Lemma 5.2, for `l ≥ 4095` every target with `‖A‖ ≤ c`
has a tree and a leaf draw whose actual program has clean block within `c/4`**.
-/

open Matrix
open scoped Matrix.Norms.L2Operator

set_option synthInstance.maxSize 2048

namespace Graded

namespace Round

open Prog Logical Sec5 Depth

/-! ### Relabelling -/

lemma reindexB_eq_conj {α β : Type*} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
    (e : α ≃ β) (A : Matrix α α ℂ) :
    Matrix.reindex e e A = (bemb e.symm)ᴴ * A * bemb e.symm := by
  ext i j
  rw [mul_bemb_apply, Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.mul_apply,
    Finset.sum_eq_single (e.symm i)]
  · simp [Matrix.conjTranspose_apply, bemb_apply]
  · intro a _ ha
    simp [Matrix.conjTranspose_apply, bemb_apply, ha]
  · simp

lemma normB_reindex_le {α β : Type*} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
    (e : α ≃ β) (A : Matrix α α ℂ) : ‖Matrix.reindex e e A‖ ≤ ‖A‖ := by
  rw [reindexB_eq_conj]
  have h1 : ‖(bemb e.symm : Matrix α β ℂ)‖ ≤ 1 :=
    Sec5.norm_le_one_of_isometry (conjTranspose_bemb_mul_bemb e.symm.injective)
  have h2 : ‖(bemb e.symm : Matrix α β ℂ)ᴴ‖ ≤ 1 := by
    rw [Matrix.l2_opNorm_conjTranspose]; exact h1
  calc ‖(bemb e.symm : Matrix α β ℂ)ᴴ * A * bemb e.symm‖
      ≤ ‖(bemb e.symm : Matrix α β ℂ)ᴴ‖ * ‖A‖ * ‖(bemb e.symm : Matrix α β ℂ)‖ :=
        (Matrix.l2_opNorm_mul _ _).trans
          (mul_le_mul_of_nonneg_right (Matrix.l2_opNorm_mul _ _) (norm_nonneg _))
    _ ≤ 1 * ‖A‖ * 1 := by gcongr
    _ = ‖A‖ := by ring

lemma normB_reindex {α β : Type*} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
    (e : α ≃ β) (A : Matrix α α ℂ) : ‖Matrix.reindex e e A‖ = ‖A‖ := by
  refine le_antisymm (normB_reindex_le e A) ?_
  have h := normB_reindex_le e.symm (Matrix.reindex e e A)
  have e1 : Matrix.reindex e.symm e.symm (Matrix.reindex e e A) = A := by
    ext i j; simp [Matrix.reindex_apply]
  rwa [e1] at h

lemma fnorm_reindex {α β : Type*} [Fintype α] [Fintype β] (e : α ≃ β) (A : Matrix α α ℂ) :
    fnorm (Matrix.reindex e e A) = fnorm A := by
  unfold fnorm
  congr 1
  simp only [Matrix.reindex_apply, Matrix.submatrix_apply]
  rw [e.symm.sum_comp (fun i => ∑ j : β, ‖A i (e.symm j)‖ ^ 2)]
  exact Finset.sum_congr rfl fun i _ => e.symm.sum_comp (fun j => ‖A i j‖ ^ 2)

lemma reindex_unitary {α β : Type*} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
    (e : α ≃ β) {U : Matrix α α ℂ} (hU : U ∈ unitaryGroup α ℂ) :
    Matrix.reindex e e U ∈ unitaryGroup β ℂ := by
  rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose, conjTranspose_reindex]
  have h := (Matrix.mem_unitaryGroup_iff).1 hU
  rw [Matrix.star_eq_conjTranspose] at h
  rw [← Matrix.coe_reindexRingEquiv ℂ e, ← map_mul, h, map_one]

/-! ### The cells of a node on qubits -/

section Cells

variable {l : ℕ}

/-- Block bits `u` of the split at height `h + 1`. -/
abbrev uB (l h : ℕ) : ℕ := uu l (kk l - h)

/-- Child bits `β` at height `h + 1`. -/
abbrev bB (l h : ℕ) : ℕ := zexp l (kk l + 1 - h)

lemma card_Ix_bits (hl : 4095 ≤ l) {h : ℕ} (hh : h ≤ kk l + 1) :
    Fintype.card (Ix (shp l) h) = Fintype.card (Bits (Fin (bB l h))) := by
  rw [card_Ix, dim_shp hl h hh, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]

/-- The child index on qubits (any fixed bijection). -/
noncomputable def phiB (hl : 4095 ≤ l) {h : ℕ} (hh : h ≤ kk l + 1) :
    Ix (shp l) h ≃ Bits (Fin (bB l h)) :=
  Fintype.equivOfCardEq (card_Ix_bits hl hh)

/-- The node index on qubits: block bits, then child bits. -/
noncomputable def phiN (hl : 4095 ≤ l) {h : ℕ} (hh : h ≤ kk l + 1) :
    Ix (shp l) (h + 1) ≃ Bits (Fin (uB l h) ⊕ Fin (bB l h)) :=
  (Equiv.prodCongr (addrEqv (uB l h)).symm (phiB hl hh)).trans
    (Equiv.sumArrowEquivProdArrow _ _ _).symm

lemma phiN_apply (hl : 4095 ≤ l) {h : ℕ} (hh : h ≤ kk l + 1) (i : Fin ((shp l).R h))
    (x : Ix (shp l) h) :
    phiN hl hh (i, x) = Sum.elim ((addrEqv (uB l h)).symm i) (phiB hl hh x) := rfl

/-- **The cells of the data index are the qubit cells of Lemma 5.2.** -/
lemma blkOf_reindex (hl : 4095 ≤ l) {h : ℕ} (hh : h ≤ kk l + 1)
    (M : Op (Fin (uB l h) ⊕ Fin (bB l h))) (c : Cell (shp l) h) :
    blkOf (Matrix.reindex (phiN hl hh).symm (phiN hl hh).symm M) c =
      Matrix.reindex (phiB hl hh).symm (phiB hl hh).symm
        (cell M ((addrEqv (uB l h)).symm c.1) ((addrEqv (uB l h)).symm c.2)) := by
  ext x y
  simp only [blkOf_apply, Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_symm, cell,
    Matrix.of_apply]
  rfl

end Cells

/-- **Lemma 5.2 gives a supply of passing bases.** -/
theorem supply_of_balancing (hB : BalancingStatement) {l : ℕ} (hl : 4095 ≤ l) :
    BasesSupply l := by
  obtain ⟨C, K, -, hBal⟩ := hB
  intro h hh A
  have hh' : h ≤ kk l + 1 := by omega
  set u := uB l h
  set β := bB l h
  -- the conditions of Lemma 5.2
  have hβ : (l + 1) ^ 5 ≤ 2 ^ β := by
    refine (pow_five_le l).trans (Nat.pow_le_pow_right (by norm_num) ?_)
    have := bexp_lt hl
    show bexp l ≤ zexp l (kk l + 1 - h)
    unfold zexp
    split_ifs with hj
    · have h2 : pre l (kk l + 1 - h) ≤ LL l := by rw [← pre_kk hl]; exact pre_mono l hj
      omega
    · exact le_rfl
  have hsum : u + β = zexp l (kk l - h) := by
    have e : kk l + 1 - h = kk l - h + 1 := by omega
    show uu l (kk l - h) + zexp l (kk l + 1 - h) = _
    rw [e, zexp_succ hl (show kk l - h ≤ kk l by omega)]
  have hlo : l ≤ 2 * (u + β) := by
    rw [hsum]; have := zexp_lower hl (show kk l - h ≤ kk l by omega); omega
  have hhi : u + β ≤ l := by rw [hsum]; exact zexp_le l _ hl
  obtain ⟨r, t, V, -, -, hVu, -, hP⟩ := hBal l u β hl hβ hlo hhi
  set A' := Matrix.reindex (phiN hl hh') (phiN hl hh') A
  have hP' := hP A'
  have hlt : ((bitsLaw r).prod (bitsLaw r)).P {ω | ∀ i h : Bits (Fin u),
      ‖cell (V ω.1 * A' * (V ω.2)ᴴ) i h‖ ≤ 16 / Real.sqrt (2 ^ u) * ‖A'‖ ∧
      tauNorm (cell (V ω.1 * A' * (V ω.2)ᴴ) i h) ≤
        (1 + 1 / ((l : ℝ) + 1)) / Real.sqrt (2 ^ u) * tauNorm A'}ᶜ < 1 := by
    have hc := P_add_compl ((bitsLaw r).prod (bitsLaw r)) {ω | ∀ i h : Bits (Fin u),
      ‖cell (V ω.1 * A' * (V ω.2)ᴴ) i h‖ ≤ 16 / Real.sqrt (2 ^ u) * ‖A'‖ ∧
      tauNorm (cell (V ω.1 * A' * (V ω.2)ᴴ) i h) ≤
        (1 + 1 / ((l : ℝ) + 1)) / Real.sqrt (2 ^ u) * tauNorm A'}
    linarith
  obtain ⟨ω, -, hω⟩ := FinLaw.exists_good _ _ hlt
  simp only [Set.mem_compl_iff, not_not, Set.mem_setOf_eq] at hω
  set e := (phiN hl hh').symm
  refine ⟨Matrix.reindex e e (V ω.1), Matrix.reindex e e (V ω.2),
    reindex_unitary e (hVu ω.1).1, reindex_unitary e (hVu ω.2).1, ?_, ?_⟩
  · have hA : Matrix.reindex e e A' = A := by
      ext i j; simp [A', e, Matrix.reindex_apply]
    have hprod : Matrix.reindex e e (V ω.1) * A * (Matrix.reindex e e (V ω.2))ᴴ =
        Matrix.reindex e e (V ω.1 * A' * (V ω.2)ᴴ) := by
      rw [← hA, conjTranspose_reindex, ← Matrix.coe_reindexRingEquiv ℂ e, ← map_mul, ← map_mul]
    have hRu : ((shp l).R h : ℝ) = 2 ^ u := by simp [shp, u]
    intro c
    rw [hprod, blkOf_reindex hl hh', normB_reindex, hRu]
    have := (hω ((addrEqv u).symm c.1) ((addrEqv u).symm c.2)).1
    have hA' : ‖A'‖ = ‖A‖ := normB_reindex _ _
    rw [hA'] at this
    exact this
  · have hA : Matrix.reindex e e A' = A := by
      ext i j; simp [A', e, Matrix.reindex_apply]
    have hprod : Matrix.reindex e e (V ω.1) * A * (Matrix.reindex e e (V ω.2))ᴴ =
        Matrix.reindex e e (V ω.1 * A' * (V ω.2)ᴴ) := by
      rw [← hA, conjTranspose_reindex, ← Matrix.coe_reindexRingEquiv ℂ e, ← map_mul, ← map_mul]
    have hRu : ((shp l).R h : ℝ) = 2 ^ u := by simp [shp, u]
    have hdh : ((shp l).dim h : ℝ) = (Fintype.card (Bits (Fin β)) : ℝ) := by
      rw [← card_Ix_bits hl hh', card_Ix]
    have hdh1 : ((shp l).dim (h + 1) : ℝ) = (Fintype.card (Bits (Fin u ⊕ Fin β)) : ℝ) := by
      have := card_Ix (shp l) (h + 1)
      rw [← this]
      exact_mod_cast Fintype.card_congr (phiN hl hh')
    intro c
    rw [hprod, blkOf_reindex hl hh', hRu]
    have := (hω ((addrEqv u).symm c.1) ((addrEqv u).symm c.2)).2
    unfold tauNorm at this
    unfold tau
    rw [fnorm_reindex, hdh, hdh1, show fnorm A = fnorm A' from (fnorm_reindex _ _).symm]
    push_cast
    exact this

/-- **Conditional on Lemma 5.2, for `l ≥ 4095` every target with `‖A‖ ≤ c` has an accepted program**: some
tree of unitary bases and some leaf draw give an actual program whose clean block is within
`c/4` of `A`. -/
theorem exists_accepted_of_balancing (hB : BalancingStatement) {l : ℕ} (hl : 4095 ≤ l)
    (A : Mat (shp l) (kk l + 1)) (hA : ‖A‖ ≤ 2⁻¹ ^ 10) :
    ∃ (B : Bases (shp l) (cbS l) (kk l + 1)) (ω : Om (shp l) (kk l + 1)),
      Uni (kk l + 1) B ∧
      ‖progBlock hl (gridExp l) ((1 / 2 : ℝ) ^ gridExp l) B A ω - A‖ ≤ 2⁻¹ ^ 10 / 4 :=
  exists_accepted hl (supply_of_balancing hB hl) A hA

end Round

end Graded
