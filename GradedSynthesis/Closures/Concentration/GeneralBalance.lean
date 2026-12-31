import GradedSynthesis.Closures.Concentration.BasisBalance
import GradedSynthesis.Closures.Concentration.GeneralSigns

/-!
# Lemma 5.2 for arbitrary `2t`-wise independent signs

Lemma 5.2 bounds the norms of all the blocks of `Q_L A Q_R†` for two independent changes of basis
`Q_L` and `Q_R` of the form of Eq. (A4). `BasisBalance.cells_prob` proves it for the signs that
Lemma A.1 constructs from a seed. Here the signs are arbitrary random variables on an arbitrary
probability space: in each of the two families the layers are independent and the signs of every
layer are `2t`-wise independent, with `t = 2 n_d` (`SignLayers`), and the two families are
independent of each other. Only the norm bounds and their probability are proved here; the circuit
and the length of the seed in Lemma 5.2 concern the signs of Lemma A.1.

The proof is the one of `BasisBalance`, with `projected_norms` (Lemma A.3 for arbitrary signs) in
place of `BasisProjection.basis_projections`. The tests of `Q_L` depend on `Q_R`; since the signs
take finitely many values, their failure probability is the average over the values of the signs of
`Q_R` (`prob_le_of_indepFun`).

* `changeOfBasisWires`: the matrix `Q` of Eq. (A4) on the wires `Fin u ⊕ Fin β`.
* `blocks_of_general_signs`: both norm bounds for all blocks of coordinates.
* `norms_of_blocks`: **the norm bounds of Lemma 5.2**, with probability at least `11/16`;
  `norms_of_blocks_half` states them with the probability `1/2` of Lemma 5.2.
* `norms_of_blocks_seed`: the signs of Lemma A.1 satisfy the hypotheses, so the general theorem
  gives back the statement of `BasisBalance.cells_prob`.
-/

open Matrix MeasureTheory ProbabilityTheory
open scoped Matrix.Norms.L2Operator

namespace Graded.Paper.GeneralSigns

open Walsh BasisProjection BasisBalance

/-- **The change of basis of Eq. (A4) on the wires `Fin u ⊕ Fin β`**: the matrix `changeOfBasis` on
`u + β` qubits, with its rows and columns relabelled by `Walsh.wireBits`. -/
noncomputable def changeOfBasisWires {Ω : Type*} (u β t : ℕ)
    (s : Fin (8 * t + 1) → Ω → Bits (Fin (u + β)) → Bool) (ω : Ω) : Op (Fin u ⊕ Fin β) :=
  Matrix.reindex (wireBits u β).symm (wireBits u β).symm (changeOfBasis (u + β) t s ω)

/-! ### Failure probabilities -/

section Prob

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

/-- **Conditioning on an independent variable with finitely many values.** If `X` and `Y` are
independent and `R (X, y)` has probability at most `p` for every fixed value `y`, then `R (X, Y)`
has probability at most `p`. -/
lemma prob_le_of_indepFun {E F : Type*} [MeasurableSpace E] [DiscreteMeasurableSpace E]
    [MeasurableSpace F] [DiscreteMeasurableSpace F] [Finite F] {X : Ω → E} {Y : Ω → F}
    (hY : Measurable Y) (h : IndepFun X Y P) (R : E → F → Prop) {p : ℝ}
    (hR : ∀ y, P.real {ω | R (X ω) y} ≤ p) : P.real {ω | R (X ω) (Y ω)} ≤ p := by
  classical
  cases nonempty_fintype F
  have hsub : {ω | R (X ω) (Y ω)} ⊆ ⋃ y, X ⁻¹' {x | R x y} ∩ Y ⁻¹' {y} := fun ω hω =>
    Set.mem_iUnion.2 ⟨Y ω, hω, rfl⟩
  have hsum : ∑ y, P.real (Y ⁻¹' {y}) = 1 := by
    rw [sum_measureReal_preimage_singleton _ fun y _ => hY (MeasurableSet.of_discrete)]
    simp
  calc P.real {ω | R (X ω) (Y ω)} ≤ ∑ y, P.real (X ⁻¹' {x | R x y} ∩ Y ⁻¹' {y}) :=
        (measureReal_mono hsub).trans (measureReal_iUnion_fintype_le _)
    _ ≤ ∑ y, p * P.real (Y ⁻¹' {y}) := Finset.sum_le_sum fun y _ => by
        rw [measureReal_def, h.measure_inter_preimage_eq_mul _ _ (MeasurableSet.of_discrete)
          (MeasurableSet.of_discrete), ENNReal.toReal_mul]
        exact mul_le_mul_of_nonneg_right (hR y) measureReal_nonneg
    _ = p := by rw [← Finset.mul_sum, hsum, mul_one]

omit [IsProbabilityMeasure P] in
/-- The union bound for a finite family of tests that each fail with probability at most `p`. -/
lemma prob_not_forall_le [IsFiniteMeasure P] {ι : Type*} [Fintype ι] {R : ι → Ω → Prop} {p : ℝ}
    (h : ∀ x, P.real {ω | ¬ R x ω} ≤ p) :
    P.real {ω | ¬ ∀ x, R x ω} ≤ Fintype.card ι * p := by
  have hsub : {ω | ¬ ∀ x, R x ω} ⊆ ⋃ x, {ω | ¬ R x ω} := fun ω hω => by
    simpa only [Set.mem_setOf_eq, not_forall, Set.mem_iUnion] using hω
  refine (measureReal_mono hsub).trans ((measureReal_iUnion_fintype_le _).trans ?_)
  refine (Finset.sum_le_sum fun x _ => h x).trans (le_of_eq ?_)
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]

/-- If every outcome outside three events lies in `G`, then `G` has probability at least one minus
the sum of the probabilities of the three events. -/
lemma prob_ge_of_cover {G B₁ B₂ B₃ : Set Ω} (h : ∀ ω, ω ∉ B₁ → ω ∉ B₂ → ω ∉ B₃ → ω ∈ G) :
    1 - (P.real B₁ + P.real B₂ + P.real B₃) ≤ P.real G := by
  have hcover : (Set.univ : Set Ω) ⊆ B₁ ∪ B₂ ∪ B₃ ∪ G := fun ω _ => by
    by_contra hω
    simp only [Set.mem_union, not_or] at hω
    exact hω.2 (h ω hω.1.1.1 hω.1.1.2 hω.1.2)
  have h0 := measureReal_mono (μ := P) hcover
  rw [probReal_univ] at h0
  have h1 := measureReal_union_le (μ := P) (B₁ ∪ B₂ ∪ B₃) G
  have h2 := measureReal_union_le (μ := P) (B₁ ∪ B₂) B₃
  have h3 := measureReal_union_le (μ := P) B₁ B₂
  linarith

variable {l u β : ℕ}

/-- The vector test for a real vector of any length fails with probability at most `1/(16 d²)`:
normalise a nonzero vector and use Lemma A.3. -/
theorem prob_not_vecTest (hl : 4095 ≤ l) (hb : (l + 1) ^ 5 ≤ 2 ^ β) (hlo : l ≤ 2 * (u + β))
    (hhi : u + β ≤ l) {s : Fin (8 * (2 * (l + 1)) + 1) → Ω → Bits (Fin (u + β)) → Bool}
    (hs : SignLayers P (2 * (2 * (l + 1))) s) {S : Finset (Bits (Fin (u + β)))}
    (hS : S.card = 2 ^ β) (r : Bits (Fin (u + β)) → ℝ) :
    P.real {ω | ¬ VecTest S (changeOfBasisReal (u + β) (2 * (l + 1)) s ω) (vecScale l u β) r} ≤
      1 / (16 * (2 ^ l) ^ 2) := by
  set N : ℝ := ∑ k, r k ^ 2 with hN
  have hN0 : 0 ≤ N := Finset.sum_nonneg fun _ _ => sq_nonneg _
  rcases hN0.eq_or_lt with h0 | hpos
  · have hr : r = 0 := by
      funext k
      have := (Finset.sum_eq_zero_iff_of_nonneg fun k _ => sq_nonneg (r k)).1
        (hN.symm.trans h0.symm) k (Finset.mem_univ k)
      exact pow_eq_zero_iff (two_ne_zero) |>.1 this
    have hempty : {ω | ¬ VecTest S (changeOfBasisReal (u + β) (2 * (l + 1)) s ω)
        (vecScale l u β) r} = ∅ := by
      ext ω
      simp [hr, VecTest]
    rw [hempty, measureReal_empty]
    positivity
  · have hsq : (Real.sqrt N)⁻¹ ^ 2 = N⁻¹ := by rw [inv_pow, Real.sq_sqrt hN0]
    have hx : ∑ k, ((Real.sqrt N)⁻¹ • r) k ^ 2 = 1 := by
      simp only [Pi.smul_apply, smul_eq_mul, mul_pow, ← Finset.mul_sum, hsq]
      exact inv_mul_cancel₀ hpos.ne'
    refine (measureReal_mono fun ω hω => ?_).trans
      ((projected_norms hl hb hlo hhi hs S hS).1 _ hx)
    simp only [Set.mem_setOf_eq, VecTest, not_le] at hω ⊢
    have e : ∑ i, ((coordProj S * changeOfBasisReal (u + β) (2 * (l + 1)) s ω) *ᵥ
        ((Real.sqrt N)⁻¹ • r)) i ^ 2 =
        N⁻¹ * ∑ i, ((coordProj S * changeOfBasisReal (u + β) (2 * (l + 1)) s ω) *ᵥ r) i ^ 2 := by
      simp only [Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul, mul_pow, ← Finset.mul_sum, hsq]
    rw [e, ← div_eq_inv_mul, lt_div_iff₀ hpos]
    exact hω

/-- **Both norm bounds for all blocks of coordinates, for arbitrary signs**: let `S_j`,
`j < D = 2^u`, be blocks of `m = 2^β` coordinates and let `A` be any complex matrix. With
probability at least `11/16` over two independent changes of basis, every block
`Π_i Q_L A Q_R† Π_j` satisfies `‖·‖ ≤ 16 √μ ‖A‖` and `‖·‖_F² ≤ ((1 + 1/n_d) μ)² ‖A‖_F²`, where
`μ = m/z = 1/D`. -/
theorem blocks_of_general_signs (hl : 4095 ≤ l) (hb : (l + 1) ^ 5 ≤ 2 ^ β)
    (hlo : l ≤ 2 * (u + β)) (hhi : u + β ≤ l)
    {sL sR : Fin (8 * (2 * (l + 1)) + 1) → Ω → Bits (Fin (u + β)) → Bool}
    (hL : SignLayers P (2 * (2 * (l + 1))) sL) (hR : SignLayers P (2 * (2 * (l + 1))) sR)
    (hLR : IndepFun (fun ω i => sL i ω) (fun ω i => sR i ω) P)
    (S : Fin (2 ^ u) → Finset (Bits (Fin (u + β)))) (hS : ∀ j, (S j).card = 2 ^ β)
    (A : Op (Fin (u + β))) :
    11 / 16 ≤ P.real {ω | ∀ i j,
      ‖Sec3.dproj (S i) * (changeOfBasis (u + β) (2 * (l + 1)) sL ω * A *
          (changeOfBasis (u + β) (2 * (l + 1)) sR ω)ᴴ) * Sec3.dproj (S j)‖ ≤
        16 * Real.sqrt (2 ^ β / 2 ^ (u + β)) * ‖A‖ ∧
      fnorm (Sec3.dproj (S i) * (changeOfBasis (u + β) (2 * (l + 1)) sL ω * A *
          (changeOfBasis (u + β) (2 * (l + 1)) sR ω)ᴴ) * Sec3.dproj (S j)) ^ 2 ≤
        vecScale l u β ^ 2 * fnorm A ^ 2} := by
  -- the real change of basis as a function of the values of all its signs
  let Q : (Fin (8 * (2 * (l + 1)) + 1) → Bits (Fin (u + β)) → Bool) →
      Matrix (Bits (Fin (u + β))) (Bits (Fin (u + β))) ℝ := fun σ =>
    (alternatingWHT (u + β) (8 * (2 * (l + 1))) σ).map Complex.re
  set a : ℝ := vecScale l u β with ha
  set p : ℝ := 1 / (16 * (2 ^ l) ^ 2) with hp
  have ha0 : 0 ≤ a := by rw [ha]; positivity
  -- the tests of the rows for `Q_R`, and of the columns and the spans for `Q_L`
  let TR := fun σR => ∀ x : Fin (2 ^ u) × Bits (Fin (u + β)) × Bool,
    VecTest (S x.1) (Q σR) a (part x.2.2 fun k => Aᴴ k x.2.1)
  let TL := fun σL σR => ∀ x : Fin (2 ^ u) × Bits (Fin (u + β)) × Bool,
    VecTest (S x.1) (Q σL) a (part x.2.2 fun k => (A * (toC (Q σR))ᴴ) k x.2.1)
  let TO := fun σL σR => ∀ x : Fin (2 ^ u) × Fin (2 ^ u),
    ‖coordProj (S x.1) * Q σL * colProj A (Q σR) (S x.2)‖ ≤
      16 * Real.sqrt (2 ^ β / 2 ^ (u + β))
  -- `2 z D / (16 d²) ≤ 1/8`
  have hcount : (Fintype.card (Fin (2 ^ u) × Bits (Fin (u + β)) × Bool) : ℝ) * p ≤ 1 / 8 := by
    have hz : (Fintype.card (Fin (2 ^ u) × Bits (Fin (u + β)) × Bool) : ℝ) =
        2 * (2 ^ u * 2 ^ (u + β)) := by
      simp only [Fintype.card_prod, Fintype.card_fin, Fintype.card_fun, Fintype.card_bool]
      push_cast; ring
    rw [hz, hp, mul_one_div, div_le_div_iff₀ (by positivity) (by norm_num)]
    have h1 : (2 : ℝ) ^ u * 2 ^ (u + β) ≤ (2 ^ l) ^ 2 := by
      rw [← pow_add, ← pow_mul]
      exact pow_le_pow_right₀ (by norm_num) (by omega)
    linarith
  have h1 : P.real {ω | ¬ TR fun i => sR i ω} ≤ 1 / 8 :=
    (prob_not_forall_le (R := fun (x : Fin (2 ^ u) × Bits (Fin (u + β)) × Bool) ω =>
      VecTest (S x.1) (Q fun i => sR i ω) a (part x.2.2 fun k => Aᴴ k x.2.1))
      fun x => prob_not_vecTest hl hb hlo hhi hR (hS x.1)
      (part x.2.2 fun k => Aᴴ k x.2.1)).trans hcount
  have h2 : ∀ σR, P.real {ω | ¬ TL (fun i => sL i ω) σR} ≤ 1 / 8 := fun σR =>
    (prob_not_forall_le (R := fun (x : Fin (2 ^ u) × Bits (Fin (u + β)) × Bool) ω =>
      VecTest (S x.1) (Q fun i => sL i ω) a (part x.2.2 fun k => (A * (toC (Q σR))ᴴ) k x.2.1))
      fun x => prob_not_vecTest hl hb hlo hhi hL (hS x.1)
      (part x.2.2 fun k => (A * (toC (Q σR))ᴴ) k x.2.1)).trans hcount
  have h3 : ∀ σR, P.real {ω | ¬ TO (fun i => sL i ω) σR} ≤ 1 / 16 := fun σR => by
    refine le_trans (prob_not_forall_le (p := 1 / (16 * (2 ^ u) ^ 2))
      (R := fun (x : Fin (2 ^ u) × Fin (2 ^ u)) ω =>
        ‖coordProj (S x.1) * (Q fun i => sL i ω) * colProj A (Q σR) (S x.2)‖ ≤
          16 * Real.sqrt (2 ^ β / 2 ^ (u + β))) fun x => ?_) (le_of_eq ?_)
    · simp only [not_le]
      exact (projected_norms hl hb hlo hhi hL (S x.1) (hS x.1)).2
        (colProj A (Q σR) (S x.2)) (spanProj_transpose _) (spanProj_mul_self _)
        (by rw [← hS x.2]; exact rank_colProj_le _ _ _)
    · rw [Fintype.card_prod, Fintype.card_fin]
      push_cast
      field_simp
  -- the bounds for `Q_L` hold conditionally on every choice of `Q_R`
  have hmR : Measurable fun ω i => sR i ω := measurable_pi_lambda _ hR.measurable
  have h2' := prob_le_of_indepFun hmR hLR (fun σL σR => ¬ TL σL σR) h2
  have h3' := prob_le_of_indepFun hmR hLR (fun σL σR => ¬ TO σL σR) h3
  refine le_trans ?_ (prob_ge_of_cover (P := P) (B₁ := {ω | ¬ TR fun i => sR i ω})
    (B₂ := {ω | ¬ TL (fun i => sL i ω) fun i => sR i ω})
    (B₃ := {ω | ¬ TO (fun i => sL i ω) fun i => sR i ω}) fun ω t1 t2 t3 i j => ?_)
  · linarith
  · replace t1 : TR fun i => sR i ω := not_not.1 t1
    replace t2 : TL (fun i => sL i ω) fun i => sR i ω := not_not.1 t2
    replace t3 : TO (fun i => sL i ω) fun i => sR i ω := not_not.1 t3
    have e1 : toC (Q fun i => sL i ω) = changeOfBasis (u + β) (2 * (l + 1)) sL ω :=
      toC_changeOfBasisReal _ _ _ _
    have e2 : toC (Q fun i => sR i ω) = changeOfBasis (u + β) (2 * (l + 1)) sR ω :=
      toC_changeOfBasisReal _ _ _ _
    have hn : ‖Q fun i => sR i ω‖ ≤ 1 := by
      rw [← norm_toC, e2]
      exact opNorm_le_one_of_unitary (alternatingWHT_mem_unitary _ _ _)
    have k1 : ∀ c b, VecTest (S j) (Q fun i => sR i ω) a (part b fun k => Aᴴ k c) :=
      fun c b => t1 (j, c, b)
    have k2 : ∀ c b, VecTest (S i) (Q fun i => sL i ω) a
        (part b fun k => (A * (toC (Q fun i => sR i ω))ᴴ) k c) := fun c b => t2 (i, c, b)
    have k3 : ‖coordProj (S i) * (Q fun i => sL i ω) * colProj A (Q fun i => sR i ω) (S j)‖ ≤
        16 * Real.sqrt (2 ^ β / 2 ^ (u + β)) := t3 (i, j)
    have h := block_bounds hn ha0 k1 k2 k3
    rw [e1, e2] at h
    exact h

end Prob

/-! ### The blocks of Lemma 5.2 -/

/-- The `2^β` coordinates of `u + β` qubits at which the first `u` qubits hold the `j`th bit string
in the enumeration `Walsh.eBlk u`. -/
noncomputable def coordBlock (u β : ℕ) (j : Fin (2 ^ u)) : Finset (Bits (Fin (u + β))) :=
  (Sec3.bset (Y := Bits (Fin β)) j).map (rhoUB u β).symm.toEmbedding

lemma card_coordBlock (u β : ℕ) (j : Fin (2 ^ u)) : (coordBlock u β j).card = 2 ^ β := by
  rw [coordBlock, Finset.card_map, Sec3.card_bset]
  simp

/-- **From blocks of coordinates to the blocks of Lemma 5.2.** Let `V`, `W` be matrices on `u + β`
qubits, and read `A` as a matrix on these qubits. If the bounds of `blocks_of_general_signs` hold
for the blocks of coordinates `coordBlock u β i`, then every block of `V A W†`, on the wires
`Fin u ⊕ Fin β`, satisfies both bounds of Lemma 5.2. -/
theorem cell_bounds_of_blocks {l u β : ℕ} (A : Op (Fin u ⊕ Fin β)) (V W : Op (Fin (u + β)))
    (h : ∀ i j : Fin (2 ^ u),
      ‖Sec3.dproj (coordBlock u β i) * (V * Matrix.reindex (wireBits u β) (wireBits u β) A * Wᴴ) *
          Sec3.dproj (coordBlock u β j)‖ ≤
        16 * Real.sqrt (2 ^ β / 2 ^ (u + β)) *
          ‖Matrix.reindex (wireBits u β) (wireBits u β) A‖ ∧
      fnorm (Sec3.dproj (coordBlock u β i) *
          (V * Matrix.reindex (wireBits u β) (wireBits u β) A * Wᴴ) *
          Sec3.dproj (coordBlock u β j)) ^ 2 ≤
        vecScale l u β ^ 2 * fnorm (Matrix.reindex (wireBits u β) (wireBits u β) A) ^ 2)
    (i j : Bits (Fin u)) :
    ‖cell (Matrix.reindex (wireBits u β).symm (wireBits u β).symm V * A *
        (Matrix.reindex (wireBits u β).symm (wireBits u β).symm W)ᴴ) i j‖ ≤
          16 / Real.sqrt (2 ^ u) * ‖A‖ ∧
      tauNorm (cell (Matrix.reindex (wireBits u β).symm (wireBits u β).symm V * A *
        (Matrix.reindex (wireBits u β).symm (wireBits u β).symm W)ᴴ) i j) ≤
          (1 + 1 / ((l : ℝ) + 1)) / Real.sqrt (2 ^ u) * tauNorm A := by
  obtain ⟨k1, k2⟩ := h (eBlk u i) (eBlk u j)
  set σ := sigUB u β
  set ρ := rhoUB u β
  set A' := Matrix.reindex (wireBits u β) (wireBits u β) A with hA'
  have hAn : ‖A'‖ = ‖A‖ := by rw [hA', Round.normB_reindex]
  have hAf : fnorm A' = fnorm A := by rw [hA', Round.fnorm_reindex]
  have hAA : Matrix.reindex ρ ρ A' = Matrix.reindex σ σ A := by
    ext a b; simp [hA', ρ, σ, rhoUB, Matrix.reindex_apply]
  have hr : ∀ B : Op (Fin (u + β)), Matrix.reindex σ σ
      (Matrix.reindex (wireBits u β).symm (wireBits u β).symm B) = Matrix.reindex ρ ρ B := by
    intro B
    ext a b; simp [ρ, σ, rhoUB, Matrix.reindex_apply]
  set M := V * A' * Wᴴ with hM
  have hcell : cell (Matrix.reindex (wireBits u β).symm (wireBits u β).symm V * A *
      (Matrix.reindex (wireBits u β).symm (wireBits u β).symm W)ᴴ) i j =
      Sec3.cell (Matrix.reindex ρ ρ M) (eBlk u i) (eBlk u j) := by
    rw [cell_eq_sec3, reindex_prod_conj, hr, hr, hM, reindex_prod_conj, hAA]
  clear_value M
  have hblk : Sec3.dproj (Sec3.bset (Y := Bits (Fin β)) (eBlk u i)) * Matrix.reindex ρ ρ M *
      Sec3.dproj (Sec3.bset (eBlk u j)) =
      Matrix.reindex ρ ρ (Sec3.dproj (coordBlock u β (eBlk u i)) * M *
        Sec3.dproj (coordBlock u β (eBlk u j))) := by
    rw [coordBlock, coordBlock, ← dproj_reindex ρ, ← dproj_reindex ρ,
      ← Matrix.coe_reindexRingEquiv ℂ ρ, map_mul, map_mul]
  have g1 := Sec3.norm_cell_le (Matrix.reindex ρ ρ M) (eBlk u i) (eBlk u j)
  have g2 := Sec3.fnorm_cell_le (Matrix.reindex ρ ρ M) (eBlk u i) (eBlk u j)
  rw [hblk, Round.normB_reindex] at g1
  rw [hblk, Round.fnorm_reindex] at g2
  rw [hcell]
  replace k1 := g1.trans k1
  replace k2 := g2.trans k2
  rw [hAn] at k1
  rw [hAf] at k2
  have hD0 : (0 : ℝ) < (2 : ℝ) ^ u := by positivity
  have hb0 : (0 : ℝ) < (2 : ℝ) ^ β := by positivity
  have e1 : (2 : ℝ) ^ β / 2 ^ (u + β) = 1 / (2 : ℝ) ^ u := by
    rw [pow_add]; field_simp
  simp only [vecScale] at k2
  rw [e1] at k1 k2
  constructor
  · rw [Real.sqrt_div' 1 hD0.le, Real.sqrt_one] at k1
    calc _ ≤ _ := k1
      _ = 16 / Real.sqrt (2 ^ u) * ‖A‖ := by ring
  · have h3 := Real.sqrt_le_sqrt k2
    rw [Real.sqrt_sq (fnorm_nonneg _), ← mul_pow,
      Real.sqrt_sq (mul_nonneg (by positivity) (fnorm_nonneg A) :
        (0 : ℝ) ≤ (1 + 1 / ((l : ℝ) + 1)) * (1 / (2 : ℝ) ^ u) * fnorm A)] at h3
    have hy : (Fintype.card (Bits (Fin β)) : ℝ) = (2 : ℝ) ^ β := by simp
    have hz : (Fintype.card (Bits (Fin u ⊕ Fin β)) : ℝ) = (2 : ℝ) ^ u * (2 : ℝ) ^ β := by
      simp [pow_add]
    unfold tauNorm
    rw [hy, hz, Real.sqrt_mul hD0.le]
    have hsD := Real.sqrt_pos.2 hD0
    have hsb := Real.sqrt_pos.2 hb0
    have hDD : Real.sqrt ((2 : ℝ) ^ u) * Real.sqrt ((2 : ℝ) ^ u) = (2 : ℝ) ^ u :=
      Real.mul_self_sqrt hD0.le
    rw [div_le_iff₀ hsb]
    calc _ ≤ (1 + 1 / ((l : ℝ) + 1)) * (1 / (2 : ℝ) ^ u) * fnorm A := h3
      _ = (1 + 1 / ((l : ℝ) + 1)) / Real.sqrt ((2 : ℝ) ^ u) *
            (fnorm A / (Real.sqrt ((2 : ℝ) ^ u) * Real.sqrt ((2 : ℝ) ^ β))) *
            Real.sqrt ((2 : ℝ) ^ β) := by
          conv_lhs => rw [← hDD]
          field_simp

section Cells

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

/-- **The norm bounds of Lemma 5.2 for arbitrary signs** (Eqs. (92) and (93)). Let
`d = 2^l ≥ 2^4095`, `n_d = l + 1` and `z = 2^{u+β}`, `D = 2^u` with `√d ≤ z ≤ d` and
`z/D = 2^β ≥ n_d^5`. Let `Q_L` and `Q_R` be the changes of basis of Eq. (A4) with `t = 2 n_d`, for
two families of signs on any probability space which are independent of each other, each with
independent layers of `2t`-wise independent signs. For every complex matrix `A` of order `z`, with
probability at least `11/16`, all the blocks `Ã_ij` of `Ã = Q_L A Q_R†` satisfy
`‖Ã_ij‖ ≤ (16/√D) ‖A‖` and `τ(Ã_ij) ≤ ((1 + 1/n_d)/√D) τ(A)`, where `τ` is the Frobenius norm
divided by the square root of the dimension. -/
theorem norms_of_blocks {l u β : ℕ} (hl : 4095 ≤ l) (hb : (l + 1) ^ 5 ≤ 2 ^ β)
    (hlo : l ≤ 2 * (u + β)) (hhi : u + β ≤ l)
    {sL sR : Fin (8 * (2 * (l + 1)) + 1) → Ω → Bits (Fin (u + β)) → Bool}
    (hL : SignLayers P (2 * (2 * (l + 1))) sL) (hR : SignLayers P (2 * (2 * (l + 1))) sR)
    (hLR : IndepFun (fun ω i => sL i ω) (fun ω i => sR i ω) P) (A : Op (Fin u ⊕ Fin β)) :
    (11 / 16 : ℝ) ≤ P.real {ω | ∀ i j : Bits (Fin u),
      ‖cell (changeOfBasisWires u β (2 * (l + 1)) sL ω * A *
          (changeOfBasisWires u β (2 * (l + 1)) sR ω)ᴴ) i j‖ ≤ 16 / Real.sqrt (2 ^ u) * ‖A‖ ∧
      tauNorm (cell (changeOfBasisWires u β (2 * (l + 1)) sL ω * A *
          (changeOfBasisWires u β (2 * (l + 1)) sR ω)ᴴ) i j) ≤
        (1 + 1 / ((l : ℝ) + 1)) / Real.sqrt (2 ^ u) * tauNorm A} :=
  (blocks_of_general_signs hl hb hlo hhi hL hR hLR (coordBlock u β) (card_coordBlock u β)
    (Matrix.reindex (wireBits u β) (wireBits u β) A)).trans
    (measureReal_mono fun _ hω => cell_bounds_of_blocks A _ _ hω)

/-- `norms_of_blocks` with the probability `1/2` stated in Lemma 5.2. -/
theorem norms_of_blocks_half {l u β : ℕ} (hl : 4095 ≤ l) (hb : (l + 1) ^ 5 ≤ 2 ^ β)
    (hlo : l ≤ 2 * (u + β)) (hhi : u + β ≤ l)
    {sL sR : Fin (8 * (2 * (l + 1)) + 1) → Ω → Bits (Fin (u + β)) → Bool}
    (hL : SignLayers P (2 * (2 * (l + 1))) sL) (hR : SignLayers P (2 * (2 * (l + 1))) sR)
    (hLR : IndepFun (fun ω i => sL i ω) (fun ω i => sR i ω) P) (A : Op (Fin u ⊕ Fin β)) :
    (1 / 2 : ℝ) ≤ P.real {ω | ∀ i j : Bits (Fin u),
      ‖cell (changeOfBasisWires u β (2 * (l + 1)) sL ω * A *
          (changeOfBasisWires u β (2 * (l + 1)) sR ω)ᴴ) i j‖ ≤ 16 / Real.sqrt (2 ^ u) * ‖A‖ ∧
      tauNorm (cell (changeOfBasisWires u β (2 * (l + 1)) sL ω * A *
          (changeOfBasisWires u β (2 * (l + 1)) sR ω)ᴴ) i j) ≤
        (1 + 1 / ((l : ℝ) + 1)) / Real.sqrt (2 ^ u) * tauNorm A} :=
  le_trans (by norm_num) (norms_of_blocks hl hb hlo hhi hL hR hLR A)

end Cells

/-! ### The signs of Lemma A.1 as a special case -/

/-- The hypothesis on the signs is preserved by a measure-preserving map of the outcomes. -/
lemma SignLayers.comp_measurePreserving {Ω Ω' ι α : Type*} [MeasurableSpace Ω]
    [MeasurableSpace Ω'] {P : Measure Ω} {P' : Measure Ω'} {k : ℕ} {s : ι → Ω → α → Bool}
    (hs : SignLayers P k s) {f : Ω' → Ω} (hf : MeasurePreserving f P' P) :
    SignLayers P' k fun i ω => s i (f ω) where
  measurable i := (hs.measurable i).comp hf.measurable
  indep := by
    rw [iIndepFun_iff_measure_inter_preimage_eq_mul]
    intro T B hB
    have hm : ∀ i ∈ T, MeasurableSet (s i ⁻¹' B i) := fun i hi => hs.measurable i (hB i hi)
    have h1 := hs.indep.measure_inter_preimage_eq_mul T hB
    rw [← hf.measure_preimage (T.measurableSet_biInter hm).nullMeasurableSet] at h1
    simp only [Set.preimage_iInter] at h1
    refine h1.trans (Finset.prod_congr rfl fun i hi => ?_)
    exact (hf.measure_preimage (hm i hi).nullMeasurableSet).symm
  uniform i X hX p := by
    have hm : MeasurableSet {ω | ∀ ξ ∈ X, s i ω ξ = p ξ} := by
      have e : {ω | ∀ ξ ∈ X, s i ω ξ = p ξ} = ⋂ ξ ∈ X, {ω | s i ω ξ = p ξ} := by ext; simp
      rw [e]
      exact X.measurableSet_biInter fun ξ _ =>
        (measurable_pi_apply ξ).comp (hs.measurable i) (measurableSet_singleton (p ξ))
    rw [← hs.uniform i X hX p, measureReal_def, measureReal_def,
      ← hf.measure_preimage hm.nullMeasurableSet]
    rfl

/-- The measure of a product of two finite laws is the product of their measures. -/
lemma lawMeasure_prod {Ω Ω' : Type*} [Fintype Ω] [Fintype Ω'] [MeasurableSpace Ω]
    [MeasurableSpace Ω'] [DiscreteMeasurableSpace Ω] [DiscreteMeasurableSpace Ω']
    (μ : FinLaw Ω) (ν : FinLaw Ω') :
    lawMeasure (μ.prod ν) = (lawMeasure μ).prod (lawMeasure ν) := by
  classical
  refine Measure.ext_of_singleton fun ω => ?_
  obtain ⟨a, b⟩ := ω
  rw [← Set.singleton_prod_singleton, Measure.prod_prod, lawMeasure_apply, lawMeasure_apply,
    lawMeasure_apply, ← ENNReal.ofReal_mul (μ.P_nonneg _)]
  congr 1
  simp [FinLaw.P_eq_sum, FinLaw.prod]

/-- The statement of `BasisBalance.cells_prob`, for two independent seeds of the signs constructed
in Lemma A.1, is a case of `norms_of_blocks`. In particular the hypotheses of `norms_of_blocks` can
be satisfied. -/
theorem norms_of_blocks_seed {l u β : ℕ} (hl : 4095 ≤ l) (hb : (l + 1) ^ 5 ≤ 2 ^ β)
    (hlo : l ≤ 2 * (u + β)) (hhi : u + β ≤ l) (hq : u + β ≠ 0) (A : Op (Fin u ⊕ Fin β)) :
    (11 / 16 : ℝ) ≤ ((seedLaw l (u + β)).prod (seedLaw l (u + β))).P
      {ω | ∀ i j : Bits (Fin u),
        ‖cell (walshUB u β hq (2 * (l + 1)) ω.1 * A * (walshUB u β hq (2 * (l + 1)) ω.2)ᴴ) i j‖ ≤
            16 / Real.sqrt (2 ^ u) * ‖A‖ ∧
        tauNorm (cell (walshUB u β hq (2 * (l + 1)) ω.1 * A *
            (walshUB u β hq (2 * (l + 1)) ω.2)ᴴ) i j) ≤
          (1 + 1 / ((l : ℝ) + 1)) / Real.sqrt (2 ^ u) * tauNorm A} := by
  have hs := signLayers_seed (q := u + β) (t := 2 * (l + 1)) hq (by omega)
  have h := norms_of_blocks hl hb hlo hhi (hs.comp_measurePreserving measurePreserving_fst)
    (hs.comp_measurePreserving measurePreserving_snd)
    (indepFun_prod (X := fun ω i => seedSigns hq (2 * (l + 1)) i ω)
      (Y := fun ω i => seedSigns hq (2 * (l + 1)) i ω) Measurable.of_discrete
      Measurable.of_discrete) A
  rw [← lawMeasure_prod, lawMeasure_real] at h
  have e : ∀ ω, walshUB u β hq (2 * (l + 1)) ω =
      changeOfBasisWires u β (2 * (l + 1)) (seedSigns hq (2 * (l + 1))) ω := fun ω => by
    rw [walshUB, changeOfBasisWires, changeOfBasis_seed]
  simp only [e]
  exact h

end Graded.Paper.GeneralSigns
