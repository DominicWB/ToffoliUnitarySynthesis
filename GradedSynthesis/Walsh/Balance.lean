import GradedSynthesis.Walsh.Tests
import GradedSynthesis.Walsh.Family
import GradedSynthesis.Sec3.Blocks
import GradedSynthesis.Prob.Accept

/-!
# The qubit tests of Lemma 5.2 for the words (A4)

The data index `Fin D × Y` of Lemma 5.2 (`D = 2^u`, `Y = Bits (Fin β)`) is identified with the
basis of the `q = u + β` qubits of the word (A4), and the tests `Sec3.WTests`, `Sec3.VTests` are
taken with `γ = 1/n` and `K = 16`.

* `P_not_WTests_walsh`: the tests for `W` fail with probability at most `z D · 2 (12/n²)^n`
  (union bound over the `z D` vector tests).
* `P_not_VTests_walsh`: for every fixed `W`, the tests for `V` fail with probability at most
  `D z D · 2 (12/n²)^n + D² (2 b (c₀/256)^{2n} + 256^{-2n})`.
* `walshUB_cells_prob`: two independent words satisfy the cell bounds (92)–(93) for every
  target with probability at least `1/2`, when `n ≥ 20`, `n⁵ ≤ b`, `z ≤ 2^n` and
  `(4 (2n)²)^8 ≤ z`. The bound for `V` is applied conditionally on the second word, which
  determines `W`.
-/

open Matrix
open scoped Matrix.Norms.L2Operator

set_option linter.unusedSectionVars false

namespace Graded

namespace Walsh

/-! ### Independent products -/

section ProdLaw

variable {α β : Type*} [Fintype α] [Fintype β]

/-- If every section along the second coordinate has probability at most `p`, so does the event
under the independent product. -/
lemma P_prod_le_of_snd (μ : FinLaw α) (ν : FinLaw β) (s : Set (α × β)) {p : ℝ}
    (h : ∀ b, μ.P {a | (a, b) ∈ s} ≤ p) : (μ.prod ν).P s ≤ p := by
  classical
  simp only [FinLaw.P_eq_sum, Set.mem_setOf_eq] at h ⊢
  rw [Fintype.sum_prod_type, Finset.sum_comm]
  calc ∑ b, ∑ a, (if (a, b) ∈ s then (μ.prod ν).w (a, b) else 0)
      = ∑ b, ν.w b * ∑ a, (if (a, b) ∈ s then μ.w a else 0) := by
        refine Finset.sum_congr rfl fun b _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun a _ => ?_
        split_ifs <;> simp [FinLaw.prod, mul_comm]
    _ ≤ ∑ b, ν.w b * p :=
        Finset.sum_le_sum fun b _ => mul_le_mul_of_nonneg_left (h b) (ν.nonneg b)
    _ = p := by rw [← Finset.sum_mul, ν.sum_one, one_mul]

/-- An event of the second coordinate. -/
lemma P_prod_snd (μ : FinLaw α) (ν : FinLaw β) (Q : β → Prop) :
    (μ.prod ν).P {x | Q x.2} = ν.P {b | Q b} := by
  classical
  simp only [FinLaw.P_eq_sum, Set.mem_setOf_eq]
  rw [Fintype.sum_prod_type, Finset.sum_comm]
  refine Finset.sum_congr rfl fun b _ => ?_
  by_cases hb : Q b
  · simp only [hb, if_true, FinLaw.prod]
    rw [← Finset.sum_mul, μ.sum_one, one_mul]
  · simp [hb]

end ProdLaw

/-! ### Union bounds -/

section Union

open Sec3

variable {D : ℕ} {Y : Type} [Fintype Y] [DecidableEq Y] {q : ℕ}

lemma card_prod_eq' : (Fintype.card (Fin D × Y) : ℝ) = D * Fintype.card Y := by
  rw [Fintype.card_prod, Fintype.card_fin]; push_cast; ring

/-- **The tests for `W` fail with probability at most `z D · 2 (12/n²)^n`.** -/
theorem P_not_WTests_walsh (hq : q ≠ 0) {n : ℕ} (hn : 2 ≤ n)
    (hz : (4 * ((2 * n : ℕ) : ℝ) ^ 2) ^ 8 ≤ (2 : ℝ) ^ q) (ρ : Bits (Fin q) ≃ Fin D × Y)
    (hb : (n : ℝ) ^ 5 ≤ Fintype.card Y) (A : Matrix (Fin D × Y) (Fin D × Y) ℂ) :
    (bitsLaw (seedLen (8 * (2 * n)) (2 * (2 * n)) q)).P
        {ω | ¬ WTests A (Matrix.reindex ρ ρ (walshWord q hq (2 * n) ω)) (1 / n)} ≤
      ((Fintype.card (Fin D × Y) : ℝ) * D) * (2 * (12 / (n : ℝ) ^ 2) ^ n) := by
  have hsub : {ω | ¬ WTests A (Matrix.reindex ρ ρ (walshWord q hq (2 * n) ω)) (1 / n)} ⊆
      ⋃ p : (Fin D × Y) × Fin D, {ω | (1 + 1 / (n : ℝ)) *
        ((bset (Y := Y) p.2).card / Fintype.card (Fin D × Y)) <
          vstat (bset p.2) (eV (herm_conjT_mul_self A) p.1)
            (Matrix.reindex ρ ρ (walshWord q hq (2 * n) ω))} := by
    intro ω hω
    simp only [Set.mem_setOf_eq, WTests, not_forall, not_le] at hω
    obtain ⟨ν, l, h⟩ := hω
    refine Set.mem_iUnion.2 ⟨(ν, l), ?_⟩
    simp only [Set.mem_setOf_eq]
    rw [card_bset, card_prod_eq']
    exact h
  refine (FinLaw.P_mono _ hsub).trans ((FinLaw.P_union_le _ _).trans ?_)
  calc ∑ p : (Fin D × Y) × Fin D, (bitsLaw (seedLen (8 * (2 * n)) (2 * (2 * n)) q)).P
        {ω | (1 + 1 / (n : ℝ)) * ((bset (Y := Y) p.2).card / Fintype.card (Fin D × Y)) <
          vstat (bset p.2) (eV (herm_conjT_mul_self A) p.1)
            (Matrix.reindex ρ ρ (walshWord q hq (2 * n) ω))}
      ≤ ∑ _p : (Fin D × Y) × Fin D, 2 * (12 / (n : ℝ) ^ 2) ^ n :=
        Finset.sum_le_sum fun p _ => vec_fail hq hn hz ρ (bset p.2)
          (by rw [card_bset]; exact hb) (sumSq_eV _ _)
    _ = _ := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_prod (Fin D × Y) (Fin D),
          Fintype.card_fin, nsmul_eq_mul]
        push_cast
        ring

/-- **For every fixed `W`, the tests for `V` fail with probability at most
`D z D · 2 (12/n²)^n + D² (2 b (c₀/256)^{2n} + 256^{-2n})`.** -/
theorem P_not_VTests_walsh (hq : q ≠ 0) {n : ℕ} (hn : 2 ≤ n)
    (hz : (4 * ((2 * n : ℕ) : ℝ) ^ 2) ^ 8 ≤ (2 : ℝ) ^ q) (ρ : Bits (Fin q) ≃ Fin D × Y)
    (hb : (n : ℝ) ^ 5 ≤ Fintype.card Y) (A W : Matrix (Fin D × Y) (Fin D × Y) ℂ) :
    (bitsLaw (seedLen (8 * (2 * n)) (2 * (2 * n)) q)).P
        {ω | ¬ VTests A W (Matrix.reindex ρ ρ (walshWord q hq (2 * n) ω)) (1 / n) 16} ≤
      ((D : ℝ) * Fintype.card (Fin D × Y) * D) * (2 * (12 / (n : ℝ) ^ 2) ^ n) +
        ((D : ℝ) * D) * (2 * Fintype.card Y * (cSub / 256) ^ (2 * n) + (1 / 256) ^ (2 * n)) := by
  set Vω := fun ω => Matrix.reindex ρ ρ (walshWord q hq (2 * n) ω) with hVω
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
  have hbpos : 0 < Fintype.card Y := by
    have : (0 : ℝ) < Fintype.card Y := lt_of_lt_of_le (by positivity) hb
    exact_mod_cast this
  have hnb : 2 * n ≤ 20 * Fintype.card Y := by
    have : (n : ℝ) ≤ Fintype.card Y := le_trans (le_self_pow₀ hn1 (by norm_num)) hb
    have : n ≤ Fintype.card Y := by exact_mod_cast this
    omega
  set s1 := ⋃ p : Fin D × (Fin D × Y) × Fin D, {ω | (1 + 1 / (n : ℝ)) *
        ((bset (Y := Y) p.2.2).card / Fintype.card (Fin D × Y)) <
          vstat (bset p.2.2) (eV (herm_Acol A W p.1) p.2.1) (Vω ω)} with hs1
  set s2 := ⋃ p : Fin D × Fin D, {ω | 16 * Real.sqrt ((bset (Y := Y) p.2).card /
        Fintype.card (Fin D × Y)) <
          ‖dproj (bset p.2) * Vω ω * (eU (herm_Acol A W p.1) *
            dproj (esupp (herm_Acol A W p.1)) * (eU (herm_Acol A W p.1))ᴴ)‖} with hs2
  have hsub : {ω | ¬ VTests A W (Vω ω) (1 / n) 16} ⊆ s1 ∪ s2 := by
    intro ω hω
    simp only [Set.mem_setOf_eq, VTests, not_forall, not_and_or, not_le] at hω
    obtain ⟨l, h | h⟩ := hω
    · obtain ⟨ν, i, h⟩ := h
      refine Or.inl (Set.mem_iUnion.2 ⟨(l, ν, i), ?_⟩)
      simp only [Set.mem_setOf_eq]
      rw [card_bset, card_prod_eq']
      exact h
    · obtain ⟨i, h⟩ := h
      refine Or.inr (Set.mem_iUnion.2 ⟨(l, i), ?_⟩)
      simp only [Set.mem_setOf_eq]
      rw [card_bset, card_prod_eq']
      exact h
  refine (FinLaw.P_mono _ hsub).trans ((FinLaw.P_union_two _ _ _).trans (add_le_add ?_ ?_))
  · refine (FinLaw.P_union_le _ _).trans ?_
    calc _ ≤ ∑ _p : Fin D × (Fin D × Y) × Fin D, 2 * (12 / (n : ℝ) ^ 2) ^ n :=
          Finset.sum_le_sum fun p _ => vec_fail hq hn hz ρ (bset p.2.2)
            (by rw [card_bset]; exact hb) (sumSq_eV _ _)
      _ = _ := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_prod,
            Fintype.card_fin, nsmul_eq_mul]
          push_cast
          ring
  · refine (FinLaw.P_union_le _ _).trans ?_
    calc _ ≤ ∑ _p : Fin D × Fin D,
          (2 * Fintype.card Y * (cSub / 256) ^ (2 * n) + (1 / 256) ^ (2 * n)) := by
          refine Finset.sum_le_sum fun p _ => ?_
          have hE : (esupp (herm_Acol A W p.1)).card ≤ (bset (Y := Y) p.2).card := by
            refine (card_esupp_le (herm_Acol A W p.1) (B := Acol A W p.1) rfl).trans ?_
            refine (rank_mul_dproj_le (A * Wᴴ) (bset p.1)).trans ?_
            rw [card_bset, card_bset]
          have h := sub_fail hq (by omega) hz ρ (bset p.2) (by rw [card_bset]; exact hbpos)
            (by rw [card_bset]; exact hnb) (eU_mem (herm_Acol A W p.1))
            (esupp (herm_Acol A W p.1)) hE
          rw [card_bset] at h
          rw [card_bset]
          exact h
      _ = _ := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin,
            nsmul_eq_mul]
          push_cast
          ring

end Union

/-! ### Numerics -/

section Num

lemma cSub_sq_le : 4 * (cSub / 256) ^ 2 ≤ 3 / 4 := by unfold cSub; norm_num

/-- **The failure budget**: for `n ≥ 20`, `D, b ≥ 1` and `z = D b ≤ 2^n`, the two union bounds
add up to at most `1/2`. -/
theorem walsh_num {n : ℕ} (hn : 20 ≤ n) {D b : ℝ} (hD : 1 ≤ D) (hb : 1 ≤ b)
    (hz : D * b ≤ 2 ^ n) :
    (D * b * D) * (2 * (12 / (n : ℝ) ^ 2) ^ n) +
      ((D * (D * b) * D) * (2 * (12 / (n : ℝ) ^ 2) ^ n) +
        (D * D) * (2 * b * (cSub / 256) ^ (2 * n) + (1 / 256) ^ (2 * n))) ≤ 1 / 2 := by
  have hnr : (20 : ℝ) ≤ n := by exact_mod_cast hn
  set z := D * b with hzdef
  have hz1 : 1 ≤ z := by nlinarith
  have hDz : D ≤ z := by nlinarith
  have hz0 : 0 ≤ z := by linarith
  set e := 12 / (n : ℝ) ^ 2 with he
  have he0 : 0 ≤ e := by positivity
  have h8e : 8 * e ≤ 1 / 4 := by
    rw [he, mul_div_assoc', div_le_iff₀ (by positivity)]
    nlinarith
  have hq4 : ∀ a : ℝ, 0 ≤ a → a ≤ 1 → ∀ m : ℕ, 2 ≤ m → a ^ m ≤ a ^ 2 := fun a h0 h1 m hm =>
    pow_le_pow_of_le_one h0 h1 hm
  -- the vector tests
  have hz3 : z ^ 3 * e ^ n ≤ 1 / 16 := by
    have h1 : z ^ 3 ≤ ((2 : ℝ) ^ n) ^ 3 := pow_le_pow_left₀ hz0 hz 3
    have h2 : ((2 : ℝ) ^ n) ^ 3 * e ^ n = (8 * e) ^ n := by
      rw [mul_pow, ← pow_mul, mul_comm n 3, pow_mul]; norm_num
    have h3 : (8 * e) ^ n ≤ (1 / 4 : ℝ) ^ n := pow_le_pow_left₀ (by positivity) h8e n
    have h4 : (1 / 4 : ℝ) ^ n ≤ (1 / 4) ^ 2 := hq4 _ (by norm_num) (by norm_num) n (by omega)
    calc z ^ 3 * e ^ n ≤ ((2 : ℝ) ^ n) ^ 3 * e ^ n :=
          mul_le_mul_of_nonneg_right h1 (by positivity)
      _ ≤ 1 / 16 := by rw [h2]; nlinarith
  have hen : 0 ≤ e ^ n := by positivity
  have hT12 : (D * b * D) * (2 * e ^ n) + (D * (D * b) * D) * (2 * e ^ n) ≤ 1 / 4 := by
    have h1 : D * b * D ≤ z ^ 3 := by
      rw [← hzdef]
      calc z * D ≤ z * z := mul_le_mul_of_nonneg_left hDz hz0
        _ ≤ z * z * z := le_mul_of_one_le_right (by positivity) hz1
        _ = z ^ 3 := by ring
    have h2 : D * (D * b) * D ≤ z ^ 3 := by
      rw [← hzdef]
      calc D * z * D = z * (D * D) := by ring
        _ ≤ z * (z * z) := by gcongr
        _ = z ^ 3 := by ring
    nlinarith
  -- the subspace tests
  have hc0 : 0 ≤ (cSub / 256) ^ 2 := sq_nonneg _
  have hT3 : (D * D) * (2 * b * (cSub / 256) ^ (2 * n)) ≤ 1 / 8 := by
    have h1 : (D * D) * (2 * b * (cSub / 256) ^ (2 * n)) =
        2 * (D * z) * ((cSub / 256) ^ 2) ^ n := by
      rw [hzdef, ← pow_mul]; ring
    have h2 : D * z ≤ ((2 : ℝ) ^ n) ^ 2 := by
      calc D * z ≤ z * z := mul_le_mul_of_nonneg_right hDz hz0
        _ = z ^ 2 := by ring
        _ ≤ ((2 : ℝ) ^ n) ^ 2 := pow_le_pow_left₀ hz0 hz 2
    have h3 : ((2 : ℝ) ^ n) ^ 2 * ((cSub / 256) ^ 2) ^ n = (4 * (cSub / 256) ^ 2) ^ n := by
      rw [mul_pow, ← pow_mul, mul_comm n 2, pow_mul]; norm_num
    have h4 : (4 * (cSub / 256) ^ 2) ^ n ≤ (3 / 4 : ℝ) ^ n :=
      pow_le_pow_left₀ (by positivity) cSub_sq_le n
    have h5 : (3 / 4 : ℝ) ^ n ≤ (3 / 4) ^ 10 := pow_le_pow_of_le_one (by norm_num) (by norm_num)
      (by omega)
    rw [h1]
    calc 2 * (D * z) * ((cSub / 256) ^ 2) ^ n
        ≤ 2 * (((2 : ℝ) ^ n) ^ 2 * ((cSub / 256) ^ 2) ^ n) := by
          rw [mul_assoc]; gcongr
      _ ≤ 1 / 8 := by rw [h3]; norm_num at h5 ⊢; nlinarith
  have hT4 : (D * D) * (1 / 256 : ℝ) ^ (2 * n) ≤ 1 / 8 := by
    have h2 : D * D ≤ ((2 : ℝ) ^ n) ^ 2 := by
      calc D * D ≤ z * z := by gcongr
        _ = z ^ 2 := by ring
        _ ≤ ((2 : ℝ) ^ n) ^ 2 := pow_le_pow_left₀ hz0 hz 2
    have h3 : ((2 : ℝ) ^ n) ^ 2 * (1 / 256 : ℝ) ^ (2 * n) = (1 / 16384 : ℝ) ^ n := by
      rw [← pow_mul, mul_comm n 2, pow_mul, pow_mul, ← mul_pow]; norm_num
    have h4 : (1 / 16384 : ℝ) ^ n ≤ 1 / 16384 := pow_le_of_le_one (by norm_num) (by norm_num)
      (by omega)
    calc (D * D) * (1 / 256 : ℝ) ^ (2 * n) ≤ ((2 : ℝ) ^ n) ^ 2 * (1 / 256 : ℝ) ^ (2 * n) := by
          gcongr
      _ ≤ 1 / 8 := by rw [h3]; linarith
  have e3 : (D * D) * (2 * b * (cSub / 256) ^ (2 * n) + (1 / 256) ^ (2 * n)) =
      (D * D) * (2 * b * (cSub / 256) ^ (2 * n)) + (D * D) * (1 / 256 : ℝ) ^ (2 * n) := by ring
  rw [e3]
  linarith

end Num

/-! ### The cells of Lemma 5.2 -/

section Cells

variable {u β : ℕ}

/-- The block register read as `Fin (2^u)`. -/
noncomputable def eBlk (u : ℕ) : Bits (Fin u) ≃ Fin (2 ^ u) :=
  Fintype.equivFinOfCardEq (by simp)

/-- The wires of Lemma 5.2 as the data index `Fin D × Y` of Lemma 5.2. -/
noncomputable def sigUB (u β : ℕ) : Bits (Fin u ⊕ Fin β) ≃ Fin (2 ^ u) × Bits (Fin β) :=
  (Equiv.sumArrowEquivProdArrow (Fin u) (Fin β) Bool).trans
    (Equiv.prodCongr (eBlk u) (Equiv.refl _))

/-- The qubits of the word (A4) as `Fin D × Y`. -/
noncomputable def rhoUB (u β : ℕ) : Bits (Fin (u + β)) ≃ Fin (2 ^ u) × Bits (Fin β) :=
  (wireBits u β).symm.trans (sigUB u β)

lemma sigUB_symm_apply (i : Bits (Fin u)) (y : Bits (Fin β)) :
    (sigUB u β).symm (eBlk u i, y) = Sum.elim i y := by
  rw [Equiv.symm_apply_eq]
  ext <;> rfl

lemma cell_eq_sec3 (M : Op (Fin u ⊕ Fin β)) (i j : Bits (Fin u)) :
    cell M i j = Sec3.cell (Matrix.reindex (sigUB u β) (sigUB u β) M) (eBlk u i) (eBlk u j) := by
  ext y y'
  simp only [cell, Sec3.cell, Matrix.of_apply, Matrix.reindex_apply, Matrix.submatrix_apply,
    sigUB_symm_apply]

lemma reindex_walshUB (hq : u + β ≠ 0) (t : ℕ) (ω) :
    Matrix.reindex (sigUB u β) (sigUB u β) (walshUB u β hq t ω) =
      Matrix.reindex (rhoUB u β) (rhoUB u β) (walshWord (u + β) hq t ω) := by
  ext a b
  simp [walshUB, rhoUB, Matrix.reindex_apply]

lemma reindex_prod_conj {I X : Type} [Fintype I] [DecidableEq I] [Fintype X] [DecidableEq X]
    (σ : I ≃ X) (V A W : Matrix I I ℂ) :
    Matrix.reindex σ σ (V * A * Wᴴ) =
      Matrix.reindex σ σ V * Matrix.reindex σ σ A * (Matrix.reindex σ σ W)ᴴ := by
  rw [Matrix.conjTranspose_reindex, ← Matrix.coe_reindexRingEquiv ℂ σ, map_mul, map_mul]

/-- **The cells of Lemma 5.2 from the tests of Lemma 5.2.** If the relabelled words pass the
tests for the relabelled target, the cell bounds (92)–(93) hold. -/
theorem cells_of_tests (hq : u + β ≠ 0) {t n : ℕ} (hn : 1 ≤ n) (A : Op (Fin u ⊕ Fin β))
    (ωV ωW : Bits (Fin (seedLen (8 * t) (2 * t) (u + β))))
    (hW : Sec3.WTests (Matrix.reindex (sigUB u β) (sigUB u β) A)
      (Matrix.reindex (rhoUB u β) (rhoUB u β) (walshWord (u + β) hq t ωW)) (1 / n))
    (hV : Sec3.VTests (Matrix.reindex (sigUB u β) (sigUB u β) A)
      (Matrix.reindex (rhoUB u β) (rhoUB u β) (walshWord (u + β) hq t ωW))
      (Matrix.reindex (rhoUB u β) (rhoUB u β) (walshWord (u + β) hq t ωV)) (1 / n) 16)
    (i j : Bits (Fin u)) :
    ‖cell (walshUB u β hq t ωV * A * (walshUB u β hq t ωW)ᴴ) i j‖ ≤
        16 / Real.sqrt (2 ^ u) * ‖A‖ ∧
      tauNorm (cell (walshUB u β hq t ωV * A * (walshUB u β hq t ωW)ᴴ) i j) ≤
        (1 + 1 / (n : ℝ)) / Real.sqrt (2 ^ u) * tauNorm A := by
  set σ := sigUB u β
  set ρ := rhoUB u β
  have hWu : Matrix.reindex ρ ρ (walshWord (u + β) hq t ωW) ∈
      Matrix.unitaryGroup (Fin (2 ^ u) × Bits (Fin β)) ℂ :=
    Tr.reindex_mem_unitaryGroup ρ (walshWord_mem_unitary hq t ωW)
  obtain ⟨h1, h2⟩ := Sec3.block_bounds _ _ _ (by positivity) hW hV hWu (eBlk u i) (eBlk u j)
  have hcell : cell (walshUB u β hq t ωV * A * (walshUB u β hq t ωW)ᴴ) i j =
      Sec3.cell (Matrix.reindex ρ ρ (walshWord (u + β) hq t ωV) * Matrix.reindex σ σ A *
        (Matrix.reindex ρ ρ (walshWord (u + β) hq t ωW))ᴴ) (eBlk u i) (eBlk u j) := by
    rw [cell_eq_sec3, reindex_prod_conj, reindex_walshUB, reindex_walshUB]
  rw [hcell]
  rw [Round.normB_reindex] at h1
  rw [Round.fnorm_reindex] at h2
  have hD : ((2 ^ u : ℕ) : ℝ) = (2 : ℝ) ^ u := by push_cast; ring
  have hD0 : (0 : ℝ) < (2 : ℝ) ^ u := by positivity
  have hb : (Fintype.card (Bits (Fin β)) : ℝ) = (2 : ℝ) ^ β := by simp
  have hb0 : (0 : ℝ) < (2 : ℝ) ^ β := by positivity
  have e1 : (Fintype.card (Bits (Fin β)) : ℝ) / (((2 ^ u : ℕ) : ℝ) * Fintype.card (Bits (Fin β))) =
      1 / (2 : ℝ) ^ u := by
    rw [hD, hb]; field_simp
  rw [e1] at h1 h2
  constructor
  · rw [Real.sqrt_div' 1 hD0.le, Real.sqrt_one] at h1
    calc _ ≤ _ := h1
      _ = 16 / Real.sqrt (2 ^ u) * ‖A‖ := by ring
  · have hγ : 0 ≤ 1 + 1 / (n : ℝ) := by positivity
    have h3 := Real.sqrt_le_sqrt h2
    rw [Real.sqrt_sq (fnorm_nonneg _), ← mul_pow,
      Real.sqrt_sq (mul_nonneg (by positivity) (fnorm_nonneg A) :
        (0 : ℝ) ≤ (1 + 1 / (n : ℝ)) * (1 / (2 : ℝ) ^ u) * fnorm A)] at h3
    have hz : (Fintype.card (Bits (Fin u ⊕ Fin β)) : ℝ) = (2 : ℝ) ^ u * (2 : ℝ) ^ β := by
      simp [pow_add]
    unfold tauNorm
    rw [hb, hz, Real.sqrt_mul hD0.le]
    have hsD := Real.sqrt_pos.2 hD0
    have hsb := Real.sqrt_pos.2 hb0
    have hDD : Real.sqrt ((2 : ℝ) ^ u) * Real.sqrt ((2 : ℝ) ^ u) = (2 : ℝ) ^ u :=
      Real.mul_self_sqrt hD0.le
    rw [div_le_iff₀ hsb]
    calc _ ≤ (1 + 1 / (n : ℝ)) * (1 / (2 : ℝ) ^ u) * fnorm A := h3
      _ = (1 + 1 / (n : ℝ)) / Real.sqrt ((2 : ℝ) ^ u) *
            (fnorm A / (Real.sqrt ((2 : ℝ) ^ u) * Real.sqrt ((2 : ℝ) ^ β))) *
            Real.sqrt ((2 : ℝ) ^ β) := by
          conv_lhs => rw [← hDD]
          field_simp

end Cells

/-! ### The probability of the cell bounds -/

section Prob

variable {u β : ℕ}

/-- **The qubit tests of Lemma 5.2 for two independent words (A4)** with `t = 2n`: for every
target they hold with probability at least `1/2`, if `n ≥ 20`, `n⁵ ≤ 2^β`, `u + β ≤ n` and
`(4 (2n)²)^8 ≤ 2^{u+β}`. -/
theorem walshUB_cells_prob (hq : u + β ≠ 0) {n : ℕ} (hn : 20 ≤ n)
    (hz : (4 * ((2 * n : ℕ) : ℝ) ^ 2) ^ 8 ≤ (2 : ℝ) ^ (u + β))
    (hb : (n : ℝ) ^ 5 ≤ (2 : ℝ) ^ β) (hzn : u + β ≤ n) (A : Op (Fin u ⊕ Fin β)) :
    (1 / 2 : ℝ) ≤ ((bitsLaw (seedLen (8 * (2 * n)) (2 * (2 * n)) (u + β))).prod
        (bitsLaw (seedLen (8 * (2 * n)) (2 * (2 * n)) (u + β)))).P
      {ω | ∀ i j : Bits (Fin u),
        ‖cell (walshUB u β hq (2 * n) ω.1 * A * (walshUB u β hq (2 * n) ω.2)ᴴ) i j‖ ≤
            16 / Real.sqrt (2 ^ u) * ‖A‖ ∧
        tauNorm (cell (walshUB u β hq (2 * n) ω.1 * A * (walshUB u β hq (2 * n) ω.2)ᴴ) i j) ≤
            (1 + 1 / (n : ℝ)) / Real.sqrt (2 ^ u) * tauNorm A} := by
  set ν := bitsLaw (seedLen (8 * (2 * n)) (2 * (2 * n)) (u + β)) with hν
  set A' := Matrix.reindex (sigUB u β) (sigUB u β) A with hA'
  set Wd := fun ω => Matrix.reindex (rhoUB u β) (rhoUB u β) (walshWord (u + β) hq (2 * n) ω)
    with hWd
  have hbY : (n : ℝ) ^ 5 ≤ Fintype.card (Bits (Fin β)) := by simpa using hb
  set G := {ω : Bits (Fin (seedLen (8 * (2 * n)) (2 * (2 * n)) (u + β))) ×
      Bits (Fin (seedLen (8 * (2 * n)) (2 * (2 * n)) (u + β))) |
      Sec3.WTests A' (Wd ω.2) (1 / n) ∧ Sec3.VTests A' (Wd ω.2) (Wd ω.1) (1 / n) 16} with hG
  have hsub : G ⊆ {ω | ∀ i j : Bits (Fin u),
      ‖cell (walshUB u β hq (2 * n) ω.1 * A * (walshUB u β hq (2 * n) ω.2)ᴴ) i j‖ ≤
          16 / Real.sqrt (2 ^ u) * ‖A‖ ∧
      tauNorm (cell (walshUB u β hq (2 * n) ω.1 * A * (walshUB u β hq (2 * n) ω.2)ᴴ) i j) ≤
          (1 + 1 / (n : ℝ)) / Real.sqrt (2 ^ u) * tauNorm A} := fun ω hω i j =>
    cells_of_tests hq (by omega) A ω.1 ω.2 hω.1 hω.2 i j
  have hfail_sub : {ω : Bits (Fin (seedLen (8 * (2 * n)) (2 * (2 * n)) (u + β))) ×
      Bits (Fin (seedLen (8 * (2 * n)) (2 * (2 * n)) (u + β))) |
      ¬ (Sec3.WTests A' (Wd ω.2) (1 / n) ∧ Sec3.VTests A' (Wd ω.2) (Wd ω.1) (1 / n) 16)} ⊆
      {ω | ¬ Sec3.WTests A' (Wd ω.2) (1 / n)} ∪
        {ω | ¬ Sec3.VTests A' (Wd ω.2) (Wd ω.1) (1 / n) 16} := by
    intro ω hω
    by_cases h1 : Sec3.WTests A' (Wd ω.2) (1 / n)
    · exact Or.inr fun h2 => hω ⟨h1, h2⟩
    · exact Or.inl h1
  have h1 := P_not_WTests_walsh hq (by omega) hz (rhoUB u β) hbY A'
  have h2 : (ν.prod ν).P {ω | ¬ Sec3.VTests A' (Wd ω.2) (Wd ω.1) (1 / n) 16} ≤
      (((2 ^ u : ℕ) : ℝ) * Fintype.card (Fin (2 ^ u) × Bits (Fin β)) * ((2 ^ u : ℕ) : ℝ)) *
          (2 * (12 / (n : ℝ) ^ 2) ^ n) +
        (((2 ^ u : ℕ) : ℝ) * ((2 ^ u : ℕ) : ℝ)) *
          (2 * Fintype.card (Bits (Fin β)) * (cSub / 256) ^ (2 * n) + (1 / 256) ^ (2 * n)) :=
    P_prod_le_of_snd ν ν _ fun b => P_not_VTests_walsh hq (by omega) hz (rhoUB u β) hbY A' (Wd b)
  have h1' : (ν.prod ν).P {ω | ¬ Sec3.WTests A' (Wd ω.2) (1 / n)} ≤
      ((Fintype.card (Fin (2 ^ u) × Bits (Fin β)) : ℝ) * ((2 ^ u : ℕ) : ℝ)) *
        (2 * (12 / (n : ℝ) ^ 2) ^ n) := by
    rw [P_prod_snd ν ν (fun b => ¬ Sec3.WTests A' (Wd b) (1 / n))]
    exact h1
  have hD1 : (1 : ℝ) ≤ ((2 ^ u : ℕ) : ℝ) := by exact_mod_cast Nat.one_le_two_pow
  have hb1 : (1 : ℝ) ≤ (Fintype.card (Bits (Fin β)) : ℝ) := by
    have : 1 ≤ Fintype.card (Bits (Fin β)) := Fintype.card_pos
    exact_mod_cast this
  have hzD : ((2 ^ u : ℕ) : ℝ) * (Fintype.card (Bits (Fin β)) : ℝ) ≤ 2 ^ n := by
    have : 2 ^ u * Fintype.card (Bits (Fin β)) ≤ 2 ^ n := by
      simp only [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
      rw [← pow_add]
      exact Nat.pow_le_pow_right (by norm_num) hzn
    exact_mod_cast this
  have hnum := walsh_num hn hD1 hb1 hzD
  rw [card_prod_eq'] at h1' h2
  have hfail : (ν.prod ν).P {ω : Bits (Fin (seedLen (8 * (2 * n)) (2 * (2 * n)) (u + β))) ×
      Bits (Fin (seedLen (8 * (2 * n)) (2 * (2 * n)) (u + β))) |
      ¬ (Sec3.WTests A' (Wd ω.2) (1 / n) ∧ Sec3.VTests A' (Wd ω.2) (Wd ω.1) (1 / n) 16)} ≤
        1 / 2 :=
    (FinLaw.P_mono _ hfail_sub).trans ((FinLaw.P_union_two _ _ _).trans (by linarith))
  have hcomp := FinLaw.P_compl_eq (ν.prod ν) (fun ω : Bits (Fin (seedLen (8 * (2 * n))
      (2 * (2 * n)) (u + β))) × Bits (Fin (seedLen (8 * (2 * n)) (2 * (2 * n)) (u + β))) =>
      Sec3.WTests A' (Wd ω.2) (1 / n) ∧ Sec3.VTests A' (Wd ω.2) (Wd ω.1) (1 / n) 16)
  have hGP : 1 / 2 ≤ (ν.prod ν).P G := by
    rw [hG]; linarith
  exact hGP.trans (FinLaw.P_mono _ hsub)

end Prob


end Walsh

/-! ### The family (A4) at the layout -/

namespace Round

open Prog Logical Sec5 Depth Precision
open Walsh

variable {l : ℕ}

/-- **The probability estimate for the family (A4)**: at every internal height and for every
target, two independent words pass the qubit tests of Lemma 5.2 with probability at least
`1/2`. This is the hypothesis `hP` of `seedProb_walshFamily`. -/
theorem walsh_hP (hl : 4095 ≤ l) {h : ℕ} (hh : h < kk l + 1)
    (A : Op (Fin (uB l h) ⊕ Fin (bB l h))) :
    (1 / 2 : ℝ) ≤ ((bitsLaw ((walshFamily hl).r h)).prod (bitsLaw ((walshFamily hl).r h))).P
      {ω | ∀ i j : Bits (Fin (uB l h)),
        ‖cell (walshUB (uB l h) (bB l h) (qW_ne_zero hl hh) (tW l) ω.1 * A *
          (walshUB (uB l h) (bB l h) (qW_ne_zero hl hh) (tW l) ω.2)ᴴ) i j‖ ≤
            16 / Real.sqrt (2 ^ uB l h) * ‖A‖ ∧
        tauNorm (cell (walshUB (uB l h) (bB l h) (qW_ne_zero hl hh) (tW l) ω.1 * A *
          (walshUB (uB l h) (bB l h) (qW_ne_zero hl hh) (tW l) ω.2)ᴴ) i j) ≤
            (1 + 1 / ((l : ℝ) + 1)) / Real.sqrt (2 ^ uB l h) * tauNorm A} := by
  have hc := bal_conds hl hh
  have hb : ((l + 1 : ℕ) : ℝ) ^ 5 ≤ (2 : ℝ) ^ bB l h := by exact_mod_cast hc.1
  have hP := walshUB_cells_prob (u := uB l h) (β := bB l h) (qW_ne_zero hl hh) (n := l + 1)
    (by omega) (walsh_numeric hl hh) hb (by omega) A
  have e : (1 + 1 / ((l : ℝ) + 1)) = 1 + 1 / ((l + 1 : ℕ) : ℝ) := by push_cast; ring
  rw [e]
  exact hP

/-- For `l ≥ 4095` the family (A4) satisfies `SeedProb`. -/
theorem seedProb_walsh (hl : 4095 ≤ l) : SeedProb (walshFamily hl) hl :=
  seedProb_walshFamily hl fun _ hh A => walsh_hP hl hh A

/-- For `l ≥ 4095` the words of (A4) pass the local tests required by `AbsSupply`. -/
theorem absSupply_walsh (hl : 4095 ≤ l) : AbsSupply (walshFamily hl) hl :=
  absSupply_walshFamily hl fun _ hh A => walsh_hP hl hh A


/-! ### Every layout -/

/-- The zero-seed identity family (used below the threshold `4095 ≤ l`). -/
noncomputable def unitFamily (l : ℕ) : SeedFamily l where
  r _ := 0
  V _ _ := 1
  V_mem _ _ := one_mem _

/-- **The family (A4) at every layout**: `walshFamily hl` for `4095 ≤ l`, and the zero-seed
identity family below the threshold. -/
noncomputable def walshFam (l : ℕ) : SeedFamily l :=
  if hl : 4095 ≤ l then walshFamily hl else unitFamily l

lemma walshFam_eq (hl : 4095 ≤ l) : walshFam l = walshFamily hl := by
  rw [walshFam, dif_pos hl]

/-- `AbsSupply` for `walshFam` when `l ≥ 4095`. At `l = 4094` the family is the identity fallback. -/
theorem absSupply_walshFam (l : ℕ) (hl : 4095 ≤ l) : AbsSupply (walshFam l) hl := by
  rw [walshFam_eq hl]
  exact absSupply_walsh hl

/-- With `hsel` the finite core yields `FixedAccuracyStatement`. For at least 4095 data
wires and targets of norm at most `2⁻¹⁰` this gives approximation and selection of `2^L`
programs with global modes. See the correspondence table in `docs/FORMALISATION.md`
for the separate hypotheses and costs of the common layout (`fixedAccuracyCommonLayoutStatement`),
arbitrary nonempty lists and mode tables (`binSelectStatement`), one-target construction
(`Algo.X.Paid.oneTarget`) and supplied-list compilation (`Algo.X.Paid.supplied_spec`). -/
theorem fixedAccuracy_of_walsh (Csel : ℝ)
    (hsel : SelectWith (finCore walshFam absSupply_walshFam) Csel) : FixedAccuracyStatement :=
  fixedAccuracy_of_finite walshFam absSupply_walshFam Csel hsel

end Round

end Graded
