import GradedSynthesis.Sec3.Spectral
import GradedSynthesis.Sec5.Blocks

/-!
# The two choices of Lemma 5.2 and their deterministic consequences

The data index is `X = Fin D × Y` (block index and inner index, `|Y| = b`, `z = Db`). Block row (or
column) `i` is the coordinate set `bset i`, and the cell `(i, l)` of `M` is `cell M i l`.

* `WTests γ A W`: the vector test for `W` on every eigenvector of `Aᴴ A` and every column block.
* `VTests γ K A W V`: for every column block `l`, with `A_l = A Wᴴ P_l`, the vector test for `V` on
  every eigenvector of `A_l A_lᴴ` and every row block. In addition, the subspace test
  `‖P_i V Π_l‖ ≤ K √(b/z)` on the range projection `Π_l` of `A_l A_lᴴ` (rank at most `b`).
* `block_bounds`: the tests imply, for every cell of `B = V A Wᴴ`,
  `‖B_{il}‖ ≤ K √(b/z) ‖A‖` and `‖B_{il}‖_F² ≤ (1+γ)² (b/z)² ‖A‖_F²`. These are Eqs. (91) and
  (92), since `b/z = 1/D`.
-/

open Matrix
open scoped Matrix.Norms.L2Operator ComplexOrder

set_option linter.unusedSectionVars false

namespace Graded.Sec3

variable {D : ℕ} {Y : Type} [Fintype Y] [DecidableEq Y]

/-- Block row (or column) `i`. -/
def bset (i : Fin D) : Finset (Fin D × Y) := Finset.univ.filter fun p => p.1 = i

lemma card_bset (i : Fin D) : (bset (Y := Y) i).card = Fintype.card Y := by
  rw [bset, ← Fintype.card_coe]
  exact Fintype.card_congr
    { toFun := fun p => p.1.2
      invFun := fun y => ⟨(i, y), by simp⟩
      left_inv := fun p => by
        obtain ⟨⟨j, y⟩, hp⟩ := p
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
        subst hp; rfl
      right_inv := fun y => rfl }

/-- The cell `(i, l)` of a matrix. -/
def cell (M : Matrix (Fin D × Y) (Fin D × Y) ℂ) (i l : Fin D) : Matrix Y Y ℂ :=
  Matrix.of fun y y' => M (i, y) (l, y')

/-- The coordinate embedding of block `i`. -/
def bemb' (i : Fin D) : Matrix (Fin D × Y) Y ℂ := Matrix.of fun p y => if p = (i, y) then 1 else 0

lemma bemb'_isometry (i : Fin D) : (bemb' (Y := Y) i)ᴴ * bemb' (Y := Y) i = 1 := by
  ext y y'
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, bemb', Matrix.of_apply]
  rw [Finset.sum_eq_single (i, y)]
  · by_cases h : y = y' <;> simp [h, Matrix.one_apply]
  · intro p _ hp; simp [hp]
  · simp

lemma cell_eq' (M : Matrix (Fin D × Y) (Fin D × Y) ℂ) (i l : Fin D) :
    cell M i l = (bemb' (Y := Y) i)ᴴ * M * bemb' (Y := Y) l := by
  ext y y'
  simp only [cell, Matrix.of_apply, Matrix.mul_apply, Matrix.conjTranspose_apply, bemb']
  simp [Finset.sum_ite_eq', Finset.sum_ite_eq, ite_mul, mul_ite]

lemma dproj_mul_bemb' (l : Fin D) : dproj (bset l) * bemb' (Y := Y) l = bemb' (Y := Y) l := by
  ext p y
  simp only [dproj, Matrix.diagonal_mul, bemb', Matrix.of_apply, bset, Finset.mem_filter,
    Finset.mem_univ, true_and]
  by_cases h : p = (l, y)
  · subst h; simp
  · simp only [h, if_false, mul_zero]

lemma cell_eq (M : Matrix (Fin D × Y) (Fin D × Y) ℂ) (i l : Fin D) :
    cell M i l = (bemb' (Y := Y) i)ᴴ * (dproj (bset i) * M * dproj (bset l)) *
      bemb' (Y := Y) l := by
  have h1 : (bemb' (Y := Y) i)ᴴ * dproj (bset i) = (bemb' (Y := Y) i)ᴴ := by
    rw [← dproj_conjTranspose, ← Matrix.conjTranspose_mul, dproj_mul_bemb']
  rw [cell_eq', ← Matrix.mul_assoc, ← Matrix.mul_assoc, h1, Matrix.mul_assoc _ (dproj (bset l)),
    dproj_mul_bemb']

lemma norm_cell_le (M : Matrix (Fin D × Y) (Fin D × Y) ℂ) (i l : Fin D) :
    ‖cell M i l‖ ≤ ‖dproj (bset i) * M * dproj (bset l)‖ := by
  rw [cell_eq]
  have h1 : ‖(bemb' (Y := Y) i)ᴴ‖ ≤ 1 := by
    rw [Matrix.l2_opNorm_conjTranspose]; exact Sec5.norm_le_one_of_isometry (bemb'_isometry i)
  have h2 : ‖bemb' (Y := Y) l‖ ≤ 1 := Sec5.norm_le_one_of_isometry (bemb'_isometry l)
  calc ‖(bemb' (Y := Y) i)ᴴ * (dproj (bset i) * M * dproj (bset l)) * bemb' (Y := Y) l‖
      ≤ ‖(bemb' (Y := Y) i)ᴴ‖ * ‖dproj (bset i) * M * dproj (bset l)‖ *
          ‖bemb' (Y := Y) l‖ :=
        (Matrix.l2_opNorm_mul _ _).trans (mul_le_mul_of_nonneg_right (Matrix.l2_opNorm_mul _ _)
          (norm_nonneg _))
    _ ≤ 1 * ‖dproj (bset i) * M * dproj (bset l)‖ * 1 := by gcongr
    _ = _ := by ring

lemma fnorm_cell_le (M : Matrix (Fin D × Y) (Fin D × Y) ℂ) (i l : Fin D) :
    fnorm (cell M i l) ^ 2 ≤ fnorm (dproj (bset i) * M * dproj (bset l)) ^ 2 := by
  rw [fnorm_sq, fnorm_sq]
  set G := dproj (bset i) * M * dproj (bset l) with hG
  have hent : ∀ y y' : Y, G (i, y) (l, y') = M (i, y) (l, y') := by
    intro y y'
    simp [hG, dproj, Matrix.mul_diagonal, Matrix.diagonal_mul, bset]
  have hnn : ∀ p q, 0 ≤ ‖G p q‖ ^ 2 := fun _ _ => sq_nonneg _
  calc ∑ y, ∑ y', ‖cell M i l y y'‖ ^ 2 = ∑ y, ∑ y', ‖G (i, y) (l, y')‖ ^ 2 := by
        simp only [cell, Matrix.of_apply, hent]
    _ ≤ ∑ y, ∑ q : Fin D × Y, ‖G (i, y) q‖ ^ 2 := by
        refine Finset.sum_le_sum fun y _ => ?_
        rw [Fintype.sum_prod_type]
        exact Finset.single_le_sum (f := fun j => ∑ y', ‖G (i, y) (j, y')‖ ^ 2)
          (fun _ _ => Finset.sum_nonneg fun _ _ => hnn _ _) (Finset.mem_univ l)
    _ ≤ ∑ p : Fin D × Y, ∑ q : Fin D × Y, ‖G p q‖ ^ 2 := by
        rw [Fintype.sum_prod_type]
        exact Finset.single_le_sum (f := fun j => ∑ y, ∑ q : Fin D × Y, ‖G (j, y) q‖ ^ 2)
          (fun _ _ => Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => hnn _ _)
          (Finset.mem_univ i)

/-! ### The tests -/

variable (A W V : Matrix (Fin D × Y) (Fin D × Y) ℂ)

/-- `Aᴴ A` is Hermitian. -/
lemma herm_conjT_mul_self : (Aᴴ * A).IsHermitian := (posSemidef_conjTranspose_mul_self A).isHermitian

/-- `A_l = A Wᴴ P_l`. -/
noncomputable def Acol (l : Fin D) : Matrix (Fin D × Y) (Fin D × Y) ℂ := A * Wᴴ * dproj (bset l)

lemma herm_Acol (l : Fin D) : (Acol A W l * (Acol A W l)ᴴ).IsHermitian :=
  (posSemidef_self_mul_conjTranspose _).isHermitian

/-- **The tests for `W`.** -/
def WTests (γ : ℝ) : Prop :=
  ∀ (ν : Fin D × Y) (l : Fin D),
    vstat (bset l) (eV (herm_conjT_mul_self A) ν) W ≤ (1 + γ) * (Fintype.card Y / (D * Fintype.card Y))

/-- **The tests for `V`.** -/
def VTests (γ K : ℝ) : Prop :=
  ∀ l : Fin D,
    (∀ (ν : Fin D × Y) (i : Fin D), vstat (bset i) (eV (herm_Acol A W l) ν) V ≤
      (1 + γ) * (Fintype.card Y / (D * Fintype.card Y))) ∧
    (∀ i : Fin D, ‖dproj (bset i) * V * rproj (herm_Acol A W l)‖ ≤
      K * Real.sqrt (Fintype.card Y / (D * Fintype.card Y)))

/-! ### Consequences -/

/-- The Frobenius estimate behind a family of vector tests: if `‖P_S U u_ν‖² ≤ s` for all
eigenvectors of a positive semidefinite `M`, then `∑_{c ∈ S} Re (U M Uᴴ)_{cc} ≤ s Re Tr M`. -/
lemma sum_diag_le {M : Matrix (Fin D × Y) (Fin D × Y) ℂ} (hP : M.PosSemidef)
    (U : Matrix (Fin D × Y) (Fin D × Y) ℂ) (S : Finset (Fin D × Y)) {s : ℝ}
    (hs : ∀ ν, vstat S (eV hP.isHermitian ν) U ≤ s) :
    ∑ c ∈ S, ((U * M * Uᴴ) c c).re ≤ s * (Matrix.trace M).re := by
  have hlam := hP.eigenvalues_nonneg
  calc ∑ c ∈ S, ((U * M * Uᴴ) c c).re
      = ∑ c ∈ S, ∑ ν, hP.isHermitian.eigenvalues ν * ‖(U *ᵥ eV hP.isHermitian ν) c‖ ^ 2 :=
        Finset.sum_congr rfl fun c _ => diag_conj_re hP.isHermitian U c
    _ = ∑ ν, hP.isHermitian.eigenvalues ν * vstat S (eV hP.isHermitian ν) U := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun ν _ => ?_
        rw [vstat, Finset.mul_sum]
    _ ≤ ∑ ν, hP.isHermitian.eigenvalues ν * s :=
        Finset.sum_le_sum fun ν _ => mul_le_mul_of_nonneg_left (hs ν) (hlam ν)
    _ = s * (Matrix.trace M).re := by
        rw [← Finset.sum_mul, sum_eig_eq, mul_comm]

lemma trace_conjT_mul_self_re (A : Matrix (Fin D × Y) (Fin D × Y) ℂ) :
    (Matrix.trace (Aᴴ * A)).re = fnorm A ^ 2 := (fnorm_sq_eq_trace A).symm

lemma trace_mul_conjT_self_re (A : Matrix (Fin D × Y) (Fin D × Y) ℂ) :
    (Matrix.trace (A * Aᴴ)).re = fnorm A ^ 2 := by
  have h := fnorm_sq_eq_trace Aᴴ
  rw [Matrix.conjTranspose_conjTranspose, fnorm_conjTranspose] at h
  exact h.symm

/-- **The block bounds** (Eqs. (91) and (92)). -/
theorem block_bounds {γ K : ℝ} (hγ : 0 ≤ γ) (hW : WTests A W γ) (hV : VTests A W V γ K)
    (hWu : W ∈ Matrix.unitaryGroup (Fin D × Y) ℂ) (i l : Fin D) :
    ‖cell (V * A * Wᴴ) i l‖ ≤ K * Real.sqrt (Fintype.card Y / (D * Fintype.card Y)) * ‖A‖ ∧
    fnorm (cell (V * A * Wᴴ) i l) ^ 2 ≤
      ((1 + γ) * (Fintype.card Y / (D * Fintype.card Y))) ^ 2 * fnorm A ^ 2 := by
  set s : ℝ := (1 + γ) * (Fintype.card Y / (D * Fintype.card Y)) with hs
  have hs0 : 0 ≤ s := by positivity
  set Al := Acol A W l with hAl
  have hblk : dproj (bset i) * (V * A * Wᴴ) * dproj (bset l) = dproj (bset i) * V * Al := by
    simp only [hAl, Acol, Matrix.mul_assoc]
  obtain ⟨hVvec, hVsub⟩ := hV l
  constructor
  · -- operator norm
    have hPr : rproj (herm_Acol A W l) * Al = Al :=
      rproj_mul_self_of_eq (herm_Acol A W l) rfl
    have hAl_le : ‖Al‖ ≤ ‖A‖ := by
      have h1 : ‖Wᴴ‖ ≤ 1 := by
        rw [Matrix.l2_opNorm_conjTranspose]; exact opNorm_le_one_of_unitary hWu
      have h2 : ‖dproj (bset (Y := Y) l)‖ ≤ 1 := by
        apply opNorm_le_of_sumSq zero_le_one
        intro v
        rw [one_pow, one_mul]
        refine Finset.sum_le_sum fun a _ => ?_
        simp only [dproj, Matrix.mulVec_diagonal]
        split_ifs <;> simp
      calc ‖Al‖ ≤ ‖A‖ * ‖Wᴴ‖ * ‖dproj (bset (Y := Y) l)‖ :=
            (Matrix.l2_opNorm_mul _ _).trans (mul_le_mul_of_nonneg_right
              (Matrix.l2_opNorm_mul _ _) (norm_nonneg _))
        _ ≤ ‖A‖ * 1 * 1 := by gcongr
        _ = ‖A‖ := by ring
    refine (norm_cell_le _ i l).trans ?_
    rw [hblk]
    calc ‖dproj (bset i) * V * Al‖ = ‖dproj (bset i) * V * rproj (herm_Acol A W l) * Al‖ := by
          rw [Matrix.mul_assoc (dproj (bset i) * V), hPr]
      _ ≤ ‖dproj (bset i) * V * rproj (herm_Acol A W l)‖ * ‖Al‖ := Matrix.l2_opNorm_mul _ _
      _ ≤ K * Real.sqrt (Fintype.card Y / (D * Fintype.card Y)) * ‖A‖ := by
          have hK := hVsub i
          have hK0 : 0 ≤ K * Real.sqrt (Fintype.card Y / (D * Fintype.card Y)) :=
            (norm_nonneg _).trans hK
          exact mul_le_mul hK hAl_le (norm_nonneg _) hK0
  · -- Frobenius norm
    refine (fnorm_cell_le _ i l).trans ?_
    rw [hblk]
    have hPl : (Al * Alᴴ).PosSemidef := posSemidef_self_mul_conjTranspose _
    have hPA : (Aᴴ * A).PosSemidef := posSemidef_conjTranspose_mul_self A
    have h1 : fnorm (dproj (bset i) * V * Al) ^ 2 ≤ s * fnorm Al ^ 2 := by
      rw [fnorm_sq_left_block, ← trace_mul_conjT_self_re]
      exact sum_diag_le hPl V (bset i) (fun ν => hVvec ν i)
    have h2 : fnorm Al ^ 2 ≤ s * fnorm A ^ 2 := by
      rw [hAl, Acol, fnorm_sq_right_block, ← trace_conjT_mul_self_re]
      exact sum_diag_le hPA W (bset l) (fun ν => hW ν l)
    calc fnorm (dproj (bset i) * V * Al) ^ 2 ≤ s * fnorm Al ^ 2 := h1
      _ ≤ s * (s * fnorm A ^ 2) := mul_le_mul_of_nonneg_left h2 hs0
      _ = s ^ 2 * fnorm A ^ 2 := by ring

end Graded.Sec3
