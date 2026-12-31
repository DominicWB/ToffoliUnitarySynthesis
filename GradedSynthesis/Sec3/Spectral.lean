import GradedSynthesis.Sec3.Stats
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.LinearAlgebra.Matrix.Rank

/-!
# Spectral facts for the two choices of Lemma 5.2

For a positive semidefinite `M = U diag(λ) Uᴴ` (Mathlib's spectral theorem):

* `diag_conj_re`: `Re (W M Wᴴ)_{cc} = ∑_ν λ_ν |(W u_ν)_c|²`, where `u_ν` are the columns of `U`.
  Summed over a coordinate block this is `∑_ν λ_ν q_ν`, a combination of vector statistics.
* `sum_eig_eq`: `∑_ν λ_ν = Tr M`.
* `rproj`: the projection `Π = U diag(1_{λ≠0}) Uᴴ` onto the range of `M`. For `M = BBᴴ` it
  satisfies `Π B = B` (`rproj_mul_self`), and `#{λ ≠ 0} ≤ rank B` (`card_support_le`).
-/

open Matrix
open scoped Matrix.Norms.L2Operator ComplexOrder

set_option linter.unusedSectionVars false

namespace Graded.Sec3

variable {X : Type} [Fintype X] [DecidableEq X]

section Spec

variable {M : Matrix X X ℂ} (hM : M.IsHermitian)

/-- The unitary of eigenvectors. -/
noncomputable def eU : Matrix X X ℂ := (hM.eigenvectorUnitary : Matrix X X ℂ)

lemma eU_mem : eU hM ∈ Matrix.unitaryGroup X ℂ := (hM.eigenvectorUnitary).2

lemma eU_conj_mul_self : (eU hM)ᴴ * eU hM = 1 := by
  have := (Matrix.mem_unitaryGroup_iff').1 (eU_mem hM)
  rwa [Matrix.star_eq_conjTranspose] at this

lemma eU_mul_conj_self : eU hM * (eU hM)ᴴ = 1 := by
  have := (Matrix.mem_unitaryGroup_iff).1 (eU_mem hM)
  rwa [Matrix.star_eq_conjTranspose] at this

/-- The eigenvalues as a complex diagonal. -/
noncomputable def eD : Matrix X X ℂ := Matrix.diagonal (RCLike.ofReal ∘ hM.eigenvalues)

lemma eD_eq : eD hM = Matrix.diagonal fun ν => ((hM.eigenvalues ν : ℝ) : ℂ) := rfl

lemma spec_eq : M = eU hM * eD hM * (eU hM)ᴴ := by
  have h := hM.spectral_theorem
  simp only [Unitary.conjStarAlgAut_apply] at h
  rw [eU, eD, ← Matrix.star_eq_conjTranspose]
  exact h

/-- The `ν`-th eigenvector. -/
noncomputable def eV (ν : X) : X → ℂ := fun a => eU hM a ν

lemma sumSq_eV (ν : X) : ∑ a, ‖eV hM ν a‖ ^ 2 = 1 := by
  have h := congrFun (congrFun (eU_conj_mul_self hM) ν) ν
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply_eq] at h
  have h' : ((∑ a, ‖eV hM ν a‖ ^ 2 : ℝ) : ℂ) = 1 := by
    rw [← h]
    push_cast
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [eV, mul_comm, Complex.star_def, Complex.mul_conj']
  exact_mod_cast h'

/-- `Re (W M Wᴴ)_{cc} = ∑_ν λ_ν |(W u_ν)_c|²`. -/
lemma diag_conj_re (W : Matrix X X ℂ) (c : X) :
    ((W * M * Wᴴ) c c).re = ∑ ν, hM.eigenvalues ν * ‖(W *ᵥ eV hM ν) c‖ ^ 2 := by
  have e : W * M * Wᴴ = (W * eU hM) * eD hM * (W * eU hM)ᴴ := by
    conv_lhs => rw [spec_eq hM]
    simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]
  rw [e]
  have hent : ((W * eU hM) * eD hM * (W * eU hM)ᴴ) c c =
      ∑ ν, (W * eU hM) c ν * ((hM.eigenvalues ν : ℝ) : ℂ) * star ((W * eU hM) c ν) := by
    rw [Matrix.mul_apply]
    refine Finset.sum_congr rfl fun ν _ => ?_
    rw [eD_eq, Matrix.mul_diagonal, Matrix.conjTranspose_apply]
  rw [hent, Complex.re_sum]
  refine Finset.sum_congr rfl fun ν _ => ?_
  have hw : (W * eU hM) c ν = (W *ᵥ eV hM ν) c := by
    simp [Matrix.mul_apply, Matrix.mulVec, dotProduct, eV]
  rw [hw, mul_comm ((W *ᵥ eV hM ν) c), mul_assoc, Complex.star_def, Complex.mul_conj']
  rw [show ((‖(W *ᵥ eV hM ν) c‖ : ℂ) ^ 2) = ((‖(W *ᵥ eV hM ν) c‖ ^ 2 : ℝ) : ℂ) by push_cast; rfl,
    ← Complex.ofReal_mul, Complex.ofReal_re]

/-- `∑_ν λ_ν = Re Tr M`. -/
lemma sum_eig_eq : ∑ ν, hM.eigenvalues ν = (Matrix.trace M).re := by
  rw [hM.trace_eq_sum_eigenvalues, Complex.re_sum]
  simp

end Spec

/-! ### Frobenius norms as traces -/

lemma fnorm_sq_eq_trace (A : Matrix X X ℂ) : fnorm A ^ 2 = (Matrix.trace (Aᴴ * A)).re := by
  rw [fnorm_sq, Matrix.trace, Complex.re_sum, Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [Matrix.diag_apply, Matrix.mul_apply, Matrix.conjTranspose_apply, Complex.re_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [mul_comm, Complex.star_def, Complex.mul_conj', ← Complex.ofReal_pow, Complex.ofReal_re]

/-- `‖A Wᴴ P_S‖_F² = ∑_{c ∈ S} Re (W Aᴴ A Wᴴ)_{cc}`. -/
lemma fnorm_sq_right_block (A W : Matrix X X ℂ) (S : Finset X) :
    fnorm (A * Wᴴ * dproj S) ^ 2 = ∑ c ∈ S, ((W * (Aᴴ * A) * Wᴴ) c c).re := by
  rw [fnorm_sq, Finset.sum_comm]
  rw [← Finset.sum_subset (Finset.subset_univ S)]
  · refine Finset.sum_congr rfl fun c hc => ?_
    have e : (W * (Aᴴ * A) * Wᴴ) c c = ∑ a, star ((A * Wᴴ) a c) * (A * Wᴴ) a c := by
      have : W * (Aᴴ * A) * Wᴴ = (A * Wᴴ)ᴴ * (A * Wᴴ) := by
        simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
      rw [this, Matrix.mul_apply]
      simp [Matrix.conjTranspose_apply]
    rw [e, Complex.re_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    have h1 : (A * Wᴴ * dproj S) a c = (A * Wᴴ) a c := by
      simp [dproj, Matrix.mul_diagonal, hc]
    rw [h1, mul_comm, Complex.star_def, Complex.mul_conj', ← Complex.ofReal_pow,
      Complex.ofReal_re]
  · intro c _ hc
    refine Finset.sum_eq_zero fun a _ => ?_
    simp [dproj, Matrix.mul_diagonal, hc]

/-- `‖P_S V B‖_F² = ∑_{a ∈ S} Re (V B Bᴴ Vᴴ)_{aa}`. -/
lemma fnorm_sq_left_block (V B : Matrix X X ℂ) (S : Finset X) :
    fnorm (dproj S * V * B) ^ 2 = ∑ a ∈ S, ((V * (B * Bᴴ) * Vᴴ) a a).re := by
  rw [fnorm_sq]
  rw [← Finset.sum_subset (Finset.subset_univ S)]
  · refine Finset.sum_congr rfl fun a ha => ?_
    have e : (V * (B * Bᴴ) * Vᴴ) a a = ∑ c, (V * B) a c * star ((V * B) a c) := by
      have : V * (B * Bᴴ) * Vᴴ = (V * B) * (V * B)ᴴ := by
        simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]
      rw [this, Matrix.mul_apply]
      simp [Matrix.conjTranspose_apply]
    rw [e, Complex.re_sum]
    refine Finset.sum_congr rfl fun c _ => ?_
    have h1 : (dproj S * V * B) a c = (V * B) a c := by
      rw [show dproj S * V * B = dproj S * (V * B) by rw [Matrix.mul_assoc]]
      simp [dproj, Matrix.diagonal_mul, ha]
    rw [h1, Complex.star_def, Complex.mul_conj', ← Complex.ofReal_pow, Complex.ofReal_re]
  · intro a _ ha
    refine Finset.sum_eq_zero fun c _ => ?_
    rw [show dproj S * V * B = dproj S * (V * B) by rw [Matrix.mul_assoc]]
    simp [dproj, Matrix.diagonal_mul, ha]

/-! ### The range projection -/

section Range

variable {M : Matrix X X ℂ} (hM : M.IsHermitian)

/-- The support of the spectrum. -/
noncomputable def esupp : Finset X := Finset.univ.filter fun ν => hM.eigenvalues ν ≠ 0

/-- The range projection `Π = U diag(1_{λ≠0}) Uᴴ`. -/
noncomputable def rproj : Matrix X X ℂ := eU hM * dproj (esupp hM) * (eU hM)ᴴ

lemma dproj_mul_self (T : Finset X) : dproj T * dproj T = dproj T := by
  simp only [dproj, Matrix.diagonal_mul_diagonal]
  congr 1; funext a; split_ifs <;> simp

lemma dproj_conjTranspose (T : Finset X) : (dproj T)ᴴ = dproj T := by
  simp only [dproj, Matrix.diagonal_conjTranspose]
  congr 1; funext a; by_cases h : a ∈ T <;> simp [h]

lemma rproj_mul_self : rproj hM * rproj hM = rproj hM := by
  unfold rproj
  calc eU hM * dproj (esupp hM) * (eU hM)ᴴ * (eU hM * dproj (esupp hM) * (eU hM)ᴴ)
      = eU hM * dproj (esupp hM) * ((eU hM)ᴴ * eU hM) * dproj (esupp hM) * (eU hM)ᴴ := by
        simp only [Matrix.mul_assoc]
    _ = _ := by rw [eU_conj_mul_self, Matrix.mul_one, Matrix.mul_assoc (eU hM),
          dproj_mul_self]

lemma rproj_conjTranspose : (rproj hM)ᴴ = rproj hM := by
  unfold rproj
  rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
    dproj_conjTranspose, Matrix.mul_assoc]

/-- `(1 − Π) M (1 − Π) = 0`. -/
lemma compl_rproj_conj : (1 - rproj hM) * M * (1 - rproj hM) = 0 := by
  have e1 : 1 - rproj hM = eU hM * (1 - dproj (esupp hM)) * (eU hM)ᴴ := by
    rw [rproj, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, eU_mul_conj_self]
  conv_lhs => enter [1, 2]; rw [spec_eq hM]
  rw [e1]
  have e2 : eU hM * (1 - dproj (esupp hM)) * (eU hM)ᴴ * (eU hM * eD hM * (eU hM)ᴴ) *
      (eU hM * (1 - dproj (esupp hM)) * (eU hM)ᴴ) =
      eU hM * ((1 - dproj (esupp hM)) * eD hM * (1 - dproj (esupp hM))) * (eU hM)ᴴ := by
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc (eU hM)ᴴ (eU hM), eU_conj_mul_self, Matrix.one_mul,
      ← Matrix.mul_assoc (eU hM)ᴴ (eU hM), eU_conj_mul_self, Matrix.one_mul]
  rw [e2]
  have e3 : (1 - dproj (esupp hM)) * eD hM * (1 - dproj (esupp hM)) = 0 := by
    rw [eD_eq, dproj, ← Matrix.diagonal_one, Matrix.diagonal_sub, Matrix.diagonal_mul_diagonal,
      Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_zero]
    congr 1
    funext ν
    simp only [esupp, Finset.mem_filter, Finset.mem_univ, true_and, Pi.zero_apply]
    by_cases h : hM.eigenvalues ν = 0 <;> simp [h]
  rw [e3, Matrix.mul_zero, Matrix.zero_mul]

/-- For `M = B Bᴴ`: `Π B = B`. -/
lemma rproj_mul_self_of_eq {B : Matrix X X ℂ} (hB : M = B * Bᴴ) : rproj hM * B = B := by
  have h : (1 - rproj hM) * (B * Bᴴ) * (1 - rproj hM) = 0 := by
    rw [← hB]; exact compl_rproj_conj hM
  have h2 : ((1 - rproj hM) * B) * ((1 - rproj hM) * B)ᴴ = 0 := by
    rw [Matrix.conjTranspose_mul, ← h]
    have : (1 - rproj hM)ᴴ = 1 - rproj hM := by
      rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_one, rproj_conjTranspose]
    rw [this]; simp only [Matrix.mul_assoc]
  have h3 : ((1 - rproj hM) * B)ᴴ = 0 := by
    have := (Matrix.conjTranspose_mul_self_eq_zero (A := ((1 - rproj hM) * B)ᴴ)).1
    apply this
    rw [Matrix.conjTranspose_conjTranspose]; exact h2
  have h4 : (1 - rproj hM) * B = 0 := by
    rw [← Matrix.conjTranspose_conjTranspose ((1 - rproj hM) * B), h3, Matrix.conjTranspose_zero]
  rw [Matrix.sub_mul, Matrix.one_mul, sub_eq_zero] at h4
  exact h4.symm

/-- `#{λ ≠ 0} = rank M`. -/
lemma card_esupp_eq_rank : (esupp hM).card = M.rank := by
  have hdet : IsUnit (eU hM).det := by
    have := Matrix.det_of_mem_unitary (eU_mem hM)
    exact isUnit_iff_ne_zero.2 (by
      intro h0
      have h1 := congrArg Matrix.det (eU_conj_mul_self hM)
      rw [Matrix.det_mul, Matrix.det_conjTranspose, h0, mul_zero, Matrix.det_one] at h1
      exact zero_ne_one h1)
  have hdet' : IsUnit (eU hM)ᴴ.det := by
    rw [Matrix.det_conjTranspose]; exact hdet.star
  conv_rhs => rw [spec_eq hM]
  rw [Matrix.rank_mul_eq_left_of_isUnit_det _ _ hdet',
    Matrix.rank_mul_eq_right_of_isUnit_det _ _ hdet, eD, Matrix.rank_diagonal]
  rw [esupp, ← Fintype.card_subtype]
  exact Fintype.card_congr (Equiv.subtypeEquivRight fun ν => by simp)

/-- For `M = B Bᴴ`, `#{λ ≠ 0} ≤ rank B`. -/
lemma card_esupp_le {B : Matrix X X ℂ} (hB : M = B * Bᴴ) : (esupp hM).card ≤ B.rank := by
  rw [card_esupp_eq_rank, hB, Matrix.rank_self_mul_conjTranspose]

end Range

/-- The rank of `A Wᴴ P_S` is at most `|S|`. -/
lemma rank_mul_dproj_le (A : Matrix X X ℂ) (S : Finset X) : (A * dproj S).rank ≤ S.card := by
  refine (Matrix.rank_mul_le_right _ _).trans (le_of_eq ?_)
  rw [dproj, Matrix.rank_diagonal, ← Fintype.card_coe]
  exact Fintype.card_congr (Equiv.subtypeEquivRight fun a => by simp)

end Graded.Sec3
