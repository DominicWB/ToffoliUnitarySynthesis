import GradedSynthesis.Sec3.Haar
import Mathlib.Algebra.Order.Chebyshev

/-!
# The test statistics of the balancing lemma as balanced polynomials

The balancing lemma here is that of the construction with a cubic amplification step
(docs/CUBIC_CONSTRUCTION.md).

* `isBP_vstat`: `q = ‖P_S V x‖²` is balanced of degree one with coefficient sum
  `|S| (∑ |x_j|)²`, so `q^m` is balanced of degree `m` (`isBP_vstat_pow`).
* The subspace statistic. Put `Y = P_S V Pr` for an orthogonal projection `Pr`, and
  `Z = P_S V Pr Vᴴ P_S = Y Yᴴ`. Then `Φ = ‖Z^{2^l}‖_F²` is balanced of degree `2^{l+1}`
  (`isBP_sstat`), and
  `‖Y‖^{2^{l+2}} ≤ Φ ≤ |S| ‖Y‖^{2^{l+2}}` (`sstat_ge`, `sstat_le`).
  This is the `C*` iteration `‖Z^{2^l}‖ = ‖Z‖^{2^l}` for Hermitian `Z`. It replaces the trace
  moment `Tr(P V T Vᴴ P)^k` of its description by a statistic with the same two-sided comparison.
-/

open Matrix MeasureTheory
open scoped Matrix.Norms.L2Operator

set_option linter.unusedSectionVars false

namespace Graded.Sec3

open BP

variable {X : Type} [Fintype X] [DecidableEq X]

/-! ### The vector statistic -/

lemma vstat_eq_conj (S : Finset X) (x : X → ℂ) (V : Matrix X X ℂ) :
    ((vstat S x V : ℝ) : ℂ) = ∑ i ∈ S, (V * Matrix.vecMulVec x (star x) * Vᴴ) i i := by
  unfold vstat
  push_cast
  refine Finset.sum_congr rfl fun i _ => ?_
  have e : (V * Matrix.vecMulVec x (star x) * Vᴴ) i i = (V *ᵥ x) i * star ((V *ᵥ x) i) := by
    simp only [Matrix.mul_apply, Matrix.vecMulVec_apply, Matrix.conjTranspose_apply,
      Matrix.mulVec, dotProduct, Pi.star_apply, star_sum, star_mul']
    rw [Finset.sum_mul_sum]
    simp only [Finset.sum_mul]
    conv_lhs => rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
    ring
  rw [e, Complex.star_def, Complex.mul_conj']

theorem isBP_vstat (S : Finset X) (x : X → ℂ) :
    IsBP (I := X) 1 (S.card * (∑ j, ‖x j‖) ^ 2) (fun V => ((vstat S x V : ℝ) : ℂ)) := by
  have h := IsBP.sum (I := X) S (t := 1)
    (F := fun i V => (V * Matrix.vecMulVec x (star x) * Vᴴ) i i)
    (Bs := fun _ => ∑ k, ∑ l, ‖Matrix.vecMulVec x (star x) k l‖)
    fun i _ => IsBP.conjEntry _ i i
  have hB : ∑ _i ∈ S, ∑ k, ∑ l, ‖Matrix.vecMulVec x (star x) k l‖ =
      S.card * (∑ j, ‖x j‖) ^ 2 := by
    rw [Finset.sum_const, nsmul_eq_mul, sq, Finset.sum_mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
    simp [Matrix.vecMulVec_apply]
  rw [hB] at h
  exact h.congr fun V => (vstat_eq_conj S x V).symm

theorem isBP_vstat_pow (S : Finset X) (x : X → ℂ) (m : ℕ) :
    IsBP (I := X) m ((S.card * (∑ j, ‖x j‖) ^ 2) ^ m)
      (fun V => ((vstat S x V ^ m : ℝ) : ℂ)) := by
  have h := (isBP_vstat S x).pow m
  rw [mul_one] at h
  exact h.congr fun V => by push_cast; rfl

/-- `(∑ |x_j|)² ≤ z` for a unit vector. -/
lemma sum_norm_sq_le (x : X → ℂ) (hx : ∑ j, ‖x j‖ ^ 2 = 1) :
    (∑ j, ‖x j‖) ^ 2 ≤ Fintype.card X := by
  have := sq_sum_le_card_mul_sum_sq (s := (Finset.univ : Finset X)) (f := fun j => ‖x j‖)
  simpa [hx] using this

/-! ### The subspace statistic -/

/-- `V ↦ V H Vᴴ` is a balanced matrix polynomial of degree one. -/
lemma isBPM_conj (H : Matrix X X ℂ) :
    IsBPM (I := X) (n := X) 1 (Fintype.card X * ∑ k, ∑ l, ‖H k l‖) (fun V => V * H * Vᴴ) := by
  refine ⟨by positivity, fun _ _ => ∑ k, ∑ l, ‖H k l‖, fun i j => IsBP.conjEntry H i j,
    fun i => ?_, fun j => ?_⟩ <;> simp

/-- `IsBPM` is closed under powers. -/
lemma isBPM_pow {t : ℕ} {c : ℝ} {A : Matrix X X ℂ → Matrix X X ℂ} (hA : IsBPM (I := X) t c A) :
    ∀ j : ℕ, IsBPM (I := X) (j * t) (c ^ j) (fun V => A V ^ j)
  | 0 => by simpa using (IsBPM.one (I := X) (n := X))
  | j + 1 => by
    have := (isBPM_pow hA j).mul hA
    refine (this.mono' (by ring_nf; omega) (by ring_nf; exact le_rfl)).congr fun V => ?_
    rw [pow_succ]

/-- `Z = P_S V Pr Vᴴ P_S`. -/
noncomputable def zstat (S : Finset X) (Pr : Matrix X X ℂ) (V : Matrix X X ℂ) : Matrix X X ℂ :=
  dproj S * V * Pr * Vᴴ * dproj S

lemma zstat_eq_mask (S : Finset X) (Pr V : Matrix X X ℂ) :
    zstat S Pr V = Matrix.of fun i j => if i ∈ S ∧ j ∈ S then (V * Pr * Vᴴ) i j else 0 := by
  have e : zstat S Pr V = dproj S * (V * Pr * Vᴴ) * dproj S := by
    simp only [zstat, Matrix.mul_assoc]
  rw [e]
  ext i j
  simp only [dproj, Matrix.mul_diagonal, Matrix.diagonal_mul, Matrix.of_apply]
  by_cases h1 : i ∈ S <;> by_cases h2 : j ∈ S <;> simp [h1, h2]

/-- The statistic `Φ = ‖Z^{2^l}‖_F²`. -/
noncomputable def sstat (S : Finset X) (Pr : Matrix X X ℂ) (l : ℕ) (V : Matrix X X ℂ) : ℝ :=
  fnorm (zstat S Pr V ^ 2 ^ l) ^ 2

theorem isBP_sstat (S : Finset X) (Pr : Matrix X X ℂ) (l : ℕ) :
    IsBP (I := X) (2 ^ l + 2 ^ l)
      (Fintype.card X * (Fintype.card X * ∑ k, ∑ m, ‖Pr k m‖) ^ (2 * 2 ^ l))
      (fun V => ((sstat S Pr l V : ℝ) : ℂ)) := by
  have hZ : IsBPM (I := X) (n := X) 1 (Fintype.card X * ∑ k, ∑ m, ‖Pr k m‖) (zstat S Pr) :=
    ((isBPM_conj Pr).mask (fun i j => i ∈ S ∧ j ∈ S)).congr fun V => (zstat_eq_mask S Pr V).symm
  have hP := isBPM_pow hZ (2 ^ l)
  rw [mul_one] at hP
  have hs := hP.sumSq
  rw [← pow_mul, mul_comm (2 ^ l) 2] at hs
  refine hs.congr fun V => ?_
  unfold sstat
  rw [fnorm_sq]
  push_cast
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [Complex.star_def, Complex.mul_conj']

lemma sstat_nonneg (S : Finset X) (Pr : Matrix X X ℂ) (l : ℕ) (V : Matrix X X ℂ) :
    0 ≤ sstat S Pr l V := sq_nonneg _

/-- `‖Z^{2^l}‖ = ‖Z‖^{2^l}` for Hermitian `Z`. -/
lemma norm_pow_two_pow {Z : Matrix X X ℂ} (hZ : Zᴴ = Z) :
    ∀ l : ℕ, ‖Z ^ 2 ^ l‖ = ‖Z‖ ^ 2 ^ l
  | 0 => by simp
  | l + 1 => by
    have hH : (Z ^ 2 ^ l)ᴴ = Z ^ 2 ^ l := by rw [Matrix.conjTranspose_pow, hZ]
    have e : Z ^ 2 ^ (l + 1) = (Z ^ 2 ^ l)ᴴ * Z ^ 2 ^ l := by
      rw [hH, ← pow_add, pow_succ, mul_two]
    rw [e, Matrix.l2_opNorm_conjTranspose_mul_self, norm_pow_two_pow hZ l, ← pow_add, pow_succ,
      mul_two]

/-- Rows of a matrix outside `S` vanish: `‖M‖_F² ≤ |S| ‖M‖²`. -/
lemma fnorm_sq_le_rows (S : Finset X) (M : Matrix X X ℂ) (hM : ∀ i ∉ S, ∀ j, M i j = 0) :
    fnorm M ^ 2 ≤ S.card * ‖M‖ ^ 2 := by
  rw [fnorm_sq]
  have hrow : ∀ i, ∑ j, ‖M i j‖ ^ 2 ≤ ‖M‖ ^ 2 := by
    intro i
    have h := sumSq_mulVec_le Mᴴ (Pi.single i 1)
    rw [Matrix.l2_opNorm_conjTranspose] at h
    have e1 : ∑ j, ‖(Mᴴ *ᵥ Pi.single i 1) j‖ ^ 2 = ∑ j, ‖M i j‖ ^ 2 := by
      refine Finset.sum_congr rfl fun j _ => ?_
      simp [Matrix.mulVec_single, Matrix.conjTranspose_apply]
    have e2 : ∑ k, ‖(Pi.single i (1 : ℂ) : X → ℂ) k‖ ^ 2 = 1 := by
      rw [Finset.sum_eq_single i]
      · simp
      · intro k _ hk; simp [Pi.single_apply, hk]
      · simp
    rw [e1, e2, mul_one] at h
    exact h
  calc ∑ i, ∑ j, ‖M i j‖ ^ 2 = ∑ i ∈ S, ∑ j, ‖M i j‖ ^ 2 := by
        rw [← Finset.sum_subset (Finset.subset_univ S)]
        intro i _ hi
        exact Finset.sum_eq_zero fun j _ => by rw [hM i hi j]; simp
    _ ≤ ∑ _i ∈ S, ‖M‖ ^ 2 := Finset.sum_le_sum fun i _ => hrow i
    _ = S.card * ‖M‖ ^ 2 := by rw [Finset.sum_const, nsmul_eq_mul]

/-- `Z = Y Yᴴ` for `Y = P_S V Pr` and an orthogonal projection `Pr`. -/
lemma zstat_eq (S : Finset X) {Pr : Matrix X X ℂ} (hPr : Pr * Pr = Pr) (hPrh : Prᴴ = Pr)
    (V : Matrix X X ℂ) :
    zstat S Pr V = (dproj S * V * Pr) * (dproj S * V * Pr)ᴴ := by
  have hd : (dproj S)ᴴ = dproj S := by
    simp only [dproj, Matrix.diagonal_conjTranspose]
    congr 1; funext a; by_cases h : a ∈ S <;> simp [h]
  rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, hPrh, hd, zstat]
  simp only [Matrix.mul_assoc]
  rw [← Matrix.mul_assoc Pr Pr, hPr]

lemma sstat_ge (S : Finset X) {Pr : Matrix X X ℂ} (hPr : Pr * Pr = Pr) (hPrh : Prᴴ = Pr) (l : ℕ)
    (V : Matrix X X ℂ) :
    ‖dproj S * V * Pr‖ ^ 2 ^ (l + 2) ≤ sstat S Pr l V := by
  set Y := dproj S * V * Pr
  have hZ : zstat S Pr V = Y * Yᴴ := zstat_eq S hPr hPrh V
  have hZh : (zstat S Pr V)ᴴ = zstat S Pr V := by
    rw [hZ, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
  have hnZ : ‖zstat S Pr V‖ = ‖Y‖ ^ 2 := by
    rw [hZ, norm_mul_conjTranspose_self, sq]
  have h1 := norm_pow_two_pow hZh l
  have h2 := Net.norm_le_fnorm (zstat S Pr V ^ 2 ^ l)
  unfold sstat
  calc ‖Y‖ ^ 2 ^ (l + 2) = ‖zstat S Pr V ^ 2 ^ l‖ ^ 2 := by
        rw [h1, hnZ, ← pow_mul, ← pow_mul]
        congr 1
        rw [pow_add, pow_succ]; ring
    _ ≤ fnorm (zstat S Pr V ^ 2 ^ l) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h2 2

lemma sstat_le (S : Finset X) {Pr : Matrix X X ℂ} (hPr : Pr * Pr = Pr) (hPrh : Prᴴ = Pr) (l : ℕ)
    (V : Matrix X X ℂ) :
    sstat S Pr l V ≤ S.card * ‖dproj S * V * Pr‖ ^ 2 ^ (l + 2) := by
  set Y := dproj S * V * Pr
  have hZ : zstat S Pr V = Y * Yᴴ := zstat_eq S hPr hPrh V
  have hZh : (zstat S Pr V)ᴴ = zstat S Pr V := by
    rw [hZ, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
  have hnZ : ‖zstat S Pr V‖ = ‖Y‖ ^ 2 := by
    rw [hZ, norm_mul_conjTranspose_self, sq]
  have h1 := norm_pow_two_pow hZh l
  -- rows outside `S` vanish
  have hrows : ∀ i ∉ S, ∀ j, (zstat S Pr V ^ 2 ^ l) i j = 0 := by
    intro i hi j
    obtain ⟨r, hr⟩ : ∃ r, 2 ^ l = r + 1 := ⟨2 ^ l - 1, by have := Nat.one_le_two_pow (n := l); omega⟩
    rw [hr, pow_succ', Matrix.mul_apply]
    refine Finset.sum_eq_zero fun k _ => ?_
    rw [zstat_eq_mask]
    simp [hi]
  unfold sstat
  calc fnorm (zstat S Pr V ^ 2 ^ l) ^ 2 ≤ S.card * ‖zstat S Pr V ^ 2 ^ l‖ ^ 2 :=
        fnorm_sq_le_rows S _ hrows
    _ = S.card * ‖Y‖ ^ 2 ^ (l + 2) := by
        rw [h1, hnZ, ← pow_mul, ← pow_mul]
        congr 2
        rw [pow_add, pow_succ]; ring

end Graded.Sec3
