import GradedSynthesis.Sec4.Dimensions
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr

/-!
# The scales of the recursion (Sections 5.1–5.3)

For split exponents `u_j = log₂ D_j` and colour exponents `f_j = ff (u_j)`:

* `Depth.Dd u j = 2^{u_j}`, `Depth.sg u j = σ_j = s_j / √D_j`, `Depth.al u j = α_j = s_j / (4 D_j)`
  and `Depth.rr u j = r_j = 1 + log₂ s_j` (Eq. (94) and Sections 5.1–5.2);
* `Depth.aa u j = a_j` and `Depth.lam u j = λ_j` (Eqs. (98) and (99)): `a₀ = λ₀ = c = 2^{-10}`,
  `a_{j+1} = (64/σ_j) a_j` and `λ_{j+1} = (4/σ_j) λ_j`; `aa_eq`: `a_j = 16^j λ_j`; `al_mul`:
  `α_j √D_j λ_{j+1} = λ_j`;
* `Depth.del u j = δ_j = (256/105) (5/2)^5 r_j^4 a_j^5` and `Depth.tt u j = t_j = δ_j / λ_j`
  (Eq. (113)).

For exponents with the ratio bounds `Depth.Ratios` of Lemma 5.3:

* `sg_lower`, `sg_upper`: `2^8 D_j^{1/7} ≤ σ_j < 2^9 D_j^{1/7}`, stated for seventh powers;
* `rr_aa_le`: `5 r_j a_j ≤ 1/2`;
* `tt_succ_le`: `√D_j t_{j+1} ≤ t_j / 2` (Eq. (129)); `tt_le`: `2 t_j ≤ 1/8`;
* `tsum_le`: `∑_{j=w}^{k} √(z_w/z_j) t_j ≤ 2 t_w ≤ 1/8` (Eq. (132)), the sum in the nested form
  `T_w = t_w + √D_w T_{w+1}`;
* `envelope_factor_le`: the Frobenius envelope factor `(1 + 1/n)^j ≤ 2` for `j ≤ k + 1`
  (Eqs. (101) and (126));
* `lam_pow_le`, `le_lam_pow`: the size of the leaf scale `λ = λ_{k+1}`;
* `mass_small`: `(2√2 + 1/32) b^{3/2} λ < 1`, the last inequality of Eq. (136).
-/

namespace Graded

namespace Depth

open Finset

variable (u : ℕ → ℕ)

/-- `D_j = 2^{u_j}`. -/
noncomputable def Dd (j : ℕ) : ℝ := 2 ^ u j

/-- `s_j = 2^{f_j}`, the number of colours. -/
noncomputable def ss (j : ℕ) : ℝ := 2 ^ ff (u j)

/-- `σ_j = s_j / √D_j`. -/
noncomputable def sg (j : ℕ) : ℝ := ss u j / Real.sqrt (Dd u j)

/-- `α_j = s_j / (4 D_j)`. -/
noncomputable def al (j : ℕ) : ℝ := ss u j / (4 * Dd u j)

/-- `r_j = 1 + log₂ s_j`. -/
def rr (j : ℕ) : ℕ := 1 + ff (u j)

/-- The operator envelope `a_j`: `a₀ = 2^{-10}`, `a_{j+1} = (64/σ_j) a_j`. -/
noncomputable def aa : ℕ → ℝ
  | 0 => 2⁻¹ ^ 10
  | j + 1 => 64 / sg u j * aa j

/-- The Frobenius envelope `λ_j`: `λ₀ = 2^{-10}`, `λ_{j+1} = (4/σ_j) λ_j`. -/
noncomputable def lam : ℕ → ℝ
  | 0 => 2⁻¹ ^ 10
  | j + 1 => 4 / sg u j * lam j

/-- The local error allowance `δ_j = (256/105) (5/2)^5 r_j^4 a_j^5`. -/
noncomputable def del (j : ℕ) : ℝ := 256 / 105 * (5 / 2) ^ 5 * (rr u j : ℝ) ^ 4 * aa u j ^ 5

/-- `t_j = δ_j / λ_j`. -/
noncomputable def tt (j : ℕ) : ℝ := del u j / lam u j

lemma Dd_pos (j : ℕ) : 0 < Dd u j := by unfold Dd; positivity
lemma ss_pos (j : ℕ) : 0 < ss u j := by unfold ss; positivity
lemma sqrtD_pos (j : ℕ) : 0 < Real.sqrt (Dd u j) := Real.sqrt_pos.2 (Dd_pos u j)
lemma sg_pos (j : ℕ) : 0 < sg u j := div_pos (ss_pos u j) (sqrtD_pos u j)
lemma al_pos (j : ℕ) : 0 < al u j := div_pos (ss_pos u j) (by have := Dd_pos u j; positivity)

lemma aa_pos (j : ℕ) : 0 < aa u j := by
  induction j with
  | zero => simp only [aa]; positivity
  | succ j ih => simp only [aa]; have := sg_pos u j; positivity

lemma lam_pos (j : ℕ) : 0 < lam u j := by
  induction j with
  | zero => simp only [lam]; positivity
  | succ j ih => simp only [lam]; have := sg_pos u j; positivity

lemma rr_pos (j : ℕ) : (0 : ℝ) < rr u j := by unfold rr; positivity

lemma del_pos (j : ℕ) : 0 < del u j := by
  have h1 := rr_pos u j
  have h2 := aa_pos u j
  unfold del
  positivity

lemma tt_pos (j : ℕ) : 0 < tt u j := div_pos (del_pos u j) (lam_pos u j)

/-- `a_j = 16^j λ_j`. -/
lemma aa_eq (j : ℕ) : aa u j = 16 ^ j * lam u j := by
  induction j with
  | zero => simp [aa, lam]
  | succ j ih => simp only [aa, lam, ih]; ring

lemma lam_le_aa (j : ℕ) : lam u j ≤ aa u j := by
  rw [aa_eq]
  have h1 := lam_pos u j
  have h2 : (1 : ℝ) ≤ 16 ^ j := one_le_pow₀ (by norm_num)
  nlinarith

lemma sqrtD_mul_self (j : ℕ) : Real.sqrt (Dd u j) * Real.sqrt (Dd u j) = Dd u j :=
  Real.mul_self_sqrt (Dd_pos u j).le

/-- `α_j √D_j λ_{j+1} = λ_j` (by Eq. (99)). -/
lemma al_mul (j : ℕ) : al u j * Real.sqrt (Dd u j) * lam u (j + 1) = lam u j := by
  have h1 := sqrtD_pos u j
  have h2 := ss_pos u j
  have h3 := Dd_pos u j
  simp only [al, lam, sg]
  rw [show (4 : ℝ) / (ss u j / Real.sqrt (Dd u j)) = 4 * Real.sqrt (Dd u j) / ss u j by
    field_simp]
  field_simp
  rw [Real.sq_sqrt h3.le]

/-- `α_j √D_j = σ_j / 4`. -/
lemma al_mul_sqrt (j : ℕ) : al u j * Real.sqrt (Dd u j) = sg u j / 4 := by
  have h1 := sqrtD_pos u j
  have h3 := Dd_pos u j
  simp only [al, sg]
  rw [div_mul_eq_mul_div, div_div, div_eq_div_iff (by positivity) (by positivity)]
  linear_combination (4 * ss u j) * sqrtD_mul_self u j

/-! ### Two-sided bounds on `σ_j` -/

lemma sg_sq (j : ℕ) : sg u j ^ 2 = 2 ^ (2 * ff (u j)) / 2 ^ u j := by
  unfold sg
  rw [div_pow, Real.sq_sqrt (Dd_pos u j).le]
  simp only [ss, Dd]
  rw [← pow_mul, mul_comm]

/-- `σ_j ≥ 2^8 D_j^{1/7}`, stated for seventh powers. -/
lemma sg_lower (j : ℕ) : (2 : ℝ) ^ (56 + u j) ≤ sg u j ^ 7 := by
  have hs := (sg_pos u j).le
  have h : ((2 : ℝ) ^ (56 + u j)) ^ 2 ≤ (sg u j ^ 7) ^ 2 := by
    rw [← pow_mul (sg u j) 7 2, mul_comm 7 2, pow_mul (sg u j), sg_sq, div_pow,
      le_div_iff₀ (by positivity),
      ← pow_mul, ← pow_mul, ← pow_mul, ← pow_add]
    apply pow_le_pow_right₀ (by norm_num)
    have := le_ff (u j)
    omega
  exact (pow_le_pow_iff_left₀ (by positivity) (by positivity) two_ne_zero).1 h

/-- `σ_j < 2^9 D_j^{1/7}`, stated for seventh powers. -/
lemma sg_upper (j : ℕ) : sg u j ^ 7 < (2 : ℝ) ^ (63 + u j) := by
  have hs := (sg_pos u j).le
  have h : (sg u j ^ 7) ^ 2 < ((2 : ℝ) ^ (63 + u j)) ^ 2 := by
    rw [← pow_mul (sg u j) 7 2, mul_comm 7 2, pow_mul (sg u j), sg_sq, div_pow,
      div_lt_iff₀ (by positivity),
      ← pow_mul, ← pow_mul, ← pow_mul, ← pow_add]
    apply pow_lt_pow_right₀ (by norm_num)
    have := ff_lt (u j)
    omega
  exact (pow_lt_pow_iff_left₀ (by positivity) (by positivity) two_ne_zero).1 h

lemma sg_ge (j : ℕ) : 256 ≤ sg u j := by
  have h := sg_lower u j
  have h2 : (256 : ℝ) ^ 7 ≤ sg u j ^ 7 := by
    calc (256 : ℝ) ^ 7 = 2 ^ 56 := by norm_num
      _ ≤ 2 ^ (56 + u j) := pow_le_pow_right₀ (by norm_num) (by omega)
      _ ≤ _ := h
  exact (pow_le_pow_iff_left₀ (by norm_num) (sg_pos u j).le (by norm_num)).1 h2

lemma aa_succ_le (j : ℕ) : aa u (j + 1) ≤ aa u j / 4 := by
  have h := sg_ge u j
  have h2 := aa_pos u j
  simp only [aa]
  have h3 : 64 / sg u j ≤ 1 / 4 := by
    rw [div_le_div_iff₀ (sg_pos u j) (by norm_num)]
    linarith
  nlinarith

lemma aa_le (j : ℕ) : aa u j ≤ 2⁻¹ ^ 10 := by
  induction j with
  | zero => exact le_rfl
  | succ j ih =>
    have h1 := aa_succ_le u j
    have h2 := aa_pos u j
    linarith

lemma lam_succ_le (j : ℕ) : lam u (j + 1) ≤ lam u j / 64 := by
  have h := sg_ge u j
  have h2 := lam_pos u j
  simp only [lam]
  have h3 : 4 / sg u j ≤ 1 / 64 := by
    rw [div_le_div_iff₀ (sg_pos u j) (by norm_num)]
    linarith
  nlinarith

lemma lam_le (j : ℕ) : lam u j ≤ 2⁻¹ ^ 10 := (lam_le_aa u j).trans (aa_le u j)

/-! ### The nonlinear error -/

variable {u} {k : ℕ}

/-- `5 r_j a_j ≤ 1/2`: the assembled matrices are small enough for the fifth-order estimate. -/
theorem rr_aa_le (h : Ratios k u) {j : ℕ} (hj : j ≤ k) : 5 * (rr u j : ℝ) * aa u j ≤ 1 / 2 := by
  suffices H : ∀ j ≤ k, (rr u j : ℝ) * aa u j ≤ 79 * 2⁻¹ ^ 10 by
    have := H j hj
    norm_num at this ⊢
    linarith
  intro j
  induction j with
  | zero =>
    intro _
    have h1 : (rr u 0 : ℝ) ≤ 79 := by exact_mod_cast rr_zero h.hi_zero
    simp only [aa]
    exact mul_le_mul_of_nonneg_right h1 (by positivity)
  | succ j ih =>
    intro hj
    have h1 := ih (by omega)
    have h2 : 100 * (rr u (j + 1) : ℝ) ≤ 209 * rr u j := by
      exact_mod_cast rr_ratio (h.hi j (by omega))
    have h3 := sg_ge u j
    have h4 := aa_pos u j
    have h5 := rr_pos u j
    have h6 : aa u (j + 1) ≤ aa u j / 4 := aa_succ_le u j
    have h7 := aa_pos u (j + 1)
    calc (rr u (j + 1) : ℝ) * aa u (j + 1)
        ≤ (209 / 100 * rr u j) * (aa u j / 4) := by
          apply mul_le_mul (by linarith) h6 h7.le (by positivity)
      _ ≤ rr u j * aa u j := by nlinarith [mul_pos h5 h4]
      _ ≤ _ := h1

lemma tt_succ (j : ℕ) :
    tt u (j + 1) = tt u j * ((rr u (j + 1) : ℝ) / rr u j) ^ 4 * (2 ^ 28 / sg u j ^ 4) := by
  have h1 := sg_pos u j
  have h2 := lam_pos u j
  have h3 := aa_pos u j
  have h4 := rr_pos u j
  simp only [tt, del, aa, lam]
  field_simp
  ring

/-- `√D_j / σ_j^4 ≤ 2^{-32} D_j^{-1/14}`; for `u_j ≥ 36` this is at most `2^{-34}`. -/
lemma sqrtD_div_le {j : ℕ} (hu : 36 ≤ u j) :
    Real.sqrt (Dd u j) / sg u j ^ 4 ≤ 2⁻¹ ^ 34 := by
  have h1 := sg_pos u j
  have h0 := sqrtD_pos u j
  have h2 : (Real.sqrt (Dd u j) / sg u j ^ 4) ^ 2 ≤ (2⁻¹ ^ 34) ^ 2 := by
    rw [div_pow, Real.sq_sqrt (Dd_pos u j).le, ← pow_mul, mul_comm 4 2, pow_mul (sg u j), sg_sq,
      div_pow]
    simp only [Dd]
    rw [← pow_mul, ← pow_mul, div_div_eq_mul_div, ← pow_add, div_le_iff₀ (by positivity),
      ← pow_mul, inv_pow, inv_mul_eq_div, le_div_iff₀ (by positivity), ← pow_add]
    apply pow_le_pow_right₀ (by norm_num)
    have := le_ff (u j)
    omega
  exact (pow_le_pow_iff_left₀ (by positivity) (by positivity) two_ne_zero).1 h2

/-- **Eq. (129)**: transporting the local error one level up costs `√D_j`, and the fifth power in
`δ` more than compensates: `√D_j t_{j+1} ≤ t_j / 2` for `j < k`. -/
theorem tt_succ_le (h : Ratios k u) {j : ℕ} (hj : j < k) :
    Real.sqrt (Dd u j) * tt u (j + 1) ≤ tt u j / 2 := by
  have h1 := sg_pos u j
  have h2 := rr_pos u j
  have h3 := rr_pos u (j + 1)
  have h4 : 100 * (rr u (j + 1) : ℝ) ≤ 209 * rr u j := by exact_mod_cast rr_ratio (h.hi j hj)
  have h5 : (rr u (j + 1) : ℝ) / rr u j ≤ 209 / 100 := by
    rw [div_le_div_iff₀ h2 (by norm_num)]; linarith
  have h6 : ((rr u (j + 1) : ℝ) / rr u j) ^ 4 ≤ 20 := by
    calc ((rr u (j + 1) : ℝ) / rr u j) ^ 4 ≤ (209 / 100) ^ 4 :=
          pow_le_pow_left₀ (by positivity) h5 4
      _ ≤ 20 := by norm_num
  have h7 := sqrtD_div_le (h.le j hj.le)
  have h8 := tt_pos u j
  have h9 := sqrtD_pos u j
  rw [tt_succ]
  calc Real.sqrt (Dd u j) * (tt u j * ((rr u (j + 1) : ℝ) / rr u j) ^ 4 * (2 ^ 28 / sg u j ^ 4))
      = tt u j * (((rr u (j + 1) : ℝ) / rr u j) ^ 4 *
          (2 ^ 28 * (Real.sqrt (Dd u j) / sg u j ^ 4))) := by ring
    _ ≤ tt u j * (20 * (2 ^ 28 * 2⁻¹ ^ 34)) := by gcongr
    _ ≤ tt u j / 2 := by norm_num; linarith

/-- `2 t₀ ≤ 1/8`. -/
lemma tt_zero_le (h : Ratios k u) : 2 * tt u 0 ≤ 1 / 8 := by
  have h1 : (rr u 0 : ℝ) ≤ 79 := by exact_mod_cast rr_zero h.hi_zero
  have h2 := rr_pos u 0
  have h3 : (rr u 0 : ℝ) ^ 4 ≤ 79 ^ 4 := pow_le_pow_left₀ h2.le h1 4
  simp only [tt, del, aa, lam]
  rw [show (256 / 105 * (5 / 2) ^ 5 * (rr u 0 : ℝ) ^ 4 * (2⁻¹ ^ 10) ^ 5 / 2⁻¹ ^ 10 : ℝ) =
    256 / 105 * (5 / 2) ^ 5 * 2⁻¹ ^ 40 * (rr u 0 : ℝ) ^ 4 by field_simp]
  calc 2 * (256 / 105 * (5 / 2) ^ 5 * 2⁻¹ ^ 40 * (rr u 0 : ℝ) ^ 4)
      ≤ 2 * (256 / 105 * (5 / 2) ^ 5 * 2⁻¹ ^ 40 * 79 ^ 4) := by gcongr
    _ ≤ 1 / 8 := by norm_num

lemma tt_succ_le_half (h : Ratios k u) {j : ℕ} (hj : j < k) : tt u (j + 1) ≤ tt u j / 2 := by
  have h1 := tt_succ_le h hj
  have h2 := tt_pos u (j + 1)
  have h3 : 1 ≤ Real.sqrt (Dd u j) := by
    rw [Real.one_le_sqrt]
    exact one_le_pow₀ (by norm_num)
  nlinarith

/-- `2 t_j ≤ 1/8` at every internal depth. -/
theorem tt_le (h : Ratios k u) {j : ℕ} (hj : j ≤ k) : 2 * tt u j ≤ 1 / 8 := by
  induction j with
  | zero => exact tt_zero_le h
  | succ j ih =>
    have h1 := ih (by omega)
    have h2 := tt_succ_le_half h (show j < k by omega)
    have h3 := tt_pos u j
    linarith

/-- The transported sum of local errors from depth `w` to the last internal depth, in units of
`λ_w`: `T_w = t_w + √D_w T_{w+1}`, over `i` levels. It is `∑_{j=w}^{w+i} √(z_w/z_j) t_j`. -/
noncomputable def tsum (u : ℕ → ℕ) : ℕ → ℕ → ℝ
  | 0, w => tt u w
  | i + 1, w => tt u w + Real.sqrt (Dd u w) * tsum u i (w + 1)

lemma tsum_nonneg (i w : ℕ) : 0 ≤ tsum u i w := by
  induction i generalizing w with
  | zero => exact (tt_pos u w).le
  | succ i ih =>
    have := ih (w + 1)
    have h1 := (tt_pos u w).le
    simp only [tsum]
    positivity

/-- **Eq. (132)**: the transported local errors add up to at most `2 t_w`. -/
theorem tsum_le (h : Ratios k u) (i w : ℕ) (hw : w + i = k) : tsum u i w ≤ 2 * tt u w := by
  induction i generalizing w with
  | zero =>
    have := tt_pos u w
    simp only [tsum]
    linarith
  | succ i ih =>
    have h1 := ih (w + 1) (by omega)
    have h2 := tt_succ_le h (show w < k by omega)
    have h3 := sqrtD_pos u w
    simp only [tsum]
    calc tt u w + Real.sqrt (Dd u w) * tsum u i (w + 1)
        ≤ tt u w + Real.sqrt (Dd u w) * (2 * tt u (w + 1)) := by gcongr
      _ = tt u w + 2 * (Real.sqrt (Dd u w) * tt u (w + 1)) := by ring
      _ ≤ 2 * tt u w := by linarith

theorem tsum_le' (h : Ratios k u) (i w : ℕ) (hw : w + i = k) : tsum u i w ≤ 1 / 8 :=
  (tsum_le h i w hw).trans (tt_le h (by omega))

/-! ### The Frobenius envelope factor -/

/-- `(1 + 1/n)^j ≤ 2` when `2 j ≤ n + 1`. -/
lemma one_add_inv_pow_le {n j : ℕ} (hn : 0 < n) (hj : 2 * j ≤ n + 1) :
    (1 + 1 / (n : ℝ)) ^ j ≤ 2 := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have h1 : (-2 : ℝ) ≤ -(1 / ((n : ℝ) + 1)) := by
    have : 1 / ((n : ℝ) + 1) ≤ 1 := by
      rw [div_le_one (by positivity)]; linarith
    linarith
  have h2 := one_add_mul_le_pow h1 j
  have hj' : 2 * (j : ℝ) ≤ n + 1 := by exact_mod_cast hj
  have h3 : (1 / 2 : ℝ) ≤ (1 + -(1 / ((n : ℝ) + 1))) ^ j := by
    refine le_trans ?_ h2
    have h4 : (j : ℝ) * (1 / ((n : ℝ) + 1)) ≤ 1 / 2 := by
      rw [mul_one_div, div_le_div_iff₀ (by positivity) (by norm_num)]
      linarith
    linarith
  have h5 : (1 + 1 / (n : ℝ)) ^ j * (1 + -(1 / ((n : ℝ) + 1))) ^ j = 1 := by
    rw [← mul_pow]
    have : (1 + 1 / (n : ℝ)) * (1 + -(1 / ((n : ℝ) + 1))) = 1 := by field_simp; ring
    rw [this, one_pow]
  have h6 : 0 ≤ (1 + 1 / (n : ℝ)) ^ j := by positivity
  nlinarith

/-- `2 (k + 1) ≤ n` for the concrete schedule. -/
lemma two_mul_kk_succ_le {l : ℕ} (hl : 4095 ≤ l) : 2 * (kk l + 1) ≤ l + 1 := by
  have h1 := two_pow_kk_le l
  have h2 := five_le_kk hl
  have key : ∀ i : ℕ, 2 * (5 + i + 1) ≤ 2 ^ (5 + i) := by
    intro i
    induction i with
    | zero => norm_num
    | succ i ih => rw [show 5 + (i + 1) = (5 + i) + 1 by ring, pow_succ]; omega
  have h3 := key (kk l - 5)
  rw [show 5 + (kk l - 5) = kk l by omega] at h3
  omega

/-- `(1 + 1/n)^j ≤ 2` at every depth `j ≤ k + 1` (Eqs. (101) and (126)). -/
theorem envelope_factor_le {l : ℕ} (hl : 4095 ≤ l) {j : ℕ} (hj : j ≤ kk l + 1) :
    (1 + 1 / ((l + 1 : ℕ) : ℝ)) ^ j ≤ 2 :=
  one_add_inv_pow_le (by omega) (by have := two_mul_kk_succ_le hl; omega)

/-! ### The leaf scale -/

/-- `λ_j^7 2^{70 + 42 j} ∏_{i<j} D_i ≤ 1`. -/
lemma lam_pow_le (u : ℕ → ℕ) (j : ℕ) :
    lam u j ^ 7 * 2 ^ (70 + 42 * j + ∑ i ∈ range j, u i) ≤ 1 := by
  induction j with
  | zero => simp only [lam, range_zero, sum_empty]; norm_num
  | succ j ih =>
    have h1 := sg_lower u j
    have h2 := sg_pos u j
    have h3 := lam_pos u j
    rw [sum_range_succ]
    simp only [lam]
    rw [mul_pow, div_pow]
    calc 4 ^ 7 / sg u j ^ 7 * lam u j ^ 7 * 2 ^ (70 + 42 * (j + 1) + (∑ i ∈ range j, u i + u j))
        = (2 ^ (56 + u j) / sg u j ^ 7) *
            (lam u j ^ 7 * 2 ^ (70 + 42 * j + ∑ i ∈ range j, u i)) := by
          rw [show 70 + 42 * (j + 1) + (∑ i ∈ range j, u i + u j) =
            (70 + 42 * j + ∑ i ∈ range j, u i) + (42 + u j) by ring, pow_add (2 : ℝ) _ (42 + u j),
            show 56 + u j = (42 + u j) + 14 by ring, pow_add (2 : ℝ) _ 14]
          ring
      _ ≤ 1 * 1 := by
          apply mul_le_mul _ ih (by positivity) zero_le_one
          rw [div_le_one (by positivity)]
          exact h1
      _ = 1 := one_mul 1

/-- `1 ≤ λ_j^7 2^{70 + 49 j} ∏_{i<j} D_i`. -/
lemma le_lam_pow (u : ℕ → ℕ) (j : ℕ) :
    1 ≤ lam u j ^ 7 * 2 ^ (70 + 49 * j + ∑ i ∈ range j, u i) := by
  induction j with
  | zero => simp only [lam, range_zero, sum_empty]; norm_num
  | succ j ih =>
    have h1 := (sg_upper u j).le
    have h2 := sg_pos u j
    have h3 := lam_pos u j
    rw [sum_range_succ]
    simp only [lam]
    rw [mul_pow, div_pow]
    calc (1 : ℝ) = 1 * 1 := (one_mul 1).symm
      _ ≤ (2 ^ (63 + u j) / sg u j ^ 7) *
            (lam u j ^ 7 * 2 ^ (70 + 49 * j + ∑ i ∈ range j, u i)) := by
          apply mul_le_mul _ ih zero_le_one (by positivity)
          rw [le_div_iff₀ (by positivity), one_mul]
          exact h1
      _ = 4 ^ 7 / sg u j ^ 7 * lam u j ^ 7 *
            2 ^ (70 + 49 * (j + 1) + (∑ i ∈ range j, u i + u j)) := by
          rw [show 70 + 49 * (j + 1) + (∑ i ∈ range j, u i + u j) =
            (70 + 49 * j + ∑ i ∈ range j, u i) + (49 + u j) by ring, pow_add (2 : ℝ) _ (49 + u j),
            show 63 + u j = (49 + u j) + 14 by ring, pow_add (2 : ℝ) _ 14]
          ring

/-- **The leaf interval condition**, the last inequality of Eq. (136): with `b = 2^{bexp l}` and
the leaf scale `λ = λ_{k+1}`, `(2√2 + 2β) b^{3/2} λ < 1` for `β = 1/64`. -/
theorem mass_small {l : ℕ} (hl : 4095 ≤ l) :
    (2 * Real.sqrt 2 + 1 / 32) * (2 ^ bexp l * Real.sqrt (2 ^ bexp l)) *
      lam (uu l) (kk l + 1) < 1 := by
  set b : ℝ := 2 ^ bexp l with hb
  set y := lam (uu l) (kk l + 1) with hy
  have hb0 : 0 < b := by positivity
  have hy0 : 0 < y := lam_pos _ _
  have hs := sum_uu hl
  have hbl := bexp_small hl
  have h1 := lam_pow_le (uu l) (kk l + 1)
  rw [← hy] at h1
  -- the fourteenth power of `b^{3/2} λ`
  have h2 : ((b * Real.sqrt b) * y) ^ 14 ≤ (2⁻¹ ^ 10) ^ 14 := by
    have e1 : ((b * Real.sqrt b) * y) ^ 14 = b ^ 21 * (y ^ 7) ^ 2 := by
      have : Real.sqrt b ^ 2 = b := Real.sq_sqrt hb0.le
      calc ((b * Real.sqrt b) * y) ^ 14 = b ^ 14 * (Real.sqrt b ^ 2) ^ 7 * (y ^ 7) ^ 2 := by ring
        _ = b ^ 21 * (y ^ 7) ^ 2 := by rw [this]; ring
    have h3 : y ^ 7 ≤ (2 ^ (70 + 42 * (kk l + 1) + ∑ i ∈ range (kk l + 1), uu l i) : ℝ)⁻¹ := by
      rw [← one_div, le_div_iff₀ (by positivity)]
      exact h1
    calc ((b * Real.sqrt b) * y) ^ 14 = b ^ 21 * (y ^ 7) ^ 2 := e1
      _ ≤ b ^ 21 * ((2 ^ (70 + 42 * (kk l + 1) + ∑ i ∈ range (kk l + 1), uu l i) : ℝ)⁻¹) ^ 2 := by
          gcongr
      _ ≤ (2⁻¹ ^ 10) ^ 14 := by
          rw [inv_pow, ← pow_mul, ← pow_mul, inv_pow, inv_pow, ← pow_mul,
            mul_inv_le_iff₀ (by positivity), inv_mul_eq_div, le_div_iff₀ (by positivity),
            ← pow_add]
          apply pow_le_pow_right₀ (by norm_num)
          omega
  have h4 : (b * Real.sqrt b) * y ≤ 2⁻¹ ^ 10 :=
    (pow_le_pow_iff_left₀ (by positivity) (by positivity) (by norm_num)).1 h2
  have h5 : Real.sqrt 2 < 2 := by
    rw [Real.sqrt_lt' (by norm_num)]; norm_num
  have h6 : 0 ≤ (b * Real.sqrt b) * y := by positivity
  have h7 : 0 ≤ Real.sqrt 2 := Real.sqrt_nonneg 2
  calc (2 * Real.sqrt 2 + 1 / 32) * (b * Real.sqrt b) * y
      = (2 * Real.sqrt 2 + 1 / 32) * ((b * Real.sqrt b) * y) := by ring
    _ ≤ (2 * 2 + 1 / 32) * 2⁻¹ ^ 10 := by
        apply mul_le_mul (by linarith) h4 h6 (by norm_num)
    _ < 1 := by norm_num

end Depth

end Graded
