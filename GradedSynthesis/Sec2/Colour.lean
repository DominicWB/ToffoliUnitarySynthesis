import GradedSynthesis.Prob.RandMat

/-!
# Colours, characters and colour parts (Section 4)

The `D` block indices are divided into `s = 2^h` groups; `g(i) ∈ 𝔽₂^h` is the group of index `i`
and the **colour** of a cell `(i, j)` is `g(i) + g(j)` (bitwise XOR). Here colours are `h`-bit
strings `Col h = Fin h → Bool`; a matrix on an index type `α` is coloured through a group map
`γ : α → Col h`, and `cpart γ t M` keeps the entries of colour `t` (`C_t` in Section 4.1).

Characters `χ_λ(t) = (-1)^{λ·t}` (`chi`) are multiplicative in `t` and satisfy
`∑_λ χ_λ(t) = 2^h [t = 0]` (`sum_chi`). The weighted colour sum with a character is a diagonal
sign conjugation, `∑_t χ_λ(t) M_t = S_λ M S_λ` (`sum_chi_cpart`), so colour parts are averages of
unitary conjugates (`cpart_eq_avg`) and `‖M_t‖ ≤ ‖M‖` (`norm_cpart_le`). This is the
character identity of the proof of Lemma 4.1 (Eq. (81)).
-/

open Matrix
open scoped Matrix.Norms.L2Operator

namespace Graded.Sec2

/-- Colours: `h`-bit strings. -/
abbrev Col (h : ℕ) := Fin h → Bool

variable {h : ℕ}

/-- Bitwise XOR of colours. -/
def cxor (x y : Col h) : Col h := fun b => xor (x b) (y b)

@[simp] lemma cxor_apply (x y : Col h) (b : Fin h) : cxor x y b = xor (x b) (y b) := rfl

lemma cxor_comm (x y : Col h) : cxor x y = cxor y x := by
  funext b; simp [Bool.xor_comm]

lemma cxor_self (x : Col h) : cxor x x = fun _ => false := by
  funext b; simp

lemma cxor_assoc (x y z : Col h) : cxor (cxor x y) z = cxor x (cxor y z) := by
  funext b; simp [Bool.xor_assoc]

lemma cxor_eq_iff (x y t : Col h) : cxor x y = t ↔ y = cxor x t := by
  constructor
  · rintro rfl; funext b; simp
  · rintro rfl; funext b; simp

/-- The sign of one bit pair. -/
def bsgn (a b : Bool) : ℂ := if a && b then -1 else 1

lemma bsgn_xor (a x y : Bool) : bsgn a (xor x y) = bsgn a x * bsgn a y := by
  cases a <;> cases x <;> cases y <;> simp [bsgn]

lemma bsgn_sq (a x : Bool) : bsgn a x * bsgn a x = 1 := by
  cases a <;> cases x <;> simp [bsgn]

/-- The character `χ_λ(t) = (-1)^{λ·t}`. -/
def chi (lam t : Col h) : ℂ := ∏ b, bsgn (lam b) (t b)

lemma chi_cxor (lam x y : Col h) : chi lam (cxor x y) = chi lam x * chi lam y := by
  unfold chi
  rw [← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun b _ => bsgn_xor _ _ _

lemma chi_mul_self (lam t : Col h) : chi lam t * chi lam t = 1 := by
  unfold chi
  rw [← Finset.prod_mul_distrib]
  exact Finset.prod_eq_one fun b _ => bsgn_sq _ _

lemma chi_zero (lam : Col h) : chi lam (fun _ => false) = 1 := by
  unfold chi; simp [bsgn]

lemma norm_chi (lam t : Col h) : ‖chi lam t‖ = 1 := by
  unfold chi
  rw [norm_prod]
  refine Finset.prod_eq_one fun b _ => ?_
  unfold bsgn; split_ifs <;> simp

lemma star_chi (lam t : Col h) : star (chi lam t) = chi lam t := by
  unfold chi
  rw [star_prod]
  refine Finset.prod_congr rfl fun b _ => ?_
  unfold bsgn; split_ifs <;> simp

/-- **Orthogonality**: `∑_λ χ_λ(t) = 2^h [t = 0]`. -/
lemma sum_chi (t : Col h) :
    ∑ lam : Col h, chi lam t = if t = (fun _ => false) then (2 : ℂ) ^ h else 0 := by
  unfold chi
  rw [← Fintype.prod_sum (fun b (a : Bool) => bsgn a (t b))]
  by_cases ht : t = fun _ => false
  · rw [if_pos ht]
    subst ht
    simp [bsgn, Fintype.sum_bool]
  · rw [if_neg ht]
    obtain ⟨b, hb⟩ : ∃ b, t b = true := by
      by_contra hcon
      push_neg at hcon
      exact ht (funext fun b => by simpa using hcon b)
    refine Finset.prod_eq_zero (Finset.mem_univ b) ?_
    simp [bsgn, Fintype.sum_bool, hb]

/-- `∑_λ χ_λ(x) χ_λ(y) = 2^h [x = y]`. -/
lemma sum_chi_mul (x y : Col h) :
    ∑ lam : Col h, chi lam x * chi lam y = if x = y then (2 : ℂ) ^ h else 0 := by
  simp only [← chi_cxor]
  rw [sum_chi]
  congr 1
  apply propext
  constructor
  · intro hxy
    funext b
    have := congrFun hxy b
    simp only [cxor_apply] at this
    cases hx : x b <;> cases hy : y b <;> simp_all
  · rintro rfl; exact cxor_self x

/-! ### Colour parts -/

variable {α : Type*} [Fintype α] [DecidableEq α] (γ : α → Col h)

/-- The colour-`t` part of a matrix: entries `(p, q)` with `γ p + γ q = t`. -/
def cpart (t : Col h) (M : Matrix α α ℂ) : Matrix α α ℂ :=
  Matrix.of fun p q => if cxor (γ p) (γ q) = t then M p q else 0

/-- The diagonal sign matrix `S_λ = diag(χ_λ(γ p))`. -/
def ssgn (lam : Col h) : Matrix α α ℂ := Matrix.diagonal fun p => chi lam (γ p)

@[simp] lemma cpart_apply (t : Col h) (M : Matrix α α ℂ) (p q : α) :
    cpart γ t M p q = if cxor (γ p) (γ q) = t then M p q else 0 := rfl

lemma ssgn_mul_ssgn (lam : Col h) : ssgn γ lam * ssgn γ lam = 1 := by
  unfold ssgn
  rw [Matrix.diagonal_mul_diagonal]
  rw [← Matrix.diagonal_one]
  congr 1
  funext p
  exact chi_mul_self _ _

lemma ssgn_conjTranspose (lam : Col h) : (ssgn γ lam)ᴴ = ssgn γ lam := by
  unfold ssgn
  rw [Matrix.diagonal_conjTranspose]
  congr 1
  funext p
  exact star_chi _ _

lemma ssgn_mem_unitary (lam : Col h) : ssgn γ lam ∈ Matrix.unitaryGroup α ℂ := by
  rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose, ssgn_conjTranspose,
    ssgn_mul_ssgn]

/-- `S_λ M S_λ` multiplies the entry `(p, q)` by `χ_λ(γ p + γ q)`. -/
lemma ssgn_conj_apply (lam : Col h) (M : Matrix α α ℂ) (p q : α) :
    (ssgn γ lam * M * ssgn γ lam) p q = chi lam (cxor (γ p) (γ q)) * M p q := by
  unfold ssgn
  rw [Matrix.mul_diagonal, Matrix.diagonal_mul, chi_cxor]
  ring

/-- **The character-weighted colour sum is a sign conjugation**: `∑_t χ_λ(t) M_t = S_λ M S_λ`. -/
lemma sum_chi_cpart (lam : Col h) (M : Matrix α α ℂ) :
    ∑ t : Col h, chi lam t • cpart γ t M = ssgn γ lam * M * ssgn γ lam := by
  ext p q
  rw [Matrix.sum_apply, ssgn_conj_apply]
  simp only [Matrix.smul_apply, cpart_apply, smul_eq_mul, mul_ite, mul_zero]
  rw [Finset.sum_ite_eq]
  simp

lemma sum_cpart (M : Matrix α α ℂ) : ∑ t : Col h, cpart γ t M = M := by
  ext p q
  rw [Matrix.sum_apply]
  simp only [cpart_apply]
  rw [Finset.sum_ite_eq]
  simp

/-- **Colour parts are averages of unitary conjugates.** -/
lemma cpart_eq_avg (t : Col h) (M : Matrix α α ℂ) :
    cpart γ t M = ((2 : ℂ) ^ h)⁻¹ • ∑ lam : Col h, chi lam t • (ssgn γ lam * M * ssgn γ lam) := by
  ext p q
  rw [Matrix.smul_apply, Matrix.sum_apply]
  simp only [Matrix.smul_apply, ssgn_conj_apply, smul_eq_mul, cpart_apply]
  have e : ∑ lam : Col h, chi lam t * (chi lam (cxor (γ p) (γ q)) * M p q) =
      (∑ lam : Col h, chi lam t * chi lam (cxor (γ p) (γ q))) * M p q := by
    rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun _ _ => by ring
  rw [e, sum_chi_mul]
  have h2 : (2 : ℂ) ^ h ≠ 0 := pow_ne_zero _ two_ne_zero
  by_cases hc : t = cxor (γ p) (γ q)
  · rw [if_pos hc, if_pos hc.symm]; field_simp
  · rw [if_neg hc, if_neg (Ne.symm hc)]; simp

lemma norm_ssgn_conj (lam : Col h) (M : Matrix α α ℂ) : ‖ssgn γ lam * M * ssgn γ lam‖ ≤ ‖M‖ := by
  have hS := ssgn_mem_unitary γ lam
  have h1 := opNorm_le_one_of_unitary hS
  calc ‖ssgn γ lam * M * ssgn γ lam‖ ≤ ‖ssgn γ lam‖ * ‖M‖ * ‖ssgn γ lam‖ :=
        (Matrix.l2_opNorm_mul _ _).trans (mul_le_mul_of_nonneg_right (Matrix.l2_opNorm_mul _ _)
          (norm_nonneg _))
    _ ≤ 1 * ‖M‖ * 1 := by gcongr
    _ = ‖M‖ := by ring

/-- `‖M_t‖ ≤ ‖M‖`. -/
lemma norm_cpart_le (t : Col h) (M : Matrix α α ℂ) : ‖cpart γ t M‖ ≤ ‖M‖ := by
  rw [cpart_eq_avg]
  rw [norm_smul]
  have h2 : ‖((2 : ℂ) ^ h)⁻¹‖ = ((2 : ℝ) ^ h)⁻¹ := by
    rw [norm_inv, norm_pow]; simp
  rw [h2]
  calc ((2 : ℝ) ^ h)⁻¹ * ‖∑ lam : Col h, chi lam t • (ssgn γ lam * M * ssgn γ lam)‖
      ≤ ((2 : ℝ) ^ h)⁻¹ * ∑ _lam : Col h, ‖M‖ := by
        gcongr
        refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun lam _ => ?_)
        rw [norm_smul, norm_chi, one_mul]
        exact norm_ssgn_conj γ lam M
    _ = ‖M‖ := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        simp only [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin, Nat.cast_pow,
          Nat.cast_ofNat]
        field_simp

lemma cpart_add (t : Col h) (M N : Matrix α α ℂ) :
    cpart γ t (M + N) = cpart γ t M + cpart γ t N := by
  ext p q; simp only [cpart_apply, Matrix.add_apply]; split_ifs <;> simp

lemma cpart_smul (t : Col h) (a : ℂ) (M : Matrix α α ℂ) :
    cpart γ t (a • M) = a • cpart γ t M := by
  ext p q; simp only [cpart_apply, Matrix.smul_apply, smul_eq_mul]; split_ifs <;> simp

lemma cpart_conjTranspose (t : Col h) (M : Matrix α α ℂ) :
    (cpart γ t M)ᴴ = cpart γ t Mᴴ := by
  ext p q
  simp only [conjTranspose_apply, cpart_apply]
  rw [cxor_comm]
  split_ifs <;> simp

end Graded.Sec2
