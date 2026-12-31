import GradedSynthesis.Sec2.Graded

/-!
# Four scales and the fifth-order remainder (Sections 4.3 and 4.5, Lemma 4.1)

`Fmap γ B = −i [P(H(B_{s−1})) ⋯ P(H(B_0))]₀₁` is the map of Eq. (61) (`Sec2/Graded.lean`). Its
degree-`p` part is `Φ_p(B) = blk01 (ML p (H(B), …, H(B)))`, and the parts of even degree do not
contribute to the `01` block (`odd_blk01`).

* `ML_conj`: the degree-`p` parts commute with conjugation by an invertible diagonal matrix.
  Conjugating `H(B)` by `diag(u, 1)` with `|u| = 1` gives `H(u B)`, so a degree-`p` part scales
  under `B ↦ λB` by `λ |λ|^{p−1}` (`Phi_smul`): the factors alternate between `B` and `Bᴴ`.
* `Gmap γ B = (12 𝓕(B) − 𝓕(2B) − 𝓕((1+i)B) − 𝓕((1−i)B)) / 16` is the four-scale combination
  `𝒢(B)` of Eq. (69). Its degree-`(2h+1)` multiplier is `(12 − 2·4^h − 2·2^h)/16`
  (`Gmap_eq_sum`): `1/2` for `h = 0`, zero for `h = 1` and negative for `h ≥ 2`.
* **Lemma 4.1** (`norm_Gmap_sub_le`): with `r = 1 + log₂ s` and `2 r ‖B‖ ≤ 1/2`,
  `‖𝒢(B) − B/2‖ ≤ (256/105) r⁴ ‖B‖⁵` (Eq. (76)). The series of absolute multipliers at
  `x = r²‖B‖² ≤ 1/16` sums to at most `256/105` (`coef_sum_le`).
-/

open Matrix Finset
open scoped Matrix.Norms.L2Operator

set_option linter.unusedSectionVars false

namespace Graded.Sec2

variable {α : Type*} [Fintype α] [DecidableEq α]

/-! ### Conjugation by a diagonal matrix -/

/-- Conjugation by a diagonal matrix with inverse diagonal: `M ↦ diag(d) M diag(e)`. -/
def dconj (d e : α → ℂ) (M : Matrix α α ℂ) : Matrix α α ℂ := Matrix.of fun a b => d a * M a b * e b

@[simp] lemma dconj_apply (d e : α → ℂ) (M : Matrix α α ℂ) (a b : α) :
    dconj d e M a b = d a * M a b * e b := rfl

lemma dconj_mul (d e : α → ℂ) (he : ∀ a, e a * d a = 1) (M N : Matrix α α ℂ) :
    dconj d e M * dconj d e N = dconj d e (M * N) := by
  ext a b
  simp only [Matrix.mul_apply, dconj_apply, Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun c _ => ?_
  calc d a * M a c * e c * (d c * N c b * e b) = d a * M a c * (e c * d c) * N c b * e b := by ring
    _ = d a * (M a c * N c b) * e b := by rw [he c]; ring

lemma dconj_one (d e : α → ℂ) (he : ∀ a, e a * d a = 1) : dconj d e (1 : Matrix α α ℂ) = 1 := by
  ext a b
  by_cases hab : a = b
  · subst hab
    simp only [dconj_apply, Matrix.one_apply_eq, mul_one]
    rw [mul_comm]; exact he a
  · simp [hab]

lemma dconj_smul (d e : α → ℂ) (z : ℂ) (M : Matrix α α ℂ) :
    dconj d e (z • M) = z • dconj d e M := by
  ext a b; simp; ring

lemma dconj_sum {ι : Type*} (s : Finset ι) (d e : α → ℂ) (M : ι → Matrix α α ℂ) :
    dconj d e (∑ i ∈ s, M i) = ∑ i ∈ s, dconj d e (M i) := by
  ext a b
  simp [Matrix.sum_apply, Finset.mul_sum, Finset.sum_mul]

lemma tpB_dconj (σ : α → Bool) (v : Bool) (d e : α → ℂ) (M : Matrix α α ℂ) :
    tpB σ v (dconj d e M) = dconj d e (tpB σ v M) := by
  ext a b
  simp only [tpB_apply, dconj_apply]
  split_ifs <;> simp

lemma oprod_dconj (d e : α → ℂ) (he : ∀ a, e a * d a = 1) :
    ∀ (p : ℕ) (A : Fin p → Matrix α α ℂ),
      oprod p (fun j => dconj d e (A j)) = dconj d e (oprod p A)
  | 0, _ => by simp [oprod, dconj_one d e he]
  | p + 1, A => by
    rw [oprod, oprod, oprod_dconj d e he p (fun j => A j.castSucc), dconj_mul d e he]

/-- **The multilinear degree-`p` parts commute with the conjugation of all their arguments by one
diagonal matrix.** -/
theorem ML_conj (d e : α → ℂ) (he : ∀ a, e a * d a = 1) :
    ∀ (h : ℕ) (γ : α → Col h) (p : ℕ) (A : Fin p → Matrix α α ℂ),
      ML h γ p (fun j => dconj d e (A j)) = dconj d e (ML h γ p A)
  | 0, γ, p, A => by rw [ML_zero_h, ML_zero_h, oprod_dconj d e he, dconj_smul]
  | h + 1, γ, p, A => by
    rw [ML_succ_h, ML_succ_h, dconj_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp only [tpB_dconj]
    rw [ML_conj d e he h (lo γ) (p - k), ML_conj d e he h (lo γ) k, dconj_mul d e he]

end Graded.Sec2

namespace Graded.Sec2

variable {β : Type*} [Fintype β] [DecidableEq β]

/-! ### Scaling of the degree-`p` parts -/

/-- The degree-`p` part of the `01` block, `Φ_p(B) = [ML p (H(B), …, H(B))]₀₁`. -/
noncomputable def Phi {h : ℕ} (γ : β → Col h) (p : ℕ) (B : Matrix β β ℂ) : Matrix β β ℂ :=
  blk01 (ML h (gcol γ) p (fun _ => Hd B))

/-- `diag(u, 1)` on the doubled space. -/
def gdiag (u : ℂ) : β ⊕ β → ℂ := Sum.elim (fun _ => u) (fun _ => 1)

lemma Hd_unit_smul {u : ℂ} (hu : ‖u‖ = 1) (B : Matrix β β ℂ) :
    Hd (u • B) = dconj (gdiag u) (gdiag (star u)) (Hd B) := by
  have hu' : u * star u = 1 := by
    rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, hu]; simp
  ext i j
  rcases i with a | a <;> rcases j with b | b <;>
    simp [Hd, gdiag, conjTranspose_apply, mul_comm]

lemma blk01_dconj (u : ℂ) (M : Matrix (β ⊕ β) (β ⊕ β) ℂ) :
    blk01 (dconj (gdiag u) (gdiag (star u)) M) = u • blk01 M := by
  ext a b
  simp [blk01_apply, gdiag]

lemma gdiag_inv {u : ℂ} (hu : ‖u‖ = 1) (i : β ⊕ β) : gdiag (star u) i * gdiag u i = 1 := by
  have hu' : star u * u = 1 := by
    rw [Complex.star_def, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, hu]; simp
  rcases i with a | a
  · simp only [gdiag, Sum.elim_inl]; exact hu'
  · simp only [gdiag, Sum.elim_inr, mul_one]

/-- **Scaling of a degree-`p` part**: `Φ_p(λB) = λ |λ|^{p−1} Φ_p(B)` for `p ≥ 1`. -/
theorem Phi_smul {h : ℕ} (γ : β → Col h) {p : ℕ} (hp : 1 ≤ p) (z : ℂ) (B : Matrix β β ℂ) :
    Phi γ p (z • B) = (z * (‖z‖ : ℂ) ^ (p - 1)) • Phi γ p B := by
  by_cases hz : z = 0
  · subst hz
    simp only [Phi, zero_smul, zero_mul]
    have h0 : Hd (0 : Matrix β β ℂ) = (0 : ℂ) • Hd (0 : Matrix β β ℂ) := by
      rw [zero_smul]; ext i j; rcases i with a | a <;> rcases j with b | b <;> simp [Hd]
    rw [h0, ML_smul, zero_pow (by omega), zero_smul]
    ext a b; simp [blk01_apply]
  · set u : ℂ := z / (‖z‖ : ℂ) with hu_def
    have hn : (‖z‖ : ℂ) ≠ 0 := by exact_mod_cast norm_ne_zero_iff.2 hz
    have hu : ‖u‖ = 1 := by
      rw [hu_def, norm_div, Complex.norm_real, norm_norm, div_self (norm_ne_zero_iff.2 hz)]
    have hzu : z • B = (‖z‖ : ℂ) • (u • B) := by
      rw [smul_smul, hu_def, mul_div_cancel₀ _ hn]
    have hHd : Hd (z • B) = (‖z‖ : ℂ) • Hd (u • B) := by
      rw [hzu]; ext i j; rcases i with a | a <;> rcases j with b | b <;> simp [Hd]
    simp only [Phi]
    rw [hHd, ML_smul h (gcol γ) p (‖z‖ : ℂ) (fun _ => Hd (u • B)), Hd_unit_smul hu,
      ML_conj _ _ (gdiag_inv hu), blk01_smul, blk01_dconj, smul_smul]
    congr 1
    rw [hu_def]
    obtain ⟨q, rfl⟩ : ∃ q, p = q + 1 := ⟨p - 1, by omega⟩
    rw [Nat.add_sub_cancel, pow_succ]
    field_simp

/-! ### The four-scale combination -/

/-- **The four-scale combination** `𝒢(B)` of Eq. (69). -/
noncomputable def Gmap {h : ℕ} (γ : β → Col h) (B : Matrix β β ℂ) : Matrix β β ℂ :=
  (1 / 16 : ℂ) • ((12 : ℂ) • Fmap γ B - Fmap γ ((2 : ℂ) • B) -
    Fmap γ ((1 + Complex.I) • B) - Fmap γ ((1 - Complex.I) • B))

/-- The multiplier of the degree-`p` part in `𝒢`, for odd `p = 2h + 1`:
`(12 − 2·4^h − 2·2^h)/16`. -/
noncomputable def gcoef (p : ℕ) : ℝ := (12 - 2 * 4 ^ (p / 2) - 2 * 2 ^ (p / 2)) / 16

lemma Fmap_eq_sum {h : ℕ} (γ : β → Col h) (B : Matrix β β ℂ) :
    Fmap γ B = ∑ p ∈ range (2 ^ (h + 2)),
      ((-Complex.I) * ((1 - (-1 : ℂ) ^ p) / 2)) • Phi γ p B := by
  rw [Fmap, odd_blk01, Finset.smul_sum]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [smul_smul]
  rfl

lemma norm_one_add_I : ‖(1 + Complex.I : ℂ)‖ = Real.sqrt 2 := by
  rw [Complex.norm_def, Complex.normSq_apply]; norm_num

lemma norm_one_sub_I : ‖(1 - Complex.I : ℂ)‖ = Real.sqrt 2 := by
  rw [Complex.norm_def, Complex.normSq_apply]; norm_num

lemma sqrt2_pow_even (q : ℕ) : ((Real.sqrt 2 : ℝ) : ℂ) ^ (2 * q) = (2 : ℂ) ^ q := by
  rw [pow_mul, ← Complex.ofReal_pow, Real.sq_sqrt (by norm_num)]
  push_cast; ring

/-- The combined scalar of a degree-`p` part in `𝒢`. -/
lemma Gmap_coef (p : ℕ) (hp : 1 ≤ p) (hodd : p % 2 = 1) :
    (1 / 16 : ℂ) * (12 - 2 * (‖(2 : ℂ)‖ : ℂ) ^ (p - 1) -
      (1 + Complex.I) * (‖(1 + Complex.I : ℂ)‖ : ℂ) ^ (p - 1) -
      (1 - Complex.I) * (‖(1 - Complex.I : ℂ)‖ : ℂ) ^ (p - 1)) = (gcoef p : ℂ) := by
  obtain ⟨q, rfl⟩ : ∃ q, p = 2 * q + 1 := ⟨p / 2, by omega⟩
  rw [Nat.add_sub_cancel, norm_one_add_I, norm_one_sub_I, sqrt2_pow_even]
  have h2 : (‖(2 : ℂ)‖ : ℂ) = 2 := by simp
  rw [h2, gcoef, show (2 * q + 1) / 2 = q by omega]
  push_cast
  rw [pow_mul]
  ring

/-- **The degree expansion of `𝒢`**: `𝒢(B) = ∑_p −i [p odd] m_p Φ_p(B)` with the multipliers
`m_p = gcoef p`. -/
theorem Gmap_eq_sum {h : ℕ} (γ : β → Col h) (B : Matrix β β ℂ) :
    Gmap γ B = ∑ p ∈ range (2 ^ (h + 2)),
      ((-Complex.I) * ((1 - (-1 : ℂ) ^ p) / 2) * (gcoef p : ℂ)) • Phi γ p B := by
  rw [Gmap, Fmap_eq_sum, Fmap_eq_sum, Fmap_eq_sum, Fmap_eq_sum, Finset.smul_sum,
    ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib,
    Finset.smul_sum]
  refine Finset.sum_congr rfl fun p _ => ?_
  rcases Nat.even_or_odd p with ⟨q, hq⟩ | ⟨q, hq⟩
  · have : (1 - (-1 : ℂ) ^ p) / 2 = 0 := by rw [hq, ← two_mul, pow_mul]; norm_num
    simp [this]
  · have hp1 : 1 ≤ p := by omega
    rw [Phi_smul γ hp1, Phi_smul γ hp1, Phi_smul γ hp1, smul_smul, smul_smul, smul_smul,
      smul_smul, ← sub_smul, ← sub_smul, ← sub_smul, smul_smul]
    congr 1
    rw [← Gmap_coef p hp1 (by omega)]
    ring

lemma Phi_one {h : ℕ} (γ : β → Col h) (B : Matrix β β ℂ) : Phi γ 1 B = Complex.I • B := by
  rw [Phi, ML_one, blk01_smul, blk01_Hd]

lemma gcoef_one : gcoef 1 = 1 / 2 := by norm_num [gcoef]
lemma gcoef_three : gcoef 3 = 0 := by norm_num [gcoef]

/-- The degree-`p` part is bounded by `r^{p−1} ‖B‖^p` (Lemma 4.1, from `ML_norm`). -/
lemma norm_Phi_le {h : ℕ} (γ : β → Col h) (p : ℕ) (B : Matrix β β ℂ) :
    ‖Phi γ p B‖ ≤ ((h : ℝ) + 1) ^ (p - 1) * ‖B‖ ^ p := by
  refine (norm_blk01_le _).trans ((ML_norm h (gcol γ) p _).trans ?_)
  rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (norm_Hd_le B) p)
    (by positivity)

/-! ### The series of the absolute multipliers -/

/-- The absolute multiplier of degree `2i + 5`, times `16^{−i}`:
`2·4^{−i} + (1/2)·8^{−i} − (3/4)·16^{−i}`. -/
lemma coef_partial (n : ℕ) :
    ∑ i ∈ range n, ((2 * 4 ^ (i + 2) + 2 * 2 ^ (i + 2) - 12) / 16 * (1 / 16 : ℝ) ^ i) =
      256 / 105 - 8 / 3 * (1 / 4 : ℝ) ^ n - 4 / 7 * (1 / 8 : ℝ) ^ n + 4 / 5 * (1 / 16 : ℝ) ^ n := by
  induction n with
  | zero => norm_num
  | succ n ih =>
    rw [Finset.sum_range_succ, ih]
    have e1 : (4 : ℝ) ^ (n + 2) * (1 / 16) ^ n = 16 * (1 / 4) ^ n := by
      rw [show (1 / 4 : ℝ) = 4 * (1 / 16) by norm_num, mul_pow, pow_add]; ring
    have e2 : (2 : ℝ) ^ (n + 2) * (1 / 16) ^ n = 4 * (1 / 8) ^ n := by
      rw [show (1 / 8 : ℝ) = 2 * (1 / 16) by norm_num, mul_pow, pow_add]; ring
    have e3 : ((2 * 4 ^ (n + 2) + 2 * 2 ^ (n + 2) - 12) / 16 * (1 / 16 : ℝ) ^ n) =
        2 * (1 / 4 : ℝ) ^ n + 1 / 2 * (1 / 8) ^ n - 3 / 4 * (1 / 16) ^ n := by
      rw [div_mul_eq_mul_div, sub_mul, add_mul, mul_assoc, mul_assoc, e1, e2]
      ring
    rw [e3, pow_succ, pow_succ, pow_succ]
    ring

/-- **The series of absolute multipliers**: `∑_{h ≥ 2} |m_{2h+1}| 16^{2−h} ≤ 256/105`. -/
theorem coef_sum_le (n : ℕ) :
    ∑ i ∈ range n, ((2 * 4 ^ (i + 2) + 2 * 2 ^ (i + 2) - 12) / 16 * (1 / 16 : ℝ) ^ i) ≤
      256 / 105 := by
  rw [coef_partial]
  have h1 : 4 / 5 * (1 / 16 : ℝ) ^ n ≤ 8 / 3 * (1 / 4) ^ n := by
    have : (1 / 16 : ℝ) ^ n ≤ (1 / 4) ^ n := pow_le_pow_left₀ (by norm_num) (by norm_num) n
    nlinarith [pow_nonneg (show (0 : ℝ) ≤ 1 / 16 by norm_num) n]
  have h2 : 0 ≤ 4 / 7 * (1 / 8 : ℝ) ^ n := by positivity
  linarith

/-- The absolute multipliers are nonnegative from degree five on. -/
lemma coef_nonneg (i : ℕ) : 0 ≤ (2 * 4 ^ (i + 2) + 2 * 2 ^ (i + 2) - 12 : ℝ) / 16 := by
  have h1 : (16 : ℝ) ≤ 4 ^ (i + 2) := by
    calc (16 : ℝ) = 4 ^ 2 := by norm_num
      _ ≤ 4 ^ (i + 2) := pow_le_pow_right₀ (by norm_num) (by omega)
  have h2 : (0 : ℝ) ≤ 2 ^ (i + 2) := by positivity
  linarith

/-- The `x`-power series of the absolute multipliers at `x ≤ 1/16`. -/
lemma coef_sum_le_of {x : ℝ} (hx0 : 0 ≤ x) (hx : x ≤ 1 / 16) (n : ℕ) :
    ∑ i ∈ range n, ((2 * 4 ^ (i + 2) + 2 * 2 ^ (i + 2) - 12) / 16 * x ^ i) ≤ 256 / 105 := by
  refine le_trans (Finset.sum_le_sum fun i _ => ?_) (coef_sum_le n)
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hx0 hx i) (coef_nonneg i)

/-- `|m_{2i+5}| = (2·4^{i+2} + 2·2^{i+2} − 12)/16`. -/
lemma norm_gcoef (i : ℕ) :
    ‖(gcoef (2 * i + 5) : ℂ)‖ = (2 * 4 ^ (i + 2) + 2 * 2 ^ (i + 2) - 12) / 16 := by
  rw [Complex.norm_real, Real.norm_eq_abs, gcoef, show (2 * i + 5) / 2 = i + 2 by omega,
    abs_of_nonpos]
  · ring
  · have := coef_nonneg i
    have : (12 - 2 * 4 ^ (i + 2) - 2 * 2 ^ (i + 2) : ℝ) / 16 =
        -((2 * 4 ^ (i + 2) + 2 * 2 ^ (i + 2) - 12) / 16) := by ring
    linarith

/-! ### Lemma 4.1 -/

/-- **Lemma 4.1** (Eq. (76)). With `r = 1 + log₂ s` and `2 r ‖B‖ ≤ 1/2`,
`‖𝒢(B) − B/2‖ ≤ (256/105) r⁴ ‖B‖⁵`. -/
theorem norm_Gmap_sub_le {h : ℕ} (γ : β → Col h) (B : Matrix β β ℂ)
    (hB : 2 * ((h : ℝ) + 1) * ‖B‖ ≤ 1 / 2) :
    ‖Gmap γ B - (1 / 2 : ℂ) • B‖ ≤ 256 / 105 * ((h : ℝ) + 1) ^ 4 * ‖B‖ ^ 5 := by
  set r : ℝ := (h : ℝ) + 1 with hr
  set N := 2 ^ (h + 2) with hN
  set y : ℝ := ‖B‖ with hy
  have hy0 : 0 ≤ y := norm_nonneg B
  have hr1 : 1 ≤ r := by simp [hr]
  set c : ℕ → ℂ := fun p => (-Complex.I) * ((1 - (-1 : ℂ) ^ p) / 2) * (gcoef p : ℂ) with hc
  have hN4 : 4 ≤ N := by
    rw [hN, pow_add]; norm_num; exact Nat.one_le_two_pow
  -- the terms of degree one and three
  have hc1 : c 1 • Phi γ 1 B = (1 / 2 : ℂ) • B := by
    simp only [hc, Phi_one, gcoef_one, smul_smul]
    congr 1
    push_cast
    ring_nf
    rw [Complex.I_sq]; ring
  have hc3 : c 3 = 0 := by simp [hc, gcoef_three]
  -- bound of a general term
  set b : ℕ → ℝ := fun p => if p % 2 = 1 ∧ 5 ≤ p then
    (2 * 4 ^ (p / 2) + 2 * 2 ^ (p / 2) - 12) / 16 * r ^ (p - 1) * y ^ p else 0 with hb
  -- re-index the odd degrees
  have hb0 : ∀ p, 0 ≤ b p := by
    intro p
    simp only [hb]
    split_ifs with hh
    · have := coef_nonneg (p / 2 - 2)
      rw [show p / 2 - 2 + 2 = p / 2 by omega] at this
      positivity
    · exact le_rfl
  have hterm : ∀ p, p ≠ 1 → ‖c p • Phi γ p B‖ ≤ b p := by
    intro p hp1
    rw [norm_smul]
    rcases Nat.even_or_odd p with ⟨q, hq⟩ | ⟨q, hq⟩
    · have : c p = 0 := by
        have : (1 - (-1 : ℂ) ^ p) / 2 = 0 := by rw [hq, ← two_mul, pow_mul]; norm_num
        simp [hc, this]
      rw [this, norm_zero, zero_mul]
      exact hb0 p
    · by_cases hp3 : p = 3
      · subst hp3; rw [hc3, norm_zero, zero_mul]; simp [hb]
      · have hp5 : 5 ≤ p := by omega
        obtain ⟨i, rfl⟩ : ∃ i, p = 2 * i + 5 := ⟨(p - 5) / 2, by omega⟩
        have hcn : ‖c (2 * i + 5)‖ = (2 * 4 ^ (i + 2) + 2 * 2 ^ (i + 2) - 12) / 16 := by
          simp only [hc, norm_mul, norm_neg, Complex.norm_I, one_mul]
          have : (1 - (-1 : ℂ) ^ (2 * i + 5)) / 2 = 1 := by
            rw [pow_add, pow_mul]; norm_num
          rw [this, norm_one, one_mul, norm_gcoef]
        rw [hcn]
        simp only [hb, show (2 * i + 5) % 2 = 1 by omega, show 5 ≤ 2 * i + 5 by omega,
          and_self, if_true, show (2 * i + 5) / 2 = i + 2 by omega]
        rw [mul_assoc]
        exact mul_le_mul_of_nonneg_left (norm_Phi_le γ _ B) (coef_nonneg i)
  have hsum : Gmap γ B - (1 / 2 : ℂ) • B = ∑ p ∈ (range N).erase 1, c p • Phi γ p B := by
    rw [Gmap_eq_sum, ← Finset.add_sum_erase _ _ (Finset.mem_range.2 (by omega : 1 < N))]
    change c 1 • Phi γ 1 B + _ - _ = _
    rw [hc1]; abel
  rw [hsum]
  refine (norm_sum_le _ _).trans ?_
  refine (Finset.sum_le_sum fun p hp => hterm p (Finset.ne_of_mem_erase hp)).trans ?_
  calc ∑ p ∈ (range N).erase 1, b p ≤ ∑ p ∈ range N, b p :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset _ _) fun p _ _ => hb0 p
    _ ≤ ∑ p ∈ (range N).image (fun i => 2 * i + 5), b p := by
        rw [← Finset.sum_filter_add_sum_filter_not (range N) (fun p => p % 2 = 1 ∧ 5 ≤ p)]
        have h0 : ∑ p ∈ (range N).filter (fun p => ¬ (p % 2 = 1 ∧ 5 ≤ p)), b p = 0 :=
          Finset.sum_eq_zero fun p hp => by
            simp only [Finset.mem_filter] at hp
            simp [hb, hp.2]
        rw [h0, add_zero]
        apply Finset.sum_le_sum_of_subset_of_nonneg _ fun p _ _ => hb0 p
        intro p hp
        simp only [Finset.mem_filter, Finset.mem_range] at hp
        simp only [Finset.mem_image, Finset.mem_range]
        exact ⟨(p - 5) / 2, by omega, by omega⟩
    _ = ∑ i ∈ range N, b (2 * i + 5) :=
        Finset.sum_image fun i _ j _ hij => by omega
    _ = ∑ i ∈ range N, (2 * 4 ^ (i + 2) + 2 * 2 ^ (i + 2) - 12) / 16 * (r * y) ^ (2 * i) *
          (r ^ 4 * y ^ 5) := by
        refine Finset.sum_congr rfl fun i _ => ?_
        simp only [hb, show (2 * i + 5) % 2 = 1 by omega, show 5 ≤ 2 * i + 5 by omega,
          and_self, if_true, show (2 * i + 5) / 2 = i + 2 by omega,
          show 2 * i + 5 - 1 = 2 * i + 4 by omega]
        ring
    _ = (∑ i ∈ range N, (2 * 4 ^ (i + 2) + 2 * 2 ^ (i + 2) - 12) / 16 * ((r * y) ^ 2) ^ i) *
          (r ^ 4 * y ^ 5) := by
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [← pow_mul]
    _ ≤ 256 / 105 * (r ^ 4 * y ^ 5) := by
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        apply coef_sum_le_of (by positivity)
        have h1 : r * y ≤ 1 / 4 := by nlinarith
        have h2 : 0 ≤ r * y := by positivity
        nlinarith
    _ = 256 / 105 * r ^ 4 * y ^ 5 := by ring

end Graded.Sec2
