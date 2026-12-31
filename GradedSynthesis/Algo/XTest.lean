import GradedSynthesis.Algo.XPsd
import GradedSynthesis.Round.Mass

/-!
# The executed operator-norm and Frobenius tests (Section 8)

For a Gaussian dyadic matrix kept as numerators `X : DM n n` at exponent `e` and read over an
index type `ι` through a bijection `ρ : ι ≃ Fin n` (the matrix `Y = (toC e X)(ρ ·, ρ ·)`), the
exact tests of `Algo/NormTest.lean` are executed with counted integer and rational operations.

* `gRC`: the integer real form `G = 2^e realEmb(Y)`, blocks `[[Re, −Im], [Im, Re]]` of the
  numerators (`gRC_val`); `gramC`: the Gram matrix `GᵀG` (`2n` products and `2n + 1` additions
  per entry); `hintC`: the integer matrix `num 4^e I − den GᵀG` over `Fin n ⊕ Fin n`, with `4^e`
  computed by doublings (`hintC_val`).
* `hintFC`: the same matrix in the index order of the compiler, **`hintFC_val`**: its value is
  exactly `hintF Y e num den` (the reindexing along `Fin |ι ⊕ ι| ≃ ι ⊕ ι ≃ Fin n ⊕ Fin n` moves
  no data); `hintC_cost_le`: at most `(16 (n + 1)³ + 2e) cB(zH)` bit operations, all operands
  below `2^zH`, `zH = 2w + ⌈log₂ 2n⌉ + size den + size num + 2e + 2`.
* **`normTestC`**: `hintFC`, then the executed elimination `psdQC` on it. **`normTestC_val`**:
  its value is `decide (‖Y‖ ≤ θ)` for `θ ≥ 0` with `θ² = num/den` (`normTest_iff`), equality
  included; **`normTestC_cost_le`**: its cost is at most the cost of `hintC` plus the charge
  `Psd.psdCost` of `hintF` (the charge of `tcC`, `acC` in `Algo/Compile.lean`), hence
  (`normTestC_cost_le_poly`) at most `(16 (n + 1)³ + 2e) cB(zH)` plus the bound of
  `normTest_cost`.
* **`frobTestC`**: the integer comparison `den ∑ (a² + b²) ≤ z num 4^e`; **`frobTestC_val`**: its
  value is `decide (τ_z(Y) ≤ τ)` for `τ ≥ 0` with `τ² = num/den` (`frobTest_iff`);
  `frobTestC_cost_le`: at most `(4 (n + 1)² + 2e + 1) cB(zF)` bit operations.

Every `MGD e w` matrix `Y` over `ι` is read this way from the numerators
`ofM e (Y(ρ⁻¹ ·, ρ⁻¹ ·))` (`toC_ofM_submatrix`, `bnd_ofM_submatrix`).
-/

open Matrix
open scoped Matrix.Norms.L2Operator BigOperators

namespace Graded

namespace Algo

namespace X

open Exec

variable {α : Type} {n : ℕ}

/-! ### Loops over `Fin n ⊕ Fin n` -/

/-- A counted tabulation over `Fin n ⊕ Fin n`: one more operation per cell. -/
def tabS (f : Fin n ⊕ Fin n → Cnt α) : Cnt (Fin n ⊕ Fin n → α) := do
  let l ← tabC n fun i => f (Sum.inl i)
  let r ← tabC n fun i => f (Sum.inr i)
  pure (Sum.elim l r)

@[simp] lemma tabS_val (f : Fin n ⊕ Fin n → Cnt α) : (tabS f).val = fun k => (f k).val := by
  funext k
  rcases k with i | i <;> simp [tabS]

lemma tabS_cost_le {B : ℕ} (f : Fin n ⊕ Fin n → Cnt α) (h : ∀ k, (f k).cost ≤ B) :
    (tabS f).cost ≤ 2 * n * (B + 1) := by
  simp only [tabS, cost_bind, cost_pure, add_zero]
  have h1 := tabC_cost_le (fun i => f (Sum.inl i)) fun i => h _
  have h2 := tabC_cost_le (fun i => f (Sum.inr i)) fun i => h _
  calc _ ≤ n * (B + 1) + n * (B + 1) := Nat.add_le_add h1 h2
    _ = 2 * n * (B + 1) := by ring

/-- A counted sum over `Fin n ⊕ Fin n`. -/
def sumS (f : Fin n ⊕ Fin n → Cnt ℤ) : Cnt ℤ := do
  let l ← sumZC n fun i => f (Sum.inl i)
  let r ← sumZC n fun i => f (Sum.inr i)
  addZ l r

@[simp] lemma sumS_val (f : Fin n ⊕ Fin n → Cnt ℤ) : (sumS f).val = ∑ k, (f k).val := by
  simp [sumS, Fintype.sum_sum_type]

lemma sumS_cost_le {w Z B : ℕ} (f : Fin n ⊕ Fin n → Cnt ℤ) (hv : ∀ k, |(f k).val| < 2 ^ w)
    (hc : ∀ k, (f k).cost ≤ B) (hZ : 2 * n * 2 ^ w ≤ 2 ^ Z) :
    (sumS f).cost ≤ 2 * n * (B + cB Z) + cB Z := by
  have hZ' : n * 2 ^ w ≤ 2 ^ Z := le_trans (Nat.mul_le_mul_right _ (by omega)) hZ
  simp only [sumS, cost_bind, addZ_cost]
  have h1 := sumZC_cost_le n (fun i => f (Sum.inl i)) (fun i => hv _) (fun i => hc _) hZ'
  have h2 := sumZC_cost_le n (fun i => f (Sum.inr i)) (fun i => hv _) (fun i => hc _) hZ'
  have h3 := cZ_le (abs_sumZC_lt _ (fun i => hv (Sum.inl i)) hZ')
    (abs_sumZC_lt _ (fun i => hv (Sum.inr i)) hZ')
  calc _ ≤ n * (B + cB Z) + (n * (B + cB Z) + cB Z) := by omega
    _ = 2 * n * (B + cB Z) + cB Z := by ring

lemma card_sumFin (n : ℕ) : Fintype.card (Fin n ⊕ Fin n) = 2 * n := by
  rw [Fintype.card_sum, Fintype.card_fin]; ring

/-! ### The integer test matrix -/

/-- **The counted integer real form** `G = 2^e realEmb(Y)`: the blocks `[[Re, −Im], [Im, Re]]`
of the numerators, one negation per entry of the upper right block. -/
def gRC (X : DM n n) : Cnt (Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℤ) :=
  tabS fun k => tabS fun l =>
    match k, l with
    | .inl i, .inl j => pure (X i j).1
    | .inl i, .inr j => negZ (X i j).2
    | .inr i, .inl j => pure (X i j).2
    | .inr i, .inr j => pure (X i j).1

/-- The integer real form of the represented matrix, at every exponent. -/
lemma gRC_val (e : ℕ) (X : DM n n) : (gRC X).val = gR (toC e X) e := by
  funext k l
  rcases k with i | i <;> rcases l with j | j <;> simp [gRC, gR, numRe_toC, numIm_toC]

lemma abs_gRC_lt {w : ℕ} {X : DM n n} (hX : Bnd w X) (k l : Fin n ⊕ Fin n) :
    |(gRC X).val k l| < 2 ^ w := by
  rw [gRC_val 0]
  exact abs_gR_le (toC 0 X) (mgd_toC 0 hX) k l

lemma gRC_cost_le {w : ℕ} {X : DM n n} (hX : Bnd w X) :
    (gRC X).cost ≤ 2 * n * (2 * n * (cB w + 1) + 1) := by
  refine tabS_cost_le _ fun k => tabS_cost_le _ fun l => ?_
  rcases k with i | i <;> rcases l with j | j <;>
    simp only [cost_pure, negZ_cost, Nat.zero_le]
  exact cZ0_le (hX i j).2

/-- **The counted Gram matrix** `GᵀG`: `2n` products and `2n + 1` additions per entry. -/
def gramC (G : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℤ) :
    Cnt (Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℤ) :=
  tabS fun k => tabS fun l => sumS fun t => mulZ (G t k) (G t l)

lemma gramC_val (G : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℤ) : (gramC G).val = Gᵀ * G := by
  funext k l
  simp [gramC, Matrix.mul_apply]

lemma abs_gram_lt {w : ℕ} {G : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℤ}
    (hG : ∀ k l, |G k l| < 2 ^ w) (k l : Fin n ⊕ Fin n) :
    |(Gᵀ * G) k l| < 2 ^ (2 * w + Nat.clog 2 (2 * n)) := by
  rw [Matrix.mul_apply]
  refine abs_sum_lt (w := w + w) _ (fun t => ?_) ?_
  · rw [Matrix.transpose_apply]; exact abs_mul_lt (hG t k) (hG t l)
  · rw [card_sumFin, show 2 * w = w + w by ring]; exact clog_le _ _

lemma gramC_cost_le {w Z : ℕ} {G : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℤ}
    (hG : ∀ k l, |G k l| < 2 ^ w) (hZ : 2 * w + Nat.clog 2 (2 * n) ≤ Z) :
    (gramC G).cost ≤ 2 * n * (2 * n * ((4 * n + 1) * cB Z + 1) + 1) := by
  refine tabS_cost_le _ fun k => tabS_cost_le _ fun l => ?_
  have hw : w ≤ Z := by omega
  have h := sumS_cost_le (w := w + w) (Z := Z) (B := cB Z) (fun t => mulZ (G t k) (G t l))
    (fun t => abs_mul_lt (hG t k) (hG t l))
    (fun t => cZ_le (abs_lt_mono (hG t k) hw) (abs_lt_mono (hG t l) hw))
    (le_trans (clog_le (2 * n) (w + w)) (Nat.pow_le_pow_right (by norm_num) (by omega)))
  calc _ ≤ 2 * n * (cB Z + cB Z) + cB Z := h
    _ = (4 * n + 1) * cB Z := by ring

/-- A counted comparison of two indices of `Fin n ⊕ Fin n`. -/
def eqS : Fin n ⊕ Fin n → Fin n ⊕ Fin n → Cnt Bool
  | .inl i, .inl j => eqN i.val j.val
  | .inr i, .inr j => eqN i.val j.val
  | .inl _, .inr _ => pure false
  | .inr _, .inl _ => pure false

@[simp] lemma eqS_val (k l : Fin n ⊕ Fin n) : (eqS k l).val = decide (k = l) := by
  rcases k with i | i <;> rcases l with j | j <;> simp [eqS, Fin.val_inj]

lemma eqS_cost_le (k l : Fin n ⊕ Fin n) : (eqS k l).cost ≤ cN n n := by
  rcases k with i | i <;> rcases l with j | j <;> simp only [eqS, Gen.eqN_cost, cost_pure] <;>
    first | exact Gen.cN_mono i.isLt.le j.isLt.le | exact Nat.zero_le _

/-- The final entry of the test matrix, counted: `num 4^e [k = l] − den Q_kl`. -/
def hintEntry (Q : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℤ) (c : ℤ) (den : ℕ)
    (k l : Fin n ⊕ Fin n) : Cnt ℤ := do
  let d ← mulZ den (Q k l)
  let t ← eqS k l
  subZ (if t then c else 0) d

/-- **The counted integer test matrix** `num 4^e I − den GᵀG` over `Fin n ⊕ Fin n`. -/
def hintC (X : DM n n) (e num den : ℕ) : Cnt (Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℤ) := do
  let G ← gRC X
  let Q ← gramC G
  let e₂ ← addN e e
  let p ← Gen.pow2C e₂
  let c ← mulZ num p
  tabS fun k => tabS fun l => hintEntry Q c den k l

lemma four_pow (e : ℕ) : (4 : ℤ) ^ e = 2 ^ (e + e) := by
  rw [← two_mul, pow_mul]; norm_num

/-- The counted test matrix is `num 4^e I − den GᵀG`, `G = gR (toC e X) e`. -/
lemma hintC_val (X : DM n n) (e num den : ℕ) : (hintC X e num den).val =
    (num * 4 ^ e : ℤ) • (1 : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℤ) -
      (den : ℤ) • ((gR (toC e X) e)ᵀ * gR (toC e X) e) := by
  funext k l
  simp only [hintC, hintEntry, val_bind, tabS_val, mulZ_val, eqS_val, subZ_val, gramC_val,
    gRC_val e, Gen.pow2C_val, addN_val, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply,
    smul_eq_mul, decide_eq_true_eq, four_pow]
  split_ifs <;> push_cast <;> ring

/-- The bit bound of the computation of the test matrix:
`zH = 2w + ⌈log₂ 2n⌉ + size den + size num + 2e + 2`. -/
def zH (n e w num den : ℕ) : ℕ :=
  2 * w + Nat.clog 2 (2 * n) + Nat.size den + Nat.size num + 2 * e + 2

lemma abs_natCast_lt_size (a : ℕ) : |(a : ℤ)| < 2 ^ Nat.size a := by
  rw [abs_of_nonneg (Int.natCast_nonneg a)]
  exact_mod_cast Nat.lt_size_self a

lemma abs_two_pow_lt (k : ℕ) : |((2 ^ k : ℕ) : ℤ)| < 2 ^ (k + 1) := by
  have := abs_natCast_lt_size (2 ^ k)
  rwa [Nat.size_pow] at this

lemma hintEntry_cost_le {w e num den : ℕ} {Q : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℤ}
    (hQ : ∀ k l, |Q k l| < 2 ^ (2 * w + Nat.clog 2 (2 * n))) {c : ℤ}
    (hc : |c| < 2 ^ zH n e w num den) (k l : Fin n ⊕ Fin n) :
    (hintEntry Q c den k l).cost ≤ 3 * cB (zH n e w num den) := by
  set Z := zH n e w num den with hZdef
  have hden : |(den : ℤ)| < 2 ^ Z :=
    abs_lt_mono (abs_natCast_lt_size den) (by simp only [hZdef, zH]; omega)
  have hQ' : |Q k l| < 2 ^ Z := abs_lt_mono (hQ k l) (by simp only [hZdef, zH]; omega)
  have hd : |(den : ℤ) * Q k l| < 2 ^ Z :=
    abs_lt_mono (abs_mul_lt (abs_natCast_lt_size den) (hQ k l)) (by simp only [hZdef, zH]; omega)
  have hn : n < 2 ^ Z := by
    have h1 : 2 * n ≤ 2 ^ Nat.clog 2 (2 * n) := Nat.le_pow_clog (by norm_num) _
    have h2 : 2 ^ Nat.clog 2 (2 * n) < 2 ^ Z :=
      Nat.pow_lt_pow_right (by norm_num) (by simp only [hZdef, zH]; omega)
    omega
  simp only [hintEntry, cost_bind, mulZ_cost, subZ_cost, mulZ_val]
  have h1 := cZ_le hden hQ'
  have h2 : (eqS k l).cost ≤ cB Z := (eqS_cost_le k l).trans (cN_le_cB hn hn)
  have h3 : cN (if (eqS k l).val = true then c else 0).natAbs ((den : ℤ) * Q k l).natAbs ≤
      cB Z := by
    refine cZ_le ?_ hd
    split_ifs
    · exact hc
    · simp
  omega

lemma hint_arith (n e C A B c₃ c₄ c₅ F : ℕ) (hC : 1 ≤ C) (hA : A ≤ 2 * n * (2 * n * (C + 1) + 1))
    (hB : B ≤ 2 * n * (2 * n * ((4 * n + 1) * C + 1) + 1)) (h₃ : c₃ ≤ C) (h₄ : c₄ ≤ (e + e) * C)
    (h₅ : c₅ ≤ C) (hF : F ≤ 2 * n * (2 * n * (3 * C + 1) + 1)) :
    A + (B + (c₃ + (c₄ + (c₅ + F)))) ≤ (16 * (n + 1) ^ 3 + 2 * e) * C := by
  have k1 : n * n * 1 ≤ n * n * C := Nat.mul_le_mul_left _ hC
  have k2 : n * 1 ≤ n * C := Nat.mul_le_mul_left _ hC
  nlinarith [k1, k2]

/-- **The cost of the counted test matrix**: at most `(16 (n + 1)³ + 2e) cB(zH)`. -/
theorem hintC_cost_le {w : ℕ} {X : DM n n} (hX : Bnd w X) (e num den : ℕ) :
    (hintC X e num den).cost ≤ (16 * (n + 1) ^ 3 + 2 * e) * cB (zH n e w num den) := by
  set Z := zH n e w num den with hZdef
  have hG := abs_gRC_lt hX
  have h1 : (gRC X).cost ≤ 2 * n * (2 * n * (cB Z + 1) + 1) := by
    refine (gRC_cost_le hX).trans ?_
    have : cB w ≤ cB Z := cB_mono (by simp only [hZdef, zH]; omega)
    gcongr
  have h2 := gramC_cost_le (Z := Z) hG (by simp only [hZdef, zH]; omega)
  have he : e < 2 ^ Z := lt_of_lt_of_le Nat.lt_two_pow_self
    (Nat.pow_le_pow_right (by norm_num) (by simp only [hZdef, zH]; omega))
  have h3 : cN e e ≤ cB Z := cN_le_cB he he
  have h4 : (Gen.pow2C (e + e)).cost ≤ (e + e) * cB Z :=
    (Gen.pow2C_cost_le _).trans (Nat.mul_le_mul_left _ (cB_mono (by simp only [hZdef, zH]; omega)))
  have hnum : |(num : ℤ)| < 2 ^ Z :=
    abs_lt_mono (abs_natCast_lt_size num) (by simp only [hZdef, zH]; omega)
  have hp : |((2 ^ (e + e) : ℕ) : ℤ)| < 2 ^ Z :=
    abs_lt_mono (abs_two_pow_lt (e + e)) (by simp only [hZdef, zH]; omega)
  have h5 := cZ_le hnum hp
  have hc : |(num : ℤ) * ((2 ^ (e + e) : ℕ) : ℤ)| < 2 ^ Z :=
    abs_lt_mono (abs_mul_lt (abs_natCast_lt_size num) (abs_two_pow_lt (e + e)))
      (by simp only [hZdef, zH]; omega)
  have hQ : ∀ k l, |(gramC (gRC X).val).val k l| < 2 ^ (2 * w + Nat.clog 2 (2 * n)) := by
    rw [gramC_val]; exact abs_gram_lt hG
  have h6 := tabS_cost_le _ fun k => tabS_cost_le _ fun l => hintEntry_cost_le hQ hc k l
  simp only [hintC, cost_bind, addN_cost, mulZ_cost, addN_val, Gen.pow2C_val]
  exact hint_arith n e (cB Z) _ _ _ _ _ _ (one_le_cB Z) h1 h2 h3 h4 h5 h6

/-! ### The test matrix in the index order of the compiler -/

variable {ι : Type} [Fintype ι] [DecidableEq ι] [Rk ι]

/-- The index order of the compiler (`hintF`): the explicit ranking `realIdx` of `ι ⊕ ι`, then
`ρ` on both summands. -/
def hEqv (ρ : ι ≃ Fin n) : Fin (Fintype.card (ι ⊕ ι)) ≃ Fin n ⊕ Fin n :=
  (realIdx ι).symm.trans (Equiv.sumCongr ρ ρ)

/-- **The counted integer test matrix in the index order of the compiler**: `hintC`, read along
`hEqv ρ` (a relabelling of the indices, no arithmetic). -/
def hintFC (ρ : ι ≃ Fin n) (X : DM n n) (e num den : ℕ) :
    Cnt (Matrix (Fin (Fintype.card (ι ⊕ ι))) (Fin (Fintype.card (ι ⊕ ι))) ℤ) := do
  let K ← hintC X e num den
  pure (K.submatrix (hEqv ρ) (hEqv ρ))

omit [Fintype ι] [DecidableEq ι] [Rk ι] in
/-- **Every `MGD e w` matrix over `ι ≃ Fin n` is read from numerators** over `Fin n`. -/
lemma toC_ofM_submatrix (ρ : ι ≃ Fin n) {e w : ℕ} {Y : Matrix ι ι ℂ} (hY : MGD e w Y) :
    (toC e (ofM e (Y.submatrix ρ.symm ρ.symm))).submatrix ρ ρ = Y := by
  rw [toC_ofM (hY.submatrix _ _)]
  ext i j
  simp

omit [Fintype ι] [DecidableEq ι] [Rk ι] in
lemma bnd_ofM_submatrix (ρ : ι ≃ Fin n) {e w : ℕ} {Y : Matrix ι ι ℂ} (hY : MGD e w Y) :
    Bnd w (ofM e (Y.submatrix ρ.symm ρ.symm)) :=
  bnd_ofM (hY.submatrix _ _)

omit [Fintype ι] [DecidableEq ι] [Rk ι] in
lemma gR_submatrix {κ : Type} [Fintype κ] [DecidableEq κ] (Y : Matrix κ κ ℂ) (ρ : ι → κ)
    (e : ℕ) (k l : ι ⊕ ι) :
    gR (Y.submatrix ρ ρ) e k l = gR Y e (Sum.map ρ ρ k) (Sum.map ρ ρ l) := by
  rcases k with i | i <;> rcases l with j | j <;> simp [gR, numRe, numIm]

/-- **The counted test matrix is `hintF`** of `Y = (toC e X)(ρ ·, ρ ·)`, exactly as charged by
the compiler. -/
theorem hintFC_val (ρ : ι ≃ Fin n) (X : DM n n) (e num den : ℕ) :
    (hintFC ρ X e num den).val = hintF ((toC e X).submatrix ρ ρ) e num den := by
  ext k l
  have hk : ∀ x, hEqv ρ x = Equiv.sumCongr ρ ρ ((realIdx ι).symm x) :=
    fun _ => rfl
  simp only [hintFC, val_bind, val_pure, hintC_val, hintF, Matrix.submatrix_apply,
    Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Matrix.mul_apply,
    Matrix.transpose_apply, hk, (Equiv.sumCongr ρ ρ).injective.eq_iff]
  congr 2
  rw [← (Equiv.sumCongr ρ ρ).sum_comp]
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [gR_submatrix, gR_submatrix]
  rfl

omit [DecidableEq ι] in
lemma hintFC_cost (ρ : ι ≃ Fin n) (X : DM n n) (e num den : ℕ) :
    (hintFC ρ X e num den).cost = (hintC X e num den).cost := by
  simp [hintFC]

/-! ### The operator-norm test -/

/-- **The executed operator-norm test**: the counted test matrix `hintF`, then the executed
elimination `psdQC`. -/
def normTestC (ρ : ι ≃ Fin n) (X : DM n n) (e num den : ℕ) : Cnt Bool := do
  let K ← hintFC ρ X e num den
  psdQC _ (Psd.ofInt K)

/-- The executed test is the test `Psd.psdQ` of `hintF`. -/
lemma normTestC_val_psdQ (ρ : ι ≃ Fin n) (X : DM n n) (e num den : ℕ) :
    (normTestC ρ X e num den).val =
      Psd.psdQ _ (Psd.ofInt (hintF ((toC e X).submatrix ρ ρ) e num den)) := by
  simp only [normTestC, val_bind, psdQC_val, hintFC_val]

/-- **The executed operator-norm test decides `‖Y‖ ≤ θ`**, equality included, for
`Y = (toC e X)(ρ ·, ρ ·)` and `θ ≥ 0` with `θ² = num/den` (`normTest_iff`). -/
theorem normTestC_val (ρ : ι ≃ Fin n) (X : DM n n) (e : ℕ) {θ : ℝ} (hθ : 0 ≤ θ)
    {num den : ℕ} (hden : 0 < den) (hq : θ ^ 2 = num / den) :
    (normTestC ρ X e num den).val = decide (‖(toC e X).submatrix ρ ρ‖ ≤ θ) := by
  obtain ⟨w, hw⟩ := exists_bnd X
  have h := normTest_iff ((toC e X).submatrix ρ ρ) ((mgd_toC e hw).submatrix ρ ρ) hθ hden hq
  rw [normTestC_val_psdQ, Bool.eq_iff_iff, h, decide_eq_true_iff]

/-- **The executed cost of the operator-norm test**: the counted test matrix, then at most the
charge `Psd.psdCost` of `hintF` (the charge of `tcC` and `acC` in `Algo/Compile.lean`). -/
theorem normTestC_cost_le (ρ : ι ≃ Fin n) (X : DM n n) (e num den : ℕ) :
    (normTestC ρ X e num den).cost ≤ (hintC X e num den).cost +
      Psd.psdCost _ (Psd.ofInt (hintF ((toC e X).submatrix ρ ρ) e num den)) := by
  simp only [normTestC, cost_bind, hintFC_cost]
  rw [hintFC_val]
  exact Nat.add_le_add_left (psdQC_cost_le _ _) _

/-- **The executed operator-norm test costs polynomially**: at most `(16 (n + 1)³ + 2e) cB(zH)`
for the test matrix and the bound `5 (2n)³ cQ(4σ)` of `normTest_cost` for the elimination. -/
theorem normTestC_cost_le_poly (ρ : ι ≃ Fin n) {X : DM n n} {w : ℕ} (hX : Bnd w X)
    (e num den : ℕ) :
    (normTestC ρ X e num den).cost ≤ (16 * (n + 1) ^ 3 + 2 * e) * cB (zH n e w num den) +
      5 * (2 * n) ^ 3 * Psd.cQ (4 * Psd.sig (2 * n) (hintBound n e w num den)) := by
  have hc : Fintype.card ι = n := by rw [Fintype.card_congr ρ, Fintype.card_fin]
  have hc2 : Fintype.card (ι ⊕ ι) = 2 * n := by rw [Fintype.card_sum, hc]; ring
  have hb := normTest_cost _ ((mgd_toC e hX).submatrix ρ ρ) num den
  calc (normTestC ρ X e num den).cost ≤ (hintC X e num den).cost +
        Psd.psdCost _ (Psd.ofInt (hintF ((toC e X).submatrix ρ ρ) e num den)) :=
        normTestC_cost_le ρ X e num den
    _ ≤ (16 * (n + 1) ^ 3 + 2 * e) * cB (zH n e w num den) + 5 * (Fintype.card (ι ⊕ ι)) ^ 3 *
        Psd.cQ (4 * Psd.sig (Fintype.card (ι ⊕ ι)) (hintBound (Fintype.card ι) e w num den)) :=
        Nat.add_le_add (hintC_cost_le hX e num den) hb
    _ = _ := by rw [hc2, hc]

/-! ### Without relabelling (`ι = Fin n`) -/

/-- For `ι = Fin n`: the counted test matrix is `hintF (toC e X)`. -/
theorem hintFC_val_refl (X : DM n n) (e num den : ℕ) :
    (hintFC (Equiv.refl (Fin n)) X e num den).val = hintF (toC e X) e num den := by
  rw [hintFC_val, Equiv.coe_refl, Matrix.submatrix_id_id]

/-- For `ι = Fin n`: the executed operator-norm test decides `‖toC e X‖ ≤ θ`. -/
theorem normTestC_val_refl (X : DM n n) (e : ℕ) {θ : ℝ} (hθ : 0 ≤ θ) {num den : ℕ}
    (hden : 0 < den) (hq : θ ^ 2 = num / den) :
    (normTestC (Equiv.refl (Fin n)) X e num den).val = decide (‖toC e X‖ ≤ θ) := by
  rw [normTestC_val _ X e hθ hden hq, Equiv.coe_refl, Matrix.submatrix_id_id]

/-! ### The Frobenius test -/

/-- One term `a² + b²` of the Frobenius sum, counted. -/
def frobTerm (X : DM n n) (i j : Fin n) : Cnt ℤ := do
  let a ← mulZ (X i j).1 (X i j).1
  let b ← mulZ (X i j).2 (X i j).2
  addZ a b

/-- The counted Frobenius sum `∑ (a² + b²)` of the numerators. -/
def frobC (X : DM n n) : Cnt ℤ := sumZC n fun i => sumZC n fun j => frobTerm X i j

/-- **The executed Frobenius test**: the integer comparison `den ∑ (a² + b²) ≤ z num 4^e`. -/
def frobTestC (X : DM n n) (e z num den : ℕ) : Cnt Bool := do
  let s ← frobC X
  let l ← mulZ den s
  let e₂ ← addN e e
  let p ← Gen.pow2C e₂
  let r₁ ← mulZ z num
  let r ← mulZ r₁ p
  leZ l r

lemma frobTestC_val_int (X : DM n n) (e z num den : ℕ) : (frobTestC X e z num den).val =
    decide ((den : ℤ) * ∑ i, ∑ j, ((X i j).1 ^ 2 + (X i j).2 ^ 2) ≤ z * num * 4 ^ e) := by
  simp only [frobTestC, frobC, frobTerm, val_bind, sumZC_val, mulZ_val, addZ_val, addN_val,
    Gen.pow2C_val, leZ_val, four_pow, sq]
  push_cast
  rfl

omit [Rk ι] in
/-- **The executed Frobenius test decides `τ_z(Y) ≤ τ`** for `Y = (toC e X)(ρ ·, ρ ·)` and
`τ ≥ 0` with `τ² = num/den` (`frobTest_iff`). -/
theorem frobTestC_val (ρ : ι ≃ Fin n) (X : DM n n) (e : ℕ) {z : ℕ} (hz : 0 < z) {τ : ℝ}
    (hτ : 0 ≤ τ) {num den : ℕ} (hden : 0 < den) (hq : τ ^ 2 = num / den) :
    (frobTestC X e z num den).val = decide (Round.tau z ((toC e X).submatrix ρ ρ) ≤ τ) := by
  obtain ⟨w, hw⟩ := exists_bnd X
  have h := frobTest_iff ((toC e X).submatrix ρ ρ) ((mgd_toC e hw).submatrix ρ ρ) z hz hτ hden hq
  have hsum : ∑ i : ι, ∑ j : ι, ((numRe ((toC e X).submatrix ρ ρ) e i j) ^ 2 +
      (numIm ((toC e X).submatrix ρ ρ) e i j) ^ 2) =
      ∑ i : Fin n, ∑ j : Fin n, ((X i j).1 ^ 2 + (X i j).2 ^ 2) := by
    have e1 : ∀ i j : ι, (numRe ((toC e X).submatrix ρ ρ) e i j) ^ 2 +
        (numIm ((toC e X).submatrix ρ ρ) e i j) ^ 2 = (X (ρ i) (ρ j)).1 ^ 2 +
        (X (ρ i) (ρ j)).2 ^ 2 := fun i j => by
      rw [← numRe_toC e X, ← numIm_toC e X]; rfl
    simp only [e1]
    calc ∑ i : ι, ∑ j : ι, ((X (ρ i) (ρ j)).1 ^ 2 + (X (ρ i) (ρ j)).2 ^ 2) =
        ∑ i : ι, ∑ j : Fin n, ((X (ρ i) j).1 ^ 2 + (X (ρ i) j).2 ^ 2) :=
          Finset.sum_congr rfl fun i _ => ρ.sum_comp (fun j => (X (ρ i) j).1 ^ 2 +
            (X (ρ i) j).2 ^ 2)
      _ = _ := ρ.sum_comp (fun i => ∑ j : Fin n, ((X i j).1 ^ 2 + (X i j).2 ^ 2))
  rw [frobTestC_val_int, Bool.eq_iff_iff, decide_eq_true_iff, decide_eq_true_iff, ← hsum]
  exact h.symm

/-- For `ι = Fin n`: the executed Frobenius test decides `τ_z(toC e X) ≤ τ`. -/
theorem frobTestC_val_refl (X : DM n n) (e : ℕ) {z : ℕ} (hz : 0 < z) {τ : ℝ} (hτ : 0 ≤ τ)
    {num den : ℕ} (hden : 0 < den) (hq : τ ^ 2 = num / den) :
    (frobTestC X e z num den).val = decide (Round.tau z (toC e X) ≤ τ) := by
  rw [frobTestC_val (Equiv.refl (Fin n)) X e hz hτ hden hq, Equiv.coe_refl,
    Matrix.submatrix_id_id]

/-- The bit bound of the Frobenius test:
`zF = 2w + 2⌈log₂ n⌉ + size den + size z + size num + 2e + 2`. -/
def zF (n e w z num den : ℕ) : ℕ :=
  2 * w + 2 * Nat.clog 2 n + Nat.size den + Nat.size z + Nat.size num + 2 * e + 2

lemma frob_arith (n e C a b c₁ c₂ c₃ c₄ c₅ : ℕ) (hC : 1 ≤ C)
    (ha : a ≤ n * (n * (3 * C + C) + C)) (hb : b ≤ C) (h₁ : c₁ ≤ C) (h₂ : c₂ ≤ (e + e) * C)
    (h₃ : c₃ ≤ C) (h₄ : c₄ ≤ C) (h₅ : c₅ ≤ C) :
    a + (b + (c₁ + (c₂ + (c₃ + (c₄ + c₅))))) ≤ (4 * (n + 1) ^ 2 + 2 * e + 1) * C := by
  have k2 : n * 1 ≤ n * C := Nat.mul_le_mul_left _ hC
  nlinarith [k2]

/-- **The cost of the executed Frobenius test**: at most `(4 (n + 1)² + 2e + 1) cB(zF)`. -/
theorem frobTestC_cost_le {w : ℕ} {X : DM n n} (hX : Bnd w X) (e z num den : ℕ) :
    (frobTestC X e z num den).cost ≤ (4 * (n + 1) ^ 2 + 2 * e + 1) * cB (zF n e w z num den) := by
  set Z := zF n e w z num den with hZdef
  have hw : w ≤ Z := by simp only [hZdef, zF]; omega
  have hww : w + w ≤ Z := by simp only [hZdef, zF]; omega
  have hterm : ∀ i j, |(frobTerm X i j).val| < 2 ^ (w + w + 1) := fun i j => by
    have := GD.abs_add_lt (abs_mul_lt (hX i j).1 (hX i j).1) (abs_mul_lt (hX i j).2 (hX i j).2)
    rwa [max_self] at this
  have hterm_c : ∀ i j, (frobTerm X i j).cost ≤ 3 * cB Z := fun i j => by
    simp only [frobTerm, cost_bind, mulZ_cost, addZ_cost, mulZ_val]
    have h1 := cZ_le (abs_lt_mono (hX i j).1 hw) (abs_lt_mono (hX i j).1 hw)
    have h2 := cZ_le (abs_lt_mono (hX i j).2 hw) (abs_lt_mono (hX i j).2 hw)
    have h3 := cZ_le (abs_lt_mono (abs_mul_lt (hX i j).1 (hX i j).1) hww)
      (abs_lt_mono (abs_mul_lt (hX i j).2 (hX i j).2) hww)
    omega
  have hZ1 : n * 2 ^ (w + w + 1) ≤ 2 ^ Z :=
    (clog_le n _).trans (Nat.pow_le_pow_right (by norm_num) (by simp only [hZdef, zF]; omega))
  have hrow : ∀ i, |(sumZC n fun j => frobTerm X i j).val| < 2 ^ (w + w + 1 + Nat.clog 2 n) :=
    fun i => abs_sumZC_lt _ (hterm i) (clog_le n _)
  have hrow_c : ∀ i, (sumZC n fun j => frobTerm X i j).cost ≤ n * (3 * cB Z + cB Z) :=
    fun i => sumZC_cost_le n _ (hterm i) (hterm_c i) hZ1
  have hZ2 : n * 2 ^ (w + w + 1 + Nat.clog 2 n) ≤ 2 ^ Z :=
    (clog_le n _).trans (Nat.pow_le_pow_right (by norm_num) (by simp only [hZdef, zF]; omega))
  have hS_c : (frobC X).cost ≤ n * (n * (3 * cB Z + cB Z) + cB Z) :=
    sumZC_cost_le n _ hrow hrow_c hZ2
  have hS : |(frobC X).val| < 2 ^ (w + w + 1 + Nat.clog 2 n + Nat.clog 2 n) :=
    abs_sumZC_lt _ hrow (clog_le n _)
  have hden : |(den : ℤ)| < 2 ^ Z :=
    abs_lt_mono (abs_natCast_lt_size den) (by simp only [hZdef, zF]; omega)
  have hb := cZ_le hden (abs_lt_mono hS (by simp only [hZdef, zF]; omega))
  have hl : |(den : ℤ) * (frobC X).val| < 2 ^ Z :=
    abs_lt_mono (abs_mul_lt (abs_natCast_lt_size den) hS) (by simp only [hZdef, zF]; omega)
  have he : e < 2 ^ Z := lt_of_lt_of_le Nat.lt_two_pow_self
    (Nat.pow_le_pow_right (by norm_num) (by simp only [hZdef, zF]; omega))
  have h₁ : cN e e ≤ cB Z := cN_le_cB he he
  have h₂ : (Gen.pow2C (e + e)).cost ≤ (e + e) * cB Z :=
    (Gen.pow2C_cost_le _).trans (Nat.mul_le_mul_left _ (cB_mono (by simp only [hZdef, zF]; omega)))
  have hz : |(z : ℤ)| < 2 ^ Z :=
    abs_lt_mono (abs_natCast_lt_size z) (by simp only [hZdef, zF]; omega)
  have hnum : |(num : ℤ)| < 2 ^ Z :=
    abs_lt_mono (abs_natCast_lt_size num) (by simp only [hZdef, zF]; omega)
  have h₃ := cZ_le hz hnum
  have hr₁ : |(z : ℤ) * num| < 2 ^ Z :=
    abs_lt_mono (abs_mul_lt (abs_natCast_lt_size z) (abs_natCast_lt_size num))
      (by simp only [hZdef, zF]; omega)
  have hp : |((2 ^ (e + e) : ℕ) : ℤ)| < 2 ^ Z :=
    abs_lt_mono (abs_two_pow_lt (e + e)) (by simp only [hZdef, zF]; omega)
  have h₄ := cZ_le hr₁ hp
  have hr : |(z : ℤ) * num * ((2 ^ (e + e) : ℕ) : ℤ)| < 2 ^ Z :=
    abs_lt_mono (abs_mul_lt (abs_mul_lt (abs_natCast_lt_size z) (abs_natCast_lt_size num))
      (abs_two_pow_lt (e + e))) (by simp only [hZdef, zF]; omega)
  have h₅ := cZ_le hl hr
  simp only [frobTestC, cost_bind, mulZ_cost, addN_cost, leZ_cost, mulZ_val, addN_val,
    Gen.pow2C_val]
  exact frob_arith n e (cB Z) _ _ _ _ _ _ _ (one_le_cB Z) hS_c hb h₁ h₂ h₃ h₄ h₅

end X

end Algo

end Graded
