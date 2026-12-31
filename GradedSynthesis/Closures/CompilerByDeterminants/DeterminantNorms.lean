import GradedSynthesis.Algo.CostXAtt
import GradedSynthesis.Closures.CompilerByDeterminants.DeterminantTest

/-!
# The norm tests of Section 8 by determinants

The tests of Eqs. (242), (243) and (244), with the operator norms
tested as in the proof of Proposition 8.2: for `S = a I - Y† Y` we have `‖Y‖² ≤ a` if and only if
`S` is positive semidefinite, and we decide this from the coefficients of `det (t I + S)`.

* `normTestD`: the operator norm test; `normTestD_val`: it decides `‖Y‖ ≤ θ`, equality included.
* `cellTestD`, `nodeTestD`: both tests for one block and for all the blocks of a matrix.
* `rootTestD`: the test `‖B - A‖ ≤ c/4` for the clean block at the root.
* The answers are those of the tests by symmetric elimination, and `nodeTestD_cost_le`,
  `rootTestD_cost_le` bound the additional bit cost by that of the determinants (`detB`), which is
  polynomial by `pDetB`.
-/

open Matrix
open scoped Matrix.Norms.L2Operator ComplexOrder BigOperators

namespace Graded.Paper.DeterminantTest

open Graded.Algo Graded.Algo.X Graded.Exec Graded.Round Graded.Sec5 Graded.Depth

/-! ### The operator norm -/

section Norm

variable {n : ℕ}

/-- The complex matrix of an integer matrix in the real form `[[Re, -Im], [Im, Re]]`. -/
def ofReal (K : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℤ) : DM n n :=
  fun i j => (K (.inl i) (.inl j), K (.inr i) (.inl j))

/-- **Clearing the denominators**: the matrix we test is `num 4^e I - den X† X`, a positive multiple
of `a I - Y† Y` for `a = num / den` and `Y = 2^{-e} X`. -/
lemma toC_ofReal (X : DM n n) (e num den : ℕ) :
    toC 0 (ofReal (hintC X e num den).val) =
      (((num * 4 ^ e : ℕ) : ℝ) : ℂ) • (1 : Matrix (Fin n) (Fin n) ℂ) -
        ((den : ℝ) : ℂ) • ((toC 0 X)ᴴ * toC 0 X) := by
  ext i j
  simp only [toC_apply, ofReal, hintC_val, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply,
    Matrix.mul_apply, Matrix.transpose_apply, Fintype.sum_sum_type, gR, Matrix.fromBlocks_apply₁₁,
    Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂,
    Matrix.neg_apply, numRe_toC, numIm_toC, gdv, Matrix.conjTranspose_apply, smul_eq_mul,
    Sum.inl.injEq, reduceCtorEq, if_false, pow_zero, div_one]
  have e1 : ∀ t : Fin n, star (((X t i).1 : ℂ) + ((X t i).2 : ℂ) * Complex.I) *
      (((X t j).1 : ℂ) + ((X t j).2 : ℂ) * Complex.I) =
      ((X t i).1 * (X t j).1 : ℂ) + ((X t i).2 * (X t j).2 : ℂ) +
        (-((X t i).2 * (X t j).1 : ℂ) + ((X t i).1 * (X t j).2 : ℂ)) * Complex.I := fun t => by
    simp only [Complex.star_def, map_add, map_mul, Complex.conj_I, map_intCast]
    linear_combination (-((X t i).2 * (X t j).2 : ℂ)) * Complex.I_sq
  rw [Finset.sum_congr rfl fun t _ => e1 t]
  simp only [Finset.sum_add_distrib, ← Finset.sum_mul, Finset.sum_neg_distrib]
  split_ifs <;> push_cast <;> simp only [Finset.sum_neg_distrib, neg_mul] <;> ring

lemma isHermitian_ofReal (X : DM n n) (e num den : ℕ) :
    (toC 0 (ofReal (hintC X e num den).val)).IsHermitian := by
  rw [toC_ofReal]
  refine Matrix.IsHermitian.sub ?_ ?_
  · unfold Matrix.IsHermitian
    rw [Matrix.conjTranspose_smul, Matrix.conjTranspose_one, Complex.star_def, Complex.conj_ofReal]
  · unfold Matrix.IsHermitian
    rw [Matrix.conjTranspose_smul, Complex.star_def, Complex.conj_ofReal, Matrix.conjTranspose_mul,
      Matrix.conjTranspose_conjTranspose]

/-- **The operator norm test by determinants.** -/
def normTestD (X : DM n n) (e num den : ℕ) : Cnt Bool := do
  let K ← hintC X e num den
  detTestC (ofReal K)

/-- **The test decides `‖Y‖ ≤ θ`**, equality included, for `Y = 2^{-e} X` in any order of the
indices and `θ² = num / den`. -/
theorem normTestD_val {ι : Type} [Fintype ι] [DecidableEq ι] (ρ : ι ≃ Fin n) (X : DM n n) (e : ℕ)
    {θ : ℝ} (hθ : 0 ≤ θ) {num den : ℕ} (hden : 0 < den) (hq : θ ^ 2 = num / den) :
    (normTestD X e num den).val = decide (‖(toC e X).submatrix ρ ρ‖ ≤ θ) := by
  have hden' : (0 : ℝ) < den := by exact_mod_cast hden
  have h4 : (0 : ℝ) < 4 ^ e := by positivity
  set Y := toC e X with hY
  have hn : ‖Y.submatrix ρ ρ‖ = ‖Y‖ := by
    have h := normB_reindex ρ.symm Y
    rwa [Matrix.reindex_apply, Equiv.symm_symm] at h
  have hX : ‖toC 0 X‖ = 2 ^ e * ‖Y‖ := by
    have h := toC_exp 0 e X
    rw [zero_add] at h
    rw [hY, h, norm_smul, norm_inv, norm_pow, Complex.norm_ofNat, ← mul_assoc,
      mul_inv_cancel₀ (by positivity), one_mul]
  have h1 := opNorm_sq_le_iff (((Real.sqrt den : ℝ) : ℂ) • toC 0 X)
    (a := ((num * 4 ^ e : ℕ) : ℝ)) (Nat.cast_nonneg _)
  have e1 : (((Real.sqrt den : ℝ) : ℂ) • toC 0 X)ᴴ * (((Real.sqrt den : ℝ) : ℂ) • toC 0 X) =
      ((den : ℝ) : ℂ) • ((toC 0 X)ᴴ * toC 0 X) := by
    rw [Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, Complex.star_def,
      Complex.conj_ofReal, ← Complex.ofReal_mul, Real.mul_self_sqrt hden'.le]
  have e2 : ‖((Real.sqrt den : ℝ) : ℂ) • toC 0 X‖ ^ 2 = den * (4 ^ e * ‖Y‖ ^ 2) := by
    rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _), mul_pow,
      Real.sq_sqrt hden'.le, hX, mul_pow, ← pow_mul, mul_comm e 2, pow_mul]
    norm_num
  rw [e1, ← toC_ofReal, e2] at h1
  rw [Bool.eq_iff_iff, decide_eq_true_iff, hn]
  simp only [normTestD, val_bind]
  rw [detTestC_iff _ (isHermitian_ofReal X e num den), ← h1,
    ← pow_le_pow_iff_left₀ (norm_nonneg _) hθ two_ne_zero, hq, le_div_iff₀ hden']
  push_cast
  constructor
  · intro h
    have : 4 ^ e * (‖Y‖ ^ 2 * den) ≤ 4 ^ e * (num : ℝ) := by linarith
    exact le_of_mul_le_mul_left this h4
  · intro h
    have := mul_le_mul_of_nonneg_left h h4.le
    linarith

/-- The entries of the integer matrix we test. -/
lemma abs_hintC_le {w : ℕ} {X : DM n n} (hX : Bnd w X) (e num den : ℕ) (k l : Fin n ⊕ Fin n) :
    |(hintC X e num den).val k l| ≤ hintBound n e w num den := by
  rw [hintC_val, ← gRC_val e]
  set G := (gRC X).val with hG
  have hb : ∀ k l, |G k l| ≤ 2 ^ w := fun k l => (abs_gRC_lt hX k l).le
  have h1 : |(Gᵀ * G) k l| ≤ (2 * n : ℕ) * 4 ^ w := by
    rw [Matrix.mul_apply]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc _ ≤ ∑ _t : Fin n ⊕ Fin n, (4 : ℤ) ^ w := Finset.sum_le_sum fun t _ => by
          rw [Matrix.transpose_apply, abs_mul, show (4 : ℤ) = 2 * 2 by norm_num, mul_pow]
          exact mul_le_mul (hb t k) (hb t l) (abs_nonneg _) (by positivity)
      _ = _ := by rw [Finset.sum_const, Finset.card_univ, card_sumFin, nsmul_eq_mul]
  simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, hintBound]
  refine (abs_sub _ _).trans ?_
  push_cast at h1 ⊢
  refine add_le_add ?_ ?_
  · split_ifs
    · rw [mul_one, abs_of_nonneg (by positivity)]
    · rw [mul_zero, abs_zero]; positivity
  · rw [abs_mul, abs_of_nonneg (Int.natCast_nonneg den), mul_assoc]
    exact mul_le_mul_of_nonneg_left h1 (Int.natCast_nonneg den)

/-- The bound on the cost of the test by determinants in dimension `n`, for entries of magnitude at
most `H`. -/
def detB (n H : ℕ) : ℕ := 40 * (n + 1) ^ 4 * unitB n (minorB (entryB n H) n)

/-- **The bit cost of the operator norm test**: the calculation of the matrix we test, and the
determinants. -/
theorem normTestD_cost_le {w : ℕ} {X : DM n n} (hX : Bnd w X) (e num den : ℕ) :
    (normTestD X e num den).cost ≤
      (hintC X e num den).cost + detB n (hintBound n e w num den) := by
  have h : (detTestC (ofReal (hintC X e num den).val)).cost ≤ detB n (hintBound n e w num den) :=
    detTestC_cost_le (M₀ := hintBound n e w num den) (ofReal (hintC X e num den).val)
      (isHermitian_ofReal X e num den) fun i j =>
        ⟨abs_hintC_le hX e num den (.inl i) (.inl j), abs_hintC_le hX e num den (.inr i) (.inl j)⟩
  rw [normTestD, cost_bind]
  exact Nat.add_le_add_left h _

end Norm

/-- The bit lengths in the test: `O((n + w)²)` for entries of at most `w` bits in dimension `n`. -/
lemma len_le {n H w : ℕ} (hH : H ≤ 2 ^ w) :
    60 * ratSize (minorB (entryB n H) n) + lenB n (minorB (entryB n H) n) ≤
      4096 * (n + w + 3) ^ 2 := by
  have hfact : n.factorial ≤ 2 ^ (n * n) := by
    calc n.factorial ≤ n ^ n := Nat.factorial_le_pow n
      _ ≤ (2 ^ n) ^ n := Nat.pow_le_pow_left Nat.lt_two_pow_self.le n
      _ = 2 ^ (n * n) := by rw [← pow_mul]
  have hent : entryB n H ≤ 2 ^ (w + n + 2) := by
    unfold entryB
    have h1 : 2 ^ (w + n + 2) = 2 * (2 ^ w * 2 ^ n) + 2 * (2 ^ w * 2 ^ n) := by
      rw [pow_add, pow_add]; ring
    have h2 : 2 ^ w ≤ 2 ^ w * 2 ^ n := Nat.le_mul_of_pos_right _ (Nat.two_pow_pos n)
    have h3 : 2 ^ n ≤ 2 ^ w * 2 ^ n := Nat.le_mul_of_pos_left _ (Nat.two_pow_pos w)
    have h4 : n < 2 ^ n := Nat.lt_two_pow_self
    omega
  obtain ⟨b, hb⟩ : ∃ b, b = n * n + (w + n + 2) * n + 1 := ⟨_, rfl⟩
  have hB : minorB (entryB n H) n < 2 ^ b := by
    have h1 : minorB (entryB n H) n ≤ 2 ^ (n * n) * (2 ^ (w + n + 2)) ^ n :=
      Nat.mul_le_mul hfact (Nat.pow_le_pow_left hent n)
    rw [← pow_mul, ← pow_add] at h1
    exact lt_of_le_of_lt h1 (Nat.pow_lt_pow_right (by norm_num) (by omega))
  generalize minorB (entryB n H) n = B at hB ⊢
  have h1 : ratSize B ≤ 2 * (2 * b + 1) := by
    unfold ratSize
    refine Nat.mul_le_mul_left _ (Nat.size_le.2 ?_)
    have h2 : B ^ 2 < (2 ^ b) ^ 2 := Nat.pow_lt_pow_left hB two_ne_zero
    have h3 : 2 ^ (2 * b + 1) = 2 * (2 ^ b) ^ 2 := by rw [← pow_mul, pow_succ, mul_comm b 2]; ring
    omega
  have h2 : lenB n B ≤ (n + 1) + (n * n + b + (n + 1) * (n + 1)) := by
    unfold lenB termB
    refine Nat.add_le_add (Nat.size_le.2 Nat.lt_two_pow_self) (Nat.size_le.2 ?_)
    have h3 : (n + 1) ^ (n + 1) ≤ 2 ^ ((n + 1) * (n + 1)) := by
      rw [pow_mul]; exact Nat.pow_le_pow_left Nat.lt_two_pow_self.le _
    have h4 : n.factorial * B < 2 ^ (n * n) * 2 ^ b :=
      lt_of_le_of_lt (Nat.mul_le_mul_right _ hfact)
        (Nat.mul_lt_mul_of_pos_left hB (Nat.two_pow_pos _))
    rw [pow_add 2 (n * n + b), pow_add 2 (n * n)]
    exact lt_of_le_of_lt (Nat.mul_le_mul_left _ h3)
      (Nat.mul_lt_mul_of_pos_right h4 (Nat.two_pow_pos _))
  have hbu : b ≤ 2 * (n + w + 3) ^ 2 := by rw [hb]; nlinarith
  have h3 : (n + 1) + (n * n + (n + 1) * (n + 1)) + 120 ≤ 100 * (n + w + 3) ^ 2 := by nlinarith
  omega

/-- **The cost of the test is polynomial** in the dimension and in the bit length of the entries. -/
theorem pDetB {Z n H w t : ℕ} (hZ : 4096 ≤ Z) (hH : H ≤ 2 ^ w) (hu : Pb Z (n + w + 3) t) :
    Pb Z (detB n H) (10 * t + 11) := by
  have hc : ∀ c, c ≤ 4096 → Pb Z c 1 := fun c h => by unfold Pb; rw [pow_one]; exact h.trans hZ
  have hZ1 : 1 ≤ Z := le_trans (by norm_num) hZ
  have hZ2 : 2 ≤ Z := le_trans (by norm_num) hZ
  have h1 : Pb Z (60 * ratSize (minorB (entryB n H) n) + lenB n (minorB (entryB n H) n))
      (1 + t * 2) := Pb.le (len_le hH) ((hc 4096 le_rfl).mul (hu.pow 2))
  have hU : Pb Z (unitB n (minorB (entryB n H) n)) (3 * (1 + t * 2) + 7) := h1.cQ hZ2
  have hn4 : Pb Z (40 * (n + 1) ^ 4) (1 + t * 4) :=
    (hc 40 (by norm_num)).mul ((Pb.le (by omega : n + 1 ≤ n + w + 3) hu).pow 4)
  exact Pb.mono hZ1 (hn4.mul hU) (by omega)

/-! ### The tests at a subdivision -/

lemma allC_cost_swap {B : ℕ} : ∀ (n : ℕ) (f g : Fin n → Cnt Bool), (∀ i, (f i).val = (g i).val) →
    (∀ i, (f i).cost ≤ (g i).cost + B) → (allC n f).cost ≤ (allC n g).cost + n * B
  | 0, _, _, _, _ => by simp [allC]
  | n + 1, f, g, hv, hc => by
    have ih := allC_cost_swap n (fun i => f i.succ) (fun i => g i.succ) (fun i => hv _) fun i => hc _
    have h0 := hc 0
    simp only [allC, cost_bind, hv 0]
    rw [Nat.succ_mul]
    split_ifs
    · omega
    · simp only [cost_pure]; omega

lemma allC_val_congr (n : ℕ) (f g : Fin n → Cnt Bool) (hv : ∀ i, (f i).val = (g i).val) :
    (allC n f).val = (allC n g).val := by simp only [allC_val, hv]

section Node

variable {l : ℕ}

/-- **Both tests for one block** at a subdivision, Eqs. (242) and (243), with the
operator norm tested by determinants. -/
def cellTestD (l h E : ℕ) (T : DM ((shp l).dim h) ((shp l).dim h)) : Cnt Bool := do
  let a ← normTestD T E (aNum l h) (aDen l h)
  if a then frobTestC T E ((shp l).dim h) (tNum l h) (tDen l h) else pure false

lemma aDen_pos (l h : ℕ) : 0 < aDen l h := by unfold aDen; positivity

lemma normTestD_eq_cell (h E : ℕ) (T : DM ((shp l).dim h) ((shp l).dim h)) :
    (normTestD T E (aNum l h) (aDen l h)).val =
      (normTestRC (rkIx (shp l) h) T E (aNum l h) (aDen l h)).val := by
  rw [normTestD_val (rkIx (shp l) h) T E (aS_nonneg l h) (aDen_pos l h) (aS_sq l h),
    normTestRC_val (rkIx (shp l) h) T E (aS_nonneg l h) (aDen_pos l h) (aS_sq l h)]

lemma cellTestD_eq (h E : ℕ) (T : DM ((shp l).dim h) ((shp l).dim h)) :
    (cellTestD l h E T).val = (cellTestC l h E T).val := by
  simp only [cellTestD, cellTestC, val_bind, normTestD_eq_cell]

lemma cellTestD_cost_le {h E w : ℕ} {T : DM ((shp l).dim h) ((shp l).dim h)} (hT : Bnd w T) :
    (cellTestD l h E T).cost ≤ (cellTestC l h E T).cost +
      detB ((shp l).dim h) (hintBound ((shp l).dim h) E w (aNum l h) (aDen l h)) := by
  have h1 := normTestD_cost_le hT E (aNum l h) (aDen l h)
  have h2 : (hintC T E (aNum l h) (aDen l h)).cost ≤
      (normTestRC (rkIx (shp l) h) T E (aNum l h) (aDen l h)).cost := by
    simp only [normTestRC, cost_bind, hintRC_cost]; omega
  simp only [cellTestD, cellTestC, cost_bind, normTestD_eq_cell]
  omega

/-- **The tests at a subdivision**: the matrix after the changes of basis and rescaling, then both
tests for each of its blocks. -/
def nodeTestD (l h e : ℕ) {r : ℕ} (sd : Bits (Fin r) × Bits (Fin r))
    (X : DM ((shp l).dim (h + 1)) ((shp l).dim (h + 1))) : Cnt Bool := do
  let P ← nodeProdC l h sd X
  allC ((shp l).R h) fun i => allC ((shp l).R h) fun j => do
    let T ← cellD P (i, j)
    cellTestD l h (e + 2 * EW l) T

lemma nodeTestD_eq (h e : ℕ) {r : ℕ} (sd : Bits (Fin r) × Bits (Fin r))
    (X : DM ((shp l).dim (h + 1)) ((shp l).dim (h + 1))) :
    (nodeTestD l h e sd X).val = (nodeTestC l h e sd X).val := by
  simp only [nodeTestD, nodeTestC, val_bind]
  exact allC_val_congr _ _ _ fun i => allC_val_congr _ _ _ fun j => by
    simp only [val_bind, cellTestD_eq]

/-- **The additional cost of the determinants at a subdivision**: one test for each block. -/
theorem nodeTestD_cost_le {h e w W : ℕ} {r : ℕ} (sd : Bits (Fin r) × Bits (Fin r))
    {X : DM ((shp l).dim (h + 1)) ((shp l).dim (h + 1))} (hX : Bnd w X) (hW : wCl l h w ≤ W) :
    (nodeTestD l h e sd X).cost ≤ (nodeTestC l h e sd X).cost + (shp l).R h * ((shp l).R h *
      detB ((shp l).dim h) (hintBound ((shp l).dim h) (e + 2 * EW l) W (aNum l h) (aDen l h))) := by
  simp only [nodeTestD, nodeTestC, cost_bind]
  rw [Nat.add_assoc]
  refine Nat.add_le_add_left (allC_cost_swap _ _ _ (fun i => allC_val_congr _ _ _ fun j => by
    simp only [val_bind, cellTestD_eq]) fun i => allC_cost_swap _ _ _ (fun j => by
      simp only [val_bind, cellTestD_eq]) fun j => ?_) _
  have hT : Bnd W (cellD (nodeProdC l h sd X).val (i, j)).val := by
    have hP := (bnd_nodeProdC l h sd hX).mono hW
    simp only [cellD, val_bind]
    exact bnd_subMD _ _ hP
  have := cellTestD_cost_le (E := e + 2 * EW l) hT
  simp only [cost_bind]
  omega

/-! ### The test at the root -/

variable {ι : Type} [Fintype ι] [DecidableEq ι] [Rk ι]

variable (ι) in
/-- **The test at the root**, Eq. (244): `‖B - A‖ ≤ c/4` for the clean block `B` and the
target `A`, with the operator norm tested by determinants. -/
def rootTestD (eb E : ℕ) (XB X : DM (Rk.card ι) (Rk.card ι)) : Cnt Bool := do
  let c ← Gen.ltC eb E
  let Y ← subAD eb E XB X
  normTestD Y (if c then E else eb) 1 (2 ^ 24)

lemma rootTestD_eq (eb E : ℕ) (XB X : DM (Rk.card ι) (Rk.card ι)) :
    (rootTestD ι eb E XB X).val = (rootTestC ι eb E XB X).val := by
  simp only [rootTestD, rootTestC, val_bind]
  rw [normTestD_val (Rk.eqv ι) _ _ (by norm_num) (by positivity) root_sq,
    normTestC_val (Rk.eqv ι) _ _ (by norm_num) (by positivity) root_sq]

omit [DecidableEq ι] in
/-- **The additional cost of the determinants at the root.** -/
theorem rootTestD_cost_le {eb E w w' W : ℕ} {XB X : DM (Rk.card ι) (Rk.card ι)} (hB : Bnd w XB)
    (hX : Bnd w' X) (hW : max w w' + (max eb E - min eb E) + 1 ≤ W) :
    (rootTestD ι eb E XB X).cost ≤ (rootTestC ι eb E XB X).cost +
      detB (Rk.card ι) (hintBound (Rk.card ι) (max eb E) W 1 (2 ^ 24)) := by
  have h1 := normTestD_cost_le ((bnd_subAD eb E hB hX).mono hW) (max eb E) 1 (2 ^ 24)
  have h2 : (hintC (subAD eb E XB X).val (max eb E) 1 (2 ^ 24)).cost ≤
      (normTestC (Rk.eqv ι) (subAD eb E XB X).val (max eb E) 1 (2 ^ 24)).cost := by
    simp only [normTestC, cost_bind, hintFC_cost]; omega
  simp only [rootTestD, rootTestC, cost_bind, Gen.ltC_val, decide_eq_true_eq, ite_lt_eq_max]
  omega

end Node

end Graded.Paper.DeterminantTest
