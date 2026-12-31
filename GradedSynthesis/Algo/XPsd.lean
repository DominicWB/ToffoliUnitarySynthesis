import GradedSynthesis.Algo.XMat

/-!
# The exact positive semidefiniteness test, executed (Section 8)

`psdQC n H` runs the symmetric elimination `Psd.psdQ` of `Algo/Psd.lean` with the counted
rational operations of `Algo/XArith.lean`:

* the pivot `a = H₀₀` is compared with zero (`cmpQ0`, one operation);
* if `a < 0` the test fails; if `a = 0` the pivot row is scanned (`zeroQ`, one operation per
  entry, stopping at the first nonzero entry) and the test continues on the lower-right block
  (an index shift, no arithmetic);
* if `a > 0` the Schur complement `S_ij = C_ij − b_i b_j / a` is computed entry by entry
  (`schurC`: one product, one quotient and one difference per entry, one more operation per
  cell) and the test continues on it.

**`psdQC_val`**: `(psdQC n H).val = Psd.psdQ n H`, so by `Psd.psdQ_iff` the executed test decides
nonnegativity of the quadratic form of every symmetric rational matrix.

**`psdQC_cost_le`**: the executed cost is at most `Psd.psdCost n H`, the charge of
`Algo/PsdSize.lean`, whose polynomial bound for integer matrices is `Psd.psdCost_le`
(`psdQC_cost_le_poly`). The three operations of a Schur entry act on operands of total size at
most the sum of the sizes of `a, b_i, b_j, C_ij` (`Psd.qsize_mul_le`, `Psd.qsize_div_le`); the
first of them acts on at most that sum less two, which leaves room for the cell charges
(`cQ_add_two_le`).
-/

open scoped BigOperators

namespace Graded

namespace Algo

namespace X

open Exec

/-! ### Sizes -/

/-- Every rational number has size at least one (its denominator is positive). -/
lemma one_le_qsize (a : ℚ) : 1 ≤ Psd.qsize a := by
  have := Nat.size_pos.2 a.den_pos
  unfold Psd.qsize
  omega

lemma cQ_add_two_le (s : ℕ) : Psd.cQ s + 2 ≤ Psd.cQ (s + 1) := by
  unfold Psd.cQ
  have h : (s + 1) ^ 3 + 1 ≤ (s + 1 + 1) ^ 3 := by
    have e : (s + 1 + 1) ^ 3 = (s + 1) ^ 3 + 3 * (s + 1) ^ 2 + 3 * (s + 1) + 1 := by ring
    omega
  omega

/-! ### The Schur complement -/

/-- Entry `(i, j)` of the Schur complement of the first diagonal entry, counted:
`C_ij − (b_i b_j)/a`. -/
def schurEntry {n : ℕ} (H : Matrix (Fin (n + 1)) (Fin (n + 1)) ℚ) (i j : Fin n) : Cnt ℚ := do
  let p ← mulQ (H i.succ 0) (H 0 j.succ)
  let q ← divQ p (H 0 0)
  subQ (H i.succ j.succ) q

/-- **The counted Schur complement**, entry by entry. -/
def schurC {n : ℕ} (H : Matrix (Fin (n + 1)) (Fin (n + 1)) ℚ) :
    Cnt (Matrix (Fin n) (Fin n) ℚ) :=
  tab2C n n (schurEntry H)

@[simp] lemma schurC_val {n : ℕ} (H : Matrix (Fin (n + 1)) (Fin (n + 1)) ℚ) :
    (schurC H).val = Psd.schur H := by
  funext i j
  simp [schurC, schurEntry, Psd.schur]

lemma schurEntry_cost_le {n : ℕ} (H : Matrix (Fin (n + 1)) (Fin (n + 1)) ℚ) (i j : Fin n) :
    (schurEntry H i j).cost + 2 ≤ 3 * Psd.cQ (Psd.qsize (H 0 0) + Psd.qsize (H i.succ 0) +
      Psd.qsize (H 0 j.succ) + Psd.qsize (H i.succ j.succ)) := by
  simp only [schurEntry, cost_bind, mulQ_cost, divQ_cost, subQ_cost, mulQ_val, divQ_val]
  have hp := Psd.qsize_mul_le (H i.succ 0) (H 0 j.succ)
  have hq := Psd.qsize_div_le (H i.succ 0 * H 0 j.succ) (H 0 0)
  have ha := one_le_qsize (H 0 0)
  have hc := one_le_qsize (H i.succ j.succ)
  have h1 := (cQ_add_two_le (Psd.qsize (H i.succ 0) + Psd.qsize (H 0 j.succ))).trans
    (Psd.cQ_mono (t := Psd.qsize (H 0 0) + Psd.qsize (H i.succ 0) + Psd.qsize (H 0 j.succ) +
      Psd.qsize (H i.succ j.succ)) (by omega))
  have h2 := Psd.cQ_mono (s := Psd.qsize (H i.succ 0 * H 0 j.succ) + Psd.qsize (H 0 0))
    (t := Psd.qsize (H 0 0) + Psd.qsize (H i.succ 0) + Psd.qsize (H 0 j.succ) +
      Psd.qsize (H i.succ j.succ)) (by omega)
  have h3 := Psd.cQ_mono (s := Psd.qsize (H i.succ j.succ) +
      Psd.qsize (H i.succ 0 * H 0 j.succ / H 0 0))
    (t := Psd.qsize (H 0 0) + Psd.qsize (H i.succ 0) + Psd.qsize (H 0 j.succ) +
      Psd.qsize (H i.succ j.succ)) (by omega)
  omega

/-- **The cost of the counted Schur complement** is at most the charge of `Psd.psdCost`. -/
lemma schurC_cost_le {n : ℕ} (H : Matrix (Fin (n + 1)) (Fin (n + 1)) ℚ) :
    (schurC H).cost ≤ ∑ i : Fin n, ∑ j : Fin n, 3 * Psd.cQ (Psd.qsize (H 0 0) +
      Psd.qsize (H i.succ 0) + Psd.qsize (H 0 j.succ) + Psd.qsize (H i.succ j.succ)) := by
  simp only [schurC, tab2C, tabC_cost]
  have hrow : ∀ i : Fin n, ∑ j, (schurEntry H i j).cost + n + 1 ≤
      ∑ j : Fin n, 3 * Psd.cQ (Psd.qsize (H 0 0) + Psd.qsize (H i.succ 0) +
        Psd.qsize (H 0 j.succ) + Psd.qsize (H i.succ j.succ)) := by
    intro i
    have hn : 1 ≤ n := Nat.one_le_iff_ne_zero.2 (Nat.pos_iff_ne_zero.1 (Fin.pos i))
    calc ∑ j, (schurEntry H i j).cost + n + 1 ≤ ∑ j : Fin n, ((schurEntry H i j).cost + 2) := by
          rw [Finset.sum_add_distrib]
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
          omega
      _ ≤ _ := Finset.sum_le_sum fun j _ => schurEntry_cost_le H i j
  calc ∑ i, (∑ j, (schurEntry H i j).cost + n) + n =
        ∑ i : Fin n, (∑ j, (schurEntry H i j).cost + n + 1) := by
        simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
          smul_eq_mul, mul_one]
    _ ≤ _ := Finset.sum_le_sum fun i _ => hrow i

/-! ### The executed test -/

/-- **The exact test executed in the counted monad**: symmetric elimination with counted
rational operations. -/
def psdQC : (n : ℕ) → Matrix (Fin n) (Fin n) ℚ → Cnt Bool
  | 0, _ => pure true
  | n + 1, H => do
    let s ← cmpQ0 (H 0 0)
    match s with
    | .lt => pure false
    | .eq => do
      let z ← allC n fun j => zeroQ (H 0 j.succ)
      if z then psdQC n (Psd.low H) else pure false
    | .gt => do
      let S ← schurC H
      psdQC n S

/-- **The executed test computes `Psd.psdQ`.** -/
theorem psdQC_val : ∀ (n : ℕ) (H : Matrix (Fin n) (Fin n) ℚ), (psdQC n H).val = Psd.psdQ n H
  | 0, _ => rfl
  | n + 1, H => by
    by_cases h1 : H 0 0 < 0
    · simp only [psdQC, val_bind, cmpQ0_val_lt h1, val_pure, Psd.psdQ, if_pos h1]
    · by_cases h2 : H 0 0 = 0
      · simp only [psdQC, val_bind, cmpQ0_val_eq h2, Psd.psdQ, if_neg h1, if_pos h2, allC_val,
          zeroQ_val, decide_eq_true_eq]
        by_cases h3 : ∀ j : Fin n, H 0 j.succ = 0
        · rw [if_pos h3, psdQC_val n]
          simp [h3]
        · rw [if_neg h3]
          simp [h3]
      · simp only [psdQC, val_bind, cmpQ0_val_gt h1 h2, schurC_val, psdQC_val n, Psd.psdQ,
          if_neg h1, if_neg h2]

/-- **The executed cost is at most the charge `Psd.psdCost`.** -/
theorem psdQC_cost_le : ∀ (n : ℕ) (H : Matrix (Fin n) (Fin n) ℚ),
    (psdQC n H).cost ≤ Psd.psdCost n H
  | 0, _ => le_refl 0
  | n + 1, H => by
    by_cases h1 : H 0 0 < 0
    · simp only [psdQC, cost_bind, cmpQ0_val_lt h1, cost_pure, cmpQ0_cost, Psd.psdCost,
        if_pos h1, le_refl]
    · by_cases h2 : H 0 0 = 0
      · simp only [psdQC, cost_bind, cmpQ0_val_eq h2, cmpQ0_cost, Psd.psdCost, if_neg h1,
          if_pos h2]
        have hall := allC_cost_le n fun j => zeroQ (H 0 j.succ)
        simp only [zeroQ_cost] at hall
        have hrec := psdQC_cost_le n (Psd.low H)
        split_ifs
        · omega
        · simp only [cost_pure]
          omega
      · simp only [psdQC, cost_bind, cmpQ0_val_gt h1 h2, cmpQ0_cost, schurC_val, Psd.psdCost,
          if_neg h1, if_neg h2]
        have hs := schurC_cost_le H
        have hrec := psdQC_cost_le n (Psd.schur H)
        omega

/-- **The executed test on an integer matrix costs at most `5 N³ cQ(4σ)`** (`Psd.psdCost_le`). -/
theorem psdQC_cost_le_poly {N : ℕ} (G : Matrix (Fin N) (Fin N) ℤ) {M : ℕ}
    (hG : ∀ i j, |G i j| ≤ M) :
    (psdQC N (Psd.ofInt G)).cost ≤ 5 * N ^ 3 * Psd.cQ (4 * Psd.sig N M) :=
  (psdQC_cost_le N _).trans (Psd.psdCost_le G hG)

/-- **The executed test decides nonnegativity** of the quadratic form of every symmetric rational
matrix (`Psd.psdQ_iff`). -/
theorem psdQC_iff {n : ℕ} (H : Matrix (Fin n) (Fin n) ℚ) (hS : Psd.Symm H) :
    (psdQC n H).val = true ↔ Psd.QN H := by
  rw [psdQC_val]; exact Psd.psdQ_iff n H hS

end X

end Algo

end Graded
