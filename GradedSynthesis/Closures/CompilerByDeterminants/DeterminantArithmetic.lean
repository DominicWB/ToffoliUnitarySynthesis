import GradedSynthesis.Algo.XMat
import GradedSynthesis.Algo.PsdSize
import GradedSynthesis.Closures.CompilerByDeterminants.DeterminantCriterion

/-!
# Gaussian elimination with rational arithmetic and its bit cost

The determinant of a matrix whose entries have rational real and imaginary parts, by Gaussian
elimination with exact rational arithmetic.  Every operation is charged its bit cost, and all the
fractions are kept in lowest terms.

* `mulP`, `divP`, `subP`: the arithmetic of pairs of rationals (real and imaginary part).
* `detC`: the determinant.  In each step we look for a nonzero entry in the first column, eliminate
  the column and continue with the remaining submatrix.
* `detC_val`: the value is the determinant.
* `sz_of_ratio`: a ratio of Gaussian integers of magnitude at most `B` has real and imaginary parts
  with numerators and denominators of `O(log B)` bits when we reduce them to lowest terms.
* `detC_cost_le`: since the entries at each step are ratios of minors, the cost of the elimination
  is at most `21 n³` operations on numbers of `O(log B)` bits, `B` the bound on the minors.
-/

open Matrix
open scoped BigOperators

namespace Graded.Paper.DeterminantTest

open Graded.Algo Graded.Algo.X Graded.Exec

/-! ### Sizes of sums -/

lemma size_add_le (x y : ℕ) : Nat.size (x + y) ≤ Nat.size x + Nat.size y + 1 := by
  rw [Nat.size_le]
  have h1 := Nat.lt_size_self x
  have h2 := Nat.lt_size_self y
  have h3 : 2 ^ Nat.size x ≤ 2 ^ (Nat.size x + Nat.size y) :=
    Nat.pow_le_pow_right (by norm_num) (by omega)
  have h4 : 2 ^ Nat.size y ≤ 2 ^ (Nat.size x + Nat.size y) :=
    Nat.pow_le_pow_right (by norm_num) (by omega)
  rw [pow_succ]
  omega

lemma qsize_add_le (a b : ℚ) : Psd.qsize (a + b) ≤ 2 * (Psd.qsize a + Psd.qsize b) + 1 := by
  have e : a + b = ((a.num * b.den + b.num * a.den : ℤ) : ℚ) / ((a.den * b.den : ℕ) : ℤ) := by
    have h1 : (a.den : ℚ) ≠ 0 := by exact_mod_cast a.den_ne_zero
    have h2 : (b.den : ℚ) ≠ 0 := by exact_mod_cast b.den_ne_zero
    conv_lhs => rw [← Rat.num_div_den a, ← Rat.num_div_den b]
    push_cast
    field_simp
  rw [e]
  refine (Psd.qsize_div_int_le _ _ (by
    exact_mod_cast Nat.mul_ne_zero a.den_ne_zero b.den_ne_zero)).trans ?_
  have h1 : (a.num * b.den + b.num * a.den : ℤ).natAbs ≤
      a.num.natAbs * b.den + b.num.natAbs * a.den := by
    refine (Int.natAbs_add_le _ _).trans (le_of_eq ?_)
    simp [Int.natAbs_mul]
  have h2 := (Psd.size_le_of_le h1).trans (size_add_le _ _)
  have h3 := Psd.size_mul_le a.num.natAbs b.den
  have h4 := Psd.size_mul_le b.num.natAbs a.den
  have h5 := Psd.size_mul_le a.den b.den
  rw [Int.natAbs_natCast]
  unfold Psd.qsize
  omega

lemma qsize_neg (a : ℚ) : Psd.qsize (-a) = Psd.qsize a := by simp [Psd.qsize]

lemma qsize_sub_le (a b : ℚ) : Psd.qsize (a - b) ≤ 2 * (Psd.qsize a + Psd.qsize b) + 1 := by
  rw [sub_eq_add_neg, ← qsize_neg b]
  exact qsize_add_le a (-b)

lemma one_le_cQ (s : ℕ) : 1 ≤ Psd.cQ s := by
  unfold Psd.cQ
  have : 1 ≤ (s + 1) ^ 3 := Nat.one_le_pow _ _ (by omega)
  omega

lemma cB_le_cQ (s : ℕ) : cB s ≤ Psd.cQ s := by
  unfold cB Psd.cQ
  have k1 : (2 * s + 1) ^ 2 ≤ (2 * (s + 1)) ^ 2 := Nat.pow_le_pow_left (by omega) 2
  have k2 : (s + 1) ^ 2 ≤ (s + 1) ^ 3 := Nat.pow_le_pow_right (by omega) (by norm_num)
  have k3 : (2 * (s + 1)) ^ 2 = 4 * (s + 1) ^ 2 := by ring
  omega

/-! ### Pairs of rationals -/

/-- The complex number with rational real and imaginary parts `q.1` and `q.2`. -/
noncomputable def toCx (q : ℚ × ℚ) : ℂ := (q.1 : ℂ) + (q.2 : ℂ) * Complex.I

lemma toCx_re (q : ℚ × ℚ) : (toCx q).re = q.1 := by simp [toCx]
lemma toCx_im (q : ℚ × ℚ) : (toCx q).im = q.2 := by simp [toCx]

/-- Both parts have size at most `s`. -/
def Sz (s : ℕ) (q : ℚ × ℚ) : Prop := Psd.qsize q.1 ≤ s ∧ Psd.qsize q.2 ≤ s

lemma Sz.mono {s t : ℕ} (h : s ≤ t) {q : ℚ × ℚ} (hq : Sz s q) : Sz t q :=
  ⟨hq.1.trans h, hq.2.trans h⟩

/-- The counted product. -/
def mulP (x y : ℚ × ℚ) : Cnt (ℚ × ℚ) := do
  let a ← mulQ x.1 y.1
  let b ← mulQ x.2 y.2
  let c ← mulQ x.1 y.2
  let d ← mulQ x.2 y.1
  let r ← subQ a b
  let i ← addQ c d
  pure (r, i)

/-- The counted quotient. -/
def divP (x y : ℚ × ℚ) : Cnt (ℚ × ℚ) := do
  let a ← mulQ x.1 y.1
  let b ← mulQ x.2 y.2
  let c ← mulQ x.2 y.1
  let d ← mulQ x.1 y.2
  let r ← addQ a b
  let i ← subQ c d
  let n₁ ← mulQ y.1 y.1
  let n₂ ← mulQ y.2 y.2
  let n ← addQ n₁ n₂
  let r' ← divQ r n
  let i' ← divQ i n
  pure (r', i')

/-- The counted difference. -/
def subP (x y : ℚ × ℚ) : Cnt (ℚ × ℚ) := do
  let r ← subQ x.1 y.1
  let i ← subQ x.2 y.2
  pure (r, i)

@[simp] lemma toCx_mulP (x y : ℚ × ℚ) : toCx (mulP x y).val = toCx x * toCx y := by
  simp only [mulP, val_bind, val_pure, mulQ_val, subQ_val, addQ_val, toCx]
  push_cast
  linear_combination (-(x.2 * y.2 : ℂ)) * Complex.I_sq

@[simp] lemma toCx_subP (x y : ℚ × ℚ) : toCx (subP x y).val = toCx x - toCx y := by
  simp only [subP, val_bind, val_pure, subQ_val, toCx]
  push_cast
  ring

lemma toCx_divP (x : ℚ × ℚ) {y : ℚ × ℚ} (hy : toCx y ≠ 0) :
    toCx (divP x y).val = toCx x / toCx y := by
  have hn : (y.1 * y.1 + y.2 * y.2 : ℚ) ≠ 0 := by
    intro h
    have h1 : y.1 = 0 := by nlinarith [mul_self_nonneg y.1, mul_self_nonneg y.2]
    have h2 : y.2 = 0 := by nlinarith [mul_self_nonneg y.1, mul_self_nonneg y.2]
    exact hy (by simp [toCx, h1, h2])
  have hn' : ((y.1 : ℂ) * y.1 + y.2 * y.2) ≠ 0 := by exact_mod_cast hn
  rw [eq_div_iff hy]
  simp only [divP, val_bind, val_pure, mulQ_val, subQ_val, addQ_val, divQ_val, toCx]
  push_cast
  rw [div_mul_eq_mul_div, ← add_div, div_mul_eq_mul_div, div_eq_iff hn']
  linear_combination ((x.2 * y.1 - x.1 * y.2) * y.2 : ℂ) * Complex.I_sq

lemma mulP_cost_le {a b : ℕ} {x y : ℚ × ℚ} (hx : Sz a x) (hy : Sz b y) :
    (mulP x y).cost ≤ 6 * Psd.cQ (2 * (a + b)) := by
  have h1 := Psd.qsize_mul_le x.1 y.1
  have h2 := Psd.qsize_mul_le x.2 y.2
  have h3 := Psd.qsize_mul_le x.1 y.2
  have h4 := Psd.qsize_mul_le x.2 y.1
  obtain ⟨hx1, hx2⟩ := hx
  obtain ⟨hy1, hy2⟩ := hy
  simp only [mulP, cost_bind, cost_pure, mulQ_cost, subQ_cost, addQ_cost, mulQ_val]
  have m : ∀ s, s ≤ 2 * (a + b) → Psd.cQ s ≤ Psd.cQ (2 * (a + b)) := fun s h => Psd.cQ_mono h
  have k1 := m (Psd.qsize x.1 + Psd.qsize y.1) (by omega)
  have k2 := m (Psd.qsize x.2 + Psd.qsize y.2) (by omega)
  have k3 := m (Psd.qsize x.1 + Psd.qsize y.2) (by omega)
  have k4 := m (Psd.qsize x.2 + Psd.qsize y.1) (by omega)
  have k5 := m (Psd.qsize (x.1 * y.1) + Psd.qsize (x.2 * y.2)) (by omega)
  have k6 := m (Psd.qsize (x.1 * y.2) + Psd.qsize (x.2 * y.1)) (by omega)
  omega

lemma mulP_sz {a b : ℕ} {x y : ℚ × ℚ} (hx : Sz a x) (hy : Sz b y) :
    Sz (4 * (a + b) + 1) (mulP x y).val := by
  have h1 := Psd.qsize_mul_le x.1 y.1
  have h2 := Psd.qsize_mul_le x.2 y.2
  have h3 := Psd.qsize_mul_le x.1 y.2
  have h4 := Psd.qsize_mul_le x.2 y.1
  have h5 := qsize_sub_le (x.1 * y.1) (x.2 * y.2)
  have h6 := qsize_add_le (x.1 * y.2) (x.2 * y.1)
  obtain ⟨hx1, hx2⟩ := hx
  obtain ⟨hy1, hy2⟩ := hy
  simp only [Sz, mulP, val_bind, val_pure, mulQ_val, subQ_val, addQ_val]
  omega

lemma subP_cost_le {a b : ℕ} {x y : ℚ × ℚ} (hx : Sz a x) (hy : Sz b y) :
    (subP x y).cost ≤ 2 * Psd.cQ (a + b) := by
  obtain ⟨hx1, hx2⟩ := hx
  obtain ⟨hy1, hy2⟩ := hy
  simp only [subP, cost_bind, cost_pure, subQ_cost]
  have k1 := Psd.cQ_mono (show Psd.qsize x.1 + Psd.qsize y.1 ≤ a + b by omega)
  have k2 := Psd.cQ_mono (show Psd.qsize x.2 + Psd.qsize y.2 ≤ a + b by omega)
  omega

lemma divP_cost_le {a b : ℕ} {x y : ℚ × ℚ} (hx : Sz a x) (hy : Sz b y) :
    (divP x y).cost ≤ 11 * Psd.cQ (4 * a + 12 * b + 2) := by
  have h1 := Psd.qsize_mul_le x.1 y.1
  have h2 := Psd.qsize_mul_le x.2 y.2
  have h3 := Psd.qsize_mul_le x.1 y.2
  have h4 := Psd.qsize_mul_le x.2 y.1
  have h5 := qsize_add_le (x.1 * y.1) (x.2 * y.2)
  have h6 := qsize_sub_le (x.2 * y.1) (x.1 * y.2)
  have h7 := Psd.qsize_mul_le y.1 y.1
  have h8 := Psd.qsize_mul_le y.2 y.2
  have h9 := qsize_add_le (y.1 * y.1) (y.2 * y.2)
  obtain ⟨hx1, hx2⟩ := hx
  obtain ⟨hy1, hy2⟩ := hy
  simp only [divP, cost_bind, cost_pure, mulQ_cost, subQ_cost, addQ_cost, divQ_cost, mulQ_val,
    addQ_val, subQ_val]
  have m : ∀ s, s ≤ 4 * a + 12 * b + 2 → Psd.cQ s ≤ Psd.cQ (4 * a + 12 * b + 2) :=
    fun s h => Psd.cQ_mono h
  have k1 := m (Psd.qsize x.1 + Psd.qsize y.1) (by omega)
  have k2 := m (Psd.qsize x.2 + Psd.qsize y.2) (by omega)
  have k3 := m (Psd.qsize x.2 + Psd.qsize y.1) (by omega)
  have k4 := m (Psd.qsize x.1 + Psd.qsize y.2) (by omega)
  have k5 := m (Psd.qsize (x.1 * y.1) + Psd.qsize (x.2 * y.2)) (by omega)
  have k6 := m (Psd.qsize (x.2 * y.1) + Psd.qsize (x.1 * y.2)) (by omega)
  have k7 := m (Psd.qsize y.1 + Psd.qsize y.1) (by omega)
  have k8 := m (Psd.qsize y.2 + Psd.qsize y.2) (by omega)
  have k9 := m (Psd.qsize (y.1 * y.1) + Psd.qsize (y.2 * y.2)) (by omega)
  have k10 := m (Psd.qsize (x.1 * y.1 + x.2 * y.2) + Psd.qsize (y.1 * y.1 + y.2 * y.2)) (by omega)
  have k11 := m (Psd.qsize (x.2 * y.1 - x.1 * y.2) + Psd.qsize (y.1 * y.1 + y.2 * y.2)) (by omega)
  omega

lemma divP_sz {a b : ℕ} {x y : ℚ × ℚ} (hx : Sz a x) (hy : Sz b y) :
    Sz (4 * a + 12 * b + 2) (divP x y).val := by
  have h1 := Psd.qsize_mul_le x.1 y.1
  have h2 := Psd.qsize_mul_le x.2 y.2
  have h3 := Psd.qsize_mul_le x.1 y.2
  have h4 := Psd.qsize_mul_le x.2 y.1
  have h5 := qsize_add_le (x.1 * y.1) (x.2 * y.2)
  have h6 := qsize_sub_le (x.2 * y.1) (x.1 * y.2)
  have h7 := Psd.qsize_mul_le y.1 y.1
  have h8 := Psd.qsize_mul_le y.2 y.2
  have h9 := qsize_add_le (y.1 * y.1) (y.2 * y.2)
  have h10 := Psd.qsize_div_le (x.1 * y.1 + x.2 * y.2) (y.1 * y.1 + y.2 * y.2)
  have h11 := Psd.qsize_div_le (x.2 * y.1 - x.1 * y.2) (y.1 * y.1 + y.2 * y.2)
  obtain ⟨hx1, hx2⟩ := hx
  obtain ⟨hy1, hy2⟩ := hy
  simp only [Sz, divP, val_bind, val_pure, mulQ_val, subQ_val, addQ_val, divQ_val]
  omega

/-! ### The elimination -/

/-- The complex matrix of a table of pairs. -/
noncomputable def castM {n : ℕ} (H : Fin n → Fin n → ℚ × ℚ) : Matrix (Fin n) (Fin n) ℂ :=
  Matrix.of fun i j => toCx (H i j)

/-- One entry of the remaining submatrix. -/
def elimEntry {n : ℕ} (H : Fin (n + 1) → Fin (n + 1) → ℚ × ℚ) (p : Fin (n + 1)) (i j : Fin n) :
    Cnt (ℚ × ℚ) := do
  let z ← mulP (H (p.succAbove i) 0) (H p j.succ)
  let q ← divP z (H p 0)
  subP (H (p.succAbove i) j.succ) q

/-- The first nonzero entry of a column. -/
def pivC : (n : ℕ) → (Fin n → ℚ × ℚ) → Cnt (Option (Fin n))
  | 0, _ => pure none
  | n + 1, f => do
    let a ← zeroQ (f 0).1
    let b ← zeroQ (f 0).2
    if a && b then do
      let r ← pivC n fun i => f i.succ
      pure (r.map Fin.succ)
    else pure (some 0)

/-- **The determinant by Gaussian elimination.** -/
def detC : (n : ℕ) → (Fin n → Fin n → ℚ × ℚ) → Cnt (ℚ × ℚ)
  | 0, _ => pure (1, 0)
  | n + 1, H => do
    let o ← pivC (n + 1) fun i => H i 0
    match o with
    | none => pure (0, 0)
    | some p => do
      let S ← tab2C n n (elimEntry H p)
      let d ← detC n S
      let x ← mulP (H p 0) d
      tick 1
      if (p : ℕ) % 2 = 0 then pure x else subP (0, 0) x

lemma toCx_eq_zero {q : ℚ × ℚ} : toCx q = 0 ↔ q.1 = 0 ∧ q.2 = 0 := by
  constructor
  · intro h
    have h1 := toCx_re q
    have h2 := toCx_im q
    rw [h] at h1 h2
    simp only [Complex.zero_re, Complex.zero_im] at h1 h2
    exact ⟨by exact_mod_cast h1.symm, by exact_mod_cast h2.symm⟩
  · rintro ⟨h1, h2⟩; simp [toCx, h1, h2]

lemma pivC_spec : ∀ (n : ℕ) (f : Fin n → ℚ × ℚ),
    ((pivC n f).val = none → ∀ i, toCx (f i) = 0) ∧
      ∀ p, (pivC n f).val = some p → toCx (f p) ≠ 0
  | 0, f => ⟨fun _ i => i.elim0, fun p => p.elim0⟩
  | n + 1, f => by
    obtain ⟨ih1, ih2⟩ := pivC_spec n fun i => f i.succ
    by_cases h : toCx (f 0) = 0
    · obtain ⟨h1, h2⟩ := toCx_eq_zero.1 h
      have hv : (pivC (n + 1) f).val = (pivC n fun i => f i.succ).val.map Fin.succ := by
        simp [pivC, h1, h2]
      rw [hv]
      refine ⟨fun hn => ?_, fun p hp => ?_⟩
      · have := ih1 (Option.map_eq_none_iff.1 hn)
        intro i
        refine Fin.cases h (fun j => this j) i
      · obtain ⟨q, hq, rfl⟩ := Option.map_eq_some_iff.1 hp
        exact ih2 q hq
    · have hv : (pivC (n + 1) f).val = some 0 := by
        have : ¬((f 0).1 = 0 ∧ (f 0).2 = 0) := fun h' => h (toCx_eq_zero.2 h')
        simp [pivC, this]
      rw [hv]
      refine ⟨fun hn => by simp at hn, fun p hp => ?_⟩
      rw [Option.some.injEq] at hp
      subst hp
      exact h

lemma pivC_cost_le {s : ℕ} : ∀ (n : ℕ) (f : Fin n → ℚ × ℚ), (∀ i, Sz s (f i)) →
    (pivC n f).cost ≤ n * (2 * Psd.cQ s)
  | 0, _, _ => by simp [pivC]
  | n + 1, f, hf => by
    have ih := pivC_cost_le n (fun i => f i.succ) fun i => hf i.succ
    have h1 := Psd.cQ_mono (hf 0).1
    have h2 := Psd.cQ_mono (hf 0).2
    simp only [pivC, cost_bind, zeroQ_cost]
    rw [Nat.succ_mul]
    split_ifs
    · simp only [cost_bind, cost_pure]; omega
    · simp only [cost_pure]; omega

/-- The table of the remaining submatrix. -/
lemma castM_elim {n : ℕ} (H : Fin (n + 1) → Fin (n + 1) → ℚ × ℚ) (p : Fin (n + 1))
    (hp : toCx (H p 0) ≠ 0) :
    castM (tab2C n n (elimEntry H p)).val = elim (castM H) p := by
  ext i j
  simp only [castM, tab2C_val, Matrix.of_apply, elimEntry, val_bind, toCx_subP, elim]
  rw [toCx_divP _ hp, toCx_mulP]

/-- **The value of the elimination is the determinant.** -/
theorem detC_val : ∀ (n : ℕ) (H : Fin n → Fin n → ℚ × ℚ), toCx (detC n H).val = (castM H).det
  | 0, H => by simp [detC, toCx]
  | n + 1, H => by
    obtain ⟨h1, h2⟩ := pivC_spec (n + 1) fun i => H i 0
    rcases hv : (pivC (n + 1) fun i => H i 0).val with _ | p
    · have h0 := det_zero_col (castM H) (h1 hv)
      rw [h0]
      simp [detC, hv, toCx]
    · have hp := h2 p hv
      have ih := detC_val n (tab2C n n (elimEntry H p)).val
      rw [castM_elim H p hp] at ih
      rw [det_elim (castM H) p hp]
      have hc : castM H p 0 = toCx (H p 0) := rfl
      simp only [detC, val_bind, hv]
      rcases Nat.mod_two_eq_zero_or_one (p : ℕ) with h | h
      · rw [if_pos h, (Nat.even_iff.2 h).neg_one_pow, one_mul, val_pure, toCx_mulP, ih, hc]
      · rw [if_neg (by omega), (Nat.odd_iff.2 h).neg_one_pow, toCx_subP, toCx_mulP, ih, hc]
        simp [toCx]

/-! ### Bit lengths -/

/-- The size of the real and imaginary parts of a ratio of Gaussian integers of magnitude at most
`B` in lowest terms. -/
def ratSize (B : ℕ) : ℕ := 2 * Nat.size (2 * B ^ 2)

/-- **The bit length of a ratio of Gaussian integers in lowest terms.** -/
lemma sz_of_ratio {B : ℕ} {q : ℚ × ℚ} {D z : ℂ} (hD : D ≠ 0) (h1 : IntB B D) (h2 : IntB B z)
    (h : toCx q = z / D) : Sz (ratSize B) q := by
  obtain ⟨a, b, rfl, ha, hb⟩ := h1
  obtain ⟨c, d, rfl, hc, hd⟩ := h2
  rw [eq_div_iff hD] at h
  have e1 := congrArg Complex.re h
  have e2 := congrArg Complex.im h
  simp only [Complex.mul_re, Complex.mul_im, toCx_re, toCx_im, Complex.add_re, Complex.add_im,
    Complex.intCast_re, Complex.intCast_im, Complex.I_re, Complex.I_im, mul_zero, mul_one,
    sub_zero, add_zero, zero_add] at e1 e2
  have f1 : q.1 * a - q.2 * b = c := by exact_mod_cast e1
  have f2 : q.1 * b + q.2 * a = d := by exact_mod_cast e2
  have hN : (a ^ 2 + b ^ 2 : ℤ) ≠ 0 := by
    intro h0
    have ha0 : a = 0 := by nlinarith [sq_nonneg a, sq_nonneg b]
    have hb0 : b = 0 := by nlinarith [sq_nonneg a, sq_nonneg b]
    exact hD (by simp [ha0, hb0])
  have hN' : ((a ^ 2 + b ^ 2 : ℤ) : ℚ) ≠ 0 := by exact_mod_cast hN
  have g1 : q.1 = ((c * a + d * b : ℤ) : ℚ) / ((a ^ 2 + b ^ 2 : ℤ) : ℚ) := by
    rw [eq_div_iff hN']; push_cast; linear_combination (a : ℚ) * f1 + (b : ℚ) * f2
  have g2 : q.2 = ((d * a - c * b : ℤ) : ℚ) / ((a ^ 2 + b ^ 2 : ℤ) : ℚ) := by
    rw [eq_div_iff hN']; push_cast; linear_combination (a : ℚ) * f2 - (b : ℚ) * f1
  have hB : ∀ x y : ℤ, |x| ≤ B → |y| ≤ B → |x * y| ≤ (B : ℤ) ^ 2 := fun x y hx hy => by
    rw [abs_mul, sq]; exact mul_le_mul hx hy (abs_nonneg _) (by positivity)
  have key : ∀ x : ℤ, |x| ≤ 2 * (B : ℤ) ^ 2 → Nat.size x.natAbs ≤ Nat.size (2 * B ^ 2) :=
    fun x hx => Psd.size_le_of_le (by
      have : ((x.natAbs : ℕ) : ℤ) ≤ ((2 * B ^ 2 : ℕ) : ℤ) := by
        rw [Int.natCast_natAbs]; push_cast; exact hx
      exact_mod_cast this)
  have b0 : |a ^ 2 + b ^ 2| ≤ 2 * (B : ℤ) ^ 2 := by
    have := hB a a ha ha; have := hB b b hb hb
    calc |a ^ 2 + b ^ 2| ≤ |a * a| + |b * b| := by rw [sq, sq]; exact abs_add_le _ _
      _ ≤ _ := by linarith
  have b1 : |c * a + d * b| ≤ 2 * (B : ℤ) ^ 2 := by
    have := hB c a hc ha; have := hB d b hd hb
    exact (abs_add_le _ _).trans (by linarith)
  have b2 : |d * a - c * b| ≤ 2 * (B : ℤ) ^ 2 := by
    have := hB d a hd ha; have := hB c b hc hb
    exact (abs_sub _ _).trans (by linarith)
  have s1 := Psd.qsize_div_int_le (c * a + d * b) (a ^ 2 + b ^ 2) hN
  have s2 := Psd.qsize_div_int_le (d * a - c * b) (a ^ 2 + b ^ 2) hN
  rw [← g1] at s1
  rw [← g2] at s2
  have k0 := key _ b0
  have k1 := key _ b1
  have k2 := key _ b2
  unfold Sz ratSize
  omega

lemma four_le_ratSize {B : ℕ} (hB : 1 ≤ B) : 4 ≤ ratSize B := by
  have h1 : Nat.size 2 ≤ Nat.size (2 * B ^ 2) :=
    Psd.size_le_of_le (by have : 1 ≤ B ^ 2 := Nat.one_le_pow _ _ hB; omega)
  have h2 : Nat.size 2 = 2 := by decide
  unfold ratSize
  omega

lemma one_le_minorB {M N : ℕ} (hM : 1 ≤ M) : 1 ≤ minorB M N :=
  Nat.mul_pos (Nat.factorial_pos N) (Nat.pow_pos hM)

lemma entry_sz {M k n N : ℕ} (hM : 1 ≤ M) {H : Fin n → Fin n → ℚ × ℚ}
    (h : MinorForm M k (castM H)) (hk : k + n ≤ N) (i j : Fin n) :
    Sz (ratSize (minorB M N)) (H i j) := by
  obtain ⟨D, z, hD, h1, h2, h3⟩ := h.entry i j
  have := i.isLt
  exact sz_of_ratio hD (h1.mono (minorB_mono hM (by omega))) (h2.mono (minorB_mono hM (by omega))) h3

lemma det_sz {M k n N : ℕ} (hM : 1 ≤ M) {H : Fin n → Fin n → ℚ × ℚ}
    (h : MinorForm M k (castM H)) (hk : k + n ≤ N) :
    Sz (ratSize (minorB M N)) (detC n H).val := by
  obtain ⟨D, z, hD, h1, h2, h3⟩ := h.det
  exact sz_of_ratio hD (h1.mono (minorB_mono hM (by omega))) (h2.mono (minorB_mono hM (by omega)))
    (by rw [detC_val, h3])

lemma elimEntry_cost_le {n s : ℕ} (hs : 1 ≤ s) {H : Fin (n + 1) → Fin (n + 1) → ℚ × ℚ}
    (hH : ∀ i j, Sz s (H i j)) (p : Fin (n + 1)) (i j : Fin n) :
    (elimEntry H p i j).cost ≤ 19 * Psd.cQ (60 * s) := by
  have c1 := mulP_cost_le (hH (p.succAbove i) 0) (hH p j.succ)
  have z1 := mulP_sz (hH (p.succAbove i) 0) (hH p j.succ)
  have c2 := divP_cost_le z1 (hH p 0)
  have z2 := divP_sz z1 (hH p 0)
  have c3 := subP_cost_le (hH (p.succAbove i) j.succ) z2
  have m : ∀ t, t ≤ 60 * s → Psd.cQ t ≤ Psd.cQ (60 * s) := fun t h => Psd.cQ_mono h
  have k1 := m (2 * (s + s)) (by omega)
  have k2 := m (4 * (4 * (s + s) + 1) + 12 * s + 2) (by omega)
  have k3 := m (s + (4 * (4 * (s + s) + 1) + 12 * s + 2)) (by omega)
  simp only [elimEntry, cost_bind]
  omega

/-- **The bit cost of the elimination**: at most `21 n³` operations on numbers whose size is that
of a ratio of minors in lowest terms, up to a constant factor. -/
theorem detC_cost_le {M N : ℕ} (hM : 1 ≤ M) : ∀ (n k : ℕ) (H : Fin n → Fin n → ℚ × ℚ),
    MinorForm M k (castM H) → k + n ≤ N →
    (detC n H).cost ≤ 21 * n ^ 3 * Psd.cQ (60 * ratSize (minorB M N))
  | 0, _, _, _, _ => by simp [detC]
  | n + 1, k, H, h, hk => by
    set s := ratSize (minorB M N) with hs
    set U := Psd.cQ (60 * s) with hU
    have hs4 : 4 ≤ s := four_le_ratSize (one_le_minorB hM)
    have hU1 : 1 ≤ U := one_le_cQ _
    have hH : ∀ i j, Sz s (H i j) := entry_sz hM h hk
    have c1 := pivC_cost_le (n + 1) (fun i => H i 0) fun i => hH i 0
    have m : ∀ t, t ≤ 60 * s → Psd.cQ t ≤ U := fun t h => Psd.cQ_mono h
    have m1 := m s (by omega)
    have c1' : (pivC (n + 1) fun i => H i 0).cost ≤ (n + 1) * (2 * U) :=
      c1.trans (Nat.mul_le_mul_left _ (by omega))
    have hcube : 21 * n ^ 3 * U + (21 * n ^ 2 + 2 * n + 11) * U ≤ 21 * (n + 1) ^ 3 * U := by
      rw [← Nat.add_mul]
      exact Nat.mul_le_mul_right _ (by nlinarith [sq_nonneg n])
    obtain ⟨-, h2⟩ := pivC_spec (n + 1) fun i => H i 0
    rcases hv : (pivC (n + 1) fun i => H i 0).val with _ | p
    · simp only [detC, cost_bind, hv, cost_pure]
      have : (n + 1) * (2 * U) ≤ (21 * n ^ 2 + 2 * n + 11) * U := by nlinarith
      omega
    · have hp := h2 p hv
      have hS := h.step p hp
      rw [← castM_elim H p hp] at hS
      have ih : (detC n (tab2C n n (elimEntry H p)).val).cost ≤ 21 * n ^ 3 * U :=
        detC_cost_le (N := N) hM n (k + 1) _ hS (by omega)
      have hd : Sz s _ := det_sz hM hS (by omega : k + 1 + n ≤ N)
      have c2 := tab2C_cost_le _ fun i j => elimEntry_cost_le (by omega : 1 ≤ s) hH p i j
      have c3 := mulP_cost_le (hH p 0) hd
      have z3 := mulP_sz (hH p 0) hd
      have z0 : Sz 1 ((0, 0) : ℚ × ℚ) := by constructor <;> simp [Psd.qsize]
      have c4 := subP_cost_le z0 z3
      have m3 := m (2 * (s + s)) (by omega)
      have m4 := m (1 + (4 * (s + s) + 1)) (by omega)
      have c2' : (tab2C n n (elimEntry H p)).cost ≤ 21 * n ^ 2 * U := by
        refine c2.trans ?_
        have : n ≤ n ^ 2 * U := by nlinarith [Nat.zero_le n, sq_nonneg n, Nat.le_self_pow two_ne_zero n]
        have h3 : n ^ 2 ≤ n ^ 2 * U := Nat.le_mul_of_pos_right _ hU1
        calc n * (n * (19 * U + 1) + 1) = 19 * (n ^ 2 * U) + n ^ 2 + n := by ring
          _ ≤ 21 * (n ^ 2 * U) := by omega
          _ = 21 * n ^ 2 * U := by ring
      have e : (21 * n ^ 2 + 2 * n + 11) * U = 21 * n ^ 2 * U + (n + 1) * (2 * U) + 9 * U := by ring
      have hlast : (if (p : ℕ) % 2 = 0 then
            (pure (mulP (H p 0) (detC n (tab2C n n (elimEntry H p)).val).val).val : Cnt (ℚ × ℚ))
          else subP (0, 0) (mulP (H p 0) (detC n (tab2C n n (elimEntry H p)).val).val).val).cost ≤
          2 * U := by
        split_ifs
        · simp
        · omega
      simp only [detC, cost_bind, hv, cost_tick]
      omega

end Graded.Paper.DeterminantTest
