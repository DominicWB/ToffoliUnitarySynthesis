import GradedSynthesis.Closures.BitMachine.BankDet.BankConstruction
import GradedSynthesis.Closures.BitMachine.Language.BitLib

/-!
# The prescribed number of vertices in Appendix C

For rational `0 < θ < 1` Appendix C fixes
`ξ = θ / 4`, `C = 2 ^ ⌈24 / θ⌉`, `γ = C ^ (-5)` and `R = ⌈Q (1 + Q ^ (-γ))⌉` with `Q = √(M h)`.

* `gridBase θ` is `C`, `lossExp θ` is `γ`, and `side θ M h` is `R`.
* `sideNat θ M h` computes `R` with integers only: one candidate `v` is found from two integer
  roots, and `v - Q ≥ Q ^ (1 - γ)` is decided by raising both sides to the power `2 C ^ 5`. The
  left side is then an element `a - b √(M h)` of `ℚ(√(M h))`, found by repeated squaring.
* `sideNat_eq_side`: the two agree for `0 < M h`.
* `Admissible θ M h` is the integer form of the two tests `C ≤ Q` and `h ≤ Q ^ (1 - θ)` with which
  the procedure starts (`admissible_iff`).
-/

namespace Graded.Paper.InducedMatchings

open Graded.BankDet Graded.BitWhile

/-! ### The constants of Appendix C -/

/-- `⌈24 / θ⌉`, the exponent in `C = 2 ^ ⌈24 / θ⌉`. -/
def gridExp (θ : ℚ) : ℕ := ⌈24 / θ⌉₊

/-- The side `C = 2 ^ ⌈24 / θ⌉` of the grid. -/
def gridBase (θ : ℚ) : ℕ := 2 ^ gridExp θ

/-- The exponent `γ = C ^ (-5)`. -/
noncomputable def lossExp (θ : ℚ) : ℝ := (gridBase θ : ℝ) ^ (-5 : ℤ)

/-- The prescribed number of vertices on each side, `R = ⌈Q (1 + Q ^ (-γ))⌉` with `Q = √(M h)`. -/
noncomputable def side (θ : ℚ) (M h : ℕ) : ℕ :=
  ⌈Real.sqrt ((M : ℝ) * h) * (1 + Real.sqrt ((M : ℝ) * h) ^ (-lossExp θ))⌉₊

lemma twentyFive_le_gridExp {θ : ℚ} (hθ0 : 0 < θ) (hθ1 : θ < 1) : 25 ≤ gridExp θ := by
  have h : (24 : ℚ) < 24 / θ := by
    rw [lt_div_iff₀ hθ0]; linarith
  have h2 : 24 < gridExp θ := by
    unfold gridExp
    rw [Nat.lt_ceil]
    exact_mod_cast h
  omega

lemma gridExp_mul_ge {θ : ℚ} (hθ0 : 0 < θ) : (24 : ℝ) ≤ (gridExp θ : ℝ) * (θ : ℝ) := by
  have h1 : 24 / θ ≤ (gridExp θ : ℚ) := Nat.le_ceil _
  rw [div_le_iff₀ hθ0] at h1
  exact_mod_cast h1

lemma two_pow_twentyFive_le_gridBase {θ : ℚ} (hθ0 : 0 < θ) (hθ1 : θ < 1) :
    2 ^ 25 ≤ gridBase θ :=
  Nat.pow_le_pow_right (by norm_num) (twentyFive_le_gridExp hθ0 hθ1)

lemma gridBase_pos (θ : ℚ) : 0 < gridBase θ := Nat.two_pow_pos _

lemma lossExp_eq (θ : ℚ) : lossExp θ = 1 / ((gridBase θ ^ 5 : ℕ) : ℝ) := by
  unfold lossExp
  rw [zpow_neg, one_div]
  push_cast
  norm_cast

lemma lossExp_pos (θ : ℚ) : 0 < lossExp θ := by
  rw [lossExp_eq]
  have : (0 : ℝ) < ((gridBase θ ^ 5 : ℕ) : ℝ) := by
    exact_mod_cast Nat.pow_pos (gridBase_pos θ)
  positivity

lemma lossExp_le_one (θ : ℚ) : lossExp θ ≤ 1 := by
  rw [lossExp_eq]
  have : (1 : ℝ) ≤ ((gridBase θ ^ 5 : ℕ) : ℝ) := by
    exact_mod_cast Nat.one_le_iff_ne_zero.2 (Nat.pow_pos (gridBase_pos θ)).ne'
  rw [div_le_one (by linarith)]
  exact this

/-! ### Arithmetic in `ℚ(√n)` by repeated squaring -/

/-- `sqIter n v j = (a, b)` with `a - b √n = (v - √n) ^ (2 ^ j)`. -/
def sqIter (n v : ℕ) : ℕ → ℕ × ℕ
  | 0 => (v, 1)
  | j + 1 =>
    let p := sqIter n v j
    (p.1 * p.1 + p.2 * p.2 * n, 2 * (p.1 * p.2))

lemma sqIter_real (n v j : ℕ) :
    ((sqIter n v j).1 : ℝ) - ((sqIter n v j).2 : ℝ) * Real.sqrt n =
      ((v : ℝ) - Real.sqrt n) ^ (2 ^ j) := by
  induction j with
  | zero => simp [sqIter]
  | succ j ih =>
    have hs : Real.sqrt n * Real.sqrt n = n := Real.mul_self_sqrt (Nat.cast_nonneg n)
    rw [pow_succ, pow_mul, ← ih]
    simp only [sqIter]
    push_cast
    linear_combination (-((sqIter n v j).2 : ℝ) * ((sqIter n v j).2 : ℝ)) * hs

/-- Size control for the repeated squaring. -/
lemma sqIter_le (n v j : ℕ) (hn : 0 < n) :
    (sqIter n v j).1 + (sqIter n v j).2 * n ≤ (v + n) ^ (2 ^ j) := by
  induction j with
  | zero => simp [sqIter]
  | succ j ih =>
    rw [pow_succ, pow_mul]
    refine le_trans ?_ (Nat.pow_le_pow_left ih 2)
    simp only [sqIter]
    have h1 : (sqIter n v j).2 * (sqIter n v j).2 * n ≤
        (sqIter n v j).2 * (sqIter n v j).2 * n * n := Nat.le_mul_of_pos_right _ hn
    nlinarith

/-- The integer test for `T ≤ (v - √n) ^ (2 ^ j)`. -/
def rootTest (n v j T : ℕ) : Prop :=
  T ≤ (sqIter n v j).1 ∧
    (sqIter n v j).2 * (sqIter n v j).2 * n ≤ ((sqIter n v j).1 - T) * ((sqIter n v j).1 - T)

instance (n v j T : ℕ) : Decidable (rootTest n v j T) := by unfold rootTest; infer_instance

lemma rootTest_iff (n v j T : ℕ) :
    rootTest n v j T ↔ (T : ℝ) ≤ ((v : ℝ) - Real.sqrt n) ^ (2 ^ j) := by
  rw [← sqIter_real]
  unfold rootTest
  set a := (sqIter n v j).1
  set b := (sqIter n v j).2
  have hs : Real.sqrt n * Real.sqrt n = n := Real.mul_self_sqrt (Nat.cast_nonneg n)
  have hsn : 0 ≤ Real.sqrt n := Real.sqrt_nonneg _
  have hbs : 0 ≤ (b : ℝ) * Real.sqrt n := by positivity
  constructor
  · rintro ⟨h1, h2⟩
    have h1' : (T : ℝ) ≤ a := by exact_mod_cast h1
    have h2' : (b : ℝ) * b * n ≤ ((a : ℝ) - T) * ((a : ℝ) - T) := by
      have := (Nat.cast_le (α := ℝ)).2 h2
      push_cast [Nat.cast_sub h1] at this
      exact this
    have h3 : ((b : ℝ) * Real.sqrt n) ^ 2 ≤ ((a : ℝ) - T) ^ 2 := by
      nlinarith
    have h4 := sq_le_sq.1 h3
    rw [abs_of_nonneg hbs, abs_of_nonneg (by linarith)] at h4
    linarith
  · intro h
    have h1' : (T : ℝ) ≤ a := by linarith
    have h1 : T ≤ a := by exact_mod_cast h1'
    refine ⟨h1, ?_⟩
    have h3 : ((b : ℝ) * Real.sqrt n) * ((b : ℝ) * Real.sqrt n) ≤
        ((a : ℝ) - T) * ((a : ℝ) - T) :=
      mul_self_le_mul_self hbs (by linarith)
    have h2' : (b : ℝ) * b * n ≤ ((a : ℝ) - T) * ((a : ℝ) - T) := by nlinarith
    have : ((b * b * n : ℕ) : ℝ) ≤ (((a - T) * (a - T) : ℕ) : ℝ) := by
      push_cast [Nat.cast_sub h1]; exact h2'
    exact_mod_cast this

/-! ### The integer computation of `R` -/

/-- `C ^ 5 - 1`. -/
def lossNum (θ : ℚ) : ℕ := gridBase θ ^ 5 - 1

/-- `E` with `2 ^ E = 2 C ^ 5`. -/
def rootExp (θ : ℚ) : ℕ := 5 * gridExp θ + 1

lemma two_pow_rootExp (θ : ℚ) : 2 ^ rootExp θ = 2 * gridBase θ ^ 5 := by
  unfold rootExp gridBase
  rw [pow_succ, ← pow_mul, mul_comm (gridExp θ) 5, mul_comm]

/-- `⌈√n⌉ + ⌈n ^ ((C ^ 5 - 1) / (2 C ^ 5))⌉`, which is `R` or `R + 1`. -/
def rootSum (θ : ℚ) (n : ℕ) : ℕ :=
  ceilRoot n 2 + ceilRoot (n ^ lossNum θ) (2 ^ rootExp θ)

/-- The number of vertices of Appendix C, computed with integers only. -/
def sideNat (θ : ℚ) (n : ℕ) : ℕ :=
  if rootTest n (rootSum θ n - 1) (rootExp θ) (n ^ lossNum θ) then rootSum θ n - 1
  else rootSum θ n

lemma ceilRoot_real {N q : ℕ} (hq : 1 ≤ q) (hN : 0 < N) {y : ℝ} (hy : 0 ≤ y) (hyq : y ^ q = N) :
    1 ≤ ceilRoot N q ∧ y ≤ ceilRoot N q ∧ ((ceilRoot N q : ℕ) : ℝ) - 1 < y := by
  have h1 : 1 ≤ ceilRoot N q := by
    by_contra h0
    have h2 := le_ceilRoot_pow (n := N) hq
    rw [show ceilRoot N q = 0 by omega, zero_pow (by omega)] at h2
    omega
  refine ⟨h1, ?_, ?_⟩
  · have h2 : y ^ q ≤ (ceilRoot N q : ℝ) ^ q := by
      rw [hyq]; exact_mod_cast le_ceilRoot_pow (n := N) hq
    exact le_of_pow_le_pow_left₀ (by omega) (Nat.cast_nonneg _) h2
  · have h2 := pow_lt_of_lt_ceilRoot (n := N) hq (show ceilRoot N q - 1 < ceilRoot N q by omega)
    have h3 : (((ceilRoot N q - 1 : ℕ) : ℝ)) ^ q < y ^ q := by
      rw [hyq]; exact_mod_cast h2
    have h4 := lt_of_pow_lt_pow_left₀ q hy h3
    rwa [Nat.cast_sub h1, Nat.cast_one] at h4

/-- **The integer computation returns the prescribed ceiling.** -/
theorem sideNat_eq_side (θ : ℚ) {M h : ℕ} (hM : 0 < M) (hh : 0 < h) :
    sideNat θ (M * h) = side θ M h := by
  have hn : 0 < M * h := Nat.mul_pos hM hh
  set n := M * h with hndef
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hcast : (M : ℝ) * h = (n : ℝ) := by rw [hndef]; push_cast; ring
  unfold side
  rw [hcast]
  set x := Real.sqrt (n : ℝ) with hx
  have hx1 : 1 ≤ x := by rw [hx, Real.one_le_sqrt]; exact hn1
  have hxpos : 0 < x := by linarith
  have hxx : x * x = n := Real.mul_self_sqrt (Nat.cast_nonneg n)
  set c := gridBase θ ^ 5 with hc
  have hc1 : 1 ≤ c := Nat.one_le_iff_ne_zero.2 (Nat.pow_pos (gridBase_pos θ)).ne'
  have hcR : (0 : ℝ) < c := by exact_mod_cast hc1
  have hγ : lossExp θ = 1 / (c : ℝ) := lossExp_eq θ
  set y := x ^ (1 - lossExp θ) with hy
  have hy0 : 0 ≤ y := Real.rpow_nonneg hxpos.le _
  have hsplit : x * (1 + x ^ (-lossExp θ)) = x + y := by
    have : y = x * x ^ (-lossExp θ) := by
      rw [hy, sub_eq_add_neg, Real.rpow_add hxpos, Real.rpow_one]
    rw [this]; ring
  rw [hsplit]
  have hexp : 2 ^ rootExp θ = 2 * c := two_pow_rootExp θ
  have hyp : y ^ (2 ^ rootExp θ) = ((n ^ lossNum θ : ℕ) : ℝ) := by
    rw [hexp, hy, ← Real.rpow_natCast, ← Real.rpow_mul hxpos.le]
    have he : (1 - lossExp θ) * ((2 * c : ℕ) : ℝ) = ((2 * lossNum θ : ℕ) : ℝ) := by
      rw [hγ, show lossNum θ = c - 1 from rfl]
      push_cast [Nat.cast_sub hc1]
      field_simp
    rw [he, Real.rpow_natCast, pow_mul, sq, hxx]
    push_cast; rfl
  obtain ⟨hu1, hu2, hu3⟩ := ceilRoot_real (N := n) (q := 2) (by norm_num) hn hxpos.le
    (by rw [sq, hxx])
  obtain ⟨ht1, ht2, ht3⟩ := ceilRoot_real (N := n ^ lossNum θ) (q := 2 ^ rootExp θ)
    (Nat.one_le_two_pow) (Nat.pow_pos hn) hy0 hyp
  set u := ceilRoot n 2
  set t := ceilRoot (n ^ lossNum θ) (2 ^ rootExp θ)
  have hsum : rootSum θ n = u + t := rfl
  have hv : ((u + t - 1 : ℕ) : ℝ) = (u : ℝ) + t - 1 := by
    rw [Nat.cast_sub (by omega)]; push_cast; ring
  have ht1' : (1 : ℝ) ≤ t := by exact_mod_cast ht1
  have htest : rootTest n (u + t - 1) (rootExp θ) (n ^ lossNum θ) ↔ x + y ≤ (u : ℝ) + t - 1 := by
    rw [rootTest_iff, ← hyp, ← hx, hv]
    have hnn : 0 ≤ (u : ℝ) + t - 1 - x := by linarith
    rw [pow_le_pow_iff_left₀ hy0 hnn (by positivity)]
    constructor <;> intro h <;> linarith
  unfold sideNat
  rw [hsum]
  symm
  split_ifs with hif
  · rw [htest] at hif
    rw [Nat.ceil_eq_iff (by omega)]
    refine ⟨?_, by rw [hv]; exact hif⟩
    rw [Nat.cast_sub (by omega), hv]
    push_cast; linarith
  · rw [htest, not_le] at hif
    rw [Nat.ceil_eq_iff (by omega)]
    exact ⟨by rw [hv]; exact hif, by push_cast; linarith⟩

/-- `Q + Q ^ (1 - γ) ≤ R`. -/
lemma side_ge (θ : ℚ) {M h : ℕ} (hM : 0 < M) (hh : 0 < h) :
    Real.sqrt ((M : ℝ) * h) + Real.sqrt ((M : ℝ) * h) ^ (1 - lossExp θ) ≤ side θ M h := by
  have hpos : 0 < Real.sqrt ((M : ℝ) * h) := Real.sqrt_pos.2 (by positivity)
  refine le_trans (le_of_eq ?_) (Nat.le_ceil _)
  rw [sub_eq_add_neg, Real.rpow_add hpos, Real.rpow_one]; ring

/-- `R ≤ Q (1 + 2 Q ^ (-γ))`. -/
lemma side_le (θ : ℚ) {M h : ℕ} (hM : 0 < M) (hh : 0 < h) :
    (side θ M h : ℝ) ≤
      (1 + 2 * Real.sqrt ((M : ℝ) * h) ^ (-lossExp θ)) * Real.sqrt ((M : ℝ) * h) := by
  have h1 : (1 : ℝ) ≤ (M : ℝ) * h := by exact_mod_cast Nat.mul_pos hM hh
  have hQ1 : 1 ≤ Real.sqrt ((M : ℝ) * h) := by rw [Real.one_le_sqrt]; exact h1
  set Q := Real.sqrt ((M : ℝ) * h) with hQ
  have hpos : 0 < Q := by linarith
  have hceil : (side θ M h : ℝ) < Q * (1 + Q ^ (-lossExp θ)) + 1 :=
    Nat.ceil_lt_add_one (by positivity)
  have h2 : 1 ≤ Q ^ (-lossExp θ) * Q := by
    have : Q ^ (-lossExp θ) * Q = Q ^ (-lossExp θ + 1) := by
      rw [Real.rpow_add hpos, Real.rpow_one]
    rw [this]
    exact Real.one_le_rpow hQ1 (by have := lossExp_le_one θ; linarith)
  nlinarith

/-- `Q ≤ R`. -/
lemma sqrt_le_side (θ : ℚ) {M h : ℕ} (hM : 0 < M) (hh : 0 < h) :
    Real.sqrt ((M : ℝ) * h) ≤ side θ M h :=
  le_trans (le_add_of_nonneg_right (Real.rpow_nonneg (Real.sqrt_nonneg _) _)) (side_ge θ hM hh)

/-- `R ≤ 2 M h + 1`, enough for the running time. -/
lemma side_le_nat (θ : ℚ) {M h : ℕ} (hM : 0 < M) (hh : 0 < h) :
    side θ M h ≤ 2 * (M * h) + 1 := by
  have h1 : (1 : ℝ) ≤ (M : ℝ) * h := by exact_mod_cast Nat.mul_pos hM hh
  have hQ1 : 1 ≤ Real.sqrt ((M : ℝ) * h) := by rw [Real.one_le_sqrt]; exact h1
  have hsq : Real.sqrt ((M : ℝ) * h) * Real.sqrt ((M : ℝ) * h) = (M : ℝ) * h :=
    Real.mul_self_sqrt (by positivity)
  set Q := Real.sqrt ((M : ℝ) * h) with hQ
  have hpow : Q ^ (-lossExp θ) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos hQ1 (by have := lossExp_pos θ; linarith)
  unfold side
  rw [Nat.ceil_le]
  push_cast
  nlinarith

/-! ### The two tests at the start of the procedure -/

/-- The integer form of `C ≤ Q` and `h ≤ Q ^ (1 - θ)`. -/
def Admissible (θ : ℚ) (M h : ℕ) : Prop :=
  gridBase θ ^ 2 ≤ M * h ∧ h ^ (2 * θ.den) ≤ (M * h) ^ (θ.den - θ.num.natAbs)

instance (θ : ℚ) (M h : ℕ) : Decidable (Admissible θ M h) := by
  unfold Admissible; infer_instance

/-- The integer tests say `C ≤ Q` and `h ≤ Q ^ (1 - θ)` with `Q = √(M h)`. -/
theorem admissible_iff {θ : ℚ} (hθ0 : 0 < θ) (hθ1 : θ < 1) {M h : ℕ} (hM : 0 < M) (hh : 0 < h) :
    Admissible θ M h ↔ (gridBase θ : ℝ) ≤ Real.sqrt ((M : ℝ) * h) ∧
      (h : ℝ) ≤ Real.sqrt ((M : ℝ) * h) ^ (1 - (θ : ℝ)) := by
  have hpos : (0 : ℝ) < (M : ℝ) * h := by positivity
  have hQpos : 0 < Real.sqrt ((M : ℝ) * h) := Real.sqrt_pos.2 hpos
  have hsq : Real.sqrt ((M : ℝ) * h) ^ 2 = (M : ℝ) * h := Real.sq_sqrt hpos.le
  have hq : 0 < θ.den := θ.den_pos
  have hlt : θ.num.natAbs < θ.den := xiNum_lt_den hθ0 hθ1
  have hnum : 0 < θ.num := Rat.num_pos.2 hθ0
  unfold Admissible
  refine and_congr ?_ ?_
  · rw [Real.le_sqrt (Nat.cast_nonneg _) hpos.le]
    exact_mod_cast Iff.rfl
  · set Q := Real.sqrt ((M : ℝ) * h) with hQ
    have hθr : (θ : ℝ) * θ.den = (θ.num.natAbs : ℝ) := by
      have h1 : (θ.num.natAbs : ℝ) = (θ.num : ℝ) := by
        rw [← Int.cast_natCast, Int.natAbs_of_nonneg hnum.le]
      rw [h1]
      have h2 : θ * θ.den = θ.num := Rat.mul_den_eq_num θ
      exact_mod_cast h2
    have hpow : (Q ^ (1 - (θ : ℝ))) ^ (2 * θ.den) =
        (((M * h) ^ (θ.den - θ.num.natAbs) : ℕ) : ℝ) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hQpos.le]
      have he : (1 - (θ : ℝ)) * ((2 * θ.den : ℕ) : ℝ) =
          ((2 * (θ.den - θ.num.natAbs) : ℕ) : ℝ) := by
        push_cast [Nat.cast_sub hlt.le]
        rw [← hθr]; ring
      rw [he, Real.rpow_natCast, pow_mul, hsq]
      push_cast; rfl
    rw [← pow_le_pow_iff_left₀ (Nat.cast_nonneg h) (Real.rpow_nonneg hQpos.le _)
      (show 2 * θ.den ≠ 0 by omega), hpow]
    exact_mod_cast Iff.rfl

end Graded.Paper.InducedMatchings
