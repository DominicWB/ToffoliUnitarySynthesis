import GradedSynthesis.Closures.InducedMatchings.Radius

/-!
# Enough complete matchings for the prescribed number of vertices

With the constants of Appendix C, `ξ = θ / 4`, `C = 2 ^ ⌈24 / θ⌉`, `γ = C ^ (-5)` and
`R = ⌈Q (1 + Q ^ (-γ))⌉`, the distance graph on `R` vertices per side, partitioned by the sum and
the colour of the left endpoint and subdivided into bins, leaves at least `M` complete matchings of
size `h` once `Q = √(M h)` is large and `h ≤ Q ^ (1 - θ)`.

* `missing_edges_le`, `discarded_edges_le`: the two losses, each at most `Q ^ (2 - γ)`.
* `parameters_of_admissible`: on every instance that passes the two initial tests the grid is large
  enough, `h` is at most the number of bins and the switching network has `O(R)` switches.
* `enough_blocks`: at least `M` complete matchings remain for all sufficiently large `Q`.
-/

namespace Graded.Paper.InducedMatchings

open Graded.BankDet Graded.BitWhile Finset
open scoped BigOperators

/-- The exponent `a` with `S = C ^ a` the smallest power of `C` at least `R`. -/
def gridDim (θ : ℚ) (n : ℕ) : ℕ := chooseA (gridBase θ) (sideNat θ n)

/-- The logarithm of the number of bins: `B = 2 ^ k` is the smallest power of two at least
`R ^ (1 - ξ)`. -/
def binExp (θ : ℚ) (n : ℕ) : ℕ := chooseK (xiNum θ) (xiDen θ) (sideNat θ n)

/-- The constant in the bound on the number of switches. -/
def switchConst (θ : ℚ) : ℕ := 8 + 4 * xiDen θ / xiNum θ

/-! ### The constants -/

lemma two_mul_lossExp_lt {θ : ℚ} (hθ0 : 0 < θ) (hθ1 : θ < 1) :
    2 * lossExp θ < beta0 (gridBase θ) := by
  have hg := twentyFive_le_gridExp hθ0 hθ1
  have hC1 : (1 : ℝ) < gridBase θ := by
    have := two_pow_twentyFive_le_gridBase hθ0 hθ1
    exact_mod_cast lt_of_lt_of_le (by norm_num) this
  have hlog0 : 0 < Real.log (gridBase θ) := Real.log_pos hC1
  have hlog : 4 * Real.log (gridBase θ) ≤ gridBase θ := by
    have h1 : Real.log (gridBase θ) = gridExp θ * Real.log 2 := by
      unfold gridBase; push_cast; rw [Real.log_pow]
    have h2 : Real.log 2 ≤ 1 := by have := Real.log_two_lt_d9; linarith
    have h3 : ∀ g : ℕ, 25 ≤ g → 4 * g ≤ 2 ^ g := by
      intro g hg
      induction g, hg using Nat.le_induction with
      | base => norm_num
      | succ g hg ih => rw [pow_succ]; omega
    have h4 : (4 : ℝ) * gridExp θ ≤ gridBase θ := by
      unfold gridBase; exact_mod_cast h3 _ hg
    rw [h1]
    have h5 : (0 : ℝ) ≤ gridExp θ := Nat.cast_nonneg _
    nlinarith
  rw [lossExp_eq]
  unfold beta0
  push_cast
  set C : ℝ := (gridBase θ : ℝ)
  have hC0 : 0 < C := by linarith
  have hCm : 0 < C - 1 := by linarith
  rw [mul_one_div, div_lt_div_iff₀ (by positivity) (by positivity)]
  have h6 : (C - 1) ^ 4 < C ^ 4 := pow_lt_pow_left₀ (by linarith) hCm.le (by norm_num)
  calc 2 * (2 * (C - 1) ^ 4 * Real.log C) = (C - 1) ^ 4 * (4 * Real.log C) := by ring
    _ < C ^ 4 * (4 * Real.log C) := mul_lt_mul_of_pos_right h6 (by linarith)
    _ ≤ C ^ 4 * C := mul_le_mul_of_nonneg_left hlog (by positivity)
    _ = 1 * C ^ 5 := by ring

lemma sixtyFour_le_gridBase_rpow {θ : ℚ} (hθ0 : 0 < θ) :
    (64 : ℝ) ≤ (gridBase θ : ℝ) ^ xiR θ := by
  have h1 : (6 : ℝ) ≤ gridExp θ * xiR θ := by
    rw [xiR_eq hθ0]; have := gridExp_mul_ge hθ0; linarith
  unfold gridBase
  push_cast
  rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
  calc (64 : ℝ) = (2 : ℝ) ^ (6 : ℝ) := by norm_num
    _ ≤ _ := Real.rpow_le_rpow_of_exponent_le (by norm_num) h1

lemma four_mul_lossExp_lt {θ : ℚ} (hθ0 : 0 < θ) (hθ1 : θ < 1) : 4 * lossExp θ < xiR θ := by
  have hθr : (0 : ℝ) < θ := by exact_mod_cast hθ0
  have hC1 : (1 : ℝ) < gridBase θ := by
    have := two_pow_twentyFive_le_gridBase hθ0 hθ1
    exact_mod_cast lt_of_lt_of_le (by norm_num) this
  have h1 : (gridExp θ : ℝ) ≤ gridBase θ := by
    unfold gridBase; exact_mod_cast Nat.lt_two_pow_self.le
  have h2 := gridExp_mul_ge hθ0
  rw [xiR_eq hθ0, lossExp_eq]
  push_cast
  set C : ℝ := (gridBase θ : ℝ)
  have h3 : 24 ≤ C * θ := le_trans h2 (mul_le_mul_of_nonneg_right h1 hθr.le)
  have hC0 : 0 < C := by linarith
  rw [mul_one_div, div_lt_div_iff₀ (by positivity) (by norm_num)]
  have h4 : C ≤ C ^ 5 := le_self_pow₀ hC1.le (by norm_num)
  nlinarith

/-! ### The two losses -/

/-- The missing edges number at most `Q ^ (2 - γ)`. -/
lemma missing_edges_le {C a R : ℕ} {Q γ : ℝ} (hC2 : 2 ≤ C) (hRCa : R ≤ C ^ a)
    (hCaCR : C ^ a < C * R) (hQ1 : 1 ≤ Q) (hR_le_2Q : (R : ℝ) ≤ 2 * Q)
    (h2γ_lt_b0 : 2 * γ < beta0 C) (h12_neg : (12 : ℝ) * (C : ℝ) ^ 2 * Q ^ (-γ) ≤ 1) :
    (#((Finset.univ : Finset (Fin R × Fin R)).filter
        (fun p => !distEdge C a (ptOf C a p.1) (ptOf C a p.2))) : ℝ) ≤ Q ^ (2 - γ) := by
  have hQpos : 0 < Q := by linarith
  have hCr : (2 : ℝ) ≤ C := by exact_mod_cast hC2
  have h1 := card_missing_edges_le hC2 hRCa
  have hb0_pos : 0 < beta0 C := beta0_pos hC2
  have hb0_lt1 : beta0 C < 1 := beta0_lt_one hC2
  have hCa_le : (C : ℝ) ^ a ≤ 2 * (C : ℝ) * Q := by
    have h1' : (C : ℝ) ^ a ≤ (C : ℝ) * (R : ℝ) := by
      have : ((C ^ a : ℕ) : ℝ) ≤ ((C * R : ℕ) : ℝ) := by exact_mod_cast hCaCR.le
      simpa using this
    nlinarith
  have hpow1 : ((C : ℝ) ^ a) ^ (2 - beta0 C) ≤ (2 * (C : ℝ) * Q) ^ (2 - beta0 C) :=
    Real.rpow_le_rpow (by positivity) hCa_le (by linarith)
  have hpow2 : (2 * (C : ℝ) * Q) ^ (2 - beta0 C) =
      (2 * (C : ℝ)) ^ (2 - beta0 C) * Q ^ (2 - beta0 C) :=
    Real.mul_rpow (by positivity) hQpos.le
  have hpow3 : (2 * (C : ℝ)) ^ (2 - beta0 C) ≤ (2 * (C : ℝ)) ^ (2 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
  have hpow4 : Q ^ (2 - beta0 C) ≤ Q ^ (2 - 2 * γ) :=
    Real.rpow_le_rpow_of_exponent_le hQ1 (by linarith)
  have hQsplit : Q ^ (2 - 2 * γ) = Q ^ (-γ) * Q ^ (2 - γ) := by
    rw [← Real.rpow_add hQpos]; congr 1; ring
  have h2Csq : (2 * (C : ℝ)) ^ (2 : ℝ) = 4 * (C : ℝ) ^ 2 := by
    rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]; ring
  calc (#((Finset.univ : Finset (Fin R × Fin R)).filter
          (fun p => !distEdge C a (ptOf C a p.1) (ptOf C a p.2))) : ℝ)
      ≤ 2 * ((C : ℝ) ^ a) ^ (2 - beta0 C) := h1
    _ ≤ 2 * ((2 * (C : ℝ)) ^ (2 - beta0 C) * Q ^ (2 - beta0 C)) := by
        rw [← hpow2]; gcongr
    _ ≤ 2 * ((2 * (C : ℝ)) ^ (2 : ℝ) * Q ^ (2 - 2 * γ)) := by gcongr
    _ = 8 * (C : ℝ) ^ 2 * Q ^ (-γ) * Q ^ (2 - γ) := by rw [h2Csq, hQsplit]; ring
    _ ≤ 12 * (C : ℝ) ^ 2 * Q ^ (-γ) * Q ^ (2 - γ) := by
        have : 0 ≤ (C : ℝ) ^ 2 * Q ^ (-γ) * Q ^ (2 - γ) := by positivity
        linarith
    _ ≤ 1 * Q ^ (2 - γ) := mul_le_mul_of_nonneg_right h12_neg (by positivity)
    _ = Q ^ (2 - γ) := one_mul _
/-- The edges discarded in incomplete matchings number at most `Q ^ (2 - γ)`. -/
lemma discarded_edges_le {C a R k h : ℕ} {Q θ ξ γ : ℝ} (hC2 : 2 ≤ C)
    (hCaCR : C ^ a < C * R) (hQ1 : 1 ≤ Q) (hQR : Q ≤ (R : ℝ)) (hR_le_2Q : (R : ℝ) ≤ 2 * Q)
    (hhQ : (h : ℝ) ≤ Q ^ (1 - θ)) (hξpos : 0 < ξ) (hξq : ξ < 1 / 4) (h4ξ : θ = 4 * ξ)
    (h48 : (48 : ℝ) ≤ (C : ℝ) ^ ξ) (hk_lo : (R : ℝ) ^ (1 - ξ) ≤ (2 ^ k : ℝ))
    (h4γ_lt : 4 * γ < ξ) (h12_neg : (12 : ℝ) * (C : ℝ) ^ 2 * Q ^ (-γ) ≤ 1) :
    (((2 * C) ^ a * 24 ^ a * (2 * (R / 2 ^ k) + 1) * h : ℕ) : ℝ) ≤ Q ^ (2 - γ) := by
  have hQpos : 0 < Q := by linarith
  have hCr : (2 : ℝ) ≤ C := by exact_mod_cast hC2
  have hcls_le : (((2 * C) ^ a * 24 ^ a : ℕ) : ℝ) ≤ (C : ℝ) ^ (1 + ξ) * (R : ℝ) ^ (1 + ξ) := by
    have heq : (((2 * C) ^ a * 24 ^ a : ℕ) : ℝ) = (48 * (C : ℝ)) ^ a := by
      push_cast; rw [← mul_pow]; congr 1; ring
    rw [heq]
    have hbase : 48 * (C : ℝ) ≤ (C : ℝ) ^ (1 + ξ) := by
      rw [Real.rpow_add (by linarith), Real.rpow_one]
      nlinarith
    have hCa_le : (C : ℝ) ^ a ≤ (C : ℝ) * (R : ℝ) := by
      have : ((C ^ a : ℕ) : ℝ) ≤ ((C * R : ℕ) : ℝ) := by exact_mod_cast hCaCR.le
      simpa using this
    calc (48 * (C : ℝ)) ^ a ≤ ((C : ℝ) ^ (1 + ξ)) ^ a :=
          pow_le_pow_left₀ (by positivity) hbase a
      _ = ((C : ℝ) ^ a) ^ (1 + ξ) := by
          rw [← Real.rpow_natCast, ← Real.rpow_natCast, ← Real.rpow_mul (by positivity),
            ← Real.rpow_mul (by positivity), mul_comm]
      _ ≤ ((C : ℝ) * (R : ℝ)) ^ (1 + ξ) :=
          Real.rpow_le_rpow (by positivity) hCa_le (by positivity)
      _ = (C : ℝ) ^ (1 + ξ) * (R : ℝ) ^ (1 + ξ) :=
          Real.mul_rpow (by positivity) (by positivity)
  have hbc_le : ((2 * (R / 2 ^ k) + 1 : ℕ) : ℝ) ≤ 3 * (R : ℝ) ^ ξ := by
    have hdiv : ((R / 2 ^ k : ℕ) : ℝ) ≤ (R : ℝ) / (2 ^ k : ℝ) := by
      have := Nat.cast_div_le (α := ℝ) (m := R) (n := 2 ^ k)
      simpa using this
    have hRxi : (R : ℝ) / (2 ^ k : ℝ) ≤ (R : ℝ) ^ ξ := by
      rw [div_le_iff₀ (by positivity)]
      calc (R : ℝ) = (R : ℝ) ^ ξ * (R : ℝ) ^ (1 - ξ) := by
            rw [← Real.rpow_add (by linarith), show ξ + (1 - ξ) = 1 by ring, Real.rpow_one]
        _ ≤ (R : ℝ) ^ ξ * (2 ^ k : ℝ) := mul_le_mul_of_nonneg_left hk_lo (by positivity)
    have h1R : (1 : ℝ) ≤ (R : ℝ) ^ ξ := Real.one_le_rpow (by linarith) hξpos.le
    push_cast
    linarith
  have hC_sq : (C : ℝ) ^ (1 + ξ) ≤ (C : ℝ) ^ 2 := by
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num; linarith)
  have hR_pow : (R : ℝ) ^ (1 + 2 * ξ) ≤ 4 * Q ^ (1 + 2 * ξ) := by
    calc (R : ℝ) ^ (1 + 2 * ξ) ≤ (2 * Q) ^ (1 + 2 * ξ) :=
          Real.rpow_le_rpow (by positivity) hR_le_2Q (by positivity)
      _ = (2 : ℝ) ^ (1 + 2 * ξ) * Q ^ (1 + 2 * ξ) := Real.mul_rpow (by norm_num) hQpos.le
      _ ≤ (2 : ℝ) ^ (2 : ℝ) * Q ^ (1 + 2 * ξ) :=
          mul_le_mul_of_nonneg_right
            (Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)) (by positivity)
      _ = 4 * Q ^ (1 + 2 * ξ) := by norm_num
  have hQexp : Q ^ (1 + 2 * ξ) * Q ^ (1 - θ) ≤ Q ^ (-γ) * Q ^ (2 - γ) := by
    rw [← Real.rpow_add hQpos, ← Real.rpow_add hQpos]
    exact Real.rpow_le_rpow_of_exponent_le hQ1 (by linarith)
  have hRmul : (R : ℝ) ^ (1 + ξ) * (R : ℝ) ^ ξ = (R : ℝ) ^ (1 + 2 * ξ) := by
    rw [← Real.rpow_add (by linarith)]; congr 1; ring
  calc (((2 * C) ^ a * 24 ^ a * (2 * (R / 2 ^ k) + 1) * h : ℕ) : ℝ)
      = (((2 * C) ^ a * 24 ^ a : ℕ) : ℝ) * ((2 * (R / 2 ^ k) + 1 : ℕ) : ℝ) * (h : ℝ) := by
        push_cast; ring
    _ ≤ ((C : ℝ) ^ (1 + ξ) * (R : ℝ) ^ (1 + ξ)) * (3 * (R : ℝ) ^ ξ) * Q ^ (1 - θ) := by
        gcongr
    _ = 3 * (C : ℝ) ^ (1 + ξ) * ((R : ℝ) ^ (1 + ξ) * (R : ℝ) ^ ξ) * Q ^ (1 - θ) := by
        ring
    _ = 3 * (C : ℝ) ^ (1 + ξ) * (R : ℝ) ^ (1 + 2 * ξ) * Q ^ (1 - θ) := by rw [hRmul]
    _ ≤ 3 * (C : ℝ) ^ 2 * (4 * Q ^ (1 + 2 * ξ)) * Q ^ (1 - θ) := by gcongr
    _ = 12 * (C : ℝ) ^ 2 * (Q ^ (1 + 2 * ξ) * Q ^ (1 - θ)) := by ring
    _ ≤ 12 * (C : ℝ) ^ 2 * (Q ^ (-γ) * Q ^ (2 - γ)) := by gcongr
    _ = 12 * (C : ℝ) ^ 2 * Q ^ (-γ) * Q ^ (2 - γ) := by ring
    _ ≤ 1 * Q ^ (2 - γ) := mul_le_mul_of_nonneg_right h12_neg (by positivity)
    _ = Q ^ (2 - γ) := one_mul _

/-! ### The parameters on an admissible instance, and success for large `Q` -/

/-- On every instance that passes the two initial tests: `2 ≤ R ≤ C ^ a`, the group size is at most
the number of bins, and the switching network has at most a constant times `R` switches. -/
theorem parameters_of_admissible {θ : ℚ} (hθ0 : 0 < θ) (hθ1 : θ < 1) {M h : ℕ} (hM : 0 < M)
    (hh : 0 < h) (hadm : Admissible θ M h) :
    2 ≤ sideNat θ (M * h) ∧
    sideNat θ (M * h) ≤ gridBase θ ^ gridDim θ (M * h) ∧
    gridBase θ ^ gridDim θ (M * h) < gridBase θ * sideNat θ (M * h) ∧
    h ≤ 2 ^ binExp θ (M * h) ∧
    (sideNat θ (M * h) : ℝ) ^ (1 - xiR θ) ≤ 2 ^ binExp θ (M * h) ∧
    (binExp θ (M * h) + 1) * 2 ^ binExp θ (M * h) ≤ switchConst θ * sideNat θ (M * h) := by
  obtain ⟨hCQ, hhQ⟩ := (admissible_iff hθ0 hθ1 hM hh).1 hadm
  have hθ0r : (0 : ℝ) < θ := by exact_mod_cast hθ0
  have hθ1r : (θ : ℝ) < 1 := by exact_mod_cast hθ1
  have hC2 : 2 ≤ gridBase θ :=
    le_trans (by norm_num) (two_pow_twentyFive_le_gridBase hθ0 hθ1)
  have hCr : (2 : ℝ) ≤ gridBase θ := by exact_mod_cast hC2
  have hQR := sqrt_le_side θ hM hh
  rw [← sideNat_eq_side θ hM hh] at hQR
  unfold gridDim binExp
  set R := sideNat θ (M * h)
  set Q := Real.sqrt ((M : ℝ) * h)
  have hR2 : 2 ≤ R := by
    have : (2 : ℝ) ≤ R := by linarith
    exact_mod_cast this
  have hQpos : 0 < Q := by linarith
  obtain ⟨_, hRCa, hCaCR⟩ := chooseA_bounds hC2 hR2
  have hpξ : 0 < xiNum θ := xiNum_pos hθ0
  have hpqξ : xiNum θ < xiDen θ := by
    have := xiNum_lt_den hθ0 hθ1
    unfold xiDen; omega
  obtain ⟨hk_lo, _⟩ := chooseK_bounds hpξ hpqξ hR2
  change (R : ℝ) ^ (1 - xiR θ) ≤ _ at hk_lo
  refine ⟨hR2, hRCa, hCaCR, ?_, hk_lo, chooseK_cost_le hpξ hpqξ hR2⟩
  have hreal : (h : ℝ) ≤ (2 ^ chooseK (xiNum θ) (xiDen θ) R : ℝ) := by
    calc (h : ℝ) ≤ Q ^ (1 - (θ : ℝ)) := hhQ
      _ ≤ (R : ℝ) ^ (1 - (θ : ℝ)) := Real.rpow_le_rpow hQpos.le hQR (by linarith)
      _ ≤ (R : ℝ) ^ (1 - xiR θ) :=
          Real.rpow_le_rpow_of_exponent_le (by linarith) (by rw [xiR_eq hθ0]; linarith)
      _ ≤ _ := hk_lo
  exact_mod_cast hreal

/-- **Success for all sufficiently large `Q`**: if `h ≤ Q ^ (1 - θ)`, the instance passes the two
initial tests and at least `M` complete matchings of size `h` remain. -/
theorem enough_blocks (θ : ℚ) (hθ0 : 0 < θ) (hθ1 : θ < 1) :
    ∃ Q₀ : ℝ, ∀ M h : ℕ, 0 < M → 0 < h → Q₀ ≤ Real.sqrt ((M : ℝ) * h) →
      (h : ℝ) ≤ Real.sqrt ((M : ℝ) * h) ^ (1 - (θ : ℝ)) →
      Admissible θ M h ∧
      M ≤ (allBlocks (gridBase θ) (gridDim θ (M * h)) (sideNat θ (M * h))
        (2 ^ binExp θ (M * h)) h).length := by
  refine ⟨max (gridBase θ) ((12 * (gridBase θ : ℝ) ^ 2) ^ (gridBase θ ^ 5)), ?_⟩
  intro M h hM hh hQ hhQ
  have hCQ : (gridBase θ : ℝ) ≤ Real.sqrt ((M : ℝ) * h) := le_trans (le_max_left _ _) hQ
  have hadm : Admissible θ M h := (admissible_iff hθ0 hθ1 hM hh).2 ⟨hCQ, hhQ⟩
  refine ⟨hadm, ?_⟩
  obtain ⟨hR2, hRCa, hCaCR, -, hk_lo, -⟩ := parameters_of_admissible hθ0 hθ1 hM hh hadm
  have hC2 : 2 ≤ gridBase θ :=
    le_trans (by norm_num) (two_pow_twentyFive_le_gridBase hθ0 hθ1)
  have hCpos : 0 < gridBase θ := gridBase_pos θ
  have hCr : (2 : ℝ) ≤ gridBase θ := by exact_mod_cast hC2
  have hQR := sqrt_le_side θ hM hh
  have hRlo := side_ge θ hM hh
  have hRhi := side_le θ hM hh
  rw [← sideNat_eq_side θ hM hh] at hQR hRlo hRhi
  have hMh : (M : ℝ) * h = Real.sqrt ((M : ℝ) * h) ^ 2 := (Real.sq_sqrt (by positivity)).symm
  have hQ12' : (12 * (gridBase θ : ℝ) ^ 2) ^ (gridBase θ ^ 5) ≤ Real.sqrt ((M : ℝ) * h) :=
    le_trans (le_max_right _ _) hQ
  set C := gridBase θ
  set R := sideNat θ (M * h)
  set a := gridDim θ (M * h)
  set k := binExp θ (M * h)
  set Q := Real.sqrt ((M : ℝ) * h)
  set γ := lossExp θ with hγ_def
  set ξ := xiR θ with hξ_def
  have hQpos : 0 < Q := by linarith
  have hQ1 : 1 ≤ Q := by linarith
  have hξpos : 0 < ξ := xiR_pos hθ0
  have hξq : ξ < 1 / 4 := xiR_lt_quarter hθ0 hθ1
  have h4ξ : (θ : ℝ) = 4 * ξ := by rw [hξ_def, xiR_eq hθ0]; ring
  have hQ12 : (12 : ℝ) * (C : ℝ) ^ 2 ≤ Q ^ γ := by
    have h2 := rpow_div_le_of_pow_le (a := (12 : ℝ) * (C : ℝ) ^ 2) (b := Q)
      (by positivity) hQpos.le (Nat.pow_pos hCpos : 0 < C ^ 5) (p := 1) (by rw [pow_one]; exact hQ12')
    rw [hγ_def, lossExp_eq]
    simpa using h2
  have h12_neg : (12 : ℝ) * (C : ℝ) ^ 2 * Q ^ (-γ) ≤ 1 := by
    have hmul : Q ^ γ * Q ^ (-γ) = 1 := by
      rw [← Real.rpow_add hQpos, add_neg_cancel, Real.rpow_zero]
    calc (12 : ℝ) * (C : ℝ) ^ 2 * Q ^ (-γ) ≤ Q ^ γ * Q ^ (-γ) :=
          mul_le_mul_of_nonneg_right hQ12 (by positivity)
      _ = 1 := hmul
  have hR_le_2Q : (R : ℝ) ≤ 2 * Q := by
    have h3 : (2 : ℝ) * Q ^ (-γ) ≤ 1 := by
      have h3le : (2 : ℝ) ≤ 12 * (C : ℝ) ^ 2 := by nlinarith
      nlinarith [Real.rpow_nonneg hQpos.le (-γ)]
    calc (R : ℝ) ≤ (1 + 2 * Q ^ (-γ)) * Q := hRhi
      _ ≤ (1 + 1) * Q := by gcongr
      _ = 2 * Q := by ring
  have hR2_sub : 2 * Q ^ (2 - γ) ≤ (R : ℝ) ^ 2 - (M : ℝ) * h := by
    rw [hMh]
    have hdiff : Q ^ (1 - γ) ≤ (R : ℝ) - Q := by linarith
    have hsum : 2 * Q ≤ (R : ℝ) + Q := by linarith
    have hQ2g : 2 * Q ^ (2 - γ) = Q ^ (1 - γ) * (2 * Q) := by
      have : Q ^ (1 - γ) * Q = Q ^ (2 - γ) := by
        calc Q ^ (1 - γ) * Q = Q ^ (1 - γ) * Q ^ (1 : ℝ) := by rw [Real.rpow_one]
          _ = Q ^ ((1 - γ) + 1) := (Real.rpow_add hQpos (1 - γ) 1).symm
          _ = Q ^ (2 - γ) := by congr 1; ring
      linarith
    rw [hQ2g, show (R : ℝ) ^ 2 - Q ^ 2 = ((R : ℝ) - Q) * ((R : ℝ) + Q) by ring]
    exact mul_le_mul hdiff hsum (by positivity) (by linarith)
  have hbad_le := missing_edges_le hC2 hRCa hCaCR hQ1 hR_le_2Q (two_mul_lossExp_lt hθ0 hθ1) h12_neg
  have hchunk_le := discarded_edges_le hC2 hCaCR hQ1 hQR hR_le_2Q hhQ hξpos hξq h4ξ
    (le_trans (by norm_num) (sixtyFour_le_gridBase_rpow hθ0)) hk_lo
    (four_mul_lossExp_lt hθ0 hθ1) h12_neg
  have hall := allBlocks_length_ge (h := h) hCpos hRCa (Nat.two_pow_pos k) hh
  have hall' : (R : ℝ) ^ 2 ≤ ((allBlocks C a R (2 ^ k) h).length : ℝ) * (h : ℝ) +
      (((2 * C) ^ a * 24 ^ a * (2 * (R / 2 ^ k) + 1) * h : ℕ) : ℝ) +
      (#((Finset.univ : Finset (Fin R × Fin R)).filter
        (fun p => !distEdge C a (ptOf C a p.1) (ptOf C a p.2))) : ℝ) := by
    exact_mod_cast hall
  have hMh_le : (M : ℝ) * (h : ℝ) ≤ ((allBlocks C a R (2 ^ k) h).length : ℝ) * (h : ℝ) := by
    linarith
  have hle' : (M : ℝ) ≤ ((allBlocks C a R (2 ^ k) h).length : ℝ) :=
    le_of_mul_le_mul_right hMh_le (by exact_mod_cast hh)
  exact_mod_cast hle'

end Graded.Paper.InducedMatchings
