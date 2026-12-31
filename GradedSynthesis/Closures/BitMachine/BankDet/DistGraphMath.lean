import GradedSynthesis.Prob.Hoeffding
import GradedSynthesis.Bank.Graph
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic

/-!
# Deterministic distance-graph induced-matching banks (Lemma 6.2, Section 6.4)

Constructs the bipartite distance graph on `{0, …, C - 1}^a` (base-`C` digits of `0 .. R - 1`),
proves the Hoeffding missing-edge bound via `Prob/Hoeffding.lean`, the cross-distance identity,
the `24^a` lattice-ball bound, greedy left-vertex colouring, greedy bin colouring for `B = 2^k`
bins (`r ↦ r % B`), chunking into `h`-edge blocks, and the main theorem `distBank_spec`.

All algorithmic definitions (`chooseR`, `chooseA`, `chooseK`, `ptOf`, `sqDist`, `distEdge`,
`sumKey`, `mex`, `greedyColorLeft`, `classEdges`, `greedyBinColor`, `chunkFull`, `allBlocks`,
`distBank`) are pure computable Lean functions matching simple imperative loops so that
classical bit-machine compilers can mirror them directly. -/

open scoped BigOperators
open Finset

namespace Graded.BankDet

/-! ### Bounded linear search (`leastLe`) and `mex` -/

/-- Scan `cur, cur + 1, …, cur + fuel` for the first value satisfying `p`. -/
def leastFrom (p : ℕ → Bool) : ℕ → ℕ → ℕ
  | 0, cur => cur
  | fuel + 1, cur => if p cur then cur else leastFrom p fuel (cur + 1)

/-- Least `d ≤ bound` with `p d = true`, or `bound` if none exists. -/
def leastLe (bound : ℕ) (p : ℕ → Bool) : ℕ := leastFrom p bound 0

lemma leastFrom_ge (p : ℕ → Bool) : ∀ fuel cur, cur ≤ leastFrom p fuel cur
  | 0, _ => le_rfl
  | fuel + 1, cur => by
    unfold leastFrom
    split_ifs
    · exact le_rfl
    · exact le_trans (Nat.le_succ cur) (leastFrom_ge p fuel (cur + 1))

lemma leastFrom_le (p : ℕ → Bool) : ∀ fuel cur, leastFrom p fuel cur ≤ cur + fuel
  | 0, _ => le_rfl
  | fuel + 1, cur => by
    unfold leastFrom
    split_ifs
    · omega
    · have h := leastFrom_le p fuel (cur + 1)
      omega

lemma leastFrom_spec (p : ℕ → Bool) : ∀ fuel cur,
    (∃ d, cur ≤ d ∧ d ≤ cur + fuel ∧ p d = true) →
      p (leastFrom p fuel cur) = true ∧ ∀ k, cur ≤ k → k < leastFrom p fuel cur → p k = false
  | 0, cur, ⟨d, h1, h2, hp⟩ => by
    have hd : d = cur := by omega
    subst hd
    exact ⟨hp, fun k hk1 hk2 => by simp [leastFrom] at hk2; omega⟩
  | fuel + 1, cur, ⟨d, h1, h2, hp⟩ => by
    unfold leastFrom
    by_cases hc : p cur = true
    · rw [if_pos hc]
      exact ⟨hc, fun k hk1 hk2 => by omega⟩
    · rw [if_neg hc]
      have hne : d ≠ cur := fun h => hc (h ▸ hp)
      obtain ⟨hp', hmin⟩ := leastFrom_spec p fuel (cur + 1) ⟨d, by omega, by omega, hp⟩
      refine ⟨hp', fun k hk1 hk2 => ?_⟩
      by_cases hkc : k = cur
      · subst hkc
        cases hpc : p k
        · rfl
        · exact absurd hpc hc
      · exact hmin k (by omega) hk2

lemma leastLe_le (bound : ℕ) (p : ℕ → Bool) : leastLe bound p ≤ bound := by
  simpa [leastLe] using leastFrom_le p bound 0

lemma leastLe_spec (bound : ℕ) (p : ℕ → Bool) (hex : ∃ d ≤ bound, p d = true) :
    p (leastLe bound p) = true ∧ ∀ k < leastLe bound p, p k = false := by
  obtain ⟨d, hd, hp⟩ := hex
  obtain ⟨h1, h2⟩ := leastFrom_spec p bound 0 ⟨d, Nat.zero_le d, by omega, hp⟩
  exact ⟨h1, fun k hk => h2 k (Nat.zero_le k) hk⟩

/-- Smallest natural number not occurring in `used`. -/
def mex (used : List ℕ) : ℕ := leastLe used.length (fun c => !used.contains c)

lemma mex_exists (used : List ℕ) : ∃ c ≤ used.length, (!used.contains c) = true := by
  by_contra h
  push Not at h
  have hsub : Finset.range (used.length + 1) ⊆ used.toFinset := by
    intro c hc
    rw [Finset.mem_range] at hc
    have h1 := h c (by omega)
    have hmem : c ∈ used := by
      by_contra hnm
      exact h1 (by simp [hnm])
    exact List.mem_toFinset.2 hmem
  have hcard := Finset.card_le_card hsub
  rw [Finset.card_range] at hcard
  have hle : used.toFinset.card ≤ used.length := List.toFinset_card_le used
  omega

lemma mex_not_mem (used : List ℕ) : mex used ∉ used := by
  have h := (leastLe_spec used.length (fun c => !used.contains c) (mex_exists used)).1
  simpa [mex] using h

lemma mem_of_lt_mex (used : List ℕ) {c : ℕ} (hc : c < mex used) : c ∈ used := by
  have h := (leastLe_spec used.length (fun c => !used.contains c) (mex_exists used)).2 c hc
  simpa using h

lemma mex_le_length (used : List ℕ) : mex used ≤ used.length :=
  leastLe_le used.length _

/-! ### Concrete parameters for rational `0 < θ < 1` -/

/-- Numerator of `ξ = θ / 4`. -/
def xiNum (θ : ℚ) : ℕ := θ.num.natAbs

/-- Denominator of `ξ = θ / 4`. -/
def xiDen (θ : ℚ) : ℕ := 4 * θ.den

/-- `ξ = θ / 4` as a real number. -/
noncomputable def xiR (θ : ℚ) : ℝ := (xiNum θ : ℝ) / (xiDen θ : ℝ)

/-- Lattice-ball constant `K₀ = 24`. -/
def K0 : ℕ := 24

/-- Alphabet size `C` satisfying `48 ≤ C^ξ`. -/
def baseC (θ : ℚ) : ℕ := 2 ^ (6 * xiDen θ / xiNum θ + 1)

/-- Hoeffding missing-edge exponent `β₀ = 1 / (2 (C - 1)^4 ln C)`. -/
noncomputable def beta0 (C : ℕ) : ℝ := 1 / (2 * ((C : ℝ) - 1) ^ 4 * Real.log C)

/-- Integer denominator `q_γ` of `γ = 1 / q_γ`. -/
def gammaDen (θ : ℚ) : ℕ :=
  max 4 (max (4 * (baseC θ) ^ 5) (4 * xiDen θ / xiNum θ + 1))

/-- Rational exponent `γ = 1 / gammaDen θ`. -/
noncomputable def gammaR (θ : ℚ) : ℝ := 1 / (gammaDen θ : ℝ)

/-- Pure-integer bank side `R` with `Q ≤ R ≤ (1 + 3 Q^{-γ}) Q`. -/
def chooseR (qγ M h : ℕ) : ℕ :=
  let qLo := Nat.sqrt (M * h)
  let dR := leastLe (qLo + 1) (fun d => decide ((qLo + 1) ^ (qγ - 1) ≤ d ^ qγ))
  qLo + 1 + dR

/-- Least dimension `a` with `C^a ≥ R`. -/
def chooseA (C R : ℕ) : ℕ := leastLe R (fun a => decide (R ≤ C ^ a))

/-- Least bin exponent `k` with `(2^k)^{q_ξ} ≥ R^{q_ξ - p_ξ}`. -/
def chooseK (pξ qξ R : ℕ) : ℕ :=
  leastLe R (fun k => decide (R ^ (qξ - pξ) ≤ (2 ^ k) ^ qξ))

/-- Explicit threshold and constant `K` for `distBank_spec`. -/
def distBankK (θ : ℚ) : ℕ :=
  max (max 4 (8 + 4 * xiDen θ / xiNum θ)) ((12 * (baseC θ) ^ 2) ^ (gammaDen θ))

lemma chooseR_pos (qγ M h : ℕ) : 0 < chooseR qγ M h := by
  unfold chooseR; dsimp only; omega

lemma four_le_distBankK (θ : ℚ) : 4 ≤ distBankK θ :=
  le_trans (le_max_left _ _) (le_max_left _ _)

lemma eight_le_distBankK (θ : ℚ) : 8 + 4 * xiDen θ / xiNum θ ≤ distBankK θ :=
  le_trans (le_max_right _ _) (le_max_left _ _)

lemma twelve_pow_le_distBankK (θ : ℚ) : (12 * (baseC θ) ^ 2) ^ (gammaDen θ) ≤ distBankK θ :=
  le_max_right _ _

lemma distBankK_pos (θ : ℚ) : 0 < distBankK θ :=
  lt_of_lt_of_le (by norm_num) (four_le_distBankK θ)

lemma xiNum_pos {θ : ℚ} (hθ0 : 0 < θ) : 0 < xiNum θ := by
  unfold xiNum
  have hnum : 0 < θ.num := Rat.num_pos.mpr hθ0
  omega

lemma xiDen_pos (θ : ℚ) : 0 < xiDen θ := by
  unfold xiDen; have := θ.den_pos; omega

lemma xiNum_lt_den {θ : ℚ} (hθ0 : 0 < θ) (hθ1 : θ < 1) : xiNum θ < θ.den := by
  unfold xiNum
  have hnum : 0 < θ.num := Rat.num_pos.mpr hθ0
  have hlt : θ.num < (θ.den : ℤ) := by
    have hq : (θ.num : ℚ) / (θ.den : ℚ) < 1 := by
      rwa [Rat.num_div_den]
    have hd : (0 : ℚ) < θ.den := by exact_mod_cast θ.den_pos
    rw [div_lt_one hd] at hq
    exact_mod_cast hq
  omega

lemma xiR_eq {θ : ℚ} (hθ0 : 0 < θ) : xiR θ = (θ : ℝ) / 4 := by
  unfold xiR xiNum xiDen
  have hnum : 0 < θ.num := Rat.num_pos.mpr hθ0
  have habs : (θ.num.natAbs : ℝ) = (θ.num : ℝ) := by
    rw [← Int.cast_natCast, Int.natAbs_of_nonneg hnum.le]
  rw [habs, Rat.cast_def]
  push_cast
  ring

lemma xiR_pos {θ : ℚ} (hθ0 : 0 < θ) : 0 < xiR θ := by
  rw [xiR_eq hθ0]
  have hθ0' : (0 : ℝ) < θ := by exact_mod_cast hθ0
  linarith

lemma xiR_lt_quarter {θ : ℚ} (hθ0 : 0 < θ) (hθ1 : θ < 1) : xiR θ < 1 / 4 := by
  rw [xiR_eq hθ0]
  have hθ1' : (θ : ℝ) < 1 := by exact_mod_cast hθ1
  linarith

lemma two_le_baseC (θ : ℚ) : 2 ≤ baseC θ := by
  unfold baseC
  have h : 2 ^ 1 ≤ 2 ^ (6 * xiDen θ / xiNum θ + 1) :=
    Nat.pow_le_pow_right (by norm_num) (Nat.succ_le_succ (Nat.zero_le _))
  simpa using h

lemma half_lt_log_two : (1 : ℝ) / 2 < Real.log 2 := by
  have he : Real.exp 1 < 4 := lt_trans Real.exp_one_lt_d9 (by norm_num)
  have h1 : (1 : ℝ) < Real.log 4 := by
    rw [Real.lt_log_iff_exp_lt (by norm_num)]
    exact he
  have h2 : Real.log (4 : ℝ) = 2 * Real.log 2 := by
    rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) by norm_num, Real.log_pow]
    norm_num
  linarith

lemma beta0_pos {C : ℕ} (hC : 2 ≤ C) : 0 < beta0 C := by
  unfold beta0
  have hC2 : (2 : ℝ) ≤ C := by exact_mod_cast hC
  have hlog : 0 < Real.log (C : ℝ) := Real.log_pos (by linarith)
  have hsub : 0 < (C : ℝ) - 1 := by linarith
  positivity

lemma beta0_lt_one {C : ℕ} (hC : 2 ≤ C) : beta0 C < 1 := by
  unfold beta0
  have hC2 : (2 : ℝ) ≤ C := by exact_mod_cast hC
  have hlog : (1 : ℝ) / 2 < Real.log (C : ℝ) :=
    lt_of_lt_of_le half_lt_log_two (Real.log_le_log (by norm_num) hC2)
  have hsub : (1 : ℝ) ≤ ((C : ℝ) - 1) ^ 4 := one_le_pow₀ (by linarith)
  have hden : 1 < 2 * ((C : ℝ) - 1) ^ 4 * Real.log (C : ℝ) := by nlinarith
  rw [div_lt_one (by linarith)]
  exact hden

lemma four_le_gammaDen (θ : ℚ) : 4 ≤ gammaDen θ := le_max_left _ _

lemma gammaR_pos (θ : ℚ) : 0 < gammaR θ := by
  unfold gammaR
  have h4 : (4 : ℝ) ≤ gammaDen θ := by exact_mod_cast four_le_gammaDen θ
  positivity

lemma gammaR_le_quarter (θ : ℚ) : gammaR θ ≤ 1 / 4 := by
  unfold gammaR
  have h4 : (4 : ℝ) ≤ gammaDen θ := by exact_mod_cast four_le_gammaDen θ
  exact one_div_le_one_div_of_le (by norm_num) h4

lemma two_mul_gammaR_lt_beta0 (θ : ℚ) : 2 * gammaR θ < beta0 (baseC θ) := by
  set C := baseC θ
  have hC : 2 ≤ C := two_le_baseC θ
  have hCr : (2 : ℝ) ≤ C := by exact_mod_cast hC
  have hlog_pos : 0 < Real.log (C : ℝ) := Real.log_pos (by linarith)
  have hlog_le : Real.log (C : ℝ) ≤ (C : ℝ) - 1 := Real.log_le_sub_one_of_pos (by linarith)
  have hsub_lt : (C : ℝ) - 1 < C := by linarith
  have hpow_lt : ((C : ℝ) - 1) ^ 4 * Real.log (C : ℝ) < (C : ℝ) ^ 5 := by
    have h1 : ((C : ℝ) - 1) ^ 4 * Real.log (C : ℝ) ≤ ((C : ℝ) - 1) ^ 4 * ((C : ℝ) - 1) :=
      mul_le_mul_of_nonneg_left hlog_le (by positivity)
    have h2 : ((C : ℝ) - 1) ^ 5 < (C : ℝ) ^ 5 :=
      pow_lt_pow_left₀ hsub_lt (by linarith) (by norm_num)
    linarith [show ((C : ℝ) - 1) ^ 4 * ((C : ℝ) - 1) = ((C : ℝ) - 1) ^ 5 by ring]
  have hq : (4 : ℝ) * (C : ℝ) ^ 5 ≤ (gammaDen θ : ℝ) := by
    have : 4 * C ^ 5 ≤ gammaDen θ := le_trans (le_max_left _ _) (le_max_right _ _)
    exact_mod_cast this
  unfold gammaR beta0
  have hden_pos : 0 < 2 * ((C : ℝ) - 1) ^ 4 * Real.log (C : ℝ) := by
    have : 0 < (C : ℝ) - 1 := by linarith
    positivity
  have hqg_pos : (0 : ℝ) < gammaDen θ := by
    have : (4 : ℝ) ≤ gammaDen θ := by exact_mod_cast four_le_gammaDen θ
    linarith
  rw [mul_one_div, div_lt_div_iff₀ hqg_pos hden_pos]
  nlinarith

lemma four_mul_gammaR_lt_xiR {θ : ℚ} (hθ0 : 0 < θ) : 4 * gammaR θ < xiR θ := by
  have hp : 0 < xiNum θ := xiNum_pos hθ0
  have hq : 0 < xiDen θ := xiDen_pos θ
  have hlt : 4 * xiDen θ < gammaDen θ * xiNum θ := by
    have h1 : 4 * xiDen θ / xiNum θ + 1 ≤ gammaDen θ :=
      le_trans (le_max_right _ _) (le_max_right _ _)
    have h2 : 4 * xiDen θ < (4 * xiDen θ / xiNum θ + 1) * xiNum θ := by
      have := Nat.lt_mul_div_succ (4 * xiDen θ) hp
      rw [mul_comm (xiNum θ)] at this
      exact this
    exact lt_of_lt_of_le h2 (Nat.mul_le_mul_right _ h1)
  have hlt' : (4 : ℝ) * (xiDen θ : ℝ) < (gammaDen θ : ℝ) * (xiNum θ : ℝ) := by exact_mod_cast hlt
  have hqg_pos : (0 : ℝ) < gammaDen θ := by
    have : (4 : ℝ) ≤ gammaDen θ := by exact_mod_cast four_le_gammaDen θ
    linarith
  have hqd_pos : (0 : ℝ) < xiDen θ := by exact_mod_cast hq
  unfold gammaR xiR
  rw [mul_one_div, div_lt_div_iff₀ hqg_pos hqd_pos]
  linarith

lemma gammaR_lt_min {θ : ℚ} (hθ0 : 0 < θ) :
    gammaR θ < min (1 / 2) (min (beta0 (baseC θ)) ((θ : ℝ) / 2)) := by
  have h1 : gammaR θ < 1 / 2 := lt_of_le_of_lt (gammaR_le_quarter θ) (by norm_num)
  have h2 : gammaR θ < beta0 (baseC θ) := by
    have := two_mul_gammaR_lt_beta0 θ
    have := gammaR_pos θ
    linarith
  have h3 : gammaR θ < (θ : ℝ) / 2 := by
    have h4 := four_mul_gammaR_lt_xiR hθ0
    rw [xiR_eq hθ0] at h4
    have := gammaR_pos θ
    linarith
  exact lt_min h1 (lt_min h2 h3)

lemma fortyEight_le_baseC_rpow_xi {θ : ℚ} (hθ0 : 0 < θ) :
    (48 : ℝ) ≤ (baseC θ : ℝ) ^ (xiR θ) := by
  have hp : 0 < xiNum θ := xiNum_pos hθ0
  have hq : 0 < xiDen θ := xiDen_pos θ
  set e := 6 * xiDen θ / xiNum θ + 1 with he
  have hlt : 6 * xiDen θ < e * xiNum θ := by
    have := Nat.lt_mul_div_succ (6 * xiDen θ) hp
    rw [mul_comm (xiNum θ)] at this
    exact this
  have hlt' : (6 : ℝ) ≤ (e : ℝ) * xiR θ := by
    unfold xiR
    have hqd : (0 : ℝ) < xiDen θ := by exact_mod_cast hq
    rw [mul_div_assoc', le_div_iff₀ hqd]
    have : (6 : ℝ) * (xiDen θ : ℝ) < (e : ℝ) * (xiNum θ : ℝ) := by exact_mod_cast hlt
    linarith
  have hC : (baseC θ : ℝ) = (2 : ℝ) ^ (e : ℝ) := by
    unfold baseC
    rw [← he, Nat.cast_pow, Nat.cast_ofNat, Real.rpow_natCast]
  rw [hC, ← Real.rpow_mul (by norm_num)]
  calc (48 : ℝ) ≤ (2 : ℝ) ^ (6 : ℝ) := by norm_num
    _ ≤ (2 : ℝ) ^ ((e : ℝ) * xiR θ) :=
      Real.rpow_le_rpow_of_exponent_le (by norm_num) hlt'

/-! ### Helper lemmas for `Real.rpow` from integer power comparisons -/

lemma rpow_div_le_of_pow_le {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) {p q : ℕ} (hq : 0 < q)
    (h : a ^ q ≤ b ^ p) : a ≤ b ^ ((p : ℝ) / (q : ℝ)) := by
  have hqr : (0 : ℝ) < q := by exact_mod_cast hq
  have h1 : (a ^ (q : ℝ)) ^ ((q : ℝ)⁻¹) ≤ (b ^ (p : ℝ)) ^ ((q : ℝ)⁻¹) := by
    apply Real.rpow_le_rpow (Real.rpow_nonneg ha _)
    · rwa [Real.rpow_natCast, Real.rpow_natCast]
    · positivity
  rw [← Real.rpow_mul ha, mul_inv_cancel₀ hqr.ne', Real.rpow_one,
    ← Real.rpow_mul hb, ← div_eq_mul_inv] at h1
  exact h1

lemma le_rpow_div_of_le_pow {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) {p q : ℕ} (hq : 0 < q)
    (h : a ^ p ≤ b ^ q) : a ^ ((p : ℝ) / (q : ℝ)) ≤ b := by
  have hqr : (0 : ℝ) < q := by exact_mod_cast hq
  have h1 : (a ^ (p : ℝ)) ^ ((q : ℝ)⁻¹) ≤ (b ^ (q : ℝ)) ^ ((q : ℝ)⁻¹) := by
    apply Real.rpow_le_rpow (Real.rpow_nonneg ha _)
    · rwa [Real.rpow_natCast, Real.rpow_natCast]
    · positivity
  rw [← Real.rpow_mul hb, mul_inv_cancel₀ hqr.ne', Real.rpow_one,
    ← Real.rpow_mul ha, ← div_eq_mul_inv] at h1
  exact h1

lemma lt_rpow_div_of_pow_lt {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) {p q : ℕ} (hq : 0 < q)
    (h : a ^ q < b ^ p) : a < b ^ ((p : ℝ) / (q : ℝ)) := by
  have hqr : (0 : ℝ) < q := by exact_mod_cast hq
  have h1 : (a ^ (q : ℝ)) ^ ((q : ℝ)⁻¹) < (b ^ (p : ℝ)) ^ ((q : ℝ)⁻¹) := by
    apply Real.rpow_lt_rpow (Real.rpow_nonneg ha _)
    · rwa [Real.rpow_natCast, Real.rpow_natCast]
    · positivity
  rw [← Real.rpow_mul ha, mul_inv_cancel₀ hqr.ne', Real.rpow_one,
    ← Real.rpow_mul hb, ← div_eq_mul_inv] at h1
  exact h1

/-! ### Properties of `chooseR`, `chooseA`, `chooseK` -/

lemma chooseR_bounds {qγ M h : ℕ} (hqγ : 4 ≤ qγ)
    (hQ4 : (4 : ℝ) ≤ Real.sqrt ((M : ℝ) * h)) :
    let Q := Real.sqrt ((M : ℝ) * h)
    let γ := (1 : ℝ) / (qγ : ℝ)
    let R := chooseR qγ M h
    (1 + Q ^ (-γ)) * Q ≤ (R : ℝ) ∧
    (R : ℝ) ≤ (1 + 3 * Q ^ (-γ)) * Q := by
  intro Q γ R
  have hQpos : 0 < Q := by linarith
  have hqγ_pos : 0 < qγ := by omega
  have hqγr : (4 : ℝ) ≤ qγ := by exact_mod_cast hqγ
  have hγ_le : γ ≤ 1 / 4 := by
    show 1 / (qγ : ℝ) ≤ 1 / 4
    exact one_div_le_one_div_of_le (by norm_num) hqγr
  set qLo := Nat.sqrt (M * h) with hqLo
  set p := fun d : ℕ => decide ((qLo + 1) ^ (qγ - 1) ≤ d ^ qγ) with hp
  set dR := leastLe (qLo + 1) p with hdR
  have hex : ∃ d ≤ qLo + 1, p d = true := by
    refine ⟨qLo + 1, le_rfl, ?_⟩
    simp only [p, decide_eq_true_eq]
    exact Nat.pow_le_pow_right (Nat.succ_pos _) (Nat.sub_le _ _)
  obtain ⟨hdR_ge, hdR_min⟩ := leastLe_spec (qLo + 1) p hex
  rw [← hdR] at hdR_ge hdR_min
  simp only [p, decide_eq_true_eq] at hdR_ge
  have hqLo_lt : Q < (qLo + 1 : ℕ) := by
    have hlt : M * h < (qLo + 1) * (qLo + 1) := Nat.lt_succ_sqrt (M * h)
    have hlt' : (M : ℝ) * h < ((qLo + 1 : ℕ) : ℝ) ^ 2 := by
      rw [sq]
      exact_mod_cast hlt
    have hsq : Q ^ 2 = (M : ℝ) * h := Real.sq_sqrt (by positivity)
    nlinarith [sq_nonneg (Q - ((qLo + 1 : ℕ) : ℝ))]
  have hqLo_le : (qLo : ℝ) ≤ Q := by
    have hle : qLo * qLo ≤ M * h := Nat.sqrt_le (M * h)
    have hle' : (qLo : ℝ) ^ 2 ≤ (M : ℝ) * h := by
      rw [sq]
      exact_mod_cast hle
    have hsq : Q ^ 2 = (M : ℝ) * h := Real.sq_sqrt (by positivity)
    nlinarith [sq_nonneg (Q - (qLo : ℝ))]
  have hexp : ((qγ - 1 : ℕ) : ℝ) / (qγ : ℝ) = 1 - γ := by
    have h1 : ((qγ - 1 : ℕ) : ℝ) = (qγ : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega)]; simp
    rw [h1]
    show ((qγ : ℝ) - 1) / (qγ : ℝ) = 1 - 1 / (qγ : ℝ)
    field_simp
  have hQpow : Q ^ (-γ) * Q = Q ^ (1 - γ) := by
    calc Q ^ (-γ) * Q = Q ^ (-γ) * Q ^ (1 : ℝ) := by rw [Real.rpow_one]
      _ = Q ^ (-γ + 1) := (Real.rpow_add hQpos (-γ) 1).symm
      _ = Q ^ (1 - γ) := by congr 1; ring
  have hdR_lo : Q ^ (1 - γ) ≤ (dR : ℝ) := by
    have hpow : Q ^ (qγ - 1) ≤ (dR : ℝ) ^ qγ := by
      calc Q ^ (qγ - 1) ≤ ((qLo + 1 : ℕ) : ℝ) ^ (qγ - 1) :=
            pow_le_pow_left₀ hQpos.le hqLo_lt.le _
        _ ≤ (dR : ℝ) ^ qγ := by exact_mod_cast hdR_ge
    have h := le_rpow_div_of_le_pow hQpos.le (Nat.cast_nonneg dR) hqγ_pos hpow
    rwa [hexp] at h
  have hdR_pos : 0 < dR := by
    by_contra h0
    have hd0 : dR = 0 := by omega
    rw [hd0, zero_pow (by omega)] at hdR_ge
    have : 0 < (qLo + 1) ^ (qγ - 1) := Nat.pow_pos (Nat.succ_pos _)
    omega
  have hdR_hi : (dR : ℝ) ≤ ((qLo + 1 : ℕ) : ℝ) ^ (1 - γ) + 1 := by
    have hprev := hdR_min (dR - 1) (by omega)
    simp only [p, decide_eq_false_iff_not, not_le] at hprev
    have hpow : ((dR - 1 : ℕ) : ℝ) ^ qγ < ((qLo + 1 : ℕ) : ℝ) ^ (qγ - 1) := by
      exact_mod_cast hprev
    have hlt := lt_rpow_div_of_pow_lt (Nat.cast_nonneg _) (Nat.cast_nonneg _) hqγ_pos hpow
    rw [hexp] at hlt
    have hsub : ((dR - 1 : ℕ) : ℝ) = (dR : ℝ) - 1 := by
      rw [Nat.cast_sub hdR_pos]; simp
    linarith
  have hR_eq : (R : ℝ) = (qLo : ℝ) + 1 + (dR : ℝ) := by
    show ((qLo + 1 + dR : ℕ) : ℝ) = _
    push_cast; ring
  constructor
  · rw [hR_eq]
    have : ((qLo + 1 : ℕ) : ℝ) = (qLo : ℝ) + 1 := by push_cast; ring
    have hmul : (1 + Q ^ (-γ)) * Q = Q + Q ^ (1 - γ) := by
      rw [add_mul, one_mul, hQpow]
    linarith
  · have hq2Q : ((qLo + 1 : ℕ) : ℝ) ≤ 2 * Q := by
      have : ((qLo + 1 : ℕ) : ℝ) = (qLo : ℝ) + 1 := by push_cast; ring
      linarith
    have hpow2 : ((qLo + 1 : ℕ) : ℝ) ^ (1 - γ) ≤ 2 * Q ^ (1 - γ) := by
      calc ((qLo + 1 : ℕ) : ℝ) ^ (1 - γ)
          ≤ (2 * Q) ^ (1 - γ) :=
            Real.rpow_le_rpow (Nat.cast_nonneg _) hq2Q (by linarith)
        _ = (2 : ℝ) ^ (1 - γ) * Q ^ (1 - γ) := Real.mul_rpow (by norm_num) hQpos.le
        _ ≤ (2 : ℝ) ^ (1 : ℝ) * Q ^ (1 - γ) :=
            mul_le_mul_of_nonneg_right
              (Real.rpow_le_rpow_of_exponent_le (by norm_num) (by
                have : 0 < γ := by positivity
                linarith))
              (Real.rpow_nonneg hQpos.le _)
        _ = 2 * Q ^ (1 - γ) := by rw [Real.rpow_one]
    have h2le : (2 : ℝ) ≤ Q ^ (1 - γ) := by
      have hsq2 : (2 : ℝ) ≤ Q ^ ((1 : ℝ) / 2) := by
        rw [← Real.sqrt_eq_rpow]
        have : Real.sqrt 4 ≤ Real.sqrt Q := Real.sqrt_le_sqrt hQ4
        have h4 : Real.sqrt 4 = 2 := by
          rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
        linarith
      exact le_trans hsq2 (Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith))
    have hmul : (1 + 3 * Q ^ (-γ)) * Q = Q + 3 * Q ^ (1 - γ) := by
      rw [add_mul, one_mul, mul_assoc, hQpow]
    rw [hR_eq, hmul]
    linarith

lemma chooseA_bounds {C R : ℕ} (hC : 2 ≤ C) (hR : 2 ≤ R) :
    let a := chooseA C R
    1 ≤ a ∧ R ≤ C ^ a ∧ C ^ a < C * R := by
  intro a
  set p := fun n : ℕ => decide (R ≤ C ^ n) with hp
  have hex : ∃ n ≤ R, p n = true := by
    refine ⟨R, le_rfl, ?_⟩
    simp only [p, decide_eq_true_eq]
    exact le_trans (Nat.lt_two_pow_self (n := R)).le (Nat.pow_le_pow_left hC R)
  obtain ⟨ha_ge, ha_min⟩ := leastLe_spec R p hex
  have ha_eq : a = leastLe R p := rfl
  rw [← ha_eq] at ha_ge ha_min
  simp only [p, decide_eq_true_eq] at ha_ge
  have ha1 : 1 ≤ a := by
    by_contra h0
    have ha0 : a = 0 := by omega
    rw [ha0, pow_zero] at ha_ge
    omega
  have hprev := ha_min (a - 1) (by omega)
  simp only [p, decide_eq_false_iff_not, not_le] at hprev
  refine ⟨ha1, ha_ge, ?_⟩
  have heq : C ^ a = C * C ^ (a - 1) := by
    conv_lhs => rw [show a = (a - 1) + 1 by omega, pow_succ, mul_comm]
  rw [heq]
  exact Nat.mul_lt_mul_of_pos_left hprev (by omega)

lemma chooseK_bounds {pξ qξ R : ℕ} (hp : 0 < pξ) (hpq : pξ < qξ) (hR : 2 ≤ R) :
    let k := chooseK pξ qξ R
    let ξ := (pξ : ℝ) / (qξ : ℝ)
    (R : ℝ) ^ (1 - ξ) ≤ (2 ^ k : ℝ) ∧ (2 ^ k : ℝ) < 2 * (R : ℝ) ^ (1 - ξ) := by
  intro k ξ
  have hq : 0 < qξ := by omega
  set pred := fun n : ℕ => decide (R ^ (qξ - pξ) ≤ (2 ^ n) ^ qξ) with hpred
  have hex : ∃ n ≤ R, pred n = true := by
    refine ⟨R, le_rfl, ?_⟩
    simp only [pred, decide_eq_true_eq]
    calc R ^ (qξ - pξ) ≤ R ^ qξ := Nat.pow_le_pow_right (by omega) (Nat.sub_le _ _)
      _ ≤ (2 ^ R) ^ qξ := Nat.pow_le_pow_left (Nat.lt_two_pow_self (n := R)).le _
  obtain ⟨hk_ge, hk_min⟩ := leastLe_spec R pred hex
  have hk_eq : k = leastLe R pred := rfl
  rw [← hk_eq] at hk_ge hk_min
  simp only [pred, decide_eq_true_eq] at hk_ge
  have hexp : ((qξ - pξ : ℕ) : ℝ) / (qξ : ℝ) = 1 - ξ := by
    rw [Nat.cast_sub hpq.le]
    show ((qξ : ℝ) - (pξ : ℝ)) / (qξ : ℝ) = 1 - (pξ : ℝ) / (qξ : ℝ)
    have hqr : (qξ : ℝ) ≠ 0 := by exact_mod_cast hq.ne'
    field_simp
  have hk_lo : (R : ℝ) ^ (1 - ξ) ≤ (2 ^ k : ℝ) := by
    have hpow : (R : ℝ) ^ (qξ - pξ) ≤ ((2 ^ k : ℝ)) ^ qξ := by
      have : ((R ^ (qξ - pξ) : ℕ) : ℝ) ≤ (((2 ^ k) ^ qξ : ℕ) : ℝ) := by exact_mod_cast hk_ge
      simpa using this
    have h := le_rpow_div_of_le_pow (Nat.cast_nonneg R) (by positivity) hq hpow
    rwa [hexp] at h
  have hk1 : 1 ≤ k := by
    by_contra h0
    have hk0 : k = 0 := by omega
    rw [hk0, pow_zero, one_pow] at hk_ge
    have hgt : 1 < R ^ (qξ - pξ) := by
      calc 1 < R := by omega
        _ = R ^ 1 := (pow_one R).symm
        _ ≤ R ^ (qξ - pξ) := Nat.pow_le_pow_right (by omega) (by omega)
    omega
  have hk_hi : (2 ^ k : ℝ) < 2 * (R : ℝ) ^ (1 - ξ) := by
    have hprev := hk_min (k - 1) (by omega)
    simp only [pred, decide_eq_false_iff_not, not_le] at hprev
    have hpow : ((2 ^ (k - 1) : ℝ)) ^ qξ < (R : ℝ) ^ (qξ - pξ) := by
      have : (((2 ^ (k - 1)) ^ qξ : ℕ) : ℝ) < ((R ^ (qξ - pξ) : ℕ) : ℝ) := by exact_mod_cast hprev
      simpa using this
    have hlt := lt_rpow_div_of_pow_lt (by positivity) (Nat.cast_nonneg R) hq hpow
    rw [hexp] at hlt
    have heq : (2 : ℝ) ^ k = 2 * (2 : ℝ) ^ (k - 1) := by
      conv_lhs => rw [show k = (k - 1) + 1 by omega, pow_succ, mul_comm]
    rw [heq]
    linarith
  exact ⟨hk_lo, hk_hi⟩

lemma chooseK_cost_le {pξ qξ R : ℕ} (hp : 0 < pξ) (hpq : pξ < qξ) (hR : 2 ≤ R) :
    let k := chooseK pξ qξ R
    (k + 1) * 2 ^ k ≤ (8 + 4 * qξ / pξ) * R := by
  intro k
  set ξ := (pξ : ℝ) / (qξ : ℝ) with hξ
  have hξpos : 0 < ξ := div_pos (by exact_mod_cast hp) (by exact_mod_cast (by omega : 0 < qξ))
  have hξlt1 : ξ < 1 := by
    rw [hξ, div_lt_one (by exact_mod_cast (by omega : 0 < qξ))]
    exact_mod_cast hpq
  have hRpos : (0 : ℝ) < R := by exact_mod_cast (by omega : 0 < R)
  have hR1 : (1 : ℝ) ≤ R := by exact_mod_cast (by omega : 1 ≤ R)
  obtain ⟨_, hk_hi⟩ := chooseK_bounds hp hpq hR
  have h2k_le : (2 : ℝ) ^ k ≤ 2 * (R : ℝ) := by
    have hpow : (R : ℝ) ^ (1 - ξ) ≤ (R : ℝ) ^ (1 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le hR1 (by linarith)
    rw [Real.rpow_one] at hpow
    linarith
  have hk_log : (k : ℝ) ≤ 1 + 2 * Real.log (R : ℝ) := by
    have hlog2 : (1 : ℝ) / 2 < Real.log 2 := half_lt_log_two
    have hlog2pos : 0 < Real.log 2 := by linarith
    have h1 : Real.log ((2 : ℝ) ^ k) ≤ Real.log (2 * (R : ℝ)) :=
      Real.log_le_log (by positivity) h2k_le
    rw [Real.log_pow, Real.log_mul (by norm_num) hRpos.ne'] at h1
    have hlogR0 : 0 ≤ Real.log (R : ℝ) := Real.log_nonneg hR1
    nlinarith
  have hlogR_le : Real.log (R : ℝ) ≤ (R : ℝ) ^ ξ / ξ := by
    have h1 := Real.add_one_le_exp (ξ * Real.log (R : ℝ))
    have h2 : Real.exp (ξ * Real.log (R : ℝ)) = (R : ℝ) ^ ξ := by
      rw [Real.rpow_def_of_pos hRpos, mul_comm]
    rw [h2] at h1
    rw [le_div_iff₀ hξpos]
    linarith
  have hRxi1 : (1 : ℝ) ≤ (R : ℝ) ^ ξ := Real.one_le_rpow hR1 hξpos.le
  have hk1_le : (k : ℝ) + 1 ≤ (2 + 2 / ξ) * (R : ℝ) ^ ξ := by
    have : 2 * Real.log (R : ℝ) ≤ (2 / ξ) * (R : ℝ) ^ ξ := by
      calc 2 * Real.log (R : ℝ) ≤ 2 * ((R : ℝ) ^ ξ / ξ) := by gcongr
        _ = (2 / ξ) * (R : ℝ) ^ ξ := by ring
    nlinarith
  have hprod : (((k + 1) * 2 ^ k : ℕ) : ℝ) ≤ (4 + 4 / ξ) * (R : ℝ) := by
    have hRmul : (R : ℝ) ^ ξ * (R : ℝ) ^ (1 - ξ) = (R : ℝ) := by
      rw [← Real.rpow_add hRpos, show ξ + (1 - ξ) = 1 by ring, Real.rpow_one]
    push_cast
    calc ((k : ℝ) + 1) * (2 : ℝ) ^ k
        ≤ ((2 + 2 / ξ) * (R : ℝ) ^ ξ) * (2 * (R : ℝ) ^ (1 - ξ)) :=
          mul_le_mul hk1_le hk_hi.le (by positivity) (by positivity)
      _ = (4 + 4 / ξ) * ((R : ℝ) ^ ξ * (R : ℝ) ^ (1 - ξ)) := by ring
      _ = (4 + 4 / ξ) * (R : ℝ) := by rw [hRmul]
  have hdiv : 4 / ξ ≤ (4 + 4 * qξ / pξ : ℕ) := by
    have hlt : 4 * qξ < (4 * qξ / pξ + 1) * pξ := by
      have := Nat.lt_mul_div_succ (4 * qξ) hp
      rw [mul_comm pξ] at this
      exact this
    have hlt' : (4 : ℝ) * (qξ : ℝ) < ((4 * qξ / pξ + 1 : ℕ) : ℝ) * (pξ : ℝ) := by exact_mod_cast hlt
    rw [hξ, div_div_eq_mul_div, div_le_iff₀ (by exact_mod_cast hp)]
    push_cast at hlt' ⊢
    have hp1 : (1 : ℝ) ≤ pξ := by exact_mod_cast hp
    nlinarith
  have hfin : (((k + 1) * 2 ^ k : ℕ) : ℝ) ≤ ((8 + 4 * qξ / pξ : ℕ) : ℝ) * (R : ℝ) := by
    have hconst : 4 + 4 / ξ ≤ ((8 + 4 * qξ / pξ : ℕ) : ℝ) := by
      push_cast at hdiv ⊢
      linarith
    calc (((k + 1) * 2 ^ k : ℕ) : ℝ) ≤ (4 + 4 / ξ) * (R : ℝ) := hprod
      _ ≤ ((8 + 4 * qξ / pξ : ℕ) : ℝ) * (R : ℝ) :=
        mul_le_mul_of_nonneg_right hconst hRpos.le
  exact_mod_cast hfin

/-! ### Base-`C` point representation and distance graph -/

/-- Base-`C` digits of `idx` in `{0, …, C - 1}^a`. -/
def ptOf (C a : ℕ) (idx : ℕ) : Fin a → ℕ :=
  fun i => (idx / C ^ (i : ℕ)) % C

/-- Squared Euclidean distance between two points in `ℕ^a`. -/
def sqDist {a : ℕ} (x y : Fin a → ℕ) : ℕ :=
  ∑ i : Fin a, ((x i : ℤ) - (y i : ℤ)).natAbs ^ 2

/-- Exact integer edge predicate `|6 ‖x - y‖² - a (C² - 1)| ≤ 6 a`. -/
def distEdge (C a : ℕ) (x y : Fin a → ℕ) : Bool :=
  decide (Int.natAbs (6 * (sqDist x y : ℤ) - (a : ℤ) * ((C : ℤ) ^ 2 - 1)) ≤ 6 * a)

/-- Base-`(2C)` encoding of the coordinatewise sum `x + y`. -/
def sumKey (C a : ℕ) (x y : Fin a → ℕ) : ℕ :=
  ∑ i : Fin a, (x i + y i) * (2 * C) ^ (i : ℕ)

lemma ptOf_lt {C : ℕ} (hC : 0 < C) (a idx : ℕ) (i : Fin a) : ptOf C a idx i < C :=
  Nat.mod_lt _ hC

lemma sum_base_val (B : ℕ) (hB : 0 < B) : ∀ (a idx : ℕ), idx < B ^ a →
    ∑ i : Fin a, ptOf B a idx i * B ^ (i : ℕ) = idx
  | 0, idx, hidx => by simp at hidx; simp [hidx]
  | a + 1, idx, hidx => by
    rw [Fin.sum_univ_succ]
    have h0 : ptOf B (a + 1) idx 0 * B ^ 0 = idx % B := by simp [ptOf]
    have hsucc : ∀ i : Fin a, ptOf B (a + 1) idx i.succ * B ^ (i.succ : ℕ) =
        B * (ptOf B a (idx / B) i * B ^ (i : ℕ)) := by
      intro i
      simp only [ptOf, Fin.val_succ, pow_succ']
      rw [← Nat.div_div_eq_div_mul]
      ring
    simp_rw [Fin.val_zero, h0, hsucc, ← Finset.mul_sum]
    have hdiv : idx / B < B ^ a := by
      rw [Nat.div_lt_iff_lt_mul hB, mul_comm, ← pow_succ']
      exact hidx
    rw [sum_base_val B hB a (idx / B) hdiv, Nat.mod_add_div]

lemma ptOf_inj {C a : ℕ} (hC : 0 < C) {x y : ℕ} (hx : x < C ^ a) (hy : y < C ^ a)
    (h : ptOf C a x = ptOf C a y) : x = y := by
  rw [← sum_base_val C hC a x hx, ← sum_base_val C hC a y hy, h]

lemma sum_digits_lt (B : ℕ) : ∀ (a : ℕ) (d : Fin a → ℕ), (∀ i, d i < B) →
    ∑ i : Fin a, d i * B ^ (i : ℕ) < B ^ a
  | 0, _, _ => by simp
  | a + 1, d, hd => by
    rw [Fin.sum_univ_succ]
    have htail : ∑ i : Fin a, d i.succ * B ^ (i.succ : ℕ) =
        B * ∑ i : Fin a, d i.succ * B ^ (i : ℕ) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp only [Fin.val_succ, pow_succ']; ring
    rw [htail, Fin.val_zero, pow_zero, mul_one, pow_succ']
    have ih := sum_digits_lt B a (fun i => d i.succ) (fun i => hd i.succ)
    have h0 : d 0 < B := hd 0
    have h1 : B * (∑ i : Fin a, d i.succ * B ^ (i : ℕ) + 1) ≤ B * B ^ a :=
      Nat.mul_le_mul_left B ih
    nlinarith

lemma digits_eq_of_sum_eq (B : ℕ) : ∀ (a : ℕ) (d₁ d₂ : Fin a → ℕ),
    (∀ i, d₁ i < B) → (∀ i, d₂ i < B) →
    ∑ i : Fin a, d₁ i * B ^ (i : ℕ) = ∑ i : Fin a, d₂ i * B ^ (i : ℕ) → d₁ = d₂
  | 0, _, _, _, _, _ => funext fun i => i.elim0
  | a + 1, d₁, d₂, h1, h2, hsum => by
    rw [Fin.sum_univ_succ, Fin.sum_univ_succ] at hsum
    have hmul : ∀ d : Fin (a + 1) → ℕ, ∑ i : Fin a, d i.succ * B ^ (i.succ : ℕ) =
        B * ∑ i : Fin a, d i.succ * B ^ (i : ℕ) := by
      intro d
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp only [Fin.val_succ, pow_succ']; ring
    rw [hmul d₁, hmul d₂, Fin.val_zero, pow_zero, mul_one, mul_one] at hsum
    have hB : 0 < B := lt_of_le_of_lt (Nat.zero_le _) (h1 0)
    have h0 : d₁ 0 = d₂ 0 := by
      have hm1 : (d₁ 0 + B * ∑ i : Fin a, d₁ i.succ * B ^ (i : ℕ)) % B = d₁ 0 := by
        rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (h1 0)]
      have hm2 : (d₂ 0 + B * ∑ i : Fin a, d₂ i.succ * B ^ (i : ℕ)) % B = d₂ 0 := by
        rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (h2 0)]
      rw [← hm1, hsum, hm2]
    have htail_sum : ∑ i : Fin a, d₁ i.succ * B ^ (i : ℕ) =
        ∑ i : Fin a, d₂ i.succ * B ^ (i : ℕ) := by
      have : B * ∑ i : Fin a, d₁ i.succ * B ^ (i : ℕ) =
          B * ∑ i : Fin a, d₂ i.succ * B ^ (i : ℕ) := by omega
      exact Nat.eq_of_mul_eq_mul_left hB this
    have htail := digits_eq_of_sum_eq B a (fun i => d₁ i.succ) (fun i => d₂ i.succ)
      (fun i => h1 i.succ) (fun i => h2 i.succ) htail_sum
    funext i
    refine Fin.cases h0 (fun j => congrFun htail j) i

lemma sumKey_lt {C a : ℕ} (hC : 0 < C) {x y : Fin a → ℕ} (hx : ∀ i, x i < C)
    (hy : ∀ i, y i < C) : sumKey C a x y < (2 * C) ^ a :=
  sum_digits_lt (2 * C) a (fun i => x i + y i) (fun i => by have := hx i; have := hy i; omega)

lemma sum_eq_of_sumKey_eq {C a : ℕ} {x y x' y' : Fin a → ℕ}
    (hx : ∀ i, x i < C) (hy : ∀ i, y i < C) (hx' : ∀ i, x' i < C) (hy' : ∀ i, y' i < C)
    (h : sumKey C a x y = sumKey C a x' y') : ∀ i, x i + y i = x' i + y' i :=
  congrFun (digits_eq_of_sum_eq (2 * C) a (fun i => x i + y i) (fun i => x' i + y' i)
    (fun i => by have := hx i; have := hy i; omega)
    (fun i => by have := hx' i; have := hy' i; omega) h)

lemma sqDist_cast_int {a : ℕ} (x y : Fin a → ℕ) :
    (sqDist x y : ℤ) = ∑ i : Fin a, ((x i : ℤ) - (y i : ℤ)) ^ 2 := by
  unfold sqDist
  push_cast
  refine Finset.sum_congr rfl fun i _ => ?_
  exact sq_abs _

lemma sqDist_cast_real {a : ℕ} (x y : Fin a → ℕ) :
    (sqDist x y : ℝ) = ∑ i : Fin a, ((x i : ℝ) - (y i : ℝ)) ^ 2 := by
  have h : ((sqDist x y : ℤ) : ℝ) = ((∑ i : Fin a, ((x i : ℤ) - (y i : ℤ)) ^ 2 : ℤ) : ℝ) := by
    rw [sqDist_cast_int]
  simpa using h

lemma sqDist_comm {a : ℕ} (x y : Fin a → ℕ) : sqDist x y = sqDist y x := by
  unfold sqDist
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [show ((x i : ℤ) - (y i : ℤ)) = -((y i : ℤ) - (x i : ℤ)) by ring, Int.natAbs_neg]

/-! ### Hoeffding missing-edge bound -/

/-- Uniform probability law on `Fin C × Fin C`. -/
noncomputable def unifPair (C : ℕ) (hC : 0 < C) : FinLaw (Fin C × Fin C) where
  w _ := 1 / ((C : ℝ) * C)
  nonneg _ := by positivity
  sum_one := by
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin,
      nsmul_eq_mul]
    have hC' : (C : ℝ) ≠ 0 := by exact_mod_cast hC.ne'
    push_cast
    field_simp

private lemma sum_fin_val (C : ℕ) :
    ∑ x : Fin C, (x : ℝ) = (C : ℝ) * ((C : ℝ) - 1) / 2 := by
  induction C with
  | zero => simp
  | succ n ih =>
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.val_last]
    rw [ih]
    push_cast
    ring

private lemma sum_fin_val_sq (C : ℕ) :
    ∑ x : Fin C, (x : ℝ) ^ 2 = (C : ℝ) * ((C : ℝ) - 1) * (2 * (C : ℝ) - 1) / 6 := by
  induction C with
  | zero => simp
  | succ n ih =>
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.val_last]
    rw [ih]
    push_cast
    ring

private lemma sum_pair_diff_sq (C : ℕ) :
    ∑ p : Fin C × Fin C, ((p.1 : ℝ) - (p.2 : ℝ)) ^ 2 =
      (C : ℝ) ^ 2 * ((C : ℝ) ^ 2 - 1) / 6 := by
  rw [Fintype.sum_prod_type]
  have hinner : ∀ x : Fin C, ∑ y : Fin C, ((x : ℝ) - (y : ℝ)) ^ 2 =
      (C : ℝ) * (x : ℝ) ^ 2 - 2 * (x : ℝ) * (∑ y : Fin C, (y : ℝ)) +
        ∑ y : Fin C, (y : ℝ) ^ 2 := by
    intro x
    have hexp : ∀ y : Fin C, ((x : ℝ) - (y : ℝ)) ^ 2 =
        (x : ℝ) ^ 2 - (2 * (x : ℝ)) * (y : ℝ) + (y : ℝ) ^ 2 := fun _ => by ring
    simp_rw [hexp, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← Finset.mul_sum]
  simp_rw [hinner, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
    ← Finset.sum_mul, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have h2x : ∑ x : Fin C, 2 * (x : ℝ) = 2 * ∑ x : Fin C, (x : ℝ) := (Finset.mul_sum _ _ _).symm
  rw [h2x, sum_fin_val, sum_fin_val_sq]
  ring

private noncomputable def coordCentered (C : ℕ) (p : Fin C × Fin C) : ℝ :=
  ((p.1 : ℝ) - (p.2 : ℝ)) ^ 2 - ((C : ℝ) ^ 2 - 1) / 6

private lemma E_coordCentered {C : ℕ} (hC : 0 < C) :
    (unifPair C hC).E (coordCentered C) = 0 := by
  unfold FinLaw.E unifPair coordCentered
  simp only [← Finset.mul_sum, Finset.sum_sub_distrib, sum_pair_diff_sq, Finset.sum_const,
    Finset.card_univ, Fintype.card_prod, Fintype.card_fin, nsmul_eq_mul]
  have hC' : (C : ℝ) ≠ 0 := by exact_mod_cast hC.ne'
  push_cast
  field_simp
  ring

private lemma abs_coordCentered_le {C : ℕ} (hC : 2 ≤ C) (p : Fin C × Fin C) :
    |coordCentered C p| ≤ ((C : ℝ) - 1) ^ 2 := by
  unfold coordCentered
  have hC2 : (2 : ℝ) ≤ C := by exact_mod_cast hC
  have hx1 : (0 : ℝ) ≤ p.1 := Nat.cast_nonneg _
  have hx2 : (p.1 : ℝ) ≤ (C : ℝ) - 1 := by
    have : (p.1 : ℕ) + 1 ≤ C := p.1.2
    have : (p.1 : ℝ) + 1 ≤ C := by exact_mod_cast this
    linarith
  have hy1 : (0 : ℝ) ≤ p.2 := Nat.cast_nonneg _
  have hy2 : (p.2 : ℝ) ≤ (C : ℝ) - 1 := by
    have : (p.2 : ℕ) + 1 ≤ C := p.2.2
    have : (p.2 : ℝ) + 1 ≤ C := by exact_mod_cast this
    linarith
  have hsq : ((p.1 : ℝ) - (p.2 : ℝ)) ^ 2 ≤ ((C : ℝ) - 1) ^ 2 := by
    apply sq_le_sq' <;> linarith
  have hmu0 : 0 ≤ ((C : ℝ) ^ 2 - 1) / 6 := by nlinarith
  have hmu1 : ((C : ℝ) ^ 2 - 1) / 6 ≤ ((C : ℝ) - 1) ^ 2 := by nlinarith
  rw [abs_le]
  constructor <;> nlinarith [sq_nonneg ((p.1 : ℝ) - (p.2 : ℝ))]

/-- This result holds under the hypotheses of `Graded.BankDet.card_missing_edges_le`. **Hoeffding missing-edge bound**: restricting `{0, …, C - 1}^a` to the first `R ≤ C^a`
vertices leaves at most `2 * (C^a)^(2 - β₀)` missing edges. -/
theorem card_missing_edges_le {C a R : ℕ} (hC : 2 ≤ C) (hR : R ≤ C ^ a) :
    (#((Finset.univ : Finset (Fin R × Fin R)).filter
        (fun p => !distEdge C a (ptOf C a p.1) (ptOf C a p.2))) : ℝ) ≤
      2 * ((C : ℝ) ^ a) ^ (2 - beta0 C) := by
  have hCpos : 0 < C := by omega
  have hCr : (2 : ℝ) ≤ C := by exact_mod_cast hC
  cases a with
  | zero =>
    have hempty : ((Finset.univ : Finset (Fin R × Fin R)).filter
        (fun p => !distEdge C 0 (ptOf C 0 p.1) (ptOf C 0 p.2))) = ∅ := by
      ext p
      simp [distEdge, sqDist]
    rw [hempty, Finset.card_empty, Nat.cast_zero]
    positivity
  | succ a' =>
    set a := a' + 1 with ha_def
    have ha_pos : (0 : ℝ) < a := by positivity
    let μ := FinLaw.pi (fun _ : Fin a => unifPair C hCpos)
    have hsubG_coord : ∀ _ : Fin a, SubG (unifPair C hCpos) (coordCentered C) (((C : ℝ) - 1) ^ 4) := by
      intro _
      have h1 := SubG.of_bdd (unifPair C hCpos) (coordCentered C)
        (E_coordCentered hCpos) (abs_coordCentered_le hC)
      exact h1.mono (by ring_nf; rfl)
    have hsubG : SubG μ (fun ω => ∑ i : Fin a, coordCentered C (ω i))
        ((a : ℝ) * ((C : ℝ) - 1) ^ 4) := by
      have h1 := SubG.pi (fun _ : Fin a => unifPair C hCpos)
        (fun _ => coordCentered C) (fun _ => ((C : ℝ) - 1) ^ 4) hsubG_coord
      simpa [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] using h1
    have hv_pos : 0 < (a : ℝ) * ((C : ℝ) - 1) ^ 4 := by
      have : 0 < (C : ℝ) - 1 := by linarith
      positivity
    have htail := hsubG.abs_tail ha_pos.le hv_pos
    let badProd : Finset (Fin a → Fin C × Fin C) :=
      Finset.univ.filter (fun ω => (a : ℝ) ≤ |∑ i : Fin a, coordCentered C (ω i)|)
    have hw : ∀ ω : Fin a → Fin C × Fin C, μ.w ω = 1 / ((C : ℝ) ^ a) ^ 2 := by
      intro ω
      simp only [μ, FinLaw.pi, unifPair, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      rw [one_div_pow, mul_pow, ← sq]
    have hP : μ.P {ω | (a : ℝ) ≤ |∑ i : Fin a, coordCentered C (ω i)|} =
        (#badProd : ℝ) / ((C : ℝ) ^ a) ^ 2 := by
      rw [FinLaw.P_eq_sum]
      simp_rw [hw]
      rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul]
      have hfeq : Finset.univ.filter (fun ω : Fin a → Fin C × Fin C =>
          ω ∈ {ω | (a : ℝ) ≤ |∑ i : Fin a, coordCentered C (ω i)|}) = badProd := rfl
      rw [hfeq, mul_one_div]
    let φ : Fin R × Fin R → (Fin a → Fin C × Fin C) := fun p i =>
      (⟨ptOf C a p.1 i, ptOf_lt hCpos a p.1 i⟩, ⟨ptOf C a p.2 i, ptOf_lt hCpos a p.2 i⟩)
    have hφ_inj : Function.Injective φ := by
      intro p₁ p₂ h
      have hx : ptOf C a p₁.1 = ptOf C a p₂.1 := funext fun i => by
        have := congrArg (fun f => (f i).1.1) h
        simpa [φ] using this
      have hy : ptOf C a p₁.2 = ptOf C a p₂.2 := funext fun i => by
        have := congrArg (fun f => (f i).2.1) h
        simpa [φ] using this
      exact Prod.ext
        (Fin.ext (ptOf_inj hCpos (lt_of_lt_of_le p₁.1.2 hR) (lt_of_lt_of_le p₂.1.2 hR) hx))
        (Fin.ext (ptOf_inj hCpos (lt_of_lt_of_le p₁.2.2 hR) (lt_of_lt_of_le p₂.2.2 hR) hy))
    have hcard_le : #((Finset.univ : Finset (Fin R × Fin R)).filter
        (fun p => !distEdge C a (ptOf C a p.1) (ptOf C a p.2))) ≤ #badProd := by
      apply Finset.card_le_card_of_injOn φ
      · intro p hp
        simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and,
          Bool.not_eq_true', distEdge, decide_eq_false_iff_not, not_le] at hp
        simp only [badProd, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and]
        have hsum : ∑ i : Fin a, coordCentered C (φ p i) =
            (sqDist (ptOf C a p.1) (ptOf C a p.2) : ℝ) - (a : ℝ) * ((C : ℝ) ^ 2 - 1) / 6 := by
          unfold coordCentered
          rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
            nsmul_eq_mul, ← sqDist_cast_real]
          ring
        rw [hsum]
        have hgt_int : (6 * a : ℤ) <
            |6 * (sqDist (ptOf C a p.1) (ptOf C a p.2) : ℤ) - (a : ℤ) * ((C : ℤ) ^ 2 - 1)| := by
          rw [← Int.natCast_natAbs]
          exact_mod_cast hp
        have hgt : (6 * a : ℝ) <
            |6 * (sqDist (ptOf C a p.1) (ptOf C a p.2) : ℝ) - (a : ℝ) * ((C : ℝ) ^ 2 - 1)| := by
          have : ((6 * a : ℤ) : ℝ) <
              ((|6 * (sqDist (ptOf C a p.1) (ptOf C a p.2) : ℤ) -
                (a : ℤ) * ((C : ℤ) ^ 2 - 1)| : ℤ) : ℝ) := by exact_mod_cast hgt_int
          push_cast at this
          exact this
        have h6 : |6 * (sqDist (ptOf C a p.1) (ptOf C a p.2) : ℝ) - (a : ℝ) * ((C : ℝ) ^ 2 - 1)| =
            6 * |(sqDist (ptOf C a p.1) (ptOf C a p.2) : ℝ) -
              (a : ℝ) * ((C : ℝ) ^ 2 - 1) / 6| := by
          rw [show 6 * (sqDist (ptOf C a p.1) (ptOf C a p.2) : ℝ) - (a : ℝ) * ((C : ℝ) ^ 2 - 1) =
              6 * ((sqDist (ptOf C a p.1) (ptOf C a p.2) : ℝ) -
                (a : ℝ) * ((C : ℝ) ^ 2 - 1) / 6) by ring,
            abs_mul, abs_of_pos (by norm_num)]
        rw [h6] at hgt
        linarith
      · exact hφ_inj.injOn
    have hCa_pos : 0 < (C : ℝ) ^ a := by positivity
    have hbad_le : (#badProd : ℝ) ≤
        ((C : ℝ) ^ a) ^ 2 * (2 * Real.exp (-((a : ℝ) ^ 2) / (2 * ((a : ℝ) * ((C : ℝ) - 1) ^ 4)))) := by
      rw [hP, div_le_iff₀ (by positivity)] at htail
      linarith
    have hexp_eq : ((C : ℝ) ^ a) ^ 2 *
        Real.exp (-((a : ℝ) ^ 2) / (2 * ((a : ℝ) * ((C : ℝ) - 1) ^ 4))) =
        ((C : ℝ) ^ a) ^ (2 - beta0 C) := by
      have hlog : Real.log (C : ℝ) ≠ 0 := (Real.log_pos (by linarith)).ne'
      have hsub : (C : ℝ) - 1 ≠ 0 := by linarith
      rw [Real.rpow_def_of_pos hCa_pos, Real.log_pow]
      have hsplit : (a : ℝ) * Real.log (C : ℝ) * (2 - beta0 C) =
          2 * ((a : ℝ) * Real.log (C : ℝ)) +
            -((a : ℝ) ^ 2) / (2 * ((a : ℝ) * ((C : ℝ) - 1) ^ 4)) := by
        unfold beta0
        field_simp
        ring
      rw [hsplit, Real.exp_add]
      have h1 : Real.exp (2 * ((a : ℝ) * Real.log (C : ℝ))) = ((C : ℝ) ^ a) ^ 2 := by
        rw [← Real.log_pow, show (2 : ℝ) * Real.log ((C : ℝ) ^ a) =
            ((2 : ℕ) : ℝ) * Real.log ((C : ℝ) ^ a) by norm_num,
          Real.exp_nat_mul, Real.exp_log hCa_pos]
      rw [h1]
    calc (#((Finset.univ : Finset (Fin R × Fin R)).filter
            (fun p => !distEdge C a (ptOf C a p.1) (ptOf C a p.2))) : ℝ)
        ≤ (#badProd : ℝ) := by exact_mod_cast hcard_le
      _ ≤ 2 * (((C : ℝ) ^ a) ^ 2 *
            Real.exp (-((a : ℝ) ^ 2) / (2 * ((a : ℝ) * ((C : ℝ) - 1) ^ 4)))) := by linarith
      _ = 2 * ((C : ℝ) ^ a) ^ (2 - beta0 C) := by rw [hexp_eq]

/-! ### Cross-distance identity -/

/-- If two edges `(x, y)` and `(x', y')` have the same coordinatewise sum `x + y = x' + y'`
and `‖x - x'‖² > 2 a`, then neither cross pair `(x, y')` nor `(x', y)` is an edge. -/
theorem cross_not_distEdge {C a : ℕ} {x y x' y' : Fin a → ℕ}
    (hsum : ∀ i, x i + y i = x' i + y' i)
    (hxy : distEdge C a x y = true)
    (hx'y' : distEdge C a x' y' = true)
    (hfar : 2 * a < sqDist x x') :
    distEdge C a x y' = false ∧ distEdge C a x' y = false := by
  have hcoord : ∀ i : Fin a,
      ((x i : ℤ) - (y' i : ℤ)) = ((x' i : ℤ) - (y i : ℤ)) ∧
      2 * ((x i : ℤ) - (y' i : ℤ)) ^ 2 + 2 * ((x i : ℤ) - (x' i : ℤ)) ^ 2 =
        ((x i : ℤ) - (y i : ℤ)) ^ 2 + ((x' i : ℤ) - (y' i : ℤ)) ^ 2 := by
    intro i
    have hs : (x i : ℤ) + (y i : ℤ) = (x' i : ℤ) + (y' i : ℤ) := by exact_mod_cast hsum i
    have hY' : (y' i : ℤ) = (x i : ℤ) + (y i : ℤ) - (x' i : ℤ) := by linarith
    constructor
    · linarith
    · rw [hY']; ring
  have hcross_eq : (sqDist x y' : ℤ) = (sqDist x' y : ℤ) := by
    rw [sqDist_cast_int, sqDist_cast_int]
    refine Finset.sum_congr rfl fun i _ => by rw [(hcoord i).1]
  have hpara : 2 * (sqDist x y' : ℤ) + 2 * (sqDist x x' : ℤ) =
      (sqDist x y : ℤ) + (sqDist x' y' : ℤ) := by
    rw [sqDist_cast_int, sqDist_cast_int, sqDist_cast_int, sqDist_cast_int,
      Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => (hcoord i).2
  simp only [distEdge, decide_eq_true_eq] at hxy hx'y'
  have hxy_hi : 6 * (sqDist x y : ℤ) - (a : ℤ) * ((C : ℤ) ^ 2 - 1) ≤ 6 * (a : ℤ) := by omega
  have hx'y'_hi : 6 * (sqDist x' y' : ℤ) - (a : ℤ) * ((C : ℤ) ^ 2 - 1) ≤ 6 * (a : ℤ) := by omega
  have hfar' : 2 * (a : ℤ) + 1 ≤ (sqDist x x' : ℤ) := by exact_mod_cast hfar
  have hlo : 6 * (sqDist x y' : ℤ) - (a : ℤ) * ((C : ℤ) ^ 2 - 1) < -(6 * (a : ℤ)) := by linarith
  have hlo' : 6 * (sqDist x' y : ℤ) - (a : ℤ) * ((C : ℤ) ^ 2 - 1) < -(6 * (a : ℤ)) := by linarith
  simp only [distEdge, decide_eq_false_iff_not, not_le]
  constructor <;> omega

/-! ### Finite lattice-ball bound `≤ 24^a` -/

private lemma sum_half_pow_lt_one (q : ℕ) :
    ∑ j ∈ Finset.range q, ((1 : ℝ) / 2) ^ (j + 1) = 1 - ((1 : ℝ) / 2) ^ q := by
  induction q with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ih]
    ring

private lemma sum_box_exp_neg_sq_lt_three (q : ℕ) :
    ∑ j ∈ Bank.box q, Real.exp (-((j : ℝ) ^ 2)) < 3 := by
  have he2 : (2 : ℝ) < Real.exp 1 := lt_trans (by norm_num) Real.exp_one_gt_d9
  have hexp_neg1 : Real.exp (-1) ≤ (1 : ℝ) / 2 := by
    rw [Real.exp_neg]
    exact inv_le_of_inv_le₀ (by norm_num) (by linarith)
  have hterm : ∀ k : ℕ, Real.exp (-(((k + 1 : ℕ) : ℝ) ^ 2)) ≤ ((1 : ℝ) / 2) ^ (k + 1) := by
    intro k
    have hk : ((k + 1 : ℕ) : ℝ) ≤ ((k + 1 : ℕ) : ℝ) ^ 2 := by
      have h1 : (1 : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos k
      nlinarith
    calc Real.exp (-(((k + 1 : ℕ) : ℝ) ^ 2))
        ≤ Real.exp (-((k + 1 : ℕ) : ℝ)) := Real.exp_le_exp.mpr (by linarith)
      _ = Real.exp (-1) ^ (k + 1) := by rw [← Real.exp_nat_mul]; congr 1; ring
      _ ≤ ((1 : ℝ) / 2) ^ (k + 1) := pow_le_pow_left₀ (Real.exp_pos _).le hexp_neg1 _
  have hsplit : ∑ j ∈ Bank.box q, Real.exp (-((j : ℝ) ^ 2)) =
      1 + 2 * ∑ k ∈ Finset.range q, Real.exp (-(((k + 1 : ℕ) : ℝ) ^ 2)) := by
    induction q with
    | zero =>
      simp [Bank.box]
    | succ n ih =>
      have hbox : Bank.box (n + 1) =
          insert ((n + 1 : ℕ) : ℤ) (insert (-((n + 1 : ℕ) : ℤ)) (Bank.box n)) := by
        ext j
        simp only [Bank.box, Finset.mem_Icc, Finset.mem_insert]
        omega
      have hnot1 : ((n + 1 : ℕ) : ℤ) ∉ insert (-((n + 1 : ℕ) : ℤ)) (Bank.box n) := by
        simp only [Bank.box, Finset.mem_insert, Finset.mem_Icc]
        omega
      have hnot2 : (-((n + 1 : ℕ) : ℤ)) ∉ Bank.box n := by
        simp only [Bank.box, Finset.mem_Icc]
        omega
      rw [hbox, Finset.sum_insert hnot1, Finset.sum_insert hnot2, ih, Finset.sum_range_succ]
      push_cast
      simp only [neg_sq]
      ring
  rw [hsplit]
  have hle : ∑ k ∈ Finset.range q, Real.exp (-(((k + 1 : ℕ) : ℝ) ^ 2)) ≤
      ∑ k ∈ Finset.range q, ((1 : ℝ) / 2) ^ (k + 1) :=
    Finset.sum_le_sum fun k _ => hterm k
  rw [sum_half_pow_lt_one] at hle
  have hpow : (0 : ℝ) < ((1 : ℝ) / 2) ^ q := by positivity
  linarith

/-- This result holds under the hypotheses of `Graded.BankDet.card_ball_two_mul_le`. **Finite lattice-ball bound**: for any box radius `q` and dimension `a`, at most `24^a`
integer vectors in `{-q, …, q}^a` satisfy `‖v‖² ≤ 2 a`. -/
theorem card_ball_two_mul_le (q a : ℕ) :
    #((Bank.cube q a).filter (fun v => Bank.sqn v ≤ 2 * (a : ℤ))) ≤ 24 ^ a := by
  have hreal : (#((Bank.cube q a).filter (fun v => Bank.sqn v ≤ 2 * (a : ℤ))) : ℝ) ≤
      (24 : ℝ) ^ a := by
    rw [Finset.card_filter]
    push_cast
    have hpt : ∀ v ∈ Bank.cube q a,
        (if Bank.sqn v ≤ 2 * (a : ℤ) then (1 : ℝ) else 0) ≤
          Real.exp (2 * (a : ℝ)) * ∏ i : Fin a, Real.exp (-((v i : ℝ) ^ 2)) := by
      intro v _
      rw [← Real.exp_sum, ← Real.exp_add]
      split_ifs with hv
      · apply Real.one_le_exp
        have hsq : ∑ i : Fin a, -((v i : ℝ) ^ 2) = -(Bank.sqn v : ℝ) := by
          unfold Bank.sqn
          rw [Finset.sum_neg_distrib]
          push_cast
          rfl
        rw [hsq]
        have hv' : (Bank.sqn v : ℝ) ≤ 2 * (a : ℝ) := by exact_mod_cast hv
        linarith
      · positivity
    have he2 : Real.exp 2 < 8 := by
      have he1 : Real.exp 1 < 2.8 := lt_trans Real.exp_one_lt_d9 (by norm_num)
      have hsq : Real.exp 2 = Real.exp 1 * Real.exp 1 := by
        rw [← Real.exp_add]; norm_num
      rw [hsq]
      nlinarith [Real.exp_pos 1]
    have hbase : Real.exp 2 * ∑ j ∈ Bank.box q, Real.exp (-((j : ℝ) ^ 2)) ≤ 24 := by
      have h3 := sum_box_exp_neg_sq_lt_three q
      have hsum0 : 0 ≤ ∑ j ∈ Bank.box q, Real.exp (-((j : ℝ) ^ 2)) :=
        Finset.sum_nonneg fun _ _ => (Real.exp_pos _).le
      nlinarith [Real.exp_pos 2]
    calc ∑ v ∈ Bank.cube q a, (if Bank.sqn v ≤ 2 * (a : ℤ) then (1 : ℝ) else 0)
        ≤ ∑ v ∈ Bank.cube q a, Real.exp (2 * (a : ℝ)) *
            ∏ i : Fin a, Real.exp (-((v i : ℝ) ^ 2)) := Finset.sum_le_sum hpt
      _ = Real.exp (2 * (a : ℝ)) * (∑ j ∈ Bank.box q, Real.exp (-((j : ℝ) ^ 2))) ^ a := by
          rw [← Finset.mul_sum, Bank.sum_cube_prod q a (fun j => Real.exp (-((j : ℝ) ^ 2)))]
      _ = (Real.exp 2 * ∑ j ∈ Bank.box q, Real.exp (-((j : ℝ) ^ 2))) ^ a := by
          rw [mul_pow, ← Real.exp_nat_mul]
          congr 2; ring
      _ ≤ (24 : ℝ) ^ a := pow_le_pow_left₀ (by
            exact mul_nonneg (Real.exp_pos 2).le
              (Finset.sum_nonneg fun _ _ => (Real.exp_pos _).le)) hbase a
  exact_mod_cast hreal

/-! ### Explicit computable greedy left colouring, bin colouring and block chunking -/

/-- Append the greedy left-vertex colour for vertex `r = cols.length`. -/
def greedyColorLeftStep (C a : ℕ) (cols : List ℕ) : List ℕ :=
  let r := cols.length
  let used := (List.range r).filterMap fun r' =>
    if sqDist (ptOf C a r) (ptOf C a r') ≤ 2 * a then cols[r']? else none
  cols ++ [mex used]

/-- Greedy left-vertex colouring list for vertices `0, …, R - 1`. -/
def greedyColorLeftList (C a : ℕ) : ℕ → List ℕ
  | 0 => []
  | R + 1 => greedyColorLeftStep C a (greedyColorLeftList C a R)

/-- Greedy left-vertex colour of `r : Fin R`. -/
def greedyColorLeft (C a R : ℕ) (r : Fin R) : ℕ :=
  (greedyColorLeftList C a R)[r.1]?.getD 0

lemma greedyColorLeftList_length (C a : ℕ) : ∀ R, (greedyColorLeftList C a R).length = R
  | 0 => rfl
  | R + 1 => by simp [greedyColorLeftList, greedyColorLeftStep, greedyColorLeftList_length C a R]

lemma greedyColorLeftList_getElem? (C a : ℕ) : ∀ {R r : ℕ}, r < R →
    (greedyColorLeftList C a (R + 1))[r]? = (greedyColorLeftList C a R)[r]? := by
  intro R r hr
  simp only [greedyColorLeftList, greedyColorLeftStep]
  rw [List.getElem?_append_left (by rw [greedyColorLeftList_length]; exact hr)]

lemma greedyColorLeft_proper (C a : ℕ) : ∀ (R : ℕ) (r₁ r₂ : Fin R),
    r₁ ≠ r₂ → sqDist (ptOf C a r₁.1) (ptOf C a r₂.1) ≤ 2 * a →
    greedyColorLeft C a R r₁ ≠ greedyColorLeft C a R r₂ := by
  intro R
  induction R with
  | zero => intro r₁; exact r₁.elim0
  | succ R ih =>
    intro r₁ r₂ hne hdist
    have hlt_or : r₁.1 < r₂.1 ∨ r₂.1 < r₁.1 := by omega
    suffices hord : ∀ x y : Fin (R + 1), x.1 < y.1 →
        sqDist (ptOf C a x.1) (ptOf C a y.1) ≤ 2 * a →
        greedyColorLeft C a (R + 1) x ≠ greedyColorLeft C a (R + 1) y by
      rcases hlt_or with h | h
      · exact hord r₁ r₂ h hdist
      · exact (hord r₂ r₁ h (by rwa [sqDist_comm])).symm
    intro x y hxy hxy_dist
    by_cases hy : y.1 < R
    · have hx : x.1 < R := by omega
      have hx_eq : greedyColorLeft C a (R + 1) x = greedyColorLeft C a R ⟨x.1, hx⟩ := by
        simp [greedyColorLeft, greedyColorLeftList_getElem? C a hx]
      have hy_eq : greedyColorLeft C a (R + 1) y = greedyColorLeft C a R ⟨y.1, hy⟩ := by
        simp [greedyColorLeft, greedyColorLeftList_getElem? C a hy]
      rw [hx_eq, hy_eq]
      exact ih ⟨x.1, hx⟩ ⟨y.1, hy⟩ (by simp [Fin.ext_iff]; omega) hxy_dist
    · have hyR : y.1 = R := by omega
      have hx : x.1 < R := by omega
      set cols := greedyColorLeftList C a R with hcols
      have hlen : cols.length = R := greedyColorLeftList_length C a R
      set used := (List.range cols.length).filterMap fun r' =>
        if sqDist (ptOf C a cols.length) (ptOf C a r') ≤ 2 * a then cols[r']? else none
      have hy_val : greedyColorLeft C a (R + 1) y = mex used := by
        simp only [greedyColorLeft, hyR, greedyColorLeftList, greedyColorLeftStep]
        rw [← hcols, ← hlen, List.getElem?_append_right le_rfl]
        simp [used]
      have hx_val : greedyColorLeft C a (R + 1) x = cols[x.1]?.getD 0 := by
        simp [greedyColorLeft, greedyColorLeftList_getElem? C a hx, hcols]
      have hx_some : cols[x.1]? = some (cols[x.1]'(by omega)) := List.getElem?_eq_getElem (by omega)
      have hx_mem : cols[x.1]'(by omega) ∈ used := by
        rw [List.mem_filterMap]
        refine ⟨x.1, List.mem_range.2 (by omega), ?_⟩
        have hdist' : sqDist (ptOf C a cols.length) (ptOf C a x.1) ≤ 2 * a := by
          rw [hlen, sqDist_comm]
          rwa [hyR] at hxy_dist
        rw [if_pos hdist', hx_some]
      rw [hx_val, hy_val, hx_some, Option.getD_some]
      intro heq
      exact mex_not_mem used (heq ▸ hx_mem)

lemma greedyColorLeft_lt {C a R : ℕ} (hC : 0 < C) (hR : R ≤ C ^ a) (r : Fin R) :
    greedyColorLeft C a R r < 24 ^ a := by
  induction R with
  | zero => exact r.elim0
  | succ R ih =>
    by_cases hr : r.1 < R
    · have heq : greedyColorLeft C a (R + 1) r = greedyColorLeft C a R ⟨r.1, hr⟩ := by
        simp [greedyColorLeft, greedyColorLeftList_getElem? C a hr]
      rw [heq]
      exact ih (by omega) ⟨r.1, hr⟩
    · have hrR : r.1 = R := by omega
      set cols := greedyColorLeftList C a R with hcols
      have hlen : cols.length = R := greedyColorLeftList_length C a R
      set used := (List.range cols.length).filterMap fun r' =>
        if sqDist (ptOf C a cols.length) (ptOf C a r') ≤ 2 * a then cols[r']? else none
      have hr_val : greedyColorLeft C a (R + 1) r = mex used := by
        simp only [greedyColorLeft, hrR, greedyColorLeftList, greedyColorLeftStep]
        rw [← hcols, ← hlen, List.getElem?_append_right le_rfl]
        simp [used]
      rw [hr_val]
      have hused_le : used.length ≤
          #((Finset.range R).filter (fun r' => sqDist (ptOf C a R) (ptOf C a r') ≤ 2 * a)) := by
        have hfm : used.length ≤ ((List.range R).filter (fun r' =>
            decide (sqDist (ptOf C a R) (ptOf C a r') ≤ 2 * a))).length := by
          rw [← hlen]
          have hgen : ∀ (l : List ℕ) (f : ℕ → Option ℕ) (p : ℕ → Bool),
              (∀ x ∈ l, p x = false → f x = none) →
              (l.filterMap f).length ≤ (l.filter p).length := by
            intro l f p hfp
            induction l with
            | nil => simp
            | cons x xs ih' =>
              simp only [List.filterMap_cons, List.filter_cons]
              cases hpx : p x
              · rw [hfp x List.mem_cons_self hpx]
                exact ih' (fun y hy => hfp y (List.mem_cons_of_mem _ hy))
              · cases f x with
                | none =>
                  have := ih' (fun y hy => hfp y (List.mem_cons_of_mem _ hy))
                  simp; omega
                | some v =>
                  have := ih' (fun y hy => hfp y (List.mem_cons_of_mem _ hy))
                  simp; omega
          apply hgen
          intro x _ hx
          simp only [decide_eq_false_iff_not] at hx
          simp [hx]
        refine le_trans hfm ?_
        have : ((List.range R).filter (fun r' =>
            decide (sqDist (ptOf C a R) (ptOf C a r') ≤ 2 * a))).toFinset =
            (Finset.range R).filter (fun r' => sqDist (ptOf C a R) (ptOf C a r') ≤ 2 * a) := by
          ext x; simp
        rw [← this, List.toFinset_card_of_nodup ((List.nodup_range).filter _)]
      set ball := (Bank.cube (C - 1) a).filter (fun v => Bank.sqn v ≤ 2 * (a : ℤ))
      have h0mem : (0 : Fin a → ℤ) ∈ ball := by
        simp only [ball, Finset.mem_filter, Bank.mem_cube, Bank.mem_box, Pi.zero_apply, Bank.sqn]
        exact ⟨fun _ => ⟨by omega, by omega⟩, by simp⟩
      have hinj : #((Finset.range R).filter
          (fun r' => sqDist (ptOf C a R) (ptOf C a r') ≤ 2 * a)) ≤ #(ball.erase 0) := by
        apply Finset.card_le_card_of_injOn (fun r' i => (ptOf C a R i : ℤ) - (ptOf C a r' i : ℤ))
        · intro r' hr'
          simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_range] at hr'
          simp only [Finset.mem_coe, Finset.mem_erase, ball, Finset.mem_filter, Bank.mem_cube,
            Bank.mem_box]
          refine ⟨?_, ?_, ?_⟩
          · intro h0
            have hpt : ptOf C a R = ptOf C a r' := funext fun i => by
              have := congrFun h0 i
              simp only [Pi.zero_apply] at this
              omega
            have heq := ptOf_inj hC (by omega) (by omega) hpt
            omega
          · intro i
            have h1 := ptOf_lt hC a R i
            have h2 := ptOf_lt hC a r' i
            omega
          · unfold Bank.sqn
            rw [← sqDist_cast_int]
            exact_mod_cast hr'.2
        · intro r₁ hr₁ r₂ hr₂ heq
          simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_range] at hr₁ hr₂
          have hpt : ptOf C a r₁ = ptOf C a r₂ := funext fun i => by
            have := congrFun heq i
            dsimp only at this
            omega
          exact ptOf_inj hC (by omega) (by omega) hpt
      have hball : #ball ≤ 24 ^ a := card_ball_two_mul_le (C - 1) a
      have herase : #(ball.erase 0) = #ball - 1 := Finset.card_erase_of_mem h0mem
      have hpos : 0 < 24 ^ a := Nat.pow_pos (by norm_num)
      have hmex := mex_le_length used
      omega

/-- Edges of `(sumKey, leftCol)` class `k` in lexicographic order. -/
def classEdges (C a R : ℕ) (col : Fin R → ℕ) (k : ℕ) : List (Fin R × Fin R) :=
  (List.finRange R).flatMap fun x =>
    ((List.finRange R).filter fun y =>
      distEdge C a (ptOf C a x.1) (ptOf C a y.1) &&
      decide (sumKey C a (ptOf C a x.1) (ptOf C a y.1) * 24 ^ a + col x = k)).map fun y => (x, y)

lemma mem_classEdges {C a R : ℕ} {col : Fin R → ℕ} {k : ℕ} {e : Fin R × Fin R} :
    e ∈ classEdges C a R col k ↔
      distEdge C a (ptOf C a e.1.1) (ptOf C a e.2.1) = true ∧
      sumKey C a (ptOf C a e.1.1) (ptOf C a e.2.1) * 24 ^ a + col e.1 = k := by
  simp only [classEdges, List.mem_flatMap, List.mem_map, List.mem_filter, List.mem_finRange,
    true_and, Bool.and_eq_true, decide_eq_true_eq]
  constructor
  · rintro ⟨x, y, ⟨hd, hk⟩, he⟩
    rw [← he]
    exact ⟨hd, hk⟩
  · rintro ⟨hd, hk⟩
    exact ⟨e.1, e.2, ⟨hd, hk⟩, Prod.mk.eta⟩

lemma nodup_classEdges (C a R : ℕ) (col : Fin R → ℕ) (k : ℕ) :
    (classEdges C a R col k).Nodup := by
  unfold classEdges
  rw [List.nodup_flatMap]
  refine ⟨fun x _ => ((List.nodup_finRange R).filter _).map fun y₁ y₂ h => (Prod.mk.inj h).2, ?_⟩
  apply (List.nodup_finRange R).imp
  intro x₁ x₂ hne
  intro e he₁ he₂
  simp only [List.mem_map] at he₁ he₂
  obtain ⟨_, _, rfl⟩ := he₁
  obtain ⟨_, _, h⟩ := he₂
  exact hne (Prod.mk.inj h).1.symm

lemma classEdges_matching {C a R : ℕ} (hC : 0 < C) (hR : R ≤ C ^ a) (k : ℕ)
    {e₁ e₂ : Fin R × Fin R} (h₁ : e₁ ∈ classEdges C a R (greedyColorLeft C a R) k)
    (h₂ : e₂ ∈ classEdges C a R (greedyColorLeft C a R) k) (hne : e₁ ≠ e₂) :
    e₁.1 ≠ e₂.1 ∧ e₁.2 ≠ e₂.2 ∧
      distEdge C a (ptOf C a e₁.1.1) (ptOf C a e₂.2.1) = false := by
  rw [mem_classEdges] at h₁ h₂
  have hcol₁ : greedyColorLeft C a R e₁.1 < 24 ^ a := greedyColorLeft_lt hC hR e₁.1
  have hcol₂ : greedyColorLeft C a R e₂.1 < 24 ^ a := greedyColorLeft_lt hC hR e₂.1
  have h24pos : 0 < 24 ^ a := Nat.pow_pos (by norm_num)
  have hkeq := h₁.2.trans h₂.2.symm
  have hsk : sumKey C a (ptOf C a e₁.1.1) (ptOf C a e₁.2.1) =
      sumKey C a (ptOf C a e₂.1.1) (ptOf C a e₂.2.1) := by
    have hd1 : (sumKey C a (ptOf C a e₁.1.1) (ptOf C a e₁.2.1) * 24 ^ a +
        greedyColorLeft C a R e₁.1) / 24 ^ a =
        sumKey C a (ptOf C a e₁.1.1) (ptOf C a e₁.2.1) := by
      rw [Nat.add_comm, Nat.add_mul_div_right _ _ h24pos, Nat.div_eq_of_lt hcol₁, zero_add]
    have hd2 : (sumKey C a (ptOf C a e₂.1.1) (ptOf C a e₂.2.1) * 24 ^ a +
        greedyColorLeft C a R e₂.1) / 24 ^ a =
        sumKey C a (ptOf C a e₂.1.1) (ptOf C a e₂.2.1) := by
      rw [Nat.add_comm, Nat.add_mul_div_right _ _ h24pos, Nat.div_eq_of_lt hcol₂, zero_add]
    rw [← hd1, hkeq, hd2]
  have hcol_eq : greedyColorLeft C a R e₁.1 = greedyColorLeft C a R e₂.1 := by
    rw [hsk] at hkeq; omega
  have hsum : ∀ i, ptOf C a e₁.1.1 i + ptOf C a e₁.2.1 i =
      ptOf C a e₂.1.1 i + ptOf C a e₂.2.1 i :=
    sum_eq_of_sumKey_eq (ptOf_lt hC a _) (ptOf_lt hC a _) (ptOf_lt hC a _) (ptOf_lt hC a _) hsk
  have h1ne : e₁.1 ≠ e₂.1 := by
    intro h
    apply hne
    have hpt2 : ptOf C a e₁.2.1 = ptOf C a e₂.2.1 := funext fun i => by
      have := hsum i; rw [h] at this; omega
    exact Prod.ext h (Fin.ext (ptOf_inj hC (lt_of_lt_of_le e₁.2.2 hR)
      (lt_of_lt_of_le e₂.2.2 hR) hpt2))
  have h2ne : e₁.2 ≠ e₂.2 := by
    intro h
    apply hne
    have hpt1 : ptOf C a e₁.1.1 = ptOf C a e₂.1.1 := funext fun i => by
      have := hsum i; rw [h] at this; omega
    exact Prod.ext (Fin.ext (ptOf_inj hC (lt_of_lt_of_le e₁.1.2 hR)
      (lt_of_lt_of_le e₂.1.2 hR) hpt1)) h
  have hfar : 2 * a < sqDist (ptOf C a e₁.1.1) (ptOf C a e₂.1.1) := by
    by_contra hle
    push Not at hle
    exact greedyColorLeft_proper C a R e₁.1 e₂.1 h1ne hle hcol_eq
  exact ⟨h1ne, h2ne, (cross_not_distEdge hsum h₁.1 h₂.1 hfar).1⟩

/-- Conflict predicate between two edges sharing a left or right bin modulo `B`. -/
def binConflict {R : ℕ} (B : ℕ) (e₁ e₂ : Fin R × Fin R) : Bool :=
  decide (e₁.1.1 % B = e₂.1.1 % B ∨ e₁.2.1 % B = e₂.2.1 % B)

/-- One step of greedy bin-colouring: append `(e, mex used)`. -/
def greedyBinColorStep {R : ℕ} (B : ℕ) (acc : List ((Fin R × Fin R) × ℕ))
    (e : Fin R × Fin R) : List ((Fin R × Fin R) × ℕ) :=
  let used := acc.filterMap fun p => if binConflict B e p.1 then some p.2 else none
  acc ++ [(e, mex used)]

/-- Greedy bin-colouring of a list of edges. -/
def greedyBinColor {R : ℕ} (B : ℕ) (es : List (Fin R × Fin R)) :
    List ((Fin R × Fin R) × ℕ) :=
  es.foldl (greedyBinColorStep B) []

private lemma card_same_bin_other {R B : ℕ} (hB : 0 < B) (x : Fin R) :
    #((Finset.univ : Finset (Fin R)).filter (fun r => r ≠ x ∧ r.1 % B = x.1 % B)) ≤ R / B := by
  set S := (Finset.univ : Finset (Fin R)).filter (fun r => r.1 % B = x.1 % B)
  have hxS : x ∈ S := by simp [S]
  have hsub : (Finset.univ : Finset (Fin R)).filter (fun r => r ≠ x ∧ r.1 % B = x.1 % B) =
      S.erase x := by
    ext r; simp [S, and_comm]
  rw [hsub, Finset.card_erase_of_mem hxS]
  have hSle : #S ≤ R / B + 1 := by
    have hinj : #S ≤ #(Finset.range (R / B + 1)) := by
      apply Finset.card_le_card_of_injOn (fun r : Fin R => r.1 / B)
      · intro r hr
        simp only [Finset.mem_coe, Finset.mem_range]
        have : r.1 / B ≤ R / B := Nat.div_le_div_right r.2.le
        omega
      · intro r₁ hr₁ r₂ hr₂ heq
        simp only [S, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hr₁ hr₂
        apply Fin.ext
        dsimp only at heq
        rw [← Nat.div_add_mod r₁.1 B, ← Nat.div_add_mod r₂.1 B, heq, hr₁, hr₂]
    simpa using hinj
  have hSpos : 1 ≤ #S := Finset.card_pos.2 ⟨x, hxS⟩
  omega

private lemma greedyBinColor_foldl_inv {R : ℕ} (B : ℕ) (hB : 0 < B) :
    ∀ (es : List (Fin R × Fin R)) (acc : List ((Fin R × Fin R) × ℕ)),
      (acc.map Prod.fst ++ es).Nodup →
      (∀ e₁ ∈ acc.map Prod.fst ++ es, ∀ e₂ ∈ acc.map Prod.fst ++ es,
        e₁ ≠ e₂ → e₁.1 ≠ e₂.1 ∧ e₁.2 ≠ e₂.2) →
      (∀ p₁ ∈ acc, ∀ p₂ ∈ acc, p₁ ≠ p₂ → p₁.2 = p₂.2 → binConflict B p₁.1 p₂.1 = false) →
      (∀ p ∈ acc, p.2 < 2 * (R / B) + 1) →
      let res := es.foldl (greedyBinColorStep B) acc
      res.map Prod.fst = acc.map Prod.fst ++ es ∧
      (∀ p₁ ∈ res, ∀ p₂ ∈ res, p₁ ≠ p₂ → p₁.2 = p₂.2 → binConflict B p₁.1 p₂.1 = false) ∧
      (∀ p ∈ res, p.2 < 2 * (R / B) + 1) := by
  intro es
  induction es with
  | nil =>
    intro acc _ _ hprop hbd
    exact ⟨by simp, hprop, hbd⟩
  | cons e rest ih =>
    intro acc hnd hmatch hprop hbd
    simp only [List.foldl_cons]
    set used := acc.filterMap fun p => if binConflict B e p.1 then some p.2 else none with hused
    set c := mex used with hc
    have hmap_step : (greedyBinColorStep B acc e).map Prod.fst = acc.map Prod.fst ++ [e] := by
      simp [greedyBinColorStep, List.map_append]
    have hnd_step : ((greedyBinColorStep B acc e).map Prod.fst ++ rest).Nodup := by
      rw [hmap_step, List.append_assoc]; simpa using hnd
    have hmatch_step : ∀ e₁ ∈ (greedyBinColorStep B acc e).map Prod.fst ++ rest,
        ∀ e₂ ∈ (greedyBinColorStep B acc e).map Prod.fst ++ rest,
        e₁ ≠ e₂ → e₁.1 ≠ e₂.1 ∧ e₁.2 ≠ e₂.2 := by
      rw [hmap_step, List.append_assoc]; simpa using hmatch
    have he_not_acc : e ∉ acc.map Prod.fst := by
      rw [List.nodup_append] at hnd
      intro hm
      exact hnd.2.2 e hm e List.mem_cons_self rfl
    have hacc_nd : (acc.map Prod.fst).Nodup := (List.nodup_append.1 hnd).1
    have hprop_step : ∀ p₁ ∈ greedyBinColorStep B acc e, ∀ p₂ ∈ greedyBinColorStep B acc e,
        p₁ ≠ p₂ → p₁.2 = p₂.2 → binConflict B p₁.1 p₂.1 = false := by
      intro p₁ hp₁ p₂ hp₂ hne hceq
      simp only [greedyBinColorStep, List.mem_append, List.mem_singleton] at hp₁ hp₂
      rcases hp₁ with hp₁ | rfl <;> rcases hp₂ with hp₂ | rfl
      · exact hprop p₁ hp₁ p₂ hp₂ hne hceq
      · by_contra hcf
        have hcf' : binConflict B e p₁.1 = true := by
          simp only [binConflict, decide_eq_true_eq, decide_eq_false_iff_not, not_or] at hcf ⊢
          rcases not_and_or.1 hcf with h | h
          · left; exact (not_not.1 h).symm
          · right; exact (not_not.1 h).symm
        have hmem : p₁.2 ∈ used := List.mem_filterMap.2 ⟨p₁, hp₁, by simp [hcf']⟩
        dsimp only at hceq
        exact mex_not_mem used (hceq ▸ hmem)
      · by_contra hcf
        have hcf' : binConflict B e p₂.1 = true := by
          cases hb : binConflict B e p₂.1
          · exact absurd hb hcf
          · rfl
        have hmem : p₂.2 ∈ used := List.mem_filterMap.2 ⟨p₂, hp₂, by simp [hcf']⟩
        dsimp only at hceq
        exact mex_not_mem used (hceq.symm ▸ hmem)
      · exact absurd rfl hne
    have hc_lt : c < 2 * (R / B) + 1 := by
      have hused_le : used.length ≤ (acc.filter fun p => binConflict B e p.1).length := by
        have hgen : ∀ (l : List ((Fin R × Fin R) × ℕ)),
            (l.filterMap fun p => if binConflict B e p.1 then some p.2 else none).length ≤
            (l.filter fun p => binConflict B e p.1).length := by
          intro l
          induction l with
          | nil => simp
          | cons p ps ih' =>
            simp only [List.filterMap_cons, List.filter_cons]
            cases binConflict B e p.1 <;> simp <;> omega
        exact hgen acc
      set F := (acc.filter fun p => binConflict B e p.1).map Prod.fst
      have hF_nd : F.Nodup := by
        have hsub : F.Sublist (acc.map Prod.fst) := (List.filter_sublist).map Prod.fst
        exact hsub.nodup hacc_nd
      have hF_len : (acc.filter fun p => binConflict B e p.1).length = #F.toFinset := by
        rw [List.toFinset_card_of_nodup hF_nd, List.length_map]
      set FL := F.toFinset.filter (fun p => p.1.1 % B = e.1.1 % B)
      set FR := F.toFinset.filter (fun p => p.2.1 % B = e.2.1 % B)
      have hFunion : F.toFinset ⊆ FL ∪ FR := by
        intro p hp
        simp only [F, List.mem_toFinset, List.mem_map, List.mem_filter, binConflict,
          decide_eq_true_eq] at hp
        obtain ⟨⟨e', c'⟩, ⟨_, hcf⟩, rfl⟩ := hp
        simp only [FL, FR, Finset.mem_union, Finset.mem_filter, F, List.mem_toFinset,
          List.mem_map, List.mem_filter, binConflict, decide_eq_true_eq]
        rcases hcf with h1 | h2
        · left; exact ⟨⟨⟨e', c'⟩, ⟨‹_›, Or.inl h1⟩, rfl⟩, h1.symm⟩
        · right; exact ⟨⟨⟨e', c'⟩, ⟨‹_›, Or.inr h2⟩, rfl⟩, h2.symm⟩
      have hFL_le : #FL ≤ R / B := by
        refine le_trans ?_ (card_same_bin_other hB e.1)
        apply Finset.card_le_card_of_injOn Prod.fst
        · intro p hp
          simp only [FL, F, Finset.mem_coe, Finset.mem_filter, List.mem_toFinset, List.mem_map,
            List.mem_filter] at hp
          obtain ⟨⟨⟨e', c'⟩, ⟨he', _⟩, rfl⟩, hmod⟩ := hp
          have hmem : e' ∈ acc.map Prod.fst := List.mem_map.2 ⟨⟨e', c'⟩, he', rfl⟩
          have hne : e' ≠ e := fun h => he_not_acc (h ▸ hmem)
          have hm := hmatch e' (List.mem_append_left _ hmem) e
            (List.mem_append_right _ List.mem_cons_self) hne
          simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and]
          exact ⟨hm.1, hmod⟩
        · intro p₁ hp₁ p₂ hp₂ heq
          simp only [FL, F, Finset.mem_coe, Finset.mem_filter, List.mem_toFinset, List.mem_map,
            List.mem_filter] at hp₁ hp₂
          obtain ⟨⟨⟨e₁, c₁⟩, ⟨h1, _⟩, rfl⟩, _⟩ := hp₁
          obtain ⟨⟨⟨e₂, c₂⟩, ⟨h2, _⟩, rfl⟩, _⟩ := hp₂
          by_contra hne
          have hm := hmatch e₁ (List.mem_append_left _ (List.mem_map.2 ⟨⟨e₁, c₁⟩, h1, rfl⟩))
            e₂ (List.mem_append_left _ (List.mem_map.2 ⟨⟨e₂, c₂⟩, h2, rfl⟩)) hne
          exact hm.1 heq
      have hFR_le : #FR ≤ R / B := by
        refine le_trans ?_ (card_same_bin_other hB e.2)
        apply Finset.card_le_card_of_injOn Prod.snd
        · intro p hp
          simp only [FR, F, Finset.mem_coe, Finset.mem_filter, List.mem_toFinset, List.mem_map,
            List.mem_filter] at hp
          obtain ⟨⟨⟨e', c'⟩, ⟨he', _⟩, rfl⟩, hmod⟩ := hp
          have hmem : e' ∈ acc.map Prod.fst := List.mem_map.2 ⟨⟨e', c'⟩, he', rfl⟩
          have hne : e' ≠ e := fun h => he_not_acc (h ▸ hmem)
          have hm := hmatch e' (List.mem_append_left _ hmem) e
            (List.mem_append_right _ List.mem_cons_self) hne
          simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and]
          exact ⟨hm.2, hmod⟩
        · intro p₁ hp₁ p₂ hp₂ heq
          simp only [FR, F, Finset.mem_coe, Finset.mem_filter, List.mem_toFinset, List.mem_map,
            List.mem_filter] at hp₁ hp₂
          obtain ⟨⟨⟨e₁, c₁⟩, ⟨h1, _⟩, rfl⟩, _⟩ := hp₁
          obtain ⟨⟨⟨e₂, c₂⟩, ⟨h2, _⟩, rfl⟩, _⟩ := hp₂
          by_contra hne
          have hm := hmatch e₁ (List.mem_append_left _ (List.mem_map.2 ⟨⟨e₁, c₁⟩, h1, rfl⟩))
            e₂ (List.mem_append_left _ (List.mem_map.2 ⟨⟨e₂, c₂⟩, h2, rfl⟩)) hne
          exact hm.2 heq
      have hcard := le_trans (Finset.card_le_card hFunion) (Finset.card_union_le FL FR)
      have hmex := mex_le_length used
      omega
    have hbd_step : ∀ p ∈ greedyBinColorStep B acc e, p.2 < 2 * (R / B) + 1 := by
      intro p hp
      simp only [greedyBinColorStep, List.mem_append, List.mem_singleton] at hp
      rcases hp with hp | rfl
      · exact hbd p hp
      · exact hc_lt
    obtain ⟨h1, h2, h3⟩ := ih (greedyBinColorStep B acc e) hnd_step hmatch_step hprop_step hbd_step
    refine ⟨?_, h2, h3⟩
    rw [h1, hmap_step, List.append_assoc]
    rfl

lemma greedyBinColor_spec {R : ℕ} (B : ℕ) (hB : 0 < B) (es : List (Fin R × Fin R))
    (hnd : es.Nodup)
    (hmatch : ∀ e₁ ∈ es, ∀ e₂ ∈ es, e₁ ≠ e₂ → e₁.1 ≠ e₂.1 ∧ e₁.2 ≠ e₂.2) :
    (greedyBinColor B es).map Prod.fst = es ∧
    (∀ p₁ ∈ greedyBinColor B es, ∀ p₂ ∈ greedyBinColor B es,
      p₁ ≠ p₂ → p₁.2 = p₂.2 → binConflict B p₁.1 p₂.1 = false) ∧
    (∀ p ∈ greedyBinColor B es, p.2 < 2 * (R / B) + 1) := by
  simpa [greedyBinColor] using
    greedyBinColor_foldl_inv B hB es [] (by simpa using hnd) (by simpa using hmatch)
      (by simp) (by simp)

/-- Split `l` into `l.length / h` consecutive blocks of exact length `h`, dropping `< h` tail. -/
def chunkFull {α : Type*} (h : ℕ) (l : List α) : List (List α) :=
  if h = 0 then []
  else (List.range (l.length / h)).map fun b => (l.drop (b * h)).take h

lemma chunkFull_length {α : Type*} {h : ℕ} (hh : 0 < h) (l : List α) :
    (chunkFull h l).length = l.length / h := by
  simp [chunkFull, hh.ne']

lemma chunkFull_block_length {α : Type*} {h : ℕ} (hh : 0 < h) (l : List α)
    {blk : List α} (hblk : blk ∈ chunkFull h l) : blk.length = h := by
  simp only [chunkFull, hh.ne', ↓reduceIte, List.mem_map, List.mem_range] at hblk
  obtain ⟨b, hb, rfl⟩ := hblk
  have h1 : b * h + h ≤ l.length := by
    have := le_trans (Nat.mul_le_mul_right h hb) (Nat.div_mul_le_self l.length h)
    nlinarith
  simp only [List.length_take, List.length_drop]
  omega

lemma chunkFull_getElem {α : Type*} {h : ℕ} (hh : 0 < h) (l : List α)
    {b j : ℕ} (hb : b < (chunkFull h l).length) (hj : j < h) :
    have hb' : b < l.length / h := by rwa [chunkFull_length hh] at hb
    have hidx : b * h + j < l.length := by
      have h1 : (b + 1) * h ≤ l.length :=
        le_trans (Nat.mul_le_mul_right h hb') (Nat.div_mul_le_self l.length h)
      nlinarith
    ((chunkFull h l)[b])[j]'(by rw [chunkFull_block_length hh l (List.getElem_mem hb)]; exact hj) =
      l[b * h + j] := by
  intro hb' hidx
  simp only [chunkFull, hh.ne', ↓reduceIte, List.getElem_map, List.getElem_range,
    List.getElem_take, List.getElem_drop]

/-- All full `h`-blocks of bin-distinct induced matchings, across all `(sumKey, leftCol)` classes
and all greedy bin colours. -/
def allBlocks (C a R B h : ℕ) : List (List (Fin R × Fin R)) :=
  let col := greedyColorLeft C a R
  let numCls := (2 * C) ^ a * 24 ^ a
  let numBC := 2 * (R / B) + 1
  (List.range numCls).flatMap fun k =>
    let colored := greedyBinColor B (classEdges C a R col k)
    (List.range numBC).flatMap fun c =>
      let sub := (colored.filter fun p => p.2 == c).map Prod.fst
      chunkFull h sub

/-- Extract the first `M` blocks of `allBlocks C a R B h` as a `Fin M → Fin h → Fin R × Fin R`
bank (total via dummy fallback `(0, 0)` when `R > 0`). -/
def bankOfBlocks (C a R B M h : ℕ) (hR0 : 0 < R) :
    Fin M → Fin h → Fin R × Fin R :=
  let blks := allBlocks C a R B h
  fun i j =>
    match blks[i.1]? with
    | some blk =>
      match blk[j.1]? with
      | some e => e
      | none => (⟨0, hR0⟩, ⟨0, hR0⟩)
    | none => (⟨0, hR0⟩, ⟨0, hR0⟩)

/-- The deterministic distance-graph bank of `M` matchings of size `h` on `R = chooseR (gammaDen θ) M h`
vertices per side. -/
def distBank (θ : ℚ) (M h : ℕ) :
    Fin M → Fin h → Fin (chooseR (gammaDen θ) M h) × Fin (chooseR (gammaDen θ) M h) :=
  bankOfBlocks (baseC θ) (chooseA (baseC θ) (chooseR (gammaDen θ) M h))
    (chooseR (gammaDen θ) M h) (2 ^ chooseK (xiNum θ) (xiDen θ) (chooseR (gammaDen θ) M h))
    M h (chooseR_pos (gammaDen θ) M h)

lemma distBank_eq (θ : ℚ) (M h : ℕ) :
    distBank θ M h =
      bankOfBlocks (baseC θ) (chooseA (baseC θ) (chooseR (gammaDen θ) M h))
        (chooseR (gammaDen θ) M h) (2 ^ chooseK (xiNum θ) (xiDen θ) (chooseR (gammaDen θ) M h))
        M h (chooseR_pos (gammaDen θ) M h) := rfl

/-! ### Structural and counting theorems for `allBlocks` -/

private lemma list_flatten_flatMap {α β : Type*} (l : List α) (f : α → List (List β)) :
    (l.flatMap f).flatten = l.flatMap (fun x => (f x).flatten) := by
  induction l with
  | nil => simp
  | cons x xs ih => simp [List.flatMap_cons, List.flatten_append, ih]

private lemma list_flatMap_length {α β : Type*} (l : List α) (f : α → List β) :
    (l.flatMap f).length = (l.map fun x => (f x).length).sum := by
  induction l with
  | nil => simp
  | cons x xs ih => simp [List.flatMap_cons, ih]

private lemma list_range_sum (n : ℕ) (f : ℕ → ℕ) :
    ((List.range n).map f).sum = ∑ i ∈ Finset.range n, f i := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ, List.map_append, List.sum_append, ih, Finset.sum_range_succ]
    simp

private lemma chunkFull_flatten_nodup {α : Type*} {h : ℕ} (hh : 0 < h) (l : List α) (hl : l.Nodup) :
    ((chunkFull h l).flatten).Nodup := by
  have hsub : (chunkFull h l).flatten = l.take ((l.length / h) * h) := by
    simp only [chunkFull, hh.ne', ↓reduceIte]
    have hgen : ∀ n : ℕ, n * h ≤ l.length →
        ((List.range n).map fun b => (l.drop (b * h)).take h).flatten = l.take (n * h) := by
      intro n
      induction n with
      | zero => intro _; simp
      | succ n ih =>
        intro hn
        rw [List.range_succ, List.map_append, List.flatten_append, ih (by nlinarith),
          List.map_singleton, List.flatten_singleton, show (n + 1) * h = n * h + h by ring,
          List.take_add]
    exact hgen (l.length / h) (Nat.div_mul_le_self l.length h)
  rw [hsub]
  exact (List.take_sublist _ _).nodup hl

/-- Exact provenance of a block in `allBlocks`: every block comes from a unique `(k, c, b)`
and all its elements lie in the bin-colour `c` slice of class `k`. -/
private lemma allBlocks_block_props {C a R B h : ℕ} (hC : 0 < C) (hR : R ≤ C ^ a)
    (hB : 0 < B) (hh : 0 < h) :
    (∀ blk ∈ allBlocks C a R B h, blk.length = h) ∧
    (∀ blk ∈ allBlocks C a R B h, ∀ e ∈ blk,
      distEdge C a (ptOf C a e.1.1) (ptOf C a e.2.1) = true) ∧
    (∀ blk ∈ allBlocks C a R B h, ∃ k c,
      ∀ e ∈ blk, e ∈ classEdges C a R (greedyColorLeft C a R) k ∧
        (e, c) ∈ greedyBinColor B (classEdges C a R (greedyColorLeft C a R) k)) ∧
    ((allBlocks C a R B h).flatten).Nodup := by
  set col := greedyColorLeft C a R
  set numCls := (2 * C) ^ a * 24 ^ a
  set numBC := 2 * (R / B) + 1
  have hblk_len : ∀ blk ∈ allBlocks C a R B h, blk.length = h := by
    intro blk hblk
    simp only [allBlocks, List.mem_flatMap, List.mem_range] at hblk
    obtain ⟨k, _, c, _, hmem⟩ := hblk
    exact chunkFull_block_length hh _ hmem
  have hblk_cls : ∀ blk ∈ allBlocks C a R B h, ∃ k c,
      ∀ e ∈ blk, e ∈ classEdges C a R col k ∧
        (e, c) ∈ greedyBinColor B (classEdges C a R col k) := by
    intro blk hblk
    simp only [allBlocks, List.mem_flatMap, List.mem_range] at hblk
    obtain ⟨k, _, c, _, hmem⟩ := hblk
    refine ⟨k, c, fun e he => ?_⟩
    simp only [chunkFull, hh.ne', ↓reduceIte, List.mem_map, List.mem_range] at hmem
    obtain ⟨b, _, rfl⟩ := hmem
    have he' : e ∈ ((greedyBinColor B (classEdges C a R col k)).filter
        fun p => p.2 == c).map Prod.fst :=
      List.mem_of_mem_drop (List.mem_of_mem_take he)
    simp only [List.mem_map, List.mem_filter, beq_iff_eq] at he'
    obtain ⟨⟨e', c'⟩, ⟨hcol_mem, rfl⟩, rfl⟩ := he'
    have hmap := (greedyBinColor_spec B hB (classEdges C a R col k)
      (nodup_classEdges C a R col k) (fun e₁ h1 e₂ h2 hne =>
        let h := classEdges_matching hC hR k h1 h2 hne; ⟨h.1, h.2.1⟩)).1
    have he_cls : e' ∈ classEdges C a R col k := by
      rw [← hmap]; exact List.mem_map.2 ⟨⟨e', c'⟩, hcol_mem, rfl⟩
    exact ⟨he_cls, hcol_mem⟩
  have hblk_edge : ∀ blk ∈ allBlocks C a R B h, ∀ e ∈ blk,
      distEdge C a (ptOf C a e.1.1) (ptOf C a e.2.1) = true := by
    intro blk hblk e he
    obtain ⟨k, _, hk⟩ := hblk_cls blk hblk
    exact (mem_classEdges.1 (hk e he).1).1
  have hflat_nd : ((allBlocks C a R B h).flatten).Nodup := by
    unfold allBlocks
    rw [list_flatten_flatMap, List.nodup_flatMap]
    refine ⟨?_, ?_⟩
    · intro k _
      rw [list_flatten_flatMap, List.nodup_flatMap]
      have hspec := greedyBinColor_spec B hB (classEdges C a R col k)
        (nodup_classEdges C a R col k) (fun e₁ h1 e₂ h2 hne =>
          let h := classEdges_matching hC hR k h1 h2 hne; ⟨h.1, h.2.1⟩)
      have hcol_nd : ((greedyBinColor B (classEdges C a R col k)).map Prod.fst).Nodup := by
        rw [hspec.1]; exact nodup_classEdges C a R col k
      refine ⟨fun c _ => chunkFull_flatten_nodup hh _
        (List.Sublist.nodup ((List.filter_sublist).map Prod.fst) hcol_nd), ?_⟩
      apply (List.nodup_range).imp
      intro c₁ c₂ hne e he₁ he₂
      have hmem_sub : ∀ c, e ∈ (chunkFull h (((greedyBinColor B (classEdges C a R col k)).filter
          fun p => p.2 == c).map Prod.fst)).flatten →
          (e, c) ∈ greedyBinColor B (classEdges C a R col k) := by
        intro c hc
        rw [List.mem_flatten] at hc
        obtain ⟨blk, hblk, heblk⟩ := hc
        simp only [chunkFull, hh.ne', ↓reduceIte, List.mem_map, List.mem_range] at hblk
        obtain ⟨b, _, rfl⟩ := hblk
        have hm := List.mem_of_mem_drop (List.mem_of_mem_take heblk)
        simp only [List.mem_map, List.mem_filter, beq_iff_eq] at hm
        obtain ⟨⟨e', c'⟩, ⟨hm1, rfl⟩, rfl⟩ := hm
        exact hm1
      have hm1 := hmem_sub c₁ he₁
      have hm2 := hmem_sub c₂ he₂
      have hpair_eq : ∀ p₁ ∈ greedyBinColor B (classEdges C a R col k),
          ∀ p₂ ∈ greedyBinColor B (classEdges C a R col k), p₁.1 = p₂.1 → p₁ = p₂ := by
        have hnd' := hcol_nd
        intro p₁ hp₁ p₂ hp₂ heq
        obtain ⟨i₁, hi₁, rfl⟩ := List.getElem_of_mem hp₁
        obtain ⟨i₂, hi₂, rfl⟩ := List.getElem_of_mem hp₂
        have hi : i₁ = i₂ := by
          rw [List.nodup_iff_injective_getElem] at hnd'
          have := @hnd' ⟨i₁, by simpa using hi₁⟩ ⟨i₂, by simpa using hi₂⟩ (by simpa using heq)
          exact congrArg Fin.val this
        subst hi; rfl
      have := hpair_eq (e, c₁) hm1 (e, c₂) hm2 rfl
      exact hne (Prod.mk.inj this).2
    · apply (List.nodup_range).imp
      intro k₁ k₂ hne e he₁ he₂
      have hmem_k : ∀ k, e ∈ ((List.range numBC).flatMap fun c =>
          chunkFull h (((greedyBinColor B (classEdges C a R col k)).filter
            fun p => p.2 == c).map Prod.fst)).flatten →
          e ∈ classEdges C a R col k := by
        intro k hk
        rw [List.mem_flatten] at hk
        obtain ⟨blk, hblk, heblk⟩ := hk
        simp only [List.mem_flatMap, List.mem_range] at hblk
        obtain ⟨c, _, hchk⟩ := hblk
        simp only [chunkFull, hh.ne', ↓reduceIte, List.mem_map, List.mem_range] at hchk
        obtain ⟨b, _, rfl⟩ := hchk
        have hm := List.mem_of_mem_drop (List.mem_of_mem_take heblk)
        simp only [List.mem_map, List.mem_filter, beq_iff_eq] at hm
        obtain ⟨⟨e', c'⟩, ⟨hm1, _⟩, rfl⟩ := hm
        have hmap := (greedyBinColor_spec B hB (classEdges C a R col k)
          (nodup_classEdges C a R col k) (fun e₁ h1 e₂ h2 hne =>
            let h := classEdges_matching hC hR k h1 h2 hne; ⟨h.1, h.2.1⟩)).1
        rw [← hmap]
        exact List.mem_map.2 ⟨⟨e', c'⟩, hm1, rfl⟩
      have hm1 := (mem_classEdges.1 (hmem_k k₁ he₁)).2
      have hm2 := (mem_classEdges.1 (hmem_k k₂ he₂)).2
      exact hne (hm1.symm.trans hm2)
  exact ⟨hblk_len, hblk_edge, hblk_cls, hflat_nd⟩

/-- Lower bound on the number of complete `h`-blocks produced by `allBlocks`. -/
theorem allBlocks_length_ge {C a R B h : ℕ} (hC : 0 < C) (hR : R ≤ C ^ a)
    (hB : 0 < B) (hh : 0 < h) :
    R ^ 2 ≤ (allBlocks C a R B h).length * h +
      (2 * C) ^ a * 24 ^ a * (2 * (R / B) + 1) * h +
      #((Finset.univ : Finset (Fin R × Fin R)).filter
        (fun p => !distEdge C a (ptOf C a p.1) (ptOf C a p.2))) := by
  set col := greedyColorLeft C a R
  set numCls := (2 * C) ^ a * 24 ^ a
  set numBC := 2 * (R / B) + 1
  set E_val := (Finset.univ : Finset (Fin R × Fin R)).filter
    (fun p => distEdge C a (ptOf C a p.1) (ptOf C a p.2) = true)
  set E_bad := (Finset.univ : Finset (Fin R × Fin R)).filter
    (fun p => !distEdge C a (ptOf C a p.1) (ptOf C a p.2))
  have hR2 : R ^ 2 = #E_val + #E_bad := by
    have hdisj : Disjoint E_val E_bad := by
      rw [Finset.disjoint_filter]
      intro p _ h1 h2; simp [h1] at h2
    have hunion : E_val ∪ E_bad = Finset.univ := by
      ext p
      simp only [E_val, E_bad, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
      cases distEdge C a (ptOf C a p.1) (ptOf C a p.2) <;> simp
    have hcard : #(E_val ∪ E_bad) = #E_val + #E_bad := Finset.card_union_of_disjoint hdisj
    rw [hunion, Finset.card_univ, Fintype.card_prod, Fintype.card_fin, ← sq] at hcard
    exact hcard
  have hcls_sum : #E_val = ∑ k ∈ Finset.range numCls, (classEdges C a R col k).length := by
    have hfib : #E_val = ∑ k ∈ Finset.range numCls,
        #(E_val.filter fun e => sumKey C a (ptOf C a e.1.1) (ptOf C a e.2.1) * 24 ^ a + col e.1 = k) := by
      apply Finset.card_eq_sum_card_fiberwise
      intro e _
      simp only [Finset.mem_coe, Finset.mem_range]
      have hsk := sumKey_lt hC (ptOf_lt hC a e.1.1) (ptOf_lt hC a e.2.1)
      have hcol := greedyColorLeft_lt hC hR e.1
      have h1 : (sumKey C a (ptOf C a e.1.1) (ptOf C a e.2.1) + 1) * 24 ^ a ≤ numCls :=
        Nat.mul_le_mul_right _ hsk
      nlinarith
    rw [hfib]
    refine Finset.sum_congr rfl fun k _ => ?_
    have heq : (classEdges C a R col k).toFinset =
        E_val.filter fun e => sumKey C a (ptOf C a e.1.1) (ptOf C a e.2.1) * 24 ^ a + col e.1 = k := by
      ext e
      simp only [List.mem_toFinset, mem_classEdges, E_val, Finset.mem_filter, Finset.mem_univ, true_and]
    rw [← heq, List.toFinset_card_of_nodup (nodup_classEdges C a R col k)]
  have hsub_sum : ∀ k, (classEdges C a R col k).length =
      ∑ c ∈ Finset.range numBC,
        (((greedyBinColor B (classEdges C a R col k)).filter fun p => p.2 == c).map Prod.fst).length := by
    intro k
    have hspec := greedyBinColor_spec B hB (classEdges C a R col k)
      (nodup_classEdges C a R col k) (fun e₁ h1 e₂ h2 hne =>
        let h := classEdges_matching hC hR k h1 h2 hne; ⟨h.1, h.2.1⟩)
    set cl := greedyBinColor B (classEdges C a R col k)
    have hlen : (classEdges C a R col k).length = cl.length := by
      rw [← hspec.1, List.length_map]
    rw [hlen]
    have hgen : ∀ (l : List ((Fin R × Fin R) × ℕ)), (∀ p ∈ l, p.2 < numBC) →
        l.length = ∑ c ∈ Finset.range numBC, ((l.filter fun p => p.2 == c).map Prod.fst).length := by
      intro l
      induction l with
      | nil => intro _; simp
      | cons p ps ih =>
        intro hp
        rw [List.length_cons, ih (fun q hq => hp q (List.mem_cons_of_mem _ hq))]
        have hstep : ∀ c, (((p :: ps).filter fun q => q.2 == c).map Prod.fst).length =
            ((ps.filter fun q => q.2 == c).map Prod.fst).length + if p.2 = c then 1 else 0 := by
          intro c
          simp only [List.filter_cons, List.length_map]
          by_cases hpc : p.2 = c
          · simp [hpc]
          · simp [hpc]
        simp_rw [hstep, Finset.sum_add_distrib]
        rw [Finset.sum_ite_eq, if_pos (Finset.mem_range.2 (hp p List.mem_cons_self))]
    exact hgen cl hspec.2.2
  have hblks_len : (allBlocks C a R B h).length =
      ∑ k ∈ Finset.range numCls, ∑ c ∈ Finset.range numBC,
        (((greedyBinColor B (classEdges C a R col k)).filter fun p => p.2 == c).map Prod.fst).length / h := by
    unfold allBlocks
    rw [list_flatMap_length, list_range_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [list_flatMap_length, list_range_sum]
    refine Finset.sum_congr rfl fun c _ => ?_
    exact chunkFull_length hh _
  have hEval_le : #E_val ≤ (allBlocks C a R B h).length * h + numCls * numBC * h := by
    rw [hcls_sum, hblks_len, Finset.sum_mul]
    have hstep : ∀ k ∈ Finset.range numCls, (classEdges C a R col k).length ≤
        (∑ c ∈ Finset.range numBC,
          (((greedyBinColor B (classEdges C a R col k)).filter fun p => p.2 == c).map Prod.fst).length / h) * h +
        numBC * h := by
      intro k _
      rw [hsub_sum k, Finset.sum_mul]
      calc ∑ c ∈ Finset.range numBC,
              (((greedyBinColor B (classEdges C a R col k)).filter fun p => p.2 == c).map Prod.fst).length
          ≤ ∑ c ∈ Finset.range numBC,
              ((((greedyBinColor B (classEdges C a R col k)).filter fun p => p.2 == c).map Prod.fst).length / h * h + h) := by
            refine Finset.sum_le_sum fun c _ => ?_
            have := Nat.lt_mul_div_succ
              (((greedyBinColor B (classEdges C a R col k)).filter fun p => p.2 == c).map Prod.fst).length hh
            nlinarith
        _ = (∑ c ∈ Finset.range numBC,
              (((greedyBinColor B (classEdges C a R col k)).filter fun p => p.2 == c).map Prod.fst).length / h * h) +
            numBC * h := by
            rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, smul_eq_mul]
    calc ∑ k ∈ Finset.range numCls, (classEdges C a R col k).length
        ≤ ∑ k ∈ Finset.range numCls,
            ((∑ c ∈ Finset.range numBC,
              (((greedyBinColor B (classEdges C a R col k)).filter fun p => p.2 == c).map Prod.fst).length / h) * h +
             numBC * h) := Finset.sum_le_sum hstep
      _ = (∑ k ∈ Finset.range numCls,
            (∑ c ∈ Finset.range numBC,
              (((greedyBinColor B (classEdges C a R col k)).filter fun p => p.2 == c).map Prod.fst).length / h) * h) +
          numCls * numBC * h := by
          rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, smul_eq_mul]
          congr 1; ring
  rw [hR2]
  exact Nat.add_le_add_right hEval_le #E_bad

private lemma flatten_getElem_of_fixed_len {α : Type*} {h : ℕ} (ls : List (List α))
    (hlen : ∀ b ∈ ls, b.length = h) (x j : ℕ) (hx : x < ls.length) (hj : j < h) :
    ∃ hlt : x * h + j < ls.flatten.length,
      ls.flatten[x * h + j]'hlt =
        (ls[x]'hx)[j]'(by rw [hlen _ (List.getElem_mem hx)]; exact hj) := by
  induction ls generalizing x with
  | nil => simp at hx
  | cons b bs ih =>
    have hb : b.length = h := hlen b List.mem_cons_self
    have hbs : ∀ b' ∈ bs, b'.length = h := fun b' hb' => hlen b' (List.mem_cons_of_mem _ hb')
    cases x with
    | zero =>
      refine ⟨by simp [List.flatten_cons, hb]; omega, ?_⟩
      simp only [zero_mul, zero_add, List.flatten_cons, List.getElem_cons_zero]
      rw [List.getElem_append_left (by omega)]
    | succ x' =>
      obtain ⟨hlt, hget'⟩ := ih hbs x' (by simpa using hx)
      have hlt' : (x' + 1) * h + j < (b :: bs).flatten.length := by
        simp only [List.flatten_cons, List.length_append, hb]
        have : (x' + 1) * h + j = h + (x' * h + j) := by ring
        omega
      refine ⟨hlt', ?_⟩
      simp only [List.flatten_cons, List.getElem_cons_succ]
      rw [List.getElem_append_right (by rw [hb]; nlinarith)]
      have hidx : (x' + 1) * h + j - b.length = x' * h + j := by rw [hb]; ring_nf; omega
      simpa [hidx] using hget'

/-- This result holds under the hypotheses of `Graded.BankDet.bankOfBlocks_isBank_and_binInj`. General structural theorem for `bankOfBlocks`: whenever `allBlocks C a R B h` produces at
least `M` blocks, `bankOfBlocks` is a valid `Bank.IsBank` with bin-distinct endpoints modulo `B`. -/
theorem bankOfBlocks_isBank_and_binInj {C a R B M h : ℕ} (hR0 : 0 < R) (hh : 0 < h)
    (hC : 0 < C) (hR : R ≤ C ^ a) (hB : 0 < B) (hM : M ≤ (allBlocks C a R B h).length) :
    Bank.IsBank (bankOfBlocks C a R B M h hR0) ∧
    (∀ x : Fin M, Function.Injective fun j => ((bankOfBlocks C a R B M h hR0 x j).1 : ℕ) % B) ∧
    (∀ x : Fin M, Function.Injective fun j => ((bankOfBlocks C a R B M h hR0 x j).2 : ℕ) % B) := by
  set blks := allBlocks C a R B h with hblks_def
  obtain ⟨hblk_len, hblk_edge, hblk_cls, hflat_nd⟩ := allBlocks_block_props hC hR hB hh
  have hget : ∀ (x : Fin M) (j : Fin h),
      bankOfBlocks C a R B M h hR0 x j =
        (blks[x.1]'(lt_of_lt_of_le x.2 hM))[j.1]'(by
          rw [hblk_len _ (List.getElem_mem _)]; exact j.2) := by
    intro x j
    have hx : x.1 < (allBlocks C a R B h).length := lt_of_lt_of_le x.2 hM
    have hj : j.1 < ((allBlocks C a R B h)[x.1]'hx).length := by
      rw [hblk_len _ (List.getElem_mem hx)]; exact j.2
    unfold bankOfBlocks
    simp only [List.getElem?_eq_getElem hx, List.getElem?_eq_getElem hj]
    rfl
  have hpair_inj : ∀ (x₁ x₂ : Fin M) (j₁ j₂ : Fin h),
      bankOfBlocks C a R B M h hR0 x₁ j₁ = bankOfBlocks C a R B M h hR0 x₂ j₂ →
      x₁ = x₂ ∧ j₁ = j₂ := by
    intro x₁ x₂ j₁ j₂ heq
    obtain ⟨h1lt, h1eq⟩ := flatten_getElem_of_fixed_len blks hblk_len x₁.1 j₁.1
      (lt_of_lt_of_le x₁.2 hM) j₁.2
    obtain ⟨h2lt, h2eq⟩ := flatten_getElem_of_fixed_len blks hblk_len x₂.1 j₂.1
      (lt_of_lt_of_le x₂.2 hM) j₂.2
    rw [hget x₁ j₁, hget x₂ j₂, ← h1eq, ← h2eq] at heq
    rw [List.nodup_iff_injective_getElem] at hflat_nd
    have hidx_eq : x₁.1 * h + j₁.1 = x₂.1 * h + j₂.1 :=
      congrArg Fin.val (@hflat_nd ⟨x₁.1 * h + j₁.1, h1lt⟩ ⟨x₂.1 * h + j₂.1, h2lt⟩ heq)
    have hx_eq : x₁.1 = x₂.1 := by
      have hd1 : (x₁.1 * h + j₁.1) / h = x₁.1 := by
        rw [Nat.add_comm, Nat.add_mul_div_right _ _ hh, Nat.div_eq_of_lt j₁.2, zero_add]
      have hd2 : (x₂.1 * h + j₂.1) / h = x₂.1 := by
        rw [Nat.add_comm, Nat.add_mul_div_right _ _ hh, Nat.div_eq_of_lt j₂.2, zero_add]
      rw [← hd1, hidx_eq, hd2]
    exact ⟨Fin.ext hx_eq, Fin.ext (by rw [hx_eq] at hidx_eq; omega)⟩
  have hbin : ∀ (x : Fin M) (j₁ j₂ : Fin h), j₁ ≠ j₂ →
      ((bankOfBlocks C a R B M h hR0 x j₁).1 : ℕ) % B ≠
        ((bankOfBlocks C a R B M h hR0 x j₂).1 : ℕ) % B ∧
      ((bankOfBlocks C a R B M h hR0 x j₁).2 : ℕ) % B ≠
        ((bankOfBlocks C a R B M h hR0 x j₂).2 : ℕ) % B := by
    intro x j₁ j₂ hne
    have hx : x.1 < blks.length := lt_of_lt_of_le x.2 hM
    obtain ⟨cls, c, hcls⟩ := hblk_cls (blks[x.1]'hx) (List.getElem_mem hx)
    have h1 := hcls (bankOfBlocks C a R B M h hR0 x j₁) (by rw [hget]; exact List.getElem_mem _)
    have h2 := hcls (bankOfBlocks C a R B M h hR0 x j₂) (by rw [hget]; exact List.getElem_mem _)
    have hspec := greedyBinColor_spec B hB (classEdges C a R (greedyColorLeft C a R) cls)
      (nodup_classEdges C a R _ cls) (fun e₁ he₁ e₂ he₂ hene =>
        let hm := classEdges_matching hC hR cls he₁ he₂ hene; ⟨hm.1, hm.2.1⟩)
    have hene : bankOfBlocks C a R B M h hR0 x j₁ ≠ bankOfBlocks C a R B M h hR0 x j₂ :=
      fun h => hne (hpair_inj x x j₁ j₂ h).2
    have hnc := hspec.2.1 _ h1.2 _ h2.2 (fun h => hene (congrArg Prod.fst h)) rfl
    simp only [binConflict, decide_eq_false_iff_not, not_or] at hnc
    exact hnc
  refine ⟨⟨?_, ?_, ?_, ?_⟩, ?_, ?_⟩
  · intro x j₁ j₂ heq
    by_contra hne
    exact (hbin x j₁ j₂ hne).1 (congrArg (fun r : Fin R => r.1 % B) heq)
  · intro x j₁ j₂ heq
    by_contra hne
    exact (hbin x j₁ j₂ hne).2 (congrArg (fun r : Fin R => r.1 % B) heq)
  · intro x₁ j₁ x₂ j₂ heq
    exact (hpair_inj x₁ x₂ j₁ j₂ heq).1
  · intro x j₁ j₂ x' j'' hne heq
    have hx : x.1 < blks.length := lt_of_lt_of_le x.2 hM
    have hx' : x'.1 < blks.length := lt_of_lt_of_le x'.2 hM
    obtain ⟨cls, _, hcls⟩ := hblk_cls (blks[x.1]'hx) (List.getElem_mem hx)
    have h1 := (hcls (bankOfBlocks C a R B M h hR0 x j₁) (by rw [hget]; exact List.getElem_mem _)).1
    have h2 := (hcls (bankOfBlocks C a R B M h hR0 x j₂) (by rw [hget]; exact List.getElem_mem _)).1
    have hene : bankOfBlocks C a R B M h hR0 x j₁ ≠ bankOfBlocks C a R B M h hR0 x j₂ :=
      fun h => hne (hpair_inj x x j₁ j₂ h).2
    have hnot_edge := (classEdges_matching hC hR cls h1 h2 hene).2.2
    have his_edge := hblk_edge (blks[x'.1]'hx') (List.getElem_mem hx')
      (bankOfBlocks C a R B M h hR0 x' j'') (by rw [hget]; exact List.getElem_mem _)
    rw [heq] at his_edge
    exact Bool.false_ne_true (hnot_edge.symm.trans his_edge)
  · intro x j₁ j₂ heq
    by_contra hne
    exact (hbin x j₁ j₂ hne).1 heq
  · intro x j₁ j₂ heq
    by_contra hne
    exact (hbin x j₁ j₂ hne).2 heq

/-- This result holds under the hypotheses of `Graded.BankDet.distBank_isBank_and_binInj`. Whenever `allBlocks` produces at least `M` blocks, `distBank` is a valid `Bank.IsBank`
whose left and right endpoints within every matching `x : Fin M` use pairwise distinct bins
modulo `B = 2 ^ chooseK`. -/
theorem distBank_isBank_and_binInj {θ : ℚ} {M h : ℕ} (hh : 0 < h)
    (hC : 0 < baseC θ)
    (hR : chooseR (gammaDen θ) M h ≤ (baseC θ) ^ (chooseA (baseC θ) (chooseR (gammaDen θ) M h)))
    (hM : M ≤ (allBlocks (baseC θ) (chooseA (baseC θ) (chooseR (gammaDen θ) M h))
      (chooseR (gammaDen θ) M h) (2 ^ chooseK (xiNum θ) (xiDen θ) (chooseR (gammaDen θ) M h)) h).length) :
    let k := chooseK (xiNum θ) (xiDen θ) (chooseR (gammaDen θ) M h)
    Bank.IsBank (distBank θ M h) ∧
    (∀ x : Fin M, Function.Injective fun j => ((distBank θ M h x j).1 : ℕ) % 2 ^ k) ∧
    (∀ x : Fin M, Function.Injective fun j => ((distBank θ M h x j).2 : ℕ) % 2 ^ k) := by
  intro k
  rw [distBank_eq]
  exact bankOfBlocks_isBank_and_binInj (chooseR_pos (gammaDen θ) M h) hh hC hR
    (Nat.two_pow_pos k) hM

/-! ### Main Theorem (`distBank_spec`) -/

private lemma distBank_bad_le {C a R : ℕ} {Q γ : ℝ} (hC2 : 2 ≤ C) (hRCa : R ≤ C ^ a)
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

private lemma distBank_chunk_le {C a R k h : ℕ} {Q θ ξ γ : ℝ} (hC2 : 2 ≤ C)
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

/-- **Main distance-graph theorem**: for every rational `0 < θ < 1`, the explicit computable
construction `distBank θ M h` with `R = chooseR (gammaDen θ) M h` and
`k = chooseK (xiNum θ) (xiDen θ) R` produces an `IsBank` of `M` bin-distinct induced matchings
of size `h` with `Q ≤ R ≤ (1 + K Q^{-γ}) Q`, `h ≤ 2^k`, and `(k + 1) 2^k ≤ K R`. -/
theorem distBank_spec (θ : ℚ) (hθ0 : 0 < θ) (hθ1 : θ < 1) :
    ∃ (γ : ℝ) (K : ℕ), 0 < γ ∧ 0 < K ∧
      ∀ M h : ℕ, 0 < M → 0 < h →
        let Q := Real.sqrt ((M : ℝ) * h)
        (K : ℝ) ≤ Q →
        (h : ℝ) ≤ Q ^ (1 - (θ : ℝ)) →
        let C := baseC θ
        let R := chooseR (gammaDen θ) M h
        let a := chooseA C R
        let k := chooseK (xiNum θ) (xiDen θ) R
        Q ≤ (R : ℝ) ∧
        (R : ℝ) ≤ (1 + (K : ℝ) * Q ^ (-γ)) * Q ∧
        h ≤ 2 ^ k ∧
        (k + 1) * 2 ^ k ≤ K * R ∧
        M ≤ (allBlocks C a R (2 ^ k) h).length ∧
        Bank.IsBank (distBank θ M h) ∧
        (∀ x : Fin M, Function.Injective fun j => ((distBank θ M h x j).1 : ℕ) % 2 ^ k) ∧
        (∀ x : Fin M, Function.Injective fun j => ((distBank θ M h x j).2 : ℕ) % 2 ^ k) := by
  refine ⟨gammaR θ, distBankK θ, gammaR_pos θ, distBankK_pos θ, ?_⟩
  intro M h hM hh Q hKQ hhQ C R a k
  have hK4 : 4 ≤ distBankK θ := four_le_distBankK θ
  have hK8 : 8 + 4 * xiDen θ / xiNum θ ≤ distBankK θ := eight_le_distBankK θ
  have hK12 : (12 * C ^ 2) ^ (gammaDen θ) ≤ distBankK θ := twelve_pow_le_distBankK θ
  have hQ4 : (4 : ℝ) ≤ Q := le_trans (by exact_mod_cast hK4) hKQ
  have hQpos : 0 < Q := by linarith
  have hQ1 : 1 ≤ Q := by linarith
  have hC2 : 2 ≤ C := two_le_baseC θ
  have hCpos : 0 < C := lt_of_lt_of_le (by norm_num) hC2
  have hCr : (2 : ℝ) ≤ C := by exact_mod_cast hC2
  have hqγ4 : 4 ≤ gammaDen θ := four_le_gammaDen θ
  have hqγpos : 0 < gammaDen θ := lt_of_lt_of_le (by norm_num) hqγ4
  set γ := gammaR θ with hγ_def
  set ξ := xiR θ with hξ_def
  have hξpos : 0 < ξ := xiR_pos hθ0
  have hξq : ξ < 1 / 4 := xiR_lt_quarter hθ0 hθ1
  have h4ξ : (θ : ℝ) = 4 * ξ := by rw [hξ_def, xiR_eq hθ0]; ring
  obtain ⟨hRlo, hRhi⟩ := chooseR_bounds hqγ4 hQ4
  change (1 + Q ^ (-γ)) * Q ≤ (R : ℝ) at hRlo
  change (R : ℝ) ≤ (1 + 3 * Q ^ (-γ)) * Q at hRhi
  have hQR : Q ≤ (R : ℝ) := by
    have : 0 ≤ Q ^ (-γ) * Q := by positivity
    linarith
  have hR2 : 2 ≤ R := by
    have : (2 : ℝ) ≤ R := by linarith
    exact_mod_cast this
  have hQ12 : (12 : ℝ) * (C : ℝ) ^ 2 ≤ Q ^ γ := by
    have h1 : ((12 : ℝ) * (C : ℝ) ^ 2) ^ (gammaDen θ) ≤ Q ^ (1 : ℕ) := by
      rw [pow_one]
      have : (((12 * C ^ 2) ^ (gammaDen θ) : ℕ) : ℝ) ≤ Q :=
        le_trans (by exact_mod_cast hK12) hKQ
      simpa using this
    have h2 := rpow_div_le_of_pow_le (a := (12 : ℝ) * (C : ℝ) ^ 2) (b := Q)
      (by positivity) hQpos.le hqγpos (p := 1) h1
    simpa [γ, gammaR] using h2
  have h12_neg : (12 : ℝ) * (C : ℝ) ^ 2 * Q ^ (-γ) ≤ 1 := by
    have hmul : Q ^ γ * Q ^ (-γ) = 1 := by
      rw [← Real.rpow_add hQpos, add_neg_cancel, Real.rpow_zero]
    calc (12 : ℝ) * (C : ℝ) ^ 2 * Q ^ (-γ) ≤ Q ^ γ * Q ^ (-γ) :=
          mul_le_mul_of_nonneg_right hQ12 (by positivity)
      _ = 1 := hmul
  have hR_le_2Q : (R : ℝ) ≤ 2 * Q := by
    have h3 : (3 : ℝ) * Q ^ (-γ) ≤ 1 := by
      have h3le : (3 : ℝ) ≤ 12 * (C : ℝ) ^ 2 := by nlinarith
      nlinarith [Real.rpow_nonneg hQpos.le (-γ)]
    calc (R : ℝ) ≤ (1 + 3 * Q ^ (-γ)) * Q := hRhi
      _ ≤ (1 + 1) * Q := by gcongr
      _ = 2 * Q := by ring
  have hR_le_KQ : (R : ℝ) ≤ (1 + (distBankK θ : ℝ) * Q ^ (-γ)) * Q := by
    have h3K : (3 : ℝ) ≤ distBankK θ := by exact_mod_cast le_trans (by norm_num) hK4
    calc (R : ℝ) ≤ (1 + 3 * Q ^ (-γ)) * Q := hRhi
      _ ≤ (1 + (distBankK θ : ℝ) * Q ^ (-γ)) * Q := by gcongr
  obtain ⟨_, hRCa, hCaCR⟩ := chooseA_bounds hC2 hR2
  have hpξ : 0 < xiNum θ := xiNum_pos hθ0
  have hpqξ : xiNum θ < xiDen θ := by
    have := xiNum_lt_den hθ0 hθ1
    unfold xiDen; omega
  obtain ⟨hk_lo, _⟩ := chooseK_bounds hpξ hpqξ hR2
  change (R : ℝ) ^ (1 - ξ) ≤ (2 ^ k : ℝ) at hk_lo
  have hh_le_2k : h ≤ 2 ^ k := by
    have hreal : (h : ℝ) ≤ (2 ^ k : ℝ) := by
      calc (h : ℝ) ≤ Q ^ (1 - (θ : ℝ)) := hhQ
        _ ≤ (R : ℝ) ^ (1 - (θ : ℝ)) :=
            Real.rpow_le_rpow hQpos.le hQR (by linarith)
        _ ≤ (R : ℝ) ^ (1 - ξ) :=
            Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
        _ ≤ (2 ^ k : ℝ) := hk_lo
    exact_mod_cast hreal
  have hk_cost : (k + 1) * 2 ^ k ≤ distBankK θ * R :=
    le_trans (chooseK_cost_le hpξ hpqξ hR2) (Nat.mul_le_mul_right R hK8)
  have hR2_sub : 2 * Q ^ (2 - γ) ≤ (R : ℝ) ^ 2 - (M : ℝ) * h := by
    have hMh : (M : ℝ) * h = Q ^ 2 := (Real.sq_sqrt (by positivity)).symm
    rw [hMh]
    have hQpow : Q ^ (-γ) * Q = Q ^ (1 - γ) := by
      calc Q ^ (-γ) * Q = Q ^ (-γ) * Q ^ (1 : ℝ) := by rw [Real.rpow_one]
        _ = Q ^ (-γ + 1) := (Real.rpow_add hQpos (-γ) 1).symm
        _ = Q ^ (1 - γ) := by congr 1; ring
    have hdiff : Q ^ (1 - γ) ≤ (R : ℝ) - Q := by
      have : (1 + Q ^ (-γ)) * Q = Q + Q ^ (1 - γ) := by rw [add_mul, one_mul, hQpow]
      linarith
    have hsum : 2 * Q ≤ (R : ℝ) + Q := by linarith
    have hQ2g : 2 * Q ^ (2 - γ) = Q ^ (1 - γ) * (2 * Q) := by
      have : Q ^ (1 - γ) * Q = Q ^ (2 - γ) := by
        calc Q ^ (1 - γ) * Q = Q ^ (1 - γ) * Q ^ (1 : ℝ) := by rw [Real.rpow_one]
          _ = Q ^ ((1 - γ) + 1) := (Real.rpow_add hQpos (1 - γ) 1).symm
          _ = Q ^ (2 - γ) := by congr 1; ring
      linarith
    rw [hQ2g]
    have hfact : (R : ℝ) ^ 2 - Q ^ 2 = ((R : ℝ) - Q) * ((R : ℝ) + Q) := by ring
    rw [hfact]
    exact mul_le_mul hdiff hsum (by positivity) (by linarith)
  have hbad_le := distBank_bad_le hC2 hRCa hCaCR hQ1 hR_le_2Q (two_mul_gammaR_lt_beta0 θ) h12_neg
  have hchunk_le := distBank_chunk_le hC2 hCaCR hQ1 hQR hR_le_2Q hhQ hξpos hξq h4ξ
    (fortyEight_le_baseC_rpow_xi hθ0) hk_lo (four_mul_gammaR_lt_xiR hθ0) h12_neg
  have hM_le : M ≤ (allBlocks C a R (2 ^ k) h).length := by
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
  obtain ⟨hisBank, hinjL, hinjR⟩ := distBank_isBank_and_binInj hh hCpos hRCa hM_le
  exact ⟨hQR, hR_le_KQ, hh_le_2k, hk_cost, hM_le, hisBank, hinjL, hinjR⟩

end Graded.BankDet
