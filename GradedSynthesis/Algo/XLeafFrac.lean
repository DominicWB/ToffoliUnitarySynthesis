import GradedSynthesis.Algo.Stage
import GradedSynthesis.Algo.XMat

/-!
# The coins of the leaf rounding, executed (Sections 5.4 and 8)

A real coordinate of a leaf target, measured on the grid, is a dyadic rational `y = z / 2^s`
with `z ∈ ℤ`. The leaf rounding of Section 5.4 rounds it up with probability `frac(y)`, which is
realised exactly by `t = fracT y` fair bits and the threshold `j = fracJ y` (`Algo/Stage.lean`:
`frac(y) = j/2^t` with `t` least, the coin `Rnd.bernR t j`). This file computes the pair
`(fracT y, fracJ y)` from `s` and `z` with counted integer operations.

* `fracT_eq_of`: the pair `(fracT y, fracJ y)` is the reduced form of the fractional part: if
  `frac(y) = j/2^t` with `j < 2^t` and `j` odd (or `t = 0`), then `fracT y = t` and
  `fracJ y = j`.
* `stripC t r`: the reduced form of `r / 2^t` (`r < 2^t`), by stripping the trailing zero bits
  of `r`, one parity test and one halving per stripped bit (`stripC_spec`, `stripC_cost_le`).
* **`fracC s z`**: the integer part of `z / 2^s` is removed by the Euclidean division by `2^s`
  (`r = z − ⌊z/2^s⌋ 2^s ∈ [0, 2^s)`: a division, a shift and a difference), then the trailing
  zero bits of `r` are stripped. **`fracC_val`**: its value is `(fracT (z/2^s), fracJ (z/2^s))`
  for all `s` and all integers `z`, negative ones included; `fracC_le`: `t ≤ s` and `j < 2^t`;
  **`fracC_cost_le`**: for `|z| < 2^w` it costs at most `(2s + 3) cB(w + s + 2)`.
-/

namespace Graded

namespace Algo

namespace X

open Exec

/-! ### The reduced form of the fractional part -/

/-- **The reduced form of the fractional part determines `fracT` and `fracJ`**: if
`frac(y) = j/2^t` with `j < 2^t` and `j` odd (or `t = 0`), then `fracT y = t` and `fracJ y = j`. -/
lemma fracT_eq_of {y : ℝ} {t j : ℕ} (hj : j < 2 ^ t) (he : Int.fract y = j / 2 ^ t)
    (hodd : t = 0 ∨ j % 2 = 1) : fracT y = t ∧ fracJ y = j := by
  classical
  have hex : ∃ t : ℕ, ∃ j : ℕ, j < 2 ^ t ∧ Int.fract y = j / 2 ^ t := ⟨t, j, hj, he⟩
  have hT : fracT y = Nat.find hex := by unfold fracT; rw [dif_pos hex]
  have hfind : Nat.find hex = t := by
    rw [Nat.find_eq_iff]
    refine ⟨⟨j, hj, he⟩, fun n hn hn' => ?_⟩
    obtain ⟨j', -, he'⟩ := hn'
    rcases hodd with h0 | hodd
    · omega
    · have h1 : (j : ℝ) / 2 ^ t = j' / 2 ^ n := he.symm.trans he'
      have h2 : (j : ℝ) * 2 ^ n = j' * 2 ^ t := by
        rwa [div_eq_div_iff (by positivity) (by positivity)] at h1
      have h3 : j * 2 ^ n = j' * 2 ^ t := by exact_mod_cast h2
      have h4 : j = j' * 2 ^ (t - n) := by
        have e : 2 ^ t = 2 ^ (t - n) * 2 ^ n := by rw [← pow_add]; congr 1; omega
        rw [e, ← mul_assoc] at h3
        exact Nat.eq_of_mul_eq_mul_right (by positivity) h3
      have h5 : j % 2 = 0 := by
        obtain ⟨u, hu⟩ : ∃ u, t - n = u + 1 := ⟨t - n - 1, by omega⟩
        rw [h4, hu, pow_succ, ← mul_assoc, Nat.mul_mod_left]
      omega
  refine ⟨hT.trans hfind, ?_⟩
  unfold fracJ
  rw [hT, hfind, he, div_mul_cancel₀ _ (by positivity), Nat.floor_natCast]

/-! ### Stripping the trailing zero bits -/

/-- **Counted stripping of the trailing zero bits** of `r` in `r / 2^t`: one parity test per
step and one halving per stripped bit. The result `(t', j')` satisfies `r/2^t = j'/2^{t'}` with
`j'` odd or `t' = 0` (`stripC_spec`). -/
def stripC : ℕ → ℕ → Cnt (ℕ × ℕ)
  | 0, r => pure (0, r)
  | t + 1, r => do
    let odd ← Gen.testBitC r 0
    if odd then pure (t + 1, r) else do
      let r' ← Gen.divC r 2
      stripC t r'

lemma stripC_val_odd (t r : ℕ) (h : r % 2 = 1) : (stripC (t + 1) r).val = (t + 1, r) := by
  simp [stripC, Nat.testBit_zero, h]

lemma stripC_val_even (t r : ℕ) (h : ¬r % 2 = 1) :
    (stripC (t + 1) r).val = (stripC t (r / 2)).val := by
  simp [stripC, Nat.testBit_zero, h]

lemma stripC_cost_odd (t r : ℕ) (h : r % 2 = 1) : (stripC (t + 1) r).cost = cN r 0 := by
  simp [stripC, Nat.testBit_zero, h]

lemma stripC_cost_even (t r : ℕ) (h : ¬r % 2 = 1) :
    (stripC (t + 1) r).cost = cN r 0 + (cN r 2 + (stripC t (r / 2)).cost) := by
  simp [stripC, Nat.testBit_zero, h]

/-- **The output of `stripC` is the reduced form of `r / 2^t`.** -/
lemma stripC_spec : ∀ (t r : ℕ), r < 2 ^ t →
    (r : ℝ) / 2 ^ t = ((stripC t r).val.2 : ℝ) / 2 ^ (stripC t r).val.1 ∧
      (stripC t r).val.2 < 2 ^ (stripC t r).val.1 ∧
      ((stripC t r).val.1 = 0 ∨ (stripC t r).val.2 % 2 = 1)
  | 0, r, hr => ⟨rfl, hr, Or.inl rfl⟩
  | t + 1, r, hr => by
    by_cases hb : r % 2 = 1
    · rw [stripC_val_odd t r hb]
      exact ⟨rfl, hr, Or.inr hb⟩
    · rw [stripC_val_even t r hb]
      have hr' : r / 2 < 2 ^ t := by rw [pow_succ] at hr; omega
      obtain ⟨e1, e2, e3⟩ := stripC_spec t (r / 2) hr'
      refine ⟨?_, e2, e3⟩
      rw [← e1]
      have h2 : (r : ℝ) = 2 * ((r / 2 : ℕ) : ℝ) := by exact_mod_cast (by omega : r = 2 * (r / 2))
      rw [h2, pow_succ]
      field_simp

/-- **The cost of stripping**: at most two operations per step, on numbers below `2^Z`. -/
lemma stripC_cost_le {Z : ℕ} (hZ : 2 < 2 ^ Z) : ∀ (t r : ℕ), r < 2 ^ Z →
    (stripC t r).cost ≤ t * (2 * cB Z)
  | 0, _, _ => by simp [stripC]
  | t + 1, r, hr => by
    have h1 : cN r 0 ≤ cB Z := cN_le_cB hr (by positivity)
    have h2 : cN r 2 ≤ cB Z := cN_le_cB hr hZ
    rw [Nat.succ_mul]
    by_cases hb : r % 2 = 1
    · rw [stripC_cost_odd t r hb]
      have : 0 ≤ t * (2 * cB Z) := Nat.zero_le _
      omega
    · rw [stripC_cost_even t r hb]
      have ih := stripC_cost_le hZ t (r / 2) (lt_of_le_of_lt (Nat.div_le_self r 2) hr)
      omega

/-! ### The coin parameters of `z / 2^s` -/

/-- **The counted coin parameters of `z / 2^s`**: the Euclidean remainder
`r = z − ⌊z/2^s⌋ 2^s ∈ [0, 2^s)` (a division, a shift and a difference), then the trailing zero
bits of `r` stripped. -/
def fracC (s : ℕ) (z : ℤ) : Cnt (ℕ × ℕ) := do
  let q ← shrZ z s
  let p ← shlZ q s
  let r ← subZ z p
  stripC s r.toNat

lemma fracC_rem (s : ℕ) (z : ℤ) : z - z / 2 ^ s * 2 ^ s = z % 2 ^ s := by
  rw [Int.emod_def]; ring

/-- **The coin parameters**: `fracC s z` is `(fracT (z/2^s), fracJ (z/2^s))`, for all `s` and
all integers `z`. -/
theorem fracC_val (s : ℕ) (z : ℤ) :
    (fracC s z).val = (fracT ((z : ℝ) / 2 ^ s), fracJ ((z : ℝ) / 2 ^ s)) := by
  have hpos : (0 : ℤ) < 2 ^ s := by positivity
  have hr0 : 0 ≤ z % 2 ^ s := Int.emod_nonneg _ hpos.ne'
  have hr1 : z % 2 ^ s < 2 ^ s := Int.emod_lt_of_pos _ hpos
  have hv : (fracC s z).val = (stripC s (z % 2 ^ s).toNat).val := by
    simp only [fracC, val_bind, shrZ_val, shlZ_val, subZ_val, fracC_rem]
  have hcast : (((z % 2 ^ s).toNat : ℕ) : ℝ) = ((z % 2 ^ s : ℤ) : ℝ) := by
    rw [← Int.cast_natCast, Int.toNat_of_nonneg hr0]
  have hrn : (z % 2 ^ s).toNat < 2 ^ s := by
    have : (((z % 2 ^ s).toNat : ℕ) : ℤ) < ((2 ^ s : ℕ) : ℤ) := by
      rw [Int.toNat_of_nonneg hr0]; push_cast; exact hr1
    exact_mod_cast this
  obtain ⟨e1, e2, e3⟩ := stripC_spec s _ hrn
  have hfr : Int.fract ((z : ℝ) / 2 ^ s) = (((z % 2 ^ s).toNat : ℕ) : ℝ) / 2 ^ s := by
    have h := Int.fract_div_intCast_eq_div_intCast_mod (k := ℝ) (m := z) (n := 2 ^ s)
    push_cast at h
    rw [h, hcast]
  obtain ⟨hT, hJ⟩ := fracT_eq_of e2 (hfr.trans e1) e3
  rw [hv, hT, hJ]

/-- **Width of the coin parameters**: at most `s` fair bits, and a threshold `j < 2^t`. -/
lemma fracC_le (s : ℕ) (z : ℤ) :
    (fracC s z).val.1 ≤ s ∧ (fracC s z).val.2 < 2 ^ (fracC s z).val.1 := by
  rw [fracC_val]
  have h : IsDy s ((z : ℝ) / 2 ^ s) := ⟨z, div_mul_cancel₀ _ (by positivity)⟩
  obtain ⟨h1, h2, -⟩ := fracT_spec h
  exact ⟨h1, h2⟩

/-- **The cost of the coin parameters**: for `|z| < 2^w` at most `(2s + 3) cB(w + s + 2)`. -/
theorem fracC_cost_le {w : ℕ} (s : ℕ) {z : ℤ} (hz : |z| < 2 ^ w) :
    (fracC s z).cost ≤ (2 * s + 3) * cB (w + s + 2) := by
  set Z := w + s + 2 with hZdef
  have hpos : (0 : ℤ) < 2 ^ s := by positivity
  have hzZ : |z| < 2 ^ Z := abs_lt_mono hz (by omega)
  have hq : |z / 2 ^ s| < 2 ^ Z := lt_of_le_of_lt (Int.abs_ediv_le_abs _ _) hzZ
  have hr0 : 0 ≤ z % 2 ^ s := Int.emod_nonneg _ hpos.ne'
  have hr1 : z % 2 ^ s < 2 ^ s := Int.emod_lt_of_pos _ hpos
  have hp : |z / 2 ^ s * 2 ^ s| < 2 ^ Z := by
    have e : z / 2 ^ s * 2 ^ s = z - z % 2 ^ s := by rw [Int.emod_def]; ring
    have hw : (2 : ℤ) ^ w * 2 ≤ 2 ^ Z := by
      rw [← pow_succ]; exact two_pow_le_two_pow (by omega)
    have hs : (2 : ℤ) ^ s * 2 ≤ 2 ^ Z := by
      rw [← pow_succ]; exact two_pow_le_two_pow (by omega)
    rw [e]
    rw [abs_lt] at hz ⊢
    constructor <;> linarith [hz.1, hz.2]
  have hrZ : (z - z / 2 ^ s * 2 ^ s).toNat < 2 ^ Z := by
    rw [fracC_rem]
    have : (((z % 2 ^ s).toNat : ℕ) : ℤ) < ((2 ^ Z : ℕ) : ℤ) := by
      rw [Int.toNat_of_nonneg hr0]
      push_cast
      exact lt_of_lt_of_le hr1 (two_pow_le_two_pow (by omega))
    exact_mod_cast this
  have h2Z : 2 < 2 ^ Z := by
    calc 2 < 2 ^ 2 := by norm_num
      _ ≤ 2 ^ Z := Nat.pow_le_pow_right (by norm_num) (by omega)
  have c1 := cZs_le hzZ (show s < Z by omega)
  have c2 := cZs_le hq (show s < Z by omega)
  have c3 := cZ_le hzZ hp
  have c4 := stripC_cost_le h2Z s _ hrZ
  simp only [fracC, cost_bind, shrZ_cost, shlZ_cost, subZ_cost, shrZ_val, shlZ_val, subZ_val]
  calc _ ≤ cB Z + (cB Z + (cB Z + s * (2 * cB Z))) := by omega
    _ = (2 * s + 3) * cB Z := by ring

end X

end Algo

end Graded
