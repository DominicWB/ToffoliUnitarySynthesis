import GradedSynthesis.Sec5.Tree

/-!
# The lazily sampled leaf rounding (the compiler, "One trial")

At a leaf the compiler rounds a real coordinate `x` of the target to the grid `g`: it draws the
binary digits of a uniform `u ∈ [0, 1)` one at a time until `⌊x/g + u⌋` is determined. With
`φ = frac(x/g)` and the threshold `t = 1 − φ ∈ (0, 1]`, the coordinate is rounded up exactly when
`u ≥ t`. After `m` digits the compiler knows `u ∈ [k/2^m, (k+1)/2^m)` (`k` uniform on
`{0, …, 2^m − 1}`, `unifLaw`), and decides (`lazyOut`): up if `2^m t ≤ k`, down if
`k + 1 ≤ 2^m t`, and otherwise draws another digit. Each decision compares the real element
`2^m t` of `ℤ[ζ, 1/2]` with an integer, exactly (`Exact/Sign.lean`).

* **Soundness** (`lazyOut_sound`): a decision agrees with the exact rounding `[u ≥ t]` for every
  continuation of the digits; decisions persist when more digits are drawn (`lazyOut_succ`).
* **The law** (`lazy_law`): after `m` digits the probability of "up" is at most `φ`, the
  probability of "undetermined" at most `2^{−m}`, and the two together at least `φ`; so the
  probability of "up" tends to `φ` (`lazy_tendsto`): the lazy rounding has exactly the law
  `bern φ` of the leaf rounding of the sampler (`leafLaw`).
* **Digits** (`lazy_digits`): the number of digits drawn, capped at any `M`, has expectation at
  most `2` (the undetermined prefix at level `m` is unique, and the prefixes of a uniform `k` are
  uniform, `P_prefix`).

This module belongs to the construction with a cubic amplification step, described in
docs/CUBIC_CONSTRUCTION.md.
-/

open Finset Filter Topology

namespace Graded.Exact

/-! ### The uniform law of `m` fair digits -/

/-- The uniform law on `{0, …, 2^m − 1}`: the first `m` fair binary digits. -/
noncomputable def unifLaw (m : ℕ) : FinLaw (Fin (2 ^ m)) where
  w _ := 1 / 2 ^ m
  nonneg _ := by positivity
  sum_one := by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    push_cast
    field_simp

lemma unifLaw_P (m : ℕ) (p : ℕ → Prop) [DecidablePred p] :
    (unifLaw m).P {k | p k} = (∑ k ∈ range (2 ^ m), if p k then (1 : ℝ) else 0) / 2 ^ m := by
  classical
  rw [FinLaw.P_eq_sum]
  simp only [Set.mem_setOf_eq, unifLaw]
  rw [Fin.sum_univ_eq_sum_range (fun k => if p k then 1 / (2 : ℝ) ^ m else 0) (2 ^ m),
    Finset.sum_div]
  refine sum_congr rfl fun k _ => ?_
  split_ifs <;> simp

/-- Counting the indices `k < N` with `a ≤ k`. -/
lemma sum_ind_ge (a : ℕ) : ∀ N : ℕ, (∑ k ∈ range N, if a ≤ k then (1 : ℝ) else 0) = (N - a : ℕ)
  | 0 => by simp
  | N + 1 => by
    rw [sum_range_succ, sum_ind_ge a N]
    by_cases h : a ≤ N
    · rw [if_pos h, show N + 1 - a = (N - a) + 1 by omega]; push_cast; ring
    · rw [if_neg h, show N + 1 - a = 0 by omega, show N - a = 0 by omega]; simp

/-- Counting the indices `k < N` with `k < b`. -/
lemma sum_ind_lt (b : ℕ) : ∀ N : ℕ, (∑ k ∈ range N, if k < b then (1 : ℝ) else 0) = (min b N : ℕ)
  | 0 => by simp
  | N + 1 => by
    rw [sum_range_succ, sum_ind_lt b N]
    by_cases h : N < b
    · rw [if_pos h, show min b (N + 1) = min b N + 1 by omega]; push_cast; ring
    · rw [if_neg h, show min b (N + 1) = min b N by omega]; simp

/-! ### The lazy decision -/

/-- **The decision after `m` digits** at the threshold `t`: up (`some true`) when `2^m t ≤ k`,
down (`some false`) when `k + 1 ≤ 2^m t`, undetermined (`none`) otherwise. -/
noncomputable def lazyOut (t : ℝ) (m k : ℕ) : Option Bool := by
  classical
  exact if (2 : ℝ) ^ m * t ≤ k then some true
    else if (k : ℝ) + 1 ≤ 2 ^ m * t then some false else none

lemma lazyOut_true_iff (t : ℝ) (m k : ℕ) : lazyOut t m k = some true ↔ (2 : ℝ) ^ m * t ≤ k := by
  unfold lazyOut
  split_ifs with h1 h2 <;> simp_all

lemma lazyOut_false_iff (t : ℝ) (m k : ℕ) :
    lazyOut t m k = some false ↔ ¬ (2 : ℝ) ^ m * t ≤ k ∧ (k : ℝ) + 1 ≤ 2 ^ m * t := by
  unfold lazyOut
  split_ifs with h1 h2 <;> simp_all

lemma lazyOut_none_iff (t : ℝ) (m k : ℕ) :
    lazyOut t m k = none ↔ (k : ℝ) < 2 ^ m * t ∧ 2 ^ m * t < k + 1 := by
  unfold lazyOut
  split_ifs with h1 h2
  · simp only [false_iff, not_and, not_lt]; intro h; linarith
  · simp only [false_iff, not_and, not_lt]; intro _; exact h2
  · simp only [true_iff]; rw [not_le] at h1 h2; exact ⟨h1, h2⟩

/-- **Soundness**: a decision agrees with the exact rounding `[u ≥ t]` for every `u` in the
interval of the drawn digits. -/
theorem lazyOut_sound {t : ℝ} {m k : ℕ} {b : Bool} (h : lazyOut t m k = some b) {u : ℝ}
    (hu1 : (k : ℝ) ≤ 2 ^ m * u) (hu2 : 2 ^ m * u < k + 1) : (t ≤ u ↔ b = true) := by
  have h2m : (0 : ℝ) < 2 ^ m := by positivity
  cases b
  · obtain ⟨-, h2⟩ := (lazyOut_false_iff t m k).1 h
    simp only [Bool.false_eq_true, iff_false, not_le]
    nlinarith
  · have h1 := (lazyOut_true_iff t m k).1 h
    simp only [iff_true]
    nlinarith

/-- **Decisions persist** when another digit is drawn. -/
theorem lazyOut_succ {t : ℝ} {m k : ℕ} {b : Bool} (h : lazyOut t m k = some b) {d : ℕ}
    (hd : d < 2) : lazyOut t (m + 1) (2 * k + d) = some b := by
  have hd' : (d : ℝ) ≤ 1 := by exact_mod_cast (show d ≤ 1 by omega)
  have hd0 : (0 : ℝ) ≤ d := Nat.cast_nonneg d
  cases b
  · obtain ⟨-, h2⟩ := (lazyOut_false_iff t m k).1 h
    rw [lazyOut_false_iff]
    push_cast
    rw [pow_succ]
    constructor
    · rw [not_le]; nlinarith
    · nlinarith
  · have h1 := (lazyOut_true_iff t m k).1 h
    rw [lazyOut_true_iff]
    push_cast
    rw [pow_succ]
    nlinarith

/-! ### The law -/

/-- **The law of the lazy rounding after `m` digits** (`0 < t ≤ 1`, `t = 1 − φ`): "up" has
probability at most `φ = 1 − t`, "undetermined" at most `2^{−m}`, and the two together at least
`φ`. -/
theorem lazy_law {t : ℝ} (ht0 : 0 < t) (ht1 : t ≤ 1) (m : ℕ) :
    (unifLaw m).P {k | lazyOut t m k = some true} ≤ 1 - t ∧
    (unifLaw m).P {k | lazyOut t m k = none} ≤ 1 / 2 ^ m ∧
    1 - t ≤ (unifLaw m).P {k | lazyOut t m k = some true} +
      (unifLaw m).P {k | lazyOut t m k = none} := by
  classical
  have h2m : (0 : ℝ) < 2 ^ m := by positivity
  set T := (2 : ℝ) ^ m * t with hT
  have hT0 : 0 ≤ T := by positivity
  have hT1 : T ≤ 2 ^ m := by rw [hT]; nlinarith
  set a := ⌈T⌉₊
  set b := ⌊T⌋₊
  have ha1 : T ≤ a := Nat.le_ceil T
  have ha2 : (a : ℝ) < T + 1 := Nat.ceil_lt_add_one hT0
  have hb1 : (b : ℝ) ≤ T := Nat.floor_le hT0
  have hb2 : T < b + 1 := Nat.lt_floor_add_one T
  have haN : a ≤ 2 ^ m := by
    have : (a : ℝ) ≤ (2 ^ m : ℕ) := by
      push_cast; exact (Nat.ceil_le).2 (by exact_mod_cast hT1) |> fun h => by exact_mod_cast h
    exact_mod_cast this
  have hbN : b ≤ 2 ^ m := by
    have : (b : ℝ) ≤ (2 ^ m : ℕ) := by push_cast; linarith
    exact_mod_cast this
  -- the three events in terms of `a` and `b`
  have eU : ∀ k : ℕ, lazyOut t m k = some true ↔ a ≤ k := by
    intro k; rw [lazyOut_true_iff, ← hT, Nat.ceil_le]
  have eN : ∀ k : ℕ, lazyOut t m k = none ↔ (b ≤ k ∧ k < a) := by
    intro k
    rw [lazyOut_none_iff, ← hT]
    constructor
    · rintro ⟨h1, h2⟩
      constructor
      · have : (b : ℝ) < k + 1 := lt_of_le_of_lt hb1 h2
        have : b < k + 1 := by exact_mod_cast this
        omega
      · exact Nat.lt_ceil.2 h1
    · rintro ⟨h1, h2⟩
      constructor
      · exact Nat.lt_ceil.1 h2
      · have : (b : ℝ) + 1 ≤ k + 1 := by exact_mod_cast Nat.succ_le_succ h1
        linarith
  have hPU : (unifLaw m).P {k | lazyOut t m k = some true} = ((2 ^ m - a : ℕ) : ℝ) / 2 ^ m := by
    rw [show {k : Fin (2 ^ m) | lazyOut t m k = some true} = {k : Fin (2 ^ m) | a ≤ (k : ℕ)} from
      Set.ext fun k => eU k, unifLaw_P m (fun k => a ≤ k), sum_ind_ge]
  have hPN : (unifLaw m).P {k | lazyOut t m k = none} = ((a - b : ℕ) : ℝ) / 2 ^ m := by
    rw [show {k : Fin (2 ^ m) | lazyOut t m k = none} =
        {k : Fin (2 ^ m) | b ≤ (k : ℕ) ∧ (k : ℕ) < a} from
      Set.ext fun k => eN k, unifLaw_P m (fun k => b ≤ k ∧ k < a)]
    have e1 : ∀ k : ℕ, (if b ≤ k ∧ k < a then (1 : ℝ) else 0) =
        (if k < a then 1 else 0) - (if k < b then 1 else 0) := by
      intro k
      by_cases h1 : k < b
      · have : k < a := by
          have : (b : ℝ) ≤ a := hb1.trans ha1
          have : b ≤ a := by exact_mod_cast this
          omega
        simp [h1, this, show ¬ b ≤ k by omega]
      · by_cases h2 : k < a
        · simp [h1, h2, show b ≤ k by omega]
        · simp [h1, h2]
    rw [sum_congr rfl fun k _ => e1 k, sum_sub_distrib, sum_ind_lt, sum_ind_lt,
      Nat.min_eq_left haN, Nat.min_eq_left hbN]
    have : b ≤ a := by
      have : (b : ℝ) ≤ a := hb1.trans ha1
      exact_mod_cast this
    rw [Nat.cast_sub this]
  refine ⟨?_, ?_, ?_⟩
  · rw [hPU, Nat.cast_sub haN, div_le_iff₀ h2m]
    push_cast
    nlinarith
  · rw [hPN, div_le_div_iff_of_pos_right h2m]
    have : a ≤ b + 1 := by
      have : (a : ℝ) < b + 1 + 1 := by linarith
      have : a < b + 1 + 1 := by exact_mod_cast this
      omega
    have : a - b ≤ 1 := by omega
    exact_mod_cast this
  · rw [hPU, hPN, ← add_div, le_div_iff₀ h2m]
    have : b ≤ a := by
      have : (b : ℝ) ≤ a := hb1.trans ha1
      exact_mod_cast this
    rw [Nat.cast_sub haN, Nat.cast_sub this]
    push_cast
    nlinarith

/-- **The lazy rounding has the law `bern φ`**: the probability of "up" after `m` digits tends
to `φ = 1 − t`. -/
theorem lazy_tendsto {t : ℝ} (ht0 : 0 < t) (ht1 : t ≤ 1) :
    Tendsto (fun m => (unifLaw m).P {k | lazyOut t m k = some true}) atTop (𝓝 (1 - t)) := by
  have hlim : Tendsto (fun m : ℕ => 1 - t - 1 / (2 : ℝ) ^ m) atTop (𝓝 (1 - t)) := by
    have : Tendsto (fun m : ℕ => 1 / (2 : ℝ) ^ m) atTop (𝓝 0) := by
      simp only [one_div]
      exact tendsto_inv_atTop_zero.comp (tendsto_pow_atTop_atTop_of_one_lt (by norm_num))
    simpa using (tendsto_const_nhds (x := 1 - t)).sub this
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le hlim tendsto_const_nhds (fun m => ?_)
    (fun m => (lazy_law ht0 ht1 m).1)
  obtain ⟨-, h2, h3⟩ := lazy_law ht0 ht1 m
  dsimp only
  linarith

/-- **The rounding of the description**: `⌊y + u⌋ = ⌊y⌋ + [u ≥ 1 − frac y]` for `u ∈ [0, 1)`; the
lazy decisions decide `[u ≥ t]` with `t = 1 − frac (x/g)`. -/
lemma floor_add_unif (y u : ℝ) (hu0 : 0 ≤ u) (hu1 : u < 1) :
    ⌊y + u⌋ = ⌊y⌋ + if 1 - Int.fract y ≤ u then 1 else 0 := by
  have hf0 := Int.fract_nonneg y
  have hf1 := Int.fract_lt_one y
  have hy : (⌊y⌋ : ℝ) + Int.fract y = y := Int.floor_add_fract y
  rw [Int.floor_eq_iff]
  split_ifs with h <;> push_cast <;> constructor <;> linarith

/-- **The lazy leaf rounding has the law of the leaf rounding of the sampler**: for the coordinate
`x` and the grid `g`, the probability of rounding up after `m` digits tends to the weight of `true`
in `bern (frac (x/g))` (`Sec5.leafLaw`). -/
theorem lazy_leaf_law (x g : ℝ) :
    Tendsto (fun m => (unifLaw m).P {k | lazyOut (1 - Int.fract (x / g)) m k = some true}) atTop
      (𝓝 ((bern (Int.fract (x / g))).w true)) := by
  have hf0 := Int.fract_nonneg (x / g)
  have hf1 := Int.fract_lt_one (x / g)
  have hw : (bern (Int.fract (x / g))).w true = 1 - (1 - Int.fract (x / g)) := by
    simp only [bern, if_true]
    rw [min_eq_right hf1.le, max_eq_right hf0]
    ring
  rw [hw]
  exact lazy_tendsto (by linarith) (by linarith)

/-! ### The number of digits -/

/-- Sums over `k < a b` of a function of `k / b`. -/
lemma sum_range_div (g : ℕ → ℝ) (b : ℕ) : ∀ a : ℕ,
    ∑ k ∈ range (a * b), g (k / b) = b * ∑ j ∈ range a, g j
  | 0 => by simp
  | a + 1 => by
    rw [show (a + 1) * b = a * b + b by ring, sum_range_add, sum_range_div g b a, sum_range_succ]
    have : ∀ x ∈ range b, g ((a * b + x) / b) = g a := by
      intro x hx
      rw [mem_range] at hx
      congr 1
      have hb : 0 < b := by omega
      rw [Nat.add_comm, Nat.add_mul_div_right _ _ hb, Nat.div_eq_of_lt hx, zero_add]
    rw [sum_congr rfl this, sum_const, card_range, nsmul_eq_mul]
    ring

/-- **The prefixes of a uniform `k` are uniform**: the first `m` of `M` fair digits. -/
lemma P_prefix {m M : ℕ} (hm : m ≤ M) (p : ℕ → Prop) [DecidablePred p] :
    (unifLaw M).P {k | p ((k : ℕ) / 2 ^ (M - m))} = (unifLaw m).P {j | p j} := by
  rw [unifLaw_P M (fun k => p (k / 2 ^ (M - m))), unifLaw_P m p]
  have e : 2 ^ M = 2 ^ m * 2 ^ (M - m) := by rw [← pow_add, Nat.add_sub_cancel' hm]
  have e' : (2 : ℝ) ^ M = 2 ^ m * 2 ^ (M - m) := by rw [← pow_add, Nat.add_sub_cancel' hm]
  rw [e, sum_range_div (fun j => if p j then (1 : ℝ) else 0) (2 ^ (M - m)) (2 ^ m), e']
  push_cast
  have : (0 : ℝ) < 2 ^ (M - m) := by positivity
  field_simp

/-- The number of digits drawn, capped at `M`: the levels `m < M` at which the first `m` digits of
`k` (out of `M`) leave the rounding undetermined. -/
noncomputable def digits (t : ℝ) (M : ℕ) (k : ℕ) : ℕ := by
  classical
  exact ((range M).filter fun m => lazyOut t m (k / 2 ^ (M - m)) = none).card

/-- **The expected number of digits is at most two** (for any cap `M`). -/
theorem lazy_digits {t : ℝ} (ht0 : 0 < t) (ht1 : t ≤ 1) (M : ℕ) :
    (unifLaw M).E (fun k => (digits t M k : ℝ)) ≤ 2 := by
  classical
  have e1 : (fun k : Fin (2 ^ M) => (digits t M k : ℝ)) =
      fun k : Fin (2 ^ M) => ∑ m ∈ range M,
        if lazyOut t m ((k : ℕ) / 2 ^ (M - m)) = none then (1 : ℝ) else 0 := by
    funext k
    unfold digits
    rw [card_filter]
    push_cast
    rfl
  rw [e1, FinLaw.E_sum]
  have e2 : ∀ m ∈ range M, (unifLaw M).E (fun k : Fin (2 ^ M) =>
      if lazyOut t m ((k : ℕ) / 2 ^ (M - m)) = none then (1 : ℝ) else 0) =
      (unifLaw m).P {j | lazyOut t m j = none} := by
    intro m hm
    have h := P_prefix (M := M) (mem_range.1 hm).le (fun j => lazyOut t m j = none)
    rw [← h, FinLaw.P_eq_E]
    simp only [Set.mem_setOf_eq]
  rw [sum_congr rfl e2]
  calc ∑ m ∈ range M, (unifLaw m).P {j | lazyOut t m j = none}
      ≤ ∑ m ∈ range M, (1 / 2 : ℝ) ^ m :=
        sum_le_sum fun m _ => by rw [one_div_pow]; exact (lazy_law ht0 ht1 m).2.1
    _ ≤ 2 := by
        rw [geom_sum_eq (by norm_num : (1 / 2 : ℝ) ≠ 1)]
        have : (0 : ℝ) ≤ (1 / 2) ^ M := by positivity
        rw [div_le_iff_of_neg (by norm_num)]
        linarith

end Graded.Exact
