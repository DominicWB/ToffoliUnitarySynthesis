import GradedSynthesis.Prob.Accept
import GradedSynthesis.Prob.SamplerCoins

/-!
# Fair-bit draws of a design-walk step (the compiler, "Bit lengths")

The compiler of the construction with a cubic amplification step (docs/CUBIC_CONSTRUCTION.md)
says, in its paragraph "Bit lengths": "A uniformly random walk step chooses an
adjacent pair and a letter from finite lists: drawing enough fair bits to cover the length of a
list and rejecting an out-of-range index takes fewer than two draws in expectation (a singleton
needs none)."

For a list of length `L ≥ 1` one draw is `k = ⌈log₂ L⌉ = Nat.clog 2 L` independent fair bits
(`coinLaw k`), read as the index `bitsIndex b = ∑_{i<k} b_i 2^i`; the draw is accepted iff the
index is `< L` (`walkAcc L`). The draws are independent attempts (`attLaw`), stopped at the first
accepted one (`retryCost`, `firstAcc` of `Prob/Accept.lean`).

* `walkAcc_prob`: a draw is accepted with probability `L / 2^k`.
* `walkDraw_E_draws_eq`, `walkDraw_E_draws_lt_two`: for `L ≥ 1` and every cap `m`, the expected
  number of draws among at most `m` is `(1 − (1 − L/2^k)^m)/(L/2^k)`, and it is `< 2`.
* `walkDraw_hasSum_draws`, `walkDraw_mean_lt_two`: for `L ≥ 1` the draw number of the first
  accepted draw has the mean `2^k / L`, and `2^k / L < 2`.
* `walkDraw_E_bits_eq`, `walkDraw_E_bits_lt`, `walkDraw_E_bits_one`: the expected number of fair
  bits among at most `m` draws is `k` times the expected number of draws; it is `< 2k` for
  `L ≥ 2`, and `0` for a singleton (`L = 1`, `k = 0`). The loop itself makes one draw of zero
  fair bits for a singleton, which is always accepted (expected draws 1 for every cap `m ≥ 1`, by
  `walkDraw_E_draws_eq`); the walk-step selector `walkStep` below makes none.
* `walkAcc_condLaw_w`, `walkAcc_condLaw_index`, `walkDraw_firstAcc_index`: for `L ≥ 1` an
  accepted draw is uniform on the `L` indices, and for `L ≥ 1`, `j < m` and `i < L`, among at
  most `m` draws the first accepted one is the `(j+1)`-th and has index `i` with probability
  `(1 − p)^j p · (1/L)`, `p = L/2^k`, so its index is uniform on `{0, …, L−1}` whatever the
  number of rejected draws.

The walk-step selector `walkStep L m` returns the chosen index (`none` if no draw within the cap
`m` is accepted) and its number of draws, each draw being `k` fair bits. A singleton (`L = 1`)
returns index `0` with no draw ("a singleton needs none"); for `L ≥ 2` it is the loop above.

* `walkStep_one`, `walkStep_E_draws_one`, `walkStep_E_bits_one`: a singleton returns index `0`
  with zero draws and zero fair bits, pointwise and for every cap `m`, hence in expectation.
* `walkStep_eq_loop`: for `L ≥ 2` the selector is the rejection loop, pointwise, for every cap.
* `walkStep_E_draws_eq`, `walkStep_E_draws_lt_two`: for `L ≥ 1` and every cap `m`, the expected
  number of draws is `0` if `L = 1` and `(1 − (1 − p)^m)/p` otherwise, and it is `< 2`.
* `walkStep_E_bits_lt`: for `L ≥ 2` and every cap, fewer than `2k` fair bits in expectation.
* `walkStep_hasSum_draws`, `walkStep_hasSum_bits`, `walkStep_mean_lt_two`: for `L ≥ 1`, without
  a cap, the mean number of draws is `0` if `L = 1` and `2^k/L` otherwise, the mean number of fair
  bits is `0` if `L = 1` and `k 2^k/L` otherwise, and the mean number of draws is `< 2`.
* `walkStep_index_lt`, `walkStep_P_isSome`, `walkStep_index_law`: for every `L`, cap and outcome
  a returned index is `< L`; for `L ≥ 1` and every cap `m`, an index is returned with probability
  `1` if `L = 1` and `1 − (1 − p)^m` otherwise, and each `i < L` is returned with probability
  `1/L` times that, so the step is uniform on the list.

These bounds concern the random bits for a single index. `Exact.bitProfile` charges the
arithmetic of a word proposal separately. The on-demand stage analysis charges access to
the key table via a trie (`Compile/LazyOneRun.lean` and `Compile/LazyKeys.lean`).
-/

open Finset

namespace Graded.Exact

/-- The index read from `k` fair bits `b`, least significant bit first:
`bitsIndex b = ∑_{i<k} b_i 2^i` (the compiler, "Bit lengths": "drawing enough fair
bits to cover the length of a list"; the description fixes no encoding, and any bijective one gives
the same laws). No premise. -/
def bitsIndex {k : ℕ} (b : Fin k → Bool) : ℕ := ∑ i, if b i then 2 ^ (i : ℕ) else 0

/-- The acceptance event of one draw of a design-walk step from a list of length `L`
(the compiler, "Bit lengths"): the `Nat.clog 2 L` fair bits `b` are accepted iff
their index `bitsIndex b` is in range, `bitsIndex b < L`. No premise. -/
def walkAcc (L : ℕ) (b : Fin (Nat.clog 2 L) → Bool) : Prop := bitsIndex b < L

/-- Acceptance of a design-walk draw (the compiler, "Bit lengths") is decidable: it
is the comparison `bitsIndex b < L`. No premise. -/
instance (L : ℕ) : DecidablePred (walkAcc L) := fun b => Nat.decLt (bitsIndex b) L

/-- The bijection of `k` fair bits with `Fin (2^k)`, least significant bit first. -/
private noncomputable def bitsEquiv (k : ℕ) : (Fin k → Bool) ≃ Fin (2 ^ k) :=
  (Equiv.arrowCongr (Equiv.refl _) finTwoEquiv.symm).trans finFunctionFinEquiv

private lemma bitsIndex_eq_bitsEquiv {k : ℕ} (b : Fin k → Bool) :
    bitsIndex b = (bitsEquiv k b : ℕ) := by
  simp only [bitsEquiv, Equiv.trans_apply, Equiv.arrowCongr_apply,
    Function.comp_apply, finFunctionFinEquiv_apply, bitsIndex]
  refine Finset.sum_congr rfl fun i _ => ?_
  cases hb : b i <;> simp [hb, finTwoEquiv]

/-- For `L ≤ 2^k`, exactly `L` strings of `k` bits have an index `< L`. -/
private lemma card_bitsIndex_lt {k L : ℕ} (h : L ≤ 2 ^ k) :
    (univ.filter fun b : Fin k → Bool => bitsIndex b < L).card = L := by
  have hf : (univ.filter fun i : Fin (2 ^ k) => (i : ℕ) < L) = univ.map (Fin.castLEEmb h) := by
    ext i
    simp only [mem_filter, mem_univ, true_and, mem_map, Fin.castLEEmb_apply]
    constructor
    · intro hi; exact ⟨⟨i, hi⟩, rfl⟩
    · rintro ⟨j, rfl⟩; exact j.isLt
  rw [← Fintype.card_subtype,
    Fintype.card_congr ((bitsEquiv k).subtypeEquiv (p := fun b => bitsIndex b < L)
      (q := fun i : Fin (2 ^ k) => (i : ℕ) < L) fun b => by rw [bitsIndex_eq_bitsEquiv]),
    Fintype.card_subtype, hf, card_map, card_univ, Fintype.card_fin]

/-- For `0 < L`, `2^{⌈log₂ L⌉} / L < 2`. -/
private lemma pow_clog_div_lt_two {L : ℕ} (hL : 0 < L) : (2 : ℝ) ^ Nat.clog 2 L / L < 2 := by
  have hL0 : (0 : ℝ) < L := by exact_mod_cast hL
  rw [div_lt_iff₀ hL0]
  rcases Nat.lt_or_ge 1 L with hL2 | hL1
  · have hk := Nat.clog_pos one_lt_two hL2
    have hp := Nat.pow_pred_clog_lt_self one_lt_two hL2
    have e : 2 ^ Nat.clog 2 L = 2 * 2 ^ (Nat.clog 2 L).pred := by
      rw [← pow_succ', Nat.pred_eq_sub_one, Nat.sub_add_cancel hk]
    have : 2 ^ Nat.clog 2 L < 2 * L := by omega
    exact_mod_cast this
  · have : L = 1 := by omega
    subst this
    norm_num

/-- A cost of `c` per attempt is `c` times the number of attempts, pointwise. -/
private lemma retryCost_const {Ω : Type} [Fintype Ω] (c : ℝ) (acc : Ω → Prop)
    [DecidablePred acc] : ∀ (m : ℕ) (x : Att Ω m),
    retryCost (fun _ => c) acc m x = c * retryCost (fun _ => 1) acc m x
  | 0, _ => by simp [retryCost]
  | m + 1, x => by
    simp only [retryCost]
    rw [retryCost_const c acc m x.2]
    split_ifs <;> ring

/-- **The acceptance probability of one walk-step draw** (the compiler,
"Bit lengths"). For every list length `L` (no premise), `k = Nat.clog 2 L` independent fair bits
(`coinLaw k`) give an index `< L` with probability `L / 2^k`. -/
theorem walkAcc_prob (L : ℕ) :
    (coinLaw (Nat.clog 2 L)).P {b | walkAcc L b} = (L : ℝ) / 2 ^ Nat.clog 2 L := by
  classical
  rw [FinLaw.P_eq_sum]
  simp only [coinLaw_w, Set.mem_setOf_eq]
  rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul]
  unfold walkAcc
  rw [card_bitsIndex_lt (Nat.le_pow_clog one_lt_two L)]
  rw [one_div, inv_pow, div_eq_mul_inv]

/-- For `0 < L`, a walk-step draw is accepted with positive probability. -/
private lemma walkAcc_prob_pos {L : ℕ} (hL : 0 < L) :
    0 < (coinLaw (Nat.clog 2 L)).P {b | walkAcc L b} := by
  rw [walkAcc_prob]
  have : (0 : ℝ) < L := by exact_mod_cast hL
  positivity

/-- **The expected number of walk-step draws, for every cap** (the compiler,
"Bit lengths": "rejecting an out-of-range index takes fewer than two draws in expectation").
Premise: the list length is positive, `0 < L`. With `k = Nat.clog 2 L` fair bits per draw and
`p = L / 2^k`, for every cap `m` the expected number of draws among at most `m` independent draws,
stopped earlier at the first accepted one, is `(1 − (1 − p)^m)/p`. -/
theorem walkDraw_E_draws_eq (L : ℕ) (hL : 0 < L) (m : ℕ) :
    (attLaw (coinLaw (Nat.clog 2 L)) m).E (retryCost (fun _ => 1) (walkAcc L) m) =
      (1 - (1 - (L : ℝ) / 2 ^ Nat.clog 2 L) ^ m) / ((L : ℝ) / 2 ^ Nat.clog 2 L) := by
  rw [E_attempts_eq _ _ (walkAcc_prob_pos hL), walkAcc_prob]

/-- **Fewer than two walk-step draws in expectation, for every cap** (the compiler,
"Bit lengths": "drawing enough fair bits to cover the length of a list and rejecting an
out-of-range index takes fewer than two draws in expectation"). Premise: the list length is
positive, `0 < L`. With `Nat.clog 2 L` fair bits per draw, for every cap `m` the expected number of
draws among at most `m` independent draws, stopped earlier at the first accepted one, is `< 2`. -/
theorem walkDraw_E_draws_lt_two (L : ℕ) (hL : 0 < L) (m : ℕ) :
    (attLaw (coinLaw (Nat.clog 2 L)) m).E (retryCost (fun _ => 1) (walkAcc L) m) < 2 := by
  refine (E_attempts_le _ _ (walkAcc_prob_pos hL) m).trans_lt ?_
  rw [walkAcc_prob, one_div_div]
  exact pow_clog_div_lt_two hL

/-- **The mean number of walk-step draws** (the compiler, "Bit lengths"). Premise:
the list length is positive, `0 < L`. With `k = Nat.clog 2 L` fair bits per draw, let `D` be the
draw number of the first accepted draw (`D = j + 1` when `firstAcc` returns the index `j`); the
series `∑_{j ≥ 0} (j + 1) · P(D = j + 1)`, the mean of `D`, has the sum `2^k / L`. -/
theorem walkDraw_hasSum_draws (L : ℕ) (hL : 0 < L) :
    HasSum (fun j : ℕ => ((j : ℝ) + 1) *
      ∑ a, (attLaw (coinLaw (Nat.clog 2 L)) (j + 1)).P
        {x | firstAcc (walkAcc L) (j + 1) x = some (j, a)})
      ((2 : ℝ) ^ Nat.clog 2 L / L) := by
  have h := hasSum_draws _ _ (walkAcc_prob_pos hL)
  rwa [walkAcc_prob, one_div_div] at h

/-- **The mean number of walk-step draws is below two** (the compiler,
"Bit lengths": "fewer than two draws in expectation"). Premise: the list length is positive,
`0 < L`. The mean `2^k / L` of `walkDraw_hasSum_draws`, `k = Nat.clog 2 L`, is `< 2`. -/
theorem walkDraw_mean_lt_two (L : ℕ) (hL : 0 < L) :
    (2 : ℝ) ^ Nat.clog 2 L / L < 2 := by
  exact pow_clog_div_lt_two hL

/-- **The expected number of fair bits of a walk step is `k` times the expected number of draws**
(the compiler, "Bit lengths"). No premise: for every list length `L` and every cap `m`,
charging each draw its `k = Nat.clog 2 L` fair bits, the expected number of fair bits among at most
`m` independent draws, stopped earlier at the first accepted one, is `k` times the expected
number of draws. -/
theorem walkDraw_E_bits_eq (L m : ℕ) :
    (attLaw (coinLaw (Nat.clog 2 L)) m).E
        (retryCost (fun _ => (Nat.clog 2 L : ℝ)) (walkAcc L) m) =
      (Nat.clog 2 L : ℝ) *
        (attLaw (coinLaw (Nat.clog 2 L)) m).E (retryCost (fun _ => 1) (walkAcc L) m) := by
  rw [funext (retryCost_const _ (walkAcc L) m), FinLaw.E_const_mul]

/-- **Fewer than `2k` fair bits per walk step in expectation, for every cap** (the compiler,
"Bit lengths"). Premise: the list has at least two entries, `2 ≤ L`. With
`k = Nat.clog 2 L` fair bits per draw, for every cap `m` the expected number of fair bits among at
most `m` independent draws, stopped earlier at the first accepted one, is `< 2k`. -/
theorem walkDraw_E_bits_lt (L : ℕ) (hL : 2 ≤ L) (m : ℕ) :
    (attLaw (coinLaw (Nat.clog 2 L)) m).E
        (retryCost (fun _ => (Nat.clog 2 L : ℝ)) (walkAcc L) m) <
      2 * (Nat.clog 2 L : ℝ) := by
  rw [walkDraw_E_bits_eq]
  have hk : (0 : ℝ) < Nat.clog 2 L := by exact_mod_cast Nat.clog_pos one_lt_two hL
  rw [mul_comm 2]
  exact mul_lt_mul_of_pos_left (walkDraw_E_draws_lt_two L (by omega) m) hk

/-- **A singleton needs no fair bits** (the compiler, "Bit lengths": "a singleton
needs none"). No premise beyond `L = 1`: then `Nat.clog 2 1 = 0` fair bits are drawn per draw, so
for every cap `m` the expected number of fair bits among at most `m` draws, stopped earlier at the
first accepted one, is `0`. The loop itself still makes one draw of zero fair bits for a
singleton, which is always accepted (expected draws 1 for every cap `m ≥ 1`, by
`walkDraw_E_draws_eq`); the walk-step selector makes no draw (`walkStep_one`,
`walkStep_E_draws_one`). -/
theorem walkDraw_E_bits_one (m : ℕ) :
    (attLaw (coinLaw (Nat.clog 2 1)) m).E
        (retryCost (fun _ => (Nat.clog 2 1 : ℝ)) (walkAcc 1) m) = 0 := by
  rw [walkDraw_E_bits_eq]
  have h : (Nat.clog 2 1 : ℝ) = 0 := by simp
  rw [h, zero_mul]

/-! ### The law of the returned index -/

/-- Helper for the compiler ("Bit lengths"): premise `i < 2^k`; then exactly one
string `b` of `k` bits has the index `bitsIndex b = i`. -/
private lemma card_bitsIndex_eq {k i : ℕ} (h : i < 2 ^ k) :
    (univ.filter fun b : Fin k → Bool => bitsIndex b = i).card = 1 := by
  rw [Finset.card_eq_one]
  refine ⟨(bitsEquiv k).symm ⟨i, h⟩, ?_⟩
  ext b
  simp only [mem_filter, mem_univ, true_and, mem_singleton, bitsIndex_eq_bitsEquiv,
    Equiv.eq_symm_apply, Fin.ext_iff]

/-- Helper for the compiler ("Bit lengths"): no premise. For a finite law `ν`, a map
`f` into `Option β` and a finite set `T`, the event that `f x = some p` for some `p ∈ T` has the
probability `∑_{p ∈ T} P(f x = some p)` (the events are disjoint). -/
private lemma P_exists_some {X β : Type*} [Fintype X] [DecidableEq β] (ν : FinLaw X)
    (f : X → Option β) (T : Finset β) :
    ν.P {x | ∃ p ∈ T, f x = some p} = ∑ p ∈ T, ν.P {x | f x = some p} := by
  classical
  rw [FinLaw.P_eq_sum]
  simp_rw [FinLaw.P_eq_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x _ => ?_
  simp only [Set.mem_setOf_eq]
  by_cases hT : ∃ p ∈ T, f x = some p
  · obtain ⟨p, hp, hfp⟩ := hT
    rw [if_pos ⟨p, hp, hfp⟩, Finset.sum_eq_single p]
    · rw [if_pos hfp]
    · intro q _ hq
      rw [if_neg]
      rw [hfp, Option.some.injEq]
      exact Ne.symm hq
    · intro h
      exact absurd hp h
  · rw [if_neg hT]
    refine (Finset.sum_eq_zero fun q hq => ?_).symm
    rw [if_neg]
    exact fun h => hT ⟨q, hq, h⟩

/-- Helper for the compiler ("Bit lengths"): premise `firstAcc acc m x = some (j, a)`.
Then the first accepted attempt is among the `m` attempts (`j < m`), its value is accepted
(`acc a`), and the loop makes `j + 1` attempts (`retryCost (fun _ => 1) acc m x = j + 1`). -/
private lemma firstAcc_some {Ω : Type} [Fintype Ω] (acc : Ω → Prop) [DecidablePred acc] :
    ∀ (m : ℕ) (x : Att Ω m) {j : ℕ} {a : Ω}, firstAcc acc m x = some (j, a) →
      j < m ∧ acc a ∧ retryCost (fun _ => (1 : ℝ)) acc m x = (j : ℝ) + 1
  | 0, _, _, _, h => by simp [firstAcc] at h
  | m + 1, x, j, a, h => by
    simp only [firstAcc] at h
    split_ifs at h with hx
    · simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      refine ⟨Nat.succ_pos m, hx, ?_⟩
      simp [retryCost, hx]
    · obtain ⟨⟨j', a'⟩, hp, he⟩ := Option.map_eq_some_iff.1 h
      simp only [Prod.mk.injEq] at he
      obtain ⟨rfl, rfl⟩ := he
      obtain ⟨h1, h2, h3⟩ := firstAcc_some acc m x.2 hp
      refine ⟨by omega, h2, ?_⟩
      simp only [retryCost, hx, if_false, h3]
      push_cast
      ring

/-- **An accepted walk-step draw is uniform on the accepted strings** (the compiler,
"Bit lengths": "A uniformly random walk step chooses an adjacent pair and a letter from finite
lists: drawing enough fair bits to cover the length of a list and rejecting an out-of-range
index"). Premise: the list length is positive, `0 < L`. Conditioned on acceptance
(`FinLaw.condLaw`), each string `b` of `Nat.clog 2 L` fair bits with index `bitsIndex b < L` has
weight `1/L`, and every other string has weight `0`. -/
theorem walkAcc_condLaw_w (L : ℕ) (hL : 0 < L) (b : Fin (Nat.clog 2 L) → Bool) :
    (FinLaw.condLaw (coinLaw (Nat.clog 2 L)) (walkAcc L)).w b =
      if walkAcc L b then 1 / (L : ℝ) else 0 := by
  have h := walkAcc_prob_pos hL
  rw [FinLaw.condLaw_w _ _ h, walkAcc_prob, coinLaw_w]
  have hL0 : (L : ℝ) ≠ 0 := by exact_mod_cast hL.ne'
  split_ifs
  · field_simp
    rw [← mul_pow]
    norm_num
  · simp

/-- **The accepted index is uniform on `{0, …, L−1}`** (the compiler, "Bit lengths":
"A uniformly random walk step chooses ... from finite lists"). Premises: the list length is
positive, `0 < L`, and `i < L`. Conditioned on acceptance, the index `bitsIndex b` of the
`Nat.clog 2 L` fair bits equals `i` with probability `1/L`. -/
theorem walkAcc_condLaw_index (L : ℕ) (hL : 0 < L) {i : ℕ} (hi : i < L) :
    (FinLaw.condLaw (coinLaw (Nat.clog 2 L)) (walkAcc L)).P {b | bitsIndex b = i} =
      1 / (L : ℝ) := by
  classical
  rw [FinLaw.P_eq_sum]
  simp_rw [Set.mem_setOf_eq, walkAcc_condLaw_w L hL]
  have e : ∀ b : Fin (Nat.clog 2 L) → Bool,
      (if bitsIndex b = i then (if walkAcc L b then 1 / (L : ℝ) else 0) else 0) =
        if bitsIndex b = i then 1 / (L : ℝ) else 0 := by
    intro b
    by_cases h1 : bitsIndex b = i
    · have h2 : walkAcc L b := by unfold walkAcc; omega
      rw [if_pos h1, if_pos h1, if_pos h2]
    · rw [if_neg h1, if_neg h1]
  simp_rw [e]
  rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul,
    card_bitsIndex_eq (hi.trans_le (Nat.le_pow_clog one_lt_two L))]
  simp

/-- Helper for the compiler ("Bit lengths"): premises `0 < L` and `i < L`. The
accepted-draw law (`FinLaw.condLaw`) gives the strings of `Nat.clog 2 L` bits of index `i` the
total weight `1/L`. -/
private lemma sum_condLaw_index (L : ℕ) (hL : 0 < L) {i : ℕ} (hi : i < L) :
    ∑ a ∈ univ.filter (fun a : Fin (Nat.clog 2 L) → Bool => bitsIndex a = i),
      (FinLaw.condLaw (coinLaw (Nat.clog 2 L)) (walkAcc L)).w a = 1 / (L : ℝ) := by
  classical
  rw [← walkAcc_condLaw_index L hL hi, FinLaw.P_eq_sum, Finset.sum_filter]
  simp only [Set.mem_setOf_eq]

/-- **The first accepted draw has a uniform index, whatever the number of rejected draws**
(the compiler, "Bit lengths": "A uniformly random walk step chooses ... from finite
lists: drawing enough fair bits ... and rejecting an out-of-range index"). Premises: the list
length is positive, `0 < L`; `j < m`; `i < L`. With `k = Nat.clog 2 L` fair bits per draw and
`p = L/2^k`, among at most `m` independent draws the first accepted draw is the `(j+1)`-th and
has index `i` with probability `(1 − p)^j p · (1/L)`. -/
theorem walkDraw_firstAcc_index (L : ℕ) (hL : 0 < L) {m j : ℕ} (hj : j < m) {i : ℕ}
    (hi : i < L) :
    (attLaw (coinLaw (Nat.clog 2 L)) m).P
        {x | ∃ a, firstAcc (walkAcc L) m x = some (j, a) ∧ bitsIndex a = i} =
      (1 - (L : ℝ) / 2 ^ Nat.clog 2 L) ^ j * ((L : ℝ) / 2 ^ Nat.clog 2 L) * (1 / (L : ℝ)) := by
  classical
  have hp := walkAcc_prob_pos hL
  have hs : {x | ∃ a, firstAcc (walkAcc L) m x = some (j, a) ∧ bitsIndex a = i} =
      {x | ∃ p ∈ ({j} : Finset ℕ) ×ˢ
        (univ.filter fun a : Fin (Nat.clog 2 L) → Bool => bitsIndex a = i),
        firstAcc (walkAcc L) m x = some p} := by
    ext x
    simp only [Set.mem_setOf_eq, mem_product, mem_singleton, mem_filter, mem_univ, true_and]
    constructor
    · rintro ⟨a, h1, h2⟩
      exact ⟨(j, a), ⟨rfl, h2⟩, h1⟩
    · rintro ⟨⟨j', a⟩, ⟨h0, h2⟩, h1⟩
      simp only at h0 h2
      subst h0
      exact ⟨a, h1, h2⟩
  rw [hs, P_exists_some, Finset.sum_product, Finset.sum_singleton]
  simp_rw [P_firstAcc_cond _ (walkAcc L) hp hj]
  rw [← Finset.mul_sum, sum_condLaw_index L hL hi, FinLaw.P_compl_eq, walkAcc_prob]

/-! ### The walk-step selector: a singleton needs no draw -/

/-- **The walk-step selector** (the compiler, "Bit lengths": "A uniformly random walk
step chooses an adjacent pair and a letter from finite lists: drawing enough fair bits to cover
the length of a list and rejecting an out-of-range index takes fewer than two draws in
expectation (a singleton needs none)"). No premise. For a list of length `L`, a cap `m` and `m`
independent draws `x` of `Nat.clog 2 L` fair bits each, it returns the chosen index (`none` if no
draw among the `m` is accepted) and the number of draws it makes; each draw is `Nat.clog 2 L`
fair bits. For a singleton (`L = 1`) it returns index `0` and makes no draw (it reads none of
`x`). Otherwise it is the rejection loop: it stops at the first accepted draw (`firstAcc`),
returns its index `bitsIndex`, and makes `retryCost (fun _ => 1)` draws. -/
noncomputable def walkStep (L m : ℕ) (x : Att (Fin (Nat.clog 2 L) → Bool) m) : Option ℕ × ℝ :=
  if L = 1 then (some 0, 0)
  else ((firstAcc (walkAcc L) m x).map fun p => bitsIndex p.2,
    retryCost (fun _ => 1) (walkAcc L) m x)

/-- **A singleton needs no draw** (the compiler, "Bit lengths": "a singleton needs
none"). No premise beyond `L = 1`: for every cap `m` and every outcome `x` of the draws, the
selector returns index `0` and makes zero draws, so zero fair bits, whatever the cap. -/
theorem walkStep_one (m : ℕ) (x : Att (Fin (Nat.clog 2 1) → Bool) m) :
    walkStep 1 m x = (some 0, 0) := by
  simp [walkStep]

/-- **A singleton makes zero draws in expectation, for every cap** (the compiler,
"Bit lengths": "a singleton needs none"). No premise beyond `L = 1`: for every cap `m` the
expected number of draws of the selector is `0`. -/
theorem walkStep_E_draws_one (m : ℕ) :
    (attLaw (coinLaw (Nat.clog 2 1)) m).E (fun x => (walkStep 1 m x).2) = 0 := by
  simp only [walkStep_one]
  exact FinLaw.E_const _ 0

/-- **A singleton reads zero fair bits in expectation, for every cap** (the compiler,
"Bit lengths": "a singleton needs none"). No premise beyond `L = 1`: charging each draw its
`Nat.clog 2 1` fair bits, for every cap `m` the expected number of fair bits of the selector
is `0`. -/
theorem walkStep_E_bits_one (m : ℕ) :
    (attLaw (coinLaw (Nat.clog 2 1)) m).E
        (fun x => (Nat.clog 2 1 : ℝ) * (walkStep 1 m x).2) = 0 := by
  simp only [walkStep_one, mul_zero]
  exact FinLaw.E_const _ 0

/-- **For two or more entries the selector is the rejection loop** (the compiler,
"Bit lengths": "drawing enough fair bits to cover the length of a list and rejecting an
out-of-range index"). Premise: the list has at least two entries, `2 ≤ L`. For every cap `m` and
every outcome `x`, the selector returns the index of the first accepted draw (`firstAcc`) and
makes `retryCost (fun _ => 1)` draws. -/
theorem walkStep_eq_loop (L : ℕ) (hL : 2 ≤ L) (m : ℕ) (x : Att (Fin (Nat.clog 2 L) → Bool) m) :
    walkStep L m x = ((firstAcc (walkAcc L) m x).map fun p => bitsIndex p.2,
      retryCost (fun _ => 1) (walkAcc L) m x) := by
  unfold walkStep
  rw [if_neg (by omega)]

/-- **The expected number of draws of the selector, for every cap** (the compiler,
"Bit lengths": "takes fewer than two draws in expectation (a singleton needs none)"). Premise:
the list length is positive, `0 < L`. With `k = Nat.clog 2 L` and `p = L/2^k`, for every cap `m`
the expected number of draws is `0` for a singleton and `(1 − (1 − p)^m)/p` otherwise. -/
theorem walkStep_E_draws_eq (L : ℕ) (hL : 0 < L) (m : ℕ) :
    (attLaw (coinLaw (Nat.clog 2 L)) m).E (fun x => (walkStep L m x).2) =
      if L = 1 then 0
      else (1 - (1 - (L : ℝ) / 2 ^ Nat.clog 2 L) ^ m) / ((L : ℝ) / 2 ^ Nat.clog 2 L) := by
  by_cases h1 : L = 1
  · subst h1
    rw [if_pos rfl]
    exact walkStep_E_draws_one m
  · rw [if_neg h1]
    simp only [walkStep_eq_loop L (by omega) m]
    exact walkDraw_E_draws_eq L hL m

/-- **The selector takes fewer than two draws in expectation, for every cap** (the compiler,
"Bit lengths": "takes fewer than two draws in expectation (a singleton needs
none)"). Premise: the list length is positive, `0 < L`. For every cap `m` the expected number of
draws of the selector is `< 2`. -/
theorem walkStep_E_draws_lt_two (L : ℕ) (hL : 0 < L) (m : ℕ) :
    (attLaw (coinLaw (Nat.clog 2 L)) m).E (fun x => (walkStep L m x).2) < 2 := by
  by_cases h1 : L = 1
  · subst h1
    rw [walkStep_E_draws_one]
    norm_num
  · simp only [walkStep_eq_loop L (by omega) m]
    exact walkDraw_E_draws_lt_two L hL m

/-- **Fewer than `2k` fair bits per selector step in expectation, for every cap** (the compiler,
"Bit lengths"). Premise: the list has at least two entries, `2 ≤ L`. Charging each
draw its `k = Nat.clog 2 L` fair bits, for every cap `m` the expected number of fair bits of the
selector is `< 2k`. -/
theorem walkStep_E_bits_lt (L : ℕ) (hL : 2 ≤ L) (m : ℕ) :
    (attLaw (coinLaw (Nat.clog 2 L)) m).E
        (fun x => (Nat.clog 2 L : ℝ) * (walkStep L m x).2) < 2 * (Nat.clog 2 L : ℝ) := by
  simp only [walkStep_eq_loop L hL m]
  rw [FinLaw.E_const_mul]
  have hk : (0 : ℝ) < Nat.clog 2 L := by exact_mod_cast Nat.clog_pos one_lt_two hL
  rw [mul_comm 2]
  exact mul_lt_mul_of_pos_left (walkDraw_E_draws_lt_two L (by omega) m) hk

/-- **The mean number of draws of the selector, without a cap** (the compiler,
"Bit lengths": "fewer than two draws in expectation (a singleton needs none)"). Premise: the list
length is positive, `0 < L`. Let `D` be the number of draws after which the selector returns an
index (`D = 0` for a singleton). The event `D = j + 1` depends on the first `j + 1` draws only;
among `j + 1` draws it is the event that the selector returns an index after exactly `j + 1`
draws. The series `∑_{j ≥ 0} (j + 1) · P(D = j + 1)`, the mean of `D`, has the sum `0` for a
singleton and `2^k / L` otherwise, `k = Nat.clog 2 L`. -/
theorem walkStep_hasSum_draws (L : ℕ) (hL : 0 < L) :
    HasSum (fun j : ℕ => ((j : ℝ) + 1) *
      (attLaw (coinLaw (Nat.clog 2 L)) (j + 1)).P
        {x | (walkStep L (j + 1) x).1.isSome ∧ (walkStep L (j + 1) x).2 = (j : ℝ) + 1})
      (if L = 1 then 0 else (2 : ℝ) ^ Nat.clog 2 L / L) := by
  classical
  by_cases h1 : L = 1
  · subst h1
    rw [if_pos rfl]
    have h0 : ∀ j : ℕ, ((j : ℝ) + 1) * (attLaw (coinLaw (Nat.clog 2 1)) (j + 1)).P
        {x | (walkStep 1 (j + 1) x).1.isSome ∧ (walkStep 1 (j + 1) x).2 = (j : ℝ) + 1} = 0 := by
      intro j
      have he : {x : Att (Fin (Nat.clog 2 1) → Bool) (j + 1) |
          (walkStep 1 (j + 1) x).1.isSome ∧ (walkStep 1 (j + 1) x).2 = (j : ℝ) + 1} = ∅ := by
        ext x
        simp only [walkStep_one, Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false]
        rintro ⟨-, h⟩
        have := j.cast_nonneg (α := ℝ)
        linarith
      rw [he, P_empty, mul_zero]
    simp_rw [h0]
    exact hasSum_zero
  · rw [if_neg h1]
    have hL2 : 2 ≤ L := by omega
    have key : ∀ j : ℕ, (attLaw (coinLaw (Nat.clog 2 L)) (j + 1)).P
        {x | (walkStep L (j + 1) x).1.isSome ∧ (walkStep L (j + 1) x).2 = (j : ℝ) + 1} =
        ∑ a, (attLaw (coinLaw (Nat.clog 2 L)) (j + 1)).P
          {x | firstAcc (walkAcc L) (j + 1) x = some (j, a)} := by
      intro j
      have hs : {x | (walkStep L (j + 1) x).1.isSome ∧ (walkStep L (j + 1) x).2 = (j : ℝ) + 1} =
          {x | ∃ p ∈ ({j} : Finset ℕ) ×ˢ (univ : Finset (Fin (Nat.clog 2 L) → Bool)),
            firstAcc (walkAcc L) (j + 1) x = some p} := by
        ext x
        simp only [walkStep_eq_loop L hL2, Set.mem_setOf_eq, Option.isSome_map, mem_product,
          mem_singleton, mem_univ, and_true]
        constructor
        · rintro ⟨h1, h2⟩
          obtain ⟨⟨j', a⟩, hp⟩ := Option.isSome_iff_exists.1 h1
          obtain ⟨-, -, hc⟩ := firstAcc_some _ _ x hp
          rw [hc] at h2
          have : j' = j := by exact_mod_cast add_right_cancel h2
          exact ⟨(j', a), this, hp⟩
        · rintro ⟨⟨j', a⟩, h0, hp⟩
          simp only at h0
          subst h0
          rw [hp]
          exact ⟨rfl, (firstAcc_some _ _ x hp).2.2⟩
      rw [hs, P_exists_some, Finset.sum_product, Finset.sum_singleton]
    simp_rw [key]
    exact walkDraw_hasSum_draws L hL

/-- **The mean number of fair bits of the selector, without a cap** (the compiler,
"Bit lengths": "a singleton needs none"). Premise: the list length is positive, `0 < L`. With `D`
as in `walkStep_hasSum_draws` and `k = Nat.clog 2 L` fair bits per draw, the series
`∑_{j ≥ 0} k (j + 1) · P(D = j + 1)`, the mean of `k D`, has the sum `0` for a singleton and
`k 2^k / L` otherwise. -/
theorem walkStep_hasSum_bits (L : ℕ) (hL : 0 < L) :
    HasSum (fun j : ℕ => (Nat.clog 2 L : ℝ) * ((j : ℝ) + 1) *
      (attLaw (coinLaw (Nat.clog 2 L)) (j + 1)).P
        {x | (walkStep L (j + 1) x).1.isSome ∧ (walkStep L (j + 1) x).2 = (j : ℝ) + 1})
      (if L = 1 then 0 else (Nat.clog 2 L : ℝ) * 2 ^ Nat.clog 2 L / L) := by
  have h := (walkStep_hasSum_draws L hL).mul_left (Nat.clog 2 L : ℝ)
  have e : (Nat.clog 2 L : ℝ) * (if L = 1 then 0 else (2 : ℝ) ^ Nat.clog 2 L / L) =
      if L = 1 then 0 else (Nat.clog 2 L : ℝ) * 2 ^ Nat.clog 2 L / L := by
    split_ifs
    · simp
    · ring
  rw [e] at h
  simpa only [mul_assoc] using h

/-- **The mean number of draws of the selector is below two** (the compiler,
"Bit lengths": "fewer than two draws in expectation"). Premise: the list length is positive,
`0 < L`. The mean of `walkStep_hasSum_draws`, `0` for a singleton and `2^k / L` otherwise,
`k = Nat.clog 2 L`, is `< 2`. -/
theorem walkStep_mean_lt_two (L : ℕ) (hL : 0 < L) :
    (if L = 1 then 0 else (2 : ℝ) ^ Nat.clog 2 L / L) < 2 := by
  split_ifs
  · norm_num
  · exact pow_clog_div_lt_two hL

/-- **A returned index is in range** (the compiler, "Bit lengths": "chooses ... from
finite lists"). Premise: the selector returns the index `i`, `(walkStep L m x).1 = some i`; for
every list length `L`, cap `m` and outcome `x`, then `i < L`. -/
theorem walkStep_index_lt (L m : ℕ) (x : Att (Fin (Nat.clog 2 L) → Bool) m) {i : ℕ}
    (h : (walkStep L m x).1 = some i) : i < L := by
  unfold walkStep at h
  split_ifs at h with h1
  · simp only [Option.some.injEq] at h
    omega
  · obtain ⟨⟨j, a⟩, hp, he⟩ := Option.map_eq_some_iff.1 h
    have ha := (firstAcc_some _ _ x hp).2.1
    unfold walkAcc at ha
    simp only at he
    omega

/-- **The probability that the selector returns an index** (the compiler,
"Bit lengths"). Premise: the list length is positive, `0 < L`. With `p = L/2^k` and
`k = Nat.clog 2 L`, for every cap `m` an index is returned with probability `1` for a singleton
and `1 − (1 − p)^m` otherwise. -/
theorem walkStep_P_isSome (L : ℕ) (hL : 0 < L) (m : ℕ) :
    (attLaw (coinLaw (Nat.clog 2 L)) m).P {x | (walkStep L m x).1.isSome} =
      if L = 1 then 1 else 1 - (1 - (L : ℝ) / 2 ^ Nat.clog 2 L) ^ m := by
  classical
  by_cases h1 : L = 1
  · subst h1
    rw [if_pos rfl]
    simp only [walkStep_one, Option.isSome_some, Set.setOf_true]
    exact FinLaw.P_univ _
  · rw [if_neg h1]
    simp only [walkStep_eq_loop L (by omega) m, Option.isSome_map]
    have hs : {x | (firstAcc (walkAcc L) m x).isSome} =
        {x | ¬ (firstAcc (walkAcc L) m x = none)} := by
      ext x
      simp [Option.isSome_iff_ne_none]
    rw [hs, FinLaw.P_compl_eq _ (fun x => firstAcc (walkAcc L) m x = none), P_firstAcc_none,
      FinLaw.P_compl_eq, walkAcc_prob]

/-- **The walk step is uniform on the list** (the compiler, "Bit lengths": "A
uniformly random walk step chooses an adjacent pair and a letter from finite lists"). Premises:
the list length is positive, `0 < L`, and `i < L`. For every cap `m`, the selector returns the
index `i` with probability `1/L` times the probability that it returns an index
(`walkStep_P_isSome`); with `walkStep_index_lt`, given that an index is returned it is uniform on
`{0, …, L−1}`. -/
theorem walkStep_index_law (L : ℕ) (hL : 0 < L) (m : ℕ) {i : ℕ} (hi : i < L) :
    (attLaw (coinLaw (Nat.clog 2 L)) m).P {x | (walkStep L m x).1 = some i} =
      (attLaw (coinLaw (Nat.clog 2 L)) m).P {x | (walkStep L m x).1.isSome} / L := by
  classical
  by_cases h1 : L = 1
  · subst h1
    have hi0 : i = 0 := by omega
    subst hi0
    simp only [walkStep_one, Option.isSome_some, Set.setOf_true, Nat.cast_one, div_one]
  · have hL2 : 2 ≤ L := by omega
    have hp := walkAcc_prob_pos hL
    simp only [walkStep_eq_loop L hL2 m]
    have hs1 : {x | (firstAcc (walkAcc L) m x).map (fun p => bitsIndex p.2) = some i} =
        {x | ∃ p ∈ range m ×ˢ
          (univ.filter fun a : Fin (Nat.clog 2 L) → Bool => bitsIndex a = i),
          firstAcc (walkAcc L) m x = some p} := by
      ext x
      simp only [Set.mem_setOf_eq, Option.map_eq_some_iff, mem_product, mem_range, mem_filter,
        mem_univ, true_and]
      constructor
      · rintro ⟨⟨j, a⟩, hp, he⟩
        exact ⟨(j, a), ⟨(firstAcc_some _ _ x hp).1, he⟩, hp⟩
      · rintro ⟨⟨j, a⟩, ⟨-, he⟩, hp⟩
        exact ⟨(j, a), hp, he⟩
    have hs2 : {x | ((firstAcc (walkAcc L) m x).map (fun p => bitsIndex p.2)).isSome} =
        {x | ∃ p ∈ range m ×ˢ (univ : Finset (Fin (Nat.clog 2 L) → Bool)),
          firstAcc (walkAcc L) m x = some p} := by
      ext x
      simp only [Set.mem_setOf_eq, Option.isSome_map, mem_product, mem_range, mem_univ, and_true]
      constructor
      · intro h
        obtain ⟨⟨j, a⟩, hp⟩ := Option.isSome_iff_exists.1 h
        exact ⟨(j, a), (firstAcc_some _ _ x hp).1, hp⟩
      · rintro ⟨q, -, hq⟩
        rw [hq]
        rfl
    rw [hs1, hs2, P_exists_some, P_exists_some, Finset.sum_product, Finset.sum_product,
      Finset.sum_div]
    refine Finset.sum_congr rfl fun j hj => ?_
    have hj' := mem_range.1 hj
    simp_rw [P_firstAcc_cond _ (walkAcc L) hp hj']
    rw [← Finset.mul_sum, ← Finset.mul_sum, sum_condLaw_index L hL hi,
      (FinLaw.condLaw (coinLaw (Nat.clog 2 L)) (walkAcc L)).sum_one]
    ring

end Graded.Exact
