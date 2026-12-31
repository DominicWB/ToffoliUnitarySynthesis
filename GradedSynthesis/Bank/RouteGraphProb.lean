import GradedSynthesis.Bank.RouteGraph
import GradedSynthesis.Prob.Accept
import GradedSynthesis.Haar.Axioms

/-!
# A random routing graph works with probability above `0.9` (the routing lemma)

The proof of part (a) of the routing lemma of the construction with a cubic amplification step
assigns to every one of the `R` bank positions three independently and uniformly drawn
neighbours among the `B` intermediate positions, allowing repetitions. If a set of `l ≥ 2`
positions fails Hall's condition, its neighbours lie in some set of `l` intermediate positions,
and the union bound over both sets gives the term
`C(R,l) C(B,l) (l/B)^{3l} ≤ [e² R l/B²]^l ≤ [e²/30]^l` for `R l ≤ R h ≤ B²/30`; the sum of these
terms from `l = 2` to `h` is below `0.09`, for every `R`. The compiler uses this failure bound: a
random graph has the required property for all lists at once with probability above `0.9` at every
size, so the expected number of draws is at most two.

* `term_le_exp_two_mul`, `term_le_exp_two`: the term bounds `[e² R l/B²]^l` of that proof
  (no premise) and `[e²/30]^l` (for `30 R l ≤ B²`), in counting form (multiplied by `B^{3l}`).
* `sum_exp_two_div_lt`: the sum of the terms `[e²/30]^l` from `l = 2` to `h` is below `0.09`.
* `hasSum_exp_two_div_lt`: the whole series from `l = 2` converges and is below `0.09`.
* **`card_not_hallTo_lt`**: for a nonempty finite type `β` of `B = card β ≥ 1` intermediate
  positions with decidable equality and `30 R h ≤ B²`, fewer than `0.09 B^{3R}` of the `B^{3R}`
  three-neighbour graphs fail Hall's condition for the sets of at most `h` positions.
* **`unif_hallTo_gt`**: under the same premises, a uniformly drawn graph satisfies it with
  probability above `9/10`.
* **`hasSum_hallDraws_le_two`**: under the same premises, with `β` in `Type`, drawing until a
  graph satisfies it, the mean number of draws is at most two.
* **`hasSum_draws_le_two_of_hallTo`**: under the same premises, drawing until a graph passes any
  decidable test that every such graph passes, the mean number of draws is at most two.
* **`hasSum_assignDraws_le_two`**: under the same premises, for a finite type `ι` of labels, a
  list `L b` of `h` distinct bank positions (`L b` injective) and injective source positions
  `src b` in `β` for every label `b`, drawing until a graph has assignments (as in
  `exists_assign`) for every label, the mean number of draws is at most two (the draw-and-test of
  the compiler).

The proof of `graded_uniform` needs only the existence statement `exists_hallGraph`.
The probability estimates here bound the expected number of draws in the compiler.

The construction with a cubic amplification step is described in docs/CUBIC_CONSTRUCTION.md.
-/

open Finset

namespace Graded

namespace Bank

section Count

variable {R : ℕ} {β : Type*} [Fintype β] [DecidableEq β]

/-- Hall's condition for every set of at most `h` bank positions (`HallTo h`) is decidable: it
quantifies over the finitely many sets of bank positions. Premises: `R` and `h` are natural
numbers and `β` has decidable equality (`β` need not be finite). Used to count and to test the
drawn graphs of the routing lemma and of the compiler. -/
instance decidablePredHallTo (h : ℕ) : DecidablePred (HallTo (R := R) (β := β) h) :=
  fun nbr => inferInstanceAs (Decidable (∀ s : Finset (Fin R), s.card ≤ h →
    s.card ≤ (nbhd nbr s).card))

/-- **The sharper term bound of the routing lemma** (proof of part (a), the first
inequality `C(R,l) C(B,l) (l/B)^{3l} ≤ [e² R l/B²]^l` of the display), in counting form (both
sides multiplied by `B^{3l}`): for all natural numbers `R, B, l`,
`C(R,l) C(B,l) l^{3l} ≤ (e² R B l)^l`. No premise (the counting form also covers `B = 0`). -/
lemma term_le_exp_two_mul (B l : ℕ) :
    ((R.choose l : ℕ) : ℝ) * (B.choose l : ℕ) * (l : ℝ) ^ (3 * l) ≤
      (Real.exp 2 * R * B * l : ℝ) ^ l := by
  have hR := Nat.choose_le_pow_div (α := ℝ) l R
  have hB := Nat.choose_le_pow_div (α := ℝ) l B
  have hf : (0 : ℝ) < l.factorial := by exact_mod_cast l.factorial_pos
  have hll : (l : ℝ) ^ l ≤ Real.exp 1 ^ l * l.factorial := by
    have h1 := Real.pow_div_factorial_le_exp (l : ℝ) (Nat.cast_nonneg l) l
    rw [div_le_iff₀ hf, ← Real.exp_one_pow] at h1
    exact h1
  have hc0 : (0 : ℝ) ≤ (R.choose l : ℕ) := Nat.cast_nonneg _
  have hc1 : (0 : ℝ) ≤ (B.choose l : ℕ) := Nat.cast_nonneg _
  have hl0 : (0 : ℝ) ≤ (l : ℝ) ^ l := by positivity
  have he2 : Real.exp 2 = Real.exp 1 * Real.exp 1 := by
    rw [← Real.exp_add]; norm_num
  calc ((R.choose l : ℕ) : ℝ) * (B.choose l : ℕ) * (l : ℝ) ^ (3 * l)
      = ((R.choose l : ℕ) : ℝ) * (B.choose l : ℕ) * ((l : ℝ) ^ l * (l : ℝ) ^ l * (l : ℝ) ^ l) := by
        rw [show 3 * l = l + l + l by ring, pow_add, pow_add]
    _ ≤ ((R : ℝ) ^ l / l.factorial) * ((B : ℝ) ^ l / l.factorial) *
          ((Real.exp 1 ^ l * l.factorial) * (Real.exp 1 ^ l * l.factorial) * (l : ℝ) ^ l) := by
        gcongr
    _ = (Real.exp 2 * R * B * l : ℝ) ^ l := by
        field_simp
        rw [he2, mul_pow, mul_pow, mul_pow, mul_pow]
        ring

/-- **The term bound of the routing lemma** (proof of part (a), display
`[e² R l/B²]^l ≤ [e²/30]^l`), in counting form: for natural numbers `R, B, l` with
`30 R l ≤ B²`, `C(R,l) C(B,l) l^{3l} ≤ (e²/30)^l B^{3l}`. No other premise. -/
lemma term_le_exp_two (B l : ℕ) (hl : 30 * R * l ≤ B ^ 2) :
    ((R.choose l : ℕ) : ℝ) * (B.choose l : ℕ) * (l : ℝ) ^ (3 * l) ≤
      (Real.exp 2 / 30) ^ l * (B : ℝ) ^ (3 * l) := by
  have hR := Nat.choose_le_pow_div (α := ℝ) l R
  have hB := Nat.choose_le_pow_div (α := ℝ) l B
  have hf : (0 : ℝ) < l.factorial := by exact_mod_cast l.factorial_pos
  -- `l^l ≤ e^l l!`
  have hll : (l : ℝ) ^ l ≤ Real.exp 1 ^ l * l.factorial := by
    have h1 := Real.pow_div_factorial_le_exp (l : ℝ) (Nat.cast_nonneg l) l
    rw [div_le_iff₀ hf, ← Real.exp_one_pow] at h1
    exact h1
  have hc0 : (0 : ℝ) ≤ (R.choose l : ℕ) := Nat.cast_nonneg _
  have hc1 : (0 : ℝ) ≤ (B.choose l : ℕ) := Nat.cast_nonneg _
  have hl0 : (0 : ℝ) ≤ (l : ℝ) ^ l := by positivity
  have he2 : Real.exp 2 = Real.exp 1 * Real.exp 1 := by
    rw [← Real.exp_add]; norm_num
  calc ((R.choose l : ℕ) : ℝ) * (B.choose l : ℕ) * (l : ℝ) ^ (3 * l)
      = ((R.choose l : ℕ) : ℝ) * (B.choose l : ℕ) * ((l : ℝ) ^ l * (l : ℝ) ^ l * (l : ℝ) ^ l) := by
        rw [show 3 * l = l + l + l by ring, pow_add, pow_add]
    _ ≤ ((R : ℝ) ^ l / l.factorial) * ((B : ℝ) ^ l / l.factorial) *
          ((Real.exp 1 ^ l * l.factorial) * (Real.exp 1 ^ l * l.factorial) * (l : ℝ) ^ l) := by
        gcongr
    _ = (Real.exp 2 * R * B * l : ℝ) ^ l := by
        field_simp
        rw [he2, mul_pow, mul_pow, mul_pow, mul_pow]
        ring
    _ ≤ ((Real.exp 2 / 30 : ℝ) * (B : ℝ) ^ 3) ^ l := by
        apply pow_le_pow_left₀ (by positivity)
        have hl' : (30 : ℝ) * R * l ≤ (B : ℝ) ^ 2 := by exact_mod_cast hl
        have hB0 : (0 : ℝ) ≤ B := Nat.cast_nonneg _
        have : (R : ℝ) * l * B ≤ (B : ℝ) ^ 3 / 30 := by nlinarith
        calc Real.exp 2 * R * B * l = Real.exp 2 * ((R : ℝ) * l * B) := by ring
          _ ≤ Real.exp 2 * ((B : ℝ) ^ 3 / 30) := by gcongr
          _ = (Real.exp 2 / 30 : ℝ) * (B : ℝ) ^ 3 := by ring
    _ = (Real.exp 2 / 30 : ℝ) ^ l * (B : ℝ) ^ (3 * l) := by
        rw [mul_pow, ← pow_mul, mul_comm 3 l]

/-- **The failure sum of the routing lemma is below `0.09`** (proof of part (a): "the sum
from `l = 2` to `h` is less than `0.09`, for every `R`"): for every natural number `h`,
`∑_{l=2}^{h} (e²/30)^l < 9/100`. No premise. The whole series used by the compiler is
`hasSum_exp_two_div_lt`. -/
lemma sum_exp_two_div_lt (h : ℕ) :
    ∑ l ∈ Icc 2 h, (Real.exp 2 / 30) ^ l < 9 / 100 := by
  have he : Real.exp 1 < 2.7182818286 := Real.exp_one_lt_d9
  have he0 : 0 < Real.exp 1 := Real.exp_pos 1
  have he2 : Real.exp 2 = Real.exp 1 * Real.exp 1 := by
    rw [← Real.exp_add]; norm_num
  have hq0 : 0 ≤ Real.exp 2 / 30 := by positivity
  have hq : Real.exp 2 / 30 < 1 / 4 := by
    rw [he2]; nlinarith
  have hq1 : Real.exp 2 / 30 < 1 := by linarith
  have : Icc 2 h = Ico 2 (h + 1) := by ext; simp only [mem_Icc, mem_Ico]; omega
  rw [this]
  refine (geom_sum_Ico_le_of_lt_one hq0 hq1).trans_lt ?_
  rw [div_lt_iff₀ (by linarith)]
  nlinarith

/-- **The failure series of the routing lemma is below `0.09`** (proof of part (a);
the compiler: "the failure bound in the proof of that lemma, the sum of the terms
`[e²/30]^l` from `l = 2`, is below `0.09`"): the series `∑_{l ≥ 2} (e²/30)^l` converges and its
sum `s` satisfies `s < 9/100`. No premise. -/
lemma hasSum_exp_two_div_lt :
    ∃ s : ℝ, s < 9 / 100 ∧ HasSum (fun l : ℕ => (Real.exp 2 / 30) ^ (l + 2)) s := by
  have he : Real.exp 1 < 2.7182818286 := Real.exp_one_lt_d9
  have he0 : 0 < Real.exp 1 := Real.exp_pos 1
  have he2 : Real.exp 2 = Real.exp 1 * Real.exp 1 := by
    rw [← Real.exp_add]; norm_num
  set q := Real.exp 2 / 30 with hqdef
  have hq0 : 0 ≤ q := by positivity
  have hq : q < 1 / 4 := by
    rw [hqdef, he2]; nlinarith
  have hq1 : q < 1 := by linarith
  refine ⟨q ^ 2 * (1 - q)⁻¹, ?_, ?_⟩
  · rw [← div_eq_mul_inv, div_lt_iff₀ (by linarith)]
    nlinarith
  · have := (hasSum_geometric_of_lt_one hq0 hq1).mul_left (q ^ 2)
    simpa only [pow_add, mul_comm] using this

/-- **Fewer than `0.09 B^{3R}` three-neighbour graphs fail Hall's condition**
(proof of part (a) of the routing lemma, and the compiler). Premises: `β` is a nonempty finite
type of `B = card β` intermediate positions with decidable equality, `R` and `h` are natural
numbers, and `30 R h ≤ B²`. Conclusion: among the `B^{3R}` assignments
`nbr : Fin R → Fin 3 → β` of three neighbours to every bank position (repetitions allowed), fewer
than `(9/100) B^{3R}` fail `HallTo h nbr` (some set of at most `h` bank positions has fewer
neighbours than elements). The premises `B = 2^k` and `h ≤ B` of part (a) of the routing lemma
are not needed. -/
theorem card_not_hallTo_lt (h : ℕ) [Nonempty β] (hB : 30 * R * h ≤ Fintype.card β ^ 2) :
    ((univ.filter fun nbr : Fin R → Fin 3 → β => ¬ HallTo h nbr).card : ℝ) <
      9 / 100 * (Fintype.card β : ℝ) ^ (3 * R) := by
  set B := Fintype.card β with hBdef
  -- every failing assignment lies in one of the sets `inSet s T`
  have hcover : (univ.filter fun nbr : Fin R → Fin 3 → β => ¬ HallTo h nbr) ⊆
      (Icc 2 h).biUnion fun l =>
      (powersetCard l (univ : Finset (Fin R))).biUnion fun s =>
        (powersetCard l (univ : Finset β)).biUnion fun T => inSet s T := by
    intro nbr hnbr
    rw [mem_filter] at hnbr
    obtain ⟨s, hsh, hlt⟩ : ∃ s : Finset (Fin R), s.card ≤ h ∧ (nbhd nbr s).card < s.card := by
      have := hnbr.2
      simp only [HallTo, not_forall, not_le] at this
      obtain ⟨s, hs, hlt⟩ := this
      exact ⟨s, hs, hlt⟩
    have hl2 : 2 ≤ s.card := by
      by_contra h2
      push Not at h2
      interval_cases hsc : s.card
      · omega
      · obtain ⟨r, rfl⟩ := card_eq_one.1 hsc
        have : (nbhd nbr {r}).Nonempty := by
          simp only [nbhd, singleton_biUnion]
          exact ⟨nbr r 0, mem_image_of_mem _ (mem_univ _)⟩
        have := this.card_pos
        omega
    have hlR : s.card ≤ R := by
      have := card_le_univ s
      simpa using this
    have hlB : s.card ≤ B := by
      have h1 : s.card * s.card ≤ B * B := by
        have : s.card * s.card ≤ R * h := Nat.mul_le_mul hlR hsh
        nlinarith
      exact Nat.mul_self_le_mul_self_iff.1 h1
    obtain ⟨T, hNT, hT⟩ := exists_superset_card_eq (s := nbhd nbr s) hlt.le hlB
    simp only [mem_biUnion, mem_Icc, mem_powersetCard, subset_univ, true_and]
    refine ⟨s.card, ⟨hl2, hsh⟩, s, rfl, T, hT, ?_⟩
    simp only [inSet, Fintype.mem_piFinset]
    intro r
    split_ifs with hr
    · simp only [Fintype.mem_piFinset]
      intro i
      apply hNT
      simp only [nbhd, mem_biUnion, mem_image, mem_univ, true_and]
      exact ⟨r, hr, i, rfl⟩
    · exact mem_univ _
  have hcard := card_le_card hcover
  have hle1 : ((Icc 2 h).biUnion fun l =>
      (powersetCard l (univ : Finset (Fin R))).biUnion fun s =>
        (powersetCard l (univ : Finset β)).biUnion fun T => inSet s T).card ≤
      ∑ l ∈ Icc 2 h, ∑ s ∈ powersetCard l (univ : Finset (Fin R)),
        ∑ T ∈ powersetCard l (univ : Finset β), (inSet s T).card := by
    refine (card_biUnion_le).trans (sum_le_sum fun l _ => ?_)
    refine (card_biUnion_le).trans (sum_le_sum fun s _ => ?_)
    exact card_biUnion_le
  have hcount : ((univ.filter fun nbr : Fin R → Fin 3 → β => ¬ HallTo h nbr).card : ℝ) ≤
      ∑ l ∈ Icc 2 h, ((R.choose l * B.choose l * (l ^ 3) ^ l * (B ^ 3) ^ (R - l) : ℕ) : ℝ) := by
    have h1 := hcard.trans hle1
    have h2 : ∀ l ∈ Icc 2 h, ∑ s ∈ powersetCard l (univ : Finset (Fin R)),
        ∑ T ∈ powersetCard l (univ : Finset β), (inSet s T).card =
          R.choose l * B.choose l * (l ^ 3) ^ l * (B ^ 3) ^ (R - l) := by
      intro l _
      have h3 : ∀ s ∈ powersetCard l (univ : Finset (Fin R)),
          ∑ T ∈ powersetCard l (univ : Finset β), (inSet s T).card =
            B.choose l * ((l ^ 3) ^ l * (B ^ 3) ^ (R - l)) := by
        intro s hs
        rw [mem_powersetCard] at hs
        rw [sum_congr rfl fun T hT => by
          rw [card_inSet, (mem_powersetCard.1 hT).2, hs.2]]
        rw [sum_const, card_powersetCard, card_univ, smul_eq_mul]
      rw [sum_congr rfl h3, sum_const, card_powersetCard, card_univ, Fintype.card_fin,
        smul_eq_mul]
      ring
    rw [sum_congr rfl h2] at h1
    exact_mod_cast h1
  have hB1 : 1 ≤ B := Fintype.card_pos
  have hBpos : (0 : ℝ) < (B : ℝ) ^ (3 * R) := by positivity
  -- each term is at most `(e²/30)^l B^{3R}`
  have hterm : ∀ l ∈ Icc 2 h, ((R.choose l * B.choose l * (l ^ 3) ^ l * (B ^ 3) ^ (R - l) : ℕ) : ℝ)
      ≤ (Real.exp 2 / 30 : ℝ) ^ l * (B : ℝ) ^ (3 * R) := by
    intro l hl
    rw [mem_Icc] at hl
    by_cases hlR : l ≤ R
    · have hlh : 30 * R * l ≤ B ^ 2 := le_trans (Nat.mul_le_mul_left _ hl.2) hB
      have ht := term_le_exp_two B l hlh
      have e1 : (B : ℝ) ^ (3 * R) = (B : ℝ) ^ (3 * l) * (B : ℝ) ^ (3 * (R - l)) := by
        rw [← pow_add]; congr 1; omega
      push_cast
      rw [e1, ← pow_mul, ← pow_mul]
      have hB3 : (0 : ℝ) ≤ (B : ℝ) ^ (3 * (R - l)) := by positivity
      calc ((R.choose l : ℕ) : ℝ) * (B.choose l : ℕ) * (l : ℝ) ^ (3 * l) * (B : ℝ) ^ (3 * (R - l))
          ≤ (Real.exp 2 / 30 : ℝ) ^ l * (B : ℝ) ^ (3 * l) * (B : ℝ) ^ (3 * (R - l)) :=
            mul_le_mul_of_nonneg_right ht hB3
        _ = (Real.exp 2 / 30 : ℝ) ^ l * ((B : ℝ) ^ (3 * l) * (B : ℝ) ^ (3 * (R - l))) := by ring
    · push Not at hlR
      rw [Nat.choose_eq_zero_of_lt hlR]
      simp only [zero_mul, Nat.cast_zero]
      positivity
  have hsum := hcount.trans (sum_le_sum hterm)
  rw [← sum_mul] at hsum
  calc _ ≤ (∑ l ∈ Icc 2 h, (Real.exp 2 / 30 : ℝ) ^ l) * (B : ℝ) ^ (3 * R) := hsum
    _ < 9 / 100 * (B : ℝ) ^ (3 * R) :=
        mul_lt_mul_of_pos_right (sum_exp_two_div_lt h) hBpos

/-- **A uniformly drawn routing graph works with probability above `0.9`** (the compiler, on
the routing lemma: "a random graph has the required property for all lists at once
with probability above `0.9` at every size"). Premises: `β` is a nonempty finite type of
`B = card β` intermediate positions with decidable equality, `R` and `h` are natural numbers, and
`30 R h ≤ B²`. Conclusion: under the uniform law `unif` on the assignments
`nbr : Fin R → Fin 3 → β` (three independent uniform neighbours per bank position, repetitions
allowed), the event `HallTo h nbr` has probability above `9/10`. For such a graph `exists_assign`
gives, for every list of `h` distinct bank positions and injective source positions in `β`, an
assignment, the same graph serving all lists at once. -/
theorem unif_hallTo_gt (h : ℕ) [Nonempty β] (hB : 30 * R * h ≤ Fintype.card β ^ 2) :
    9 / 10 < (unif (Fin R → Fin 3 → β)).P {nbr | HallTo h nbr} := by
  set B := Fintype.card β with hBdef
  have hB1 : 1 ≤ B := Fintype.card_pos
  have hBpos : (0 : ℝ) < (B : ℝ) ^ (3 * R) := by positivity
  have hall : (Fintype.card (Fin R → Fin 3 → β) : ℝ) = (B : ℝ) ^ (3 * R) := by
    rw [Fintype.card_fun, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]
    push_cast
    rw [← pow_mul, mul_comm]
  have hP : (unif (Fin R → Fin 3 → β)).P {nbr | HallTo h nbr} =
      ((univ.filter fun nbr : Fin R → Fin 3 → β => HallTo h nbr).card : ℝ) /
        (B : ℝ) ^ (3 * R) := by
    rw [FinLaw.P_eq_sum, ← hall]
    simp only [unif, Set.mem_setOf_eq]
    rw [← sum_filter, sum_const, nsmul_eq_mul]
    ring
  have hsplit' : ((univ.filter fun nbr : Fin R → Fin 3 → β => HallTo h nbr).card : ℝ) +
      ((univ.filter fun nbr : Fin R → Fin 3 → β => ¬ HallTo h nbr).card : ℝ) =
        (B : ℝ) ^ (3 * R) := by
    rw [← hall, ← card_univ]
    exact_mod_cast card_filter_add_card_filter_not _
  have hlt := card_not_hallTo_lt (R := R) (β := β) h hB
  rw [hP, lt_div_iff₀ hBpos]
  linarith

end Count

/-- **The expected number of draws is at most two** (the compiler, on the routing lemma).
Premises: `β` is a nonempty finite type (in `Type`) of `B = card β` intermediate positions with
decidable equality, `R` and `h` are natural numbers, and `30 R h ≤ B²`. Draw independent uniform
assignments `nbr : Fin R → Fin 3 → β` (`attLaw (unif _)`) until one satisfies `HallTo h nbr`
(`firstAcc`). Conclusion: the draw number `D` of the first such graph (`D = j + 1` when
`firstAcc` returns the index `j`, among `j + 1` draws) has a mean
`∑_{j ≥ 0} (j + 1) P(D = j + 1)` that converges, and its sum is at most `2`. This is the Hall
stopping time; the compiler's test, assignments for the lists that occur, stops no later:
`hasSum_draws_le_two_of_hallTo`, `hasSum_assignDraws_le_two`. -/
theorem hasSum_hallDraws_le_two {R : ℕ} {β : Type} [Fintype β] [DecidableEq β] (h : ℕ)
    [Nonempty β] (hB : 30 * R * h ≤ Fintype.card β ^ 2) :
    ∃ D : ℝ, D ≤ 2 ∧ HasSum (fun j : ℕ => ((j : ℝ) + 1) *
      ∑ a, (attLaw (unif (Fin R → Fin 3 → β)) (j + 1)).P
        {x | firstAcc (HallTo h) (j + 1) x = some (j, a)}) D := by
  have hp := unif_hallTo_gt (R := R) (β := β) h hB
  have hp0 : 0 < (unif (Fin R → Fin 3 → β)).P {nbr | HallTo h nbr} := by linarith
  refine ⟨1 / (unif (Fin R → Fin 3 → β)).P {nbr | HallTo h nbr}, ?_,
    hasSum_draws _ (HallTo h) hp0⟩
  rw [div_le_iff₀ hp0]
  linarith

/-- **Any test passed by every Hall graph stops within two draws in expectation** (the compiler,
on the routing lemma: "so the expected number of draws is at most two").
Premises: `β` is a nonempty finite type (in `Type`) of `B = card β` intermediate positions with
decidable equality, `R` and `h` are natural numbers, `30 R h ≤ B²`, and `acc` is a decidable test
on the assignments `nbr : Fin R → Fin 3 → β` that holds for every `nbr` with `HallTo h nbr`.
Conclusion: drawing independent uniform assignments (`attLaw (unif _)`) until the first that
passes `acc` (`firstAcc acc`), the mean `∑_{j ≥ 0} (j + 1) P(D = j + 1)` of the draw number `D`
converges, and its sum is at most `2`. `acc := HallTo h` gives `hasSum_hallDraws_le_two`. -/
theorem hasSum_draws_le_two_of_hallTo {R : ℕ} {β : Type} [Fintype β] [DecidableEq β] (h : ℕ)
    [Nonempty β] (hB : 30 * R * h ≤ Fintype.card β ^ 2)
    (acc : (Fin R → Fin 3 → β) → Prop) [DecidablePred acc]
    (hacc : ∀ nbr, HallTo h nbr → acc nbr) :
    ∃ D : ℝ, D ≤ 2 ∧ HasSum (fun j : ℕ => ((j : ℝ) + 1) *
      ∑ a, (attLaw (unif (Fin R → Fin 3 → β)) (j + 1)).P
        {x | firstAcc acc (j + 1) x = some (j, a)}) D := by
  have hp := unif_hallTo_gt (R := R) (β := β) h hB
  have hmono : (unif (Fin R → Fin 3 → β)).P {nbr | HallTo h nbr} ≤
      (unif (Fin R → Fin 3 → β)).P {nbr | acc nbr} :=
    FinLaw.P_mono _ fun nbr hn => hacc nbr hn
  have hp0 : 0 < (unif (Fin R → Fin 3 → β)).P {nbr | acc nbr} := by linarith
  refine ⟨1 / (unif (Fin R → Fin 3 → β)).P {nbr | acc nbr}, ?_,
    hasSum_draws _ acc hp0⟩
  rw [div_le_iff₀ hp0]
  linarith

/-- **The draw-and-test of the compiler** (on the routing lemma: "draw the
three neighbours of each bank position at random and look for the required assignments by
bipartite matching, for the destination lists that actually occur ... so the expected number of
draws is at most two. A graph is used only after all its assignments have been found").
Premises: `β` is a nonempty finite type (in `Type`) of `B = card β` intermediate positions with
decidable equality, `R` and `h` are natural numbers, `30 R h ≤ B²`; `ι` is a finite type of
labels (one per value of a complete address); for every label `b`, `L b` is a list of `h`
distinct bank positions (`L b` injective) and `src b` are injective source positions in `β`.
Conclusion: drawing independent uniform assignments `nbr : Fin R → Fin 3 → β` until the first
graph with an assignment for every label `b` (a permutation `σ` of `β` and links `lk` with
`nbr (L b i) (lk i) = σ (src b i)` for all `i`, the conclusion of `exists_assign`), the mean
`∑_{j ≥ 0} (j + 1) P(D = j + 1)` of the draw number `D` converges, and its sum is at most `2`.
The premises `B = 2^k` and `h ≤ B` of part (a) of the routing lemma are not needed. -/
theorem hasSum_assignDraws_le_two {R : ℕ} {β : Type} [Fintype β] [DecidableEq β] (h : ℕ)
    [Nonempty β] (hB : 30 * R * h ≤ Fintype.card β ^ 2)
    {ι : Type*} [Fintype ι] (L : ι → Fin h → Fin R) (hL : ∀ a, Function.Injective (L a))
    (src : ι → Fin h → β) (hsrc : ∀ a, Function.Injective (src a)) :
    ∃ D : ℝ, D ≤ 2 ∧ HasSum (fun j : ℕ => ((j : ℝ) + 1) *
      ∑ a, (attLaw (unif (Fin R → Fin 3 → β)) (j + 1)).P
        {x | firstAcc (fun nbr : Fin R → Fin 3 → β => ∀ b : ι,
          ∃ (σ : Equiv.Perm β) (lk : Fin h → Fin 3), ∀ i, nbr (L b i) (lk i) = σ (src b i))
          (j + 1) x = some (j, a)}) D := by
  exact hasSum_draws_le_two_of_hallTo h hB _ fun nbr hn b =>
    exists_assign hn (src b) (hsrc b) (L b) (hL b)

end Bank

end Graded
