import GradedSynthesis.Bank.Batch
import GradedSynthesis.Prob.Accept

/-!
# Drawing the routing graphs (the public data of the compiler)

The compiler draws the routing graph of a bank event at random: three neighbours, uniformly and
independently, for every bank position, among the `2^k` intermediate positions. It then tests the
graph by finding the assignments of the occurring lists (bipartite matching,
`Bank.BatchW.Tests`), and redraws until the tests pass. A graph is used only after its tests have
passed, and the bank event is correct for **every** graph that passes them (`Bank.BatchW.Tests`
is the only hypothesis on the graph in `bank_event`, `bankTele_transfers` and the coded call).

* `graphLaw R k`: the uniform law on the graphs `Fin R → Fin 3 → (Fin k → Bool)`.
* `P_hall_ge`: a random graph satisfies Hall's condition up to `h` with probability at least
  `61/70` when `30 R h ≤ 4^k` (the counting argument for the random routing graph,
  `card_badG_le`).
* **`P_tests_ge`**: a random graph passes the tests of any bank (`IsBank m`) with probability at
  least `61/70`, in particular at least `1/2` (`P_tests_half`).
* **`E_draws_le`**: the expected number of draws until the tests pass, among at most `n` draws,
  is at most `70/61 < 2`.
* **`P_draws_fail`**: all of `n` independent draws fail with probability at most
  `(9/70)^n ≤ 2^{-n}`; the first accepted draw passes the tests (`acc_of_firstAcc`).

The construction with a cubic amplification step is described in docs/CUBIC_CONSTRUCTION.md.
-/

open Finset

namespace Graded

namespace Bank

/-- **The uniform law on the routing graphs** with three neighbours per bank position among the
`2^k` intermediate positions. -/
noncomputable def graphLaw (R k : ℕ) : FinLaw (Fin R → Fin 3 → (Fin k → Bool)) where
  w _ := 1 / Fintype.card (Fin R → Fin 3 → (Fin k → Bool))
  nonneg _ := by positivity
  sum_one := by
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    have : (Fintype.card (Fin R → Fin 3 → (Fin k → Bool)) : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.2 Fintype.card_ne_zero
    field_simp

/-- The probability of an event under the uniform law on graphs: its number of graphs over the
number of all graphs. -/
lemma graphLaw_w (R k : ℕ) (nbr : Fin R → Fin 3 → (Fin k → Bool)) :
    (graphLaw R k).w nbr = 1 / Fintype.card (Fin R → Fin 3 → (Fin k → Bool)) := rfl

lemma graphLaw_P (R k : ℕ) (s : Set (Fin R → Fin 3 → (Fin k → Bool))) [DecidablePred (· ∈ s)] :
    (graphLaw R k).P s = ((univ.filter (· ∈ s)).card : ℝ) /
      Fintype.card (Fin R → Fin 3 → (Fin k → Bool)) := by
  rw [FinLaw.P_eq_sum]
  simp_rw [graphLaw_w]
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one_div]

lemma card_bool_fun_sq (k : ℕ) : Fintype.card (Fin k → Bool) ^ 2 = 4 ^ k := by
  rw [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin, ← pow_mul, mul_comm, pow_mul]
  norm_num

/-- **A random graph fails Hall's condition with probability at most `9/70`** when
`30 R h ≤ 4^k` (the counting argument for the random routing graph). -/
theorem P_not_hall_le (R h k : ℕ) (hk : 30 * R * h ≤ 4 ^ k) :
    (graphLaw R k).P {nbr | ¬ HallTo h nbr} ≤ 9 / 70 := by
  classical
  have hB : 30 * R * h ≤ Fintype.card (Fin k → Bool) ^ 2 := by rw [card_bool_fun_sq]; exact hk
  have h1 := card_badG_le (R := R) (β := Fin k → Bool) h hB
  have e : (univ.filter (· ∈ {nbr : Fin R → Fin 3 → (Fin k → Bool) | ¬ HallTo h nbr})) =
      badG (R := R) (β := Fin k → Bool) h := by
    ext nbr
    unfold badG
    simp
  rw [graphLaw_P, e]
  have hpos : (0 : ℝ) < Fintype.card (Fin R → Fin 3 → (Fin k → Bool)) := by
    exact_mod_cast Fintype.card_pos
  rw [div_le_iff₀ hpos]
  exact h1

/-- **A random graph satisfies Hall's condition with probability at least `61/70`** when
`30 R h ≤ 4^k`. -/
theorem P_hall_ge (R h k : ℕ) (hk : 30 * R * h ≤ 4 ^ k) :
    61 / 70 ≤ (graphLaw R k).P {nbr | HallTo h nbr} := by
  have h1 := P_not_hall_le R h k hk
  have h2 := FinLaw.P_compl_eq (graphLaw R k) (HallTo h)
  linarith

/-- The value of the first accepted attempt is accepted. -/
lemma acc_of_firstAcc {Ω : Type} [Fintype Ω] (acc : Ω → Prop) [DecidablePred acc] :
    ∀ (n : ℕ) (a : Att Ω n) (p : ℕ × Ω), firstAcc acc n a = some p → acc p.2
  | 0, _, p, h => by simp [firstAcc] at h
  | n + 1, a, p, h => by
    simp only [firstAcc] at h
    split_ifs at h with h1
    · cases h; exact h1
    · obtain ⟨q, hq, rfl⟩ := Option.map_eq_some_iff.1 h
      exact acc_of_firstAcc acc n a.2 q hq

/-- The router of a drawn graph. -/
abbrev Router.ofGraph {R h k : ℕ} (hh : h ≤ 2 ^ k) (nbr : Fin R → Fin 3 → (Fin k → Bool)) :
    Router R h :=
  ⟨k, nbr, hh⟩

namespace BatchW

variable {M R h : ℕ}

noncomputable instance (m : Fin M → Fin h → Fin R × Fin R) (rt : Router R h) :
    Decidable (Tests m rt) :=
  Classical.dec _

/-- The tested property of a drawn graph: it passes the routing tests of the bank `m`. -/
def GraphOK {k : ℕ} (m : Fin M → Fin h → Fin R × Fin R) (hh : h ≤ 2 ^ k)
    (nbr : Fin R → Fin 3 → (Fin k → Bool)) : Prop :=
  Tests m (Router.ofGraph hh nbr)

noncomputable instance {k : ℕ} (m : Fin M → Fin h → Fin R × Fin R) (hh : h ≤ 2 ^ k) :
    DecidablePred (GraphOK m hh) :=
  fun _ => Classical.dec _

/-- **A random graph passes the routing tests of a bank with probability at least `61/70`**
(the counting argument: `30 R h ≤ 4^k` for `h` tiles per bank and `2^k` intermediate positions). -/
theorem P_tests_ge {k : ℕ} (m : Fin M → Fin h → Fin R × Fin R) (hm : IsBank m)
    (hk : 30 * R * h ≤ 4 ^ k) (hh : h ≤ 2 ^ k) :
    61 / 70 ≤ (graphLaw R k).P {nbr | GraphOK m hh nbr} := by
  refine (P_hall_ge R h k hk).trans (FinLaw.P_mono _ fun nbr hn => ?_)
  exact tests_of_hall m (Router.ofGraph hh nbr) hm hn

/-- **A random graph passes the routing tests with probability at least `1/2`.** -/
theorem P_tests_half {k : ℕ} (m : Fin M → Fin h → Fin R × Fin R) (hm : IsBank m)
    (hk : 30 * R * h ≤ 4 ^ k) (hh : h ≤ 2 ^ k) :
    1 / 2 ≤ (graphLaw R k).P {nbr | GraphOK m hh nbr} :=
  le_trans (by norm_num) (P_tests_ge m hm hk hh)

/-- **The expected number of draws** until a graph passes the tests, among at most `n`
independent draws, is at most `70/61` (below `2`). -/
theorem E_draws_le {k : ℕ} (m : Fin M → Fin h → Fin R × Fin R) (hm : IsBank m)
    (hk : 30 * R * h ≤ 4 ^ k) (hh : h ≤ 2 ^ k) (n : ℕ) :
    (attLaw (graphLaw R k) n).E (retryCost (fun _ => 1) (GraphOK m hh) n) ≤ 70 / 61 := by
  have hp := P_tests_ge m hm hk hh
  have hpos : 0 < (graphLaw R k).P {nbr | GraphOK m hh nbr} := lt_of_lt_of_le (by norm_num) hp
  refine (E_attempts_le (graphLaw R k) (GraphOK m hh) hpos n).trans ?_
  rw [div_le_div_iff₀ hpos (by norm_num)]
  linarith

/-- **All of `n` independent draws fail the tests with probability at most `(9/70)^n`**, in
particular at most `2^{-n}`. -/
theorem P_draws_fail {k : ℕ} (m : Fin M → Fin h → Fin R × Fin R) (hm : IsBank m)
    (hk : 30 * R * h ≤ 4 ^ k) (hh : h ≤ 2 ^ k) (n : ℕ) :
    (attLaw (graphLaw R k) n).P {x | firstAcc (GraphOK m hh) n x = none} ≤ (9 / 70) ^ n ∧
      (9 / 70 : ℝ) ^ n ≤ (1 / 2) ^ n := by
  refine ⟨?_, pow_le_pow_left₀ (by norm_num) (by norm_num) n⟩
  rw [P_firstAcc_none]
  have hp := P_tests_ge m hm hk hh
  have hc := FinLaw.P_compl_eq (graphLaw R k) (GraphOK m hh)
  refine pow_le_pow_left₀ (FinLaw.P_nonneg _ _) ?_ n
  linarith

end BatchW

end Bank

end Graded
