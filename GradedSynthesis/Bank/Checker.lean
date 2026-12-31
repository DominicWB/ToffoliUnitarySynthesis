import GradedSynthesis.Bank.RouteDraw

/-!
# The routing checker of a bank (the routing checks of the compiler, Section 8)

The compiler tests a drawn routing graph by bipartite matching on the two destination lists of
every alternative of the bank, and keeps the links that it finds:

* `Router.check rt ℓ` (`Route.lean`): the routing checker of one list (`Matching.solve` on the
  neighbours of the destinations); `check_isSome_iff`: it succeeds iff the list has the tested
  property (`Router.Asg`); `check_spec`: the returned links have pairwise distinct neighbours.
  The routing circuit uses these links (`Router.lk`);
* **`BatchW.checkBank m rt`**: the checker of a bank, the links of both lists of every
  alternative; **`checkBank_isSome_iff`**: it succeeds iff the graph passes the tests of the bank
  (`Tests`); **`graphOK_iff_check`**: a drawn graph is accepted (`GraphOK`) iff the checker
  succeeds on it; `checkBank_spec`: the returned links are valid;
* the cost model: **`checkOps M h = 2 M solveOps h`** elementary operations (`≤ 60 M (h + 1)^4`),
  on words of `wordBits k h = k + ⌈log₂ h⌉ + 2` bits (positions and indices): `checkBits`;
* **`E_checkCost_le`**: the expected checker cost of the draws of one bank, up to the first
  accepted graph (among at most `n`), is at most `70/61` times the cost of one check
  (`E_draws_le`).

Section, lemma and equation numbers in this module refer to the paper; the construction with a
cubic amplification step is described in docs/CUBIC_CONSTRUCTION.md.
-/

open Finset

namespace Graded

namespace Bank

set_option linter.unusedSectionVars false


namespace BatchW

variable {M R h : ℕ}

/-- **The routing checker of a bank**: bipartite matching on both destination lists of every
alternative; the links of all of them, or `none` if some list fails. -/
def checkBank (m : Fin M → Fin h → Fin R × Fin R) (rt : Router R h) :
    Option (Fin M → (Fin h → Fin 3) × (Fin h → Fin 3)) :=
  if hall : ∀ a, (rt.check (lstL m a)).isSome ∧ (rt.check (lstR m a)).isSome then
    some fun a => ((rt.check (lstL m a)).get (hall a).1, (rt.check (lstR m a)).get (hall a).2)
  else none

/-- **The bank checker succeeds iff the graph passes the tests of the bank.** -/
theorem checkBank_isSome_iff (m : Fin M → Fin h → Fin R × Fin R) (rt : Router R h) :
    (checkBank m rt).isSome ↔ Tests m rt := by
  unfold checkBank Tests
  constructor
  · intro hs a
    by_cases hall : ∀ a, (rt.check (lstL m a)).isSome ∧ (rt.check (lstR m a)).isSome
    · exact ⟨(rt.check_isSome_iff _).1 (hall a).1, (rt.check_isSome_iff _).1 (hall a).2⟩
    · rw [dif_neg hall] at hs
      exact absurd hs (by simp)
  · intro ht
    have hall : ∀ a, (rt.check (lstL m a)).isSome ∧ (rt.check (lstR m a)).isSome := fun a =>
      ⟨(rt.check_isSome_iff _).2 (ht a).1, (rt.check_isSome_iff _).2 (ht a).2⟩
    rw [dif_pos hall]
    rfl

/-- **The links returned by the bank checker are valid** for both lists of every alternative. -/
theorem checkBank_spec {m : Fin M → Fin h → Fin R × Fin R} {rt : Router R h}
    {asg : Fin M → (Fin h → Fin 3) × (Fin h → Fin 3)} (hc : checkBank m rt = some asg) (a : Fin M) :
    Function.Injective (fun j => rt.nbr (lstL m a j) ((asg a).1 j)) ∧
      Function.Injective (fun j => rt.nbr (lstR m a j) ((asg a).2 j)) := by
  unfold checkBank at hc
  by_cases hall : ∀ a, (rt.check (lstL m a)).isSome ∧ (rt.check (lstR m a)).isSome
  · rw [dif_pos hall] at hc
    simp only [Option.some.injEq] at hc
    subst hc
    exact ⟨rt.check_spec (Option.some_get _).symm, rt.check_spec (Option.some_get _).symm⟩
  · rw [dif_neg hall] at hc
    cases hc

/-- **A drawn graph is accepted iff the checker succeeds on it.** -/
theorem graphOK_iff_check {k : ℕ} (m : Fin M → Fin h → Fin R × Fin R) (hh : h ≤ 2 ^ k)
    (nbr : Fin R → Fin 3 → (Fin k → Bool)) :
    GraphOK m hh nbr ↔ (checkBank m (Router.ofGraph hh nbr)).isSome :=
  (checkBank_isSome_iff m _).symm

/-! ### The cost of the checker -/

/-- **Elementary operations of the bank checker**: the checker on two lists per alternative. -/
def checkOps (M h : ℕ) : ℕ := 2 * M * Matching.solveOps h

/-- The size of the words of the operations: positions (`k` bits) and destination and link
indices. -/
def wordBits (k h : ℕ) : ℕ := k + Nat.clog 2 h + 2

/-- **The bit cost of the bank checker.** -/
def checkBits (M h k : ℕ) : ℕ := checkOps M h * wordBits k h

lemma checkOps_le (M h : ℕ) : checkOps M h ≤ 60 * M * (h + 1) ^ 4 := by
  unfold checkOps
  have := Matching.solveOps_le h
  nlinarith

lemma clog_le_self (h : ℕ) : Nat.clog 2 h ≤ h := by
  rcases Nat.lt_or_ge h 2 with hh | hh
  · rw [Nat.clog_of_right_le_one (by omega)]; omega
  · exact (Nat.clog_le_of_le_pow (Nat.lt_two_pow_self).le)

/-- **The bit cost of the bank checker is polynomial**: `60 M (h + 1)^4 (k + h + 2)`. -/
lemma checkBits_le (M h k : ℕ) : checkBits M h k ≤ 60 * M * (h + 1) ^ 4 * (k + h + 2) := by
  unfold checkBits wordBits
  have h1 := checkOps_le M h
  have h2 := clog_le_self h
  calc checkOps M h * (k + Nat.clog 2 h + 2) ≤ 60 * M * (h + 1) ^ 4 * (k + h + 2) :=
        Nat.mul_le_mul h1 (by omega)
    _ = _ := rfl

/-! ### The expected cost of the checks of one bank -/

lemma retryCost_const {Ω : Type} (acc : Ω → Prop) [DecidablePred acc] (c : ℝ) :
    ∀ (n : ℕ) (x : Att Ω n),
      retryCost (fun _ => c) acc n x = c * retryCost (fun _ => 1) acc n x
  | 0, _ => by simp [retryCost]
  | n + 1, x => by
    simp only [retryCost]
    rw [retryCost_const acc c n x.2]
    split_ifs <;> ring

/-- **The expected cost of the checks of one bank**, up to the first accepted graph (among at most
`n` draws), is at most `70/61` times the cost of one check. -/
theorem E_checkCost_le {k : ℕ} (m : Fin M → Fin h → Fin R × Fin R) (hm : IsBank m)
    (hk : 30 * R * h ≤ 4 ^ k) (hh : h ≤ 2 ^ k) (n : ℕ) {c : ℝ} (hc : 0 ≤ c) :
    (attLaw (graphLaw R k) n).E (retryCost (fun _ => c) (GraphOK m hh) n) ≤ 70 / 61 * c := by
  have e : (attLaw (graphLaw R k) n).E (retryCost (fun _ => c) (GraphOK m hh) n) =
      c * (attLaw (graphLaw R k) n).E (retryCost (fun _ => 1) (GraphOK m hh) n) := by
    rw [← FinLaw.E_const_mul]
    congr 1
    funext x
    exact retryCost_const _ c n x
  rw [e]
  have := E_draws_le m hm hk hh n
  nlinarith

end BatchW

end Bank

end Graded
