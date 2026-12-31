import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.Module.Basic
import Mathlib.Tactic

/-!
# The exact first-one selector (Section 9.2)

For a string `s ∈ {0,1}^P`, `firstOne P s` is the position of the first `1` (indexed from `0`),
or `P` if there is none. Under uniform coins the position `q < P` occurs with probability
`2^{-q-1}` and `P` with probability `2^{-P}`. We state this as the exact counting identity
`∑_s f (firstOne P s) = ∑_{q<P} 2^{P-q-1} • f q + f P`.
-/

namespace Graded

/-- Position of the first `true` among `s 0, s 1, …`, or `P` if all are `false`. -/
def firstOne : (P : ℕ) → (Fin P → Bool) → ℕ
  | 0, _ => 0
  | P + 1, s => if s 0 then 0 else firstOne P (Fin.tail s) + 1

lemma firstOne_le (P : ℕ) (s : Fin P → Bool) : firstOne P s ≤ P := by
  induction P with
  | zero => simp [firstOne]
  | succ P ih =>
    simp only [firstOne]
    split_ifs
    · omega
    · have := ih (Fin.tail s); omega

/-- Characterisation of `firstOne` through the prefix condition. -/
lemma firstOne_eq_iff (P : ℕ) (s : Fin P → Bool) (q : ℕ) :
    firstOne P s = q ↔
      q ≤ P ∧ (∀ i : Fin P, i.val < q → s i = false) ∧ (∀ h : q < P, s ⟨q, h⟩ = true) := by
  induction P generalizing q with
  | zero =>
    simp only [firstOne]
    constructor
    · rintro rfl; exact ⟨le_refl _, fun i => i.elim0, fun h => absurd h (lt_irrefl _)⟩
    · rintro ⟨h, -, -⟩; omega
  | succ P ih =>
    simp only [firstOne]
    by_cases h0 : s 0 = true
    · rw [if_pos h0]
      constructor
      · rintro rfl
        exact ⟨Nat.zero_le _, fun i hi => absurd hi (Nat.not_lt_zero _), fun _ => h0⟩
      · rintro ⟨-, h1, -⟩
        by_contra hq
        have := h1 0 (Nat.pos_of_ne_zero (Ne.symm hq))
        rw [h0] at this; exact Bool.noConfusion this
    · rw [if_neg h0]
      cases q with
      | zero =>
        constructor
        · intro h; omega
        · rintro ⟨-, -, h2⟩
          exact absurd (h2 (Nat.succ_pos _)) h0
      | succ q =>
        rw [Nat.add_right_cancel_iff, ih (Fin.tail s) q]
        constructor
        · rintro ⟨h1, h2, h3⟩
          refine ⟨by omega, fun i hi => ?_, fun h => ?_⟩
          · cases i using Fin.cases with
            | zero => simpa using h0
            | succ i => exact h2 i (by simpa using hi)
          · exact h3 (by omega)
        · rintro ⟨h1, h2, h3⟩
          refine ⟨by omega, fun i hi => h2 i.succ (by simpa using hi), fun h => ?_⟩
          exact h3 (by omega)

lemma firstOne_cons_true (P : ℕ) (s : Fin P → Bool) : firstOne (P + 1) (Fin.cons true s) = 0 := by
  simp [firstOne]

lemma firstOne_cons_false (P : ℕ) (s : Fin P → Bool) :
    firstOne (P + 1) (Fin.cons false s) = firstOne P s + 1 := by
  simp [firstOne, Fin.tail_cons]

/-- Exact dyadic counting: `∑_s f (q(s)) = ∑_{q<P} 2^{P-q-1} • f q + f P`. -/
theorem sum_firstOne {M : Type*} [AddCommMonoid M] (P : ℕ) (f : ℕ → M) :
    ∑ s : Fin P → Bool, f (firstOne P s) =
      ∑ q ∈ Finset.range P, 2 ^ (P - q - 1) • f q + f P := by
  induction P generalizing f with
  | zero => simp [firstOne]
  | succ P ih =>
    rw [← (Fin.consEquiv (fun _ : Fin (P + 1) => Bool)).sum_comp]
    rw [Fintype.sum_prod_type, Fintype.sum_bool]
    have hce : ∀ (b : Bool) (y : Fin P → Bool),
        (Fin.consEquiv (fun _ : Fin (P + 1) => Bool)) (b, y) = Fin.cons b y := fun _ _ => rfl
    simp only [hce, firstOne_cons_true, firstOne_cons_false]
    rw [ih (fun q => f (q + 1)), Finset.sum_const, Finset.card_univ, Fintype.card_fun,
      Fintype.card_bool, Fintype.card_fin]
    rw [Finset.sum_range_succ']
    simp only [Nat.sub_zero, Nat.add_sub_cancel]
    have : ∀ q ∈ Finset.range P, 2 ^ (P + 1 - (q + 1) - 1) • f (q + 1) =
        2 ^ (P - q - 1) • f (q + 1) := by
      intro q _
      congr 2
      omega
    rw [Finset.sum_congr rfl this]
    abel

end Graded
