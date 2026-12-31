import GradedSynthesis.BankD.Bank
import GradedSynthesis.BankD.Router
import GradedSynthesis.BankD.First

/-!
# The deterministic search for the bank of Lemma 6.2

For `M` groups of `h` tiles, the search tries the sizes `R = ⌈√(Mh)⌉, …, 2⌈√(Mh)⌉` in increasing
order and, for each size, the dimensions `d = 1, …, ⌊log₂(Mh)⌋ + 1` and thresholds
`T = 0, …, d q²` of the lattice-sphere construction (`bankD`), and returns the first bank found.

* `ceilSqrt n`: `⌈√n⌉`, computed from `Nat.sqrt` (`le_ceilSqrt`, `ceilSqrt_le`).
* `searchBank q M h`: the search; `searchBank_spec`: a returned bank is a bank whose groups have
  their tiles in distinct bins, of size `⌈√(Mh)⌉ ≤ R ≤ 2⌈√(Mh)⌉`;
* `searchBank_le`: if some parameters `(d, T, R)` in the searched ranges satisfy `H1` and `H2`,
  the search returns a bank of size at most `R`.
-/

namespace Graded

namespace BankD

open Bank

/-- `⌈√n⌉`. -/
def ceilSqrt (n : ℕ) : ℕ := if Nat.sqrt n * Nat.sqrt n = n then Nat.sqrt n else Nat.sqrt n + 1

/-- `√n ≤ ⌈√n⌉`. -/
lemma le_ceilSqrt (n : ℕ) : Real.sqrt n ≤ ceilSqrt n := by
  unfold ceilSqrt
  split_ifs with h
  · rw [show (n : ℝ) = ((Nat.sqrt n : ℕ) : ℝ) * (Nat.sqrt n : ℕ) by exact_mod_cast h.symm]
    rw [Real.sqrt_mul_self (by positivity)]
  · rw [Real.sqrt_le_left (by positivity)]
    have := Nat.lt_succ_sqrt n
    have h2 : n ≤ (Nat.sqrt n + 1) ^ 2 := by rw [sq]; exact this.le
    push_cast
    exact_mod_cast h2

/-- `⌈√n⌉ ≤ √n + 1`. -/
lemma ceilSqrt_le (n : ℕ) : (ceilSqrt n : ℝ) ≤ Real.sqrt n + 1 := by
  have h1 : (Nat.sqrt n : ℝ) ≤ Real.sqrt n := by
    rw [Real.le_sqrt (by positivity) (by positivity)]
    have h3 : Nat.sqrt n ^ 2 ≤ n := by rw [sq]; exact Nat.sqrt_le n
    exact_mod_cast h3
  unfold ceilSqrt
  split_ifs <;> push_cast <;> linarith

/-- `⌈√n⌉ ≤ R` for every natural `R ≥ √n`. -/
lemma ceilSqrt_le_of {n R : ℕ} (hR : Real.sqrt n ≤ R) : ceilSqrt n ≤ R := by
  have hnR : n ≤ R * R := by
    have h1 : (n : ℝ) ≤ (R : ℝ) * R := by
      have := Real.sqrt_le_sqrt (le_refl (n : ℝ))
      calc (n : ℝ) = Real.sqrt n * Real.sqrt n := (Real.mul_self_sqrt (by positivity)).symm
        _ ≤ (R : ℝ) * R := mul_le_mul hR hR (by positivity) (by positivity)
    exact_mod_cast h1
  have hs : Nat.sqrt n ≤ R := (Nat.sqrt_le_sqrt hnR).trans (Nat.sqrt_eq R).le
  unfold ceilSqrt
  split_ifs with h
  · exact hs
  · by_contra hc
    have hRs : R ≤ Nat.sqrt n := by omega
    have h2 : R * R ≤ Nat.sqrt n * Nat.sqrt n := Nat.mul_le_mul hRs hRs
    have h3 := Nat.sqrt_le n
    exact h (le_antisymm h3 (hnR.trans h2))

/-- The bank found at size `R`: the first `(d, T)` with `1 ≤ d ≤ D`, `0 ≤ T ≤ d q²` for which
`bankD` succeeds. -/
def atR (q D M h R : ℕ) : Option (Fin M → Fin h → Fin R × Fin R) :=
  firstNat (fun j => firstNat (fun t => bankD q (j + 1) (t : ℤ) R M h) ((j + 1) * q ^ 2 + 1)) D

/-- **The deterministic search for the bank of Lemma 6.2.** -/
def searchBank (q M h : ℕ) : Option (Σ R, Fin M → Fin h → Fin R × Fin R) :=
  firstR (atR q (Nat.log 2 (M * h) + 1) M h) (ceilSqrt (M * h)) (ceilSqrt (M * h) + 1)

lemma atR_spec {q D M h R : ℕ} {m : Fin M → Fin h → Fin R × Fin R} (hm : atR q D M h R = some m) :
    IsBank m ∧ BinsDistinct m := by
  obtain ⟨j, -, hj⟩ := firstNat_spec hm
  obtain ⟨t, -, ht⟩ := firstNat_spec hj
  exact bankD_some_spec ht

/-- **A returned bank** is a bank with distinct bins, of size between `⌈√(Mh)⌉` and
`2⌈√(Mh)⌉`. -/
theorem searchBank_spec {q M h : ℕ} {x : Σ R, Fin M → Fin h → Fin R × Fin R}
    (hx : searchBank q M h = some x) :
    IsBank x.2 ∧ BinsDistinct x.2 ∧ ceilSqrt (M * h) ≤ x.1 ∧ x.1 ≤ 2 * ceilSqrt (M * h) := by
  obtain ⟨h1, h2, h3⟩ := firstR_spec hx
  exact ⟨(atR_spec h3).1, (atR_spec h3).2, h1, by omega⟩

/-- **The search succeeds within the size of any admissible parameters**: if `(d, T, R)` in the
searched ranges satisfy `H1` and `H2`, the search returns a bank of size at most `R`. -/
theorem searchBank_le {q M h d R : ℕ} {T : ℤ} (hh : 0 < h) (hd : 1 ≤ d)
    (hdD : d ≤ Nat.log 2 (M * h) + 1) (hT0 : 0 ≤ T) (hTq : T ≤ d * q ^ 2)
    (hR1 : ceilSqrt (M * h) ≤ R) (hR2 : R ≤ 2 * ceilSqrt (M * h))
    (hH1 : H1 q d R) (hH2 : H2 q d T R M h) :
    ∃ x, searchBank q M h = some x ∧ x.1 ≤ R := by
  obtain ⟨m, hm, -⟩ := bankD_spec hH1 hH2 hh
  have hsome : (atR q (Nat.log 2 (M * h) + 1) M h R).isSome := by
    unfold atR firstNat
    rw [List.findSome?_isSome_iff]
    refine ⟨d - 1, List.mem_range.mpr (by omega), ?_⟩
    rw [List.findSome?_isSome_iff]
    refine ⟨T.toNat, List.mem_range.mpr ?_, ?_⟩
    · have : (T.toNat : ℤ) ≤ ((d - 1 + 1) * q ^ 2 : ℕ) := by
        rw [Int.toNat_of_nonneg hT0, show d - 1 + 1 = d by omega]; exact_mod_cast hTq
      omega
    · rw [show d - 1 + 1 = d by omega, Int.toNat_of_nonneg hT0, hm]; rfl
  exact firstR_le hR1 (by omega) hsome

end BankD

end Graded
