import Mathlib.Data.List.Range
import Mathlib.Tactic

/-!
# First successful candidates

Deterministic searches return the first candidate, in a fixed order, at which a test succeeds.

* `firstNat f n`: the first `i < n` with `f i = some _`, with its value (`List.findSome?` over
  `List.range n`). `firstNat_spec`: a returned value comes from some `i < n` with `f i = some b`;
  `firstNat_le`: if `f i₀` is `some` for some `i₀ < n`, the search returns a value from an index
  `i ≤ i₀`.
* `firstR f lo n`: the same over the sizes `R = lo, lo + 1, …, lo + n - 1` for a family `f R`
  whose values depend on `R` (a dependent pair `⟨R, b⟩`); `firstR_spec`, `firstR_le`.
-/

namespace Graded

namespace BankD

/-- **The first `i < n` with `f i = some b`**, with `b`. -/
def firstNat {β : Type*} (f : ℕ → Option β) (n : ℕ) : Option β := (List.range n).findSome? f

/-- A value returned by `firstNat` is `f i` for some `i < n`. -/
theorem firstNat_spec {β : Type*} {f : ℕ → Option β} {n : ℕ} {b : β}
    (h : firstNat f n = some b) : ∃ i < n, f i = some b := by
  obtain ⟨i, hi, hb⟩ := List.exists_of_findSome?_eq_some h
  exact ⟨i, List.mem_range.mp hi, hb⟩

/-- **Minimality**: if `f i₀` is `some` for some `i₀ < n`, then `firstNat` returns `f i` for some
`i ≤ i₀`. -/
theorem firstNat_le {β : Type*} {f : ℕ → Option β} {n i₀ : ℕ} (hi₀ : i₀ < n)
    (hs : (f i₀).isSome) : ∃ i ≤ i₀, ∃ b, firstNat f n = some b ∧ f i = some b := by
  have hsome : (firstNat f n).isSome := by
    unfold firstNat
    rw [List.findSome?_isSome_iff]
    exact ⟨i₀, List.mem_range.mpr hi₀, hs⟩
  obtain ⟨b, hb⟩ := Option.isSome_iff_exists.mp hsome
  obtain ⟨l₁, a, l₂, hl, ha, hnone⟩ := List.findSome?_eq_some_iff.mp hb
  have hmem : a ∈ List.range n := by rw [hl]; simp
  -- the indices before `a` are `0, …, a - 1`
  have hl₁ : l₁ = List.range a := by
    have hlen : l₁.length = a := by
      have h1 : (List.range n)[l₁.length]? = some a := by
        rw [hl]; simp
      rw [List.getElem?_range (by
        have : l₁.length < (List.range n).length := by
          rw [hl]; simp
        simpa using this)] at h1
      exact Option.some.inj h1
    have : l₁ = (List.range n).take l₁.length := by rw [hl]; simp
    rw [this, hlen, List.take_range, min_eq_left (le_of_lt (List.mem_range.mp hmem))]
  refine ⟨a, ?_, b, hb, ha⟩
  by_contra hlt
  push Not at hlt
  have := hnone i₀ (by rw [hl₁]; exact List.mem_range.mpr hlt)
  rw [this] at hs
  exact absurd hs (by simp)

/-- **The first size `R = lo + i`, `i < n`, at which `f R` is `some`**, with the size. -/
def firstR {β : ℕ → Type*} (f : (R : ℕ) → Option (β R)) (lo n : ℕ) : Option (Σ R, β R) :=
  firstNat (fun i => (f (lo + i)).map fun b => ⟨lo + i, b⟩) n

/-- A value returned by `firstR` is `⟨R, b⟩` with `lo ≤ R < lo + n` and `f R = some b`. -/
theorem firstR_spec {β : ℕ → Type*} {f : (R : ℕ) → Option (β R)} {lo n : ℕ} {x : Σ R, β R}
    (h : firstR f lo n = some x) : lo ≤ x.1 ∧ x.1 < lo + n ∧ f x.1 = some x.2 := by
  obtain ⟨i, hi, hb⟩ := firstNat_spec h
  obtain ⟨b, hfb, rfl⟩ := Option.map_eq_some_iff.mp hb
  exact ⟨by simp, by simp; omega, hfb⟩

/-- **Minimality of the size**: if `f R₀` is `some` for some `lo ≤ R₀ < lo + n`, then `firstR`
returns a size `R ≤ R₀`. -/
theorem firstR_le {β : ℕ → Type*} {f : (R : ℕ) → Option (β R)} {lo n R₀ : ℕ} (h1 : lo ≤ R₀)
    (h2 : R₀ < lo + n) (hs : (f R₀).isSome) :
    ∃ x, firstR f lo n = some x ∧ x.1 ≤ R₀ := by
  have hs' : ((f (lo + (R₀ - lo))).map fun b => (⟨lo + (R₀ - lo), b⟩ : Σ R, β R)).isSome := by
    rw [Option.isSome_map, show lo + (R₀ - lo) = R₀ by omega]
    exact hs
  obtain ⟨i, hi, b, hb, hfb⟩ := firstNat_le
    (f := fun i => (f (lo + i)).map fun b => (⟨lo + i, b⟩ : Σ R, β R))
    (show R₀ - lo < n by omega) hs'
  refine ⟨b, hb, ?_⟩
  obtain ⟨c, -, rfl⟩ := Option.map_eq_some_iff.mp hfb
  show lo + i ≤ R₀
  omega

end BankD

end Graded
