import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-!
# Polynomially bounded functions

`PolyB sz f`: `f i ≤ C (sz i + 1)^k` for all `i`, for some constants `C, k`. The closure rules
(constants, the size, sums, products, fixed powers, maxima, truncated differences, monotonicity)
and the tactic `polyb`, which closes a goal `PolyB sz (fun i => e i)` for an expression `e` built
from hypotheses by these rules.
-/

namespace Graded

namespace Exec

/-- **Polynomially bounded** in the size `sz`: `f i ≤ C (sz i + 1)^k` for all `i`. -/
def PolyB {ι : Type*} (sz : ι → ℕ) (f : ι → ℕ) : Prop :=
  ∃ C k : ℕ, ∀ i, f i ≤ C * (sz i + 1) ^ k

namespace PolyB

variable {ι : Type*} {sz : ι → ℕ} {f g : ι → ℕ}

lemma mono (hg : PolyB sz g) (h : ∀ i, f i ≤ g i) : PolyB sz f := by
  obtain ⟨C, k, hC⟩ := hg
  exact ⟨C, k, fun i => (h i).trans (hC i)⟩

lemma const (c : ℕ) : PolyB sz fun _ => c := ⟨c, 0, fun _ => by simp⟩

lemma self : PolyB sz sz := ⟨1, 1, fun _ => by simp⟩

lemma add (hf : PolyB sz f) (hg : PolyB sz g) : PolyB sz fun i => f i + g i := by
  obtain ⟨C₁, k₁, h₁⟩ := hf
  obtain ⟨C₂, k₂, h₂⟩ := hg
  refine ⟨C₁ + C₂, k₁ + k₂, fun i => ?_⟩
  have e1 : (sz i + 1) ^ k₁ ≤ (sz i + 1) ^ (k₁ + k₂) :=
    Nat.pow_le_pow_right (Nat.succ_pos _) (Nat.le_add_right _ _)
  have e2 : (sz i + 1) ^ k₂ ≤ (sz i + 1) ^ (k₁ + k₂) :=
    Nat.pow_le_pow_right (Nat.succ_pos _) (Nat.le_add_left _ _)
  calc f i + g i ≤ C₁ * (sz i + 1) ^ k₁ + C₂ * (sz i + 1) ^ k₂ := Nat.add_le_add (h₁ i) (h₂ i)
    _ ≤ C₁ * (sz i + 1) ^ (k₁ + k₂) + C₂ * (sz i + 1) ^ (k₁ + k₂) :=
      Nat.add_le_add (Nat.mul_le_mul_left _ e1) (Nat.mul_le_mul_left _ e2)
    _ = (C₁ + C₂) * (sz i + 1) ^ (k₁ + k₂) := by ring

lemma mul (hf : PolyB sz f) (hg : PolyB sz g) : PolyB sz fun i => f i * g i := by
  obtain ⟨C₁, k₁, h₁⟩ := hf
  obtain ⟨C₂, k₂, h₂⟩ := hg
  refine ⟨C₁ * C₂, k₁ + k₂, fun i => ?_⟩
  calc f i * g i ≤ (C₁ * (sz i + 1) ^ k₁) * (C₂ * (sz i + 1) ^ k₂) :=
        Nat.mul_le_mul (h₁ i) (h₂ i)
    _ = C₁ * C₂ * (sz i + 1) ^ (k₁ + k₂) := by ring

lemma pow (hf : PolyB sz f) (m : ℕ) : PolyB sz fun i => f i ^ m := by
  obtain ⟨C, k, h⟩ := hf
  refine ⟨C ^ m, k * m, fun i => ?_⟩
  calc f i ^ m ≤ (C * (sz i + 1) ^ k) ^ m := Nat.pow_le_pow_left (h i) m
    _ = C ^ m * (sz i + 1) ^ (k * m) := by rw [mul_pow, pow_mul]

lemma max (hf : PolyB sz f) (hg : PolyB sz g) : PolyB sz fun i => Max.max (f i) (g i) :=
  (hf.add hg).mono fun _ => max_le (Nat.le_add_right _ _) (Nat.le_add_left _ _)

lemma sub (hf : PolyB sz f) (g : ι → ℕ) : PolyB sz fun i => f i - g i :=
  hf.mono fun _ => Nat.sub_le _ _

/-- The real form of the bound. -/
lemma real (hf : PolyB sz f) : ∃ C k : ℕ, ∀ i, (f i : ℝ) ≤ C * ((sz i : ℝ) + 1) ^ k := by
  obtain ⟨C, k, h⟩ := hf
  exact ⟨C, k, fun i => by exact_mod_cast h i⟩

end PolyB

/-- **Close a `PolyB` goal** from the hypotheses by the closure rules (hypotheses first, then
constants, powers, sums, products, maxima and truncated differences), matching syntactically
(reducible transparency), so that no definition is unfolded. -/
macro "polyb" : tactic => `(tactic| repeat' (first
  | with_reducible assumption
  | with_reducible exact PolyB.const _
  | with_reducible apply PolyB.pow
  | with_reducible apply PolyB.add
  | with_reducible apply PolyB.mul
  | with_reducible apply PolyB.max
  | with_reducible apply PolyB.sub))

end Exec

end Graded
