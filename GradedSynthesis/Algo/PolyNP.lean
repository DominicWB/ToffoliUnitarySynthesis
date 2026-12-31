import GradedSynthesis.Algo.CompileXR
import GradedSynthesis.Precision.Upper

/-!
# Polynomial bounds in the dimension and the precision (Theorem 2.2)

`PolyNP f` states that a function `f N p` of the dimension `N ≥ 2` and the precision `p ≥ 1`
is at most a polynomial in `N + p`: `f N p ≤ C (N + p)^k` for absolute constants `C`, `k`. The
class is closed under sums, products, powers, maxima and smaller functions (`PolyNP.add`,
`PolyNP.mul`, `PolyNP.pow`, `PolyNP.max`, `PolyNP.mono`), and contains the basic sizes of the
compiler: `N`, `p`, the layout `d = 2^l` with `l = max(4095, ⌈log₂ N⌉)` (`PolyNP.two_pow_lN`),
the number `2^{k+1} ≤ 8p` of programs (`PolyNP.two_pow_L`), the layout `l` itself and the costs
`cB Z` of operations on numbers of `Z` bits for `Z` polynomial (`PolyNP.cB`).
-/

namespace Graded

namespace Algo

open Graded.Upper

/-- **A polynomial bound in `N + p`** for `N ≥ 2` and `p ≥ 1`. -/
def PolyNP (f : ℕ → ℕ → ℕ) : Prop :=
  ∃ C k : ℕ, ∀ N p, 2 ≤ N → 1 ≤ p → f N p ≤ C * (N + p) ^ k

namespace PolyNP

lemma one_le_base {N p : ℕ} (hN : 2 ≤ N) : 1 ≤ N + p := by omega

lemma pow_mono_base {N p : ℕ} (hN : 2 ≤ N) {a b : ℕ} (h : a ≤ b) : (N + p) ^ a ≤ (N + p) ^ b :=
  Nat.pow_le_pow_right (by omega) h

lemma const (c : ℕ) : PolyNP fun _ _ => c := ⟨c, 0, fun _ _ _ _ => by simp⟩

lemma N : PolyNP fun N _ => N := ⟨1, 1, fun _ _ _ _ => by simp⟩

lemma p : PolyNP fun _ p => p := ⟨1, 1, fun _ _ _ _ => by simp⟩

lemma mono {f g : ℕ → ℕ → ℕ} (hg : PolyNP g)
    (h : ∀ N p, 2 ≤ N → 1 ≤ p → f N p ≤ g N p) : PolyNP f := by
  obtain ⟨C, k, hC⟩ := hg
  exact ⟨C, k, fun N p hN hp => (h N p hN hp).trans (hC N p hN hp)⟩

lemma add {f g : ℕ → ℕ → ℕ} (hf : PolyNP f) (hg : PolyNP g) : PolyNP fun N p => f N p + g N p := by
  obtain ⟨C₁, k₁, h₁⟩ := hf
  obtain ⟨C₂, k₂, h₂⟩ := hg
  refine ⟨C₁ + C₂, k₁ + k₂, fun N p hN hp => ?_⟩
  have e1 := pow_mono_base (p := p) hN (show k₁ ≤ k₁ + k₂ by omega)
  have e2 := pow_mono_base (p := p) hN (show k₂ ≤ k₁ + k₂ by omega)
  calc f N p + g N p ≤ C₁ * (N + p) ^ k₁ + C₂ * (N + p) ^ k₂ :=
        Nat.add_le_add (h₁ N p hN hp) (h₂ N p hN hp)
    _ ≤ C₁ * (N + p) ^ (k₁ + k₂) + C₂ * (N + p) ^ (k₁ + k₂) :=
        Nat.add_le_add (Nat.mul_le_mul_left _ e1) (Nat.mul_le_mul_left _ e2)
    _ = (C₁ + C₂) * (N + p) ^ (k₁ + k₂) := by ring

lemma mul {f g : ℕ → ℕ → ℕ} (hf : PolyNP f) (hg : PolyNP g) : PolyNP fun N p => f N p * g N p := by
  obtain ⟨C₁, k₁, h₁⟩ := hf
  obtain ⟨C₂, k₂, h₂⟩ := hg
  refine ⟨C₁ * C₂, k₁ + k₂, fun N p hN hp => ?_⟩
  calc f N p * g N p ≤ (C₁ * (N + p) ^ k₁) * (C₂ * (N + p) ^ k₂) :=
        Nat.mul_le_mul (h₁ N p hN hp) (h₂ N p hN hp)
    _ = C₁ * C₂ * (N + p) ^ (k₁ + k₂) := by ring

lemma pow {f : ℕ → ℕ → ℕ} (hf : PolyNP f) (n : ℕ) : PolyNP fun N p => f N p ^ n := by
  induction n with
  | zero => simpa using const 1
  | succ n ih => simpa [pow_succ] using mul ih hf

lemma max {f g : ℕ → ℕ → ℕ} (hf : PolyNP f) (hg : PolyNP g) :
    PolyNP fun N p => Max.max (f N p) (g N p) :=
  mono (add hf hg) fun N p _ _ => max_le (by omega) (by omega)

lemma smul (c : ℕ) {f : ℕ → ℕ → ℕ} (hf : PolyNP f) : PolyNP fun N p => c * f N p :=
  mul (const c) hf

set_option exponentiation.threshold 4100 in
/-- **The layout**: `2^l ≤ 2^{4096} N` for `l = max(4095, ⌈log₂ N⌉)`. -/
lemma two_pow_qOf_le (N : ℕ) (hN : 1 ≤ N) : 2 ^ qOf N ≤ 2 ^ 4096 * N := by
  unfold qOf
  rcases le_total 4095 (Nat.clog 2 N) with h | h
  · rw [max_eq_right h]
    have h1 : 2 ^ Nat.clog 2 N ≤ 2 * N := by
      rcases Nat.lt_or_ge N 2 with h2 | h2
      · interval_cases N; simp
      · have := Nat.pow_pred_clog_lt_self (b := 2) (by norm_num) h2
        rw [Nat.pred_eq_sub_one] at this
        have hc : 0 < Nat.clog 2 N := Nat.clog_pos (by norm_num) h2
        calc 2 ^ Nat.clog 2 N = 2 * 2 ^ (Nat.clog 2 N - 1) := by
              rw [← pow_succ']; congr 1; omega
          _ ≤ 2 * N := by omega
    have h4 : 2 ≤ 2 ^ 4096 := Nat.le_self_pow (n := 4096) (by norm_num) 2
    exact h1.trans (Nat.mul_le_mul_right N h4)
  · rw [max_eq_left h]
    calc 2 ^ 4095 ≤ 2 ^ 4096 * 1 := by
          rw [mul_one]; exact Nat.pow_le_pow_right (by norm_num) (by norm_num)
      _ ≤ 2 ^ 4096 * N := Nat.mul_le_mul_left _ hN

lemma two_pow_lN : PolyNP fun N _ => 2 ^ X.lN N := by
  refine mono (smul (2 ^ 4096) N) fun N _ hN _ => ?_
  have e : X.lN N = qOf N := Fintype.card_fin _
  rw [e]
  exact two_pow_qOf_le N (by omega)

lemma lN : PolyNP fun N _ => X.lN N :=
  mono two_pow_lN fun _ _ _ _ => (Nat.lt_two_pow_self).le

/-- **The number of programs**: `2^{k+1} ≤ 8p`. -/
lemma two_pow_L : PolyNP fun _ p => 2 ^ (kOf p + 1) :=
  mono (smul 8 p) fun _ _ _ hp => two_pow_kOf_le hp

lemma kOf : PolyNP fun _ p => kOf p + 1 :=
  mono two_pow_L fun _ _ _ _ => (Nat.lt_two_pow_self).le

/-- **The cost of one operation on numbers of `Z` bits** is polynomial when `Z` is. -/
lemma cB {Z : ℕ → ℕ → ℕ} (hZ : PolyNP Z) : PolyNP fun N p => Exec.cB (Z N p) := by
  have h := smul 4 (pow (add (smul 2 hZ) (const 1)) 2)
  exact mono h fun _ _ _ _ => le_of_eq rfl

end PolyNP

/-- A polynomial bound in `N + p` gives the real form `C (N + p + b + 2)^k` of Theorem 2.2. -/
lemma PolyNP.real {f : ℕ → ℕ → ℕ} (hf : PolyNP f) :
    ∃ (C : ℝ) (k : ℕ), 0 ≤ C ∧ ∀ N p b, 2 ≤ N → 1 ≤ p →
      (f N p : ℝ) ≤ C * ((N + p + b + 2 : ℕ) : ℝ) ^ k := by
  obtain ⟨C, k, hC⟩ := hf
  refine ⟨C, k, by positivity, fun N p b hN hp => ?_⟩
  have h1 : ((f N p : ℕ) : ℝ) ≤ ((C * (N + p) ^ k : ℕ) : ℝ) := by exact_mod_cast hC N p hN hp
  have h2 : ((N + p : ℕ) : ℝ) ≤ ((N + p + b + 2 : ℕ) : ℝ) := by exact_mod_cast (by omega)
  have h3 : ((N + p : ℕ) : ℝ) ^ k ≤ ((N + p + b + 2 : ℕ) : ℝ) ^ k :=
    pow_le_pow_left₀ (by positivity) h2 k
  calc (f N p : ℝ) ≤ ((C * (N + p) ^ k : ℕ) : ℝ) := h1
    _ = (C : ℝ) * ((N + p : ℕ) : ℝ) ^ k := by push_cast; ring
    _ ≤ (C : ℝ) * ((N + p + b + 2 : ℕ) : ℝ) ^ k := mul_le_mul_of_nonneg_left h3 (by positivity)

end Algo

end Graded
