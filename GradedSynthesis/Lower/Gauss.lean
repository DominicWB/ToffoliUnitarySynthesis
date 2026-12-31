import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.NumberTheory.Real.Irrational
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Sums of eighth roots of unity

Let `ζ = (1 + i)/√2`. A nonzero sum `A` of at most `2^t` powers of `ζ` satisfies
`2^{−t} ≤ |A| ≤ 2^t` (`Lower.eighth_sum_bound`). Proof: collect even and odd powers as
`A = v + ζ w` with Gaussian integers `v, w`. Changing the signs of the odd powers gives
`A' = v − ζ w` with `|A'| ≤ 2^t`, and `A A' = v² − i w²` is a Gaussian integer. It is nonzero,
since `v = ζ w` with `w ≠ 0` would make `√2` rational, so it has modulus at least one.
-/

open Complex

namespace Graded

namespace Lower

/-- `ζ = e^{iπ/4} = (1 + i)/√2`. -/
noncomputable def zeta : ℂ := (1 + I) / (Real.sqrt 2 : ℂ)

lemma sqrt2_ne : (Real.sqrt 2 : ℂ) ≠ 0 := by
  have : (0 : ℝ) < Real.sqrt 2 := Real.sqrt_pos.2 (by norm_num)
  exact_mod_cast this.ne'

lemma sqrt2_sq : (Real.sqrt 2 : ℂ) ^ 2 = 2 := by
  rw [← Complex.ofReal_pow, Real.sq_sqrt (by norm_num)]; norm_num

lemma zeta_sq : zeta ^ 2 = I := by
  unfold zeta
  rw [div_pow, sqrt2_sq]
  ring_nf
  rw [Complex.I_sq]
  ring

lemma norm_zeta : ‖zeta‖ = 1 := by
  have h : ‖zeta‖ ^ 2 = 1 := by
    rw [← norm_pow, zeta_sq, Complex.norm_I]
  have h0 : 0 ≤ ‖zeta‖ := norm_nonneg _
  nlinarith

/-- A Gaussian integer. -/
def IsGI (z : ℂ) : Prop := ∃ a b : ℤ, z = a + b * I

lemma IsGI.zero : IsGI 0 := ⟨0, 0, by simp⟩

lemma IsGI.add {z w : ℂ} (hz : IsGI z) (hw : IsGI w) : IsGI (z + w) := by
  obtain ⟨a, b, rfl⟩ := hz
  obtain ⟨c, d, rfl⟩ := hw
  exact ⟨a + c, b + d, by push_cast; ring⟩

lemma IsGI.mul {z w : ℂ} (hz : IsGI z) (hw : IsGI w) : IsGI (z * w) := by
  obtain ⟨a, b, rfl⟩ := hz
  obtain ⟨c, d, rfl⟩ := hw
  refine ⟨a * c - b * d, a * d + b * c, ?_⟩
  push_cast
  ring_nf
  rw [Complex.I_sq]
  ring

lemma IsGI.imag : IsGI Complex.I := ⟨0, 1, by simp⟩

lemma IsGI.pow_imag (k : ℕ) : IsGI (Complex.I ^ k) := by
  induction k with
  | zero => exact ⟨1, 0, by simp⟩
  | succ k ih => rw [pow_succ]; exact ih.mul IsGI.imag

lemma IsGI.sub {z w : ℂ} (hz : IsGI z) (hw : IsGI w) : IsGI (z - w) := by
  obtain ⟨a, b, rfl⟩ := hz
  obtain ⟨c, d, rfl⟩ := hw
  exact ⟨a - c, b - d, by push_cast; ring⟩

/-- A nonzero Gaussian integer has modulus at least one. -/
lemma IsGI.one_le_norm {z : ℂ} (hz : IsGI z) (h0 : z ≠ 0) : 1 ≤ ‖z‖ := by
  obtain ⟨a, b, rfl⟩ := hz
  have hab : a ≠ 0 ∨ b ≠ 0 := by
    by_contra h
    push Not at h
    apply h0
    rw [h.1, h.2]; simp
  have hsq : ‖(a : ℂ) + b * I‖ ^ 2 = (a : ℝ) ^ 2 + (b : ℝ) ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    simp [sq]
  have h1 : (1 : ℝ) ≤ (a : ℝ) ^ 2 + (b : ℝ) ^ 2 := by
    rcases hab with h | h
    · have : (1 : ℤ) ≤ a ^ 2 := by
        have := sq_pos_of_ne_zero h
        linarith
      have h' : (1 : ℝ) ≤ (a : ℝ) ^ 2 := by exact_mod_cast this
      nlinarith [sq_nonneg (b : ℝ)]
    · have : (1 : ℤ) ≤ b ^ 2 := by
        have := sq_pos_of_ne_zero h
        linarith
      have h' : (1 : ℝ) ≤ (b : ℝ) ^ 2 := by exact_mod_cast this
      nlinarith [sq_nonneg (a : ℝ)]
  have h2 : 0 ≤ ‖(a : ℂ) + b * I‖ := norm_nonneg _
  nlinarith

/-- `ζ w` is not a Gaussian integer for a nonzero Gaussian integer `w`. -/
lemma zeta_mul_not_GI {v w : ℂ} (hv : IsGI v) (hw : IsGI w) (hw0 : w ≠ 0) : v ≠ zeta * w := by
  intro h
  obtain ⟨a, b, rfl⟩ := hv
  obtain ⟨c, d, rfl⟩ := hw
  have hs := sqrt2_ne
  -- `√2 (a + b i) = (1 + i)(c + d i)`
  have e : (Real.sqrt 2 : ℂ) * ((a : ℂ) + b * I) = (1 + I) * ((c : ℂ) + d * I) := by
    rw [h, zeta]
    field_simp
  have ere := congrArg Complex.re e
  have eim := congrArg Complex.im e
  simp at ere eim
  -- `√2 a = c − d` and `√2 b = c + d`
  have hcd : (c : ℝ) - d ≠ 0 ∨ (c : ℝ) + d ≠ 0 := by
    by_contra hc
    push Not at hc
    apply hw0
    have hc' : (c : ℝ) = 0 := by linarith [hc.1, hc.2]
    have hd' : (d : ℝ) = 0 := by linarith [hc.1, hc.2]
    have hc'' : c = 0 := by exact_mod_cast hc'
    have hd'' : d = 0 := by exact_mod_cast hd'
    rw [hc'', hd'']; simp
  have hirr := irrational_sqrt_two
  rcases hcd with h1 | h1
  · have ha : (a : ℝ) ≠ 0 := by
      intro ha; apply h1; rw [ha] at ere; linarith
    apply hirr
    refine ⟨((c - d : ℤ) : ℚ) / a, ?_⟩
    push_cast
    rw [div_eq_iff ha]
    linarith
  · have hb : (b : ℝ) ≠ 0 := by
      intro hb; apply h1; rw [hb] at eim; linarith
    apply hirr
    refine ⟨((c + d : ℤ) : ℚ) / b, ?_⟩
    push_cast
    rw [div_eq_iff hb]
    linarith

/-! ### Even and odd parts -/

/-- The even part `v = ∑_{e even} ζ^e` and the odd part `w = ∑_{e odd} ζ^{e − 1}`. -/
noncomputable def evenPart (es : List ℕ) : ℂ :=
  (es.map fun e => if Even e then zeta ^ e else 0).sum

noncomputable def oddPart (es : List ℕ) : ℂ :=
  (es.map fun e => if Even e then 0 else zeta ^ (e - 1)).sum

lemma zeta_pow_even {e : ℕ} (he : Even e) : zeta ^ e = I ^ (e / 2) := by
  obtain ⟨m, rfl⟩ := he
  rw [show m + m = 2 * m by ring, pow_mul, zeta_sq]
  congr 1
  omega

lemma evenPart_GI (es : List ℕ) : IsGI (evenPart es) := by
  induction es with
  | nil => simpa [evenPart] using IsGI.zero
  | cons e es ih =>
    simp only [evenPart, List.map_cons, List.sum_cons] at ih ⊢
    refine IsGI.add ?_ ih
    split_ifs with he
    · rw [zeta_pow_even he]; exact IsGI.pow_imag _
    · exact IsGI.zero

lemma oddPart_GI (es : List ℕ) : IsGI (oddPart es) := by
  induction es with
  | nil => simpa [oddPart] using IsGI.zero
  | cons e es ih =>
    simp only [oddPart, List.map_cons, List.sum_cons] at ih ⊢
    refine IsGI.add ?_ ih
    split_ifs with he
    · exact IsGI.zero
    · have : Even (e - 1) := by
        rcases Nat.even_or_odd e with h | h
        · exact absurd h he
        · obtain ⟨m, rfl⟩ := h; exact ⟨m, by omega⟩
      rw [zeta_pow_even this]; exact IsGI.pow_imag _

/-- `A = v + ζ w`. -/
lemma sum_eq (es : List ℕ) : (es.map (zeta ^ ·)).sum = evenPart es + zeta * oddPart es := by
  induction es with
  | nil => simp [evenPart, oddPart]
  | cons e es ih =>
    simp only [evenPart, oddPart, List.map_cons, List.sum_cons] at ih ⊢
    rw [ih]
    split_ifs with he
    · ring
    · have : e = (e - 1) + 1 := by
        rcases Nat.even_or_odd e with h | h
        · exact absurd h he
        · obtain ⟨m, rfl⟩ := h; omega
      rw [this, pow_succ, Nat.add_sub_cancel]
      ring

/-- `A' = v − ζ w` is the sum with the odd powers negated. -/
lemma conj_sum_eq (es : List ℕ) :
    (es.map fun e => (if Even e then 1 else -1) * zeta ^ e).sum =
      evenPart es - zeta * oddPart es := by
  induction es with
  | nil => simp [evenPart, oddPart]
  | cons e es ih =>
    simp only [evenPart, oddPart, List.map_cons, List.sum_cons] at ih ⊢
    rw [ih]
    split_ifs with he
    · ring
    · have : e = (e - 1) + 1 := by
        rcases Nat.even_or_odd e with h | h
        · exact absurd h he
        · obtain ⟨m, rfl⟩ := h; omega
      rw [this, pow_succ, Nat.add_sub_cancel]
      ring

lemma norm_sum_le (es : List ℕ) (f : ℕ → ℂ) (hf : ∀ e, ‖f e‖ ≤ 1) :
    ‖(es.map f).sum‖ ≤ es.length := by
  induction es with
  | nil => simp
  | cons e es ih =>
    simp only [List.map_cons, List.sum_cons, List.length_cons]
    push_cast
    exact (norm_add_le _ _).trans (by linarith [hf e])

/-- **The eighth-root sum bound**: a nonzero sum of at most `2^t` eighth roots of unity has
modulus between `2^{−t}` and `2^t`. -/
theorem eighth_sum_bound (t : ℕ) (es : List ℕ) (hlen : es.length ≤ 2 ^ t)
    (hA : (es.map (zeta ^ ·)).sum ≠ 0) :
    (2⁻¹ : ℝ) ^ t ≤ ‖(es.map (zeta ^ ·)).sum‖ ∧ ‖(es.map (zeta ^ ·)).sum‖ ≤ 2 ^ t := by
  have hlen' : (es.length : ℝ) ≤ 2 ^ t := by exact_mod_cast hlen
  have hup : ‖(es.map (zeta ^ ·)).sum‖ ≤ 2 ^ t :=
    (norm_sum_le es _ fun e => by simp [norm_zeta]).trans hlen'
  refine ⟨?_, hup⟩
  have hA' := sum_eq es
  -- the sum with the odd powers negated
  have hcn : ‖evenPart es - zeta * oddPart es‖ ≤ 2 ^ t := by
    rw [← conj_sum_eq]
    refine (norm_sum_le es _ fun e => ?_).trans hlen'
    split_ifs <;> simp [norm_zeta]
  -- the product is a nonzero Gaussian integer
  have hprod : (es.map (zeta ^ ·)).sum * (evenPart es - zeta * oddPart es) =
      evenPart es ^ 2 - I * oddPart es ^ 2 := by
    rw [hA']
    linear_combination (-(oddPart es ^ 2)) * zeta_sq
  have hGI : IsGI (evenPart es ^ 2 - I * oddPart es ^ 2) := by
    rw [pow_two, pow_two]
    exact ((evenPart_GI es).mul (evenPart_GI es)).sub
      (IsGI.imag.mul ((oddPart_GI es).mul (oddPart_GI es)))
  have hne : evenPart es ^ 2 - I * oddPart es ^ 2 ≠ 0 := by
    rw [← hprod]
    intro h0
    rcases mul_eq_zero.1 h0 with h | h
    · exact hA h
    · have hv : evenPart es = zeta * oddPart es := by linear_combination h
      by_cases hw : oddPart es = 0
      · apply hA
        rw [hA', hv, hw]
        ring
      · exact zeta_mul_not_GI (evenPart_GI es) (oddPart_GI es) hw hv
  have h1 := hGI.one_le_norm hne
  rw [← hprod, norm_mul] at h1
  have h2 : (2⁻¹ : ℝ) ^ t * 2 ^ t = 1 := by rw [← mul_pow]; norm_num
  have h4 := norm_nonneg (es.map (zeta ^ ·)).sum
  have h6 : 1 ≤ ‖(es.map (zeta ^ ·)).sum‖ * 2 ^ t :=
    h1.trans (mul_le_mul_of_nonneg_left hcn h4)
  calc (2⁻¹ : ℝ) ^ t = (2⁻¹ : ℝ) ^ t * 1 := by ring
    _ ≤ (2⁻¹ : ℝ) ^ t * (‖(es.map (zeta ^ ·)).sum‖ * 2 ^ t) := by gcongr
    _ = ‖(es.map (zeta ^ ·)).sum‖ * ((2⁻¹ : ℝ) ^ t * 2 ^ t) := by ring
    _ = ‖(es.map (zeta ^ ·)).sum‖ := by rw [h2, mul_one]

end Lower

end Graded
