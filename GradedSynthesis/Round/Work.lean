import GradedSynthesis.Round.Scheme

/-!
# The size of the persistent work register

* `card_WW4_le`: the work wires of a layout number at most `m + 1 + Σ (2(hc + jc) + 10)` over the
  internal levels.
* `gridX_ge`, `gridExp_le`: the grid exponent of the schedule is `O(l)`: `λ_{k+1} ≥ 2^{-E}` with
  `E = 70 + 49(k+1) + Σ u` (`Depth.le_lam_pow`), so `2^{-m} > λ/(128 √b)` gives
  `m ≤ 76 + 49 (k+1) + l`.
* `concWork_le`: **the work register has at most `200 · 2^q` qubits** (the field `work_le` of
  `Precision.ProgScheme`, with room to spare: it is `O(q)`).
-/

open Matrix

set_option synthInstance.maxSize 2048

namespace Graded

namespace Round

open Prog Logical Sec5 Depth

lemma card_WW4_le (m : ℕ) (hc jc : ℕ → ℕ) :
    ∀ k, Fintype.card (WW4 m hc jc k) ≤
      m + 1 + ∑ i ∈ Finset.range k, (2 * (hc i + jc i) + 10)
  | 0 => by
    change Fintype.card (Fin m ⊕ Unit) ≤ _
    simp
  | k + 1 => by
    have ih := card_WW4_le m hc jc k
    change Fintype.card (Fin 4 ⊕ (Unit ⊕ (Fin (hc k + 1) ⊕
      ((Fin 2 ⊕ (Unit ⊕ ((Fin (hc k) ⊕ Fin (jc k)) ⊕ WW4 m hc jc k))) ⊕ Unit)))) ≤ _
    simp only [Fintype.card_sum, Fintype.card_fin, Fintype.card_unit, Finset.sum_range_succ]
    omega

lemma sum_hcjc {l : ℕ} (hl : 4095 ≤ l) :
    ∑ i ∈ Finset.range (kk l + 1), (hcL l i + jcL l i) ≤ l := by
  have e : ∑ i ∈ Finset.range (kk l + 1), (hcL l i + jcL l i) =
      ∑ i ∈ Finset.range (kk l + 1), uu l (kk l - i) :=
    Finset.sum_congr rfl fun i _ => hc_add_jc hl i
  have e2 : ∑ i ∈ Finset.range (kk l + 1), uu l (kk l - i) =
      ∑ j ∈ Finset.range (kk l + 1), uu l (kk l + 1 - 1 - j) := by
    simp only [Nat.add_sub_cancel]
  rw [e, e2, Finset.sum_range_reflect (fun j => uu l j) (kk l + 1)]
  have := sum_uu hl
  omega

lemma gridX_ge {l : ℕ} (hl : 4095 ≤ l) :
    (2⁻¹ : ℝ) ^ (76 + 49 * (kk l + 1) + l) ≤ gridX l := by
  have hsum := sum_uu hl
  set E := 70 + 49 * (kk l + 1) + ∑ i ∈ Finset.range (kk l + 1), uu l i with hE
  have hlam := le_lam_pow (uu l) (kk l + 1)
  set lam := Depth.lam (uu l) (kk l + 1)
  have hl0 : 0 < lam := Depth.lam_pos _ _
  have hl1 : lam ≤ 1 := (Depth.lam_le _ _).trans (by norm_num)
  have hl7 : lam ^ 7 ≤ lam := by
    calc lam ^ 7 = lam * lam ^ 6 := by ring
      _ ≤ lam * 1 := by gcongr; exact pow_le_one₀ hl0.le hl1
      _ = lam := mul_one _
  have h2E : (0 : ℝ) < 2 ^ E := by positivity
  have hlamE : (2⁻¹ : ℝ) ^ E ≤ lam := by
    rw [inv_pow, inv_le_iff_one_le_mul₀ h2E]
    calc (1 : ℝ) ≤ lam ^ 7 * 2 ^ E := hlam
      _ ≤ lam * 2 ^ E := by gcongr
  have hb : ((shp l).b : ℝ) = 2 ^ bexp l := by simp [shp]
  have hb1 : (1 : ℝ) ≤ (shp l).b := by exact_mod_cast (shp l).hb
  have hsb : Real.sqrt (shp l).b ≤ 2 ^ bexp l := by
    rw [← hb]; exact Real.sqrt_le_self_iff.2 (Or.inr hb1)
  have hsb0 : 0 < Real.sqrt (shp l).b := Real.sqrt_pos.2 (by linarith)
  have hEeq : 76 + 49 * (kk l + 1) + l = E + (6 + bexp l) := by omega
  unfold gridX
  have hl' : lamS l 0 = lam := by simp [lamS, lam]
  rw [hl', le_div_iff₀ (by positivity), hEeq, pow_add]
  calc (2⁻¹ : ℝ) ^ E * (2⁻¹ ^ (6 + bexp l)) * (64 * Real.sqrt (shp l).b)
      ≤ 2⁻¹ ^ E * (2⁻¹ ^ (6 + bexp l)) * (64 * 2 ^ bexp l) := by gcongr
    _ = 2⁻¹ ^ E := by
        have h1 : (2⁻¹ : ℝ) ^ bexp l * 2 ^ bexp l = 1 := by rw [← mul_pow]; norm_num
        have h2 : (2⁻¹ : ℝ) ^ 6 * 64 = 1 := by norm_num
        rw [pow_add (2⁻¹ : ℝ) 6 (bexp l)]
        calc (2⁻¹ : ℝ) ^ E * (2⁻¹ ^ 6 * 2⁻¹ ^ bexp l) * (64 * 2 ^ bexp l)
            = 2⁻¹ ^ E * ((2⁻¹ ^ 6 * 64) * (2⁻¹ ^ bexp l * 2 ^ bexp l)) := by ring
          _ = 2⁻¹ ^ E := by rw [h1, h2]; ring
    _ ≤ lam := hlamE

lemma gridExp_le {l : ℕ} (hl : 4095 ≤ l) : gridExp l ≤ 76 + 49 * (kk l + 1) + l := by
  have h1 := (grid_spec l).1
  have h2 := gridX_ge hl
  have h3 : (2⁻¹ : ℝ) ^ (76 + 49 * (kk l + 1) + l + 1) < 2⁻¹ ^ gridExp l := by
    calc (2⁻¹ : ℝ) ^ (76 + 49 * (kk l + 1) + l + 1)
        = 2⁻¹ ^ (76 + 49 * (kk l + 1) + l) / 2 := by rw [pow_succ]; ring
      _ ≤ gridX l / 2 := by gcongr
      _ < 2⁻¹ ^ gridExp l := h1
  have := (pow_lt_pow_iff_right_of_lt_one₀ (by norm_num : (0 : ℝ) < 2⁻¹)
    (by norm_num : (2⁻¹ : ℝ) < 1)).1 h3
  omega

/-- **The work register is small**: `concWork q ≤ 200 · 2^q` (in fact `O(q)`). -/
theorem concWork_le (q : ℕ) : (concWork q : ℝ) ≤ 200 * 2 ^ q := by
  unfold concWork
  split_ifs with hl
  · have h1 := card_WW4_le (gridExp q) (hcL q) (jcL q) (kk q + 1)
    have h2 : ∑ i ∈ Finset.range (kk q + 1), (2 * (hcL q i + jcL q i) + 10) ≤
        2 * q + 10 * (kk q + 1) := by
      rw [Finset.sum_add_distrib, ← Finset.mul_sum]
      have := sum_hcjc hl
      simp only [Finset.sum_const, Finset.card_range, smul_eq_mul]
      omega
    have h3 := gridExp_le hl
    have hk : kk q + 1 ≤ q + 1 := by
      have := two_pow_kk_le q
      have : kk q < 2 ^ kk q := Nat.lt_two_pow_self
      omega
    have hq : q < 2 ^ q := Nat.lt_two_pow_self
    have hnat : Fintype.card (WWL q) ≤ 200 * 2 ^ q := by
      have : Fintype.card (WWL q) ≤ gridExp q + 1 + (2 * q + 10 * (kk q + 1)) :=
        h1.trans (by omega)
      omega
    exact_mod_cast hnat
  · simp only [Nat.cast_zero]; positivity

end Round

end Graded
