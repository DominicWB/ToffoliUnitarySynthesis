import GradedSynthesis.Lower.Phase
import GradedSynthesis.Lower.GridCode
import GradedSynthesis.Lower.SignCode
import GradedSynthesis.Lower.OutputStates.BranchStates

/-!
# The number of required output states

`volume_serving` and `volumeStatement` follow from Lemma 10.1, proved by the argument of the paper in
`GradedSynthesis/Lower/OutputStates`. This file also keeps an alternative proof by explicit codes, `volume_serving_codes`.

Under the hypotheses of `Graded.Lower.volume_serving_codes`, a finite set of matrices serving every unitary of dimension `N` at level `ε`
(`ServesAll`) has at least `2^{c N² ℓ}` elements, `c = 2^{−18}`, if `N² ℓ ≥ L₀ = 2^{21}`.
Write `ℓ = log₂ (1/ε)`, so `ε = 2^{−ℓ}`. Three regimes:

* `N < 256` (then `ℓ ≥ 32`): the separated phase family with `M = ⌊ε^{−1/2}/64⌋` members
  (`card_ge_of_phase`) gives `|S| ≥ M ≥ 2^{ℓ/4} ≥ 2^{c N² ℓ}`.
* `N ≥ 256`, `ℓ ≥ 24`: the sequential family of the grid code (`gridCode_tube`,
  `K₀ = 25/ε ≤ 2^{5+ℓ}`, `r = 58 √ε ≤ 2^{6−ℓ/2}`) gives
  `|S| ≥ 2^{k(k+1)(ℓ/2−6)/2 − k(5+ℓ) − N}` with `k = ⌈N/2⌉`, at least `2^{N² ℓ/128}`.
* `N ≥ 256`, `ℓ < 24`: the sequential family of the sign code (`signCode_tube` at threshold
  `1/2`, `K₀ = 4`, `r = e^{−1/8} ≤ 2^{−1/6}`) gives `|S| ≥ 2^{k(k+1)/12 − 2k − N} ≥ 2^{N²/96}`.
-/

open Matrix

namespace Graded

namespace Lower

/-! ### Exponents -/

lemma two_rpow_ell {ε : ℝ} (hε : 0 < ε) : (2 : ℝ) ^ ell ε = 1 / ε := by
  unfold ell
  exact Real.rpow_logb (by norm_num) (by norm_num) (by positivity)

lemma eps_eq_rpow {ε : ℝ} (hε : 0 < ε) : ε = (2 : ℝ) ^ (-ell ε) := by
  rw [Real.rpow_neg (by norm_num), two_rpow_ell hε, one_div, inv_inv]

lemma inv_eps_eq_rpow {ε : ℝ} (hε : 0 < ε) : 1 / ε = (2 : ℝ) ^ ell ε := (two_rpow_ell hε).symm

lemma sqrt_eps_eq {ε : ℝ} (hε : 0 < ε) : Real.sqrt ε = (2 : ℝ) ^ (-ell ε / 2) := by
  have h := eps_eq_rpow hε
  rw [Real.sqrt_eq_rpow]
  conv_lhs => rw [h]
  rw [← Real.rpow_mul (by norm_num)]
  ring_nf

lemma inv_sqrt_eps_eq {ε : ℝ} (hε : 0 < ε) : (Real.sqrt ε)⁻¹ = (2 : ℝ) ^ (ell ε / 2) := by
  rw [sqrt_eps_eq hε, ← Real.rpow_neg (by norm_num)]
  ring_nf

lemma pow_le_two_rpow {x a : ℝ} (hx : 0 ≤ x) (h : x ≤ (2 : ℝ) ^ a) (n : ℕ) :
    x ^ n ≤ (2 : ℝ) ^ ((n : ℝ) * a) := by
  calc x ^ n ≤ ((2 : ℝ) ^ a) ^ n := pow_le_pow_left₀ hx h n
    _ = (2 : ℝ) ^ ((n : ℝ) * a) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num), mul_comm]

lemma rpow_le_of_one_le_mul {s B E : ℝ} (hs : 0 ≤ s) (h : 1 ≤ s * B) (hB : B ≤ (2 : ℝ) ^ E) :
    (2 : ℝ) ^ (-E) ≤ s := by
  have h2 : 0 < (2 : ℝ) ^ E := by positivity
  rw [Real.rpow_neg (by norm_num), ← one_div, div_le_iff₀ h2]
  exact h.trans (mul_le_mul_of_nonneg_left hB hs)

/-- The common bound `2^N K₀^k r^m ≤ 2^{N + k α + m β}`. -/
lemma prod_le_two_rpow (N k m : ℕ) {K₀ r α β : ℝ} (hK0 : 0 ≤ K₀) (hr0 : 0 ≤ r)
    (hK : K₀ ≤ (2 : ℝ) ^ α) (hr : r ≤ (2 : ℝ) ^ β) :
    2 ^ N * (K₀ ^ k * r ^ m) ≤ (2 : ℝ) ^ ((N : ℝ) + k * α + m * β) := by
  rw [Real.rpow_add (by norm_num), Real.rpow_add (by norm_num), Real.rpow_natCast, mul_assoc]
  refine mul_le_mul_of_nonneg_left (mul_le_mul (pow_le_two_rpow hK0 hK k)
    (pow_le_two_rpow hr0 hr m) (by positivity) (by positivity)) (by positivity)

lemma two_mul_half_triangle (k : ℕ) : 2 * ((k * (k + 1) / 2 : ℕ) : ℝ) = k * (k + 1) := by
  have h := Nat.div_mul_cancel (Nat.even_mul_succ_self k).two_dvd
  have : ((k * (k + 1) / 2 : ℕ) : ℝ) * 2 = ((k * (k + 1) : ℕ) : ℝ) := by exact_mod_cast h
  push_cast at this
  linarith

/-! ### The three regimes -/

variable {N : ℕ} {ε : ℝ} (S : Finset (Matrix (Fin N) (Fin N) ℂ))

/-- **Small dimension**: the phase family. -/
theorem volume_small (hN2 : 2 ≤ N) (hN : N < 256) (hε : 0 < ε) (hℓ : 32 ≤ ell ε)
    (hS : ServesAll N ε S) :
    (2 : ℝ) ^ (1 / 2 ^ 18 * (N : ℝ) ^ 2 * ell ε) ≤ S.card := by
  set x := (Real.sqrt ε)⁻¹ / 64 with hx
  set M := ⌊x⌋₊ with hM
  have hs : 0 < Real.sqrt ε := Real.sqrt_pos.2 hε
  have hx0 : 0 ≤ x := by positivity
  have hMx : (M : ℝ) ≤ x := Nat.floor_le hx0
  have hNr : (N : ℝ) < 256 := by exact_mod_cast hN
  have hsep : 16 * (N : ℝ) * ε * (M : ℝ) ^ 2 < 1 := by
    have hM2 : (M : ℝ) ^ 2 ≤ x ^ 2 := pow_le_pow_left₀ (Nat.cast_nonneg _) hMx 2
    have hx2 : x ^ 2 = 1 / (4096 * ε) := by
      rw [hx, div_pow, inv_pow, Real.sq_sqrt hε.le]
      field_simp
      norm_num
    have : 16 * (N : ℝ) * ε * (M : ℝ) ^ 2 ≤ 16 * (N : ℝ) * ε * (1 / (4096 * ε)) := by
      rw [← hx2]
      exact mul_le_mul_of_nonneg_left hM2 (by positivity)
    have e : 16 * (N : ℝ) * ε * (1 / (4096 * ε)) = N / 256 := by field_simp; ring
    rw [e] at this
    have : (N : ℝ) / 256 < 1 := by rw [div_lt_one (by norm_num)]; exact hNr
    linarith
  have hcard := card_ge_of_phase hN2 hε.le hsep S hS
  -- the size of the family
  set y := (2 : ℝ) ^ (ell ε / 4) with hy
  have hy256 : 256 ≤ y := by
    have : (2 : ℝ) ^ (8 : ℝ) ≤ y := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
    have e : (2 : ℝ) ^ (8 : ℝ) = 256 := by norm_num
    linarith
  have hxy : x = y ^ 2 / 64 := by
    rw [hx, inv_sqrt_eps_eq hε, hy, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
    norm_num
    ring_nf
  have hyM : y ≤ M := by
    have h1 := Nat.sub_one_lt_floor x
    rw [← hM] at h1
    have : y ≤ x - 1 := by rw [hxy]; nlinarith
    linarith
  have hexp : 1 / 2 ^ 18 * (N : ℝ) ^ 2 * ell ε ≤ ell ε / 4 := by
    have hN2' : (N : ℝ) ^ 2 ≤ 65536 := by nlinarith [(Nat.cast_nonneg N : (0 : ℝ) ≤ N)]
    have hℓ0 : 0 ≤ ell ε := by linarith
    nlinarith
  calc (2 : ℝ) ^ (1 / 2 ^ 18 * (N : ℝ) ^ 2 * ell ε) ≤ y :=
        Real.rpow_le_rpow_of_exponent_le (by norm_num) hexp
    _ ≤ M := hyM
    _ ≤ S.card := by exact_mod_cast hcard

/-- **Large dimension, fine precision**: the grid code. -/
theorem volume_fine (hN : 256 ≤ N) (hε : 0 < ε) (hℓ : 24 ≤ ell ε)
    (hS : ServesAll N ε S) :
    (2 : ℝ) ^ (1 / 2 ^ 18 * (N : ℝ) ^ 2 * ell ε) ≤ S.card := by
  set ℓ := ell ε with hℓdef
  have hεsmall : ε ≤ 1 / 3364 := by
    rw [eps_eq_rpow hε]
    have : (2 : ℝ) ^ (-ℓ) ≤ (2 : ℝ) ^ (-(24 : ℝ)) :=
      Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
    have e : (2 : ℝ) ^ (-(24 : ℝ)) = 1 / 16777216 := by
      rw [Real.rpow_neg (by norm_num)]; norm_num
    rw [e] at this
    linarith
  have hs : 0 < Real.sqrt ε := Real.sqrt_pos.2 hε
  have hr1 : 58 * Real.sqrt ε ≤ 1 := by
    have : Real.sqrt ε ≤ Real.sqrt (1 / 3364) := Real.sqrt_le_sqrt hεsmall
    have h3364 : Real.sqrt (1 / 3364) = 1 / 58 := by
      rw [Real.sqrt_eq_iff_mul_self_eq (by norm_num) (by norm_num)]; norm_num
    rw [h3364] at this
    linarith
  have hne : ∀ a, Nonempty ((gridCode ε hε).idx a) := fun a =>
    ⟨fun _ => (⟨0, gK_pos hε⟩, ⟨0, gK_pos hε⟩)⟩
  have hcode := one_le_card_mul_of_code (gridCode ε hε) hne (N := N) hε
    (τ := 1 - ε) le_rfl (p := fun a => 25 / ε * (58 * Real.sqrt ε) ^ (a + 1))
    (K₀ := 25 / ε) (r := 58 * Real.sqrt ε) (fun a => by positivity) (by positivity)
    (by positivity) hr1 (fun a => le_rfl) (gridCode_tube hε hεsmall) S hS
  set k := (N + 1) / 2 with hk
  set m := k * (k + 1) / 2 with hm
  have hK : 25 / ε ≤ (2 : ℝ) ^ (5 + ℓ) := by
    rw [Real.rpow_add (by norm_num), hℓdef, two_rpow_ell hε]
    have : (2 : ℝ) ^ (5 : ℝ) = 32 := by norm_num
    rw [this]
    have : 0 < 1 / ε := by positivity
    rw [div_eq_mul_one_div 25 ε]
    nlinarith
  have hr : 58 * Real.sqrt ε ≤ (2 : ℝ) ^ (6 - ℓ / 2) := by
    have hsq : Real.sqrt ε = (2 : ℝ) ^ (-(ℓ / 2)) := by rw [sqrt_eps_eq hε, hℓdef]; ring_nf
    rw [sub_eq_add_neg, Real.rpow_add (by norm_num), ← hsq]
    have : (2 : ℝ) ^ (6 : ℝ) = 64 := by norm_num
    rw [this]
    nlinarith
  have hB := prod_le_two_rpow N k m (by positivity : (0 : ℝ) ≤ 25 / ε)
    (by positivity : (0 : ℝ) ≤ 58 * Real.sqrt ε) hK hr
  have hmain := rpow_le_of_one_le_mul (Nat.cast_nonneg _) hcode hB
  refine le_trans (Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_) hmain
  -- the exponents
  have hm2 : 2 * (m : ℝ) = k * (k + 1) := two_mul_half_triangle k
  have hk1 : (N : ℝ) ≤ 2 * k := by
    have : N ≤ 2 * k := by omega
    exact_mod_cast this
  have hk2 : 2 * (k : ℝ) ≤ N + 1 := by
    have : 2 * k ≤ N + 1 := by omega
    exact_mod_cast this
  have hN' : (256 : ℝ) ≤ N := by exact_mod_cast hN
  have hk128 : (128 : ℝ) ≤ k := by linarith
  have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg _
  have h1 : (m : ℝ) * (ℓ / 2 - 6) ≥ m * (ℓ / 4) :=
    mul_le_mul_of_nonneg_left (by linarith) hm0
  have h2 : (k : ℝ) * (5 + ℓ) ≤ 2 * k * ℓ := by nlinarith
  have h3 : (m : ℝ) * (ℓ / 4) = k * (k + 1) * ℓ / 8 := by rw [← hm2]; ring
  have h5 : (k : ℝ) * (k + 1) * ℓ / 8 - 2 * k * ℓ ≥ k * (k + 1) * ℓ / 16 := by
    have : (k : ℝ) * (k + 1) / 16 ≥ 2 * k := by nlinarith
    nlinarith
  have h6 : (k : ℝ) * (k + 1) ≥ (N : ℝ) ^ 2 / 4 := by nlinarith
  have h7 : (N : ℝ) ≤ (N : ℝ) ^ 2 * ℓ / 128 := by nlinarith
  nlinarith

/-- `e^{−1/8} ≤ 2^{−1/6}`. -/
lemma exp_neg_eighth_le : Real.exp (-1 / 8) ≤ (2 : ℝ) ^ (-1 / 6 : ℝ) := by
  rw [Real.rpow_def_of_pos (by norm_num), Real.exp_le_exp]
  have := Real.log_two_lt_d9
  nlinarith

/-- **Large dimension, coarse precision**: the sign code. -/
theorem volume_coarse (hN : 256 ≤ N) (hε : 0 < ε) (hε1 : ε ≤ 1 / 2) (hℓ : ell ε ≤ 24)
    (hS : ServesAll N ε S) :
    (2 : ℝ) ^ (1 / 2 ^ 18 * (N : ℝ) ^ 2 * ell ε) ≤ S.card := by
  have hne : ∀ a, Nonempty (signCode.idx a) := fun _ => ⟨fun _ => (true, true)⟩
  have he0 : 0 ≤ Real.exp (-1 / 8) := (Real.exp_pos _).le
  have he1 : Real.exp (-1 / 8) ≤ 1 := by
    rw [Real.exp_le_one_iff]; norm_num
  have hcode := one_le_card_mul_of_code signCode hne (N := N) hε
    (τ := 1 / 2) (by linarith) (p := fun a => 4 * Real.exp (-1 / 8) ^ (a + 1))
    (K₀ := 4) (r := Real.exp (-1 / 8)) (fun a => by positivity) (by norm_num) he0 he1
    (fun a => le_rfl) (fun a w hw => signCode_tube le_rfl a w hw) S hS
  set k := (N + 1) / 2 with hk
  set m := k * (k + 1) / 2 with hm
  have hK : (4 : ℝ) ≤ (2 : ℝ) ^ (2 : ℝ) := by norm_num
  have hB := prod_le_two_rpow N k m (by norm_num : (0 : ℝ) ≤ 4) he0 hK exp_neg_eighth_le
  have hmain := rpow_le_of_one_le_mul (Nat.cast_nonneg _) hcode hB
  refine le_trans (Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_) hmain
  have hm2 : 2 * (m : ℝ) = k * (k + 1) := two_mul_half_triangle k
  have hk1 : (N : ℝ) ≤ 2 * k := by
    have : N ≤ 2 * k := by omega
    exact_mod_cast this
  have hk2 : 2 * (k : ℝ) ≤ N + 1 := by
    have : 2 * k ≤ N + 1 := by omega
    exact_mod_cast this
  have hN' : (256 : ℝ) ≤ N := by exact_mod_cast hN
  have hℓ0 : 0 ≤ ell ε := by linarith [one_le_ell hε hε1]
  have h6 : (k : ℝ) * (k + 1) ≥ (N : ℝ) ^ 2 / 4 := by nlinarith
  have hlhs : 1 / 2 ^ 18 * (N : ℝ) ^ 2 * ell ε ≤ 24 / 2 ^ 18 * (N : ℝ) ^ 2 := by
    have : (0 : ℝ) ≤ 1 / 2 ^ 18 * (N : ℝ) ^ 2 := by positivity
    nlinarith
  have hquad : (N : ℝ) ^ 2 / 96 ≥ 2 * N + 1 := by nlinarith
  nlinarith

/-- **Alternative proof of the volume bound for serving matrices**, with `c = 2^{−18}` and `L₀ = 2^{21}`: a finite set
of matrices serving every unitary of dimension `N` at level `ε` has at least `2^{c N² ℓ}`
elements. -/
theorem volume_serving_codes {N : ℕ} (hN : 2 ≤ N) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 2)
    (hL : (2 : ℝ) ^ 21 ≤ (N : ℝ) ^ 2 * ell ε) (S : Finset (Matrix (Fin N) (Fin N) ℂ))
    (hS : ServesAll N ε S) : (2 : ℝ) ^ (1 / 2 ^ 18 * (N : ℝ) ^ 2 * ell ε) ≤ S.card := by
  have hℓ1 := one_le_ell hε0 hε1
  by_cases hNs : N < 256
  · have hℓ : 32 ≤ ell ε := by
      have hN2 : (N : ℝ) ^ 2 ≤ 65025 := by
        have : (N : ℝ) ≤ 255 := by
          have : N ≤ 255 := by omega
          exact_mod_cast this
        nlinarith [(Nat.cast_nonneg N : (0 : ℝ) ≤ N)]
      have h0 : (0 : ℝ) ≤ ell ε := by linarith
      have : (2 : ℝ) ^ 21 ≤ 65025 * ell ε := hL.trans (mul_le_mul_of_nonneg_right hN2 h0)
      nlinarith
    exact volume_small S hN hNs hε0 hℓ hS
  · push Not at hNs
    by_cases hℓ : 24 ≤ ell ε
    · exact volume_fine S hNs hε0 hℓ hS
    · exact volume_coarse S hNs hε0 hε1 (le_of_lt (not_le.1 hℓ)) hS

/-- **The volume bound for serving matrices**, from the paper's proof of Lemma 10.1. The constants are those the
gate and width bounds use; `Graded.Paper.OutputStateCount.number_of_output_states` has the sharp ones. -/
theorem volume_serving {N : ℕ} (hN : 2 ≤ N) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 2)
    (hL : (2 : ℝ) ^ 21 ≤ (N : ℝ) ^ 2 * ell ε) (S : Finset (Matrix (Fin N) (Fin N) ℂ))
    (hS : ServesAll N ε S) : (2 : ℝ) ^ (1 / 2 ^ 18 * (N : ℝ) ^ 2 * ell ε) ≤ S.card :=
  Graded.Paper.OutputStateCount.volume_serving hN hε0 hε1 hL S hS

/-- **The number of branch states** (`VolumeStatement`), from Lemma 10.1, with `c = 1/8` and `L₀ = 64`. -/
theorem volumeStatement : VolumeStatement :=
  Graded.Paper.OutputStateCount.volumeStatement

end Lower

end Graded
