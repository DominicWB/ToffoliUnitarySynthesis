import GradedSynthesis.Lower.Desc
import GradedSynthesis.Lower.Volume

/-!
# The gate-count lower bound: the main term

Every compressed branch of a circuit with at most `G` elementary operations (counting the
preparations) is the value of a description in `DescG W G`, `W = G + ⌈log₂ N⌉`
(`exists_descG`). Some compressed branch serves the target (`exists_serving_branch`), so the
values of all descriptions serve every unitary and, by `volume_serving`,
`2^{c N² ℓ} ≤ |DescG W G| ≤ (W + 1) (G + 1) (12 W³)^G 2^W` (`gate_card_bound`).

Taking logarithms with `Λ = log₂ (2 + N ℓ)`: if `G < N² ℓ`, every factor is a power of `2 + N ℓ`
and `c N² ℓ ≤ 4 Λ + 11 Λ G + N`, while `4 Λ + N ≤ c N² ℓ / 2` once `N² ℓ ≥ 2^{100}`
(`Λ ≤ 3 √(2 + N ℓ)`). Hence `G ≥ c N² ℓ / (22 Λ)` (`gate_main`).
-/

open Matrix

namespace Graded

namespace Lower

/-- **A serving compressed branch** of an approximating circuit. -/
theorem exists_serving_branch {N : ℕ} (hN : 0 < N) {ε : ℝ} (hε2 : ε < 2) (a : AdaptiveCircuit N)
    {U : Matrix (Fin N) (Fin N) ℂ} (hU : U ∈ Matrix.unitaryGroup (Fin N) ℂ)
    (h : a.Approximates U ε) :
    ∃ i v, compressK (a.branch i v) ≠ 0 ∧ (1 - ε / 2) * N * fnsq (compressK (a.branch i v)) ≤
      ‖frobIP U (compressK (a.branch i v))‖ ^ 2 := by
  obtain ⟨i, v, hK, hgood⟩ := exists_good_branch hN a hU h
  have hdim : N ≤ 2 ^ a.n := a.dim_le
  rw [ideal_eq, frobIP_Jn_eq_compress] at hgood
  have hN' : (0 : ℝ) < N := Nat.cast_pos.2 hN
  have hc0 : 0 < (1 - ε / 2) * N := mul_pos (by linarith) hN'
  refine ⟨i, v, ?_, (mul_le_mul_of_nonneg_left (fnsq_compressK_le hdim _) hc0.le).trans hgood⟩
  intro h0
  rw [h0] at hgood
  have hfr : frobIP U (0 : Matrix (Fin N) (Fin N) ℂ) = 0 := by simp [frobIP]
  rw [hfr, norm_zero] at hgood
  have := mul_pos hc0 (fnsq_pos hK)
  nlinarith

/-- **The volume bound through descriptions.** If every unitary has a serving matrix that is the
value of a description, there are at least `2^{c N² ℓ}` descriptions. -/
theorem volume_of_desc {N : ℕ} (hN : 2 ≤ N) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 2)
    (hL : (2 : ℝ) ^ 21 ≤ (N : ℝ) ^ 2 * ell ε) {D : Type*} [Fintype D]
    (val : D → Matrix (Fin N) (Fin N) ℂ)
    (h : ∀ U ∈ Matrix.unitaryGroup (Fin N) ℂ, ∃ d, val d ≠ 0 ∧
      (1 - ε / 2) * N * fnsq (val d) ≤ ‖frobIP U (val d)‖ ^ 2) :
    (2 : ℝ) ^ (1 / 2 ^ 18 * (N : ℝ) ^ 2 * ell ε) ≤ Fintype.card D := by
  classical
  have hS : ServesAll N ε (Finset.univ.image val) := by
    intro U hU
    obtain ⟨d, hd0, hd⟩ := h U hU
    exact ⟨val d, Finset.mem_image.2 ⟨d, Finset.mem_univ _, rfl⟩, hd0, hd⟩
  refine (volume_serving hN hε0 hε1 hL _ hS).trans ?_
  have := Finset.card_image_le (s := (Finset.univ : Finset D)) (f := val)
  rw [Finset.card_univ] at this
  exact_mod_cast this

lemma clog_le_n {N : ℕ} (a : AdaptiveCircuit N) : Nat.clog 2 N ≤ a.n :=
  Nat.clog_le_of_le_pow a.dim_le

lemma clog_le_self (N : ℕ) : Nat.clog 2 N ≤ N := Nat.clog_le_of_le_pow (le_two_pow_self N)

/-- **Counting descriptions**: circuits with at most `G` elementary operations need
`2^{c N² ℓ} ≤ (W + 1) (G + 1) (12 W³)^G 2^W`, `W = G + ⌈log₂ N⌉`. -/
theorem gate_card_bound {N : ℕ} (hN : 2 ≤ N) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 2)
    (hL : (2 : ℝ) ^ 21 ≤ (N : ℝ) ^ 2 * ell ε) (F : Matrix (Fin N) (Fin N) ℂ → AdaptiveCircuit N)
    (hF : ∀ U ∈ Matrix.unitaryGroup (Fin N) ℂ, (F U).Approximates U ε) (G : ℕ)
    (hG : ∀ U ∈ Matrix.unitaryGroup (Fin N) ℂ, (F U).gateCount ≤ G) :
    (2 : ℝ) ^ (1 / 2 ^ 18 * (N : ℝ) ^ 2 * ell ε) ≤
      ((G + Nat.clog 2 N + 1) * ((G + 1) * (12 * (G + Nat.clog 2 N) ^ 3) ^ G) *
        2 ^ (G + Nat.clog 2 N) : ℕ) := by
  set W := G + Nat.clog 2 N with hW
  have hW1 : 1 ≤ W := by
    have : 1 ≤ Nat.clog 2 N := Nat.succ_le_of_lt (Nat.clog_pos (by norm_num) (by omega))
    omega
  have hval : ∀ U ∈ Matrix.unitaryGroup (Fin N) ℂ, ∃ d : DescG W G, d.eval N ≠ 0 ∧
      (1 - ε / 2) * N * fnsq (d.eval N) ≤ ‖frobIP U (d.eval N)‖ ^ 2 := by
    intro U hU
    obtain ⟨i, v, h0, hgood⟩ := exists_serving_branch (by omega) (by linarith) (F U) hU (hF U hU)
    have hg := hG U hU
    have hc := clog_le_n (F U)
    have hnW : Circuit.nW (F U) ≤ W := by
      unfold Circuit.nW
      unfold AdaptiveCircuit.gateCount at hg
      omega
    have hop : (F U).circ.opCount ≤ G := by
      unfold AdaptiveCircuit.gateCount at hg
      omega
    obtain ⟨d, hd⟩ := exists_descG (F U) hnW hop i v
    exact ⟨d, hd ▸ h0, hd ▸ hgood⟩
  refine (volume_of_desc hN hε0 hε1 hL (DescG.eval N) hval).trans ?_
  exact_mod_cast card_descG_le W G hW1

/-! ### Logarithms -/

lemma logb_two_le_three_sqrt {y : ℝ} (hy : 1 ≤ y) : Real.logb 2 y ≤ 3 * Real.sqrt y := by
  have hy0 : 0 < y := by linarith
  have hs : 0 < Real.sqrt y := Real.sqrt_pos.2 hy0
  have hlog : Real.log y ≤ 2 * Real.sqrt y := by
    have h1 := Real.log_le_sub_one_of_pos hs
    rw [Real.log_sqrt hy0.le] at h1
    linarith
  have hl2 : (0.69 : ℝ) ≤ Real.log 2 := by
    have := Real.log_two_gt_d9
    linarith
  rw [Real.logb, div_le_iff₀ (by linarith)]
  nlinarith

/-- `2^{logb 2 y} = y`. -/
lemma two_rpow_logb {y : ℝ} (hy : 0 < y) : (2 : ℝ) ^ Real.logb 2 y = y :=
  Real.rpow_logb (by norm_num) (by norm_num) hy

/-- The arithmetic of the main term: from `2^{c L} ≤ (W + 1) (G + 1) (12 W³)^G 2^W` with
`W = G + k`, `k ≤ N`, `L = N² ℓ ≥ 2^{100}`, `ℓ ≥ 1`, deduce `G ≥ c L / (22 log₂ (2 + N ℓ))`. -/
theorem gate_arith {N k G : ℕ} {ℓ : ℝ} (hN : 2 ≤ N) (hℓ1 : 1 ≤ ℓ) (hkN : k ≤ N)
    (hL : (2 : ℝ) ^ 100 ≤ (N : ℝ) ^ 2 * ℓ)
    (hcard : (2 : ℝ) ^ (1 / 2 ^ 18 * (N : ℝ) ^ 2 * ℓ) ≤
      ((G + k + 1) * ((G + 1) * (12 * (G + k) ^ 3) ^ G) * 2 ^ (G + k) : ℕ)) :
    1 / 2 ^ 18 / 22 * ((N : ℝ) ^ 2 * ℓ / Real.logb 2 (2 + N * ℓ)) ≤ G := by
  have hN' : (2 : ℝ) ≤ N := by exact_mod_cast hN
  have hkN' : (k : ℝ) ≤ N := by exact_mod_cast hkN
  obtain ⟨x, hx⟩ : ∃ x : ℝ, x = N * ℓ := ⟨_, rfl⟩
  obtain ⟨L, hLdef⟩ : ∃ L : ℝ, L = (N : ℝ) ^ 2 * ℓ := ⟨_, rfl⟩
  rw [← hx, ← hLdef]
  rw [show 1 / (2 : ℝ) ^ 18 * (N : ℝ) ^ 2 * ℓ = 1 / 2 ^ 18 * ((N : ℝ) ^ 2 * ℓ) by ring,
    ← hLdef] at hcard
  rw [← hLdef] at hL
  have hx1 : 1 ≤ x := by rw [hx]; nlinarith
  have hLx : L = N * x := by rw [hLdef, hx]; ring
  have hxL : 2 * x ≤ L := by rw [hLx]; nlinarith
  have hNx : (N : ℝ) ≤ x := by rw [hx]; nlinarith
  obtain ⟨Λ, hΛ⟩ : ∃ Λ : ℝ, Λ = Real.logb 2 (2 + x) := ⟨_, rfl⟩
  rw [← hΛ]
  have hΛ1 : 1 ≤ Λ := by
    rw [hΛ, Real.le_logb_iff_rpow_le (by norm_num) (by linarith), Real.rpow_one]
    linarith
  have hc0 : (0 : ℝ) < 1 / 2 ^ 18 := by positivity
  have hG0 : (0 : ℝ) ≤ G := Nat.cast_nonneg G
  -- the case of many operations
  by_cases hGL : L ≤ (G : ℝ)
  · calc 1 / 2 ^ 18 / 22 * (L / Λ) ≤ 1 * (L / Λ) := by
          gcongr
          norm_num
      _ ≤ L := by rw [one_mul]; exact div_le_self (by linarith) hΛ1
      _ ≤ G := hGL
  push Not at hGL
  -- `x` is large
  have hx50 : (2 : ℝ) ^ 50 ≤ x := by
    have hxx : L ≤ x ^ 2 := by rw [hLx]; nlinarith
    have : ((2 : ℝ) ^ 50) ^ 2 ≤ x ^ 2 := by
      calc ((2 : ℝ) ^ 50) ^ 2 = 2 ^ 100 := by norm_num
        _ ≤ L := hL
        _ ≤ x ^ 2 := hxx
    exact (pow_le_pow_iff_left₀ (by positivity) (by linarith) two_ne_zero).1 this
  -- every factor is a power of `2 + x`
  have h2x : (2 + x) = (2 : ℝ) ^ Λ := by
    rw [hΛ]; exact (two_rpow_logb (by linarith)).symm
  have hpow : ∀ m : ℕ, (2 + x) ^ m = (2 : ℝ) ^ (m * Λ) := by
    intro m
    rw [h2x, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num), mul_comm]
  have hW : (G : ℝ) + k ≤ (2 + x) ^ 2 := by nlinarith
  have hf1 : (G : ℝ) + k + 1 ≤ (2 : ℝ) ^ (2 * Λ) := by
    have := hpow 2; push_cast at this; rw [← this]; nlinarith
  have hf2 : (G : ℝ) + 1 ≤ (2 : ℝ) ^ (2 * Λ) := by
    have := hpow 2; push_cast at this; rw [← this]; nlinarith
  have hf3 : (12 : ℝ) * ((G : ℝ) + k) ^ 3 ≤ (2 : ℝ) ^ (10 * Λ) := by
    have h10 := hpow 10
    push_cast at h10
    rw [← h10]
    have hW0 : (0 : ℝ) ≤ (G : ℝ) + k := by positivity
    have h12 : (12 : ℝ) ≤ (2 + x) ^ 4 :=
      calc (12 : ℝ) ≤ 2 ^ 4 := by norm_num
        _ ≤ (2 + x) ^ 4 := pow_le_pow_left₀ (by norm_num) (by linarith) 4
    calc (12 : ℝ) * ((G : ℝ) + k) ^ 3 ≤ (2 + x) ^ 4 * ((2 + x) ^ 2) ^ 3 := by gcongr
      _ = (2 + x) ^ 10 := by ring
  have hf3' : ((12 : ℝ) * ((G : ℝ) + k) ^ 3) ^ G ≤ (2 : ℝ) ^ (10 * Λ * G) := by
    have h := pow_le_two_rpow (x := 12 * ((G : ℝ) + k) ^ 3) (a := 10 * Λ) (by positivity) hf3 G
    rw [show (G : ℝ) * (10 * Λ) = 10 * Λ * G by ring] at h
    exact h
  have hf4 : (2 : ℝ) ^ (G + k) ≤ (2 : ℝ) ^ ((G : ℝ) + N) := by
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by push_cast; linarith)
  have hprod : (((G + k + 1) * ((G + 1) * (12 * (G + k) ^ 3) ^ G) * 2 ^ (G + k) : ℕ) : ℝ) ≤
      (2 : ℝ) ^ (4 * Λ + 10 * Λ * G + ((G : ℝ) + N)) := by
    push_cast
    rw [Real.rpow_add (by norm_num), Real.rpow_add (by norm_num),
      show 4 * Λ = 2 * Λ + 2 * Λ by ring, Real.rpow_add (by norm_num)]
    have e3 : (0 : ℝ) ≤ ((12 : ℝ) * ((G : ℝ) + k) ^ 3) ^ G := by positivity
    calc ((G : ℝ) + k + 1) * (((G : ℝ) + 1) * ((12 : ℝ) * ((G : ℝ) + k) ^ 3) ^ G) *
          2 ^ (G + k) ≤ (2 : ℝ) ^ (2 * Λ) * ((2 : ℝ) ^ (2 * Λ) * (2 : ℝ) ^ (10 * Λ * G)) *
          (2 : ℝ) ^ ((G : ℝ) + N) := by gcongr
      _ = _ := by ring
  have hexp : 1 / 2 ^ 18 * L ≤ 4 * Λ + 10 * Λ * G + ((G : ℝ) + N) :=
    (Real.rpow_le_rpow_left_iff (by norm_num)).1 (hcard.trans hprod)
  -- the logarithm is small
  obtain ⟨sq, hsq⟩ : ∃ sq : ℝ, sq = Real.sqrt x := ⟨_, rfl⟩
  have hsq2 : sq ^ 2 = x := by rw [hsq]; exact Real.sq_sqrt (by linarith)
  have hsq0 : 0 ≤ sq := by rw [hsq]; exact Real.sqrt_nonneg _
  have hsq25 : (2 : ℝ) ^ 25 ≤ sq := by
    have : ((2 : ℝ) ^ 25) ^ 2 ≤ sq ^ 2 := by
      rw [hsq2]; calc ((2 : ℝ) ^ 25) ^ 2 = 2 ^ 50 := by norm_num
        _ ≤ x := hx50
    exact (pow_le_pow_iff_left₀ (by positivity) hsq0 two_ne_zero).1 this
  have hΛsq : Λ ≤ 6 * sq := by
    have h1 : Λ ≤ 3 * Real.sqrt (2 + x) := by rw [hΛ]; exact logb_two_le_three_sqrt (by linarith)
    have h2 : Real.sqrt (2 + x) ≤ 2 * sq := by
      rw [show 2 * sq = Real.sqrt ((2 * sq) ^ 2) by rw [Real.sqrt_sq (by positivity)]]
      exact Real.sqrt_le_sqrt (by nlinarith)
    linarith
  have h3 : 24 * sq ≤ 1 / 2 ^ 18 * x / 2 := by
    rw [← hsq2]
    have : (48 : ℝ) * 2 ^ 18 ≤ sq := le_trans (by norm_num) hsq25
    have hq : (24 : ℝ) ≤ sq / 2 ^ 19 := by
      rw [le_div_iff₀ (by positivity)]
      linarith
    calc 24 * sq ≤ (sq / 2 ^ 19) * sq := mul_le_mul_of_nonneg_right hq hsq0
      _ = 1 / 2 ^ 18 * sq ^ 2 / 2 := by ring
  have h4 : (N : ℝ) ≤ 1 / 2 ^ 18 * L / 4 := by
    rw [hLx]
    have hxbig : (4 : ℝ) * 2 ^ 18 ≤ x := le_trans (by norm_num) hx50
    have hN0 : (0 : ℝ) ≤ N := by positivity
    have : (N : ℝ) * (4 * 2 ^ 18) ≤ N * x := mul_le_mul_of_nonneg_left hxbig hN0
    have e : 1 / (2 : ℝ) ^ 18 * (N * x) / 4 = N * x / (4 * 2 ^ 18) := by ring
    rw [e, le_div_iff₀ (by positivity)]
    linarith
  have h5 : 1 / 2 ^ 18 * x / 2 ≤ 1 / 2 ^ 18 * L / 4 := by
    have : 1 / (2 : ℝ) ^ 18 * (2 * x) ≤ 1 / 2 ^ 18 * L := mul_le_mul_of_nonneg_left hxL hc0.le
    linarith
  have hΛs : 4 * Λ + N ≤ 1 / 2 ^ 18 * L / 2 := by linarith
  -- conclude
  have hΛG : (G : ℝ) ≤ Λ * G := by
    have := mul_le_mul_of_nonneg_right hΛ1 hG0
    linarith
  have h11 : 1 / 2 ^ 18 * L / 2 ≤ 11 * Λ * G := by
    clear hcard hprod hf1 hf2 hf3 hf3' hf4 hpow h2x
    linarith
  have hΛpos : 0 < Λ := by linarith
  have e : 1 / (2 : ℝ) ^ 18 / 22 * (L / Λ) = (1 / 2 ^ 18 * L / 2 / 11) / Λ := by
    field_simp
    ring
  rw [e, div_le_iff₀ hΛpos]
  linarith

/-- **The gate-count lower bound, main term.** -/
theorem gate_main {N : ℕ} (hN : 2 ≤ N) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 2)
    (hL : (2 : ℝ) ^ 100 ≤ (N : ℝ) ^ 2 * ell ε) (F : Matrix (Fin N) (Fin N) ℂ → AdaptiveCircuit N)
    (hF : ∀ U ∈ Matrix.unitaryGroup (Fin N) ℂ, (F U).Approximates U ε) (G : ℕ)
    (hG : ∀ U ∈ Matrix.unitaryGroup (Fin N) ℂ, (F U).gateCount ≤ G) :
    1 / 2 ^ 18 / 22 * ((N : ℝ) ^ 2 * ell ε / Real.logb 2 (2 + N * ell ε)) ≤ G := by
  have h21 : (2 : ℝ) ^ 21 ≤ (N : ℝ) ^ 2 * ell ε :=
    le_trans (by norm_num : (2 : ℝ) ^ 21 ≤ 2 ^ 100) hL
  exact gate_arith hN (one_le_ell hε0 hε1) (clog_le_self N) hL
    (gate_card_bound hN hε0 hε1 h21 F hF G hG)

end Lower

end Graded
