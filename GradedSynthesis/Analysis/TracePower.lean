import GradedSynthesis.Haar.Net
import Mathlib.Analysis.CStarAlgebra.Matrix

/-!
# The trace-power test for the operator norm (the arithmetic of the compiler)

The compiler of the construction with a cubic amplification step never computes an operator
norm. For a square matrix `Y` of order `z` and `p = 2^j` it computes the trace power
`Tr (Yᴴ Y)^p` (by `j` squarings of `Yᴴ Y`) and uses

`‖Y‖^{2p} ≤ Tr (Yᴴ Y)^p ≤ z ‖Y‖^{2p}`     (`norm_pow_le_tpow`, `tpow_le`).

The proof needs no spectral theorem: `(Yᴴ Y)^{2^{j+1}} = Bᴴ B` with the Hermitian matrix
`B = (Yᴴ Y)^{2^j}`, so the trace is `‖B‖_F²`, and `‖B‖² ≤ ‖B‖_F² ≤ z ‖B‖²` with
`‖B‖ = ‖Y‖^{2·2^j}` by the `C*` identity.

* `TPTest j r θ acc`: an acceptance rule `acc` is a *trace-power test of radius `r` with slack
  `θ`* if it accepts only when `Tr (Yᴴ Y)^p ≤ r^{2p}` (soundness) and accepts whenever
  `Tr (Yᴴ Y)^p ≤ θ r^{2p}` (completeness). The exact comparison is the case `θ = 1`
  (`tptest_exact`); a comparison with any threshold in the window `[θ r^{2p}, r^{2p}]`, for
  instance a dyadic one, is another (`tptest_thr`); a comparison evaluated in interval
  arithmetic, with undecided cases rejected, is a third.
* `TPTest.norm_le`: **every accepted matrix has `‖Y‖ ≤ r`**.
* `TPTest.accept`: **every matrix with `‖Y‖ ≤ ρ r` is accepted**, provided `z ρ^{2p} ≤ θ`. With
  `z ≤ 2^p` this holds for `ρ = 1/√2` and `θ = 1`, for `ρ = 7/10` and `θ = (49/50)^p`
  (`card_mul_pow_root`, the root test), and for `ρ = 1/2` and `θ = 2^{-p}`
  (`card_mul_pow_half`, the clipping).
* `GapTest r' r acc`: a **norm test with a gap**: `acc` accepts only if `‖Y‖ ≤ r` and accepts
  whenever `‖Y‖ ≤ r'`. The retry analysis of the program sampler uses nothing else of the root
  test, with `r = c/4` and `r' = 7c/40` (the accuracy bound of the sampler; `7/10 < 1/√2`).
  Trace-power tests are norm tests with a gap (`TPTest.gapTest`, `TPTest.gapTest_root`).
  `gapTest_tpow`: so is the exact comparison `Tr (((Y+E)ᴴ(Y+E))^p) ≤ τ` on a perturbed matrix,
  `‖E‖ ≤ η`, for every threshold `τ ∈ [z (r' + η)^{2p}, (r − η)^{2p}]`; `root_window`: this
  window is nonempty for the root test when `z ≤ 2^p` and `η ≤ c/1000`.
* `tpClip j δ τ`: the **clipping rule of the compiler**: keep `R` if `Tr (Rᴴ R)^p` is at most the
  threshold `τ`, replace it by `0` otherwise. The threshold is clamped into the window
  `[z (δ/2)^{2p}, δ^{2p}]`, so that the rule is defined for every real `τ` and is the plain
  comparison with `τ` for `τ` in the window (`tpThr_of_mem`). Always `‖tpClip R‖ ≤ δ`
  (`norm_tpClip_le`), and `tpClip R = R` whenever `‖R‖ ≤ δ/2` and `z ≤ 4^p` (`tpClip_eq`). These
  are the two properties of a clipping rule that the program sampler uses (`Sec5.Hyp.clip_le`,
  `clip_eq`).

The construction with a cubic amplification step is described in docs/CUBIC_CONSTRUCTION.md.
-/

open Matrix
open scoped Matrix.Norms.L2Operator

namespace Graded

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- The trace power `Tr (Yᴴ Y)^{2^j}`, a nonnegative real. -/
noncomputable def tpow (j : ℕ) (Y : Matrix n n ℂ) : ℝ := (Matrix.trace ((Yᴴ * Y) ^ 2 ^ j)).re

/-- `‖A‖_F² = Re Tr (Aᴴ A)`. -/
lemma fnorm_sq_trace (A : Matrix n n ℂ) : fnorm A ^ 2 = (Matrix.trace (Aᴴ * A)).re := by
  rw [fnorm_sq, Matrix.trace, Complex.re_sum, Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [Matrix.diag_apply, Matrix.mul_apply, Matrix.conjTranspose_apply, Complex.re_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [mul_comm, Complex.star_def, Complex.mul_conj', ← Complex.ofReal_pow, Complex.ofReal_re]

lemma conjTranspose_gram_pow (Y : Matrix n n ℂ) (p : ℕ) : ((Yᴴ * Y) ^ p)ᴴ = (Yᴴ * Y) ^ p := by
  rw [Matrix.conjTranspose_pow, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]

/-- `(Yᴴ Y)^{2^{j+1}} = Bᴴ B` with `B = (Yᴴ Y)^{2^j}`. -/
lemma gram_pow_succ (Y : Matrix n n ℂ) (j : ℕ) :
    (Yᴴ * Y) ^ 2 ^ (j + 1) = ((Yᴴ * Y) ^ 2 ^ j)ᴴ * (Yᴴ * Y) ^ 2 ^ j := by
  rw [conjTranspose_gram_pow, ← pow_add, ← two_mul, ← pow_succ']

/-- The `C*` identity along powers of two: `‖(Yᴴ Y)^{2^j}‖ = ‖Y‖^{2·2^j}`. -/
lemma norm_gram_pow (Y : Matrix n n ℂ) : ∀ j : ℕ, ‖(Yᴴ * Y) ^ 2 ^ j‖ = ‖Y‖ ^ (2 * 2 ^ j)
  | 0 => by rw [pow_zero, pow_one, mul_one, l2_opNorm_conjTranspose_mul_self, sq]
  | j + 1 => by
    rw [gram_pow_succ, l2_opNorm_conjTranspose_mul_self, norm_gram_pow Y j, ← pow_add]
    congr 1
    ring

lemma tpow_zero (Y : Matrix n n ℂ) : tpow 0 Y = fnorm Y ^ 2 := by
  unfold tpow; rw [pow_zero, pow_one, fnorm_sq_trace]

lemma tpow_succ (Y : Matrix n n ℂ) (j : ℕ) :
    tpow (j + 1) Y = fnorm ((Yᴴ * Y) ^ 2 ^ j) ^ 2 := by
  unfold tpow; rw [gram_pow_succ, fnorm_sq_trace]

/-- **Lower bound**: `‖Y‖^{2p} ≤ Tr (Yᴴ Y)^p` for `p = 2^j`. -/
theorem norm_pow_le_tpow (Y : Matrix n n ℂ) : ∀ j : ℕ, ‖Y‖ ^ (2 * 2 ^ j) ≤ tpow j Y
  | 0 => by
    rw [tpow_zero, pow_zero, mul_one]
    exact pow_le_pow_left₀ (norm_nonneg _) (Net.norm_le_fnorm Y) 2
  | j + 1 => by
    rw [tpow_succ, show 2 * 2 ^ (j + 1) = (2 * 2 ^ j) * 2 by ring, pow_mul, ← norm_gram_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) (Net.norm_le_fnorm _) 2

/-- **Upper bound**: `Tr (Yᴴ Y)^p ≤ z ‖Y‖^{2p}` for `p = 2^j` and a matrix of order `z`. -/
theorem tpow_le (Y : Matrix n n ℂ) : ∀ j : ℕ, tpow j Y ≤ Fintype.card n * ‖Y‖ ^ (2 * 2 ^ j)
  | 0 => by
    rw [tpow_zero, pow_zero, mul_one]
    exact Net.fnorm_sq_le_card Y
  | j + 1 => by
    rw [tpow_succ, show 2 * 2 ^ (j + 1) = (2 * 2 ^ j) * 2 by ring, pow_mul, ← norm_gram_pow]
    exact Net.fnorm_sq_le_card _

lemma tpow_nonneg (j : ℕ) (Y : Matrix n n ℂ) : 0 ≤ tpow j Y :=
  (pow_nonneg (norm_nonneg _) _).trans (norm_pow_le_tpow Y j)

/-- A certified trace power bounds the norm. -/
theorem norm_le_of_tpow_le {r : ℝ} (hr : 0 ≤ r) {j : ℕ} {Y : Matrix n n ℂ}
    (h : tpow j Y ≤ r ^ (2 * 2 ^ j)) : ‖Y‖ ≤ r :=
  le_of_pow_le_pow_left₀ (by positivity) hr ((norm_pow_le_tpow Y j).trans h)

/-- A small norm gives a small trace power. -/
theorem tpow_le_of_norm_le {r ρ : ℝ} {j : ℕ} {Y : Matrix n n ℂ} (hY : ‖Y‖ ≤ ρ * r) :
    tpow j Y ≤ Fintype.card n * ρ ^ (2 * 2 ^ j) * r ^ (2 * 2 ^ j) := by
  have h1 : ‖Y‖ ^ (2 * 2 ^ j) ≤ (ρ * r) ^ (2 * 2 ^ j) := pow_le_pow_left₀ (norm_nonneg _) hY _
  calc tpow j Y ≤ Fintype.card n * ‖Y‖ ^ (2 * 2 ^ j) := tpow_le Y j
    _ ≤ Fintype.card n * (ρ * r) ^ (2 * 2 ^ j) :=
        mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg _)
    _ = Fintype.card n * ρ ^ (2 * 2 ^ j) * r ^ (2 * 2 ^ j) := by rw [mul_pow]; ring

/-! ### Trace-power tests -/

/-- **A trace-power test of radius `r` with slack `θ`**: the rule `acc` accepts only if
`Tr (Yᴴ Y)^p ≤ r^{2p}`, and it accepts whenever `Tr (Yᴴ Y)^p ≤ θ r^{2p}` (`p = 2^j`). -/
structure TPTest (j : ℕ) (r θ : ℝ) (acc : Matrix n n ℂ → Prop) : Prop where
  sound : ∀ Y, acc Y → tpow j Y ≤ r ^ (2 * 2 ^ j)
  complete : ∀ Y, tpow j Y ≤ θ * r ^ (2 * 2 ^ j) → acc Y

/-- **Soundness**: every accepted matrix has norm at most `r`. -/
theorem TPTest.norm_le {j : ℕ} {r θ : ℝ} {acc : Matrix n n ℂ → Prop} (h : TPTest j r θ acc)
    (hr : 0 ≤ r) {Y : Matrix n n ℂ} (hY : acc Y) : ‖Y‖ ≤ r :=
  norm_le_of_tpow_le hr (h.sound Y hY)

/-- **Completeness**: every matrix of norm at most `ρ r` is accepted, if `z ρ^{2p} ≤ θ`. -/
theorem TPTest.accept {j : ℕ} {r θ : ℝ} {acc : Matrix n n ℂ → Prop} (h : TPTest j r θ acc)
    (hr : 0 ≤ r) {ρ : ℝ} (hθ : Fintype.card n * ρ ^ (2 * 2 ^ j) ≤ θ)
    {Y : Matrix n n ℂ} (hY : ‖Y‖ ≤ ρ * r) : acc Y :=
  h.complete Y ((tpow_le_of_norm_le hY).trans
    (mul_le_mul_of_nonneg_right hθ (pow_nonneg hr _)))

/-- The exact comparison is a trace-power test with no slack. -/
theorem tptest_exact (j : ℕ) (r : ℝ) :
    TPTest j r 1 (fun Y : Matrix n n ℂ => tpow j Y ≤ r ^ (2 * 2 ^ j)) :=
  ⟨fun _ h => h, fun _ h => by rwa [one_mul] at h⟩

/-- The comparison with any threshold in the window `[θ r^{2p}, r^{2p}]` is a trace-power test
with slack `θ`. -/
theorem tptest_thr {j : ℕ} {r θ τ : ℝ} (h1 : θ * r ^ (2 * 2 ^ j) ≤ τ)
    (h2 : τ ≤ r ^ (2 * 2 ^ j)) : TPTest j r θ (fun Y : Matrix n n ℂ => tpow j Y ≤ τ) :=
  ⟨fun _ h => h.trans h2, fun _ h => h.trans h1⟩

/-- `z (7/10)^{2p} ≤ (49/50)^p` when `z ≤ 2^p`: the slack of the root test. -/
lemma card_mul_pow_root {z : ℝ} {p : ℕ} (hz : z ≤ 2 ^ p) :
    z * (7 / 10 : ℝ) ^ (2 * p) ≤ (49 / 50 : ℝ) ^ p := by
  have e : (7 / 10 : ℝ) ^ (2 * p) = (49 / 100 : ℝ) ^ p := by rw [pow_mul]; norm_num
  rw [e]
  calc z * (49 / 100 : ℝ) ^ p ≤ 2 ^ p * (49 / 100 : ℝ) ^ p :=
        mul_le_mul_of_nonneg_right hz (by positivity)
    _ = (49 / 50 : ℝ) ^ p := by rw [← mul_pow]; norm_num

/-- `z (1/2)^{2p} ≤ (1/2)^p` when `z ≤ 2^p`: the slack of the clipping test. -/
lemma card_mul_pow_half {z : ℝ} {p : ℕ} (hz : z ≤ 2 ^ p) :
    z * (1 / 2 : ℝ) ^ (2 * p) ≤ (1 / 2 : ℝ) ^ p := by
  have e : (1 / 2 : ℝ) ^ (2 * p) = (1 / 4 : ℝ) ^ p := by rw [pow_mul]; norm_num
  rw [e]
  calc z * (1 / 4 : ℝ) ^ p ≤ 2 ^ p * (1 / 4 : ℝ) ^ p :=
        mul_le_mul_of_nonneg_right hz (by positivity)
    _ = (1 / 2 : ℝ) ^ p := by rw [← mul_pow]; norm_num

/-! ### Norm tests with a gap -/

/-- A **norm test with a gap**: `acc` accepts only matrices of norm at most `r` (soundness), and
accepts every matrix of norm at most `r'` (completeness). This is all that the retry analysis of
the program sampler uses of the root test, with `r = c/4` and `r' = 7c/40`. -/
structure GapTest (r' r : ℝ) (acc : Matrix n n ℂ → Prop) : Prop where
  sound : ∀ Y, acc Y → ‖Y‖ ≤ r
  complete : ∀ Y, ‖Y‖ ≤ r' → acc Y

/-- A trace-power test of radius `r` with slack `θ ≥ z ρ^{2p}` is a norm test with the gap
`[ρ r, r]`. -/
theorem TPTest.gapTest {j : ℕ} {r θ : ℝ} {acc : Matrix n n ℂ → Prop} (h : TPTest j r θ acc)
    (hr : 0 ≤ r) {ρ : ℝ} (hθ : Fintype.card n * ρ ^ (2 * 2 ^ j) ≤ θ) : GapTest (ρ * r) r acc :=
  ⟨fun _ hY => h.norm_le hr hY, fun _ hY => h.accept hr hθ hY⟩

/-- **The root test accepts at the margin `7c/40` of the program sampler.** A trace-power test
at radius `c/4` with `p = 2^j ≥ log₂ z` and slack `θ ≥ (49/50)^p` is a norm test with the gap
`[7c/40, c/4]`. -/
theorem TPTest.gapTest_root {j : ℕ} {c θ : ℝ} {acc : Matrix n n ℂ → Prop}
    (h : TPTest j (c / 4) θ acc) (hc : 0 ≤ c) (hz : Fintype.card n ≤ 2 ^ 2 ^ j)
    (hθ : (49 / 50 : ℝ) ^ 2 ^ j ≤ θ) : GapTest (7 * c / 40) (c / 4) acc := by
  have hz' : (Fintype.card n : ℝ) ≤ 2 ^ 2 ^ j := by exact_mod_cast hz
  have h1 := h.gapTest (by linarith) (ρ := 7 / 10) ((card_mul_pow_root hz').trans hθ)
  rwa [show (7 / 10 : ℝ) * (c / 4) = 7 * c / 40 by ring] at h1

/-- **The exact trace-power comparison, possibly on a perturbed matrix.** Let `‖E‖ ≤ η ≤ r` and
let the threshold satisfy `z (r' + η)^{2p} ≤ τ ≤ (r − η)^{2p}`. Then the comparison
`Tr (((Y+E)ᴴ (Y+E))^p) ≤ τ` is a norm test for `Y` with the gap `[r', r]`. With `E = 0` and
`η = 0` this is the plain comparison. In the compiler `Y + E` is the error matrix evaluated
with a dyadic approximation of the amplitude `c`; then the comparison is exact in
`ℤ[√2, 1/2]`. -/
theorem gapTest_tpow {j : ℕ} {r' r η τ : ℝ} (E : Matrix n n ℂ) (hE : ‖E‖ ≤ η) (hη : η ≤ r)
    (h1 : Fintype.card n * (r' + η) ^ (2 * 2 ^ j) ≤ τ) (h2 : τ ≤ (r - η) ^ (2 * 2 ^ j)) :
    GapTest r' r (fun Y : Matrix n n ℂ => tpow j (Y + E) ≤ τ) := by
  refine ⟨fun Y hY => ?_, fun Y hY => ?_⟩
  · have h3 : ‖Y + E‖ ≤ r - η := norm_le_of_tpow_le (by linarith) (hY.trans h2)
    calc ‖Y‖ = ‖(Y + E) - E‖ := by rw [add_sub_cancel_right]
      _ ≤ ‖Y + E‖ + ‖E‖ := norm_sub_le _ _
      _ ≤ r := by linarith
  · have h3 : ‖Y + E‖ ≤ r' + η := (norm_add_le _ _).trans (by linarith)
    exact ((tpow_le (Y + E) j).trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (norm_nonneg _) h3 _) (Nat.cast_nonneg _))).trans h1

/-- **The window of the root test is nonempty**: `z (7c/40 + η)^{2p} ≤ (c/4 − η)^{2p}` when
`z ≤ 2^p` and `η ≤ c/1000` (`2 · 0.176² < 0.249²`). So thresholds as in `gapTest_tpow` with
`r' = 7c/40`, `r = c/4` exist. -/
lemma root_window {z : ℝ} {p : ℕ} (hz : z ≤ 2 ^ p) {c η : ℝ} (hη0 : 0 ≤ η) (hη : η ≤ c / 1000) :
    z * (7 * c / 40 + η) ^ (2 * p) ≤ (c / 4 - η) ^ (2 * p) := by
  have hc : 0 ≤ c := by linarith
  have ha0 : 0 ≤ 7 * c / 40 + η := by linarith
  have ha : 7 * c / 40 + η ≤ 176 / 1000 * c := by linarith
  have hb : 249 / 1000 * c ≤ c / 4 - η := by linarith
  have e1 : (176 / 1000 * c) ^ (2 * p) = ((176 / 1000 : ℝ) ^ 2) ^ p * (c ^ 2) ^ p := by
    rw [pow_mul, mul_pow, mul_pow]
  have e2 : (249 / 1000 * c) ^ (2 * p) = ((249 / 1000 : ℝ) ^ 2) ^ p * (c ^ 2) ^ p := by
    rw [pow_mul, mul_pow, mul_pow]
  have h3 : (2 : ℝ) ^ p * ((176 / 1000 : ℝ) ^ 2) ^ p ≤ ((249 / 1000 : ℝ) ^ 2) ^ p := by
    rw [← mul_pow]
    exact pow_le_pow_left₀ (by norm_num) (by norm_num) p
  calc z * (7 * c / 40 + η) ^ (2 * p) ≤ 2 ^ p * (176 / 1000 * c) ^ (2 * p) :=
        mul_le_mul hz (pow_le_pow_left₀ ha0 ha _) (pow_nonneg ha0 _) (by positivity)
    _ = (2 ^ p * ((176 / 1000 : ℝ) ^ 2) ^ p) * (c ^ 2) ^ p := by rw [e1]; ring
    _ ≤ ((249 / 1000 : ℝ) ^ 2) ^ p * (c ^ 2) ^ p :=
        mul_le_mul_of_nonneg_right h3 (by positivity)
    _ = (249 / 1000 * c) ^ (2 * p) := e2.symm
    _ ≤ (c / 4 - η) ^ (2 * p) := pow_le_pow_left₀ (mul_nonneg (by norm_num) hc) hb _

/-! ### The clipping rule of the compiler -/

/-- The effective threshold of the clipping test: `τ` clamped into the window
`[z (δ/2)^{2p}, δ^{2p}]` (`p = 2^j`, `z` the order of the matrix). -/
noncomputable def tpThr (j : ℕ) (δ τ : ℝ) (z : ℕ) : ℝ :=
  min (δ ^ (2 * 2 ^ j)) (max (z * (δ / 2) ^ (2 * 2 ^ j)) τ)

lemma tpThr_of_mem {j : ℕ} {δ τ : ℝ} {z : ℕ} (h1 : z * (δ / 2) ^ (2 * 2 ^ j) ≤ τ)
    (h2 : τ ≤ δ ^ (2 * 2 ^ j)) : tpThr j δ τ z = τ := by
  unfold tpThr; rw [max_eq_right h1, min_eq_right h2]

/-- **The trace-power clipping rule**: keep `R` if `Tr (Rᴴ R)^p` is at most the (clamped)
threshold, replace it by zero otherwise. -/
noncomputable def tpClip (j : ℕ) (δ τ : ℝ) (R : Matrix n n ℂ) : Matrix n n ℂ := by
  classical
  exact if tpow j R ≤ tpThr j δ τ (Fintype.card n) then R else 0

/-- For a threshold in the window the rule is the plain comparison with it. -/
lemma tpClip_of_mem {j : ℕ} {δ τ : ℝ}
    (h1 : (Fintype.card n : ℕ) * (δ / 2) ^ (2 * 2 ^ j) ≤ τ) (h2 : τ ≤ δ ^ (2 * 2 ^ j))
    (R : Matrix n n ℂ) : tpClip j δ τ R = (by classical exact if tpow j R ≤ τ then R else 0) := by
  unfold tpClip; rw [tpThr_of_mem h1 h2]

/-- The clipped matrix has norm at most `δ`, for every threshold. -/
lemma norm_tpClip_le (j : ℕ) {δ : ℝ} (hδ : 0 ≤ δ) (τ : ℝ) (R : Matrix n n ℂ) :
    ‖tpClip j δ τ R‖ ≤ δ := by
  unfold tpClip
  split_ifs with h
  · exact norm_le_of_tpow_le hδ (h.trans (min_le_left _ _))
  · rw [norm_zero]; exact hδ

/-- A matrix of norm at most `δ/2` is not clipped, for every threshold, if `z ≤ 4^p`. -/
lemma tpClip_eq (j : ℕ) {δ : ℝ} (hδ : 0 ≤ δ) (τ : ℝ)
    (hz : Fintype.card n ≤ 2 ^ (2 * 2 ^ j)) {R : Matrix n n ℂ} (hR : ‖R‖ ≤ δ / 2) :
    tpClip j δ τ R = R := by
  unfold tpClip
  rw [if_pos]
  have h1 : tpow j R ≤ Fintype.card n * (δ / 2) ^ (2 * 2 ^ j) :=
    (tpow_le R j).trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (norm_nonneg _) hR _) (Nat.cast_nonneg _))
  refine h1.trans (le_min ?_ (le_max_left _ _))
  have hc : (Fintype.card n : ℝ) ≤ 2 ^ (2 * 2 ^ j) := by exact_mod_cast hz
  have hd : 0 ≤ δ ^ (2 * 2 ^ j) := pow_nonneg hδ _
  have h2 : (0 : ℝ) < 2 ^ (2 * 2 ^ j) := by positivity
  rw [div_pow, mul_div_assoc', div_le_iff₀ h2, mul_comm (δ ^ (2 * 2 ^ j))]
  exact mul_le_mul_of_nonneg_right hc hd

end Graded
