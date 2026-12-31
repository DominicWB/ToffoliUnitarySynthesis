import GradedSynthesis.Sec4.Final
import GradedSynthesis.Prob.Accept

/-!
# Sampled basis words

This is the paragraph "Basis words" of the compiler of the construction with a cubic amplification
step (docs/CUBIC_CONSTRUCTION.md). The compiler does not choose the basis words by existence. For a
candidate `A'` at height `k + 1` it draws a pair of words from the design walk of the balancing
lemma (`propLaw`: two independent random circuits of length `walkLen n`) and keeps drawing until the
pair passes two tests on every child target (`Accepts`): an operator-norm test with the gap
`[ρ a, a]` and a normalised Frobenius test with the gap `[(1 + 1/n)(μ + 2t) λ, μ' λ']`
(`WordTestsAt ρ`). A pair is stored for its key `(k, A')` and reused if the key recurs.
* **One family of tests** (`WordTestsAt ρ c`): the completeness radius `ρ a` of the operator test
  is a parameter. The compiler's tests are `WordTests c = WordTestsAt (3/4) c`; those of the
  description (radii `14 C a_j/(5σ_j) = (7/10) a_{j+1}` at Lean's `K_a = 4 C_op`) are
  `WordTestsSharp c = WordTestsAt (7/10) c`. Acceptance (`Accepts`), its probability (`pAcc`),
  the accepted-pair law (`accLaw`) and every lemma below are stated once, for every radius; the
  completeness lemmas need `ρ ≥ 7/10`, which a default argument proves for a numeral radius. A
  test at radius `ρ` is one at every smaller radius (`WordTestsAt.mono`).
* **Exact tests** (`exactTests`, `tpTests`): the comparisons `Tr ((TᴴT)^{2^j}) ≤ τ^{op}` and
  `‖T‖_F² ≤ τ^F` are such tests for thresholds in the windows `z (ρa)^{2p} ≤ τ^{op} ≤ a^{2p}`
  (`exactTests_op_gap`) and `z ℓ² ≤ τ^F ≤ z u²` (`fr_window`; `fGapTest_fsq`). At the compiler's
  radius `3/4` the window is nonempty when `2n ≤ 2^j` (`op_window`; `tpWordTests`), at the
  radius `7/10` of the description when `n ≤ 2^j`, its condition `p ≥ n` (`op_window_dyadic`,
  `op_window_sharp`; `tpWordTestsSharp`).
* **Soundness** (`pairOK_of_accepts`): an accepted pair gives admissible children, whatever its
  probability.
* **Completeness** (`accepts_of_flat`): a pair satisfying the balancing bounds at a
  candidate within `2δ` of an admissible target is accepted (`child_bounds_of_flat_sharp`: the
  child targets have `‖T‖ ≤ (7/10) a`).
* **Acceptance probability** (`pAcc_ge_exp`, `half_le_pAcc`, `pAcc_ge`): by the probability form of
  the balancing lemma (`Sec3.two_sided_balancing_prob`) a proposal is accepted with probability at
  least `1 − C_bal z³ d^{−9} > 1/2`.
* **The accepted pair** (`accLaw`, `proposals_key`, `proposals_key_exact`, `proposals_key_mean`):
  its law is the proposal law conditioned on acceptance (`FinLaw.condLaw`), and the first-passing
  algorithm produces it: the number of rejected proposals is geometric and independent of the
  accepted pair (`P_firstAcc_cond`); the expected number of proposals is at most `2`
  (`E_attempts_le`; exactly `(1 − (1 − p)^m)/p` for the cap `m`, with mean `1/p < 2` uncapped);
  every pair of positive weight is accepted, hence admissible.
* **Tables** (`tabLaw`, `tabWC`): for a finite set `K` of keys, a table assigns a proposal to every
  key, independently, each from its accepted-pair law (`FinLaw.pi`). The word choice of a table
  uses its entry at the keys of `K` (if it is accepted, which holds on the support at every key of
  positive acceptance probability, `tabWC_eq`) and the canonical words elsewhere. Every table
  gives an admissible word choice (`wordsOK_tab`).
* **One root attempt** (`rootLaw`): first the table, independently of the pilot and rounding
  coins, then the program sample of the sampler with the words of the table. This is the
  conditioning of the description on the whole table of accepted pairs. **The fixed-error
  proposition for this law**, the **root test with both implications** and the **retries**
  (`root_words`) follow from the fixed-error analysis for each fixed table by averaging
  (`FinLaw.P_bind_le`, `FinLaw.E_bind`).

Lazy sampling (a pair is drawn only when its key is first requested, from fresh randomness) gives
the same law as a table drawn in advance for a set `K` containing every key that can be
requested (`Sec4.Sched.lz_eq_root` in `Sec4/LazyRoot.lean`). The finite set of possible
keys is provided by `Exec.RT.keys` and `Exec.RT.asksIn_keys` in `Exec/LazyR.lean`.
The reader makes one query per internal trial (`Sec5.WData.evalE_lawR` in `Sec5/Reader.lean`).
Each query produces at most one new key.
-/

open Matrix Finset Filter
open scoped Matrix.Norms.L2Operator

namespace Graded.Sec4

open Graded.Sec5

/-- A **normalised Frobenius test with a gap**: accepts only matrices with `τ = ‖·‖_F/√z ≤ r`, and
accepts every matrix with `τ ≤ r'`. -/
structure FGapTest {ι : Type*} [Fintype ι] [DecidableEq ι] (r' r : ℝ)
    (acc : Matrix ι ι ℂ → Prop) : Prop where
  sound : ∀ Y, acc Y → fnorm Y / Real.sqrt (Fintype.card ι) ≤ r
  complete : ∀ Y, fnorm Y / Real.sqrt (Fintype.card ι) ≤ r' → acc Y

namespace Sched

variable (S : Sched)

/-! ### The tests of a proposal -/

/-- **Tests of child targets with the operator radius `ρ`**, one pair per child height `k < L`: an
operator-norm test with the gap `[ρ a, a]` and a normalised Frobenius test with the gap
`[(1 + 1/n)(μ + 2t) λ', μ' λ']` (`j = L − 1 − k` the depth of the parent). The completeness radius
`ρ a` of the operator test is the only parameter: the compiler's tests have `ρ = 3/4`
(`WordTests`), those of the description `ρ = 7/10` (`WordTestsSharp`). Instances with exact
comparisons are `exactTests` and `tpTests`. -/
structure WordTestsAt (ρ c : ℝ) where
  op : ∀ k, Mat S.shape k → Prop
  fr : ∀ k, Mat S.shape k → Prop
  op_gap : ∀ k < S.L, GapTest (ρ * S.amp c (S.L - k)) (S.amp c (S.L - k)) (op k)
  fr_gap : ∀ k < S.L, FGapTest
    ((1 + 1 / (S.n : ℝ)) * (S.μ c (S.L - 1 - k) + 2 * S.tt c (S.L - 1 - k)) * S.lam c (S.L - k))
    (S.μ c (S.L - k) * S.lam c (S.L - k)) (fr k)

/-- **The compiler's tests of child targets**: the operator gap `[(3/4) a, a]`. Every compiler
theorem takes tests of this type; an instance with exact comparisons is `tpWordTests`. -/
abbrev WordTests (c : ℝ) : Type := S.WordTestsAt (3 / 4) c

/-- **The tests of child targets of the description** (its compiler, "Basis words"): the operator
gap `[(7/10) a, a]`, the radii `14 C a_j/(5σ_j) = (7/10) a_{j+1}` at Lean's `K_a = 4 C_op`. An
instance with exact comparisons is `tpWordTestsSharp`. -/
abbrev WordTestsSharp (c : ℝ) : Type := S.WordTestsAt (7 / 10) c

/-- **A test of radius `ρ` is a test of every smaller radius `ρ' ≤ ρ`**, with the same predicates
(`0 < c`, so the amplitudes are positive). For example the compiler's tests are tests at the radius
of the description: `wt.mono S hc (by norm_num) : S.WordTestsSharp c` for `wt : S.WordTests c`.
Acceptance and its probability are unchanged, by definition. -/
def WordTestsAt.mono {ρ ρ' c : ℝ} (hc : 0 < c) (h : ρ' ≤ ρ) (wt : S.WordTestsAt ρ c) :
    S.WordTestsAt ρ' c where
  op := wt.op
  fr := wt.fr
  op_gap k hk := ⟨(wt.op_gap k hk).sound, fun Y hY => (wt.op_gap k hk).complete Y
    (hY.trans (mul_le_mul_of_nonneg_right h (amp_pos (S := S) hc _).le))⟩
  fr_gap := wt.fr_gap

/-- A proposed pair of words is **accepted** at the candidate `A'` (height `k + 1`) if every child
target passes both tests. -/
def Accepts {ρ c : ℝ} (wt : S.WordTestsAt ρ c) (σf : S.SigmaF) (k : ℕ) (A' : Mat S.shape (k + 1))
    (p : S.BW k × S.BW k) : Prop :=
  ∀ cc, wt.op k (S.ctgtP σf k A' p cc) ∧ wt.fr k (S.ctgtP σf k A' p cc)

/-- **Soundness of the word tests**: an accepted pair gives admissible child targets. -/
lemma pairOK_of_accepts {ρ c : ℝ} (wt : S.WordTestsAt ρ c) {σf : S.SigmaF} {k : ℕ}
    (hk : k < S.L) {A' : Mat S.shape (k + 1)} {p : S.BW k × S.BW k}
    (h : S.Accepts wt σf k A' p) : S.PairOK σf c k A' p := by
  intro cc
  obtain ⟨h1, h2⟩ := h cc
  refine ⟨(wt.op_gap k hk).sound _ h1, ?_⟩
  have := (wt.fr_gap k hk).sound _ h2
  rwa [card_Ix] at this

/-- **Completeness of the word tests**: for `S.OK`, `0 < c`, `K₁ r₀² c² ≤ β/10`, `k < L` and an
operator radius `ρ ≥ 7/10` (the default argument proves this for a numeral radius, such as the
compiler's `3/4`), words satisfying the balancing bounds at a candidate of height `k + 1` within
`2δ` of an admissible target are accepted. The child targets have `‖T‖ ≤ (7/10) a`
(`child_bounds_of_flat_sharp`). -/
lemma accepts_of_flat (hS : S.OK) {c : ℝ} (hc : 0 < c) (ht0 : K₁ * S.rr 0 ^ 2 * c ^ 2 ≤ β / 10)
    {ρ : ℝ} (wt : S.WordTestsAt ρ c) {σf : S.SigmaF} {k : ℕ} (hk : k < S.L)
    {A A' : Mat S.shape (k + 1)} (hA : (S.par c).Adm (k + 1) A)
    (hA' : ‖A' - A‖ ≤ 2 * S.del c (S.L - (k + 1)))
    (hcard : Fintype.card (Bits (Fin (S.qk k + 2))) =
      Fintype.card (Fin (S.shape.R k) × Ix S.shape k))
    {p : S.BW k × S.BW k} (hp : GoodW S.n (σf.σ k hcard) A' p.1.1 p.2.1)
    (hρ : 7 / 10 ≤ ρ := by norm_num) :
    S.Accepts wt σf k A' p := by
  intro cc
  obtain ⟨h1, h2⟩ := S.child_bounds_of_flat_sharp hS hc ht0 hk hA hA' hcard hp cc
  have h1' : ‖S.ctgtP σf k A' p cc‖ ≤ ρ * S.amp c (S.L - k) :=
    h1.trans (mul_le_mul_of_nonneg_right hρ (amp_pos (S := S) hc _).le)
  refine ⟨(wt.op_gap k hk).complete _ h1', (wt.fr_gap k hk).complete _ ?_⟩
  rwa [card_Ix]

/-! ### Exact tests of a proposal -/

/-- **A Frobenius-square comparison is a normalised Frobenius test**: `‖Y‖_F² ≤ τ` has the gap
`[r', r]` for every threshold `z r'² ≤ τ ≤ z r²` (`z` the order of the matrices, `r ≥ 0`). -/
lemma fGapTest_fsq {ι : Type*} [Fintype ι] [DecidableEq ι] {r' r τ : ℝ} (hr : 0 ≤ r)
    (h1 : (Fintype.card ι : ℝ) * r' ^ 2 ≤ τ) (h2 : τ ≤ (Fintype.card ι : ℝ) * r ^ 2) :
    FGapTest r' r (fun Y : Matrix ι ι ℂ => fnorm Y ^ 2 ≤ τ) := by
  rcases Nat.eq_zero_or_pos (Fintype.card ι) with hz | hz
  · haveI : IsEmpty ι := Fintype.card_eq_zero_iff.1 hz
    have hY0 : ∀ Y : Matrix ι ι ℂ, fnorm Y = 0 := fun Y => by simp [fnorm]
    rw [hz, Nat.cast_zero, zero_mul] at h1
    refine ⟨fun Y _ => ?_, fun Y _ => ?_⟩
    · rw [hz, Nat.cast_zero, Real.sqrt_zero, div_zero]; exact hr
    · rw [hY0]; linarith
  · have hz' : (0 : ℝ) < Fintype.card ι := by exact_mod_cast hz
    have hs : 0 < Real.sqrt (Fintype.card ι) := Real.sqrt_pos.2 hz'
    have hss : Real.sqrt (Fintype.card ι) ^ 2 = Fintype.card ι := Real.sq_sqrt hz'.le
    refine ⟨fun Y hY => ?_, fun Y hY => ?_⟩
    · rw [div_le_iff₀ hs]
      have h0 : 0 ≤ r * Real.sqrt (Fintype.card ι) := mul_nonneg hr hs.le
      have h3 : fnorm Y ^ 2 ≤ (r * Real.sqrt (Fintype.card ι)) ^ 2 := by
        rw [mul_pow, hss]
        have : (Fintype.card ι : ℝ) * r ^ 2 = r ^ 2 * Fintype.card ι := mul_comm _ _
        linarith
      exact (pow_le_pow_iff_left₀ (fnorm_nonneg Y) h0 two_ne_zero).1 h3
    · have h3 : fnorm Y ≤ r' * Real.sqrt (Fintype.card ι) := (div_le_iff₀ hs).1 hY
      have h4 : fnorm Y ^ 2 ≤ (r' * Real.sqrt (Fintype.card ι)) ^ 2 :=
        pow_le_pow_left₀ (fnorm_nonneg Y) h3 2
      rw [mul_pow, hss] at h4
      have : r' ^ 2 * (Fintype.card ι : ℝ) = Fintype.card ι * r' ^ 2 := mul_comm _ _
      linarith

/-- **The window of the operator test at the compiler's radius `3/4`** is nonempty when
`2n ≤ 2^j`: `z (3a/4)^{2p} ≤ a^{2p}` (`p = 2^j`) at every height `k ≤ L`, since `z ≤ 2^n` and
`(3/4)^{4n} ≤ 2^{−n}`. -/
lemma op_window (hS : S.OK) {k : ℕ} (hk : k ≤ S.L) {j : ℕ} (hj : 2 * S.n ≤ 2 ^ j) {a : ℝ}
    (ha : 0 ≤ a) :
    (Fintype.card (Ix S.shape k) : ℝ) * (3 / 4 * a) ^ (2 * 2 ^ j) ≤ a ^ (2 * 2 ^ j) := by
  have hz : (Fintype.card (Ix S.shape k) : ℝ) ≤ 2 ^ S.n := by
    rw [Sec5.card_Ix, S.dim_eq k hk]
    have := S.hexp_le hS hk
    exact_mod_cast Nat.pow_le_pow_right (by norm_num) (by omega)
  have h34 : (3 / 4 : ℝ) ^ (2 * 2 ^ j) ≤ (1 / 2) ^ S.n := by
    have e : (3 / 4 : ℝ) ^ (2 * 2 ^ j) = ((3 / 4 : ℝ) ^ 2) ^ (2 ^ j) := pow_mul _ _ _
    rw [e]
    calc ((3 / 4 : ℝ) ^ 2) ^ (2 ^ j) ≤ ((3 / 4 : ℝ) ^ 2) ^ (2 * S.n) :=
          pow_le_pow_of_le_one (by norm_num) (by norm_num) hj
      _ = (((3 / 4 : ℝ) ^ 2) ^ 2) ^ S.n := pow_mul _ _ _
      _ ≤ (1 / 2) ^ S.n := pow_le_pow_left₀ (by norm_num) (by norm_num) _
  have hp : 0 ≤ a ^ (2 * 2 ^ j) := pow_nonneg ha _
  have h2 : (2 : ℝ) ^ S.n * (1 / 2) ^ S.n = 1 := by rw [← mul_pow]; norm_num
  calc (Fintype.card (Ix S.shape k) : ℝ) * (3 / 4 * a) ^ (2 * 2 ^ j)
      = (Fintype.card (Ix S.shape k) : ℝ) * (3 / 4) ^ (2 * 2 ^ j) * a ^ (2 * 2 ^ j) := by
        rw [mul_pow]; ring
    _ ≤ 2 ^ S.n * (1 / 2) ^ S.n * a ^ (2 * 2 ^ j) := by gcongr
    _ = a ^ (2 * 2 ^ j) := by rw [h2, one_mul]

/-- **The window of the operator test in the form of the description** (the norm tests of its
compiler): for `S.OK`, `0 ≤ a` and `n ≤ 2^j`, `2 z (7a/10)^{2p} ≤ (49/50)^p a^{2p}` (`p = 2^j`) at
every height `k ≤ L`, since `2z ≤ 2^n ≤ 2^p` and `2^p (7/10)^{2p} = (49/50)^p`
(`card_mul_pow_root`). This is the window `2z r'^{2p} ≤ (49/50)^p r^{2p}` of the description with
`r' = 7a/10`. -/
lemma op_window_dyadic (hS : S.OK) {k : ℕ} (hk : k ≤ S.L) {j : ℕ} (hj : S.n ≤ 2 ^ j) {a : ℝ}
    (ha : 0 ≤ a) :
    2 * (Fintype.card (Ix S.shape k) : ℝ) * (7 / 10 * a) ^ (2 * 2 ^ j) ≤
      (49 / 50 : ℝ) ^ (2 ^ j) * a ^ (2 * 2 ^ j) := by
  have hz : 2 * (Fintype.card (Ix S.shape k) : ℝ) ≤ 2 ^ (2 ^ j) := by
    rw [Sec5.card_Ix, S.dim_eq k hk]
    have := S.hexp_le hS hk
    have h1 : 1 ≤ 2 ^ j := Nat.one_le_two_pow
    have h2 : S.hexp k + 1 ≤ 2 ^ j := by omega
    have h3 : (2 : ℕ) * 2 ^ S.hexp k ≤ 2 ^ (2 ^ j) := by
      calc (2 : ℕ) * 2 ^ S.hexp k = 2 ^ (S.hexp k + 1) := by ring
        _ ≤ 2 ^ (2 ^ j) := Nat.pow_le_pow_right (by norm_num) h2
    exact_mod_cast h3
  have h1 := card_mul_pow_root hz
  rw [mul_pow, ← mul_assoc]
  gcongr

/-- **The window of the operator test at the radius `7/10` of the description** is nonempty when
`n ≤ 2^j` (its condition `p ≥ n`): `z (7a/10)^{2p} ≤ a^{2p}` (`p = 2^j`) at every height
`k ≤ L`, for `S.OK` and `0 ≤ a` (from `op_window_dyadic`, since `(49/50)^p ≤ 1`). -/
lemma op_window_sharp (hS : S.OK) {k : ℕ} (hk : k ≤ S.L) {j : ℕ} (hj : S.n ≤ 2 ^ j) {a : ℝ}
    (ha : 0 ≤ a) :
    (Fintype.card (Ix S.shape k) : ℝ) * (7 / 10 * a) ^ (2 * 2 ^ j) ≤ a ^ (2 * 2 ^ j) := by
  have h0 : 0 ≤ (Fintype.card (Ix S.shape k) : ℝ) * (7 / 10 * a) ^ (2 * 2 ^ j) :=
    mul_nonneg (Nat.cast_nonneg _) (pow_nonneg (by linarith) _)
  calc (Fintype.card (Ix S.shape k) : ℝ) * (7 / 10 * a) ^ (2 * 2 ^ j)
      ≤ 2 * (Fintype.card (Ix S.shape k) : ℝ) * (7 / 10 * a) ^ (2 * 2 ^ j) := by linarith
    _ ≤ (49 / 50 : ℝ) ^ (2 ^ j) * a ^ (2 * 2 ^ j) := S.op_window_dyadic hS hk hj ha
    _ ≤ 1 * a ^ (2 * 2 ^ j) :=
        mul_le_mul_of_nonneg_right (pow_le_one₀ (by norm_num) (by norm_num)) (pow_nonneg ha _)
    _ = a ^ (2 * 2 ^ j) := one_mul _

/-- **The window of the Frobenius test is nonempty** at every child height: the lower radius
`(1 + 1/n)(μ_j + 2t_j) λ_{j+1}` is at most the upper radius `μ_{j+1} λ_{j+1}`, and it is
nonnegative. -/
lemma fr_window {c : ℝ} (hc : 0 < c) {k : ℕ} (hk : k < S.L) :
    0 ≤ (1 + 1 / (S.n : ℝ)) * (S.μ c (S.L - 1 - k) + 2 * S.tt c (S.L - 1 - k)) *
        S.lam c (S.L - k) ∧
      (1 + 1 / (S.n : ℝ)) * (S.μ c (S.L - 1 - k) + 2 * S.tt c (S.L - 1 - k)) *
        S.lam c (S.L - k) ≤ S.μ c (S.L - k) * S.lam c (S.L - k) := by
  have e : S.L - k = S.L - 1 - k + 1 := by omega
  have hμ := μ_pos (S := S) hc (S.L - 1 - k)
  have ht := tt_pos (S := S) hc (S.L - 1 - k)
  have hl := lam_pos (S := S) hc (S.L - k)
  have hn : (0 : ℝ) ≤ 1 / (S.n : ℝ) := by positivity
  have hμ' : S.μ c (S.L - k) = (1 + 1 / (S.n : ℝ)) * (S.μ c (S.L - 1 - k) +
      4 * S.tt c (S.L - 1 - k)) := by rw [e]; rfl
  refine ⟨mul_nonneg (mul_nonneg (by linarith) (by linarith)) hl.le, ?_⟩
  rw [hμ']
  refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (by linarith) (by linarith)) hl.le

/-- **The trace-power comparison is an operator test**: for `0 < c` and thresholds in the window
`z (ρa)^{2p} ≤ τop ≤ a^{2p}` (`p = 2^j`), the comparison `Tr ((TᴴT)^{2^j}) ≤ τop k` has the gap
`[ρ a, a]` at every child height `k < L` (`gapTest_tpow`). -/
lemma exactTests_op_gap {ρ c : ℝ} (hc : 0 < c) (j : ℕ) (τop : ℕ → ℝ)
    (hop1 : ∀ k < S.L, (Fintype.card (Ix S.shape k) : ℝ) *
      (ρ * S.amp c (S.L - k)) ^ (2 * 2 ^ j) ≤ τop k)
    (hop2 : ∀ k < S.L, τop k ≤ S.amp c (S.L - k) ^ (2 * 2 ^ j)) :
    ∀ k < S.L, GapTest (ρ * S.amp c (S.L - k)) (S.amp c (S.L - k))
      (fun T : Mat S.shape k => tpow j T ≤ τop k) := by
  intro k hk
  have h := gapTest_tpow (j := j) (r' := ρ * S.amp c (S.L - k)) (r := S.amp c (S.L - k))
    (η := 0) (τ := τop k) (0 : Mat S.shape k)
    (norm_zero (E := Mat S.shape k)).le (amp_pos (S := S) hc _).le
    (by rw [add_zero]; exact hop1 k hk) (by rw [sub_zero]; exact hop2 k hk)
  refine ⟨fun Y hY => h.sound Y (by rwa [add_zero]), fun Y hY => ?_⟩
  have := h.complete Y hY
  rwa [add_zero] at this

/-- **The exact tests of a proposal** (the compiler of the description, "Basis words"), at the
operator radius `ρ`:
at the child height `k`, the trace-power comparison `Tr ((TᴴT)^{2^j}) ≤ τop k` and the Frobenius
comparison `‖T‖_F² ≤ τfr k`, for `0 < c` and thresholds in the windows
`z (ρa)^{2p} ≤ τop ≤ a^{2p}` (`p = 2^j`; `exactTests_op_gap`) and `z ℓ² ≤ τfr ≤ z u²` (`ℓ ≤ u` the
two Frobenius radii, `fr_window`). -/
noncomputable def exactTests {ρ c : ℝ} (hc : 0 < c) (j : ℕ) (τop τfr : ℕ → ℝ)
    (hop1 : ∀ k < S.L, (Fintype.card (Ix S.shape k) : ℝ) *
      (ρ * S.amp c (S.L - k)) ^ (2 * 2 ^ j) ≤ τop k)
    (hop2 : ∀ k < S.L, τop k ≤ S.amp c (S.L - k) ^ (2 * 2 ^ j))
    (hfr1 : ∀ k < S.L, (Fintype.card (Ix S.shape k) : ℝ) *
      ((1 + 1 / (S.n : ℝ)) * (S.μ c (S.L - 1 - k) + 2 * S.tt c (S.L - 1 - k)) *
        S.lam c (S.L - k)) ^ 2 ≤ τfr k)
    (hfr2 : ∀ k < S.L, τfr k ≤ (Fintype.card (Ix S.shape k) : ℝ) *
      (S.μ c (S.L - k) * S.lam c (S.L - k)) ^ 2) :
    S.WordTestsAt ρ c where
  op k T := tpow j T ≤ τop k
  fr k T := fnorm T ^ 2 ≤ τfr k
  op_gap := S.exactTests_op_gap hc j τop hop1 hop2
  fr_gap k hk := fGapTest_fsq
    (mul_nonneg (μ_pos (S := S) hc _).le (lam_pos (S := S) hc _).le) (hfr1 k hk) (hfr2 k hk)

/-- **Exact tests with the upper thresholds**: accept iff `Tr ((TᴴT)^{2^j}) ≤ a^{2·2^j}` and
`‖T‖_F² ≤ z (μ' λ')²`, for `0 < c` and a trace power `p = 2^j` at which the operator window at
the radius `ρ` is nonempty at every child height (`hwin`). -/
noncomputable def tpTests {ρ c : ℝ} (hc : 0 < c) (j : ℕ)
    (hwin : ∀ k < S.L, (Fintype.card (Ix S.shape k) : ℝ) *
      (ρ * S.amp c (S.L - k)) ^ (2 * 2 ^ j) ≤ S.amp c (S.L - k) ^ (2 * 2 ^ j)) :
    S.WordTestsAt ρ c :=
  S.exactTests hc j (fun k => S.amp c (S.L - k) ^ (2 * 2 ^ j))
    (fun k => (Fintype.card (Ix S.shape k) : ℝ) * (S.μ c (S.L - k) * S.lam c (S.L - k)) ^ 2)
    hwin (fun _ _ => le_rfl)
    (fun _ hk => mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (S.fr_window hc hk).1 (S.fr_window hc hk).2 2) (Nat.cast_nonneg _))
    (fun _ _ => le_rfl)

/-- **Exact word tests at the compiler's radius exist**: the tests `tpTests` at `ρ = 3/4`, for
`S.OK`, `0 < c` and any `j` with `2n ≤ 2^j` (`op_window`). -/
noncomputable def tpWordTests (hS : S.OK) {c : ℝ} (hc : 0 < c) {j : ℕ} (hj : 2 * S.n ≤ 2 ^ j) :
    S.WordTests c :=
  S.tpTests hc j fun _ hk => S.op_window hS hk.le hj (amp_pos (S := S) hc _).le

/-- **Exact word tests at the radius of the description exist**: the tests `tpTests` at `ρ = 7/10`,
for `S.OK`, `0 < c` and any `j` with `n ≤ 2^j` (the condition `p ≥ n` of the description, for
example `j = pexp`, `n_le_two_pow_pexp`; `op_window_sharp`). -/
noncomputable def tpWordTestsSharp (hS : S.OK) {c : ℝ} (hc : 0 < c) {j : ℕ} (hj : S.n ≤ 2 ^ j) :
    S.WordTestsSharp c :=
  S.tpTests hc j fun _ hk => S.op_window_sharp hS hk.le hj (amp_pos (S := S) hc _).le

/-! ### Proposals and the accepted pair -/

/-- The outcomes of one proposal at height `k + 1`: two random circuits (`W` first). -/
abbrev PS (k : ℕ) : Type :=
  RCSamp (S.qk k) 10 (Sec3.walkLen S.n) × RCSamp (S.qk k) 10 (Sec3.walkLen S.n)

/-- **The proposal law** at height `k + 1`: two independent words from the design walk of
the balancing lemma. -/
noncomputable def propLaw (k : ℕ) : FinLaw (S.PS k) := Sec3.pairLaw (S.qk k) (Sec3.walkLen S.n)

/-- The words of a proposal (the second circuit gives the `V`-word, the first the `W`-word). -/
noncomputable def propW (k : ℕ) (x : S.PS k) : S.BW k × S.BW k :=
  (⟨rcWord x.2, (Sec3.rcWord_length_le x.2).trans (Sec3.walkLen_le S.n)⟩,
    ⟨rcWord x.1, (Sec3.rcWord_length_le x.1).trans (Sec3.walkLen_le S.n)⟩)

/-- The probability that a proposal is accepted at the candidate `A'`. -/
noncomputable def pAcc {ρ c : ℝ} (wt : S.WordTestsAt ρ c) (σf : S.SigmaF) (k : ℕ)
    (A' : Mat S.shape (k + 1)) : ℝ :=
  (S.propLaw k).P {x | S.Accepts wt σf k A' (S.propW k x)}

/-- **The acceptance probability with the failure bound of the balancing lemma**: for `S.OK`,
`0 < c`, `K₁ r₀² c² ≤ β/10`, `n ≥ nBal (5/8)`, `k < L` and an operator radius `ρ ≥ 7/10`, at every
candidate of height `k + 1` within `2δ` of an admissible target, `pAcc ≥ 1 − 2·(2z³·8e^{−10n})` with
`z = 2^{q+2}` the order of the candidate (the first bound of `Sec3.two_sided_balancing_prob`,
through the completeness of the tests). -/
theorem pAcc_ge_exp (hS : S.OK) {c : ℝ} (hc : 0 < c) (ht0 : K₁ * S.rr 0 ^ 2 * c ^ 2 ≤ β / 10)
    (hn : Sec3.nBal (5 / 8) ≤ S.n) {ρ : ℝ} (wt : S.WordTestsAt ρ c) (σf : S.SigmaF) {k : ℕ}
    (hk : k < S.L) {A A' : Mat S.shape (k + 1)} (hA : (S.par c).Adm (k + 1) A)
    (hA' : ‖A' - A‖ ≤ 2 * S.del c (S.L - (k + 1))) (hρ : 7 / 10 ≤ ρ := by norm_num) :
    1 - 2 * (2 * ((2 : ℝ) ^ (S.qk k + 2)) ^ 3 * (8 * Real.exp (-(10 * S.n)))) ≤
      S.pAcc wt σf k A' := by
  have hcard := S.card_qk hS hk
  obtain ⟨r1, r2, r3⟩ := S.range_qk hS hk
  obtain ⟨h1, -⟩ := Sec3.two_sided_balancing_prob (5 / 8) (by norm_num) S.n hn (S.qk k)
    (S.shape.R k) (Ix S.shape k) (σf.σ k hcard) r1 r2 r3 A'
  have hsub : {x | ¬ S.Accepts wt σf k A' (S.propW k x)} ⊆
      {p | ¬ Sec3.Flat S.n (σf.σ k hcard) A' (rcWord p.2) (rcWord p.1)} := by
    intro x hx hflat
    exact hx (S.accepts_of_flat hS hc ht0 wt hk hA hA' hcard hflat hρ)
  have h3 : (S.propLaw k).P {x | ¬ S.Accepts wt σf k A' (S.propW k x)} ≤
      2 * (2 * ((2 : ℝ) ^ (S.qk k + 2)) ^ 3 * (8 * Real.exp (-(10 * S.n)))) :=
    (FinLaw.P_mono _ hsub).trans h1
  unfold pAcc
  rw [FinLaw.P_compl_eq] at h3
  linarith

/-- **A proposal is accepted with probability at least `1/2`** at every candidate within `2δ` of an
admissible target, under the premises of `pAcc_ge_exp` (the balancing lemma in probability form,
whose failure bound is at most `1/2`, and the completeness of the tests). -/
theorem half_le_pAcc (hS : S.OK) {c : ℝ} (hc : 0 < c) (ht0 : K₁ * S.rr 0 ^ 2 * c ^ 2 ≤ β / 10)
    (hn : Sec3.nBal (5 / 8) ≤ S.n) {ρ : ℝ} (wt : S.WordTestsAt ρ c) (σf : S.SigmaF) {k : ℕ}
    (hk : k < S.L) {A A' : Mat S.shape (k + 1)} (hA : (S.par c).Adm (k + 1) A)
    (hA' : ‖A' - A‖ ≤ 2 * S.del c (S.L - (k + 1))) (hρ : 7 / 10 ≤ ρ := by norm_num) :
    1 / 2 ≤ S.pAcc wt σf k A' := by
  have hcard := S.card_qk hS hk
  obtain ⟨r1, r2, r3⟩ := S.range_qk hS hk
  obtain ⟨-, h2⟩ := Sec3.two_sided_balancing_prob (5 / 8) (by norm_num) S.n hn (S.qk k)
    (S.shape.R k) (Ix S.shape k) (σf.σ k hcard) r1 r2 r3 A'
  have h1 := S.pAcc_ge_exp hS hc ht0 hn wt σf hk hA hA' hρ
  linarith

/-- **The acceptance probability** (the compiler of the description, "Basis words":
`p_v ≥ 1 − C_bal z_j³ d^{−9} > 1/2` for every reachable key, after the fixed padding threshold),
with `C_bal = Sec3.Cbal = 1/16`, `z_j = 2^{q+2}` the order of the candidate of height `k + 1`
(`card_qk`) and `d = 2^{n−1}` the padded dimension (`S.shape.dim S.L`). The premises are those of
`pAcc_ge_exp`: `S.OK`, `0 < c`, `K₁ r₀² c² ≤ β/10`, `n ≥ nBal (5/8)`, `k < L`, a radius `ρ ≥ 7/10`
and a candidate within `2δ` of an admissible target. -/
theorem pAcc_ge (hS : S.OK) {c : ℝ} (hc : 0 < c) (ht0 : K₁ * S.rr 0 ^ 2 * c ^ 2 ≤ β / 10)
    (hn : Sec3.nBal (5 / 8) ≤ S.n) {ρ : ℝ} (wt : S.WordTestsAt ρ c) (σf : S.SigmaF) {k : ℕ}
    (hk : k < S.L) {A A' : Mat S.shape (k + 1)} (hA : (S.par c).Adm (k + 1) A)
    (hA' : ‖A' - A‖ ≤ 2 * S.del c (S.L - (k + 1))) (hρ : 7 / 10 ≤ ρ := by norm_num) :
    1 - Sec3.Cbal * ((2 : ℝ) ^ (S.qk k + 2)) ^ 3 / ((2 : ℝ) ^ (S.n - 1)) ^ 9 ≤
      S.pAcc wt σf k A' ∧
    1 / 2 < 1 - Sec3.Cbal * ((2 : ℝ) ^ (S.qk k + 2)) ^ 3 / ((2 : ℝ) ^ (S.n - 1)) ^ 9 := by
  have hn2 := hS.n_ge
  refine ⟨?_, ?_⟩
  · have h1 := S.pAcc_ge_exp hS hc ht0 hn wt σf hk hA hA' hρ
    have h2 := Sec3.pair_num_d (n := S.n) (by omega) (z := (2 : ℝ) ^ (S.qk k + 2)) (by positivity)
    linarith
  · obtain ⟨-, r2, -⟩ := S.range_qk hS hk
    set d : ℝ := (2 : ℝ) ^ (S.n - 1) with hd
    have hd2 : 2 ≤ d := by
      rw [hd]
      calc (2 : ℝ) = 2 ^ 1 := (pow_one 2).symm
        _ ≤ 2 ^ (S.n - 1) := pow_le_pow_right₀ (by norm_num) (by omega)
    have hz0 : 0 ≤ (2 : ℝ) ^ (S.qk k + 2) := by positivity
    have hz : (2 : ℝ) ^ (S.qk k + 2) ≤ 2 * d := by
      have : (2 : ℝ) ^ S.n = 2 * d := by
        rw [hd, ← pow_succ']; congr 1; omega
      rw [← this]
      exact pow_le_pow_right₀ (by norm_num) r2
    have hz3 : ((2 : ℝ) ^ (S.qk k + 2)) ^ 3 ≤ 8 * d ^ 3 := by
      calc ((2 : ℝ) ^ (S.qk k + 2)) ^ 3 ≤ (2 * d) ^ 3 := pow_le_pow_left₀ hz0 hz 3
        _ = 8 * d ^ 3 := by ring
    have hd6 : 64 ≤ d ^ 6 := by
      calc (64 : ℝ) = 2 ^ 6 := by norm_num
        _ ≤ d ^ 6 := pow_le_pow_left₀ (by norm_num) hd2 6
    have hd9 : 0 < d ^ 9 := by positivity
    have key : Sec3.Cbal * ((2 : ℝ) ^ (S.qk k + 2)) ^ 3 / d ^ 9 ≤ 1 / 128 := by
      rw [div_le_iff₀ hd9, Sec3.Cbal]
      have : d ^ 9 = d ^ 3 * d ^ 6 := by ring
      rw [this]
      have hd3 : 0 ≤ d ^ 3 := by positivity
      nlinarith [mul_le_mul_of_nonneg_left hd6 hd3]
    linarith

/-- **The law of the accepted pair** at the key `(k, A')`: the proposal law conditioned on
acceptance. -/
noncomputable def accLaw {ρ c : ℝ} (wt : S.WordTestsAt ρ c) (σf : S.SigmaF) (k : ℕ)
    (A' : Mat S.shape (k + 1)) : FinLaw (S.PS k) :=
  @FinLaw.condLaw _ _ (S.propLaw k) (fun x => S.Accepts wt σf k A' (S.propW k x))
    (Classical.decPred _)

/-- Every pair of positive weight under the accepted-pair law is accepted. -/
lemma accLaw_accepts {ρ c : ℝ} (wt : S.WordTestsAt ρ c) (σf : S.SigmaF) {k : ℕ}
    {A' : Mat S.shape (k + 1)} (h : 0 < S.pAcc wt σf k A') {x : S.PS k}
    (hx : (S.accLaw wt σf k A').w x ≠ 0) : S.Accepts wt σf k A' (S.propW k x) :=
  @FinLaw.condLaw_acc _ _ (S.propLaw k) (fun x => S.Accepts wt σf k A' (S.propW k x))
    (Classical.decPred _) h x hx

/-- **The first passing proposal at a key** (the compiler of the description, "Basis words"). At
every candidate within `2δ` of an admissible target, for `n ≥ nBal (5/8)` and an operator radius
`ρ ≥ 7/10`:
* a proposal is accepted with probability `p ≥ 1/2`;
* among `m` independent proposals, the first accepted one is the `j`-th and equals `x` with
  probability `((1 − p)^j p) · accLaw(x)`: the accepted pair has the law `accLaw`, independently
  of the number of rejected proposals;
* the expected number of proposals is at most `2`, and all `m` are rejected with probability
  `(1 − p)^m ≤ 2^{−m}`;
* every pair of positive weight under `accLaw` is accepted, hence admissible.
The exact forms (the bound of `pAcc_ge`, the capped and limiting means) are
`proposals_key_exact`. -/
theorem proposals_key (hS : S.OK) {c : ℝ} (hc : 0 < c)
    (ht0 : K₁ * S.rr 0 ^ 2 * c ^ 2 ≤ β / 10) (hn : Sec3.nBal (5 / 8) ≤ S.n) {ρ : ℝ}
    (wt : S.WordTestsAt ρ c) (σf : S.SigmaF) {k : ℕ} (hk : k < S.L) {A A' : Mat S.shape (k + 1)}
    (hA : (S.par c).Adm (k + 1) A) (hA' : ‖A' - A‖ ≤ 2 * S.del c (S.L - (k + 1)))
    (hρ : 7 / 10 ≤ ρ := by norm_num) :
    1 / 2 ≤ S.pAcc wt σf k A' ∧
    (∀ (m j : ℕ) (x : S.PS k), j < m →
      (attLaw (S.propLaw k) m).P {y | @firstAcc _ (fun x => S.Accepts wt σf k A' (S.propW k x))
        (Classical.decPred _) m y = some (j, x)} =
      ((1 - S.pAcc wt σf k A') ^ j * S.pAcc wt σf k A') * (S.accLaw wt σf k A').w x) ∧
    (∀ m : ℕ, (attLaw (S.propLaw k) m).E (@retryCost _ (fun _ => 1)
      (fun x => S.Accepts wt σf k A' (S.propW k x)) (Classical.decPred _) m) ≤ 2) ∧
    (∀ m : ℕ, (attLaw (S.propLaw k) m).P {y | @firstAcc _
      (fun x => S.Accepts wt σf k A' (S.propW k x)) (Classical.decPred _) m y = none} ≤
        (1 / 2) ^ m) ∧
    (∀ x, (S.accLaw wt σf k A').w x ≠ 0 → S.PairOK σf c k A' (S.propW k x)) := by
  have hp := S.half_le_pAcc hS hc ht0 hn wt σf hk hA hA' hρ
  have hp0 : 0 < S.pAcc wt σf k A' := by linarith
  have hq : (S.propLaw k).P {x | ¬ S.Accepts wt σf k A' (S.propW k x)} =
      1 - S.pAcc wt σf k A' := FinLaw.P_compl_eq _ _
  refine ⟨hp, fun m j x hj => ?_, fun m => ?_, fun m => ?_, fun x hx => ?_⟩
  · have := @P_firstAcc_cond _ _ (S.propLaw k) (fun x => S.Accepts wt σf k A' (S.propW k x))
      (Classical.decPred _) hp0 m j hj x
    rw [this, hq]
    rfl
  · refine (@E_attempts_le _ _ (S.propLaw k) (fun x => S.Accepts wt σf k A' (S.propW k x))
      (Classical.decPred _) hp0 m).trans ?_
    show 1 / S.pAcc wt σf k A' ≤ 2
    rw [div_le_iff₀ hp0]
    linarith
  · rw [@P_firstAcc_none _ _ (S.propLaw k) (fun x => S.Accepts wt σf k A' (S.propW k x))
      (Classical.decPred _) m, hq]
    have hp1 : S.pAcc wt σf k A' ≤ 1 := FinLaw.P_le_one _ _
    exact pow_le_pow_left₀ (by linarith) (by linarith) m
  · exact S.pairOK_of_accepts wt hk (S.accLaw_accepts wt σf hp0 hx)

/-- **The first passing proposal at a key, exactly** (the compiler of the description, "Basis
words"). Under the premises of `proposals_key`, at every candidate of height `k + 1` within `2δ` of
an admissible target:
* a proposal is accepted with probability `p ≥ 1 − C_bal z³ d^{−9} > 1/2` (`pAcc_ge`), with
  `C_bal = Sec3.Cbal = 1/16`, `z = 2^{q+2}` the order of the candidate and `d = 2^{n−1}`;
* among `m` independent proposals, for `j < m`, the first accepted one is the `(j+1)`-th and
  equals `x` with probability `((1 − p)^j p) · accLaw(x)`: conditional on a pass among them
  (`m ≥ 1`), the accepted pair has the law `accLaw`, independently of the number of rejected
  proposals;
* for every cap `m`, the expected number of proposals among at most `m`, stopped earlier at the
  first accepted one, is `(1 − (1 − p)^m)/p`, at most `2`, with limit `1/p < 2` as `m → ∞`, and
  all `m` are rejected with probability at most `2^{−m}` (the mean `1/p` of the unbounded draw
  number itself is `proposals_key_mean`);
* every pair of positive weight under `accLaw` is accepted, hence admissible. -/
theorem proposals_key_exact (hS : S.OK) {c : ℝ} (hc : 0 < c)
    (ht0 : K₁ * S.rr 0 ^ 2 * c ^ 2 ≤ β / 10) (hn : Sec3.nBal (5 / 8) ≤ S.n) {ρ : ℝ}
    (wt : S.WordTestsAt ρ c) (σf : S.SigmaF) {k : ℕ} (hk : k < S.L) {A A' : Mat S.shape (k + 1)}
    (hA : (S.par c).Adm (k + 1) A) (hA' : ‖A' - A‖ ≤ 2 * S.del c (S.L - (k + 1)))
    (hρ : 7 / 10 ≤ ρ := by norm_num) :
    1 - Sec3.Cbal * ((2 : ℝ) ^ (S.qk k + 2)) ^ 3 / ((2 : ℝ) ^ (S.n - 1)) ^ 9 ≤
      S.pAcc wt σf k A' ∧
    1 / 2 < 1 - Sec3.Cbal * ((2 : ℝ) ^ (S.qk k + 2)) ^ 3 / ((2 : ℝ) ^ (S.n - 1)) ^ 9 ∧
    (∀ (m j : ℕ) (x : S.PS k), j < m →
      (attLaw (S.propLaw k) m).P {y | @firstAcc _ (fun x => S.Accepts wt σf k A' (S.propW k x))
        (Classical.decPred _) m y = some (j, x)} =
      ((1 - S.pAcc wt σf k A') ^ j * S.pAcc wt σf k A') * (S.accLaw wt σf k A').w x) ∧
    (∀ m : ℕ, (attLaw (S.propLaw k) m).E (@retryCost _ (fun _ => 1)
      (fun x => S.Accepts wt σf k A' (S.propW k x)) (Classical.decPred _) m) =
        (1 - (1 - S.pAcc wt σf k A') ^ m) / S.pAcc wt σf k A') ∧
    Tendsto (fun m : ℕ => (attLaw (S.propLaw k) m).E (@retryCost _ (fun _ => 1)
      (fun x => S.Accepts wt σf k A' (S.propW k x)) (Classical.decPred _) m)) atTop
        (nhds (1 / S.pAcc wt σf k A')) ∧
    1 / S.pAcc wt σf k A' < 2 ∧
    (∀ m : ℕ, (attLaw (S.propLaw k) m).E (@retryCost _ (fun _ => 1)
      (fun x => S.Accepts wt σf k A' (S.propW k x)) (Classical.decPred _) m) ≤ 2) ∧
    (∀ m : ℕ, (attLaw (S.propLaw k) m).P {y | @firstAcc _
      (fun x => S.Accepts wt σf k A' (S.propW k x)) (Classical.decPred _) m y = none} ≤
        (1 / 2) ^ m) ∧
    (∀ x, (S.accLaw wt σf k A').w x ≠ 0 → S.PairOK σf c k A' (S.propW k x)) := by
  have hb := S.pAcc_ge hS hc ht0 hn wt σf hk hA hA' hρ
  have hp : 1 / 2 < S.pAcc wt σf k A' := hb.2.trans_le hb.1
  have hp0 : 0 < S.pAcc wt σf k A' := by linarith
  obtain ⟨-, hlaw, hE, hnone, hok⟩ := S.proposals_key hS hc ht0 hn wt σf hk hA hA' hρ
  refine ⟨hb.1, hb.2, hlaw, fun m => ?_, ?_, ?_, hE, hnone, hok⟩
  · exact @E_attempts_eq _ _ (S.propLaw k) (fun x => S.Accepts wt σf k A' (S.propW k x))
      (Classical.decPred _) hp0 m
  · exact @tendsto_E_attempts _ _ (S.propLaw k) (fun x => S.Accepts wt σf k A' (S.propW k x))
      (Classical.decPred _) hp0
  · rw [div_lt_iff₀ hp0]
    linarith

/-- **The mean number of draws at a key** (the compiler of the description, "Basis words": the mean
number of draws is `1/p_v < 2`). Under the premises of `proposals_key`, let `D` be the draw number
of the first passing proposal at the key `(k, A')` and `p = pAcc`:
* `P(D = j + 1) = (1 − p)^j p`, the sum over the pairs of the first-passing law of
  `proposals_key`, the same among every number `m > j` of proposals;
* the mean of `D` is `1/p`: `∑_{j ≥ 0} (j + 1) · P(D = j + 1) = 1/p` (`hasSum_draws`), with
  `P(D = j + 1)` taken among `j + 1` proposals, on which the event `D = j + 1` depends;
* `1/p < 2`. -/
theorem proposals_key_mean (hS : S.OK) {c : ℝ} (hc : 0 < c)
    (ht0 : K₁ * S.rr 0 ^ 2 * c ^ 2 ≤ β / 10) (hn : Sec3.nBal (5 / 8) ≤ S.n) {ρ : ℝ}
    (wt : S.WordTestsAt ρ c) (σf : S.SigmaF) {k : ℕ} (hk : k < S.L) {A A' : Mat S.shape (k + 1)}
    (hA : (S.par c).Adm (k + 1) A) (hA' : ‖A' - A‖ ≤ 2 * S.del c (S.L - (k + 1)))
    (hρ : 7 / 10 ≤ ρ := by norm_num) :
    (∀ m j : ℕ, j < m →
      ∑ x : S.PS k, (attLaw (S.propLaw k) m).P {y | @firstAcc _
        (fun x => S.Accepts wt σf k A' (S.propW k x)) (Classical.decPred _) m y = some (j, x)} =
        (1 - S.pAcc wt σf k A') ^ j * S.pAcc wt σf k A') ∧
    HasSum (fun j : ℕ => ((j : ℝ) + 1) *
      ∑ x : S.PS k, (attLaw (S.propLaw k) (j + 1)).P {y | @firstAcc _
        (fun x => S.Accepts wt σf k A' (S.propW k x)) (Classical.decPred _) (j + 1) y =
          some (j, x)})
      (1 / S.pAcc wt σf k A') ∧
    1 / S.pAcc wt σf k A' < 2 := by
  have hb := S.pAcc_ge hS hc ht0 hn wt σf hk hA hA' hρ
  have hp : 1 / 2 < S.pAcc wt σf k A' := hb.2.trans_le hb.1
  have hp0 : 0 < S.pAcc wt σf k A' := by linarith
  refine ⟨fun m j hj => ?_, ?_, ?_⟩
  · have hlaw := (S.proposals_key_exact hS hc ht0 hn wt σf hk hA hA' hρ).2.2.1
    rw [Finset.sum_congr rfl fun x _ => hlaw m j x hj, ← Finset.mul_sum,
      (S.accLaw wt σf k A').sum_one, mul_one]
  · exact @hasSum_draws _ _ (S.propLaw k) (fun x => S.Accepts wt σf k A' (S.propW k x))
      (Classical.decPred _) hp0
  · rw [div_lt_iff₀ hp0]
    linarith

/-! ### Tables of accepted pairs -/

section Tables

open Classical

/-- A **key**: a height and a candidate. -/
abbrev Key : Type := Σ k : ℕ, Mat S.shape (k + 1)

/-- A table of proposals for the keys of a finite set `K`. -/
abbrev Tab (K : Finset S.Key) : Type := ∀ v : K, S.PS v.1.1

/-- **The table law**: independent accepted pairs at the keys of `K`. -/
noncomputable def tabLaw {c : ℝ} (wt : S.WordTests c) (σf : S.SigmaF) (K : Finset S.Key) :
    FinLaw (S.Tab K) :=
  FinLaw.pi (fun v : K => S.accLaw wt σf v.1.1 v.1.2)

/-- **The word choice of a table**: the table's pair at the keys of `K` (if accepted), the
canonical words elsewhere. -/
noncomputable def tabWC {c : ℝ} (wt : S.WordTests c) (σf : S.SigmaF) (K : Finset S.Key)
    (T : S.Tab K) : S.WC := fun k A' =>
  if h : (⟨k, A'⟩ : S.Key) ∈ K then
    (if S.Accepts wt σf k A' (S.propW k (T ⟨⟨k, A'⟩, h⟩)) then S.propW k (T ⟨⟨k, A'⟩, h⟩)
      else S.wc0 σf k A')
  else S.wc0 σf k A'

/-- **Every table gives an admissible word choice**: accepted entries by the soundness of the
tests, the canonical words by the balancing lemma. -/
lemma wordsOK_tab {c : ℝ} (wt : S.WordTests c) (σf : S.SigmaF) (K : Finset S.Key) (T : S.Tab K)
    (h0 : S.WordsOK σf (S.wc0 σf) c) : S.WordsOK σf (S.tabWC wt σf K T) c := by
  intro k hk A hA A' hA'
  show S.PairOK σf c k A' (if h : (⟨k, A'⟩ : S.Key) ∈ K then
    (if S.Accepts wt σf k A' (S.propW k (T ⟨⟨k, A'⟩, h⟩)) then S.propW k (T ⟨⟨k, A'⟩, h⟩)
      else S.wc0 σf k A') else S.wc0 σf k A')
  split_ifs with h1 h2
  · exact S.pairOK_of_accepts wt hk h2
  · exact h0 k hk A hA A' hA'
  · exact h0 k hk A hA A' hA'

/-- **On the support of the table law, the word choice uses the table's entries** at every key of
positive acceptance probability (in particular at every candidate within `2δ` of an admissible
target, `half_le_pAcc`). -/
lemma tabWC_eq {c : ℝ} (wt : S.WordTests c) (σf : S.SigmaF) {K : Finset S.Key} {T : S.Tab K}
    (hT : (S.tabLaw wt σf K).w T ≠ 0) {k : ℕ} {A' : Mat S.shape (k + 1)}
    (hv : (⟨k, A'⟩ : S.Key) ∈ K) (hp : 0 < S.pAcc wt σf k A') :
    S.tabWC wt σf K T k A' = S.propW k (T ⟨⟨k, A'⟩, hv⟩) := by
  have hw : (S.accLaw wt σf k A').w (T ⟨⟨k, A'⟩, hv⟩) ≠ 0 := by
    have h1 : ∏ v : K, (S.accLaw wt σf v.1.1 v.1.2).w (T v) ≠ 0 := hT
    exact Finset.prod_ne_zero_iff.1 h1 ⟨⟨k, A'⟩, hv⟩ (Finset.mem_univ _)
  have hacc := S.accLaw_accepts wt σf hp hw
  show (if h : (⟨k, A'⟩ : S.Key) ∈ K then
    (if S.Accepts wt σf k A' (S.propW k (T ⟨⟨k, A'⟩, h⟩)) then S.propW k (T ⟨⟨k, A'⟩, h⟩)
      else S.wc0 σf k A') else S.wc0 σf k A') = _
  rw [dif_pos hv, if_pos hacc]

/-- **One root attempt with sampled words**: the table first, independently of the pilot and
rounding coins, then the program sample of the sampler with the words of the table. -/
noncomputable def rootLaw {c : ℝ} (wt : S.WordTests c) (σf : S.SigmaF) (K : Finset S.Key)
    (A : Mat S.shape S.L) : FinLaw (S.Tab K × Samp S.shape S.L) :=
  (S.tabLaw wt σf K).bind (fun T => law (S.dataW σf (S.tabWC wt σf K T) c) S.L A)

/-- **The root analysis with sampled words, for one schedule.** If the hypotheses of the fixed-error
proposition hold for the words of every table, then for every contraction `X` and every root test
`accM` with the gap `[7c/40, c/4]`, one root attempt (`rootLaw`) is rejected with probability at
most `e^{−n²}`, and independent attempts stopped at the first accepted one cost at most `2 · ecost`
in expectation, while `m` attempts are all rejected with probability at most `2^{−m}`. -/
theorem rootLaw_test {c : ℝ} (wt : S.WordTests c) (σf : S.SigmaF) (K : Finset S.Key)
    (hP : ∀ T : S.Tab K, Hyp (S.dataW σf (S.tabWC wt σf K T) c) (S.par c))
    (X : Mat S.shape S.L) (hX : ‖X‖ ≤ 1) (accM : Mat S.shape S.L → Prop) [DecidablePred accM]
    (hT : GapTest (7 * c / 40) (c / 4) accM) :
    (S.rootLaw wt σf K (((c : ℝ) : ℂ) • X)).P
        {x | ¬ accM (blk (S.dataW σf (S.tabWC wt σf K x.1) c) S.L (((c : ℝ) : ℂ) • X) x.2 -
          ((c : ℝ) : ℂ) • X)} ≤ Real.exp (-(S.n : ℝ) ^ 2) ∧
    ∀ cw : ℕ → ℝ, (∀ h, 0 ≤ cw h) → ∀ m : ℕ,
      (attLaw (S.rootLaw wt σf K (((c : ℝ) : ℂ) • X)) m).E
        (retryCost (fun x => cost cw S.L x.2) (fun x =>
          accM (blk (S.dataW σf (S.tabWC wt σf K x.1) c) S.L (((c : ℝ) : ℂ) • X) x.2 -
            ((c : ℝ) : ℂ) • X)) m) ≤ 2 * ecost S.shape cw S.L ∧
      (attLaw (S.rootLaw wt σf K (((c : ℝ) : ℂ) • X)) m).P
        {x | allFail (fun x =>
          accM (blk (S.dataW σf (S.tabWC wt σf K x.1) c) S.L (((c : ℝ) : ℂ) • X) x.2 -
            ((c : ℝ) : ℂ) • X)) m x} ≤ (1 / 2) ^ m := by
  have hrej : (S.rootLaw wt σf K (((c : ℝ) : ℂ) • X)).P
      {x | ¬ accM (blk (S.dataW σf (S.tabWC wt σf K x.1) c) S.L (((c : ℝ) : ℂ) • X) x.2 -
        ((c : ℝ) : ℂ) • X)} ≤ Real.exp (-(S.n : ℝ) ^ 2) := by
    refine FinLaw.P_bind_le _ _ _ fun T _ => ?_
    refine (FinLaw.P_mono _ ?_).trans (root_fail_strong (hP T) X hX)
    intro ω hω
    show 7 * c / 40 < ‖blk (S.dataW σf (S.tabWC wt σf K T) c) S.L (((c : ℝ) : ℂ) • X) ω -
      ((c : ℝ) : ℂ) • X‖
    by_contra h
    exact hω (hT.complete _ (not_lt.1 h))
  refine ⟨hrej, fun cw hcw m => ?_⟩
  have hn2 : (2 : ℝ) ≤ S.n := by exact_mod_cast (hP (fun _ => default)).n_ge
  have hhalf : Real.exp (-(S.n : ℝ) ^ 2) ≤ 1 / 2 := by
    have h1 : Real.exp (-(S.n : ℝ) ^ 2) ≤ Real.exp (-1) := Real.exp_le_exp.2 (by nlinarith)
    have h2 : Real.exp (-1) ≤ 1 / 2 := by
      have := Real.exp_one_gt_d9
      rw [Real.exp_neg, inv_le_comm₀ (Real.exp_pos 1) (by norm_num)]
      linarith
    exact h1.trans h2
  have hacc := hrej.trans hhalf
  have hEc : (S.rootLaw wt σf K (((c : ℝ) : ℂ) • X)).E (fun x => cost cw S.L x.2) ≤
      ecost S.shape cw S.L := by
    unfold Sched.rootLaw
    rw [FinLaw.E_bind]
    refine (FinLaw.E_mono _ fun T _ => E_cost_le _ cw S.L _).trans (le_of_eq ?_)
    exact FinLaw.E_const _ _
  refine ⟨(retry_cost_le _ _ (fun x => cost_nonneg hcw S.L x.2) _ hacc m).trans ?_,
    retry_fail _ _ hacc m⟩
  linarith

end Tables

end Sched

/-! ### The schedule with sampled words -/

open Classical in
/-- **The compiled block with sampled basis words** (the compiler of the description, "Basis words"
and "The root test and retries"). For all large `n`, every finite set `K` of keys, every choice of
word tests `wt` and of public data `σf`, every contraction `X` and every root test `accM` with the
gap `[7c/40, c/4]`, for one root attempt with sampled words (`rootLaw`: a table of accepted pairs,
then the program sample with its words):

* **soundness**: every accepted attempt has `‖C − cX‖ ≤ c/4`, for every table and sample;
* **completeness**: every attempt with `‖C − cX‖ ≤ 7c/40` is accepted;
* an attempt is rejected with probability at most `e^{−n²}`;
* independent attempts stopped at the first accepted one cost at most `8n ∑_h (d/z_h)² cw_h` in
  expectation (proposals of words are counted separately, `proposals_key`), and `m` attempts are
  all rejected with probability at most `2^{−m}`. -/
theorem root_words {e₀ k : ℕ} (he : 179 ≤ e₀) (hk : 12 ≤ k)
    (hck : 600 * ((e₀ : ℝ) + 41) * cAmp k ≤ 1) :
    ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ (σf : (sched e₀ n).SigmaF) (wt : (sched e₀ n).WordTests (cAmp k))
      (K : Finset (sched e₀ n).Key) (X : Mat (sched e₀ n).shape (sched e₀ n).L), ‖X‖ ≤ 1 →
      ∀ (accM : Mat (sched e₀ n).shape (sched e₀ n).L → Prop) [DecidablePred accM],
      GapTest (7 * cAmp k / 40) (cAmp k / 4) accM →
      (∀ T ω, accM (blk ((sched e₀ n).dataW σf ((sched e₀ n).tabWC wt σf K T) (cAmp k))
          (sched e₀ n).L (((cAmp k : ℝ) : ℂ) • X) ω - ((cAmp k : ℝ) : ℂ) • X) →
        ‖blk ((sched e₀ n).dataW σf ((sched e₀ n).tabWC wt σf K T) (cAmp k))
          (sched e₀ n).L (((cAmp k : ℝ) : ℂ) • X) ω - ((cAmp k : ℝ) : ℂ) • X‖ ≤ cAmp k / 4) ∧
      (∀ T ω, ‖blk ((sched e₀ n).dataW σf ((sched e₀ n).tabWC wt σf K T) (cAmp k))
          (sched e₀ n).L (((cAmp k : ℝ) : ℂ) • X) ω - ((cAmp k : ℝ) : ℂ) • X‖ ≤ 7 * cAmp k / 40 →
        accM (blk ((sched e₀ n).dataW σf ((sched e₀ n).tabWC wt σf K T) (cAmp k))
          (sched e₀ n).L (((cAmp k : ℝ) : ℂ) • X) ω - ((cAmp k : ℝ) : ℂ) • X)) ∧
      ((sched e₀ n).rootLaw wt σf K (((cAmp k : ℝ) : ℂ) • X)).P
          {x | ¬ accM (blk ((sched e₀ n).dataW σf ((sched e₀ n).tabWC wt σf K x.1) (cAmp k))
            (sched e₀ n).L (((cAmp k : ℝ) : ℂ) • X) x.2 - ((cAmp k : ℝ) : ℂ) • X)} ≤
        Real.exp (-(n : ℝ) ^ 2) ∧
      ∀ cw : ℕ → ℝ, (∀ h, 0 ≤ cw h) → ∀ m : ℕ,
        (attLaw ((sched e₀ n).rootLaw wt σf K (((cAmp k : ℝ) : ℂ) • X)) m).E
          (retryCost (fun x => cost cw (sched e₀ n).L x.2) (fun x =>
            accM (blk ((sched e₀ n).dataW σf ((sched e₀ n).tabWC wt σf K x.1) (cAmp k))
              (sched e₀ n).L (((cAmp k : ℝ) : ℂ) • X) x.2 - ((cAmp k : ℝ) : ℂ) • X)) m) ≤
          8 * n * ∑ h ∈ range ((sched e₀ n).L + 1),
            (mult (sched e₀ n).shape (sched e₀ n).L h : ℝ) ^ 2 * cw h ∧
        (attLaw ((sched e₀ n).rootLaw wt σf K (((cAmp k : ℝ) : ℂ) • X)) m).P
          {x | allFail (fun x =>
            accM (blk ((sched e₀ n).dataW σf ((sched e₀ n).tabWC wt σf K x.1) (cAmp k))
              (sched e₀ n).L (((cAmp k : ℝ) : ℂ) • X) x.2 - ((cAmp k : ℝ) : ℂ) • X)) m x} ≤
          (1 / 2) ^ m := by
  obtain ⟨n₀, hn₀⟩ := eventually_atTop.1
    ((hypW_eventually he hk hck).and (sched_OK e₀ he))
  refine ⟨n₀, fun n hn σf wt K X hX accM _ hT => ?_⟩
  obtain ⟨⟨h0, hW⟩, -, hF⟩ := hn₀ n hn
  have hP : ∀ T : (sched e₀ n).Tab K, Hyp ((sched e₀ n).dataW σf
      ((sched e₀ n).tabWC wt σf K T) (cAmp k)) ((sched e₀ n).par (cAmp k)) := fun T =>
    hW σf _ ((sched e₀ n).wordsOK_tab wt σf K T (h0 σf))
  obtain ⟨hrej, hret⟩ := (sched e₀ n).rootLaw_test wt σf K hP X hX accM hT
  refine ⟨fun T ω h => hT.sound _ h, fun T ω h => hT.complete _ h, hrej, fun cw hcw m => ?_⟩
  obtain ⟨h1, h2⟩ := hret cw hcw m
  refine ⟨h1.trans ?_, h2⟩
  have hsum : 0 ≤ ∑ h ∈ range ((sched e₀ n).L + 1),
      (mult (sched e₀ n).shape (sched e₀ n).L h : ℝ) ^ 2 * cw h :=
    sum_nonneg fun h _ => mul_nonneg (sq_nonneg _) (hcw h)
  have hE : ecost (sched e₀ n).shape cw (sched e₀ n).L ≤
      4 * n * ∑ h ∈ range ((sched e₀ n).L + 1),
        (mult (sched e₀ n).shape (sched e₀ n).L h : ℝ) ^ 2 * cw h :=
    (ecost_le hcw _).trans (mul_le_mul_of_nonneg_right (trialProd_sched_le hF) hsum)
  linarith

end Graded.Sec4
