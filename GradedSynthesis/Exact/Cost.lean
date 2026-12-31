import GradedSynthesis.Exact.Sched
import GradedSynthesis.Exact.Round
import GradedSynthesis.Sec4.Words

/-!
# Bit costs of the compiler ("Bit lengths", "One trial", "Numbers of trials")

**The cost model.** A ring element is represented by four integer coordinates and an exponent
(`RQ`). One ring operation (sum, difference, product, conjugation, dyadic scaling, or the sign
test of a real element) on representations whose exponents and coordinate widths are at most `W`
costs at most `cOp W = 16 (2W + 1)² + 64 (W + 1)` bit operations: aligning the exponents shifts
coordinates by at most `W` bits; a product takes sixteen schoolbook products of coordinates of
width at most `2W` and twelve additions; the sign test takes two squares and comparisons. A
product of two `a × a` matrices takes `mmOps a = 2a³` ring operations and an entrywise operation
`ewOps a = a²`. The sizes are those of `Exact/Sched.lean`: by the uniqueness of representations
at a fixed exponent (`RQ.eq_of_val_eq`) a computation that keeps the public exponents produces
exactly representations of those widths.

**One trial** at height `k + 1` (`trialOps`, `trialW`, `trialBits`): the two basis words, the
candidate and the child targets, `B̂`, the `3s` products of `𝓕(B̂)` (order `2z`), the actual block,
the remainder, the trace-power clipping test and the correction; every operand has exponent and
width at most `trialW k` (targets of the root sizes `eR, wR`). **One word proposal**
(`propBits`): the words, the child targets and the two tests on every child. **One leaf**
(`leafDetBits`, `leafDigitBits`): locating `⌊x 2^m⌋` for the `2b²` coordinates, and the lazily
drawn digits, whose expected cost is bounded by `lazy_cost` and `sum_sq_div_two_pow`.

**Results.**
* `trialBits_le`, `propBits_le`, `bitProfile_le`: every entry of the bit profile is at most
  `BitsMax`, a polynomial in `Z = 2^n = 2d` and the root sizes;
* `lazy_cost`, `leaf_digits_cost`: the expected cost of the lazily drawn digits of one coordinate;
* **`expected_bits`**: for the compiler with sampled basis words (`Sec4.root_words`), independent
  root attempts stopped at the first accepted one cost at most `8n (n + 1) 4^n BitsMax` bit
  operations in expectation for the trials of the program sampler, with the expected word
  proposals (two per trial) and digits included in the profile.

**Scope.** The description of the compiler justifies the arithmetic charges and combines conditional
expected proposal and digit costs with the trial counts. The statements here use the resulting
profile. The equality in law of on-demand words and a table drawn in advance is proved in
`Sec4/LazyRoot.lean` (`Sec4.Sched.lz_eq_root`). The stage bound including query charges is in
`Compile/LazyOneRun.lean` (`Compile.las_vegas_lazy`).

This module belongs to the construction with a cubic amplification step, described in
docs/CUBIC_CONSTRUCTION.md.
-/

open Finset Filter
open scoped Matrix.Norms.L2Operator

set_option linter.unusedSectionVars false

namespace Graded.Exact

open Sec4 Sec4.Sched Sec5

/-! ### The cost model -/

/-- **One ring operation** on representations whose exponents and widths are at most `W`, in bit
operations (alignment, sixteen schoolbook coordinate products, twelve additions; or the sign
test). -/
def cOp (W : ℕ) : ℕ := 16 * (2 * W + 1) ^ 2 + 64 * (W + 1)

/-- Ring operations of a product of two `a × a` matrices. -/
def mmOps (a : ℕ) : ℕ := 2 * a ^ 3

/-- Ring operations of an entrywise operation on an `a × a` matrix. -/
def ewOps (a : ℕ) : ℕ := a ^ 2

lemma cOp_le (W : ℕ) : cOp W ≤ 128 * (W + 1) ^ 2 := by
  unfold cOp; nlinarith

lemma cOp_mono {W W' : ℕ} (h : W ≤ W') : cOp W ≤ cOp W' := by
  unfold cOp
  have : (2 * W + 1) ^ 2 ≤ (2 * W' + 1) ^ 2 := Nat.pow_le_pow_left (by omega) 2
  omega

variable (S : Sched)

/-- The order of the blocks at height `k`. -/
def zdim (k : ℕ) : ℕ := Fintype.card (Ix S.shape k)

/-! ### One trial -/

/-- **The ring operations of one trial** at height `k + 1`: the two words (`2ℓ` products), the
candidate and the child targets (two products, two entrywise operations), `B̂` (one), `𝓕(B̂)`
(`3s` products and `4s + 1` entrywise operations of order `2z`), the actual block (two products),
the remainder (two products, one entrywise operation), the clipping test (`1 + pexp` products,
the trace and the comparison) and the correction. -/
noncomputable def trialOps (k : ℕ) : ℕ :=
  (2 * nbW S.n + 7 + S.pexp) * mmOps (zdim S (k + 1)) +
    3 * 2 ^ S.hc k * mmOps (2 * zdim S (k + 1)) +
    (4 * 2 ^ S.hc k + 6) * ewOps (2 * zdim S (k + 1)) + 4

/-- **The largest exponent and width of an operand** of a trial at height `k + 1`, for targets of
the root sizes `eR, wR`: the targets and the candidate, the words, `B̂` and `𝓕`, the block, the
remainder, and the matrices of the trace-power test (`2^{pexp+1}` times the remainder's). -/
noncomputable def trialW (c : ℝ) (eR wR k : ℕ) : ℕ :=
  TE S c eR k + TW S c eR wR k + TE S c eR (k + 1) + TW S c eR wR (k + 1) + Wb S c (k + 1) +
    Wr S c k + Er S c k + Wv S k + Ev S k + 2 ^ (S.pexp + 1) * (Wr S c k + Er S c k + S.n + 4)

/-- **The bit operations of one trial** at height `k + 1`. -/
noncomputable def trialBits (c : ℝ) (eR wR k : ℕ) : ℕ := trialOps S k * cOp (trialW S c eR wR k)

/-! ### One word proposal -/

/-- **The ring operations of one word proposal** at height `k + 1`: the two words, the child
targets, and on each of the `D²` children of order `z/D` the trace-power test (`1 + pexp`
products), the Frobenius test (one product) and two comparisons; since `D² (z/D)³ ≤ z³` these are
at most `(pexp + 2)` products of order `z` and two entrywise operations. -/
noncomputable def propOps (k : ℕ) : ℕ :=
  (2 * nbW S.n + 2 * S.pexp + 8) * mmOps (zdim S (k + 1)) + 5 * ewOps (zdim S (k + 1))

/-- The largest exponent and width of an operand of a proposal at height `k + 1`. -/
noncomputable def propW (c : ℝ) (eR wR k : ℕ) : ℕ :=
  TE S c eR k + TW S c eR wR k + TE S c eR (k + 1) + TW S c eR wR (k + 1) + Wv S k + Ev S k +
    2 ^ (S.pexp + 1) * (TW S c eR wR k + TE S c eR k + S.n + 4)

/-- **The bit operations of one word proposal** at height `k + 1`. -/
noncomputable def propBits (c : ℝ) (eR wR k : ℕ) : ℕ := propOps S k * cOp (propW S c eR wR k)

/-! ### One leaf -/

/-- The largest exponent and width of an operand of a leaf rounding: a coordinate of the leaf
target, scaled by `2^m`, and the integers it is compared with. -/
noncomputable def leafW (c : ℝ) (eR wR : ℕ) : ℕ := TE S c eR 0 + TW S c eR wR 0 + S.gexp c + 4

/-- **The deterministic part of a leaf**: locating `⌊x 2^m⌋` by bisection (`m + 4` comparisons) for
each of the `2b²` coordinates. -/
noncomputable def leafDetBits (c : ℝ) (eR wR : ℕ) : ℕ :=
  2 * S.shape.b ^ 2 * (S.gexp c + 4) * cOp (leafW S c eR wR)

/-- **The expected cost of the digits of a leaf**: two comparisons per digit, at width growing by
one per digit; bounded by `lazy_cost` and `sum_sq_div_two_pow` (`leaf_digits_cost`). -/
noncomputable def leafDigitBits (c : ℝ) (eR wR : ℕ) : ℕ :=
  2 * S.shape.b ^ 2 *
    (256 * (2 * (leafW S c eR wR + 1) ^ 2 + 4 * (leafW S c eR wR + 1) + 6))

/-! ### The profile and its bound -/

/-- **The bit profile**: per trial of a node at height `h ≥ 1`, its arithmetic and two word
proposals in expectation; per leaf, the bisection and the expected digits. -/
noncomputable def bitProfile (c : ℝ) (eR wR : ℕ) (h : ℕ) : ℕ :=
  if h = 0 then leafDetBits S c eR wR + leafDigitBits S c eR wR
  else trialBits S c eR wR (h - 1) + 2 * propBits S c eR wR (h - 1)

/-- `Z = 2^n = 2d`, a bound for every block order (and for `2z`). -/
def Zn : ℕ := 2 ^ S.n

/-- The bound of the ring operations of a trial. -/
noncomputable def OmegaT : ℕ := (2 * nbW S.n + S.n + 5 * Zn S + 12) * (2 * Zn S ^ 3)

/-- The bound of the ring operations of a proposal. -/
noncomputable def OmegaP : ℕ := (2 * nbW S.n + 2 * S.n + 13) * (2 * Zn S ^ 3)

/-- The bound of the target exponents and widths. -/
noncomputable def TB (c : ℝ) (eR wR : ℕ) : ℕ := eR + S.n * dE S c + (wR + S.n * dW S c eR)

/-- The bound of the operand sizes of trials and proposals. -/
noncomputable def WB (c : ℝ) (eR wR : ℕ) : ℕ :=
  2 * TB S c eR wR + 6 * Bnd S c + 2 + Vbar S + nbW S.n +
    2 * Zn S * (TB S c eR wR + 4 * Bnd S c + S.n + 5)

/-- **The bound of every entry of the bit profile**: polynomial in `Z = 2d` and the root sizes. -/
noncomputable def BitsMax (c : ℝ) (eR wR : ℕ) : ℕ :=
  OmegaT S * cOp (WB S c eR wR) + 2 * (OmegaP S * cOp (WB S c eR wR)) +
    (leafDetBits S c eR wR + leafDigitBits S c eR wR)

variable {S}

lemma zdim_le (hS : S.OK) {k : ℕ} (hk : k ≤ S.L) : 2 * zdim S k ≤ Zn S := by
  unfold zdim Zn
  rw [card_Ix, S.dim_eq k hk, ← pow_succ']
  have := S.hexp_le hS hk
  have := hS.n_ge
  exact Nat.pow_le_pow_right (by norm_num) (by omega)

lemma pexp_le : S.pexp ≤ S.n := by
  unfold pexp
  exact Nat.clog_le_of_le_pow (Nat.lt_two_pow_self).le

lemma hc_le (hS : S.OK) (k : ℕ) : S.hc k ≤ S.n := by
  unfold hc
  split_ifs with h
  · have := S.f_le_e hS (S.L - 1 - k) (by omega)
    have := e_le hS (j := S.L - 1 - k) (by omega)
    omega
  · exact Nat.zero_le _

lemma one_le_Zn : 1 ≤ Zn S := Nat.one_le_two_pow

lemma trialOps_le (hS : S.OK) {k : ℕ} (hk : k < S.L) : trialOps S k ≤ OmegaT S := by
  have hz := zdim_le hS (k := k + 1) hk
  have hp := pexp_le (S := S)
  have hs : 2 ^ S.hc k ≤ Zn S := Nat.pow_le_pow_right (by norm_num) (hc_le hS k)
  have hZ := one_le_Zn (S := S)
  set z := zdim S (k + 1)
  set Z := Zn S
  have h1 : z ^ 3 ≤ Z ^ 3 := Nat.pow_le_pow_left (by omega) 3
  have h2 : (2 * z) ^ 3 ≤ Z ^ 3 := Nat.pow_le_pow_left hz 3
  have h3 : (2 * z) ^ 2 ≤ Z ^ 2 := Nat.pow_le_pow_left hz 2
  have h4 : Z ^ 2 ≤ Z ^ 3 := Nat.pow_le_pow_right hZ (by norm_num)
  have h5 : 1 ≤ Z ^ 3 := Nat.one_le_pow _ _ hZ
  unfold trialOps OmegaT mmOps ewOps
  have a1 : (2 * nbW S.n + 7 + S.pexp) * (2 * z ^ 3) ≤ (2 * nbW S.n + 7 + S.n) * (2 * Z ^ 3) :=
    Nat.mul_le_mul (by omega) (by omega)
  have a2 : 3 * 2 ^ S.hc k * (2 * (2 * z) ^ 3) ≤ 3 * Z * (2 * Z ^ 3) :=
    Nat.mul_le_mul (by omega) (by omega)
  have a3 : (4 * 2 ^ S.hc k + 6) * (2 * z) ^ 2 ≤ (4 * Z + 6) * Z ^ 3 :=
    Nat.mul_le_mul (by omega) (h3.trans h4)
  nlinarith

lemma propOps_le (hS : S.OK) {k : ℕ} (hk : k < S.L) : propOps S k ≤ OmegaP S := by
  have hz := zdim_le hS (k := k + 1) hk
  have hp := pexp_le (S := S)
  have hZ := one_le_Zn (S := S)
  set z := zdim S (k + 1)
  set Z := Zn S
  have h1 : z ^ 3 ≤ Z ^ 3 := Nat.pow_le_pow_left (by omega) 3
  have h3 : z ^ 2 ≤ Z ^ 2 := Nat.pow_le_pow_left (by omega) 2
  have h4 : Z ^ 2 ≤ Z ^ 3 := Nat.pow_le_pow_right hZ (by norm_num)
  unfold propOps OmegaP mmOps ewOps
  have a1 : (2 * nbW S.n + 2 * S.pexp + 8) * (2 * z ^ 3) ≤ (2 * nbW S.n + 2 * S.n + 8) * (2 * Z ^ 3) :=
    Nat.mul_le_mul (by omega) (by omega)
  nlinarith

lemma two_pow_pexp_succ_le : 2 ^ (S.pexp + 1) ≤ 2 * Zn S := by
  unfold Zn
  rw [pow_succ]
  have := Nat.pow_le_pow_right (show 0 < 2 by norm_num) (pexp_le (S := S))
  omega

lemma trialW_le (hS : S.OK) (c : ℝ) (eR wR : ℕ) {k : ℕ} (hk : k < S.L) :
    trialW S c eR wR k ≤ WB S c eR wR := by
  have q1 := targets_le hS c eR wR (k := k) hk.le
  have q2 := targets_le hS c eR wR (k := k + 1) hk
  have hT : TE S c eR k + TW S c eR wR k ≤ TB S c eR wR := by unfold TB; omega
  have hT' : TE S c eR (k + 1) + TW S c eR wR (k + 1) ≤ TB S c eR wR := by unfold TB; omega
  have b1 := Wb_le_Bnd hS c (k := k + 1) hk
  have b2 := Wr_le_Bnd hS c hk
  have b3 := Er_le_Bnd hS c hk
  have b4 := Wv_le hS hk
  have hP := two_pow_pexp_succ_le (S := S)
  have h5 : 2 ^ (S.pexp + 1) * (Wr S c k + Er S c k + S.n + 4) ≤
      2 * Zn S * (TB S c eR wR + 4 * Bnd S c + S.n + 5) :=
    Nat.mul_le_mul hP (by omega)
  unfold trialW WB Ev
  omega

lemma propW_le (hS : S.OK) (c : ℝ) (eR wR : ℕ) {k : ℕ} (hk : k < S.L) :
    propW S c eR wR k ≤ WB S c eR wR := by
  have q1 := targets_le hS c eR wR (k := k) hk.le
  have q2 := targets_le hS c eR wR (k := k + 1) hk
  have hT : TE S c eR k + TW S c eR wR k ≤ TB S c eR wR := by unfold TB; omega
  have hT' : TE S c eR (k + 1) + TW S c eR wR (k + 1) ≤ TB S c eR wR := by unfold TB; omega
  have b4 := Wv_le hS hk
  have hP := two_pow_pexp_succ_le (S := S)
  have h5 : 2 ^ (S.pexp + 1) * (TW S c eR wR k + TE S c eR k + S.n + 4) ≤
      2 * Zn S * (TB S c eR wR + 4 * Bnd S c + S.n + 5) :=
    Nat.mul_le_mul hP (by omega)
  unfold propW WB Ev
  omega

/-- **Every entry of the bit profile is at most `BitsMax`.** -/
theorem bitProfile_le (hS : S.OK) (c : ℝ) (eR wR : ℕ) {h : ℕ} (hh : h ≤ S.L) :
    bitProfile S c eR wR h ≤ BitsMax S c eR wR := by
  unfold bitProfile BitsMax
  split_ifs with h0
  · omega
  · have hk : h - 1 < S.L := by omega
    have a1 : trialBits S c eR wR (h - 1) ≤ OmegaT S * cOp (WB S c eR wR) :=
      Nat.mul_le_mul (trialOps_le hS hk) (cOp_mono (trialW_le hS c eR wR hk))
    have a2 : propBits S c eR wR (h - 1) ≤ OmegaP S * cOp (WB S c eR wR) :=
      Nat.mul_le_mul (propOps_le hS hk) (cOp_mono (propW_le hS c eR wR hk))
    omega

/-! ### The lazily drawn digits -/

/-- **The expected cost of the lazily drawn digits**: if drawing the digit after level `m` costs
`c m ≥ 0`, the expected cost (capped at `M` digits) is at most `∑_m c m / 2^m`. -/
theorem lazy_cost {t : ℝ} (ht0 : 0 < t) (ht1 : t ≤ 1) (cst : ℕ → ℝ) (hc : ∀ m, 0 ≤ cst m)
    (M : ℕ) :
    (unifLaw M).E (fun k : Fin (2 ^ M) => ∑ m ∈ range M,
      if lazyOut t m ((k : ℕ) / 2 ^ (M - m)) = none then cst m else 0) ≤
      ∑ m ∈ range M, cst m / 2 ^ m := by
  classical
  rw [FinLaw.E_sum]
  refine sum_le_sum fun m hm => ?_
  have e1 : (fun k : Fin (2 ^ M) =>
      if lazyOut t m ((k : ℕ) / 2 ^ (M - m)) = none then cst m else 0) =
      fun k : Fin (2 ^ M) => cst m *
        (if k ∈ {k : Fin (2 ^ M) | lazyOut t m ((k : ℕ) / 2 ^ (M - m)) = none} then 1 else 0) := by
    funext k
    simp only [Set.mem_setOf_eq]
    split_ifs <;> simp
  rw [e1, FinLaw.E_const_mul, ← FinLaw.P_eq_E,
    P_prefix (mem_range.1 hm).le (fun j => lazyOut t m j = none)]
  have h := (lazy_law ht0 ht1 m).2.1
  rw [div_eq_mul_one_div]
  exact mul_le_mul_of_nonneg_left h (hc m)

/-- `∑_{m<M} (a + m)²/2^m = 2a² + 4a + 6 − 2((a + M)² + 2(a + M) + 3)/2^M`. -/
lemma sum_sq_div_two_pow (a : ℝ) : ∀ M : ℕ,
    ∑ m ∈ range M, (a + m) ^ 2 / 2 ^ m =
      2 * a ^ 2 + 4 * a + 6 - 2 * ((a + M) ^ 2 + 2 * (a + M) + 3) / 2 ^ M
  | 0 => by simp; ring
  | M + 1 => by
    rw [sum_range_succ, sum_sq_div_two_pow a M]
    have h : (0 : ℝ) < 2 ^ M := by positivity
    push_cast
    rw [pow_succ]
    field_simp
    ring

/-- **The expected cost of the digits of one coordinate** with comparisons of width `W + m` at
level `m`: at most `256 (2(W+1)² + 4(W+1) + 6)` bit operations. -/
theorem leaf_digits_cost {t : ℝ} (ht0 : 0 < t) (ht1 : t ≤ 1) (W M : ℕ) :
    (unifLaw M).E (fun k : Fin (2 ^ M) => ∑ m ∈ range M,
      if lazyOut t m ((k : ℕ) / 2 ^ (M - m)) = none then (2 * cOp (W + m) : ℝ) else 0) ≤
      256 * (2 * ((W : ℝ) + 1) ^ 2 + 4 * ((W : ℝ) + 1) + 6) := by
  refine (lazy_cost ht0 ht1 (fun m => (2 * cOp (W + m) : ℝ)) (fun m => by positivity) M).trans ?_
  have h1 : ∀ m ∈ range M, (2 * cOp (W + m) : ℝ) / 2 ^ m ≤
      256 * (((W : ℝ) + 1 + m) ^ 2 / 2 ^ m) := by
    intro m _
    have := cOp_le (W + m)
    have h2 : (2 * cOp (W + m) : ℝ) ≤ 256 * ((W : ℝ) + 1 + m) ^ 2 := by
      have : (cOp (W + m) : ℝ) ≤ 128 * ((W + m : ℕ) + 1 : ℝ) ^ 2 := by exact_mod_cast this
      push_cast at this
      nlinarith
    rw [mul_div_assoc']
    exact div_le_div_of_nonneg_right h2 (by positivity)
  refine (sum_le_sum h1).trans ?_
  rw [← mul_sum, sum_sq_div_two_pow]
  have : (0 : ℝ) ≤ 2 * ((((W : ℝ) + 1) + M) ^ 2 + 2 * (((W : ℝ) + 1) + M) + 3) / 2 ^ M := by
    positivity
  nlinarith

/-! ### The expected bit cost of the compiler -/

lemma mult_le_two_pow (hS : S.OK) {h : ℕ} : mult S.shape S.L h ≤ 2 ^ S.n := by
  have h1 : mult S.shape S.L h ≤ mult S.shape S.L 0 := by
    unfold mult
    refine Finset.prod_le_prod_of_subset_of_one_le' (Finset.Ico_subset_Ico (Nat.zero_le _) le_rfl)
      fun i _ _ => S.shape.hR i
  have h2 : mult S.shape S.L 0 ≤ S.shape.dim S.L := by
    rw [S.dim_mult S.L]
    exact Nat.le_mul_of_pos_right _ S.shape.hb
  have h3 : S.shape.dim S.L ≤ 2 ^ S.n := by
    rw [S.dim_eq S.L le_rfl]
    exact Nat.pow_le_pow_right (by norm_num) (by have := S.hexp_le hS (H := S.L) le_rfl; omega)
  omega

/-- **The sum over heights**: `∑_h (d/z_h)² cw_h ≤ (n + 1) 4^n BitsMax` for the bit profile. -/
lemma sum_bitProfile_le (hS : S.OK) (c : ℝ) (eR wR : ℕ) :
    ∑ h ∈ range (S.L + 1), (mult S.shape S.L h : ℝ) ^ 2 * (bitProfile S c eR wR h : ℝ) ≤
      ((S.n : ℝ) + 1) * 4 ^ S.n * BitsMax S c eR wR := by
  have hL := S.L_le_n hS
  have key : ∀ h ∈ range (S.L + 1), (mult S.shape S.L h : ℝ) ^ 2 * (bitProfile S c eR wR h : ℝ) ≤
      4 ^ S.n * BitsMax S c eR wR := by
    intro h hh
    have h1 : (mult S.shape S.L h : ℝ) ≤ 2 ^ S.n := by exact_mod_cast mult_le_two_pow hS
    have h2 : (bitProfile S c eR wR h : ℝ) ≤ BitsMax S c eR wR := by
      exact_mod_cast bitProfile_le hS c eR wR (by have := mem_range.1 hh; omega)
    have h3 : (mult S.shape S.L h : ℝ) ^ 2 ≤ 4 ^ S.n := by
      calc (mult S.shape S.L h : ℝ) ^ 2 ≤ (2 ^ S.n) ^ 2 := by gcongr
        _ = 4 ^ S.n := by rw [← pow_mul, mul_comm, pow_mul]; norm_num
    exact mul_le_mul h3 h2 (by positivity) (by positivity)
  refine (sum_le_sum key).trans ?_
  rw [sum_const, card_range, nsmul_eq_mul]
  have : ((S.L + 1 : ℕ) : ℝ) ≤ (S.n : ℝ) + 1 := by push_cast; exact_mod_cast (by omega)
  have h0 : (0 : ℝ) ≤ 4 ^ S.n * BitsMax S c eR wR := by positivity
  calc ((S.L + 1 : ℕ) : ℝ) * (4 ^ S.n * BitsMax S c eR wR)
      ≤ ((S.n : ℝ) + 1) * (4 ^ S.n * BitsMax S c eR wR) := mul_le_mul_of_nonneg_right this h0
    _ = ((S.n : ℝ) + 1) * 4 ^ S.n * BitsMax S c eR wR := by ring

/-- **The expected bit cost of the compiler with sampled basis words**.
For all large `n`, every root target of sizes `eR, wR`, all public data, word tests and key sets,
every contraction `X` and every root test with the gap `[7c/40, c/4]`: independent root attempts
(a table of accepted pairs, then the program sample) stopped at the first accepted one cost at
most `8n (n + 1) 4^n BitsMax` bit operations in expectation, for the bit profile `bitProfile`
(the arithmetic of every trial, two word proposals per trial, and the leaves with their expected
digits). `BitsMax` is a polynomial in `2^n = 2d` and the root sizes (`BitsMax`, `Bnd`). -/
theorem expected_bits {e₀ k : ℕ} (he : 179 ≤ e₀) (hk : 12 ≤ k)
    (hck : 600 * ((e₀ : ℝ) + 41) * cAmp k ≤ 1) :
    ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ (eR wR : ℕ) (σf : (sched e₀ n).SigmaF)
      (wt : (sched e₀ n).WordTests (cAmp k)) (K : Finset (sched e₀ n).Key)
      (X : Mat (sched e₀ n).shape (sched e₀ n).L), ‖X‖ ≤ 1 →
      ∀ (accM : Mat (sched e₀ n).shape (sched e₀ n).L → Prop) [DecidablePred accM],
      GapTest (7 * cAmp k / 40) (cAmp k / 4) accM → ∀ m : ℕ,
        (attLaw ((sched e₀ n).rootLaw wt σf K (((cAmp k : ℝ) : ℂ) • X)) m).E
          (retryCost (fun x => cost (fun h => (bitProfile (sched e₀ n) (cAmp k) eR wR h : ℝ))
              (sched e₀ n).L x.2)
            (fun x => accM (blk ((sched e₀ n).dataW σf ((sched e₀ n).tabWC wt σf K x.1) (cAmp k))
              (sched e₀ n).L (((cAmp k : ℝ) : ℂ) • X) x.2 - ((cAmp k : ℝ) : ℂ) • X)) m) ≤
          8 * n * ((n : ℝ) + 1) * 4 ^ n * BitsMax (sched e₀ n) (cAmp k) eR wR := by
  obtain ⟨n₀, hn₀⟩ := root_words he hk hck
  obtain ⟨n₁, hn₁⟩ := eventually_atTop.1 (sched_OK e₀ he)
  refine ⟨max n₀ n₁, fun n hn eR wR σf wt K X hX accM _ hT m => ?_⟩
  have hS := (hn₁ n (le_of_max_le_right hn)).1
  obtain ⟨-, -, -, h4⟩ := hn₀ n (le_of_max_le_left hn) σf wt K X hX accM hT
  obtain ⟨h5, -⟩ := h4 (fun h => (bitProfile (sched e₀ n) (cAmp k) eR wR h : ℝ))
    (fun h => Nat.cast_nonneg _) m
  refine h5.trans ?_
  have h6 := sum_bitProfile_le hS (cAmp k) eR wR
  have hn' : (0 : ℝ) ≤ 8 * n := by positivity
  have hSn : (sched e₀ n).n = n := rfl
  rw [hSn] at h6
  calc 8 * (n : ℝ) * ∑ h ∈ range ((sched e₀ n).L + 1),
        (mult (sched e₀ n).shape (sched e₀ n).L h : ℝ) ^ 2 *
          (bitProfile (sched e₀ n) (cAmp k) eR wR h : ℝ)
      ≤ 8 * n * (((n : ℝ) + 1) * 4 ^ n * BitsMax (sched e₀ n) (cAmp k) eR wR) :=
        mul_le_mul_of_nonneg_left h6 hn'
    _ = 8 * n * ((n : ℝ) + 1) * 4 ^ n * BitsMax (sched e₀ n) (cAmp k) eR wR := by ring

end Graded.Exact
