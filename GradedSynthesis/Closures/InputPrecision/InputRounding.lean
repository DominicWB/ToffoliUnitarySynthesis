import GradedSynthesis.Closures.BitMachine.Compiler.UniformCompiler
import GradedSynthesis.Closures.Elementary.ScheduleAndCoherence

/-!
# Rounding the entries of the unitary (the remark after the classical compilation theorem)

Let `U` be an `N`-by-`N` unitary and `ε_in = 2^{-p-6}`. The paper observes that the promise
`‖M - U‖ ≤ ε_in` of Eq. (9) holds as soon as every real and imaginary part of `M` is
within `ε_in/(2N)` of that of `U`, because the operator norm is at most the Frobenius norm. With
`p = ⌈log₂(1/ε)⌉` it then suffices to specify each matrix element by `O(log N + p)` bits, and the
expected running time of the classical algorithm is polynomial in `N` and `p`.

* `coordinate_rounding`: the full chain `‖M - U‖ ≤ ‖M - U‖_F ≤ ε/√2 < ε` for **every** matrix `M`
  whose real and imaginary parts are within `ε/(2N)` of those of `U`.
* `roundedInput`, `roundedInput_spec`: rounding to the nearest multiple of `2^{-b}`, with
  `b = ⌈log₂ N⌉ + p + 6`, meets that condition with at most `⌈log₂ N⌉ + p + 8` bits per number.
* `rounded_input_suffices`: one Las Vegas program of the finite bit machine, chosen before all
  inputs, whose expected number of bit operations on every such rounded input with at most
  `K (⌈log₂ N⌉ + p)` bits per number is at most `((K + 1)(N + p + 2))^k`.
-/

open Matrix
open scoped Matrix.Norms.L2Operator

namespace Graded.Paper.InputRounding

open BitWhile CompileV3

/-- **Entrywise rounding meets the promise of Eq. (9).** Let `N ≥ 1`, `ε > 0` and let `M`,
`U` be complex `N`-by-`N` matrices whose real and imaginary parts differ by at most `ε/(2N)`.
Then `‖M - U‖ ≤ ‖M - U‖_F ≤ ε/√2 < ε`; in particular `‖M - U‖ ≤ ε`. -/
theorem coordinate_rounding {N : ℕ} (hN : 1 ≤ N) {ε : ℝ} (hε : 0 < ε)
    (M U : Matrix (Fin N) (Fin N) ℂ)
    (hre : ∀ i j, |(M i j).re - (U i j).re| ≤ ε / (2 * N))
    (him : ∀ i j, |(M i j).im - (U i j).im| ≤ ε / (2 * N)) :
    ‖M - U‖ ≤ fnorm (M - U) ∧ fnorm (M - U) ≤ ε / Real.sqrt 2 ∧ ε / Real.sqrt 2 < ε ∧
      ‖M - U‖ ≤ ε := by
  have hNpos : (0 : ℝ) < N := by exact_mod_cast hN
  have h2 : (1 : ℝ) < Real.sqrt 2 := by
    rw [Real.lt_sqrt zero_le_one]
    norm_num
  have h1 := opNorm_le_fnorm (M - U)
  have hcell : ∀ i j : Fin N, ‖(M - U) i j‖ ^ 2 ≤ 2 * (ε / (2 * N)) ^ 2 := fun i j => by
    have hr2 : ((M i j).re - (U i j).re) ^ 2 ≤ (ε / (2 * N)) ^ 2 := by
      rw [← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) (hre i j) 2
    have hi2 : ((M i j).im - (U i j).im) ^ 2 ≤ (ε / (2 * N)) ^ 2 := by
      rw [← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) (him i j) 2
    rw [Complex.sq_norm, Complex.normSq_apply, Matrix.sub_apply, Complex.sub_re, Complex.sub_im]
    nlinarith
  have hsq : fnorm (M - U) ^ 2 ≤ (ε / Real.sqrt 2) ^ 2 := by
    rw [fnorm_sq, div_pow, Real.sq_sqrt zero_le_two]
    calc ∑ i : Fin N, ∑ j : Fin N, ‖(M - U) i j‖ ^ 2
        ≤ ∑ _i : Fin N, ∑ _j : Fin N, 2 * (ε / (2 * N)) ^ 2 :=
          Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => hcell i j
      _ = ε ^ 2 / 2 := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          field_simp
  have hF: fnorm (M - U) ≤ ε / Real.sqrt 2 :=
    (pow_le_pow_iff_left₀ (fnorm_nonneg _) (by positivity) two_ne_zero).1 hsq
  have hlt : ε / Real.sqrt 2 < ε := div_lt_self hε h2
  exact ⟨h1, hF, hlt, (h1.trans hF).trans hlt.le⟩

/-- The input obtained by rounding every real and imaginary part to the nearest multiple of
`2^{-b}` with `b = ⌈log₂ N⌉ + p + 6`. -/
noncomputable def roundedInput {N : ℕ} (p : ℕ) (U : Matrix (Fin N) (Fin N) ℂ) : DyadicMat N :=
  fun i j => ⟨(Algo.roundDy (Nat.clog 2 N + p + 6) (U i j).re).num,
    (Algo.roundDy (Nat.clog 2 N + p + 6) (U i j).im).num, Nat.clog 2 N + p + 6⟩

/-- The rounded input has real and imaginary parts within `ε_in/(2N)`, `ε_in = 2^{-p-6}`, of those
of the unitary, and at most `⌈log₂ N⌉ + p + 8` bits per number, the sign included. -/
theorem roundedInput_spec {N : ℕ} (hN : 1 ≤ N) (p : ℕ) {U : Matrix (Fin N) (Fin N) ℂ}
    (hU : U ∈ Matrix.unitaryGroup (Fin N) ℂ) :
    (∀ i j, |((roundedInput p U).toMat i j).re - (U i j).re| ≤ (1 / 2 : ℝ) ^ (p + 6) / (2 * N) ∧
      |((roundedInput p U).toMat i j).im - (U i j).im| ≤ (1 / 2 : ℝ) ^ (p + 6) / (2 * N)) ∧
      (roundedInput p U).maxBitLen ≤ Nat.clog 2 N + p + 8 := by
  have hNpos : (0 : ℝ) < N := by exact_mod_cast hN
  have hval : ∀ i j, (roundedInput p U).toMat i j =
      ⟨(Algo.roundDy (Nat.clog 2 N + p + 6) (U i j).re).val,
        (Algo.roundDy (Nat.clog 2 N + p + 6) (U i j).im).val⟩ := by
    intro i j
    simp only [DyadicMat.toMat, Matrix.of_apply, roundedInput, DyadicC.toComplex, Algo.Dy.val,
      Algo.roundDy]
    rw [← Complex.re_add_im (⟨_, _⟩ : ℂ)]
    simp [add_div, div_mul_eq_mul_div]
  have hstep : (1 / 2 : ℝ) ^ (Nat.clog 2 N + p + 6 + 1) ≤ (1 / 2 : ℝ) ^ (p + 6) / (2 * N) := by
    have hclog : (N : ℝ) ≤ (2 : ℝ) ^ Nat.clog 2 N := by
      exact_mod_cast Nat.le_pow_clog (by norm_num : 1 < 2) N
    have e : (1 / 2 : ℝ) ^ (Nat.clog 2 N + p + 6 + 1) =
        (1 / 2 : ℝ) ^ (p + 6) / (2 * (2 : ℝ) ^ Nat.clog 2 N) := by
      rw [show Nat.clog 2 N + p + 6 + 1 = (p + 6) + (Nat.clog 2 N + 1) by omega, pow_add,
        _root_.one_div_pow (2 : ℝ) (Nat.clog 2 N + 1), pow_succ]
      ring
    rw [e]
    gcongr
  refine ⟨fun i j => ?_, ?_⟩
  · rw [hval]
    exact ⟨(Algo.roundDy_error _ _).trans hstep, (Algo.roundDy_error _ _).trans hstep⟩
  · unfold DyadicMat.maxBitLen
    refine Finset.sup_le fun ij _ => ?_
    have hn : ‖U ij.1 ij.2‖ ≤ 1 := entry_norm_bound_of_unitary hU ij.1 ij.2
    have h1 := Algo.roundDy_size_le (Nat.clog 2 N + p + 6) ((Complex.abs_re_le_norm _).trans hn)
    have h2 := Algo.roundDy_size_le (Nat.clog 2 N + p + 6) ((Complex.abs_im_le_norm _).trans hn)
    unfold Algo.Dy.size at h1 h2
    unfold DyadicC.coordBitLen roundedInput
    simp only [max_le_iff] at h1 h2 ⊢
    omega

/-- For `0 < ε ≤ 1/2`, the integer precision `p = ⌈log₂(1/ε)⌉` satisfies `p ≥ 1` and
`2^{-p} ≤ ε`. -/
theorem precision_of_error {ε : ℝ} (hε : 0 < ε) (hε2 : ε ≤ 1 / 2) :
    1 ≤ ⌈Real.logb 2 (1 / ε)⌉₊ ∧ (1 / 2 : ℝ) ^ ⌈Real.logb 2 (1 / ε)⌉₊ ≤ ε := by
  have h1 : (1 : ℝ) ≤ Real.logb 2 (1 / ε) := by
    rw [Real.le_logb_iff_rpow_le (by norm_num) (by positivity), Real.rpow_one,
      le_div_iff₀ hε]
    linarith
  refine ⟨Nat.one_le_ceil_iff.2 (by linarith), ?_⟩
  have h2 : 1 / ε ≤ (2 : ℝ) ^ ⌈Real.logb 2 (1 / ε)⌉₊ := by
    rw [← Real.rpow_natCast, ← Real.logb_le_iff_le_rpow (by norm_num) (by positivity)]
    exact Nat.le_ceil _
  rw [_root_.one_div_pow, div_le_iff₀ (by positivity)]
  rw [div_le_iff₀ hε] at h2
  linarith

/-- **`O(log N + p)` bits per matrix element suffice.** There are one Las Vegas program `a` and
one exponent `k`, chosen before every input, such that for all `N ≥ 2`, every error
`0 < ε ≤ 1/2` with `p = ⌈log₂(1/ε)⌉`, and every unitary `U`:

* rounding the real and imaginary parts of `U` to the grid of `roundedInput` gives an input with
  at most `6 (⌈log₂ N⌉ + p)` bits per number and coordinate errors at most `ε_in/(2N)`;
* every dyadic input `M` with coordinate errors at most `ε_in/(2N)` satisfies the promise of
  Eq. (9), through `‖M - U‖ ≤ ‖M - U‖_F ≤ ε_in/√2 < ε_in`, and if it has at most
  `K (⌈log₂ N⌉ + p)` bits per number, the program terminates with probability one after an expected
  number of bit operations at most `((K + 1)(N + p + 2))^k`, polynomial in `N` and `p`;
* every output of the program describes a circuit that satisfies Eqs. (5)–(7) with one constant `C`
  and has full-output channel error at most `2^{-p} ≤ ε` for `U`, and one evaluator `e` computes
  the corrections for every measurement record in time polynomial in `N` and `p`.

The count here is that of the Toffoli instructions; `rounded_input_cliffordT` gives the bounds for
the `T` count of the paper. -/
theorem rounded_input_suffices :
    ∃ (a : RandomProg) (e : DetProg) (k : ℕ) (C : ℝ), 0 < C ∧
      ∀ N : ℕ, 2 ≤ N → ∀ ε : ℝ, 0 < ε → ε ≤ 1 / 2 →
      ∀ U ∈ Matrix.unitaryGroup (Fin N) ℂ,
      let p := ⌈Real.logb 2 (1 / ε)⌉₊
      let εin := (1 / 2 : ℝ) ^ (p + 6)
      let Close := fun M : DyadicMat N => ∀ i j,
        |(M.toMat i j).re - (U i j).re| ≤ εin / (2 * N) ∧
          |(M.toMat i j).im - (U i j).im| ≤ εin / (2 * N)
      (1 / 2 : ℝ) ^ p ≤ ε ∧
      (Close (roundedInput p U) ∧ (roundedInput p U).maxBitLen ≤ 6 * (Nat.clog 2 N + p)) ∧
      ∀ M : DyadicMat N, Close M →
        (‖M.toMat - U‖ ≤ fnorm (M.toMat - U) ∧ fnorm (M.toMat - U) ≤ εin / Real.sqrt 2 ∧
          εin / Real.sqrt 2 < εin ∧ M.Near p U) ∧
        (∀ K : ℕ, M.maxBitLen ≤ K * (Nat.clog 2 N + p) →
          termProb a (compileInputVal N p M) = 1 ∧
          expectedCost a (compileInputVal N p M) ≤
            ((((K + 1) * (N + p + 2)) ^ k : ℕ) : ENNReal)) ∧
        ∀ y : Val, 0 < haltProb a (compileInputVal N p M) y →
          ∃ d : CompilerOutput N,
            y = outputVal d ∧
            (∀ fr : FullRecord d.desc,
              Runs e (fullReqVal y fr) (gateListsVal fr.allActions) (polyBd k (N + p))) ∧
            ∃ (V : Op (Fin d.n ⊕ Fin d.A_sz))
              (hi : Implements d.desc.circ (cleanEmb (Fin d.n ⊕ Fin d.A_sz) (Fin d.T_sz)) V)
              (hd : DiamondLE (V * dataEmb N d.n (Fin d.A_sz))
                (dataEmb N d.n (Fin d.A_sz) * U) ((1 / 2 : ℝ) ^ p)),
              SimBounds C p ⟨d.n, Fin d.A_sz, Fin d.T_sz, d.desc.circ, V, d.dim_le, hi, hd⟩ := by
  obtain ⟨a, e, k, C, hC, H⟩ := theorem12LasVegasStatement_proved
  refine ⟨a, e, k, C, hC, fun N hN ε hε hε2 U hU => ?_⟩
  intro p εin Close
  obtain ⟨hp, hpε⟩ := precision_of_error hε hε2
  have hεin : 0 < εin := by
    show (0 : ℝ) < (1 / 2 : ℝ) ^ (p + 6)
    positivity
  have hcl1 : 1 ≤ Nat.clog 2 N := Nat.clog_pos (by norm_num) hN
  have hcl2 : Nat.clog 2 N ≤ N := Nat.clog_le_of_le_pow Nat.lt_two_pow_self.le
  obtain ⟨h1, h2⟩ := roundedInput_spec (by omega : 1 ≤ N) p hU
  refine ⟨hpε, ⟨h1, h2.trans (by omega)⟩, fun M hM => ?_⟩
  have hc := coordinate_rounding (by omega : 1 ≤ N) hεin M.toMat U (fun i j => (hM i j).1)
    (fun i j => (hM i j).2)
  obtain ⟨hterm, hcost, hout⟩ := H N p M hN hp ⟨U, hU, hc.2.2.2⟩
  refine ⟨⟨hc.1, hc.2.1, hc.2.2.1, hc.2.2.2⟩, fun K hK => ?_, fun y hy => ?_⟩
  swap
  · obtain ⟨d, hyd, -, -, he, V, hi, hV⟩ := hout y hy
    obtain ⟨hd, hsim⟩ := hV U hU hc.2.2.2
    exact ⟨d, hyd, he, V, hi, hd, hsim⟩
  refine ⟨hterm, hcost.trans ?_⟩
  have hle : N + p + M.maxBitLen + 2 ≤ (K + 1) * (N + p + 2) := by
    have h3 : K * (Nat.clog 2 N + p) ≤ K * (N + p + 2) := Nat.mul_le_mul_left K (by omega)
    have h4 : (K + 1) * (N + p + 2) = K * (N + p + 2) + (N + p + 2) := by ring
    omega
  exact_mod_cast Nat.pow_le_pow_left hle k

end Graded.Paper.InputRounding
