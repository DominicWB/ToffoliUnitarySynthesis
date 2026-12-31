import GradedSynthesis.Endpoint.Implemented
import GradedSynthesis.Level.WLabel
import GradedSynthesis.Algo.Restart
import GradedSynthesis.Algo.NormTest

/-!
# Endpoint and auxiliary strengthenings

This file collects four standalone theorems closing statement and interface strengthenings:

1. **Implemented compiler with `poly(N, p)` description size and controller execution cost**
   For `N ≥ 2`, `p ≥ 1` and dyadic `M` within `2^{-p-6}` of a unitary, `Algo.X.implX_spec_NP`
   bounds the size of each returned description and its execution cost on every bit list
   by `C (N + p + 2)^k`, independently of `M.size`. The compilation cost in `Algo.X.ImplSpecNP`
   also depends on `M.size`.
2. **Leaf calls for `l ≥ 4095`** (`Level.Pub.EE_last_le_sharp`). The schedule gives
   `E_{k+1} ≤ (3 · 2^9)^{k+1} (d/b)^{9/14}` directly from `14 F ≤ 9 (l − b_exp) + 125 (k + 1)`.
3. **Entrywise dyadic rounding to operator-norm promise** (`Algo.exists_dyadic_approx_entrywise`):
   for every `N ≥ 2`, `p ≥ 1`, and unitary `U ∈ U(N)`, constructs a complex dyadic matrix
   `M : InMat N` whose real and imaginary parts are rounded within `ρ / (2 N)` (`ρ = 2^{-p-6}`),
   satisfying `‖M.val − U‖ ≤ fnorm (M.val − U) ≤ √(2 N²) · (ρ / (2 N)) < ρ` with
   `M.size ≤ p + Nat.clog 2 N + 8`.
4. **Cap-monotone path-prefix coherence for `Algo.compile`** (`Algo.runBits_compile_mono`,
   `Algo.CompileSpecCoherent`, `compileSpecCoherent_compile`): proves that increasing the
   per-loop round cap `m ≤ m'` preserves every succeeding bit-stream run of `Algo.compile`
   verbatim (same returned description, same bit cost, and same unread coin bits), establishing
   that the family `{compile N p M m}_m` forms truncations of one Las Vegas procedure.
-/

open Matrix
open scoped Matrix.Norms.L2Operator BigOperators

namespace Graded

/-! ### 1. Implemented compiler with `poly(N, p)` controller runtime -/

namespace Algo

namespace X

open Exec Round Depth Prog Upper Gen

-- Endpoint.Implemented supplies ImplSpecNP and implementedCompilerStatementNP.

/-- `ImplSpecNP` implies `ImplSpec`. -/
theorem implSpecNP_implies_implSpec {alg : ImplAlg} {wc : ℕ → ℕ → ℕ}
    (h : ImplSpecNP alg wc) : ImplSpec alg wc := by
  obtain ⟨C, Cw, k, hC, hCw, h⟩ := h
  refine ⟨C, Cw, k, hC, hCw, fun N p M hN hp U₀ hU₀ hM => ?_⟩
  obtain ⟨hcost, hfail, hcont, houts⟩ := h N p M hN hp U₀ hU₀ hM
  refine ⟨hcost, hfail, hcont, fun r d hd => ?_⟩
  obtain ⟨hsz, hex, hrest⟩ := houts r d hd
  have hmono : ((N + p + 2 : ℕ) : ℝ) ^ k ≤ ((N + p + M.size + 2 : ℕ) : ℝ) ^ k :=
    pow_le_pow_left₀ (Nat.cast_nonneg _) (by exact_mod_cast (by omega : N + p + 2 ≤ N + p + M.size + 2)) k
  have hCmono := mul_le_mul_of_nonneg_left hmono hC.le
  exact ⟨hsz.trans hCmono, fun ω => (hex ω).trans hCmono, hrest⟩

/-- On the promised inputs of `Graded.Algo.X.ImplSpecNP`, each returned description has
size and execution cost on every record polynomial in `N,p`, independently of `M.size`. -/
theorem implX_spec_NP : ImplSpecNP (implX rkIX) wcX := by
  obtain ⟨C₀, Cw, k₀, hC₀, hCw, hspec⟩ := implX_spec
  obtain ⟨Cs, ks, hs⟩ := Gen.GX.ESX_poly poly_QSiX
  obtain ⟨Cex, kw, hw⟩ := Gen.GX.EWX_poly poly_QSiX wcX_poly
  refine ⟨C₀ + (Cs : ℝ) + (Cex : ℝ) + 1, Cw, k₀ + ks + kw, by positivity, hCw, ?_⟩
  intro N p M hN hp U₀ hU₀ hM
  obtain ⟨hcost, hfail, hcont, houts⟩ := hspec N p M hN hp U₀ hU₀ hM
  have hX1 : (1 : ℝ) ≤ ((N + p + M.size + 2 : ℕ) : ℝ) := by
    exact_mod_cast (by omega : 1 ≤ N + p + M.size + 2)
  have hP0 : (0 : ℝ) ≤ ((N + p + M.size + 2 : ℕ) : ℝ) ^ (k₀ + ks + kw) := by positivity
  refine ⟨fun r => ?_, hfail, hcont, fun r d hd => ?_⟩
  · have hpow : ((N + p + M.size + 2 : ℕ) : ℝ) ^ k₀ ≤
        ((N + p + M.size + 2 : ℕ) : ℝ) ^ (k₀ + ks + kw) :=
      pow_le_pow_right₀ hX1 (by omega)
    have hc : C₀ ≤ C₀ + (Cs : ℝ) + (Cex : ℝ) + 1 := by
      linarith [(Nat.cast_nonneg Cs : (0 : ℝ) ≤ Cs), (Nat.cast_nonneg Cex : (0 : ℝ) ≤ Cex)]
    exact (hcost r).trans ((mul_le_mul_of_nonneg_left hpow hC₀.le).trans
      (mul_le_mul_of_nonneg_right hc hP0))
  · obtain ⟨-, -, hrest⟩ := houts r d hd
    have htr := trialX_fail M hU₀ hM
    have hEg : ∀ o, Rnd.Outs (trialX N p M) (some o) →
        (genF rkIX N p M o).cost ≤
          Gen.GX.ECX N p (QAiX N p) (QniX N p) (QSiX N p) (crX N p) :=
      fun o _ => Gen.GX.genX_cost_le N p o (invHyp_X N p hN hp)
    obtain ⟨-, -, hlv⟩ := Rnd.lvGen_spec (setupX N p M) (trialX N p M) (genF rkIX N p M) htr hEg
    obtain ⟨o, -, rfl⟩ := hlv r d hd
    have H := invHyp_X N p hN hp
    have hle1 : (N + p) ^ ks ≤ (N + p + 2) ^ (k₀ + ks + kw) :=
      (Nat.pow_le_pow_left (by omega) ks).trans (Nat.pow_le_pow_right (by omega) (by omega))
    have hle2 : (N + p) ^ kw ≤ (N + p + 2) ^ (k₀ + ks + kw) :=
      (Nat.pow_le_pow_left (by omega) kw).trans (Nat.pow_le_pow_right (by omega) (by omega))
    have hNP0 : (0 : ℝ) ≤ ((N + p + 2 : ℕ) : ℝ) ^ (k₀ + ks + kw) := by positivity
    refine ⟨?_, fun ω => ?_, hrest⟩
    · have hnat : Prg.size LRule.sem (genF rkIX N p M o).val ≤
          Cs * (N + p + 2) ^ (k₀ + ks + kw) :=
        (Gen.GX.genX_size_le N p o H).trans
          ((hs N p hN hp).trans (Nat.mul_le_mul_left Cs hle1))
      have hreal : (Prg.size LRule.sem (genF rkIX N p M o).val : ℝ) ≤
          (Cs : ℝ) * ((N + p + 2 : ℕ) : ℝ) ^ (k₀ + ks + kw) := by exact_mod_cast hnat
      have hc : (Cs : ℝ) ≤ C₀ + (Cs : ℝ) + (Cex : ℝ) + 1 := by linarith [hC₀, (Nat.cast_nonneg Cex : (0 : ℝ) ≤ Cex)]
      exact hreal.trans (mul_le_mul_of_nonneg_right hc hNP0)
    · have h1 := Prg.exec_cost_le LRule.sem (wcX N p) (genF rkIX N p M o).val ω
      have h2 := Gen.GX.genX_work_le (wcX N p) N p o H
      have hnat : (Prg.exec LRule.sem (wcX N p) (genF rkIX N p M o).val ω).cost ≤
          Cex * (N + p + 2) ^ (k₀ + ks + kw) :=
        (h1.trans h2).trans ((hw N p hN hp).trans (Nat.mul_le_mul_left Cex hle2))
      have hreal : ((Prg.exec LRule.sem (wcX N p) (genF rkIX N p M o).val ω).cost : ℝ) ≤
          (Cex : ℝ) * ((N + p + 2 : ℕ) : ℝ) ^ (k₀ + ks + kw) := by exact_mod_cast hnat
      have hc : (Cex : ℝ) ≤ C₀ + (Cs : ℝ) + (Cex : ℝ) + 1 := by linarith [hC₀, (Nat.cast_nonneg Cs : (0 : ℝ) ≤ Cs)]
      exact hreal.trans (mul_le_mul_of_nonneg_right hc hNP0)

end X

end Algo

/-! ### 2. Sharp leaf-call bound -/

namespace Level.Pub

open Finset Depth

/-- **Sharp leaf-call bound (Lemma 7.4)**:
`E_{k+1} ≤ (3 · 2^9)^{k+1} (d / b)^{9/14}` for all `l ≥ 4095`. -/
theorem EE_last_le_sharp {l : ℕ} (hl : 4095 ≤ l) :
    (EE l (kk l + 1) : ℝ) ≤
      (3 * 2 ^ 9 : ℝ) ^ (kk l + 1) * ((2 : ℝ) ^ (l - bexp l)) ^ ((9 : ℝ) / 14) := by
  have hpowNat : EE l (kk l + 1) ^ 14 ≤
      ((3 * 2 ^ 9) ^ (kk l + 1)) ^ 14 * 2 ^ (9 * (l - bexp l)) := by
    rw [EE_eq]
    set F := ∑ i ∈ range (kk l + 1), fc l i
    have hF : 14 * F ≤ 9 * (l - bexp l) + 125 * (kk l + 1) := by
      have h1 : ∑ i ∈ range (kk l + 1), 14 * fc l i ≤
          ∑ i ∈ range (kk l + 1), (9 * uu l i + 125) :=
        sum_le_sum fun i _ => by unfold fc; exact ff_lt (uu l i)
      rw [← mul_sum, sum_add_distrib, ← mul_sum, sum_const, card_range, smul_eq_mul] at h1
      have h2 := sum_uu hl
      omega
    have hF' : F * 14 ≤ 126 * (kk l + 1) + 9 * (l - bexp l) := by omega
    calc (3 ^ (kk l + 1) * 2 ^ F) ^ 14
        = 3 ^ ((kk l + 1) * 14) * 2 ^ (F * 14) := by rw [mul_pow, ← pow_mul, ← pow_mul]
      _ ≤ 3 ^ ((kk l + 1) * 14) * 2 ^ (126 * (kk l + 1) + 9 * (l - bexp l)) :=
          Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by norm_num) hF')
      _ = ((3 * 2 ^ 9) ^ (kk l + 1)) ^ 14 * 2 ^ (9 * (l - bexp l)) := by
          have e2 : 2 ^ (126 * (kk l + 1) + 9 * (l - bexp l)) =
              ((2 ^ 9) ^ (kk l + 1)) ^ 14 * 2 ^ (9 * (l - bexp l)) := by
            rw [← pow_mul, ← pow_mul, ← pow_add]
            congr 1
            ring
          rw [e2, mul_pow, mul_pow, mul_assoc, pow_mul]
  have h : ((EE l (kk l + 1) ^ 14 : ℕ) : ℝ) ≤
      ((((3 * 2 ^ 9) ^ (kk l + 1)) ^ 14 * 2 ^ (9 * (l - bexp l)) : ℕ) : ℝ) := by
    exact_mod_cast hpowNat
  push_cast at h
  set D := (2 : ℝ) ^ (l - bexp l) with hD
  have hD0 : 0 ≤ D := by positivity
  have hpow : (D ^ ((9 : ℝ) / 14)) ^ 14 = D ^ 9 := by
    rw [← Real.rpow_natCast (D ^ ((9 : ℝ) / 14)), ← Real.rpow_mul hD0]
    norm_num
  have h2 : (2 : ℝ) ^ (9 * (l - bexp l)) = D ^ 9 := by rw [hD, ← pow_mul, mul_comm]
  apply le_of_pow_le_pow_left₀ (by norm_num : (14 : ℕ) ≠ 0) (by positivity)
  rw [mul_pow, hpow, ← h2]
  simpa [show (3 * 2 ^ 9 : ℝ) = 1536 by norm_num] using h

end Level.Pub

/-! ### 3. Entrywise dyadic rounding to operator-norm promise -/

/-- The operator norm of a complex matrix is at most its Frobenius norm. -/
theorem opNorm_le_fnorm {n : Type*} [Fintype n] [DecidableEq n] (A : Matrix n n ℂ) :
    ‖A‖ ≤ fnorm A := by
  refine opNorm_le_of_sumSq (fnorm_nonneg A) fun v => ?_
  rw [fnorm_sq, Finset.sum_mul]
  refine Finset.sum_le_sum fun i _ => ?_
  have h1 : ‖(A *ᵥ v) i‖ ≤ ∑ j, ‖A i j‖ * ‖v j‖ := by
    simp only [Matrix.mulVec, dotProduct]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => ?_)
    rw [norm_mul]
  have h2 : ‖(A *ᵥ v) i‖ ^ 2 ≤ (∑ j, ‖A i j‖ * ‖v j‖) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) h1 2
  have h3 := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset n)
    (fun j => ‖A i j‖) (fun j => ‖v j‖)
  exact h2.trans h3

namespace Algo

/-- Round a real number `x` to the nearest dyadic rational with denominator `2^e`. -/
noncomputable def roundDy (e : ℕ) (x : ℝ) : Dy :=
  ⟨⌊x * (2 : ℝ) ^ e + 1 / 2⌋, e⟩

lemma roundDy_error (e : ℕ) (x : ℝ) :
    |(roundDy e x).val - x| ≤ (1 / 2 : ℝ) ^ (e + 1) := by
  unfold roundDy Dy.val
  have h2 : (0 : ℝ) < (2 : ℝ) ^ e := by positivity
  have hlo := Int.floor_le (x * (2 : ℝ) ^ e + 1 / 2)
  have hhi := Int.lt_floor_add_one (x * (2 : ℝ) ^ e + 1 / 2)
  have hsub : |(⌊x * (2 : ℝ) ^ e + 1 / 2⌋ : ℝ) - x * (2 : ℝ) ^ e| ≤ 1 / 2 :=
    abs_le.2 ⟨by linarith, by linarith⟩
  have hdiv : (⌊x * (2 : ℝ) ^ e + 1 / 2⌋ : ℝ) / (2 : ℝ) ^ e - x =
      ((⌊x * (2 : ℝ) ^ e + 1 / 2⌋ : ℝ) - x * (2 : ℝ) ^ e) / (2 : ℝ) ^ e := by
    field_simp
  rw [hdiv, abs_div, abs_of_pos h2, div_le_iff₀ h2]
  have hpow : (1 / 2 : ℝ) ^ (e + 1) * (2 : ℝ) ^ e = 1 / 2 := by
    rw [pow_succ, mul_right_comm, ← mul_pow]
    norm_num
  linarith

lemma roundDy_size_le (e : ℕ) {x : ℝ} (hx : |x| ≤ 1) :
    (roundDy e x).size ≤ e + 1 := by
  unfold roundDy Dy.size
  simp only [max_le_iff, le_refl, and_true]
  rw [Nat.size_le]
  have h2 : (0 : ℝ) < (2 : ℝ) ^ e := by positivity
  have hx1 : -1 ≤ x := (abs_le.1 hx).1
  have hx2 : x ≤ 1 := (abs_le.1 hx).2
  have hlo : -((2 : ℤ) ^ e : ℝ) ≤ x * (2 : ℝ) ^ e + 1 / 2 := by
    push_cast; nlinarith
  have hhi : x * (2 : ℝ) ^ e + 1 / 2 < ((2 : ℤ) ^ e + 1 : ℝ) := by
    push_cast; nlinarith
  have hk1 : -((2 : ℤ) ^ e) ≤ ⌊x * (2 : ℝ) ^ e + 1 / 2⌋ := by
    exact Int.le_floor.2 (by exact_mod_cast hlo)
  have hk2 : ⌊x * (2 : ℝ) ^ e + 1 / 2⌋ < (2 : ℤ) ^ e + 1 := by
    exact Int.floor_lt.2 (by exact_mod_cast hhi)
  have habs : (⌊x * (2 : ℝ) ^ e + 1 / 2⌋).natAbs ≤ 2 ^ e := by
    have hk2' : ⌊x * (2 : ℝ) ^ e + 1 / 2⌋ ≤ (2 : ℤ) ^ e := by omega
    have habsZ : |⌊x * (2 : ℝ) ^ e + 1 / 2⌋| ≤ (2 : ℤ) ^ e := abs_le.2 ⟨hk1, hk2'⟩
    have hnat : ((⌊x * (2 : ℝ) ^ e + 1 / 2⌋).natAbs : ℤ) ≤ ((2 ^ e : ℕ) : ℤ) := by
      simpa [Int.natCast_natAbs] using habsZ
    exact_mod_cast hnat
  have hlt : 2 ^ e < 2 ^ (e + 1) := Nat.pow_lt_pow_right (by norm_num) (Nat.lt_succ_self e)
  omega

/-- **Entrywise dyadic rounding for Theorem 2.2**: for `N ≥ 2`, one can round each component of a
unitary `U ∈ U(N)` to precision `ρ / (2 N)` (with `ρ = 2^{-p-6}`) to obtain a complex dyadic matrix
`M : InMat N` of entry bit length at most `p + ⌈log₂ N⌉ + 8` satisfying
`‖M.val − U‖ ≤ ‖M.val − U‖_F ≤ √(2 N²) · (ρ / (2 N))` and `‖M.val − U‖ < ρ`. -/
theorem exists_dyadic_approx_entrywise {N p : ℕ} (hN : 2 ≤ N)
    {U : Matrix (Fin N) (Fin N) ℂ} (hU : U ∈ Matrix.unitaryGroup (Fin N) ℂ) :
    ∃ M : InMat N,
      (∀ i j, |(M i j).re.val - (U i j).re| ≤ (1 / 2 : ℝ) ^ (p + 6) / (2 * N) ∧
        |(M i j).im.val - (U i j).im| ≤ (1 / 2 : ℝ) ^ (p + 6) / (2 * N)) ∧
      ‖M.val - U‖ ≤ fnorm (M.val - U) ∧
      fnorm (M.val - U) ≤ Real.sqrt (2 * (N : ℝ) ^ 2) * ((1 / 2 : ℝ) ^ (p + 6) / (2 * N)) ∧
      ‖M.val - U‖ < (1 / 2 : ℝ) ^ (p + 6) ∧
      M.size ≤ p + Nat.clog 2 N + 8 := by
  set e : ℕ := p + Nat.clog 2 N + 7 with heDef
  let M : InMat N := fun i j => ⟨roundDy e (U i j).re, roundDy e (U i j).im⟩
  have hNpos : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have hclog : (N : ℝ) ≤ (2 : ℝ) ^ Nat.clog 2 N := by
    exact_mod_cast Nat.le_pow_clog (by norm_num : 1 < 2) N
  have hstep : (1 / 2 : ℝ) ^ (e + 1) ≤ (1 / 2 : ℝ) ^ (p + 6) / (2 * N) := by
    have hpow : (1 / 2 : ℝ) ^ (e + 1) =
        (1 / 2 : ℝ) ^ (p + 6) / (2 * (2 : ℝ) ^ (Nat.clog 2 N + 1)) := by
      rw [heDef]
      have h1 : p + Nat.clog 2 N + 7 + 1 = (p + 6) + (Nat.clog 2 N + 2) := by omega
      rw [h1, pow_add]
      have h2 : (1 / 2 : ℝ) ^ (Nat.clog 2 N + 2) =
          1 / (2 * (2 : ℝ) ^ (Nat.clog 2 N + 1)) := by
        rw [_root_.one_div_pow, pow_succ, mul_comm ((2 : ℝ) ^ (Nat.clog 2 N + 1)) 2]
      rw [h2, mul_one_div]
    rw [hpow]
    refine div_le_div_of_nonneg_left (by positivity) (by positivity) ?_
    have h2 : (N : ℝ) ≤ (2 : ℝ) ^ (Nat.clog 2 N + 1) := by
      rw [pow_succ]; linarith
    linarith
  have hentry : ∀ i j, |(M i j).re.val - (U i j).re| ≤ (1 / 2 : ℝ) ^ (p + 6) / (2 * N) ∧
      |(M i j).im.val - (U i j).im| ≤ (1 / 2 : ℝ) ^ (p + 6) / (2 * N) := fun i j =>
    ⟨(roundDy_error e (U i j).re).trans hstep, (roundDy_error e (U i j).im).trans hstep⟩
  have hop : ‖M.val - U‖ ≤ fnorm (M.val - U) := opNorm_le_fnorm (M.val - U)
  set δ : ℝ := (1 / 2 : ℝ) ^ (p + 6) / (2 * N) with hδ
  have hδ0 : 0 ≤ δ := by positivity
  have hfrobSq : fnorm (M.val - U) ^ 2 ≤ 2 * (N : ℝ) ^ 2 * δ ^ 2 := by
    rw [fnorm_sq]
    have hcell : ∀ i j : Fin N, ‖(M.val - U) i j‖ ^ 2 ≤ 2 * δ ^ 2 := fun i j => by
      obtain ⟨hre, him⟩ := hentry i j
      rw [Complex.sq_norm, Complex.normSq_apply]
      have h1 : ((M.val - U) i j).re = (M i j).re.val - (U i j).re := rfl
      have h2 : ((M.val - U) i j).im = (M i j).im.val - (U i j).im := rfl
      rw [h1, h2]
      have hr2 : ((M i j).re.val - (U i j).re) ^ 2 ≤ δ ^ 2 := by
        rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hre 2
      have hi2 : ((M i j).im.val - (U i j).im) ^ 2 ≤ δ ^ 2 := by
        rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) him 2
      nlinarith
    calc ∑ i : Fin N, ∑ j : Fin N, ‖(M.val - U) i j‖ ^ 2
        ≤ ∑ _i : Fin N, ∑ _j : Fin N, (2 * δ ^ 2) :=
          Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => hcell i j
      _ = 2 * (N : ℝ) ^ 2 * δ ^ 2 := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          ring
  have hfrob : fnorm (M.val - U) ≤ Real.sqrt (2 * (N : ℝ) ^ 2) * δ := by
    have hrhs0 : 0 ≤ Real.sqrt (2 * (N : ℝ) ^ 2) * δ := by positivity
    refine (pow_le_pow_iff_left₀ (fnorm_nonneg _) hrhs0 two_ne_zero).1 ?_
    rw [mul_pow, Real.sq_sqrt (by positivity)]
    exact hfrobSq
  have hstrict : Real.sqrt (2 * (N : ℝ) ^ 2) * δ < (1 / 2 : ℝ) ^ (p + 6) := by
    have hsq : (Real.sqrt (2 * (N : ℝ) ^ 2) * δ) ^ 2 < ((1 / 2 : ℝ) ^ (p + 6)) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (by positivity), hδ, div_pow, mul_pow]
      have hρpos : (0 : ℝ) < ((1 / 2 : ℝ) ^ (p + 6)) ^ 2 := by positivity
      have heq : 2 * (N : ℝ) ^ 2 * (((1 / 2 : ℝ) ^ (p + 6)) ^ 2 / (2 ^ 2 * (N : ℝ) ^ 2)) =
          ((1 / 2 : ℝ) ^ (p + 6)) ^ 2 / 2 := by
        field_simp
      rw [heq]
      linarith
    exact (sq_lt_sq₀ (by positivity) (by positivity)).1 hsq
  have hsize : M.size ≤ p + Nat.clog 2 N + 8 := by
    unfold InMat.size
    refine Finset.sup_le fun ij _ => ?_
    have hle1 : ‖U ij.1 ij.2‖ ≤ 1 :=
      (norm_entry_le U ij.1 ij.2).trans (opNorm_le_one_of_unitary hU)
    have hre1 : |(U ij.1 ij.2).re| ≤ 1 := (Complex.abs_re_le_norm _).trans hle1
    have him1 : |(U ij.1 ij.2).im| ≤ 1 := (Complex.abs_im_le_norm _).trans hle1
    show max (roundDy e (U ij.1 ij.2).re).size (roundDy e (U ij.1 ij.2).im).size ≤
      p + Nat.clog 2 N + 8
    exact max_le (roundDy_size_le e hre1) (roundDy_size_le e him1)
  exact ⟨M, hentry, hop, hfrob, lt_of_le_of_lt (hop.trans hfrob) hstrict, hsize⟩

/-! ### 4. Cap-monotone path-prefix coherence for `Algo.compile` -/

namespace Rnd

lemma runBits_retry_mono {β : Type} (draw : Rnd β) (acc : β → Bool) :
    ∀ {m m' : ℕ} {ω : List Bool} {b : β} {c : ℕ} {rest : List Bool},
      m ≤ m' →
      runBits (retry draw acc m) ω = some (some b, c, rest) →
      runBits (retry draw acc m') ω = some (some b, c, rest)
  | 0, _, _, _, _, _, _, h => by simp [retry] at h
  | m + 1, m', ω, b, c, rest, hle, h => by
    obtain ⟨m'', rfl⟩ : ∃ m'', m' = m'' + 1 := ⟨m' - 1, by omega⟩
    simp only [retry, runBits_bind] at h ⊢
    cases hd : runBits draw ω with
    | none => rw [hd] at h; simp at h
    | some y =>
      obtain ⟨b₁, c₁, ω₁⟩ := y
      rw [hd] at h
      simp only [Option.bind_some] at h ⊢
      by_cases hacc : acc b₁ = true
      · rw [if_pos hacc] at h ⊢
        exact h
      · rw [if_neg hacc] at h ⊢
        cases hr : runBits (retry draw acc m) ω₁ with
        | none => rw [hr] at h; simp at h
        | some z =>
          obtain ⟨o₂, c₂, ω₂⟩ := z
          rw [hr] at h
          simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
          obtain ⟨rfl, rfl, rfl⟩ := h
          rw [runBits_retry_mono draw acc (by omega : m ≤ m'') hr]
          rfl

lemma runBits_piFin_mono {β : Type} :
    ∀ (n : ℕ) (rs₁ rs₂ : Fin n → Rnd (Option β))
      (hmono : ∀ i ω b c rest,
        runBits (rs₁ i) ω = some (some b, c, rest) →
        runBits (rs₂ i) ω = some (some b, c, rest))
      {ω : List Bool} {ch : Fin n → Option β} {f : Fin n → β} {c : ℕ} {rest : List Bool},
      (∀ i, ch i = some (f i)) →
      runBits (piFin n rs₁) ω = some (ch, c, rest) →
      runBits (piFin n rs₂) ω = some (ch, c, rest)
  | 0, _, _, _, _, _, _, _, _, _, h => h
  | n + 1, rs₁, rs₂, hmono, ω, ch, f, c, rest, hch, h => by
    simp only [piFin, runBits_bind] at h ⊢
    cases h0 : runBits (rs₁ 0) ω with
    | none => rw [h0] at h; simp at h
    | some y₀ =>
      obtain ⟨b₀, c₀, ω₀⟩ := y₀
      rw [h0] at h
      simp only [Option.bind_some] at h
      cases h1 : runBits (piFin n fun i => rs₁ i.succ) ω₀ with
      | none => rw [h1] at h; simp at h
      | some y₁ =>
        obtain ⟨x₁, c₁, ω₁⟩ := y₁
        rw [h1] at h
        simp only [Option.bind_some, runBits_ret, Option.map_some, Option.some.injEq,
          Prod.mk.injEq] at h
        obtain ⟨hcons, hc, hrest⟩ := h
        have hb0 : b₀ = some (f 0) := by
          have := congrFun hcons 0
          simpa [hch 0] using this
        have hx1 : ∀ i : Fin n, x₁ i = some (f i.succ) := fun i => by
          have := congrFun hcons i.succ
          simpa [hch i.succ] using this
        rw [hb0] at h0
        rw [hmono 0 ω (f 0) c₀ ω₀ h0]
        simp only [Option.bind_some]
        rw [runBits_piFin_mono n (fun i => rs₁ i.succ) (fun i => rs₂ i.succ)
          (fun i => hmono i.succ) hx1 h1]
        simp only [Option.bind_some, runBits_ret, Option.map_some, Option.some.injEq, Prod.mk.injEq]
        exact ⟨by rw [← hb0]; exact hcons, hc, hrest⟩

lemma runBits_piR_mono {ι β : Type} [Fintype ι] [Rk ι] (rs₁ rs₂ : ι → Rnd (Option β))
    (hmono : ∀ i ω b c rest,
      runBits (rs₁ i) ω = some (some b, c, rest) →
      runBits (rs₂ i) ω = some (some b, c, rest))
    {ω : List Bool} {ch : ι → Option β} {f : ι → β} {c : ℕ} {rest : List Bool}
    (hch : ∀ i, ch i = some (f i))
    (h : runBits (piR rs₁) ω = some (ch, c, rest)) :
    runBits (piR rs₂) ω = some (ch, c, rest) := by
  unfold piR at h ⊢
  rw [runBits_bind] at h ⊢
  cases hp : runBits (piFin (Fintype.card ι) fun k =>
      rs₁ ((Rk.eqvOfCard (α := ι) Rk.card_eq_fintypeCard).symm k)) ω with
  | none => rw [hp] at h; simp at h
  | some y =>
    obtain ⟨x, c₁, ω₁⟩ := y
    rw [hp] at h
    simp only [Option.bind_some, runBits_ret, Option.map_some, Option.some.injEq,
      Prod.mk.injEq] at h
    obtain ⟨hfun, hc, hrest⟩ := h
    have hx : ∀ k : Fin (Fintype.card ι),
        x k = some (f ((Rk.eqvOfCard (α := ι) Rk.card_eq_fintypeCard).symm k)) := fun k => by
      have := congrFun hfun ((Rk.eqvOfCard (α := ι) Rk.card_eq_fintypeCard).symm k)
      simpa [hch] using this
    rw [runBits_piFin_mono (Fintype.card ι) _ _ (fun k => hmono _) hx hp]
    simp only [Option.bind_some, runBits_ret, Option.map_some, Option.some.injEq, Prod.mk.injEq]
    exact ⟨hfun, hc, hrest⟩

end Rnd

section CapCoherence

open Round Sec5

theorem runBits_search_mono {l : ℕ} (hl : 4095 ≤ l) (F : SeedFamily l)
    (tc : ∀ h, Mat (shp l) (h + 1) → SeedPair F h → ℕ) {m m' : ℕ} (hle : m ≤ m') :
    ∀ (h : ℕ) (A : Mat (shp l) h) {ω : List Bool} {S : STree F h} {c : ℕ} {rest : List Bool},
      Rnd.runBits (search hl F tc m h A) ω = some (some S, c, rest) →
      Rnd.runBits (search hl F tc m' h A) ω = some (some S, c, rest)
  | 0, _, _, _, _, _, h => h
  | h + 1, A, ω, S, c, rest, hrun => by
    simp only [search, Rnd.runBits_bind] at hrun ⊢
    cases hr : Rnd.runBits (Rnd.retry (nodeDraw F tc h A) (fun sd => bdec (NodeOK hl F A sd)) m) ω with
    | none => rw [hr] at hrun; simp at hrun
    | some y₁ =>
      obtain ⟨o₁, c₁, ω₁⟩ := y₁
      rw [hr] at hrun
      simp only [Option.bind_some] at hrun
      cases o₁ with
      | none => simp at hrun
      | some sd =>
        rw [Rnd.runBits_retry_mono _ _ hle hr]
        simp only [Option.bind_some, Rnd.runBits_bind] at hrun ⊢
        cases hch : Rnd.runBits (Rnd.piR fun c =>
            search hl F tc m h (tgt (alS l) (nodeT hl sd) A c)) ω₁ with
        | none => rw [hch] at hrun; simp at hrun
        | some y₂ =>
          obtain ⟨ch, c₂, ω₂⟩ := y₂
          rw [hch] at hrun
          simp only [Option.bind_some, Rnd.runBits_ret, Option.map_some, Option.some.injEq,
            Prod.mk.injEq] at hrun
          obtain ⟨hmap, hc, hrest⟩ := hrun
          cases hall : allSome ch with
          | none => rw [hall] at hmap; simp at hmap
          | some f =>
            rw [Rnd.runBits_piR_mono _ _ (fun cell _ _ _ _ => runBits_search_mono hl F tc hle h _)
              (allSome_eq_some hall) hch]
            simp only [Option.bind_some, Rnd.runBits_ret, Option.map_some, Option.some.injEq,
              Prod.mk.injEq]
            exact ⟨by simpa using hmap, hc, hrest⟩

theorem runBits_rootLoop_mono {l : ℕ} (hl : 4095 ≤ l) (F : SeedFamily l)
    (ac : STree F (Depth.kk l + 1) → Mat (shp l) (Depth.kk l + 1) →
      Om (shp l) (Depth.kk l + 1) → ℕ)
    {m m' : ℕ} (hle : m ≤ m') (S : STree F (Depth.kk l + 1)) (A : Mat (shp l) (Depth.kk l + 1))
    {ω : List Bool} {x : Om (shp l) (Depth.kk l + 1)} {c : ℕ} {rest : List Bool}
    (hrun : Rnd.runBits (rootLoop hl F ac m S A) ω = some (some x, c, rest)) :
    Rnd.runBits (rootLoop hl F ac m' S A) ω = some (some x, c, rest) :=
  Rnd.runBits_retry_mono _ _ hle hrun

theorem runBits_stage_mono {l : ℕ} (hl : 4095 ≤ l) (F : SeedFamily l)
    (tc : ∀ h, Mat (shp l) (h + 1) → SeedPair F h → ℕ)
    (ac : STree F (Depth.kk l + 1) → Mat (shp l) (Depth.kk l + 1) →
      Om (shp l) (Depth.kk l + 1) → ℕ)
    {m m' : ℕ} (hle : m ≤ m') (A : Mat (shp l) (Depth.kk l + 1))
    {ω : List Bool} {d : FDesc F (Depth.kk l + 1)} {c : ℕ} {rest : List Bool}
    (hrun : Rnd.runBits (stage hl F tc ac m A) ω = some (some d, c, rest)) :
    Rnd.runBits (stage hl F tc ac m' A) ω = some (some d, c, rest) := by
  simp only [stage, Rnd.runBits_bind] at hrun ⊢
  cases hs : Rnd.runBits (search hl F tc m (Depth.kk l + 1) A) ω with
  | none => rw [hs] at hrun; simp at hrun
  | some y₁ =>
    obtain ⟨o₁, c₁, ω₁⟩ := y₁
    rw [hs] at hrun
    simp only [Option.bind_some] at hrun
    cases o₁ with
    | none => simp at hrun
    | some S =>
      rw [runBits_search_mono hl F tc hle (Depth.kk l + 1) A hs]
      simp only [Option.bind_some, Rnd.runBits_bind] at hrun ⊢
      cases hr : Rnd.runBits (rootLoop hl F ac m S A) ω₁ with
      | none => rw [hr] at hrun; simp at hrun
      | some y₂ =>
        obtain ⟨o₂, c₂, ω₂⟩ := y₂
        rw [hr] at hrun
        simp only [Option.bind_some] at hrun
        cases o₂ with
        | none => simp at hrun
        | some x =>
          rw [runBits_rootLoop_mono hl F ac hle S A hr]
          exact hrun

theorem runBits_stages_mono {l : ℕ} (hl : 4095 ≤ l) (F : SeedFamily l)
    (tc : ∀ h, Mat (shp l) (h + 1) → SeedPair F h → ℕ)
    (ac : STree F (Depth.kk l + 1) → Mat (shp l) (Depth.kk l + 1) →
      Om (shp l) (Depth.kk l + 1) → ℕ)
    (rc : Mat (shp l) (Depth.kk l + 1) → FDesc F (Depth.kk l + 1) → ℕ)
    {m m' : ℕ} (hle : m ≤ m') :
    ∀ (P : ℕ) (A : Mat (shp l) (Depth.kk l + 1)) {ω : List Bool}
      {xs : List (FDesc F (Depth.kk l + 1))} {c : ℕ} {rest : List Bool},
      Rnd.runBits (stages hl F tc ac rc m P A) ω = some (some xs, c, rest) →
      Rnd.runBits (stages hl F tc ac rc m' P A) ω = some (some xs, c, rest)
  | 0, _, _, _, _, _, h => h
  | P + 1, A, ω, xs, c, rest, hrun => by
    simp only [stages, Rnd.runBits_bind] at hrun ⊢
    cases hst : Rnd.runBits (stage hl F tc ac m A) ω with
    | none => rw [hst] at hrun; simp at hrun
    | some y₁ =>
      obtain ⟨o₁, c₁, ω₁⟩ := y₁
      rw [hst] at hrun
      simp only [Option.bind_some] at hrun
      cases o₁ with
      | none => simp at hrun
      | some x =>
        rw [runBits_stage_mono hl F tc ac hle A hst]
        simp only [Option.bind_some, Rnd.runBits_tick, Rnd.runBits_bind] at hrun ⊢
        cases hrem : Rnd.runBits (stages hl F tc ac rc m P (nextT hl F A x)) ω₁ with
        | none => rw [hrem] at hrun; simp at hrun
        | some y₂ =>
          obtain ⟨o₂, c₂, ω₂⟩ := y₂
          rw [hrem] at hrun
          simp only [Option.bind_some, Rnd.runBits_ret, Option.map_some, Option.some.injEq,
            Prod.mk.injEq] at hrun
          obtain ⟨hmap, hc, hrest⟩ := hrun
          cases o₂ with
          | none => simp at hmap
          | some ys =>
            rw [runBits_stages_mono hl F tc ac rc hle P (nextT hl F A x) hrem]
            simp only [Option.bind_some, Rnd.runBits_ret, Option.map_some, Option.some.injEq,
              Prod.mk.injEq]
            exact ⟨by simpa using hmap, hc, hrest⟩

/-- **Cap-monotone path-prefix coherence of `Algo.compile`**: every bit-stream run succeeding
under cap `m` succeeds under every larger cap `m' ≥ m` with the identical output description,
total bit cost, and unread coin bits. -/
theorem runBits_compile_mono (N p : ℕ) (M : InMat N) {m m' : ℕ} (hle : m ≤ m')
    {ω : List Bool} {o : Out N} {c : ℕ} {rest : List Bool}
    (hrun : Rnd.runBits (compile N p M m) ω = some (some o, c, rest)) :
    Rnd.runBits (compile N p M m') ω = some (some o, c, rest) := by
  simp only [compile, Rnd.runBits_tick, Rnd.runBits_bind] at hrun ⊢
  cases hst : Rnd.runBits (stages (hlN N) (walshFam _)
      (tcC (hlN N) (Er (Fintype.card (Fin (Upper.qOf N))) p M.size))
      (acC (hlN N) (Er (Fintype.card (Fin (Upper.qOf N))) p M.size))
      (rcC (Er (Fintype.card (Fin (Upper.qOf N))) p M.size)) m (2 ^ (Upper.kOf p + 1))
      (trI (Fin (Upper.qOf N)) (hlN N) (initT p (ctil p) M.val))) ω with
  | none => rw [hst] at hrun; simp at hrun
  | some y =>
    obtain ⟨o₁, c₁, ω₁⟩ := y
    rw [hst] at hrun
    simp only [Option.bind_some, Rnd.runBits_ret, Option.map_some, Option.some.injEq,
      Prod.mk.injEq] at hrun
    obtain ⟨hmap, hc, hrest⟩ := hrun
    cases o₁ with
    | none => simp at hmap
    | some xs =>
      rw [runBits_stages_mono _ _ _ _ _ hle _ _ hst]
      simp only [Option.bind_some, Rnd.runBits_ret, Option.map_some, Option.some.injEq,
        Prod.mk.injEq]
      exact ⟨by simpa using hmap, hc, hrest⟩

/-- **Coherent `CompileSpec`**: strengthens `CompileSpec` with cap-monotone path-prefix
coherence across round caps `m ≤ m'`, ensuring the capped runs `{alg N p M m}_m` form
truncations of one Las Vegas procedure. -/
def CompileSpecCoherent (alg : Alg) : Prop :=
  CompileSpec alg ∧
    ∀ (N p : ℕ) (M : InMat N) {m m' : ℕ} {ω : List Bool} {o : Out N} {c : ℕ} {rest : List Bool},
      m ≤ m' →
      Rnd.runBits (alg N p M m) ω = some (some o, c, rest) →
      Rnd.runBits (alg N p M m') ω = some (some o, c, rest)

end CapCoherence

end Algo

/-- The compiler `Algo.compile` satisfies `CompileSpec` (the cost, failure and soundness bounds of
Theorem 2.2 for each cap, in charged operations), and its capped runs agree: a run that returns
under one cap returns the same output, at the same cost, under every larger cap. The classical
computation during an execution of the circuit is not part of this statement. -/
theorem compileSpecCoherent_compile : Algo.CompileSpecCoherent Algo.compile :=
  ⟨compileSpec_compile, fun N p M _ _ _ _ _ _ hle hrun =>
    Algo.runBits_compile_mono N p M hle hrun⟩

end Graded
