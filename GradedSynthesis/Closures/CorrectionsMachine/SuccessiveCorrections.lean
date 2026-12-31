import GradedSynthesis.Closures.CorrectionsMachine.Loop

/-!
# Proposition 8.2(i) on a finite bit machine

Proposition 8.2(i): from a complex dyadic matrix `R₀` of dimension `d ≥ 2 ^ 4095` with
`‖R₀‖ ≤ 2⁻¹⁰` the classical algorithm finds `m` programs, their exact clean blocks and the targets
of the successive corrections, in an expected number of bit operations polynomial in `d`, `m` and
the maximum bit length of the input. We prove this for one program with random bits on the bit
machine of Theorem 2.2 (`successive_corrections_machine`). For one target this is the first
sentence of Proposition 3.1(iii) (`one_target_machine`). In both cases every program that the search
returns is well formed, so the programs can be used in the list of Proposition 8.2(ii).
-/

open Matrix
open Graded.BitWhile Graded.CompileV3
open scoped Matrix.Norms.L2Operator

namespace Graded.Paper.CorrectionsMachine

/-- Proposition 8.2(i) for any search for a single program that satisfies `CompiledSingleProg` and
returns only well-formed programs. -/
theorem successive_corrections_of_search (SP : CompiledSingleProg) (hSP : ReturnsWellFormed SP) :
    ∃ k : ℕ, ∀ (q m : ℕ) (R₀ : DyadicMat (2 ^ q)), 4095 ≤ q →
      ‖R₀.toMat‖ ≤ (2⁻¹ : ℝ) ^ 10 →
      let inp := inputVal q m R₀
      termProb (progCorrections SP) inp = 1 ∧
      expectedCost (progCorrections SP) inp ≤
        (polyBd k (2 ^ q + m + R₀.maxBitLen) : ENNReal) ∧
      ∀ y : Val, 0 < haltProb (progCorrections SP) inp y →
        y.bitLen ≤ polyBd k (2 ^ q + m + R₀.maxBitLen) ∧
        ∃ (ω : Fin m → Program q) (B : Fin m → DyadicMat (2 ^ q))
          (R : Fin (m + 1) → DyadicMat (2 ^ q)),
          y = outputVal ω B (fun j => R j.succ) ∧ R 0 = R₀ ∧
          ∀ j : Fin m,
            Algo.X.WFDesc _ (ω j) ∧ (B j).toOpFin q = cleanBlock (ω j) ∧
            ‖(R j.castSucc).toMat - (B j).toMat‖ ≤ (2⁻¹ : ℝ) ^ 10 / 4 ∧
            (R j.succ).toMat = (2 : ℂ) • ((R j.castSucc).toMat - (B j).toMat) := by
  obtain ⟨k, hk⟩ := small_total SP
  refine ⟨k, fun q m R₀ hq h₀ => ?_⟩
  have hT : totalBound SP q m R₀.maxBitLen ≤ polyBd k (2 ^ q + m + R₀.maxBitLen) :=
    hk ⟨(q, m, R₀.maxBitLen), hq⟩
  obtain ⟨h1, h2, h3⟩ := lvSpec_to_endpoint (inp := inputVal q m R₀)
    (progCorrections_spec SP hSP (m := m) hq h₀) rfl (Nat.cast_le.2 hT)
  refine ⟨h1, h2, fun y hy => ?_⟩
  obtain ⟨e, ⟨ω, B, R, hC, he, hb⟩, -, rfl⟩ := h3 y hy
  refine ⟨hb.trans hT, fun j => ω j, fun j => B j, fun j => R j, he, hC.zero, fun j => ?_⟩
  refine ⟨hC.wellFormed j j.2, hC.block j j.2, ?_, ?_⟩
  · rw [norm_sub_rev]
    exact hC.close j j.2
  · rw [← residStepD_toMat]
    exact congrArg _ (hC.next j j.2)

/-- **Proposition 8.2(i) on the bit machine.** There are one program `a` with random bits and one
exponent `k` such that the following holds for every `q ≥ 4095`, with `d = 2 ^ q`, every number `m`
of corrections and every complex dyadic `d × d` matrix `R₀` with `‖R₀‖ ≤ c`, `c = 2⁻¹⁰`. On the
input `q`, `m` and the entries of `R₀`:

* `a` halts with probability one, and its expected number of bit operations is at most
  `(d + m + R₀.maxBitLen + 2) ^ k`, where `R₀.maxBitLen` is the maximum bit length of the input
  numerators and denominators. This includes the reading of the input and the writing of the
  output, which has at most the same number of bits;
* every output that has a positive probability consists of `m` programs `ω_j` of the family in
  dimension `d`, their clean blocks `B_j` and targets `R_1, …, R_m`. Every `ω_j` is well formed, so
  the list of the `ω_j` can be used in Proposition 8.2(ii). All the `B_j` and `R_j` are complex
  dyadic. Each `B_j` is exactly `J₀† V_(ω_j) J₀`, and for `0 ≤ j < m` `‖R_j - B_j‖ ≤ c / 4` and
  `R_(j+1) = 2 (R_j - B_j)`. -/
theorem successive_corrections_machine :
    ∃ (a : RandomProg) (k : ℕ), ∀ (q m : ℕ) (R₀ : DyadicMat (2 ^ q)), 4095 ≤ q →
      ‖R₀.toMat‖ ≤ (2⁻¹ : ℝ) ^ 10 →
      let inp := inputVal q m R₀
      termProb a inp = 1 ∧
      expectedCost a inp ≤ (polyBd k (2 ^ q + m + R₀.maxBitLen) : ENNReal) ∧
      ∀ y : Val, 0 < haltProb a inp y →
        y.bitLen ≤ polyBd k (2 ^ q + m + R₀.maxBitLen) ∧
        ∃ (ω : Fin m → Program q) (B : Fin m → DyadicMat (2 ^ q))
          (R : Fin (m + 1) → DyadicMat (2 ^ q)),
          y = outputVal ω B (fun j => R j.succ) ∧ R 0 = R₀ ∧
          ∀ j : Fin m,
            Algo.X.WFDesc _ (ω j) ∧ (B j).toOpFin q = cleanBlock (ω j) ∧
            ‖(R j.castSucc).toMat - (B j).toMat‖ ≤ (2⁻¹ : ℝ) ^ 10 / 4 ∧
            (R j.succ).toMat = (2 : ℂ) • ((R j.castSucc).toMat - (B j).toMat) :=
  ⟨progCorrections compiledSingleProg_proved,
    successive_corrections_of_search compiledSingleProg_proved compiledSingleProg_wellFormed⟩

/-- **The first sentence of Proposition 3.1(iii) on the bit machine.** There are one program `a`
with random bits and one exponent `k` such that for every `q ≥ 4095`, with `d = 2 ^ q`, and every
complex dyadic `d × d` matrix `A` with `‖A‖ ≤ 2⁻¹⁰`: `a` halts with probability one, its expected
number of bit operations is at most `(d + A.maxBitLen + 2) ^ k`, and every output consists of a
well-formed program `ω` of the family and its exact clean block `B`, a complex dyadic matrix with
`‖B - A‖ ≤ 2⁻¹⁰/4`. -/
theorem one_target_machine :
    ∃ (a : RandomProg) (k : ℕ), ∀ (q : ℕ) (A : DyadicMat (2 ^ q)), 4095 ≤ q →
      ‖A.toMat‖ ≤ (2⁻¹ : ℝ) ^ 10 →
      let inp := progInputVal q A
      termProb a inp = 1 ∧
      expectedCost a inp ≤ (polyBd k (2 ^ q + A.maxBitLen) : ENNReal) ∧
      ∀ y : Val, 0 < haltProb a inp y →
        ∃ (ω : Program q) (B : DyadicMat (2 ^ q)),
          y = progOutputVal ω B ∧ Algo.X.WFDesc _ ω ∧ B.toOpFin q = cleanBlock ω ∧
          ‖B.toMat - A.toMat‖ ≤ (2⁻¹ : ℝ) ^ 10 / 4 := by
  refine ⟨compiledSingleProg_proved.prog, compiledSingleProg_proved.k_sp, fun q A hq hA => ?_⟩
  obtain ⟨h1, h2, h3⟩ := compiledSingleProg_proved.spec q hq A hA
  refine ⟨h1, h2, fun y hy => ?_⟩
  obtain ⟨ω, B, rfl, hB, hA', -⟩ := h3 y hy
  exact ⟨ω, B, rfl, compiledSingleProg_wellFormed q A hq hA ω B hy, hB, hA'⟩

end Graded.Paper.CorrectionsMachine
