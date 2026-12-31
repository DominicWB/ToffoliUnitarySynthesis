import GradedSynthesis.Closures.CorrectionsMachine.SuccessiveCorrections
import GradedSynthesis.Closures.SuppliedListMachine.SelectionMachine

/-!
# Compiling the programs found for the successive corrections

Proposition 8.2(i) finds the programs of `m` successive corrections, and Proposition 8.2(ii)
compiles a given list of programs. The programs that the search returns are well formed, so the
second part applies to the list that the first part returns, for every output of positive
probability. We state both parts together for the bit machine of Theorem 2.2.
-/

open Matrix
open Graded.BitWhile Graded.CompileV3
open scoped Matrix.Norms.L2Operator

namespace Graded.Paper.CorrectionsMachine

open SuppliedListMachine (Registers Numbering Compiles)

/-- **Proposition 8.2 on the bit machine, parts (i) and (ii) together.** There are one program `s`
with random bits, one deterministic program `a` and one deterministic evaluator `e` such that the
following holds for every `q ≥ 4095`, with `d = 2 ^ q`, every number `m ≥ 1` of corrections and
every complex dyadic `d × d` matrix `R₀` with `‖R₀‖ ≤ 2⁻¹⁰`:

* `s` halts with probability one, in an expected number of bit operations polynomial in `d`, `m`
  and the maximum bit length of `R₀`, and every output of positive probability consists of the
  programs `ω_j`, their exact clean blocks and the targets of the `m` successive corrections;
* for each such output, every number `k` of control qubits and every table `μ` of modes, `a`
  compiles the list of the returned programs `ω_j` and `e` computes the corrections during
  execution, with all the guarantees of `Compiles`. -/
theorem returned_list_machine :
    ∃ (s : RandomProg) (κ₀ : ℕ) (a e : DetProg) (κ : ℕ) (C : ℝ) (T : ℕ → ℕ → ℕ → ℕ)
      (ctl : ℕ → ℕ → ℕ) (num : ∀ q m k, Registers q m k ⊕ Fin (T q m k) →
        Fin (Fintype.card (Registers q m k ⊕ Fin (T q m k)))),
      0 < C ∧ (∀ q m k, Numbering (ctl q m) (num q m k)) ∧
      ∀ (q m : ℕ) (R₀ : DyadicMat (2 ^ q)), 4095 ≤ q → 1 ≤ m → ‖R₀.toMat‖ ≤ (2⁻¹ : ℝ) ^ 10 →
        let inp := inputVal q m R₀
        termProb s inp = 1 ∧
        expectedCost s inp ≤ (polyBd κ₀ (2 ^ q + m + R₀.maxBitLen) : ENNReal) ∧
        ∀ y : Val, 0 < haltProb s inp y →
          y.bitLen ≤ polyBd κ₀ (2 ^ q + m + R₀.maxBitLen) ∧
          ∃ (ω : Fin m → Program q) (B : Fin m → DyadicMat (2 ^ q))
            (R : Fin (m + 1) → DyadicMat (2 ^ q)),
            y = outputVal ω B (fun j => R j.succ) ∧ R 0 = R₀ ∧
            (∀ j : Fin m,
              Algo.X.WFDesc _ (ω j) ∧ (B j).toOpFin q = cleanBlock (ω j) ∧
              ‖(R j.castSucc).toMat - (B j).toMat‖ ≤ (2⁻¹ : ℝ) ^ 10 / 4 ∧
              (R j.succ).toMat = (2 : ℂ) • ((R j.castSucc).toMat - (B j).toMat)) ∧
            ∀ (k : ℕ) (μ : Fin m → Bits (Fin k) → Bits (Fin 2)),
              ∃ (B' : Fin m → DyadicMat (2 ^ q))
                (D : CircuitDesc (Registers q m k ⊕ Fin (T q m k))),
                Compiles a e (ctl q m) (num q m k) (polyBd κ (2 ^ q + m + 2 ^ k)) (C * 2 ^ k) ω μ
                  B' D := by
  obtain ⟨s, κ₀, hs⟩ := successive_corrections_machine
  obtain ⟨a, e, κ, C, T, ctl, num, hC, hnum, h⟩ := SuppliedListMachine.selection_machine
  refine ⟨s, κ₀, a, e, κ, C, T, ctl, num, hC, hnum, fun q m R₀ hq hm h₀ => ?_⟩
  obtain ⟨h1, h2, h3⟩ := hs q m R₀ hq h₀
  refine ⟨h1, h2, fun y hy => ?_⟩
  obtain ⟨hb, ω, B, R, hy', hR, hj⟩ := h3 y hy
  exact ⟨hb, ω, B, R, hy', hR, hj, fun k μ => h q m k hq hm ω (fun j => (hj j).1) μ⟩

end Graded.Paper.CorrectionsMachine
