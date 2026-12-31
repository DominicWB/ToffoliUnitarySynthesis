import GradedSynthesis.Bank.Packing
import GradedSynthesis.Bank.ScatterO
import GradedSynthesis.Bank.Batch

/-!
# A bank and its routing data for the same packed parent (Lemma 6.2)

`Bank.exists_routed_bank`: for `h ≤ Q^{1-θ}` with `Q = √(Mh) ≥ Q₀`, there are a bank size `R`
with `Q ≤ R ≤ (1 + A Q^{-γ}) Q`, a bank `m` (`IsBank`: the `h` tiles of every group occupy
distinct blocks, and two groups never share a cross term) and a routing graph `rt` that passes
the routing tests of that bank (`BatchW.Tests`, from Hall's condition by `BatchW.tests_of_hall`),
with at most `C R` shared routing ancillas (`BatchW.ancN`). The ancilla bound controls the lengths
of the bank preparation (`Bank.BatchW.length_pre_le`).

This is an existence statement: the bank comes from the counting argument of Lemma 6.2
(`exists_bank_sharp`) and the graph from the routing clause of Lemma 6.2, as formalised by
the scatter construction `Bank.exists_router_scatter`. A deterministic classical procedure that
generates the bank and the routing settings is a separate statement and is not claimed here.
-/

namespace Graded.Bank

/-- **A bank and a routing graph that passes its tests**, with a linear number of routing
ancillas. -/
theorem exists_routed_bank (θ : ℝ) (hθ0 : 0 < θ) (hθ1 : θ < 1) :
    ∃ (Q₀ γ A : ℝ) (C : ℕ), 0 < γ ∧ 0 < A ∧
      ∀ M h : ℕ, 0 < M → 0 < h →
        Q₀ ≤ Real.sqrt ((M : ℝ) * h) →
        (h : ℝ) ≤ Real.sqrt ((M : ℝ) * h) ^ (1 - θ) →
        ∃ (R : ℕ) (m : Fin M → Fin h → Fin R × Fin R) (rt : Router R h),
          Real.sqrt ((M : ℝ) * h) ≤ R ∧
          (R : ℝ) ≤ (1 + A * Real.sqrt ((M : ℝ) * h) ^ (-γ)) * Real.sqrt ((M : ℝ) * h) ∧
          IsBank m ∧ BatchW.Tests m rt ∧ BatchW.ancN rt.k R ≤ C * R := by
  obtain ⟨Q₀, γ, A, hγ, hA, hb⟩ := exists_bank_sharp θ hθ0 hθ1
  obtain ⟨C, hr⟩ := exists_router_scatter hθ0 hθ1
  refine ⟨max Q₀ 1, γ, A, 2 * C, hγ, hA, ?_⟩
  intro M h hM hh hQ hhQ
  obtain ⟨R, hQR, hR, -, m, hm⟩ :=
    hb M h hM hh (le_trans (le_max_left _ _) hQ) (log_cond_of_le hM hh hhQ)
  have hR1 : (1 : ℝ) ≤ R := le_trans (le_max_right _ _) (le_trans hQ hQR)
  have hRnat : 1 ≤ R := by exact_mod_cast hR1
  have hhR : (h : ℝ) ≤ (R : ℝ) ^ (1 - θ) :=
    hhQ.trans (Real.rpow_le_rpow (Real.sqrt_nonneg _) hQR (by linarith))
  obtain ⟨rt, hall, -, -, haux, -⟩ := hr R h hRnat hhR
  refine ⟨R, m, rt, hQR, hR, hm, BatchW.tests_of_hall m rt hm hall, ?_⟩
  simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, Fintype.card_fun,
    Fintype.card_bool, card_SwI] at haux
  unfold BatchW.ancN
  rw [mul_assoc 2 C R]
  generalize 2 ^ rt.k = e at haux ⊢
  omega

end Graded.Bank
