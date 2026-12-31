import GradedSynthesis.Sec11.Uni.Main
import GradedSynthesis.Sec11.Uni.HalfResidual

/-!
# The graded endgame with the half-residual terminal

`Layout.HalfResidual.terminal` is the terminal choice of the description of the construction with a
cubic amplification step (docs/CUBIC_CONSTRUCTION.md): the all-zero coin string selects the
program compiled for `X_P/2` (`Layout.HalfResidual.tgt`) in place of the zero matrix
(`Layout.tgt`). Its block error is `HalfResidual.block_close`, `‖F − (c/2) Ū‖ ≤ (c/4) 2^{-P}`, which
the shared endgame `uniform_construction_of` uses through the weaker `(c/2) 2^{-P}` of
`Layout.Terminal`. `Layout.HalfResidual.uniform_construction` is that endgame for this terminal, and
`Layout.HalfResidual.graded_uniform_of_compiler` packages it as `GradedUniformStatement`. The exact
block identity and its `P = 0` case are `HalfResidual.block_exact` and
`HalfResidual.block_close_zero` (`Sec11/Uni/HalfResidual.lean`).

The endpoint `Count.graded_uniform` keeps the zero-matrix terminal
(`uniform_construction = uniform_construction_of Layout.zeroTerminal`).
-/

open Matrix
open scoped Matrix.Norms.L2Operator

namespace Graded

namespace Layout

namespace HalfResidual

/-- **The half-residual terminal**: the labels `q ≥ P` select the program for `X_P/2`
(`HalfResidual.tgt`; contraction `HalfResidual.norm_tgt_le`). Its block error
`(c/4) 2^{-P}` (`HalfResidual.block_close`) is weakened to the `(c/2) 2^{-P}` of a terminal
choice. -/
noncomputable def terminal : Terminal where
  tgt prog c Ub P L := tgt prog c Ub P L
  norm_tgt_le hc hprog hUb := norm_tgt_le hc hprog hUb
  block_close hc hprog hUb _ hPL :=
    (block_close hc hprog hUb hPL).trans
      (mul_le_mul_of_nonneg_right (by linarith) (by positivity))

/-- **The uniform-precision construction with the half-residual terminal**: the graded witness
with its counted resources, as `Graded.uniform_construction`, but the all-zero coin string selects
the program for `X_P/2` (`HalfResidual.terminal`). -/
theorem uniform_construction (F : FixedAccuracyCompiler) {N : ℕ} (hN : 2 ≤ N)
    {U : Matrix (Fin N) (Fin N) ℂ} (hU : U ∈ Matrix.unitaryGroup (Fin N) ℂ) {ε : ℝ}
    (hε0 : 0 < ε) (hε : ε ≤ 1 / 2) :
    ∃ w : GradedWitness N U ε,
      (w.tcount : ℝ) ≤ Cunif F * (N * Real.sqrt (ell ε) + ell ε) ∧
      (w.width : ℝ) ≤ Cunif F * (N * Real.sqrt (ell ε) + ell ε) :=
  uniform_construction_of terminal F hN hU hε0 hε

/-- **Theorem 1.1 in graded form** from a fixed-accuracy compiler, with the half-residual
terminal program. -/
theorem graded_uniform_of_compiler (F : FixedAccuracyCompiler) : GradedUniformStatement :=
  ⟨Cunif F, Cunif_pos F, fun _ hN _ hU _ hε0 hε => uniform_construction F hN hU hε0 hε⟩

end HalfResidual

end Layout

end Graded
