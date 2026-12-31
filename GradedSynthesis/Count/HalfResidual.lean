import GradedSynthesis.Count.Final
import GradedSynthesis.Sec11.Uni.HalfResidualMain

/-!
# Theorem 1.1 with the half-residual terminal program

`Count.graded_uniform_half` is `GradedUniformStatement` (Theorem 1.1 in graded form) proved by
the same chain as `Count.graded_uniform` — the tower counts (`towerCounts`), the coherent
selection of the interface (`Root.concFamily_of_counts`), the fixed-accuracy compiler
(`Prog.concCompiler`) — but with the graded endgame whose first-one selector compiles the
terminal program for `X_P/2` (`Layout.HalfResidual.graded_uniform_of_compiler`), as in the
description. The endpoint `Count.graded_uniform` uses the zero-matrix terminal.

This module belongs to the construction with a cubic amplification step, described in
docs/CUBIC_CONSTRUCTION.md.
-/

namespace Graded

namespace Count

/-- **Theorem 1.1 (graded form) with the half-residual terminal program.** -/
theorem graded_uniform_half : GradedUniformStatement :=
  Layout.HalfResidual.graded_uniform_of_compiler
    (Prog.concCompiler (Root.concFamily_of_counts towerCounts))

end Count

end Graded
