import GradedSynthesis.Count.Final
import GradedSynthesis.Sec11.Uni.HalfResidualMain

/-!
# Theorem 1.1 with the half-residual terminal programme

`Count.graded_uniform_half` is `GradedUniformStatement` (Theorem 1.1 in graded form) proved by
the same chain as `Count.graded_uniform` — Section 10's counts (`towerCounts`), Lemma 11.3
(`Root.concFamily_of_counts`), the fixed-accuracy compiler (`Prog.concCompiler`) — but with the
Section 11 endgame whose first-one selector compiles the terminal programme for `X_P/2`
(`Layout.HalfResidual.graded_uniform_of_compiler`), as in the manuscript. The
endpoint `Count.graded_uniform` uses the zero-matrix terminal.
-/

namespace Graded

namespace Count

/-- **Theorem 1.1 (graded form) with the half-residual terminal programme.** -/
theorem graded_uniform_half : GradedUniformStatement :=
  Layout.HalfResidual.graded_uniform_of_compiler
    (Prog.concCompiler (Root.concFamily_of_counts towerCounts))

end Count

end Graded
