import GradedSynthesis.Gen.PlanNum
import GradedSynthesis.Algo.XPub

/-!
# The counted leaf parameters (Eq. (132), Theorem 2.2)

The leaf generator of the implemented algorithm is parametrised by the leaf exponent `bexp l`
(`b = 2^{bexp l}`), the grid exponent `gridExp l` of Eq. (132) and the leaf string size
`K = 21 b²` (`Round.KL`). The setup computes the three numbers by counted operations:

* **`leafParC`**, **`leafParC_val`**: the counted triple `(bexp l, gridExp l, KL l)`, from the
  counted leaf exponent `bexpC`, the counted grid exponent `Algo.X.gridC` (the grid exponent is
  defined by choice in the window `(X/2, X]` of Eq. (132); `Algo.X.gridExp_eq` identifies it with
  its closed form) and the counted string size `KLC`;
* **`leafParC_cost_le`**: for `l ≥ 4095` and `16 (l + 16) ≤ Z` the triple costs at most
  `21 U l Z + 80 vS l`, in the units `U l Z = ((l + 1)^5 + Z) cB Z` of the counted exponents and
  `vS l` of the loops over the heights of the counted public scalars.
-/

namespace Graded

namespace Gen

namespace Plan

open Exec Depth Level.Pub

/-- **The counted leaf parameters** `(bexp l, gridExp l, KL l)`. -/
def leafParC (l : ℕ) : Cnt (ℕ × ℕ × ℕ) := do
  let b ← bexpC l
  let g ← Algo.X.gridC l
  let K ← KLC l
  pure (b, g, K)

/-- The counted leaf parameters are the leaf exponent, the grid exponent and the string size. -/
@[simp] theorem leafParC_val (l : ℕ) :
    (leafParC l).val = (bexp l, Round.gridExp l, Round.KL l) := by
  simp only [leafParC, val_bind, val_pure, bexpC_val, Algo.X.gridC_val, KLC_val]

/-- **The cost of the leaf parameters.** -/
theorem leafParC_cost_le {l Z : ℕ} (hl : 4095 ≤ l) (hZ : 16 * (l + 16) ≤ Z) :
    (leafParC l).cost ≤ 21 * U l Z + 80 * Algo.X.vS l := by
  simp only [leafParC, cost_bind, cost_pure]
  have h1 := bexpC_cost_le hl hZ
  have h2 := Algo.X.gridC_cost_le l
  have h3 := KLC_cost_le hl hZ
  omega

end Plan

end Gen

end Graded
