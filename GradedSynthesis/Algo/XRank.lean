import GradedSynthesis.Sec5.Tree
import GradedSynthesis.Semantics.Enum

/-!
# Rankings of the data indices (Theorem 2.2)

The data index `Ix sh k` of the block matrices at height `k` (Section 5) is defined by recursion on
the height (`Fin b` at the leaves, `Fin (R k) × Ix k` above). The explicit compiler of
Theorem 2.2 enumerates indices, cells and leaf coordinates in the order of their ranks (`Rk`,
`Enum`, `RkOrd`); this file gives the instances, by the same recursion, so that they are also
found for the cells `Cell sh k` and the leaf coordinates `LQ sh`.
-/

namespace Graded

open Sec5

variable (sh : Shape)

/-- The ranking of the data index, by recursion on the height. -/
@[reducible] def Ix.instRk : (k : ℕ) → Rk (Ix sh k)
  | 0 => inferInstanceAs (Rk (Fin sh.b))
  | k + 1 =>
    letI := Ix.instRk k
    inferInstanceAs (Rk (Fin (sh.R k) × Ix sh k))

instance (k : ℕ) : Rk (Ix sh k) := Ix.instRk sh k

/-- The enumeration of the data index, by recursion on the height. -/
@[reducible] def Ix.instEnum : (k : ℕ) → Enum (Ix sh k)
  | 0 => inferInstanceAs (Enum (Fin sh.b))
  | k + 1 =>
    letI := Ix.instEnum k
    inferInstanceAs (Enum (Fin (sh.R k) × Ix sh k))

instance (k : ℕ) : Enum (Ix sh k) := Ix.instEnum sh k

/-- The enumeration of the data index is in the order of the ranks. -/
theorem Ix.instRkOrd : (k : ℕ) → RkOrd (Ix sh k)
  | 0 => inferInstanceAs (RkOrd (Fin sh.b))
  | k + 1 =>
    haveI := Ix.instRkOrd k
    inferInstanceAs (RkOrd (Fin (sh.R k) × Ix sh k))

instance (k : ℕ) : RkOrd (Ix sh k) := Ix.instRkOrd sh k

example (k : ℕ) : RkOrd (Cell sh k) := inferInstance
example : RkOrd (LQ sh) := inferInstance

end Graded
