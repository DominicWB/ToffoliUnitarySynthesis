import GradedSynthesis.Bank.Graph
import GradedSynthesis.Bank.Counting

/-!
# Bins and the hypotheses of the deterministic bank construction (Lemma 6.2)

The routing of a packed call places the `h` tiles of a group through `B = 2^k` intermediate
positions. Positions `0, …, R − 1` of each side are split into `B` bins of `⌈R/B⌉` consecutive
positions (`bin`); a bank whose groups have their tiles in distinct bins on both sides
(`BinsDistinct`) is routed by sending each tile to the intermediate position of its bin.

* `kB R`: the largest `k ≤ R` with `k 2^k ≤ R`; `binsOf R = 2^{kB R}` bins of size
  `binSz R = ⌈R / 2^{kB R}⌉`.
* `H1 q d R`: the sphere of the lattice construction has at least `R` points (`(d q² + 1) R ≤
  (2q + 1)^d`).
* `H2 q d T R M h`: the integer form of the edge count: the edges of the induced graph on `R`
  sphere points, after the bad pairs and the losses of cutting the classes (refined so that
  their edges have distinct bins) into groups of `h`, leave at least `M` groups.
-/

namespace Graded

namespace BankD

open Finset Bank

/-- The exponent of the number of bins: the largest `k ≤ R` with `k 2^k ≤ R`. -/
def kB (R : ℕ) : ℕ := Nat.findGreatest (fun k => k * 2 ^ k ≤ R) R

/-- The number of bins, `2^{kB R}`. -/
def binsOf (R : ℕ) : ℕ := 2 ^ kB R

/-- The bin size `⌈R / 2^{kB R}⌉`. -/
def binSz (R : ℕ) : ℕ := (R + binsOf R - 1) / binsOf R

/-- The bin of a position: `⌊p / binSz R⌋`. -/
def bin (R : ℕ) (p : Fin R) : ℕ := p / binSz R

/-- **Distinct bins**: the tiles of every group lie in distinct bins on both sides. -/
def BinsDistinct {R M h : ℕ} (m : Fin M → Fin h → Fin R × Fin R) : Prop :=
  ∀ x, Function.Injective (fun k => bin R (m x k).1) ∧ Function.Injective (fun k => bin R (m x k).2)

/-- The ball of squared radius `4T` in the cube of side `4q + 1`: the conflicts of a left point. -/
noncomputable def ballN (q d : ℕ) (T : ℤ) : ℕ := #((cube (2 * q) d).filter (fun w => sqn w ≤ 4 * T))

/-- The pairs of cube points with a large dot product. -/
noncomputable def badN (q d : ℕ) (T : ℤ) : ℕ :=
  #((cube q d ×ˢ cube q d).filter (fun p => T < |dot p.1 p.2|))

/-- **H1**: the sphere carrying the largest fraction of the cube has at least `R` points. -/
def H1 (q d R : ℕ) : Prop := (d * q ^ 2 + 1) * R ≤ (2 * q + 1) ^ d

/-- **H2** (integer form): `((M + (4q+1)^d (ball + 1) (2 binSz − 1)) h + R) (2q+1)^{2d} +
2 bad (d q² + 1)² R² ≤ R² (2q+1)^{2d}`. -/
def H2 (q d : ℕ) (T : ℤ) (R M h : ℕ) : Prop :=
  ((M + (4 * q + 1) ^ d * (ballN q d T + 1) * (2 * binSz R - 1)) * h + R) * (2 * q + 1) ^ (2 * d) +
      2 * badN q d T * (d * q ^ 2 + 1) ^ 2 * R ^ 2 ≤
    R ^ 2 * (2 * q + 1) ^ (2 * d)

end BankD

end Graded
