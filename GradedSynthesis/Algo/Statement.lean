import GradedSynthesis.Algo.Rnd
import GradedSynthesis.Algo.Witness
import GradedSynthesis.Walsh.Balance

/-!
# Theorem 2.2: the statement for the current construction

**Input.** Integers `N ≥ 2`, `p ≥ 1` and a complex dyadic `N × N` matrix `M`: every entry has
dyadic real and imaginary parts `a / 2^e` (`Dy`, `DyC`, `InMat`). The input size `M.size` is the
maximum bit length of the numerators and denominators. The promise is `‖M − U₀‖ ≤ 2^{−p−6}` for
some unitary `U₀` (operator norm).

**Capped computations.** For each input and cap `m`, `Alg` supplies a fair-coin computation
with charged bit operations. A run returns a circuit description or reports failure.
`CompileSpec` bounds each cap separately. For `compile`, agreement on successful paths as
the cap increases is a separate property (`Graded.compileSpecCoherent_compile`).
The restarted implementation has a continuation law in `X.ImplSpecNP`.

**Output.** A description is one finite program description of the finite core of the family
(A4) per program index (`Out N`; the indices `j < P = 2^{k+1}` are used, `P` the least power of
two at least `p + 3`). It determines the circuit's logical unitary `ampOf KW N p o`: the amplified
word of Lemma 9.2 (`r = 3217`) around the two-coin selection of the programs.

**`CompileSpec alg`** (Theorem 2.2). There are constants `C, C_w` and an exponent `k` such that,
for every input satisfying the promise:

1. for every cap `m`, the **expected bit cost**, rejected attempts and failed rounds included, is
   at most `C (N + p + |M| + 2)^k`;
2. for every cap `m`, the probability of returning nothing is at most
   `C (N + p + 2)^k 2^{−m}`, so these failure probabilities tend to zero
   (`CompileSpec.tendsto_fail`);
3. **every returned description is sound** (`Sound`): it decodes to an elementary circuit whose
   logical unitary is `ampOf KW N p o`, satisfying the bounds of Eqs. (5)–(7) at `ℓ = p` with
   constant `C_w`, with full-output (diamond) error at most `2^{−p}` for **every** unitary `U`
   with `‖M − U‖ ≤ 2^{−p−6}`.

The circuit of the third item is obtained from the coherent selection of Proposition 3.1(ii)
(`Round.SelectWith`); the classical algorithm itself does not depend on it.
-/

open Matrix Filter
open scoped Matrix.Norms.L2Operator

set_option synthInstance.maxSize 2048

namespace Graded

namespace Algo

/-! ### The input -/

/-- A dyadic rational `num / 2^exp`. -/
structure Dy where
  num : ℤ
  exp : ℕ

namespace Dy

/-- The value of a dyadic rational. -/
noncomputable def val (x : Dy) : ℝ := x.num / 2 ^ x.exp

/-- The bit length of the numerator and of the denominator `2^exp`. -/
def size (x : Dy) : ℕ := max (Nat.size x.num.natAbs) (x.exp + 1)

end Dy

/-- A complex dyadic number. -/
structure DyC where
  re : Dy
  im : Dy

namespace DyC

/-- The value of a complex dyadic number. -/
noncomputable def val (z : DyC) : ℂ := ⟨z.re.val, z.im.val⟩

/-- The bit length of its numerators and denominators. -/
def size (z : DyC) : ℕ := max z.re.size z.im.size

end DyC

/-- A complex dyadic `N × N` input matrix. -/
abbrev InMat (N : ℕ) : Type := Fin N → Fin N → DyC

namespace InMat

variable {N : ℕ}

/-- The matrix of an input. -/
noncomputable def val (M : InMat N) : Matrix (Fin N) (Fin N) ℂ := Matrix.of fun i j => (M i j).val

/-- **The input size**: the maximum bit length of the numerators and denominators. -/
def size (M : InMat N) : ℕ := Finset.univ.sup fun ij : Fin N × Fin N => (M ij.1 ij.2).size

lemma size_le (M : InMat N) (i j : Fin N) : (M i j).size ≤ M.size :=
  Finset.le_sup (f := fun ij : Fin N × Fin N => (M ij.1 ij.2).size) (Finset.mem_univ (i, j))

end InMat

/-! ### The output and the algorithms -/

/-- **The core of the construction**: the finite descriptions of the family (A4), their decoded
unitaries and the work register (`Round.finCore`). -/
noncomputable abbrev KW : Round.SchemeCore := Round.finCore Round.walshFam Round.absSupply_walshFam

/-- **A description of the returned circuit**: one finite program description per program
index (seeds at the internal nodes, leaf strings at the leaves). -/
abbrev Out (N : ℕ) : Type := ℕ → KW.Desc (Fin (Upper.qOf N))

/-- **A family of capped computations**: for every input and every cap `m` on the rounds of each search loop,
a randomised computation with fair coins and charged bit operations returning a description or,
when a loop uses up its rounds, nothing. -/
abbrev Alg : Type := ∀ (N p : ℕ), InMat N → ℕ → Rnd (Option (Out N))

/-- **Per-cap specification of `alg`**: polynomial expected bit cost for every cap, failure
probability `O(poly · 2^{−m})`, and soundness of every returned description, for every input
with `N ≥ 2`, `p ≥ 1` and a unitary `U₀` satisfying `‖M − U₀‖ ≤ 2^{−p−6}`. -/
def CompileSpec (alg : Alg) : Prop :=
  ∃ (C Cw : ℝ) (k : ℕ), 0 < C ∧ 0 < Cw ∧
    ∀ (N p : ℕ) (M : InMat N), 2 ≤ N → 1 ≤ p →
    ∀ U₀ ∈ Matrix.unitaryGroup (Fin N) ℂ, ‖M.val - U₀‖ ≤ (1 / 2 : ℝ) ^ (p + 6) →
      (∀ m : ℕ, Rnd.ecost (alg N p M m) ≤ C * ((N + p + M.size + 2 : ℕ) : ℝ) ^ k) ∧
      (∀ m : ℕ, Rnd.prob (alg N p M m) (fun o => o = none) ≤
        C * ((N + p + 2 : ℕ) : ℝ) ^ k * (1 / 2) ^ m) ∧
      (∀ (m : ℕ) (o : Out N), Rnd.Outs (alg N p M m) (some o) → Sound KW Cw p M.val U₀ o)

/-- **Vanishing failure probability**: under `CompileSpec`, the probability of returning nothing tends to
zero as the cap grows for promised dyadic inputs with `N ≥ 2` and `p ≥ 1`. -/
theorem CompileSpec.tendsto_fail {alg : Alg} (h : CompileSpec alg) {N p : ℕ} (M : InMat N)
    (hN : 2 ≤ N) (hp : 1 ≤ p) {U₀ : Matrix (Fin N) (Fin N) ℂ}
    (hU₀ : U₀ ∈ Matrix.unitaryGroup (Fin N) ℂ) (hM : ‖M.val - U₀‖ ≤ (1 / 2 : ℝ) ^ (p + 6)) :
    Tendsto (fun m => Rnd.prob (alg N p M m) (fun o => o = none)) atTop (nhds 0) := by
  obtain ⟨C, Cw, k, hC, -, h⟩ := h
  have hb := fun m => (h N p M hN hp U₀ hU₀ hM).2.1 m
  refine squeeze_zero (fun m => Rnd.prob_nonneg _ _) hb ?_
  have : Tendsto (fun m : ℕ => ((1 / 2 : ℝ)) ^ m) atTop (nhds 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  simpa using this.const_mul (C * ((N + p + 2 : ℕ) : ℝ) ^ k)

/-- **A sound description gives a circuit witness** with the bounds of Eqs. (5)–(7) at `ℓ = p` and
full-output error at most `2^{−p}` for every compatible unitary. -/
theorem Sound.witness {K : Round.SchemeCore} {C : ℝ} {N p : ℕ}
    {M U₀ : Matrix (Fin N) (Fin N) ℂ} {xs : ℕ → K.Desc (Fin (Upper.qOf N))}
    (h : Sound K C p M U₀ xs) :
    ∃ w : GradedWitness N U₀ ((1 / 2 : ℝ) ^ p), SimBounds C p w ∧
      ∀ U ∈ Matrix.unitaryGroup (Fin N) ℂ, ‖M - U‖ ≤ (1 / 2 : ℝ) ^ (p + 6) →
        DiamondLE (w.V * dataEmb N w.n w.A) (dataEmb N w.n w.A * U) ((1 / 2 : ℝ) ^ p) := by
  obtain ⟨t, cs, hU, hD, hS, hall⟩ := h
  exact ⟨witOf K U₀ xs t cs hU hD, hS, hall⟩

end Algo

end Graded
