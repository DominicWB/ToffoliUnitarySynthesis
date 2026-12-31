import GradedSynthesis.Closures.BitMachine.Compiler.UniformCompiler

/-!
# Successive corrections on a finite bit machine: the algorithm

Proposition 8.2(i) finds the programs for `m` successive corrections. Starting from a dyadic target
`R₀`, the algorithm finds a program `ω_j` whose clean block `B_j` is close to `R_j` and sets
`R_(j+1) = 2 (R_j - B_j)`, for `j = 0, …, m - 1`. This file fixes the notation for the programs and
writes the algorithm as one program with random bits on the bit machine of Theorem 2.2
(`progCorrections`). It uses the search for a single program of Proposition 3.1(iii) and the exact
update of the target.

* `Program q`, `V ω`, `J₀ q`, `cleanBlock ω`: the family of programs in dimension `d = 2 ^ q`, the
  unitary of a program on the data and persistent work qubits, the common isometry and the clean
  block `B_ω = J₀† V_ω J₀`.
* `inputVal`, `outputVal`: the input `(q, m, R₀)` and the output, which consists of the list of the
  programs, the list of their clean blocks and the list of the targets `R₁, …, R_m`.
-/

open Matrix
open Graded.BitWhile Graded.CompileV3

namespace Graded.Paper.CorrectionsMachine

/-! ### The family of programs -/

/-- **The family of programs in dimension `2 ^ q`**: the choices of the two changes of basis at
every subdivision and the bit strings of the rounded matrices at the leaves. -/
abbrev Program (q : ℕ) : Type := Round.FDesc (polyWalshFamC q) (Depth.kk q + 1)

/-- The unitary `V_ω` of a program, on the `q` data qubits and the persistent work qubits. The
number of work qubits depends on `q` alone. -/
noncomputable def V {q : ℕ} (ω : Program q) : Op (Fin q ⊕ Fin (Round.concWork q)) := finUnitC ω

/-- **The common isometry** `J₀`: append the persistent work qubits in state `|0⟩`. -/
noncomputable def J₀ (q : ℕ) : Matrix (Bits (Fin q ⊕ Fin (Round.concWork q))) (Bits (Fin q)) ℂ :=
  cleanEmb (Fin q) (Fin (Round.concWork q))

/-- **The clean block** `B_ω = J₀† V_ω J₀` of a program. -/
noncomputable def cleanBlock {q : ℕ} (ω : Program q) : Op (Fin q) := (J₀ q)ᴴ * V ω * J₀ q

lemma V_mem_unitaryGroup {q : ℕ} (ω : Program q) :
    V ω ∈ Matrix.unitaryGroup (Bits (Fin q ⊕ Fin (Round.concWork q))) ℂ := finUnitC_mem ω

/-- The encoding of a program as an array of bits. -/
noncomputable abbrev programVal {q : ℕ} (ω : Program q) : Val := valOfFDesc (Depth.kk q + 1) ω

/-! ### Input and output -/

/-- The input of the algorithm: `q`, the number `m` of corrections and the target `R₀`. -/
def inputVal (q m : ℕ) (R₀ : DyadicMat (2 ^ q)) : Val :=
  valOfTriple (valOfNat q) (valOfNat m) (valOfDyadicMat R₀)

/-- The output of the algorithm: the list of the programs, the list of their clean blocks and the
list of the new targets. -/
noncomputable def outputVal {q m : ℕ} (ω : Fin m → Program q) (B R : Fin m → DyadicMat (2 ^ q)) :
    Val :=
  valOfTriple (valOfFinVec programVal ω) (valOfFinVec valOfDyadicMat B)
    (valOfFinVec valOfDyadicMat R)

/-- The output determines the programs, the blocks and the targets. -/
theorem outputVal_inj {q m : ℕ} {ω ω' : Fin m → Program q} {B B' R R' : Fin m → DyadicMat (2 ^ q)}
    (h : outputVal ω B R = outputVal ω' B' R') : ω = ω' ∧ B = B' ∧ R = R' := by
  have ht := @valOfTriple_inj (_, _, _) (_, _, _) h
  simp only [Prod.mk.injEq] at ht
  exact ⟨valOfFinVec_inj (valOfFDesc_inj _) ht.1, valOfFinVec_inj valOfDyadicMat_inj ht.2.1,
    valOfFinVec_inj valOfDyadicMat_inj ht.2.2⟩

/-! ### The algorithm -/

/-- The end of one step: read the program and its clean block in register 8, append them to the
lists in registers 5 and 11, replace the target in register 4 by twice the difference and append it
to the list in register 12. -/
def progUpdate : DetProg :=
  .assign 9 (.get (.var 8) (.const 0)) ;;
  .assign 10 (.get (.var 8) (.const 1)) ;;
  .assign 5 (.push (.var 5) (.var 9)) ;;
  .assign 11 (.push (.var 11) (.var 10)) ;;
  .assign 7 (ePair (.var 4) (.var 10)) ;;
  callProg progResidStep 7 4 13 ;;
  .assign 12 (.push (.var 12) (.var 4))

/-- One step: find a program for the target in register 4, then update the lists and the target. -/
def progStep (SP : CompiledSingleProg) : RandomProg :=
  .assign 7 (ePair (.var 2) (.var 4)) ;;
  callRandProg SP.prog 7 8 13 ;;
  progUpdate.lift

/-- **The algorithm of Proposition 8.2(i)**: read `(q, m, R₀)`, perform `m` steps and return the
three lists. -/
def progCorrections (SP : CompiledSingleProg) : RandomProg :=
  .assign 2 (.get (.var 0) (.const 0)) ;;
  .assign 3 (.get (.var 0) (.const 1)) ;;
  .assign 4 (.get (.var 0) (.const 2)) ;;
  .assign 5 .emptyArr ;;
  .assign 11 .emptyArr ;;
  .assign 12 .emptyArr ;;
  progForR 6 3 (progStep SP) ;;
  .assign 1 (eTriple (.var 5) (.var 11) (.var 12))

end Graded.Paper.CorrectionsMachine
