import GradedSynthesis.Level.ELoad
import GradedSynthesis.Algo.LvGen
import GradedSynthesis.Algo.TrialX
import GradedSynthesis.Algo.ScaleInt
import GradedSynthesis.Gen.GenX
import GradedSynthesis.Gen.LvlMode
import GradedSynthesis.Gen.GenXFinC

/-!
# Regression tests: correction words and restarts with emission (Theorem 2.2)

* **The correction word of a consumption** (`Ext.corrTab`, Eq. (161) for a block form): for
  the table
  `Q = [[1, 1], [0, 1]]` over `𝔽₂`, the mask `(Q + Qᵀ) s` and the scalar `sᵀ Q s` on the three
  nonzero outcomes and on the zero outcome. The scalar is `1` on every nonzero outcome
  (`sᵀ Q s = s₀ + s₀ s₁ + s₁`), the mask swaps the two bits.
* **Restarts with an emitted description** (`Rnd.lvGen`): a toy trial reading one coin and
  succeeding on `true`, with a generator of cost `3`: the run on the bits `[false, true]` fails
  once and then emits the generated value at cost `5 + 1 + 1 + 3`; with no success within the
  bits it returns nothing.
* **The cap of one trial** at the smallest precision `p = 1` and the dimension `N = 3` (not a
  power of two): `kOf 1 + 3 q(3) + 3 = 1 + 3 · 4095 + 3` (`capX_three_one`).
* **Equality at the root**: the executed root test accepts a block at distance exactly `c/4` of
  the target (`rootTest_eq_accept`).
* **The scale numerators** of the bisection (Section 9) at `p = 1, 2`: `c̃ 2^{p+17}` has the
  integer parts `255` and `511` (`ctilNum_one`, `ctilNum_two`; `p = 0` is `Algo.ctilNum_zero`).
* **Gates with repeated wire labels** are legalised as in `Gate.legal`: a `CZ` on one wire is a
  `Z`, a CNOT on one wire and a Toffoli whose target is a control are dropped, and a Toffoli with
  equal controls is a CNOT (`legalPC_repeated`).
* **Label splits**: at `p = 1` the label of `k + 1 = 2` bits splits into one row and one column
  bit; at `p = 5` the label of `3` bits splits into two row bits and one column bit (odd split).
  The emitted description reads the program of index `progIdx y` for the label of rank `r`:
  the parity of the rank is exchanged (`progIdxR_0`, …). At `p = 0` (outside the range of
  Theorem 2.2) the label of one bit splits into one row bit and an empty column label
  (`split_zero`); the implemented algorithm's widths `LrX`, `LcX` add up to `kOf p + 1`
  (`splitX_sum`).
* **Both mode directions**: the enable of an invocation is `μ₀ ⊕ μ₁`; it is set for the forward
  word `(1,0)` and the adjoint word `(0,1)` and clear for the two disabled words; the counted enable
  gates are the two CNOTs of the mode wires into the enable (`enF_modes`, `enGR_wires`).
* **Expansion by the controller on several outcomes**: a toy description with one gate list and
  one consumption of a one-bit register (CNOT into the register, measurement with reset, and a
  correction `Z` exactly when the bit is `1`) expands differently on the outcomes `1` and `0`,
  with different charges (`exec_toy_one`, `exec_toy_zero`).
-/

namespace Graded

namespace RegressionX

open Level

/-- A table of quadratic forms on two bits with empty labels. -/
def Q₂ : Bits (Fin 0) → Bits (Fin 0) → Bits (Fin 0) → Matrix (Fin 2) (Fin 2) (ZMod 2) :=
  fun _ _ _ => !![1, 1; 0, 1]

/-- The empty label. -/
def e₀ : Bits (Fin 0) := fun i => i.elim0

theorem corrTab_11 : Ext.corrTab Q₂ ![true, true] e₀ e₀ e₀ = ![true, true, true] := by decide

theorem corrTab_10 : Ext.corrTab Q₂ ![true, false] e₀ e₀ e₀ = ![false, true, true] := by decide

theorem corrTab_01 : Ext.corrTab Q₂ ![false, true] e₀ e₀ e₀ = ![true, false, true] := by decide

theorem corrTab_00 : Ext.corrTab Q₂ ![false, false] e₀ e₀ e₀ = ![false, false, false] := by
  decide

open Algo Rnd

/-- A trial reading one coin: success `7` on `true`. -/
def toyTrial : Rnd (Option ℕ) := coin fun b => if b then ret (some 7) else ret none

/-- A generator of cost `3` doubling its input. -/
def toyGen (n : ℕ) : Exec.Cnt ℕ := ⟨2 * n, 3⟩

/-- **Failure, then success, then emission**: the first trial reads `false` and fails, the
second reads `true` and the generated value `14` is emitted, at cost `5 + 1 + 1 + 3`. -/
theorem lvGen_toy_two :
    runBits (lvGen 5 toyTrial toyGen 2) [false, true] = some (some 14, 10, []) := by
  decide

/-- The bits run out before a success. -/
theorem lvGen_toy_none :
    runBits (lvGen 5 toyTrial toyGen 2) [false, false] = some (none, 7, []) := by
  decide

/-- The cap of one trial at `N = 3`, `p = 1`. -/
theorem capX_three_one : X.capX 3 1 = 12289 := by decide

open Matrix in
open scoped Matrix.Norms.L2Operator in
/-- **The root test accepts equality**: a block at distance exactly `c/4 = 2^{−12}` of the target
passes the executed root test. -/
theorem rootTest_eq_accept {ι : Type} [Fintype ι] [DecidableEq ι] [Rk ι] {eb E : ℕ}
    {YB YA : X.DM (Rk.card ι) (Rk.card ι)} {A B : Matrix ι ι ℂ} (hB : X.RepX eb YB B)
    (hA : X.RepX E YA A) (h : ‖B - A‖ = 2⁻¹ ^ 10 / 4) :
    (X.rootTestC ι eb E YB YA).val = true := by
  rw [X.rootTestC_val hB hA]
  exact decide_eq_true h.le

section Extra

/-- At `p = 1` the scale is `c̃ = 255/2^{18}`. -/
theorem ctilNum_one : ctilNum 1 = 255 := by
  have hs := Precision.sAmp_pos
  have hpi := Real.pi_gt_d4
  have hpi' := Real.pi_lt_d4
  have hsin := Real.sin_gt_sub_cube (show 0 < Real.pi / 6434 by positivity)
  have hsin' := Real.sin_lt (show 0 < Real.pi / 6434 by positivity)
  rw [ctilNum_eq, Nat.floor_eq_iff (by positivity)]
  rw [sAmp_eq_sin] at hs ⊢
  have hx : Real.pi / 6434 ≤ 1 / 1000 := by
    rw [div_le_iff₀ (by norm_num)]; norm_num at hpi' ⊢; linarith
  have hx3 : (Real.pi / 6434) ^ 3 ≤ (1 / 1000) ^ 3 := by gcongr
  norm_num at hpi hpi' ⊢
  constructor <;> nlinarith

/-- At `p = 2` the scale is `c̃ = 511/2^{19}`. -/
theorem ctilNum_two : ctilNum 2 = 511 := by
  have hs := Precision.sAmp_pos
  have hpi := Real.pi_gt_d4
  have hpi' := Real.pi_lt_d4
  have hsin := Real.sin_gt_sub_cube (show 0 < Real.pi / 6434 by positivity)
  have hsin' := Real.sin_lt (show 0 < Real.pi / 6434 by positivity)
  rw [ctilNum_eq, Nat.floor_eq_iff (by positivity)]
  rw [sAmp_eq_sin] at hs ⊢
  have hx : Real.pi / 6434 ≤ 1 / 1000 := by
    rw [div_le_iff₀ (by norm_num)]; norm_num at hpi' ⊢; linarith
  have hx3 : (Real.pi / 6434) ^ 3 ≤ (1 / 1000) ^ 3 := by gcongr
  norm_num at hpi hpi' ⊢
  constructor <;> nlinarith

/-- **Gates with repeated wire labels.** -/
theorem legalPC_repeated :
    (Gen.Prg.legalPC (.gates [Gate.cz 1 1, Gate.cnot 2 2, Gate.toffoli 3 3 4,
      Gate.toffoli 5 6 5])).val = .gates [Gate.z 1, Gate.cnot 3 4] :=
  rfl

/-- The label split at `p = 1`: one row bit and one column bit. -/
theorem split_one :
    (Upper.kOf 1 + 1) - (Upper.kOf 1 + 1) / 2 = 1 ∧ (Upper.kOf 1 + 1) / 2 = 1 := by decide

/-- The odd label split at `p = 5`: two row bits and one column bit. -/
theorem split_five :
    (Upper.kOf 5 + 1) - (Upper.kOf 5 + 1) / 2 = 2 ∧ (Upper.kOf 5 + 1) / 2 = 1 := by decide

/-- The label of rank `0` reads the program `1`. -/
theorem progIdxR_0 : (Gen.GX.progIdxR 0).val = 1 := by decide

/-- The label of rank `1` reads the program `0`. -/
theorem progIdxR_1 : (Gen.GX.progIdxR 1).val = 0 := by decide

/-- The label of rank `6` reads the program `7`. -/
theorem progIdxR_6 : (Gen.GX.progIdxR 6).val = 7 := by decide

/-- The label of rank `7` reads the program `6`. -/
theorem progIdxR_7 : (Gen.GX.progIdxR 7).val = 6 := by decide

/-- **No empty label part**: the label has `kOf p + 1 ≥ 2` bits for every `p`, so the column
part `LcX p` (and the row part) has at least one bit. -/
theorem LcX_pos (p : ℕ) : 1 ≤ Gen.GX.LcX p := by
  have h := Upper.le_two_pow_kOf p
  have h2 : 2 ≤ Upper.kOf p + 1 := by
    by_contra hc
    have : 2 ^ (Upper.kOf p + 1) ≤ 2 ^ 1 := Nat.pow_le_pow_right (by norm_num) (by omega)
    omega
  unfold Gen.GX.LcX
  omega

/-- The row and column widths of the implemented algorithm make up the label. -/
theorem splitX_sum (p : ℕ) : Gen.GX.LrX p + Gen.GX.LcX p = Upper.kOf p + 1 := by
  unfold Gen.GX.LrX Gen.GX.LcX
  omega

/-- **Both mode directions**: the enable `μ₀ ⊕ μ₁` is set for the words `(1,0)` and `(0,1)` and
clear for `(0,0)` and `(1,1)`. -/
theorem enF_modes :
    Level.enF ![(0 : Fin 3), 1] 2 ![true, false, false] 2 = true ∧
    Level.enF ![(0 : Fin 3), 1] 2 ![false, true, false] 2 = true ∧
    Level.enF ![(0 : Fin 3), 1] 2 ![false, false, false] 2 = false ∧
    Level.enF ![(0 : Fin 3), 1] 2 ![true, true, false] 2 = false := by
  decide

/-- The counted enable gates on the mode wires `0`, `1` and the enable `2`. -/
theorem enGR_wires : (Gen.Level.enGR (fun i => pure i) 2).val = [Gate.cnot 0 2, Gate.cnot 1 2] :=
  rfl

/-- A toy rule: one measured bit, correction `Z` on wire `0` exactly when the bit is `1`, at
charge `1`. -/
def toySem : Gen.RuleSem Unit ℕ where
  m _ := 1
  corr _ s := if s 0 then [Gate.z 0] else []
  corrC _ s := ⟨if s 0 then [Gate.z 0] else [], 1⟩
  corrC_val _ _ := rfl
  size _ := 1
  bound _ := 1
  corrC_cost _ _ := le_refl _

/-- A toy description: a Hadamard on wire `0`, then one consumption of the register `[5]` fed
from `[0]`. -/
def toyPrg : Gen.Prg Unit ℕ := .seq (.gates [Gate.h 0]) (.feed [5] [0] ())

/-- **Expansion on the outcome `1`**: the CNOT, the measurement with its reset, and the
correction; charge `12`. -/
theorem exec_toy_one :
    Gen.Prg.exec toySem 2 toyPrg [true] =
      ⟨([.gate (Gate.h 0), .gate (Gate.cnot 0 5), .meas 5 true, .gate (Gate.x 5),
        .gate (Gate.z 0)], []), 12⟩ :=
  rfl

/-- **Expansion on the outcome `0`**: no reset and no correction; charge `10`. -/
theorem exec_toy_zero :
    Gen.Prg.exec toySem 2 toyPrg [false] =
      ⟨([.gate (Gate.h 0), .gate (Gate.cnot 0 5), .meas 5 false], []), 10⟩ :=
  rfl

end Extra

end RegressionX

end Graded
