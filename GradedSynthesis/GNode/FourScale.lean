import GradedSynthesis.GNode.Piece
import GradedSynthesis.Prog.Four

/-!
# The four-scale colour operation in mode `(a, k)` (Section 4.3, Eq. (65))

The scale-`σ` piece `Prog.pieceW4 U t σ` is the amplification word of the four-branch average
`Logical.avgOp4 (QT U t) ZQ σ`. Here it is executed in mode `(a, k)` (direction `a`, enable `k`)
and written as the operations an implementation applies, on the whole persistent space
`signal ⊕ graded data`:

* `Node.execOp_pieceW4`: the enabled sign, three executions of the average in the chronological
  directions `(a, ¬a, a)` (`Node.mjG`) and the controlled clean reflections before the second and
  third executions (`Node.piece_prodG`).
* `Node.execOp_avgOp4`: one execution is the coin Hadamards around the branch operations, each
  executed in the same mode; the adjoint acts on the whole branch.
* `Logical.execOp_branchOps4` (**the branch table**): for Hermitian `Q` and `Z`, the branch with
  coins `b` executed in mode `(m, e)` is a scalar phase, a flag flip and a single call of `Q` with
  the sector sign `Z` after it (forward, `Z Q`) or before it (adjoint, `Q Z`), each controlled by
  a computed enable:

  | branch | forward | adjoint |
  |---|---|---|
  | `b₀ = 0` | `I` | `I` |
  | `b₀ = 1, b₁ = 0` | `i Q` | `-i Q` |
  | `b₀ = b₁ = 1`, scale 0 | flag flip | flag flip |
  | `b₀ = b₁ = 1`, scale 1 | `i Q` | `-i Q` |
  | `b₀ = b₁ = 1`, scale 2 | `-Z Q` | `-Q Z` |
  | `b₀ = b₁ = 1`, scale 3 | `Z Q` | `Q Z` |

  The four scales share one position for `Q`, with the common enable
  `qEn σ e b = e ∧ b₀ ∧ (¬b₁ ∨ σ ≠ 0)` (`Logical.qEn`).
* `Node.execOp_pieceW4_impl`: the colour operation as the product of these implementations, for
  every scale, with the actual adjoint (`Node.QT_hermitian`, `Prog.ZQ_hermitian`); when disabled,
  every execution is the identity: the branch actions are suppressed and the coin Hadamards cancel
  in pairs (`Logical.avgImpl_disabled`, `Node.pieceW4_impl_disabled`).
* On the branch level (enable ⊕ coins ⊕ flag ⊕ selected-child space), `Node.brTG4_factor` writes
  the enabled branch operations as a controlled phase, a controlled flag flip, a controlled sector
  sign and a single call of `Q_t` under the common enable (`Node.qCtl4`); `Node.condOp_colour_core`
  separates the colour test from any branch enable, giving the core with the reduced address of
  `Node.altsG`.
-/

open Matrix

set_option linter.unusedSectionVars false
set_option synthInstance.maxSize 2048

namespace Graded

namespace Logical

variable {X : Type*} [Fintype X] [DecidableEq X]

/-! ### The branch table -/

lemma flagFlip_conjTranspose' : (flagFlip : Op (Unit ⊕ X))ᴴ = flagFlip := by
  unfold flagFlip
  rw [Node.op_x']
  exact Node.mono_invol_conjTranspose (Node.xFun_xFun _)

/-- **The common enable of the single call of `Q`** in one execution: enabled, first coin set,
and not the flag branch of scale `0`. -/
def qEn (σ : Fin 4) (e : Bool) (b : Bits (Fin 2)) : Bool :=
  e && b 0 && (!b 1 || decide (σ ≠ 0))

/-- The enable of the sector sign: the fourth branch at the scales `2` and `3`. -/
def zEn (σ : Fin 4) (e : Bool) (b : Bits (Fin 2)) : Bool :=
  e && b 0 && b 1 && decide (σ = 2 ∨ σ = 3)

/-- The enable of the flag flip: the fourth branch at the scale `0`. -/
def fEn (σ : Fin 4) (e : Bool) (b : Bits (Fin 2)) : Bool :=
  e && b 0 && b 1 && decide (σ = 0)

/-- The scalar of the fourth branch at the scale `σ` in direction `m`. -/
noncomputable def ph4 : Fin 4 → Bool → ℂ
  | 0, _ => 1
  | 1, m => if m then -Complex.I else Complex.I
  | 2, _ => -1
  | 3, _ => 1

/-- The scalar phase of one branch: `±i` on the coins `10`, the scale's scalar on `11`. -/
noncomputable def brPh (σ : Fin 4) (m e : Bool) (b : Bits (Fin 2)) : ℂ :=
  if e && b 0 then (if b 1 then ph4 σ m else if m then -Complex.I else Complex.I) else 1

/-- **The implemented branch operation**: a controlled scalar phase, a controlled flag flip and
the single controlled call of `Q`, with the controlled sector sign after it (forward) or before it
(adjoint). -/
noncomputable def brImpl (Q Z : Op X) (σ : Fin 4) (m e : Bool) (b : Bits (Fin 2)) :
    Op (Unit ⊕ X) :=
  brPh σ m e b • ((if fEn σ e b then flagFlip else 1) *
    (if m then liftOp Sum.inr (if qEn σ e b then Q else 1) *
        liftOp Sum.inr (if zEn σ e b then Z else 1)
      else liftOp Sum.inr (if zEn σ e b then Z else 1) *
        liftOp Sum.inr (if qEn σ e b then Q else 1)))

/-- **The branch table.** For Hermitian `Q` and `Z`, every branch of the scale-`σ` average,
executed in mode `(m, e)` (the actual adjoint for `m`), is its implementation. -/
theorem execOp_branchOps4 {Q Z : Op X} (hQ : Qᴴ = Q) (hZ : Zᴴ = Z) (σ : Fin 4) (m e : Bool)
    (b : Bits (Fin 2)) : execOp (branchOps4 Q Z σ b) m e = brImpl Q Z σ m e b := by
  have hi : Function.Injective (Sum.inr : X → Unit ⊕ X) := Sum.inr_injective
  have hI : star Complex.I = -Complex.I := by rw [Complex.star_def, Complex.conj_I]
  unfold brImpl brPh qEn zEn fEn
  cases e
  · simp [execOp, liftOp_one hi]
  · cases h0 : b 0 <;> cases h1 : b 1 <;> cases m <;> fin_cases σ <;>
      simp [execOp, branchOps4, fourth, ph4, h0, h1, liftOp_one hi, liftOp_mul hi,
        ← liftOp_conjTranspose hi, conjTranspose_smul, conjTranspose_mul, conjTranspose_neg, hQ,
        hZ, hI, flagFlip_conjTranspose']

/-- **One execution of the scale-`σ` average as implemented**: the coin Hadamards, the
implemented branch operations selected by the coins, and the coin Hadamards. -/
noncomputable def avgImpl (Q Z : Op X) (σ : Fin 4) (m e : Bool) : Op (Fin 2 ⊕ (Unit ⊕ X)) :=
  HcG 2 (Unit ⊕ X) * selectOp (fun b => brImpl Q Z σ m e b) * HcG 2 (Unit ⊕ X)

/-- A disabled branch is the identity. -/
lemma brImpl_disabled (Q Z : Op X) (σ : Fin 4) (m : Bool) (b : Bits (Fin 2)) :
    brImpl Q Z σ m false b = 1 := by
  have hi : Function.Injective (Sum.inr : X → Unit ⊕ X) := Sum.inr_injective
  simp [brImpl, brPh, qEn, zEn, fEn, liftOp_one hi]

/-- **A disabled execution is the identity**: the branch actions are suppressed and the coin
Hadamards cancel in pairs. -/
theorem avgImpl_disabled (Q Z : Op X) (σ : Fin 4) (m : Bool) : avgImpl Q Z σ m false = 1 := by
  unfold avgImpl
  simp only [brImpl_disabled]
  rw [selectOp_one, Matrix.mul_one, Node.HcG_mul_self]

end Logical

namespace Prog

variable {h j : ℕ} {CW CD : Type*} [Fintype CW] [DecidableEq CW] [Fintype CD] [DecidableEq CD]

/-- The sector sign is Hermitian. -/
lemma ZQ_hermitian : (ZQ : Op (XQ h j CW CD))ᴴ = ZQ := sgnM_conjTranspose' _

end Prog

namespace Node

open Logical Prog

variable {h j : ℕ} {CW CD CP : Type} [Fintype CW] [DecidableEq CW] [Fintype CD] [DecidableEq CD]

/-! ### One execution, three positions -/

/-- **One execution of the scale-`σ` average in mode `(m, e)`**: the adjoint acts on the whole
branch operation. -/
lemma execOp_avgOp4 {X : Type} [Fintype X] [DecidableEq X] (Q Z : Op X)
    (σ : Fin 4) (m e : Bool) :
    execOp (avgOp4 Q Z σ) m e =
      HcG 2 (Unit ⊕ X) * selectOp (fun b => execOp (branchOps4 Q Z σ b) m e) *
        HcG 2 (Unit ⊕ X) := by
  cases e
  · simp only [execOp, Bool.false_eq_true, if_false]
    rw [selectOp_one, Matrix.mul_one, HcG_mul_self]
  · cases m
    · rfl
    · change (avgOp4 Q Z σ)ᴴ =
        HcG 2 (Unit ⊕ X) * selectOp (fun b => (branchOps4 Q Z σ b)ᴴ) * HcG 2 (Unit ⊕ X)
      unfold avgOp4
      rw [conjTranspose_mul, conjTranspose_mul, HcG_conjTranspose,
        selectOp_conjTranspose', ← Matrix.mul_assoc]

/-- **One execution as implemented**, for Hermitian `Q` and `Z`. -/
theorem execOp_avgOp4_impl {X : Type} [Fintype X] [DecidableEq X] {Q Z : Op X} (hQ : Qᴴ = Q)
    (hZ : Zᴴ = Z) (σ : Fin 4) (m e : Bool) :
    execOp (avgOp4 Q Z σ) m e = avgImpl Q Z σ m e := by
  rw [execOp_avgOp4]
  unfold avgImpl
  simp only [execOp_branchOps4 hQ hZ]

/-- **The scale-`σ` piece in mode `(a, k)`**: the enabled sign, three executions in the
chronological directions `(a, ¬a, a)` and the controlled clean reflections before the second and
third. -/
lemma execOp_pieceW4 (U : Bits (FW h j) → Bits (FW h j) → Op (CW ⊕ CD))
    (t : Fin h → Bool) (σ : Fin 4) (a k : Bool) :
    execOp (pieceW4 U t σ) a k =
      ((if k then -1 else 1 : ℂ) • (1 : Op (WN h j CW ⊕ DQ h j CD))) *
        (((1 * (liftOp eP (execOp (avgOp4 (QT U t) ZQ σ) (mjG 2 a) k) *
            (if k then cleanRefl (Jw (WN h j CW) (DQ h j CD)) else 1))) *
          (liftOp eP (execOp (avgOp4 (QT U t) ZQ σ) (mjG 1 a) k) *
            (if k then cleanRefl (Jw (WN h j CW) (DQ h j CD)) else 1))) *
          (liftOp eP (execOp (avgOp4 (QT U t) ZQ σ) (mjG 0 a) k) * 1)) := by
  rw [pieceW4, execOp_liftOp (Equiv.injective _), piece_prodG]

/-- **The four-scale colour operation in mode `(a, k)`, as implemented, on the whole persistent
space** (signal ⊕ graded data): the enabled sign, the three implemented executions of the
scale-`σ` average in the directions `(a, ¬a, a)`, each a single call of `Q_t` under the common
enable `qEn` with the sector sign after it (forward) or before it (adjoint), and the controlled
clean reflections. -/
theorem execOp_pieceW4_impl {U : Bits (FW h j) → Bits (FW h j) → Op (CW ⊕ CD)}
    (hU : ∀ p r, U p r ∈ Matrix.unitaryGroup (Bits (CW ⊕ CD)) ℂ) (t : Fin h → Bool) (σ : Fin 4)
    (a k : Bool) :
    execOp (pieceW4 U t σ) a k =
      ((if k then -1 else 1 : ℂ) • (1 : Op (WN h j CW ⊕ DQ h j CD))) *
        (((1 * (liftOp eP (avgImpl (QT U t) ZQ σ (mjG 2 a) k) *
            (if k then cleanRefl (Jw (WN h j CW) (DQ h j CD)) else 1))) *
          (liftOp eP (avgImpl (QT U t) ZQ σ (mjG 1 a) k) *
            (if k then cleanRefl (Jw (WN h j CW) (DQ h j CD)) else 1))) *
          (liftOp eP (avgImpl (QT U t) ZQ σ (mjG 0 a) k) * 1)) := by
  rw [execOp_pieceW4, execOp_avgOp4_impl (QT_hermitian hU t) ZQ_hermitian,
    execOp_avgOp4_impl (QT_hermitian hU t) ZQ_hermitian,
    execOp_avgOp4_impl (QT_hermitian hU t) ZQ_hermitian]

/-- **The disabled colour operation is the identity**, also as implemented: every execution is
the identity, no reflection and no sign is applied. -/
theorem pieceW4_impl_disabled (U : Bits (FW h j) → Bits (FW h j) → Op (CW ⊕ CD))
    (t : Fin h → Bool) (σ : Fin 4) (a : Bool) :
    ((if false then -1 else 1 : ℂ) • (1 : Op (WN h j CW ⊕ DQ h j CD))) *
        (((1 * (liftOp eP (avgImpl (QT U t) ZQ σ (mjG 2 a) false) *
            (if false then cleanRefl (Jw (WN h j CW) (DQ h j CD)) else 1))) *
          (liftOp eP (avgImpl (QT U t) ZQ σ (mjG 1 a) false) *
            (if false then cleanRefl (Jw (WN h j CW) (DQ h j CD)) else 1))) *
          (liftOp eP (avgImpl (QT U t) ZQ σ (mjG 0 a) false) * 1)) = 1 ∧
      execOp (pieceW4 U t σ) a false = 1 := by
  refine ⟨?_, rfl⟩
  simp only [avgImpl_disabled, liftOp_one (Equiv.injective _), Bool.false_eq_true, if_false,
    one_smul, Matrix.mul_one]

/-! ### The branch level: one call of `Q_t` under the common enable -/

/-- The enable wire of the branch level. -/
def ekG : Fin 1 ⊕ Fin 2 := .inl 0

/-- **The enabled branch operations of the four-scale average** on the branch level (enable ⊕
coins ⊕ flag ⊕ selected-child space): the branch selected by the coins, executed in direction
`m`, enabled by the enable wire. -/
noncomputable def brTG4 (U : Bits (FW h j) → Bits (FW h j) → Op (CW ⊕ CD)) (t : Fin h → Bool)
    (σ : Fin 4) (m : Bool) : Op (XBG h j CW CD) :=
  selOpG fun kb : Bits (Fin 1 ⊕ Fin 2) =>
    execOp (branchOps4 (QT U t) ZQ σ (kb ∘ Sum.inr)) m (kb ekG)

/-- **The single call of `Q_t` under the common enable**, read from the enable and coin wires. -/
noncomputable def qCtl4 (U : Bits (FW h j) → Bits (FW h j) → Op (CW ⊕ CD)) (t : Fin h → Bool)
    (σ : Fin 4) : Op (XBG h j CW CD) :=
  condOp (fun r => qEn σ (r (.inl ekG)) (r ∘ Sum.inl ∘ Sum.inr)) (liftOp ιQG (QT U t))

/-- The controlled sector sign, read from the enable and coin wires. -/
noncomputable def zCtl4 (σ : Fin 4) : Op (XBG h j CW CD) :=
  condOp (fun r => zEn σ (r (.inl ekG)) (r ∘ Sum.inl ∘ Sum.inr)) (liftOp ιQG ZQ)

/-- The controlled phases and the controlled flag flip of the branch level. -/
noncomputable def pfCtl4 (σ : Fin 4) (m : Bool) : Op (XBG h j CW CD) :=
  selOpG fun kb : Bits (Fin 1 ⊕ Fin 2) =>
    brPh σ m (kb ekG) (kb ∘ Sum.inr) •
      (if fEn σ (kb ekG) (kb ∘ Sum.inr) then flagFlip else (1 : Op (Unit ⊕ XQ h j CW CD)))

lemma selOpG_liftOp_if (P : Bits (Fin 1 ⊕ Fin 2) → Bool) (A : Op (XQ h j CW CD)) :
    selOpG (fun kb : Bits (Fin 1 ⊕ Fin 2) => liftOp Sum.inr (if P kb then A else 1)) =
      condOp (fun r : Bits (XBG h j CW CD) => P (r ∘ Sum.inl)) (liftOp ιQG A) := by
  have e : (fun kb : Bits (Fin 1 ⊕ Fin 2) => liftOp Sum.inr (if P kb then A else 1)) =
      fun kb => if P kb then liftOp (Sum.inr : XQ h j CW CD → Unit ⊕ XQ h j CW CD) A else 1 := by
    funext kb
    split_ifs
    · rfl
    · exact liftOp_one Sum.inr_injective
  rw [e, selOpG_if]
  unfold ιQG
  rw [liftOp_comp Sum.inr_injective Sum.inr_injective]

/-- **The branch level factorised.** For unitary children, the enabled branch operations of the
scale-`σ` average are the controlled phases and flag flip, and a single call of `Q_t` under the
common enable `qEn`, with the controlled sector sign after it (forward) or before it (adjoint). -/
theorem brTG4_factor {U : Bits (FW h j) → Bits (FW h j) → Op (CW ⊕ CD)}
    (hU : ∀ p r, U p r ∈ Matrix.unitaryGroup (Bits (CW ⊕ CD)) ℂ) (t : Fin h → Bool) (σ : Fin 4)
    (m : Bool) :
    brTG4 U t σ m =
      pfCtl4 σ m * (if m then qCtl4 U t σ * zCtl4 σ else zCtl4 σ * qCtl4 U t σ) := by
  have hb : ∀ kb : Bits (Fin 1 ⊕ Fin 2), execOp (branchOps4 (QT U t) ZQ σ (kb ∘ Sum.inr)) m
      (kb ekG) = (brPh σ m (kb ekG) (kb ∘ Sum.inr) •
        (if fEn σ (kb ekG) (kb ∘ Sum.inr) then flagFlip else 1)) *
      (if m then liftOp Sum.inr (if qEn σ (kb ekG) (kb ∘ Sum.inr) then QT U t else 1) *
          liftOp Sum.inr (if zEn σ (kb ekG) (kb ∘ Sum.inr) then ZQ else 1)
        else liftOp Sum.inr (if zEn σ (kb ekG) (kb ∘ Sum.inr) then ZQ else 1) *
          liftOp Sum.inr (if qEn σ (kb ekG) (kb ∘ Sum.inr) then QT U t else 1)) := by
    intro kb
    rw [execOp_branchOps4 (QT_hermitian hU t) ZQ_hermitian, brImpl, Matrix.smul_mul]
  have hq := selOpG_liftOp_if (h := h) (j := j) (CW := CW) (CD := CD)
    (fun kb => qEn σ (kb ekG) (kb ∘ Sum.inr)) (QT U t)
  have hz := selOpG_liftOp_if (h := h) (j := j) (CW := CW) (CD := CD)
    (fun kb => zEn σ (kb ekG) (kb ∘ Sum.inr)) ZQ
  unfold brTG4 pfCtl4 qCtl4 zCtl4
  simp only [hb]
  cases m
  · simp only [Bool.false_eq_true, if_false]
    rw [← selOpG_mul, ← selOpG_mul, hq, hz]
    rfl
  · simp only [if_true]
    rw [← selOpG_mul, ← selOpG_mul, hq, hz]
    rfl

/-- **The disabled branch level is the identity** on rows with a clear enable wire. -/
lemma brTG4_disabled (U : Bits (FW h j) → Bits (FW h j) → Op (CW ⊕ CD)) (t : Fin h → Bool)
    (σ : Fin 4) (m : Bool) :
    brTG4 U t σ m = selOpG fun kb : Bits (Fin 1 ⊕ Fin 2) =>
      if kb ekG then execOp (branchOps4 (QT U t) ZQ σ (kb ∘ Sum.inr)) m true else 1 := by
  unfold brTG4
  refine congrArg selOpG (funext fun kb => ?_)
  cases kb ekG <;> rfl

/-! ### The colour test, separately from the branch enable -/

/-- **The colour test separated from an arbitrary branch enable**: the core with the reduced
address of `altsG`, controlled by the enable and the colour test, is the selected child `Q`'s
selection `selT` controlled by the enable alone. -/
lemma condOp_colour_core (kids : Bits (FW h j) → Bits (FW h j) → CP)
    (csem : CP → Op (CW ⊕ CD)) (t : Fin h → Bool) (E : Bits (XBG h j CW CD) → Bool) :
    condOp (fun r => E r && colourQ t (r ∘ ιQG))
        (liftOp ιQG (liftOp eQ (flipAll * selOpG (coreE csem (altsG kids t))))) =
      condOp E (liftOp ιQG (selT (fun p r => csem (kids p r)) t)) := by
  rw [← condOp_condOp, ← liftOp_condOp ιQG_injective (colourQ t),
    ← liftOp_eQ_condOp, condOp_colourL_selL]
  rfl

end Node

end Graded
