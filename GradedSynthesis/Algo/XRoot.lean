import GradedSynthesis.Algo.XTest
import GradedSynthesis.Algo.XRep

/-!
# The root test and the residual update, executed (Section 8, Eq. (249))

At the root of the recursion the compiler of Theorem 2.2 accepts a leaf draw when the actual
block `B` is within `c/4 = 2^{−12}` of the target `A` (`Algo.RootOK`, equality accepted), and
the next target is the residual `2 (A − B)` of Eq. (249). Both are executed here on explicit
matrices over a ranked index `ι` (`RepX`, `Algo/XRep.lean`): the block `XB` at its exponent
`eb` and the target `X` at its exponent `E`.

* **`rootTestC`**: the common exponent `max eb E` (one counted comparison), both aligned to it
  and subtracted (`subAD`), then the executed operator-norm test `normTestC`
  (`Algo/XTest.lean`) in the order of the ranks with `θ = 2^{−12}`, `θ² = 1/2^{24}`.
  **`rootTestC_val`**: its value is `decide (‖B − A‖ ≤ 2^{−10}/4)` whenever `XB` represents `B`
  and `X` represents `A`; `rootTestC_cost_le`: its cost is the comparison, the difference, the
  counted test matrix and at most the charge `Psd.psdCost` of `hintF (B − A)` (the charge of
  `acC` in `Algo/Compile.lean`);
  `rootTestC_cost_le_poly`: an explicit polynomial bound from the widths of the inputs.
* **`residC`**: the block aligned to `E`, the difference and a doubling. **`residC_rep`**: for
  `eb ≤ E` it represents `2 (A − B)` at the exponent `E` again, exactly; `residC_eq_ofMat`: when
  `2 (A − B)` is `MGD E w` (for the targets of the compiler `w = E + 1`, `Algo.inv_next`), the
  result is its canonical representation and has width `w`; `residC_bnd`, `residC_cost_le`: the
  width and the cost from the widths of the inputs.
-/

open Matrix
open scoped Matrix.Norms.L2Operator

namespace Graded

namespace Algo

namespace X

open Exec

/-! ### The root test -/

section Root

variable {ι : Type} [Fintype ι] [DecidableEq ι] [Rk ι]

omit [Fintype ι] [DecidableEq ι] in
/-- A represented matrix, read through the ranking. -/
lemma RepX.submatrix_eqv {e : ℕ} {X : DM (Rk.card ι) (Rk.card ι)} {A : Matrix ι ι ℂ}
    (h : RepX e X A) : (toC e X).submatrix (Rk.eqv ι) (Rk.eqv ι) = A := by
  ext i j; exact h i j

omit [Fintype ι] [DecidableEq ι] in
/-- **The difference at the common exponent**: `subAD` of the representations represents
`B − A` at `max eb E`. -/
lemma RepX.subAligned {eb E : ℕ} {XB X : DM (Rk.card ι) (Rk.card ι)} {A B : Matrix ι ι ℂ}
    (hB : RepX eb XB B) (hA : RepX E X A) : RepX (max eb E) (subAD eb E XB X).val (B - A) := by
  have h := (hB.align (le_max_left eb E)).sub (hA.align (le_max_right eb E))
  simpa only [Algo.X.subAD, val_bind] using h

/-- `(c/4)² = 1/2^{24}` for the root envelope `c = 2^{−10}`. -/
lemma root_sq : ((2⁻¹ : ℝ) ^ 10 / 4) ^ 2 = ((1 : ℕ) : ℝ) / ((2 ^ 24 : ℕ) : ℝ) := by norm_num

variable (ι) in
/-- **The executed root test** `‖B − A‖ ≤ c/4` (`c = 2^{−10}`, equality accepted): the block
`XB` at the exponent `eb` and the target `X` at the exponent `E`, aligned to `max eb E` (a
counted comparison) and subtracted, then the executed operator-norm test with `θ² = 1/2^{24}`
in the order of the ranks of `ι`. -/
def rootTestC (eb E : ℕ) (XB X : DM (Rk.card ι) (Rk.card ι)) : Cnt Bool := do
  let c ← Gen.ltC eb E
  let Y ← subAD eb E XB X
  normTestC (Rk.eqv ι) Y (if c then E else eb) 1 (2 ^ 24)

omit [Fintype ι] [DecidableEq ι] [Rk ι] in
lemma ite_lt_eq_max (eb E : ℕ) : (if eb < E then E else eb) = max eb E := by
  split_ifs <;> omega

/-- **The executed root test decides `‖B − A‖ ≤ c/4`**, equality accepted, whenever `XB`
represents the block `B` and `X` represents the target `A`. -/
theorem rootTestC_val {eb E : ℕ} {XB X : DM (Rk.card ι) (Rk.card ι)} {A B : Matrix ι ι ℂ}
    (hB : RepX eb XB B) (hA : RepX E X A) :
    (rootTestC ι eb E XB X).val = decide (‖B - A‖ ≤ 2⁻¹ ^ 10 / 4) := by
  simp only [rootTestC, val_bind, Gen.ltC_val, decide_eq_true_eq, ite_lt_eq_max]
  rw [normTestC_val _ _ _ (by norm_num) (by positivity) root_sq,
    (hB.subAligned hA).submatrix_eqv]

/-- **The cost of the executed root test**: the comparison of the exponents, the difference,
the counted test matrix and at most the charge `Psd.psdCost` of the integer test matrix
`hintF (B − A)` (as charged by `acC` at the exponent `max eb E`). -/
theorem rootTestC_cost_le {eb E : ℕ} {XB X : DM (Rk.card ι) (Rk.card ι)} {A B : Matrix ι ι ℂ}
    (hB : RepX eb XB B) (hA : RepX E X A) :
    (rootTestC ι eb E XB X).cost ≤ cN eb E + (subAD eb E XB X).cost +
      (hintC (subAD eb E XB X).val (max eb E) 1 (2 ^ 24)).cost +
        Psd.psdCost _ (Psd.ofInt (hintF (B - A) (max eb E) 1 (2 ^ 24))) := by
  have h := normTestC_cost_le (Rk.eqv ι) (subAD eb E XB X).val (max eb E) 1 (2 ^ 24)
  rw [(hB.subAligned hA).submatrix_eqv] at h
  simp only [rootTestC, cost_bind, Gen.ltC_cost, Gen.ltC_val, decide_eq_true_eq, ite_lt_eq_max]
  omega

/-- **The executed root test costs polynomially**: with `XB`, `X` of widths `wB`, `wA`, the
difference has width `W = max wB wA + |eb − E| + 1` and the cost is at most that of `subAD`, of
the test matrix and the bound of `normTest_cost`, with `n = |ι|` and `e = max eb E`. -/
theorem rootTestC_cost_le_poly {eb E wB wA : ℕ} {XB X : DM (Rk.card ι) (Rk.card ι)}
    (hwB : Bnd wB XB) (hwA : Bnd wA X) :
    (rootTestC ι eb E XB X).cost ≤ cN eb E +
      3 * (Rk.card ι * (Rk.card ι * (2 * cB (max wB wA + (max eb E - min eb E) + 1) + 1) + 1)) +
      ((16 * (Rk.card ι + 1) ^ 3 + 2 * max eb E) *
          cB (zH (Rk.card ι) (max eb E) (max wB wA + (max eb E - min eb E) + 1) 1 (2 ^ 24)) +
        5 * (2 * Rk.card ι) ^ 3 * Psd.cQ (4 * Psd.sig (2 * Rk.card ι)
          (hintBound (Rk.card ι) (max eb E) (max wB wA + (max eb E - min eb E) + 1) 1
            (2 ^ 24)))) := by
  have h1 := subAD_cost_le eb E hwB hwA
  have h2 := normTestC_cost_le_poly (Rk.eqv ι) (bnd_subAD eb E hwB hwA) (max eb E) 1 (2 ^ 24)
  simp only [rootTestC, cost_bind, Gen.ltC_cost, Gen.ltC_val, decide_eq_true_eq, ite_lt_eq_max]
  omega

/-- For a block at an exponent `eb ≤ E` the root test works at the exponent `E` of the target:
its cost is at most that of `subAD`, of the test matrix and the charge `Psd.psdCost` of
`hintF (B − A)` at `E`, exactly as in `acC`. -/
theorem rootTestC_cost_le_of_le {eb E : ℕ} (hE : eb ≤ E) {XB X : DM (Rk.card ι) (Rk.card ι)}
    {A B : Matrix ι ι ℂ} (hB : RepX eb XB B) (hA : RepX E X A) :
    (rootTestC ι eb E XB X).cost ≤ cN eb E + (subAD eb E XB X).cost +
      (hintC (subAD eb E XB X).val E 1 (2 ^ 24)).cost +
        Psd.psdCost _ (Psd.ofInt (hintF (B - A) E 1 (2 ^ 24))) := by
  have h := rootTestC_cost_le hB hA
  rw [max_eq_right hE] at h
  exact h

end Root

/-! ### The residual update -/

section Resid

variable {n : ℕ}

/-- **The executed residual update** `2 (A − B)` (Eq. (249)) at the exponent `E` of the target,
for a block at the exponent `eb`: the block aligned to `E`, the difference and a doubling. -/
def residC (eb E : ℕ) (X XB : DM n n) : Cnt (DM n n) := do
  let XB' ← alignD eb E XB
  let D ← subD X XB'
  shlD 1 D

lemma residC_val (eb E : ℕ) (X XB : DM n n) :
    (residC eb E X XB).val = (shlD 1 (subD X (alignD eb E XB).val).val).val := by
  simp [residC]

/-- **The residual is represented exactly at the exponent of the target**: for `eb ≤ E`, if `X`
represents `A` at `E` and `XB` represents `B` at `eb`, the result represents `2 (A − B)` at
`E`. -/
theorem residC_rep {ι : Type} [Rk ι] {eb E : ℕ} (h : eb ≤ E)
    {X XB : DM (Rk.card ι) (Rk.card ι)} {A B : Matrix ι ι ℂ} (hA : RepX E X A)
    (hB : RepX eb XB B) : RepX E (residC eb E X XB).val ((2 : ℂ) • (A - B)) := by
  rw [residC_val]
  have := (hA.sub (hB.align h)).shl 1
  rwa [pow_one] at this

/-- **The residual is the canonical representation** of `2 (A − B)` at `E`, of width `w`,
whenever `2 (A − B)` is `MGD E w` (for the targets of the compiler `w = E + 1`,
`Algo.inv_next`). -/
theorem residC_eq_ofMat {ι : Type} [Rk ι] {eb E w : ℕ} (h : eb ≤ E)
    {X XB : DM (Rk.card ι) (Rk.card ι)} {A B : Matrix ι ι ℂ} (hA : RepX E X A)
    (hB : RepX eb XB B) (hw : MGD E w ((2 : ℂ) • (A - B))) :
    (residC eb E X XB).val = ofMat E ((2 : ℂ) • (A - B)) ∧ Bnd w (residC eb E X XB).val := by
  have hr := residC_rep h hA hB
  have he := hr.eq_ofMat hw
  refine ⟨he, ?_⟩
  rw [he]
  exact bnd_ofM (hw.submatrix _ _)

/-- **The width of the residual** from the widths of the inputs. -/
theorem residC_bnd {eb E wX wB : ℕ} {X XB : DM n n} (hX : Bnd wX X) (hXB : Bnd wB XB) :
    Bnd (max wX (wB + (E - eb)) + 2) (residC eb E X XB).val := by
  rw [residC_val]
  exact bnd_shlD 1 (bnd_subD hX (bnd_alignD eb E hXB))

lemma cell_mono {m n a b : ℕ} (h : a ≤ b) :
    m * (n * (2 * cB a + 1) + 1) ≤ m * (n * (2 * cB b + 1) + 1) := by
  have := cB_mono h
  gcongr

/-- **The cost of the residual**: three counted operations producing `n × n` matrices, on
numbers below `2^W`, `W = max wX (wB + (E − eb)) + 3`. -/
theorem residC_cost_le {eb E wX wB : ℕ} {X XB : DM n n} (hX : Bnd wX X) (hXB : Bnd wB XB) :
    (residC eb E X XB).cost ≤ 3 * (n * (n * (2 * cB (max wX (wB + (E - eb)) + 3) + 1) + 1)) := by
  have h1 := (alignD_cost_le eb E hXB).trans (cell_mono (m := n) (n := n)
    (show wB + (E - eb) + 1 ≤ max wX (wB + (E - eb)) + 3 by omega))
  have h2 := (subD_cost_le hX (bnd_alignD eb E hXB)).trans (cell_mono (m := n) (n := n)
    (show max wX (wB + (E - eb)) ≤ max wX (wB + (E - eb)) + 3 by omega))
  have h3 := (shlD_cost_le 1 (bnd_subD hX (bnd_alignD eb E hXB))).trans
    (cell_mono (m := n) (n := n)
      (show max wX (wB + (E - eb)) + 1 + 1 + 1 ≤ max wX (wB + (E - eb)) + 3 by omega))
  simp only [residC, cost_bind]
  omega

end Resid

end X

end Algo

end Graded
