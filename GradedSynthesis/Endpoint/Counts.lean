import GradedSynthesis.Endpoint.ExpandTof
import GradedSynthesis.Semantics.Elementary

/-!
# Simultaneous resource bounds: counts of a circuit witness and the upper-bound statements

The counts of Theorem 2.1 for one circuit witness (`GradedWitness`, `Endpoint.lean`):

* `GradedWitness.tofCount`: the Toffoli gates on the most expensive measurement record;
* `GradedWitness.width`: the allocated qubits, an upper bound on the peak number of live qubits;
* `GradedWitness.gateCount`: all elementary operations. The preparations of the allocated qubits
  other than the `⌈log₂ N⌉` qubits carrying the input are charged once (`prepCount`), and every
  gate and measurement on the most expensive record is charged by `Circ.opCount`. A reset is a
  measurement followed by a conditional `X` and is charged for both.

`SimBounds C x w` is the conjunction of the three bounds of Eqs. (5)–(7) at precision `x`, for the
one elementary circuit of `w`.

The statements, as propositions (proved in `Endpoint/Results.lean`):

* `UpperStatement`: Theorem 2.1's upper bounds for unitary targets of dimension `N ≥ 2` for integer precision `p ≥ 1` and error `2^{-p}`;
* `UpperStatementReal`: the same for a real error `0 < ε ≤ 1/2` with `ℓ = log₂ (1/ε)`;
  `upperReal_of_upper` deduces it from `UpperStatement` with `p = ⌈ℓ⌉`;
* `UpperStatementCliffordT` gives `NoToffoli`. The elementary `ElemCT` conclusion is in `Graded.UpperStatementCliffordTElem`.
  `cliffordT_of_upperReal` derives the former by expanding each Toffoli into seven `T` or `T†` gates.
* `TradeStatement`: the bounds of Appendix E, Eqs. (E15)–(E17) of Proposition E.1, with smaller width at very
  high precision.
-/

open Matrix

namespace Graded

namespace GradedWitness

variable {N : ℕ} {U : Matrix (Fin N) (Fin N) ℂ} {ε : ℝ} (w : GradedWitness N U ε)

/-- The Toffoli gates on the most expensive measurement record. -/
def tofCount : ℕ := w.circ.tofCount

/-- The qubits prepared in `|0⟩` at the start: all allocated qubits except the `⌈log₂ N⌉` qubits
that carry the input. -/
def prepCount : ℕ := (w.n - Nat.clog 2 N) + Fintype.card w.A + Fintype.card w.T

/-- The number of elementary operations: the initial preparations, and every gate and measurement
on the most expensive measurement record. -/
def gateCount : ℕ := w.prepCount + w.circ.opCount

lemma prepCount_le_width : w.prepCount ≤ w.width := by
  simp only [prepCount, width, Fintype.card_sum, Fintype.card_fin]
  omega

/-- The same witness with a weaker error bound. -/
def weaken {ε' : ℝ} (h : ε ≤ ε') : GradedWitness N U ε' where
  n := w.n
  A := w.A
  T := w.T
  circ := w.circ
  V := w.V
  dim_le := w.dim_le
  records := w.records
  diamond := w.diamond.mono h

@[simp] lemma weaken_circ {ε' : ℝ} (h : ε ≤ ε') : (w.weaken h).circ = w.circ := rfl
@[simp] lemma weaken_tofCount {ε' : ℝ} (h : ε ≤ ε') : (w.weaken h).tofCount = w.tofCount := rfl
@[simp] lemma weaken_width {ε' : ℝ} (h : ε ≤ ε') : (w.weaken h).width = w.width := rfl
@[simp] lemma weaken_gateCount {ε' : ℝ} (h : ε ≤ ε') :
    (w.weaken h).gateCount = w.gateCount := rfl

/-- The witness with its circuit rewritten in the elementary gate set (`Circ.legal`). -/
def legal : GradedWitness N U ε where
  n := w.n
  A := w.A
  T := w.T
  circ := w.circ.legal
  V := w.V
  dim_le := w.dim_le
  records := Circ.implements_legal w.records
  diamond := w.diamond

lemma elem_legal (h : w.circ.NoT) : w.legal.circ.Elem := Circ.elem_legal h
lemma tofCount_legal_le : w.legal.tofCount ≤ w.tofCount := Circ.tofCount_legal_le _
@[simp] lemma width_legal : w.legal.width = w.width := rfl

lemma gateCount_legal_le : w.legal.gateCount ≤ 3 * w.gateCount := by
  have h := Circ.opCount_legal_le w.circ
  change w.prepCount + w.circ.legal.opCount ≤ 3 * (w.prepCount + w.circ.opCount)
  omega

/-- The expansion of the Toffolis has at most fifteen times the number of operations, counting
the same initial preparations. -/
lemma gateCount_expandTof_le : w.expandTof.gateCount ≤ 15 * w.gateCount := by
  have h := Circ.opCount_expandTof_le' w.circ
  change w.prepCount + w.circ.expandTof.opCount ≤ 15 * (w.prepCount + w.circ.opCount)
  omega

/-- More precisely, the expansion adds at most fourteen operations per Toffoli. -/
lemma gateCount_expandTof_le' : w.expandTof.gateCount ≤ w.gateCount + 14 * w.tofCount := by
  have h := Circ.opCount_expandTof_le w.circ
  change w.prepCount + w.circ.expandTof.opCount ≤ w.prepCount + w.circ.opCount + 14 * w.tofCount
  unfold tofCount
  omega

/-- For a circuit satisfying `NoT`, the expansion uses at most seven `T` gates per Toffoli. -/
lemma tcount_expandTof_le_tofCount (h : w.circ.NoT) : w.expandTof.tcount ≤ 7 * w.tofCount := by
  have h1 := w.tcount_expandTof_le
  rwa [show w.tcount = w.tofCount from Circ.tcount_eq_tofCount h] at h1

end GradedWitness

/-! ### The simultaneous bounds of Theorem 2.1 -/

/-- **The three bounds of Eqs. (5)–(7) for one circuit of Clifford gates and Toffoli instructions**, at
precision parameter `x`. `Graded.SimBoundsCT` states them for the `T` count of the circuit in which
every instruction is replaced by its exact Clifford+`T` circuit. The Toffoli count is at most `C (N √x + x)`, the number of qubits at most `C N √x`, and the number of
elementary operations at most `C (N² x / log₂ (2 + N x) + x)`. -/
structure SimBounds (C x : ℝ) {N : ℕ} {U : Matrix (Fin N) (Fin N) ℂ} {ε : ℝ}
    (w : GradedWitness N U ε) : Prop where
  elem : w.circ.Elem
  tof : (w.tofCount : ℝ) ≤ C * (N * Real.sqrt x + x)
  width : (w.width : ℝ) ≤ C * (N * Real.sqrt x)
  gates : (w.gateCount : ℝ) ≤ C * ((N : ℝ) ^ 2 * x / Real.logb 2 (2 + N * x) + x)

/-- **Upper bounds of Theorem 2.1 at integer precision.** One constant bounds, for every `N ≥ 2`,
every precision `p ≥ 1` and every `N`-dimensional unitary, the Toffoli count, width and gate count
of one elementary circuit with full-output diamond error at most `2^{-p}`. -/
def UpperStatement : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ N : ℕ, 2 ≤ N → ∀ p : ℕ, 1 ≤ p → ∀ U ∈ Matrix.unitaryGroup (Fin N) ℂ,
    ∃ w : GradedWitness N U ((1 / 2 : ℝ) ^ p), SimBounds C p w

/-- **Upper bounds of Theorem 2.1**, for unitary targets with `N ≥ 2` and every real error `0 < ε ≤ 1/2`, with
`ℓ = log₂ (1/ε)`.

The count here is that of the Toffoli instructions; `Graded.upper_instructions` gives the bounds for
the `T` count of the paper. -/
def UpperStatementReal : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ N : ℕ, 2 ≤ N → ∀ U ∈ Matrix.unitaryGroup (Fin N) ℂ,
    ∀ ε : ℝ, 0 < ε → ε ≤ 1 / 2 → ∃ w : GradedWitness N U ε, SimBounds C (ell ε) w

/-- The `NoToffoli` variant under the hypotheses of `Graded.UpperStatementCliffordT` bounds the `T`
count, width and operations as in Eqs. (5)–(7). See `Graded.UpperStatementCliffordTElem` for `ElemCT`. -/
def UpperStatementCliffordT : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ N : ℕ, 2 ≤ N → ∀ U ∈ Matrix.unitaryGroup (Fin N) ℂ,
    ∀ ε : ℝ, 0 < ε → ε ≤ 1 / 2 → ∃ w : GradedWitness N U ε, w.circ.NoToffoli ∧
      (w.tcount : ℝ) ≤ C * (N * Real.sqrt (ell ε) + ell ε) ∧
      (w.width : ℝ) ≤ C * (N * Real.sqrt (ell ε)) ∧
      (w.gateCount : ℝ) ≤
        C * ((N : ℝ) ^ 2 * ell ε / Real.logb 2 (2 + N * ell ε) + ell ε)

/-- **The bounds of Appendix E, Eqs. (E15)–(E17)**: the Toffoli bound of Theorem 2.1 with width
`O(min(N √p, N²) + log (2 + p))` and `O(N² p / log (2 + N) + p)` elementary operations for `N ≥ 2`, `p ≥ 1` and unitary targets.

The count here is that of the Toffoli instructions; `Graded.tradeOutputStatementCliffordT` gives the
bounds for the `T` count of the paper. -/
def TradeStatement : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ N : ℕ, 2 ≤ N → ∀ p : ℕ, 1 ≤ p → ∀ U ∈ Matrix.unitaryGroup (Fin N) ℂ,
    ∃ w : GradedWitness N U ((1 / 2 : ℝ) ^ p), w.circ.Elem ∧
      (w.tofCount : ℝ) ≤ C * (N * Real.sqrt p + p) ∧
      (w.width : ℝ) ≤ C * (min (N * Real.sqrt p) ((N : ℝ) ^ 2) + Real.logb 2 (2 + p)) ∧
      (w.gateCount : ℝ) ≤ C * ((N : ℝ) ^ 2 * p / Real.logb 2 (2 + N) + p)

/-! ### From integer precision to a real error -/

lemma one_le_ell {ε : ℝ} (h0 : 0 < ε) (h1 : ε ≤ 1 / 2) : 1 ≤ ell ε := by
  unfold ell
  rw [Real.le_logb_iff_rpow_le (by norm_num) (by positivity), Real.rpow_one, le_div_iff₀ h0]
  linarith

lemma half_pow_le {ε : ℝ} (h0 : 0 < ε) {p : ℕ} (hp : ell ε ≤ p) : (1 / 2 : ℝ) ^ p ≤ ε := by
  unfold ell at hp
  rw [Real.logb_le_iff_le_rpow (by norm_num) (by positivity), Real.rpow_natCast] at hp
  rw [one_div, inv_pow, inv_le_comm₀ (by positivity) h0, ← one_div]
  exact hp

/-- For `C ≥ 0` and `x > 0`, the bounds at a precision between `x` and `2 x` imply the bounds at `x`, with twice the
constant. -/
lemma SimBounds.of_le {C x y : ℝ} (hC : 0 ≤ C) (hx : 0 < x) (hxy : x ≤ y) (hy : y ≤ 2 * x)
    {N : ℕ} {U : Matrix (Fin N) (Fin N) ℂ} {ε : ℝ} {w : GradedWitness N U ε}
    (h : SimBounds C y w) : SimBounds (2 * C) x w := by
  have hN : (0 : ℝ) ≤ N := Nat.cast_nonneg _
  have hs : Real.sqrt y ≤ 2 * Real.sqrt x := by
    calc Real.sqrt y ≤ Real.sqrt (2 ^ 2 * x) := Real.sqrt_le_sqrt (by linarith)
      _ = 2 * Real.sqrt x := by rw [Real.sqrt_mul (by norm_num), Real.sqrt_sq (by norm_num)]
  have hsx : 0 ≤ Real.sqrt x := Real.sqrt_nonneg x
  have hlog : 0 < Real.logb 2 (2 + N * x) :=
    Real.logb_pos (by norm_num) (by nlinarith)
  refine ⟨h.elem, h.tof.trans ?_, h.width.trans ?_, h.gates.trans ?_⟩
  · have h1 : (N : ℝ) * Real.sqrt y + y ≤ 2 * (N * Real.sqrt x + x) := by nlinarith
    calc C * (N * Real.sqrt y + y) ≤ C * (2 * (N * Real.sqrt x + x)) :=
          mul_le_mul_of_nonneg_left h1 hC
      _ = 2 * C * (N * Real.sqrt x + x) := by ring
  · have h1 : (N : ℝ) * Real.sqrt y ≤ 2 * (N * Real.sqrt x) := by nlinarith
    calc C * (N * Real.sqrt y) ≤ C * (2 * (N * Real.sqrt x)) :=
          mul_le_mul_of_nonneg_left h1 hC
      _ = 2 * C * (N * Real.sqrt x) := by ring
  · have hmono : Real.logb 2 (2 + N * x) ≤ Real.logb 2 (2 + N * y) :=
      Real.logb_le_logb_of_le (by norm_num) (by positivity) (by nlinarith)
    have h1 : (N : ℝ) ^ 2 * y / Real.logb 2 (2 + N * y) ≤
        2 * ((N : ℝ) ^ 2 * x / Real.logb 2 (2 + N * x)) := by
      calc (N : ℝ) ^ 2 * y / Real.logb 2 (2 + N * y)
          ≤ (N : ℝ) ^ 2 * (2 * x) / Real.logb 2 (2 + N * x) := by
            apply div_le_div₀ (by positivity) _ hlog hmono
            exact mul_le_mul_of_nonneg_left hy (by positivity)
        _ = 2 * ((N : ℝ) ^ 2 * x / Real.logb 2 (2 + N * x)) := by ring
    have h2 : (N : ℝ) ^ 2 * y / Real.logb 2 (2 + N * y) + y ≤
        2 * ((N : ℝ) ^ 2 * x / Real.logb 2 (2 + N * x) + x) := by linarith
    calc C * ((N : ℝ) ^ 2 * y / Real.logb 2 (2 + N * y) + y)
        ≤ C * (2 * ((N : ℝ) ^ 2 * x / Real.logb 2 (2 + N * x) + x)) :=
          mul_le_mul_of_nonneg_left h2 hC
      _ = 2 * C * ((N : ℝ) ^ 2 * x / Real.logb 2 (2 + N * x) + x) := by ring

lemma SimBounds.weaken {C x : ℝ} {N : ℕ} {U : Matrix (Fin N) (Fin N) ℂ} {ε ε' : ℝ}
    {w : GradedWitness N U ε} (h : SimBounds C x w) (hε : ε ≤ ε') :
    SimBounds C x (w.weaken hε) :=
  ⟨h.elem, h.tof, h.width, h.gates⟩

/-- **The real-error upper bounds follow from those at integer precision**, with `p = ⌈ℓ⌉`. -/
theorem upperReal_of_upper (h : UpperStatement) : UpperStatementReal := by
  obtain ⟨C, hC, h⟩ := h
  refine ⟨2 * C, by positivity, fun N hN U hU ε h0 h1 => ?_⟩
  have hl := one_le_ell h0 h1
  have hp : ell ε ≤ ⌈ell ε⌉₊ := Nat.le_ceil _
  have hp1 : 1 ≤ ⌈ell ε⌉₊ := by
    have : (1 : ℝ) ≤ ⌈ell ε⌉₊ := hl.trans hp
    exact_mod_cast this
  have hp2 : (⌈ell ε⌉₊ : ℝ) ≤ 2 * ell ε := by
    have := (Nat.ceil_lt_add_one (by linarith : 0 ≤ ell ε)).le
    linarith
  obtain ⟨w, hw⟩ := h N hN ⌈ell ε⌉₊ hp1 U hU
  exact ⟨w.weaken (half_pow_le h0 hp),
    (hw.weaken _).of_le hC.le (by linarith) hp hp2⟩

/-- `UpperStatementReal` implies the `NoToffoli` resource bounds of `UpperStatementCliffordT` by replacing
each Toffoli with its exact seven-`T` circuit. -/
theorem cliffordT_of_upperReal (h : UpperStatementReal) : UpperStatementCliffordT := by
  obtain ⟨C, hC, h⟩ := h
  refine ⟨15 * C, by positivity, fun N hN U hU ε h0 h1 => ?_⟩
  obtain ⟨w, hw⟩ := h N hN U hU ε h0 h1
  have hl := one_le_ell h0 h1
  have hN0 : (0 : ℝ) ≤ N := Nat.cast_nonneg _
  have hs : 0 ≤ Real.sqrt (ell ε) := Real.sqrt_nonneg _
  refine ⟨w.expandTof, w.noToffoli_expandTof, ?_, ?_, ?_⟩
  · have h7 : (w.expandTof.tcount : ℝ) ≤ 7 * w.tofCount := by
      exact_mod_cast w.tcount_expandTof_le_tofCount hw.elem.noT
    have h' : 0 ≤ C * (N * Real.sqrt (ell ε) + ell ε) := by positivity
    have := hw.tof
    linarith
  · rw [w.width_expandTof]
    have h' : 0 ≤ C * (N * Real.sqrt (ell ε)) := by positivity
    have := hw.width
    linarith
  · have h15 : (w.expandTof.gateCount : ℝ) ≤ 15 * w.gateCount := by
      exact_mod_cast w.gateCount_expandTof_le
    have := hw.gates
    linarith

end Graded
