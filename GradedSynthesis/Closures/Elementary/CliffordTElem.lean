import GradedSynthesis.Endpoint.Counts
import GradedSynthesis.Precision.Upper
import GradedSynthesis.Endpoint.Results

/-!
# Elementary Clifford+`T` gate predicate and strengthened Clifford+`T` upper bound

`Gate.ElemCT` and `Circ.ElemCT` restrict circuits to the elementary Clifford+`T` gate set:
single-qubit Clifford gates `H, X, Z, S, S†`, single-qubit `T` and `T†`, and `CNOT` on two
distinct wires (forbidding Toffoli, `CZ`, and coinciding-wire `CNOT`).

* `Circ.elemCT_expandTof`: replacing every Toffoli of an elementary circuit (`Circ.Elem`) by its
  exact seven-`T` circuit (`Circ.expandTof`) yields an elementary Clifford+`T` circuit
  (`Circ.ElemCT`).
* `UpperStatementCliffordTElem`: strengthens `UpperStatementCliffordT` by replacing
  `w.circ.NoToffoli` with `w.circ.ElemCT`.
* `cliffordTElem_of_upperReal`, `Upper.cliffordTElem_of_fixedAccuracy`, and
  `upperStatementCliffordTElem` prove it with the same constant factor `15`, and
  `cliffordT_of_cliffordTElem` recovers `UpperStatementCliffordT`.
-/

open Matrix

namespace Graded

variable {ι : Type*} [DecidableEq ι]

namespace Gate

/-- Elementary Clifford+`T` gates: single-qubit `H, X, Z, S, S†, T, T†`, and `CNOT` on two
distinct wires (no Toffoli, no `CZ`, no self-`CNOT`). -/
def ElemCT : Gate ι → Prop
  | toffoli _ _ _ => False
  | cz _ _ => False
  | cnot c tg => c ≠ tg
  | _ => True

omit [DecidableEq ι] in
lemma ElemCT.isToffoli_false {g : Gate ι} (h : g.ElemCT) : g.isToffoli = false := by
  cases g with
  | toffoli _ _ _ => exact absurd h id
  | _ => rfl

/-- Every gate in the seven-`T` expansion of an elementary gate is an elementary Clifford+`T`
gate. -/
theorem elemCT_of_mem_expandTof {g g' : Gate ι} (hg : g.Elem) (h : g' ∈ g.expandTof) :
    g'.ElemCT := by
  cases g with
  | toffoli c₁ c₂ tg =>
    obtain ⟨h12, h1t, h2t⟩ := hg
    simp only [expandTof, tofCT] at h
    rw [if_neg (by rintro (h0 | h0); exact h1t h0; exact h2t h0), if_neg h12] at h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl <;> trivial
  | cnot c tg =>
    simp only [expandTof, List.mem_singleton] at h
    subst h
    exact hg
  | cz _ _ => exact absurd hg id
  | t _ => exact absurd hg id
  | tdg _ => exact absurd hg id
  | _ =>
    simp only [expandTof, List.mem_singleton] at h
    subst h
    trivial

end Gate

namespace Circ

/-- Every gate on every branch is an elementary Clifford+`T` gate (no Toffoli, no `CZ`, no
self-`CNOT`). -/
def ElemCT : Circ ι → Prop
  | stop => True
  | gate g c => g.ElemCT ∧ ElemCT c
  | meas _ c₀ c₁ => ElemCT c₀ ∧ ElemCT c₁

omit [DecidableEq ι] in
lemma ElemCT.noToffoli {c : Circ ι} (h : c.ElemCT) : c.NoToffoli := by
  induction c with
  | stop => trivial
  | gate g c ih => exact ⟨h.1.isToffoli_false, ih h.2⟩
  | meas _ c₀ c₁ ih₀ ih₁ => exact ⟨ih₀ h.1, ih₁ h.2⟩

omit [DecidableEq ι] in
lemma ElemCT.seq {c d : Circ ι} (hc : c.ElemCT) (hd : d.ElemCT) : (seq c d).ElemCT := by
  induction c with
  | stop => exact hd
  | gate g c ih => exact ⟨hc.1, ih hc.2⟩
  | meas _ c₀ c₁ ih₀ ih₁ => exact ⟨ih₀ hc.1, ih₁ hc.2⟩

omit [DecidableEq ι] in
lemma elemCT_ofList {gs : List (Gate ι)} (h : ∀ g ∈ gs, g.ElemCT) : (ofList gs).ElemCT := by
  induction gs with
  | nil => trivial
  | cons g gs ih =>
    exact ⟨h g List.mem_cons_self, ih fun g' hg' => h g' (List.mem_cons_of_mem _ hg')⟩

/-- **Replacing every Toffoli of an elementary circuit yields an elementary Clifford+`T`
circuit** (no Toffoli, no `CZ`, no self-`CNOT`). -/
theorem elemCT_expandTof {c : Circ ι} (h : c.Elem) : (expandTof c).ElemCT := by
  induction c with
  | stop => trivial
  | gate g c ih =>
    exact (elemCT_ofList fun g' hg' => Gate.elemCT_of_mem_expandTof h.1 hg').seq (ih h.2)
  | meas _ c₀ c₁ ih₀ ih₁ => exact ⟨ih₀ h.1, ih₁ h.2⟩

end Circ

namespace GradedWitness

/-- Expanding the Toffolis of an elementary witness produces an elementary Clifford+`T` circuit. -/
theorem elemCT_expandTof {N : ℕ} {U : Matrix (Fin N) (Fin N) ℂ} {ε : ℝ}
    {w : GradedWitness N U ε} (h : w.circ.Elem) : w.expandTof.circ.ElemCT :=
  Circ.elemCT_expandTof h

end GradedWitness

/-- For `N ≥ 2`, `0 < ε ≤ 1/2` and every unitary, there is one witness in which every gate on every branch is an
elementary Clifford+`T` gate (`Circ.ElemCT`: no Toffoli, no `CZ`, no self-`CNOT`), and the `T`
count, width, and total operation count obey the upper bounds of Theorem 2.1. -/
def UpperStatementCliffordTElem : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ N : ℕ, 2 ≤ N → ∀ U ∈ Matrix.unitaryGroup (Fin N) ℂ,
    ∀ ε : ℝ, 0 < ε → ε ≤ 1 / 2 → ∃ w : GradedWitness N U ε, w.circ.ElemCT ∧
      (w.tcount : ℝ) ≤ C * (N * Real.sqrt (ell ε) + ell ε) ∧
      (w.width : ℝ) ≤ C * (N * Real.sqrt (ell ε)) ∧
      (w.gateCount : ℝ) ≤
        C * ((N : ℝ) ^ 2 * ell ε / Real.logb 2 (2 + N * ell ε) + ell ε)

/-- `UpperStatementCliffordTElem` implies `UpperStatementCliffordT`. -/
theorem cliffordT_of_cliffordTElem (h : UpperStatementCliffordTElem) :
    UpperStatementCliffordT := by
  obtain ⟨C, hC, h⟩ := h
  refine ⟨C, hC, fun N hN U hU ε h0 h1 => ?_⟩
  obtain ⟨w, hCT, hT, hW, hG⟩ := h N hN U hU ε h0 h1
  exact ⟨w, hCT.noToffoli, hT, hW, hG⟩

/-- **The elementary Clifford+`T` upper bounds follow from the Clifford+Toffoli upper bounds**
by replacing each Toffoli with its exact seven-`T` circuit. -/
theorem cliffordTElem_of_upperReal (h : UpperStatementReal) : UpperStatementCliffordTElem := by
  obtain ⟨C, hC, h⟩ := h
  refine ⟨15 * C, by positivity, fun N hN U hU ε h0 h1 => ?_⟩
  obtain ⟨w, hw⟩ := h N hN U hU ε h0 h1
  have hl := one_le_ell h0 h1
  have hN0 : (0 : ℝ) ≤ N := Nat.cast_nonneg _
  have hs : 0 ≤ Real.sqrt (ell ε) := Real.sqrt_nonneg _
  refine ⟨w.expandTof, w.elemCT_expandTof hw.elem, ?_, ?_, ?_⟩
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

namespace Upper

/-- **The elementary Clifford+`T` form of Theorem 2.1, conditional on Proposition 3.1.** -/
theorem cliffordTElem_of_fixedAccuracy (h : FixedAccuracyStatement) :
    UpperStatementCliffordTElem :=
  cliffordTElem_of_upperReal (upperReal_of_fixedAccuracy h)

end Upper

/-- **Unconditional elementary Clifford+`T` upper bound of Theorem 2.1.** -/
theorem upperStatementCliffordTElem : UpperStatementCliffordTElem :=
  cliffordTElem_of_upperReal upperStatementReal

end Graded
