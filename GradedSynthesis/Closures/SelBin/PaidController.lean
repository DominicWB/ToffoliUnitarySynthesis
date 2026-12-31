import GradedSynthesis.Gen.BinSelRes

/-! Charge the output stream, including every feed-forward correction. -/

namespace Graded.Algo.X.Paid

open Exec Gen Gen.Prg

/-- Each append in the legalisation pass already pays for its segment. -/
lemma flat_length (xs : List (Gate ℕ)) :
    (flatMapC legalR xs).val.length ≤ (flatMapC legalR xs).cost := by
  induction xs with
  | nil => simp [flatMapC]
  | cons g xs ih =>
    simp only [flatMapC, cost_bind, val_bind, appendC_val, List.length_append, appendC_cost]
    omega

theorem correction_length (x : LRule) (s : Bits (Fin (LRule.sem.m x))) :
    (LRule.sem.corrC x s).val.length ≤ LRule.sem.bound (LRule.sem.size x) := by
  change (LRule.corrC x s).val.length ≤ LRule.lbound x.2.size
  by_cases hx : x.1 = true
  · have h := LRule.corrC_cost_le x s
    simp only [LRule.corrC, hx, if_true, cost_bind, val_bind] at h ⊢
    exact (flat_length _).trans (le_trans (Nat.le_add_left _ _) h)
  · simp only [LRule.corrC, if_neg hx]
    have h := x.2.corrC_length_le s
    have ht := x.2.le_size_tN
    have hm := Nat.mul_le_mul ht ht
    unfold LRule.lbound CRule.cbound
    omega

/-- The action count is bounded even for ill-shaped feeds and short records. -/
theorem action_count (wc : ℕ) (hw : 1 ≤ wc) : ∀ (d : Prg LRule ℕ) (ω : List Bool),
    (Prg.exec LRule.sem wc d ω).val.1.length ≤ Prg.work LRule.sem wc d
  | .gates gs, ω => by
    simp only [Prg.exec, val_bind, val_pure, emit, List.length_map, work]
    exact (Nat.le_mul_of_pos_left _ hw).trans (Nat.le_add_right _ _)
  | .feed r o x, ω => by
    by_cases h : r.length = LRule.sem.m x ∧ o.length = LRule.sem.m x
    · simp only [Prg.exec, dif_pos h, val_bind, val_pure, emit, List.length_append,
        List.length_map, work]
      have h1 : (Circ.cxReg (reg o h.2) (reg r h.1)).length = LRule.sem.m x := by
        simp [Circ.cxReg]
      have h2 := length_regOps (reg r h.1) ω
      have h3 := correction_length x (Circ.regBits (LRule.sem.m x) ω)
      have h4 := Nat.le_mul_of_pos_left (3 * r.length) hw
      omega
    · simp [Prg.exec, dif_neg h]
  | .seq a b, ω => by
    simp only [Prg.exec, val_bind, val_pure, List.length_append, work]
    have h1 := action_count wc hw a ω
    have h2 := action_count wc hw b (Prg.exec LRule.sem wc a ω).val.2
    omega
  | .rep n a, ω => by
    simp only [Prg.exec, work]
    induction n generalizing ω with
    | zero => simp [repC]
    | succ n ih =>
      have h1 := action_count wc hw a ω
      have h2 := ih (Prg.exec LRule.sem wc a ω).val.2
      simp only [repC, val_bind, val_pure, List.length_append, Nat.succ_mul]
      omega

/-- A separate final write of the full action stream at wc per action.
The suffix is the unused input cursor. -/
def controller (wc : ℕ) (d : Prg LRule ℕ) (ω : List Bool) :
    Cnt (List (Act ℕ) × List Bool) := do
  let a ← Prg.exec LRule.sem wc d ω
  let out ← Prg.emit wc a.1
  pure (out, a.2)

theorem controller_val (wc : ℕ) (d : Prg LRule ℕ) (ω : List Bool) :
    (controller wc d ω).val = (Prg.circ LRule.sem d).run ω := by
  change (Prg.exec LRule.sem wc d ω).val = _
  exact Prg.exec_val _ _ _ _

theorem controller_cost (wc : ℕ) (hw : 1 ≤ wc) (d : Prg LRule ℕ) (ω : List Bool) :
    (controller wc d ω).cost ≤ (wc + 1) * Prg.work LRule.sem wc d := by
  have hc := Prg.exec_cost_le LRule.sem wc d ω
  have ha := Nat.mul_le_mul_left wc (action_count wc hw d ω)
  simp only [controller, cost_bind, Prg.emit, cost_pure, Nat.succ_mul wc]
  omega

end Graded.Algo.X.Paid
