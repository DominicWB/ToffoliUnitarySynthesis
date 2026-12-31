import GradedSynthesis.Gen.Prg

/-!
# The work of the controller from the size of a description (Theorem 2.2)

For a description without repetitions, the work `Prg.work` of the controller (`Prg.exec`, whose
cost is at most the work, `Prg.exec_cost_le`) is at most the size of the description times
`3 wc + B + 1`, where `B` bounds the cost of computing any correction from a rule of size at most
the size of the description: every gate and register operation is emitted once along every
record and every consumption computes one correction.

* `Prg.RepFree`: no repetition node.
* **`Prg.work_le_size`**: `work wc d ≤ size d · (3 wc + bound (size d) + 1)` for repetition-free
  `d` and a monotone cost bound of the rules.
* `Prg.repFree_seq`: sequencing.
-/

namespace Graded

namespace Gen

namespace Prg

variable {ρ ι : Type*} (S : RuleSem ρ ι)

/-- A description without repetition nodes. -/
def RepFree : Prg ρ ι → Prop
  | gates _ => True
  | feed _ _ _ => True
  | seq a b => RepFree a ∧ RepFree b
  | rep _ _ => False

lemma repFree_seq {a b : Prg ρ ι} : RepFree (seq a b) ↔ RepFree a ∧ RepFree b := Iff.rfl

lemma size_pos : ∀ d : Prg ρ ι, 1 ≤ size S d
  | gates _ => by simp [size]
  | feed _ _ _ => by simp [size]
  | seq _ _ => by simp [size]
  | rep _ _ => by simp [size]

/-- **The work of the controller is at most proportional to the size** of a repetition-free
description, with the factor `3 wc + bound (size d) + 1`. -/
theorem work_le_size (hB : Monotone S.bound) (wc : ℕ) :
    ∀ d : Prg ρ ι, RepFree d → work S wc d ≤ size S d * (3 * wc + S.bound (size S d) + 1)
  | gates l, _ => by
    simp only [work, size]
    nlinarith [Nat.zero_le (S.bound (l.length + 1)), Nat.zero_le wc]
  | feed r o x, _ => by
    simp only [work, size]
    have h1 : S.size x ≤ r.length + o.length + S.size x + 1 := by omega
    have h2 := hB h1
    nlinarith [Nat.zero_le (S.bound (r.length + o.length + S.size x + 1)), Nat.zero_le wc,
      Nat.zero_le (S.bound (S.size x)), Nat.zero_le (o.length), Nat.zero_le (S.size x)]
  | seq a b, ⟨ha, hb⟩ => by
    have iha := work_le_size hB wc a ha
    have ihb := work_le_size hB wc b hb
    simp only [work, size]
    have e1 : size S a ≤ size S a + size S b + 1 := by omega
    have e2 : size S b ≤ size S a + size S b + 1 := by omega
    have b1 := hB e1
    have b2 := hB e2
    have k1 : size S a * (3 * wc + S.bound (size S a) + 1) ≤
        size S a * (3 * wc + S.bound (size S a + size S b + 1) + 1) := by
      apply Nat.mul_le_mul_left; omega
    have k2 : size S b * (3 * wc + S.bound (size S b) + 1) ≤
        size S b * (3 * wc + S.bound (size S a + size S b + 1) + 1) := by
      apply Nat.mul_le_mul_left; omega
    nlinarith [Nat.zero_le (S.bound (size S a + size S b + 1)), Nat.zero_le wc]
  | rep _ _, h => h.elim

end Prg

end Gen

end Graded
