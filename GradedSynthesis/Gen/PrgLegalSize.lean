import GradedSynthesis.Gen.PrgLegal
import GradedSynthesis.Gen.PrgWork

/-!
# Size, shape and work of the legalised description (Theorem 2.2)

The legalisation `Prg.legalP` (Gen/PrgLegal.lean) replaces every gate by at most three gates and
flags every consumption; the rules keep their size.

* `Prg.size_legalP_le`: the size at most triples.
* `Prg.repFree_legalP`, `Prg.wireBound_legalP`: no repetition is introduced, and the wires of the
  legalised gates are wires of the original gates.
* `Prg.work_legalP_le`: the work of the controller on a repetition-free legalised description,
  from `Prg.work_le_size`.
-/

namespace Graded

namespace Gen

open Exec

/-- The cost bound of the corrections is monotone in the size of the rule. -/
lemma cbound_mono' {n n' : ℕ} (h : n ≤ n') : CRule.cbound n ≤ CRule.cbound n' := by
  unfold CRule.cbound
  have e := CRule.eLoad_mono h h h h h (Nat.mul_le_mul_left 5 h) (le_refl 1) h h h h
  have hc := cB_mono h
  have h1 : n * n ≤ n' * n' := Nat.mul_le_mul h h
  have h2 : n * (cB n + n + n + 3) ≤ n' * (cB n' + n' + n' + 3) := Nat.mul_le_mul h (by omega)
  omega

/-- The cost bound of the legalised corrections is monotone in the size of the rule. -/
lemma lbound_mono : Monotone LRule.lbound := by
  intro n n' h
  unfold LRule.lbound
  have h1 := cbound_mono' h
  have h2 : n * n ≤ n' * n' := Nat.mul_le_mul h h
  have h3 := cB_mono h
  have h4 : (2 * (6 * (n * n) + n) + n) * (3 * cB n + 8) ≤
      (2 * (6 * (n' * n') + n') + n') * (3 * cB n' + 8) := Nat.mul_le_mul (by omega) (by omega)
  omega

namespace Prg

/-- **The legalisation at most triples the size.** -/
theorem size_legalP_le : ∀ d : Prg CRule ℕ,
    size LRule.sem (legalP d) ≤ 3 * size CRule.sem d
  | gates l => by
    simp only [legalP, size, List.length_flatMap]
    have : (l.map fun g => (Gate.legal g).length).sum ≤ (l.map fun _ => 3).sum :=
      List.sum_le_sum fun g _ => g.length_legal_le
    simp only [List.map_const', List.sum_replicate, smul_eq_mul] at this
    omega
  | feed r o x => by
    simp only [legalP, size]
    show r.length + o.length + x.size + 1 ≤ 3 * (r.length + o.length + x.size + 1)
    omega
  | seq a b => by
    have ha := size_legalP_le a
    have hb := size_legalP_le b
    simp only [legalP, size]
    omega
  | rep n a => by
    have ha := size_legalP_le a
    simp only [legalP, size]
    omega

theorem repFree_legalP : ∀ d : Prg CRule ℕ, RepFree d → RepFree (legalP d)
  | gates _, _ => trivial
  | feed _ _ _, _ => trivial
  | seq a b, ⟨ha, hb⟩ => ⟨repFree_legalP a ha, repFree_legalP b hb⟩
  | rep _ _, h => h.elim

/-- The wires of a legalised gate are wires of the gate. -/
lemma mem_wires_legal {g : Gate ℕ} {g' : Gate ℕ} (hg : g' ∈ g.legal) {v : ℕ}
    (hv : v ∈ g'.wires) : v ∈ g.wires := by
  cases g <;> simp only [Gate.legal] at hg <;>
    (try split_ifs at hg) <;>
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hg <;>
    (try rcases hg with rfl | rfl | rfl) <;>
    simp_all [Gate.wires]

/-- The legal gates of a list with wires below `B`, as a predicate on legalised descriptions. -/
def WireBoundL (B : ℕ) : Prg LRule ℕ → Prop
  | gates l => ∀ g ∈ l, ∀ v ∈ g.wires, v < B
  | feed r o _ => (∀ v ∈ r, v < B) ∧ ∀ v ∈ o, v < B
  | seq a b => WireBoundL B a ∧ WireBoundL B b
  | rep _ a => WireBoundL B a

theorem wireBound_legalP {B : ℕ} : ∀ d : Prg CRule ℕ, WireBound B d → WireBoundL B (legalP d)
  | gates l, h => by
    intro g' hg' v hv
    obtain ⟨g, hg, hg'g⟩ := List.mem_flatMap.1 hg'
    exact h g hg v (mem_wires_legal hg'g hv)
  | feed _ _ _, h => h
  | seq a b, ⟨ha, hb⟩ => ⟨wireBound_legalP a ha, wireBound_legalP b hb⟩
  | rep _ a, h => wireBound_legalP a h

/-- **The work of the controller on a legalised repetition-free description.** -/
theorem work_legalP_le (wc : ℕ) (d : Prg CRule ℕ) (hd : RepFree d) :
    work LRule.sem wc (legalP d) ≤
      3 * size CRule.sem d * (3 * wc + LRule.sem.bound (3 * size CRule.sem d) + 1) := by
  have h1 := work_le_size LRule.sem (lbound_mono) wc (legalP d) (repFree_legalP d hd)
  have h2 := size_legalP_le d
  have h3 : LRule.sem.bound (size LRule.sem (legalP d)) ≤ LRule.sem.bound (3 * size CRule.sem d) :=
    lbound_mono h2
  calc work LRule.sem wc (legalP d)
      ≤ size LRule.sem (legalP d) * (3 * wc + LRule.sem.bound (size LRule.sem (legalP d)) + 1) := h1
    _ ≤ 3 * size CRule.sem d * (3 * wc + LRule.sem.bound (3 * size CRule.sem d) + 1) := by
        gcongr

end Prg

end Gen

end Graded
