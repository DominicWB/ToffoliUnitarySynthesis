import GradedSynthesis.Colour.FedChain

/-!
# Chains of consumers on an arbitrary layout

Circuit `i` consumes its pending operator `S i` and applies `O i` on every input whose rows
satisfy `Adm i`, with the records `teleWeights a`. If the pending operators of the other members
and the operators of the other members change only wires that the admissibility of `i` does not
read, and every operator commutes with the pending operators of the other members, then the
members of a list, run in order, take the product of the pending operators to the product of
the operators, the first member acting first, with the records `teleWeights (a · length)`
(`records_chainX`).
-/

open Matrix

set_option linter.unusedSectionVars false

namespace Graded

namespace Colour

open Supply Parity

section Chain

variable {ι : Type} [Fintype ι] [DecidableEq ι] {α : Type*}

/-- The members of a list, one after another. -/
def chainX (c : α → Circ ι) : List α → Circ ι
  | [] => Circ.stop
  | i :: cs => (c i).seq (chainX c cs)

/-- **The records of a chain of consumers on an arbitrary layout.** -/
theorem records_chainX (c : α → Circ ι) (S O : α → Op ι) (Adm : α → Bits ι → Prop)
    (U V : α → ι → Prop) (a : ℕ)
    (hSU : ∀ i, Supply.Pres (S i) (U i)) (hOV : ∀ i, Supply.Pres (O i) (V i))
    (hSA : ∀ i, Indep (fun v => ∃ i', i' ≠ i ∧ U i' v) (Adm i))
    (hOA : ∀ i, Indep (fun v => ∃ i', i' ≠ i ∧ V i' v) (Adm i))
    (hOS : ∀ i i', i ≠ i' → Commute (O i) (S i'))
    {Kc : Type*} [Fintype Kc] [DecidableEq Kc]
    (hrec : ∀ i (E : Matrix (Bits ι) Kc ℂ), (∀ z k', E z k' ≠ 0 → Adm i z) →
      RecordsAre (c i) (S i * E) (O i * E) 1 (teleWeights a)) :
    ∀ (cs : List α), cs.Nodup → ∀ (E : Matrix (Bits ι) Kc ℂ),
      (∀ z k', E z k' ≠ 0 → ∀ i ∈ cs, Adm i z) →
      RecordsAre (chainX c cs) ((cs.map S).prod * E) ((cs.map O).reverse.prod * E) 1
        (teleWeights (a * cs.length))
  | [], _, E, _ => by
    have hzero : teleWeights 0 = [1] := by simp [teleWeights, allBits]
    simp only [List.map_nil, List.prod_nil, List.reverse_nil, List.length_nil, mul_zero, hzero,
      Matrix.one_mul]
    rw [chainX, RecordsAre.stop_iff]
    simp
  | i :: cs, hcs, E, hE => by
    have hi : i ∉ cs := (List.nodup_cons.1 hcs).1
    -- the other members' pending operators keep the rows admissible for `i`
    have hS : Supply.Pres (cs.map S).prod (fun v => ∃ i', i' ≠ i ∧ U i' v) := by
      refine pres_list_prod _ fun X hX => ?_
      obtain ⟨i', hi', rfl⟩ := List.mem_map.1 hX
      exact pres_mono' (hSU i') fun v hv => ⟨i', fun e => hi (e ▸ hi'), hv⟩
    have hE1 : ∀ z k', ((cs.map S).prod * E) z k' ≠ 0 → Adm i z :=
      supp_mul_of_pres hS (hSA i) fun z k' hz => hE z k' hz i List.mem_cons_self
    have h1 := hrec i ((cs.map S).prod * E) hE1
    -- the operator of `i` keeps the rows admissible for the later members
    have hE2 : ∀ z k', (O i * E) z k' ≠ 0 → ∀ i' ∈ cs, Adm i' z := by
      intro z k' hz i' hi'
      have hne : i ≠ i' := fun e => hi (e ▸ hi')
      exact supp_mul_of_pres (pres_mono' (hOV i) fun v hv => ⟨i, hne, hv⟩) (hOA i')
        (fun z k' hz => hE z k' hz i' (List.mem_cons_of_mem _ hi')) z k' hz
    have h2 := records_chainX c S O Adm U V a hSU hOV hSA hOA hOS hrec cs hcs.tail (O i * E) hE2
    -- the operator of `i` commutes with the later pending operators
    have hcomm : O i * (cs.map S).prod = (cs.map S).prod * O i := by
      refine (Commute.list_prod_right _ _ fun X hX => ?_).eq
      obtain ⟨i', hi', rfl⟩ := List.mem_map.1 hX
      exact hOS i i' fun e => hi (e ▸ hi')
    have h1' := h1.congr_out (E₁ := (cs.map S).prod * (O i * E)) (V₁ := 1) (by
      rw [Matrix.mul_one, Matrix.mul_one, ← Matrix.mul_assoc, hcomm, Matrix.mul_assoc])
    have h3 := h1'.seq h2
    rw [Matrix.mul_one, teleWeights_seq] at h3
    have e1 : ((i :: cs).map S).prod * E = S i * ((cs.map S).prod * E) := by
      rw [List.map_cons, List.prod_cons, Matrix.mul_assoc]
    have e2 : ((i :: cs).map O).reverse.prod * E = (cs.map O).reverse.prod * (O i * E) := by
      rw [List.map_cons, List.reverse_cons, List.prod_append, List.prod_singleton,
        Matrix.mul_assoc]
    have e3 : a * (i :: cs).length = a + a * cs.length := by
      rw [List.length_cons]; ring
    rw [e1, e2, e3, chainX]
    exact h3

end Chain

end Colour

end Graded
