import GradedSynthesis.Semantics.Classical

/-!
# Layers of Hadamard gates

The product of Hadamard gates on a list of distinct wires has entries
`[z = z' off the wires] · ∏_w H(z_w, z'_w)`. When the row (or column) index is `0` on those
wires, every factor is `1/√2`.
-/

open Matrix

namespace Graded

namespace Circ

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Hadamard gates on each wire of a list. -/
def hLayer (ws : List ι) : List (Gate ι) := ws.map Gate.h

lemma tcount_hLayer (ws : List ι) : (ofList (hLayer ws)).tcount = 0 := by
  rw [tcount_ofList]
  have : (Gate.cost ∘ Gate.h : ι → ℕ) = fun _ => 0 := by funext; rfl
  simp [hLayer, this]

lemma listOp_hLayer (ws : List ι) (hnd : ws.Nodup) (z z' : Bits ι) :
    listOp (hLayer ws) z z' =
      if (∀ v, v ∉ ws → z v = z' v) then (ws.map fun w => hadamardMat (z w) (z' w)).prod
      else 0 := by
  induction ws generalizing z' with
  | nil =>
    simp only [hLayer, List.map_nil, listOp, List.prod_nil, List.not_mem_nil, not_false_eq_true,
      forall_const]
    rw [Matrix.one_apply]
    by_cases h : z = z'
    · rw [if_pos h, if_pos (fun v => congrFun h v)]
    · rw [if_neg h, if_neg (fun h' => h (funext h'))]
  | cons w ws ih =>
    have hw : w ∉ ws := (List.nodup_cons.1 hnd).1
    have hnd' : ws.Nodup := (List.nodup_cons.1 hnd).2
    simp only [hLayer, List.map_cons, listOp] at ih ⊢
    rw [Matrix.mul_apply]
    simp_rw [Gate.op_h, oneQ_apply_sum, Finset.mul_sum, mul_ite, mul_zero]
    rw [Finset.sum_comm]
    simp only [Finset.sum_ite_eq', Finset.mem_univ, if_true]
    rw [Fintype.sum_bool]
    simp only [ih hnd']
    have hupd : ∀ (b : Bool) (u : ι), u ∈ ws → Function.update z' w b u = z' u :=
      fun b u hu => Function.update_of_ne (fun (h : u = w) => hw (h ▸ hu)) _ _
    have hprod : ∀ b : Bool, (ws.map fun u => hadamardMat (z u) (Function.update z' w b u)).prod =
        (ws.map fun u => hadamardMat (z u) (z' u)).prod := by
      intro b
      congr 1
      apply List.map_congr_left
      intro u hu
      rw [hupd b u hu]
    simp only [hprod, Function.update_self]
    -- characterise the agreement condition
    have hcond : ∀ b : Bool, (∀ v, v ∉ ws → z v = Function.update z' w b v) ↔
        (z w = b ∧ ∀ v, v ∉ w :: ws → z v = z' v) := by
      intro b
      constructor
      · intro h
        refine ⟨by simpa using h w hw, fun v hv => ?_⟩
        have hv' : v ∉ ws := fun h' => hv (List.mem_cons_of_mem _ h')
        have hvw : v ≠ w := fun h' => hv (h' ▸ List.mem_cons_self)
        rw [h v hv', Function.update_of_ne hvw]
      · rintro ⟨h1, h2⟩ v hv
        by_cases hvw : v = w
        · subst hvw; simp [h1]
        · rw [Function.update_of_ne hvw]
          exact h2 v (by simp [hvw, hv])
    simp only [hcond]
    by_cases hz : ∀ v, v ∉ w :: ws → z v = z' v
    · rw [if_pos hz, List.prod_cons]
      rcases Bool.eq_false_or_eq_true (z w) with hzw | hzw
      · have c1 : (z w = true ∧ ∀ v, v ∉ w :: ws → z v = z' v) := ⟨hzw, hz⟩
        have c2 : ¬(z w = false ∧ ∀ v, v ∉ w :: ws → z v = z' v) := fun h => by
          simp [hzw] at h
        rw [if_pos c1, if_neg c2, hzw]
        ring
      · have c1 : ¬(z w = true ∧ ∀ v, v ∉ w :: ws → z v = z' v) := fun h => by
          simp [hzw] at h
        have c2 : (z w = false ∧ ∀ v, v ∉ w :: ws → z v = z' v) := ⟨hzw, hz⟩
        rw [if_neg c1, if_pos c2, hzw]
        ring
    · have c1 : ¬(z w = true ∧ ∀ v, v ∉ w :: ws → z v = z' v) := fun h => hz h.2
      have c2 : ¬(z w = false ∧ ∀ v, v ∉ w :: ws → z v = z' v) := fun h => hz h.2
      rw [if_neg c1, if_neg c2, if_neg hz]
      ring

lemma hadamardMat_false_left (b : Bool) : hadamardMat false b = invSqrt2 := by
  simp [hadamardMat]

lemma hadamardMat_false_right (b : Bool) : hadamardMat b false = invSqrt2 := by
  simp [hadamardMat]

/-- Row index `0` on the Hadamard wires. -/
lemma listOp_hLayer_zero_left (ws : List ι) (hnd : ws.Nodup) (z z' : Bits ι)
    (hz : ∀ w ∈ ws, z w = false) :
    listOp (hLayer ws) z z' =
      if (∀ v, v ∉ ws → z v = z' v) then invSqrt2 ^ ws.length else 0 := by
  rw [listOp_hLayer ws hnd]
  congr 1
  have : (ws.map fun w => hadamardMat (z w) (z' w)) = ws.map fun _ => invSqrt2 := by
    apply List.map_congr_left
    intro w hw
    rw [hz w hw, hadamardMat_false_left]
  rw [this, List.map_const', List.prod_replicate]

/-- Column index `0` on the Hadamard wires. -/
lemma listOp_hLayer_zero_right (ws : List ι) (hnd : ws.Nodup) (z z' : Bits ι)
    (hz : ∀ w ∈ ws, z' w = false) :
    listOp (hLayer ws) z z' =
      if (∀ v, v ∉ ws → z v = z' v) then invSqrt2 ^ ws.length else 0 := by
  rw [listOp_hLayer ws hnd]
  congr 1
  have : (ws.map fun w => hadamardMat (z w) (z' w)) = ws.map fun _ => invSqrt2 := by
    apply List.map_congr_left
    intro w hw
    rw [hz w hw, hadamardMat_false_right]
  rw [this, List.map_const', List.prod_replicate]

end Circ

end Graded
