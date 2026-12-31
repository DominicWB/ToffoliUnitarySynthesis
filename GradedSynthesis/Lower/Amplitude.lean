import GradedSynthesis.Lower.Paths
import GradedSynthesis.Lower.Gauss

/-!
# Amplitudes of a fixed branch of a Clifford and Toffoli circuit

The elementary gates other than the Hadamard gate are monomial with phases in `{1, −1, i, −i}`,
and the Hadamard matrix has entries `±2^{−1/2}`. Hence every entry of the map of a path with `h`
Hadamard gates and elementary steps is `z · 2^{−h/2}` for a Gaussian integer `z`
(`evalPath_GIh`). In particular two nonzero entries have modulus ratio at least `2^{−h/2}` times
the modulus of the larger Gaussian integer, which bounds the precision a fixed branch can resolve.
-/

open Matrix

namespace Graded

namespace Lower

/-- `w = z · 2^{−h/2}` for a Gaussian integer `z`. -/
def GIh (h : ℕ) (w : ℂ) : Prop := ∃ z, IsGI z ∧ w = z * invSqrt2 ^ h

namespace GIh

lemma zero (h : ℕ) : GIh h 0 := ⟨0, IsGI.zero, by simp⟩

lemma add {h : ℕ} {w w' : ℂ} (hw : GIh h w) (hw' : GIh h w') : GIh h (w + w') := by
  obtain ⟨z, hz, rfl⟩ := hw
  obtain ⟨z', hz', rfl⟩ := hw'
  exact ⟨z + z', hz.add hz', by ring⟩

lemma mul_GI {h : ℕ} {w c : ℂ} (hw : GIh h w) (hc : IsGI c) : GIh h (w * c) := by
  obtain ⟨z, hz, rfl⟩ := hw
  exact ⟨z * c, hz.mul hc, by ring⟩

lemma mul_invSqrt2 {h : ℕ} {w : ℂ} (hw : GIh h w) : GIh (h + 1) (w * invSqrt2) := by
  obtain ⟨z, hz, rfl⟩ := hw
  exact ⟨z, hz, by ring⟩

lemma sum {α : Type*} (s : Finset α) {h : ℕ} {f : α → ℂ} (hf : ∀ a ∈ s, GIh h (f a)) :
    GIh h (∑ a ∈ s, f a) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using zero h
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun b hb => hf b (Finset.mem_insert_of_mem hb))

end GIh

lemma isGI_one : IsGI 1 := ⟨1, 0, by simp⟩

lemma isGI_neg {z : ℂ} (h : IsGI z) : IsGI (-z) := by
  obtain ⟨a, b, rfl⟩ := h
  exact ⟨-a, -b, by push_cast; ring⟩

/-- The phases of the elementary gates are Gaussian integers. -/
lemma ph_isGI {ι : Type*} [DecidableEq ι] {g : Gate ι} (hg : g.Elem) (x : Bits ι) :
    IsGI (g.ph x) := by
  cases g with
  | z i =>
    simp only [Gate.ph, phaseOn]
    split_ifs
    · exact isGI_neg isGI_one
    · exact isGI_one
  | s i =>
    simp only [Gate.ph, phaseOn]
    split_ifs
    · exact IsGI.imag
    · exact isGI_one
  | sdg i =>
    simp only [Gate.ph, phaseOn]
    split_ifs
    · exact isGI_neg IsGI.imag
    · exact isGI_one
  | t i => exact absurd hg id
  | tdg i => exact absurd hg id
  | cz a b => exact absurd hg id
  | _ => exact isGI_one

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- **Entries of a path map** with elementary steps lie in `2^{−h/2} ℤ[i]`, `h` the number of
Hadamard gates. -/
theorem evalPath_GIh (p : List (Step ι)) (hp : ∀ s ∈ p, s.Elem) (x w : Bits ι) :
    GIh (p.map Step.had).sum (evalPath p x w) := by
  induction p generalizing w with
  | nil =>
    simp only [evalPath, List.map_nil, List.sum_nil, Matrix.one_apply]
    split_ifs
    · exact ⟨1, isGI_one, by simp⟩
    · exact GIh.zero 0
  | cons s p ih =>
    have hp' : ∀ s ∈ p, s.Elem := fun s hs => hp s (List.mem_cons_of_mem _ hs)
    have hs : s.Elem := hp s List.mem_cons_self
    simp only [evalPath, List.map_cons, List.sum_cons]
    cases s with
    | meas i b =>
      simp only [Step.op, Circ.proj, Step.had, zero_add]
      rw [mul_mono_apply]
      exact (ih hp' _).mul_GI (by split_ifs; exacts [isGI_one, IsGI.zero])
    | gate g =>
      have hg : g.Elem := hs
      cases g with
      | h j =>
        simp only [Step.op, Gate.op_h, Step.had]
        rw [Matrix.mul_apply]
        simp_rw [oneQ_apply_sum, Finset.mul_sum, mul_ite, mul_zero]
        rw [Finset.sum_comm]
        simp only [Finset.sum_ite_eq', Finset.mem_univ, if_true]
        rw [add_comm]
        refine GIh.sum _ fun b _ => ?_
        have hh : hadamardMat b (w j) = invSqrt2 * (if b && w j then -1 else 1) := by
          simp only [hadamardMat, Matrix.of_apply]; split_ifs <;> ring
        rw [hh, show evalPath p x (Function.update w j b) *
            (invSqrt2 * (if b && w j then -1 else 1)) =
          evalPath p x (Function.update w j b) * (if b && w j then -1 else 1) * invSqrt2 by ring]
        exact ((ih hp' _).mul_GI (by split_ifs; exacts [isGI_neg isGI_one, isGI_one])).mul_invSqrt2
      | _ =>
        simp only [Step.op, Step.had, zero_add]
        rw [Gate.op_eq_mono _ rfl, mul_mono_apply]
        exact (ih hp' _).mul_GI (ph_isGI hg _)

end Lower

end Graded
