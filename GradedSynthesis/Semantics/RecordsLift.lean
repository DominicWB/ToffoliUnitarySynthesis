import GradedSynthesis.Semantics.Transfer
import GradedSynthesis.Semantics.SelTeleport

/-!
# Relabelling a record theorem onto a larger wire set

A circuit `c` on the wires `ι` acts on the wires `κ` through an injective placement `f : ι → κ` as
`c.map f`. An input `E` on `κ` is an input on `ι` whose columns also carry the values of the
other wires (`reshape`), and a lifted operator acts on it as the original operator on the
reshaped input (`liftOp_mul_apply`). Hence a record theorem stated for **every** input on `ι`
whose rows satisfy `P` transfers to `c.map f`, for every input on `κ` whose rows satisfy `P` on the
image of `f`, with the same records and weights (`RecordsAre.map_of`). The other wires are
arbitrary and coherent: they may carry other pending states or data.

* `liftOp_mono_id_of_inj`, `liftOp_selQ`, `liftOp_hReg`: a lifted diagonal phase, a lifted
  label-selected phase and lifted Hadamards are the same operators on the placed wires.
-/

open Matrix

namespace Graded

variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

/-- An input on `κ` viewed as an input on `ι`: the values of the other wires go into the
columns. -/
noncomputable def reshape (f : ι → κ) {K : Type*} (E : Matrix (Bits κ) K ℂ) :
    Matrix (Bits ι) (Bits κ × K) ℂ :=
  Matrix.of fun u p => E (Function.extend f u p.1) p.2

/-- **A lifted operator on an input** is the original operator on the reshaped input. -/
lemma liftOp_mul_apply {f : ι → κ} (hf : Function.Injective f) (M : Op ι) {K : Type*}
    (E : Matrix (Bits κ) K ℂ) (z : Bits κ) (k : K) :
    (liftOp f M * E) z k = (M * reshape f E) (z ∘ f) (z, k) := by
  rw [Matrix.mul_apply, Matrix.mul_apply]
  simp only [liftOp_apply hf, ite_mul, zero_mul, reshape, Matrix.of_apply]
  rw [← Finset.sum_filter]
  refine Finset.sum_nbij' (fun z'' => z'' ∘ f) (fun u => Function.extend f u z) ?_ ?_ ?_ ?_ ?_
  · intro _ _; exact Finset.mem_coe.2 (Finset.mem_univ _)
  · intro u _
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact (agreeOff_extend u z).symm
  · intro z'' hz''
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hz''
    exact ((agreeOff_iff_eq_extend hf z'' z).1 hz''.symm).symm
  · intro u _
    exact Function.extend_comp hf u z
  · intro z'' hz''
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hz''
    rw [← (agreeOff_iff_eq_extend hf z'' z).1 hz''.symm]

/-- **Relabelling a record theorem.** If `c` applies `B` to `A E` with the records `γ` for every
input `E` on `ι` (with the columns `Bits κ × K`) whose rows satisfy `P`, then `c.map f` applies
`liftOp f B` to `liftOp f A · E` with the same records for every input `E` on `κ` whose rows
satisfy `P` on the image of `f`. -/
theorem RecordsAre.map_of {f : ι → κ} (hf : Function.Injective f) {c : Circ ι} {A B : Op ι}
    {γ : List ℝ} {P : Bits ι → Prop} {K : Type*} [Fintype K] [DecidableEq K]
    (h : ∀ E : Matrix (Bits ι) (Bits κ × K) ℂ, (∀ u p, E u p ≠ 0 → P u) →
      RecordsAre c (A * E) (B * E) (1 : Matrix (Bits κ × K) (Bits κ × K) ℂ) γ)
    (E : Matrix (Bits κ) K ℂ) (hE : ∀ z k, E z k ≠ 0 → P (z ∘ f)) :
    RecordsAre (c.map f) (liftOp f A * E) (liftOp f B * E) (1 : Matrix K K ℂ) γ := by
  have hE' : ∀ u p, reshape f E u p ≠ 0 → P u := fun u p hp => by
    have := hE _ _ hp
    rwa [Function.extend_comp hf] at this
  have hc := h (reshape f E) hE'
  unfold RecordsAre at hc ⊢
  rw [Circ.recs_map hf, List.forall₂_map_left_iff]
  refine hc.imp fun R g hR => ?_
  rw [Matrix.mul_one] at hR ⊢
  ext z k
  rw [← Matrix.mul_assoc, ← liftOp_mul hf, liftOp_mul_apply hf, Matrix.mul_assoc, hR,
    Matrix.smul_apply, Matrix.smul_apply, liftOp_mul_apply hf]

/-! ### Lifted phases and Hadamards -/

lemma liftOp_mono_id_of_inj {f : ι → κ} (hf : Function.Injective f) (θ : Bits ι → ℂ) :
    liftOp f (mono id θ) = mono id fun z => θ (z ∘ f) := by
  rw [liftOp_mono hf]
  apply mono_congr
  · intro z; rfl
  · intro z _; exact extend_comp_self hf z

/-- A lifted label-selected phase is the label-selected phase on the placed wires. -/
lemma liftOp_selQ {f : ι → κ} (hf : Function.Injective f) {L m : ℕ} (lab : Fin L → ι)
    (o : Fin m → ι) (Q : Bits (Fin L) → Matrix (Fin m) (Fin m) (ZMod 2)) :
    liftOp f (selQ lab o Q) = selQ (f ∘ lab) (f ∘ o) Q := by
  unfold selQ
  rw [liftOp_mono_id_of_inj hf]
  rfl

/-- Lifted Hadamards are the Hadamards on the placed wires. -/
lemma liftOp_hReg {f : ι → κ} (hf : Function.Injective f) {m : ℕ} (r : Fin m → ι) :
    liftOp f (Circ.listOp (Circ.hReg r)) = Circ.listOp (Circ.hReg (f ∘ r)) := by
  rw [← Circ.listOp_map hf]
  congr 1
  simp [Circ.hReg, Circ.hLayer, List.map_ofFn, Function.comp_def, Gate.map]

end Graded
