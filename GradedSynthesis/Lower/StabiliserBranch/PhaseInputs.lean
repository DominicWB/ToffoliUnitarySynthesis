import GradedSynthesis.Lower.StabiliserBranch.SignedPauli

/-!
# The phase state of a Toffoli gate and the Choi vector of a map

* `tau`: the state `|τ⟩ = CCZ |+⟩^{⊗3} = 8^{-1/2} ∑_y (-1)^{y₁y₂y₃} |y⟩`, and `taus J`, one copy for
  every element of `J`. It is for circuits of Clifford and Toffoli gates. The paper uses one state
  `|τ_±⟩` for each `T` or `T†` gate instead, which is `tauT` in `PhaseGateInjection`.
* `tensor φ χ`: the product state `|φ⟩ ⊗ |χ⟩`.
* `choi L`: the vector `C_L = 2^{-q/2} ∑_y L|y⟩ ⊗ |y⟩` of a map `L` with `q` input qubits.
-/

open Matrix

namespace Graded.Paper.Stabiliser

/-- **The phase state** `|τ⟩ = 8^{-1/2} ∑_y (-1)^{y₁y₂y₃} |y⟩`. -/
noncomputable def tau : Bits (Fin 3) → ℂ :=
  fun y => ((Real.sqrt 8)⁻¹ : ℝ) * if y 0 && y 1 && y 2 then -1 else 1

/-- The tensor product of one phase state for every element of `J`. -/
noncomputable def taus (J : Type*) [Fintype J] : Bits (J × Fin 3) → ℂ :=
  fun y => ∏ j, tau fun i => y (j, i)

/-- The product state `|φ⟩ ⊗ |χ⟩`. -/
def tensor {α β : Type*} (φ : Bits α → ℂ) (χ : Bits β → ℂ) : Bits (α ⊕ β) → ℂ :=
  fun y => φ (y ∘ Sum.inl) * χ (y ∘ Sum.inr)

/-- **The Choi vector** `C_L = 2^{-q/2} ∑_{z,y} L_{zy} |z⟩|y⟩` of a map with `q` input qubits. -/
noncomputable def choi {α β : Type*} [Fintype β] (L : Matrix (Bits α) (Bits β) ℂ) :
    Bits (α ⊕ β) → ℂ :=
  fun w => ((Real.sqrt (2 ^ Fintype.card β))⁻¹ : ℝ) * L (w ∘ Sum.inl) (w ∘ Sum.inr)

/-- `|τ⟩` is the controlled-controlled-`Z` gate applied to `|+⟩^{⊗3}`. -/
theorem tau_eq_ccz : tau =
    (Matrix.diagonal fun y : Bits (Fin 3) => if y 0 && y 1 && y 2 then (-1 : ℂ) else 1) *ᵥ
      fun _ => ((Real.sqrt 8)⁻¹ : ℝ) := by
  funext y
  rw [mulVec_diagonal, tau, mul_comm]

end Graded.Paper.Stabiliser
