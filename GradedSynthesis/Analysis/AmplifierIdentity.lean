import GradedSynthesis.Analysis.Amplifier

/-!
# The output identity of the cubic amplifier

The cubic amplification lemma of the construction with a cubic amplification step
(docs/CUBIC_CONSTRUCTION.md) states, for an isometric clean embedding
`J` (`Jᴴ J = 1`), a unitary `V` on the persistent space, `F = Jᴴ V J`, `S = 1 - 2 J Jᴴ`
(`cleanRefl J`) and `A = -V S Vᴴ S V` (`ampWord V J`), the identity
`A J = 2 J F + V J (1 - 4 Fᴴ F)`.
As in that lemma, the unitary `U` on the input enters only the approximation clause
(`ampWord_close`), so it is not a premise here.
-/

open Matrix

namespace Graded

variable {m k : Type*} [Fintype m] [Fintype k] [DecidableEq m] [DecidableEq k]

/-- **The output identity of the cubic amplifier**.
Premises: `V : Matrix m m ℂ` is unitary on the persistent space
(`hV : V ∈ Matrix.unitaryGroup m ℂ`), and `J : Matrix m k ℂ` is an isometric embedding
(`hJ : Jᴴ * J = 1`). With `F = Jᴴ * V * J`, `S = cleanRefl J = 1 - 2 J Jᴴ` and
`A = ampWord V J = -(V S Vᴴ S V)`, the amplified word applied to the embedding is
`A J = 2 J F + V J (1 - 4 Fᴴ F)`. -/
theorem ampWord_mul_emb (V : Matrix m m ℂ) (hV : V ∈ Matrix.unitaryGroup m ℂ)
    (J : Matrix m k ℂ) (hJ : Jᴴ * J = 1) :
    ampWord V J * J =
      (2 : ℂ) • (J * (Jᴴ * V * J)) +
        V * J * (1 - (4 : ℂ) • ((Jᴴ * V * J)ᴴ * (Jᴴ * V * J))) := by
  have hV2 : Vᴴ * V = 1 := (Matrix.mem_unitaryGroup_iff').1 hV
  have hV1 : V * Vᴴ = 1 := (Matrix.mem_unitaryGroup_iff).1 hV
  have hV1' : ∀ X : Matrix m k ℂ, V * (Vᴴ * X) = X := fun X => by
    rw [← Matrix.mul_assoc, hV1, Matrix.one_mul]
  have hV2' : ∀ X : Matrix m k ℂ, Vᴴ * (V * X) = X := fun X => by
    rw [← Matrix.mul_assoc, hV2, Matrix.one_mul]
  simp only [ampWord, cleanRefl, conjTranspose_mul, conjTranspose_conjTranspose,
    Matrix.neg_mul, Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_one,
    Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_assoc, hV1', hV2', hJ, smul_sub, smul_smul]
  module

end Graded
