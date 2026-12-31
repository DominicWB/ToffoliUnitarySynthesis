import GradedSynthesis.Algo.Chain
import GradedSynthesis.Level.RtFinX

/-!
# The residual chain with the explicit interface (Theorem 2.2)

`Algo.trI` relabels an operator on the data wires `D` of the interface to the data index of the
layout through the numbering `eBits` of the interface `eIface`, which is only required to exist.
The explicit compiler relabels its input through the numbering of the explicit interface
(`Round.eIfaceS`, `Round.eDataX`): this file gives the relabelling for any numbering `σ` of the
data wires and the acceptance of the returned descriptions for the core `Level.KX`.

* `ixES D hl σ`, `trIS D hl σ`: the relabelling of `Bits D` to the data index through `σ`, and of
  operators; `trIS_sub`, `trIS_smul`, `norm_trIS`, `trIS_resid`;
* `trIS_progBlock`: it maps the clean block of a decoded program relabelled by
  `eIfaceS D σ ω` to its decoded root block;
* **`accepted_of_chainOK_KX`**: descriptions passing the root tests along the residual chain
  started at `trIS (eDataX …) A₀` are accepted programs of `KX` (`Algo.Accepted`).
-/

open Matrix
open scoped Matrix.Norms.L2Operator

set_option synthInstance.maxSize 2048

namespace Graded

namespace Algo

open Round Sec5

section Interface

variable (D : Type) [Fintype D] [DecidableEq D] (hl : 4095 ≤ Fintype.card D)

/-- The relabelling of the data wires of the interface to the data index of the layout, through
the numbering `σ` of the data wires. -/
noncomputable def ixES (σ : DWL (Fintype.card D) ≃ D) :
    Bits D ≃ Ix (shp (Fintype.card D)) (Depth.kk (Fintype.card D) + 1) :=
  (eBitsS D σ).symm.trans (Prog.encI (enc0L _) (encBL hl) (Depth.kk (Fintype.card D) + 1))

/-- **An operator on the data wires as a matrix on the data index**, through `σ`. -/
noncomputable def trIS (σ : DWL (Fintype.card D) ≃ D) (A : Op D) :
    Mat (shp (Fintype.card D)) (Depth.kk (Fintype.card D) + 1) :=
  Matrix.reindex (ixES D hl σ) (ixES D hl σ) A

variable {D}

omit [DecidableEq D] in
lemma trIS_sub (σ : DWL (Fintype.card D) ≃ D) (A B : Op D) :
    trIS D hl σ (A - B) = trIS D hl σ A - trIS D hl σ B := by
  ext i j; simp [trIS]

omit [DecidableEq D] in
lemma trIS_smul (σ : DWL (Fintype.card D) ≃ D) (c : ℂ) (A : Op D) :
    trIS D hl σ (c • A) = c • trIS D hl σ A := by
  ext i j; simp [trIS]

lemma norm_trIS (σ : DWL (Fintype.card D) ≃ D) (A : Op D) : ‖trIS D hl σ A‖ = ‖A‖ :=
  normB_reindex _ _

/-- **The relabelled clean block of a decoded program is its decoded root block.** -/
theorem trIS_progBlock (σ : DWL (Fintype.card D) ≃ D)
    (ω : WWL (Fintype.card D) ≃ Fin (concWork (Fintype.card D))) (F : ∀ l, SeedFamily l)
    (x : FDesc (F (Fintype.card D)) (Depth.kk (Fintype.card D) + 1)) :
    trIS D hl σ (Precision.progBlock
      (liftOp (eIfaceS D σ ω) (decU hl (Depth.kk (Fintype.card D) + 1) x))) = decBlock hl x := by
  rw [progBlock_liftIfaceS σ ω]
  ext i j
  simp [trIS, ixES, decBlock, Matrix.reindex_apply]
  rfl

omit [DecidableEq D] in
/-- The residuals commute with the relabelling. -/
lemma trIS_resid (σ : DWL (Fintype.card D) ≃ D) (A₀ : Op D) (B : ℕ → Op D) : ∀ j,
    trIS D hl σ (Precision.resid A₀ B j) =
      Precision.resid (trIS D hl σ A₀) (fun i => trIS D hl σ (B i)) j
  | 0 => rfl
  | j + 1 => by
    simp only [Precision.resid]
    rw [trIS_smul, trIS_sub, trIS_resid σ A₀ B j]

end Interface

/-- **Descriptions passing the root tests along the residual chain of the layout are accepted
programs of the core `KX` with the explicit interface**, the chain being started at the input
relabelled by the explicit numbering of the data wires. -/
theorem accepted_of_chainOK_KX {N p : ℕ} (A₀ : Op (Fin (Upper.qOf N)))
    (hl : 4095 ≤ Fintype.card (Fin (Upper.qOf N)))
    (d : FDesc (walshFam (Fintype.card (Fin (Upper.qOf N))))
      (Depth.kk (Fintype.card (Fin (Upper.qOf N))) + 1))
    (xs : List (FDesc (walshFam (Fintype.card (Fin (Upper.qOf N))))
      (Depth.kk (Fintype.card (Fin (Upper.qOf N))) + 1)))
    (hlen : xs.length = 2 ^ (Upper.kOf p + 1))
    (hch : ChainOK hl (walshFam _) (trIS (Fin (Upper.qOf N)) hl (eDataX _ hl) A₀) xs) :
    Accepted Level.KX N p A₀ (fun j => xs.getD j d) := by
  intro j hj
  have h := chainOK_resid hl (walshFam _) d xs _ hch j (hlen ▸ hj)
  rw [← norm_trIS hl (eDataX _ hl), trIS_sub, trIS_resid]
  have e1 : ∀ i, trIS (Fin (Upper.qOf N)) hl (eDataX _ hl)
      (Precision.progBlock (Level.KX.unit (xs.getD i d))) = decBlock hl (xs.getD i d) := by
    intro i
    have hu : Level.KX.unit (xs.getD i d) = liftOp (eIfaceS _ (eDataX _ hl) (ωX hl))
        (decU hl (Depth.kk (Fintype.card (Fin (Upper.qOf N))) + 1) (xs.getD i d)) :=
      finCoreX_unit walshFam absSupply_walshFam _ hl (xs.getD i d)
    rw [hu]
    exact trIS_progBlock hl (eDataX _ hl) (ωX hl) walshFam _
  simp only [e1]
  exact h

end Algo

end Graded
