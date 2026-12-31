import GradedSynthesis.Round.FinCore

/-!
# The interface of a program with a given numbering of its wires (Theorem 2.2)

A program of the layout at `l = |D|` acts on its data wires `DWL l` and work wires `WWL l`. The
interface `eIface` places them on `D ⊕ Fin (concWork |D|)` by bijections that are only required to
exist. The compiler of Theorem 2.2 must compute with one of them: it reindexes the input matrix to
the data index of the layout, and the emitted circuit places the program's wires. This file
generalises the interface to **any** numbering `σ` of the data wires and `ω` of the work wires:

* `eIfaceS σ ω`: the interface with these numberings; `eIface` is the case of arbitrary ones;
* `eBitsS σ`: the induced relabelling of the data index;
* `eIfaceS_clean`, `progBlock_liftIfaceS`: the clean block of a relabelled operator, as for
  `eIface`;
* `finUnitS σ ω x`: the unitary of a finite description on the interface's wires;
* `σX`, `ωX`: **the explicit numberings** by the rankings of the wire types (`Rk`, data wires in
  the order of the layout's data wires: the block wires of the top level first, the leaf bits
  last).
-/

open Matrix
open scoped Matrix.Norms.L2Operator

set_option synthInstance.maxSize 2048

namespace Graded

namespace Round

open Prog Logical Sec5 Depth Precision

section Iface

variable (D : Type) [Fintype D] [DecidableEq D]

/-- **The interface with the numberings `σ` of the data wires and `ω` of the work wires.** -/
def eIfaceS (σ : DWL (Fintype.card D) ≃ D)
    (ω : WWL (Fintype.card D) ≃ Fin (concWork (Fintype.card D))) :
    WWL (Fintype.card D) ⊕ DWL (Fintype.card D) ≃ D ⊕ Fin (concWork (Fintype.card D)) :=
  (Equiv.sumComm _ _).trans (Equiv.sumCongr σ ω)

/-- The relabelling of the data index induced by `σ`. -/
def eBitsS (σ : DWL (Fintype.card D) ≃ D) : Bits (DWL (Fintype.card D)) ≃ Bits D :=
  Equiv.arrowCongr σ (Equiv.refl Bool)

variable {D}

omit [DecidableEq D] in
lemma eIfaceS_inr (σ : DWL (Fintype.card D) ≃ D)
    (ω : WWL (Fintype.card D) ≃ Fin (concWork (Fintype.card D))) (v : DWL (Fintype.card D)) :
    eIfaceS D σ ω (.inr v) = .inl (σ v) := rfl

lemma eIfaceS_clean (σ : DWL (Fintype.card D) ≃ D)
    (ω : WWL (Fintype.card D) ≃ Fin (concWork (Fintype.card D))) :
    bemb (zeroExt (eIfaceS D σ ω)) * (Jw (WWL (Fintype.card D)) (DWL (Fintype.card D)) *
      bemb (eBitsS D σ).symm) = cleanEmb D (Fin (concWork (Fintype.card D))) := by
  unfold Jw cleanEmb
  rw [bemb_mul_bemb, bemb_mul_bemb]
  congr 1
  funext y
  simp only [Function.comp_apply]
  rw [zeroExt_equiv]
  funext v
  rcases v with d | i
  · have e1 : (eIfaceS D σ ω).symm (.inl d) = .inr (σ.symm d) := by
      rw [Equiv.symm_apply_eq, eIfaceS_inr, Equiv.apply_symm_apply]
    have e3 : ∀ v, (eBitsS D σ).symm y v = y (σ v) := fun v => rfl
    simp only [Function.comp_apply, e1, Sum.elim_inr, e3, Equiv.apply_symm_apply]
    rfl
  · have e2 : ∃ w, (eIfaceS D σ ω).symm (.inr i) = .inl w := by
      rcases h : (eIfaceS D σ ω).symm (.inr i) with w | v
      · exact ⟨w, rfl⟩
      · exfalso
        have := congrArg (eIfaceS D σ ω) h
        rw [Equiv.apply_symm_apply, eIfaceS_inr] at this
        cases this
    obtain ⟨w, hw⟩ := e2
    simp only [Function.comp_apply, hw, Sum.elim_inl, Sum.elim_inr]
    rfl

/-- The clean block of an operator relabelled to the interface's wires by `σ` and `ω`. -/
theorem progBlock_liftIfaceS (σ : DWL (Fintype.card D) ≃ D)
    (ω : WWL (Fintype.card D) ≃ Fin (concWork (Fintype.card D)))
    (U : Op (WWL (Fintype.card D) ⊕ DWL (Fintype.card D))) :
    Precision.progBlock (liftOp (eIfaceS D σ ω) U) = Matrix.reindex (eBitsS D σ) (eBitsS D σ)
      ((Jw (WWL (Fintype.card D)) (DWL (Fintype.card D)))ᴴ * U *
        Jw (WWL (Fintype.card D)) (DWL (Fintype.card D))) := by
  unfold Precision.progBlock
  rw [compress_liftOp (eIfaceS D σ ω).injective _ _ _ (eIfaceS_clean σ ω), reindexB_eq_conj]
  simp only [conjTranspose_mul, Matrix.mul_assoc]

end Iface

/-! ### The explicit numberings -/

/-- **The explicit numbering of the data wires** of the layout at `q ≥ 4095` by `Fin q`: their
ranking (`Rk`). -/
def σX {q : ℕ} (hl : 4095 ≤ q) : DWL q ≃ Fin q :=
  Rk.eqvOfCard (Rk.card_eq_fintypeCard.trans (card_DWL hl))

/-- **The explicit numbering of the work wires** of the layout at `q ≥ 4095`: their ranking. -/
noncomputable def ωX {q : ℕ} (hl : 4095 ≤ q) : WWL q ≃ Fin (concWork q) :=
  Rk.eqvOfCard (Rk.card_eq_fintypeCard.trans (by rw [concWork, if_pos hl]))

lemma card_fin_eq (q : ℕ) : Fintype.card (Fin q) = q := Fintype.card_fin q

/-- The explicit data numbering at `D = Fin q`, as a numbering of `Fin (Fintype.card (Fin q))`. -/
def σXF {q : ℕ} (hl : 4095 ≤ Fintype.card (Fin q)) :
    DWL (Fintype.card (Fin q)) ≃ Fin q :=
  (σX hl).trans (finCongr (Fintype.card_fin q))

/-- **The unitary of a finite description on the interface's wires**, with the numberings `σ`,
`ω`: the decoded program relabelled to `D ⊕ Fin (concWork |D|)` for `|D| ≥ 4095`, the identity
below. -/
noncomputable def finUnitS (F : ∀ l, SeedFamily l) {D : Type} [Fintype D] [DecidableEq D]
    (σ : 4095 ≤ Fintype.card D → (DWL (Fintype.card D) ≃ D))
    (ω : 4095 ≤ Fintype.card D → (WWL (Fintype.card D) ≃ Fin (concWork (Fintype.card D))))
    (x : FDesc (F (Fintype.card D)) (kk (Fintype.card D) + 1)) :
    Op (D ⊕ Fin (concWork (Fintype.card D))) :=
  if hl : 4095 ≤ Fintype.card D then
    liftOp (eIfaceS D (σ hl) (ω hl)) (decU hl (kk (Fintype.card D) + 1) x)
  else 1

theorem finUnitS_mem (F : ∀ l, SeedFamily l) {D : Type} [Fintype D] [DecidableEq D]
    (σ : 4095 ≤ Fintype.card D → (DWL (Fintype.card D) ≃ D))
    (ω : 4095 ≤ Fintype.card D → (WWL (Fintype.card D) ≃ Fin (concWork (Fintype.card D))))
    (x : FDesc (F (Fintype.card D)) (kk (Fintype.card D) + 1)) :
    finUnitS F σ ω x ∈ Matrix.unitaryGroup (Bits (D ⊕ Fin (concWork (Fintype.card D)))) ℂ := by
  unfold finUnitS
  split_ifs with hl
  · exact liftOp_mem_unitaryGroup (eIfaceS D (σ hl) (ω hl)).injective
      (decU_mem_unitaryGroup hl _ x)
  · exact one_mem _

/-! ### The explicit interface for every data type -/

open Classical in
/-- **The data numbering of the explicit interface** for a data type `D`: when `D` is `Fin |D|`
(the case of the compiler, `D = Fin q(N)`), the ranking `σX` of the data wires; otherwise an
arbitrary numbering. -/
noncomputable def eDataX (D : Type) [Fintype D] [DecidableEq D] (hl : 4095 ≤ Fintype.card D) :
    DWL (Fintype.card D) ≃ D :=
  if h : D = Fin (Fintype.card D) then (σX hl).trans (Equiv.cast h.symm) else eData D hl

/-- At `D = Fin q` the data numbering of the explicit interface is the ranking of the data
wires. -/
lemma eDataX_fin (q : ℕ) (hl : 4095 ≤ Fintype.card (Fin q)) : eDataX (Fin q) hl = σXF hl := by
  have h : Fin q = Fin (Fintype.card (Fin q)) := by rw [Fintype.card_fin]
  unfold eDataX
  rw [dif_pos h]
  ext v
  simp only [Equiv.trans_apply, σXF, finCongr_apply, Fin.val_cast]
  have key : ∀ (a b : ℕ) (e : Fin a = Fin b) (hab : a = b) (i : Fin b),
      ((Equiv.cast e.symm i : Fin a) : ℕ) = (i : ℕ) := by
    intro a b e hab i
    subst hab
    rfl
  exact key q (Fintype.card (Fin q)) h (Fintype.card_fin q).symm _

/-- With `AbsSupply` and at least 4095 data wires, **every target of norm at most `c` has a finite description** whose clean block, relabelled
by the interface with numberings `σ`, `ω`, is within `c/4`: `fin_exists_desc` for the interface
`eIfaceS`. -/
theorem fin_exists_descS (F : ∀ l, SeedFamily l) (D : Type) [Fintype D] [DecidableEq D]
    (hl : 4095 ≤ Fintype.card D) (σ : DWL (Fintype.card D) ≃ D)
    (ω : WWL (Fintype.card D) ≃ Fin (concWork (Fintype.card D)))
    (hS : AbsSupply (F (Fintype.card D)) hl) (A : Op D) (hA : ‖A‖ ≤ cRad) :
    ∃ x : FDesc (F (Fintype.card D)) (kk (Fintype.card D) + 1),
      ‖Precision.progBlock (liftOp (eIfaceS D σ ω) (decU hl (kk (Fintype.card D) + 1) x)) - A‖ ≤
        cRad / 4 := by
  set A' : Mat (shp (Fintype.card D)) (kk (Fintype.card D) + 1) :=
    toIx (enc0L (Fintype.card D)) (encBL hl) (kk (Fintype.card D) + 1)
      (Matrix.reindex (eBitsS D σ).symm (eBitsS D σ).symm A) with hA'
  have hnA' : ‖A'‖ = ‖A‖ := by
    rw [hA']
    show ‖Matrix.reindex (encI (enc0L (Fintype.card D)) (encBL hl) (kk (Fintype.card D) + 1))
      (encI (enc0L (Fintype.card D)) (encBL hl) (kk (Fintype.card D) + 1)) _‖ = _
    rw [normB_reindex, normB_reindex]
  have hcA : ‖A'‖ ≤ 2⁻¹ ^ 10 := by rw [hnA']; exact hA
  obtain ⟨x, hx⟩ := exists_fdesc hl hS A' hcA
  refine ⟨x, ?_⟩
  rw [progBlock_liftIfaceS σ ω]
  have e1 : A = Matrix.reindex (eBitsS D σ) (eBitsS D σ)
      (Matrix.reindex (eBitsS D σ).symm (eBitsS D σ).symm A) := by
    ext i j; simp [Matrix.reindex_apply]
  have hsub : ∀ M N : Matrix (Bits (DWL (Fintype.card D))) (Bits (DWL (Fintype.card D))) ℂ,
      Matrix.reindex (eBitsS D σ) (eBitsS D σ) M - Matrix.reindex (eBitsS D σ) (eBitsS D σ) N =
        Matrix.reindex (eBitsS D σ) (eBitsS D σ) (M - N) := by
    intro M N; ext i j; simp [Matrix.reindex_apply]
  conv_lhs => rw [e1]
  rw [hsub, normB_reindex]
  have e2 : ∀ M : Matrix (Bits (DWL (Fintype.card D))) (Bits (DWL (Fintype.card D))) ℂ,
      ‖M‖ = ‖toIx (enc0L (Fintype.card D)) (encBL hl) (kk (Fintype.card D) + 1) M‖ :=
    fun M => (normB_reindex _ _).symm
  rw [e2, map_sub]
  unfold cRad
  exact hx

/-- **The finite core with the explicit interface**: the finite core `finCore` whose unitaries
are relabelled to the interface's wires by `eIfaceS D (eDataX D) (ωX)`. -/
noncomputable def finCoreX (F : ∀ l, SeedFamily l) (hS : ∀ l (hl : 4095 ≤ l), AbsSupply (F l) hl) :
    SchemeCore where
  C := 200
  one_le_C := by norm_num
  work := concWork
  work_le := concWork_le
  Desc := fun D _ _ => FDesc (F (Fintype.card D)) (kk (Fintype.card D) + 1)
  unit := fun {D} _ _ x => finUnitS F (fun hl => eDataX D hl) (fun hl => ωX hl) x
  unit_mem := fun {D} _ _ x => finUnitS_mem F _ _ x
  exists_desc := fun D _ _ hl A hA => by
    obtain ⟨x, hx⟩ := fin_exists_descS F D hl (eDataX D hl) (ωX hl) (hS _ hl) A hA
    refine ⟨x, ?_⟩
    show ‖Precision.progBlock (finUnitS F (fun hl => eDataX D hl) (fun hl => ωX hl) x) - A‖ ≤ _
    unfold finUnitS
    rw [dif_pos hl]
    exact hx

lemma finCoreX_unit (F : ∀ l, SeedFamily l) (hS : ∀ l (hl : 4095 ≤ l), AbsSupply (F l) hl)
    (D : Type) [Fintype D] [DecidableEq D] (hl : 4095 ≤ Fintype.card D)
    (x : (finCoreX F hS).Desc D) :
    (finCoreX F hS).unit x =
      liftOp (eIfaceS D (eDataX D hl) (ωX hl)) (decU hl (kk (Fintype.card D) + 1) x) := by
  show finUnitS F (fun hl => eDataX D hl) (fun hl => ωX hl) x = _
  unfold finUnitS
  rw [dif_pos hl]

end Round

end Graded
