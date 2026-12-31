import GradedSynthesis.Round.Lemma41
import GradedSynthesis.Precision.Selection

/-!
# Program descriptions on the interface's wires: an auxiliary model

**Auxiliary mathematical model.** The descriptions `ConcDesc` below admit every tree of unitary
bases, so the coherent selection of their denotation cannot exist: with the zero target, identity
bases and the root input basis `W = e^{iθ} I`, every branch of the node circuit acquires the same
phase, which the forward and disabled modes of `modeSelect` turn into a relative phase taking
infinitely many values, while at fixed size only finitely many elementary circuits exist and each
determines the operation it implements (this argument is not formalised). The results below remain
valid as statements about this model and are reused by the finite descriptions of
`Round/Seeds.lean`, whose core is `Round.finCore` (`Round/FinCore.lean`).

For a data wire set `D` with `q = |D|` qubits (`d = 2^q`):

* `concWork q`: the persistent work register: for `q ≥ 4095` the work wires `Round.WW4` of the
  layout of the schedule at `l = q` with the grid exponent `gridExp q`, and none below.
* `ConcDesc D`: a description is a tree of unitary bases, the prescribed root target and a leaf
  draw. It need not pass the root test: acceptance is a separate property of the description.
  (The bases are stored as matrices; the finite descriptions `Round.FDesc` store seeds and leaf
  strings instead.)
* `concUnit x`: the unitary denoted by `x`: for `q ≥ 4095` the program unitary `Round.progU4`
  relabelled to `D ⊕ Fin (concWork q)` (data first, as in the interface); the identity below.
* `concUnit_mem`: **every description denotes a unitary on the whole persistent space**.
* `progBlock_concUnit`: its clean block (`Precision.progBlock`) is the actual block of the
  description, relabelled from the data index.
* `conc_exists_desc`: **conditional on Lemma 5.2 (`BalancingStatement`), every target of norm at
  most `c` has a description whose clean block is within `c/4`**: the `exists_desc` field of
  `Precision.ProgScheme` for this denotation.

The bound `work_le` is in `Round/Work.lean`; `Round/Core.lean` collects the fields other than
`select`.
-/

open Matrix
open scoped Matrix.Norms.L2Operator

set_option synthInstance.maxSize 2048

namespace Graded

namespace Round

open Prog Logical Sec5 Depth Precision

/-! ### Wire counts -/

/-- The data wires of the layout at `l`. -/
abbrev DWL (l : ℕ) : Type := DW (bexp l) (hcL l) (jcL l) (kk l + 1)

/-- The work wires of the layout at `l`. -/
abbrev WWL (l : ℕ) : Type := WW4 (gridExp l) (hcL l) (jcL l) (kk l + 1)

lemma card_DWL {l : ℕ} (hl : 4095 ≤ l) : Fintype.card (DWL l) = l := by
  have h1 : Fintype.card (Bits (DWL l)) = Fintype.card (Ix (shp l) (kk l + 1)) :=
    Fintype.card_congr (encI (enc0L l) (encBL hl) (kk l + 1))
  rw [card_Ix, dim_shp hl _ le_rfl, Nat.sub_self, zexp_zero, Fintype.card_fun,
    Fintype.card_bool] at h1
  exact Nat.pow_right_injective (le_refl 2) h1

/-- The persistent work register: the work wires of the layout for `q ≥ 4095`, none below. -/
noncomputable def concWork (q : ℕ) : ℕ := if 4095 ≤ q then Fintype.card (WWL q) else 0

/-- The wires of the interface as the wires of the program. -/
noncomputable def eIface (D : Type) [Fintype D] [DecidableEq D] (hl : 4095 ≤ Fintype.card D) :
    WWL (Fintype.card D) ⊕ DWL (Fintype.card D) ≃ D ⊕ Fin (concWork (Fintype.card D)) :=
  (Equiv.sumComm _ _).trans (Equiv.sumCongr
    (Fintype.equivOfCardEq (by rw [card_DWL hl]))
    (Fintype.equivOfCardEq (by rw [Fintype.card_fin, concWork, if_pos hl])))

/-! ### Descriptions and their unitaries -/

/-- **A description of the auxiliary model**: a tree of unitary bases, the prescribed root
target (which fixes the
prescribed targets of all cells and hence the integer leaf coefficients) and a draw of the leaf
roundings, for the layout at `l = |D|`. Whether it passes the root test is a property of the
description, not part of it. -/
def ConcDesc (D : Type) [Fintype D] [DecidableEq D] : Type :=
  {x : Bases (shp (Fintype.card D)) (cbS (Fintype.card D)) (kk (Fintype.card D) + 1) ×
      Mat (shp (Fintype.card D)) (kk (Fintype.card D) + 1) ×
      Om (shp (Fintype.card D)) (kk (Fintype.card D) + 1) // Uni _ x.1}

/-- **The unitary denoted by a description**: the program unitary relabelled to
`D ⊕ Fin (concWork |D|)` for `|D| ≥ 4095`, the identity below. -/
noncomputable def concUnit {D : Type} [Fintype D] [DecidableEq D] (x : ConcDesc D) :
    Op (D ⊕ Fin (concWork (Fintype.card D))) :=
  if hl : 4095 ≤ Fintype.card D then
    liftOp (eIface D hl)
      (progU4 (enc0L _) (encBL hl) ((1 / 2 : ℝ) ^ gridExp (Fintype.card D))
        (alS (Fintype.card D)) (kk (Fintype.card D) + 1) x.1.1 x.1.2.1 x.1.2.2)
  else 1

/-- **Every description denotes a unitary on the whole persistent space**, whether or not it
passes the root test. -/
theorem concUnit_mem {D : Type} [Fintype D] [DecidableEq D] (x : ConcDesc D) :
    concUnit x ∈ Matrix.unitaryGroup (Bits (D ⊕ Fin (concWork (Fintype.card D)))) ℂ := by
  unfold concUnit
  split_ifs with hl
  · exact liftOp_mem_unitaryGroup (eIface D hl).injective
      (progU4_mem_unitaryGroup _ _ _ _ _ _ _ _ x.2)
  · exact one_mem _

/-! ### The clean block of a description -/

/-- The data part of the relabelling, as an equivalence of data wires. -/
noncomputable def eData (D : Type) [Fintype D] [DecidableEq D] (hl : 4095 ≤ Fintype.card D) :
    DWL (Fintype.card D) ≃ D :=
  Fintype.equivOfCardEq (by rw [card_DWL hl])

lemma eIface_inr (D : Type) [Fintype D] [DecidableEq D] (hl : 4095 ≤ Fintype.card D)
    (v : DWL (Fintype.card D)) : eIface D hl (.inr v) = .inl (eData D hl v) := rfl

/-- The relabelling of the data index of the layout to the interface's data. -/
noncomputable def eBits (D : Type) [Fintype D] [DecidableEq D] (hl : 4095 ≤ Fintype.card D) :
    Bits (DWL (Fintype.card D)) ≃ Bits D :=
  Equiv.arrowCongr (eData D hl) (Equiv.refl Bool)

lemma eIface_clean (D : Type) [Fintype D] [DecidableEq D] (hl : 4095 ≤ Fintype.card D) :
    bemb (zeroExt (eIface D hl)) * (Jw (WWL (Fintype.card D)) (DWL (Fintype.card D)) *
      bemb (eBits D hl).symm) = cleanEmb D (Fin (concWork (Fintype.card D))) := by
  unfold Jw cleanEmb
  rw [bemb_mul_bemb, bemb_mul_bemb]
  congr 1
  funext y
  simp only [Function.comp_apply]
  rw [zeroExt_equiv]
  funext v
  rcases v with d | i
  · have e1 : (eIface D hl).symm (.inl d) = .inr ((eData D hl).symm d) := by
      rw [Equiv.symm_apply_eq, eIface_inr, Equiv.apply_symm_apply]
    have e3 : ∀ v, (eBits D hl).symm y v = y (eData D hl v) := fun v => rfl
    simp only [Function.comp_apply, e1, Sum.elim_inr, e3, Equiv.apply_symm_apply]
    rfl
  · have e2 : ∃ w, (eIface D hl).symm (.inr i) = .inl w := by
      rcases h : (eIface D hl).symm (.inr i) with w | v
      · exact ⟨w, rfl⟩
      · exfalso
        have := congrArg (eIface D hl) h
        rw [Equiv.apply_symm_apply, eIface_inr] at this
        cases this
    obtain ⟨w, hw⟩ := e2
    simp only [Function.comp_apply, hw, Sum.elim_inl, Sum.elim_inr]
    rfl

/-- **The clean block of a description** is the clean block of its program on the layout,
relabelled to the interface's data. -/
theorem progBlock_concUnit (D : Type) [Fintype D] [DecidableEq D] (hl : 4095 ≤ Fintype.card D)
    (x : ConcDesc D) :
    Precision.progBlock (concUnit x) = Matrix.reindex (eBits D hl) (eBits D hl)
      ((Jw (WWL (Fintype.card D)) (DWL (Fintype.card D)))ᴴ *
        progU4 (enc0L _) (encBL hl) ((1 / 2 : ℝ) ^ gridExp (Fintype.card D))
          (alS (Fintype.card D)) (kk (Fintype.card D) + 1) x.1.1 x.1.2.1 x.1.2.2 *
        Jw (WWL (Fintype.card D)) (DWL (Fintype.card D))) := by
  unfold Precision.progBlock concUnit
  rw [dif_pos hl, compress_liftOp (eIface D hl).injective _ _ _ (eIface_clean D hl),
    reindexB_eq_conj]
  simp only [conjTranspose_mul, Matrix.mul_assoc]

/-- **`exists_desc` for this denotation, conditional on Lemma 5.2**: for `|D| ≥ 4095` every
target of norm at most `c` has a description whose clean block is within `c/4`. -/
theorem conc_exists_desc (hB : BalancingStatement) (D : Type) [Fintype D] [DecidableEq D]
    (hl : 4095 ≤ Fintype.card D) (A : Op D) (hA : ‖A‖ ≤ cRad) :
    ∃ x : ConcDesc D, ‖Precision.progBlock (concUnit x) - A‖ ≤ cRad / 4 := by
  set l := Fintype.card D
  set A' : Mat (shp l) (kk l + 1) := toIx (enc0L l) (encBL hl) (kk l + 1)
    (Matrix.reindex (eBits D hl).symm (eBits D hl).symm A) with hA'
  have hnA' : ‖A'‖ = ‖A‖ := by
    rw [hA']
    show ‖Matrix.reindex (encI (enc0L l) (encBL hl) (kk l + 1))
      (encI (enc0L l) (encBL hl) (kk l + 1)) _‖ = _
    rw [normB_reindex, normB_reindex]
  have hcA : ‖A'‖ ≤ 2⁻¹ ^ 10 := by rw [hnA']; exact hA
  obtain ⟨B, ω, hU, hω⟩ := exists_accepted_of_balancing hB hl A' hcA
  refine ⟨⟨(B, A', ω), hU⟩, ?_⟩
  rw [progBlock_concUnit D hl]
  have e1 : A = Matrix.reindex (eBits D hl) (eBits D hl)
      (Matrix.reindex (eBits D hl).symm (eBits D hl).symm A) := by
    ext i j; simp [Matrix.reindex_apply]
  have hsub : ∀ M N : Matrix (Bits (DWL l)) (Bits (DWL l)) ℂ,
      Matrix.reindex (eBits D hl) (eBits D hl) M - Matrix.reindex (eBits D hl) (eBits D hl) N =
        Matrix.reindex (eBits D hl) (eBits D hl) (M - N) := by
    intro M N; ext i j; simp [Matrix.reindex_apply]
  conv_lhs => rw [e1]
  rw [hsub, normB_reindex]
  have e2 : ∀ M : Matrix (Bits (DWL l)) (Bits (DWL l)) ℂ,
      ‖M‖ = ‖toIx (enc0L l) (encBL hl) (kk l + 1) M‖ := fun M => (normB_reindex _ _).symm
  rw [e2, map_sub]
  unfold cRad
  have : (2⁻¹ : ℝ) ^ 10 / 4 = 2⁻¹ ^ 10 / 4 := rfl
  exact hω

end Round

end Graded
