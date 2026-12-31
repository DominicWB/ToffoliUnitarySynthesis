import GradedSynthesis.Round.Accept

/-!
# The finite core: existence for the finite code and the selection constant

For `l ≥ 4095` and a family of seeded basis words (`F l : SeedFamily l`):

* At each `h < kk l + 1` and for each target at height `h + 1`, `SeedProb` gives probability
  at least `1/2` that independent seeds pass (92)–(93). `RelSupply` requires a passing pair
  for each such target. For each parent satisfying both envelopes, `AbsSupply` requires
  a pair putting every child within both envelopes. The pair can depend on the target.
  See `relSupply_of_prob` and `absSupply_of_rel`. Only `AbsSupply`
  is used for the existence proof. (A common reversible layout implementing all seeds and modes is
  a further claim, needed for the selection.)
* Given `AbsSupply`, for each `h ≤ kk l + 1` and each target with `‖A‖ ≤ aS l h` and
  `τ(A) ≤ tauS l h`, `exists_stree` gives a tree with `Fixed` and `LeafTau` at `tauS l 0`.
* `Gen` requires a seed tree and draw giving the stated description, `Fixed` (unitarity and
  the operator envelope internally) and `LeafTau` (leaf Frobenius bound `2 * lamS l 0`).
  It requires no internal Frobenius certificate or root accuracy test.
  Under the hypotheses of `gen_decBlock` the decoded block equals the actual block for
  some tree and draw. With `AbsSupply` and `‖A‖ ≤ c`, `exists_gen` also gives a generated
  description with root error at most `c/4`.
* `absLocalProb`: under `SeedProb` at `h < kk l + 1`, independent seed pairs pass the compiler's local tests with
  probability at least `1/2` at every node within the envelopes (the event inclusion of
  `absSupply_of_rel`, kept before choosing a witness; needed for expected retry costs);
* `exists_fdesc`: given `AbsSupply`, **every target with `‖A‖ ≤ c` has a finite description whose decoded root block
  is within `c/4`**;
* `finCore F hS`: the core with finite descriptions `FDesc`, the decoded unitaries relabelled to
  the interface's wires (the identity below `4095` data wires), `work_le` with the constant `200`
  and `exists_desc` from `AbsSupply`;
* `SelectWith K C_sel`: the selection field with its own constant; `selectFor_raise` turns it
  into the selection of the core with the constant `max (K.C, C_sel)` (`max (200, C_sel)` for
  `finCore`), so `fixedAccuracy_of_core` applies (`fixedAccuracy_of_core_sel`);
  `fixedAccuracy_of_finite`: `AbsSupply` for every layout and the selection for `finCore` give
  `FixedAccuracyStatement`.
-/

open Matrix
open scoped Matrix.Norms.L2Operator

set_option synthInstance.maxSize 2048

namespace Graded

namespace Round

open Prog Logical Sec5 Depth Precision

variable {l : ℕ}

/-! ### Claims about a seed family -/

section Claims

/-- The relative tests (92)–(93) for the words `V, W` on the node wires (output and input basis
`toIx V`, `toIx W`) and the target `A`. -/
def RelOK (hl : 4095 ≤ l) {h : ℕ} (V W : Op (DW (bexp l) (hcL l) (jcL l) (h + 1)))
    (A : Mat (shp l) (h + 1)) : Prop :=
  (∀ c, ‖blkOf (toIx (enc0L l) (encBL hl) (h + 1) V * A *
      (toIx (enc0L l) (encBL hl) (h + 1) W)ᴴ) c‖ ≤ 16 / Real.sqrt ((shp l).R h) * ‖A‖) ∧
  (∀ c, tau ((shp l).dim h) (blkOf (toIx (enc0L l) (encBL hl) (h + 1) V * A *
      (toIx (enc0L l) (encBL hl) (h + 1) W)ᴴ) c) ≤
      (1 + 1 / ((l + 1 : ℕ) : ℝ)) / Real.sqrt ((shp l).R h) * tau ((shp l).dim (h + 1)) A)

variable (F : SeedFamily l) (hl : 4095 ≤ l)

/-- The relative tests (92)–(93) for the seed pair `sd` (the bases of `nodeT hl sd`) and the
target `A`. -/
def RelTests {h : ℕ} (sd : SeedPair F h) (A : Mat (shp l) (h + 1)) : Prop :=
  RelOK hl (F.V h sd.1) (F.V h sd.2) A

/-- For `l ≥ 4095`, each `h < kk l + 1` and each target, independent seeds pass (92)–(93) with probability at least `1/2`. -/
def SeedProb : Prop :=
  ∀ h < kk l + 1, ∀ A : Mat (shp l) (h + 1),
    1 / 2 ≤ ((bitsLaw (F.r h)).prod (bitsLaw (F.r h))).P {sd | RelTests F hl sd A}

/-- For `l ≥ 4095`, each `h < kk l + 1` and each target at height `h + 1` admit a pair passing (92)–(93). -/
def RelSupply : Prop :=
  ∀ h < kk l + 1, ∀ A : Mat (shp l) (h + 1), ∃ sd : SeedPair F h, RelTests F hl sd A

/-- For `l ≥ 4095`, each `h < kk l + 1` and each target at height `h + 1` satisfying both
parent envelopes admit a seed pair putting all cell targets within both child envelopes. -/
def AbsSupply : Prop :=
  ∀ h < kk l + 1, ∀ A : Mat (shp l) (h + 1), ‖A‖ ≤ aS l (h + 1) →
    tau ((shp l).dim (h + 1)) A ≤ tauS l (h + 1) →
    ∃ sd : SeedPair F h, ∀ c, ‖tgt (alS l) (nodeT hl sd) A c‖ ≤ aS l h ∧
      tau ((shp l).dim h) (tgt (alS l) (nodeT hl sd) A c) ≤ tauS l h

theorem relSupply_of_prob (hP : SeedProb F hl) : RelSupply F hl := by
  intro h hh A
  have hP' := hP h hh A
  have hlt : ((bitsLaw (F.r h)).prod (bitsLaw (F.r h))).P {sd | RelTests F hl sd A}ᶜ < 1 := by
    have hc := P_add_compl ((bitsLaw (F.r h)).prod (bitsLaw (F.r h))) {sd | RelTests F hl sd A}
    linarith
  obtain ⟨sd, -, hsd⟩ := FinLaw.exists_good _ _ hlt
  simp only [Set.mem_compl_iff, not_not, Set.mem_setOf_eq] at hsd
  exact ⟨sd, hsd⟩

/-- For `h < kk l + 1` and `‖A‖ ≤ aS l (h + 1)`, a cell passing the relative test is within the next
envelope. -/
lemma tgt_norm_le {h : ℕ} (hh : h < kk l + 1) (nd : Node (shp l) (cbS l) h)
    (A : Mat (shp l) (h + 1)) (c : Cell (shp l) h)
    (hb : ‖blkOf (nd.V * A * nd.Wᴴ) c‖ ≤ 16 / Real.sqrt ((shp l).R h) * ‖A‖)
    (hA : ‖A‖ ≤ aS l (h + 1)) : ‖tgt (alS l) nd A c‖ ≤ aS l h := by
  have hα : 0 < alS l h := Depth.al_pos _ _
  have hR : 0 < Real.sqrt ((shp l).R h) := Real.sqrt_pos.2 (by exact_mod_cast (shp l).hR h)
  have hr := aS_rel (l := l) hh
  unfold tgt
  rw [norm_smul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hα.le]
  have h1 : aS l h = 16 * aS l (h + 1) / (alS l h * Real.sqrt ((shp l).R h)) := by
    rw [← hr]; field_simp
  rw [h1, inv_mul_le_iff₀ hα]
  calc ‖blkOf (nd.V * A * nd.Wᴴ) c‖ ≤ 16 / Real.sqrt ((shp l).R h) * ‖A‖ := hb
    _ ≤ 16 / Real.sqrt ((shp l).R h) * aS l (h + 1) := by gcongr
    _ = alS l h * (16 * aS l (h + 1) / (alS l h * Real.sqrt ((shp l).R h))) := by field_simp

/-- For `l ≥ 4095`, `RelSupply` implies `AbsSupply`. -/
theorem absSupply_of_rel (hR : RelSupply F hl) : AbsSupply F hl := by
  intro h hh A hA hτ
  obtain ⟨sd, h1, h2⟩ := hR h hh A
  have hn : (0 : ℝ) ≤ 1 + 1 / ((l + 1 : ℕ) : ℝ) := by positivity
  exact ⟨sd, fun c => ⟨tgt_norm_le hh _ A c (h1 c) hA,
    tau_tgt_le (Depth.al_pos _ _) (tauS_rel hl hh) hn _ A c (h2 c) hτ⟩⟩

/-- **The local probability of the compiler's tests**: for `l ≥ 4095` and `h < kk l + 1` under `SeedProb`, an independent seed pair
passes the compiler's local tests (the absolute envelopes of all cell targets) with probability at
least `1/2`, at every node whose target lies within the envelopes. -/
theorem absLocalProb (hP : SeedProb F hl) (h : ℕ) (hh : h < kk l + 1) (A : Mat (shp l) (h + 1))
    (hA : ‖A‖ ≤ aS l (h + 1)) (hτ : tau ((shp l).dim (h + 1)) A ≤ tauS l (h + 1)) :
    1 / 2 ≤ ((bitsLaw (F.r h)).prod (bitsLaw (F.r h))).P
      {sd : SeedPair F h | ∀ c, ‖tgt (alS l) (nodeT hl sd) A c‖ ≤ aS l h ∧
        tau ((shp l).dim h) (tgt (alS l) (nodeT hl sd) A c) ≤ tauS l h} := by
  refine (hP h hh A).trans (FinLaw.P_mono _ ?_)
  intro sd hsd
  change RelTests F hl sd A at hsd
  obtain ⟨h1, h2⟩ := hsd
  have hn : (0 : ℝ) ≤ 1 + 1 / ((l + 1 : ℕ) : ℝ) := by positivity
  exact fun c => ⟨tgt_norm_le hh _ A c (h1 c) hA,
    tau_tgt_le (Depth.al_pos _ _) (tauS_rel hl hh) hn _ A c (h2 c) hτ⟩

end Claims

/-! ### Existence of a passing tree and of a finite description -/

section Exists

variable {F : SeedFamily l} (hl : 4095 ≤ l)

/-- For `l ≥ 4095` with `AbsSupply`, each `h ≤ kk l + 1` and each target with `‖A‖ ≤ aS l h`
and `τ(A) ≤ tauS l h` admit a seed tree satisfying `Fixed` and `LeafTau` at `tauS l 0`. -/
theorem exists_stree (hS : AbsSupply F hl) :
    ∀ h ≤ kk l + 1, ∀ A : Mat (shp l) h, ‖A‖ ≤ aS l h → tau ((shp l).dim h) A ≤ tauS l h →
      ∃ S : STree F h, Fixed (alS l) (aS l) h (basesT hl h S) A ∧
        LeafTau (alS l) (tauS l 0) h (basesT hl h S) A := by
  intro h
  induction h with
  | zero => intro _ A _ hτ; exact ⟨(), trivial, hτ⟩
  | succ h ih =>
    intro hK A hA hτ
    obtain ⟨sd, hsd⟩ := hS h (by omega) A hA hτ
    have hk := fun c => ih (by omega) (tgt (alS l) (nodeT hl sd) A c) (hsd c).1 (hsd c).2
    choose Sk hF hT using hk
    refine ⟨(sd, Sk), ⟨toIx_unitary' hl (F.V_mem h sd.1), toIx_unitary' hl (F.V_mem h sd.2), hA,
      hF⟩, hT⟩

/-- For `l ≥ 4095`, `Gen` requires a seed tree and draw producing `x` for `A`, with
`Fixed` (unitarity and the operator bound internally) and `LeafTau` at `2 * lamS l 0`.
Internal Frobenius bounds and root accuracy are separate. Under the hypotheses of
`exists_gen` some generated description also meets the root accuracy bound. -/
def Gen (A : Mat (shp l) (kk l + 1)) (x : FDesc F (kk l + 1)) : Prop :=
  ∃ (S : STree F (kk l + 1)) (ω : Om (shp l) (kk l + 1)),
    Fixed (alS l) (aS l) (kk l + 1) (basesT hl _ S) A ∧
    LeafTau (alS l) (2 * lamS l 0) (kk l + 1) (basesT hl _ S) A ∧
    x = genD hl (gS l) (kk l + 1) S A ω

/-- For `l ≥ 4095`, a generated description decodes to the actual block for some tree and draw. -/
theorem gen_decBlock {A : Mat (shp l) (kk l + 1)} {x : FDesc F (kk l + 1)} (hx : Gen hl A x) :
    ∃ (S : STree F (kk l + 1)) (ω : Om (shp l) (kk l + 1)),
      decBlock hl x = blk (gS l) (alS l) (kk l + 1) (basesT hl _ S) A ω := by
  obtain ⟨S, ω, -, hτ, rfl⟩ := hx
  exact ⟨S, ω, decBlock_genD hl S A hτ ω⟩

/-- **Every target with `‖A‖ ≤ c` has a generated description whose decoded root block is within
`c/4`**, given `l ≥ 4095` and `AbsSupply`. -/
theorem exists_gen (hS : AbsSupply F hl) (A : Mat (shp l) (kk l + 1)) (hA : ‖A‖ ≤ 2⁻¹ ^ 10) :
    ∃ x : FDesc F (kk l + 1), Gen hl A x ∧ ‖decBlock hl x - A‖ ≤ 2⁻¹ ^ 10 / 4 := by
  have hτ : tau ((shp l).dim (kk l + 1)) A ≤ tauS l (kk l + 1) := by
    refine (tau_le_opNorm A).trans (hA.trans ?_)
    unfold tauS
    rw [Nat.sub_self, pow_zero, one_mul, lamS_root]
  obtain ⟨S, hF, hT⟩ := exists_stree hl hS (kk l + 1) le_rfl A (by rw [aS_root]; exact hA) hτ
  have hT' := LeafTau.mono (tauS_zero_le hl) hT
  have hP := decBlock_within hl S A hF hT'
  have hlt : (law (gS l) (alS l) (kk l + 1) (basesT hl _ S) A).P
      {ω | ‖decBlock hl (genD hl (gS l) (kk l + 1) S A ω) - A‖ ≤ 2⁻¹ ^ 10 / 4}ᶜ < 1 := by
    have hc := P_add_compl (law (gS l) (alS l) (kk l + 1) (basesT hl _ S) A)
      {ω | ‖decBlock hl (genD hl (gS l) (kk l + 1) S A ω) - A‖ ≤ 2⁻¹ ^ 10 / 4}
    linarith
  obtain ⟨ω, -, hω⟩ := FinLaw.exists_good _ _ hlt
  refine ⟨genD hl (gS l) (kk l + 1) S A ω, ⟨S, ω, hF, hT', rfl⟩, ?_⟩
  simpa using hω

/-- **Every target with `‖A‖ ≤ c` has a finite description whose decoded root block is within
`c/4`**, given `l ≥ 4095` and `AbsSupply`. -/
theorem exists_fdesc (hS : AbsSupply F hl) (A : Mat (shp l) (kk l + 1))
    (hA : ‖A‖ ≤ 2⁻¹ ^ 10) : ∃ x : FDesc F (kk l + 1), ‖decBlock hl x - A‖ ≤ 2⁻¹ ^ 10 / 4 :=
  let ⟨x, _, hx⟩ := exists_gen hl hS A hA
  ⟨x, hx⟩

end Exists

/-! ### The finite core -/

section Core

/-- The clean block of an operator relabelled to the interface's wires. -/
theorem progBlock_liftIface (D : Type) [Fintype D] [DecidableEq D] (hl : 4095 ≤ Fintype.card D)
    (U : Op (WWL (Fintype.card D) ⊕ DWL (Fintype.card D))) :
    Precision.progBlock (liftOp (eIface D hl) U) = Matrix.reindex (eBits D hl) (eBits D hl)
      ((Jw (WWL (Fintype.card D)) (DWL (Fintype.card D)))ᴴ * U *
        Jw (WWL (Fintype.card D)) (DWL (Fintype.card D))) := by
  unfold Precision.progBlock
  rw [compress_liftOp (eIface D hl).injective _ _ _ (eIface_clean D hl), reindexB_eq_conj]
  simp only [conjTranspose_mul, Matrix.mul_assoc]

variable (F : ∀ l, SeedFamily l)

/-- **The unitary of a finite description** on the interface's wires: the decoded program
relabelled to `D ⊕ Fin (concWork |D|)` for `|D| ≥ 4095`, the identity below. -/
noncomputable def finUnit {D : Type} [Fintype D] [DecidableEq D]
    (x : FDesc (F (Fintype.card D)) (kk (Fintype.card D) + 1)) :
    Op (D ⊕ Fin (concWork (Fintype.card D))) :=
  if hl : 4095 ≤ Fintype.card D then liftOp (eIface D hl) (decU hl (kk (Fintype.card D) + 1) x)
  else 1

theorem finUnit_mem {D : Type} [Fintype D] [DecidableEq D]
    (x : FDesc (F (Fintype.card D)) (kk (Fintype.card D) + 1)) :
    finUnit F x ∈ Matrix.unitaryGroup (Bits (D ⊕ Fin (concWork (Fintype.card D)))) ℂ := by
  unfold finUnit
  split_ifs with hl
  · exact liftOp_mem_unitaryGroup (eIface D hl).injective (decU_mem_unitaryGroup hl _ x)
  · exact one_mem _

/-- **`exists_desc` for the finite code**: for `|D| ≥ 4095` every target of norm at most `c` has
a finite description whose clean block is within `c/4`, given `AbsSupply` for the family. -/
theorem fin_exists_desc (D : Type) [Fintype D] [DecidableEq D] (hl : 4095 ≤ Fintype.card D)
    (hS : AbsSupply (F (Fintype.card D)) hl) (A : Op D) (hA : ‖A‖ ≤ cRad) :
    ∃ x : FDesc (F (Fintype.card D)) (kk (Fintype.card D) + 1),
      ‖Precision.progBlock (finUnit F x) - A‖ ≤ cRad / 4 := by
  set n := Fintype.card D
  set A' : Mat (shp n) (kk n + 1) := toIx (enc0L n) (encBL hl) (kk n + 1)
    (Matrix.reindex (eBits D hl).symm (eBits D hl).symm A) with hA'
  have hnA' : ‖A'‖ = ‖A‖ := by
    rw [hA']
    show ‖Matrix.reindex (encI (enc0L n) (encBL hl) (kk n + 1))
      (encI (enc0L n) (encBL hl) (kk n + 1)) _‖ = _
    rw [normB_reindex, normB_reindex]
  have hcA : ‖A'‖ ≤ 2⁻¹ ^ 10 := by rw [hnA']; exact hA
  obtain ⟨x, hx⟩ := exists_fdesc hl hS A' hcA
  refine ⟨x, ?_⟩
  have hu : finUnit F x = liftOp (eIface D hl) (decU hl (kk n + 1) x) := by
    unfold finUnit; rw [dif_pos hl]
  rw [hu, progBlock_liftIface D hl]
  have e1 : A = Matrix.reindex (eBits D hl) (eBits D hl)
      (Matrix.reindex (eBits D hl).symm (eBits D hl).symm A) := by
    ext i j; simp [Matrix.reindex_apply]
  have hsub : ∀ M N : Matrix (Bits (DWL n)) (Bits (DWL n)) ℂ,
      Matrix.reindex (eBits D hl) (eBits D hl) M - Matrix.reindex (eBits D hl) (eBits D hl) N =
        Matrix.reindex (eBits D hl) (eBits D hl) (M - N) := by
    intro M N; ext i j; simp [Matrix.reindex_apply]
  conv_lhs => rw [e1]
  rw [hsub, normB_reindex]
  have e2 : ∀ M : Matrix (Bits (DWL n)) (Bits (DWL n)) ℂ,
      ‖M‖ = ‖toIx (enc0L n) (encBL hl) (kk n + 1) M‖ := fun M => (normB_reindex _ _).symm
  rw [e2, map_sub]
  unfold cRad
  exact hx

/-- **The finite core**: finite descriptions, their decoded unitaries, the work bound and the
existence of accepted descriptions for targets of norm at most `c` given `AbsSupply` at every `l ≥ 4095`. -/
noncomputable def finCore (hS : ∀ l (hl : 4095 ≤ l), AbsSupply (F l) hl) : SchemeCore where
  C := 200
  one_le_C := by norm_num
  work := concWork
  work_le := concWork_le
  Desc := fun D _ _ => FDesc (F (Fintype.card D)) (kk (Fintype.card D) + 1)
  unit := fun x => finUnit F x
  unit_mem := fun x => finUnit_mem F x
  exists_desc := fun D _ _ hl A hA => fin_exists_desc F D hl (hS _ hl) A hA

/-- The descriptions of the finite core form a finite type. -/
instance finCore_desc_fintype (hS : ∀ l (hl : 4095 ≤ l), AbsSupply (F l) hl) (D : Type)
    [Fintype D] [DecidableEq D] : Fintype ((finCore F hS).Desc D) :=
  inferInstanceAs (Fintype (FDesc (F (Fintype.card D)) (kk (Fintype.card D) + 1)))

end Core

/-! ### The selection with its own constant -/

/-- The `select` field of `Precision.ProgScheme` for the denotation of a core, with its own
constant `C_sel`. -/
def SelectWith (K : SchemeCore) (Csel : ℝ) : Prop :=
  ∀ (D : Type) [Fintype D] [DecidableEq D], 4095 ≤ Fintype.card D →
    ∀ (L : ℕ) (xs : Bits (Fin L) → K.Desc D),
      ∃ (t : ℕ) (cs : Circ ((Fin 2 ⊕ (Fin L ⊕ (D ⊕ Fin (K.work (Fintype.card D))))) ⊕ Fin t)),
        cs.Elem ∧
        Implements cs (cleanEmb (Fin 2 ⊕ (Fin L ⊕ (D ⊕ Fin (K.work (Fintype.card D))))) (Fin t))
          (modeSelect fun y => K.unit (xs y)) ∧
        (cs.tofCount : ℝ) ≤ Csel * (2 ^ Fintype.card D * Real.sqrt (2 ^ L)) ∧
        (Fintype.card ((Fin 2 ⊕ (Fin L ⊕ (D ⊕ Fin (K.work (Fintype.card D))))) ⊕ Fin t) : ℝ) ≤
          Csel * (2 ^ Fintype.card D * Real.sqrt (2 ^ L)) ∧
        ((t + cs.opCount : ℕ) : ℝ) ≤
          Csel * (((2 : ℝ) ^ Fintype.card D) ^ 2 * 2 ^ L /
            Real.logb 2 (2 + 2 ^ Fintype.card D * 2 ^ L))

/-- The same core with a larger constant `C'`. -/
noncomputable def SchemeCore.raise (K : SchemeCore) (C' : ℝ) (hC : K.C ≤ C') : SchemeCore where
  C := C'
  one_le_C := K.one_le_C.trans hC
  work := K.work
  work_le := fun q => (K.work_le q).trans (mul_le_mul_of_nonneg_right hC (by positivity))
  Desc := K.Desc
  unit := K.unit
  unit_mem := K.unit_mem
  exists_desc := K.exists_desc

/-- **A selection with its own constant `C_sel` is the selection of the core with the constant
`max (K.C, C_sel)`.** -/
theorem selectFor_raise (K : SchemeCore) (Csel : ℝ) (hsel : SelectWith K Csel) :
    SelectFor (K.raise (max K.C Csel) (le_max_left _ _)) := by
  intro D _ _ hD L xs
  obtain ⟨t, cs, hel, himp, h1, h2, h3⟩ := hsel D hD L xs
  refine ⟨t, cs, hel, himp, h1.trans ?_, h2.trans ?_, h3.trans ?_⟩
  · exact mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)
  · exact mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)
  · have hlog : 0 < Real.logb 2 (2 + 2 ^ Fintype.card D * 2 ^ L) := by
      have : (0 : ℝ) ≤ 2 ^ Fintype.card D * 2 ^ L := by positivity
      exact Real.logb_pos (by norm_num) (by linarith)
    exact mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)

/-- **A core and its selection with any constant give `FixedAccuracyStatement`** (through
`fixedAccuracy_of_core` with the constant `max (K.C, C_sel)`). -/
theorem fixedAccuracy_of_core_sel (K : SchemeCore) (Csel : ℝ) (hsel : SelectWith K Csel) :
    FixedAccuracyStatement :=
  fixedAccuracy_of_core (K.raise (max K.C Csel) (le_max_left _ _)) (selectFor_raise K Csel hsel)

lemma finCore_C (F : ∀ l, SeedFamily l) (hS : ∀ l (hl : 4095 ≤ l), AbsSupply (F l) hl) :
    (finCore F hS).C = 200 := rfl

/-- **Approximation and global selection from the finite code**: a seed family with `AbsSupply` at every layout and
the selection for the finite core, with its own constant, give `FixedAccuracyStatement`. -/
theorem fixedAccuracy_of_finite (F : ∀ l, SeedFamily l)
    (hS : ∀ l (hl : 4095 ≤ l), AbsSupply (F l) hl) (Csel : ℝ)
    (hsel : SelectWith (finCore F hS) Csel) : FixedAccuracyStatement :=
  fixedAccuracy_of_core_sel (finCore F hS) Csel hsel

end Round

end Graded
