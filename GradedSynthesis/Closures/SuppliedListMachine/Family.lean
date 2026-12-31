import GradedSynthesis.Closures.SuppliedListMachine.WellFormed

/-!
# The family of programs has the approximation property of Proposition 3.1(i)

The programs of the family in dimension `d = 2 ^ q` are the finite descriptions `x` with
`Algo.X.WFDesc`. We show that every matrix of norm at most `2⁻¹⁰` has a program in this family whose
clean block is within `2⁻¹⁰ / 4` of it (`exists_program`), for the layout used on the bit machine.
-/

open Matrix

open scoped Matrix.Norms.L2Operator

set_option synthInstance.maxSize 2048

namespace Graded.Paper.SuppliedListMachine

open CompileV3 Algo.X Sec5 Depth Round

variable {q : ℕ}

/-- Every matrix within the bounds of the recursion has bases that pass the tests of the compiler at
every level. -/
private lemma exists_bases (hq : 4095 ≤ q) : ∀ h ≤ kk q + 1, ∀ A : Mat (shp q) h, ‖A‖ ≤ aS q h →
    tau ((shp q).dim h) A ≤ tauS q h → ∃ S : STree (polyWalshFamC q) h,
      Fixed (alS q) (aS q) h (basesTC hq h S) A ∧
        LeafTau (alS q) (tauS q 0) h (basesTC hq h S) A
  | 0, _, _, _, hτ => ⟨(), trivial, hτ⟩
  | h + 1, hh, A, hA, hτ => by
    have hP := absLocalProbC_polyWalshFamC hq (h := h) (by omega) A hA hτ
    set good := {sd : SeedPair (polyWalshFamC q) h | ∀ c,
      ‖tgt (alS q) (nodeTC hq sd) A c‖ ≤ aS q h ∧
      tau ((shp q).dim h) (tgt (alS q) (nodeTC hq sd) A c) ≤ tauS q h}
    have hc := P_add_compl ((bitsLaw ((polyWalshFamC q).r h)).prod
      (bitsLaw ((polyWalshFamC q).r h))) good
    obtain ⟨sd, -, hsd⟩ := FinLaw.exists_good ((bitsLaw ((polyWalshFamC q).r h)).prod
      (bitsLaw ((polyWalshFamC q).r h))) goodᶜ (by linarith)
    have hsd' : sd ∈ good := by simpa using hsd
    choose S hF hT using fun c => exists_bases hq h (by omega) (tgt (alS q) (nodeTC hq sd) A c)
      (hsd' c).1 (hsd' c).2
    exact ⟨(sd, S), ⟨toIxC_unitary hq ((polyWalshFamC q).V_mem h sd.1),
      toIxC_unitary hq ((polyWalshFamC q).V_mem h sd.2), hA, hF⟩, hT⟩

/-- The clean block of a program in the order of the recursion. -/
private lemma decBlockC_eq_reindex (hq : 4095 ≤ q) (x : FDesc (polyWalshFamC q) (kk q + 1)) :
    decBlockC hq x = Matrix.reindex
      ((eBitsC hq).symm.trans (Prog.encI (enc0LC q) (encBLC hq) (kk q + 1)))
      ((eBitsC hq).symm.trans (Prog.encI (enc0LC q) (encBLC hq) (kk q + 1)))
      (Precision.progBlock (finUnitC x)) := by
  have hu : finUnitC x = liftOp (eIfaceC hq) (decUC hq (kk q + 1) x) := by
    unfold finUnitC; rw [dif_pos hq]
  rw [hu, progBlock_liftIfaceC hq, decBlockC]
  ext a b
  rw [toIxC, Prog.toIx_apply]
  simp [Matrix.reindex_apply]

/-- **Proposition 3.1(i) for the programs on the bit machine.** For every `q ≥ 4095`, every matrix
`A` of dimension `d = 2 ^ q` with `‖A‖ ≤ 2⁻¹⁰` has a program in the family whose clean block is
within `2⁻¹⁰ / 4` of `A`. -/
theorem exists_program (hq : 4095 ≤ q) (A : Op (Fin q)) (hA : ‖A‖ ≤ (2⁻¹ : ℝ) ^ 10) :
    ∃ x : FDesc (polyWalshFamC q) (kk q + 1), WFDesc _ x ∧
      ‖Precision.progBlock (finUnitC x) - A‖ ≤ (2⁻¹ : ℝ) ^ 10 / 4 := by
  let e := (eBitsC hq).symm.trans (Prog.encI (enc0LC q) (encBLC hq) (kk q + 1))
  let A' : Mat (shp q) (kk q + 1) := Matrix.reindex e e A
  have hA' : ‖A'‖ ≤ (2⁻¹ : ℝ) ^ 10 := (normB_reindex e A).trans_le hA
  have hτ : tau ((shp q).dim (kk q + 1)) A' ≤ tauS q (kk q + 1) := by
    refine (tau_le_opNorm A').trans (hA'.trans ?_)
    unfold tauS
    rw [Nat.sub_self, pow_zero, one_mul, lamS_root]
  obtain ⟨S, hF, hT⟩ := exists_bases hq (kk q + 1) le_rfl A' (by rw [aS_root]; exact hA') hτ
  have hT' := LeafTau.mono (tauS_zero_le hq) hT
  have hP := decBlockC_within hq S A' hF hT'
  set good := {ω | ‖decBlockC hq (genDC hq (gS q) (kk q + 1) S A' ω) - A'‖ ≤ (2⁻¹ : ℝ) ^ 10 / 4}
  have hc := P_add_compl (law (gS q) (alS q) (kk q + 1) (basesTC hq _ S) A') good
  obtain ⟨ω, -, hω⟩ := FinLaw.exists_good (law (gS q) (alS q) (kk q + 1) (basesTC hq _ S) A')
    goodᶜ (by linarith)
  have hω' : ω ∈ good := by simpa using hω
  refine ⟨_, wfDesc_genDC hq _ S A' hT' ω, ?_⟩
  have h : ‖Matrix.reindex e e (Precision.progBlock (finUnitC (genDC hq (gS q) (kk q + 1) S A' ω)) -
      A)‖ ≤ (2⁻¹ : ℝ) ^ 10 / 4 := by
    have h1 : ‖decBlockC hq (genDC hq (gS q) (kk q + 1) S A' ω) - A'‖ ≤ (2⁻¹ : ℝ) ^ 10 / 4 := hω'
    rwa [decBlockC_eq_reindex] at h1
  rwa [normB_reindex] at h

end Graded.Paper.SuppliedListMachine
