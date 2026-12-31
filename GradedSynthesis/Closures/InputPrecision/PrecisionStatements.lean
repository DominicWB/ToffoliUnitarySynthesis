import GradedSynthesis.Prog.Compiler
import GradedSynthesis.Closures.InputPrecision.TargetPrecision
import GradedSynthesis.Closures.InputPrecision.BlockPrecision

/-!
# Precision of the classical computation

The two parts of Lemma 8.1 (precision of the classical computation), with
`d = 2^l`, `n_d = l + 1`, `c = 2^{-10}` and `k = kk l`.

* `target_matrices`: **part (i)**. If the entries of the root target are multiples of `2^{-p₀}`,
  all the targets are calculated exactly with at most `p₀ + O((k + 1) n_d²)` bits per real and
  imaginary part throughout, for every history of rejected and accepted pairs of bases.
* `clean_blocks`: **part (ii)**. For every `d = 2^l` with `l ≥ 4095` there is `b₀ ≤ d^{9/14} poly(n_d)` such that for
  every program (bases of Lemma 5.2, rounded matrices of Lemma 5.4) the entries of the clean block
  of its circuit are multiples of `2^{-b₀}`, and Eq. (241) is evaluated exactly with at
  most `b₀ + O(1)` bits throughout. No condition is placed on the error of the program, so the
  rejected ones are included.
* `clean_blocks_canonical`: the same for the bases in the order of the wires used by the bit-level
  compiler, with the same `b₀`.

"Throughout" refers to the record of a calculation: the set of all the binary numbers formed,
including every partial sum in any order (`RecordedArithmetic`).
-/

open Matrix Finset
open scoped BigOperators Matrix.Norms.L2Operator

set_option linter.unusedSectionVars false
set_option synthInstance.maxSize 2048

namespace Graded.Paper.BlockPrecision

local notation "ℤ[i]" => GaussianInt

open Round Depth Sec5 Prog

/-! ### Part (i) -/

/-- **Lemma 8.1 (i), target matrices.** Let `‖A‖ ≤ c` at the
root and let the real and imaginary parts of its entries be integer multiples `M` of `2^{-p₀}`. For
every history of pairs of bases of Lemma 5.2, rejected and accepted, the calculation gives exactly
the targets of Eq. (240), and every binary number formed has at most
`p₀ + K (k + 1) n_d²` bits. The constant `K` is absolute. -/
theorem target_matrices : ∃ K : ℕ, ∀ (l : ℕ) (hl : 4095 ≤ l) (p₀ : ℕ)
    (A : Mat (shp l) (kk l + 1)) (M : GMat (Ix (shp l) (kk l + 1)) (Ix (shp l) (kk l + 1))),
    ‖A‖ ≤ (2⁻¹ : ℝ) ^ 10 →
    (∀ i j, A i j = ((M i j).re + (M i j).im * Complex.I) / 2 ^ p₀) →
    ∀ H : History l (SeedPair (walshFamily hl)) (kk l + 1),
      IsTargets (walshBases hl) (kk l + 1) p₀ H A (targetCalc (walshBases hl) p₀ H M).out ∧
      ∀ w ∈ (targetCalc (walshBases hl) p₀ H M).log,
        w.bits ≤ p₀ + K * ((kk l + 1) * (l + 1) ^ 2) := by
  refine ⟨36, fun l hl p₀ A M hA hM H => ?_⟩
  have hv : A = val p₀ M := by
    ext i j
    rw [hM, val_apply]
  subst hv
  exact targetCalc_spec (walshBases hl) hl p₀ M (hA.trans (by norm_num)) H

/-! ### The programs of the construction -/

section Rounded

variable {l : ℕ}

/-- The multiples of `g` chosen by the rounding `ω` of a leaf target. -/
noncomputable def gridNum (A : Mat (shp l) 0) (ω : LQ (shp l) → Bool) :
    GMat (Ix (shp l) 0) (Ix (shp l) 0) :=
  Matrix.of fun a a' => ⟨⌊(A a a').re / gS l⌋ + (if ω (a, a', false) then 1 else 0),
    ⌊(A a a').im / gS l⌋ + (if ω (a, a', true) then 1 else 0)⟩

/-- They are the numerators of the rounded matrix of Lemma 5.4. -/
lemma val_gridNum (A : Mat (shp l) 0) (ω : LQ (shp l) → Bool) :
    val (gridExp l) (gridNum A ω) = rnd (gS l) A ω := by
  have hg : ∀ x : ℝ, x / 2 ^ gridExp l = x * gS l := fun x => by
    rw [gS, _root_.one_div_pow]; ring
  ext a a'
  apply Complex.ext
  · rw [(val_re_im _ _ _ _).1, hg]
    simp only [gridNum, rnd, Matrix.of_apply, rv]
    push_cast
    rfl
  · rw [(val_re_im _ _ _ _).2, hg]
    simp only [gridNum, rnd, Matrix.of_apply, rv]
    push_cast
    rfl

/-- **The rounded matrix of a leaf target is a contraction**, since it is the clean block of the
unitary of Lemma 5.4. The hypothesis is the Frobenius bound of that lemma. -/
lemma norm_rnd_le_one (hl : 4095 ≤ l) {A : Mat (shp l) 0}
    (hA : tau (shp l).b A ≤ 2 * lamS l 0) (ω : LQ (shp l) → Bool) : ‖rnd (gS l) A ω‖ ≤ 1 := by
  have hM : tot (nqG (bexp := bexp l) (enc0L l) (gS l) A ω) ≤ 2 ^ gridExp l :=
    massOK_of_leafTau hl (m := gridExp l) rfl (gS_le l) 0 () A hA ω
  rw [← toIx_roundMat_G (enc0L l) (encBL hl) (m := gridExp l) rfl A ω, ← leafU_block _ hM]
  change ‖Matrix.reindex _ _ _‖ ≤ 1
  rw [Prog.norm_reindex]
  refine (norm_compress_le ?_ _).trans (l2_opNorm_le_one_of_unitary (leafU_mem_unitaryGroup _))
  intro d d' hd
  funext i
  simpa using congrFun hd (Sum.inr i)

variable {F : SeedFamily l} (W : WordBases l (SeedPair F))

/-- The bases of a tree of seeds. -/
noncomputable def treeBases : (h : ℕ) → STree F h → Bases (shp l) (cbS l) h
  | 0, _ => ()
  | h + 1, S => (W.node h S.1, fun c => treeBases h (S.2 c))

/-- **The program of a rounding**: the bases of the tree `S` and, at every leaf, the multiples of
`g` chosen by `ω` for the target reached from the root target `A`. -/
noncomputable def roundedProgram : (h : ℕ) → STree F h → Mat (shp l) h → Om (shp l) h →
    Program l (SeedPair F) h
  | 0, _, A, ω => gridNum A ω
  | h + 1, S, A, ω =>
      (S.1, fun c => roundedProgram h (S.2 c) (Round.tgt (alS l) (W.node h S.1) A c) (ω c))

lemma cleanBlock_rounded : ∀ (h : ℕ) (S : STree F h) (A : Mat (shp l) h) (ω : Om (shp l) h),
    cleanBlock W h (roundedProgram W h S A ω) =
      blk (gS l) (alS l) h (treeBases W h S) A ω
  | 0, _, A, ω => val_gridNum A ω
  | h + 1, S, A, ω => by
    change (W.node h S.1).Vᴴ * Sec2.Gmap (W.node h S.1).γ ((2 : ℂ) • ((alS l h : ℂ) •
      asm fun c => cleanBlock W h (roundedProgram W h (S.2 c)
        (Round.tgt (alS l) (W.node h S.1) A c) (ω c)))) * (W.node h S.1).W = _
    simp only [cleanBlock_rounded h]
    rfl

lemma leafContractions_rounded (hl : 4095 ≤ l) :
    ∀ (h : ℕ) (S : STree F h) (A : Mat (shp l) h) (ω : Om (shp l) h),
      LeafTau (alS l) (2 * lamS l 0) h (treeBases W h S) A →
      LeafContractions h (roundedProgram W h S A ω)
  | 0, _, A, ω, hA => by
    change ‖val (gridExp l) (gridNum A ω)‖ ≤ 1
    rw [val_gridNum]
    exact norm_rnd_le_one hl hA ω
  | h + 1, S, A, ω, hA => fun c => leafContractions_rounded hl h (S.2 c) _ (ω c) (hA c)

end Rounded

/-! ### Part (ii) -/

/-- The number `b₀` of part (ii). -/
noncomputable def b0 (l : ℕ) : ℕ := bitBound 80 l (kk l + 1)

/-- **Part (ii) for any bases that are words in sign layers** and any rounded matrices on the grid
that are contractions. -/
theorem clean_blocks_general {l : ℕ} (hl : 4095 ≤ l) {P : ℕ → Type} (W : WordBases l P)
    (x : Program l P (kk l + 1)) (hx : LeafContractions (kk l + 1) x) :
    (∀ i j, ∃ m n : ℤ, cleanBlock W (kk l + 1) x i j = (m + n * Complex.I) / 2 ^ b0 l) ∧
    (∃ e ≤ b0 l, val e (blockCalc W (kk l + 1) le_rfl x).out = cleanBlock W (kk l + 1) x) ∧
    ∀ w ∈ (blockCalc W (kk l + 1) le_rfl x).log, w.bits ≤ b0 l + 2 := by
  obtain ⟨hv, _, hd, hf⟩ := blockCalc_spec W hl (kk l + 1) le_rfl x hx
  refine ⟨fun i j => ?_, ⟨_, hd, hv⟩, fun w hw => hf.bits_le hw⟩
  obtain ⟨r, hr⟩ : ∃ r, b0 l = denExp l (kk l + 1) + r := ⟨_, (Nat.add_sub_of_le hd).symm⟩
  refine ⟨((blockCalc W (kk l + 1) le_rfl x).out i j).re * 2 ^ r,
    ((blockCalc W (kk l + 1) le_rfl x).out i j).im * 2 ^ r, ?_⟩
  rw [← hv, val_apply, hr, pow_add]
  push_cast
  have h2 : (2 : ℂ) ^ r ≠ 0 := pow_ne_zero _ two_ne_zero
  have h3 : (2 : ℂ) ^ denExp l (kk l + 1) ≠ 0 := pow_ne_zero _ two_ne_zero
  field_simp

lemma b0_le {l : ℕ} (hl : 4095 ≤ l) :
    (b0 l : ℝ) ≤ (439296 : ℕ) * ((2 : ℝ) ^ l) ^ ((9 : ℝ) / 14) * ((l + 1 : ℕ) : ℝ) ^ 16 := by
  refine (bitBound_le 80 hl).trans (le_of_eq ?_)
  norm_num

lemma treeBases_walsh {l : ℕ} (hl : 4095 ≤ l) : ∀ (h : ℕ) (S : STree (walshFamily hl) h),
    treeBases (walshBases hl) h S = basesT hl h S
  | 0, _ => rfl
  | h + 1, S => by
    change (nodeT hl S.1, fun c => treeBases (walshBases hl) h (S.2 c)) = _
    simp only [treeBases_walsh hl h]
    rfl

lemma treeBases_canonical {l : ℕ} (hl : 4095 ≤ l) :
    ∀ (h : ℕ) (S : STree (CompileV3.polyWalshFamilyC hl) h),
      treeBases (canonicalBases hl) h S = CompileV3.basesTC hl h S
  | 0, _ => rfl
  | h + 1, S => by
    change (CompileV3.nodeTC hl S.1, fun c => treeBases (canonicalBases hl) h (S.2 c)) = _
    simp only [treeBases_canonical hl h]
    rfl

/-- **Lemma 8.1 (ii), clean blocks.** There are absolute
constants `C`, `κ` such that for every `d = 2^l` with `l ≥ 4095` some nonnegative integer
`b₀ ≤ C d^{9/14} n_d^κ` has the following property. Take any tree `S` of bases of Lemma 5.2, any
root target `A` whose leaf targets satisfy the Frobenius bound of Lemma 5.4, and any rounding `ω`
of the leaves, whether it is accepted or rejected. Let `B` be the clean block of the unitary of
this program. Then

1. the real and imaginary parts of the entries of `B` are integer multiples of `2^{-b₀}`;
2. the evaluation of Eq. (241) from the leaves to the root gives `B` exactly;
3. every binary number formed in this evaluation has at most `b₀ + 2` bits. -/
theorem clean_blocks : ∃ C κ : ℕ, ∀ (l : ℕ) (hl : 4095 ≤ l), ∃ b₀ : ℕ,
    (b₀ : ℝ) ≤ C * ((2 : ℝ) ^ l) ^ ((9 : ℝ) / 14) * ((l + 1 : ℕ) : ℝ) ^ κ ∧
    ∀ (S : STree (walshFamily hl) (kk l + 1)) (A : Mat (shp l) (kk l + 1)),
      LeafTau (alS l) (2 * lamS l 0) (kk l + 1) (basesT hl (kk l + 1) S) A →
      ∀ ω : Om (shp l) (kk l + 1),
        (∀ i j, ∃ m n : ℤ, decBlock hl (genD hl (gS l) (kk l + 1) S A ω) i j =
          (m + n * Complex.I) / 2 ^ b₀) ∧
        (∃ e ≤ b₀, val e (blockCalc (walshBases hl) (kk l + 1) le_rfl
            (roundedProgram (walshBases hl) (kk l + 1) S A ω)).out =
          decBlock hl (genD hl (gS l) (kk l + 1) S A ω)) ∧
        ∀ w ∈ (blockCalc (walshBases hl) (kk l + 1) le_rfl
            (roundedProgram (walshBases hl) (kk l + 1) S A ω)).log, w.bits ≤ b₀ + 2 := by
  refine ⟨439296, 16, fun l hl => ⟨b0 l, b0_le hl, fun S A hA ω => ?_⟩⟩
  have h := clean_blocks_general hl (walshBases hl)
    (roundedProgram (walshBases hl) (kk l + 1) S A ω)
    (leafContractions_rounded (walshBases hl) hl _ S A ω (by rw [treeBases_walsh]; exact hA))
  rw [cleanBlock_rounded, treeBases_walsh, ← decBlock_genD hl S A hA ω] at h
  exact h

/-- **Part (ii) for the bit-level compiler**: the same bound for the programs over the canonical
order of the wires, whose clean blocks the compiler calculates. -/
theorem clean_blocks_canonical : ∃ C κ : ℕ, ∀ (l : ℕ) (hl : 4095 ≤ l), ∃ b₀ : ℕ,
    (b₀ : ℝ) ≤ C * ((2 : ℝ) ^ l) ^ ((9 : ℝ) / 14) * ((l + 1 : ℕ) : ℝ) ^ κ ∧
    ∀ (S : STree (CompileV3.polyWalshFamilyC hl) (kk l + 1)) (A : Mat (shp l) (kk l + 1)),
      LeafTau (alS l) (2 * lamS l 0) (kk l + 1) (CompileV3.basesTC hl (kk l + 1) S) A →
      ∀ ω : Om (shp l) (kk l + 1),
        (∀ i j, ∃ m n : ℤ,
          CompileV3.decBlockC hl (CompileV3.genDC hl (gS l) (kk l + 1) S A ω) i j =
            (m + n * Complex.I) / 2 ^ b₀) ∧
        (∃ e ≤ b₀, val e (blockCalc (canonicalBases hl) (kk l + 1) le_rfl
            (roundedProgram (canonicalBases hl) (kk l + 1) S A ω)).out =
          CompileV3.decBlockC hl (CompileV3.genDC hl (gS l) (kk l + 1) S A ω)) ∧
        ∀ w ∈ (blockCalc (canonicalBases hl) (kk l + 1) le_rfl
            (roundedProgram (canonicalBases hl) (kk l + 1) S A ω)).log, w.bits ≤ b₀ + 2 := by
  refine ⟨439296, 16, fun l hl => ⟨b0 l, b0_le hl, fun S A hA ω => ?_⟩⟩
  have h := clean_blocks_general hl (canonicalBases hl)
    (roundedProgram (canonicalBases hl) (kk l + 1) S A ω)
    (leafContractions_rounded (canonicalBases hl) hl _ S A ω
      (by rw [treeBases_canonical]; exact hA))
  rw [cleanBlock_rounded, treeBases_canonical, ← CompileV3.decBlockC_genDC hl S A hA ω] at h
  exact h

end Graded.Paper.BlockPrecision
