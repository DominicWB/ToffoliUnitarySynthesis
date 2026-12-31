import GradedSynthesis.Closures.InputPrecision.RecordedBases
import GradedSynthesis.Closures.BitMachine.Compiler.FourScales

/-!
# The bases of Lemma 5.2 as recorded words

The calculations of Section 8.2 act on the sign layers of a pair of bases. Here we collect what
they use at each subdivision (`WordBases`): the identification of the index of dimension `z_ℓ`
with `log z_ℓ` bits, the `16 n_d + 1` sign layers of each of the two bases, and the colouring of
the block index by `s_ℓ` colours, each occurring `D_ℓ/s_ℓ` times. We then show that the seeded
words of Lemma 5.2 (`walshBases`) and the same words in the canonical order of the wires used by
the bit-level compiler (`canonicalBases`) are of this form.
-/

open Matrix Finset
open scoped BigOperators Matrix.Norms.L2Operator

set_option linter.unusedSectionVars false
set_option synthInstance.maxSize 2048

namespace Graded.Paper.BlockPrecision

open Round Depth Sec5 Prog

/-! ### Words over a field as sign layers -/

section Word

variable {K : Type*} [Field K] [Fintype K] [DecidableEq K] {q : ℕ} {ι : Type} [Fintype ι]
  [DecidableEq ι]

/-- The sign layers of a word: layer `i` is negative where the trace bit of its polynomial is
one. -/
def wordSigns (φ : Bits (Fin q) ≃ K) (lam : K →+ ZMod 2) {m N : ℕ} (a : Fin (N + 1) → Fin m → K)
    (enc : ι ≃ Bits (Fin q)) (i : Fin (N + 1)) (x : ι) : Bool :=
  !decide (lam (Walsh.polyEval (a i) (φ (enc x))) = 0)

lemma signM_wordSigns (φ : Bits (Fin q) ≃ K) (lam : K →+ ZMod 2) {m N : ℕ}
    (a : Fin (N + 1) → Fin m → K) (enc : ι ≃ Bits (Fin q)) (i : Fin (N + 1)) :
    signM (wordSigns φ lam a enc i) =
      Matrix.reindex enc.symm enc.symm (Walsh.signMat φ lam (a i)) := by
  rw [Walsh.signMat, Matrix.reindex_apply, Matrix.submatrix_diagonal_equiv, signM]
  congr 1
  funext x
  simp only [wordSigns, Walsh.sgnL, sgn, Function.comp_apply, Equiv.symm_symm]
  by_cases h : lam (Walsh.polyEval (a i) (φ (enc x))) = 0 <;> simp [h]

/-- **A word of Lemma 5.2 is a word in its sign layers.** -/
lemma layered_wordSigns (φ : Bits (Fin q) ≃ K) (lam : K →+ ZMod 2) {m : ℕ}
    (enc : ι ≃ Bits (Fin q)) : ∀ (N : ℕ) (a : Fin (N + 1) → Fin m → K),
      layered enc N (wordSigns φ lam a enc) =
        Matrix.reindex enc.symm enc.symm (Walsh.word φ lam N a)
  | 0, a => signM_wordSigns φ lam a enc 0
  | N + 1, a => by
    rw [layered, Walsh.word, signM_wordSigns, walshU]
    have h := layered_wordSigns φ lam enc N (Fin.init a)
    have h' : (Fin.init (wordSigns φ lam a enc) : Fin (N + 1) → ι → Bool) =
        wordSigns φ lam (Fin.init a) enc := rfl
    rw [h', h]
    simp only [← Matrix.coe_reindexAlgEquiv ℂ ℂ, map_mul]

end Word

/-! ### Bases, colours and sign layers at every subdivision -/

/-- The sign layers of a pair of bases at height `h + 1` (depth `k - h`), and the identification of
the index with bits. Each word has `8 · 2 n_d = 16 n_d` Walsh–Hadamard transforms. -/
structure SignLayers (l h : ℕ) where
  enc : Ix (shp l) (h + 1) ≃ Bits (Fin (uB l h + bB l h))
  left : Fin (8 * tW l + 1) → Ix (shp l) (h + 1) → Bool
  right : Fin (8 * tW l + 1) → Ix (shp l) (h + 1) → Bool

/-- **Bases that are words in sign layers**, for the choices `P h` available at height `h + 1`:
the node of a choice, its sign layers, and the colouring of the block index. -/
structure WordBases (l : ℕ) (P : ℕ → Type) where
  node : ∀ h, P h → Node (shp l) (cbS l) h
  layers : ∀ h, h < kk l + 1 → P h → SignLayers l h
  node_V : ∀ h (hh : h < kk l + 1) p,
    (node h p).V = layered (layers h hh p).enc (8 * tW l) (layers h hh p).left
  node_W : ∀ h (hh : h < kk l + 1) p,
    (node h p).W = layered (layers h hh p).enc (8 * tW l) (layers h hh p).right
  grp : ∀ h, Fin ((shp l).R h) → Sec2.Col (hcL l h)
  node_γ : ∀ h p, (node h p).γ = Sec2.nodeCol (grp h)
  grp_card : ∀ h c, (Finset.univ.filter fun i => grp h i = c).card = 2 ^ jcL l h

/-- The index at height `h + 1` read as bits, for a layout of the wires. -/
def indexBits {bexp : ℕ} {hc jc : ℕ → ℕ} {sh : Shape} (enc0 : Bits (Fin bexp) ≃ Fin sh.b)
    (encB : ∀ k, Bits (FW (hc k) (jc k)) ≃ Fin (sh.R k)) {h u β : ℕ}
    (e : Fin u ⊕ Fin β ≃ DW bexp hc jc (h + 1)) : Ix sh (h + 1) ≃ Bits (Fin (u + β)) :=
  (encI enc0 encB (h + 1)).symm.trans
    ((Equiv.arrowCongr e.symm (Equiv.refl Bool)).trans (Walsh.wireBits u β))

/-- A word placed on the wires of a node and transported to the data index is a word in its sign
layers. -/
lemma toIx_word {K : Type*} [Field K] [Fintype K] [DecidableEq K]
    {bexp : ℕ} {hc jc : ℕ → ℕ} {sh : Shape} (enc0 : Bits (Fin bexp) ≃ Fin sh.b)
    (encB : ∀ k, Bits (FW (hc k) (jc k)) ≃ Fin (sh.R k)) {h u β : ℕ}
    (e : Fin u ⊕ Fin β ≃ DW bexp hc jc (h + 1)) (φ : Bits (Fin (u + β)) ≃ K) (lam : K →+ ZMod 2)
    {m N : ℕ} (a : Fin (N + 1) → Fin m → K) :
    toIx enc0 encB (h + 1) (liftOp e (Matrix.reindex (Walsh.wireBits u β).symm
        (Walsh.wireBits u β).symm (Walsh.word φ lam N a))) =
      layered (indexBits enc0 encB e) N (wordSigns φ lam a (indexBits enc0 encB e)) := by
  rw [layered_wordSigns]
  ext x y
  rw [toIx_apply, liftOp_equiv_apply]
  rfl

/-! ### The seeded words of Lemma 5.2 -/

section Families

variable {l : ℕ}

/-- The colouring by group bits: every colour occurs `2^{jc}` times. -/
lemma grpB_card {hc jc n : ℕ} (e : Bits (FW hc jc) ≃ Fin n) (c : Fin hc → Bool) :
    (Finset.univ.filter fun i : Fin n => grpB (e.symm i) = c).card = 2 ^ jc := by
  have h : (Finset.univ.filter fun i : Fin n => grpB (e.symm i) = c).card =
      (Finset.univ : Finset (Bits (Fin jc))).card := by
    refine (Finset.card_bij (fun r _ => e (Sum.elim c r)) ?_ ?_ ?_).symm
    · intro r _
      rw [Finset.mem_filter]
      exact ⟨Finset.mem_univ _, by rw [Equiv.symm_apply_apply]; rfl⟩
    · intro r _ r' _ hr
      have := e.injective hr
      funext i
      simpa using congrFun this (Sum.inr i)
    · intro i hi
      refine ⟨e.symm i ∘ Sum.inr, Finset.mem_univ _, ?_⟩
      have hc' : e.symm i ∘ Sum.inl = c := (Finset.mem_filter.1 hi).2
      rw [← hc', Sum.elim_comp_inl_inr, Equiv.apply_symm_apply]
  rw [h, Finset.card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]

/-- The index at height `h + 1` read as bits on the wires of the construction. -/
noncomputable def walshBits (hl : 4095 ≤ l) {h : ℕ} (hh : h < kk l + 1) :
    Ix (shp l) (h + 1) ≃ Bits (Fin (uB l h + bB l h)) :=
  indexBits (enc0L l) (encBL hl) (eW hl hh.le)

/-- The sign layers of a seed of Lemma 5.2. -/
noncomputable def walshSigns (hl : 4095 ≤ l) {h : ℕ} (hh : h < kk l + 1)
    (s : Bits (Fin (Walsh.seedLen (8 * tW l) (2 * tW l) (uB l h + bB l h)))) :
    Fin (8 * tW l + 1) → Ix (shp l) (h + 1) → Bool :=
  wordSigns (Walsh.gfPhi (uB l h + bB l h) (qW_ne_zero hl hh))
    (Walsh.gfBit (uB l h + bB l h) (qW_ne_zero hl hh))
    (Walsh.seedEquiv (Walsh.gfPhi (uB l h + bB l h) (qW_ne_zero hl hh)) (8 * tW l) (2 * tW l) s)
    (walshBits hl hh)

/-- **The basis of a seed is the word in its sign layers.** -/
lemma toIx_walshFamily (hl : 4095 ≤ l) {h : ℕ} (hh : h < kk l + 1)
    (s : Bits (Fin ((walshFamily hl).r h))) :
    toIx (enc0L l) (encBL hl) (h + 1) ((walshFamily hl).V h s) =
      layered (walshBits hl hh) (8 * tW l) (walshSigns hl hh s) := by
  rw [walshFamily_V hl hh]
  exact toIx_word (enc0L l) (encBL hl) (eW hl hh.le)
    (Walsh.gfPhi (uB l h + bB l h) (qW_ne_zero hl hh))
    (Walsh.gfBit (uB l h + bB l h) (qW_ne_zero hl hh))
    (Walsh.seedEquiv (Walsh.gfPhi (uB l h + bB l h) (qW_ne_zero hl hh)) (8 * tW l) (2 * tW l) s)

/-- **The random bases of Lemma 5.2**, on the wires of the construction. -/
noncomputable def walshBases (hl : 4095 ≤ l) : WordBases l (SeedPair (walshFamily hl)) where
  node _ sd := nodeT hl sd
  layers _ hh sd := ⟨walshBits hl hh, walshSigns hl hh sd.1, walshSigns hl hh sd.2⟩
  node_V _ hh sd := toIx_walshFamily hl hh sd.1
  node_W _ hh sd := toIx_walshFamily hl hh sd.2
  grp := grpL hl
  node_γ _ _ := rfl
  grp_card h c := grpB_card (encBL hl h) c

open CompileV3 in
/-- The index at height `h + 1` read as bits in the canonical order of the wires. -/
def canonicalBits (hl : 4095 ≤ l) {h : ℕ} (hh : h < kk l + 1) :
    Ix (shp l) (h + 1) ≃ Bits (Fin (uB l h + bB l h)) :=
  indexBits (enc0LC l) (encBLC hl) (eWC hl hh.le)

/-- The sign layers of a seed, over the explicit finite field used by the compiler. -/
noncomputable def canonicalSigns (hl : 4095 ≤ l) {h : ℕ} (hh : h < kk l + 1)
    (s : Bits (Fin (Walsh.seedLen (8 * tW l) (2 * tW l) (uB l h + bB l h)))) :
    Fin (8 * tW l + 1) → Ix (shp l) (h + 1) → Bool :=
  haveI : Fact (Irreducible (CompilerMath.irredPoly (uB l h + bB l h))) :=
    ⟨CompilerMath.irredPoly_irreducible (qW_ne_zero hl hh)⟩
  letI := CompilerMath.kfFintype (qW_ne_zero hl hh)
  letI := CompilerMath.kfDecidableEq (qW_ne_zero hl hh)
  wordSigns (CompilerMath.kfPhi (uB l h + bB l h) (qW_ne_zero hl hh))
    (CompilerMath.kfBit (uB l h + bB l h) (qW_ne_zero hl hh))
    (Walsh.seedEquiv (CompilerMath.kfPhi (uB l h + bB l h) (qW_ne_zero hl hh))
      (8 * tW l) (2 * tW l) s)
    (canonicalBits hl hh)

/-- **The basis of a seed in the canonical order is the word in its sign layers.** -/
lemma toIxC_polyWalsh (hl : 4095 ≤ l) {h : ℕ} (hh : h < kk l + 1)
    (s : Bits (Fin ((CompileV3.polyWalshFamilyC hl).r h))) :
    CompileV3.toIxC hl (h + 1) ((CompileV3.polyWalshFamilyC hl).V h s) =
      layered (canonicalBits hl hh) (8 * tW l) (canonicalSigns hl hh s) := by
  haveI : Fact (Irreducible (CompilerMath.irredPoly (uB l h + bB l h))) :=
    ⟨CompilerMath.irredPoly_irreducible (qW_ne_zero hl hh)⟩
  letI := CompilerMath.kfFintype (qW_ne_zero hl hh)
  letI := CompilerMath.kfDecidableEq (qW_ne_zero hl hh)
  have hV : (CompileV3.polyWalshFamilyC hl).V h s = liftOp (CompileV3.eWC hl hh.le)
      (CompilerMath.polyWalshUB (uB l h) (bB l h) (qW_ne_zero hl hh) (tW l) s) := by
    simp only [CompileV3.polyWalshFamilyC, dif_pos hh]
  rw [hV]
  exact toIx_word (CompileV3.enc0LC l) (CompileV3.encBLC hl) (CompileV3.eWC hl hh.le)
    (CompilerMath.kfPhi (uB l h + bB l h) (qW_ne_zero hl hh))
    (CompilerMath.kfBit (uB l h + bB l h) (qW_ne_zero hl hh))
    (Walsh.seedEquiv (CompilerMath.kfPhi (uB l h + bB l h) (qW_ne_zero hl hh))
      (8 * tW l) (2 * tW l) s)

/-- **The bases of Lemma 5.2 as used by the bit-level compiler**: the canonical order of the wires
and the explicit finite field. -/
noncomputable def canonicalBases (hl : 4095 ≤ l) :
    WordBases l (SeedPair (CompileV3.polyWalshFamilyC hl)) where
  node _ sd := CompileV3.nodeTC hl sd
  layers _ hh sd := ⟨canonicalBits hl hh, canonicalSigns hl hh sd.1, canonicalSigns hl hh sd.2⟩
  node_V _ hh sd := toIxC_polyWalsh hl hh sd.1
  node_W _ hh sd := toIxC_polyWalsh hl hh sd.2
  grp := CompileV3.grpLC hl
  node_γ _ _ := rfl
  grp_card h c := grpB_card (CompileV3.encBLC hl h) c

end Families

end Graded.Paper.BlockPrecision
