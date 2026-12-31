import GradedSynthesis.Prog.Concrete
import GradedSynthesis.Sec11.Uni.Main
import GradedSynthesis.Count.Start
import GradedSynthesis.Sec4.Words

/-!
# The concrete fixed-accuracy programs (Proposition 3.1 for the cubic construction)

Fix `k = kStart` and `c = cAmp k = 2 sin(π/(2·3^k))` (`Count/Start.lean`). For a data wire set
`D` with `|D| = q` the schedule of the construction is `Sq q = sched eStart (q + 1)` (`d = 2^q`).
When the schedule is admissible (`(Sq q).OK`):

* the data wires `DW` number exactly `q` (`card_DWq`) and the work wires `WW` number
  `concWork q = O(q)` (`concWork_le`);
* `concProg D X` is the full program unitary `progU` of the program sampler's tree, for the
  root target `cX'` (`X'` is `X` transported to the data index), with the sample chosen among the
  realised programs (positive weight) whose actual block is within `c/4` of `cX'`, relabelled
  onto `D ⊕ Fin (concWork q)` (data first, as in the interface);
* otherwise (finitely many small `q`) `concProg D X = 1` and `concWork q = 0`.

`concProg_close` (**Proposition 3.1(i) for these programs**): there is `q₀` such that for
`|D| ≥ q₀` and every contraction `X`, the clean block of `concProg D X` is within `c/4` of
`cX`. It combines `progU_block` (the clean block of the program unitary *is* the actual block
of the program sampler), `massOK_of_adm` (the leaf intervals fit, for every sample of the
admissible root target), `hyp_eventually` and `compiled_block` (the accuracy bound of the
program sampler and Proposition 3.1(i) at block level).

`ConcFamily` is Proposition 7.6 for these programs: the coherent selection of any
finite family, forward and actual adjoint, by circuits of cost `O(d√m)`. `concCompiler`
assembles the interface of Proposition 3.1 from it, and `graded_uniform_of_family` is the
endpoint.

**Sampled programs and certified output.** Nothing above depends on *which* realised program
is chosen, beyond the root test:

* `sampProg D hS τ θ X ω` is the relabelled program unitary of an **arbitrary** sample `ω` of
  the program sampler's tree for the root target `cX'`, for arbitrary thresholds `τ` of the
  trace-power clipping rule inside the tree (`σC hS τ`);
* `sampProg_block`: for `|D| ≥ q₀`, every contraction `X` and **every** sample `ω`, the distance
  of the clean block of `sampProg D hS τ θ X ω` from `cX` *equals* `‖blk ω − cX'‖`, the quantity
  of the root test, which is a function of the classically computed matrix `Sec5.blk`. So a
  program accepted by the test `‖blk ω − cX'‖ ≤ c/4` is certified, whatever its probability;
* `sampProg_fail`: a sample drawn from the sampler's law fails the test with probability at most
  `e^{−(q+1)²}` (`Sec4.compiled_block_sampler` gives the expected work and the retries);
* **`sampProg_roottest`**: the same for any test that a compiler can evaluate: a decidable
  predicate `accM` on the error matrix `Y = blk ω − cX'` (`rootErr`) that accepts only if
  `‖Y‖ ≤ c/4` and accepts whenever `‖Y‖ ≤ 7c/40` (`GapTest`). Every accepted sample gives a
  program whose clean block is within `c/4` of `cX` (soundness); every sample with
  `‖Y‖ ≤ 7c/40` is accepted (completeness), so that a drawn sample is rejected with probability
  at most `e^{−(q+1)²}` and the retry bounds hold for this test. **`sampProg_tptest`** is the
  instance evaluated in exact arithmetic: the trace-power comparison
  `Tr (((Y+E)ᴴ(Y+E))^p) ≤ τr`, where `E` accounts for a dyadic approximation of `c` in the
  target;
* a `Selector` consists of public clip thresholds and a sample for every target; if its samples
  pass the root test (`Selector.Passes`) — in particular if each of them was accepted by a sound
  test, as in `sampProg_roottest` — its programs `selProg` satisfy Proposition 3.1(i)
  (`selProg_close`), and with Proposition 7.6 for them (`SelFamily`, proved from the tower counts
  in `Root/Assemble.lean`) they form an instance of the interface of Proposition 3.1
  (`selCompiler`). The programs `concProg` above are the special case of a selector chosen by
  existence (with the thresholds `thr0`).

Section, lemma and equation numbers in this module refer to the paper; the construction with a
cubic amplification step is described in docs/CUBIC_CONSTRUCTION.md.
-/

open Matrix Finset Filter
open scoped Matrix.Norms.L2Operator

set_option synthInstance.maxSize 2048

namespace Graded

namespace Prog

open Sec4 Sec4.Sched Logical

/-! ### Operator norms under reindexing -/

lemma reindex_eq_conj {α β : Type*} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
    (e : α ≃ β) (A : Matrix α α ℂ) :
    Matrix.reindex e e A = (bemb e.symm)ᴴ * A * bemb e.symm := by
  ext i j
  rw [mul_bemb_apply, Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.mul_apply,
    Finset.sum_eq_single (e.symm i)]
  · simp [Matrix.conjTranspose_apply, bemb_apply]
  · intro a _ ha
    simp [Matrix.conjTranspose_apply, bemb_apply, ha]
  · simp

lemma norm_reindex_le {α β : Type*} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
    (e : α ≃ β) (A : Matrix α α ℂ) : ‖Matrix.reindex e e A‖ ≤ ‖A‖ := by
  rw [reindex_eq_conj]
  have h1 : ‖(bemb e.symm : Matrix α β ℂ)‖ ≤ 1 :=
    Sec5.norm_le_one_of_isometry (conjTranspose_bemb_mul_bemb e.symm.injective)
  have h2 : ‖(bemb e.symm : Matrix α β ℂ)ᴴ‖ ≤ 1 := by
    rw [Matrix.l2_opNorm_conjTranspose]; exact h1
  calc ‖(bemb e.symm : Matrix α β ℂ)ᴴ * A * bemb e.symm‖
      ≤ ‖(bemb e.symm : Matrix α β ℂ)ᴴ‖ * ‖A‖ * ‖(bemb e.symm : Matrix α β ℂ)‖ :=
        (Matrix.l2_opNorm_mul _ _).trans
          (mul_le_mul_of_nonneg_right (Matrix.l2_opNorm_mul _ _) (norm_nonneg _))
    _ ≤ 1 * ‖A‖ * 1 := by gcongr
    _ = ‖A‖ := by ring

/-- Reindexing by an equivalence preserves the operator norm. -/
lemma norm_reindex {α β : Type*} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
    (e : α ≃ β) (A : Matrix α α ℂ) : ‖Matrix.reindex e e A‖ = ‖A‖ := by
  refine le_antisymm (norm_reindex_le e A) ?_
  have h := norm_reindex_le e.symm (Matrix.reindex e e A)
  have e1 : Matrix.reindex e.symm e.symm (Matrix.reindex e e A) = A := by
    ext i j; simp [Matrix.reindex_apply]
  rwa [e1] at h

/-! ### The concrete schedule and wires -/

/-- The root amplitude `c = cAmp kStart`. -/
noncomputable abbrev cC : ℝ := cAmp kStart

/-- The schedule for `q` data qubits (`n = q + 1`, `d = 2^q`). -/
noncomputable def Sq (q : ℕ) : Sched := sched eStart (q + 1)

lemma Sq_n (q : ℕ) : (Sq q).n = q + 1 := rfl

/-- The data wires of the programs on `q` data qubits. -/
abbrev DWq (q : ℕ) := DW (Sq q).bexp (Sq q).hc (jcS (Sq q)) (Sq q).L

/-- The work wires of the programs on `q` data qubits. -/
abbrev WWq (q : ℕ) := WW ((Sq q).gexp cC) (Sq q).hc (jcS (Sq q)) (Sq q).L

lemma card_DWq {q : ℕ} (hS : (Sq q).OK) : Fintype.card (DWq q) = q := by
  have h := card_DW hS (Sq q).L le_rfl
  rw [(Sq q).hexp_L hS, Sq_n] at h
  simpa using h

/-- The persistent work of the programs on `q` data qubits. -/
noncomputable def concWork (q : ℕ) : ℕ := by
  classical
  exact if (Sq q).OK then Fintype.card (WWq q) else 0

lemma concWork_eq {q : ℕ} (hS : (Sq q).OK) : concWork q = Fintype.card (WWq q) := by
  unfold concWork; rw [if_pos hS]

section Prog

variable {D : Type} [Fintype D] [DecidableEq D]

/-- The data wires of `D` as the program's data wires. -/
noncomputable def eDq (hS : (Sq (Fintype.card D)).OK) : D ≃ DWq (Fintype.card D) :=
  Fintype.equivOfCardEq (by rw [card_DWq hS])

/-- The work wires `Fin (concWork q)` as the program's work wires. -/
noncomputable def eWq {q : ℕ} (hS : (Sq q).OK) : Fin (concWork q) ≃ WWq q :=
  Fintype.equivOfCardEq (by rw [Fintype.card_fin, concWork_eq hS])

/-- The wire relabelling `work ⊕ data → D ⊕ Fin (concWork q)`. -/
noncomputable def wE (hS : (Sq (Fintype.card D)).OK) :
    WWq (Fintype.card D) ⊕ DWq (Fintype.card D) ≃ D ⊕ Fin (concWork (Fintype.card D)) :=
  (Equiv.sumComm _ _).trans (Equiv.sumCongr (eDq hS).symm (eWq hS).symm)

/-- The induced relabelling of data basis states. -/
noncomputable def ρE (hS : (Sq (Fintype.card D)).OK) : Bits (DWq (Fintype.card D)) ≃ Bits D :=
  Equiv.arrowCongr (eDq hS).symm (Equiv.refl Bool)

/-- The target transported to the data index of the program sampler. -/
noncomputable def Xt (hS : (Sq (Fintype.card D)).OK) (X : Matrix (Bits D) (Bits D) ℂ) :
    Sec5.Mat (Sq (Fintype.card D)).shape (Sq (Fintype.card D)).L :=
  toIx (enc0S _) (encBS hS) _ (Matrix.reindex (ρE hS).symm (ρE hS).symm X)

lemma norm_Xt (hS : (Sq (Fintype.card D)).OK) (X : Matrix (Bits D) (Bits D) ℂ) :
    ‖Xt hS X‖ = ‖X‖ := by
  unfold Xt
  rw [show ∀ M, toIx (enc0S (Sq (Fintype.card D))) (encBS hS) (Sq (Fintype.card D)).L M =
    Matrix.reindex (encI (enc0S _) (encBS hS) _) (encI (enc0S _) (encBS hS) _) M from fun M => rfl,
    norm_reindex, norm_reindex]

/-- The clean compression of a relabelled program. -/
lemma clean_liftOp_wE (hS : (Sq (Fintype.card D)).OK)
    (M : Op (WWq (Fintype.card D) ⊕ DWq (Fintype.card D))) :
    (cleanEmb D (Fin (concWork (Fintype.card D))))ᴴ * liftOp (wE hS) M *
        cleanEmb D (Fin (concWork (Fintype.card D))) =
      Matrix.reindex (ρE hS) (ρE hS)
        ((Jw (WWq (Fintype.card D)) (DWq (Fintype.card D)))ᴴ * M *
          Jw (WWq (Fintype.card D)) (DWq (Fintype.card D))) := by
  have hJ : bemb (zeroExt (wE hS)) * (Jw (WWq (Fintype.card D)) (DWq (Fintype.card D)) *
      bemb (ρE hS).symm) = cleanEmb D (Fin (concWork (Fintype.card D))) := by
    unfold Jw cleanEmb
    rw [bemb_mul_bemb, bemb_mul_bemb]
    congr 1
    funext x
    rw [Function.comp_apply, Function.comp_apply, zeroExt_equiv]
    funext v
    rcases v with d | i
    · simp [wE, ρE, Equiv.arrowCongr_apply]
    · simp [wE, zb]
  rw [compress_liftOp (wE hS).injective M _ _ hJ, reindex_eq_conj]
  simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]

end Prog

/-! ### The programs -/

/-- A realised program (positive weight) whose actual block is within `c/4` of `cX'`. -/
def GoodSamp (S : Sched) (σf : S.SigmaF) (X' : Sec5.Mat S.shape S.L)
    (ω : Sec5.Samp S.shape S.L) : Prop :=
  (Sec5.law (S.data σf cC) S.L (((cC : ℝ) : ℂ) • X')).w ω ≠ 0 ∧
    ‖Sec5.blk (S.data σf cC) S.L (((cC : ℝ) : ℂ) • X') ω - ((cC : ℝ) : ℂ) • X'‖ ≤ cC / 4

/-- The program unitary of a chosen realised program for the root target `cX'`. -/
noncomputable def selU {q : ℕ} (hS : (Sq q).OK) (X' : Sec5.Mat (Sq q).shape (Sq q).L) :
    Op (WWq q ⊕ DWq q) := by
  classical
  exact if h : ∃ ω, GoodSamp (Sq q) (σC hS thr0) X' ω then
    progU (m := (Sq q).gexp cC) (enc0S (Sq q)) (encBS hS) ((Sq q).data (σC hS thr0) cC) (Sq q).L
      (((cC : ℝ) : ℂ) • X') h.choose
  else 1

/-- The node unitaries (the changes of basis, Section 5.1) are unitary. -/
lemma vw_Sq (q : ℕ) (σf : (Sq q).SigmaF) (θ : (Sq q).WC) :
    ∀ k (A : Sec5.Mat (Sq q).shape (k + 1)),
    ((Sq q).dataW σf θ cC).V k A ∈ Matrix.unitaryGroup (Sec5.Ix (Sq q).shape (k + 1)) ℂ ∧
      ((Sq q).dataW σf θ cC).W k A ∈ Matrix.unitaryGroup (Sec5.Ix (Sq q).shape (k + 1)) ℂ :=
  fun k A => (Sq q).vwW_unitary σf θ k A

lemma selU_mem {q : ℕ} (hS : (Sq q).OK) (X' : Sec5.Mat (Sq q).shape (Sq q).L) :
    selU hS X' ∈ Matrix.unitaryGroup (Bits (WWq q ⊕ DWq q)) ℂ := by
  unfold selU
  split_ifs with h
  · exact progU_mem_unitaryGroup (m := (Sq q).gexp cC) (enc0S (Sq q)) (encBS hS)
      (vw_Sq q (σC hS thr0) ((Sq q).wc0 (σC hS thr0))) _ _ _
  · exact one_mem _

/-! ### Admissible word choices -/

/-- **The canonical words are admissible** for all large `q` (the two-sided balancing lemma, by
existence). -/
lemma wordsOK_wc0_Sq : ∃ q₀ : ℕ, ∀ q, q₀ ≤ q → ∀ σf : (Sq q).SigmaF,
    (Sq q).WordsOK σf ((Sq q).wc0 σf) cC := by
  obtain ⟨n₁, hn₁⟩ := eventually_atTop.1 (hypW_eventually eStart_ge kStart_ge kStart_spec)
  exact ⟨n₁, fun q hq σf => (hn₁ (q + 1) (by omega)).1 σf⟩

/-- **The words read from any table of accepted pairs are admissible** for all large `q`
(`Sec4/Words.lean`: an accepted pair gives admissible child targets, and an entry that was not
accepted is replaced by the canonical words). -/
lemma wordsOK_tab_Sq : ∃ q₀ : ℕ, ∀ q, q₀ ≤ q → ∀ (σf : (Sq q).SigmaF)
    (wt : (Sq q).WordTests cC) (K : Finset (Sq q).Key) (T : (Sq q).Tab K),
    (Sq q).WordsOK σf ((Sq q).tabWC wt σf K T) cC := by
  obtain ⟨q₀, hq₀⟩ := wordsOK_wc0_Sq
  exact ⟨q₀, fun q hq σf wt K T => (Sq q).wordsOK_tab wt σf K T (hq₀ q hq σf)⟩

/-! ### The program of an arbitrary sample -/

/-- The relabelled program unitary of an arbitrary sample `ω` of the program sampler's tree
for the root target `cX'` (`X'` is `X` on the data index), with the clip thresholds `τ`. -/
noncomputable def sampProg (D : Type) [Fintype D] [DecidableEq D]
    (hS : (Sq (Fintype.card D)).OK) (τ : ℕ → ℝ) (θ : (Sq (Fintype.card D)).WC)
    (X : Matrix (Bits D) (Bits D) ℂ)
    (ω : Sec5.Samp (Sq (Fintype.card D)).shape (Sq (Fintype.card D)).L) :
    Op (D ⊕ Fin (concWork (Fintype.card D))) :=
  liftOp (wE hS) (progU (m := (Sq (Fintype.card D)).gexp cC) (enc0S (Sq (Fintype.card D)))
    (encBS hS) ((Sq (Fintype.card D)).dataW (σC hS τ) θ cC) (Sq (Fintype.card D)).L
    (((cC : ℝ) : ℂ) • Xt hS X) ω)

theorem sampProg_unitary (D : Type) [Fintype D] [DecidableEq D]
    (hS : (Sq (Fintype.card D)).OK) (τ : ℕ → ℝ) (θ : (Sq (Fintype.card D)).WC)
    (X : Matrix (Bits D) (Bits D) ℂ)
    (ω : Sec5.Samp (Sq (Fintype.card D)).shape (Sq (Fintype.card D)).L) :
    sampProg D hS τ θ X ω ∈ Matrix.unitaryGroup (Bits (D ⊕ Fin (concWork (Fintype.card D)))) ℂ :=
  liftOp_mem_unitaryGroup (wE hS).injective
    (progU_mem_unitaryGroup (m := (Sq (Fintype.card D)).gexp cC) (enc0S (Sq (Fintype.card D)))
      (encBS hS) (vw_Sq (Fintype.card D) (σC hS τ) θ) _ _ _)

/-- **The root test is a test of the circuit's clean block.** For every sample `ω` (of any
weight) and every choice of clip thresholds, the distance of the clean block of its program
unitary from `cX` equals `‖blk ω − cX'‖`, computed from the actual block of the program
sampler. -/
theorem sampProg_block : ∃ q₀ : ℕ, ∀ (D : Type) [Fintype D] [DecidableEq D],
    q₀ ≤ Fintype.card D → ∀ (hS : (Sq (Fintype.card D)).OK) (τ : ℕ → ℝ)
      (θ : (Sq (Fintype.card D)).WC), (Sq (Fintype.card D)).WordsOK (σC hS τ) θ cC →
      ∀ (X : Matrix (Bits D) (Bits D) ℂ), ‖X‖ ≤ 1 →
      ∀ ω : Sec5.Samp (Sq (Fintype.card D)).shape (Sq (Fintype.card D)).L,
      ‖(cleanEmb D (Fin (concWork (Fintype.card D))))ᴴ * sampProg D hS τ θ X ω *
          cleanEmb D (Fin (concWork (Fintype.card D))) - ((cC : ℝ) : ℂ) • X‖ =
        ‖Sec5.blk ((Sq (Fintype.card D)).dataW (σC hS τ) θ cC) (Sq (Fintype.card D)).L
          (((cC : ℝ) : ℂ) • Xt hS X) ω - ((cC : ℝ) : ℂ) • Xt hS X‖ := by
  obtain ⟨n₁, hn₁⟩ := eventually_atTop.1 (hypW_eventually eStart_ge kStart_ge kStart_spec)
  refine ⟨n₁, fun D _ _ hq hS τ θ hθ X hX ω => ?_⟩
  have hP := (hn₁ (Fintype.card D + 1) (by omega)).2 (σC hS τ) θ hθ
  have hc : 0 < cC := cAmp_pos kStart
  have hcs : cC ≤ 1 / 10 ^ 5 := cAmp_small kStart_ge
  -- the target on the data index
  set X' := Xt hS X with hX'
  have hX'1 : ‖X'‖ ≤ 1 := by rw [hX', norm_Xt]; exact hX
  -- the leaf intervals fit for every sample
  have ht : (Sq (Fintype.card D)).tt cC 0 ≤ 1 / 16 := by
    rw [Sched.tt_zero (S := Sq (Fintype.card D)) hc, show K₁ = 108 from rfl]
    have h1 : (Sq (Fintype.card D)).rr 0 * cC ≤ 1 / 600 :=
      rr0_mul_le hc kStart_spec (Fintype.card D + 1)
    have h0 : 0 ≤ (Sq (Fintype.card D)).rr 0 * cC :=
      mul_nonneg (Sched.rr_pos (S := Sq (Fintype.card D)) 0).le hc.le
    have h2 : ((Sq (Fintype.card D)).rr 0 * cC) ^ 2 ≤ (1 / 600) ^ 2 := pow_le_pow_left₀ h0 h1 2
    nlinarith
  have hμ := μ_le_two hS hc ht (Sq (Fintype.card D)).L le_rfl
  have hM := massOK_of_adm hS hc hcs hμ hP (Sq (Fintype.card D)).L le_rfl
    (((cC : ℝ) : ℂ) • X') ω (by exact hP.root_adm X' hX'1)
  -- the clean block of the program unitary is the actual block
  have hblk := progU_block (m := (Sq (Fintype.card D)).gexp cC)
    (enc0S (Sq (Fintype.card D))) (encBS hS) (Sq (Fintype.card D)).L (Sq (Fintype.card D)).grp
    (fun k hk p => grp_encBS hS hk p) (fun k _ => rfl) (fun k hk => data_ς_jc hS cC hk) rfl
    (vw_Sq (Fintype.card D) (σC hS τ) θ) (Sq (Fintype.card D)).L le_rfl _ _ hM
  -- transport back to `D`
  unfold sampProg
  rw [clean_liftOp_wE hS]
  set B := (Jw (WWq (Fintype.card D)) (DWq (Fintype.card D)))ᴴ *
    progU (m := (Sq (Fintype.card D)).gexp cC) (enc0S (Sq (Fintype.card D))) (encBS hS)
      ((Sq (Fintype.card D)).dataW (σC hS τ) θ cC) (Sq (Fintype.card D)).L (((cC : ℝ) : ℂ) • X')
        ω *
    Jw (WWq (Fintype.card D)) (DWq (Fintype.card D)) with hB
  set Xd := Matrix.reindex (ρE hS).symm (ρE hS).symm X with hXd
  have e1 : Matrix.reindex (ρE hS) (ρE hS) B - ((cC : ℝ) : ℂ) • X =
      Matrix.reindex (ρE hS) (ρE hS) (B - ((cC : ℝ) : ℂ) • Xd) := by
    ext i j; simp [hXd, Matrix.reindex_apply]
  have e2 : ∀ M, toIx (enc0S (Sq (Fintype.card D))) (encBS hS) (Sq (Fintype.card D)).L M =
      Matrix.reindex (encI (enc0S _) (encBS hS) _) (encI (enc0S _) (encBS hS) _) M :=
    fun M => rfl
  have e3 : toIx (enc0S (Sq (Fintype.card D))) (encBS hS) (Sq (Fintype.card D)).L
      (B - ((cC : ℝ) : ℂ) • Xd) =
      Sec5.blk ((Sq (Fintype.card D)).dataW (σC hS τ) θ cC) (Sq (Fintype.card D)).L (((cC : ℝ) : ℂ) • X')
        ω - ((cC : ℝ) : ℂ) • X' := by
    have e4 : toIx (enc0S (Sq (Fintype.card D))) (encBS hS) (Sq (Fintype.card D)).L Xd = X' :=
      rfl
    rw [map_sub, map_smul, hB, hblk, e4]
  rw [e1, norm_reindex, ← norm_reindex (encI (enc0S _) (encBS hS) _), ← e2, e3]

/-- **A drawn program is accurate with high probability**: for `|D| = q ≥ q₀` and every
contraction `X`, a sample drawn from the sampler's law for `cX'` gives a program whose clean
block misses `‖· − cX‖ ≤ c/4` with probability at most `e^{−(q+1)²}`. -/
theorem sampProg_fail : ∃ q₀ : ℕ, ∀ (D : Type) [Fintype D] [DecidableEq D],
    q₀ ≤ Fintype.card D → ∀ (hS : (Sq (Fintype.card D)).OK) (τ : ℕ → ℝ)
      (θ : (Sq (Fintype.card D)).WC), (Sq (Fintype.card D)).WordsOK (σC hS τ) θ cC →
      ∀ (X : Matrix (Bits D) (Bits D) ℂ), ‖X‖ ≤ 1 →
      (Sec5.law ((Sq (Fintype.card D)).dataW (σC hS τ) θ cC) (Sq (Fintype.card D)).L
          (((cC : ℝ) : ℂ) • Xt hS X)).P
        {ω | cC / 4 < ‖(cleanEmb D (Fin (concWork (Fintype.card D))))ᴴ * sampProg D hS τ θ X ω *
          cleanEmb D (Fin (concWork (Fintype.card D))) - ((cC : ℝ) : ℂ) • X‖} ≤
        Real.exp (-((Fintype.card D : ℝ) + 1) ^ 2) := by
  obtain ⟨q₁, hq₁⟩ := sampProg_block
  obtain ⟨n₀, hn₀⟩ := compiled_block_sampler eStart_ge kStart_ge kStart_spec
  refine ⟨max q₁ n₀, fun D _ _ hq hS τ θ hθ X hX => ?_⟩
  have hX'1 : ‖Xt hS X‖ ≤ 1 := by rw [norm_Xt]; exact hX
  have h := (hn₀ (Fintype.card D + 1) (by omega) (σC hS τ) θ hθ (Xt hS X) hX'1).1
  have hev : {ω | cC / 4 < ‖(cleanEmb D (Fin (concWork (Fintype.card D))))ᴴ *
      sampProg D hS τ θ X ω * cleanEmb D (Fin (concWork (Fintype.card D))) -
        ((cC : ℝ) : ℂ) • X‖} =
      {ω | cC / 4 < ‖Sec5.blk ((Sq (Fintype.card D)).dataW (σC hS τ) θ cC) (Sq (Fintype.card D)).L
        (((cC : ℝ) : ℂ) • Xt hS X) ω - ((cC : ℝ) : ℂ) • Xt hS X‖} := by
    ext ω
    simp only [Set.mem_setOf_eq]
    rw [hq₁ D ((le_max_left _ _).trans hq) hS τ θ hθ X hX ω]
  rw [hev]
  refine h.trans (le_of_eq ?_)
  push_cast
  ring_nf

/-- The error matrix of the root test: `Y = blk ω − cX'`, computed classically from the sample
(with the clip thresholds `τ`). -/
noncomputable abbrev rootErr (D : Type) [Fintype D] [DecidableEq D]
    (hS : (Sq (Fintype.card D)).OK) (τ : ℕ → ℝ) (θ : (Sq (Fintype.card D)).WC)
    (X : Matrix (Bits D) (Bits D) ℂ)
    (ω : Sec5.Samp (Sq (Fintype.card D)).shape (Sq (Fintype.card D)).L) :
    Sec5.Mat (Sq (Fintype.card D)).shape (Sq (Fintype.card D)).L :=
  Sec5.blk ((Sq (Fintype.card D)).dataW (σC hS τ) θ cC) (Sq (Fintype.card D)).L
    (((cC : ℝ) : ℂ) • Xt hS X) ω - ((cC : ℝ) : ℂ) • Xt hS X

/-- The law of the samples of one attempt for the target `X` (with the clip thresholds `τ`). -/
noncomputable abbrev sampLaw (D : Type) [Fintype D] [DecidableEq D]
    (hS : (Sq (Fintype.card D)).OK) (τ : ℕ → ℝ) (θ : (Sq (Fintype.card D)).WC)
    (X : Matrix (Bits D) (Bits D) ℂ) :
    FinLaw (Sec5.Samp (Sq (Fintype.card D)).shape (Sq (Fintype.card D)).L) :=
  Sec5.law ((Sq (Fintype.card D)).dataW (σC hS τ) θ cC) (Sq (Fintype.card D)).L
    (((cC : ℝ) : ℂ) • Xt hS X)

/-- The root block of the program sampler's tree has order `d = 2^q`. -/
lemma card_IxL {q : ℕ} (hS : (Sq q).OK) :
    Fintype.card (Sec5.Ix (Sq q).shape (Sq q).L) = 2 ^ q := by
  rw [Sec5.card_Ix, (Sq q).dim_eq _ le_rfl, (Sq q).hexp_L hS, Sq_n, Nat.add_sub_cancel]

/-- **The certified root test** (Section 8.1). For `|D| = q ≥ q₀`, every choice `τ` of the clip
thresholds, every contraction `X`, and every decidable test `accM` on error matrices that is a
norm test with the gap `[7c/40, c/4]` (`GapTest`), applied to the classically computed error
`Y = blk ω − cX'` (`rootErr`) of a sample `ω`:

* **soundness**: the clean block of the program of every accepted sample is within `c/4` of
  `cX`;
* **completeness**: every sample with `‖Y‖ ≤ 7c/40` is accepted;
* a sample drawn from the sampler's law is rejected with probability at most `e^{−(q+1)²}`;
* independent draws, stopped at the first accepted one, cost at most
  `8(q+1) ∑_h (d/z_h)² cw_h` in expectation for every nonnegative work profile `cw` (per trial
  of a node of height `h`), and `m` draws are all rejected with probability at most `2^{−m}`. -/
theorem sampProg_roottest : ∃ q₀ : ℕ, ∀ (D : Type) [Fintype D] [DecidableEq D],
    q₀ ≤ Fintype.card D → ∀ (hS : (Sq (Fintype.card D)).OK) (τ : ℕ → ℝ)
      (θ : (Sq (Fintype.card D)).WC), (Sq (Fintype.card D)).WordsOK (σC hS τ) θ cC →
      ∀ (X : Matrix (Bits D) (Bits D) ℂ), ‖X‖ ≤ 1 →
      ∀ (accM : Sec5.Mat (Sq (Fintype.card D)).shape (Sq (Fintype.card D)).L → Prop)
        [DecidablePred accM], GapTest (7 * cC / 40) (cC / 4) accM →
      (∀ ω, accM (rootErr D hS τ θ X ω) →
        ‖(cleanEmb D (Fin (concWork (Fintype.card D))))ᴴ * sampProg D hS τ θ X ω *
          cleanEmb D (Fin (concWork (Fintype.card D))) - ((cC : ℝ) : ℂ) • X‖ ≤ cC / 4) ∧
      (∀ ω, ‖rootErr D hS τ θ X ω‖ ≤ 7 * cC / 40 → accM (rootErr D hS τ θ X ω)) ∧
      (sampLaw D hS τ θ X).P {ω | ¬ accM (rootErr D hS τ θ X ω)} ≤
        Real.exp (-((Fintype.card D : ℝ) + 1) ^ 2) ∧
      ∀ cw : ℕ → ℝ, (∀ h, 0 ≤ cw h) → ∀ m : ℕ,
        (attLaw (sampLaw D hS τ θ X) m).E
          (retryCost (Sec5.cost cw (Sq (Fintype.card D)).L)
            (fun ω => accM (rootErr D hS τ θ X ω)) m) ≤
          8 * ((Fintype.card D : ℝ) + 1) * ∑ h ∈ range ((Sq (Fintype.card D)).L + 1),
            (Sec5.mult (Sq (Fintype.card D)).shape (Sq (Fintype.card D)).L h : ℝ) ^ 2 * cw h ∧
        (attLaw (sampLaw D hS τ θ X) m).P
          {x | allFail (fun ω => accM (rootErr D hS τ θ X ω)) m x} ≤ (1 / 2) ^ m := by
  obtain ⟨q₁, hq₁⟩ := sampProg_block
  obtain ⟨n₀, hn₀⟩ := compiled_block_roottest eStart_ge kStart_ge kStart_spec
  refine ⟨max q₁ n₀, fun D _ _ hq hS τ θ hθ X hX accM _ hT => ?_⟩
  have hX'1 : ‖Xt hS X‖ ≤ 1 := by rw [norm_Xt]; exact hX
  obtain ⟨h1, h2, h3, h4⟩ :=
    hn₀ (Fintype.card D + 1) (by omega) (σC hS τ) θ hθ (Xt hS X) hX'1 accM hT
  have e : ((Fintype.card D + 1 : ℕ) : ℝ) = (Fintype.card D : ℝ) + 1 := Nat.cast_add_one _
  refine ⟨fun ω hω => ?_, h2, ?_, fun cw hcw m => ?_⟩
  · rw [hq₁ D ((le_max_left _ _).trans hq) hS τ θ hθ X hX ω]
    exact h1 ω hω
  · rw [← e]
    exact h3
  · obtain ⟨h5, h6⟩ := h4 cw hcw m
    refine ⟨?_, h6⟩
    rw [← e]
    exact h5

/-- **The certified trace-power root test** (Section 8.1). The instance of `sampProg_roottest`
that a compiler evaluates exactly. Let `p = 2^j`, let `E` be any fixed matrix with `‖E‖ ≤ η`
(`η ≤ c/4`; in the compiler `Y + E` is the error matrix evaluated with a dyadic approximation
of `c`, and `E = 0`, `η = 0` is the unperturbed test), and let `τr` be a threshold with
`d (7c/40 + η)^{2p} ≤ τr ≤ (c/4 − η)^{2p}` (such thresholds exist when `p ≥ q` and
`η ≤ c/1000`: `root_window`). Then the test `Tr (((Y+E)ᴴ(Y+E))^p) ≤ τr` has all the properties
of `sampProg_roottest`. -/
theorem sampProg_tptest : ∃ q₀ : ℕ, ∀ (D : Type) [Fintype D] [DecidableEq D],
    q₀ ≤ Fintype.card D → ∀ (hS : (Sq (Fintype.card D)).OK) (τ : ℕ → ℝ)
      (θ : (Sq (Fintype.card D)).WC), (Sq (Fintype.card D)).WordsOK (σC hS τ) θ cC →
      ∀ (X : Matrix (Bits D) (Bits D) ℂ), ‖X‖ ≤ 1 → ∀ (j : ℕ) (η τr : ℝ)
      (E : Sec5.Mat (Sq (Fintype.card D)).shape (Sq (Fintype.card D)).L), ‖E‖ ≤ η → η ≤ cC / 4 →
      (2 : ℝ) ^ Fintype.card D * (7 * cC / 40 + η) ^ (2 * 2 ^ j) ≤ τr →
      τr ≤ (cC / 4 - η) ^ (2 * 2 ^ j) →
      (∀ ω, tpow j (rootErr D hS τ θ X ω + E) ≤ τr →
        ‖(cleanEmb D (Fin (concWork (Fintype.card D))))ᴴ * sampProg D hS τ θ X ω *
          cleanEmb D (Fin (concWork (Fintype.card D))) - ((cC : ℝ) : ℂ) • X‖ ≤ cC / 4) ∧
      (∀ ω, ‖rootErr D hS τ θ X ω‖ ≤ 7 * cC / 40 → tpow j (rootErr D hS τ θ X ω + E) ≤ τr) ∧
      (sampLaw D hS τ θ X).P {ω | ¬ tpow j (rootErr D hS τ θ X ω + E) ≤ τr} ≤
        Real.exp (-((Fintype.card D : ℝ) + 1) ^ 2) ∧
      ∀ cw : ℕ → ℝ, (∀ h, 0 ≤ cw h) → ∀ m : ℕ,
        (attLaw (sampLaw D hS τ θ X) m).E
          (retryCost (Sec5.cost cw (Sq (Fintype.card D)).L)
            (fun ω => tpow j (rootErr D hS τ θ X ω + E) ≤ τr) m) ≤
          8 * ((Fintype.card D : ℝ) + 1) * ∑ h ∈ range ((Sq (Fintype.card D)).L + 1),
            (Sec5.mult (Sq (Fintype.card D)).shape (Sq (Fintype.card D)).L h : ℝ) ^ 2 * cw h ∧
        (attLaw (sampLaw D hS τ θ X) m).P
          {x | allFail (fun ω => tpow j (rootErr D hS τ θ X ω + E) ≤ τr) m x} ≤ (1 / 2) ^ m := by
  obtain ⟨q₀, hq₀⟩ := sampProg_roottest
  refine ⟨q₀, fun D _ _ hq hS τ θ hθ X hX j η τr E hE hη hτ1 hτ2 => ?_⟩
  have hcard : ((Fintype.card (Sec5.Ix (Sq (Fintype.card D)).shape (Sq (Fintype.card D)).L) : ℕ)
      : ℝ) = 2 ^ Fintype.card D := by
    rw [card_IxL hS, Nat.cast_pow, Nat.cast_ofNat]
  exact hq₀ D hq hS τ θ hθ X hX
    (fun Y : Sec5.Mat (Sq (Fintype.card D)).shape (Sq (Fintype.card D)).L =>
      tpow j (Y + E) ≤ τr)
    (gapTest_tpow E hE hη (by rw [hcard]; exact hτ1) hτ2)

/-! ### The root test with sampled basis words -/

/-- **The law of one root attempt with sampled basis words** for the target `X` (Section 8.1;
`Sec4.Sched.rootLaw`): a table of accepted pairs at the keys of `K`, independent of the pilot and
rounding coins, then a sample of the program sampler with the words read from the table (and
the clip thresholds `τ`). -/
noncomputable abbrev attemptLaw (D : Type) [Fintype D] [DecidableEq D]
    (hS : (Sq (Fintype.card D)).OK) (τ : ℕ → ℝ) (wt : (Sq (Fintype.card D)).WordTests cC)
    (K : Finset (Sq (Fintype.card D)).Key) (X : Matrix (Bits D) (Bits D) ℂ) :
    FinLaw ((Sq (Fintype.card D)).Tab K ×
      Sec5.Samp (Sq (Fintype.card D)).shape (Sq (Fintype.card D)).L) :=
  (Sq (Fintype.card D)).rootLaw wt (σC hS τ) K (((cC : ℝ) : ℂ) • Xt hS X)

/-- **The certified root test with sampled basis words** (Section 8.1). For `|D| = q ≥ q₀`, every
choice `τ` of the clip thresholds, all word tests `wt` (`Sec4.Sched.WordTests`: norm tests with
gaps on the child targets, cf. Eqs. (241) and (242)), every finite set `K` of keys, every
contraction `X` and every decidable norm test `accM` with the gap `[7c/40, c/4]` on the root
error `Y`:

* **soundness**: for every table `T` and every sample `ω`, if the error of the program with the
  words of `T` is accepted, the clean block of that program is within `c/4` of `cX`;
* **completeness**: every attempt with `‖Y‖ ≤ 7c/40` is accepted;
* an attempt drawn from `attemptLaw` (a table of accepted pairs, then the program sample) is
  rejected with probability at most `e^{−(q+1)²}`;
* independent attempts, stopped at the first accepted one, cost at most
  `8(q+1) ∑_h (d/z_h)² cw_h` in expectation (program trials; the proposals of words are counted
  separately, `Sec4.Sched.proposals_key`), and `m` attempts are all rejected with probability at
  most `2^{−m}`. -/
theorem tabProg_roottest : ∃ q₀ : ℕ, ∀ (D : Type) [Fintype D] [DecidableEq D],
    q₀ ≤ Fintype.card D → ∀ (hS : (Sq (Fintype.card D)).OK) (τ : ℕ → ℝ)
      (wt : (Sq (Fintype.card D)).WordTests cC) (K : Finset (Sq (Fintype.card D)).Key)
      (X : Matrix (Bits D) (Bits D) ℂ), ‖X‖ ≤ 1 →
      ∀ (accM : Sec5.Mat (Sq (Fintype.card D)).shape (Sq (Fintype.card D)).L → Prop)
        [DecidablePred accM], GapTest (7 * cC / 40) (cC / 4) accM →
      (∀ T ω, accM (rootErr D hS τ ((Sq (Fintype.card D)).tabWC wt (σC hS τ) K T) X ω) →
        ‖(cleanEmb D (Fin (concWork (Fintype.card D))))ᴴ *
            sampProg D hS τ ((Sq (Fintype.card D)).tabWC wt (σC hS τ) K T) X ω *
          cleanEmb D (Fin (concWork (Fintype.card D))) - ((cC : ℝ) : ℂ) • X‖ ≤ cC / 4) ∧
      (∀ T ω, ‖rootErr D hS τ ((Sq (Fintype.card D)).tabWC wt (σC hS τ) K T) X ω‖ ≤
          7 * cC / 40 →
        accM (rootErr D hS τ ((Sq (Fintype.card D)).tabWC wt (σC hS τ) K T) X ω)) ∧
      (attemptLaw D hS τ wt K X).P
          {x | ¬ accM (rootErr D hS τ ((Sq (Fintype.card D)).tabWC wt (σC hS τ) K x.1) X x.2)} ≤
        Real.exp (-((Fintype.card D : ℝ) + 1) ^ 2) ∧
      ∀ cw : ℕ → ℝ, (∀ h, 0 ≤ cw h) → ∀ m : ℕ,
        (attLaw (attemptLaw D hS τ wt K X) m).E
          (retryCost (fun x => Sec5.cost cw (Sq (Fintype.card D)).L x.2)
            (fun x => accM (rootErr D hS τ ((Sq (Fintype.card D)).tabWC wt (σC hS τ) K x.1) X
              x.2)) m) ≤
          8 * ((Fintype.card D : ℝ) + 1) * ∑ h ∈ range ((Sq (Fintype.card D)).L + 1),
            (Sec5.mult (Sq (Fintype.card D)).shape (Sq (Fintype.card D)).L h : ℝ) ^ 2 * cw h ∧
        (attLaw (attemptLaw D hS τ wt K X) m).P
          {x | allFail (fun x => accM (rootErr D hS τ
            ((Sq (Fintype.card D)).tabWC wt (σC hS τ) K x.1) X x.2)) m x} ≤ (1 / 2) ^ m := by
  obtain ⟨q₁, hq₁⟩ := sampProg_block
  obtain ⟨q₂, hq₂⟩ := wordsOK_tab_Sq
  obtain ⟨n₀, hn₀⟩ := root_words eStart_ge kStart_ge kStart_spec
  refine ⟨max (max q₁ q₂) n₀, fun D _ _ hq hS τ wt K X hX accM _ hT => ?_⟩
  have hX'1 : ‖Xt hS X‖ ≤ 1 := by rw [norm_Xt]; exact hX
  obtain ⟨h1, h2, h3, h4⟩ :=
    hn₀ (Fintype.card D + 1) (by omega) (σC hS τ) wt K (Xt hS X) hX'1 accM hT
  have e : ((Fintype.card D + 1 : ℕ) : ℝ) = (Fintype.card D : ℝ) + 1 := Nat.cast_add_one _
  refine ⟨fun T ω hω => ?_, h2, ?_, fun cw hcw m => ?_⟩
  · rw [hq₁ D (by omega) hS τ _ (hq₂ (Fintype.card D) (by omega) (σC hS τ) wt K T) X hX ω]
    exact h1 T ω hω
  · rw [← e]
    exact h3
  · obtain ⟨h5, h6⟩ := h4 cw hcw m
    refine ⟨?_, h6⟩
    rw [← e]
    exact h5

/-- **The concrete phase-specified program** of the target `X` on the data wires `D`. -/
noncomputable def concProg (D : Type) [Fintype D] [DecidableEq D]
    (X : Matrix (Bits D) (Bits D) ℂ) : Op (D ⊕ Fin (concWork (Fintype.card D))) := by
  classical
  exact if hS : (Sq (Fintype.card D)).OK then liftOp (wE hS) (selU hS (Xt hS X)) else 1

theorem concProg_unitary (D : Type) [Fintype D] [DecidableEq D]
    (X : Matrix (Bits D) (Bits D) ℂ) :
    concProg D X ∈ Matrix.unitaryGroup (Bits (D ⊕ Fin (concWork (Fintype.card D)))) ℂ := by
  unfold concProg
  split_ifs with hS
  · exact liftOp_mem_unitaryGroup (wE hS).injective (selU_mem hS _)
  · exact one_mem _

/-- The concrete program is the program of the chosen sample. -/
lemma concProg_eq_sampProg {D : Type} [Fintype D] [DecidableEq D]
    (hS : (Sq (Fintype.card D)).OK) (X : Matrix (Bits D) (Bits D) ℂ)
    (hex : ∃ ω, GoodSamp (Sq (Fintype.card D)) (σC hS thr0) (Xt hS X) ω) :
    concProg D X = sampProg D hS thr0 ((Sq (Fintype.card D)).wc0 (σC hS thr0)) X hex.choose := by
  unfold concProg sampProg
  rw [dif_pos hS]
  unfold selU
  rw [dif_pos hex]

/-- **Proposition 3.1(i) for the concrete programs.** -/
theorem concProg_close : ∃ q₀ : ℕ, ∀ (D : Type) [Fintype D] [DecidableEq D],
    q₀ ≤ Fintype.card D → ∀ X : Matrix (Bits D) (Bits D) ℂ, ‖X‖ ≤ 1 →
      ‖(cleanEmb D (Fin (concWork (Fintype.card D))))ᴴ * concProg D X *
          cleanEmb D (Fin (concWork (Fintype.card D))) - ((cC : ℝ) : ℂ) • X‖ ≤ cC / 4 := by
  obtain ⟨n₀, hn₀⟩ := compiled_block eStart_ge kStart_ge kStart_spec
  obtain ⟨n₁, hn₁⟩ := eventually_atTop.1 (sched_OK eStart eStart_ge)
  obtain ⟨q₁, hq₁⟩ := sampProg_block
  obtain ⟨q₂, hq₂⟩ := wordsOK_wc0_Sq
  refine ⟨max (max q₁ q₂) (max n₀ n₁), fun D _ _ hq X hX => ?_⟩
  have hS : (Sq (Fintype.card D)).OK := (hn₁ (Fintype.card D + 1) (by omega)).1
  have hX'1 : ‖Xt hS X‖ ≤ 1 := by rw [norm_Xt]; exact hX
  -- a realised program with an accurate actual block
  have hex : ∃ ω, GoodSamp (Sq (Fintype.card D)) (σC hS thr0) (Xt hS X) ω :=
    hn₀ (Fintype.card D + 1) (by omega) (σC hS thr0) (Xt hS X) hX'1
  rw [concProg_eq_sampProg hS X hex, hq₁ D (by omega) hS thr0 _
    (hq₂ (Fintype.card D) (by omega) (σC hS thr0)) X hX]
  exact hex.choose_spec.2

/-! ### The work bound -/

/-- **The persistent work is `O(d)`** (indeed `O(log d)`). -/
theorem concWork_le : ∃ C₀ : ℝ, 0 < C₀ ∧ ∀ q, (concWork q : ℝ) ≤ C₀ * 2 ^ q := by
  have hc : 0 < cC := cAmp_pos kStart
  obtain ⟨M, hM⟩ := exists_pow_lt_of_lt_one hc (by norm_num : (1 / 2 : ℝ) < 1)
  refine ⟨M + 25, by positivity, fun q => ?_⟩
  have hnat : concWork q ≤ (M + 25) * 2 ^ q := by
    by_cases hS : (Sq q).OK
    · rw [concWork_eq hS]
      have h1 : Fintype.card (WWq q) ≤
          (Sq q).gexp cC + 1 + 2 * (Sq q).hexp (Sq q).L + 5 * (Sq q).L :=
        card_WW_le hS ((Sq q).gexp cC) (Sq q).L le_rfl
      have h2 := gexp_le hS hc hM.le
      have h3 := (Sq q).hexp_L hS
      have h4 := L_le_n hS
      have h5 : q < 2 ^ q := q.lt_two_pow_self
      rw [Sq_n] at h2 h3 h4
      rw [Nat.add_sub_cancel] at h3
      have h6 : M * 1 ≤ M * 2 ^ q := Nat.mul_le_mul_left M Nat.one_le_two_pow
      have h7 : (M + 25) * 2 ^ q = M * 2 ^ q + 25 * 2 ^ q := by ring
      have h8 : 1 ≤ 2 ^ q := Nat.one_le_two_pow
      rw [h7]
      generalize M * 2 ^ q = A at h6 ⊢
      generalize 2 ^ q = B at h5 h8 ⊢
      omega
    · unfold concWork; rw [if_neg hS]; exact Nat.zero_le _
  calc (concWork q : ℝ) ≤ ((M + 25) * 2 ^ q : ℕ) := by exact_mod_cast hnat
    _ = (M + 25) * 2 ^ q := by push_cast; ring

/-! ### Proposition 7.6 for the concrete programs, and the endpoint -/

/-- **Proposition 7.6 for the concrete programs**: the coherent selection of any
finite family of the programs `concProg D (tgt x)`, forward and actual adjoint, with
worst-record non-Clifford count and total width `O(d √m)`. -/
def ConcFamily : Prop :=
  ∃ (q₀ : ℕ) (C₀ : ℝ), ∀ (D : Type) [Fintype D] [DecidableEq D], q₀ ≤ Fintype.card D →
    ∀ (L : ℕ) (tgt : Bits (Fin L) → Matrix (Bits D) (Bits D) ℂ), (∀ x, ‖tgt x‖ ≤ 1) →
    ∃ (t : ℕ) (cf ca : Circ ((Fin L ⊕ (D ⊕ Fin (concWork (Fintype.card D)))) ⊕ Fin t)),
      Implements cf (cleanEmb (Fin L ⊕ (D ⊕ Fin (concWork (Fintype.card D)))) (Fin t))
        (selectOp fun x => concProg D (tgt x)) ∧
      Implements ca (cleanEmb (Fin L ⊕ (D ⊕ Fin (concWork (Fintype.card D)))) (Fin t))
        (selectOp fun x => concProg D (tgt x))ᴴ ∧
      (cf.tcount : ℝ) ≤ C₀ * (2 ^ Fintype.card D * Real.sqrt (2 ^ L)) ∧
      (ca.tcount : ℝ) ≤ C₀ * (2 ^ Fintype.card D * Real.sqrt (2 ^ L)) ∧
      (Fintype.card ((Fin L ⊕ (D ⊕ Fin (concWork (Fintype.card D)))) ⊕ Fin t) : ℝ) ≤
        C₀ * (2 ^ Fintype.card D * Real.sqrt (2 ^ L))

/-- The interface of Proposition 3.1, built from the concrete programs and Proposition 7.6. -/
noncomputable def concCompiler (h : ConcFamily) : FixedAccuracyCompiler where
  k := kStart
  one_le_k := one_le_kStart
  q₀ := max concProg_close.choose h.choose
  C₀ := max concWork_le.choose h.choose_spec.choose
  work := concWork
  work_le q := (concWork_le.choose_spec.2 q).trans
    (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))
  prog := concProg
  prog_unitary := concProg_unitary
  prog_close D _ _ hq X hX :=
    concProg_close.choose_spec D ((le_max_left _ _).trans hq) X hX
  family D _ _ hq L tgt htgt := by
    obtain ⟨t, cf, ca, h1, h2, h3, h4, h5⟩ :=
      h.choose_spec.choose_spec D ((le_max_right _ _).trans hq) L tgt htgt
    have hpos : 0 ≤ (2 : ℝ) ^ Fintype.card D * Real.sqrt (2 ^ L) := by positivity
    have hC := mul_le_mul_of_nonneg_right
      (le_max_right concWork_le.choose h.choose_spec.choose) hpos
    exact ⟨t, cf, ca, h1, h2, h3.trans hC, h4.trans hC, h5.trans hC⟩

/-- **The endpoint for the concrete construction**: Proposition 7.6 for the concrete programs
implies the graded uniform synthesis theorem (with the counted circuit as witness). -/
theorem graded_uniform_of_family (h : ConcFamily) : GradedUniformStatement :=
  graded_uniform_of_compiler (concCompiler h)

/-! ### Selectors: the interface of Proposition 3.1 from arbitrary samples passing the root test -/

/-- A selector of programs: the public clip thresholds (by number of data qubits and height),
and for every target a word choice and one sample of the program sampler's tree (for instance
the words read from the table of accepted pairs and the sample of an accepted attempt of the
compiler on that target). -/
structure Selector : Type 1 where
  thr : ℕ → ℕ → ℝ
  wc : ∀ (D : Type) [Fintype D] [DecidableEq D] (_ : (Sq (Fintype.card D)).OK),
    Matrix (Bits D) (Bits D) ℂ → (Sq (Fintype.card D)).WC
  samp : ∀ (D : Type) [Fintype D] [DecidableEq D] (_ : (Sq (Fintype.card D)).OK),
    Matrix (Bits D) (Bits D) ℂ → Sec5.Samp (Sq (Fintype.card D)).shape (Sq (Fintype.card D)).L

/-- The selected word choices are admissible (`WordsOK`) and the selected samples pass the root
test `‖blk − cX'‖ ≤ c/4`, for all contractions on at least `q₀` qubits. The root test concerns the
classically computed actual block only; the words read from tables of accepted pairs are
admissible whatever the tables (`wordsOK_tab_Sq`, `Selector.passes_of_tables`). -/
def Selector.Passes (sel : Selector) (q₀ : ℕ) : Prop :=
  ∀ (D : Type) [Fintype D] [DecidableEq D], q₀ ≤ Fintype.card D →
    ∀ (hS : (Sq (Fintype.card D)).OK) (X : Matrix (Bits D) (Bits D) ℂ), ‖X‖ ≤ 1 →
      (Sq (Fintype.card D)).WordsOK (σC hS (sel.thr (Fintype.card D))) (sel.wc D hS X) cC ∧
      ‖rootErr D hS (sel.thr (Fintype.card D)) (sel.wc D hS X) X (sel.samp D hS X)‖ ≤ cC / 4

/-- **A selector whose words are read from tables of accepted pairs passes** as soon as its samples
pass the root test (for instance because each was accepted by a sound test, `tabProg_roottest`):
the admissibility of the words holds for every table. -/
theorem Selector.passes_of_tables (sel : Selector)
    (htab : ∀ (D : Type) [Fintype D] [DecidableEq D] (hS : (Sq (Fintype.card D)).OK)
      (X : Matrix (Bits D) (Bits D) ℂ), ∃ (wt : (Sq (Fintype.card D)).WordTests cC)
        (K : Finset (Sq (Fintype.card D)).Key) (T : (Sq (Fintype.card D)).Tab K),
        sel.wc D hS X = (Sq (Fintype.card D)).tabWC wt (σC hS (sel.thr (Fintype.card D))) K T)
    {q₁ : ℕ} (hroot : ∀ (D : Type) [Fintype D] [DecidableEq D], q₁ ≤ Fintype.card D →
      ∀ (hS : (Sq (Fintype.card D)).OK) (X : Matrix (Bits D) (Bits D) ℂ), ‖X‖ ≤ 1 →
        ‖rootErr D hS (sel.thr (Fintype.card D)) (sel.wc D hS X) X (sel.samp D hS X)‖ ≤
          cC / 4) :
    ∃ q₀, sel.Passes q₀ := by
  obtain ⟨q₂, hq₂⟩ := wordsOK_tab_Sq
  refine ⟨max q₁ q₂, fun D _ _ hq hS X hX => ⟨?_, hroot D (by omega) hS X hX⟩⟩
  obtain ⟨wt, K, T, h⟩ := htab D hS X
  rw [h]
  exact hq₂ _ (by omega) _ wt K T

/-- The program of the selected words and sample. -/
noncomputable def selProg (sel : Selector) (D : Type) [Fintype D] [DecidableEq D]
    (X : Matrix (Bits D) (Bits D) ℂ) : Op (D ⊕ Fin (concWork (Fintype.card D))) := by
  classical
  exact if hS : (Sq (Fintype.card D)).OK then
    sampProg D hS (sel.thr (Fintype.card D)) (sel.wc D hS X) X (sel.samp D hS X) else 1

lemma selProg_eq (sel : Selector) {D : Type} [Fintype D] [DecidableEq D]
    (hS : (Sq (Fintype.card D)).OK) (X : Matrix (Bits D) (Bits D) ℂ) :
    selProg sel D X =
      sampProg D hS (sel.thr (Fintype.card D)) (sel.wc D hS X) X (sel.samp D hS X) := by
  unfold selProg; rw [dif_pos hS]

theorem selProg_unitary (sel : Selector) (D : Type) [Fintype D] [DecidableEq D]
    (X : Matrix (Bits D) (Bits D) ℂ) :
    selProg sel D X ∈ Matrix.unitaryGroup (Bits (D ⊕ Fin (concWork (Fintype.card D)))) ℂ := by
  unfold selProg
  split_ifs with hS
  · exact sampProg_unitary D hS _ _ X _
  · exact one_mem _

/-- **Proposition 3.1(i) for the programs of a selector passing the root test.** -/
theorem selProg_close (sel : Selector) {q₁ : ℕ} (hsel : sel.Passes q₁) :
    ∃ q₀ : ℕ, ∀ (D : Type) [Fintype D] [DecidableEq D],
      q₀ ≤ Fintype.card D → ∀ X : Matrix (Bits D) (Bits D) ℂ, ‖X‖ ≤ 1 →
        ‖(cleanEmb D (Fin (concWork (Fintype.card D))))ᴴ * selProg sel D X *
            cleanEmb D (Fin (concWork (Fintype.card D))) - ((cC : ℝ) : ℂ) • X‖ ≤ cC / 4 := by
  obtain ⟨n₁, hn₁⟩ := eventually_atTop.1 (sched_OK eStart eStart_ge)
  obtain ⟨q₂, hq₂⟩ := sampProg_block
  refine ⟨max q₁ (max q₂ n₁), fun D _ _ hq X hX => ?_⟩
  have hS : (Sq (Fintype.card D)).OK := (hn₁ (Fintype.card D + 1) (by omega)).1
  rw [selProg_eq sel hS X, hq₂ D (by omega) hS _ _ (hsel D (by omega) hS X hX).1 X hX]
  exact (hsel D (by omega) hS X hX).2

/-- **Proposition 7.6 for the programs of a selector**: the coherent selection of any
finite family of the programs `selProg sel D (tgt x)`, forward and actual adjoint, with
worst-record non-Clifford count and total width `O(d √m)`. No property of the selected samples
is involved; the selected word choices are admissible (`Root.selFamily_of_counts`). -/
def SelFamily (sel : Selector) : Prop :=
  ∃ (q₀ : ℕ) (C₀ : ℝ), ∀ (D : Type) [Fintype D] [DecidableEq D], q₀ ≤ Fintype.card D →
    ∀ (L : ℕ) (tgt : Bits (Fin L) → Matrix (Bits D) (Bits D) ℂ), (∀ x, ‖tgt x‖ ≤ 1) →
    ∃ (t : ℕ) (cf ca : Circ ((Fin L ⊕ (D ⊕ Fin (concWork (Fintype.card D)))) ⊕ Fin t)),
      Implements cf (cleanEmb (Fin L ⊕ (D ⊕ Fin (concWork (Fintype.card D)))) (Fin t))
        (selectOp fun x => selProg sel D (tgt x)) ∧
      Implements ca (cleanEmb (Fin L ⊕ (D ⊕ Fin (concWork (Fintype.card D)))) (Fin t))
        (selectOp fun x => selProg sel D (tgt x))ᴴ ∧
      (cf.tcount : ℝ) ≤ C₀ * (2 ^ Fintype.card D * Real.sqrt (2 ^ L)) ∧
      (ca.tcount : ℝ) ≤ C₀ * (2 ^ Fintype.card D * Real.sqrt (2 ^ L)) ∧
      (Fintype.card ((Fin L ⊕ (D ⊕ Fin (concWork (Fintype.card D)))) ⊕ Fin t) : ℝ) ≤
        C₀ * (2 ^ Fintype.card D * Real.sqrt (2 ^ L))

/-- **The interface of Proposition 3.1 from a selector**: if the selected samples pass the root
test, their programs satisfy everything Section 9 uses. -/
noncomputable def selCompiler (sel : Selector) {q₁ : ℕ} (hsel : sel.Passes q₁)
    (h : SelFamily sel) : FixedAccuracyCompiler where
  k := kStart
  one_le_k := one_le_kStart
  q₀ := max (selProg_close sel hsel).choose h.choose
  C₀ := max concWork_le.choose h.choose_spec.choose
  work := concWork
  work_le q := (concWork_le.choose_spec.2 q).trans
    (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))
  prog := selProg sel
  prog_unitary := selProg_unitary sel
  prog_close D _ _ hq X hX :=
    (selProg_close sel hsel).choose_spec D ((le_max_left _ _).trans hq) X hX
  family D _ _ hq L tgt htgt := by
    obtain ⟨t, cf, ca, h1, h2, h3, h4, h5⟩ :=
      h.choose_spec.choose_spec D ((le_max_right _ _).trans hq) L tgt htgt
    have hpos : 0 ≤ (2 : ℝ) ^ Fintype.card D * Real.sqrt (2 ^ L) := by positivity
    have hC := mul_le_mul_of_nonneg_right
      (le_max_right concWork_le.choose h.choose_spec.choose) hpos
    exact ⟨t, cf, ca, h1, h2, h3.trans hC, h4.trans hC, h5.trans hC⟩

/-- The programs of the selector's interface are the programs of the selected samples. -/
lemma selCompiler_prog (sel : Selector) {q₁ : ℕ} (hsel : sel.Passes q₁) (h : SelFamily sel) :
    (selCompiler sel hsel h).prog = selProg sel := rfl

/-- **The endpoint for an arbitrary selector passing the root test.** -/
theorem graded_uniform_of_selFamily (sel : Selector) {q₁ : ℕ} (hsel : sel.Passes q₁)
    (h : SelFamily sel) : GradedUniformStatement :=
  graded_uniform_of_compiler (selCompiler sel hsel h)

end Prog

end Graded
