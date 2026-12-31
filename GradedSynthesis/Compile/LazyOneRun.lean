import GradedSynthesis.Compile.LazyRun
import GradedSynthesis.Compile.StageBound

/-!
# Theorem 2.2 for one run with lazy root attempts

**`one_run_lazy`**: the run of the compiler in which every root attempt is the reader of the
program sampler with its basis words drawn at the first query of each key
(`Sec4/LazyRoot.lean`) and stored in a cache shared by the pilots and descendants of the attempt;
every attempt starts from the empty cache. **No table of words and no set of keys is an input**
(compare `one_run`, which takes a finite set `K` of keys and draws a table on all of `K`).

For every `ε₀ ∈ (0, 1/2]`, every `N ≥ 2`, every dyadic `M` of exponent `eM` and width `wM`
within `ρ₀` of a unitary, all clip thresholds `τ`, word tests `wt`, every gap root test and every
cap `m` on the attempts per stage:

1. the run fails to return with probability at most `(P + 1) 2^{−m}`;
2. its expected cost — the bit cost of the trials, proposals and leaves (`bitProfile`) of every
   attempt, plus the trie cost `qCost` of **every query actually made** (one per trial, cache hits
   included) — is at most `(P + 1) · 8n (n + 1) 4^n (BitsMax + qCost)`, which is polynomial in
   `N, eM, wM` (`lazy_cost_poly`);
3. on every outcome of positive weight (`LzOut`; stated as: the run vanishes on every
   continuation that vanishes on the outcomes satisfying `LzOut`): the target of every
   accepted stage is a contraction whose root target has exponent `runE` and width at most `runW`
   (a stage that uses up its attempts leaves no record); and if the run
   returned, there is a circuit that
   implements `Vrun`, for the accepted samples `ωL` and the words `θL` of the accepted attempts'
   final caches, exactly, has worst-record non-Clifford count and width at most `CrunT ε₀ · N`,
   a description of size at most `CrunD ε₀ · N⁴`, and is `ε₀`-close to the ideal clean output of
   every unitary within `ρ₀` of `M`. For routing graphs that pass the checker,
   `lazy_public_circuit` gives such a circuit explicitly, with its own constants.

The cost of a query is `2 (keyLen + 1)`: a key `(k, A')` is written with `n + 1` bits for the
height and `4 (WB + 1)` bits for each of the at most `Z²` entries of the candidate (`WB` bounds the
operand sizes of the trials, `Exact/Cost.lean`), and a lookup and an insertion in the trie cost one
step per bit. That every key an attempt asks has an exact code of this length, injective on the
asked keys, is `lz_keys_keyLen` (`Compile/LazyKeys.lean`). The expected cost of drawing the words
of a new key is charged per trial in `bitProfile` (two proposals and their tests), as in
`one_run`.

Section, lemma and equation numbers in this module refer to the paper; the construction with a
cubic amplification step is described in docs/CUBIC_CONSTRUCTION.md.
-/

open Matrix Finset Filter
open scoped Matrix.Norms.L2Operator

namespace Graded.Compile

open Prog Root Count Sec4 Sec4.Sched Sec5 Exact Exec Exec.RT Layout

/-! ### The cost of a lazy attempt -/

/-- **The bit length of a key** at the public sizes. -/
noncomputable def keyLen (S : Sched) (c : ℝ) (eR wR : ℕ) : ℕ :=
  S.n + 1 + 4 * (WB S c eR wR + 1) * Zn S ^ 2

/-- **The cost of a query**: a lookup and an insertion in the trie, one step per bit. -/
noncomputable def qCost (S : Sched) (c : ℝ) (eR wR : ℕ) : ℝ := 2 * ((keyLen S c eR wR : ℝ) + 1)

lemma qCost_nonneg (S : Sched) (c : ℝ) (eR wR : ℕ) : 0 ≤ qCost S c eR wR := by
  unfold qCost; positivity

/-- **The cost of a lazy attempt** with sample `ω` and `q` queries. -/
noncomputable def lzCost (S : Sched) (c : ℝ) (eR wR : ℕ) (ω : Samp S.shape S.L) (q : ℕ) : ℝ :=
  cost (fun h => (bitProfile S c eR wR h : ℝ)) S.L ω + qCost S c eR wR * q

lemma sum_cwTr_le {S : Sched} (hS : S.OK) :
    ∑ h ∈ range (S.L + 1), (mult S.shape S.L h : ℝ) ^ 2 * cwTr h ≤ ((S.n : ℝ) + 1) * 4 ^ S.n := by
  have hL := S.L_le_n hS
  have key : ∀ h ∈ range (S.L + 1), (mult S.shape S.L h : ℝ) ^ 2 * cwTr h ≤ 4 ^ S.n := by
    intro h _
    have h1 : (mult S.shape S.L h : ℝ) ≤ 2 ^ S.n := by exact_mod_cast mult_le_two_pow hS
    have h3 : (mult S.shape S.L h : ℝ) ^ 2 ≤ 4 ^ S.n := by
      calc (mult S.shape S.L h : ℝ) ^ 2 ≤ (2 ^ S.n) ^ 2 := by gcongr
        _ = 4 ^ S.n := by rw [← pow_mul, mul_comm, pow_mul]; norm_num
    have h4 : cwTr h ≤ 1 := by unfold cwTr; split_ifs <;> norm_num
    have h5 : 0 ≤ cwTr h := by unfold cwTr; split_ifs <;> norm_num
    calc (mult S.shape S.L h : ℝ) ^ 2 * cwTr h ≤ (mult S.shape S.L h : ℝ) ^ 2 * 1 := by gcongr
      _ ≤ 4 ^ S.n := by rw [mul_one]; exact h3
  refine (sum_le_sum key).trans ?_
  rw [sum_const, card_range, nsmul_eq_mul]
  have : ((S.L + 1 : ℕ) : ℝ) ≤ (S.n : ℝ) + 1 := by push_cast; exact_mod_cast (by omega)
  exact mul_le_mul_of_nonneg_right this (by positivity)

/-! ### The lazy run -/

local notation "𝕊" N:max => Sq (Fintype.card (Fin (qRun N)))

section LazyOneRun

variable (ε₀ : ℝ) {N : ℕ} (M : Matrix (Fin N) (Fin N) ℂ) (τ : ℕ → ℝ)
  (wt : (𝕊 N).WordTests cC) (accM : Mat (𝕊 N).shape (𝕊 N).L → Prop) [DecidablePred accM]
  (m eM wM : ℕ)

/-- **The lazy run of the compiler**: `P + 1` stages of at most `m` lazy root attempts each, from
the dyadic first target. The continuation gets the accepted records, whether the run returned,
and its total cost. -/
noncomputable def runLz (G : List (LRec (𝕊 N)) → Bool → ℝ → ℝ) : ℝ :=
  runL (𝕊 N) wt (σC (hSrun N) τ) accM
    (lzCost (𝕊 N) cC (runE ε₀ (N := N) eM) (runW ε₀ (N := N) eM wM))
    m (PofG kStart ε₀ + 1) (runY0 ε₀ M) G

end LazyOneRun

/-! ### The records of an outcome -/

section Records

variable {S : Sched}

/-- A default record. -/
noncomputable def dRec (S : Sched) : LRec S :=
  ⟨0, Classical.choice (FinLaw.nonempty (Sec5.law (S.data S.σ0 0) S.L 0)), 0, fun _ => none⟩

/-- The record of stage `j` (a default beyond the outcome). -/
noncomputable def recAt (l : List (LRec S)) (j : ℕ) : LRec S := l.getD j (dRec S)

/-- **The words of stage `j`**: the final cache of its accepted attempt, completed by the
canonical words. -/
noncomputable def θL (σf : S.SigmaF) (l : List (LRec S)) (j : ℕ) : S.WC :=
  S.wcOf σf (recAt l j).cache

/-- **The sample of stage `j`.** -/
noncomputable def ωL (l : List (LRec S)) (j : ℕ) : Samp S.shape S.L := (recAt l j).ω

/-- **The targets of an outcome**: the first target, then the residuals of the records. -/
noncomputable def tgtAt (c : ℝ) (Y₀ : Mat S.shape S.L) (l : List (LRec S)) : ℕ → Mat S.shape S.L
  | 0 => Y₀
  | j + 1 => nxtL S c (tgtAt c Y₀ l j) (recAt l j).B

lemma recAt_cons_zero (R : LRec S) (l : List (LRec S)) : recAt (R :: l) 0 = R := rfl

lemma recAt_cons_succ (R : LRec S) (l : List (LRec S)) (j : ℕ) :
    recAt (R :: l) (j + 1) = recAt l j := rfl

lemma tgtAt_cons (c : ℝ) (Y₀ : Mat S.shape S.L) (R : LRec S) (l : List (LRec S)) :
    ∀ j, tgtAt c Y₀ (R :: l) (j + 1) = tgtAt c (nxtL S c Y₀ R.B) l j
  | 0 => rfl
  | j + 1 => by
    show nxtL S c (tgtAt c Y₀ (R :: l) (j + 1)) (recAt (R :: l) (j + 1)).B = _
    rw [tgtAt_cons c Y₀ R l j, recAt_cons_succ]
    rfl

variable {c : ℝ} {accM : Mat S.shape S.L → Prop} (Good : Mat S.shape S.L → LRec S → Prop)

/-- **The records of a good chain, by stage.** -/
theorem goodL_at : ∀ (l : List (LRec S)) (Y₀ : Mat S.shape S.L),
    GoodL (c := c) (accM := accM) Good Y₀ l → ∀ j < l.length,
      ‖tgtAt c Y₀ l j‖ ≤ 1 ∧ GoodR (c := c) (accM := accM) Good (tgtAt c Y₀ l j) (recAt l j)
  | [], _, _, j, hj => absurd hj (by simp)
  | R :: l, Y₀, h, 0, _ => ⟨h.1, h.2.1⟩
  | R :: l, Y₀, h, j + 1, hj => by
    rw [tgtAt_cons, recAt_cons_succ]
    exact goodL_at l _ h.2.2 j (by simpa using hj)

end Records

lemma tabWC_empty {S : Sched} {c : ℝ} (wt : S.WordTests c) (σf : S.SigmaF) (T : S.Tab ∅) :
    S.tabWC wt σf ∅ T = S.wc0 σf := by
  classical
  funext k A'
  unfold Sched.tabWC
  rw [dif_neg (Finset.notMem_empty _)]

lemma wcOf_none {S : Sched} (σf : S.SigmaF) : S.wcOf σf (fun _ => none) = S.wc0 σf := by
  classical
  funext k A'
  rfl

/-! ### The circuit of a returned lazy run -/

/-- The property of the accepted records of the lazy run: the block returned is the actual block
of the sample for the words of the final cache, and these words satisfy the hypotheses of the
program sampler (`Hyp`). -/
def GoodLz (S : Sched) (σf : S.SigmaF) (Y : Mat S.shape S.L) (R : LRec S) : Prop :=
  R.B = blk (S.dataW σf (S.wcOf σf R.cache) cC) S.L (((cC : ℝ) : ℂ) • Y) R.ω ∧
    S.WordsOK σf (S.wcOf σf R.cache) cC ∧ Hyp (S.dataW σf (S.wcOf σf R.cache) cC) (S.par cC)

set_option maxHeartbeats 1000000 in
/-- **The identification of a good chain with the circuit's programs**: for every stage
`j` of a good chain of records from `Xt X₀`, the target of the circuit's program `j` (with the
words and samples of the records) is the target of the chain, and its clean block passes
`‖B_j − c X_j‖ ≤ c/4`. -/
theorem lazy_identify {q : ℕ} (hS : (Sq (Fintype.card (Fin q))).OK)
    (hqb : QbE ≤ Fintype.card (Fin q)) (τ : ℕ → ℝ)
    (accM : Mat (Sq (Fintype.card (Fin q))).shape (Sq (Fintype.card (Fin q))).L → Prop)
    (hsound : ∀ Y : Mat (Sq (Fintype.card (Fin q))).shape (Sq (Fintype.card (Fin q))).L,
      accM Y → ‖Y‖ ≤ cC / 4)
    (X₀ : Op (Fin q)) (l : List (LRec (Sq (Fintype.card (Fin q)))))
    (hl : GoodL (c := cC) (accM := accM) (GoodLz _ (σC hS τ)) (Xt hS X₀) l) :
    ∀ j < l.length,
      Xt hS (runX hS τ (θL (σC hS τ) l) (ωL l) X₀ j) = tgtAt cC (Xt hS X₀) l j ∧
      ‖cblk (runProg hS τ (θL (σC hS τ) l) (ωL l) X₀ j) -
        ((cC : ℝ) : ℂ) • runX hS τ (θL (σC hS τ) l) (ωL l) X₀ j‖ ≤ cC / 4 := by
  have hc : 0 < cC := cAmp_pos kStart
  have hBE := sampProg_block_eq.choose_spec (Fin q) hqb hS τ
  have hat := goodL_at (c := cC) (accM := accM) (GoodLz _ (σC hS τ)) l (Xt hS X₀) hl
  -- the clean block of the stage program is the record's block
  have hblk : ∀ j < l.length,
      Xt hS (runX hS τ (θL (σC hS τ) l) (ωL l) X₀ j) = tgtAt cC (Xt hS X₀) l j →
      Xt hS (cblk (runProg hS τ (θL (σC hS τ) l) (ωL l) X₀ j)) = (recAt l j).B := by
    intro j hj hX
    obtain ⟨hY1, hRY, -, hB, hθ, -⟩ := hat j hj
    have hX1 : ‖runX hS τ (θL (σC hS τ) l) (ωL l) X₀ j‖ ≤ 1 := by
      rw [← norm_Xt hS, hX]; exact hY1
    have e := hBE (θL (σC hS τ) l j) hθ _ hX1 (ωL l j)
    unfold runProg cblk
    rw [show ιQ = cleanEmb (Fin q) (Fin (concWork (Fintype.card (Fin q)))) from rfl, e, hX, hB]
    rfl
  -- induction on the stage
  have key : ∀ j < l.length,
      Xt hS (runX hS τ (θL (σC hS τ) l) (ωL l) X₀ j) = tgtAt cC (Xt hS X₀) l j := by
    intro j
    induction j with
    | zero => intro _; rfl
    | succ j ih =>
      intro hj
      have hX := ih (by omega)
      have hB := hblk j (by omega) hX
      show Xt hS ((2 : ℂ) • (runX hS τ (θL (σC hS τ) l) (ωL l) X₀ j - ((cC⁻¹ : ℝ) : ℂ) •
          cblk (runProg hS τ (θL (σC hS τ) l) (ωL l) X₀ j))) =
        nxtL _ cC (tgtAt cC (Xt hS X₀) l j) (recAt l j).B
      rw [Xt_smul, Xt_sub, Xt_smul, hX, hB]
      unfold nxtL
      rw [smul_sub, smul_sub, smul_smul, smul_smul]
      have hc' : ((cC : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hc.ne'
      congr 1
      · congr 1
        push_cast
        field_simp
      · congr 1
        push_cast
        field_simp
  intro j hj
  refine ⟨key j hj, ?_⟩
  obtain ⟨-, hRY, hacc, -⟩ := hat j hj
  rw [← norm_Xt hS, Xt_sub, Xt_smul, hblk j hj (key j hj), key j hj]
  exact hsound _ hacc

/-! ### The theorem -/

section Theorem

variable (ε₀ : ℝ) {N : ℕ} (M : Matrix (Fin N) (Fin N) ℂ) (τ : ℕ → ℝ) (eM wM : ℕ)

/-- **The outcome property of the lazy run**: the target of every accepted stage is a contraction
with the public root sizes; a returned run has admissible words (`θL`) whose stage programs are within
`c/4` of their targets (the hypotheses of `compile_run`, `compile_runG`), and gives the certified circuit. -/
def LzOut (l : List (LRec (𝕊 N))) (ok : Bool) : Prop :=
  (∀ j < l.length, ‖tgtAt cC (runY0 ε₀ M) l j‖ ≤ 1 ∧
    MatRE (runE ε₀ (N := N) eM) (runW ε₀ (N := N) eM wM)
      (((cC : ℝ) : ℂ) • tgtAt cC (runY0 ε₀ M) l j)) ∧
  (ok = true →
    (∀ j, (𝕊 N).WordsOK (σC (hSrun N) τ) (θL (σC (hSrun N) τ) l j) cC) ∧
    (∀ j ≤ PofG kStart ε₀,
      ‖cblk (runProg (hSrun N) τ (θL (σC (hSrun N) τ) l) (ωL l) (X0 ε₀ (qRun N) M) j) -
        ((cC : ℝ) : ℂ) • runX (hSrun N) τ (θL (σC (hSrun N) τ) l) (ωL l) (X0 ε₀ (qRun N) M) j‖ ≤
          cC / 4) ∧
    ∃ (t : ℕ) (circ : Circ ((Fin (qRun N) ⊕ Anc (PofG kStart ε₀)
        (concWork (Fintype.card (Fin (qRun N))))) ⊕
        Tmp (PofG kStart ε₀) (LofG kStart ε₀) t (concWork (Fintype.card (Fin (qRun N)))))),
      Implements circ (cleanEmb _ _) (Vrun (hSrun N) τ (θL (σC (hSrun N) τ) l) (ωL l)
        (X0 ε₀ (qRun N) M) ε₀) ∧
      (circ.tcount : ℝ) ≤ CrunT ε₀ * N ∧
      (Fintype.card ((Fin (qRun N) ⊕ Anc (PofG kStart ε₀)
        (concWork (Fintype.card (Fin (qRun N))))) ⊕
        Tmp (PofG kStart ε₀) (LofG kStart ε₀) t (concWork (Fintype.card (Fin (qRun N))))) : ℝ) ≤
        CrunT ε₀ * N ∧
      Nonempty (Describes circ (CrunD ε₀ * N ^ 4)) ∧
      ∀ U ∈ Matrix.unitaryGroup (Fin N) ℂ, ‖M - U‖ ≤ rhoD ε₀ →
        DiamondLE (Vrun (hSrun N) τ (θL (σC (hSrun N) τ) l) (ωL l) (X0 ε₀ (qRun N) M) ε₀ *
            dataEmb N (qRun N) (Anc (PofG kStart ε₀) (concWork (Fintype.card (Fin (qRun N))))))
          (dataEmb N (qRun N) (Anc (PofG kStart ε₀) (concWork (Fintype.card (Fin (qRun N))))) *
            U) ε₀)

end Theorem

open Classical in
set_option maxHeartbeats 4000000 in
/-- **Theorem 2.2 for one run with lazy root attempts**. See the module
documentation: failure at most `(P + 1) 2^{−m}`, expected cost (bits and queries) at most
`(P + 1) · 8n (n + 1) 4^n (BitsMax + qCost)`, and on every outcome the sizes of the targets of the
accepted stages and, for a returned run, the certified circuit with the words of the final caches. No table of
words and no set of keys is an input. -/
theorem one_run_lazy {ε₀ : ℝ} (hε0 : 0 < ε₀) (hε : ε₀ ≤ 1 / 2) {N : ℕ} (hN : 2 ≤ N)
    {eM wM : ℕ} (M : Matrix (Fin N) (Fin N) ℂ) (hMd : MatRE eM wM M)
    (hM : ∃ U₀ ∈ Matrix.unitaryGroup (Fin N) ℂ, ‖M - U₀‖ ≤ rhoD ε₀) (τ : ℕ → ℝ)
    (wt : (𝕊 N).WordTests cC) (accM : Mat (𝕊 N).shape (𝕊 N).L → Prop) [DecidablePred accM]
    (hT : GapTest (7 * cC / 40) (cC / 4) accM) (m : ℕ) :
    runLz ε₀ M τ wt accM m eM wM (fun _ ok _ => if ok then 0 else 1) ≤
      (PofG kStart ε₀ + 1 : ℕ) * (1 / 2) ^ m ∧
    runLz ε₀ M τ wt accM m eM wM (fun _ _ t => t) ≤
      (PofG kStart ε₀ + 1 : ℕ) * (8 * (Fintype.card (Fin (qRun N)) + 1 : ℕ) *
        (((Fintype.card (Fin (qRun N)) + 1 : ℕ) : ℝ) + 1) * 4 ^ (Fintype.card (Fin (qRun N)) + 1) *
        (BitsMax (𝕊 N) cC (runE ε₀ (N := N) eM) (runW ε₀ (N := N) eM wM) +
          qCost (𝕊 N) cC (runE ε₀ (N := N) eM) (runW ε₀ (N := N) eM wM))) ∧
    ∀ G : List (LRec (𝕊 N)) → Bool → ℝ → ℝ, (∀ l ok t, LzOut ε₀ M τ eM wM l ok → G l ok t = 0) →
      runLz ε₀ M τ wt accM m eM wM G = 0 := by
  have hqr := Qrun_le N
  have hqb : QbE ≤ Fintype.card (Fin (qRun N)) := by unfold Qrun at hqr; omega
  have hlz : Qlz ≤ Fintype.card (Fin (qRun N)) + 1 := by unfold Qrun at hqr; omega
  have hc : 0 < cC := cAmp_pos kStart
  have hc1 : cC ≤ 1 := (cAmp_small kStart_ge).trans (by norm_num)
  have hS := hSrun N
  obtain ⟨U₀, hU₀, hMU₀⟩ := hM
  have hNk := (Params.clog_facts hN).1
  have hNq : N ≤ 2 ^ qRun N := hNk.trans (Nat.pow_le_pow_right (by norm_num) (le_max_left _ _))
  -- the first target
  have hY₀ : ‖runY0 ε₀ M‖ ≤ 1 := by
    unfold runY0
    rw [norm_Xt]
    exact (X0_facts (q := qRun N) hε0 hε hNq (M := M)).1 U₀ hU₀ hMU₀
  have hA₀ : MatRE (runE ε₀ (N := N) eM) (runW0 ε₀ (N := N) eM wM)
      (((cC : ℝ) : ℂ) • runY0 ε₀ M) := by
    unfold runY0
    rw [← Xt_smul]
    have h1 := MatRE_Xt (hSrun N) (X0_exact ε₀ (q := qRun N) hMd)
    have h2 := h1.lift_le (le_max_left (sExp ε₀ + eM) (Eb (𝕊 N) cC (𝕊 N).L))
    exact h2.mono (le_max_left _ _)
  have hqt : Qtab ≤ Fintype.card (Fin (qRun N)) := by unfold Qrun at hqr; omega
  have h0 : (𝕊 N).WordsOK (σC (hSrun N) τ) ((𝕊 N).wc0 (σC (hSrun N) τ)) cC := by
    have := wordsOK_tab_Sq.choose_spec _ hqt (σC (hSrun N) τ) wt ∅
      (fun v => absurd v.2 (Finset.notMem_empty _))
    rwa [tabWC_empty] at this
  -- the lazy root analysis at every contraction
  have hL := (root_words_lazy eStart_ge kStart_ge kStart_spec).choose_spec
    (Fintype.card (Fin (qRun N)) + 1) hlz (σC (hSrun N) τ) wt
  have hsound : ∀ Y B : Mat (𝕊 N).shape (𝕊 N).L, accM (B - ((cC : ℝ) : ℂ) • Y) →
      ‖B - ((cC : ℝ) : ℂ) • Y‖ ≤ cC / 4 := fun Y B h => hT.sound _ h
  have hn2 : (2 : ℝ) ≤ ((Fintype.card (Fin (qRun N)) + 1 : ℕ) : ℝ) := by
    have := hS.n_ge; exact_mod_cast this
  have hexp : Real.exp (-(((Fintype.card (Fin (qRun N)) + 1 : ℕ) : ℝ)) ^ 2) ≤ 1 / 2 := by
    have h1 : Real.exp (-(((Fintype.card (Fin (qRun N)) + 1 : ℕ) : ℝ)) ^ 2) ≤ Real.exp (-1) :=
      Real.exp_le_exp.2 (by nlinarith)
    have h2 : Real.exp (-1) ≤ 1 / 2 := by
      have := Real.exp_one_gt_d9
      rw [Real.exp_neg, inv_le_comm₀ (Real.exp_pos 1) (by norm_num)]
      linarith
    exact h1.trans h2
  have hrej : ∀ Y : Mat (𝕊 N).shape (𝕊 N).L, ‖Y‖ ≤ 1 →
      (𝕊 N).lzE wt (σC (hSrun N) τ) (((cC : ℝ) : ℂ) • Y)
        (fun x _ _ => if accM (x.2 - ((cC : ℝ) : ℂ) • Y) then 0 else 1) ≤ 1 / 2 :=
    fun Y hY => (hL Y hY accM hT).1.trans hexp
  -- the expected cost of an attempt
  set nn : ℕ := Fintype.card (Fin (qRun N)) + 1 with hnn
  have hSn : (𝕊 N).n = nn := rfl
  set A : ℝ := 4 * nn * (((nn : ℝ) + 1) * 4 ^ nn *
    (BitsMax (𝕊 N) cC (runE ε₀ (N := N) eM) (runW ε₀ (N := N) eM wM) +
      qCost (𝕊 N) cC (runE ε₀ (N := N) eM) (runW ε₀ (N := N) eM wM))) with hAdef
  have hA0 : 0 ≤ A := by
    have h1 := qCost_nonneg (𝕊 N) cC (runE ε₀ (N := N) eM) (runW ε₀ (N := N) eM wM)
    have h2 : (0 : ℝ) ≤ (BitsMax (𝕊 N) cC (runE ε₀ (N := N) eM) (runW ε₀ (N := N) eM wM) : ℝ) :=
      Nat.cast_nonneg _
    have h3 : (0 : ℝ) ≤ 4 * nn := by positivity
    have h4 : (0 : ℝ) ≤ ((nn : ℝ) + 1) * 4 ^ nn := by positivity
    rw [hAdef]
    exact mul_nonneg h3 (mul_nonneg h4 (by linarith))
  have hcost : ∀ Y : Mat (𝕊 N).shape (𝕊 N).L, ‖Y‖ ≤ 1 →
      (𝕊 N).lzE wt (σC (hSrun N) τ) (((cC : ℝ) : ℂ) • Y)
        (fun x _ q => lzCost (𝕊 N) cC (runE ε₀ (N := N) eM) (runW ε₀ (N := N) eM wM) x.1 q) ≤ A := by
    intro Y hY
    obtain ⟨-, hwork, hq, -⟩ := hL Y hY accM hT
    unfold lzCost
    rw [lzE_add, lzE_const_mul]
    have h1 := hwork (fun h => (bitProfile (𝕊 N) cC (runE ε₀ (N := N) eM)
      (runW ε₀ (N := N) eM wM) h : ℝ)) (fun h => Nat.cast_nonneg _)
    have h2 := sum_bitProfile_le hS cC (runE ε₀ (N := N) eM) (runW ε₀ (N := N) eM wM)
    have h3 := sum_cwTr_le hS
    rw [hSn] at h2 h3
    have hqc := qCost_nonneg (𝕊 N) cC (runE ε₀ (N := N) eM) (runW ε₀ (N := N) eM wM)
    have hn0 : (0 : ℝ) ≤ 4 * nn := by positivity
    have e1 : (𝕊 N).lzE wt (σC (hSrun N) τ) (((cC : ℝ) : ℂ) • Y)
        (fun x _ _ => cost (fun h => (bitProfile (𝕊 N) cC (runE ε₀ (N := N) eM)
          (runW ε₀ (N := N) eM wM) h : ℝ)) (𝕊 N).L x.1) ≤
        4 * nn * (((nn : ℝ) + 1) * 4 ^ nn *
          BitsMax (𝕊 N) cC (runE ε₀ (N := N) eM) (runW ε₀ (N := N) eM wM)) :=
      h1.trans (mul_le_mul_of_nonneg_left h2 hn0)
    have e2 : (𝕊 N).lzE wt (σC (hSrun N) τ) (((cC : ℝ) : ℂ) • Y) (fun _ _ q => (q : ℝ)) ≤
        4 * nn * (((nn : ℝ) + 1) * 4 ^ nn) :=
      hq.trans (mul_le_mul_of_nonneg_left h3 hn0)
    have e3 := mul_le_mul_of_nonneg_left e2 hqc
    rw [hAdef]
    nlinarith
  refine ⟨?_, ?_, ?_⟩
  · -- failure
    have := runL_fail hc hsound hrej (cst := lzCost (𝕊 N) cC (runE ε₀ (N := N) eM)
      (runW ε₀ (N := N) eM wM)) m (PofG kStart ε₀ + 1) hY₀
    exact this
  · -- cost
    have := runL_cost hc hsound hrej hcost hA0 m (PofG kStart ε₀ + 1) hY₀
    refine this.trans (le_of_eq ?_)
    rw [hAdef]
    push_cast
    ring
  · -- the outcomes
    -- the sizes along a good chain
    let Sz : ℕ → Mat (𝕊 N).shape (𝕊 N).L → Prop := fun v Y =>
      ‖Y‖ ≤ 1 ∧ Wb (𝕊 N) cC (𝕊 N).L + (runE ε₀ (N := N) eM - Eb (𝕊 N) cC (𝕊 N).L) ≤ v ∧
        MatRE (runE ε₀ (N := N) eM) v (((cC : ℝ) : ℂ) • Y)
    have hE : Eb (𝕊 N) cC (𝕊 N).L ≤ runE ε₀ (N := N) eM := le_max_right _ _
    have hstep : ∀ v (Y : Mat (𝕊 N).shape (𝕊 N).L) (R : LRec (𝕊 N)), Sz v Y →
        GoodR (c := cC) (accM := accM) (GoodLz _ (σC (hSrun N) τ)) Y R →
        Sz (v + 2) (nxtL _ cC Y R.B) := by
      intro v Y R hY hR
      obtain ⟨hY1, hv, hYs⟩ := hY
      obtain ⟨-, hacc, hB, hθ, hH⟩ := hR
      have hBs : MatRE (Eb (𝕊 N) cC (𝕊 N).L) (Wb (𝕊 N) cC (𝕊 N).L) R.B := by
        rw [hB]
        exact (blocks_exact hS hc hc1 hθ).1 _ le_rfl _ (hH.root_adm Y hY1) _
      refine ⟨norm_nxtL_le hc hsound hacc, by omega, ?_⟩
      have hBl := hBs.lift_le hE
      have hd := (hYs.sub hBl).smul_dyadic 1 0
      unfold nxtL
      rw [smul_two_div hc.ne']
      have hmax : max v (Wb (𝕊 N) cC (𝕊 N).L + (runE ε₀ (N := N) eM - Eb (𝕊 N) cC (𝕊 N).L)) +
          1 + 1 = v + 2 := by omega
      rw [← hmax]
      simpa using hd
    have hsizes : ∀ (l : List (LRec (𝕊 N))) (Y₀ : Mat (𝕊 N).shape (𝕊 N).L) (v : ℕ), Sz v Y₀ →
        GoodL (c := cC) (accM := accM) (GoodLz _ (σC (hSrun N) τ)) Y₀ l →
        ∀ j < l.length, Sz (v + 2 * j) (tgtAt cC Y₀ l j) := by
      intro l
      induction l with
      | nil => intro Y₀ v _ _ j hj; simp at hj
      | cons R l ih =>
        intro Y₀ v hY₀' hl j hj
        cases j with
        | zero => show Sz (v + 2 * 0) Y₀; simpa using hY₀'
        | succ j =>
          rw [tgtAt_cons]
          have h1 := hstep v Y₀ R hY₀' hl.2.1
          have h2 := ih _ (v + 2) h1 hl.2.2 j (by simpa using hj)
          have e : v + 2 + 2 * j = v + 2 * (j + 1) := by ring
          rw [e] at h2
          exact h2
    have hw : Wb (𝕊 N) cC (𝕊 N).L + (runE ε₀ (N := N) eM - Eb (𝕊 N) cC (𝕊 N).L) ≤
        runW0 ε₀ (N := N) eM wM := le_max_right _ _
    have hSz0 : Sz (runW0 ε₀ (N := N) eM wM) (runY0 ε₀ M) := ⟨hY₀, hw, hA₀⟩
    -- the support facts at every contraction
    have hsupp : ∀ Y : Mat (𝕊 N).shape (𝕊 N).L, ‖Y‖ ≤ 1 →
        LAll ((𝕊 N).wordLaw wt (σC (hSrun N) τ))
          (((𝕊 N).wdata (σC (hSrun N) τ) cC).lawR (𝕊 N).L (((cC : ℝ) : ℂ) • Y)) (fun _ => none)
          (fun x c' => GoodLz _ (σC (hSrun N) τ) Y ⟨Y, x.1, x.2, c'⟩) :=
      fun Y hY => (hL Y hY accM hT).2.2.2
    intro G hG
    refine runL_supp hc hsound _ hsupp m (PofG kStart ε₀ + 1) hY₀
      fun l ok t hl hlen hok => hG l ok t ?_
    refine ⟨fun j hj => ?_, fun hok' => ?_⟩
    · obtain ⟨h1, -, h3⟩ := hsizes l _ _ hSz0 hl j hj
      refine ⟨h1, h3.mono ?_⟩
      show runW0 ε₀ (N := N) eM wM + 2 * j ≤ runW0 ε₀ (N := N) eM wM + 2 * (PofG kStart ε₀ + 1)
      omega
    · -- the circuit of a returned run
      have hlen := hok hok'
      have hθ : ∀ j, (𝕊 N).WordsOK (σC (hSrun N) τ) (θL (σC (hSrun N) τ) l j) cC := by
        intro j
        by_cases hj : j < l.length
        · exact (goodL_at (c := cC) (accM := accM) (GoodLz _ (σC (hSrun N) τ)) l _ hl j hj).2.2.2.2.1
        · have e : recAt l j = dRec (𝕊 N) := List.getD_eq_default _ _ (by omega)
          unfold θL
          rw [e, show (dRec (𝕊 N)).cache = fun _ => none from rfl, wcOf_none]
          exact h0
      have hid := lazy_identify (hSrun N) hqb τ accM hT.sound (X0 ε₀ (qRun N) M) l hl
      have hroot : ∀ j ≤ PofG kStart ε₀,
          ‖cblk (runProg (hSrun N) τ (θL (σC (hSrun N) τ) l) (ωL l) (X0 ε₀ (qRun N) M) j) -
            ((cC : ℝ) : ℂ) • runX (hSrun N) τ (θL (σC (hSrun N) τ) l) (ωL l)
              (X0 ε₀ (qRun N) M) j‖ ≤ cC / 4 := fun j hj => (hid j (by omega)).2
      obtain ⟨t, circ, -, hcirc⟩ := compile_run hε0 hε hN M ⟨U₀, hU₀, hMU₀⟩ τ
        (θL (σC (hSrun N) τ) l) hθ (ωL l) hroot
      exact ⟨hθ, hroot, t, circ, hcirc⟩

end Graded.Compile

/-! ### The cost bound is polynomial -/

namespace Graded.Compile

open Prog Root Count Sec4 Sec4.Sched Sec5 Exact Exec Exec.RT Layout

local notation "𝕊" N:max => Sq (Fintype.card (Fin (qRun N)))

/-- **The expected-cost bound of the lazy run** (`one_run_lazy`). -/
noncomputable def lazyB (ε₀ : ℝ) (N eM wM : ℕ) : ℝ :=
  (PofG kStart ε₀ + 1 : ℕ) * (8 * (Fintype.card (Fin (qRun N)) + 1 : ℕ) *
    (((Fintype.card (Fin (qRun N)) + 1 : ℕ) : ℝ) + 1) * 4 ^ (Fintype.card (Fin (qRun N)) + 1) *
    (BitsMax (𝕊 N) cC (runE ε₀ (N := N) eM) (runW ε₀ (N := N) eM wM) +
      qCost (𝕊 N) cC (runE ε₀ (N := N) eM) (runW ε₀ (N := N) eM wM)))

/-- `lazyB` as a natural number. -/
noncomputable def lazyBN (ε₀ : ℝ) (N eM wM : ℕ) : ℕ :=
  (PofG kStart ε₀ + 1) * (8 * (Fintype.card (Fin (qRun N)) + 1) *
    ((Fintype.card (Fin (qRun N)) + 1) + 1) * 4 ^ (Fintype.card (Fin (qRun N)) + 1) *
    (BitsMax (𝕊 N) cC (runE ε₀ (N := N) eM) (runW ε₀ (N := N) eM wM) +
      2 * (keyLen (𝕊 N) cC (runE ε₀ (N := N) eM) (runW ε₀ (N := N) eM wM) + 1)))

lemma lazyB_eq (ε₀ : ℝ) (N eM wM : ℕ) : lazyB ε₀ N eM wM = (lazyBN ε₀ N eM wM : ℝ) := by
  unfold lazyB lazyBN qCost
  push_cast
  ring

lemma pb_keyLen (ε₀ : ℝ) : PolyB inSz fun p => keyLen (𝕊 p.1) cC (runE ε₀ (N := p.1) p.2.1)
    (runW ε₀ (N := p.1) p.2.1 p.2.2) := by
  have := pb_n; have := pb_Z; have := pb_WB ε₀
  refine PolyB.mono (g := fun p => (𝕊 p.1).n + 1 + 4 * (WB (𝕊 p.1) cC (runE ε₀ (N := p.1) p.2.1)
    (runW ε₀ (N := p.1) p.2.1 p.2.2) + 1) * Zn (𝕊 p.1) ^ 2) (by polyb) fun p => ?_
  unfold keyLen; exact le_rfl

lemma pb_lazyBN (ε₀ : ℝ) : PolyB inSz fun p => lazyBN ε₀ p.1 p.2.1 p.2.2 := by
  have := pb_Z; have := pb_BitsMax ε₀; have := pb_keyLen ε₀
  refine PolyB.mono (g := fun p => (PofG kStart ε₀ + 1) * (8 * Zn (𝕊 p.1) *
    (Zn (𝕊 p.1) + 1) * Zn (𝕊 p.1) ^ 2 *
    (BitsMax (𝕊 p.1) cC (runE ε₀ (N := p.1) p.2.1) (runW ε₀ (N := p.1) p.2.1 p.2.2) +
      2 * (keyLen (𝕊 p.1) cC (runE ε₀ (N := p.1) p.2.1) (runW ε₀ (N := p.1) p.2.1 p.2.2) + 1))))
    (by polyb) fun p => ?_
  unfold lazyBN
  rw [four_pow_run]
  have hn : Fintype.card (Fin (qRun p.1)) + 1 ≤ Zn (𝕊 p.1) := n_le_Zn (𝕊 p.1)
  gcongr

/-- **The expected cost of the lazy run is polynomial in the declared input parameters**: for
every `ε₀` there are constants `C, k` with `lazyB ε₀ N eM wM ≤ C (1 + N + eM + wM)^k`. -/
theorem lazy_cost_poly (ε₀ : ℝ) : ∃ C k : ℕ, ∀ N eM wM : ℕ,
    lazyB ε₀ N eM wM ≤ C * (1 + (N : ℝ) + eM + wM) ^ k := by
  obtain ⟨C, k, h⟩ := (pb_lazyBN ε₀).real
  refine ⟨C, k, fun N eM wM => ?_⟩
  have := h (N, eM, wM)
  rw [lazyB_eq]
  refine this.trans (le_of_eq ?_)
  unfold inSz
  push_cast
  ring

open Classical in
/-- **The lazy stage theorem**: the run with lazy root attempts — no table of
words and no set of keys as input — fails to return with probability at most `(P + 1) 2^{−m}`,
has expected cost (bits and queries) at most `lazyB ε₀ N eM wM ≤ C_{ε₀} (1 + N + eM + wM)^k`, and on
every outcome satisfies `LzOut` (sizes; for a returned run the certified circuit). -/
theorem lazy_stages {ε₀ : ℝ} (hε0 : 0 < ε₀) (hε : ε₀ ≤ 1 / 2) {N : ℕ} (hN : 2 ≤ N)
    {eM wM : ℕ} (M : Matrix (Fin N) (Fin N) ℂ) (hMd : MatRE eM wM M)
    (hM : ∃ U₀ ∈ Matrix.unitaryGroup (Fin N) ℂ, ‖M - U₀‖ ≤ rhoD ε₀) (τ : ℕ → ℝ)
    (wt : (𝕊 N).WordTests cC) (accM : Mat (𝕊 N).shape (𝕊 N).L → Prop) [DecidablePred accM]
    (hT : GapTest (7 * cC / 40) (cC / 4) accM) (m : ℕ) :
    runLz ε₀ M τ wt accM m eM wM (fun _ ok _ => if ok then 0 else 1) ≤
      (PofG kStart ε₀ + 1 : ℕ) * (1 / 2) ^ m ∧
    runLz ε₀ M τ wt accM m eM wM (fun _ _ t => t) ≤ lazyB ε₀ N eM wM ∧
    (∃ C k : ℕ, ∀ N' eM' wM' : ℕ, lazyB ε₀ N' eM' wM' ≤ C * (1 + (N' : ℝ) + eM' + wM') ^ k) ∧
    runLz ε₀ M τ wt accM m eM wM (fun l ok _ => if LzOut ε₀ M τ eM wM l ok then 0 else 1) = 0 := by
  obtain ⟨h1, h2, h3⟩ := one_run_lazy hε0 hε hN M hMd hM τ wt accM hT m
  exact ⟨h1, h2, lazy_cost_poly ε₀, h3 _ fun l ok t h => by rw [if_pos h]⟩

/-! ### The Las Vegas restarts of lazy runs -/

/-- **Independent lazy runs**, at most `n`, stopped at the first one that returns, each with
`mRun ε₀ N` attempts per stage (so that a run fails with probability at most `1/2`). Every run,
every stage and every attempt start from the empty cache. -/
noncomputable def restartLz (ε₀ : ℝ) {N : ℕ} (M : Matrix (Fin N) (Fin N) ℂ) (τ : ℕ → ℝ)
    (wt : (𝕊 N).WordTests cC) (accM : Mat (𝕊 N).shape (𝕊 N).L → Prop) [DecidablePred accM]
    (eM wM n : ℕ) (G : List (LRec (𝕊 N)) → Bool → ℝ → ℝ) : ℝ :=
  restartL (runLz ε₀ M τ wt accM (mRun ε₀ N) eM wM) n G

open Classical in
/-- **The lazy stages as a Las Vegas algorithm**. Independent lazy runs, stopped at
the first one that returns: no run returns within `n` runs with probability at most `2^{−n}`; the
expected total cost of all runs (failed ones included) is at most `2 lazyB ε₀ N eM wM`, polynomial
in `N, eM, wM`; and every returned outcome satisfies `LzOut` (the sizes of its targets and the
certified circuit with the words of its final caches). No table of words and no set of keys is an
input. -/
theorem las_vegas_lazy {ε₀ : ℝ} (hε0 : 0 < ε₀) (hε : ε₀ ≤ 1 / 2) {N : ℕ} (hN : 2 ≤ N)
    {eM wM : ℕ} (M : Matrix (Fin N) (Fin N) ℂ) (hMd : MatRE eM wM M)
    (hM : ∃ U₀ ∈ Matrix.unitaryGroup (Fin N) ℂ, ‖M - U₀‖ ≤ rhoD ε₀) (τ : ℕ → ℝ)
    (wt : (𝕊 N).WordTests cC) (accM : Mat (𝕊 N).shape (𝕊 N).L → Prop) [DecidablePred accM]
    (hT : GapTest (7 * cC / 40) (cC / 4) accM) (n : ℕ) :
    restartLz ε₀ M τ wt accM eM wM n (fun _ ok _ => if ok then 0 else 1) ≤ (1 / 2) ^ n ∧
    restartLz ε₀ M τ wt accM eM wM n (fun _ _ t => t) ≤ 2 * lazyB ε₀ N eM wM ∧
    (∃ C k : ℕ, ∀ N' eM' wM' : ℕ, lazyB ε₀ N' eM' wM' ≤ C * (1 + (N' : ℝ) + eM' + wM') ^ k) ∧
    ∀ G : List (LRec (𝕊 N)) → Bool → ℝ → ℝ, (∀ t, G [] false t = 0) →
      (∀ l t, LzOut ε₀ M τ eM wM l true → G l true t = 0) →
      restartLz ε₀ M τ wt accM eM wM n G = 0 := by
  obtain ⟨h1, h2, h3⟩ := one_run_lazy hε0 hε hN M hMd hM τ wt accM hT (mRun ε₀ N)
  have hadd := runL_add (S := 𝕊 N) (wt := wt) (σf := σC (hSrun N) τ) (accM := accM)
    (cst := lzCost (𝕊 N) cC (runE ε₀ (N := N) eM) (runW ε₀ (N := N) eM wM)) (mRun ε₀ N)
    (PofG kStart ε₀ + 1) (runY0 ε₀ M)
  have hmul := runL_const_mul (S := 𝕊 N) (wt := wt) (σf := σC (hSrun N) τ) (accM := accM)
    (cst := lzCost (𝕊 N) cC (runE ε₀ (N := N) eM) (runW ε₀ (N := N) eM wM)) (mRun ε₀ N)
    (PofG kStart ε₀ + 1) (runY0 ε₀ M)
  have hconst := runL_const (S := 𝕊 N) (wt := wt) (σf := σC (hSrun N) τ) (accM := accM)
    (cst := lzCost (𝕊 N) cC (runE ε₀ (N := N) eM) (runW ε₀ (N := N) eM wM)) (mRun ε₀ N)
    (PofG kStart ε₀ + 1) (runY0 ε₀ M)
  have hmono : ∀ G₁ G₂ : List (LRec (𝕊 N)) → Bool → ℝ → ℝ, (∀ l ok t, G₁ l ok t ≤ G₂ l ok t) →
      runLz ε₀ M τ wt accM (mRun ε₀ N) eM wM G₁ ≤ runLz ε₀ M τ wt accM (mRun ε₀ N) eM wM G₂ :=
    fun G₁ G₂ h => runL_mono _ _ _ h
  have hf : runLz ε₀ M τ wt accM (mRun ε₀ N) eM wM (fun _ ok _ => if ok then 0 else 1) ≤ 1 / 2 := by
    refine h1.trans ?_
    have := fail_le_half (PofG kStart ε₀) (Tower.nLev (runD N))
    have h0 : (0 : ℝ) ≤ (Tower.nLev (runD N) : ℝ) * (9 / 70) ^ mStar (PofG kStart ε₀) (Tower.nLev (runD N)) := by
      positivity
    unfold mRun
    linarith
  have hB : 0 ≤ lazyB ε₀ N eM wM := by
    rw [lazyB_eq]; exact Nat.cast_nonneg _
  refine ⟨restartL_fail hmul hmono hf n, restartL_cost hadd hmul hconst hmono hf hB h2 n,
    lazy_cost_poly ε₀, fun G h0 h1' => ?_⟩
  exact restartL_supp (LzOut ε₀ M τ eM wM) (fun G hG => h3 G hG) n h0 h1'

end Graded.Compile
