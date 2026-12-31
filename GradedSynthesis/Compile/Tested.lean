import GradedSynthesis.Compile.LazyOneRun
import GradedSynthesis.Sec4.LazyKeys

/-!
# Every program and basis word of a returned run has passed its test

The compiler of Theorem 2.2 returns only programs and basis words that have passed a test
(Section 8.1). The run theorems (`Compile/LazyOneRun.lean`) record what passing implies:
admissible words and blocks within `c/4`. Here the tests themselves are recorded.

* `Sec5.keptKeys`: the keys (a height and a candidate) of the kept trials of a sample, that is,
  the keys whose basis words enter its program `Prog.progU`.
* `Exec.RT.EAsk`, `Exec.RT.lall_of_eask`: an eager reading that tracks the keys asked; a statement
  about them for every table passes to the final cache of the lazy reading.
* **`Sec4.Sched.lz_kept_accepted`**: for a schedule and an admissible target as in its
  hypotheses, on every outcome of positive weight of a lazy root attempt, the words used at every
  kept key passed the word tests.
* **`LzTested`**, **`las_vegas_lazy_tested`**: every returned outcome of the restarted lazy runs
  satisfies `LzOut`, the root test accepts the error of the clean block of each of its `P + 1`
  programs, and the word tests accept every pair of basis words used by these programs. This
  holds for all tests with the stated gaps, in particular for the exact comparisons
  `Sched.exactTests` and `gapTest_tpow`.
-/

open Matrix
open scoped Matrix.Norms.L2Operator

set_option linter.unusedSectionVars false

namespace Graded

/-! ### The keys of a program -/

namespace Sec5

variable {sh : Shape}

/-- **The keys at which the program of a sample uses basis words**: the candidates of the kept
trials of its internal nodes. -/
noncomputable def keptKeys (D : Data sh) : (k : ℕ) → Mat sh k → Samp sh k → Set (WKey sh)
  | 0, _, _ => ∅
  | k + 1, A, ω =>
    insert ⟨k, cand D k A ω.1⟩ (⋃ c, keptKeys D k (tgt D k A ω.1 c) (ω.2 c))

end Sec5

/-! ### The keys asked by a reader -/

namespace Exec.RT

variable {K : Type} {V : K → Type} {α β : Type}

/-- **The eager reading with the keys asked**: with the table `θ` and the keys `s` asked before,
every outcome satisfies `P` together with the set of all keys asked. -/
def EAsk : RT K V α → (∀ k, V k) → Set K → (α → Set K → Prop) → Prop
  | ret a, _, s, P => P a s
  | ask k f, θ, s, P => EAsk (f (θ k)) θ (insert k s) P
  | rand _ f, θ, s, P => ∀ ω, EAsk (f ω) θ s P

lemma EAsk.bind {P : α → Set K → Prop} {Q : β → Set K → Prop} {g : α → RT K V β}
    {θ : ∀ k, V k} (hg : ∀ a s, P a s → EAsk (g a) θ s Q) :
    ∀ {t : RT K V α} {s : Set K}, EAsk t θ s P → EAsk (t.bind g) θ s Q
  | ret a, s, h => hg a s h
  | ask k f, _, h => EAsk.bind hg (t := f (θ k)) h
  | rand _ f, _, h => fun ω => EAsk.bind hg (t := f ω) (h ω)

/-- The sequential product, for properties that persist when more keys are asked. -/
lemma EAsk.piFin {θ : ∀ k, V k} : ∀ (n : ℕ) {f : Fin n → RT K V β}
    {P : Fin n → β → Set K → Prop} (_ : ∀ i b s s', s ⊆ s' → P i b s → P i b s')
    (_ : ∀ i s, EAsk (f i) θ s (fun b s' => s ⊆ s' ∧ P i b s')) (s : Set K),
    EAsk (RT.piFin n f) θ s (fun r s' => s ⊆ s' ∧ ∀ i, P i (r i) s')
  | 0, _, _, _, _, s => ⟨subset_rfl, fun i => i.elim0⟩
  | n + 1, f, P, hP, h, s => by
    rw [RT.piFin]
    refine EAsk.bind (fun b s₁ hb => ?_) (h 0 s)
    refine EAsk.bind (fun r s₂ hr => ?_)
      (EAsk.piFin n (f := fun i => f i.succ) (P := fun i => P i.succ)
        (fun i => hP i.succ) (fun i => h i.succ) s₁)
    refine ⟨hb.1.trans hr.1, fun i => ?_⟩
    refine Fin.cases ?_ (fun j => ?_) i
    · simpa using hP 0 b s₁ s₂ hr.1 hb.2
    · simpa using hr.2 j

variable [DecidableEq K] [∀ k, Fintype (V k)] (ν : ∀ k, FinLaw (V k))

/-- **From tables to the final cache**: a property of the result and of the keys asked, proved for
every table extending the cache, holds on every lazy outcome of positive weight, with all keys
asked in the final cache. -/
theorem lall_of_eask : ∀ (t : RT K V α) (c : Cache K V) (s : Set K)
    (P : (∀ k, V k) → α → Set K → Prop), (∀ k ∈ s, c k ≠ none) →
    (∀ θ, Ext c θ → EAsk t θ s (P θ)) →
    LAll ν t c (fun a c' => ∀ θ, Ext c' θ → ∃ s', (∀ k ∈ s', c' k ≠ none) ∧ P θ a s')
  | ret _, _, s, _, hs, h => fun θ hθ => ⟨s, hs, h θ hθ⟩
  | ask k f, c, s, P, hs, h => by
    rcases hc : c k with _ | v
    · simp only [LAll, hc]
      intro v _
      refine lall_of_eask (f v) _ (insert k s) P (fun j hj => ?_) fun θ hθ => ?_
      · by_cases hjk : j = k
        · subst hjk; simp
        · rw [Function.update_of_ne hjk]
          exact hs j (hj.resolve_left hjk)
      · have hθk : θ k = v := hθ k v (by simp)
        have hθc : Ext c θ := fun j w hj => by
          have hjk : j ≠ k := fun e => by subst e; rw [hc] at hj; cases hj
          exact hθ j w (by rw [Function.update_of_ne hjk]; exact hj)
        have := h θ hθc
        simp only [EAsk, hθk] at this
        exact this
    · simp only [LAll, hc]
      refine lall_of_eask (f v) c (insert k s) P (fun j hj => ?_) fun θ hθ => ?_
      · rcases hj with rfl | hj
        · rw [hc]; simp
        · exact hs j hj
      · have hθk : θ k = v := hθ k v hc
        have := h θ hθ
        simp only [EAsk, hθk] at this
        exact this
  | rand _ f, c, s, P, hs, h => fun ω _ =>
    lall_of_eask (f ω) c s P hs fun θ hθ => h θ hθ ω

end Exec.RT

/-! ### The sampler asks for the words of its kept keys -/

namespace Sec5.WData

open Exec Exec.RT

variable {sh : Shape} (Q : WData sh) (θ : ∀ v : WKey sh, Q.Wd v.1)

/-- What the reader returns, with the keys asked. -/
abbrev Rk (k : ℕ) (A : Mat sh k) (x : Samp sh k × Mat sh k) (s : Set (WKey sh)) : Prop :=
  x.2 = blk (Q.toData θ) k A x.1 ∧ keptKeys (Q.toData θ) k A x.1 ⊆ s

lemma eask_trialR (k : ℕ) {rec : Mat sh k → Q.R (Samp sh k × Mat sh k)}
    (hrec : ∀ A s, EAsk (rec A) θ s (fun x s' => s ⊆ s' ∧ Q.Rk θ k A x s'))
    (A S : Mat sh (k + 1)) (s : Set (WKey sh)) :
    EAsk (Q.trialR k rec A S) θ s (fun pτ s' => s ⊆ s' ∧ pτ.1 = θ ⟨k, A + S⟩ ∧
      (⟨k, A + S⟩ : WKey sh) ∈ s' ∧
      ∀ c, Q.Rk θ k (tgtC (Q.toData θ) k (A + S) c) (pτ.2 c) s') := by
  unfold trialR
  show EAsk _ θ (insert _ s) _
  unfold kidsR
  refine EAsk.bind (P := fun τB s' => insert (⟨k, A + S⟩ : WKey sh) s ⊆ s' ∧
    ∀ c, Q.Rk θ k (tgtC (Q.toData θ) k (A + S) c) (τB c) s') (fun τB s' h => ?_) ?_
  · exact ⟨(Set.subset_insert _ _).trans h.1, rfl, h.1 (Set.mem_insert _ _), h.2⟩
  · refine EAsk.bind (fun r s' h => ?_)
      (EAsk.piFin _
        (P := fun i => Q.Rk θ k (tgtC (Q.toData θ) k (A + S) ((Fintype.equivFin (Cell sh k)).symm i)))
        (fun i b s s' hs h => ⟨h.1, h.2.trans hs⟩) (fun i s => hrec _ s) _)
    refine ⟨h.1, fun c => ?_⟩
    have := h.2 (Fintype.equivFin (Cell sh k) c)
    simpa using this

lemma eask_chainR (k : ℕ) {rec : Mat sh k → Q.R (Samp sh k × Mat sh k)}
    (hrec : ∀ A s, EAsk (rec A) θ s (fun x s' => s ⊆ s' ∧ Q.Rk θ k A x s'))
    (A : Mat sh (k + 1)) : ∀ (t : ℕ) (s : Set (WKey sh)),
    EAsk (Q.chainR k rec A t) θ s (fun πS s' => s ⊆ s' ∧
      πS.2 = shiftSeq (remW (Q.toData θ) k (blk (Q.toData θ) k) A) (sh.H k) t πS.1)
  | 0, s => ⟨subset_rfl, rfl⟩
  | t + 1, s => by
    rw [chainR]
    refine EAsk.bind (fun πS s₁ h₁ => ?_) (eask_chainR k hrec A t s)
    refine EAsk.bind (fun pτ s₂ h₂ => ?_) (Q.eask_trialR θ k hrec A πS.2 s₁)
    obtain ⟨hs, hp, -, hc⟩ := h₂
    refine ⟨h₁.1.trans hs, ?_⟩
    have e : (fun c => (pτ.2 c).2) = fun c => blk (Q.toData θ) k
        (tgtC (Q.toData θ) k (A + πS.2) c) (pτ.2 c).1 := funext fun c => (hc c).1
    show -(((gr (sh.H k) t : ℝ) : ℂ) • Q.remQ k pτ.1 (fun c => (pτ.2 c).2)) =
      -(((gr (sh.H k) t : ℝ) : ℂ) • remW (Q.toData θ) k (blk (Q.toData θ) k) A
        (shiftSeq (remW (Q.toData θ) k (blk (Q.toData θ) k) A) (sh.H k) t πS.1)
        (fun c => (pτ.2 c).1))
    rw [e, hp, ← h₁.2]
    rfl

/-- **The reader asks for the words at every kept key**, and returns the actual block. -/
theorem eask_lawR : ∀ (k : ℕ) (A : Mat sh k) (s : Set (WKey sh)),
    EAsk (Q.lawR k A) θ s (fun x s' => s ⊆ s' ∧ Q.Rk θ k A x s')
  | 0, _, _ => fun _ => ⟨subset_rfl, rfl, Set.empty_subset _⟩
  | k + 1, A, s => by
    have hrec := eask_lawR k
    rw [lawR]
    intro K
    refine EAsk.bind (fun πS s₁ h₁ => ?_) (Q.eask_chainR θ k hrec A K s)
    refine EAsk.bind (fun pτ s₂ h₂ => ?_) (Q.eask_trialR θ k hrec A πS.2 s₁)
    obtain ⟨hs, hp, hk, hc⟩ := h₂
    have hcand : A + πS.2 = cand (Q.toData θ) k A ⟨K, πS.1⟩ := by rw [h₁.2]; rfl
    refine ⟨h₁.1.trans hs, ?_, ?_⟩
    · have e : (fun c => (pτ.2 c).2) = fun c => blk (Q.toData θ) k
          (tgtC (Q.toData θ) k (A + πS.2) c) (pτ.2 c).1 := funext fun c => (hc c).1
      show Q.nodeQ k pτ.1 (fun c => (pτ.2 c).2) = _
      rw [e, hp, blk_succ, hcand]
      rfl
    · refine Set.insert_subset ?_ (Set.iUnion_subset fun c => ?_)
      · rw [← hcand]; exact hk
      · have := (hc c).2
        rw [hcand] at this
        exact this

end Sec5.WData

/-! ### The words of the kept keys were accepted -/

namespace Sec4.Sched

open Sec5 Exec Exec.RT Classical

variable {S : Sched} {c : ℝ}

/-- **The reachable keys**: height below `L` and candidate within `2δ` of an admissible target. -/
def NearK (S : Sched) (c : ℝ) : Set S.Key :=
  {v | v.1 < S.L ∧ ∃ A : Mat S.shape (v.1 + 1), (S.par c).Adm (v.1 + 1) A ∧
    ‖v.2 - A‖ ≤ 2 * S.del c (S.L - (v.1 + 1))}

variable {σf : S.SigmaF}

lemma trialR_near {k : ℕ} (hk : k < S.L)
    {rec : Mat S.shape k → (S.wdata σf c).R (Samp S.shape k × Mat S.shape k)}
    (hrec : ∀ A, (S.par c).Adm k A → HT (S.AccK c σf) (S.NearK c) (rec A) fun _ => True)
    {A S' : Mat S.shape (k + 1)} (hA : (S.par c).Adm (k + 1) A)
    (hS' : ‖S'‖ ≤ 2 * S.del c (S.L - (k + 1))) :
    HT (S.AccK c σf) (S.NearK c) ((S.wdata σf c).trialR k rec A S') fun _ => True := by
  have hn : ‖A + S' - A‖ ≤ 2 * S.del c (S.L - (k + 1)) := by rwa [add_sub_cancel_left]
  unfold WData.trialR
  refine HT.ask' ⟨hk, A, hA, hn⟩ fun p hp => ?_
  have hadm : ∀ cc, (S.par c).Adm k ((S.wdata σf c).ctgt k (A + S') p cc) := hp hk A hA hn
  unfold WData.kidsR
  refine HT.seq (P := fun _ => True) ?_ (fun _ _ => HT.ret' trivial)
  exact HT.seq (P := fun _ => ∀ _, True) (HT.piFin _ fun i => hrec _ (hadm _))
    (fun _ _ => HT.ret' trivial)

lemma chainR_near (hc : 0 < c) {k : ℕ} (hk : k < S.L)
    {rec : Mat S.shape k → (S.wdata σf c).R (Samp S.shape k × Mat S.shape k)}
    (hrec : ∀ A, (S.par c).Adm k A → HT (S.AccK c σf) (S.NearK c) (rec A) fun _ => True)
    {A : Mat S.shape (k + 1)} (hA : (S.par c).Adm (k + 1) A) :
    ∀ t, HT (S.AccK c σf) (S.NearK c) ((S.wdata σf c).chainR k rec A t)
      fun πS => ‖πS.2‖ ≤ 2 * S.del c (S.L - (k + 1))
  | 0 => by
    have hδ := S.data_δ_pos (σf := σf) (θ := S.wc0 σf) hc (k + 1)
    rw [S.data_δ (by omega) (by omega)] at hδ
    rw [WData.chainR]
    refine HT.ret' ?_
    show ‖(0 : Mat S.shape (k + 1))‖ ≤ _
    rw [norm_zero]; linarith
  | t + 1 => by
    rw [WData.chainR]
    refine HT.seq (chainR_near hc hk hrec hA t) fun πS hπS => ?_
    refine HT.seq (trialR_near hk hrec hA hπS) fun pτ _ => HT.ret' ?_
    have h := norm_remQ_le (σf := σf) hc pτ.1 (fun cc => (pτ.2 cc).2)
    have hδ : S.δh c (k + 1) = S.del c (S.L - (k + 1)) :=
      S.data_δ (σf := σf) (θ := S.wc0 σf) (by omega) (by omega)
    rw [hδ] at h
    show ‖-(((gr (S.shape.H k) t : ℝ) : ℂ) • _)‖ ≤ _
    rw [norm_neg, norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (gr_pos _ t)]
    exact mul_le_mul (gr_le_two _ t) h (norm_nonneg _) (by norm_num)

/-- **Every key asked at an admissible target is reachable.** -/
theorem lawR_near (hc : 0 < c) : ∀ k ≤ S.L, ∀ A, (S.par c).Adm k A →
    HT (S.AccK c σf) (S.NearK c) ((S.wdata σf c).lawR k A) fun _ => True
  | 0, _, _, _ => by
    rw [WData.lawR]
    exact HT.rand' fun _ => HT.ret' trivial
  | k + 1, hk, A, hA => by
    have hrec := lawR_near hc k (by omega)
    rw [WData.lawR]
    refine HT.rand' fun K => ?_
    refine HT.seq (chainR_near hc (by omega) hrec hA K) fun πS hπS => ?_
    exact HT.seq (trialR_near (by omega) hrec hA hπS) fun _ _ => HT.ret' trivial

variable (σf)

/-- **The words of the kept keys passed the tests.** For a schedule at which reachable proposals are
accepted with positive probability, on every outcome of positive weight of a lazy root attempt at an
admissible target, the pair used at every kept key was accepted by the word tests. -/
theorem lz_kept_accepted (wt : S.WordTests c) (hS : S.OK) (hc : 0 < c)
    (ht0 : K₁ * S.rr 0 ^ 2 * c ^ 2 ≤ β / 10) (hn : Sec3.nBal (5 / 8) ≤ S.n)
    (h0 : S.WordsOK σf (S.wc0 σf) c) {A : Mat S.shape S.L} (hA : (S.par c).Adm S.L A) :
    LAll (S.wordLaw wt σf) ((S.wdata σf c).lawR S.L A) (fun _ => none) (fun x c' =>
      ∀ v ∈ keptKeys (S.dataW σf (S.wcOf σf c') c) S.L A x.1,
        S.Accepts wt σf v.1 v.2 (S.wcOf σf c' v.1 v.2)) := by
  have h1 := lall_of_eask (S.wordLaw wt σf) ((S.wdata σf c).lawR S.L A) (fun _ => none) ∅
    (fun θ x s => ∅ ⊆ s ∧ (S.wdata σf c).Rk θ S.L A x s) (fun _ h => absurd h (Set.notMem_empty _))
    (fun θ _ => (S.wdata σf c).eask_lawR θ S.L A ∅)
  have h2 := lall_HT (S.wordLaw wt σf) (wordLaw_accK wt σf h0) _ (fun _ => none)
    (lawR_near (σf := σf) hc S.L le_rfl A hA) (fun _ _ h => by cases h)
  have h3 := lall_cache (S.wordLaw wt σf) ((S.wdata σf c).lawR S.L A) (fun _ => none)
  refine LAll.mono _ ?_ (LAll.and _ h1 (LAll.and _ h2 h3))
  rintro x c' ⟨hk, ⟨-, hnear⟩, -, hw⟩ v hv
  obtain ⟨s, hs, -, -, hsub⟩ := hk (merge c' (S.wc0K σf)) (ext_merge S c' _)
  have hv' : c' v ≠ none := hs v (hsub hv)
  obtain ⟨w, hcw⟩ := Option.ne_none_iff_exists'.1 hv'
  have hval : S.wcOf σf c' v.1 v.2 = w := by
    show (c' v).getD (S.wc0K σf v) = w
    rw [hcw]; rfl
  rw [hval]
  obtain ⟨hkL, A₀, hA₀, hd⟩ := (hnear v hv').resolve_left (fun h => h rfl)
  have hp : 0 < S.pAcc wt σf v.1 v.2 :=
    lt_of_lt_of_le (by norm_num) (S.half_le_pAcc hS hc ht0 hn wt σf hkL hA₀ hd)
  have hwt : (S.wordLaw wt σf v).w w ≠ 0 := (hw v w hcw).resolve_left (fun h => by cases h)
  obtain ⟨y, hy, hy0⟩ := FinLaw.map_w_ne_zero hwt
  have hacc := S.accLaw_accepts wt σf hp hy0
  rw [← hy]
  unfold proc
  rw [if_pos hacc]
  exact hacc

end Sec4.Sched

/-! ### Returned runs -/

namespace Compile

open Prog Root Count Sec4 Sec4.Sched Sec5 Exact Exec Exec.RT Layout

local notation "𝕊" N:max => Sq (Fintype.card (Fin (qRun N)))

/-- **The tests passed by a returned run.** For each of its `P + 1` programs, the root test accepts
the difference between the clean block of the program and `c` times its target, and the word tests
accept the pair of basis words at every kept key of the program. -/
def LzTested (ε₀ : ℝ) {N : ℕ} (M : Matrix (Fin N) (Fin N) ℂ) (τ : ℕ → ℝ)
    (wt : (𝕊 N).WordTests cC) (accM : Mat (𝕊 N).shape (𝕊 N).L → Prop)
    (l : List (LRec (𝕊 N))) : Prop :=
  ∀ j ≤ PofG kStart ε₀,
    accM (Xt (hSrun N) (cblk (runProg (hSrun N) τ (θL (σC (hSrun N) τ) l) (ωL l)
        (X0 ε₀ (qRun N) M) j)) -
      ((cC : ℝ) : ℂ) • Xt (hSrun N) (runX (hSrun N) τ (θL (σC (hSrun N) τ) l) (ωL l)
        (X0 ε₀ (qRun N) M) j)) ∧
    ∀ v ∈ keptKeys ((𝕊 N).dataW (σC (hSrun N) τ) (θL (σC (hSrun N) τ) l j) cC) (𝕊 N).L
        (((cC : ℝ) : ℂ) • Xt (hSrun N) (runX (hSrun N) τ (θL (σC (hSrun N) τ) l) (ωL l)
          (X0 ε₀ (qRun N) M) j)) (ωL l j),
      (𝕊 N).Accepts wt (σC (hSrun N) τ) v.1 v.2 (θL (σC (hSrun N) τ) l j v.1 v.2)

/-- A good record whose kept words passed the word tests. -/
def GoodT (S : Sched) (σf : S.SigmaF) (wt : S.WordTests cC) (Y : Mat S.shape S.L) (R : LRec S) :
    Prop :=
  GoodLz S σf Y R ∧ ∀ v ∈ keptKeys (S.dataW σf (S.wcOf σf R.cache) cC) S.L (((cC : ℝ) : ℂ) • Y) R.ω,
    S.Accepts wt σf v.1 v.2 (S.wcOf σf R.cache v.1 v.2)

lemma GoodL.mono {S : Sched} {c : ℝ} {accM : Mat S.shape S.L → Prop}
    {G₁ G₂ : Mat S.shape S.L → LRec S → Prop} (h : ∀ Y R, G₁ Y R → G₂ Y R) :
    ∀ {l : List (LRec S)} {Y : Mat S.shape S.L}, GoodL (c := c) (accM := accM) G₁ Y l →
      GoodL (c := c) (accM := accM) G₂ Y l
  | [], _, _ => trivial
  | _ :: _, _, hl => ⟨hl.1, ⟨hl.2.1.1, hl.2.1.2.1, h _ _ hl.2.1.2.2⟩, GoodL.mono h hl.2.2⟩

open Classical in
set_option maxHeartbeats 4000000 in
/-- **One run: every returned outcome passed its tests.** -/
theorem one_run_lazy_tested {ε₀ : ℝ} (hε0 : 0 < ε₀) (hε : ε₀ ≤ 1 / 2) {N : ℕ} (hN : 2 ≤ N)
    {eM wM : ℕ} (M : Matrix (Fin N) (Fin N) ℂ)
    (hM : ∃ U₀ ∈ Matrix.unitaryGroup (Fin N) ℂ, ‖M - U₀‖ ≤ rhoD ε₀) (τ : ℕ → ℝ)
    (wt : (𝕊 N).WordTests cC) (accM : Mat (𝕊 N).shape (𝕊 N).L → Prop) [DecidablePred accM]
    (hT : GapTest (7 * cC / 40) (cC / 4) accM) (m : ℕ)
    (G : List (LRec (𝕊 N)) → Bool → ℝ → ℝ)
    (hG : ∀ l ok t, (ok = true → LzTested ε₀ M τ wt accM l) → G l ok t = 0) :
    runLz ε₀ M τ wt accM m eM wM G = 0 := by
  have hqr := Qrun_le N
  have hqb : QbE ≤ Fintype.card (Fin (qRun N)) := by unfold Qrun at hqr; omega
  have hlz : Qlz ≤ Fintype.card (Fin (qRun N)) + 1 := by unfold Qrun at hqr; omega
  have hqt : Qtab ≤ Fintype.card (Fin (qRun N)) := by unfold Qrun at hqr; omega
  have hnb : Sec3.nBal (5 / 8) ≤ (𝕊 N).n := by
    show _ ≤ Fintype.card (Fin (qRun N)) + 1
    unfold Qrun at hqr; omega
  have hc : 0 < cC := cAmp_pos kStart
  have hS := hSrun N
  obtain ⟨U₀, hU₀, hMU₀⟩ := hM
  have hNq : N ≤ 2 ^ qRun N :=
    (Params.clog_facts hN).1.trans (Nat.pow_le_pow_right (by norm_num) (le_max_left _ _))
  have hY₀ : ‖runY0 ε₀ M‖ ≤ 1 := by
    unfold runY0
    rw [norm_Xt]
    exact (X0_facts (q := qRun N) hε0 hε hNq (M := M)).1 U₀ hU₀ hMU₀
  have h0 : (𝕊 N).WordsOK (σC (hSrun N) τ) ((𝕊 N).wc0 (σC (hSrun N) τ)) cC := by
    have := wordsOK_tab_Sq.choose_spec _ hqt (σC (hSrun N) τ) wt ∅
      (fun v => absurd v.2 (Finset.notMem_empty _))
    rwa [tabWC_empty] at this
  have hrc : (𝕊 N).rr 0 * cC ≤ 1 / 600 := rr0_mul_le hc kStart_spec _
  have hrc0 : 0 ≤ (𝕊 N).rr 0 * cC := mul_nonneg (Sched.rr_pos (S := 𝕊 N) 0).le hc.le
  have ht0 : K₁ * (𝕊 N).rr 0 ^ 2 * cC ^ 2 ≤ β / 10 := by
    rw [show K₁ = 108 from rfl, show β = 1 / 256 from rfl]
    have h2 : ((𝕊 N).rr 0 * cC) ^ 2 ≤ (1 / 600) ^ 2 := pow_le_pow_left₀ hrc0 hrc 2
    nlinarith
  have hr0 : 3 * (𝕊 N).rr 0 * cC ≤ 1 / 2 := by nlinarith
  have hc1 : cC ≤ 1 := (cAmp_small kStart_ge).trans (by norm_num)
  have hsound : ∀ Y B : Mat (𝕊 N).shape (𝕊 N).L, accM (B - ((cC : ℝ) : ℂ) • Y) →
      ‖B - ((cC : ℝ) : ℂ) • Y‖ ≤ cC / 4 := fun Y B h => hT.sound _ h
  have hL := (root_words_lazy eStart_ge kStart_ge kStart_spec).choose_spec
    (Fintype.card (Fin (qRun N)) + 1) hlz (σC (hSrun N) τ) wt
  have hsupp : ∀ Y : Mat (𝕊 N).shape (𝕊 N).L, ‖Y‖ ≤ 1 →
      LAll ((𝕊 N).wordLaw wt (σC (hSrun N) τ))
        (((𝕊 N).wdata (σC (hSrun N) τ) cC).lawR (𝕊 N).L (((cC : ℝ) : ℂ) • Y)) (fun _ => none)
        (fun x c' => GoodT _ (σC (hSrun N) τ) wt Y ⟨Y, x.1, x.2, c'⟩) := fun Y hY =>
    LAll.and _ (hL Y hY accM hT).2.2.2
      (lz_kept_accepted (σC (hSrun N) τ) wt hS hc ht0 hnb h0
        (hyp_root_adm (S := 𝕊 N) hS hc hc1 ht0 hr0 Y hY))
  refine runL_supp hc hsound _ hsupp m (PofG kStart ε₀ + 1) hY₀
    fun l ok t hl _ hok => hG l ok t fun hok' j hj => ?_
  have hlen := hok hok'
  have hl' : GoodL (c := cC) (accM := accM) (GoodLz _ (σC (hSrun N) τ)) (runY0 ε₀ M) l :=
    GoodL.mono (fun _ _ h => h.1) hl
  have hjl : j < l.length := by omega
  have hX := (lazy_identify (hSrun N) hqb τ accM hT.sound (X0 ε₀ (qRun N) M) l hl' j hjl).1
  obtain ⟨hY1, -, hacc, ⟨hB, hθ, -⟩, hkept⟩ :=
    goodL_at (c := cC) (accM := accM) (GoodT _ (σC (hSrun N) τ) wt) l _ hl j hjl
  have hX1 : ‖runX (hSrun N) τ (θL (σC (hSrun N) τ) l) (ωL l) (X0 ε₀ (qRun N) M) j‖ ≤ 1 := by
    rw [← norm_Xt (hSrun N), hX]; exact hY1
  have hblk : Xt (hSrun N) (cblk (runProg (hSrun N) τ (θL (σC (hSrun N) τ) l) (ωL l)
      (X0 ε₀ (qRun N) M) j)) = (recAt l j).B := by
    have e := sampProg_block_eq.choose_spec (Fin (qRun N)) hqb (hSrun N) τ
      (θL (σC (hSrun N) τ) l j) hθ _ hX1 (ωL l j)
    unfold runProg cblk
    rw [show ιQ = cleanEmb (Fin (qRun N)) (Fin (concWork (Fintype.card (Fin (qRun N))))) from rfl,
      e, hX, hB]
    rfl
  refine ⟨?_, ?_⟩
  · rw [hblk, hX]; exact hacc
  · rw [hX]; exact hkept

open Classical in
/-- **Every returned outcome of the lazy compiler passed its tests** (Theorem 2.2). Independent lazy
runs are stopped at the first one that returns. Every returned outcome satisfies `LzOut` (the
certified circuit), and `LzTested`: the root test accepted each of its programs, and the word tests
accepted every pair of basis words these programs use. The statement has the form of
`las_vegas_lazy`: the expectation vanishes for every function that vanishes on these outcomes. The
routing graphs are covered by `lazy_public_circuit`, where passing the checker is a premise. -/
theorem las_vegas_lazy_tested {ε₀ : ℝ} (hε0 : 0 < ε₀) (hε : ε₀ ≤ 1 / 2) {N : ℕ} (hN : 2 ≤ N)
    {eM wM : ℕ} (M : Matrix (Fin N) (Fin N) ℂ) (hMd : MatRE eM wM M)
    (hM : ∃ U₀ ∈ Matrix.unitaryGroup (Fin N) ℂ, ‖M - U₀‖ ≤ rhoD ε₀) (τ : ℕ → ℝ)
    (wt : (𝕊 N).WordTests cC) (accM : Mat (𝕊 N).shape (𝕊 N).L → Prop) [DecidablePred accM]
    (hT : GapTest (7 * cC / 40) (cC / 4) accM) (n : ℕ)
    (G : List (LRec (𝕊 N)) → Bool → ℝ → ℝ) (hG0 : ∀ t, G [] false t = 0)
    (hG : ∀ l t, LzOut ε₀ M τ eM wM l true → LzTested ε₀ M τ wt accM l → G l true t = 0) :
    restartLz ε₀ M τ wt accM eM wM n G = 0 := by
  refine restartL_supp (fun l ok => LzOut ε₀ M τ eM wM l ok ∧
    (ok = true → LzTested ε₀ M τ wt accM l)) (fun G hG => ?_) n hG0
    (fun l t h => hG l t h.1 (h.2 rfl))
  have h1 := (one_run_lazy hε0 hε hN M hMd hM τ wt accM hT (mRun ε₀ N)).2.2
    (fun l ok t => if LzOut ε₀ M τ eM wM l ok then 0 else G l ok t) (fun l ok t h => if_pos h)
  have h2 := one_run_lazy_tested (eM := eM) (wM := wM) hε0 hε hN M hM τ wt accM hT (mRun ε₀ N)
    (fun l ok t => if LzOut ε₀ M τ eM wM l ok then G l ok t else 0) (fun l ok t h => by
      split_ifs with h'
      · exact hG l ok t ⟨h', h⟩
      · rfl)
  have e : G = fun l ok t => (if LzOut ε₀ M τ eM wM l ok then 0 else G l ok t) +
      (if LzOut ε₀ M τ eM wM l ok then G l ok t else 0) := by
    funext l ok t; split_ifs <;> simp
  rw [e]
  unfold runLz at h1 h2 ⊢
  rw [runL_add, h1, h2, add_zero]

end Compile

end Graded
