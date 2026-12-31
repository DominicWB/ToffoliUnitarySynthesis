import GradedSynthesis.Sec4.Words
import GradedSynthesis.Sec5.Reader
import Mathlib.Data.Set.Finite.List

/-!
# The lazy root attempt

One root attempt of the compiler with **lazily sampled words**: the sampler as a random
reader of the words (`Sec5/Reader.lean`), the words at a key drawn at its first query — the
accepted pair of the proposals, `wordLaw` — and stored in a cache that the pilots and all
descendants of the attempt share. There is no table: no key is drawn unless it is read, and no
finite set of keys is supplied. The attempt starts from the empty cache (`lzE`), so independent
attempts never share entries.

* `wdata σf c`: the node data of a schedule with the words left open (`Wd k = BW k × BW k`,
  `vw = vwP σf`); `toData_wdata`: with the table of a word choice it is `dataW`.
* `proc`, **`wordLaw`**: the words of a proposal (accepted, else canonical) and their law;
  `tabWC_eq_extend`: the word choice of a table is the extension of its processed entries by the
  canonical words — so the eager table law is the product of the word laws, with nothing to say
  at the keys outside the table.
* **`lz_eq_root`**: for every finite set `K` of keys containing all keys the reader can ask,
  the lazy attempt has the law of `rootLaw K` for the sample, the actual block (returned by the
  reader) and the number of queries (the number of trials of the sampler).
* **`lz_supp`**: on every lazy outcome the returned block is the actual block for the words of
  the final cache (`wcOf`: the cache, completed by the canonical words), and every cached pair has
  positive weight; **`wordsOK_wcOf`**: the final word choice is admissible.
* **`root_words_lazy`**: the root analysis of the compiler for the lazy attempt (rejection at most
  `e^{−n²}`, expected work at most `4n ∑_h (d/z_h)² cw_h`, the same bound for the queries with
  one unit per trial, and the consistency of the outcomes), for all large `n`.

This module belongs to the construction with a cubic amplification step, described in
docs/CUBIC_CONSTRUCTION.md.
-/

open Matrix Finset Filter
open scoped Matrix.Norms.L2Operator

namespace Graded

/-! ### Finiteness of the words -/

/-- The tag and wires of a gate. -/
def Gate.code {ι : Type*} : Gate ι → Fin 10 × ι × ι × ι
  | .h i => (0, i, i, i)
  | .x i => (1, i, i, i)
  | .z i => (2, i, i, i)
  | .s i => (3, i, i, i)
  | .sdg i => (4, i, i, i)
  | .cnot a b => (5, a, b, b)
  | .cz a b => (6, a, b, b)
  | .t i => (7, i, i, i)
  | .tdg i => (8, i, i, i)
  | .toffoli a b d => (9, a, b, d)

lemma Gate.code_injective {ι : Type*} : Function.Injective (Gate.code (ι := ι)) := by
  intro a b h
  cases a <;> cases b <;> simp_all [Gate.code]

instance Gate.finite {ι : Type*} [Finite ι] : Finite (Gate ι) :=
  Finite.of_injective _ Gate.code_injective

namespace FinLaw

/-- **The image law.** -/
noncomputable def map {α β : Type*} [Fintype α] [Fintype β] (f : α → β) (μ : FinLaw α) :
    FinLaw β := by
  classical
  exact
  { w := fun b => ∑ a, if f a = b then μ.w a else 0
    nonneg := fun b => Finset.sum_nonneg fun a _ => by
      split_ifs
      · exact μ.nonneg a
      · exact le_rfl
    sum_one := by
      rw [Finset.sum_comm]
      simp [μ.sum_one] }

lemma E_map {α β : Type*} [Fintype α] [Fintype β] (f : α → β) (μ : FinLaw α) (g : β → ℝ) :
    (map f μ).E g = μ.E (fun a => g (f a)) := by
  classical
  unfold E map
  simp only
  simp_rw [Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => ?_
  simp [ite_mul]

lemma map_w_ne_zero {α β : Type*} [Fintype α] [Fintype β] {f : α → β} {μ : FinLaw α} {b : β}
    (h : (map f μ).w b ≠ 0) : ∃ a, f a = b ∧ μ.w a ≠ 0 := by
  classical
  by_contra hne
  push Not at hne
  apply h
  show (∑ a, if f a = b then μ.w a else 0) = 0
  refine Finset.sum_eq_zero fun a _ => ?_
  split_ifs with ha
  · exact hne a ha
  · rfl

/-- **A product of image laws is the image of the product.** -/
theorem E_pi_map {ι : Type*} [Fintype ι] [DecidableEq ι] {α β : ι → Type*}
    [∀ i, Fintype (α i)] [∀ i, Fintype (β i)] (f : ∀ i, α i → β i) (μ : ∀ i, FinLaw (α i))
    (F : (∀ i, β i) → ℝ) :
    (pi (fun i => map (f i) (μ i))).E F = (pi μ).E (fun T => F (fun i => f i (T i))) := by
  classical
  have hw : ∀ T' : ∀ i, β i, (pi (fun i => map (f i) (μ i))).w T' =
      ∑ T : ∀ i, α i, if (fun i => f i (T i)) = T' then ∏ i, (μ i).w (T i) else 0 := by
    intro T'
    show (∏ i, (map (f i) (μ i)).w (T' i)) = _
    have e1 : ∀ i, (map (f i) (μ i)).w (T' i) = ∑ a, if f i a = T' i then (μ i).w a else 0 := by
      intro i
      show (∑ a, if f i a = T' i then (μ i).w a else 0) = _
      rfl
    simp_rw [e1]
    rw [Fintype.prod_sum]
    refine Finset.sum_congr rfl fun T _ => ?_
    by_cases h : (fun i => f i (T i)) = T'
    · rw [if_pos h]
      refine Finset.prod_congr rfl fun i _ => ?_
      rw [if_pos (congrFun h i)]
    · rw [if_neg h]
      have : ∃ i, f i (T i) ≠ T' i := by
        by_contra hne
        push Not at hne
        exact h (funext hne)
      obtain ⟨i, hi⟩ := this
      exact Finset.prod_eq_zero (Finset.mem_univ i) (if_neg hi)
  unfold E
  simp_rw [hw, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun T _ => ?_
  show _ = (∏ i, (μ i).w (T i)) * F (fun i => f i (T i))
  rw [Finset.sum_eq_single (fun i => f i (T i))]
  · rw [if_pos rfl]
  · intro b _ hb
    rw [if_neg (Ne.symm hb), zero_mul]
  · intro h; exact absurd (Finset.mem_univ _) h

end FinLaw

namespace Sec4

open Sec5 Exec Exec.RT

namespace Sched

variable (S : Sched)

instance (k : ℕ) : Finite (S.BW k) :=
  (List.finite_length_le (Gate (Fin (S.qk k + 2))) (nbW S.n)).to_subtype

noncomputable instance (k : ℕ) : Fintype (S.BW k) := Fintype.ofFinite _

/-- **The node data of the schedule with the words left open** (reducible, so that its word
types are the pairs of words for instances). -/
noncomputable abbrev wdata (σf : S.SigmaF) (c : ℝ) : WData S.shape where
  Wd k := S.BW k × S.BW k
  ς := S.ςh
  δ := S.δh c
  g := S.grid c
  F k := Sec2.Fmap (Sec2.nodeCol (S.grp k))
  vw := S.vwP σf
  clp k := tpClip S.pexp (S.δh c (k + 1)) (σf.thr k)

/-- The word choice of a table on the keys. -/
def ofKeys (θ : ∀ v : S.Key, S.BW v.1 × S.BW v.1) : S.WC := fun k A' => θ ⟨k, A'⟩

lemma toData_wdata (σf : S.SigmaF) (c : ℝ) (θ : ∀ v : S.Key, S.BW v.1 × S.BW v.1) :
    (S.wdata σf c).toData θ = S.dataW σf (S.ofKeys θ) c := rfl

section Lazy

open Classical

variable {c : ℝ} (wt : S.WordTests c) (σf : S.SigmaF)

/-- **The words of a proposal** at a key: its words if accepted, the canonical words otherwise. -/
noncomputable def proc (v : S.Key) (x : S.PS v.1) : S.BW v.1 × S.BW v.1 :=
  if S.Accepts wt σf v.1 v.2 (S.propW v.1 x) then S.propW v.1 x else S.wc0 σf v.1 v.2

/-- **The law of the words at a key**: the accepted pair of the proposals (`accLaw`), as words. -/
noncomputable def wordLaw (v : S.Key) : FinLaw (S.BW v.1 × S.BW v.1) :=
  FinLaw.map (S.proc wt σf v) (S.accLaw wt σf v.1 v.2)

/-- The canonical words on the keys. -/
noncomputable def wc0K : ∀ v : S.Key, S.BW v.1 × S.BW v.1 := fun v => S.wc0 σf v.1 v.2

/-- **The word choice of a table** is the extension of its processed entries by the canonical
words. -/
lemma tabWC_eq_extend (K : Finset S.Key) (T : S.Tab K) :
    S.tabWC wt σf K T = S.ofKeys (extend K (fun v => S.proc wt σf v.1 (T v)) (S.wc0K σf)) := by
  funext k A'
  unfold tabWC ofKeys extend proc wc0K
  by_cases h : (⟨k, A'⟩ : S.Key) ∈ K
  · simp only [dif_pos h]
  · simp only [dif_neg h]

/-- **The lazy root attempt** at the root target `A`: the expectation functional of the sampler's
reader with the words drawn at the first query of each key, from the empty cache. -/
noncomputable def lzE (A : Mat S.shape S.L)
    (G : Samp S.shape S.L × Mat S.shape S.L → Cache S.Key (fun v => S.BW v.1 × S.BW v.1) →
      ℕ → ℝ) : ℝ :=
  lazyE (S.wordLaw wt σf) ((S.wdata σf c).lawR S.L A) (fun _ => none) G

/-- **The word choice of a cache**: the cached words, the canonical words elsewhere. -/
noncomputable def wcOf (c' : Cache S.Key (fun v => S.BW v.1 × S.BW v.1)) : S.WC :=
  S.ofKeys (merge c' (S.wc0K σf))

lemma merge_none' (θ : ∀ v : S.Key, S.BW v.1 × S.BW v.1) :
    merge (fun _ => none : Cache S.Key (fun v => S.BW v.1 × S.BW v.1)) θ = θ := by
  funext v; rfl

/-- **The lazy attempt has the law of the eager attempt** with any finite set of keys containing
all keys the reader can ask: for the sample, the actual block and the number of queries (the
number of trials). -/
theorem lz_eq_root (A : Mat S.shape S.L) (K : Finset S.Key)
    (hK : keys ((S.wdata σf c).lawR S.L A) ⊆ K)
    (g : Samp S.shape S.L × Mat S.shape S.L → ℕ → ℝ) :
    S.lzE wt σf A (fun x _ n => g x n) =
      (S.rootLaw wt σf K A).E (fun x => g (x.2, blk (S.dataW σf (S.tabWC wt σf K x.1) c) S.L A x.2)
        (nTr S.L x.2)) := by
  unfold lzE
  have hA : AsksIn (↑K : Set S.Key) ((S.wdata σf c).lawR S.L A) :=
    AsksIn.mono (Finset.coe_subset.2 hK) (asksIn_keys _)
  rw [lazy_eq_eager (S.wordLaw wt σf) K (S.wc0K σf) _ hA]
  simp only [merge_none']
  unfold wordLaw
  rw [FinLaw.E_pi_map (fun v : K => S.proc wt σf v.1) (fun v : K => S.accLaw wt σf v.1.1 v.1.2)]
  unfold rootLaw tabLaw
  rw [FinLaw.E_bind]
  refine congrArg _ (funext fun T => ?_)
  rw [(S.wdata σf c).evalE_lawR, toData_wdata, ← tabWC_eq_extend]

lemma ext_merge (c' : Cache S.Key (fun v => S.BW v.1 × S.BW v.1))
    (θ : ∀ v : S.Key, S.BW v.1 × S.BW v.1) : Ext c' (merge c' θ) := by
  intro k v h
  simp [merge, h]

/-- **The outcomes of the lazy attempt are consistent with their final cache**: the returned
block is the actual block for the words of the final cache, and every cached pair has positive
weight under the word law. -/
theorem lz_supp (A : Mat S.shape S.L) :
    LAll (S.wordLaw wt σf) ((S.wdata σf c).lawR S.L A) (fun _ => none) (fun x c' =>
      x.2 = blk (S.dataW σf (S.wcOf σf c') c) S.L A x.1 ∧
        ∀ v w, c' v = some w → (S.wordLaw wt σf v).w w ≠ 0) := by
  have h1 := lall_of_eall (S.wordLaw wt σf) ((S.wdata σf c).lawR S.L A) (fun _ => none)
    (fun θ x => x.2 = blk ((S.wdata σf c).toData θ) S.L A x.1)
    (fun θ _ => (S.wdata σf c).eall_lawR θ S.L A)
  have h2 := lall_cache (S.wordLaw wt σf) ((S.wdata σf c).lawR S.L A) (fun _ => none)
  refine LAll.mono _ ?_ (LAll.and _ h1 h2)
  rintro x c' ⟨hx, -, hc⟩
  refine ⟨?_, fun v w hv => ?_⟩
  · have := hx (merge c' (S.wc0K σf)) (ext_merge S c' _)
    rw [this, toData_wdata]
    rfl
  · rcases hc v w hv with h | h
    · cases h
    · exact h

/-- **The word choice of a final cache is admissible.** -/
theorem wordsOK_wcOf {c' : Cache S.Key (fun v => S.BW v.1 × S.BW v.1)}
    (hc : ∀ v w, c' v = some w → (S.wordLaw wt σf v).w w ≠ 0)
    (h0 : S.WordsOK σf (S.wc0 σf) c) : S.WordsOK σf (S.wcOf σf c') c := by
  intro k hk A hA A' hA'
  show S.PairOK σf c k A' ((c' ⟨k, A'⟩).getD (S.wc0 σf k A'))
  rcases hv : c' ⟨k, A'⟩ with _ | w
  · exact h0 k hk A hA A' hA'
  · obtain ⟨x, hx, -⟩ := FinLaw.map_w_ne_zero (hc ⟨k, A'⟩ w hv)
    simp only [Option.getD_some]
    rw [← hx]
    unfold proc
    split_ifs with hacc
    · exact S.pairOK_of_accepts wt hk hacc
    · exact h0 k hk A hA A' hA'

/-- **The root analysis for the lazy attempt, for one schedule.** If the canonical words are
admissible, every admissible word choice satisfies the hypotheses of the fixed-error proposition,
and the expected number of trials per node is at most `B` in product, then for every contraction
`X` and every root test with the gap `[7c/40, c/4]`, the lazy root attempt at `cX` is rejected with
probability at most `e^{−n²}`, has expected work at most `B ∑_h (d/z_h)² cw_h`, makes at most
`B ∑_h (d/z_h)²` queries in expectation, and on every outcome returns the actual block for the
words of its final cache, which are admissible and satisfy the hypotheses of the fixed-error
proposition. -/
theorem lazy_root_facts (h0 : S.WordsOK σf (S.wc0 σf) c)
    (hW : ∀ θ : S.WC, S.WordsOK σf θ c → Hyp (S.dataW σf θ c) (S.par c)) {B : ℝ}
    (hTP : trialProd S.shape S.L ≤ B) (X : Mat S.shape S.L) (hX : ‖X‖ ≤ 1)
    (accM : Mat S.shape S.L → Prop) [DecidablePred accM]
    (hT : GapTest (7 * c / 40) (c / 4) accM) :
    S.lzE wt σf (((c : ℝ) : ℂ) • X)
        (fun x _ _ => if accM (x.2 - ((c : ℝ) : ℂ) • X) then 0 else 1) ≤
      Real.exp (-(S.n : ℝ) ^ 2) ∧
    (∀ cw : ℕ → ℝ, (∀ h, 0 ≤ cw h) →
      S.lzE wt σf (((c : ℝ) : ℂ) • X) (fun x _ _ => cost cw S.L x.1) ≤
        B * ∑ h ∈ range (S.L + 1), (mult S.shape S.L h : ℝ) ^ 2 * cw h) ∧
    S.lzE wt σf (((c : ℝ) : ℂ) • X) (fun _ _ q => (q : ℝ)) ≤
        B * ∑ h ∈ range (S.L + 1), (mult S.shape S.L h : ℝ) ^ 2 * cwTr h ∧
    LAll (S.wordLaw wt σf) ((S.wdata σf c).lawR S.L (((c : ℝ) : ℂ) • X)) (fun _ => none)
      (fun x c' => x.2 = blk (S.dataW σf (S.wcOf σf c') c) S.L (((c : ℝ) : ℂ) • X) x.1 ∧
        S.WordsOK σf (S.wcOf σf c') c ∧ Hyp (S.dataW σf (S.wcOf σf c') c) (S.par c)) := by
  have hP : ∀ T : S.Tab (keys ((S.wdata σf c).lawR S.L (((c : ℝ) : ℂ) • X))),
      Hyp (S.dataW σf (S.tabWC wt σf _ T) c) (S.par c) :=
    fun T => hW _ (S.wordsOK_tab wt σf _ T h0)
  obtain ⟨hrej, -⟩ := S.rootLaw_test wt σf _ hP X hX accM hT
  -- the expected work for a nonnegative profile
  have hwork : ∀ cw : ℕ → ℝ, (∀ h, 0 ≤ cw h) →
      S.lzE wt σf (((c : ℝ) : ℂ) • X) (fun x _ _ => cost cw S.L x.1) ≤
        B * ∑ h ∈ range (S.L + 1), (mult S.shape S.L h : ℝ) ^ 2 * cw h := by
    intro cw hcw
    rw [S.lz_eq_root wt σf _ _ le_rfl (fun x _ => cost cw S.L x.1)]
    have hsum : 0 ≤ ∑ h ∈ range (S.L + 1), (mult S.shape S.L h : ℝ) ^ 2 * cw h :=
      sum_nonneg fun h _ => mul_nonneg (sq_nonneg _) (hcw h)
    have hE : ecost S.shape cw S.L ≤
        B * ∑ h ∈ range (S.L + 1), (mult S.shape S.L h : ℝ) ^ 2 * cw h :=
      (ecost_le hcw _).trans (mul_le_mul_of_nonneg_right hTP hsum)
    refine le_trans ?_ hE
    unfold Sched.rootLaw
    rw [FinLaw.E_bind]
    refine (FinLaw.E_mono _ fun T _ => E_cost_le _ cw S.L _).trans (le_of_eq ?_)
    exact FinLaw.E_const _ _
  refine ⟨?_, hwork, ?_, ?_⟩
  · -- rejection
    rw [S.lz_eq_root wt σf _ _ le_rfl
      (fun x _ => if accM (x.2 - ((c : ℝ) : ℂ) • X) then 0 else 1)]
    refine le_trans (le_of_eq ?_) hrej
    rw [FinLaw.P_eq_E]
    refine congrArg _ (funext fun x => ?_)
    simp only [Set.mem_setOf_eq]
    by_cases h : accM (blk (S.dataW σf (S.tabWC wt σf _ x.1) c) S.L (((c : ℝ) : ℂ) • X) x.2 -
      ((c : ℝ) : ℂ) • X)
    · rw [if_pos h, if_neg (fun hx => hx h)]
    · rw [if_neg h, if_pos h]
  · -- the queries: one per trial
    have e : S.lzE wt σf (((c : ℝ) : ℂ) • X) (fun _ _ q => (q : ℝ)) =
        S.lzE wt σf (((c : ℝ) : ℂ) • X) (fun x _ _ => cost cwTr S.L x.1) := by
      rw [S.lz_eq_root wt σf _ _ le_rfl (fun _ q => (q : ℝ)),
        S.lz_eq_root wt σf _ _ le_rfl (fun x _ => cost cwTr S.L x.1)]
      refine congrArg _ (funext fun x => ?_)
      exact nTr_eq_cost S.L x.2
    rw [e]
    exact hwork cwTr fun h => by unfold cwTr; split_ifs <;> norm_num
  · -- consistency and admissible words
    refine LAll.mono _ ?_ (S.lz_supp wt σf _)
    rintro x c' ⟨hx, hc⟩
    have hθ := S.wordsOK_wcOf wt σf hc h0
    exact ⟨hx, hθ, hW _ hθ⟩

end Lazy

end Sched

open Classical in
/-- **The root analysis for the lazy attempt** (the basis-word tests of the compiler in the
description, with the words sampled at their first query). For all large `n`, every choice of word
tests and public data, every contraction `X` and every root test with the gap `[7c/40, c/4]`, the
lazy root attempt at `cX`:

* is rejected with probability at most `e^{−n²}`;
* has expected work at most `4n ∑_h (d/z_h)² cw_h` for every nonnegative work profile `cw`;
* makes at most `4n ∑_h (d/z_h)²` queries in expectation (one per trial);
* on every outcome returns the actual block of its sample for the words of its final cache, and
  these words are an admissible word choice (so the hypotheses of the fixed-error proposition
  hold for them). -/
theorem root_words_lazy {e₀ k : ℕ} (he : 179 ≤ e₀) (hk : 12 ≤ k)
    (hck : 600 * ((e₀ : ℝ) + 41) * cAmp k ≤ 1) :
    ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ (σf : (sched e₀ n).SigmaF) (wt : (sched e₀ n).WordTests (cAmp k))
      (X : Mat (sched e₀ n).shape (sched e₀ n).L), ‖X‖ ≤ 1 →
      ∀ (accM : Mat (sched e₀ n).shape (sched e₀ n).L → Prop) [DecidablePred accM],
      GapTest (7 * cAmp k / 40) (cAmp k / 4) accM →
      (sched e₀ n).lzE wt σf (((cAmp k : ℝ) : ℂ) • X)
          (fun x _ _ => if accM (x.2 - ((cAmp k : ℝ) : ℂ) • X) then 0 else 1) ≤
        Real.exp (-(n : ℝ) ^ 2) ∧
      (∀ cw : ℕ → ℝ, (∀ h, 0 ≤ cw h) →
        (sched e₀ n).lzE wt σf (((cAmp k : ℝ) : ℂ) • X) (fun x _ _ => cost cw (sched e₀ n).L x.1) ≤
          4 * n * ∑ h ∈ range ((sched e₀ n).L + 1),
            (mult (sched e₀ n).shape (sched e₀ n).L h : ℝ) ^ 2 * cw h) ∧
      (sched e₀ n).lzE wt σf (((cAmp k : ℝ) : ℂ) • X) (fun _ _ q => (q : ℝ)) ≤
          4 * n * ∑ h ∈ range ((sched e₀ n).L + 1),
            (mult (sched e₀ n).shape (sched e₀ n).L h : ℝ) ^ 2 * cwTr h ∧
      LAll ((sched e₀ n).wordLaw wt σf)
        (((sched e₀ n).wdata σf (cAmp k)).lawR (sched e₀ n).L (((cAmp k : ℝ) : ℂ) • X))
        (fun _ => none) (fun x c' =>
          x.2 = blk ((sched e₀ n).dataW σf ((sched e₀ n).wcOf σf c') (cAmp k)) (sched e₀ n).L
            (((cAmp k : ℝ) : ℂ) • X) x.1 ∧
          (sched e₀ n).WordsOK σf ((sched e₀ n).wcOf σf c') (cAmp k) ∧
          Hyp ((sched e₀ n).dataW σf ((sched e₀ n).wcOf σf c') (cAmp k))
            ((sched e₀ n).par (cAmp k))) := by
  obtain ⟨n₀, hn₀⟩ := eventually_atTop.1
    ((hypW_eventually he hk hck).and (sched_OK e₀ he))
  refine ⟨n₀, fun n hn σf wt X hX accM _ hT => ?_⟩
  obtain ⟨⟨h0, hW⟩, -, hF⟩ := hn₀ n hn
  exact (sched e₀ n).lazy_root_facts wt σf (h0 σf) (hW σf) (trialProd_sched_le hF) X hX accM hT

end Sec4

end Graded
