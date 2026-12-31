import GradedSynthesis.Algo.ListX

/-!
# Loops without a bound, and the expected numbers of repetitions

In the classical algorithm of Section 8 we repeat a random choice until it passes a test.  We
describe such an algorithm by its truncations, in which each loop has at most `m` repetitions.

* `Runs`, `Continues`: with a larger bound `m` the algorithm continues where the truncation stops,
  so that a run which returns a result is the same for all larger `m`: the same random bits, the
  same result and the same number of bit operations.  The algorithm without a bound is the limit.
* `continues_stagesXL`: this holds for the choice of the bases, the rounding of the leaves and the
  successive corrections.
* `pairSearch`, `pairs_le`: the expected number of pairs of bases we sample for one program is at
  most the right-hand side of Eq. (252).
* `trials`, `trials_le`: for fixed bases we need at most two trials on average to round the leaves.
-/

open Matrix
open scoped Matrix.Norms.L2Operator BigOperators

set_option synthInstance.maxSize 2048

namespace Graded.Paper.RepeatedTrials

open Graded.Algo Graded.Algo.Rnd Graded.Round Graded.Sec5 Graded.Depth

/-! ### Runs -/

section Runs

variable {α β : Type}

/-- **A run**: when its random bits are `cs`, the algorithm returns `a` after `c` bit
operations. -/
def Runs : Rnd α → List Bool → α → ℕ → Prop
  | ret b, cs, a, c => cs = [] ∧ a = b ∧ c = 0
  | coin k, cs, a, c => ∃ b cs', cs = b :: cs' ∧ Runs (k b) cs' a c
  | tick t r, cs, a, c => ∃ c', c = t + c' ∧ Runs r cs a c'

lemma runs_bind : ∀ (r : Rnd α) (k : α → Rnd β) (cs : List Bool) (b : β) (c : ℕ),
    Runs (Rnd.bind r k) cs b c ↔ ∃ cs₁ cs₂ a c₁ c₂, cs = cs₁ ++ cs₂ ∧ c = c₁ + c₂ ∧
      Runs r cs₁ a c₁ ∧ Runs (k a) cs₂ b c₂
  | ret a, k, cs, b, c => by
    constructor
    · intro h
      exact ⟨[], cs, a, 0, c, rfl, (Nat.zero_add c).symm, ⟨rfl, rfl, rfl⟩, h⟩
    · rintro ⟨cs₁, cs₂, a', c₁, c₂, rfl, rfl, ⟨rfl, rfl, rfl⟩, h⟩
      rw [Nat.zero_add]; exact h
  | coin k₀, k, cs, b, c => by
    constructor
    · rintro ⟨x, cs', rfl, h⟩
      obtain ⟨cs₁, cs₂, a, c₁, c₂, rfl, rfl, h1, h2⟩ := (runs_bind (k₀ x) k cs' b c).1 h
      exact ⟨x :: cs₁, cs₂, a, c₁, c₂, rfl, rfl, ⟨x, cs₁, rfl, h1⟩, h2⟩
    · rintro ⟨cs₁, cs₂, a, c₁, c₂, rfl, rfl, ⟨x, cs', rfl, h1⟩, h2⟩
      exact ⟨x, cs' ++ cs₂, rfl,
        (runs_bind (k₀ x) k _ b _).2 ⟨cs', cs₂, a, c₁, c₂, rfl, rfl, h1, h2⟩⟩
  | tick t r, k, cs, b, c => by
    constructor
    · rintro ⟨c', rfl, h⟩
      obtain ⟨cs₁, cs₂, a, c₁, c₂, rfl, rfl, h1, h2⟩ := (runs_bind r k cs b c').1 h
      exact ⟨cs₁, cs₂, a, t + c₁, c₂, rfl, by omega, ⟨c₁, rfl, h1⟩, h2⟩
    · rintro ⟨cs₁, cs₂, a, c₁, c₂, rfl, rfl, ⟨c', rfl, h1⟩, h2⟩
      exact ⟨c' + c₂, by omega, (runs_bind r k _ b _).2 ⟨cs₁, cs₂, a, c', c₂, rfl, rfl, h1, h2⟩⟩

/-- **The second algorithm continues the first**: every run of the first algorithm that returns a
result is also a run of the second, with the same random bits, the same result and the same number
of bit operations. -/
def Continues (r r' : Rnd (Option α)) : Prop :=
  ∀ cs a c, Runs r cs (some a) c → Runs r' cs (some a) c

lemma Continues.refl (r : Rnd (Option α)) : Continues r r := fun _ _ _ h => h

lemma Continues.trans {r r' r'' : Rnd (Option α)} (h : Continues r r') (h' : Continues r' r'') :
    Continues r r'' := fun cs a c hr => h' cs a c (h cs a c hr)

/-- Compositions: a failure in the first part is a failure of the whole algorithm. -/
lemma Continues.bind {r r' : Rnd (Option α)} {k k' : Option α → Rnd (Option β)}
    (hr : Continues r r') (hn : k none = ret none) (hk : ∀ a, Continues (k (some a)) (k' (some a))) :
    Continues (Rnd.bind r k) (Rnd.bind r' k') := by
  intro cs b c h
  obtain ⟨cs₁, cs₂, o, c₁, c₂, rfl, rfl, h1, h2⟩ := (runs_bind r k cs _ c).1 h
  cases o with
  | none =>
    rw [hn] at h2
    exact absurd h2.2.1 (by simp)
  | some a => exact (runs_bind r' k' _ _ _).2 ⟨cs₁, cs₂, some a, c₁, c₂, rfl, rfl, hr _ _ _ h1,
      hk a _ _ _ h2⟩

lemma Continues.tick {r r' : Rnd (Option α)} (h : Continues r r') (t : ℕ) :
    Continues (tick t r) (Rnd.tick t r') := by
  rintro cs a c ⟨c', rfl, h1⟩
  exact ⟨c', rfl, h _ _ _ h1⟩

/-- **One more repetition of a random choice.** -/
lemma continues_retry (d : Rnd β) (acc : β → Bool) : ∀ m : ℕ,
    Continues (retry d acc m) (retry d acc (m + 1))
  | 0 => fun cs a c h => absurd h.2.1 (by simp)
  | m + 1 => by
    intro cs a c h
    obtain ⟨cs₁, cs₂, b, c₁, c₂, rfl, rfl, h1, h2⟩ := (runs_bind d _ cs _ c).1 h
    refine (runs_bind d _ _ _ _).2 ⟨cs₁, cs₂, b, c₁, c₂, rfl, rfl, h1, ?_⟩
    by_cases hb : acc b = true
    · rw [if_pos hb] at h2 ⊢; exact h2
    · rw [if_neg hb] at h2 ⊢; exact continues_retry d acc m _ _ _ h2

/-- Independent parts: if all the parts return a result, so do their continuations. -/
lemma runs_piFin_continues : ∀ (n : ℕ) (rs rs' : Fin n → Rnd (Option β)),
    (∀ i, Continues (rs i) (rs' i)) → ∀ cs f c, Runs (piFin n rs) cs f c →
      (∀ i, (f i).isSome) → Runs (piFin n rs') cs f c
  | 0, _, _, _, _, _, _, h, _ => h
  | n + 1, rs, rs', hrs, cs, f, c, h, hf => by
    obtain ⟨cs₁, cs₂, b, c₁, c₂, rfl, rfl, h1, h2⟩ := (runs_bind _ _ cs _ c).1 h
    obtain ⟨cs₃, cs₄, x, c₃, c₄, rfl, rfl, h3, h4⟩ := (runs_bind _ _ cs₂ _ c₂).1 h2
    obtain ⟨rfl, rfl, rfl⟩ := h4
    have h0 := hf 0
    rw [Fin.cons_zero] at h0
    obtain ⟨b', rfl⟩ := Option.isSome_iff_exists.1 h0
    refine (runs_bind _ _ _ _ _).2 ⟨cs₁, cs₃ ++ [], some b', c₁, c₃ + 0, rfl, rfl, hrs 0 _ _ _ h1,
      (runs_bind _ _ _ _ _).2 ⟨cs₃, [], x, c₃, 0, rfl, rfl, ?_, rfl, rfl, rfl⟩⟩
    refine runs_piFin_continues n _ _ (fun i => hrs i.succ) cs₃ x c₃ h3 fun i => ?_
    have := hf i.succ
    rwa [Fin.cons_succ] at this

lemma runs_piR_continues {ι : Type} [Fintype ι] [Rk ι] (rs rs' : ι → Rnd (Option β))
    (hrs : ∀ i, Continues (rs i) (rs' i)) (cs : List Bool) (f : ι → Option β) (c : ℕ)
    (h : Runs (piR rs) cs f c) (hf : ∀ i, (f i).isSome) : Runs (piR rs') cs f c := by
  obtain ⟨cs₁, cs₂, x, c₁, c₂, rfl, rfl, h1, h2⟩ := (runs_bind _ _ cs _ c).1 h
  obtain ⟨rfl, rfl, rfl⟩ := h2
  refine (runs_bind _ _ _ _ _).2 ⟨cs₁, [], x, c₁, 0, rfl, rfl, ?_, rfl, rfl, rfl⟩
  refine runs_piFin_continues _ _ _ (fun i => hrs _) cs₁ x c₁ h1 fun k => ?_
  have := hf ((Rk.eqvOfCard (α := ι) Rk.card_eq_fintypeCard).symm k)
  simpa using this

end Runs

/-! ### The algorithm of Section 8 -/

section Algorithm

variable {l : ℕ} {hl : 4095 ≤ l} {F : SeedFamily l} {O : XSearch hl F}

/-- **The choice of the bases**: we repeat only the choice for the matrix whose blocks fail the
tests. -/
lemma continues_searchX (O : XSearch hl F) (m : ℕ) : ∀ (h : ℕ) (X : O.T h),
    Continues (searchX O m h X) (searchX O (m + 1) h X)
  | 0, _ => Continues.refl _
  | h + 1, X => by
    refine Continues.bind (continues_retry _ _ m) rfl fun p => ?_
    intro cs a c hr
    obtain ⟨cs₁, cs₂, r, c₁, c₂, rfl, rfl, h1, h2⟩ := (runs_bind _ _ cs _ c).1 hr
    refine (runs_bind _ _ _ _ _).2 ⟨cs₁, cs₂, r, c₁, c₂, rfl, rfl, ?_, h2⟩
    refine runs_piR_continues _ _ (fun c => continues_searchX O m h _) cs₁ r c₁ h1 ?_
    have h3 := h2.2.1
    cases hall : allSomeD r with
    | none => rw [hall] at h3; simp at h3
    | some φ =>
      rw [allSomeD_eq] at hall
      intro i
      rw [allSome_eq_some hall i]; rfl

variable (G : XStage O)

/-- **One program**: when all the bases are fixed, we repeat only the rounding of the leaves. -/
lemma continues_stageX (m : ℕ) (X : O.T (kk l + 1)) :
    Continues (stageX G m X) (stageX G (m + 1) X) :=
  Continues.bind (continues_searchX O m _ X) rfl fun x =>
    Continues.bind (continues_retry (attemptX G x X) (fun p => p.2.1) m) rfl fun _ =>
      Continues.refl _

/-- **The successive corrections.** -/
theorem continues_stagesXL (m : ℕ) : ∀ (P : ℕ) (X : O.T (kk l + 1)),
    Continues (stagesXL G m P X) (stagesXL G (m + 1) P X)
  | 0, _ => Continues.refl _
  | P + 1, X => Continues.bind (continues_stageX G m X) rfl fun p => by
      refine Continues.tick (Continues.bind (k := fun r => ret (Option.map
        (fun x => (p.1, p.2, (G.resid X p.2).val) :: x) r)) (k' := fun r => ret (Option.map
        (fun x => (p.1, p.2, (G.resid X p.2).val) :: x) r))
        (continues_stagesXL m P (G.resid X p.2).val) rfl fun _ => Continues.refl _) _

end Algorithm

/-! ### Numbers of repetitions -/

section Quiet

variable {α β : Type}

/-- The same algorithm, when we do not count the bit operations. -/
def quiet : Rnd α → Rnd α
  | ret a => ret a
  | coin k => coin fun b => quiet (k b)
  | tick _ r => quiet r

lemma ex_quiet : ∀ (r : Rnd α) (f : α → ℝ), ex (quiet r) f = ex r f
  | ret _, _ => rfl
  | coin k, f => by simp only [quiet, ex_coin, ex_quiet]
  | tick _ r, f => ex_quiet r f

lemma ecost_quiet : ∀ r : Rnd α, ecost (quiet r) = 0
  | ret _ => rfl
  | coin k => by simp only [quiet, ecost_coin, ecost_quiet]; norm_num
  | tick _ r => ecost_quiet r

lemma prob_quiet (r : Rnd α) (P : α → Prop) : prob (quiet r) P = prob r P := by
  unfold prob; rw [ex_quiet]

lemma quiet_bind : ∀ (r : Rnd α) (k : α → Rnd β),
    quiet (Rnd.bind r k) = Rnd.bind (quiet r) fun a => quiet (k a)
  | ret _, _ => rfl
  | coin k₀, k => by
    show coin (fun b => quiet (Rnd.bind (k₀ b) k)) = coin fun b => Rnd.bind (quiet (k₀ b)) _
    congr 1; funext b; exact quiet_bind (k₀ b) k
  | tick _ r, k => quiet_bind r k

lemma quiet_retry {d d' : Rnd β} (h : quiet d = quiet d') (acc : β → Bool) : ∀ m : ℕ,
    quiet (retry d acc m) = quiet (retry d' acc m)
  | 0 => rfl
  | m + 1 => by
    simp only [retry, quiet_bind, h]
    congr 1; funext b
    split_ifs
    · rfl
    · exact quiet_retry h acc m

lemma quiet_piFin : ∀ (n : ℕ) (rs rs' : Fin n → Rnd β), (∀ i, quiet (rs i) = quiet (rs' i)) →
    quiet (piFin n rs) = quiet (piFin n rs')
  | 0, _, _, _ => rfl
  | n + 1, rs, rs', h => by
    simp only [piFin, quiet_bind, h 0, quiet_piFin n _ _ fun i => h i.succ]

lemma quiet_piR {ι : Type} [Fintype ι] [Rk ι] (rs rs' : ι → Rnd β)
    (h : ∀ i, quiet (rs i) = quiet (rs' i)) : quiet (piR rs) = quiet (piR rs') := by
  simp only [piR, quiet_bind, quiet_piFin _ _ _ fun k => h _]

/-- One random choice, counted once. -/
def once (r : Rnd α) : Rnd α := tick 1 (quiet r)

lemma quiet_quiet : ∀ r : Rnd α, quiet (quiet r) = quiet r
  | ret _ => rfl
  | coin k => by
    show coin (fun b => quiet (quiet (k b))) = coin fun b => quiet (k b)
    congr 1; funext b; exact quiet_quiet (k b)
  | tick _ r => quiet_quiet r

lemma quiet_once (r : Rnd α) : quiet (once r) = quiet r := quiet_quiet r

lemma ecost_once (r : Rnd α) : ecost (once r) = 1 := by
  simp only [once, ecost_tick, ecost_quiet]; norm_num

lemma prob_once (r : Rnd α) (P : α → Prop) : prob (once r) P = prob r P := prob_quiet r P

end Quiet

section Pairs

variable {l : ℕ} (hl : 4095 ≤ l) (F : SeedFamily l)

/-- **The choice of the bases, where we count only the pairs we sample.** -/
noncomputable def pairSearch (m : ℕ) : (h : ℕ) → Mat (shp l) h → Rnd (Option (STree F h))
  | 0, _ => ret (some ())
  | h + 1, A => Rnd.bind (retry (once (nodeDraw F (fun _ _ _ => 0) h A))
      (fun sd => bdec (NodeOK hl F A sd)) m) fun o => match o with
      | none => ret none
      | some sd => Rnd.bind (piR fun c => pairSearch m h (tgt (alS l) (nodeT hl sd) A c))
          fun ch => ret ((allSome ch).map fun f => (sd, f))

/-- Apart from what we count, this is the same algorithm, whatever the cost of the tests. -/
lemma quiet_pairSearch (tc : ∀ h, Mat (shp l) (h + 1) → SeedPair F h → ℕ) (m : ℕ) :
    ∀ (h : ℕ) (A : Mat (shp l) h), quiet (pairSearch hl F m h A) = quiet (search hl F tc m h A)
  | 0, _ => rfl
  | h + 1, A => by
    have hd : quiet (once (nodeDraw F (fun _ _ _ => 0) h A)) = quiet (nodeDraw F tc h A) := by
      rw [quiet_once]
      simp only [nodeDraw, quiet_bind]
      rfl
    simp only [pairSearch, search, quiet_bind, quiet_retry hd]
    congr 1; funext o
    cases o with
    | none => rfl
    | some sd =>
      simp only [quiet_bind]
      rw [quiet_piR _ _ fun c => quiet_pairSearch tc m h _]

/-- **The expected number of pairs of bases** is at most twice the number of matrices we
subdivide. -/
theorem ecost_pairSearch (hP : SeedProb F hl) (m : ℕ) : ∀ (h : ℕ), h ≤ kk l + 1 →
    ∀ A : Mat (shp l) h, ‖A‖ ≤ aS l h → tau ((shp l).dim h) A ≤ tauS l h →
      ecost (pairSearch hl F m h A) ≤ 2 * (nodes l h : ℝ)
  | 0, _, _, _, _ => by simp [pairSearch, nodes]
  | h + 1, hh, A, hA, hτ => by
    classical
    have hrej := prob_nodeDraw_reject hl F (fun _ _ _ => 0) hP (by omega) A hA hτ
    rw [← prob_once] at hrej
    have h1 := ecost_retry _ _ hrej m
    rw [ecost_once] at h1
    simp only [pairSearch, nodes]
    rw [ecost_bind]
    have h2 : ex (retry (once (nodeDraw F (fun _ _ _ => 0) h A))
        (fun sd => bdec (NodeOK hl F A sd)) m) (fun o => ecost (match o with
          | none => ret none
          | some sd => Rnd.bind (piR fun c => pairSearch hl F m h (tgt (alS l) (nodeT hl sd) A c))
              fun ch => ret ((allSome ch).map fun f => (sd, f)))) ≤
        ((shp l).R h * (shp l).R h : ℕ) * (2 * (nodes l h : ℝ)) := by
      refine ex_le_of_outs _ fun o ho => ?_
      cases o with
      | none => simp only [ecost_ret]; positivity
      | some sd =>
        have hacc := (outs_retry_some _ _ m sd ho).2
        rw [bdec_eq_true] at hacc
        simp only
        rw [ecost_bind]
        simp only [ecost_ret, ex_const, add_zero]
        refine (ecost_piR_le _ fun c => ecost_pairSearch hP m h (by omega) _ (hacc c).1
          (hacc c).2).trans (le_of_eq ?_)
        rw [Fintype.card_prod, Fintype.card_fin]
    push_cast at h2 ⊢
    linarith

/-- The number of matrices we subdivide, depth by depth from the leaves. -/
lemma nodes_eq_sum (l : ℕ) : ∀ h : ℕ, (nodes l h : ℝ) =
    ∑ j ∈ Finset.range h, (((shp l).dim h : ℝ) / (shp l).dim (j + 1)) ^ 2
  | 0 => by simp [nodes]
  | h + 1 => by
    have hd : (0 : ℝ) < (shp l).dim (h + 1) := by exact_mod_cast dim_pos _ _
    rw [Finset.sum_range_succ, div_self hd.ne']
    simp only [nodes]
    push_cast
    rw [nodes_eq_sum l h, Finset.mul_sum, one_pow, add_comm]
    congr 1
    refine Finset.sum_congr rfl fun j _ => ?_
    have e : ((shp l).dim (h + 1) : ℝ) = (shp l).R h * (shp l).dim h := by
      exact_mod_cast (rfl : (shp l).dim (h + 1) = (shp l).R h * (shp l).dim h)
    rw [e]; ring

/-- The dimension `z_ℓ` of the matrices at depth `ℓ`. -/
def zdim (l ℓ : ℕ) : ℕ := (shp l).dim (kk l + 1 - ℓ)

/-- **Eq. (252)**: for a target `A` with `‖A‖ ≤ c`, the expected number of pairs of bases
we sample for one program is at most `2 ∑_{ℓ=0}^{k} (d/z_ℓ)² ≤ 2 (k + 1) (d/z_k)²`, `d = 2^l`, for
every number `m` of repetitions we allow. -/
theorem pairs_le (hP : SeedProb F hl) (m : ℕ) {A : Mat (shp l) (kk l + 1)}
    (hA : ‖A‖ ≤ 2⁻¹ ^ 10) :
    ecost (pairSearch hl F m (kk l + 1) A) ≤
        2 * ∑ ℓ ∈ Finset.range (kk l + 1), (((2 ^ l : ℕ) : ℝ) / zdim l ℓ) ^ 2 ∧
      2 * ∑ ℓ ∈ Finset.range (kk l + 1), (((2 ^ l : ℕ) : ℝ) / zdim l ℓ) ^ 2 ≤
        2 * ((kk l : ℝ) + 1) * (((2 ^ l : ℕ) : ℝ) / zdim l (kk l)) ^ 2 := by
  constructor
  · obtain ⟨h1, h2⟩ := env_root hA
    refine (ecost_pairSearch hl F hP m (kk l + 1) le_rfl A h1 h2).trans (le_of_eq ?_)
    rw [nodes_eq_sum, ← Finset.sum_range_reflect, X.dim_root hl]
    congr 1
    refine Finset.sum_congr rfl fun ℓ hℓ => ?_
    have := Finset.mem_range.1 hℓ
    rw [zdim, show kk l + 1 - 1 - ℓ + 1 = kk l + 1 - ℓ by omega]
  · have hz : ∀ ℓ ∈ Finset.range (kk l + 1), (((2 ^ l : ℕ) : ℝ) / zdim l ℓ) ^ 2 ≤
        (((2 ^ l : ℕ) : ℝ) / zdim l (kk l)) ^ 2 := fun ℓ hℓ => by
      have hr := Finset.mem_range.1 hℓ
      have h1 : zdim l (kk l) ≤ zdim l ℓ := X.dim_mono (shp l) (by omega)
      have h2 : (0 : ℝ) < zdim l (kk l) := by exact_mod_cast dim_pos _ _
      have h3 : (zdim l (kk l) : ℝ) ≤ zdim l ℓ := by exact_mod_cast h1
      have h4 : ((2 ^ l : ℕ) : ℝ) / zdim l ℓ ≤ ((2 ^ l : ℕ) : ℝ) / zdim l (kk l) :=
        div_le_div_of_nonneg_left (Nat.cast_nonneg _) h2 h3
      exact pow_le_pow_left₀ (by positivity) h4 2
    have h := Finset.sum_le_sum hz
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at h
    push_cast at h ⊢
    linarith

/-- **The rounding of the leaves for fixed bases, where we count only the trials.** -/
noncomputable def trials (m : ℕ) (S : STree F (kk l + 1)) (A : Mat (shp l) (kk l + 1)) :
    Rnd (Option (Om (shp l) (kk l + 1))) :=
  retry (once (attempt hl F (fun _ _ _ => 0) S A)) (fun ω => bdec (RootOK hl F S A ω)) m

/-- Apart from what we count, this is the same algorithm, whatever the cost of one trial. -/
lemma quiet_trials (ac : STree F (kk l + 1) → Mat (shp l) (kk l + 1) → Om (shp l) (kk l + 1) → ℕ)
    (m : ℕ) (S : STree F (kk l + 1)) (A : Mat (shp l) (kk l + 1)) :
    quiet (trials hl F m S A) = quiet (rootLoop hl F ac m S A) := by
  refine quiet_retry ?_ _ m
  rw [quiet_once]
  simp only [attempt, quiet_bind]
  rfl

/-- **At most two trials on average**: for every choice of bases passing the tests at all the
subdivisions, we need at most two independent trials on average to round all the leaves. -/
theorem trials_le {S : STree F (kk l + 1)} {A : Mat (shp l) (kk l + 1)} {τ : ℕ}
    (hF : Fixed (alS l) (aS l) (kk l + 1) (basesT hl _ S) A)
    (hτ : LeafTau (alS l) (2 * lamS l 0) (kk l + 1) (basesT hl _ S) A)
    (hD : DyL (gS l) τ (kk l + 1) (basesT hl _ S) A) (m : ℕ) :
    ecost (trials hl F m S A) ≤ 2 := by
  have hrej := attempt_reject hl F (fun _ _ _ => 0) hF hτ hD
  rw [← prob_once] at hrej
  have h := ecost_retry _ _ hrej m
  rw [ecost_once, mul_one] at h
  exact h

end Pairs

end Graded.Paper.RepeatedTrials
