import GradedSynthesis.Algo.Rnd
import GradedSynthesis.Algo.XRank
import GradedSynthesis.Walsh.Balance

/-!
# The basis search (Section 8.1)

The compiler chooses the bases from the root downwards. At an internal node at height `h + 1`
with prescribed target `A` it draws fresh independent seed pairs until one passes the compiler's
local tests (`NodeOK`): the absolute envelopes (100)–(101) of all cell targets
`T_c = α⁻¹ (V A W†)_c`, `‖T_c‖ ≤ a_h` and `τ(T_c) ≤ τ_h`; then it proceeds to the cell targets.
Each draw is charged the bit cost `tc h A sd` of computing the words, the cell targets and the two
exact tests (`Algo/NormTest.lean`); the coins are charged one operation each.

* `search tc m h A`: the search below a node, with at most `m` draws per node.
* `search_sound`: **every returned tree passes the compiler's tests**: unitary bases, the operator
  envelopes at every internal node (`Round.Fixed`) and the leaf Frobenius envelope
  (`Round.LeafTau`), for a target within the envelopes. No probability enters.
* `search_fail`: when independent seed pairs pass with probability at least `1/2` at every node
  within the envelopes (`Round.SeedProb`), some node uses up its `m` draws with probability at
  most `nodes h · 2^{−m}`.
* `search_ecost`: the expected cost is at most `searchB T h`, where `T h` bounds the charge of one
  draw at height `h + 1`: two expected draws per node (`Rnd.ecost_retry`). The bound holds for
  every cap and conditionally on each target: the cell targets are random through the accepted
  seeds, and no independence between targets is used.
-/

open Matrix
open scoped Matrix.Norms.L2Operator

set_option synthInstance.maxSize 2048

namespace Graded

namespace Algo

open Rnd

/-! ### Products of options -/

/-- All entries are present. -/
noncomputable def allSome {ι β : Type} (f : ι → Option β) : Option (ι → β) := by
  classical exact if h : ∀ i, (f i).isSome then some fun i => (f i).get (h i) else none

lemma allSome_eq_some {ι β : Type} {f : ι → Option β} {g : ι → β} (h : allSome f = some g) :
    ∀ i, f i = some (g i) := by
  classical
  by_cases hs : ∀ i, (f i).isSome
  · have e : allSome f = some fun i => (f i).get (hs i) := by
      unfold allSome; rw [dif_pos hs]
    rw [e, Option.some.injEq] at h
    subst h
    intro i
    exact (Option.some_get (hs i)).symm
  · have e : allSome f = none := by
      unfold allSome; rw [dif_neg hs]
    rw [e] at h
    cases h

lemma allSome_eq_none {ι β : Type} {f : ι → Option β} (h : allSome f = none) : ∃ i, f i = none := by
  classical
  by_cases hs : ∀ i, (f i).isSome
  · have e : allSome f = some fun i => (f i).get (hs i) := by
      unfold allSome; rw [dif_pos hs]
    rw [e] at h
    cases h
  · push Not at hs
    obtain ⟨i, hi⟩ := hs
    exact ⟨i, Option.not_isSome_iff_eq_none.1 hi⟩

/-- A classical decision. -/
noncomputable def bdec (P : Prop) : Bool := @decide P (Classical.propDecidable P)

@[simp] lemma bdec_eq_true {P : Prop} : bdec P = true ↔ P := by
  unfold bdec; exact @decide_eq_true_iff P (Classical.propDecidable P)

@[simp] lemma bdec_eq_false {P : Prop} : bdec P = false ↔ ¬ P := by
  unfold bdec; exact @decide_eq_false_iff_not P (Classical.propDecidable P)

/-! ### Independent products: outputs and failures -/

namespace Rnd

variable {β : Type}

lemma outs_piFin : ∀ (n : ℕ) (rs : Fin n → Rnd β) (f : Fin n → β),
    Outs (piFin n rs) f → ∀ i, Outs (rs i) (f i)
  | 0, _, _, _ => fun i => i.elim0
  | n + 1, rs, f, h => by
    simp only [piFin] at h
    rw [outs_bind] at h
    obtain ⟨b, hb, h2⟩ := h
    rw [outs_bind] at h2
    obtain ⟨x, hx, h3⟩ := h2
    rw [outs_ret] at h3
    subst h3
    intro i
    refine Fin.cases ?_ (fun j => ?_) i
    · simpa using hb
    · simpa using outs_piFin n (fun i => rs i.succ) x hx j

lemma outs_piR {ι : Type} [Fintype ι] [Rk ι] (rs : ι → Rnd β) (f : ι → β) (h : Outs (piR rs) f) :
    ∀ i, Outs (rs i) (f i) := by
  unfold piR at h
  rw [outs_bind] at h
  obtain ⟨x, hx, h2⟩ := h
  rw [outs_ret] at h2
  subst h2
  intro i
  have := outs_piFin _ _ x hx (Rk.eqvOfCard (α := ι) Rk.card_eq_fintypeCard i)
  simpa using this

lemma prob_piFin_exists_le : ∀ (n : ℕ) (rs : Fin n → Rnd β) (P : Fin n → β → Prop),
    prob (piFin n rs) (fun f => ∃ i, P i (f i)) ≤ ∑ i, prob (rs i) (P i)
  | 0, rs, P => by
    simp only [piFin, Finset.univ_eq_empty, Finset.sum_empty]
    rw [prob_eq_zero_of]
    intro a _ ⟨i, _⟩
    exact i.elim0
  | n + 1, rs, P => by
    classical
    have ih := prob_piFin_exists_le n (fun i => rs i.succ) (fun i => P i.succ)
    simp only [piFin]
    rw [prob_bind, Fin.sum_univ_succ]
    have h1 : ∀ b, prob (bind (piFin n fun i => rs i.succ) fun x => ret (Fin.cons b x))
        (fun f => ∃ i, P i (f i)) ≤
        (if P 0 b then 1 else 0) + ∑ i : Fin n, prob (rs i.succ) (P i.succ) := by
      intro b
      rw [prob_bind]
      calc ex (piFin n fun i => rs i.succ) (fun x => prob (ret (Fin.cons b x : Fin (n + 1) → β))
            (fun f => ∃ i, P i (f i)))
          ≤ ex (piFin n fun i => rs i.succ) (fun x => (if P 0 b then 1 else 0) +
              (if ∃ i : Fin n, P i.succ (x i) then 1 else 0)) := by
            refine ex_mono _ fun x _ => ?_
            rw [prob_eq]
            simp only [ex_ret]
            by_cases hb : P 0 b
            · simp only [if_pos hb]
              split_ifs <;> norm_num
            · simp only [if_neg hb, zero_add]
              by_cases hx : ∃ i : Fin n, P i.succ (x i)
              · rw [if_pos hx]; split_ifs <;> norm_num
              · rw [if_neg hx]
                have : ¬ ∃ i : Fin (n + 1), P i ((Fin.cons b x : Fin (n + 1) → β) i) := by
                  rintro ⟨i, hi⟩
                  refine Fin.cases (fun h0 => hb (by simpa using h0))
                    (fun j hj => hx ⟨j, by simpa using hj⟩) i hi
                rw [if_neg this]
        _ = (if P 0 b then 1 else 0) +
            prob (piFin n fun i => rs i.succ) (fun x => ∃ i : Fin n, P i.succ (x i)) := by
            rw [ex_add, ex_const, prob_eq]
        _ ≤ (if P 0 b then 1 else 0) + ∑ i : Fin n, prob (rs i.succ) (P i.succ) := by
            linarith [ih]
    calc ex (rs 0) (fun b => prob (bind (piFin n fun i => rs i.succ)
          fun x => ret (Fin.cons b x)) (fun f => ∃ i, P i (f i)))
        ≤ ex (rs 0) (fun b => (if P 0 b then 1 else 0) +
            ∑ i : Fin n, prob (rs i.succ) (P i.succ)) := ex_mono _ fun b _ => h1 b
      _ = prob (rs 0) (P 0) + ∑ i : Fin n, prob (rs i.succ) (P i.succ) := by
          rw [ex_add, ex_const, prob_eq]

lemma prob_piR_exists_le {ι : Type} [Fintype ι] [Rk ι] (rs : ι → Rnd β) (P : ι → β → Prop) :
    prob (piR rs) (fun f => ∃ i, P i (f i)) ≤ ∑ i, prob (rs i) (P i) := by
  classical
  set e := Rk.eqvOfCard (α := ι) Rk.card_eq_fintypeCard
  unfold piR
  rw [prob_bind]
  have h := prob_piFin_exists_le (Fintype.card ι) (fun k => rs (e.symm k))
    (fun k => P (e.symm k))
  have e1 : ex (piFin (Fintype.card ι) fun k => rs (e.symm k))
      (fun x => prob (ret fun j => x (e j)) (fun f => ∃ i, P i (f i))) =
      prob (piFin (Fintype.card ι) fun k => rs (e.symm k)) (fun x => ∃ k, P (e.symm k) (x k)) := by
    rw [prob_eq]
    congr 1
    funext x
    rw [prob_eq]
    simp only [ex_ret]
    have : (∃ i, P i (x (e i))) ↔ ∃ k, P (e.symm k) (x k) :=
      ⟨fun ⟨i, hi⟩ => ⟨e i, by simpa using hi⟩, fun ⟨k, hk⟩ => ⟨e.symm k, by simpa using hk⟩⟩
    by_cases hx : ∃ k, P (e.symm k) (x k)
    · rw [if_pos (this.2 hx), if_pos hx]
    · rw [if_neg (fun h' => hx (this.1 h')), if_neg hx]
  rw [e1]
  refine h.trans (le_of_eq ?_)
  exact Fintype.sum_equiv e.symm _ _ fun k => rfl

end Rnd

/-! ### The search -/

section Search

variable {l : ℕ} (hl : 4095 ≤ l) (F : Round.SeedFamily l)

open Round Sec5

/-- **The compiler's local test at a node** at height `h + 1` for the seed pair `sd`: the absolute
envelopes (100)–(101) of all cell targets. -/
def NodeOK {h : ℕ} (A : Mat (shp l) (h + 1)) (sd : SeedPair F h) : Prop :=
  ∀ c, ‖tgt (alS l) (nodeT hl sd) A c‖ ≤ aS l h ∧
    tau ((shp l).dim h) (tgt (alS l) (nodeT hl sd) A c) ≤ tauS l h

/-- One draw at a node: a fresh independent seed pair, charged the cost `tc h A sd` of its tests. -/
noncomputable def nodeDraw (tc : ∀ h, Mat (shp l) (h + 1) → SeedPair F h → ℕ) (h : ℕ)
    (A : Mat (shp l) (h + 1)) : Rnd (SeedPair F h) :=
  Rnd.bind (Rnd.pairR (Rnd.bitsR (F.r h)) (Rnd.bitsR (F.r h))) fun sd =>
    Rnd.tick (tc h A sd) (Rnd.ret sd)

/-- **The basis search below a node** at height `h` with target `A`, with at most `m` draws per
node. -/
noncomputable def search (tc : ∀ h, Mat (shp l) (h + 1) → SeedPair F h → ℕ) (m : ℕ) :
    (h : ℕ) → Mat (shp l) h → Rnd (Option (STree F h))
  | 0, _ => Rnd.ret (some ())
  | h + 1, A => Rnd.bind (Rnd.retry (nodeDraw F tc h A) (fun sd => bdec (NodeOK hl F A sd)) m)
      fun o => match o with
      | none => Rnd.ret none
      | some sd => Rnd.bind (Rnd.piR fun c => search tc m h (tgt (alS l) (nodeT hl sd) A c))
          fun ch => Rnd.ret ((allSome ch).map fun f => (sd, f))

variable (tc : ∀ h, Mat (shp l) (h + 1) → SeedPair F h → ℕ) (m : ℕ)

lemma outs_search_succ {h : ℕ} {A : Mat (shp l) (h + 1)} {S : STree F (h + 1)}
    (hS : Rnd.Outs (search hl F tc m (h + 1) A) (some S)) :
    NodeOK hl F A S.1 ∧
      ∀ c, Rnd.Outs (search hl F tc m h (tgt (alS l) (nodeT hl S.1) A c)) (some (S.2 c)) := by
  simp only [search] at hS
  rw [Rnd.outs_bind] at hS
  obtain ⟨o, ho, h2⟩ := hS
  cases o with
  | none => simp at h2
  | some sd =>
    simp only at h2
    rw [Rnd.outs_bind] at h2
    obtain ⟨ch, hch, h3⟩ := h2
    rw [Rnd.outs_ret] at h3
    have hacc := (Rnd.outs_retry_some _ _ m sd ho).2
    rw [bdec_eq_true] at hacc
    cases hall : allSome ch with
    | none => rw [hall] at h3; simp at h3
    | some f =>
      rw [hall] at h3
      simp only [Option.map_some, Option.some.injEq] at h3
      subst h3
      refine ⟨hacc, fun c => ?_⟩
      have := Rnd.outs_piR _ ch hch c
      rwa [allSome_eq_some hall c] at this

/-- **Every returned tree passes the compiler's tests** (unitary bases, operator envelopes at the
internal nodes, Frobenius envelope at the leaves), for a target within the envelopes. -/
theorem search_sound : ∀ (h : ℕ) (A : Mat (shp l) h) (S : STree F h),
    ‖A‖ ≤ aS l h → tau ((shp l).dim h) A ≤ tauS l h →
    Rnd.Outs (search hl F tc m h A) (some S) →
      Fixed (alS l) (aS l) h (basesT hl h S) A ∧ LeafTau (alS l) (tauS l 0) h (basesT hl h S) A
  | 0, _, _, _, hτ, _ => ⟨trivial, hτ⟩
  | h + 1, A, S, hA, _, hS => by
    obtain ⟨hok, hch⟩ := outs_search_succ hl F tc m hS
    have hk := fun c => search_sound h _ (S.2 c) (hok c).1 (hok c).2 (hch c)
    exact ⟨⟨toIx_unitary' hl (F.V_mem h S.1.1), toIx_unitary' hl (F.V_mem h S.1.2), hA,
      fun c => (hk c).1⟩, fun c => (hk c).2⟩

/-- The number of internal nodes below height `h`. -/
def nodes (l : ℕ) : ℕ → ℕ
  | 0 => 0
  | h + 1 => 1 + (shp l).R h * (shp l).R h * nodes l h

lemma prob_nodeDraw_reject (hP : SeedProb F hl) {h : ℕ} (hh : h < Depth.kk l + 1)
    (A : Mat (shp l) (h + 1)) (hA : ‖A‖ ≤ aS l (h + 1))
    (hτ : tau ((shp l).dim (h + 1)) A ≤ tauS l (h + 1)) :
    Rnd.prob (nodeDraw F tc h A) (fun sd => bdec (NodeOK hl F A sd) = false) ≤ 1 / 2 := by
  classical
  have hlaw := Rnd.hasLaw_pair (Rnd.hasLaw_bitsR (F.r h)) (Rnd.hasLaw_bitsR (F.r h))
  have e1 : Rnd.prob (nodeDraw F tc h A) (fun sd => bdec (NodeOK hl F A sd) = false) =
      Rnd.prob (Rnd.pairR (Rnd.bitsR (F.r h)) (Rnd.bitsR (F.r h)))
        (fun sd => ¬ NodeOK hl F A sd) := by
    unfold nodeDraw
    rw [Rnd.prob_bind, Rnd.prob_eq]
    congr 1
    funext sd
    rw [Rnd.prob_eq]
    simp only [Rnd.ex_tick, Rnd.ex_ret, bdec_eq_false]
  rw [e1, hlaw.prob]
  have hp := absLocalProb F hl hP h hh A hA hτ
  have hc := P_add_compl ((bitsLaw (F.r h)).prod (bitsLaw (F.r h)))
    {sd : SeedPair F h | ∀ c, ‖tgt (alS l) (nodeT hl sd) A c‖ ≤ aS l h ∧
        tau ((shp l).dim h) (tgt (alS l) (nodeT hl sd) A c) ≤ tauS l h}
  have e2 : {sd : SeedPair F h | ¬ NodeOK hl F A sd} =
      {sd : SeedPair F h | ∀ c, ‖tgt (alS l) (nodeT hl sd) A c‖ ≤ aS l h ∧
        tau ((shp l).dim h) (tgt (alS l) (nodeT hl sd) A c) ≤ tauS l h}ᶜ := by
    ext sd; simp [NodeOK]
  rw [e2]
  linarith

/-- **The search fails with probability at most `nodes h · 2^{−m}`.** -/
theorem search_fail (hP : SeedProb F hl) : ∀ (h : ℕ), h ≤ Depth.kk l + 1 → ∀ A : Mat (shp l) h,
    ‖A‖ ≤ aS l h → tau ((shp l).dim h) A ≤ tauS l h →
    Rnd.prob (search hl F tc m h A) (fun o => o = none) ≤ nodes l h * (1 / 2) ^ m
  | 0, _, _, _, _ => by
    simp only [search, nodes, Nat.cast_zero, zero_mul]
    rw [Rnd.prob_eq_zero_of]
    intro a ha; rw [Rnd.outs_ret] at ha; subst ha; simp
  | h + 1, hh, A, hA, hτ => by
    classical
    simp only [search]
    have hrej := prob_nodeDraw_reject hl F tc hP (by omega) A hA hτ
    have hn0 : (0 : ℝ) ≤ ((shp l).R h * (shp l).R h * nodes l h : ℕ) * (1 / 2) ^ m := by
      positivity
    refine (Rnd.prob_bind_le _ _ _ (fun o => o = none) hn0
      (Rnd.prob_retry_none _ _ hrej m) ?_).trans ?_
    · intro o ho hne
      cases o with
      | none => exact absurd rfl hne
      | some sd =>
        simp only
        have hacc := (Rnd.outs_retry_some _ _ m sd ho).2
        rw [bdec_eq_true] at hacc
        rw [Rnd.prob_bind]
        have h1 : Rnd.ex (Rnd.piR fun c => search hl F tc m h (tgt (alS l) (nodeT hl sd) A c))
            (fun ch => Rnd.prob (Rnd.ret ((allSome ch).map fun f => (sd, f))) (fun o => o = none)) ≤
            Rnd.prob (Rnd.piR fun c => search hl F tc m h (tgt (alS l) (nodeT hl sd) A c))
              (fun ch => ∃ c, ch c = none) := by
          rw [Rnd.prob_eq]
          refine Rnd.ex_mono _ fun ch _ => ?_
          rw [Rnd.prob_eq]
          simp only [Rnd.ex_ret]
          by_cases hn : ∃ c, ch c = none
          · rw [if_pos hn]; split_ifs <;> norm_num
          · rw [if_neg hn]
            have : allSome ch ≠ none := fun h' => hn (allSome_eq_none h')
            obtain ⟨f, hf⟩ := Option.ne_none_iff_exists'.1 this
            rw [hf]
            simp
        refine h1.trans ((Rnd.prob_piR_exists_le _ (fun _ o => o = none)).trans ?_)
        calc ∑ c : Cell (shp l) h,
              Rnd.prob (search hl F tc m h (tgt (alS l) (nodeT hl sd) A c)) (fun o => o = none)
            ≤ ∑ _c : Cell (shp l) h, (nodes l h : ℝ) * (1 / 2) ^ m :=
              Finset.sum_le_sum fun c _ => search_fail hP h (by omega) _ (hacc c).1 (hacc c).2
          _ = ((shp l).R h * (shp l).R h * nodes l h : ℕ) * (1 / 2) ^ m := by
              rw [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin,
                nsmul_eq_mul]
              push_cast
              ring
    · simp only [nodes]
      push_cast
      ring_nf
      exact le_refl _

/-- The bound on the expected cost of the search: two expected draws per node. -/
def searchB (l : ℕ) (r : ℕ → ℕ) (T : ℕ → ℝ) : ℕ → ℝ
  | 0 => 0
  | h + 1 => 2 * (2 * r h + T h) + ((shp l).R h * (shp l).R h : ℕ) * searchB l r T h

lemma searchB_nonneg (l : ℕ) (r : ℕ → ℕ) {T : ℕ → ℝ} (hT : ∀ h, 0 ≤ T h) :
    ∀ h, 0 ≤ searchB l r T h
  | 0 => le_rfl
  | h + 1 => by
    simp only [searchB]
    have := searchB_nonneg l r hT h
    have := hT h
    positivity

/-- **The expected cost of the search** is at most `searchB`, for an admissibility predicate on
the targets (envelopes and size bounds) that the accepted seeds pass on to the cell targets, and
a bound `T h` on the charge of one draw at height `h + 1` for every admissible target. -/
theorem search_ecost (hP : SeedProb F hl) (Adm : ∀ h, Mat (shp l) h → Prop)
    (hAenv : ∀ h A, Adm h A → ‖A‖ ≤ aS l h ∧ tau ((shp l).dim h) A ≤ tauS l h)
    (hAch : ∀ h (A : Mat (shp l) (h + 1)) (sd : SeedPair F h), Adm (h + 1) A →
      NodeOK hl F A sd → ∀ c, Adm h (tgt (alS l) (nodeT hl sd) A c))
    (T : ℕ → ℝ) (hT0 : ∀ h, 0 ≤ T h)
    (hT : ∀ h (A : Mat (shp l) (h + 1)) (sd : SeedPair F h), Adm (h + 1) A → (tc h A sd : ℝ) ≤ T h) :
    ∀ (h : ℕ), h ≤ Depth.kk l + 1 → ∀ A : Mat (shp l) h, Adm h A →
      Rnd.ecost (search hl F tc m h A) ≤ searchB l F.r T h
  | 0, _, _, _ => by simp [search, searchB]
  | h + 1, hh, A, hA => by
    classical
    simp only [search, searchB]
    obtain ⟨hAn, hAτ⟩ := hAenv _ A hA
    have hrej := prob_nodeDraw_reject hl F tc hP (by omega) A hAn hAτ
    rw [Rnd.ecost_bind]
    have hdraw : Rnd.ecost (nodeDraw F tc h A) ≤ 2 * F.r h + T h := by
      unfold nodeDraw
      rw [Rnd.ecost_bind, Rnd.ecost_pair, Rnd.ecost_bitsR]
      have : Rnd.ex (Rnd.pairR (Rnd.bitsR (F.r h)) (Rnd.bitsR (F.r h)))
          (fun sd => Rnd.ecost (Rnd.tick (tc h A sd) (Rnd.ret sd))) ≤ T h := by
        refine Rnd.ex_le_of_outs _ fun sd _ => ?_
        simp only [Rnd.ecost_tick, Rnd.ecost_ret, add_zero]
        exact hT h A sd hA
      linarith
    have hretry := Rnd.ecost_retry _ _ hrej m
    have hrest : Rnd.ex (Rnd.retry (nodeDraw F tc h A) (fun sd => bdec (NodeOK hl F A sd)) m)
        (fun o => Rnd.ecost (match o with
          | none => Rnd.ret none
          | some sd => Rnd.bind (Rnd.piR fun c => search hl F tc m h (tgt (alS l) (nodeT hl sd) A c))
              fun ch => Rnd.ret ((allSome ch).map fun f => (sd, f)))) ≤
        ((shp l).R h * (shp l).R h : ℕ) * searchB l F.r T h := by
      refine Rnd.ex_le_of_outs _ fun o ho => ?_
      have hB0 := searchB_nonneg l F.r hT0 h
      cases o with
      | none => simp only [Rnd.ecost_ret]; positivity
      | some sd =>
        simp only
        have hacc := (Rnd.outs_retry_some _ _ m sd ho).2
        rw [bdec_eq_true] at hacc
        rw [Rnd.ecost_bind]
        simp only [Rnd.ecost_ret, Rnd.ex_const, add_zero]
        refine (Rnd.ecost_piR_le _ fun c => search_ecost hP Adm hAenv hAch T hT0 hT h (by omega)
          _ (hAch h A sd hA hacc c)).trans (le_of_eq ?_)
        rw [Fintype.card_prod, Fintype.card_fin]
    linarith

end Search

end Algo

end Graded
