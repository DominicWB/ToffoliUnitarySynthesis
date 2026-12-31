import GradedSynthesis.Bank.Benes

/-!
# The routing checker: bipartite matching by augmenting paths (Lemma 6.2 and Appendix C)

The tested property of a destination list (`Router.Asg`) is a choice of one of three links for
every destination with pairwise distinct neighbours: a matching of the destinations into the
intermediate positions. The compiler decides it by bipartite matching. This file implements the
matching (computable, `Matching.solve`) and proves that it **succeeds exactly when the tested
property holds** and that it returns a valid choice of links.

The algorithm keeps a partial assignment `mt` (the link of every matched destination; matched
destinations use distinct positions, `Valid`) and matches the destinations `0, 1, …, h − 1` in
turn (`runFrom`). To match `j` (`augment`):

1. `reach mt j`: the destinations reachable from `j` by alternating paths, computed in `h` rounds
   (`reachT`), each adding the owners of the neighbours (`owner`, `nbrOwners`); it is closed
   (`stepR_reach`);
2. `freeEnd`: a reachable destination with a link to an unowned position;
3. if there is one, the alternating path back to `j` (`rpath`, following predecessors at
   strictly smaller levels `lev`), and the reassignment along it (`upd`); otherwise the
   matching fails.

**Correctness.** `valid_upd`: the reassignment along a chain is a valid partial assignment that
matches `j` and keeps every matched destination matched. `not_asg_of_blocked`: if no reachable
destination has a link to an unowned position, every neighbour of the reachable set `R` is owned
by a destination of `R` other than `j`, so the neighbours of `R` are at most `|R| − 1` and no
choice of links is injective on `R` (pigeonhole; no subset enumeration). Hence
**`solve_isSome_iff`**: `solve` succeeds iff an injective choice of links exists, and
**`solve_spec`**: the returned links are injective.

**Cost model** (`augOps`, `solveOps`): the elementary operations of the implementation, every
scan counted in full (comparisons of positions and indices, table reads and writes):
`solveOps h ≤ 30 (h + 1)^4`.
-/

open Finset

namespace Graded

namespace Bank

set_option linter.unusedSectionVars false

namespace Matching

variable {h : ℕ} {P : Type} [DecidableEq P] (adj : Fin h → Fin 3 → P)

/-! ### Partial assignments and owners -/

/-- A partial assignment: the link of every matched destination. -/
abbrev PM (h : ℕ) : Type := Fin h → Option (Fin 3)

/-- **Validity**: matched destinations use pairwise distinct positions. -/
def Valid (mt : PM h) : Prop :=
  ∀ u v lu lv, mt u = some lu → mt v = some lv → adj u lu = adj v lv → u = v

/-- `u` is matched at the position `p`. -/
def isOwner (mt : PM h) (p : P) (u : Fin h) : Bool :=
  match mt u with
  | some l => decide (adj u l = p)
  | none => false

lemma isOwner_iff {mt : PM h} {p : P} {u : Fin h} :
    isOwner adj mt p u = true ↔ ∃ l, mt u = some l ∧ adj u l = p := by
  unfold isOwner
  cases mt u with
  | none => simp
  | some l => simp

/-- **The owner of a position**: the first destination matched at it. -/
def owner (mt : PM h) (p : P) : Option (Fin h) :=
  (List.finRange h).find? (isOwner adj mt p)

lemma owner_some {mt : PM h} {p : P} {u : Fin h} (hu : owner adj mt p = some u) :
    ∃ l, mt u = some l ∧ adj u l = p :=
  (isOwner_iff adj).1 (List.find?_some hu)

lemma owner_none {mt : PM h} {p : P} (hp : owner adj mt p = none) {u : Fin h} {l : Fin 3}
    (hu : mt u = some l) : adj u l ≠ p := by
  intro he
  have := List.find?_eq_none.1 hp u (List.mem_finRange u)
  exact this ((isOwner_iff adj).2 ⟨l, hu, he⟩)

lemma owner_eq {mt : PM h} (hv : Valid adj mt) {u : Fin h} {l : Fin 3} (hu : mt u = some l) :
    owner adj mt (adj u l) = some u := by
  cases hw : owner adj mt (adj u l) with
  | none => exact absurd rfl (owner_none adj hw hu)
  | some w =>
    obtain ⟨l', hw', he⟩ := owner_some adj hw
    rw [hv w u l' l hw' hu he]

lemma owner_matched {mt : PM h} {p : P} {u : Fin h} (hu : owner adj mt p = some u) :
    mt u ≠ none := by
  obtain ⟨l, hl, -⟩ := owner_some adj hu
  rw [hl]; exact Option.some_ne_none l

/-! ### Alternating reachability -/

/-- The owners of the neighbours of `u`. -/
def nbrOwners (mt : PM h) (u : Fin h) : Finset (Fin h) :=
  Finset.univ.biUnion fun l : Fin 3 => (owner adj mt (adj u l)).toFinset

lemma mem_nbrOwners {mt : PM h} {u w : Fin h} :
    w ∈ nbrOwners adj mt u ↔ ∃ l, owner adj mt (adj u l) = some w := by
  simp [nbrOwners]

/-- One round of alternating reachability: add the owners of the neighbours. -/
def stepR (mt : PM h) (S : Finset (Fin h)) : Finset (Fin h) :=
  S ∪ S.biUnion (nbrOwners adj mt)

/-- The destinations reachable from `j` in at most `t` rounds. -/
def reachT (mt : PM h) (j : Fin h) : ℕ → Finset (Fin h)
  | 0 => {j}
  | t + 1 => stepR adj mt (reachT mt j t)

/-- **The alternating reachability set of `j`** (`h` rounds suffice, `stepR_reach`). -/
def reach (mt : PM h) (j : Fin h) : Finset (Fin h) := reachT adj mt j h

variable {adj}

lemma subset_stepR {mt : PM h} (S : Finset (Fin h)) : S ⊆ stepR adj mt S :=
  Finset.subset_union_left

lemma reachT_mono {mt : PM h} {j : Fin h} {s t : ℕ} (hst : s ≤ t) :
    reachT adj mt j s ⊆ reachT adj mt j t := by
  induction hst with
  | refl => exact le_rfl
  | step _ ih => exact ih.trans (subset_stepR _)

lemma mem_reachT_zero {mt : PM h} {j : Fin h} (t : ℕ) : j ∈ reachT adj mt j t :=
  reachT_mono (Nat.zero_le t) (Finset.mem_singleton_self j)

lemma mem_reach_self {mt : PM h} {j : Fin h} : j ∈ reach adj mt j := mem_reachT_zero h

lemma reachT_succ_eq {mt : PM h} {j : Fin h} {s : ℕ}
    (hs : reachT adj mt j (s + 1) = reachT adj mt j s) :
    ∀ t, s ≤ t → reachT adj mt j t = reachT adj mt j s := by
  intro t hst
  induction hst with
  | refl => rfl
  | step _ ih =>
    show stepR adj mt (reachT adj mt j _) = _
    rw [ih]
    exact hs

/-- **The reachability set is closed** after `h` rounds. -/
lemma stepR_reach {mt : PM h} {j : Fin h} : stepR adj mt (reach adj mt j) = reach adj mt j := by
  have key : ∀ t, (∃ s ≤ t, reachT adj mt j (s + 1) = reachT adj mt j s) ∨
      t + 1 ≤ (reachT adj mt j t).card := by
    intro t
    induction t with
    | zero => right; simp [reachT]
    | succ t ih =>
      rcases ih with ⟨s, hs, he⟩ | hc
      · exact Or.inl ⟨s, by omega, he⟩
      · by_cases he : reachT adj mt j (t + 1) = reachT adj mt j t
        · exact Or.inl ⟨t, by omega, he⟩
        · right
          have hss : reachT adj mt j t ⊂ reachT adj mt j (t + 1) :=
            Finset.ssubset_iff_subset_ne.2 ⟨subset_stepR _, Ne.symm he⟩
          have := Finset.card_lt_card hss
          omega
  rcases key h with ⟨s, hs, he⟩ | hc
  · have h1 := reachT_succ_eq he h hs
    have h2 := reachT_succ_eq he (h + 1) (by omega)
    show reachT adj mt j (h + 1) = reachT adj mt j h
    rw [h1, h2]
  · have := Finset.card_le_univ (reachT adj mt j h)
    simp only [Fintype.card_fin] at this
    omega

lemma mem_reach_of_owner {mt : PM h} {j u w : Fin h} (hu : u ∈ reach adj mt j) {l : Fin 3}
    (hw : owner adj mt (adj u l) = some w) : w ∈ reach adj mt j := by
  rw [← stepR_reach]
  exact Finset.mem_union_right _ (Finset.mem_biUnion.2 ⟨u, hu, (mem_nbrOwners adj).2 ⟨l, hw⟩⟩)

lemma reachT_matched {mt : PM h} {j : Fin h} :
    ∀ t, ∀ u ∈ reachT adj mt j t, u = j ∨ mt u ≠ none
  | 0, u, hu => Or.inl (Finset.mem_singleton.1 hu)
  | t + 1, u, hu => by
    rcases Finset.mem_union.1 hu with hu | hu
    · exact reachT_matched t u hu
    · obtain ⟨u', -, hw⟩ := Finset.mem_biUnion.1 hu
      obtain ⟨l, hl⟩ := (mem_nbrOwners adj).1 hw
      exact Or.inr (owner_matched adj hl)

/-! ### Blocked reachability: no injective choice of links -/

/-- **The failure certificate**: if no destination reachable from the unmatched `j` has a link to
an unowned position, then no choice of links is injective (pigeonhole on the reachable set). -/
theorem not_asg_of_blocked {mt : PM h} {j : Fin h} (hj : mt j = none)
    (hblk : ∀ u ∈ reach adj mt j, ∀ l, owner adj mt (adj u l) ≠ none) :
    ¬ ∃ lk : Fin h → Fin 3, Function.Injective fun u => adj u (lk u) := by
  rintro ⟨lk, hlk⟩
  have hjR : j ∈ reach adj mt j := mem_reach_self
  have hcard : ((reach adj mt j).image fun u => adj u (lk u)).card = (reach adj mt j).card :=
    Finset.card_image_of_injective _ hlk
  have hmap : Set.MapsTo (fun p => (owner adj mt p).getD j)
      ((reach adj mt j).image fun u => adj u (lk u)) ((reach adj mt j).erase j) := by
    intro p hp
    obtain ⟨u, hu, rfl⟩ := Finset.mem_image.1 hp
    show (owner adj mt (adj u (lk u))).getD j ∈ (reach adj mt j).erase j
    cases hw : owner adj mt (adj u (lk u)) with
    | none => exact absurd hw (hblk u hu (lk u))
    | some w =>
      refine Finset.mem_erase.2 ⟨fun hwj => ?_, mem_reach_of_owner hu hw⟩
      have hwj' : w = j := hwj
      have := owner_matched adj hw
      rw [hwj', hj] at this
      exact this rfl
  have hinj : Set.InjOn (fun p => (owner adj mt p).getD j)
      ((reach adj mt j).image fun u => adj u (lk u)) := by
    intro p hp p' hp' he
    obtain ⟨u, hu, rfl⟩ := Finset.mem_image.1 hp
    obtain ⟨u', hu', rfl⟩ := Finset.mem_image.1 hp'
    have he' : (owner adj mt (adj u (lk u))).getD j = (owner adj mt (adj u' (lk u'))).getD j := he
    cases hw : owner adj mt (adj u (lk u)) with
    | none => exact absurd hw (hblk u hu (lk u))
    | some w =>
      cases hw' : owner adj mt (adj u' (lk u')) with
      | none => exact absurd hw' (hblk u' hu' (lk u'))
      | some w' =>
        rw [hw, hw'] at he'
        simp only [Option.getD_some] at he'
        subst he'
        obtain ⟨l, hl, he1⟩ := owner_some adj hw
        obtain ⟨l', hl', he2⟩ := owner_some adj hw'
        rw [hl] at hl'
        cases hl'
        exact he1.symm.trans he2
  have := Finset.card_le_card_of_injOn _ hmap hinj
  rw [Finset.card_erase_of_mem hjR, hcard] at this
  have hpos : 0 < (reach adj mt j).card := Finset.card_pos.2 ⟨j, hjR⟩
  omega

/-! ### Levels and predecessors -/

variable (adj)

/-- **The level of `u`**: the first round at which it is reached (`h` if never). -/
def lev (mt : PM h) (j u : Fin h) : ℕ :=
  Nat.find (⟨h, Or.inr rfl⟩ : ∃ t, u ∈ reachT adj mt j t ∨ t = h)

variable {adj}

lemma lev_mem {mt : PM h} {j u : Fin h} (hu : u ∈ reach adj mt j) :
    u ∈ reachT adj mt j (lev adj mt j u) := by
  have hs := Nat.find_spec (⟨h, Or.inr rfl⟩ : ∃ t, u ∈ reachT adj mt j t ∨ t = h)
  rcases hs with hs | hs
  · exact hs
  · unfold lev
    rw [hs]
    exact hu

lemma lev_le_of_mem {mt : PM h} {j u : Fin h} {t : ℕ} (hu : u ∈ reachT adj mt j t) :
    lev adj mt j u ≤ t :=
  Nat.find_min' _ (Or.inl hu)

lemma not_mem_of_lt_lev {mt : PM h} {j u : Fin h} {t : ℕ} (ht : t < lev adj mt j u) :
    u ∉ reachT adj mt j t := fun hu => absurd (lev_le_of_mem hu) (by omega)

lemma lev_self {mt : PM h} {j : Fin h} : lev adj mt j j = 0 :=
  Nat.le_zero.1 (lev_le_of_mem (Finset.mem_singleton_self j))

lemma eq_of_lev_zero {mt : PM h} {j u : Fin h} (hu : u ∈ reach adj mt j)
    (h0 : lev adj mt j u = 0) : u = j := by
  have := lev_mem hu
  rw [h0] at this
  exact Finset.mem_singleton.1 this

variable (h) in
/-- All pairs of a destination and a link. -/
def pairs : List (Fin h × Fin 3) :=
  (List.finRange h).flatMap fun u => (List.finRange 3).map fun l => (u, l)

lemma mem_pairs (e : Fin h × Fin 3) : e ∈ pairs h := by
  simp [pairs]

variable (adj)

/-- **The predecessor of `u`**: a pair `(u', l')` of the previous level whose position is owned
by `u`. -/
def pred (mt : PM h) (j u : Fin h) : Option (Fin h × Fin 3) :=
  (pairs h).find? fun e =>
    decide (e.1 ∈ reachT adj mt j (lev adj mt j u - 1) ∧ owner adj mt (adj e.1 e.2) = some u)

variable {adj}

lemma pred_spec {mt : PM h} {j u : Fin h} {e : Fin h × Fin 3} (he : pred adj mt j u = some e) :
    e.1 ∈ reachT adj mt j (lev adj mt j u - 1) ∧ owner adj mt (adj e.1 e.2) = some u := by
  have := List.find?_some he
  simpa using this

lemma pred_exists {mt : PM h} {j u : Fin h} (hu : u ∈ reach adj mt j)
    (hl : lev adj mt j u ≠ 0) : ∃ e, pred adj mt j u = some e := by
  obtain ⟨s, hs⟩ : ∃ s, lev adj mt j u = s + 1 := ⟨lev adj mt j u - 1, by omega⟩
  have h1 := lev_mem hu
  rw [hs] at h1
  have h2 : u ∉ reachT adj mt j s := not_mem_of_lt_lev (by omega)
  rcases Finset.mem_union.1 h1 with h3 | h3
  · exact absurd h3 h2
  · obtain ⟨u', hu', hw⟩ := Finset.mem_biUnion.1 h3
    obtain ⟨l, hl⟩ := (mem_nbrOwners adj).1 hw
    have hex : ((pairs h).find? fun e =>
        decide (e.1 ∈ reachT adj mt j (lev adj mt j u - 1) ∧
          owner adj mt (adj e.1 e.2) = some u)).isSome := by
      rw [List.find?_isSome]
      refine ⟨(u', l), mem_pairs _, ?_⟩
      rw [hs]
      simpa using ⟨hu', hl⟩
    exact Option.isSome_iff_exists.1 hex

lemma pred_self {mt : PM h} {j : Fin h} (hj : mt j = none) : pred adj mt j j = none := by
  unfold pred
  rw [List.find?_eq_none]
  intro e _ he
  simp only [decide_eq_true_eq] at he
  have := owner_matched adj he.2
  exact this hj

variable (adj)

/-- **The alternating path from `j` to `u`**, the most recent pair first (fuel `n`). -/
def rpath (mt : PM h) (j : Fin h) : ℕ → Fin h → List (Fin h × Fin 3)
  | 0, _ => []
  | n + 1, u =>
    match pred adj mt j u with
    | some e => e :: rpath mt j n e.1
    | none => []

/-- `path` (most recent pair first) leads from `j` to `u` by owned positions. -/
def ChainR (mt : PM h) (j : Fin h) : Fin h → List (Fin h × Fin 3) → Prop
  | u, [] => u = j
  | u, e :: rest => owner adj mt (adj e.1 e.2) = some u ∧ ChainR mt j e.1 rest

/-- The levels decrease strictly along `path`, starting below the level of `u`. -/
def LevDec (mt : PM h) (j : Fin h) : Fin h → List (Fin h × Fin 3) → Prop
  | _, [] => True
  | u, e :: rest => lev adj mt j e.1 < lev adj mt j u ∧ LevDec mt j e.1 rest

variable {adj}

lemma rpath_spec {mt : PM h} {j : Fin h} (hj : mt j = none) :
    ∀ n, ∀ u ∈ reach adj mt j, lev adj mt j u ≤ n →
      ChainR adj mt j u (rpath adj mt j n u) ∧ LevDec adj mt j u (rpath adj mt j n u) ∧
        ∀ e ∈ rpath adj mt j n u, e.1 ∈ reach adj mt j
  | 0, u, hu, hn => by
    have := eq_of_lev_zero hu (by omega)
    subst this
    exact ⟨rfl, trivial, by simp [rpath]⟩
  | n + 1, u, hu, hn => by
    by_cases h0 : lev adj mt j u = 0
    · have := eq_of_lev_zero hu h0
      subst this
      simp only [rpath, pred_self hj]
      exact ⟨rfl, trivial, by simp⟩
    · obtain ⟨e, he⟩ := pred_exists hu h0
      obtain ⟨he1, he2⟩ := pred_spec he
      have hlev : lev adj mt j e.1 ≤ lev adj mt j u - 1 := lev_le_of_mem he1
      have hlh : lev adj mt j u ≤ h := Nat.find_min' _ (Or.inr rfl)
      have heR : e.1 ∈ reach adj mt j := reachT_mono (by omega) he1
      obtain ⟨ih1, ih2, ih3⟩ := rpath_spec hj n e.1 heR (by omega)
      simp only [rpath, he]
      refine ⟨⟨he2, ih1⟩, ⟨by omega, ih2⟩, ?_⟩
      intro e' he'
      rcases List.mem_cons.1 he' with rfl | he'
      · exact heR
      · exact ih3 e' he'

/-! ### Augmentation along a chain -/

/-- The link of `v` on a list of pairs. -/
def lk? (aug : List (Fin h × Fin 3)) (v : Fin h) : Option (Fin 3) :=
  (aug.find? fun e => decide (e.1 = v)).map Prod.snd

/-- **Reassignment** of the destinations of a list of pairs. -/
def upd (mt : PM h) (aug : List (Fin h × Fin 3)) : PM h := fun v =>
  match lk? aug v with
  | some l => some l
  | none => mt v

lemma lk?_some {aug : List (Fin h × Fin 3)} {v : Fin h} {l : Fin 3} (hv : lk? aug v = some l) :
    (v, l) ∈ aug := by
  unfold lk? at hv
  obtain ⟨e, he, rfl⟩ := Option.map_eq_some_iff.1 hv
  have h1 := List.mem_of_find?_eq_some he
  have h2 : e.1 = v := by simpa using List.find?_some he
  rw [← h2]
  exact h1

lemma lk?_none {aug : List (Fin h × Fin 3)} {v : Fin h} (hv : lk? aug v = none) :
    ∀ l, (v, l) ∉ aug := by
  intro l hl
  unfold lk? at hv
  rw [Option.map_eq_none_iff, List.find?_eq_none] at hv
  exact hv _ hl (by simp)

lemma lk?_of_mem {aug : List (Fin h × Fin 3)} (hnd : (aug.map Prod.fst).Nodup) {v : Fin h}
    {l : Fin 3} (hm : (v, l) ∈ aug) : lk? aug v = some l := by
  cases hv : lk? aug v with
  | none => exact absurd hm (lk?_none hv l)
  | some l' =>
    have h1 := lk?_some hv
    have := List.inj_on_of_nodup_map hnd h1 hm rfl
    simp only [Prod.mk.injEq, true_and] at this
    rw [this]

variable (adj) in
/-- **Reassignment along a chain is valid**: the owner of each pair's position is none or a
destination of the list, and distinct pairs have distinct owners. -/
theorem valid_upd {mt : PM h} (hv : Valid adj mt) (aug : List (Fin h × Fin 3))
    (hown : ∀ e ∈ aug, ∀ w, owner adj mt (adj e.1 e.2) = some w → w ∈ aug.map Prod.fst)
    (hinj : ∀ e ∈ aug, ∀ e' ∈ aug,
      owner adj mt (adj e.1 e.2) = owner adj mt (adj e'.1 e'.2) → e = e') :
    Valid adj (upd mt aug) := by
  intro u v lu lv hu hv' hp
  unfold upd at hu hv'
  cases hlu : lk? aug u with
  | some lu' =>
    rw [hlu] at hu
    cases hu
    have hmu := lk?_some hlu
    cases hlv : lk? aug v with
    | some lv' =>
      rw [hlv] at hv'
      cases hv'
      have hmv := lk?_some hlv
      have := hinj _ hmu _ hmv (by simp only; rw [hp])
      exact (Prod.mk.injEq _ _ _ _ ▸ this).1
    | none =>
      rw [hlv] at hv'
      have ho := owner_eq adj hv hv'
      have := hown _ hmu v (by simp only; rw [hp, ho])
      obtain ⟨⟨v', l'⟩, hm', rfl⟩ := List.mem_map.1 this
      exact absurd hm' (lk?_none hlv l')
  | none =>
    rw [hlu] at hu
    cases hlv : lk? aug v with
    | some lv' =>
      rw [hlv] at hv'
      cases hv'
      have hmv := lk?_some hlv
      have ho := owner_eq adj hv hu
      have := hown _ hmv u (by simp only; rw [← hp, ho])
      obtain ⟨⟨u', l'⟩, hm', rfl⟩ := List.mem_map.1 this
      exact absurd hm' (lk?_none hlu l')
    | none =>
      rw [hlv] at hv'
      exact hv u v lu lv hu hv' hp

lemma chain_mem_j {mt : PM h} {j : Fin h} :
    ∀ (u : Fin h) (path : List (Fin h × Fin 3)), ChainR adj mt j u path →
      j ∈ u :: path.map Prod.fst
  | u, [], hc => by simp [ChainR] at hc; simp [hc]
  | u, e :: rest, hc => by
    have := chain_mem_j e.1 rest hc.2
    simp only [List.map_cons, List.mem_cons] at this ⊢
    tauto

lemma levdec_lt {mt : PM h} {j : Fin h} :
    ∀ (u : Fin h) (path : List (Fin h × Fin 3)), LevDec adj mt j u path →
      ∀ e ∈ path, lev adj mt j e.1 < lev adj mt j u
  | _, [], _ => by simp
  | u, e :: rest, hd => by
    intro e' he'
    rcases List.mem_cons.1 he' with rfl | he'
    · exact hd.1
    · exact (levdec_lt e.1 rest hd.2 e' he').trans hd.1

lemma levdec_nodup {mt : PM h} {j : Fin h} :
    ∀ (u : Fin h) (path : List (Fin h × Fin 3)), LevDec adj mt j u path →
      (u :: path.map Prod.fst).Nodup
  | u, [], _ => by simp
  | u, e :: rest, hd => by
    have ih := levdec_nodup e.1 rest hd.2
    refine List.nodup_cons.2 ⟨?_, ih⟩
    intro hu
    obtain ⟨e', he', hue⟩ := List.mem_map.1 hu
    have hlt : lev adj mt j e'.1 < lev adj mt j u := by
      rcases List.mem_cons.1 he' with rfl | he'
      · exact hd.1
      · exact levdec_lt u (e :: rest) hd e' (List.mem_cons_of_mem _ he')
    rw [hue] at hlt
    exact lt_irrefl _ hlt

lemma chain_own {mt : PM h} {j : Fin h} :
    ∀ (u : Fin h) (path : List (Fin h × Fin 3)), ChainR adj mt j u path →
      ∀ e ∈ path, ∀ w, owner adj mt (adj e.1 e.2) = some w → w ∈ u :: path.map Prod.fst
  | _, [], _ => by simp
  | u, e :: rest, hc => by
    intro e' he' w hw
    rcases List.mem_cons.1 he' with rfl | he'
    · rw [hc.1] at hw
      cases hw
      exact List.mem_cons_self
    · have := chain_own e.1 rest hc.2 e' he' w hw
      simp only [List.map_cons, List.mem_cons] at this ⊢
      tauto

lemma chain_inj {mt : PM h} {j : Fin h} :
    ∀ (u : Fin h) (path : List (Fin h × Fin 3)), ChainR adj mt j u path → LevDec adj mt j u path →
      (∀ e ∈ path, owner adj mt (adj e.1 e.2) ≠ none) ∧
      ∀ e ∈ path, ∀ e' ∈ path,
        owner adj mt (adj e.1 e.2) = owner adj mt (adj e'.1 e'.2) → e = e'
  | _, [], _, _ => by simp
  | u, e :: rest, hc, hd => by
    obtain ⟨ih1, ih3⟩ := chain_inj e.1 rest hc.2 hd.2
    have hnd := levdec_nodup u (e :: rest) hd
    -- the owners of `rest` are in `e.1 :: rest`, hence not `u`
    have hrest : ∀ e' ∈ rest, owner adj mt (adj e'.1 e'.2) ≠ some u := by
      intro e' he' hw
      have := chain_own e.1 rest hc.2 e' he' u hw
      have hnd' := List.nodup_cons.1 hnd
      rw [List.map_cons] at hnd'
      exact hnd'.1 (by simpa using this)
    refine ⟨?_, ?_⟩
    · intro e' he'
      rcases List.mem_cons.1 he' with h1 | h1
      · rw [h1, hc.1]; exact Option.some_ne_none _
      · exact ih1 e' h1
    · intro e₁ he₁ e₂ he₂ hw
      rcases List.mem_cons.1 he₁ with h1 | h1 <;> rcases List.mem_cons.1 he₂ with h2 | h2
      · rw [h1, h2]
      · rw [h1, hc.1] at hw; exact absurd hw.symm (hrest e₂ h2)
      · rw [h2, hc.1] at hw; exact absurd hw (hrest e₁ h1)
      · exact ih3 e₁ h1 e₂ h2 hw

/-! ### One augmentation -/

variable (adj)

/-- **The free end**: a reachable destination with a link to an unowned position. -/
def freeEnd (mt : PM h) (j : Fin h) : Option (Fin h × Fin 3) :=
  (pairs h).find? fun e => decide (e.1 ∈ reach adj mt j ∧ owner adj mt (adj e.1 e.2) = none)

/-- **One augmentation**: match `j` along an alternating path to a free position (`none` if
there is none). -/
def augment (mt : PM h) (j : Fin h) : Option (PM h) :=
  (freeEnd adj mt j).map fun e => upd mt (e :: rpath adj mt j h e.1)

variable {adj}

/-- **An augmentation is valid**: it matches `j`, keeps every matched destination matched and
matches no other destination. -/
theorem augment_spec {mt : PM h} (hv : Valid adj mt) {j : Fin h} (hj : mt j = none)
    {mt' : PM h} (ha : augment adj mt j = some mt') :
    Valid adj mt' ∧ mt' j ≠ none ∧ (∀ v, mt v ≠ none → mt' v ≠ none) ∧
      ∀ v, mt' v ≠ none → mt v ≠ none ∨ v = j := by
  unfold augment at ha
  obtain ⟨e, he, rfl⟩ := Option.map_eq_some_iff.1 ha
  have hfe : e.1 ∈ reach adj mt j ∧ owner adj mt (adj e.1 e.2) = none := by
    simpa using List.find?_some he
  obtain ⟨hc, hd, hR⟩ := rpath_spec hj h e.1 hfe.1
    (lev_le_of_mem (t := h) hfe.1 |>.trans le_rfl)
  set path := rpath adj mt j h e.1 with hpath
  have hnd : ((e :: path).map Prod.fst).Nodup := by
    rw [List.map_cons]; exact levdec_nodup e.1 path hd
  obtain ⟨hi1, hi3⟩ := chain_inj e.1 path hc hd
  have hown : ∀ e' ∈ e :: path, ∀ w, owner adj mt (adj e'.1 e'.2) = some w →
      w ∈ (e :: path).map Prod.fst := by
    intro e' he' w hw
    rcases List.mem_cons.1 he' with h1 | h1
    · rw [h1, hfe.2] at hw; cases hw
    · have := chain_own e.1 path hc e' h1 w hw
      simpa using this
  have hinj : ∀ e₁ ∈ e :: path, ∀ e₂ ∈ e :: path,
      owner adj mt (adj e₁.1 e₁.2) = owner adj mt (adj e₂.1 e₂.2) → e₁ = e₂ := by
    intro e₁ he₁ e₂ he₂ hw
    rcases List.mem_cons.1 he₁ with h1 | h1 <;> rcases List.mem_cons.1 he₂ with h2 | h2
    · rw [h1, h2]
    · rw [h1, hfe.2] at hw; exact absurd hw.symm (hi1 e₂ h2)
    · rw [h2, hfe.2] at hw; exact absurd hw (hi1 e₁ h1)
    · exact hi3 e₁ h1 e₂ h2 hw
  have hjm : j ∈ (e :: path).map Prod.fst := by
    have := chain_mem_j e.1 path hc
    simpa using this
  refine ⟨valid_upd adj hv _ hown hinj, ?_, ?_, ?_⟩
  · obtain ⟨e', he', hej⟩ := List.mem_map.1 hjm
    have := lk?_of_mem hnd (show (j, e'.2) ∈ e :: path by rw [← hej]; exact he')
    unfold upd
    rw [this]
    exact Option.some_ne_none _
  · intro v hmv
    unfold upd
    cases lk? (e :: path) v with
    | some l => exact Option.some_ne_none l
    | none => exact hmv
  · intro v hmv
    unfold upd at hmv
    cases hl : lk? (e :: path) v with
    | none => rw [hl] at hmv; exact Or.inl hmv
    | some l =>
      have hm := lk?_some hl
      have hvR : v ∈ reach adj mt j := by
        rcases List.mem_cons.1 hm with he' | he'
        · rw [show v = e.1 from congrArg Prod.fst he']; exact hfe.1
        · exact hR _ he'
      have := reachT_matched h v hvR
      tauto

/-- **A blocked augmentation certifies that no injective choice exists.** -/
theorem augment_none {mt : PM h} {j : Fin h} (hj : mt j = none)
    (ha : augment adj mt j = none) :
    ¬ ∃ lk : Fin h → Fin 3, Function.Injective fun u => adj u (lk u) := by
  unfold augment at ha
  rw [Option.map_eq_none_iff] at ha
  refine not_asg_of_blocked hj fun u hu l hl => ?_
  unfold freeEnd at ha
  rw [List.find?_eq_none] at ha
  exact ha (u, l) (mem_pairs _) (by simpa using ⟨hu, hl⟩)

/-! ### The matching -/

variable (adj)

/-- **Matching the destinations of a list in turn.** -/
def runFrom : PM h → List (Fin h) → Option (PM h)
  | mt, [] => some mt
  | mt, j :: js => (augment adj mt j).bind fun mt' => runFrom mt' js

/-- **The routing checker**: a choice of links with pairwise distinct neighbours, found by
augmenting paths (`none` if there is none). -/
def solve : Option (Fin h → Fin 3) :=
  (runFrom adj (fun _ => none) (List.finRange h)).map fun mt u => (mt u).getD 0

variable {adj}

lemma runFrom_spec : ∀ (js : List (Fin h)) (mt : PM h), Valid adj mt → js.Nodup →
    (∀ v ∈ js, mt v = none) → ∀ mt', runFrom adj mt js = some mt' →
      Valid adj mt' ∧ (∀ v, mt v ≠ none → mt' v ≠ none) ∧ ∀ v ∈ js, mt' v ≠ none
  | [], mt, hv, _, _, mt', hr => by
    simp only [runFrom, Option.some.injEq] at hr
    subst hr
    exact ⟨hv, fun _ h => h, by simp⟩
  | j :: js, mt, hv, hnd, hjs, mt', hr => by
    simp only [runFrom] at hr
    obtain ⟨m1, hm1, hr⟩ := Option.bind_eq_some_iff.1 hr
    have hj : mt j = none := hjs j List.mem_cons_self
    obtain ⟨hv1, hj1, hk1, hn1⟩ := augment_spec hv hj hm1
    have hnd' := List.nodup_cons.1 hnd
    have hjs1 : ∀ v ∈ js, m1 v = none := by
      intro v hv'
      by_contra hne
      rcases hn1 v hne with h1 | h1
      · exact h1 (hjs v (List.mem_cons_of_mem _ hv'))
      · exact hnd'.1 (h1 ▸ hv')
    obtain ⟨hv2, hk2, hjs2⟩ := runFrom_spec js m1 hv1 hnd'.2 hjs1 mt' hr
    refine ⟨hv2, fun v h => hk2 v (hk1 v h), ?_⟩
    intro v hv'
    rcases List.mem_cons.1 hv' with rfl | hv'
    · exact hk2 _ hj1
    · exact hjs2 v hv'

lemma runFrom_isSome (hex : ∃ lk : Fin h → Fin 3, Function.Injective fun u => adj u (lk u)) :
    ∀ (js : List (Fin h)) (mt : PM h), Valid adj mt → js.Nodup → (∀ v ∈ js, mt v = none) →
      (runFrom adj mt js).isSome
  | [], _, _, _, _ => rfl
  | j :: js, mt, hv, hnd, hjs => by
    have hj : mt j = none := hjs j List.mem_cons_self
    cases hm : augment adj mt j with
    | none => exact absurd hex (augment_none hj hm)
    | some m1 =>
      obtain ⟨hv1, -, -, hn1⟩ := augment_spec hv hj hm
      have hnd' := List.nodup_cons.1 hnd
      have hjs1 : ∀ v ∈ js, m1 v = none := by
        intro v hv'
        by_contra hne
        rcases hn1 v hne with h1 | h1
        · exact h1 (hjs v (List.mem_cons_of_mem _ hv'))
        · exact hnd'.1 (h1 ▸ hv')
      simp only [runFrom, hm, Option.bind_some]
      exact runFrom_isSome hex js m1 hv1 hnd'.2 hjs1

lemma valid_empty : Valid adj (fun _ : Fin h => (none : Option (Fin 3))) := by
  intro u v lu lv hu
  cases hu

/-- **The links returned by the checker are injective.** -/
theorem solve_spec {lk : Fin h → Fin 3} (hs : solve adj = some lk) :
    Function.Injective fun u => adj u (lk u) := by
  unfold solve at hs
  obtain ⟨mt, hmt, rfl⟩ := Option.map_eq_some_iff.1 hs
  obtain ⟨hv, -, hall⟩ := runFrom_spec (List.finRange h) _ valid_empty (List.nodup_finRange h)
    (fun _ _ => rfl) mt hmt
  intro u v huv
  have hu := hall u (List.mem_finRange u)
  have hv' := hall v (List.mem_finRange v)
  obtain ⟨lu, hlu⟩ := Option.ne_none_iff_exists'.1 hu
  obtain ⟨lv, hlv⟩ := Option.ne_none_iff_exists'.1 hv'
  simp only [hlu, hlv, Option.getD_some] at huv
  exact hv u v lu lv hlu hlv huv

/-- **The checker succeeds exactly when an injective choice of links exists.** -/
theorem solve_isSome_iff :
    (solve adj).isSome ↔ ∃ lk : Fin h → Fin 3, Function.Injective fun u => adj u (lk u) := by
  constructor
  · intro hs
    obtain ⟨lk, hlk⟩ := Option.isSome_iff_exists.1 hs
    exact ⟨lk, solve_spec hlk⟩
  · intro hex
    unfold solve
    rw [Option.isSome_map]
    exact runFrom_isSome hex (List.finRange h) _ valid_empty (List.nodup_finRange h)
      (fun _ _ => rfl)

/-! ### The cost model -/

/-- Elementary operations of one owner lookup: one test per destination. -/
def ownerOps (h : ℕ) : ℕ := h

/-- One round of reachability: for every destination (membership) and link, one owner lookup,
and the union. -/
def stepOps (h : ℕ) : ℕ := h * (1 + 3 * ownerOps h) + h

/-- The level of one destination: at most `h + 1` membership tests in sets of at most `h`
destinations. -/
def levOps (h : ℕ) : ℕ := (h + 1) * h

/-- One predecessor: its level, then for every pair a membership test and an owner lookup. -/
def predOps (h : ℕ) : ℕ := levOps h + 3 * h * (h + ownerOps h)

/-- **One augmentation**: `h` rounds of reachability, the free end (every pair: membership and
owner lookup), at most `h` predecessors, and the reassignment (every destination: a lookup in a
list of at most `h + 1` pairs). -/
def augOps (h : ℕ) : ℕ :=
  h * stepOps h + 3 * h * (h + ownerOps h) + h * predOps h + h * (h + 1)

/-- **The routing checker on one list**: `h` augmentations and the final read-out. -/
def solveOps (h : ℕ) : ℕ := h * augOps h + h

/-- **The checker runs in `O(h⁴)` elementary operations.** -/
theorem solveOps_le (h : ℕ) : solveOps h ≤ 30 * (h + 1) ^ 4 := by
  unfold solveOps augOps predOps levOps stepOps ownerOps
  nlinarith [Nat.zero_le h, sq_nonneg (h : ℕ), pow_pos (Nat.succ_pos h) 4]

end Matching

end Bank

end Graded
