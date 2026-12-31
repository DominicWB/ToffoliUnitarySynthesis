import GradedSynthesis.Gen.BankBase
import GradedSynthesis.Algo.XArith
import GradedSynthesis.BankD.SearchOps

/-!
# Counted list tools for the public data of the recursion (Lemma 6.2, Section 7.3)

The public data of the recursion of Theorem 2.2 (the banks of Lemma 6.2, their routers, the
exponents of Section 5.3) is computed by the compiler; its bit cost is part of the compiler's
cost. This file gives the counted versions (monad `Exec.Cnt`, discipline of `Gen/Core.lean`) of
the list scans used by the deterministic bank search of Lemma 6.2 (`BankD`) and of the integer
functions of the exponents:

* `ofFnC`, `finRangeC`: `List.ofFn` and `List.finRange`, one operation per cell;
* `prodC`: the list of pairs `l₁ ×ˢ l₂`; `eraseC`: `List.erase`; `dedupC`: `List.dedup` (the
  last occurrence of every element kept, as `List.pwFilter`); `countC`: the length of a filter;
* `groupByC`, `mexC`, `gcolLC`, `colOfC`, `argmaxLC`, `findSomeC`: the counted versions of
  `BankD.groupBy`, `BankD.mex`, the greedy colouring `BankD.gcolL`, `BankD.colOf`,
  `BankD.argmaxL` and `List.findSome?`;
* `logTwoC`, `clogTwoC`, `sqrtC`, `ceilSqrtC`, `powC`: `⌊log₂ n⌋`, `⌈log₂ n⌉`, `⌊√n⌋`,
  `⌈√n⌉` (`BankD.ceilSqrt`) and `a^n`.

Every counted function has a value lemma (`*_val`). The cost lemmas of the scans used by the
bank search are stated against the operation counts of `BankD/Ops.lean`: a counted scan costs at
most `w` per counted operation, where `w ≥ cB Z + 1` is the cost of one operation on numbers
below `2^Z` together with one step (`groupByC_cost_le`: `groupByOps`; `gcolLC_cost_le`:
`gcolOps`).
-/

namespace Graded

namespace Gen

namespace Plan

open Exec

variable {α β γ : Type}

/-! ### Tabulation -/

/-- **A counted `List.ofFn`**: the counted values at `0, 1, …, n − 1`, one more operation per
cell. -/
def ofFnC : (n : ℕ) → (Fin n → Cnt α) → Cnt (List α)
  | 0, _ => pure []
  | n + 1, f => do
    let a ← f 0
    let r ← ofFnC n fun i => f i.succ
    tick 1
    pure (a :: r)

@[simp] lemma ofFnC_val :
    ∀ (n : ℕ) (f : Fin n → Cnt α), (ofFnC n f).val = List.ofFn fun i => (f i).val
  | 0, _ => rfl
  | n + 1, f => by
    simp only [ofFnC, val_bind, val_pure, ofFnC_val n, List.ofFn_succ]

lemma ofFnC_cost : ∀ (n : ℕ) (f : Fin n → Cnt α), (ofFnC n f).cost = ∑ i, (f i).cost + n
  | 0, _ => by simp [ofFnC]
  | n + 1, f => by
    simp only [ofFnC, cost_bind, cost_pure, cost_tick, ofFnC_cost n, Fin.sum_univ_succ]
    ring

/-- A uniform bound on a counted tabulation. -/
lemma ofFnC_cost_le {n B : ℕ} (f : Fin n → Cnt α) (h : ∀ i, (f i).cost ≤ B) :
    (ofFnC n f).cost ≤ n * (B + 1) := by
  rw [ofFnC_cost]
  have : ∑ i, (f i).cost ≤ ∑ _i : Fin n, B := Finset.sum_le_sum fun i _ => h i
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at this
  rw [Nat.mul_succ]
  omega

/-- **The counted list `0, 1, …, n − 1` of `Fin n`**, one operation per cell. -/
def finRangeC (n : ℕ) : Cnt (List (Fin n)) := ofFnC n fun i => pure i

@[simp] lemma finRangeC_val (n : ℕ) : (finRangeC n).val = List.finRange n := by
  simp only [finRangeC, ofFnC_val, val_pure]
  exact List.ofFn_id n

@[simp] lemma finRangeC_cost (n : ℕ) : (finRangeC n).cost = n := by
  simp [finRangeC, ofFnC_cost]

/-! ### Pairs, erasure, deduplication -/

/-- **The counted list of pairs** `l₁ ×ˢ l₂` (two operations per pair: the cell and its
concatenation). -/
def prodC (l₁ : List α) (l₂ : List β) : Cnt (List (α × β)) :=
  flatMapC (fun a => mapC (fun b => pure (a, b)) l₂) l₁

@[simp] lemma prodC_val (l₁ : List α) (l₂ : List β) : (prodC l₁ l₂).val = l₁ ×ˢ l₂ := by
  simp only [prodC, flatMapC_val, mapC_val, val_pure]
  rfl

lemma prodC_cost (l₁ : List α) (l₂ : List β) :
    (prodC l₁ l₂).cost = l₁.length * (2 * l₂.length + 1) := by
  unfold prodC
  rw [flatMapC_cost]
  have e : ∀ a : α, (mapC (fun b => (pure (a, b) : Cnt (α × β))) l₂).cost +
      ((mapC (fun b => (pure (a, b) : Cnt (α × β))) l₂).val.length + 1) = 2 * l₂.length + 1 := by
    intro a
    rw [mapC_cost, mapC_val, List.length_map]
    simp only [cost_pure, List.map_const', List.sum_replicate, smul_eq_mul, mul_zero, zero_add]
    ring
  simp only [e, List.map_const', List.sum_replicate, smul_eq_mul]

/-- **A counted erasure** of the first occurrence of `a`, one operation per cell visited. -/
def eraseC (eqC : α → α → Cnt Bool) : List α → α → Cnt (List α)
  | [], _ => pure []
  | b :: l, a => do
    let e ← eqC b a
    tick 1
    if e then pure l else do
      let r ← eraseC eqC l a
      pure (b :: r)

lemma eraseC_val [BEq α] (eqC : α → α → Cnt Bool) (h : ∀ x y, (eqC x y).val = (x == y)) :
    ∀ (l : List α) (a : α), (eraseC eqC l a).val = l.erase a
  | [], _ => rfl
  | b :: l, a => by
    simp only [eraseC, val_bind, h b a, List.erase_cons]
    cases (b == a)
    · simp [eraseC_val eqC h l a]
    · simp

lemma eraseC_cost_le (eqC : α → α → Cnt Bool) {B : ℕ} (a : α) :
    ∀ l : List α, (∀ b ∈ l, (eqC b a).cost ≤ B) → (eraseC eqC l a).cost ≤ l.length * (B + 1)
  | [], _ => by simp [eraseC]
  | b :: l, h => by
    have h1 := h b List.mem_cons_self
    have h2 := eraseC_cost_le eqC a l fun x hx => h x (List.mem_cons_of_mem _ hx)
    simp only [eraseC, cost_bind, cost_tick, List.length_cons]
    split
    · simp only [cost_pure]; nlinarith
    · simp only [cost_bind, cost_pure]; nlinarith

/-- **A counted deduplication** (`List.dedup`, which keeps the last occurrence of every
element): the tail is deduplicated, and the head is kept if it does not occur in it. -/
def dedupC (eqC : α → α → Cnt Bool) : List α → Cnt (List α)
  | [] => pure []
  | a :: l => do
    let t ← dedupC eqC l
    let b ← Bank.anyC (eqC a) t
    tick 1
    pure (if b then t else a :: t)

lemma dedupC_val [DecidableEq α] (eqC : α → α → Cnt Bool)
    (h : ∀ x y, (eqC x y).val = decide (x = y)) : ∀ l : List α, (dedupC eqC l).val = l.dedup
  | [] => rfl
  | a :: l => by
    simp only [dedupC, val_bind, val_pure, Bank.anyC_val, h, dedupC_val eqC h l]
    by_cases ha : a ∈ l
    · have : (l.dedup.any fun x => decide (a = x)) = true :=
        List.any_eq_true.2 ⟨a, List.mem_dedup.2 ha, decide_eq_true rfl⟩
      rw [this, if_pos rfl, List.dedup_cons_of_mem ha]
    · have : (l.dedup.any fun x => decide (a = x)) = false := by
        rw [Bool.eq_false_iff]
        intro hc
        obtain ⟨x, hx, hax⟩ := List.any_eq_true.1 hc
        rw [decide_eq_true_eq] at hax
        exact ha (List.mem_dedup.1 (hax ▸ hx))
      rw [this, List.dedup_cons_of_notMem ha]
      rfl

lemma dedupC_sublist (eqC : α → α → Cnt Bool) : ∀ l : List α, (dedupC eqC l).val.Sublist l
  | [] => List.Sublist.slnil
  | a :: l => by
    simp only [dedupC, val_bind, val_pure]
    split
    · exact (dedupC_sublist eqC l).cons a
    · exact (dedupC_sublist eqC l).cons_cons a

lemma dedupC_cost_le (eqC : α → α → Cnt Bool) {B : ℕ} :
    ∀ l : List α, (∀ x ∈ l, ∀ y ∈ l, (eqC x y).cost ≤ B) →
      (dedupC eqC l).cost ≤ l.length * (l.length * (B + 1) + 1)
  | [], _ => by simp [dedupC]
  | a :: l, h => by
    have ih := dedupC_cost_le eqC l fun x hx y hy =>
      h x (List.mem_cons_of_mem _ hx) y (List.mem_cons_of_mem _ hy)
    have hsub := dedupC_sublist eqC l
    have ha := Bank.anyC_cost_le (eqC a) (dedupC eqC l).val (B := B) fun x hx =>
      h a List.mem_cons_self x (List.mem_cons_of_mem _ (hsub.subset hx))
    have hlen := hsub.length_le
    simp only [dedupC, cost_bind, cost_tick, cost_pure, List.length_cons]
    set n := l.length
    have h1 : (dedupC eqC l).val.length * (B + 1) ≤ n * (B + 1) := Nat.mul_le_mul_right _ hlen
    nlinarith

/-! ### Counting -/

/-- **A counted count**: the elements passing the counted test, then the length of the
filtered list. -/
def countC (p : α → Cnt Bool) (l : List α) : Cnt ℕ := do
  let F ← filterC p l
  lenC F

@[simp] lemma countC_val (p : α → Cnt Bool) (l : List α) :
    (countC p l).val = (l.filter fun a => (p a).val).length := by
  simp [countC]

lemma countC_cost_le (p : α → Cnt Bool) {B Z : ℕ} (l : List α) (h : ∀ a ∈ l, (p a).cost ≤ B)
    (hZ : l.length < 2 ^ Z) : (countC p l).cost ≤ l.length * (B + 1 + cB Z) := by
  simp only [countC, cost_bind]
  have h1 := filterC_cost_le p l h
  have hF : (filterC p l).val.length ≤ l.length := by
    rw [filterC_val]; exact List.length_filter_le _ _
  have h2 := lenC_cost_le (l := (filterC p l).val) (Z := Z) (by omega)
  have h3 : (filterC p l).val.length * cB Z ≤ l.length * cB Z := Nat.mul_le_mul_right _ hF
  nlinarith

/-! ### Grouping by a key -/

/-- **A counted grouping by a key** (`BankD.groupBy`): the keys, their deduplication, and one
filter of the list per distinct key. -/
def groupByC (fC : β → Cnt γ) (eqC : γ → γ → Cnt Bool) (L : List β) : Cnt (List (List β)) := do
  let ks ← mapC fC L
  let us ← dedupC eqC ks
  mapC (fun c => filterC (fun e => do
    let k ← fC e
    eqC k c) L) us

lemma groupByC_val [DecidableEq γ] (f : β → γ) (fC : β → Cnt γ) (eqC : γ → γ → Cnt Bool)
    (hf : ∀ e, (fC e).val = f e) (h : ∀ x y, (eqC x y).val = decide (x = y)) (L : List β) :
    (groupByC fC eqC L).val = BankD.groupBy f L := by
  simp only [groupByC, val_bind, mapC_val, filterC_val, hf, h, dedupC_val eqC h, BankD.groupBy]

/-- **The cost of the counted grouping** is at most `groupByOps kc ck n` operations of cost `w`
for a key of `kc` and a key comparison of `ck` operations. -/
lemma groupByC_cost_le (fC : β → Cnt γ) (eqC : γ → γ → Cnt Bool) (L : List β) {kc ck w : ℕ}
    (hw : 2 ≤ w) (hf : ∀ e ∈ L, (fC e).cost ≤ kc * w)
    (he : ∀ x ∈ L, ∀ y ∈ L, (eqC (fC x).val (fC y).val).cost ≤ ck * w) :
    (groupByC fC eqC L).cost ≤ BankD.groupByOps kc ck L.length * w := by
  set n := L.length with hn
  simp only [groupByC, cost_bind]
  set ks := (mapC fC L).val with hks_def
  have hksl : ks.length = n := by rw [hks_def, mapC_val, List.length_map]
  -- the keys
  have h1 := mapC_cost_le fC L (B := kc * w) hf
  -- their deduplication
  have hks : ∀ x ∈ ks, ∀ y ∈ ks, (eqC x y).cost ≤ ck * w := by
    intro x hx y hy
    rw [hks_def, mapC_val, List.mem_map] at hx hy
    obtain ⟨a, ha, rfl⟩ := hx
    obtain ⟨b, hb, rfl⟩ := hy
    exact he a ha b hb
  have h2 := dedupC_cost_le eqC ks hks
  rw [hksl] at h2
  -- the filters
  have hsub := dedupC_sublist eqC ks
  set us := (dedupC eqC ks).val with hus_def
  have hus : us.length ≤ n := hksl ▸ hsub.length_le
  have h3 := mapC_cost_le (fun c => filterC (fun e => do
      let k ← fC e
      eqC k c) L) us (B := n * ((kc + ck) * w + 1)) (by
    intro c hc
    refine le_trans (filterC_cost_le _ L (B := (kc + ck) * w) ?_) (le_of_eq rfl)
    intro e he'
    simp only [cost_bind]
    have hc' : c ∈ ks := hsub.subset hc
    rw [hks_def, mapC_val, List.mem_map] at hc'
    obtain ⟨b, hb, rfl⟩ := hc'
    have := he e he' b hb
    have := hf e he'
    nlinarith)
  have h4 : us.length * (n * ((kc + ck) * w + 1) + 1) ≤
      n * (n * ((kc + ck) * w + 1) + 1) := Nat.mul_le_mul_right _ hus
  have h34 := le_trans h3 h4
  rw [← hn] at h1
  have e1 : n * (kc * w + 1) ≤ n * (kc + 1) * w := by nlinarith
  have e2 : n * (n * (ck * w + 1) + 1) ≤ n ^ 2 * (ck + 1) * w := by
    have : n ≤ n ^ 2 := by nlinarith
    nlinarith
  have e3 : n * (n * ((kc + ck) * w + 1) + 1) ≤ n * (n * (kc + ck + 2) + 1) * w := by
    nlinarith
  calc _ ≤ n * (kc + 1) * w + n ^ 2 * (ck + 1) * w + n * (n * (kc + ck + 2) + 1) * w := by
        omega
    _ = BankD.groupByOps kc ck n * w := by unfold BankD.groupByOps; ring

/-! ### The greedy colouring -/

/-- **The counted least excluded number** (`BankD.mex`): the candidates `0, …, #s` are tested
by a scan of `s` each, and the first one absent from `s` is returned. -/
def mexC (s : List ℕ) : Cnt ℕ := do
  let n ← lenC s
  let n1 ← addN n 1
  let L ← Gen.rangeC n1
  let F ← filterC (fun k => do
    let b ← Bank.anyC (fun m => eqN m k) s
    pure (!b)) L
  pure (F.headD 0)

lemma not_any_eq (s : List ℕ) (k : ℕ) :
    (!(s.any fun m => decide (m = k))) = decide (k ∉ s) := by
  by_cases hk : k ∈ s
  · have : (s.any fun m => decide (m = k)) = true :=
      List.any_eq_true.2 ⟨k, hk, decide_eq_true rfl⟩
    rw [this]
    simp [hk]
  · have : (s.any fun m => decide (m = k)) = false := by
      rw [Bool.eq_false_iff]
      intro hc
      obtain ⟨m, hm, hmk⟩ := List.any_eq_true.1 hc
      rw [decide_eq_true_eq] at hmk
      exact hk (hmk ▸ hm)
    rw [this]
    simp [hk]

@[simp] lemma mexC_val (s : List ℕ) : (mexC s).val = BankD.mex s := by
  simp only [mexC, val_bind, lenC_val, addN_val, rangeC_val', filterC_val, val_pure,
    Bank.anyC_val, eqN_val, not_any_eq, BankD.mex]

lemma mexC_cost_le {Z : ℕ} (s : List ℕ) (hs : ∀ m ∈ s, m < 2 ^ Z) (hZ : s.length + 1 < 2 ^ Z) :
    (mexC s).cost ≤ (s.length ^ 2 + 4 * s.length + 3) * (cB Z + 1) := by
  set m := s.length with hm
  simp only [mexC, cost_bind, lenC_val, addN_val, addN_cost, cost_pure, rangeC_val']
  have h1 : (lenC s).cost ≤ m * cB Z := lenC_cost_le (by omega)
  have h2 : cN m 1 ≤ cB Z := cN_le_cB (by omega) (by omega)
  have h3 : (Gen.rangeC (m + 1)).cost ≤ (m + 1) * cB Z := rangeC_cost_le' hZ
  have h4 := filterC_cost_le (fun k => do
      let b ← Bank.anyC (fun m => eqN m k) s
      pure (!b)) (List.range (m + 1)) (B := m * (cB Z + 1)) (by
    intro k hk
    rw [List.mem_range] at hk
    simp only [cost_bind, cost_pure, add_zero]
    exact Bank.anyC_cost_le _ s fun a ha => by
      rw [eqN_cost]; exact cN_le_cB (hs a ha) (by omega))
  rw [List.length_range] at h4
  have h5 : (m + 1) * (m * (cB Z + 1) + 1) ≤ (m + 1) * (m + 1) * (cB Z + 1) := by nlinarith
  nlinarith

/-- **The counted greedy colouring** (`BankD.gcolL`): the tail is coloured first, then the head
receives the least colour not used by the coloured tail entries in conflict with it. -/
def gcolLC (confC : α → α → Cnt Bool) : List α → Cnt (List (α × ℕ))
  | [] => pure []
  | x :: l => do
    let A ← gcolLC confC l
    let F ← filterC (fun p => confC x p.1) A
    let S ← mapC (fun p => pure p.2) F
    let c ← mexC S
    tick 1
    pure ((x, c) :: A)

lemma gcolLC_val (conf : α → α → Bool) (confC : α → α → Cnt Bool)
    (h : ∀ x y, (confC x y).val = conf x y) :
    ∀ l : List α, (gcolLC confC l).val = BankD.gcolL conf l
  | [] => rfl
  | x :: l => by
    simp only [gcolLC, val_bind, val_pure, mapC_val, filterC_val, h, mexC_val,
      gcolLC_val conf confC h l, BankD.gcolL]

/-- The entries of the counted colouring are the elements of the list, with colours below its
length. -/
lemma gcolLC_fst (confC : α → α → Cnt Bool) :
    ∀ l : List α, (gcolLC confC l).val.map Prod.fst = l
  | [] => rfl
  | x :: l => by
    simp only [gcolLC, val_bind, val_pure, List.map_cons, gcolLC_fst confC l]

lemma gcolLC_snd_lt (confC : α → α → Cnt Bool) :
    ∀ l : List α, ∀ p ∈ (gcolLC confC l).val, p.2 < l.length
  | [], p, hp => by simp [gcolLC] at hp
  | x :: l, p, hp => by
    simp only [gcolLC, val_bind, val_pure, List.mem_cons] at hp
    rcases hp with rfl | hp
    · simp only [mexC_val, mapC_val, val_pure, List.length_cons]
      have h1 := (BankD.mex_spec ((filterC (fun p => confC x p.1)
        (gcolLC confC l).val).val.map fun p => p.2)).2
      have h2 : ((filterC (fun p => confC x p.1) (gcolLC confC l).val).val.map
          fun p => p.2).length ≤ l.length := by
        rw [List.length_map, filterC_val]
        refine (List.length_filter_le _ _).trans (le_of_eq ?_)
        rw [← List.length_map (f := Prod.fst), gcolLC_fst]
      omega
    · have := gcolLC_snd_lt confC l p hp
      simp only [List.length_cons]
      omega

lemma length_gcolLC (confC : α → α → Cnt Bool) (l : List α) :
    (gcolLC confC l).val.length = l.length := by
  rw [← List.length_map (f := Prod.fst), gcolLC_fst]

/-- **The cost of the counted colouring** is at most `gcolOps cc l` operations of cost `w`, for a
conflict test of `cc` operations. -/
lemma gcolLC_cost_le (confC : α → α → Cnt Bool) {cc Z w : ℕ} (hw : cB Z + 1 ≤ w) :
    ∀ l : List α, (∀ x ∈ l, ∀ y ∈ l, (confC x y).cost ≤ cc * w) → l.length + 1 < 2 ^ Z →
      (gcolLC confC l).cost ≤ BankD.gcolOps cc l * w
  | [], _, _ => by simp [gcolLC]
  | x :: l, h, hZ => by
    have ih := gcolLC_cost_le confC hw l
      (fun a ha b hb => h a (List.mem_cons_of_mem _ ha) b (List.mem_cons_of_mem _ hb))
      (by simp only [List.length_cons] at hZ; omega)
    simp only [List.length_cons] at hZ
    simp only [gcolLC, cost_bind, cost_tick, cost_pure, BankD.gcolOps]
    set A := (gcolLC confC l).val with hA
    have hAl : A.length = l.length := length_gcolLC confC l
    have hAm : ∀ p ∈ A, p.1 ∈ l := fun p hp => by
      rw [← gcolLC_fst confC l]
      exact List.mem_map.2 ⟨p, hp, rfl⟩
    -- the filter of the coloured tail
    have h1 := filterC_cost_le (fun p => confC x p.1) A (B := cc * w)
      fun p hp => h x List.mem_cons_self p.1 (List.mem_cons_of_mem _ (hAm p hp))
    rw [hAl] at h1
    set F := (filterC (fun p => confC x p.1) A).val with hF
    have hFl : F.length ≤ l.length := by
      rw [hF, filterC_val, ← hAl]; exact List.length_filter_le _ _
    -- the colours of the conflicting entries
    have h2 := mapC_cost_le (fun p : α × ℕ => (pure p.2 : Cnt ℕ)) F (B := 0)
      fun _ _ => le_refl _
    set S := (mapC (fun p : α × ℕ => (pure p.2 : Cnt ℕ)) F).val with hS
    have hSl : S.length = F.length := by rw [hS, mapC_val, List.length_map]
    have hSv : ∀ m ∈ S, m < 2 ^ Z := by
      intro m hm
      rw [hS, mapC_val, List.mem_map] at hm
      obtain ⟨p, hp, rfl⟩ := hm
      rw [hF, filterC_val, List.mem_filter] at hp
      have := gcolLC_snd_lt confC l p hp.1
      simp only [val_pure]
      omega
    have h3 := mexC_cost_le S hSv (by omega)
    rw [hSl] at h3
    have h4 : (F.length ^ 2 + 4 * F.length + 3) * (cB Z + 1) ≤
        (l.length ^ 2 + 4 * l.length + 3) * w :=
      Nat.mul_le_mul (by nlinarith) hw
    have e : (BankD.gcolOps cc l + l.length * (cc + 2) + (l.length + 3) ^ 2) * w =
        BankD.gcolOps cc l * w + l.length * cc * w + 2 * (l.length * w) +
          (l.length ^ 2 + 4 * l.length + 3) * w + (2 * (l.length * w) + 6 * w) := by ring
    have hw1 : 1 ≤ w := le_trans (Nat.le_add_left 1 _) hw
    have h5 : F.length * (0 + 1) ≤ l.length * w := by nlinarith
    have h6 : l.length * (cc * w + 1) ≤ l.length * cc * w + l.length * w := by nlinarith
    rw [e]
    omega

/-- **The counted colour of an entry** (`BankD.colOf`): a scan of the coloured list. -/
def colOfC (eqC : α → α → Cnt Bool) : List (α × ℕ) → α → Cnt ℕ
  | [], _ => do
    tick 1
    pure 0
  | p :: A, x => do
    let b ← eqC p.1 x
    tick 1
    if b then pure p.2 else colOfC eqC A x

lemma colOfC_val [DecidableEq α] (eqC : α → α → Cnt Bool)
    (h : ∀ x y, (eqC x y).val = decide (x = y)) :
    ∀ (A : List (α × ℕ)) (x : α), (colOfC eqC A x).val = BankD.colOf A x
  | [], _ => rfl
  | p :: A, x => by
    simp only [colOfC, val_bind, h, BankD.colOf]
    by_cases hp : p.1 = x
    · simp [hp]
    · simp [hp, colOfC_val eqC h A x]

lemma colOfC_cost_le (eqC : α → α → Cnt Bool) {B : ℕ} (x : α) :
    ∀ A : List (α × ℕ), (∀ p ∈ A, (eqC p.1 x).cost ≤ B) →
      (colOfC eqC A x).cost ≤ A.length * (B + 1) + 1
  | [], _ => by simp [colOfC]
  | p :: A, h => by
    have h1 := h p List.mem_cons_self
    have h2 := colOfC_cost_le eqC x A fun q hq => h q (List.mem_cons_of_mem _ hq)
    simp only [colOfC, cost_bind, cost_tick, List.length_cons]
    split
    · simp only [cost_pure]; nlinarith
    · nlinarith

/-! ### Scans for a maximiser and for a first success -/

/-- **The counted first maximiser** (`BankD.argmaxL`): the maximiser of the tail is compared
with the head (both values counted at every step). -/
def argmaxLC (fC : β → Cnt ℕ) : List β → Cnt (Option β)
  | [] => pure none
  | a :: l => do
    let r ← argmaxLC fC l
    tick 1
    match r with
    | none => pure (some a)
    | some b => do
      let fb ← fC b
      let fa ← fC a
      let c ← ltC fa fb
      pure (if c then some b else some a)

lemma argmaxLC_val (fC : β → Cnt ℕ) :
    ∀ l : List β, (argmaxLC fC l).val = BankD.argmaxL (fun a => (fC a).val) l
  | [] => rfl
  | a :: l => by
    simp only [argmaxLC, val_bind, BankD.argmaxL, ← argmaxLC_val fC l]
    rcases (argmaxLC fC l).val with _ | b
    · rfl
    · simp only [val_bind, ltC_val, val_pure]
      by_cases hab : (fC a).val < (fC b).val
      · simp [hab, show ¬ (fC b).val ≤ (fC a).val by omega]
      · simp [hab, show (fC b).val ≤ (fC a).val by omega]

lemma argmaxLC_mem (fC : β → Cnt ℕ) :
    ∀ (l : List β) (b : β), (argmaxLC fC l).val = some b → b ∈ l
  | [], b, hb => by simp [argmaxLC] at hb
  | a :: l, b, hb => by
    simp only [argmaxLC, val_bind] at hb
    rcases hr : (argmaxLC fC l).val with _ | c
    · rw [hr] at hb
      simp only [val_pure, Option.some.injEq] at hb
      rw [← hb]; exact List.mem_cons_self
    · rw [hr] at hb
      simp only [val_bind, ltC_val, val_pure] at hb
      split_ifs at hb with hc
      · rw [← Option.some.inj hb]
        exact List.mem_cons_of_mem _ (argmaxLC_mem fC l c hr)
      · rw [← Option.some.inj hb]; exact List.mem_cons_self

lemma argmaxLC_cost_le (fC : β → Cnt ℕ) {B Z : ℕ} :
    ∀ l : List β, (∀ a ∈ l, (fC a).cost ≤ B) → (∀ a ∈ l, (fC a).val < 2 ^ Z) →
      (argmaxLC fC l).cost ≤ l.length * (2 * B + cB Z + 1)
  | [], _, _ => by simp [argmaxLC]
  | a :: l, h, hv => by
    have ih := argmaxLC_cost_le fC l (fun x hx => h x (List.mem_cons_of_mem _ hx))
      (fun x hx => hv x (List.mem_cons_of_mem _ hx))
    simp only [argmaxLC, cost_bind, cost_tick, List.length_cons]
    rcases hr : (argmaxLC fC l).val with _ | b
    · simp only [cost_pure]; nlinarith
    · have hb := argmaxLC_mem fC l b hr
      simp only [cost_bind, ltC_cost, cost_pure]
      have h1 := h b (List.mem_cons_of_mem _ hb)
      have h2 := h a List.mem_cons_self
      have h3 := cN_le_cB (hv a List.mem_cons_self) (hv b (List.mem_cons_of_mem _ hb))
      nlinarith

/-- **A counted search for a first success** (`List.findSome?`): one more operation per element
tried. -/
def findSomeC (fC : β → Cnt (Option γ)) : List β → Cnt (Option γ)
  | [] => pure none
  | a :: l => do
    let r ← fC a
    tick 1
    match r with
    | some b => pure (some b)
    | none => findSomeC fC l

@[simp] lemma findSomeC_val (fC : β → Cnt (Option γ)) :
    ∀ l : List β, (findSomeC fC l).val = l.findSome? fun a => (fC a).val
  | [] => rfl
  | a :: l => by
    simp only [findSomeC, val_bind, List.findSome?_cons]
    rcases (fC a).val with _ | b
    · exact findSomeC_val fC l
    · rfl

/-- The cost of a search for a first success: at most the costs of all the elements, one more
each. -/
lemma findSomeC_cost_le (fC : β → Cnt (Option γ)) :
    ∀ l : List β, (findSomeC fC l).cost ≤ (l.map fun a => (fC a).cost + 1).sum
  | [] => by simp [findSomeC]
  | a :: l => by
    have ih := findSomeC_cost_le fC l
    simp only [findSomeC, cost_bind, cost_tick, List.map_cons, List.sum_cons]
    split
    · simp only [cost_pure]; omega
    · omega

/-! ### Integer functions -/

/-- `⌊log₂ n⌋` by halving, with fuel. -/
def logAux : ℕ → ℕ → Cnt ℕ
  | 0, _ => pure 0
  | k + 1, n => do
    let c ← ltC n 2
    if c then pure 0 else do
      let q ← divC n 2
      let l ← logAux k q
      addN l 1

/-- **The counted logarithm** `⌊log₂ n⌋` (`Nat.log 2 n`), by halving. -/
def logTwoC (n : ℕ) : Cnt ℕ := logAux n n

lemma logAux_val : ∀ k n, n ≤ k → (logAux k n).val = Nat.log 2 n
  | 0, n, h => by
    obtain rfl : n = 0 := by omega
    rfl
  | k + 1, n, h => by
    by_cases hn : n < 2
    · simp [logAux, hn, Nat.log_of_lt hn]
    · have hq : n / 2 ≤ k := by omega
      simp only [logAux, val_bind, ltC_val, hn, decide_false, Bool.false_eq_true, if_false,
        divC_val, addN_val, logAux_val k (n / 2) hq]
      rw [Nat.log_of_one_lt_of_le (n := n) (by norm_num) (by omega)]

@[simp] lemma logTwoC_val (n : ℕ) : (logTwoC n).val = Nat.log 2 n := logAux_val n n le_rfl

lemma logAux_cost_le {Z : ℕ} (h2 : 2 < 2 ^ Z) :
    ∀ k n, n ≤ k → n < 2 ^ Z → (logAux k n).cost ≤ (Nat.log 2 n + 1) * (3 * cB Z)
  | 0, n, _, _ => by simp [logAux]
  | k + 1, n, h, hZ => by
    by_cases hn : n < 2
    · simp only [logAux, cost_bind, ltC_cost, ltC_val, hn, decide_true, if_true, cost_pure]
      have := cN_le_cB hZ h2
      nlinarith
    · have hq : n / 2 ≤ k := by omega
      have hqZ : n / 2 < 2 ^ Z := lt_of_le_of_lt (Nat.div_le_self _ _) hZ
      have ih := logAux_cost_le h2 k (n / 2) hq hqZ
      simp only [logAux, cost_bind, ltC_cost, ltC_val, hn, decide_false, Bool.false_eq_true,
        if_false, divC_cost, divC_val, addN_cost, logAux_val k (n / 2) hq]
      rw [Nat.log_of_one_lt_of_le (n := n) (by norm_num) (by omega)]
      have h1 := cN_le_cB hZ h2
      have hl : Nat.log 2 (n / 2) < 2 ^ Z := lt_of_le_of_lt (Nat.log_le_self 2 _) hqZ
      have h3 := cN_le_cB hl (show 1 < 2 ^ Z by omega)
      nlinarith

/-- The cost of the counted logarithm of `n < 2^Z`: at most `3 Z cB Z`. -/
lemma logTwoC_cost_le {Z n : ℕ} (h2 : 2 < 2 ^ Z) (hn : n < 2 ^ Z) :
    (logTwoC n).cost ≤ Z * (3 * cB Z) := by
  have h := logAux_cost_le h2 n n le_rfl hn
  have hl : Nat.log 2 n < Z := by
    rcases Nat.eq_zero_or_pos n with rfl | hpos
    · simp only [Nat.log_zero_right]
      by_contra hZ
      have : Z = 0 := by omega
      subst this
      norm_num at h2
    · exact Nat.log_lt_of_lt_pow (by omega) hn
  calc (logTwoC n).cost ≤ (Nat.log 2 n + 1) * (3 * cB Z) := h
    _ ≤ Z * (3 * cB Z) := Nat.mul_le_mul_right _ (by omega)

/-- `⌈log₂ n⌉` by an upward scan of `k` with `p = 2^k`, with fuel. -/
def clogAux (n : ℕ) : ℕ → ℕ → ℕ → Cnt ℕ
  | 0, k, _ => pure k
  | f + 1, k, p => do
    let c ← ltC p n
    if c then do
      let k' ← addN k 1
      let p' ← addN p p
      clogAux n f k' p'
    else pure k

/-- **The counted ceiling logarithm** `⌈log₂ n⌉` (`Nat.clog 2 n`): the least `k` with
`n ≤ 2^k`. -/
def clogTwoC (n : ℕ) : Cnt ℕ := clogAux n n 0 1

lemma clogAux_val (n : ℕ) : ∀ f k, (∀ j < k, 2 ^ j < n) → Nat.clog 2 n ≤ k + f →
    (clogAux n f k (2 ^ k)).val = Nat.clog 2 n
  | 0, k, hk, hf => by
    simp only [clogAux, val_pure]
    have h1 : k ≤ Nat.clog 2 n := by
      by_contra hc
      have := hk (Nat.clog 2 n) (by omega)
      have h2 : n ≤ 2 ^ Nat.clog 2 n := Nat.le_pow_clog (by norm_num) n
      omega
    omega
  | f + 1, k, hk, hf => by
    simp only [clogAux, val_bind, ltC_val]
    by_cases hp : 2 ^ k < n
    · simp only [hp, decide_true, if_true, val_bind, addN_val]
      rw [show 2 ^ k + 2 ^ k = 2 ^ (k + 1) by ring]
      refine clogAux_val n f (k + 1) (fun j hj => ?_) (by omega)
      rcases Nat.lt_succ_iff_lt_or_eq.1 hj with h | rfl
      · exact hk j h
      · exact hp
    · simp only [hp, decide_false, Bool.false_eq_true, if_false, val_pure]
      have h1 : Nat.clog 2 n ≤ k := (Nat.clog_le_iff_le_pow (by norm_num)).2 (by omega)
      have h2 : k ≤ Nat.clog 2 n := by
        by_contra hc
        have := hk (Nat.clog 2 n) (by omega)
        have h3 : n ≤ 2 ^ Nat.clog 2 n := Nat.le_pow_clog (by norm_num) n
        omega
      omega

@[simp] lemma clogTwoC_val (n : ℕ) : (clogTwoC n).val = Nat.clog 2 n := by
  have hn : n ≤ 2 ^ n := Nat.lt_two_pow_self.le
  have hc : Nat.clog 2 n ≤ 0 + n := by
    rw [Nat.zero_add]
    exact (Nat.clog_le_iff_le_pow (by norm_num)).2 hn
  have h := clogAux_val n n 0 (fun j hj => absurd hj (Nat.not_lt_zero j)) hc
  rw [pow_zero] at h
  exact h

lemma clogAux_cost_le {Z : ℕ} (n : ℕ) (hZ : 2 * n + 1 < 2 ^ Z) :
    ∀ f k, (∀ j < k, 2 ^ j < n) → (clogAux n f k (2 ^ k)).cost ≤ f * (3 * cB Z)
  | 0, k, _ => by simp [clogAux]
  | f + 1, k, hk => by
    have hkn : k ≤ n := by
      rcases Nat.eq_zero_or_pos k with h0 | hpos
      · omega
      · have := hk (k - 1) (by omega)
        have h2 : k - 1 < 2 ^ (k - 1) := Nat.lt_two_pow_self
        omega
    have hpk : 2 ^ k ≤ 2 * n + 1 := by
      rcases Nat.eq_zero_or_pos k with h0 | hpos
      · subst h0; omega
      · have := hk (k - 1) (by omega)
        have e : 2 ^ k = 2 * 2 ^ (k - 1) := by
          rw [← pow_succ']; congr 1; omega
        omega
    simp only [clogAux, cost_bind, ltC_cost, ltC_val]
    have h1 : cN (2 ^ k) n ≤ cB Z := cN_le_cB (by omega) (by omega)
    by_cases hp : 2 ^ k < n
    · simp only [hp, decide_true, if_true, cost_bind, addN_cost, addN_val]
      rw [show 2 ^ k + 2 ^ k = 2 ^ (k + 1) by ring]
      have ih := clogAux_cost_le n hZ f (k + 1) (fun j hj => by
        rcases Nat.lt_succ_iff_lt_or_eq.1 hj with h | rfl
        · exact hk j h
        · exact hp)
      have h2 : cN k 1 ≤ cB Z := cN_le_cB (by omega) (by omega)
      have h3 : cN (2 ^ k) (2 ^ k) ≤ cB Z := cN_le_cB (by omega) (by omega)
      nlinarith
    · simp only [hp, decide_false, Bool.false_eq_true, if_false, cost_pure]
      nlinarith

/-- The cost of the counted ceiling logarithm: at most `3 n cB Z` for `2n + 1 < 2^Z`. -/
lemma clogTwoC_cost_le {Z n : ℕ} (hZ : 2 * n + 1 < 2 ^ Z) :
    (clogTwoC n).cost ≤ n * (3 * cB Z) := by
  have h := clogAux_cost_le n hZ n 0 (fun j hj => absurd hj (Nat.not_lt_zero j))
  rw [pow_zero] at h
  exact h

/-- `⌊√n⌋` by an upward scan of `r` while `(r + 1)² ≤ n`, with fuel. -/
def sqrtAux (n : ℕ) : ℕ → ℕ → Cnt ℕ
  | 0, r => pure r
  | f + 1, r => do
    let r1 ← addN r 1
    let s ← mulC r1 r1
    let c ← ltC n s
    if c then pure r else sqrtAux n f r1

/-- **The counted square root** `⌊√n⌋` (`Nat.sqrt n`). -/
def sqrtC (n : ℕ) : Cnt ℕ := sqrtAux n (n + 1) 0

lemma sqrtAux_val (n : ℕ) : ∀ f r, r * r ≤ n → Nat.sqrt n < r + f →
    (sqrtAux n f r).val = Nat.sqrt n
  | 0, r, hr, hf => by
    have := Nat.le_sqrt.2 hr
    omega
  | f + 1, r, hr, hf => by
    simp only [sqrtAux, val_bind, addN_val, mulC_val, ltC_val]
    by_cases hc : n < (r + 1) * (r + 1)
    · simp only [hc, decide_true, if_true, val_pure]
      exact (Nat.eq_sqrt.2 ⟨hr, hc⟩)
    · simp only [hc, decide_false, Bool.false_eq_true, if_false]
      exact sqrtAux_val n f (r + 1) (by omega) (by omega)

@[simp] lemma sqrtC_val (n : ℕ) : (sqrtC n).val = Nat.sqrt n :=
  sqrtAux_val n (n + 1) 0 (by simp) (by have := Nat.sqrt_le_self n; omega)

lemma sqrtAux_cost_le {Z : ℕ} (n : ℕ) (hZ : 4 * (n + 1) < 2 ^ Z) :
    ∀ f r, r * r ≤ n → (sqrtAux n f r).cost ≤ f * (3 * cB Z)
  | 0, r, _ => by simp [sqrtAux]
  | f + 1, r, hr => by
    have hrn : r ≤ n := by nlinarith
    have hr1 : (r + 1) * (r + 1) ≤ 4 * (n + 1) := by nlinarith
    simp only [sqrtAux, cost_bind, addN_cost, addN_val, mulC_cost, mulC_val, ltC_cost, ltC_val]
    have h1 : cN r 1 ≤ cB Z := cN_le_cB (by omega) (by omega)
    have h2 : cN (r + 1) (r + 1) ≤ cB Z := cN_le_cB (by nlinarith) (by nlinarith)
    have h3 : cN n ((r + 1) * (r + 1)) ≤ cB Z := cN_le_cB (by omega) (by omega)
    by_cases hc : n < (r + 1) * (r + 1)
    · simp only [hc, decide_true, if_true, cost_pure]
      nlinarith
    · simp only [hc, decide_false, Bool.false_eq_true, if_false]
      have ih := sqrtAux_cost_le n hZ f (r + 1) (by omega)
      nlinarith

lemma sqrtC_cost_le {Z n : ℕ} (hZ : 4 * (n + 1) < 2 ^ Z) :
    (sqrtC n).cost ≤ (n + 1) * (3 * cB Z) :=
  sqrtAux_cost_le n hZ (n + 1) 0 (by simp)

/-- **The counted ceiling square root** `⌈√n⌉` (`BankD.ceilSqrt`). -/
def ceilSqrtC (n : ℕ) : Cnt ℕ := do
  let s ← sqrtC n
  let s2 ← mulC s s
  let e ← eqN s2 n
  if e then pure s else addN s 1

@[simp] lemma ceilSqrtC_val (n : ℕ) : (ceilSqrtC n).val = BankD.ceilSqrt n := by
  simp only [ceilSqrtC, val_bind, sqrtC_val, mulC_val, eqN_val, BankD.ceilSqrt]
  by_cases h : Nat.sqrt n * Nat.sqrt n = n
  · simp [h]
  · simp [h]

lemma ceilSqrtC_cost_le {Z n : ℕ} (hZ : 4 * (n + 1) < 2 ^ Z) :
    (ceilSqrtC n).cost ≤ (n + 4) * (3 * cB Z) := by
  have h1 := sqrtC_cost_le hZ
  have hs : Nat.sqrt n * Nat.sqrt n ≤ n := Nat.sqrt_le n
  have hs' : Nat.sqrt n ≤ n := Nat.sqrt_le_self n
  simp only [ceilSqrtC, cost_bind, sqrtC_val, mulC_cost, mulC_val, eqN_cost, eqN_val]
  have h2 : cN (Nat.sqrt n) (Nat.sqrt n) ≤ cB Z := cN_le_cB (by omega) (by omega)
  have h3 : cN (Nat.sqrt n * Nat.sqrt n) n ≤ cB Z := cN_le_cB (by omega) (by omega)
  have h4 : cN (Nat.sqrt n) 1 ≤ cB Z := cN_le_cB (by omega) (by omega)
  split
  · simp only [cost_pure]; nlinarith
  · simp only [addN_cost]; nlinarith

/-- **The counted power** `a^n`, by `n` multiplications. -/
def powC (a : ℕ) : ℕ → Cnt ℕ
  | 0 => pure 1
  | n + 1 => do
    let p ← powC a n
    mulC p a

@[simp] lemma powC_val (a : ℕ) : ∀ n, (powC a n).val = a ^ n
  | 0 => rfl
  | n + 1 => by simp [powC, powC_val a n, pow_succ]

lemma powC_cost_le {Z : ℕ} (a : ℕ) (ha : a < 2 ^ Z) (h1 : 1 < 2 ^ Z) :
    ∀ n, a ^ n < 2 ^ Z → (powC a n).cost ≤ n * cB Z
  | 0, _ => by simp [powC]
  | n + 1, h => by
    have hle : a ^ n < 2 ^ Z := by
      rcases Nat.eq_zero_or_pos a with h0 | hpos
      · subst h0
        rcases Nat.eq_zero_or_pos n with hn | hn
        · subst hn; simpa using h1
        · rw [zero_pow (by omega)]; exact Nat.two_pow_pos Z
      · exact lt_of_le_of_lt (Nat.pow_le_pow_right hpos (Nat.le_succ n)) h
    have ih := powC_cost_le a ha h1 n hle
    simp only [powC, cost_bind, mulC_cost, powC_val]
    have := cN_le_cB hle ha
    nlinarith

end Plan

end Gen

end Graded
