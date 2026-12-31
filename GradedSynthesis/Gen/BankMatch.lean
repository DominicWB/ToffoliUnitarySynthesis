import GradedSynthesis.Gen.BankBase
import GradedSynthesis.Bank.Matching

/-!
# The routing checker, counted: bipartite matching by augmenting paths

The generators use it for the links of a destination list (`Gen/BankRoute.lean`) and for the
two-colouring behind the switch settings of Lemma C.1 (`Gen/BankBenesD.lean`); the proof of
Lemma C.1 finds that colouring by alternating the edges around each cycle instead.

`Bank.Matching.solve adj` matches the destinations `0, …, h − 1` in turn into the positions,
each destination having the three links `adj u 0, adj u 1, adj u 2`, by augmenting paths; it
succeeds exactly when an injective choice of links exists (`Matching.solve_isSome_iff`). This
file is its counted implementation on explicit data, step by step the same algorithm:

* a destination `u` and a link `l` are numbers; a position `p` is the number `e p` for an
  injective numbering `e`, and the adjacency is a counted family `adjR u l` with value
  `e (adj u l)`;
* a partial assignment `mt` is the list `mtE mt` of the links of `0, …, h − 1`, the positions
  they occupy the list `posE adj e mt`, a set of destinations its characteristic list `setE S`;
* `isOwnerR`, `ownerR` (first owner of a position), `nbrOwnersR`, `stepRR` (one round of
  alternating reachability), `reachTR` (the rounds `0, …, h`), `reachR`, `levR` (the first round
  reaching a destination), `pairsR`, `predR`, `rpathR` (the alternating path), `lkR`, `updR`
  (reassignment), `freeEndR`, `augmentR`, `runFromR`, `solveR`.

Each has a value lemma identifying it with the abstract step (`*_val`); in particular
**`solveR_val`**: `solveR h adjR` returns the links found by `Matching.solve adj`, as numbers,
and `solveR_isSome_iff`: it succeeds exactly when an injective choice of links exists. The cost
lemmas bound the charges by explicit polynomials: with `N = h + 1`, positions and `h + 1` below
`2^Z` and adjacency calls of cost at most `ca`, **`solveR_cost_le`**:
`cost ≤ 120 N^4 (N + cB Z + ca)`, the `O(h^4)` operation count of `Matching.solveOps_le` with
every operation and every list lookup charged (one augmentation costs `O(N^3)` operations:
`N` rounds of reachability, each with `3N` owner lookups of `O(N)` operations on lists).
-/

namespace Graded

namespace Gen

namespace Bank

namespace Matching

open Exec Graded.Bank

set_option linter.unusedSectionVars false

/-! ### Encodings -/

section Enc

variable {h : ℕ} {P : Type} [DecidableEq P]

/-- A partial assignment as the list of the links of the destinations `0, …, h − 1`. -/
def mtE (mt : Graded.Bank.Matching.PM h) : List (Option ℕ) :=
  (List.finRange h).map fun u => (mt u).map Fin.val

/-- The positions occupied by the matched destinations `0, …, h − 1`, numbered by `e`. -/
def posE (adj : Fin h → Fin 3 → P) (e : P → ℕ) (mt : Graded.Bank.Matching.PM h) :
    List (Option ℕ) :=
  (List.finRange h).map fun u => (mt u).map fun l => e (adj u l)

/-- A set of destinations as its characteristic list. -/
def setE (S : Finset (Fin h)) : List Bool := (List.finRange h).map fun u => decide (u ∈ S)

/-- A pair (destination, link) as numbers. -/
def prE (x : Fin h × Fin 3) : ℕ × ℕ := ((x.1 : ℕ), (x.2 : ℕ))

lemma getD_mtE (mt : Graded.Bank.Matching.PM h) (u : Fin h) :
    (mtE mt).getD u none = (mt u).map Fin.val :=
  getD_map_finRange _ u none

lemma getD_posE (adj : Fin h → Fin 3 → P) (e : P → ℕ) (mt : Graded.Bank.Matching.PM h)
    (u : Fin h) : (posE adj e mt).getD u none = (mt u).map fun l => e (adj u l) :=
  getD_map_finRange _ u none

lemma getD_setE (S : Finset (Fin h)) (u : Fin h) : (setE S).getD u false = decide (u ∈ S) :=
  getD_map_finRange _ u false

lemma length_setE (S : Finset (Fin h)) : (setE S).length = h := by simp [setE]

lemma prE_injective : Function.Injective (prE : Fin h × Fin 3 → ℕ × ℕ) := by
  rintro ⟨a, b⟩ ⟨c, d⟩ hx
  simp only [prE, Prod.mk.injEq] at hx
  rw [Fin.ext hx.1, Fin.ext hx.2]

lemma range_three : List.range 3 = [0, 1, 2] := rfl

lemma map_val_finRange_three : (List.finRange 3).map Fin.val = [0, 1, 2] := by
  rw [map_val_finRange]; rfl

end Enc

/-! ### Owners -/

section Owner

variable {h : ℕ} {P : Type} [DecidableEq P] (adj : Fin h → Fin 3 → P) {e : P → ℕ}

/-- The counted test `o = some x`. -/
def eqSomeR (x : ℕ) : Option ℕ → Cnt Bool
  | some y => eqN y x
  | none => pure false

@[simp] lemma eqSomeR_val (x : ℕ) (o : Option ℕ) : (eqSomeR x o).val = decide (o = some x) := by
  cases o <;> simp [eqSomeR]

/-- **The counted owner test**: destination `u` occupies the position numbered `x`. -/
def isOwnerR (posL : List (Option ℕ)) (x u : ℕ) : Cnt Bool := do
  let o ← nthC none posL u
  eqSomeR x o

lemma isOwnerR_val' (posL : List (Option ℕ)) (x u : ℕ) :
    (isOwnerR posL x u).val = decide (posL.getD u none = some x) := by
  simp [isOwnerR]

lemma isOwnerR_val (he : Function.Injective e) (mt : Graded.Bank.Matching.PM h) (p : P)
    (u : Fin h) :
    (isOwnerR (posE adj e mt) (e p) u).val = Graded.Bank.Matching.isOwner adj mt p u := by
  rw [isOwnerR_val', getD_posE, Graded.Bank.Matching.isOwner]
  cases mt u with
  | none => simp
  | some l => simp [he.eq_iff]

/-- **The counted owner of a position**: the first destination occupying it. -/
def ownerR (h : ℕ) (posL : List (Option ℕ)) (x : ℕ) : Cnt (Option ℕ) := do
  let us ← Gen.rangeC h
  findC (isOwnerR posL x) us

lemma ownerR_val (he : Function.Injective e) (mt : Graded.Bank.Matching.PM h) (p : P) :
    (ownerR h (posE adj e mt) (e p)).val = (Graded.Bank.Matching.owner adj mt p).map Fin.val := by
  simp only [ownerR, val_bind, findC_val, rangeC_val', ← map_val_finRange, List.find?_map]
  congr 1
  unfold Graded.Bank.Matching.owner
  congr 1
  funext u
  exact isOwnerR_val adj he mt p u

/-- The owner found is a destination. -/
lemma ownerR_lt {h : ℕ} {posL : List (Option ℕ)} {x w : ℕ} (hw : (ownerR h posL x).val = some w) :
    w < h := by
  simp only [ownerR, val_bind, findC_val, rangeC_val'] at hw
  exact List.mem_range.1 (List.mem_of_find?_eq_some hw)

/-- **The counted owners of the neighbours** of `v`, link by link. -/
def nbrOwnersR (h : ℕ) (adjR : ℕ → ℕ → Cnt ℕ) (posL : List (Option ℕ)) (v : ℕ) :
    Cnt (List (Option ℕ)) :=
  mapC (fun l => do let x ← adjR v l; ownerR h posL x) [0, 1, 2]

lemma nbrOwnersR_val (he : Function.Injective e) (adjR : ℕ → ℕ → Cnt ℕ)
    (hadj : ∀ (u : Fin h) (l : Fin 3), (adjR u l).val = e (adj u l))
    (mt : Graded.Bank.Matching.PM h) (v : Fin h) :
    (nbrOwnersR h adjR (posE adj e mt) v).val =
      (List.finRange 3).map fun l => (Graded.Bank.Matching.owner adj mt (adj v l)).map Fin.val := by
  simp only [nbrOwnersR, mapC_val, val_bind]
  rw [← map_val_finRange_three, List.map_map]
  refine List.map_congr_left fun l _ => ?_
  simp only [Function.comp_apply]
  rw [hadj v l, ownerR_val adj he]

/-- Membership in the owners of the neighbours. -/
lemma mem_nbrOwnersR (he : Function.Injective e) (adjR : ℕ → ℕ → Cnt ℕ)
    (hadj : ∀ (u : Fin h) (l : Fin 3), (adjR u l).val = e (adj u l))
    (mt : Graded.Bank.Matching.PM h) (v w : Fin h) :
    some (w : ℕ) ∈ (nbrOwnersR h adjR (posE adj e mt) v).val ↔
      w ∈ Graded.Bank.Matching.nbrOwners adj mt v := by
  rw [nbrOwnersR_val adj he adjR hadj, Graded.Bank.Matching.mem_nbrOwners, List.mem_map]
  constructor
  · rintro ⟨l, -, hl⟩
    refine ⟨l, ?_⟩
    cases ho : Graded.Bank.Matching.owner adj mt (adj v l) with
    | none => rw [ho] at hl; cases hl
    | some w' =>
      rw [ho, Option.map_some, Option.some.injEq] at hl
      rw [Fin.ext hl]
  · rintro ⟨l, hl⟩
    exact ⟨l, List.mem_finRange l, by rw [hl]; rfl⟩

end Owner

/-! ### Alternating reachability -/

section Reach

variable {h : ℕ} {P : Type} [DecidableEq P] (adj : Fin h → Fin 3 → P) {e : P → ℕ}

/-- The counted owners of the neighbours of the members of `S`. -/
def addsR (h : ℕ) (adjR : ℕ → ℕ → Cnt ℕ) (posL : List (Option ℕ)) (S : List Bool) :
    Cnt (List (Option ℕ)) := do
  let us ← Gen.rangeC h
  flatMapC (fun v => do
    let b ← nthC false S v
    if b then nbrOwnersR h adjR posL v else pure []) us

/-- **One counted round of alternating reachability**: the owners of the neighbours of the
members of `S` are collected, then added. -/
def stepRR (h : ℕ) (adjR : ℕ → ℕ → Cnt ℕ) (posL : List (Option ℕ)) (S : List Bool) :
    Cnt (List Bool) := do
  let adds ← addsR h adjR posL S
  let us ← Gen.rangeC h
  mapC (fun w => do
    let a ← nthC false S w
    if a then pure true
    else anyC (eqSomeR w) adds) us

lemma stepRR_val (he : Function.Injective e) (adjR : ℕ → ℕ → Cnt ℕ)
    (hadj : ∀ (u : Fin h) (l : Fin 3), (adjR u l).val = e (adj u l))
    (mt : Graded.Bank.Matching.PM h) (S : Finset (Fin h)) :
    (stepRR h adjR (posE adj e mt) (setE S)).val =
      setE (Graded.Bank.Matching.stepR adj mt S) := by
  simp only [stepRR, addsR, val_bind, mapC_val, rangeC_val', flatMapC_val]
  rw [← map_val_finRange, List.map_map, List.flatMap_map]
  conv_rhs => rw [setE]
  refine List.map_congr_left fun w _ => ?_
  simp only [Function.comp_apply, nthC_val, getD_setE]
  have key : w ∈ Graded.Bank.Matching.stepR adj mt S ↔
      w ∈ S ∨ ∃ v ∈ S, w ∈ Graded.Bank.Matching.nbrOwners adj mt v := by
    simp only [Graded.Bank.Matching.stepR, Finset.mem_union, Finset.mem_biUnion]
  by_cases hw : w ∈ S
  · have hR : w ∈ Graded.Bank.Matching.stepR adj mt S := key.2 (Or.inl hw)
    simp only [hw, hR, decide_true, if_true, val_pure]
  · have hR : decide (w ∈ Graded.Bank.Matching.stepR adj mt S) =
        decide (∃ v ∈ S, w ∈ Graded.Bank.Matching.nbrOwners adj mt v) :=
      decide_eq_decide.2 (by rw [key]; simp [hw])
    rw [hR, if_neg (by simpa using hw), anyC_val]
    simp only [eqSomeR_val]
    rw [Bool.eq_iff_iff]
    simp only [decide_eq_true_eq, List.any_eq_true]
    constructor
    · rintro ⟨o, ho, hoe⟩
      subst hoe
      obtain ⟨v, -, hv⟩ := List.mem_flatMap.1 ho
      by_cases hvS : v ∈ S
      · simp only [hvS, if_true] at hv
        exact ⟨v, hvS, (mem_nbrOwnersR adj he adjR hadj mt v w).1 hv⟩
      · simp [hvS] at hv
    · rintro ⟨v, hvS, hwv⟩
      refine ⟨some (w : ℕ), List.mem_flatMap.2 ⟨v, List.mem_finRange v, ?_⟩, rfl⟩
      simp only [hvS, if_true]
      exact (mem_nbrOwnersR adj he adjR hadj mt v w).2 hwv

/-- The counted characteristic list of `{j}`. -/
def singR (h j : ℕ) : Cnt (List Bool) := do
  let us ← Gen.rangeC h
  mapC (fun u => eqN u j) us

lemma singR_val (j : Fin h) : (singR h j).val = setE ({j} : Finset (Fin h)) := by
  simp only [singR, val_bind, mapC_val, rangeC_val', eqN_val, setE, Finset.mem_singleton]
  rw [← map_val_finRange, List.map_map]
  refine List.map_congr_left fun u _ => ?_
  simp [Fin.val_inj]

/-- The successive results of a counted step, `S, step S, …` (`n + 1` lists). -/
def roundsC (step : List Bool → Cnt (List Bool)) : ℕ → List Bool → Cnt (List (List Bool))
  | 0, S => do tick 1; pure [S]
  | n + 1, S => do
    let S' ← step S
    let rest ← roundsC step n S'
    tick 1
    pure (S :: rest)

lemma roundsC_val (he : Function.Injective e) (adjR : ℕ → ℕ → Cnt ℕ)
    (hadj : ∀ (u : Fin h) (l : Fin 3), (adjR u l).val = e (adj u l))
    (mt : Graded.Bank.Matching.PM h) (j : Fin h) :
    ∀ n t₀, (roundsC (stepRR h adjR (posE adj e mt)) n
      (setE (Graded.Bank.Matching.reachT adj mt j t₀))).val =
      (List.range (n + 1)).map fun t => setE (Graded.Bank.Matching.reachT adj mt j (t₀ + t))
  | 0, t₀ => by simp [roundsC]
  | n + 1, t₀ => by
    simp only [roundsC, val_bind, val_pure]
    rw [stepRR_val adj he adjR hadj mt]
    have e1 : Graded.Bank.Matching.stepR adj mt (Graded.Bank.Matching.reachT adj mt j t₀) =
        Graded.Bank.Matching.reachT adj mt j (t₀ + 1) := rfl
    rw [e1, roundsC_val he adjR hadj mt j n (t₀ + 1), List.range_succ_eq_map (n := n + 1),
      List.map_cons, List.map_map]
    congr 1
    refine List.map_congr_left fun t _ => ?_
    simp only [Function.comp_apply]
    congr 2
    omega

/-- **The counted rounds of reachability** from `j`: the characteristic lists of
`reachT 0, …, reachT h`. -/
def reachTR (h : ℕ) (adjR : ℕ → ℕ → Cnt ℕ) (posL : List (Option ℕ)) (j : ℕ) :
    Cnt (List (List Bool)) := do
  let S₀ ← singR h j
  roundsC (stepRR h adjR posL) h S₀

lemma reachTR_val (he : Function.Injective e) (adjR : ℕ → ℕ → Cnt ℕ)
    (hadj : ∀ (u : Fin h) (l : Fin 3), (adjR u l).val = e (adj u l))
    (mt : Graded.Bank.Matching.PM h) (j : Fin h) :
    (reachTR h adjR (posE adj e mt) j).val =
      (List.range (h + 1)).map fun t => setE (Graded.Bank.Matching.reachT adj mt j t) := by
  simp only [reachTR, val_bind]
  rw [singR_val, show ({j} : Finset (Fin h)) = Graded.Bank.Matching.reachT adj mt j 0 from rfl,
    roundsC_val adj he adjR hadj mt j h 0]
  simp

lemma getD_rounds (adj : Fin h → Fin 3 → P) (mt : Graded.Bank.Matching.PM h) (j : Fin h)
    {t : ℕ} (ht : t ≤ h) :
    ((List.range (h + 1)).map fun t => setE (Graded.Bank.Matching.reachT adj mt j t)).getD t [] =
      setE (Graded.Bank.Matching.reachT adj mt j t) := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range (by omega)]
  rfl

/-- **The counted reachability set** (round `h`). -/
def reachR (h : ℕ) (rounds : List (List Bool)) : Cnt (List Bool) := nthC [] rounds h

lemma reachR_val (mt : Graded.Bank.Matching.PM h) (j : Fin h) :
    (reachR h ((List.range (h + 1)).map fun t =>
      setE (Graded.Bank.Matching.reachT adj mt j t))).val =
      setE (Graded.Bank.Matching.reach adj mt j) := by
  rw [reachR, nthC_val, getD_rounds adj mt j le_rfl]
  rfl

/-- **The counted level** of `u`: the first round containing it (`h` if none). -/
def levR (h : ℕ) (rounds : List (List Bool)) (u : ℕ) : Cnt ℕ := do
  let ts ← Gen.rangeC (h + 1)
  let r ← findC (fun t => do
    let c ← eqN t h
    if c then pure true else do
      let R ← nthC [] rounds t
      nthC false R u) ts
  pure (r.getD h)

lemma find?_range_eq_find {n : ℕ} (q : ℕ → Bool) (Q : ℕ → Prop) [DecidablePred Q]
    (hex : ∃ t, Q t) (hq : ∀ t, t < n → (q t = true ↔ Q t)) (hlt : Nat.find hex < n) :
    (List.range n).find? q = some (Nat.find hex) := by
  rw [List.find?_range_eq_some]
  refine ⟨(hq _ hlt).2 (Nat.find_spec hex), List.mem_range.2 hlt, fun i hi => ?_⟩
  have hmin := Nat.find_min hex hi
  have : ¬ q i = true := fun hqi => hmin ((hq i (by omega)).1 hqi)
  simpa using this

lemma levR_val (mt : Graded.Bank.Matching.PM h) (j u : Fin h) :
    (levR h ((List.range (h + 1)).map fun t =>
      setE (Graded.Bank.Matching.reachT adj mt j t)) u).val =
      Graded.Bank.Matching.lev adj mt j u := by
  simp only [levR, val_bind, val_pure, findC_val, rangeC_val']
  have hle : Graded.Bank.Matching.lev adj mt j u ≤ h := Nat.find_min' _ (Or.inr rfl)
  unfold Graded.Bank.Matching.lev at hle ⊢
  rw [find?_range_eq_find _ _ _ (fun t ht => ?_) (by omega)]
  · rfl
  · simp only [eqN_val]
    by_cases hth : t = h
    · simp [hth]
    · simp only [hth, decide_false, Bool.false_eq_true, if_false, val_bind, nthC_val,
        getD_rounds adj mt j (show t ≤ h by omega), getD_setE, decide_eq_true_eq, or_false]

end Reach

/-! ### Predecessors and the alternating path -/

section Path

variable {h : ℕ} {P : Type} [DecidableEq P] (adj : Fin h → Fin 3 → P) {e : P → ℕ}

/-- **The counted pairs** `(u, l)`, destinations outer, links inner. -/
def pairsR (h : ℕ) : Cnt (List (ℕ × ℕ)) := do
  let us ← Gen.rangeC h
  flatMapC (fun u => mapC (fun l => pure (u, l)) [0, 1, 2]) us

lemma pairsR_val : (pairsR h).val = (Graded.Bank.Matching.pairs h).map prE := by
  simp only [pairsR, val_bind, flatMapC_val, mapC_val, val_pure, rangeC_val',
    Graded.Bank.Matching.pairs, List.map_flatMap, List.map_map]
  rw [← map_val_finRange, List.flatMap_map]
  refine List.flatMap_congr fun u _ => ?_
  rw [← map_val_finRange_three, List.map_map]
  rfl

/-- **The counted predecessor** of `u`: the first pair of the previous level whose position is
owned by `u`. -/
def predR (h : ℕ) (adjR : ℕ → ℕ → Cnt ℕ) (posL : List (Option ℕ)) (rounds : List (List Bool))
    (u : ℕ) : Cnt (Option (ℕ × ℕ)) := do
  let lv ← levR h rounds u
  let t ← subC lv 1
  let R ← nthC [] rounds t
  let ps ← pairsR h
  findC (fun x => do
    let b ← nthC false R x.1
    if b then do
      let y ← adjR x.1 x.2
      let o ← ownerR h posL y
      eqSomeR u o
    else pure false) ps

lemma predR_val (he : Function.Injective e) (adjR : ℕ → ℕ → Cnt ℕ)
    (hadj : ∀ (u : Fin h) (l : Fin 3), (adjR u l).val = e (adj u l))
    (mt : Graded.Bank.Matching.PM h) (j u : Fin h) :
    (predR h adjR (posE adj e mt) ((List.range (h + 1)).map fun t =>
      setE (Graded.Bank.Matching.reachT adj mt j t)) u).val =
      (Graded.Bank.Matching.pred adj mt j u).map prE := by
  simp only [predR, val_bind, levR_val adj mt j u, subC_val, findC_val, pairsR_val, List.find?_map]
  have hle : Graded.Bank.Matching.lev adj mt j u - 1 ≤ h := by
    have : Graded.Bank.Matching.lev adj mt j u ≤ h := Nat.find_min' _ (Or.inr rfl)
    omega
  rw [nthC_val, getD_rounds adj mt j hle]
  unfold Graded.Bank.Matching.pred
  congr 2
  funext x
  simp only [Function.comp_apply, prE, nthC_val, getD_setE]
  by_cases hx : x.1 ∈ Graded.Bank.Matching.reachT adj mt j (Graded.Bank.Matching.lev adj mt j u - 1)
  · simp only [hx, decide_true, if_true, true_and, val_bind]
    rw [hadj, ownerR_val adj he]
    cases Graded.Bank.Matching.owner adj mt (adj x.1 x.2) with
    | none => simp
    | some w => simp [Fin.val_inj]
  · simp [hx]

/-- **The counted alternating path** from `j` to `u` (fuel `n`), the most recent pair first. -/
def rpathR (h : ℕ) (adjR : ℕ → ℕ → Cnt ℕ) (posL : List (Option ℕ))
    (rounds : List (List Bool)) : ℕ → ℕ → Cnt (List (ℕ × ℕ))
  | 0, _ => do tick 1; pure []
  | n + 1, u => do
    let o ← predR h adjR posL rounds u
    tick 1
    match o with
    | some x => do
      let rest ← rpathR h adjR posL rounds n x.1
      pure (x :: rest)
    | none => pure []

lemma rpathR_val (he : Function.Injective e) (adjR : ℕ → ℕ → Cnt ℕ)
    (hadj : ∀ (u : Fin h) (l : Fin 3), (adjR u l).val = e (adj u l))
    (mt : Graded.Bank.Matching.PM h) (j : Fin h) :
    ∀ (n : ℕ) (u : Fin h), (rpathR h adjR (posE adj e mt) ((List.range (h + 1)).map fun t =>
      setE (Graded.Bank.Matching.reachT adj mt j t)) n u).val =
      (Graded.Bank.Matching.rpath adj mt j n u).map prE
  | 0, u => rfl
  | n + 1, u => by
    simp only [rpathR, val_bind, predR_val adj he adjR hadj mt j u, Graded.Bank.Matching.rpath]
    cases Graded.Bank.Matching.pred adj mt j u with
    | none => rfl
    | some x =>
      simp only [Option.map_some, val_bind, val_pure, List.map_cons]
      rw [show (prE x).1 = ((x.1 : Fin h) : ℕ) from rfl, rpathR_val he adjR hadj mt j n x.1]

end Path

/-! ### Reassignment and augmentation -/

section Aug

variable {h : ℕ} {P : Type} [DecidableEq P] (adj : Fin h → Fin 3 → P) {e : P → ℕ}

/-- **The counted link of `v` on a list of pairs** (`Matching.lk?`). -/
def lkR (aug : List (ℕ × ℕ)) (v : ℕ) : Cnt (Option ℕ) := do
  let r ← findC (fun x => eqN x.1 v) aug
  pure (r.map Prod.snd)

lemma lkR_val (aug : List (Fin h × Fin 3)) (v : Fin h) :
    (lkR (aug.map prE) v).val = (Graded.Bank.Matching.lk? aug v).map Fin.val := by
  simp only [lkR, val_bind, val_pure, findC_val, List.find?_map, eqN_val, Option.map_map,
    Graded.Bank.Matching.lk?]
  congr 1
  congr 1
  funext x
  simp [prE, Fin.val_inj]

/-- **The counted reassignment** of the destinations of a list of pairs (`Matching.upd`). -/
def updR (h : ℕ) (mtL : List (Option ℕ)) (aug : List (ℕ × ℕ)) : Cnt (List (Option ℕ)) := do
  let us ← Gen.rangeC h
  mapC (fun v => do
    let o ← lkR aug v
    match o with
    | some l => pure (some l)
    | none => nthC none mtL v) us

lemma updR_val (mt : Graded.Bank.Matching.PM h) (aug : List (Fin h × Fin 3)) :
    (updR h (mtE mt) (aug.map prE)).val = mtE (Graded.Bank.Matching.upd mt aug) := by
  simp only [updR, val_bind, mapC_val, rangeC_val']
  rw [← map_val_finRange, List.map_map, mtE]
  refine List.map_congr_left fun v _ => ?_
  simp only [Function.comp_apply, lkR_val, Graded.Bank.Matching.upd]
  cases Graded.Bank.Matching.lk? aug v with
  | none => simp
  | some l => simp

/-- **The counted free end**: the first reachable pair whose position is unowned. -/
def freeEndR (h : ℕ) (adjR : ℕ → ℕ → Cnt ℕ) (posL : List (Option ℕ)) (reachL : List Bool) :
    Cnt (Option (ℕ × ℕ)) := do
  let ps ← pairsR h
  findC (fun x => do
    let b ← nthC false reachL x.1
    if b then do
      let y ← adjR x.1 x.2
      let o ← ownerR h posL y
      pure o.isNone
    else pure false) ps

lemma freeEndR_val (he : Function.Injective e) (adjR : ℕ → ℕ → Cnt ℕ)
    (hadj : ∀ (u : Fin h) (l : Fin 3), (adjR u l).val = e (adj u l))
    (mt : Graded.Bank.Matching.PM h) (j : Fin h) :
    (freeEndR h adjR (posE adj e mt) (setE (Graded.Bank.Matching.reach adj mt j))).val =
      (Graded.Bank.Matching.freeEnd adj mt j).map prE := by
  simp only [freeEndR, val_bind, findC_val, pairsR_val, List.find?_map]
  unfold Graded.Bank.Matching.freeEnd
  congr 2
  funext x
  simp only [Function.comp_apply, prE, nthC_val, getD_setE]
  by_cases hx : x.1 ∈ Graded.Bank.Matching.reach adj mt j
  · simp only [hx, decide_true, if_true, true_and, val_bind, val_pure]
    rw [hadj, ownerR_val adj he]
    cases Graded.Bank.Matching.owner adj mt (adj x.1 x.2) <;> simp
  · simp [hx]

/-- **The counted occupied positions** of a partial assignment. -/
def ownedR (h : ℕ) (adjR : ℕ → ℕ → Cnt ℕ) (mtL : List (Option ℕ)) : Cnt (List (Option ℕ)) := do
  let us ← Gen.rangeC h
  mapC (fun u => do
    let o ← nthC none mtL u
    match o with
    | some l => do let x ← adjR u l; pure (some x)
    | none => pure none) us

lemma ownedR_val (adjR : ℕ → ℕ → Cnt ℕ)
    (hadj : ∀ (u : Fin h) (l : Fin 3), (adjR u l).val = e (adj u l))
    (mt : Graded.Bank.Matching.PM h) : (ownedR h adjR (mtE mt)).val = posE adj e mt := by
  simp only [ownedR, val_bind, mapC_val, rangeC_val']
  rw [← map_val_finRange, List.map_map, posE]
  refine List.map_congr_left fun u _ => ?_
  simp only [Function.comp_apply, nthC_val, getD_mtE]
  cases mt u with
  | none => rfl
  | some l => simp [hadj]

/-- **One counted augmentation** (`Matching.augment`): occupied positions, rounds of
reachability, free end, alternating path and reassignment. -/
def augmentR (h : ℕ) (adjR : ℕ → ℕ → Cnt ℕ) (mtL : List (Option ℕ)) (j : ℕ) :
    Cnt (Option (List (Option ℕ))) := do
  let posL ← ownedR h adjR mtL
  let rounds ← reachTR h adjR posL j
  let reachL ← reachR h rounds
  let fe ← freeEndR h adjR posL reachL
  match fe with
  | some x => do
    let p ← rpathR h adjR posL rounds h x.1
    let m ← updR h mtL (x :: p)
    pure (some m)
  | none => pure none

lemma augmentR_val (he : Function.Injective e) (adjR : ℕ → ℕ → Cnt ℕ)
    (hadj : ∀ (u : Fin h) (l : Fin 3), (adjR u l).val = e (adj u l))
    (mt : Graded.Bank.Matching.PM h) (j : Fin h) :
    (augmentR h adjR (mtE mt) j).val = (Graded.Bank.Matching.augment adj mt j).map mtE := by
  simp only [augmentR, val_bind]
  rw [ownedR_val adj adjR hadj mt, reachTR_val adj he adjR hadj mt j, reachR_val adj mt j,
    freeEndR_val adj he adjR hadj mt j]
  unfold Graded.Bank.Matching.augment
  cases Graded.Bank.Matching.freeEnd adj mt j with
  | none => rfl
  | some x =>
    simp only [Option.map_some, val_bind, val_pure]
    rw [show (prE x).1 = ((x.1 : Fin h) : ℕ) from rfl, rpathR_val adj he adjR hadj mt j h x.1,
      show prE x :: (Graded.Bank.Matching.rpath adj mt j h x.1).map prE =
        (x :: Graded.Bank.Matching.rpath adj mt j h x.1).map prE from rfl, updR_val]

/-- **The counted matching of a list of destinations in turn** (`Matching.runFrom`). -/
def runFromR (h : ℕ) (adjR : ℕ → ℕ → Cnt ℕ) :
    List (Option ℕ) → List ℕ → Cnt (Option (List (Option ℕ)))
  | mtL, [] => do tick 1; pure (some mtL)
  | mtL, j :: js => do
    let o ← augmentR h adjR mtL j
    tick 1
    match o with
    | some m => runFromR h adjR m js
    | none => pure none

lemma runFromR_val (he : Function.Injective e) (adjR : ℕ → ℕ → Cnt ℕ)
    (hadj : ∀ (u : Fin h) (l : Fin 3), (adjR u l).val = e (adj u l)) :
    ∀ (js : List (Fin h)) (mt : Graded.Bank.Matching.PM h),
      (runFromR h adjR (mtE mt) (js.map Fin.val)).val =
        (Graded.Bank.Matching.runFrom adj mt js).map mtE
  | [], mt => rfl
  | j :: js, mt => by
    simp only [List.map_cons, runFromR, val_bind, augmentR_val adj he adjR hadj mt j,
      Graded.Bank.Matching.runFrom]
    cases Graded.Bank.Matching.augment adj mt j with
    | none => rfl
    | some mt' =>
      simp only [Option.map_some, Option.bind_some]
      exact runFromR_val he adjR hadj js mt'

/-- **The counted routing checker** (`Matching.solve`): the links of the destinations
`0, …, h − 1` found by augmenting paths, or `none`. -/
def solveR (h : ℕ) (adjR : ℕ → ℕ → Cnt ℕ) : Cnt (Option (List ℕ)) := do
  let us ← Gen.rangeC h
  let mt₀ ← mapC (fun _ => pure none) us
  let r ← runFromR h adjR mt₀ us
  match r with
  | some m => do
    let lk ← mapC (fun o => pure (o.getD 0)) m
    pure (some lk)
  | none => pure none

/-- **The counted checker returns the links of `Matching.solve`.** -/
theorem solveR_val (he : Function.Injective e) (adjR : ℕ → ℕ → Cnt ℕ)
    (hadj : ∀ (u : Fin h) (l : Fin 3), (adjR u l).val = e (adj u l)) :
    (solveR h adjR).val =
      (Graded.Bank.Matching.solve adj).map fun lk => (List.finRange h).map fun u => (lk u : ℕ) := by
  simp only [solveR, val_bind, mapC_val, val_pure, rangeC_val']
  have h0 : (List.range h).map (fun _ => (none : Option ℕ)) = mtE (h := h) (fun _ => none) := by
    rw [← map_val_finRange, List.map_map, mtE]
    rfl
  rw [h0, ← map_val_finRange, runFromR_val adj he adjR hadj]
  unfold Graded.Bank.Matching.solve
  cases Graded.Bank.Matching.runFrom adj (fun _ => none) (List.finRange h) with
  | none => rfl
  | some mt =>
    simp only [Option.map_some, val_bind, mapC_val, val_pure, mtE, List.map_map]
    congr 1
    refine List.map_congr_left fun u _ => ?_
    simp only [Function.comp_apply]
    cases mt u <;> rfl

/-- **The counted checker decides whether an injective choice of links exists.** -/
theorem solveR_isSome_iff (he : Function.Injective e) (adjR : ℕ → ℕ → Cnt ℕ)
    (hadj : ∀ (u : Fin h) (l : Fin 3), (adjR u l).val = e (adj u l)) :
    (solveR h adjR).val.isSome = true ↔
      ∃ lk : Fin h → Fin 3, Function.Injective fun u => adj u (lk u) := by
  rw [solveR_val adj he adjR hadj, Option.isSome_map]
  exact Graded.Bank.Matching.solve_isSome_iff

end Aug

/-! ### Costs

Bounds in terms of `N = h + 1` and any `W ≥ N, cB Z, ca`, where every operand stays below `2^Z`
and every call `adjR u l` with `u < h`, `l < 3` costs at most `ca` and returns a number below
`2^Z`. -/

section Cost

variable {Z A W : ℕ}

lemma getD_mem_or {α : Type} (l : List α) (i : ℕ) (d : α) : l.getD i d = d ∨ l.getD i d ∈ l := by
  rw [List.getD_eq_getElem?_getD]
  cases hl : l[i]? with
  | none => left; rfl
  | some a => right; exact List.mem_of_getElem? hl

lemma nthC_some_mem {l : List (Option ℕ)} {u y : ℕ} (hy : (nthC none l u).val = some y) :
    some y ∈ l := by
  rw [nthC_val] at hy
  rcases getD_mem_or l u none with h | h
  · rw [h] at hy; cases hy
  · rw [hy] at h; exact h

lemma length_flatMapC_le {α β : Type} (f : α → Cnt (List β)) (l : List α) (k : ℕ)
    (hk : ∀ a ∈ l, (f a).val.length ≤ k) : (flatMapC f l).val.length ≤ l.length * k := by
  rw [length_flatMapC_val]
  have := List.sum_le_card_nsmul (l.map fun a => (f a).val.length) k (fun x hx => by
    obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hx
    exact hk a ha)
  simpa using this

/-- Monomials `(h + 1)^a W` increase with `a`. -/
lemma npow_mul_le {h W a b : ℕ} (hab : a ≤ b) : (h + 1) ^ a * W ≤ (h + 1) ^ b * W :=
  Nat.mul_le_mul_right W (Nat.pow_le_pow_right (by omega) hab)

lemma succ_le_npow_mul {h W b : ℕ} (hW : 1 ≤ W) (hb : 1 ≤ b) : h + 1 ≤ (h + 1) ^ b * W := by
  calc h + 1 = (h + 1) ^ 1 * 1 := by ring
    _ ≤ (h + 1) ^ b * W := Nat.mul_le_mul (Nat.pow_le_pow_right (by omega) hb) hW

lemma mul_npow_mul_le {h W a : ℕ} : h * ((h + 1) ^ a * W) ≤ (h + 1) ^ (a + 1) * W := by
  calc h * ((h + 1) ^ a * W) ≤ (h + 1) * ((h + 1) ^ a * W) := Nat.mul_le_mul_right _ (by omega)
    _ = (h + 1) ^ (a + 1) * W := by ring

lemma eqSomeR_cost_le {x : ℕ} {o : Option ℕ} (hx : x < 2 ^ Z)
    (ho : ∀ y, o = some y → y < 2 ^ Z) : (eqSomeR x o).cost ≤ cB Z := by
  cases o with
  | none => simp [eqSomeR]
  | some y => exact cN_le_cB (ho y rfl) hx

lemma isOwnerR_cost_le {posL : List (Option ℕ)} {x u : ℕ} (hx : x < 2 ^ Z)
    (hp : ∀ y, some y ∈ posL → y < 2 ^ Z) : (isOwnerR posL x u).cost ≤ u + 1 + cB Z := by
  simp only [isOwnerR, cost_bind]
  have h1 := nthC_cost_le none posL u
  have h2 := eqSomeR_cost_le (o := (nthC none posL u).val) hx
    (fun y hy => hp y (nthC_some_mem hy))
  omega

lemma ownerR_cost_le {h : ℕ} {posL : List (Option ℕ)} {x : ℕ} (hh : h < 2 ^ Z) (hx : x < 2 ^ Z)
    (hp : ∀ y, some y ∈ posL → y < 2 ^ Z) (hWN : h + 1 ≤ W) (hWB : cB Z ≤ W) :
    (ownerR h posL x).cost ≤ 3 * (h + 1) * W := by
  simp only [ownerR, cost_bind, rangeC_val']
  refine le_trans (Nat.add_le_add (rangeC_cost_le' hh)
    (findC_cost_le _ (List.range h) (B := h + cB Z) fun u hu => ?_)) ?_
  · rw [List.mem_range] at hu
    have := isOwnerR_cost_le (u := u) hx hp
    omega
  · rw [List.length_range]
    nlinarith [Nat.mul_le_mul_left h hWB, Nat.mul_le_mul_left h hWN, Nat.zero_le (h * W)]

lemma nbrOwnersR_cost_le {h : ℕ} {adjR : ℕ → ℕ → Cnt ℕ} {posL : List (Option ℕ)} {v : ℕ}
    (hv : v < h) (hh : h < 2 ^ Z) (hp : ∀ y, some y ∈ posL → y < 2 ^ Z)
    (hadjZ : ∀ u l, u < h → l < 3 → (adjR u l).val < 2 ^ Z)
    (hadjC : ∀ u l, u < h → l < 3 → (adjR u l).cost ≤ A)
    (hWN : h + 1 ≤ W) (hWB : cB Z ≤ W) (hWA : A ≤ W) :
    (nbrOwnersR h adjR posL v).cost ≤ 15 * (h + 1) * W := by
  unfold nbrOwnersR
  refine le_trans (mapC_cost_le _ [0, 1, 2] (B := A + 3 * (h + 1) * W) fun l hl => ?_) ?_
  · have hl3 : l < 3 := by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hl; omega
    simp only [cost_bind]
    have e1 := hadjC v l hv hl3
    have e2 := ownerR_cost_le (posL := posL) (x := (adjR v l).val) hh (hadjZ v l hv hl3) hp
      hWN hWB
    omega
  · simp only [List.length_cons, List.length_nil]
    have : W ≤ (h + 1) * W := Nat.le_mul_of_pos_left W (by omega)
    nlinarith

lemma nbrOwnersR_lt {h : ℕ} {adjR : ℕ → ℕ → Cnt ℕ} {posL : List (Option ℕ)} {v : ℕ}
    {o : Option ℕ} (ho : o ∈ (nbrOwnersR h adjR posL v).val) : ∀ y, o = some y → y < h := by
  intro y hy
  simp only [nbrOwnersR, mapC_val, List.mem_map] at ho
  obtain ⟨l, -, hl⟩ := ho
  simp only [val_bind] at hl
  rw [hy] at hl
  exact ownerR_lt hl

lemma length_nbrOwnersR {h : ℕ} {adjR : ℕ → ℕ → Cnt ℕ} {posL : List (Option ℕ)} {v : ℕ} :
    (nbrOwnersR h adjR posL v).val.length = 3 := by
  simp [nbrOwnersR]

lemma addsR_cost_le {h : ℕ} {adjR : ℕ → ℕ → Cnt ℕ} {posL : List (Option ℕ)} {S : List Bool}
    (hh : h < 2 ^ Z) (hp : ∀ y, some y ∈ posL → y < 2 ^ Z)
    (hadjZ : ∀ u l, u < h → l < 3 → (adjR u l).val < 2 ^ Z)
    (hadjC : ∀ u l, u < h → l < 3 → (adjR u l).cost ≤ A)
    (hWN : h + 1 ≤ W) (hWB : cB Z ≤ W) (hWA : A ≤ W) :
    (addsR h adjR posL S).cost ≤ 21 * (h + 1) ^ 2 * W := by
  have hW1 : 1 ≤ W := by omega
  simp only [addsR, cost_bind, rangeC_val']
  refine le_trans (Nat.add_le_add (rangeC_cost_le' hh)
    (flatMapC_cost_le _ (List.range h) (B := 20 * (h + 1) * W) fun v hv => ?_)) ?_
  · rw [List.mem_range] at hv
    have e1 := nthC_cost_le false S v
    simp only [cost_bind, val_bind]
    have hNW : h + 1 ≤ (h + 1) * W := Nat.le_mul_of_pos_right _ hW1
    split_ifs
    · have e2 := nbrOwnersR_cost_le (posL := posL) hv hh hp hadjZ hadjC hWN hWB hWA
      rw [length_nbrOwnersR]
      nlinarith
    · simp only [cost_pure, val_pure, List.length_nil]
      nlinarith
  · rw [List.length_range]
    have m1 : h * cB Z ≤ h * W := Nat.mul_le_mul_left h hWB
    have m2 := mul_npow_mul_le (h := h) (W := W) (a := 1)
    have m3 := npow_mul_le (h := h) (W := W) (show 1 ≤ 2 by norm_num)
    nlinarith [Nat.zero_le (h * W)]

lemma length_addsR_le {h : ℕ} {adjR : ℕ → ℕ → Cnt ℕ} {posL : List (Option ℕ)} {S : List Bool} :
    (addsR h adjR posL S).val.length ≤ 3 * h := by
  simp only [addsR, val_bind, rangeC_val']
  refine le_trans (length_flatMapC_le _ (List.range h) 3 fun v _ => ?_) (by simp [mul_comm])
  simp only [val_bind]
  split_ifs
  · rw [length_nbrOwnersR]
  · simp

lemma addsR_lt {h : ℕ} {adjR : ℕ → ℕ → Cnt ℕ} {posL : List (Option ℕ)} {S : List Bool}
    {o : Option ℕ} (ho : o ∈ (addsR h adjR posL S).val) : ∀ y, o = some y → y < h := by
  intro y hy
  simp only [addsR, val_bind, rangeC_val', flatMapC_val, List.mem_flatMap] at ho
  obtain ⟨v, -, hv⟩ := ho
  split_ifs at hv
  · exact nbrOwnersR_lt hv y hy
  · simp at hv

lemma stepRR_cost_le {h : ℕ} {adjR : ℕ → ℕ → Cnt ℕ} {posL : List (Option ℕ)} {S : List Bool}
    (hh : h < 2 ^ Z) (hp : ∀ y, some y ∈ posL → y < 2 ^ Z)
    (hadjZ : ∀ u l, u < h → l < 3 → (adjR u l).val < 2 ^ Z)
    (hadjC : ∀ u l, u < h → l < 3 → (adjR u l).cost ≤ A)
    (hWN : h + 1 ≤ W) (hWB : cB Z ≤ W) (hWA : A ≤ W) :
    (stepRR h adjR posL S).cost ≤ 30 * (h + 1) ^ 2 * W := by
  have hW1 : 1 ≤ W := by omega
  have hA1 := addsR_cost_le (S := S) hh hp hadjZ hadjC hWN hWB hWA
  have hA2 := length_addsR_le (h := h) (adjR := adjR) (posL := posL) (S := S)
  have hA3 : ∀ o ∈ (addsR h adjR posL S).val, ∀ y, o = some y → y < h :=
    fun o ho => addsR_lt ho
  simp only [stepRR, cost_bind, rangeC_val']
  generalize (addsR h adjR posL S).val = adds at hA2 hA3 ⊢
  refine le_trans (Nat.add_le_add hA1 (Nat.add_le_add (rangeC_cost_le' hh)
    (mapC_cost_le _ (List.range h) (B := 8 * (h + 1) * W) fun w hw => ?_))) ?_
  · rw [List.mem_range] at hw
    simp only [cost_bind]
    have e1 := nthC_cost_le false S w
    have hNW : h + 1 ≤ (h + 1) * W := Nat.le_mul_of_pos_right _ hW1
    split_ifs
    · simp only [cost_pure]
      nlinarith
    · have e2 := anyC_cost_le (eqSomeR w) adds (B := cB Z) fun o ho =>
        eqSomeR_cost_le (by omega) fun y hy => by have := hA3 o ho y hy; omega
      have e3 : adds.length * (cB Z + 1) ≤ 3 * h * (W + 1) := Nat.mul_le_mul hA2 (by omega)
      nlinarith
  · rw [List.length_range]
    have m1 : h * cB Z ≤ h * W := Nat.mul_le_mul_left h hWB
    have m2 := mul_npow_mul_le (h := h) (W := W) (a := 1)
    have m3 := succ_le_npow_mul (h := h) (W := W) (b := 2) hW1 (by norm_num)
    nlinarith [Nat.zero_le (h * W)]

lemma singR_cost_le {h j : ℕ} (hh : h < 2 ^ Z) (hj : j < 2 ^ Z) (hWN : h + 1 ≤ W)
    (hWB : cB Z ≤ W) : (singR h j).cost ≤ 3 * (h + 1) * W := by
  simp only [singR, cost_bind, rangeC_val']
  refine le_trans (Nat.add_le_add (rangeC_cost_le' hh)
    (mapC_cost_le _ (List.range h) (B := cB Z) fun u hu => ?_)) ?_
  · rw [List.mem_range] at hu
    exact cN_le_cB (by omega) hj
  · rw [List.length_range]
    nlinarith [Nat.mul_le_mul_left h hWB, Nat.zero_le (h * W)]

lemma roundsC_cost_le (step : List Bool → Cnt (List Bool)) {C : ℕ}
    (hC : ∀ S, (step S).cost ≤ C) : ∀ n S, (roundsC step n S).cost ≤ n * (C + 1) + 1
  | 0, S => by simp [roundsC]
  | n + 1, S => by
    simp only [roundsC, cost_bind, cost_tick, cost_pure]
    have h1 := hC S
    have h2 := roundsC_cost_le step hC n (step S).val
    nlinarith

lemma reachTR_cost_le {h : ℕ} {adjR : ℕ → ℕ → Cnt ℕ} {posL : List (Option ℕ)} {j : ℕ}
    (hj : j < h) (hh : h < 2 ^ Z) (hp : ∀ y, some y ∈ posL → y < 2 ^ Z)
    (hadjZ : ∀ u l, u < h → l < 3 → (adjR u l).val < 2 ^ Z)
    (hadjC : ∀ u l, u < h → l < 3 → (adjR u l).cost ≤ A)
    (hWN : h + 1 ≤ W) (hWB : cB Z ≤ W) (hWA : A ≤ W) :
    (reachTR h adjR posL j).cost ≤ 35 * (h + 1) ^ 3 * W := by
  have hW1 : 1 ≤ W := by omega
  simp only [reachTR, cost_bind]
  have c1 := singR_cost_le (j := j) hh (by omega) hWN hWB
  have c2 := roundsC_cost_le (stepRR h adjR posL)
    (fun S => stepRR_cost_le (S := S) hh hp hadjZ hadjC hWN hWB hWA) h (singR h j).val
  have m1 := npow_mul_le (h := h) (W := W) (show 1 ≤ 3 by norm_num)
  have m2 := mul_npow_mul_le (h := h) (W := W) (a := 2)
  have m3 := succ_le_npow_mul (h := h) (W := W) (b := 3) hW1 (by norm_num)
  have e1 : (h + 1) ^ 1 * W = (h + 1) * W := by ring
  nlinarith

lemma reachR_cost_le {h : ℕ} {rounds : List (List Bool)} : (reachR h rounds).cost ≤ h + 1 :=
  nthC_cost_le [] rounds h

lemma levR_le {h : ℕ} {rounds : List (List Bool)} {u : ℕ} : (levR h rounds u).val ≤ h := by
  simp only [levR, val_bind, val_pure, findC_val, rangeC_val']
  cases hf : (List.range (h + 1)).find? _ with
  | none => simp
  | some t =>
    have := List.mem_range.1 (List.mem_of_find?_eq_some hf)
    simp only [Option.getD_some]
    omega

lemma levR_cost_le {h : ℕ} {rounds : List (List Bool)} {u : ℕ} (hu : u < h)
    (hh : h + 1 < 2 ^ Z) (hWN : h + 1 ≤ W) (hWB : cB Z ≤ W) :
    (levR h rounds u).cost ≤ 5 * (h + 1) * W := by
  simp only [levR, cost_bind, cost_pure, add_zero, rangeC_val']
  refine le_trans (Nat.add_le_add (rangeC_cost_le' hh)
    (findC_cost_le _ (List.range (h + 1)) (B := cB Z + 2 * (h + 1)) fun t ht => ?_)) ?_
  · rw [List.mem_range] at ht
    simp only [cost_bind, eqN_cost, eqN_val]
    have e0 : cN t h ≤ cB Z := cN_le_cB (by omega) (by omega)
    split_ifs
    · simp only [cost_pure]; omega
    · simp only [cost_bind]
      have e1 := nthC_cost_le [] rounds t
      have e2 := nthC_cost_le false (nthC [] rounds t).val u
      omega
  · rw [List.length_range]
    nlinarith [Nat.mul_le_mul_left (h + 1) hWB, Nat.mul_le_mul_left (h + 1) hWN]

lemma length_pairsR {h : ℕ} : (pairsR h).val.length = 3 * h := by
  rw [pairsR_val, List.length_map, Graded.Bank.Matching.pairs, List.length_flatMap]
  simp [List.sum_replicate, mul_comm]

lemma mem_pairsR {h : ℕ} {x : ℕ × ℕ} (hx : x ∈ (pairsR h).val) : x.1 < h ∧ x.2 < 3 := by
  rw [pairsR_val, List.mem_map] at hx
  obtain ⟨p, -, rfl⟩ := hx
  exact ⟨p.1.isLt, p.2.isLt⟩

lemma pairsR_cost_le {h : ℕ} (hh : h < 2 ^ Z) (hWN : h + 1 ≤ W) (hWB : cB Z ≤ W) :
    (pairsR h).cost ≤ 8 * (h + 1) * W := by
  simp only [pairsR, cost_bind, rangeC_val']
  refine le_trans (Nat.add_le_add (rangeC_cost_le' hh)
    (flatMapC_cost_le _ (List.range h) (B := 7) fun u _ => ?_)) ?_
  · simp [mapC_cost]
  · rw [List.length_range]
    nlinarith [Nat.mul_le_mul_left h hWB, Nat.mul_le_mul_left h hWN, Nat.zero_le (h * W)]

lemma predR_mem {h : ℕ} {adjR : ℕ → ℕ → Cnt ℕ} {posL : List (Option ℕ)}
    {rounds : List (List Bool)} {u : ℕ} {x : ℕ × ℕ}
    (hx : (predR h adjR posL rounds u).val = some x) : x ∈ (pairsR h).val := by
  simp only [predR, val_bind, findC_val] at hx
  exact List.mem_of_find?_eq_some hx

lemma freeEndR_mem {h : ℕ} {adjR : ℕ → ℕ → Cnt ℕ} {posL : List (Option ℕ)} {reachL : List Bool}
    {x : ℕ × ℕ} (hx : (freeEndR h adjR posL reachL).val = some x) : x ∈ (pairsR h).val := by
  simp only [freeEndR, val_bind, findC_val] at hx
  exact List.mem_of_find?_eq_some hx

lemma predR_cost_le {h : ℕ} {adjR : ℕ → ℕ → Cnt ℕ} {posL : List (Option ℕ)}
    {rounds : List (List Bool)} {u : ℕ} (hu : u < h) (hh : h + 1 < 2 ^ Z)
    (hp : ∀ y, some y ∈ posL → y < 2 ^ Z)
    (hadjZ : ∀ u l, u < h → l < 3 → (adjR u l).val < 2 ^ Z)
    (hadjC : ∀ u l, u < h → l < 3 → (adjR u l).cost ≤ A)
    (hWN : h + 1 ≤ W) (hWB : cB Z ≤ W) (hWA : A ≤ W) :
    (predR h adjR posL rounds u).cost ≤ 36 * (h + 1) ^ 2 * W := by
  have hW1 : 1 ≤ W := by omega
  have hh' : h < 2 ^ Z := by omega
  have c1 := levR_cost_le (rounds := rounds) hu hh hWN hWB
  have hlv := levR_le (h := h) (rounds := rounds) (u := u)
  have c2 : cN (levR h rounds u).val 1 ≤ cB Z := cN_le_cB (by omega) (by omega)
  have c3 := nthC_cost_le [] rounds ((levR h rounds u).val - 1)
  have c3' : (levR h rounds u).val - 1 + 1 ≤ h + 1 := by omega
  have c4 := pairsR_cost_le hh' hWN hWB
  simp only [predR, cost_bind, subC_cost, subC_val]
  refine le_trans (Nat.add_le_add c1 (Nat.add_le_add c2 (Nat.add_le_add (c3.trans c3')
    (Nat.add_le_add c4
    (findC_cost_le _ (pairsR h).val (B := 6 * (h + 1) * W) fun x hx => ?_))))) ?_
  · obtain ⟨hx1, hx2⟩ := mem_pairsR hx
    simp only [cost_bind]
    have e1 := nthC_cost_le false (nthC [] rounds ((levR h rounds u).val - 1)).val x.1
    have hNW : h + 1 ≤ (h + 1) * W := Nat.le_mul_of_pos_right _ hW1
    have hWNW : W ≤ (h + 1) * W := Nat.le_mul_of_pos_left _ (by omega)
    split_ifs
    · simp only [cost_bind]
      have e2 := hadjC x.1 x.2 hx1 hx2
      have e3 := ownerR_cost_le (posL := posL) (x := (adjR x.1 x.2).val) hh'
        (hadjZ x.1 x.2 hx1 hx2) hp hWN hWB
      have e4 := eqSomeR_cost_le (x := u)
        (o := (ownerR h posL (adjR x.1 x.2).val).val) (Z := Z) (by omega)
        (fun y hy => by have := ownerR_lt hy; omega)
      nlinarith
    · simp only [cost_pure]
      nlinarith
  · rw [length_pairsR]
    have m1 := mul_npow_mul_le (h := h) (W := W) (a := 1)
    have m2 := npow_mul_le (h := h) (W := W) (show 1 ≤ 2 by norm_num)
    have m3 := succ_le_npow_mul (h := h) (W := W) (b := 2) hW1 (by norm_num)
    have m4 : W ≤ (h + 1) ^ 2 * W := Nat.le_mul_of_pos_left W (by positivity)
    have e1 : (h + 1) ^ 1 * W = (h + 1) * W := by ring
    nlinarith

lemma rpathR_cost_le {h : ℕ} {adjR : ℕ → ℕ → Cnt ℕ} {posL : List (Option ℕ)}
    {rounds : List (List Bool)} (hh : h + 1 < 2 ^ Z) (hp : ∀ y, some y ∈ posL → y < 2 ^ Z)
    (hadjZ : ∀ u l, u < h → l < 3 → (adjR u l).val < 2 ^ Z)
    (hadjC : ∀ u l, u < h → l < 3 → (adjR u l).cost ≤ A)
    (hWN : h + 1 ≤ W) (hWB : cB Z ≤ W) (hWA : A ≤ W) :
    ∀ n u, u < h → (rpathR h adjR posL rounds n u).cost ≤ n * (36 * (h + 1) ^ 2 * W + 1) + 1
  | 0, u, _ => by simp [rpathR]
  | n + 1, u, hu => by
    have c1 := predR_cost_le (rounds := rounds) hu hh hp hadjZ hadjC hWN hWB hWA
    simp only [rpathR, cost_bind, cost_tick]
    cases hx : (predR h adjR posL rounds u).val with
    | none =>
      simp only [cost_pure]
      nlinarith
    | some x =>
      have hx1 := (mem_pairsR (predR_mem hx)).1
      have c2 := rpathR_cost_le (rounds := rounds) hh hp hadjZ hadjC hWN hWB hWA n x.1 hx1
      simp only [cost_bind, cost_pure]
      nlinarith

lemma length_rpathR_le {h : ℕ} {adjR : ℕ → ℕ → Cnt ℕ} {posL : List (Option ℕ)}
    {rounds : List (List Bool)} : ∀ n u, (rpathR h adjR posL rounds n u).val.length ≤ n
  | 0, u => by simp [rpathR]
  | n + 1, u => by
    simp only [rpathR, val_bind]
    cases (predR h adjR posL rounds u).val with
    | none => simp
    | some x =>
      have := length_rpathR_le (h := h) (adjR := adjR) (posL := posL) (rounds := rounds) n x.1
      simp only [val_bind, val_pure, List.length_cons]
      omega

lemma mem_rpathR {h : ℕ} {adjR : ℕ → ℕ → Cnt ℕ} {posL : List (Option ℕ)}
    {rounds : List (List Bool)} : ∀ n u, ∀ x ∈ (rpathR h adjR posL rounds n u).val, x.1 < h
  | 0, u => by simp [rpathR]
  | n + 1, u => by
    simp only [rpathR, val_bind]
    cases hx : (predR h adjR posL rounds u).val with
    | none => simp
    | some y =>
      simp only [val_bind, val_pure, List.mem_cons]
      rintro x (rfl | hx')
      · exact (mem_pairsR (predR_mem hx)).1
      · exact mem_rpathR n y.1 x hx'

lemma freeEndR_cost_le {h : ℕ} {adjR : ℕ → ℕ → Cnt ℕ} {posL : List (Option ℕ)}
    {reachL : List Bool} (hh : h < 2 ^ Z) (hp : ∀ y, some y ∈ posL → y < 2 ^ Z)
    (hadjZ : ∀ u l, u < h → l < 3 → (adjR u l).val < 2 ^ Z)
    (hadjC : ∀ u l, u < h → l < 3 → (adjR u l).cost ≤ A)
    (hWN : h + 1 ≤ W) (hWB : cB Z ≤ W) (hWA : A ≤ W) :
    (freeEndR h adjR posL reachL).cost ≤ 26 * (h + 1) ^ 2 * W := by
  have hW1 : 1 ≤ W := by omega
  have c4 := pairsR_cost_le hh hWN hWB
  simp only [freeEndR, cost_bind]
  refine le_trans (Nat.add_le_add c4
    (findC_cost_le _ (pairsR h).val (B := 5 * (h + 1) * W) fun x hx => ?_)) ?_
  · obtain ⟨hx1, hx2⟩ := mem_pairsR hx
    simp only [cost_bind]
    have e1 := nthC_cost_le false reachL x.1
    have hNW : h + 1 ≤ (h + 1) * W := Nat.le_mul_of_pos_right _ hW1
    have hWNW : W ≤ (h + 1) * W := Nat.le_mul_of_pos_left _ (by omega)
    split_ifs
    · simp only [cost_bind, cost_pure]
      have e2 := hadjC x.1 x.2 hx1 hx2
      have e3 := ownerR_cost_le (posL := posL) (x := (adjR x.1 x.2).val) hh
        (hadjZ x.1 x.2 hx1 hx2) hp hWN hWB
      nlinarith
    · simp only [cost_pure]
      nlinarith
  · rw [length_pairsR]
    have m1 := mul_npow_mul_le (h := h) (W := W) (a := 1)
    have m2 := npow_mul_le (h := h) (W := W) (show 1 ≤ 2 by norm_num)
    have m3 := succ_le_npow_mul (h := h) (W := W) (b := 2) hW1 (by norm_num)
    have e1 : (h + 1) ^ 1 * W = (h + 1) * W := by ring
    nlinarith

lemma lkR_cost_le {aug : List (ℕ × ℕ)} {v : ℕ} (hv : v < 2 ^ Z)
    (haug : ∀ x ∈ aug, x.1 < 2 ^ Z) : (lkR aug v).cost ≤ aug.length * (cB Z + 1) := by
  simp only [lkR, cost_bind, cost_pure, add_zero]
  exact findC_cost_le _ aug fun x hx => cN_le_cB (haug x hx) hv

lemma updR_cost_le {h : ℕ} {mtL : List (Option ℕ)} {aug : List (ℕ × ℕ)} (hh : h < 2 ^ Z)
    (hlen : aug.length ≤ h + 1) (haug : ∀ x ∈ aug, x.1 < 2 ^ Z) (hWN : h + 1 ≤ W)
    (hWB : cB Z ≤ W) : (updR h mtL aug).cost ≤ 5 * (h + 1) ^ 2 * W := by
  have hW1 : 1 ≤ W := by omega
  simp only [updR, cost_bind, rangeC_val']
  refine le_trans (Nat.add_le_add (rangeC_cost_le' hh)
    (mapC_cost_le _ (List.range h) (B := 3 * (h + 1) * W) fun v hv => ?_)) ?_
  · rw [List.mem_range] at hv
    simp only [cost_bind]
    have e1 := lkR_cost_le (aug := aug) (Z := Z) (v := v) (by omega) haug
    have e2 : aug.length * (cB Z + 1) ≤ (h + 1) * (W + 1) := Nat.mul_le_mul hlen (by omega)
    have hNW : h + 1 ≤ (h + 1) * W := Nat.le_mul_of_pos_right _ hW1
    split
    · simp only [cost_pure]; nlinarith
    · have e3 := nthC_cost_le none mtL v
      nlinarith
  · rw [List.length_range]
    have m1 : h * cB Z ≤ h * W := Nat.mul_le_mul_left h hWB
    have m2 := mul_npow_mul_le (h := h) (W := W) (a := 1)
    have m3 := succ_le_npow_mul (h := h) (W := W) (b := 2) hW1 (by norm_num)
    have e1 : (h + 1) ^ 1 * W = (h + 1) * W := by ring
    nlinarith [Nat.zero_le (h * W)]

lemma ownedR_cost_le {h : ℕ} {adjR : ℕ → ℕ → Cnt ℕ} {mtL : List (Option ℕ)} (hh : h < 2 ^ Z)
    (hmt : ∀ l, some l ∈ mtL → l < 3) (hadjC : ∀ u l, u < h → l < 3 → (adjR u l).cost ≤ A)
    (hWN : h + 1 ≤ W) (hWB : cB Z ≤ W) (hWA : A ≤ W) :
    (ownedR h adjR mtL).cost ≤ 3 * (h + 1) * W := by
  simp only [ownedR, cost_bind, rangeC_val']
  refine le_trans (Nat.add_le_add (rangeC_cost_le' hh)
    (mapC_cost_le _ (List.range h) (B := h + A) fun u hu => ?_)) ?_
  · rw [List.mem_range] at hu
    simp only [cost_bind]
    have e1 := nthC_cost_le none mtL u
    cases ho : (nthC none mtL u).val with
    | none => simp only [cost_pure]; omega
    | some l =>
      have hl := hmt l (nthC_some_mem ho)
      simp only [cost_bind, cost_pure]
      have := hadjC u l hu hl
      omega
  · rw [List.length_range]
    nlinarith [Nat.mul_le_mul_left h hWB, Nat.mul_le_mul_left h hWN, Nat.mul_le_mul_left h hWA,
      Nat.zero_le (h * W)]

lemma ownedR_lt {h : ℕ} {adjR : ℕ → ℕ → Cnt ℕ} {mtL : List (Option ℕ)}
    (hmt : ∀ l, some l ∈ mtL → l < 3) (hadjZ : ∀ u l, u < h → l < 3 → (adjR u l).val < 2 ^ Z) :
    ∀ y, some y ∈ (ownedR h adjR mtL).val → y < 2 ^ Z := by
  intro y hy
  simp only [ownedR, val_bind, mapC_val, rangeC_val', List.mem_map] at hy
  obtain ⟨u, hu, huy⟩ := hy
  rw [List.mem_range] at hu
  cases ho : (nthC none mtL u).val with
  | none => rw [ho] at huy; cases huy
  | some l =>
    rw [ho] at huy
    simp only [val_bind, val_pure, Option.some.injEq] at huy
    rw [← huy]
    exact hadjZ u l hu (hmt l (nthC_some_mem ho))

lemma augmentR_cost_le {h : ℕ} {adjR : ℕ → ℕ → Cnt ℕ} {mtL : List (Option ℕ)} {j : ℕ}
    (hj : j < h) (hh : h + 1 < 2 ^ Z) (hmt : ∀ l, some l ∈ mtL → l < 3)
    (hadjZ : ∀ u l, u < h → l < 3 → (adjR u l).val < 2 ^ Z)
    (hadjC : ∀ u l, u < h → l < 3 → (adjR u l).cost ≤ A)
    (hWN : h + 1 ≤ W) (hWB : cB Z ≤ W) (hWA : A ≤ W) :
    (augmentR h adjR mtL j).cost ≤ 110 * (h + 1) ^ 3 * W := by
  have hW1 : 1 ≤ W := by omega
  have hh' : h < 2 ^ Z := by omega
  have c1 := ownedR_cost_le hh' hmt hadjC hWN hWB hWA
  have hpos := ownedR_lt (adjR := adjR) hmt hadjZ
  simp only [augmentR, cost_bind]
  generalize (ownedR h adjR mtL).val = posL at hpos ⊢
  have c2 := reachTR_cost_le (posL := posL) hj hh' hpos hadjZ hadjC hWN hWB hWA
  generalize (reachTR h adjR posL j).val = rounds
  have c3 := nthC_cost_le [] rounds h
  have c4 := freeEndR_cost_le (reachL := (reachR h rounds).val) hh' hpos hadjZ hadjC hWN hWB hWA
  have m1 := npow_mul_le (h := h) (W := W) (show 1 ≤ 3 by norm_num)
  have m2 := npow_mul_le (h := h) (W := W) (show 2 ≤ 3 by norm_num)
  have m3 := succ_le_npow_mul (h := h) (W := W) (b := 3) hW1 (by norm_num)
  have m4 := mul_npow_mul_le (h := h) (W := W) (a := 2)
  have e1 : (h + 1) ^ 1 * W = (h + 1) * W := by ring
  rw [show (reachR h rounds).cost = (nthC [] rounds h).cost from rfl]
  cases hfe : (freeEndR h adjR posL (reachR h rounds).val).val with
  | none =>
    simp only [cost_pure]
    nlinarith
  | some x =>
    have hx := mem_pairsR (freeEndR_mem hfe)
    simp only [cost_bind, cost_pure]
    have c5 := rpathR_cost_le (rounds := rounds) hh hpos hadjZ hadjC hWN hWB hWA h x.1 hx.1
    have hlen := length_rpathR_le (h := h) (adjR := adjR) (posL := posL) (rounds := rounds) h x.1
    have hmem := mem_rpathR (h := h) (adjR := adjR) (posL := posL) (rounds := rounds) h x.1
    have c6 := updR_cost_le (mtL := mtL) (aug := x :: (rpathR h adjR posL rounds h x.1).val) hh'
      (by simp only [List.length_cons]; omega)
      (fun y hy => by
        rcases List.mem_cons.1 hy with rfl | hy
        · omega
        · have := hmem y hy; omega) hWN hWB
    nlinarith

lemma mtE_lt {h : ℕ} (mt : Graded.Bank.Matching.PM h) : ∀ l, some l ∈ mtE mt → l < 3 := by
  intro l hl
  simp only [mtE, List.mem_map] at hl
  obtain ⟨u, -, hu⟩ := hl
  cases hm : mt u with
  | none => rw [hm] at hu; cases hu
  | some l' =>
    rw [hm, Option.map_some, Option.some.injEq] at hu
    rw [← hu]
    exact l'.isLt

variable {h : ℕ} {P : Type} [DecidableEq P] (adj : Fin h → Fin 3 → P) {e : P → ℕ}

lemma runFromR_cost_le (he : Function.Injective e) (adjR : ℕ → ℕ → Cnt ℕ)
    (hadj : ∀ (u : Fin h) (l : Fin 3), (adjR u l).val = e (adj u l)) (hh : h + 1 < 2 ^ Z)
    (hadjZ : ∀ u l, u < h → l < 3 → (adjR u l).val < 2 ^ Z)
    (hadjC : ∀ u l, u < h → l < 3 → (adjR u l).cost ≤ A)
    (hWN : h + 1 ≤ W) (hWB : cB Z ≤ W) (hWA : A ≤ W) :
    ∀ (js : List (Fin h)) (mt : Graded.Bank.Matching.PM h),
      (runFromR h adjR (mtE mt) (js.map Fin.val)).cost ≤
        js.length * (110 * (h + 1) ^ 3 * W + 1) + 1
  | [], mt => by simp [runFromR]
  | j :: js, mt => by
    have c1 := augmentR_cost_le (mtL := mtE mt) j.isLt hh (mtE_lt mt) hadjZ hadjC hWN hWB hWA
    simp only [List.map_cons, runFromR, cost_bind, cost_tick, List.length_cons]
    rw [augmentR_val adj he adjR hadj mt j]
    cases Graded.Bank.Matching.augment adj mt j with
    | none =>
      simp only [Option.map_none, cost_pure]
      nlinarith
    | some mt' =>
      simp only [Option.map_some]
      have c2 := runFromR_cost_le he adjR hadj hh hadjZ hadjC hWN hWB hWA js mt'
      nlinarith

/-- **The cost of the counted checker**: at most `120 N^4 W` with `N = h + 1` and
`W = N + cB Z + ca`, when the numbers of the positions and `h + 1` are below `2^Z` and the
adjacency calls cost at most `ca`. -/
theorem solveR_cost_le (he : Function.Injective e) (adjR : ℕ → ℕ → Cnt ℕ)
    (hadj : ∀ (u : Fin h) (l : Fin 3), (adjR u l).val = e (adj u l)) (hh : h + 1 < 2 ^ Z)
    (hZ : ∀ u l, e (adj u l) < 2 ^ Z) (hadjC : ∀ u l, u < h → l < 3 → (adjR u l).cost ≤ A) :
    (solveR h adjR).cost ≤ 120 * (h + 1) ^ 4 * (h + 1 + cB Z + A) := by
  generalize hW : h + 1 + cB Z + A = W
  have hWN : h + 1 ≤ W := by omega
  have hWB : cB Z ≤ W := by omega
  have hWA : A ≤ W := by omega
  have hW1 : 1 ≤ W := by omega
  have hh' : h < 2 ^ Z := by omega
  have hadjZ : ∀ u l, u < h → l < 3 → (adjR u l).val < 2 ^ Z := by
    intro u l hu hl
    have := hadj ⟨u, hu⟩ ⟨l, hl⟩
    simp only at this
    rw [this]
    exact hZ _ _
  have h0 : (List.range h).map (fun _ => (none : Option ℕ)) = mtE (h := h) (fun _ => none) := by
    rw [← map_val_finRange, List.map_map, mtE]
    rfl
  have c1 := rangeC_cost_le' hh'
  have c2 := runFromR_cost_le adj he adjR hadj hh hadjZ hadjC hWN hWB hWA (List.finRange h)
    (fun _ => none)
  rw [map_val_finRange, ← h0, List.length_finRange] at c2
  simp only [solveR, cost_bind, rangeC_val', mapC_val, val_pure]
  have c3 := mapC_cost_le (fun _ => (pure none : Cnt (Option ℕ))) (List.range h) (B := 0)
    (fun _ _ => le_refl _)
  rw [List.length_range] at c3
  have m1 := mul_npow_mul_le (h := h) (W := W) (a := 3)
  have m2 := succ_le_npow_mul (h := h) (W := W) (b := 4) hW1 (by norm_num)
  have m3 : h * cB Z ≤ h * W := Nat.mul_le_mul_left h hWB
  have m4 : h * W ≤ (h + 1) ^ 4 * W := le_trans (Nat.mul_le_mul_right W (show h ≤ (h + 1) ^ 4 by
    calc h ≤ h + 1 := by omega
      _ ≤ (h + 1) ^ 4 := Nat.le_self_pow (by norm_num) _)) le_rfl
  cases hr : (runFromR h adjR (List.map (fun _ => none) (List.range h)) (List.range h)).val with
  | none =>
    simp only [cost_pure]
    nlinarith
  | some m =>
    have hm : m.length = h := by
      have := solveR_val adj he adjR hadj
      rw [solveR] at this
      simp only [val_bind, rangeC_val', mapC_val, val_pure, hr] at this
      cases hs : Graded.Bank.Matching.solve adj with
      | none => rw [hs] at this; simp at this
      | some lk =>
        rw [hs] at this
        simp only [Option.map_some, Option.some.injEq] at this
        have := congrArg List.length this
        simpa using this
    simp only [cost_bind, cost_pure]
    have c4 := mapC_cost_le (fun o => (pure (o.getD 0) : Cnt ℕ)) m (B := 0)
      (fun _ _ => le_refl _)
    rw [hm] at c4
    nlinarith

end Cost

end Matching

end Bank

end Gen

end Graded
