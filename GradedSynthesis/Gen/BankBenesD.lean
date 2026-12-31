import GradedSynthesis.Gen.BankMatch
import GradedSynthesis.Gen.BankBenes
import GradedSynthesis.Bank.BenesD

/-!
# The switch settings of Lemma C.1, counted

`Bank.setD k σ` (proof of Lemma C.1, where alternating the edges around each cycle gives the
settings) computes the settings of the network `net k` realising a permutation `σ` of the
positions, level by level: the conjugate `σ'` of `σ` on (side bit, pair) is decomposed
(`Bank.decompD`) into input switches `a`, two half permutations `σ₀`, `σ₁` and output switches `b`,
with the colouring `a` found by bipartite matching on the pairs (`Bank.pairSdr`, `Bank.sideA`).
This file computes all of it from the permutation given as a table:

* a permutation `σ` of a ranked type is the table `tblE σ` of the ranks of its images
  (`getD_tblE`); `swapR`, `extPermLR`, `extPermR` compute the explicit extension
  `Bank.extPerm f g` of an injection (a product of transpositions, `extPermR_val`); `invR`
  inverts a table (`invR_val`, in particular for `Bank.permOfInj`);
* `pairAdjR` is the pair graph `Bank.pairAdj (posIdx k) σ'` on ranks (`posIdx_val`: the numbering
  `posIdx` of the positions is the rank), `pairSdrR` the matching found by the counted checker
  (`Gen.Bank.Matching.solveR`), `sideAR` the input switches;
* `halfR` gives the tables of `σ₀` and `σ₁`, `invR` the inverse of `σ₀`, `sideBR` the output
  switches (the steps of `Bank.decompOf`: `σ₀ = permOfInj f`, `b` read through `σ₀⁻¹`,
  `σ₁ = permOfInj g`), and `decompDR` the four tables of `decompD` (**`decompDR_val`**);
* **`setDR_val`**: `setDR k (tblE σ)` is the table of `setD k σ` on the switches (in increasing
  rank), and **`setDR_cost_le`**: its cost is at most `800 · 2^k (2^k + 1)^5 (cB Z + 1)` for
  `k + 1 ≤ Z`.
-/

namespace Graded

namespace Gen

namespace Bank

open Exec Graded.Bank

/-! ### Permutation tables -/

section Tables

variable {β : Type} [Rk β]

/-- **The table of a permutation**: the ranks of the images, in increasing rank. -/
def tblE (σ : Equiv.Perm β) : List ℕ := tabE β fun x => (Rk.rk (σ x) : ℕ)

lemma getD_tblE (σ : Equiv.Perm β) (x : β) : (tblE σ).getD (Rk.rk x) 0 = Rk.rk (σ x) :=
  getD_tabE _ x 0

@[simp] lemma length_tblE (σ : Equiv.Perm β) : (tblE σ).length = Rk.card β := by simp [tblE]

lemma tblE_refl : tblE (Equiv.refl β) = List.range (Rk.card β) := by
  rw [tblE, tabE, List.ofFn_eq_map, ← map_val_finRange]
  refine List.map_congr_left fun i _ => ?_
  simp [Rk.rk_unrk]

lemma mem_tblE_lt {σ : Equiv.Perm β} {t : ℕ} (ht : t ∈ tblE σ) : t < Rk.card β := by
  simp only [tblE, tabE, List.mem_ofFn] at ht
  obtain ⟨i, rfl⟩ := ht
  exact (Rk.rk _).isLt

/-- The table of the permutation given by an injective map is the table of the map. -/
lemma tblE_permOfInj [Fintype β] [DecidableEq β] (f : β → β) (hf : Function.Injective f) :
    tblE (permOfInj f hf) = tabE β fun x => (Rk.rk (f x) : ℕ) := rfl

/-- **A counted transposition of an entry**: `t ↦ swap rx ry t`. -/
def swapR (rx ry t : ℕ) : Cnt ℕ := do
  let c₁ ← eqN t rx
  if c₁ then pure ry else do
    let c₂ ← eqN t ry
    if c₂ then pure rx else pure t

lemma swapR_val [DecidableEq β] (x y z : β) :
    (swapR (Rk.rk x) (Rk.rk y) (Rk.rk z)).val = Rk.rk (Equiv.swap x y z) := by
  simp only [swapR, val_bind, eqN_val, Equiv.swap_apply_def]
  by_cases h1 : z = x
  · subst h1; simp
  · by_cases h2 : z = y
    · subst h2; simp [h1, Fin.val_inj, Rk.rk_inj]
    · simp [h1, h2, Fin.val_inj, Rk.rk_inj]

lemma swapR_cost_le {rx ry t Z : ℕ} (hx : rx < 2 ^ Z) (hy : ry < 2 ^ Z) (ht : t < 2 ^ Z) :
    (swapR rx ry t).cost ≤ 2 * cB Z := by
  have h1 := cN_le_cB ht hx
  have h2 := cN_le_cB ht hy
  simp only [swapR, cost_bind, eqN_cost, eqN_val]
  split_ifs
  · simp only [cost_pure]; omega
  · simp only [cost_bind, eqN_cost, eqN_val]
    split_ifs
    · simp only [cost_pure]; omega
    · simp only [cost_pure]; omega

/-- **The counted extension** `Bank.extPermL`: for every source `j` in turn, the transposition
of the current image of `f j` with `g j`. -/
def extPermLR (fR gR : ℕ → Cnt ℕ) : List ℕ → List ℕ → Cnt (List ℕ)
  | [], tbl => pure tbl
  | j :: js, tbl => do
    let a ← fR j
    let rx ← nthC 0 tbl a
    let ry ← gR j
    let tbl' ← mapC (swapR rx ry) tbl
    tick 1
    extPermLR fR gR js tbl'

lemma extPermLR_val [DecidableEq β] {h : ℕ} (f g : Fin h → β) (fR gR : ℕ → Cnt ℕ)
    (hf : ∀ j : Fin h, (fR j).val = Rk.rk (f j)) (hg : ∀ j : Fin h, (gR j).val = Rk.rk (g j)) :
    ∀ (l : List (Fin h)) (σ : Equiv.Perm β),
      (extPermLR fR gR (l.map Fin.val) (tblE σ)).val = tblE (extPermL f g l σ)
  | [], σ => rfl
  | j :: l, σ => by
    simp only [List.map_cons, extPermLR, val_bind, nthC_val, hf j, getD_tblE, hg j, mapC_val]
    have e : (tblE σ).map (fun t => (swapR (Rk.rk (σ (f j))) (Rk.rk (g j)) t).val) =
        tblE (σ.trans (Equiv.swap (σ (f j)) (g j))) := by
      rw [tblE, tabE_map]
      refine tabE_congr fun x => ?_
      simp only [Function.comp_apply, swapR_val, Equiv.trans_apply]
    rw [e, extPermLR_val f g fR gR hf hg l]
    rfl

/-- **The counted explicit extension** `Bank.extPerm f g` of an injection, from the identity
table of size `n`. -/
def extPermR (n h : ℕ) (fR gR : ℕ → Cnt ℕ) : Cnt (List ℕ) := do
  let tbl ← Gen.rangeC n
  let js ← Gen.rangeC h
  extPermLR fR gR js tbl

/-- **The table of the explicit extension.** -/
theorem extPermR_val [DecidableEq β] {h : ℕ} (f g : Fin h → β) (fR gR : ℕ → Cnt ℕ)
    (hf : ∀ j : Fin h, (fR j).val = Rk.rk (f j)) (hg : ∀ j : Fin h, (gR j).val = Rk.rk (g j)) :
    (extPermR (Rk.card β) h fR gR).val = tblE (extPerm f g) := by
  simp only [extPermR, val_bind, rangeC_val']
  rw [← tblE_refl, ← map_val_finRange, extPermLR_val f g fR gR hf hg]
  rfl

lemma extPermLR_cost_le {fR gR : ℕ → Cnt ℕ} {Z m cf cg : ℕ} (hm : m ≤ 2 ^ Z) :
    ∀ (js tbl : List ℕ), tbl.length ≤ m → (∀ t ∈ tbl, t < 2 ^ Z) →
      (∀ j ∈ js, (fR j).val < m ∧ (gR j).val < 2 ^ Z ∧ (fR j).cost ≤ cf ∧ (gR j).cost ≤ cg) →
      (extPermLR fR gR js tbl).cost ≤ js.length * (cf + cg + m * (2 * cB Z + 2) + 1)
  | [], _, _, _, _ => by simp [extPermLR]
  | j :: js, tbl, hlen, htbl, hj => by
    obtain ⟨h1, h2, h3, h4⟩ := hj j List.mem_cons_self
    have hrx : (nthC 0 tbl (fR j).val).val < 2 ^ Z := by
      rw [nthC_val]
      rcases Matching.getD_mem_or tbl (fR j).val 0 with h | h
      · rw [h]; exact Nat.pos_of_ne_zero (by positivity)
      · exact htbl _ h
    have c1 := nthC_cost_le 0 tbl (fR j).val
    have c2 := mapC_cost_le (swapR (nthC 0 tbl (fR j).val).val (gR j).val) tbl (B := 2 * cB Z)
      fun t ht => swapR_cost_le hrx h2 (htbl t ht)
    have hlen' : ((mapC (swapR (nthC 0 tbl (fR j).val).val (gR j).val) tbl).val).length ≤ m := by
      simpa using hlen
    have htbl' : ∀ t ∈ (mapC (swapR (nthC 0 tbl (fR j).val).val (gR j).val) tbl).val,
        t < 2 ^ Z := by
      intro t ht
      simp only [mapC_val, List.mem_map] at ht
      obtain ⟨t', ht', rfl⟩ := ht
      simp only [swapR, val_bind, eqN_val]
      split_ifs
      · exact h2
      · simp only [val_bind, eqN_val]; split_ifs
        · exact hrx
        · exact htbl t' ht'
    have ih := extPermLR_cost_le hm js _ hlen' htbl'
      (fun j' hj' => hj j' (List.mem_cons_of_mem _ hj'))
    simp only [extPermLR, cost_bind, cost_tick, List.length_cons]
    have c2' : tbl.length * (2 * cB Z + 1) ≤ m * (2 * cB Z + 2) := Nat.mul_le_mul hlen (by omega)
    nlinarith

/-- **The cost of the counted extension**, for an identity table of size `n ≤ 2^Z` and `h`
sources, with source ranks below `n`. -/
theorem extPermR_cost_le {fR gR : ℕ → Cnt ℕ} {Z n h cf cg : ℕ} (hn : n < 2 ^ Z) (hh : h < 2 ^ Z)
    (hj : ∀ j, j < h → (fR j).val < n ∧ (gR j).val < 2 ^ Z ∧ (fR j).cost ≤ cf ∧
      (gR j).cost ≤ cg) :
    (extPermR n h fR gR).cost ≤ (n + h) * cB Z + h * (cf + cg + n * (2 * cB Z + 2) + 1) := by
  simp only [extPermR, cost_bind, rangeC_val']
  have c1 := rangeC_cost_le' hn
  have c2 := rangeC_cost_le' hh
  have c3 := extPermLR_cost_le (fR := fR) (gR := gR) (cf := cf) (cg := cg) hn.le (List.range h)
    (List.range n) (by simp) (fun t ht => by rw [List.mem_range] at ht; omega)
    (fun j hj' => hj j (List.mem_range.1 hj'))
  rw [List.length_range] at c3
  nlinarith

/-- **A counted inverse table**: entry `o` is the first index holding `o`. -/
def invR (n : ℕ) (tbl : List ℕ) : Cnt (List ℕ) := do
  let os ← Gen.rangeC n
  mapC (fun o => do
    let is ← Gen.rangeC n
    let r ← findC (fun i => do let t ← nthC 0 tbl i; eqN t o) is
    pure (r.getD 0)) os

/-- **The inverse of a permutation table** is the table of the inverse. -/
theorem invR_val (σ : Equiv.Perm β) : (invR (Rk.card β) (tblE σ)).val = tblE σ.symm := by
  simp only [invR, val_bind, mapC_val, rangeC_val', findC_val, val_pure, eqN_val, nthC_val]
  rw [map_range_eq]
  conv_rhs => rw [tblE, tabE, List.ofFn_eq_map]
  refine List.map_congr_left fun o _ => ?_
  have hfind : (List.range (Rk.card β)).find? (fun i => decide ((tblE σ).getD i 0 = (o : ℕ))) =
      some (Rk.rk (σ.symm (Rk.unrk o)) : ℕ) := by
    rw [List.find?_range_eq_some]
    have key : ∀ i, i < Rk.card β → ((tblE σ).getD i 0 = (o : ℕ) ↔
        i = Rk.rk (σ.symm (Rk.unrk o))) := by
      intro i hi
      have e := getD_tblE σ (Rk.unrk ⟨i, hi⟩)
      rw [Rk.rk_unrk] at e
      rw [e]
      constructor
      · intro h
        have h' : Rk.rk (σ (Rk.unrk ⟨i, hi⟩)) = o := Fin.ext h
        have h'' : σ (Rk.unrk ⟨i, hi⟩) = Rk.unrk o := by
          rw [← h', Rk.unrk_rk]
        have : Rk.unrk ⟨i, hi⟩ = σ.symm (Rk.unrk o) := by rw [← h'', Equiv.symm_apply_apply]
        rw [← this, Rk.rk_unrk]
      · intro h
        have : (⟨i, hi⟩ : Fin (Rk.card β)) = Rk.rk (σ.symm (Rk.unrk o)) := Fin.ext h
        rw [this, Rk.unrk_rk, Equiv.apply_symm_apply, Rk.rk_unrk]
    have hlt := (Rk.rk (σ.symm (Rk.unrk o))).isLt
    refine ⟨by simpa using (key _ hlt).2 rfl, List.mem_range.2 hlt, fun j hj => ?_⟩
    have := (key j (by omega)).not.2 (by omega)
    simpa using this
  rw [hfind]
  rfl

lemma invR_cost_le {n Z : ℕ} {tbl : List ℕ} (hn : n < 2 ^ Z) (htbl : ∀ t ∈ tbl, t < 2 ^ Z) :
    (invR n tbl).cost ≤ n * cB Z + n * (n * cB Z + n * (n + cB Z + 1) + 1) := by
  simp only [invR, cost_bind, rangeC_val']
  refine le_trans (Nat.add_le_add (rangeC_cost_le' hn)
    (mapC_cost_le _ (List.range n) (B := n * cB Z + n * (n + cB Z + 1)) fun o ho => ?_)) ?_
  · rw [List.mem_range] at ho
    simp only [cost_bind, cost_pure, add_zero, rangeC_val']
    refine Nat.add_le_add (rangeC_cost_le' hn) ?_
    refine le_trans (findC_cost_le _ (List.range n) (B := n + cB Z) fun i hi => ?_) (by simp)
    rw [List.mem_range] at hi
    simp only [cost_bind, eqN_cost]
    have e1 := nthC_cost_le 0 tbl i
    have e2 : (nthC 0 tbl i).val < 2 ^ Z := by
      rw [nthC_val]
      rcases Matching.getD_mem_or tbl i 0 with h | h
      · rw [h]; exact Nat.pos_of_ne_zero (by positivity)
      · exact htbl _ h
    have e3 := cN_le_cB e2 (show o < 2 ^ Z by omega)
    omega
  · rw [List.length_range]

end Tables

/-! ### Positions of two levels -/

/-- **The numbering `posIdx` of the positions is the rank.** -/
lemma posIdx_val (k : ℕ) (v : Fin k → Bool) : ((posIdx k v : Fin (2 ^ k)) : ℕ) = Rk.rk v := by
  rw [Rk.rk_fun]
  simp only [posIdx, Equiv.trans_apply, Equiv.arrowCongr_apply, finFunctionFinEquiv_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  cases h : v i <;> simp only [Function.comp_apply, Equiv.refl_symm, Equiv.refl_apply, h,
    Rk.rk_bool, Rk.card_bool] <;> rfl

lemma posIdx_unrk (k : ℕ) (i : Fin (2 ^ k)) : posIdx k (Rk.unrk i) = i := by
  apply Fin.ext
  rw [posIdx_val, Rk.rk_unrk]

lemma rk_posIdx_symm (k : ℕ) (i : Fin (2 ^ k)) :
    ((Rk.rk ((posIdx k).symm i) : Fin (Rk.card (Fin k → Bool))) : ℕ) = i := by
  rw [← posIdx_val, Equiv.apply_symm_apply]

/-- The rank of a position of level `k + 1`: side bit, plus twice the rank of the pair. -/
lemma rk_succ_pos {k : ℕ} (x : Fin (k + 1) → Bool) :
    ((Rk.rk x : Fin (Rk.card (Fin (k + 1) → Bool))) : ℕ) =
      (if x 0 then 1 else 0) + 2 * (Rk.rk (Fin.tail x) : ℕ) := by
  have := rk_pr (Fin.tail x) (x 0)
  rwa [pr_tail] at this

lemma rk_tail_pos {k : ℕ} (x : Fin (k + 1) → Bool) :
    ((Rk.rk (Fin.tail x) : Fin (Rk.card (Fin k → Bool))) : ℕ) = (Rk.rk x : ℕ) / 2 := by
  rw [rk_succ_pos x]
  cases x 0 <;> simp
  omega

lemma head_pos {k : ℕ} (x : Fin (k + 1) → Bool) : x 0 = decide ((Rk.rk x : ℕ) % 2 = 1) := by
  rw [rk_succ_pos x]
  cases x 0 <;> simp

/-- The permutation on (side bit, pair) conjugate to a permutation of the positions. -/
abbrev conjP (k : ℕ) (σ : Equiv.Perm (Fin (k + 1) → Bool)) :
    Equiv.Perm (Bool × (Fin k → Bool)) :=
  (consE k).trans (σ.trans (consE k).symm)

lemma conjP_apply (k : ℕ) (σ : Equiv.Perm (Fin (k + 1) → Bool)) (c : Bool) (v : Fin k → Bool) :
    conjP k σ (c, v) = ((σ (pr v c)) 0, Fin.tail (σ (pr v c))) := rfl

lemma rk_snd_conjP (k : ℕ) (σ : Equiv.Perm (Fin (k + 1) → Bool)) (c : Bool) (v : Fin k → Bool) :
    ((Rk.rk (conjP k σ (c, v)).2 : Fin (Rk.card (Fin k → Bool))) : ℕ) =
      (tblE σ).getD ((if c then 1 else 0) + 2 * (Rk.rk v : ℕ)) 0 / 2 := by
  rw [conjP_apply, rk_tail_pos, ← rk_pr, getD_tblE]

lemma fst_conjP (k : ℕ) (σ : Equiv.Perm (Fin (k + 1) → Bool)) (c : Bool) (v : Fin k → Bool) :
    (conjP k σ (c, v)).1 =
      decide ((tblE σ).getD ((if c then 1 else 0) + 2 * (Rk.rk v : ℕ)) 0 % 2 = 1) := by
  rw [conjP_apply, head_pos (σ (pr v c)), ← rk_pr, getD_tblE]

/-! ### One level of the decomposition -/

/-- **The counted pair graph** `Bank.pairAdj (posIdx k) σ'`: the rank of the output pair reached by
side `l ≠ 0` of the input pair `i`. -/
def pairAdjR (tbl : List ℕ) (i l : ℕ) : Cnt ℕ := do
  let c ← eqN l 0
  let x ← prR i (!c)
  let ρ ← nthC 0 tbl x
  divC ρ 2

lemma pairAdjR_val (k : ℕ) (σ : Equiv.Perm (Fin (k + 1) → Bool)) (i : Fin (2 ^ k)) (l : Fin 3) :
    (pairAdjR (tblE σ) i l).val =
      Rk.rk (pairAdj (posIdx k) (conjP k σ) i l) := by
  rw [pairAdj, rk_snd_conjP, rk_posIdx_symm]
  simp only [pairAdjR, val_bind, eqN_val, prR_val, nthC_val, divC_val]
  by_cases hl : (l : ℕ) = 0
  · have : l = 0 := Fin.ext hl
    simp [this]
  · have : l ≠ 0 := fun h => hl (by rw [h]; rfl)
    simp [this]

/-- **The counted colouring** `Bank.pairSdr (posIdx k) σ'`: the links found by the counted
checker on the pair graph. -/
def pairSdrR (k : ℕ) (tbl : List ℕ) : Cnt (List ℕ) := do
  let n ← pow2C k
  let r ← Matching.solveR n (pairAdjR tbl)
  pure (r.getD [])

lemma rk_injective_pos (k : ℕ) :
    Function.Injective fun v : Fin k → Bool => ((Rk.rk v : Fin (Rk.card (Fin k → Bool))) : ℕ) :=
  fun _ _ h => Rk.rk_injective (Fin.ext h)

lemma pairSdrR_val (k : ℕ) (σ : Equiv.Perm (Fin (k + 1) → Bool)) :
    (pairSdrR k (tblE σ)).val =
      (List.finRange (2 ^ k)).map fun i => (pairSdr (posIdx k) (conjP k σ) i : ℕ) := by
  simp only [pairSdrR, val_bind, val_pure, pow2C_val]
  rw [Matching.solveR_val (pairAdj (posIdx k) (conjP k σ)) (rk_injective_pos k) _
    (pairAdjR_val k σ)]
  rw [show Matching.solve (pairAdj (posIdx k) (conjP k σ)) =
    some (pairSdr (posIdx k) (conjP k σ)) from (Option.some_get _).symm]
  rfl

/-- **The counted input switches** `Bank.sideA`: link `≠ 0`. -/
def sideAR (lkL : List ℕ) : Cnt (List Bool) :=
  mapC (fun l => do let c ← eqN l 0; pure (!c)) lkL

lemma sideAR_val (k : ℕ) (σ : Equiv.Perm (Fin (k + 1) → Bool)) :
    (sideAR ((List.finRange (2 ^ k)).map fun i => (pairSdr (posIdx k) (conjP k σ) i : ℕ))).val =
      tabE (Fin k → Bool) (sideA (posIdx k) (conjP k σ)) := by
  simp only [sideAR, mapC_val, val_bind, eqN_val, val_pure, List.map_map]
  rw [tabE, List.ofFn_eq_map]
  refine List.map_congr_left fun i _ => ?_
  simp only [Function.comp_apply, sideA, posIdx_unrk]
  by_cases h : pairSdr (posIdx k) (conjP k σ) i = 0
  · simp [h]
  · have : (pairSdr (posIdx k) (conjP k σ) i : ℕ) ≠ 0 := fun h' => h (Fin.ext h')
    simp [h, this]

/-- **The counted half permutations**: entry `r` of the table of `σ₀` (`flip = false`) or `σ₁`
(`flip = true`). -/
def halfR (tbl : List ℕ) (aL : List Bool) (flip : Bool) (r : ℕ) : Cnt ℕ := do
  let a ← nthC false aL r
  let x ← prR r (xor a flip)
  let ρ ← nthC 0 tbl x
  divC ρ 2

lemma halfR_val' (tbl : List ℕ) (aL : List Bool) (flip : Bool) (r : ℕ) :
    (halfR tbl aL flip r).val =
      tbl.getD ((if xor (aL.getD r false) flip then 1 else 0) + 2 * r) 0 / 2 := by
  simp only [halfR, val_bind, nthC_val, prR_val, divC_val]

/-- **The counted output switches** `DecompD.b`, from the inverse table of `σ₀`. -/
def sideBR (tbl : List ℕ) (aL : List Bool) (inv : List ℕ) (o : ℕ) : Cnt Bool := do
  let p ← nthC 0 inv o
  let a ← nthC false aL p
  let x ← prR p a
  let ρ ← nthC 0 tbl x
  let m ← modC ρ 2
  eqN m 1

lemma sideBR_val' (tbl : List ℕ) (aL : List Bool) (inv : List ℕ) (o : ℕ) :
    (sideBR tbl aL inv o).val = decide (tbl.getD ((if aL.getD (inv.getD o 0) false then 1 else 0) +
      2 * inv.getD o 0) 0 % 2 = 1) := by
  simp only [sideBR, val_bind, nthC_val, prR_val, modC_val, eqN_val]

/-- **The counted decomposition** `Bank.decompD (posIdx k) σ'` of the conjugate of a permutation
of the positions of level `k + 1`: the tables of the input switches, of `σ₀`, of `σ₁` and of the
output switches. -/
def decompDR (k : ℕ) (tbl : List ℕ) : Cnt (List Bool × List ℕ × List ℕ × List Bool) := do
  let n ← pow2C k
  let lkL ← pairSdrR k tbl
  let aL ← sideAR lkL
  let rs ← Gen.rangeC n
  let t₀ ← mapC (halfR tbl aL false) rs
  let t₁ ← mapC (halfR tbl aL true) rs
  let inv ← invR n t₀
  let bL ← mapC (sideBR tbl aL inv) rs
  pure (aL, t₀, t₁, bL)

/-- The table of a function on the positions of level `k`, over the ranks `0, …, 2^k − 1`. -/
lemma tabE_pos (k : ℕ) {γ : Type} (g : (Fin k → Bool) → γ) (G : ℕ → γ)
    (hG : ∀ v : Fin k → Bool, G (Rk.rk v) = g v) : (List.range (2 ^ k)).map G = tabE _ g := by
  rw [tabE, List.ofFn_eq_map, ← map_val_finRange]
  rw [List.map_map]
  refine List.map_congr_left fun i _ => ?_
  simp only [Function.comp_apply]
  rw [← hG, Rk.rk_unrk]

/-- **The counted decomposition computes the four tables of `decompD`.** -/
theorem decompDR_val (k : ℕ) (σ : Equiv.Perm (Fin (k + 1) → Bool)) :
    (decompDR k (tblE σ)).val =
      (tabE _ (decompD (posIdx k) (conjP k σ)).a, tblE (decompD (posIdx k) (conjP k σ)).σ₀,
        tblE (decompD (posIdx k) (conjP k σ)).σ₁, tabE _ (decompD (posIdx k) (conjP k σ)).b) := by
  set D := decompD (posIdx k) (conjP k σ) with hD
  have ha : (sideAR ((List.finRange (2 ^ k)).map fun i =>
      (pairSdr (posIdx k) (conjP k σ) i : ℕ))).val = tabE (Fin k → Bool) D.a :=
    sideAR_val k σ
  have h0 : ((List.range (2 ^ k)).map fun r => (halfR (tblE σ) (tabE (Fin k → Bool) D.a) false
      r).val) = tblE D.σ₀ := by
    refine tabE_pos k _ _ fun v => ?_
    rw [halfR_val', getD_tabE, Bool.xor_false]
    show _ = ((Rk.rk ((conjP k σ) (D.a v, v)).2 : Fin _) : ℕ)
    rw [rk_snd_conjP]
  have h1 : ((List.range (2 ^ k)).map fun r => (halfR (tblE σ) (tabE (Fin k → Bool) D.a) true
      r).val) = tblE D.σ₁ := by
    refine tabE_pos k _ _ fun v => ?_
    rw [halfR_val', getD_tabE, Bool.xor_true]
    show _ = ((Rk.rk ((conjP k σ) (!D.a v, v)).2 : Fin _) : ℕ)
    rw [rk_snd_conjP]
  have hinv : (invR (2 ^ k) (tblE D.σ₀)).val = tblE D.σ₀.symm := invR_val D.σ₀
  have hb : ((List.range (2 ^ k)).map fun o => (sideBR (tblE σ) (tabE (Fin k → Bool) D.a)
      (tblE D.σ₀.symm) o).val) = tabE _ D.b := by
    refine tabE_pos k _ _ fun v => ?_
    rw [sideBR_val', getD_tblE, getD_tabE]
    show _ = ((conjP k σ) (D.a (D.σ₀.symm v), D.σ₀.symm v)).1
    rw [fst_conjP]
  simp only [decompDR, val_bind, val_pure, pow2C_val, mapC_val, rangeC_val']
  rw [pairSdrR_val, ha, h0, h1, hinv, hb]

/-! ### The settings -/

/-- **The counted switch settings** `Bank.setD k σ` from the table of `σ`, by the recursion of
`setD`: input switches, the settings of the two halves, output switches. -/
def setDR : ℕ → List ℕ → Cnt (List Bool)
  | 0, _ => pure []
  | k + 1, tbl => do
    let D ← decompDR k tbl
    let s₀ ← setDR k D.2.1
    let s₁ ← setDR k D.2.2.1
    let a ← appendC s₀ s₁
    let b ← appendC a D.2.2.2
    appendC D.1 b

/-- **The counted settings are the table of `setD k σ`** on the switches, in increasing rank. -/
theorem setDR_val : ∀ (k : ℕ) (σ : Equiv.Perm (Fin k → Bool)),
    (setDR k (tblE σ)).val = tabE (SwI k) (setD k σ)
  | 0, σ => by
    show [] = List.ofFn _
    simp
  | k + 1, σ => by
    simp only [setDR, val_bind, appendC_val]
    rw [decompDR_val, tabE_SwI]
    simp only
    rw [setDR_val k, setDR_val k]
    rfl

lemma length_setDR : ∀ (k : ℕ) (σ : Equiv.Perm (Fin k → Bool)),
    (setDR k (tblE σ)).val.length = k * 2 ^ k := by
  intro k σ
  rw [setDR_val, length_tabE, card_rk_SwI]

/-! ### Costs -/

section Cost

variable {Z : ℕ}

lemma nthC_tblE_lt {k : ℕ} (σ : Equiv.Perm (Fin k → Bool)) (x : ℕ) :
    (nthC 0 (tblE σ) x).val < 2 ^ k := by
  rw [nthC_val]
  rcases Matching.getD_mem_or (tblE σ) x 0 with h | h
  · rw [h]; exact Nat.one_le_two_pow
  · have := mem_tblE_lt h
    simpa using this

/-- One lookup in a table of level `k + 1` followed by halving, for a position `x < 2^{k+1}`. -/
lemma lookupHalf_cost_le {k : ℕ} (σ : Equiv.Perm (Fin (k + 1) → Bool)) {x : ℕ}
    (hx : x < 2 * 2 ^ k) (hZ : k + 2 ≤ Z) :
    (nthC 0 (tblE σ) x).cost + (divC (nthC 0 (tblE σ) x).val 2).cost ≤ 2 * 2 ^ k + cB Z := by
  have hP : 2 ^ (k + 2) ≤ 2 ^ Z := Nat.pow_le_pow_right (by norm_num) hZ
  have e4 : 2 ^ (k + 2) = 4 * 2 ^ k := by ring
  have hP1 : 1 ≤ 2 ^ k := Nat.one_le_two_pow
  have e1 := nthC_cost_le 0 (tblE σ) x
  have e2 := nthC_tblE_lt σ x
  have e2' : 2 ^ (k + 1) = 2 * 2 ^ k := by ring
  have e3 := cN_le_cB (show (nthC 0 (tblE σ) x).val < 2 ^ Z by omega) (show 2 < 2 ^ Z by omega)
  simp only [divC_cost]
  omega

lemma pairAdjR_cost_le {k : ℕ} {σ : Equiv.Perm (Fin (k + 1) → Bool)} {i l : ℕ}
    (hi : i < 2 ^ k) (hl : l < 3) (hZ : k + 2 ≤ Z) :
    (pairAdjR (tblE σ) i l).cost ≤ 4 * cB Z + 2 * 2 ^ k := by
  have hP : 2 ^ (k + 2) ≤ 2 ^ Z := Nat.pow_le_pow_right (by norm_num) hZ
  have e4 : 2 ^ (k + 2) = 4 * 2 ^ k := by ring
  have hP1 : 1 ≤ 2 ^ k := Nat.one_le_two_pow
  have c1 : cN l 0 ≤ cB Z := cN_le_cB (by omega) (by omega)
  have c2 := prR_cost_le (r := i) (Z := Z) (!decide (l = 0)) (by omega) (by omega)
  have c3 := lookupHalf_cost_le σ (x := (prR i (!decide (l = 0))).val)
    (by rw [prR_val]; split_ifs <;> omega) hZ
  simp only [pairAdjR, cost_bind, eqN_cost, eqN_val]
  omega

lemma halfR_cost_le {k : ℕ} {σ : Equiv.Perm (Fin (k + 1) → Bool)} {aL : List Bool} {fl : Bool}
    {r : ℕ} (hr : r < 2 ^ k) (hZ : k + 2 ≤ Z) :
    (halfR (tblE σ) aL fl r).cost ≤ 3 * 2 ^ k + 3 * cB Z := by
  have hP : 2 ^ (k + 2) ≤ 2 ^ Z := Nat.pow_le_pow_right (by norm_num) hZ
  have e4 : 2 ^ (k + 2) = 4 * 2 ^ k := by ring
  have c1 := nthC_cost_le false aL r
  have c2 := prR_cost_le (r := r) (Z := Z) (xor (nthC false aL r).val fl) (by omega) (by omega)
  have c3 := lookupHalf_cost_le σ (x := (prR r (xor (nthC false aL r).val fl)).val)
    (by rw [prR_val]; split_ifs <;> omega) hZ
  simp only [halfR, cost_bind]
  omega

lemma sideBR_cost_le {k : ℕ} {σ : Equiv.Perm (Fin (k + 1) → Bool)} {aL : List Bool}
    {τ : Equiv.Perm (Fin k → Bool)} {o : ℕ} (ho : o < 2 ^ k) (hZ : k + 2 ≤ Z) :
    (sideBR (tblE σ) aL (tblE τ) o).cost ≤ 5 * 2 ^ k + 4 * cB Z := by
  have hP : 2 ^ (k + 2) ≤ 2 ^ Z := Nat.pow_le_pow_right (by norm_num) hZ
  have e4 : 2 ^ (k + 2) = 4 * 2 ^ k := by ring
  have e2' : 2 ^ (k + 1) = 2 * 2 ^ k := by ring
  have hp := nthC_tblE_lt τ o
  set p := (nthC 0 (tblE τ) o).val with hpdef
  have c0 := nthC_cost_le 0 (tblE τ) o
  have c1 := nthC_cost_le false aL p
  have c2 := prR_cost_le (r := p) (Z := Z) (nthC false aL p).val (by omega) (by omega)
  have hx : (prR p (nthC false aL p).val).val < 2 * 2 ^ k := by
    rw [prR_val]; split_ifs <;> omega
  have c3 := nthC_cost_le 0 (tblE σ) (prR p (nthC false aL p).val).val
  have c4 := nthC_tblE_lt σ (prR p (nthC false aL p).val).val
  have c5 := cN_le_cB (show (nthC 0 (tblE σ) (prR p (nthC false aL p).val).val).val < 2 ^ Z by
    omega) (show 2 < 2 ^ Z by omega)
  have c6 := cN_le_cB (show (nthC 0 (tblE σ) (prR p (nthC false aL p).val).val).val % 2 < 2 ^ Z by
    have := Nat.mod_lt (nthC 0 (tblE σ) (prR p (nthC false aL p).val).val).val
      (show 2 > 0 by norm_num)
    omega) (show 1 < 2 ^ Z by omega)
  simp only [sideBR, cost_bind, modC_cost, modC_val, eqN_cost]
  rw [← hpdef]
  omega

/-- The cost of the counted colouring of one level: the counted checker on `2^k` pairs. -/
lemma pairSdrR_cost_le (k : ℕ) (σ : Equiv.Perm (Fin (k + 1) → Bool)) (hZ : k + 2 ≤ Z) :
    (pairSdrR k (tblE σ)).cost ≤ k * cB (k + 1) +
      120 * (2 ^ k + 1) ^ 4 * (2 ^ k + 1 + cB Z + (4 * cB Z + 2 * 2 ^ k)) := by
  have hP : 2 ^ (k + 2) ≤ 2 ^ Z := Nat.pow_le_pow_right (by norm_num) hZ
  have e4 : 2 ^ (k + 2) = 4 * 2 ^ k := by ring
  have hP1 : 1 ≤ 2 ^ k := Nat.one_le_two_pow
  have cS := Matching.solveR_cost_le (pairAdj (posIdx k) (conjP k σ)) (rk_injective_pos k)
    (pairAdjR (tblE σ)) (pairAdjR_val k σ) (Z := Z) (A := 4 * cB Z + 2 * 2 ^ k) (by omega)
    (fun u l => by
      have := (Rk.rk (pairAdj (posIdx k) (conjP k σ) u l)).isLt
      simp only [Rk.card_fun, Rk.card_bool] at this; omega)
    (fun u l hu hl => pairAdjR_cost_le hu hl hZ)
  have cpow := pow2C_cost_le k
  simp only [pairSdrR, cost_bind, cost_pure, add_zero, pow2C_val]
  omega

/-- The cost of the counted input switches. -/
lemma sideAR_cost_le {lkL : List ℕ} (hl : ∀ l ∈ lkL, l < 2 ^ Z) :
    (sideAR lkL).cost ≤ lkL.length * (cB Z + 1) := by
  unfold sideAR
  refine mapC_cost_le _ _ fun l hl' => ?_
  simp only [cost_bind, eqN_cost, cost_pure, add_zero]
  exact cN_le_cB (hl l hl') Nat.one_le_two_pow

/-- The arithmetic of one level of the decomposition. -/
lemma decomp_arith (n B cpow cP cA cR c0 c1 cI cO : ℕ) (hn1 : 1 ≤ n)
    (hpow : cpow ≤ n * B)
    (hP : cP ≤ n * B + 120 * (n + 1) ^ 4 * (n + 1 + B + (4 * B + 2 * n)))
    (hA : cA ≤ n * (B + 1)) (hR : cR ≤ n * B) (h0 : c0 ≤ n * (3 * n + 3 * B + 1))
    (h1 : c1 ≤ n * (3 * n + 3 * B + 1))
    (hI : cI ≤ n * B + n * (n * B + n * (n + B + 1) + 1)) (hO : cO ≤ n * (5 * n + 4 * B + 1)) :
    cpow + (cP + (cA + (cR + (c0 + (c1 + (cI + cO)))))) ≤ 700 * (n + 1) ^ 5 * (B + 1) := by
  have m1 : 120 * (n + 1) ^ 4 * (n + 1 + B + (4 * B + 2 * n)) ≤ 600 * (n + 1) ^ 5 * (B + 1) := by
    have : n + 1 + B + (4 * B + 2 * n) ≤ 5 * ((n + 1) * (B + 1)) := by nlinarith
    calc 120 * (n + 1) ^ 4 * (n + 1 + B + (4 * B + 2 * n))
        ≤ 120 * (n + 1) ^ 4 * (5 * ((n + 1) * (B + 1))) := Nat.mul_le_mul_left _ this
      _ = 600 * (n + 1) ^ 5 * (B + 1) := by ring
  have q1 : n * (B + 1) ≤ (n + 1) ^ 5 * (B + 1) :=
    Nat.mul_le_mul_right _ (le_trans (by omega) (Nat.le_self_pow (by norm_num) _))
  have q2 : (n + 1) ^ 3 * (B + 1) ≤ (n + 1) ^ 5 * (B + 1) :=
    Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by omega) (by norm_num))
  have q3 : (n + 1) ^ 2 * (B + 1) ≤ (n + 1) ^ 5 * (B + 1) :=
    Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by omega) (by norm_num))
  have r1 : n * B ≤ n * (B + 1) := Nat.mul_le_mul_left _ (by omega)
  have r2 : n * (3 * n + 3 * B + 1) ≤ 4 * ((n + 1) ^ 2 * (B + 1)) := by nlinarith
  have r3 : n * B + n * (n * B + n * (n + B + 1) + 1) ≤ 4 * ((n + 1) ^ 3 * (B + 1)) := by
    nlinarith [Nat.zero_le (n * n * B), Nat.zero_le (n * B), Nat.zero_le (n * n * n)]
  have r4 : n * (5 * n + 4 * B + 1) ≤ 5 * ((n + 1) ^ 2 * (B + 1)) := by nlinarith
  nlinarith

/-- The cost of one level of the decomposition: at most `700 (2^k + 1)^5 (cB Z + 1)`. -/
theorem decompDR_cost_le (k : ℕ) (σ : Equiv.Perm (Fin (k + 1) → Bool)) (hZ : k + 2 ≤ Z) :
    (decompDR k (tblE σ)).cost ≤ 700 * (2 ^ k + 1) ^ 5 * (cB Z + 1) := by
  have hP : 2 ^ (k + 2) ≤ 2 ^ Z := Nat.pow_le_pow_right (by norm_num) hZ
  have e4 : 2 ^ (k + 2) = 4 * 2 ^ k := by ring
  have hP1 : 1 ≤ 2 ^ k := Nat.one_le_two_pow
  have hk : k < 2 ^ k := Nat.lt_two_pow_self
  set D := decompD (posIdx k) (conjP k σ) with hD
  -- the matching
  have cS := Matching.solveR_cost_le (pairAdj (posIdx k) (conjP k σ)) (rk_injective_pos k)
    (pairAdjR (tblE σ)) (pairAdjR_val k σ) (Z := Z) (A := 4 * cB Z + 2 * 2 ^ k) (by omega)
    (fun u l => by
      have := (Rk.rk (pairAdj (posIdx k) (conjP k σ) u l)).isLt
      simp only [Rk.card_fun, Rk.card_bool] at this; omega)
    (fun u l hu hl => pairAdjR_cost_le hu hl hZ)
  have cpow := pow2C_cost_le k
  have hcB : cB (k + 1) ≤ cB Z := cB_mono (by omega)
  have cpow' : k * cB (k + 1) ≤ 2 ^ k * cB Z := Nat.mul_le_mul hk.le hcB
  have cP : (pairSdrR k (tblE σ)).cost ≤ 2 ^ k * cB Z +
      120 * (2 ^ k + 1) ^ 4 * (2 ^ k + 1 + cB Z + (4 * cB Z + 2 * 2 ^ k)) := by
    simp only [pairSdrR, cost_bind, cost_pure, add_zero, pow2C_val]
    omega
  have hlk := pairSdrR_val k σ
  have cA : (sideAR (pairSdrR k (tblE σ)).val).cost ≤ 2 ^ k * (cB Z + 1) := by
    unfold sideAR
    refine le_trans (mapC_cost_le _ _ (B := cB Z) fun l hl => ?_) (by rw [hlk]; simp)
    simp only [cost_bind, eqN_cost, cost_pure, add_zero]
    rw [hlk, List.mem_map] at hl
    obtain ⟨i, -, rfl⟩ := hl
    exact cN_le_cB (by have := (pairSdr (posIdx k) (conjP k σ) i).isLt; omega) (by omega)
  rw [hlk] at cA
  have cH : ∀ fl, (mapC (halfR (tblE σ) (tabE (Fin k → Bool) D.a) fl)
      (List.range (2 ^ k))).cost ≤ 2 ^ k * (3 * 2 ^ k + 3 * cB Z + 1) := by
    intro fl
    refine le_trans (mapC_cost_le _ _ (B := 3 * 2 ^ k + 3 * cB Z) fun r hr => ?_) (by simp)
    exact halfR_cost_le (List.mem_range.1 hr) hZ
  have cI := invR_cost_le (n := 2 ^ k) (Z := Z) (tbl := tblE D.σ₀) (by omega)
    (fun t ht => by have := mem_tblE_lt ht; simp only [Rk.card_fun, Rk.card_bool] at this; omega)
  have cO : (mapC (sideBR (tblE σ) (tabE (Fin k → Bool) D.a) (tblE D.σ₀.symm))
      (List.range (2 ^ k))).cost ≤ 2 ^ k * (5 * 2 ^ k + 4 * cB Z + 1) := by
    refine le_trans (mapC_cost_le _ _ (B := 5 * 2 ^ k + 4 * cB Z) fun o ho => ?_) (by simp)
    exact sideBR_cost_le (List.mem_range.1 ho) hZ
  have cR := rangeC_cost_le' (show 2 ^ k < 2 ^ Z by omega)
  have h0 : ((List.range (2 ^ k)).map fun r => (halfR (tblE σ) (tabE (Fin k → Bool) D.a) false
      r).val) = tblE D.σ₀ := by
    refine tabE_pos k _ _ fun v => ?_
    rw [halfR_val', getD_tabE, Bool.xor_false]
    show _ = ((Rk.rk ((conjP k σ) (D.a v, v)).2 : Fin _) : ℕ)
    rw [rk_snd_conjP]
  have hinv : (invR (2 ^ k) (tblE D.σ₀)).val = tblE D.σ₀.symm := invR_val D.σ₀
  have ha : (sideAR ((List.finRange (2 ^ k)).map fun i =>
      (pairSdr (posIdx k) (conjP k σ) i : ℕ))).val = tabE (Fin k → Bool) D.a :=
    sideAR_val k σ
  have key := decomp_arith (2 ^ k) (cB Z) _ _ _ _ _ _ _ _ hP1 (cpow.trans cpow') cP cA cR
    (cH false) (cH true) cI cO
  simp only [decompDR, cost_bind, pow2C_val, cost_pure, add_zero, rangeC_val', mapC_val]
  rw [hlk, ha, h0, hinv]
  exact key

/-- The arithmetic of one level of the settings. -/
lemma setD_arith (n B k a s₀ s₁ : ℕ) (hn1 : 1 ≤ n) (hk : k < n)
    (ha : a ≤ 700 * (n + 1) ^ 5 * (B + 1)) (h₀ : s₀ ≤ 800 * n * (n + 1) ^ 5 * (B + 1))
    (h₁ : s₁ ≤ 800 * n * (n + 1) ^ 5 * (B + 1)) :
    a + (s₀ + (s₁ + (k * n + 1 + (k * n + k * n + 1 + (n + 1))))) ≤
      800 * (n * 2) * (n * 2 + 1) ^ 5 * (B + 1) := by
  have g1 : (n + 1) ^ 5 ≤ 2 * n * (n * 2 + 1) ^ 4 := by
    have a1 : n + 1 ≤ 2 * n := by omega
    have a2 : (n + 1) ^ 4 ≤ (n * 2 + 1) ^ 4 := Nat.pow_le_pow_left (by omega) 4
    calc (n + 1) ^ 5 = (n + 1) * (n + 1) ^ 4 := by ring
      _ ≤ (2 * n) * (n * 2 + 1) ^ 4 := Nat.mul_le_mul a1 a2
  have g2 : (2 * n + 1) * (n + 1) ^ 5 * (B + 1) ≤ n * 2 * (n * 2 + 1) ^ 5 * (B + 1) := by
    have := Nat.mul_le_mul_left (2 * n + 1) g1
    have e : n * 2 * (n * 2 + 1) ^ 5 = (2 * n + 1) * (2 * n * (n * 2 + 1) ^ 4) := by ring
    rw [e]
    exact Nat.mul_le_mul_right _ this
  have g3 : k * n + (k * n + k * n) + n + 3 ≤ 100 * (n + 1) ^ 5 * (B + 1) := by
    have h5 : (n + 1) ^ 2 ≤ (n + 1) ^ 5 := Nat.pow_le_pow_right (by omega) (by norm_num)
    have : (n + 1) ^ 5 ≤ (n + 1) ^ 5 * (B + 1) := Nat.le_mul_of_pos_right _ (by omega)
    nlinarith
  nlinarith

/-- **The cost of the counted settings**: at most `800 · 2^k (2^k + 1)^5 (cB Z + 1)` for
`k + 1 ≤ Z`. -/
theorem setDR_cost_le : ∀ (k : ℕ) (σ : Equiv.Perm (Fin k → Bool)), k + 1 ≤ Z →
    (setDR k (tblE σ)).cost ≤ 800 * 2 ^ k * (2 ^ k + 1) ^ 5 * (cB Z + 1)
  | 0, σ, _ => by simp [setDR]
  | k + 1, σ, hZ => by
    have c1 := decompDR_cost_le k σ (by omega)
    have c2 := setDR_cost_le k (decompD (posIdx k) (conjP k σ)).σ₀ (by omega)
    have c3 := setDR_cost_le k (decompD (posIdx k) (conjP k σ)).σ₁ (by omega)
    have l2 := length_setDR k (decompD (posIdx k) (conjP k σ)).σ₀
    have l3 := length_setDR k (decompD (posIdx k) (conjP k σ)).σ₁
    have hk : k < 2 ^ k := Nat.lt_two_pow_self
    have key := setD_arith (2 ^ k) (cB Z) k _ _ _ Nat.one_le_two_pow hk c1 c2 c3
    simp only [setDR, cost_bind, appendC_cost, appendC_val, List.length_append]
    rw [decompDR_val]
    simp only
    rw [l2, l3, length_tabE]
    show _ ≤ 800 * 2 ^ (k + 1) * (2 ^ (k + 1) + 1) ^ 5 * (cB Z + 1)
    rw [show Rk.card (Fin k → Bool) = 2 ^ k from rfl, pow_succ]
    exact key

end Cost

end Bank

end Gen

end Graded
