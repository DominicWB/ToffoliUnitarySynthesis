import Mathlib.Combinatorics.Hall.Basic
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Fintype.Pi
import Mathlib.Logic.Equiv.Fintype
import Mathlib.Tactic
import GradedSynthesis.Semantics.Enum

/-!
# The rearrangeable switch network of Lemma C.1

The proof of Lemma C.1 realises every permutation of the `B = 2^k` intermediate words with one
fixed network of two-word switches: pair the inputs and the outputs; the permutation edges
between input pairs and output pairs form a degree-two bipartite multigraph whose edges admit two
alternating colours; one switch per input pair and one per output pair place the two colours on
separate halves, and each half is a permutation of `B/2` words, realised recursively.

Positions are bit strings `Fin k → Bool`; bit `0` is the side of a pair and `Fin.tail` the pair.
Switch indices `SwI k` are defined recursively (`inp`, `top`, `bot`, `out`), and `net k` is the
list of switches `(index, position, position)`, `k · 2^k` of them (`length_net`).

* `decomp`: every permutation `σ` of `Bool × P` is `flipP a`, then the two halves permuted
  separately (`mergeP σ₀ σ₁`), then `flipP b`. The colouring comes from Hall's theorem: the
  input pairs have a system of distinct output pairs.
* `runSw c L u`: the contents `u` after the conditional swaps `L` with settings `c`.
* **`exists_setting`**: for every permutation `σ` of the positions there are settings `c` with
  `runSw c (net k) u = u ∘ σ.symm` for all contents `u` (the content at `p` moves to `σ p`).
-/

open Finset

namespace Graded

namespace Bank

/-! ### Two-sided decomposition of a permutation -/

section Decomp

variable {P : Type*} [Fintype P] [DecidableEq P]

/-- Flip the side bit of pair `v` when `a v`. -/
def flipP (a : P → Bool) : Equiv.Perm (Bool × P) where
  toFun x := (xor x.1 (a x.2), x.2)
  invFun x := (xor x.1 (a x.2), x.2)
  left_inv x := by simp
  right_inv x := by simp

@[simp] lemma flipP_apply (a : P → Bool) (x : Bool × P) : flipP a x = (xor x.1 (a x.2), x.2) :=
  rfl

@[simp] lemma flipP_symm_apply (a : P → Bool) (x : Bool × P) :
    (flipP a).symm x = (xor x.1 (a x.2), x.2) := rfl

/-- Permute the half `false` by `σ₀` and the half `true` by `σ₁`. -/
def mergeP (σ₀ σ₁ : Equiv.Perm P) : Equiv.Perm (Bool × P) where
  toFun x := (x.1, (if x.1 then σ₁ else σ₀) x.2)
  invFun x := (x.1, (if x.1 then σ₁ else σ₀).symm x.2)
  left_inv x := by rcases x with ⟨c, p⟩; cases c <;> simp
  right_inv x := by rcases x with ⟨c, p⟩; cases c <;> simp

@[simp] lemma mergeP_apply (σ₀ σ₁ : Equiv.Perm P) (x : Bool × P) :
    mergeP σ₀ σ₁ x = (x.1, (if x.1 then σ₁ else σ₀) x.2) := rfl

@[simp] lemma mergeP_symm_apply (σ₀ σ₁ : Equiv.Perm P) (x : Bool × P) :
    (mergeP σ₀ σ₁).symm x = (x.1, (if x.1 then σ₁ else σ₀).symm x.2) := rfl

lemma bool_eq_not_of_ne {a b : Bool} (h : a ≠ b) : b = !a := by
  cases a <;> cases b <;> simp_all

/-- **Decomposition** (the two colours of the proof of Lemma C.1). Every permutation of
`Bool × P` is an input layer of pair switches, two independent half permutations, and an output
layer of pair switches. -/
theorem decomp (σ : Equiv.Perm (Bool × P)) : ∃ (a b : P → Bool) (σ₀ σ₁ : Equiv.Perm P),
    σ = (flipP a).trans ((mergeP σ₀ σ₁).trans (flipP b)) := by
  classical
  -- the output pairs reached from input pair `p`
  let t : P → Finset P := fun p => {(σ (false, p)).2, (σ (true, p)).2}
  have hall : ∀ s : Finset P, s.card ≤ (s.biUnion t).card := by
    intro s
    have h1 : ((univ ×ˢ s).image σ).card = 2 * s.card := by
      rw [card_image_of_injective _ σ.injective, card_product, card_univ, Fintype.card_bool]
    have h2 : (univ ×ˢ s).image σ ⊆ univ ×ˢ (s.biUnion t) := by
      intro y hy
      rw [mem_image] at hy
      obtain ⟨x, hx, rfl⟩ := hy
      rw [mem_product] at hx ⊢
      refine ⟨mem_univ _, mem_biUnion.2 ⟨x.2, hx.2, ?_⟩⟩
      rcases x with ⟨c, p⟩
      cases c <;> simp [t]
    have h3 := card_le_card h2
    rw [h1, card_product, card_univ, Fintype.card_bool] at h3
    omega
  obtain ⟨f, hf, hft⟩ := (all_card_le_biUnion_card_iff_exists_injective t).1 hall
  have hside : ∀ p, ∃ c : Bool, (σ (c, p)).2 = f p := by
    intro p
    have := hft p
    simp only [t, mem_insert, mem_singleton] at this
    rcases this with h | h
    · exact ⟨false, h.symm⟩
    · exact ⟨true, h.symm⟩
  choose a ha using hside
  have hfb : Function.Bijective f := Finite.injective_iff_bijective.1 hf
  let σ₀ : Equiv.Perm P := Equiv.ofBijective f hfb
  have hσ₀ : ∀ p, σ₀ p = f p := fun _ => rfl
  -- the side of the output reached by the top element of the pair mapped to `o`
  let b : P → Bool := fun o => (σ (a (σ₀.symm o), σ₀.symm o)).1
  let g : P → P := fun p => (σ (!a p, p)).2
  -- the bottom element of pair `q` reaches the other side of the output pair `g q`
  have hbot : ∀ q, (σ (!a q, q)).1 = !b (g q) := by
    intro q
    obtain ⟨p₀, hp₀⟩ : ∃ p₀, σ₀.symm (g q) = p₀ := ⟨_, rfl⟩
    have hfp : f p₀ = g q := by rw [← hσ₀, ← hp₀, Equiv.apply_symm_apply]
    have hneq : ((a p₀, p₀) : Bool × P) ≠ (!a q, q) := by
      intro h
      simp only [Prod.mk.injEq] at h
      obtain ⟨h1, rfl⟩ := h
      cases h2 : a p₀ <;> simp [h2] at h1
    have hne : σ (a p₀, p₀) ≠ σ (!a q, q) := fun h => hneq (σ.injective h)
    have h2 : (σ (a p₀, p₀)).1 ≠ (σ (!a q, q)).1 :=
      fun h1 => hne (Prod.ext h1 ((ha p₀).trans hfp))
    have hb : b (g q) = (σ (a p₀, p₀)).1 := by simp only [b, hp₀]
    rw [hb]
    exact bool_eq_not_of_ne h2
  have hg : Function.Injective g := by
    intro p p' hpp
    have e1 := hbot p
    have e2 := hbot p'
    rw [← hpp] at e2
    have : σ (!a p, p) = σ (!a p', p') := Prod.ext (e1.trans e2.symm) hpp
    have := σ.injective this
    simp only [Prod.mk.injEq] at this
    exact this.2
  let σ₁ : Equiv.Perm P := Equiv.ofBijective g (Finite.injective_iff_bijective.1 hg)
  refine ⟨a, b, σ₀, σ₁, ?_⟩
  ext1 x
  rcases x with ⟨c, p⟩
  simp only [Equiv.trans_apply, flipP_apply, mergeP_apply]
  by_cases hc : c = a p
  · subst hc
    have hx : xor (a p) (a p) = false := by cases a p <;> rfl
    rw [hx]
    simp only [Bool.false_eq_true, if_false, Bool.false_xor]
    have hb : b (σ₀ p) = (σ (a p, p)).1 := by
      simp only [b, Equiv.symm_apply_apply]
    rw [hb, hσ₀, ← ha p]
  · have hc' : c = !a p := by
      cases c <;> cases hap : a p <;> simp_all
    subst hc'
    have hx : xor (!a p) (a p) = true := by cases a p <;> rfl
    rw [hx]
    simp only [if_true, Bool.true_xor]
    have hσ₁ : σ₁ p = g p := rfl
    rw [hσ₁, ← hbot p]

end Decomp

/-! ### Positions and switch indices -/

/-- The position with side bit `c` in pair `v`. -/
def pr {k : ℕ} (v : Fin k → Bool) (c : Bool) : Fin (k + 1) → Bool := Fin.cons c v

@[simp] lemma pr_zero {k : ℕ} (v : Fin k → Bool) (c : Bool) : pr v c 0 = c := by
  simp [pr]

@[simp] lemma tail_pr {k : ℕ} (v : Fin k → Bool) (c : Bool) : Fin.tail (pr v c) = v := by
  simp [pr]

@[simp] lemma pr_tail {k : ℕ} (x : Fin (k + 1) → Bool) : pr (Fin.tail x) (x 0) = x := by
  simp [pr]

lemma swap_pr {k : ℕ} (t : Fin k → Bool) (c : Bool) :
    Equiv.swap (pr t false) (pr t true) (pr t c) = pr t (!c) := by
  cases c
  · exact Equiv.swap_apply_left _ _
  · exact Equiv.swap_apply_right _ _

lemma swap_pr_self {k : ℕ} (x : Fin (k + 1) → Bool) :
    Equiv.swap (pr (Fin.tail x) false) (pr (Fin.tail x) true) x = pr (Fin.tail x) (!x 0) := by
  have h := swap_pr (Fin.tail x) (x 0)
  rwa [pr_tail] at h

lemma pr_injective {k : ℕ} (c : Bool) : Function.Injective fun v : Fin k → Bool => pr v c := by
  intro v v' h
  have := congrArg Fin.tail h
  simpa using this

lemma pr_inj {k : ℕ} {v v' : Fin k → Bool} {c c' : Bool} : pr v c = pr v' c' ↔ v = v' ∧ c = c' := by
  constructor
  · intro h
    exact ⟨by simpa using congrArg Fin.tail h, by simpa using congrFun h 0⟩
  · rintro ⟨rfl, rfl⟩; rfl

/-- Positions `Fin (k+1) → Bool` as (side bit, pair). -/
def consE (k : ℕ) : Bool × (Fin k → Bool) ≃ (Fin (k + 1) → Bool) where
  toFun p := pr p.2 p.1
  invFun x := (x 0, Fin.tail x)
  left_inv p := by simp
  right_inv x := pr_tail x

@[simp] lemma consE_apply (k : ℕ) (p : Bool × (Fin k → Bool)) : consE k p = pr p.2 p.1 := rfl

@[simp] lemma consE_symm_apply (k : ℕ) (x : Fin (k + 1) → Bool) :
    (consE k).symm x = (x 0, Fin.tail x) := rfl

/-- Switch indices of the network on `2^k` positions. -/
def SwI : ℕ → Type
  | 0 => Empty
  | k + 1 => (Fin k → Bool) ⊕ (SwI k ⊕ SwI k) ⊕ (Fin k → Bool)

instance instFintypeSwI : (k : ℕ) → Fintype (SwI k)
  | 0 => inferInstanceAs (Fintype Empty)
  | k + 1 =>
    letI := instFintypeSwI k
    inferInstanceAs (Fintype ((Fin k → Bool) ⊕ (SwI k ⊕ SwI k) ⊕ (Fin k → Bool)))

instance instDecEqSwI : (k : ℕ) → DecidableEq (SwI k)
  | 0 => inferInstanceAs (DecidableEq Empty)
  | k + 1 =>
    letI := instDecEqSwI k
    inferInstanceAs (DecidableEq ((Fin k → Bool) ⊕ (SwI k ⊕ SwI k) ⊕ (Fin k → Bool)))

/-- The explicit ranking of the switches, by recursion on `k`. -/
instance instRkSwI : (k : ℕ) → Rk (SwI k)
  | 0 => inferInstanceAs (Rk Empty)
  | k + 1 =>
    letI := instRkSwI k
    inferInstanceAs (Rk ((Fin k → Bool) ⊕ (SwI k ⊕ SwI k) ⊕ (Fin k → Bool)))

/-- The explicit enumeration of the switches, by recursion on `k`. -/
instance instEnumSwI : (k : ℕ) → Enum (SwI k)
  | 0 => inferInstanceAs (Enum Empty)
  | k + 1 =>
    letI := instEnumSwI k
    inferInstanceAs (Enum ((Fin k → Bool) ⊕ (SwI k ⊕ SwI k) ⊕ (Fin k → Bool)))

/-- The input switch of pair `v`. -/
def SwI.inp {k : ℕ} (v : Fin k → Bool) : SwI (k + 1) := Sum.inl v

/-- A switch of the half `false`. -/
def SwI.top {k : ℕ} (s : SwI k) : SwI (k + 1) := Sum.inr (Sum.inl (Sum.inl s))

/-- A switch of the half `true`. -/
def SwI.bot {k : ℕ} (s : SwI k) : SwI (k + 1) := Sum.inr (Sum.inl (Sum.inr s))

/-- The output switch of pair `v`. -/
def SwI.out {k : ℕ} (v : Fin k → Bool) : SwI (k + 1) := Sum.inr (Sum.inr v)

lemma card_SwI : ∀ k, Fintype.card (SwI k) = k * 2 ^ k
  | 0 => by
    show Fintype.card Empty = 0 * 2 ^ 0
    simp
  | k + 1 => by
    letI := instFintypeSwI k
    show Fintype.card ((Fin k → Bool) ⊕ (SwI k ⊕ SwI k) ⊕ (Fin k → Bool)) = (k + 1) * 2 ^ (k + 1)
    rw [Fintype.card_sum, Fintype.card_sum, Fintype.card_sum, card_SwI k]
    simp only [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
    ring

/-! ### Conditional swaps -/

section RunSw

variable {κ Q α : Type*} [DecidableEq Q]

/-- The contents after the conditional swaps `L` (applied in order) with settings `c`. -/
def runSw (c : κ → Bool) : List (κ × Q × Q) → (Q → α) → Q → α
  | [], u => u
  | s :: L, u => runSw c L (if c s.1 then u ∘ Equiv.swap s.2.1 s.2.2 else u)

@[simp] lemma runSw_nil (c : κ → Bool) (u : Q → α) : runSw c [] u = u := rfl

lemma runSw_cons (c : κ → Bool) (s : κ × Q × Q) (L : List (κ × Q × Q)) (u : Q → α) :
    runSw c (s :: L) u = runSw c L (if c s.1 then u ∘ Equiv.swap s.2.1 s.2.2 else u) := rfl

lemma runSw_append (c : κ → Bool) (L₁ L₂ : List (κ × Q × Q)) (u : Q → α) :
    runSw c (L₁ ++ L₂) u = runSw c L₂ (runSw c L₁ u) := by
  induction L₁ generalizing u with
  | nil => rfl
  | cons s L ih => simp only [List.cons_append, runSw_cons, ih]

variable {κ' Q' : Type*} [DecidableEq Q']

/-- Relabelled switches act on the image of the relabelling as the original switches. -/
lemma runSw_map_comp (c : κ' → Bool) (g : κ → κ') {e : Q → Q'} (he : Function.Injective e)
    (L : List (κ × Q × Q)) (u : Q' → α) :
    runSw c (L.map fun s => (g s.1, e s.2.1, e s.2.2)) u ∘ e = runSw (c ∘ g) L (u ∘ e) := by
  induction L generalizing u with
  | nil => rfl
  | cons s L ih =>
    simp only [List.map_cons, runSw_cons]
    rw [ih]
    congr 1
    simp only [Function.comp_apply]
    split_ifs
    · funext x
      simp only [Function.comp_apply, he.swap_apply]
    · rfl

/-- Relabelled switches do not touch positions outside the image. -/
lemma runSw_map_of_not_mem (c : κ' → Bool) (g : κ → κ') (e : Q → Q') (L : List (κ × Q × Q))
    (u : Q' → α) (x : Q') (hx : ∀ p, e p ≠ x) :
    runSw c (L.map fun s => (g s.1, e s.2.1, e s.2.2)) u x = u x := by
  induction L generalizing u with
  | nil => rfl
  | cons s L ih =>
    simp only [List.map_cons, runSw_cons]
    rw [ih]
    split_ifs
    · simp only [Function.comp_apply]
      rw [Equiv.swap_apply_of_ne_of_ne (hx _).symm (hx _).symm]
    · rfl

end RunSw

/-! ### The network -/

/-- One layer of pair switches with indices `sid`. -/
def layer {κ : Type*} {k : ℕ} (sid : (Fin k → Bool) → κ) :
    List (κ × (Fin (k + 1) → Bool) × (Fin (k + 1) → Bool)) :=
  (Enum.elems : List (Fin k → Bool)).map fun v => (sid v, pr v false, pr v true)

/-- **The network** on `2^k` positions: input layer, the two halves, output layer. -/
def net : (k : ℕ) → List (SwI k × (Fin k → Bool) × (Fin k → Bool))
  | 0 => []
  | k + 1 =>
    layer (k := k) SwI.inp ++
    ((net k).map fun s => (SwI.top s.1, pr s.2.1 false, pr s.2.2 false)) ++
    ((net k).map fun s => (SwI.bot s.1, pr s.2.1 true, pr s.2.2 true)) ++
    layer (k := k) SwI.out

lemma length_net : ∀ k, (net k).length = k * 2 ^ k
  | 0 => rfl
  | k + 1 => by
    simp only [net, layer, List.length_append, List.length_map, Enum.length_elems,
      Fintype.card_fun, Fintype.card_bool, Fintype.card_fin, length_net k]
    ring

/-- The two positions of every switch differ. -/
lemma net_ne : ∀ (k : ℕ), ∀ s ∈ net k, s.2.1 ≠ s.2.2
  | 0 => by simp [net]
  | k + 1 => by
    intro s hs
    simp only [net, layer, List.mem_append, List.mem_map] at hs
    rcases hs with ((⟨v, _, rfl⟩ | ⟨s', hs', rfl⟩) | ⟨s', hs', rfl⟩) | ⟨v, _, rfl⟩
    · simp [pr_inj]
    · intro h
      exact net_ne k s' hs' ((pr_inj.1 h).1)
    · intro h
      exact net_ne k s' hs' ((pr_inj.1 h).1)
    · simp [pr_inj]

/-- A layer flips the side bit of the pairs whose switch is set. -/
lemma runSw_layer {κ α : Type*} {k : ℕ} (c : κ → Bool) (sid : (Fin k → Bool) → κ)
    (u : (Fin (k + 1) → Bool) → α) :
    runSw c (layer sid) u = fun x => u (pr (Fin.tail x) (xor (x 0) (c (sid (Fin.tail x))))) := by
  have key : ∀ l : List (Fin k → Bool), l.Nodup → ∀ u : (Fin (k + 1) → Bool) → α,
      runSw c (l.map fun v => (sid v, pr v false, pr v true)) u =
        fun x : Fin (k + 1) → Bool =>
          if (Fin.tail x : Fin k → Bool) ∈ l ∧ c (sid (Fin.tail x)) = true then
            u (pr (Fin.tail x) (!x 0))
          else u x := by
    intro l
    induction l with
    | nil => intro _ u; funext x; simp
    | cons v l ih =>
      intro hnd u
      rw [List.nodup_cons] at hnd
      simp only [List.map_cons, runSw_cons]
      rw [ih hnd.2]
      funext x
      beta_reduce
      by_cases hxv : Fin.tail x = v
      · subst hxv
        have hnot := hnd.1
        simp only [hnot, false_and, if_false, List.mem_cons_self, true_and]
        split_ifs with hc
        · simp only [Function.comp_apply]
          rw [swap_pr_self]
        · rfl
      · have hmem : (Fin.tail x : Fin k → Bool) ∈ v :: l ↔ (Fin.tail x : Fin k → Bool) ∈ l := by
          simp [hxv]
        have hu' : ∀ y : Fin (k + 1) → Bool, Fin.tail y ≠ v →
            (if c (sid v) = true then u ∘ Equiv.swap (pr v false) (pr v true) else u) y = u y := by
          intro y hy
          split_ifs
          · simp only [Function.comp_apply]
            rw [Equiv.swap_apply_of_ne_of_ne]
            · intro h; apply hy; rw [h, tail_pr]
            · intro h; apply hy; rw [h, tail_pr]
          · rfl
        simp only [hmem]
        rw [hu' x hxv, hu' _ (by rw [tail_pr]; exact hxv)]
  rw [layer, key _ Enum.nodup_elems u]
  funext x
  simp only [Enum.mem_elems, true_and]
  split_ifs with h
  · rw [h]; cases x 0 <;> rfl
  · have : c (sid (Fin.tail x)) = false := by simpa using h
    rw [this, Bool.xor_false, pr_tail]

/-- **One level of the network**: the halves realise `σ₀`, `σ₁` for the settings of `top`,
`bot`; the contents at `x` come from the position computed through the two layers. -/
lemma runSw_net_succ {k : ℕ} (c : SwI (k + 1) → Bool) {σ₀ σ₁ : Equiv.Perm (Fin k → Bool)}
    (h₀ : ∀ u : (Fin k → Bool) → Bool, runSw (c ∘ SwI.top) (net k) u = u ∘ σ₀.symm)
    (h₁ : ∀ u : (Fin k → Bool) → Bool, runSw (c ∘ SwI.bot) (net k) u = u ∘ σ₁.symm)
    (u : (Fin (k + 1) → Bool) → Bool) (x : Fin (k + 1) → Bool) :
    runSw c (net (k + 1)) u x =
      if xor (x 0) (c (SwI.out (Fin.tail x))) then
        u (pr (σ₁.symm (Fin.tail x)) (!c (SwI.inp (σ₁.symm (Fin.tail x)))))
      else u (pr (σ₀.symm (Fin.tail x)) (c (SwI.inp (σ₀.symm (Fin.tail x))))) := by
  simp only [net, runSw_append]
  rw [runSw_layer c SwI.out]
  beta_reduce
  generalize hu₁ : runSw c (layer SwI.inp) u = u₁
  generalize hu₂ : runSw c ((net k).map fun s => (SwI.top s.1, pr s.2.1 false, pr s.2.2 false))
    u₁ = u₂
  generalize hu₃ : runSw c ((net k).map fun s => (SwI.bot s.1, pr s.2.1 true, pr s.2.2 true))
    u₂ = u₃
  have e1 : ∀ y, u₁ y = u (pr (Fin.tail y) (xor (y 0) (c (SwI.inp (Fin.tail y))))) := by
    intro y; rw [← hu₁, runSw_layer]
  have e2a : ∀ t, u₂ (pr t false) = u₁ (pr (σ₀.symm t) false) := by
    intro t
    have h := congrFun (runSw_map_comp c SwI.top (pr_injective (k := k) false) (net k) u₁) t
    rw [hu₂] at h
    rw [Function.comp_apply] at h
    rw [h, h₀]
    rfl
  have e2b : ∀ t, u₂ (pr t true) = u₁ (pr t true) := by
    intro t
    rw [← hu₂]
    exact runSw_map_of_not_mem c SwI.top (fun v => pr v false) _ u₁ _
      (fun p h => by simp [pr_inj] at h)
  have e3a : ∀ t, u₃ (pr t true) = u₂ (pr (σ₁.symm t) true) := by
    intro t
    have h := congrFun (runSw_map_comp c SwI.bot (pr_injective (k := k) true) (net k) u₂) t
    rw [hu₃] at h
    rw [Function.comp_apply] at h
    rw [h, h₁]
    rfl
  have e3b : ∀ t, u₃ (pr t false) = u₂ (pr t false) := by
    intro t
    rw [← hu₃]
    exact runSw_map_of_not_mem c SwI.bot (fun v => pr v true) _ u₂ _
      (fun p h => by simp [pr_inj] at h)
  cases hd : xor (x 0) (c (SwI.out (Fin.tail x)))
  · simp only [Bool.false_eq_true, if_false]
    rw [e3b, e2a, e1]
    simp
  · simp only [if_true]
    rw [e3a, e2b, e1]
    simp

/-- **Every permutation is realised by the network** for suitable settings: the content at
position `p` moves to `σ p`. -/
theorem exists_setting : ∀ (k : ℕ) (σ : Equiv.Perm (Fin k → Bool)),
    ∃ c : SwI k → Bool, ∀ u : (Fin k → Bool) → Bool, runSw c (net k) u = u ∘ σ.symm
  | 0, σ => by
    refine ⟨fun s => Empty.elim s, fun u => ?_⟩
    have : σ.symm = Equiv.refl _ := Equiv.ext fun x => Subsingleton.elim _ _
    rw [this]
    rfl
  | k + 1, σ => by
    obtain ⟨a, b, σ₀, σ₁, hdec⟩ := decomp ((consE k).trans (σ.trans (consE k).symm))
    obtain ⟨c₀, hc₀⟩ := exists_setting k σ₀
    obtain ⟨c₁, hc₁⟩ := exists_setting k σ₁
    let c : SwI (k + 1) → Bool := Sum.elim a (Sum.elim (Sum.elim c₀ c₁) b)
    have ci : ∀ v, c (SwI.inp v) = a v := fun _ => rfl
    have co : ∀ v, c (SwI.out v) = b v := fun _ => rfl
    refine ⟨c, fun u => ?_⟩
    funext x
    rw [runSw_net_succ c hc₀ hc₁ u x, Function.comp_apply]
    have hx : σ.symm x = consE k (((flipP a).trans ((mergeP σ₀ σ₁).trans (flipP b))).symm
        ((consE k).symm x)) := by
      rw [← hdec]
      simp [Equiv.symm_trans_apply]
    rw [hx]
    simp only [Equiv.symm_trans_apply, flipP_symm_apply, mergeP_symm_apply, consE_symm_apply,
      consE_apply, co, ci]
    cases hd : xor (x 0) (b (Fin.tail x))
    · simp
    · simp

end Bank

end Graded
