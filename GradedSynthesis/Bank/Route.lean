import GradedSynthesis.Bank.RouteGraph
import GradedSynthesis.Bank.HTranspose
import GradedSynthesis.Bank.BenesD

/-!
# Coherent scatter from a precomputed list (Lemma 6.2): the routing circuit

A `Router R h` fixes `2^k ≥ h` intermediate positions and three neighbours of every bank position.
The tested property of a list `ℓ` of `h` destinations (`Router.Asg`, found by bipartite matching)
is a choice of one link per destination with distinct neighbours; Hall's condition for all sets of
at most `h` positions (`RouteGraph.lean`) gives it for every list of distinct positions, and a
random graph has it with probability at least `61/70`. For a list `ℓ` with the tested property
(one value of the coherent selector) the classical preprocessing computes

* the links `lk ℓ` found by the routing checker `check` (bipartite matching, `Matching.solve`);
* the permutation `perm ℓ` of the intermediate positions taking source position `src0 j` to the
  linked neighbour of `ℓ j` (`extPerm`, a product of transpositions), realised by the switch
  settings `swSet ℓ = setD k (perm ℓ)` of the network of `Benes.lean`, computed level by level
  with the colourings found by matching (`BenesD.lean`);
* one enabled link per destination (`enSet ℓ`).

The gadget (wires `RtW`) works one bit plane `b` at a time:

1. copy plane `b` of the source words into the intermediate wires `mid (src0 j)` (CNOTs);
2. the switch network, each switch a controlled swap (`fred`, one Toffoli);
3. for each of the three links of each bank position, XOR the linked intermediate bit into the
   bank bit, controlled by the link's enable (one Toffoli);
4. the network reversed, and the copies erased.

**Main results.** `actsAs_route`: on inputs with clean intermediate wires the gadget acts on basis
states as `routeFn`, which changes only the bank. `routeFn_bank_of_set`: with the settings of `ℓ`
loaded, bank bit `(r, b)` is XORed with `Σ_j [ℓ j = r] src_{j,b}`, i.e.
`|x, a, z⟩ ↦ |x, a, z ⊕ S_xᵀ a⟩`. All gates are classical, so the reversed list is the inverse.
`cost_route`: `q (2 k 2^k + 3R)` Toffoli gates.
-/

open Finset

namespace Graded

open Circ

namespace Bank

set_option linter.unusedSectionVars false

/-! ### Routing data -/

/-- **Routing data** for banks of side `R` and lists of `h` destinations: `2^k ≥ h` intermediate
positions and three neighbours per bank position (a drawn graph; the lists it serves are those
with the tested property `Asg`). -/
structure Router (R h : ℕ) where
  k : ℕ
  nbr : Fin R → Fin 3 → (Fin k → Bool)
  hh : h ≤ 2 ^ k

namespace Router

variable {R h : ℕ} (rt : Router R h)

/-- The intermediate positions, numbered by their binary value. -/
def posE : (Fin rt.k → Bool) ≃ Fin (2 ^ rt.k) := posIdx rt.k

/-- Source `j` is copied to the intermediate position `src0 j`. -/
def src0 (j : Fin h) : Fin rt.k → Bool :=
  rt.posE.symm ⟨j, lt_of_lt_of_le j.2 rt.hh⟩

lemma src0_injective : Function.Injective rt.src0 := by
  intro j j' hj
  have := congrArg rt.posE hj
  simp only [src0, Equiv.apply_symm_apply, Fin.mk.injEq] at this
  exact Fin.ext this

/-- **The tested property of a list** (routing of Lemma 6.2; what bipartite matching finds): one
link per destination of `ℓ`, with pairwise distinct neighbours. -/
def Asg (ℓ : Fin h → Fin R) : Prop :=
  ∃ lk : Fin h → Fin 3, Function.Injective fun j => rt.nbr (ℓ j) (lk j)

noncomputable instance (ℓ : Fin h → Fin R) : Decidable (rt.Asg ℓ) := Classical.dec _

/-- **The routing checker of one destination list**: the links found by bipartite matching. -/
def check (ℓ : Fin h → Fin R) : Option (Fin h → Fin 3) :=
  Matching.solve fun j l => rt.nbr (ℓ j) l

/-- **The checker succeeds iff the list has the tested property.** -/
theorem check_isSome_iff (ℓ : Fin h → Fin R) : (rt.check ℓ).isSome ↔ rt.Asg ℓ :=
  Matching.solve_isSome_iff

/-- **The links returned by the checker have pairwise distinct neighbours.** -/
theorem check_spec {ℓ : Fin h → Fin R} {lk : Fin h → Fin 3} (hc : rt.check ℓ = some lk) :
    Function.Injective fun j => rt.nbr (ℓ j) (lk j) :=
  Matching.solve_spec hc

/-- Hall's condition up to `h` gives the tested property for every list of distinct positions. -/
lemma asg_of_hall (hn : HallTo h rt.nbr) (ℓ : Fin h → Fin R) (hℓ : Function.Injective ℓ) :
    rt.Asg ℓ :=
  exists_sdr hn ℓ hℓ

lemma exists_asg (ℓ : Fin h → Fin R) (hA : rt.Asg ℓ) :
    ∃ (σ : Equiv.Perm (Fin rt.k → Bool)) (lk : Fin h → Fin 3),
      ∀ j, rt.nbr (ℓ j) (lk j) = σ (rt.src0 j) := by
  obtain ⟨lk, hlk⟩ := hA
  obtain ⟨σ, hσ⟩ := exists_perm_extend rt.src0 (fun j => rt.nbr (ℓ j) (lk j))
    rt.src0_injective hlk
  exact ⟨σ, lk, fun j => (hσ j).symm⟩

/-- **The links of the list `ℓ`: those found by the routing checker.** -/
def lk (ℓ : Fin h → Fin R) (hA : rt.Asg ℓ) : Fin h → Fin 3 :=
  (rt.check ℓ).get ((rt.check_isSome_iff ℓ).2 hA)

lemma check_eq_lk (ℓ : Fin h → Fin R) (hA : rt.Asg ℓ) : rt.check ℓ = some (rt.lk ℓ hA) :=
  (Option.some_get _).symm

lemma lk_injective (ℓ : Fin h → Fin R) (hA : rt.Asg ℓ) :
    Function.Injective fun j => rt.nbr (ℓ j) (rt.lk ℓ hA j) :=
  rt.check_spec (rt.check_eq_lk ℓ hA)

/-- **The permutation of the list `ℓ`**: the explicit extension of `src0 j ↦` the linked
neighbour of `ℓ j`. -/
def perm (ℓ : Fin h → Fin R) (hA : rt.Asg ℓ) : Equiv.Perm (Fin rt.k → Bool) :=
  extPerm rt.src0 fun j => rt.nbr (ℓ j) (rt.lk ℓ hA j)

lemma lk_spec (ℓ : Fin h → Fin R) (hA : rt.Asg ℓ) (j : Fin h) :
    rt.nbr (ℓ j) (rt.lk ℓ hA j) = rt.perm ℓ hA (rt.src0 j) :=
  (extPerm_spec _ _ rt.src0_injective (rt.lk_injective ℓ hA) j).symm

/-- **The switch settings of the list `ℓ`**, computed by `setD` (all off for a list without the
tested property). -/
noncomputable def swSet (ℓ : Fin h → Fin R) : SwI rt.k → Bool :=
  if hA : rt.Asg ℓ then setD rt.k (rt.perm ℓ hA) else fun _ => false

lemma swSet_spec (ℓ : Fin h → Fin R) (hA : rt.Asg ℓ) (u : (Fin rt.k → Bool) → Bool) :
    runSw (rt.swSet ℓ) (net rt.k) u = u ∘ (rt.perm ℓ hA).symm := by
  rw [swSet, dif_pos hA]
  exact setD_spec rt.k (rt.perm ℓ hA) u

/-- The link enables of the list `ℓ`: exactly the chosen link of each destination. -/
noncomputable def enSet (ℓ : Fin h → Fin R) (r : Fin R) (l : Fin 3) : Bool :=
  if hA : rt.Asg ℓ then decide (∃ j, ℓ j = r ∧ rt.lk ℓ hA j = l) else false

end Router

/-! ### Wires and gates -/

/-- Wires of the routing gadget: bank bits, source bits, intermediate bits, switch settings and
link enables. -/
inductive RtW (R h q k : ℕ)
  | bank : Fin R → Fin q → RtW R h q k
  | src : Fin h → Fin q → RtW R h q k
  | mid : (Fin k → Bool) → RtW R h q k
  | sw : SwI k → RtW R h q k
  | en : Fin R → Fin 3 → RtW R h q k
  deriving DecidableEq, Fintype

/-- A controlled swap of `x, y` with control `c` (one Toffoli). -/
def fred {ι : Type*} (c x y : ι) : List (Gate ι) := [Gate.cnot y x, Gate.toffoli c x y, Gate.cnot y x]

namespace Router

variable {R h q : ℕ} (rt : Router R h)

/-- The switch network on the intermediate wires. -/
noncomputable def netG : List (Gate (RtW R h q rt.k)) :=
  (net rt.k).flatMap fun s => fred (RtW.sw s.1) (RtW.mid s.2.1) (RtW.mid s.2.2)

/-- Copy plane `b` of the sources into the intermediate wires. -/
noncomputable def cpG (b : Fin q) : List (Gate (RtW R h q rt.k)) :=
  (List.finRange h).map fun j => Gate.cnot (RtW.src j b) (RtW.mid (rt.src0 j))

/-- The link Toffolis of plane `b`: `(enable, linked intermediate bit, bank bit)`. -/
def lkT (b : Fin q) : List (RtW R h q rt.k × RtW R h q rt.k × RtW R h q rt.k) :=
  (List.finRange R).flatMap fun r =>
    ([0, 1, 2] : List (Fin 3)).map fun l => (RtW.en r l, RtW.mid (rt.nbr r l), RtW.bank r b)

/-- One bit plane: copy, network, links, network reversed, uncopy. -/
noncomputable def planeG (b : Fin q) : List (Gate (RtW R h q rt.k)) :=
  rt.cpG b ++ rt.netG ++ (rt.lkT b).map tofOf ++ rt.netG.reverse ++ rt.cpG b

/-- **The routing scatter.** -/
noncomputable def route : List (Gate (RtW R h q rt.k)) := (List.finRange q).flatMap rt.planeG

/-! ### Semantics -/

/-- Clean intermediate wires. -/
def Clean (z : Bits (RtW R h q rt.k)) : Prop := ∀ p, z (RtW.mid p) = false

/-- The intermediate contents after copying plane `b`. -/
noncomputable def cpv (z : Bits (RtW R h q rt.k)) (b : Fin q) : (Fin rt.k → Bool) → Bool :=
  Function.extend rt.src0 (fun j => z (RtW.src j b)) (fun _ => false)

/-- The intermediate contents after the network. -/
noncomputable def midAfter (z : Bits (RtW R h q rt.k)) (b : Fin q) : (Fin rt.k → Bool) → Bool :=
  runSw (fun s => z (RtW.sw s)) (net rt.k) (rt.cpv z b)

/-- The bit XORed into bank bit `(r, b)` through the three links. -/
noncomputable def linkVal (z : Bits (RtW R h q rt.k)) (r : Fin R) (b : Fin q) : Bool :=
  xor (z (RtW.en r 0) && rt.midAfter z b (rt.nbr r 0))
    (xor (z (RtW.en r 1) && rt.midAfter z b (rt.nbr r 1))
      (z (RtW.en r 2) && rt.midAfter z b (rt.nbr r 2)))

/-- The basis map of the gadget: only the bank changes. -/
noncomputable def routeFn (z : Bits (RtW R h q rt.k)) : Bits (RtW R h q rt.k)
  | RtW.bank r b => xor (z (RtW.bank r b)) (rt.linkVal z r b)
  | w => z w

/-- The basis map of one plane. -/
noncomputable def planeFn (b : Fin q) (z : Bits (RtW R h q rt.k)) : Bits (RtW R h q rt.k)
  | RtW.bank r b' => if b' = b then xor (z (RtW.bank r b)) (rt.linkVal z r b) else z (RtW.bank r b')
  | w => z w

end Router

/-! ### Gate-level lemmas -/

section GateLemmas

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

lemma fred_classical (c x y : ι) : ∀ g ∈ fred c x y, Circ.Classical g := by
  intro g hg
  simp only [fred, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl <;> trivial

/-- A controlled swap with three distinct wires. -/
lemma listFn_fred (c x y : ι) (hcx : c ≠ x) (hcy : c ≠ y) (hxy : x ≠ y) (z : Bits ι) :
    listFn (fred c x y) z = if z c then z ∘ Equiv.swap x y else z := by
  have hyx : y ≠ x := Ne.symm hxy
  have hor : ¬(c = y ∨ x = y) := by simp [hcy, hxy]
  funext w
  simp only [fred, listFn_cons, listFn_nil, Function.comp_apply, id, Gate.fn, cnotFun, tofFun,
    if_neg hyx, if_neg hor]
  by_cases hw1 : w = x
  · subst hw1
    simp only [Function.update_self, Function.update_of_ne hxy, Function.update_of_ne hyx,
      Function.update_of_ne hcx]
    split_ifs with hz
    · simp only [Function.comp_apply, Equiv.swap_apply_left, hz]
      cases z w <;> cases z y <;> rfl
    · have hz' : z c = false := by simpa using hz
      simp only [hz']
      cases z w <;> cases z y <;> rfl
  · by_cases hw2 : w = y
    · subst hw2
      simp only [Function.update_self, Function.update_of_ne hw1, Function.update_of_ne hxy,
        Function.update_of_ne hcx]
      split_ifs with hz
      · simp only [Function.comp_apply, Equiv.swap_apply_right, hz]
        cases z x <;> cases z w <;> rfl
      · have hz' : z c = false := by simpa using hz
        simp only [hz']
        cases z x <;> cases z w <;> rfl
    · simp only [Function.update_of_ne hw1, Function.update_of_ne hw2]
      split_ifs
      · simp only [Function.comp_apply, Equiv.swap_apply_of_ne_of_ne hw1 hw2]
      · rfl

/-- XOR of the controls into the targets of a CNOT layer. -/
def cnotVal (gs : List (ι × ι)) (z : Bits ι) (v : ι) : Bool :=
  gs.foldr (fun g acc => if g.2 = v then xor (z g.1) acc else acc) false

lemma cnotVal_congr (gs : List (ι × ι)) (z z' : Bits ι) (v : ι)
    (h : ∀ g ∈ gs, z g.1 = z' g.1) : cnotVal gs z v = cnotVal gs z' v := by
  induction gs with
  | nil => rfl
  | cons g gs ih =>
    simp only [cnotVal, List.foldr_cons] at ih ⊢
    rw [ih (fun g' hg' => h g' (List.mem_cons_of_mem _ hg')), h g List.mem_cons_self]

/-- A CNOT layer whose controls are never targets. -/
lemma listFn_cnotLayer (gs : List (ι × ι)) (hctrl : ∀ g ∈ gs, ∀ g' ∈ gs, g.1 ≠ g'.2)
    (z : Bits ι) (v : ι) :
    listFn (gs.map fun g => Gate.cnot g.1 g.2) z v = xor (z v) (cnotVal gs z v) := by
  induction gs generalizing z with
  | nil => simp [cnotVal]
  | cons g gs ih =>
    simp only [List.map_cons, listFn_cons, Function.comp_apply]
    have hg := hctrl g List.mem_cons_self g List.mem_cons_self
    rw [ih (fun a ha b hb => hctrl a (List.mem_cons_of_mem _ ha) b (List.mem_cons_of_mem _ hb))]
    have hfn : (Gate.cnot g.1 g.2).fn z = Function.update z g.2 (xor (z g.2) (z g.1)) := by
      simp [Gate.fn, cnotFun, hg]
    rw [hfn]
    have hrest : cnotVal gs (Function.update z g.2 (xor (z g.2) (z g.1))) v = cnotVal gs z v := by
      apply cnotVal_congr
      intro g' hg'
      exact Function.update_of_ne (hctrl g' (List.mem_cons_of_mem _ hg') g List.mem_cons_self) _ _
    rw [hrest]
    simp only [cnotVal, List.foldr_cons]
    by_cases hv : g.2 = v
    · subst hv
      simp only [Function.update_self, if_true]
      simp [Bool.xor_assoc]
    · rw [Function.update_of_ne (Ne.symm hv), if_neg hv]

lemma cnotVal_map_of_not_mem {γ : Type*} (L : List γ) (c t : γ → ι) (z : Bits ι) (v : ι)
    (hv : ∀ j ∈ L, t j ≠ v) : cnotVal (L.map fun j => (c j, t j)) z v = false := by
  induction L with
  | nil => rfl
  | cons j L ih =>
    simp only [List.map_cons, cnotVal, List.foldr_cons] at ih ⊢
    rw [if_neg (hv j List.mem_cons_self), ih (fun j' hj' => hv j' (List.mem_cons_of_mem _ hj'))]

lemma cnotVal_map_inj {γ : Type*} [DecidableEq γ] (L : List γ) (hL : L.Nodup) (c t : γ → ι)
    (ht : Function.Injective t) (z : Bits ι) (j₀ : γ) (hj₀ : j₀ ∈ L) :
    cnotVal (L.map fun j => (c j, t j)) z (t j₀) = z (c j₀) := by
  induction L with
  | nil => simp at hj₀
  | cons j L ih =>
    rw [List.nodup_cons] at hL
    simp only [List.map_cons, cnotVal, List.foldr_cons] at ih ⊢
    by_cases hj : j = j₀
    · subst hj
      rw [if_pos rfl]
      have : List.foldr (fun g acc => if g.2 = t j then xor (z g.1) acc else acc) false
          (L.map fun j => (c j, t j)) = false :=
        cnotVal_map_of_not_mem L c t z (t j) (fun j' hj' h => hL.1 (ht h ▸ hj'))
      rw [this, Bool.xor_false]
    · rw [if_neg (fun h => hj (ht h)), ih hL.2 (by simpa [Ne.symm hj] using hj₀)]

/-! XOR layers of Toffoli triples. -/

lemma xorVal_append (gs hs : List (ι × ι × ι)) (z : Bits ι) (v : ι) :
    xorVal (gs ++ hs) z v = xor (xorVal gs z v) (xorVal hs z v) := by
  induction gs with
  | nil => simp [xorVal]
  | cons g gs ih =>
    simp only [List.cons_append, xorVal, List.foldr_cons] at ih ⊢
    split_ifs
    · rw [ih, Bool.xor_assoc]
    · exact ih

lemma xorVal_of_not_mem (gs : List (ι × ι × ι)) (z : Bits ι) (v : ι)
    (hv : ∀ g ∈ gs, g.2.2 ≠ v) : xorVal gs z v = false := by
  induction gs with
  | nil => rfl
  | cons g gs ih =>
    simp only [xorVal, List.foldr_cons] at ih ⊢
    rw [if_neg (hv g List.mem_cons_self), ih (fun g' hg' => hv g' (List.mem_cons_of_mem _ hg'))]

lemma xorVal_flatMap {γ : Type*} [DecidableEq γ] (L : List γ) (hL : L.Nodup)
    (G : γ → List (ι × ι × ι)) (z : Bits ι) (v : ι) (r₀ : γ) (hr₀ : r₀ ∈ L)
    (hG : ∀ r ∈ L, r ≠ r₀ → ∀ g ∈ G r, g.2.2 ≠ v) :
    xorVal (L.flatMap G) z v = xorVal (G r₀) z v := by
  induction L with
  | nil => simp at hr₀
  | cons r L ih =>
    rw [List.nodup_cons] at hL
    rw [List.flatMap_cons, xorVal_append]
    by_cases hr : r = r₀
    · subst hr
      have : xorVal (L.flatMap G) z v = false := by
        apply xorVal_of_not_mem
        intro g hg
        rw [List.mem_flatMap] at hg
        obtain ⟨r', hr', hg'⟩ := hg
        exact hG r' (List.mem_cons_of_mem _ hr') (fun h => hL.1 (h ▸ hr')) g hg'
      rw [this, Bool.xor_false]
    · rw [xorVal_of_not_mem (G r) z v (hG r List.mem_cons_self hr), Bool.false_xor]
      exact ih hL.2 (by simpa [Ne.symm hr] using hr₀)
        (fun r' hr' hne => hG r' (List.mem_cons_of_mem _ hr') hne)

end GateLemmas

namespace Router

variable {R h q : ℕ} (rt : Router R h)

/-! ### The network on the intermediate wires -/

/-- Switch lists act on the intermediate wires as `runSw`. -/
lemma listFn_switches (L : List (SwI rt.k × (Fin rt.k → Bool) × (Fin rt.k → Bool)))
    (hL : ∀ s ∈ L, s.2.1 ≠ s.2.2) (z : Bits (RtW R h q rt.k)) :
    listFn (L.flatMap fun s => fred (RtW.sw s.1) (RtW.mid s.2.1) (RtW.mid s.2.2)) z =
      Function.extend RtW.mid (runSw (fun s => z (RtW.sw s)) L (fun p => z (RtW.mid p))) z := by
  have hinj : Function.Injective (RtW.mid : (Fin rt.k → Bool) → RtW R h q rt.k) := by
    intro p p' h; cases h; rfl
  induction L generalizing z with
  | nil =>
    funext w
    simp only [List.flatMap_nil, listFn_nil, id, runSw_nil]
    by_cases hw : ∃ p, RtW.mid p = w
    · obtain ⟨p, rfl⟩ := hw
      rw [hinj.extend_apply]
    · rw [Function.extend_apply' _ _ _ hw]
  | cons s L ih =>
    rw [List.flatMap_cons, listFn_append, Function.comp_apply,
      listFn_fred _ _ _ (by simp) (by simp) (by simpa using hL s List.mem_cons_self)]
    rw [ih (fun s' hs' => hL s' (List.mem_cons_of_mem _ hs'))]
    rw [runSw_cons]
    funext w
    split_ifs with hc
    · -- the contents after the swap
      have hsw : (fun s' => (z ∘ Equiv.swap (RtW.mid s.2.1) (RtW.mid s.2.2)) (RtW.sw s')) =
          fun s' => z (RtW.sw s') := by
        funext s'
        simp only [Function.comp_apply]
        rw [Equiv.swap_apply_of_ne_of_ne (by simp) (by simp)]
      have hmid : (fun p => (z ∘ Equiv.swap (RtW.mid s.2.1) (RtW.mid s.2.2)) (RtW.mid p)) =
          (fun p => z (RtW.mid p)) ∘ Equiv.swap s.2.1 s.2.2 := by
        funext p
        simp only [Function.comp_apply]
        rw [hinj.swap_apply]
      simp only [hc, if_true] at *
      rw [hsw, hmid]
      by_cases hw : ∃ p, RtW.mid p = w
      · obtain ⟨p, rfl⟩ := hw
        rw [hinj.extend_apply, hinj.extend_apply]
      · rw [Function.extend_apply' _ _ _ hw, Function.extend_apply' _ _ _ hw]
        simp only [Function.comp_apply]
        rw [Equiv.swap_apply_of_ne_of_ne (fun h => hw ⟨_, h.symm⟩) (fun h => hw ⟨_, h.symm⟩)]
    · simp only [hc] at *

lemma listFn_netG (z : Bits (RtW R h q rt.k)) :
    listFn rt.netG z =
      Function.extend RtW.mid (runSw (fun s => z (RtW.sw s)) (net rt.k) (fun p => z (RtW.mid p))) z :=
  rt.listFn_switches (net rt.k) (net_ne rt.k) z

lemma netG_classical : ∀ g ∈ (rt.netG : List (Gate (RtW R h q rt.k))), Circ.Classical g := by
  intro g hg
  simp only [netG, List.mem_flatMap] at hg
  obtain ⟨s, _, hg⟩ := hg
  exact fred_classical _ _ _ g hg

lemma netG_apply_of_not_mid (z : Bits (RtW R h q rt.k)) (w : RtW R h q rt.k)
    (hw : ∀ p, RtW.mid p ≠ w) : listFn rt.netG z w = z w := by
  rw [listFn_netG, Function.extend_apply' _ _ _ (fun ⟨p, hp⟩ => hw p hp)]

lemma netG_apply_mid (z : Bits (RtW R h q rt.k)) (p : Fin rt.k → Bool) :
    listFn rt.netG z (RtW.mid p) =
      runSw (fun s => z (RtW.sw s)) (net rt.k) (fun p => z (RtW.mid p)) p := by
  rw [listFn_netG]
  exact Function.Injective.extend_apply (fun p p' h => by cases h; rfl) _ _ _

/-! ### Copies and links -/

lemma cpG_apply_mid (b : Fin q) (z : Bits (RtW R h q rt.k)) (p : Fin rt.k → Bool) :
    listFn (rt.cpG b) z (RtW.mid p) = xor (z (RtW.mid p)) (rt.cpv z b p) := by
  have hcnot : rt.cpG b = ((List.finRange h).map fun j =>
      ((RtW.src j b : RtW R h q rt.k), (RtW.mid (rt.src0 j) : RtW R h q rt.k))).map
        fun g => Gate.cnot g.1 g.2 := by
    rw [cpG, List.map_map]; rfl
  rw [hcnot, listFn_cnotLayer _ (by simp)]
  congr 1
  by_cases hp : ∃ j, rt.src0 j = p
  · obtain ⟨j, rfl⟩ := hp
    rw [cpv, rt.src0_injective.extend_apply,
      cnotVal_map_inj (t := fun j => (RtW.mid (rt.src0 j) : RtW R h q rt.k)) _
        (List.nodup_finRange h) _ (fun j j' h => rt.src0_injective (RtW.mid.inj h)) z j
        (List.mem_finRange j)]
  · rw [cpv, Function.extend_apply' _ _ _ hp]
    exact cnotVal_map_of_not_mem _ _ _ z _ (fun j _ h => hp ⟨j, RtW.mid.inj h⟩)

lemma cpG_apply_of_not_mid (b : Fin q) (z : Bits (RtW R h q rt.k)) (w : RtW R h q rt.k)
    (hw : ∀ p, RtW.mid p ≠ w) : listFn (rt.cpG b) z w = z w := by
  have hcnot : rt.cpG b = ((List.finRange h).map fun j =>
      ((RtW.src j b : RtW R h q rt.k), (RtW.mid (rt.src0 j) : RtW R h q rt.k))).map
        fun g => Gate.cnot g.1 g.2 := by
    rw [cpG, List.map_map]; rfl
  rw [hcnot, listFn_cnotLayer _ (by simp),
    cnotVal_map_of_not_mem _ _ _ z _ (fun j _ => hw _), Bool.xor_false]

lemma cpG_classical (b : Fin q) : ∀ g ∈ (rt.cpG b : List (Gate (RtW R h q rt.k))),
    Circ.Classical g := by
  intro g hg
  simp only [cpG, List.mem_map] at hg
  obtain ⟨j, _, rfl⟩ := hg
  trivial

lemma lkT_ctrl (b : Fin q) : ∀ g ∈ rt.lkT (q := q) b, ∀ g' ∈ rt.lkT (q := q) b,
    g.1 ≠ g'.2.2 ∧ g.2.1 ≠ g'.2.2 := by
  intro g hg g' hg'
  simp only [lkT, List.mem_flatMap, List.mem_map, List.mem_cons, List.not_mem_nil,
    or_false] at hg hg'
  obtain ⟨r, _, l, _, rfl⟩ := hg
  obtain ⟨r', _, l', _, rfl⟩ := hg'
  simp

lemma lkT_apply_bank (b : Fin q) (z : Bits (RtW R h q rt.k)) (r : Fin R) :
    listFn ((rt.lkT b).map tofOf) z (RtW.bank r b) =
      xor (z (RtW.bank r b))
        (xor (z (RtW.en r 0) && z (RtW.mid (rt.nbr r 0)))
          (xor (z (RtW.en r 1) && z (RtW.mid (rt.nbr r 1)))
            (z (RtW.en r 2) && z (RtW.mid (rt.nbr r 2))))) := by
  rw [listFn_xorLayer _ (rt.lkT_ctrl b)]
  congr 1
  rw [lkT, xorVal_flatMap _ (List.nodup_finRange R) _ z _ r (List.mem_finRange r)]
  · simp [xorVal]
  · intro r' _ hne g hg
    simp only [List.mem_map, List.mem_cons, List.not_mem_nil, or_false] at hg
    obtain ⟨l, _, rfl⟩ := hg
    simp [hne]

lemma lkT_apply_of_ne (b : Fin q) (z : Bits (RtW R h q rt.k)) (w : RtW R h q rt.k)
    (hw : ∀ r, RtW.bank r b ≠ w) : listFn ((rt.lkT b).map tofOf) z w = z w := by
  rw [listFn_xorLayer _ (rt.lkT_ctrl b), xorVal_of_not_mem, Bool.xor_false]
  intro g hg
  simp only [lkT, List.mem_flatMap, List.mem_map, List.mem_cons, List.not_mem_nil,
    or_false] at hg
  obtain ⟨r, _, l, _, rfl⟩ := hg
  exact hw r

lemma lkT_classical (b : Fin q) : ∀ g ∈ ((rt.lkT b).map tofOf : List (Gate (RtW R h q rt.k))),
    Circ.Classical g := xorLayer_classical _

/-! ### One plane -/

lemma cpv_congr (z z' : Bits (RtW R h q rt.k)) (b : Fin q) (h : ∀ j, z (RtW.src j b) = z' (RtW.src j b)) :
    rt.cpv z b = rt.cpv z' b := by
  unfold cpv
  congr 1
  funext j
  exact h j

lemma linkVal_congr (z z' : Bits (RtW R h q rt.k)) (b : Fin q)
    (hs : ∀ j, z (RtW.src j b) = z' (RtW.src j b)) (hw : ∀ s, z (RtW.sw s) = z' (RtW.sw s))
    (he : ∀ r l, z (RtW.en r l) = z' (RtW.en r l)) (r : Fin R) :
    rt.linkVal z r b = rt.linkVal z' r b := by
  have hm : rt.midAfter z b = rt.midAfter z' b := by
    unfold midAfter
    rw [rt.cpv_congr z z' b hs]
    congr 1
    funext s
    exact hw s
  simp only [linkVal, hm, he]

/-- **One plane** of the gadget on clean intermediate wires. -/
theorem listFn_planeG (b : Fin q) (z : Bits (RtW R h q rt.k)) (hz : rt.Clean z) :
    listFn (rt.planeG b) z = rt.planeFn b z := by
  have hmidinj : Function.Injective (RtW.mid : (Fin rt.k → Bool) → RtW R h q rt.k) := by
    intro p p' h; cases h; rfl
  -- after the copies
  obtain ⟨z₁, hz₁⟩ : ∃ z₁, z₁ = listFn (rt.cpG b) z := ⟨_, rfl⟩
  have e1m : ∀ p, z₁ (RtW.mid p) = rt.cpv z b p := by
    intro p; rw [hz₁, cpG_apply_mid, hz p, Bool.false_xor]
  have e1o : ∀ w, (∀ p, RtW.mid p ≠ w) → z₁ w = z w := by
    intro w hw; rw [hz₁, cpG_apply_of_not_mid _ _ _ _ hw]
  -- after the network
  obtain ⟨z₂, hz₂⟩ : ∃ z₂, z₂ = listFn rt.netG z₁ := ⟨_, rfl⟩
  have hsw₁ : (fun s => z₁ (RtW.sw s)) = fun s => z (RtW.sw s) := by
    funext s; exact e1o _ (fun p => by simp)
  have e2m : ∀ p, z₂ (RtW.mid p) = rt.midAfter z b p := by
    intro p
    rw [hz₂, netG_apply_mid, hsw₁, midAfter]
    congr 1
    funext p'
    exact e1m p'
  have e2o : ∀ w, (∀ p, RtW.mid p ≠ w) → z₂ w = z₁ w := by
    intro w hw; rw [hz₂, netG_apply_of_not_mid _ _ _ hw]
  -- after the links
  obtain ⟨z₃, hz₃⟩ : ∃ z₃, z₃ = listFn ((rt.lkT b).map tofOf) z₂ := ⟨_, rfl⟩
  have e3b : ∀ r, z₃ (RtW.bank r b) = xor (z (RtW.bank r b)) (rt.linkVal z r b) := by
    intro r
    rw [hz₃, lkT_apply_bank, e2m, e2m, e2m, e2o _ (fun p => by simp),
      e2o _ (fun p => by simp), e2o _ (fun p => by simp), e2o _ (fun p => by simp),
      e1o _ (fun p => by simp), e1o _ (fun p => by simp), e1o _ (fun p => by simp),
      e1o _ (fun p => by simp)]
    rfl
  have e3o : ∀ w, (∀ r, RtW.bank r b ≠ w) → z₃ w = z₂ w := by
    intro w hw; rw [hz₃, lkT_apply_of_ne _ _ _ _ hw]
  -- the state before the reversed network
  let y : Bits (RtW R h q rt.k) := fun w => if ∃ r, RtW.bank r b = w then z₃ w else z₁ w
  have hy : listFn rt.netG y = z₃ := by
    have hswy : (fun s => y (RtW.sw s)) = fun s => z (RtW.sw s) := by
      funext s
      simp only [y]
      rw [if_neg (by simp), e1o _ (fun p => by simp)]
    have hmy : (fun p => y (RtW.mid p)) = rt.cpv z b := by
      funext p
      simp only [y]
      rw [if_neg (by simp), e1m]
    rw [listFn_netG, hswy, hmy]
    funext w
    by_cases hw : ∃ p, RtW.mid p = w
    · obtain ⟨p, rfl⟩ := hw
      rw [hmidinj.extend_apply, e3o _ (fun r => by simp), e2m]
      rfl
    · rw [Function.extend_apply' _ _ _ hw]
      simp only [y]
      split_ifs with hb
      · rfl
      · push Not at hw hb
        rw [e3o _ hb, e2o _ hw]
  obtain ⟨z₄, hz₄⟩ : ∃ z₄, z₄ = listFn rt.netG.reverse z₃ := ⟨_, rfl⟩
  have e4 : z₄ = y := by rw [hz₄, ← hy, listFn_reverse_apply]
  -- final copies
  have hfin : listFn (rt.cpG b) y = rt.planeFn b z := by
    funext w
    cases w with
    | mid p =>
      rw [cpG_apply_mid]
      simp only [y]
      rw [if_neg (by simp), e1m]
      have : rt.cpv y b = rt.cpv z b := by
        apply rt.cpv_congr
        intro j
        simp only [y]
        rw [if_neg (by simp), e1o _ (fun p => by simp)]
      rw [this, Bool.xor_self]
      simp only [planeFn]
      exact (hz p).symm
    | bank r b' =>
      rw [cpG_apply_of_not_mid _ _ _ _ (fun p => by simp)]
      simp only [y, planeFn]
      by_cases hb : b' = b
      · subst hb
        rw [if_pos ⟨r, rfl⟩, if_pos rfl, e3b]
      · rw [if_neg (by simp [Ne.symm hb]), if_neg hb, e1o _ (fun p => by simp)]
    | src j b' =>
      rw [cpG_apply_of_not_mid _ _ _ _ (fun p => by simp)]
      simp only [y, planeFn]
      rw [if_neg (by simp), e1o _ (fun p => by simp)]
    | sw s =>
      rw [cpG_apply_of_not_mid _ _ _ _ (fun p => by simp)]
      simp only [y, planeFn]
      rw [if_neg (by simp), e1o _ (fun p => by simp)]
    | en r l =>
      rw [cpG_apply_of_not_mid _ _ _ _ (fun p => by simp)]
      simp only [y, planeFn]
      rw [if_neg (by simp), e1o _ (fun p => by simp)]
  rw [planeG, listFn_append, listFn_append, listFn_append, listFn_append]
  simp only [Function.comp_apply]
  rw [← hz₁, ← hz₂, ← hz₃, ← hz₄, e4, hfin]

lemma planeFn_clean (b : Fin q) (z : Bits (RtW R h q rt.k)) (hz : rt.Clean z) :
    rt.Clean (rt.planeFn b z) := fun p => hz p

lemma planeG_classical (b : Fin q) : ∀ g ∈ (rt.planeG b : List (Gate (RtW R h q rt.k))),
    Circ.Classical g := by
  intro g hg
  simp only [planeG, List.mem_append, List.mem_reverse] at hg
  rcases hg with (((hg | hg) | hg) | hg) | hg
  · exact rt.cpG_classical b g hg
  · exact rt.netG_classical g hg
  · exact rt.lkT_classical b g hg
  · exact rt.netG_classical g hg
  · exact rt.cpG_classical b g hg

/-! ### All planes -/

/-- The basis map of the planes in `l`. -/
noncomputable def routeOn (l : List (Fin q)) (z : Bits (RtW R h q rt.k)) : Bits (RtW R h q rt.k)
  | RtW.bank r b => if b ∈ l then xor (z (RtW.bank r b)) (rt.linkVal z r b) else z (RtW.bank r b)
  | w => z w

lemma listFn_planes : ∀ (l : List (Fin q)), l.Nodup → ∀ z : Bits (RtW R h q rt.k), rt.Clean z →
    listFn (l.flatMap rt.planeG) z = rt.routeOn l z
  | [], _, z, _ => by
    funext w
    cases w <;> simp [routeOn]
  | b :: l, hnd, z, hz => by
    rw [List.nodup_cons] at hnd
    rw [List.flatMap_cons, listFn_append, Function.comp_apply, rt.listFn_planeG b z hz,
      listFn_planes l hnd.2 _ (rt.planeFn_clean b z hz)]
    funext w
    cases w with
    | bank r b' =>
      simp only [routeOn, planeFn, List.mem_cons]
      have hlv : rt.linkVal (rt.planeFn b z) r b' = rt.linkVal z r b' :=
        rt.linkVal_congr _ _ b' (fun _ => rfl) (fun _ => rfl) (fun _ _ => rfl) r
      by_cases hb : b' = b
      · subst hb
        rw [if_neg hnd.1, if_pos rfl, if_pos (Or.inl rfl)]
      · rw [if_neg hb, hlv]
        by_cases hl : b' ∈ l
        · rw [if_pos hl, if_pos (Or.inr hl)]
        · rw [if_neg hl, if_neg (by simp [hb, hl])]
    | src j b' => rfl
    | mid p => rfl
    | sw s => rfl
    | en r l' => rfl

/-- **The routing of Lemma 6.2, the basis map.** On inputs with clean intermediate wires the routing
gadget acts as `routeFn`. -/
theorem actsAs_route : ActsAs (rt.route (q := q)) rt.Clean rt.routeFn := by
  apply ActsAs.of_classical
  · intro g hg
    simp only [route, List.mem_flatMap] at hg
    obtain ⟨b, _, hg⟩ := hg
    exact rt.planeG_classical b g hg
  · intro z hz
    rw [route, rt.listFn_planes _ (List.nodup_finRange q) z hz]
    funext w
    cases w <;> simp [routeOn, routeFn]

lemma route_classical : ∀ g ∈ (rt.route : List (Gate (RtW R h q rt.k))), Circ.Classical g := by
  intro g hg
  simp only [route, List.mem_flatMap] at hg
  obtain ⟨b, _, hg⟩ := hg
  exact rt.planeG_classical b g hg

/-! ### The scatter with the settings of a list -/

/-- **The routing of Lemma 6.2 (coherent scatter).** With the settings of the list `ℓ` loaded and
clean intermediate wires, bank bit `(r, b)` is XORed with `Σ_j [ℓ j = r] src_{j,b}`. -/
theorem routeFn_bank_of_set (z : Bits (RtW R h q rt.k)) (ℓ : Fin h → Fin R)
    (hℓ : Function.Injective ℓ) (hA : rt.Asg ℓ) (hsw : ∀ s, z (RtW.sw s) = rt.swSet ℓ s)
    (hen : ∀ r l, z (RtW.en r l) = rt.enSet ℓ r l) (r : Fin R) (b : Fin q) :
    bv (rt.routeFn z (RtW.bank r b)) =
      bv (z (RtW.bank r b)) + ∑ j, if ℓ j = r then bv (z (RtW.src j b)) else 0 := by
  simp only [routeFn]
  rw [bv_xor]
  congr 1
  have hmid : ∀ p, rt.midAfter z b p = rt.cpv z b ((rt.perm ℓ hA).symm p) := by
    intro p
    unfold midAfter
    have hc : (fun s => z (RtW.sw s)) = rt.swSet ℓ := funext hsw
    rw [hc, rt.swSet_spec ℓ hA]
    rfl
  have hen' : ∀ l, z (RtW.en r l) = decide (∃ j, ℓ j = r ∧ rt.lk ℓ hA j = l) := by
    intro l; rw [hen, enSet, dif_pos hA]
  by_cases hr : ∃ j, ℓ j = r
  · obtain ⟨j, rfl⟩ := hr
    have hsum : (∑ j', if ℓ j' = ℓ j then bv (z (RtW.src j' b)) else 0) = bv (z (RtW.src j b)) := by
      rw [Finset.sum_eq_single j]
      · rw [if_pos rfl]
      · intro j' _ hj'
        rw [if_neg (fun h => hj' (hℓ h))]
      · simp
    rw [hsum]
    have hdec : ∀ l, decide (∃ j', ℓ j' = ℓ j ∧ rt.lk ℓ hA j' = l) = decide (rt.lk ℓ hA j = l) := by
      intro l
      congr 1
      apply propext
      constructor
      · rintro ⟨j', hj', hl⟩; rw [← hℓ hj']; exact hl
      · intro hl; exact ⟨j, rfl, hl⟩
    have hval : rt.midAfter z b (rt.nbr (ℓ j) (rt.lk ℓ hA j)) = z (RtW.src j b) := by
      rw [hmid, rt.lk_spec, Equiv.symm_apply_apply, cpv, rt.src0_injective.extend_apply]
    simp only [linkVal, hen', hdec]
    rcases (show rt.lk ℓ hA j = 0 ∨ rt.lk ℓ hA j = 1 ∨ rt.lk ℓ hA j = 2 by omega) with
      hl | hl | hl
    · rw [hl] at hval; simp [hl, hval]
    · rw [hl] at hval; simp [hl, hval]
    · rw [hl] at hval; simp [hl, hval]
  · have hen0 : ∀ l, z (RtW.en r l) = false := by
      intro l
      rw [hen' l]
      simp only [decide_eq_false_iff_not]
      rintro ⟨j, hj, _⟩
      exact hr ⟨j, hj⟩
    have hsum : (∑ j, if ℓ j = r then bv (z (RtW.src j b)) else 0) = 0 :=
      Finset.sum_eq_zero fun j _ => if_neg fun h => hr ⟨j, h⟩
    rw [hsum]
    simp [linkVal, hen0]

/-! ### Cost -/

lemma cost_fred {ι : Type*} (c x y : ι) : ((fred c x y).map Gate.cost).sum = 1 := rfl

lemma sum_map_flatMap_nat {α β : Type*} (l : List α) (f : α → List β) (c : β → ℕ) :
    ((l.flatMap f).map c).sum = (l.map fun a => ((f a).map c).sum).sum := by
  induction l with
  | nil => rfl
  | cons a l ih => simp [List.flatMap_cons, ih]

lemma cost_netG : ((rt.netG : List (Gate (RtW R h q rt.k))).map Gate.cost).sum = rt.k * 2 ^ rt.k := by
  rw [netG, ← length_net rt.k]
  generalize net rt.k = L
  induction L with
  | nil => rfl
  | cons s L ih =>
    rw [List.flatMap_cons, List.map_append, List.sum_append, cost_fred, ih, List.length_cons]
    ring

lemma cost_cpG (b : Fin q) : ((rt.cpG b : List (Gate (RtW R h q rt.k))).map Gate.cost).sum = 0 := by
  apply List.sum_eq_zero
  intro c hc
  simp only [cpG, List.map_map, List.mem_map] at hc
  obtain ⟨_, _, rfl⟩ := hc
  rfl

lemma cost_lkT (b : Fin q) : (((rt.lkT b).map tofOf : List (Gate (RtW R h q rt.k))).map
    Gate.cost).sum = 3 * R := by
  have h1 : ((rt.lkT b).map tofOf : List (Gate (RtW R h q rt.k))).map Gate.cost =
      (rt.lkT (q := q) b).map fun _ => 1 := by
    rw [List.map_map]; rfl
  rw [h1, List.map_const', List.sum_replicate, smul_eq_mul, mul_one, lkT, List.length_flatMap]
  simp only [List.length_map, List.length_cons, List.length_nil, List.map_const',
    List.sum_replicate, List.length_finRange, smul_eq_mul]
  ring

/-- **Cost of the routing scatter**: `q (2 k 2^k + 3R)` Toffoli gates. -/
theorem cost_route : ((rt.route : List (Gate (RtW R h q rt.k))).map Gate.cost).sum =
    q * (2 * (rt.k * 2 ^ rt.k) + 3 * R) := by
  have hp : ∀ b : Fin q, ((rt.planeG b : List (Gate (RtW R h q rt.k))).map Gate.cost).sum =
      2 * (rt.k * 2 ^ rt.k) + 3 * R := by
    intro b
    simp only [planeG, List.map_append, List.sum_append, List.map_reverse, List.sum_reverse,
      cost_cpG, cost_netG, cost_lkT]
    ring
  rw [route, sum_map_flatMap_nat]
  simp only [hp, List.map_const', List.sum_replicate, List.length_finRange, smul_eq_mul]

end Router

end Bank

end Graded
