import GradedSynthesis.Bank.Benes
import GradedSynthesis.Bank.Matching

/-!
# The switch settings of Lemma C.1, computed

`Benes.lean` proves that the network `net k` realises every permutation (`exists_setting`); the
settings there are chosen from Hall's theorem. The proof of Lemma C.1 computes them: alternating
the edges around each cycle separates the permutation into two permutations of half the size. Here
the settings are
an explicit function of the permutation.

* `permOfInj f hf`: the permutation of a finite type given by an injective map, with the
  inverse `Fintype.bijInv`.
* `extPerm f g`: an explicit extension of the partial injection `f j ↦ g j` to a permutation, a
  product of `h` transpositions (`extPerm_spec`).
* `decompD e σ`: the decomposition of `Bool × P` (input switches, two half permutations, output
  switches) with the colouring found by the bipartite matching `Matching.solve` on the pairs
  (each input pair is joined to the output pairs of its two elements); Hall's theorem is used
  only to show that the matching succeeds (`exists_pairSdr`).
* **`setD k σ`**: the settings of `net k` for `σ`, by recursion on `k`; **`setD_spec`**: they
  realise `σ`.
-/

open Finset

namespace Graded

namespace Bank

section Perm

variable {P : Type*} [Fintype P] [DecidableEq P]

/-- The permutation of a finite type given by an injective map (inverse `Fintype.bijInv`). -/
def permOfInj (f : P → P) (hf : Function.Injective f) : Equiv.Perm P where
  toFun := f
  invFun := Fintype.bijInv (Finite.injective_iff_bijective.1 hf)
  left_inv := Fintype.leftInverse_bijInv _
  right_inv := Fintype.rightInverse_bijInv _

@[simp] lemma permOfInj_apply (f : P → P) (hf : Function.Injective f) (p : P) :
    permOfInj f hf p = f p := rfl

end Perm

/-! ### Extending an injection to a permutation -/

section Ext

variable {β : Type*} [DecidableEq β] {h : ℕ}

/-- Process the sources of the list in turn: `σ ↦ σ.trans (swap (σ (f j)) (g j))`. -/
def extPermL (f g : Fin h → β) : List (Fin h) → Equiv.Perm β → Equiv.Perm β
  | [], σ => σ
  | j :: l, σ => extPermL f g l (σ.trans (Equiv.swap (σ (f j)) (g j)))

/-- **An explicit extension** of `f j ↦ g j` to a permutation (a product of `h`
transpositions). -/
def extPerm (f g : Fin h → β) : Equiv.Perm β := extPermL f g (List.finRange h) (Equiv.refl β)

lemma extPermL_spec (f g : Fin h → β) (hf : Function.Injective f) (hg : Function.Injective g) :
    ∀ (l : List (Fin h)) (σ : Equiv.Perm β) (S : Finset (Fin h)), l.Nodup →
      (∀ i ∈ S, σ (f i) = g i) → (∀ j ∈ l, j ∉ S) →
      ∀ i, (i ∈ S ∨ i ∈ l) → extPermL f g l σ (f i) = g i
  | [], σ, S, _, hS, _, i, hi => by
    rcases hi with hi | hi
    · exact hS i hi
    · simp at hi
  | j :: l, σ, S, hnd, hS, hdisj, i, hi => by
    rw [List.nodup_cons] at hnd
    have hjS : j ∉ S := hdisj j (List.mem_cons_self ..)
    refine extPermL_spec f g hf hg l _ (insert j S) hnd.2 ?_ ?_ i ?_
    · intro i' hi'
      rw [Finset.mem_insert] at hi'
      rcases hi' with rfl | hi'
      · simp
      · have hne : i' ≠ j := fun he => hjS (he ▸ hi')
        have h1 : g i' ≠ g j := fun he => hne (hg he)
        have h2 : g i' ≠ σ (f j) := by
          rw [← hS i' hi']
          intro he
          exact hne (hf (σ.injective he))
        simp only [Equiv.trans_apply, hS i' hi']
        exact Equiv.swap_apply_of_ne_of_ne h2 h1
    · intro j' hj'
      rw [Finset.mem_insert, not_or]
      exact ⟨fun he => hnd.1 (he ▸ hj'), hdisj j' (List.mem_cons_of_mem _ hj')⟩
    · rcases hi with hi | hi
      · exact Or.inl (Finset.mem_insert_of_mem hi)
      · rw [List.mem_cons] at hi
        rcases hi with rfl | hi
        · exact Or.inl (Finset.mem_insert_self _ _)
        · exact Or.inr hi

/-- **The extension takes `f j` to `g j`.** -/
lemma extPerm_spec (f g : Fin h → β) (hf : Function.Injective f) (hg : Function.Injective g)
    (j : Fin h) : extPerm f g (f j) = g j :=
  extPermL_spec f g hf hg _ _ ∅ (List.nodup_finRange h) (by simp) (by simp) j
    (Or.inr (List.mem_finRange j))

end Ext

/-! ### The decomposition with the colouring found by matching -/

section DecompD

variable {P : Type} [Fintype P] [DecidableEq P]

/-- The data of a decomposition of `σ`. -/
structure DecompD (σ : Equiv.Perm (Bool × P)) where
  a : P → Bool
  b : P → Bool
  σ₀ : Equiv.Perm P
  σ₁ : Equiv.Perm P
  spec : σ = (flipP a).trans ((mergeP σ₀ σ₁).trans (flipP b))

/-- The decomposition from a colouring `a` whose top elements reach distinct output pairs
`f p` (the proof of `decomp` after its use of Hall's theorem). -/
def decompOf (σ : Equiv.Perm (Bool × P)) (a : P → Bool) (f : P → P) (hf : Function.Injective f)
    (ha : ∀ p, (σ (a p, p)).2 = f p) : DecompD σ :=
  let σ₀ : Equiv.Perm P := permOfInj f hf
  let b : P → Bool := fun o => (σ (a (σ₀.symm o), σ₀.symm o)).1
  let g : P → P := fun p => (σ (!a p, p)).2
  have hσ₀ : ∀ p, σ₀ p = f p := fun _ => rfl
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
  { a := a, b := b, σ₀ := σ₀, σ₁ := permOfInj g hg
    spec := by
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
        have hσ₁ : (permOfInj g hg) p = g p := rfl
        rw [hσ₁, ← hbot p] }

variable {n : ℕ}

/-- The pair graph: input pair `i` (numbered by `e`) is joined to the output pairs of its two
elements (link `0`: the element `false`; links `1, 2`: the element `true`). -/
def pairAdj (e : P ≃ Fin n) (σ : Equiv.Perm (Bool × P)) : Fin n → Fin 3 → P :=
  fun i l => (σ (decide (l ≠ 0), e.symm i)).2

omit [Fintype P] in
/-- **Hall's theorem gives the pairs distinct output pairs** (the colouring of `decomp`). -/
lemma exists_pairSdr (e : P ≃ Fin n) (σ : Equiv.Perm (Bool × P)) :
    ∃ lk : Fin n → Fin 3, Function.Injective fun i => pairAdj e σ i (lk i) := by
  classical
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
  have hside : ∀ i : Fin n, ∃ l : Fin 3, pairAdj e σ i l = f (e.symm i) := by
    intro i
    have := hft (e.symm i)
    simp only [t, mem_insert, mem_singleton] at this
    rcases this with h | h
    · exact ⟨0, by simp [pairAdj, h]⟩
    · exact ⟨1, by simp [pairAdj, h]⟩
  choose lk hlk using hside
  refine ⟨lk, fun i i' hii => ?_⟩
  have := hf (((hlk i).symm.trans hii).trans (hlk i'))
  exact e.symm.injective this

/-- **The colouring found by matching** on the pair graph. -/
def pairSdr (e : P ≃ Fin n) (σ : Equiv.Perm (Bool × P)) : Fin n → Fin 3 :=
  (Matching.solve (pairAdj e σ)).get (Matching.solve_isSome_iff.2 (exists_pairSdr e σ))

/-- The side of each pair whose element goes to its matched output pair. -/
def sideA (e : P ≃ Fin n) (σ : Equiv.Perm (Bool × P)) (p : P) : Bool :=
  decide (pairSdr e σ (e p) ≠ 0)

omit [Fintype P] in
lemma sideA_spec (e : P ≃ Fin n) (σ : Equiv.Perm (Bool × P)) (p : P) :
    (σ (sideA e σ p, p)).2 = pairAdj e σ (e p) (pairSdr e σ (e p)) := by
  simp [pairAdj, sideA]

omit [Fintype P] in
lemma sideA_inj (e : P ≃ Fin n) (σ : Equiv.Perm (Bool × P)) :
    Function.Injective fun p => (σ (sideA e σ p, p)).2 := by
  intro p p' hpp
  simp only [sideA_spec] at hpp
  have h := Matching.solve_spec (Option.some_get _).symm hpp
  exact e.injective h

/-- **The decomposition with the colouring found by matching.** -/
def decompD (e : P ≃ Fin n) (σ : Equiv.Perm (Bool × P)) : DecompD σ :=
  decompOf σ (sideA e σ) (fun p => (σ (sideA e σ p, p)).2) (sideA_inj e σ) (fun _ => rfl)

end DecompD

/-! ### The settings -/

/-- The numbering of the positions by their binary value. -/
def posIdx (k : ℕ) : (Fin k → Bool) ≃ Fin (2 ^ k) :=
  (Equiv.arrowCongr (Equiv.refl (Fin k)) finTwoEquiv.symm).trans finFunctionFinEquiv

/-- **The switch settings of `net k` for `σ`**, computed level by level. -/
def setD : (k : ℕ) → Equiv.Perm (Fin k → Bool) → SwI k → Bool
  | 0, _ => fun s => Empty.elim s
  | k + 1, σ =>
    let D := decompD (posIdx k) ((consE k).trans (σ.trans (consE k).symm))
    Sum.elim D.a (Sum.elim (Sum.elim (setD k D.σ₀) (setD k D.σ₁)) D.b)

/-- **The computed settings realise the permutation**: the content at `p` moves to `σ p`. -/
theorem setD_spec : ∀ (k : ℕ) (σ : Equiv.Perm (Fin k → Bool)) (u : (Fin k → Bool) → Bool),
    runSw (setD k σ) (net k) u = u ∘ σ.symm
  | 0, σ, u => by
    have : σ.symm = Equiv.refl _ := Equiv.ext fun x => Subsingleton.elim _ _
    rw [this]
    rfl
  | k + 1, σ, u => by
    set D := decompD (posIdx k) ((consE k).trans (σ.trans (consE k).symm)) with hD
    have hc₀ := setD_spec k D.σ₀
    have hc₁ := setD_spec k D.σ₁
    have hdec := D.spec
    have ci : ∀ v, setD (k + 1) σ (SwI.inp v) = D.a v := fun _ => rfl
    have co : ∀ v, setD (k + 1) σ (SwI.out v) = D.b v := fun _ => rfl
    have ct : (setD (k + 1) σ) ∘ SwI.top = setD k D.σ₀ := rfl
    have cb : (setD (k + 1) σ) ∘ SwI.bot = setD k D.σ₁ := rfl
    funext x
    rw [runSw_net_succ (setD (k + 1) σ) (ct ▸ hc₀) (cb ▸ hc₁) u x, Function.comp_apply]
    have hx : σ.symm x = consE k (((flipP D.a).trans ((mergeP D.σ₀ D.σ₁).trans
        (flipP D.b))).symm ((consE k).symm x)) := by
      rw [← hdec]
      simp
    rw [hx]
    simp only [Equiv.symm_trans_apply, flipP_symm_apply, mergeP_symm_apply, consE_symm_apply,
      consE_apply, co, ci]
    cases hd : xor (x 0) (D.b (Fin.tail x))
    · simp
    · simp

end Bank

end Graded
