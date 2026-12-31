import GradedSynthesis.Closures.BitMachine.Language.BitWhile
import GradedSynthesis.Closures.BitMachine.Language.Codecs
import GradedSynthesis.Bank.Benes
import GradedSynthesis.Bank.Route
import GradedSynthesis.Closures.BitMachine.BankDet.BinRouteCirc

/-!
# Deterministic `BitWhile` permutation extension and Beneš routing compiler

Constructive, polynomial-time bit-machine subroutines for deterministic Beneš routing
without Hall's theorem and without `Fintype.bijInv`:

* **Pure computable cycle-alternating 2-colouring (`cycleDecomp`, `cycleDecompPow`, `benesSw`)**:
  decomposes any permutation of `Fin (2 * m)` into input/output pair switches `a, b : Fin m → Bool`
  and computable half-permutations `σ₀, σ₁ : Equiv.Perm (Fin m)` matching `Bank.flipP` and
  `Bank.mergeP`, and builds `Bank.SwI k → Bool` realising the permutation under `Bank.runSw`
  via `Bank.posIdx k`.
* **Injective `Val` codec `valOfSwI`** (`valOfSwI_inj`, `bitLen_valOfSwI_le`) encoding
  `Bank.SwI k → Bool` as a recursive 4-ary tree matching the recursive structure of `Bank.SwI`.
* **Certified `BitWhile.DetProg` subroutines** (quantified before `k`, `R`, `h`, taking explicit
  disjoint/base register indices for `detSpec_frame` composition):
  - `progEnSet`: builds the `R`-bit enable array `en r = decide (∃ j, ℓ j = r)`,
  - `progExtPerm`: extends an injective partial map `Fin h → Fin (2^k)` to a permutation of
    `Fin (2^k)` via `h` transpositions,
  - `progSetBenes`: non-recursive BFS cycle-alternating decomposition followed by bottom-up tree
    assembly producing `valOfSwI k sw` matching `Bank.runSw` in `O((2^k)^4 * (k + 2)^3)` bit
    operations.
-/

open Finset

namespace Graded.BankDet

open Graded.BitWhile

/-! ## Section 1: Pure computable cycle-alternating Beneš decomposition -/

section CycleDecomp

/-- Pair-and-side equivalence `Bool × Fin m ≃ Fin (2 * m)` with bit 0 as LSB (`% 2`) and
pair index as `/ 2`. -/
def pairEquiv (m : ℕ) : Bool × Fin m ≃ Fin (2 * m) where
  toFun x := ⟨2 * x.2.1 + if x.1 then 1 else 0, by have := x.2.2; cases x.1 <;> simp <;> omega⟩
  invFun i := (decide (i.1 % 2 = 1), ⟨i.1 / 2, by have := i.2; omega⟩)
  left_inv x := by
    rcases x with ⟨c, ⟨p, hp⟩⟩
    cases c <;> simp <;> omega
  right_inv i := by
    rcases i with ⟨i, hi⟩
    ext
    dsimp
    by_cases h : i % 2 = 1 <;> simp [h] <;> omega

@[simp] lemma pairEquiv_apply_val (m : ℕ) (c : Bool) (p : Fin m) :
    (pairEquiv m (c, p)).1 = 2 * p.1 + if c then 1 else 0 := rfl

@[simp] lemma pairEquiv_symm_fst (m : ℕ) (i : Fin (2 * m)) :
    ((pairEquiv m).symm i).1 = decide (i.1 % 2 = 1) := rfl

@[simp] lemma pairEquiv_symm_snd_val (m : ℕ) (i : Fin (2 * m)) :
    (((pairEquiv m).symm i).2).1 = i.1 / 2 := rfl

/-- Pair index `x / 2` in `Fin m`. -/
def pairOf {m : ℕ} (x : Fin (2 * m)) : Fin m := ⟨x.1 / 2, by have := x.2; omega⟩

/-- Side bit `x % 2 = 1` in `Bool`. -/
def sideOf {m : ℕ} (x : Fin (2 * m)) : Bool := decide (x.1 % 2 = 1)

/-- Port `2 * p + (if c then 1 else 0)` in `Fin (2 * m)`. -/
def portOf {m : ℕ} (p : Fin m) (c : Bool) : Fin (2 * m) := pairEquiv m (c, p)

@[simp] lemma pairOf_portOf {m : ℕ} (p : Fin m) (c : Bool) : pairOf (portOf p c) = p := by
  ext; cases c <;> simp [pairOf, portOf] <;> omega

@[simp] lemma sideOf_portOf {m : ℕ} (p : Fin m) (c : Bool) : sideOf (portOf p c) = c := by
  cases c <;> simp [sideOf, portOf] <;> omega

@[simp] lemma portOf_pairOf_sideOf {m : ℕ} (x : Fin (2 * m)) :
    portOf (pairOf x) (sideOf x) = x := by
  ext
  have := x.2
  simp only [portOf, pairOf, sideOf, pairEquiv_apply_val]
  by_cases h : x.1 % 2 = 1 <;> simp [h] <;> omega

lemma eq_of_pairOf_eq_sideOf_eq {m : ℕ} {x y : Fin (2 * m)}
    (hp : pairOf x = pairOf y) (hs : sideOf x = sideOf y) : x = y := by
  rw [← portOf_pairOf_sideOf x, ← portOf_pairOf_sideOf y, hp, hs]

/-- Fixed-point-free involution flipping the side bit (`x ↦ 2 * (x / 2) + (1 - x % 2)`). -/
def flipBit (m : ℕ) : Equiv.Perm (Fin (2 * m)) where
  toFun x := ⟨2 * (x.1 / 2) + (1 - x.1 % 2), by have := x.2; omega⟩
  invFun x := ⟨2 * (x.1 / 2) + (1 - x.1 % 2), by have := x.2; omega⟩
  left_inv x := by ext; dsimp; omega
  right_inv x := by ext; dsimp; omega

@[simp] lemma flipBit_val {m : ℕ} (x : Fin (2 * m)) :
    (flipBit m x).1 = 2 * (x.1 / 2) + (1 - x.1 % 2) := rfl

lemma flipBit_int_val {m : ℕ} (x : Fin (2 * m)) :
    ((flipBit m x).1 : ℤ) = (x.1 : ℤ) + 1 - (x.1 % 2 : ℕ) - (x.1 % 2 : ℕ) := by
  simp only [flipBit_val]
  omega

@[simp] lemma flipBit_flipBit {m : ℕ} (x : Fin (2 * m)) :
    flipBit m (flipBit m x) = x := by
  ext; simp; omega

lemma flipBit_ne {m : ℕ} (x : Fin (2 * m)) : flipBit m x ≠ x := by
  intro h
  have hv := congrArg Fin.val h
  simp only [flipBit_val] at hv
  omega

@[simp] lemma pairOf_flipBit {m : ℕ} (x : Fin (2 * m)) : pairOf (flipBit m x) = pairOf x := by
  ext; simp [pairOf]; omega

@[simp] lemma sideOf_flipBit {m : ℕ} (x : Fin (2 * m)) : sideOf (flipBit m x) = !sideOf x := by
  simp only [sideOf, flipBit_val]
  by_cases h : x.1 % 2 = 1 <;> simp [h] <;> omega

lemma pairOf_eq_iff {m : ℕ} {x y : Fin (2 * m)} :
    pairOf x = pairOf y ↔ y = x ∨ y = flipBit m x := by
  constructor
  · intro hp
    by_cases hs : sideOf y = sideOf x
    · exact Or.inl (eq_of_pairOf_eq_sideOf_eq hp.symm hs)
    · right
      apply eq_of_pairOf_eq_sideOf_eq
      · rw [pairOf_flipBit]; exact hp.symm
      · rw [sideOf_flipBit]; cases h1 : sideOf x <;> cases h2 : sideOf y <;> simp_all
  · rintro (rfl | rfl)
    · rfl
    · exact (pairOf_flipBit x).symm

/-- Conjugated involution `G = σ⁻¹ ∘ flipBit ∘ σ`. -/
def conjFlip {m : ℕ} (σ : Equiv.Perm (Fin (2 * m))) : Equiv.Perm (Fin (2 * m)) :=
  σ.trans ((flipBit m).trans σ.symm)

/-- Cycle-walk permutation `T x = flipBit (σ⁻¹ (flipBit (σ x)))`. -/
def cycleStep {m : ℕ} (σ : Equiv.Perm (Fin (2 * m))) : Equiv.Perm (Fin (2 * m)) :=
  (conjFlip σ).trans (flipBit m)

@[simp] lemma cycleStep_apply {m : ℕ} (σ : Equiv.Perm (Fin (2 * m))) (x : Fin (2 * m)) :
    cycleStep σ x = flipBit m (σ.symm (flipBit m (σ x))) := rfl

lemma conjFlip_ne {m : ℕ} (σ : Equiv.Perm (Fin (2 * m))) (x : Fin (2 * m)) :
    conjFlip σ x ≠ x := by
  intro h
  have h1 : flipBit m (σ x) = σ x := by
    have := congrArg σ h
    simpa [conjFlip] using this
  exact flipBit_ne (σ x) h1

lemma conjFlip_conjFlip {m : ℕ} (σ : Equiv.Perm (Fin (2 * m))) (x : Fin (2 * m)) :
    conjFlip σ (conjFlip σ x) = x := by
  simp [conjFlip]

lemma cycleStep_flipBit {m : ℕ} (σ : Equiv.Perm (Fin (2 * m))) (x : Fin (2 * m)) :
    cycleStep σ (flipBit m x) = flipBit m ((cycleStep σ).symm x) := by
  apply (flipBit m).injective
  simp only [cycleStep, Equiv.trans_apply, Equiv.symm_trans_apply, flipBit_flipBit]
  have hsymm : (flipBit m).symm = flipBit m := rfl
  have hcsymm : (conjFlip σ).symm = conjFlip σ := by
    ext y; simp [conjFlip, hsymm]
  rw [hsymm, hcsymm]

lemma cycleStep_symm_flipBit {m : ℕ} (σ : Equiv.Perm (Fin (2 * m))) (x : Fin (2 * m)) :
    (cycleStep σ).symm (flipBit m x) = flipBit m (cycleStep σ x) := by
  have h := congrArg (cycleStep σ).symm (cycleStep_flipBit σ (cycleStep σ x))
  simp only [Equiv.symm_apply_apply] at h
  exact h.symm

lemma iterate_cycleStep_flipBit {m : ℕ} (σ : Equiv.Perm (Fin (2 * m))) (k : ℕ)
    (x : Fin (2 * m)) :
    (cycleStep σ)^[k] (flipBit m x) = flipBit m ((cycleStep σ).symm^[k] x) := by
  induction k generalizing x with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply, cycleStep_flipBit, ih]

lemma iterate_cycleStep_symm_flipBit {m : ℕ} (σ : Equiv.Perm (Fin (2 * m))) (k : ℕ)
    (x : Fin (2 * m)) :
    (cycleStep σ).symm^[k] (flipBit m x) = flipBit m ((cycleStep σ)^[k] x) := by
  induction k generalizing x with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply, cycleStep_symm_flipBit, ih]

lemma iterate_symm_iterate {α : Type*} (e : Equiv.Perm α) (r : ℕ) (x : α) :
    e.symm^[r] (e^[r] x) = x := by
  induction r generalizing x with
  | zero => rfl
  | succ r ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply, ih, e.symm_apply_apply]

/-- Key structural theorem: no orbit of `cycleStep σ` can contain both `x` and `flipBit m x`. -/
theorem iterate_cycleStep_ne_flipBit {m : ℕ} (σ : Equiv.Perm (Fin (2 * m)))
    (k : ℕ) (x : Fin (2 * m)) : (cycleStep σ)^[k] x ≠ flipBit m x := by
  intro h
  rcases Nat.even_or_odd k with ⟨r, hr⟩ | ⟨r, hr⟩
  · have h2 : (cycleStep σ)^[r] ((cycleStep σ)^[r] x) = flipBit m x := by
      rw [← Function.iterate_add_apply, ← hr]; exact h
    have h3 := congrArg ((cycleStep σ).symm^[r]) h2
    rw [iterate_symm_iterate, iterate_cycleStep_symm_flipBit] at h3
    exact flipBit_ne ((cycleStep σ)^[r] x) h3.symm
  · have h2 : (cycleStep σ)^[r] (cycleStep σ ((cycleStep σ)^[r] x)) = flipBit m x := by
      have heq : r + (1 + r) = k := by omega
      rw [← heq, Function.iterate_add_apply, Function.iterate_add_apply, Function.iterate_one] at h
      exact h
    have h3 := congrArg ((cycleStep σ).symm^[r]) h2
    rw [iterate_symm_iterate, iterate_cycleStep_symm_flipBit] at h3
    have h4 : conjFlip σ ((cycleStep σ)^[r] x) = (cycleStep σ)^[r] x :=
      (flipBit m).injective h3
    exact conjFlip_ne σ ((cycleStep σ)^[r] x) h4

/-- Bounded-fuel cycle walk marking visited input pairs and recording their top-side bit. -/
def walkCycle {m : ℕ} (T : Fin (2 * m) → Fin (2 * m)) :
    ℕ → Fin (2 * m) → (Fin m → Bool) × (Fin m → Bool) → (Fin m → Bool) × (Fin m → Bool)
  | 0, _, st => st
  | fuel + 1, x, (vis, a) =>
    let p := pairOf x
    if vis p then (vis, a)
    else walkCycle T fuel (T x) (Function.update vis p true, Function.update a p (sideOf x))

/-- Number of unvisited pairs in `vis`. -/
def unvisCount {m : ℕ} (vis : Fin m → Bool) : ℕ :=
  (Finset.univ.filter fun p : Fin m => !vis p).card

lemma unvisCount_le {m : ℕ} (vis : Fin m → Bool) : unvisCount vis ≤ m := by
  simpa [unvisCount] using Finset.card_filter_le (Finset.univ : Finset (Fin m)) (fun p => !vis p)

lemma unvisCount_update_true {m : ℕ} (vis : Fin m → Bool) {p : Fin m} (hp : vis p = false) :
    unvisCount (Function.update vis p true) + 1 = unvisCount vis := by
  unfold unvisCount
  have hmem : p ∈ Finset.univ.filter (fun q : Fin m => !vis q) := by simp [hp]
  have heq : Finset.univ.filter (fun q : Fin m => !(Function.update vis p true q)) =
      (Finset.univ.filter (fun q : Fin m => !vis q)).erase p := by
    ext q
    by_cases hqp : q = p
    · subst hqp; simp
    · simp [hqp]
  rw [heq]
  exact Finset.card_erase_add_one hmem

lemma walkCycle_fuel_irrel {m : ℕ} (T : Fin (2 * m) → Fin (2 * m)) :
    ∀ (f₁ f₂ : ℕ) (x : Fin (2 * m)) (vis a : Fin m → Bool),
      unvisCount vis ≤ f₁ → unvisCount vis ≤ f₂ →
      walkCycle T f₁ x (vis, a) = walkCycle T f₂ x (vis, a)
  | f₁, f₂, x, vis, a, hf₁, hf₂ => by
    by_cases hv : vis (pairOf x) = true
    · cases f₁ with
      | zero =>
        cases f₂ with
        | zero => rfl
        | succ f₂ => simp [walkCycle, hv]
      | succ f₁ =>
        cases f₂ with
        | zero => simp [walkCycle, hv]
        | succ f₂ => simp [walkCycle, hv]
    · have hvf : vis (pairOf x) = false := Bool.eq_false_iff.mpr hv
      have hpos : 0 < unvisCount vis := by
        have hmem : pairOf x ∈ Finset.univ.filter (fun q : Fin m => !vis q) := by simp [hvf]
        exact Finset.card_pos.mpr ⟨pairOf x, hmem⟩
      cases f₁ with
      | zero => omega
      | succ f₁ =>
        cases f₂ with
        | zero => omega
        | succ f₂ =>
          simp only [walkCycle, hvf, Bool.false_eq_true, ↓reduceIte]
          have hdec := unvisCount_update_true vis hvf
          exact walkCycle_fuel_irrel T f₁ f₂ (T x) _ _ (by omega) (by omega)

/-- Outer loop colouring all cycles of `T` in order `0, 1, …, s - 1`. -/
def colourPairsAux {m : ℕ} (T : Fin (2 * m) → Fin (2 * m)) :
    ℕ → (Fin m → Bool) × (Fin m → Bool) → (Fin m → Bool) × (Fin m → Bool)
  | 0, st => st
  | s + 1, st =>
    let st' := colourPairsAux T s st
    if hs : s < m then
      if st'.1 ⟨s, hs⟩ then st'
      else walkCycle T m (portOf ⟨s, hs⟩ false) st'
    else st'

/-- Complete cycle-alternating input-switch colouring for `σ`. -/
def colourPairs {m : ℕ} (σ : Equiv.Perm (Fin (2 * m))) : (Fin m → Bool) × (Fin m → Bool) :=
  colourPairsAux (cycleStep σ) m (fun _ => false, fun _ => false)

/-- Invariant preserved after every completed cycle: `vis` is `T`-invariant and the chosen
top-port set `{x | vis (pairOf x) ∧ sideOf x = a (pairOf x)}` is `T`-invariant. -/
def CycleInv {m : ℕ} (T : Equiv.Perm (Fin (2 * m))) (vis a : Fin m → Bool) : Prop :=
  (∀ x, vis (pairOf (T x)) = vis (pairOf x)) ∧
  (∀ x, vis (pairOf x) = true → sideOf x = a (pairOf x) → sideOf (T x) = a (pairOf (T x)))

private lemma exists_min_period {α : Type*} [Fintype α] (e : Equiv.Perm α) (x : α) :
    ∃ L : ℕ, 0 < L ∧ e^[L] x = x ∧ ∀ k, 0 < k → k < L → e^[k] x ≠ x := by
  have hex : ∃ k : ℕ, 0 < k ∧ e^[k] x = x := by
    have hcard : Fintype.card α < Fintype.card (Fin (Fintype.card α + 1)) := by simp
    obtain ⟨i, j, hij, heq⟩ :=
      Fintype.exists_ne_map_eq_of_card_lt (fun k : Fin (Fintype.card α + 1) => e^[k.1] x) hcard
    wlog hlt : i.1 < j.1 generalizing i j
    · exact this j i hij.symm heq.symm (by omega)
    refine ⟨j.1 - i.1, by omega, ?_⟩
    have h1 : e^[i.1] (e^[j.1 - i.1] x) = e^[i.1] x := by
      rw [← Function.iterate_add_apply, Nat.add_sub_of_le (le_of_lt hlt)]
      exact heq.symm
    have hinj : Function.Injective (e^[i.1]) := e.injective.iterate i.1
    exact hinj h1
  classical
  refine ⟨Nat.find hex, (Nat.find_spec hex).1, (Nat.find_spec hex).2, fun k hk1 hk2 he => ?_⟩
  exact Nat.find_min hex hk2 ⟨hk1, he⟩

private lemma walkCycle_step_spec {m : ℕ} (σ : Equiv.Perm (Fin (2 * m)))
    (vis a : Fin m → Bool) (x₀ : Fin (2 * m)) (L : ℕ) (hLpos : 0 < L)
    (hLper : (cycleStep σ)^[L] x₀ = x₀)
    (hLvis : ∀ i < L, vis (pairOf ((cycleStep σ)^[i] x₀)) = false)
    (hLinj : ∀ i < L, ∀ j < L,
      pairOf ((cycleStep σ)^[i] x₀) = pairOf ((cycleStep σ)^[j] x₀) → i = j) :
    ∀ (r t fuel : ℕ) (vis' a' : Fin m → Bool),
      t + r = L → r ≤ fuel →
      (∀ p, vis' p = (vis p || decide (∃ i < t, pairOf ((cycleStep σ)^[i] x₀) = p))) →
      (∀ p, vis p = true → a' p = a p) →
      (∀ i < t, a' (pairOf ((cycleStep σ)^[i] x₀)) = sideOf ((cycleStep σ)^[i] x₀)) →
      let out := walkCycle (cycleStep σ) fuel ((cycleStep σ)^[t] x₀) (vis', a')
      (∀ p, out.1 p = (vis p || decide (∃ i < L, pairOf ((cycleStep σ)^[i] x₀) = p))) ∧
      (∀ p, vis p = true → out.2 p = a p) ∧
      (∀ i < L, out.2 (pairOf ((cycleStep σ)^[i] x₀)) = sideOf ((cycleStep σ)^[i] x₀))
  | 0, t, fuel, vis', a', htr, _, hvis', ha'1, ha'2 => by
    have htL : t = L := by omega
    subst htL
    have hv0 : vis' (pairOf ((cycleStep σ)^[t] x₀)) = true := by
      rw [hLper, hvis', Bool.or_eq_true, decide_eq_true_eq]
      exact Or.inr ⟨0, hLpos, rfl⟩
    have hout : walkCycle (cycleStep σ) fuel ((cycleStep σ)^[t] x₀) (vis', a') = (vis', a') := by
      cases fuel with
      | zero => rfl
      | succ f => simp [walkCycle, hv0]
    rw [hout]
    exact ⟨hvis', ha'1, ha'2⟩
  | r + 1, t, fuel, vis', a', htr, hrf, hvis', ha'1, ha'2 => by
    cases fuel with
    | zero => omega
    | succ f =>
      have htL : t < L := by omega
      have hvf : vis' (pairOf ((cycleStep σ)^[t] x₀)) = false := by
        rw [hvis', hLvis t htL, Bool.false_or]
        simp only [decide_eq_false_iff_not, not_exists, not_and]
        intro i hit heq
        have := hLinj i (lt_trans hit htL) t htL heq
        omega
      have hstep : walkCycle (cycleStep σ) (f + 1) ((cycleStep σ)^[t] x₀) (vis', a') =
          walkCycle (cycleStep σ) f ((cycleStep σ)^[t + 1] x₀)
            (Function.update vis' (pairOf ((cycleStep σ)^[t] x₀)) true,
             Function.update a' (pairOf ((cycleStep σ)^[t] x₀)) (sideOf ((cycleStep σ)^[t] x₀))) := by
        simp only [walkCycle, hvf, Bool.false_eq_true, ↓reduceIte, Function.iterate_succ_apply']
      rw [hstep]
      refine walkCycle_step_spec σ vis a x₀ L hLpos hLper hLvis hLinj r (t + 1) f _ _
        (by omega) (by omega) ?_ ?_ ?_
      · intro p
        by_cases hp : p = pairOf ((cycleStep σ)^[t] x₀)
        · subst hp
          simp only [Function.update_self]
          symm
          rw [Bool.or_eq_true, decide_eq_true_eq]
          exact Or.inr ⟨t, Nat.lt_succ_self t, rfl⟩
        · rw [Function.update_of_ne hp, hvis' p]
          congr 1
          apply decide_eq_decide.mpr
          constructor
          · rintro ⟨i, hi, heq⟩; exact ⟨i, Nat.lt_succ_of_lt hi, heq⟩
          · rintro ⟨i, hi, heq⟩
            rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hlt | rfl
            · exact ⟨i, hlt, heq⟩
            · exact absurd heq.symm hp
      · intro p hp
        have hne : p ≠ pairOf ((cycleStep σ)^[t] x₀) := by
          intro he; subst he; rw [hLvis t htL] at hp; cases hp
        rw [Function.update_of_ne hne]
        exact ha'1 p hp
      · intro i hi
        rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hlt | rfl
        · have hne : pairOf ((cycleStep σ)^[i] x₀) ≠ pairOf ((cycleStep σ)^[t] x₀) := by
            intro he; have := hLinj i (lt_trans hlt htL) t htL he; omega
          rw [Function.update_of_ne hne]
          exact ha'2 i hlt
        · rw [Function.update_self]

theorem walkCycle_spec {m : ℕ} (σ : Equiv.Perm (Fin (2 * m)))
    (vis a : Fin m → Bool) (hInv : CycleInv (cycleStep σ) vis a)
    (s : Fin m) (hs : vis s = false) :
    let out := walkCycle (cycleStep σ) m (portOf s false) (vis, a)
    CycleInv (cycleStep σ) out.1 out.2 ∧
    out.1 s = true ∧
    (∀ p, vis p = true → out.1 p = true) := by
  set T := cycleStep σ
  set x₀ := portOf s false
  obtain ⟨L, hLpos, hLper, hLmin⟩ := exists_min_period T x₀
  have hvis_iter : ∀ i : ℕ, vis (pairOf (T^[i] x₀)) = false := by
    intro i
    induction i with
    | zero => simpa [x₀] using hs
    | succ i ih =>
      rw [Function.iterate_succ_apply', hInv.1, ih]
  have hLinj : ∀ i < L, ∀ j < L, pairOf (T^[i] x₀) = pairOf (T^[j] x₀) → i = j := by
    intro i hi j hj heq
    by_contra hne
    wlog hlt : i < j generalizing i j
    · exact this j hj i hi heq.symm (Ne.symm hne) (by omega)
    have hcases := pairOf_eq_iff.mp heq
    rcases hcases with h1 | h1
    · have hper : T^[j - i] x₀ = x₀ := by
        have hinj : Function.Injective (T^[i]) := T.injective.iterate i
        apply hinj
        rw [← Function.iterate_add_apply, Nat.add_sub_of_le (le_of_lt hlt)]
        exact h1
      exact hLmin (j - i) (by omega) (by omega) hper
    · have hflip : T^[j - i] (T^[i] x₀) = flipBit m (T^[i] x₀) := by
        rw [← Function.iterate_add_apply, Nat.sub_add_cancel (le_of_lt hlt)]
        exact h1
      exact iterate_cycleStep_ne_flipBit σ (j - i) (T^[i] x₀) hflip
  have hLm : L ≤ m := by
    have hinjF : Function.Injective (fun i : Fin L => pairOf (T^[i.1] x₀)) := by
      intro i j hij; exact Fin.ext (hLinj i.1 i.2 j.1 j.2 hij)
    simpa using Fintype.card_le_of_injective _ hinjF
  obtain ⟨hvis_out, ha_old, ha_new⟩ :=
    walkCycle_step_spec σ vis a x₀ L hLpos hLper (fun i _ => hvis_iter i) hLinj
      L 0 m vis a (Nat.zero_add L) hLm
      (fun p => by simp) (fun _ _ => rfl) (fun _ hi => absurd hi (Nat.not_lt_zero _))
  simp only [Function.iterate_zero_apply] at hvis_out ha_old ha_new
  set out := walkCycle T m x₀ (vis, a)
  have hvis_out' : ∀ p, out.1 p = (vis p || decide (∃ i < L, pairOf (T^[i] x₀) = p)) := hvis_out
  have ha_old' : ∀ p, vis p = true → out.2 p = a p := ha_old
  have ha_new' : ∀ i < L, out.2 (pairOf (T^[i] x₀)) = sideOf (T^[i] x₀) := ha_new
  have horbit_step : ∀ x : Fin (2 * m),
      (∃ i < L, pairOf (T^[i] x₀) = pairOf x) →
      (∃ i < L, pairOf (T^[i] x₀) = pairOf (T x)) := by
    rintro x ⟨i, hi, hpx⟩
    rcases pairOf_eq_iff.mp hpx with rfl | rfl
    · by_cases hi1 : i + 1 < L
      · exact ⟨i + 1, hi1, by rw [Function.iterate_succ_apply']⟩
      · have hiL : i + 1 = L := by omega
        refine ⟨0, hLpos, ?_⟩
        rw [← Function.iterate_succ_apply' T i x₀, Nat.succ_eq_add_one, hiL, hLper]
        rfl
    · rw [cycleStep_flipBit, pairOf_flipBit]
      cases i with
      | zero =>
        refine ⟨L - 1, by omega, ?_⟩
        have h1 : T.symm x₀ = T^[L - 1] x₀ := by
          conv_lhs => rw [← hLper]
          have hL1 : L = (L - 1) + 1 := by omega
          conv_lhs => rw [hL1, Function.iterate_succ_apply', Equiv.symm_apply_apply]
        simpa using congrArg pairOf h1.symm
      | succ i =>
        refine ⟨i, by omega, ?_⟩
        rw [Function.iterate_succ_apply', Equiv.symm_apply_apply]
  have horbit_back : ∀ x : Fin (2 * m),
      (∃ i < L, pairOf (T^[i] x₀) = pairOf (T x)) →
      (∃ i < L, pairOf (T^[i] x₀) = pairOf x) := by
    rintro x ⟨i, hi, hpx⟩
    rcases pairOf_eq_iff.mp hpx with h1 | h1
    · have hx : x = T.symm (T^[i] x₀) := by rw [← h1, Equiv.symm_apply_apply]
      rw [hx]
      cases i with
      | zero =>
        refine ⟨L - 1, by omega, ?_⟩
        have h2 : T.symm x₀ = T^[L - 1] x₀ := by
          conv_lhs => rw [← hLper]
          have hL1 : L = (L - 1) + 1 := by omega
          conv_lhs => rw [hL1, Function.iterate_succ_apply', Equiv.symm_apply_apply]
        simpa using congrArg pairOf h2.symm
      | succ i =>
        refine ⟨i, by omega, ?_⟩
        rw [Function.iterate_succ_apply', Equiv.symm_apply_apply]
    · have hx : x = flipBit m (T (T^[i] x₀)) := by
        have h2 := congrArg T.symm h1
        rw [Equiv.symm_apply_apply, cycleStep_symm_flipBit] at h2
        exact h2
      rw [hx, pairOf_flipBit]
      by_cases hi1 : i + 1 < L
      · exact ⟨i + 1, hi1, by rw [Function.iterate_succ_apply']⟩
      · have hiL : i + 1 = L := by omega
        refine ⟨0, hLpos, ?_⟩
        rw [← Function.iterate_succ_apply' T i x₀, Nat.succ_eq_add_one, hiL, hLper]
        rfl
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
  · intro x
    rw [hvis_out' (pairOf (T x)), hvis_out' (pairOf x), hInv.1 x]
    congr 1
    exact decide_eq_decide.mpr ⟨horbit_back x, horbit_step x⟩
  · intro x hvx hax
    rw [hvis_out' (pairOf x), Bool.or_eq_true, decide_eq_true_eq] at hvx
    rcases hvx with hvold | ⟨i, hi, hpx⟩
    · have hvold' : vis (pairOf (T x)) = true := by rw [hInv.1 x]; exact hvold
      rw [ha_old' (pairOf x) hvold] at hax
      rw [ha_old' (pairOf (T x)) hvold']
      exact hInv.2 x hvold hax
    · have hax' : sideOf x = sideOf (T^[i] x₀) := by
        rw [hax, ← hpx, ha_new' i hi]
      have hx : x = T^[i] x₀ := eq_of_pairOf_eq_sideOf_eq hpx.symm hax'
      rw [hx]
      by_cases hi1 : i + 1 < L
      · have hstep' : T (T^[i] x₀) = T^[i + 1] x₀ := (Function.iterate_succ_apply' T i x₀).symm
        rw [hstep', ha_new' (i + 1) hi1]
      · have hiL : i + 1 = L := by omega
        have hstep' : T (T^[i] x₀) = T^[0] x₀ := by
          rw [← Function.iterate_succ_apply' T i x₀, Nat.succ_eq_add_one, hiL, hLper]; rfl
        rw [hstep', ha_new' 0 hLpos]
  · rw [hvis_out' s, Bool.or_eq_true, decide_eq_true_eq]
    exact Or.inr ⟨0, hLpos, by simp [x₀]⟩
  · intro p hp
    rw [hvis_out' p, hp, Bool.true_or]

lemma colourPairsAux_spec {m : ℕ} (σ : Equiv.Perm (Fin (2 * m))) :
    ∀ s ≤ m,
      let out := colourPairsAux (cycleStep σ) s (fun _ => false, fun _ => false)
      CycleInv (cycleStep σ) out.1 out.2 ∧
      ∀ p : Fin m, p.1 < s → out.1 p = true
  | 0, _ => ⟨⟨fun _ => rfl, fun _ h => by cases h⟩, fun _ hp => absurd hp (Nat.not_lt_zero _)⟩
  | s + 1, hs => by
    obtain ⟨hInv, hcov⟩ := colourPairsAux_spec σ s (by omega)
    have hslt : s < m := by omega
    simp only [colourPairsAux, hslt, ↓reduceDIte]
    set st := colourPairsAux (cycleStep σ) s (fun _ => false, fun _ => false)
    by_cases hvs : st.1 ⟨s, hslt⟩ = true
    · simp only [hvs, ↓reduceIte]
      refine ⟨hInv, fun p hp => ?_⟩
      rcases Nat.lt_succ_iff_lt_or_eq.mp hp with hlt | heq
      · exact hcov p hlt
      · have : p = ⟨s, hslt⟩ := Fin.ext heq
        rw [this]; exact hvs
    · have hvsf : st.1 ⟨s, hslt⟩ = false := Bool.eq_false_iff.mpr hvs
      simp only [hvsf, Bool.false_eq_true, ↓reduceIte]
      obtain ⟨hInv', hs', hmono⟩ := walkCycle_spec σ st.1 st.2 hInv ⟨s, hslt⟩ hvsf
      refine ⟨hInv', fun p hp => ?_⟩
      rcases Nat.lt_succ_iff_lt_or_eq.mp hp with hlt | heq
      · exact hmono p (hcov p hlt)
      · have : p = ⟨s, hslt⟩ := Fin.ext heq
        rw [this]; exact hs'

/-- The computed input-switch function `a : Fin m → Bool`. -/
def cycleA {m : ℕ} (σ : Equiv.Perm (Fin (2 * m))) : Fin m → Bool := (colourPairs σ).2

lemma cycleA_T_inv {m : ℕ} (σ : Equiv.Perm (Fin (2 * m))) (x : Fin (2 * m))
    (hx : sideOf x = cycleA σ (pairOf x)) :
    sideOf (cycleStep σ x) = cycleA σ (pairOf (cycleStep σ x)) := by
  obtain ⟨hInv, hcov⟩ := colourPairsAux_spec σ m le_rfl
  exact hInv.2 x (hcov (pairOf x) (pairOf x).2) hx

/-- Top half map `σ₀(p) = pairOf (σ (portOf p (a p)))`. -/
def cycleS0Fun {m : ℕ} (σ : Equiv.Perm (Fin (2 * m))) (p : Fin m) : Fin m :=
  pairOf (σ (portOf p (cycleA σ p)))

/-- Bottom half map `σ₁(p) = pairOf (σ (portOf p (!a p)))`. -/
def cycleS1Fun {m : ℕ} (σ : Equiv.Perm (Fin (2 * m))) (p : Fin m) : Fin m :=
  pairOf (σ (portOf p (!cycleA σ p)))

lemma cycleS0Fun_inj {m : ℕ} (σ : Equiv.Perm (Fin (2 * m))) :
    Function.Injective (cycleS0Fun σ) := by
  intro p₁ p₂ h
  set x₁ := portOf p₁ (cycleA σ p₁)
  set x₂ := portOf p₂ (cycleA σ p₂)
  rcases pairOf_eq_iff.mp h with heq | hflip
  · have hx : x₂ = x₁ := σ.injective heq
    have hp := congrArg pairOf hx
    simpa [x₁, x₂] using hp.symm
  · have hx2 : x₂ = flipBit m (cycleStep σ x₁) := by
      have h1 : σ.symm (σ x₂) = σ.symm (flipBit m (σ x₁)) := congrArg σ.symm hflip
      rw [Equiv.symm_apply_apply] at h1
      rw [h1, cycleStep_apply, flipBit_flipBit]
    have hT : sideOf (cycleStep σ x₁) = cycleA σ (pairOf (cycleStep σ x₁)) :=
      cycleA_T_inv σ x₁ (by simp [x₁])
    have hp2 : pairOf x₂ = pairOf (cycleStep σ x₁) := by rw [hx2, pairOf_flipBit]
    have hs2 : sideOf x₂ = sideOf (cycleStep σ x₁) := by
      rw [hT, ← hp2]; simp [x₂]
    have hcontra : x₂ = cycleStep σ x₁ := eq_of_pairOf_eq_sideOf_eq hp2 hs2
    exact absurd (hcontra.symm.trans hx2) (flipBit_ne (cycleStep σ x₁)).symm

/-- Computable output-switch array `b : Fin m → Bool` computed by scanning `p = 0 .. m - 1`
(zero `Fintype.bijInv`!). -/
def cycleBAux {m : ℕ} (σ : Equiv.Perm (Fin (2 * m))) : ℕ → (Fin m → Bool) → (Fin m → Bool)
  | 0, b => b
  | s + 1, b =>
    let b' := cycleBAux σ s b
    if hs : s < m then
      let p : Fin m := ⟨s, hs⟩
      let y := σ (portOf p (cycleA σ p))
      Function.update b' (pairOf y) (sideOf y)
    else b'

/-- Computed output-switch function `b : Fin m → Bool`. -/
def cycleB {m : ℕ} (σ : Equiv.Perm (Fin (2 * m))) : Fin m → Bool :=
  cycleBAux σ m (fun _ => false)

lemma cycleBAux_apply {m : ℕ} (σ : Equiv.Perm (Fin (2 * m))) :
    ∀ s ≤ m, ∀ p : Fin m, p.1 < s →
      cycleBAux σ s (fun _ => false) (cycleS0Fun σ p) = sideOf (σ (portOf p (cycleA σ p)))
  | 0, _, _, hp => absurd hp (Nat.not_lt_zero _)
  | s + 1, hs, p, hp => by
    have hslt : s < m := by omega
    simp only [cycleBAux, hslt, ↓reduceDIte]
    rcases Nat.lt_succ_iff_lt_or_eq.mp hp with hlt | heq
    · have hne : cycleS0Fun σ p ≠ pairOf (σ (portOf ⟨s, hslt⟩ (cycleA σ ⟨s, hslt⟩))) := by
        intro he
        have := cycleS0Fun_inj σ he
        have hv := congrArg Fin.val this
        dsimp at hv; omega
      rw [Function.update_of_ne hne]
      exact cycleBAux_apply σ s (by omega) p hlt
    · have hpEq : p = ⟨s, hslt⟩ := Fin.ext heq
      subst hpEq
      simp [cycleS0Fun]

lemma cycleB_apply {m : ℕ} (σ : Equiv.Perm (Fin (2 * m))) (p : Fin m) :
    cycleB σ (cycleS0Fun σ p) = sideOf (σ (portOf p (cycleA σ p))) :=
  cycleBAux_apply σ m le_rfl p p.2

lemma cycleS1_side {m : ℕ} (σ : Equiv.Perm (Fin (2 * m))) (q : Fin m) :
    sideOf (σ (portOf q (!cycleA σ q))) = !cycleB σ (cycleS1Fun σ q) := by
  have hsurj : Function.Surjective (cycleS0Fun σ) :=
    (Finite.injective_iff_surjective).mp (cycleS0Fun_inj σ)
  obtain ⟨p₀, hp₀⟩ := hsurj (cycleS1Fun σ q)
  rw [← hp₀, cycleB_apply]
  have hne_in : portOf p₀ (cycleA σ p₀) ≠ portOf q (!cycleA σ q) := by
    intro h
    have hp := congrArg pairOf h
    have hs := congrArg sideOf h
    simp only [pairOf_portOf, sideOf_portOf] at hp hs
    subst hp
    cases hca : cycleA σ p₀ <;> simp [hca] at hs
  have hne_out : σ (portOf p₀ (cycleA σ p₀)) ≠ σ (portOf q (!cycleA σ q)) :=
    fun h => hne_in (σ.injective h)
  have hne_side : sideOf (σ (portOf p₀ (cycleA σ p₀))) ≠
      sideOf (σ (portOf q (!cycleA σ q))) :=
    fun hs => hne_out (eq_of_pairOf_eq_sideOf_eq hp₀ hs)
  cases h1 : sideOf (σ (portOf p₀ (cycleA σ p₀))) <;>
    cases h2 : sideOf (σ (portOf q (!cycleA σ q))) <;> simp_all

lemma cycleS1Fun_inj {m : ℕ} (σ : Equiv.Perm (Fin (2 * m))) :
    Function.Injective (cycleS1Fun σ) := by
  intro q₁ q₂ hq
  have hs1 := cycleS1_side σ q₁
  have hs2 := cycleS1_side σ q₂
  rw [hq] at hs1
  have hout : σ (portOf q₁ (!cycleA σ q₁)) = σ (portOf q₂ (!cycleA σ q₂)) :=
    eq_of_pairOf_eq_sideOf_eq hq (hs1.trans hs2.symm)
  have hin := σ.injective hout
  simpa using congrArg pairOf hin

/-- Pure computable top-half permutation `σ₀ : Equiv.Perm (Fin m)` (inverse computed directly
from `σ.symm` and `cycleB σ`, with zero `Fintype.bijInv`). -/
def cycleS0 {m : ℕ} (σ : Equiv.Perm (Fin (2 * m))) : Equiv.Perm (Fin m) where
  toFun := cycleS0Fun σ
  invFun q := pairOf (σ.symm (portOf q (cycleB σ q)))
  left_inv p := by
    dsimp only
    rw [cycleB_apply, show cycleS0Fun σ p = pairOf (σ (portOf p (cycleA σ p))) from rfl,
      portOf_pairOf_sideOf, Equiv.symm_apply_apply, pairOf_portOf]
  right_inv q := by
    have hsurj : Function.Surjective (cycleS0Fun σ) :=
      (Finite.injective_iff_surjective).mp (cycleS0Fun_inj σ)
    obtain ⟨p, rfl⟩ := hsurj q
    dsimp only
    rw [cycleB_apply, show cycleS0Fun σ p = pairOf (σ (portOf p (cycleA σ p))) from rfl,
      portOf_pairOf_sideOf, Equiv.symm_apply_apply, pairOf_portOf]
    rfl

/-- Pure computable bottom-half permutation `σ₁ : Equiv.Perm (Fin m)` (inverse computed directly
from `σ.symm` and `cycleB σ`, with zero `Fintype.bijInv`). -/
def cycleS1 {m : ℕ} (σ : Equiv.Perm (Fin (2 * m))) : Equiv.Perm (Fin m) where
  toFun := cycleS1Fun σ
  invFun q := pairOf (σ.symm (portOf q (!cycleB σ q)))
  left_inv p := by
    dsimp only
    rw [← cycleS1_side, show cycleS1Fun σ p = pairOf (σ (portOf p (!cycleA σ p))) from rfl,
      portOf_pairOf_sideOf, Equiv.symm_apply_apply, pairOf_portOf]
  right_inv q := by
    have hsurj : Function.Surjective (cycleS1Fun σ) :=
      (Finite.injective_iff_surjective).mp (cycleS1Fun_inj σ)
    obtain ⟨p, rfl⟩ := hsurj q
    dsimp only
    rw [← cycleS1_side, show cycleS1Fun σ p = pairOf (σ (portOf p (!cycleA σ p))) from rfl,
      portOf_pairOf_sideOf, Equiv.symm_apply_apply, pairOf_portOf]
    rfl

/-- Record of the computable cycle-alternating decomposition of `σ : Equiv.Perm (Fin (2 * m))`. -/
structure CycleDecompData (m : ℕ) where
  a : Fin m → Bool
  b : Fin m → Bool
  σ₀ : Equiv.Perm (Fin m)
  σ₁ : Equiv.Perm (Fin m)

/-- Pure computable cycle-alternating 2-colouring decomposition of `σ : Equiv.Perm (Fin (2 * m))`. -/
def cycleDecomp (m : ℕ) (σ : Equiv.Perm (Fin (2 * m))) : CycleDecompData m where
  a := cycleA σ
  b := cycleB σ
  σ₀ := cycleS0 σ
  σ₁ := cycleS1 σ

/-- **Computable Beneš decomposition theorem**: `(cycleDecomp m σ)` satisfies the exact
`Bank.flipP` / `Bank.mergeP` factorisation on `Bool × Fin m` (zero Hall, zero `Fintype.bijInv`). -/
theorem cycleDecomp_spec (m : ℕ) (σ : Equiv.Perm (Fin (2 * m))) :
    let D := cycleDecomp m σ
    (pairEquiv m).trans (σ.trans (pairEquiv m).symm) =
      (Bank.flipP D.a).trans ((Bank.mergeP D.σ₀ D.σ₁).trans (Bank.flipP D.b)) := by
  intro D
  ext1 ⟨c, p⟩
  simp only [Equiv.trans_apply, Bank.flipP_apply, Bank.mergeP_apply]
  by_cases hc : c = cycleA σ p
  · subst hc
    have hxor : xor (cycleA σ p) (cycleA σ p) = false := by cases cycleA σ p <;> rfl
    rw [show D.a p = cycleA σ p from rfl, hxor]
    simp only [Bool.false_eq_true, ↓reduceIte, Bool.false_xor]
    apply Prod.ext
    · simp only [pairEquiv_symm_fst]
      change sideOf (σ (portOf p (cycleA σ p))) = cycleB σ (cycleS0Fun σ p)
      exact (cycleB_apply σ p).symm
    · ext
      simp only [pairEquiv_symm_snd_val]
      rfl
  · have hc' : c = !cycleA σ p := by cases c <;> cases hca : cycleA σ p <;> simp_all
    subst hc'
    have hxor : xor (!cycleA σ p) (cycleA σ p) = true := by cases cycleA σ p <;> rfl
    rw [show D.a p = cycleA σ p from rfl, hxor]
    simp only [↓reduceIte, Bool.true_xor]
    apply Prod.ext
    · simp only [pairEquiv_symm_fst]
      change sideOf (σ (portOf p (!cycleA σ p))) = !cycleB σ (cycleS1Fun σ p)
      exact cycleS1_side σ p
    · ext
      simp only [pairEquiv_symm_snd_val]
      rfl

/-! ### Bridging `Bank.posIdx` and `pairEquiv` for `2 ^ (k + 1)` -/

/-- Exact arithmetic equivalence `Fin (2 * 2 ^ k) ≃ Fin (2 ^ (k + 1))`. -/
def twoPowEquiv (k : ℕ) : Fin (2 * 2 ^ k) ≃ Fin (2 ^ (k + 1)) :=
  finCongr (by rw [pow_succ, mul_comm])

@[simp] lemma twoPowEquiv_val (k : ℕ) (x : Fin (2 * 2 ^ k)) :
    (twoPowEquiv k x).1 = x.1 := rfl

@[simp] lemma twoPowEquiv_symm_val (k : ℕ) (x : Fin (2 ^ (k + 1))) :
    ((twoPowEquiv k).symm x).1 = x.1 := rfl

/-- Exact index formula for `Bank.posIdx`: bit `0` is the LSB (`% 2`) and `Fin.tail` is `/ 2`. -/
lemma posIdx_consE_val (k : ℕ) (c : Bool) (v : Fin k → Bool) :
    (Bank.posIdx (k + 1) (Bank.consE k (c, v))).1 =
      2 * (Bank.posIdx k v).1 + if c then 1 else 0 := by
  simp only [Bank.posIdx, Equiv.trans_apply, Equiv.arrowCongr_apply, Equiv.refl_symm,
    Equiv.refl_apply, finFunctionFinEquiv_apply, Bank.consE_apply, Bank.pr]
  rw [Fin.sum_univ_succ]
  have h0 : (finTwoEquiv.symm c : ℕ) * 2 ^ 0 = if c then 1 else 0 := by
    cases c <;> decide
  have htail : (∑ i : Fin k, (finTwoEquiv.symm (Fin.cons (α := fun _ => Bool) c v i.succ) : ℕ) *
        2 ^ (i.succ : ℕ)) =
      2 * ∑ i : Fin k, (finTwoEquiv.symm (v i) : ℕ) * 2 ^ (i : ℕ) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [Fin.cons_succ, Fin.val_succ, pow_succ]
    ring
  simp only [Function.comp_apply, Equiv.refl_apply, Fin.cons_zero, Fin.val_zero]
  rw [h0, htail, Nat.add_comm]

lemma posIdx_consE_eq (k : ℕ) (x : Bool × (Fin k → Bool)) :
    Bank.posIdx (k + 1) (Bank.consE k x) =
      twoPowEquiv k (pairEquiv (2 ^ k) (x.1, Bank.posIdx k x.2)) := by
  ext
  rw [posIdx_consE_val, twoPowEquiv_val, pairEquiv_apply_val]

/-- Cycle-alternating decomposition specialised to `Fin (2 ^ (k + 1))`. -/
def cycleDecompPow (k : ℕ) (π : Equiv.Perm (Fin (2 ^ (k + 1)))) : CycleDecompData (2 ^ k) :=
  cycleDecomp (2 ^ k) ((twoPowEquiv k).trans (π.trans (twoPowEquiv k).symm))

/-- Recursive computable Beneš switch settings `benesSw k π : Bank.SwI k → Bool` for any
permutation `π : Equiv.Perm (Fin (2 ^ k))`. -/
def benesSw : (k : ℕ) → Equiv.Perm (Fin (2 ^ k)) → Bank.SwI k → Bool
  | 0, _ => fun s => Empty.elim s
  | k + 1, π =>
    let D := cycleDecompPow k π
    Sum.elim (fun v => D.a (Bank.posIdx k v))
      (Sum.elim (Sum.elim (benesSw k D.σ₀) (benesSw k D.σ₁))
        (fun v => D.b (Bank.posIdx k v)))

/-- Transfer a permutation on `Fin (2 ^ k)` to `Fin k → Bool` via `Bank.posIdx k`. -/
def permToBits (k : ℕ) (π : Equiv.Perm (Fin (2 ^ k))) : Equiv.Perm (Fin k → Bool) :=
  (Bank.posIdx k).trans (π.trans (Bank.posIdx k).symm)

/-- This result holds under the hypotheses of `Graded.BankDet.runSw_benesSw`. **Correctness of `benesSw`**: `Bank.runSw (benesSw k π) (Bank.net k)` realises
`permToBits k π` on every input vector `u`. -/
theorem runSw_benesSw : ∀ (k : ℕ) (π : Equiv.Perm (Fin (2 ^ k))) (u : (Fin k → Bool) → Bool),
    Bank.runSw (benesSw k π) (Bank.net k) u = u ∘ (permToBits k π).symm
  | 0, π, u => by
    have hsymm : (permToBits 0 π).symm = Equiv.refl _ :=
      Equiv.ext fun x => Subsingleton.elim _ _
    rw [hsymm]
    rfl
  | k + 1, π, u => by
    set D := cycleDecompPow k π
    set σ₀b := permToBits k D.σ₀
    set σ₁b := permToBits k D.σ₁
    set ab : (Fin k → Bool) → Bool := fun v => D.a (Bank.posIdx k v)
    set bb : (Fin k → Bool) → Bool := fun v => D.b (Bank.posIdx k v)
    have hc₀ : ∀ u' : (Fin k → Bool) → Bool,
        Bank.runSw ((benesSw (k + 1) π) ∘ Bank.SwI.top) (Bank.net k) u' = u' ∘ σ₀b.symm :=
      runSw_benesSw k D.σ₀
    have hc₁ : ∀ u' : (Fin k → Bool) → Bool,
        Bank.runSw ((benesSw (k + 1) π) ∘ Bank.SwI.bot) (Bank.net k) u' = u' ∘ σ₁b.symm :=
      runSw_benesSw k D.σ₁
    have hdec : (Bank.consE k).trans ((permToBits (k + 1) π).trans (Bank.consE k).symm) =
        (Bank.flipP ab).trans ((Bank.mergeP σ₀b σ₁b).trans (Bank.flipP bb)) := by
      have hd := cycleDecomp_spec (2 ^ k) ((twoPowEquiv k).trans (π.trans (twoPowEquiv k).symm))
      ext1 ⟨c, v⟩
      have h1 := Equiv.congr_fun hd (c, Bank.posIdx k v)
      have hL : Bank.posIdx (k + 1) (Bank.consE k (c, v)) =
          twoPowEquiv k (pairEquiv (2 ^ k) (c, Bank.posIdx k v)) := posIdx_consE_eq k (c, v)
      have hinv : ∀ z : Bool × Fin (2 ^ k),
          (Bank.consE k).symm ((Bank.posIdx (k + 1)).symm (twoPowEquiv k (pairEquiv (2 ^ k) z))) =
            (z.1, (Bank.posIdx k).symm z.2) := by
        intro z
        apply (Bank.consE k).injective
        apply (Bank.posIdx (k + 1)).injective
        rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply, posIdx_consE_eq,
          Equiv.apply_symm_apply]
      have h1' : (pairEquiv (2 ^ k)).symm ((twoPowEquiv k).symm
            (π (twoPowEquiv k (pairEquiv (2 ^ k) (c, Bank.posIdx k v))))) =
          ((Bank.flipP D.a).trans ((Bank.mergeP D.σ₀ D.σ₁).trans (Bank.flipP D.b)))
            (c, Bank.posIdx k v) := h1
      have harg : (Bank.posIdx (k + 1)).symm (π (Bank.posIdx (k + 1) (Bank.consE k (c, v)))) =
          (Bank.posIdx (k + 1)).symm (twoPowEquiv k (pairEquiv (2 ^ k)
            (((Bank.flipP D.a).trans ((Bank.mergeP D.σ₀ D.σ₁).trans (Bank.flipP D.b)))
              (c, Bank.posIdx k v)))) := by
        rw [hL, ← h1', Equiv.apply_symm_apply, Equiv.apply_symm_apply]
      simp only [Equiv.trans_apply, permToBits]
      rw [harg, hinv]
      simp only [Equiv.trans_apply, Bank.flipP_apply, Bank.mergeP_apply, ab, bb, σ₀b, σ₁b,
        permToBits, Equiv.apply_symm_apply]
      cases xor c (D.a (Bank.posIdx k v)) <;> simp
    have ci : ∀ v, benesSw (k + 1) π (Bank.SwI.inp v) = ab v := fun _ => rfl
    have co : ∀ v, benesSw (k + 1) π (Bank.SwI.out v) = bb v := fun _ => rfl
    funext x
    rw [Bank.runSw_net_succ (benesSw (k + 1) π) hc₀ hc₁ u x, Function.comp_apply]
    have hx : (permToBits (k + 1) π).symm x =
        Bank.consE k (((Bank.flipP ab).trans ((Bank.mergeP σ₀b σ₁b).trans (Bank.flipP bb))).symm
          ((Bank.consE k).symm x)) := by
      rw [← hdec]
      simp [Equiv.symm_trans_apply]
    rw [hx]
    simp only [Equiv.symm_trans_apply, Bank.flipP_symm_apply, Bank.mergeP_symm_apply,
      Bank.consE_symm_apply, Bank.consE_apply, co, ci]
    cases xor (x 0) (bb (Fin.tail x)) <;> simp

/-! ### Pure computable transposition-based partial-permutation extension -/

/-- Partial-permutation extension after processing indices `0, 1, …, i - 1` of `f : Fin h → Fin B`. -/
def extPermNat {h B : ℕ} (hh : h ≤ B) (f : Fin h → Fin B) : ℕ → Equiv.Perm (Fin B)
  | 0 => Equiv.refl (Fin B)
  | i + 1 =>
    let σ := extPermNat hh f i
    if hi : i < h then
      σ.trans (Equiv.swap (σ ⟨i, lt_of_lt_of_le hi hh⟩) (f ⟨i, hi⟩))
    else σ

lemma extPermNat_spec_aux {h B : ℕ} (hh : h ≤ B) (f : Fin h → Fin B) (hf : Function.Injective f) :
    ∀ i ≤ h, ∀ j : Fin h, j.1 < i → extPermNat hh f i ⟨j.1, lt_of_lt_of_le j.2 hh⟩ = f j
  | 0, _, _, hj => absurd hj (Nat.not_lt_zero _)
  | i + 1, hi, j, hj => by
    have hilt : i < h := by omega
    simp only [extPermNat, hilt, ↓reduceDIte, Equiv.trans_apply]
    rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hlt | heq
    · have ih := extPermNat_spec_aux hh f hf i (by omega) j hlt
      rw [ih]
      have hne_idx : j ≠ ⟨i, hilt⟩ := by intro he; have := congrArg Fin.val he; dsimp at this; omega
      have hne1 : f j ≠ f ⟨i, hilt⟩ := fun h => hne_idx (hf h)
      have hne2 : f j ≠ extPermNat hh f i ⟨i, lt_of_lt_of_le hilt hh⟩ := by
        rw [← ih]
        intro h
        have h' := (extPermNat hh f i).injective h
        have hv := congrArg Fin.val h'
        dsimp at hv; omega
      exact Equiv.swap_apply_of_ne_of_ne hne2 hne1
    · have hjEq : j = ⟨i, hilt⟩ := Fin.ext heq
      subst hjEq
      exact Equiv.swap_apply_left _ _

/-- `extPermNat hh f h` agrees with `f` on every `j : Fin h`. -/
theorem extPermNat_spec {h B : ℕ} (hh : h ≤ B) (f : Fin h → Fin B) (hf : Function.Injective f)
    (j : Fin h) : extPermNat hh f h ⟨j.1, lt_of_lt_of_le j.2 hh⟩ = f j :=
  extPermNat_spec_aux hh f hf h le_rfl j j.2

/-- Transfer `extPermNat` to `Fin k → Bool` via `Bank.posIdx k` for direct use with `binSrc0`. -/
lemma permToBits_extPermNat {h k : ℕ} (hh : h ≤ 2 ^ k) (f : Fin h → Fin (2 ^ k))
    (hf : Function.Injective f) (j : Fin h) :
    permToBits k (extPermNat hh f h) (binSrc0 hh j) = (Bank.posIdx k).symm (f j) := by
  simp only [permToBits, binSrc0, Equiv.trans_apply, Equiv.apply_symm_apply]
  rw [extPermNat_spec hh f hf j]

end CycleDecomp

/-! ## Section 3: Concrete injective `Val` encoding `valOfSwI` and BFS-assembly equivalence -/

section SwICodec

/-- Concrete recursive tree encoding of `Bank.SwI k → Bool` into `BitWhile.Val`:
* `k = 0`: `Val.arr []`
* `k + 1`: `Val.arr [inp, top, bot, out]` where `inp`/`out` are `2^k`-bit arrays indexed by
  `Bank.posIdx k`. -/
def valOfSwI : (k : ℕ) → (Bank.SwI k → Bool) → Val
  | 0, _ => .arr []
  | k + 1, sw =>
      .arr [valOfBits (fun i : Fin (2 ^ k) => sw (Bank.SwI.inp ((Bank.posIdx k).symm i))),
            valOfSwI k (fun s => sw (Bank.SwI.top s)),
            valOfSwI k (fun s => sw (Bank.SwI.bot s)),
            valOfBits (fun i : Fin (2 ^ k) => sw (Bank.SwI.out ((Bank.posIdx k).symm i)))]

/-- Injectivity of `valOfSwI k`. -/
theorem valOfSwI_inj : ∀ (k : ℕ), Function.Injective (valOfSwI k)
  | 0, _, _, _ => funext fun s => Empty.elim s
  | k + 1, sw₁, sw₂, h => by
    simp only [valOfSwI, Val.arr.injEq, List.cons.injEq, and_true] at h
    rcases h with ⟨hinp, htop, hbot, hout⟩
    have hinp' := valOfBits_inj hinp
    have hout' := valOfBits_inj hout
    have htop' := valOfSwI_inj k htop
    have hbot' := valOfSwI_inj k hbot
    funext s
    rcases s with v | (s | s) | v
    · have hv := congrFun hinp' (Bank.posIdx k v)
      simpa [Bank.SwI.inp] using hv
    · exact congrFun htop' s
    · exact congrFun hbot' s
    · have hv := congrFun hout' (Bank.posIdx k v)
      simpa [Bank.SwI.out] using hv

/-- Exact linear-logarithmic `Val.bitLen` bound for `valOfSwI k sw`. -/
theorem bitLen_valOfSwI_le : ∀ (k : ℕ) (sw : Bank.SwI k → Bool),
    (valOfSwI k sw).bitLen ≤ 8 * (k + 1) * 2 ^ k
  | 0, _ => by simp [valOfSwI]
  | k + 1, sw => by
    simp only [valOfSwI, Val.bitLen_arr, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
    have h1 := bitLen_valOfBits_le
      (fun i : Fin (2 ^ k) => sw (Bank.SwI.inp ((Bank.posIdx k).symm i)))
    have h2 := bitLen_valOfSwI_le k (fun s => sw (Bank.SwI.top s))
    have h3 := bitLen_valOfSwI_le k (fun s => sw (Bank.SwI.bot s))
    have h4 := bitLen_valOfBits_le
      (fun i : Fin (2 ^ k) => sw (Bank.SwI.out ((Bank.posIdx k).symm i)))
    have hpow : 1 ≤ 2 ^ k := Nat.one_le_two_pow
    have hdouble : 2 * (8 * (k + 1) * 2 ^ k) + 16 * 2 ^ k = 8 * (k + 1 + 1) * 2 ^ (k + 1) := by
      rw [pow_succ]; ring
    omega

lemma valOfSwI_benesSw_succ (k : ℕ) (π : Equiv.Perm (Fin (2 ^ (k + 1)))) :
    valOfSwI (k + 1) (benesSw (k + 1) π) =
      .arr [valOfBits (cycleDecompPow k π).a,
            valOfSwI k (benesSw k (cycleDecompPow k π).σ₀),
            valOfSwI k (benesSw k (cycleDecompPow k π).σ₁),
            valOfBits (cycleDecompPow k π).b] := by
  simp only [valOfSwI, benesSw, Bank.SwI.inp, Bank.SwI.top, Bank.SwI.bot, Bank.SwI.out,
    Sum.elim_inl, Sum.elim_inr, Equiv.apply_symm_apply]

/-! ### Non-recursive BFS refinement and bottom-up tree assembly -/

/-- One BFS refinement step: splits each permutation of size `2^(d+1)` into its two
sub-permutations of size `2^d`. -/
def bfsStepPerms {d : ℕ} (ps : List (Equiv.Perm (Fin (2 ^ (d + 1))))) :
    List (Equiv.Perm (Fin (2 ^ d))) :=
  ps.flatMap fun π =>
    let D := cycleDecompPow d π
    [D.σ₀, D.σ₁]

/-- Input-switch arrays recorded at one BFS level. -/
def bfsStepInps {d : ℕ} (ps : List (Equiv.Perm (Fin (2 ^ (d + 1))))) :
    List (Fin (2 ^ d) → Bool) :=
  ps.map fun π => (cycleDecompPow d π).a

/-- Output-switch arrays recorded at one BFS level. -/
def bfsStepOuts {d : ℕ} (ps : List (Equiv.Perm (Fin (2 ^ (d + 1))))) :
    List (Fin (2 ^ d) → Bool) :=
  ps.map fun π => (cycleDecompPow d π).b

lemma bfsStepPerms_length {d : ℕ} (ps : List (Equiv.Perm (Fin (2 ^ (d + 1))))) :
    (bfsStepPerms ps).length = 2 * ps.length := by
  induction ps with
  | nil => rfl
  | cons π ps ih =>
    simp only [bfsStepPerms, List.flatMap_cons, List.length_append, List.length_cons,
      List.length_nil] at ih ⊢
    omega

lemma bfsStepInps_length {d : ℕ} (ps : List (Equiv.Perm (Fin (2 ^ (d + 1))))) :
    (bfsStepInps ps).length = ps.length := by
  simp [bfsStepInps]

lemma bfsStepOuts_length {d : ℕ} (ps : List (Equiv.Perm (Fin (2 ^ (d + 1))))) :
    (bfsStepOuts ps).length = ps.length := by
  simp [bfsStepOuts]

/-- One bottom-up assembly step combining pairs of child trees with level `inp`/`out` arrays. -/
def assembleStep (inps outs trees : List Val) : List Val :=
  match inps, outs, trees with
  | a :: as, b :: bs, t0 :: t1 :: ts =>
      Val.arr [a, t0, t1, b] :: assembleStep as bs ts
  | _, _, _ => []

/-- Exact one-level equivalence between `bfsStep*` and `valOfSwI (d + 1) (benesSw (d + 1) _)`. -/
lemma assembleStep_bfsStep (d : ℕ) (ps : List (Equiv.Perm (Fin (2 ^ (d + 1))))) :
    assembleStep ((bfsStepInps ps).map valOfBits) ((bfsStepOuts ps).map valOfBits)
      ((bfsStepPerms ps).map (fun σ => valOfSwI d (benesSw d σ))) =
    ps.map (fun π => valOfSwI (d + 1) (benesSw (d + 1) π)) := by
  induction ps with
  | nil => rfl
  | cons π ps ih =>
    change Val.arr [valOfBits (cycleDecompPow d π).a,
        valOfSwI d (benesSw d (cycleDecompPow d π).σ₀),
        valOfSwI d (benesSw d (cycleDecompPow d π).σ₁),
        valOfBits (cycleDecompPow d π).b] ::
      assembleStep ((bfsStepInps ps).map valOfBits) ((bfsStepOuts ps).map valOfBits)
        ((bfsStepPerms ps).map (fun σ => valOfSwI d (benesSw d σ))) =
      valOfSwI (d + 1) (benesSw (d + 1) π) ::
        ps.map (fun π' => valOfSwI (d + 1) (benesSw (d + 1) π'))
    rw [ih, valOfSwI_benesSw_succ]

/-- Iterated top-down BFS state: after `k` refinement steps starting from `ps` of size `2 ^ k`,
returns `(leafPerms, allInps, allOuts)` where `allInps`/`allOuts` store the `k` encoded level
arrays in top-down order. -/
def bfsRun : (k : ℕ) → List (Equiv.Perm (Fin (2 ^ k))) →
    List (Equiv.Perm (Fin 1)) × List Val × List Val
  | 0, ps => (ps, [], [])
  | k + 1, ps =>
    let levInps := valOfList valOfBits (bfsStepInps ps)
    let levOuts := valOfList valOfBits (bfsStepOuts ps)
    let (ps', inps', outs') := bfsRun k (bfsStepPerms ps)
    (ps', levInps :: inps', levOuts :: outs')

lemma bfsRun_lengths : ∀ (k : ℕ) (ps : List (Equiv.Perm (Fin (2 ^ k)))),
    (bfsRun k ps).1.length = 2 ^ k * ps.length ∧
    (bfsRun k ps).2.1.length = k ∧
    (bfsRun k ps).2.2.length = k
  | 0, ps => by simp [bfsRun]
  | k + 1, ps => by
    obtain ⟨h1, h2, h3⟩ := bfsRun_lengths k (bfsStepPerms ps)
    dsimp only [bfsRun]
    refine ⟨?_, ?_, ?_⟩
    · rw [h1, bfsStepPerms_length]
      generalize ps.length = m
      rw [pow_succ]
      ring
    · simp [h2]
    · simp [h3]

/-- Bottom-up assembly folding a top-down list of level `(inp, out)` arrays onto leaf trees. -/
def assembleAll : List Val → List Val → List Val → List Val
  | [], [], trees => trees
  | .arr inps :: restInps, .arr outs :: restOuts, trees =>
      assembleStep inps outs (assembleAll restInps restOuts trees)
  | _, _, trees => trees

/-- **Exact equivalence of non-recursive BFS + bottom-up assembly with `valOfSwI k (benesSw k π)`**. -/
theorem assembleAll_bfsRun : ∀ (k : ℕ) (ps : List (Equiv.Perm (Fin (2 ^ k)))),
    let res := bfsRun k ps
    assembleAll res.2.1 res.2.2 (res.1.map fun σ => valOfSwI 0 (benesSw 0 σ)) =
      ps.map fun π => valOfSwI k (benesSw k π)
  | 0, ps => by simp [bfsRun, assembleAll]
  | k + 1, ps => by
    have ih := assembleAll_bfsRun k (bfsStepPerms ps)
    dsimp only [bfsRun, valOfList] at ih ⊢
    change assembleStep ((bfsStepInps ps).map valOfBits) ((bfsStepOuts ps).map valOfBits)
      (assembleAll (bfsRun k (bfsStepPerms ps)).2.1 (bfsRun k (bfsStepPerms ps)).2.2
        ((bfsRun k (bfsStepPerms ps)).1.map fun σ => valOfSwI 0 (benesSw 0 σ))) = _
    rw [ih]
    exact assembleStep_bfsStep k ps

/-- Exact leaf-level corollary: starting from `2^k` copies of `Val.arr []`, bottom-up assembly on
`bfsRun k [π]` produces `[valOfSwI k (benesSw k π)]`. -/
theorem assembleAll_bfsRun_root (k : ℕ) (π : Equiv.Perm (Fin (2 ^ k))) :
    let res := bfsRun k [π]
    assembleAll res.2.1 res.2.2 (List.replicate (2 ^ k) (.arr [])) =
      [valOfSwI k (benesSw k π)] := by
  have h := assembleAll_bfsRun k [π]
  simp only [List.map_cons, List.map_nil] at h
  have hlen : (bfsRun k [π]).1.length = 2 ^ k := by
    have hl := (bfsRun_lengths k [π]).1
    simpa using hl
  have hleaf : (bfsRun k [π]).1.map (fun σ => valOfSwI 0 (benesSw 0 σ)) =
      List.replicate (2 ^ k) (.arr []) := by
    have hmap : ∀ (xs : List (Equiv.Perm (Fin 1))),
        xs.map (fun σ => valOfSwI 0 (benesSw 0 σ)) = List.replicate xs.length (.arr []) := by
      intro xs
      induction xs with
      | nil => rfl
      | cons _ xs ih => simp [valOfSwI, ih, List.replicate_succ]
    rw [hmap, hlen]
  rw [← hleaf]
  exact h

end SwICodec

/-! ## Section 4: `BitWhile` helper combinators, `progEnSet`, and `progExtPerm` -/

section BitWhileHelpers

lemma nat_size_mono' {a b : ℕ} (h : a ≤ b) : a.size ≤ b.size :=
  Nat.size_le.mpr (lt_of_le_of_lt h (Nat.size_le.mp le_rfl))

lemma nat_size_lt_two_pow {x k : ℕ} (hx : x < 2 ^ k) : x.size ≤ k :=
  Nat.size_le.mpr hx

lemma nat_size_two_pow_le (k : ℕ) : (2 ^ k).size ≤ k + 1 :=
  Nat.size_le.mpr (by rw [pow_succ]; have := Nat.one_le_two_pow (n := k); omega)

lemma nat_size_le_self' (n : ℕ) : n.size ≤ n :=
  Nat.size_le.mpr Nat.lt_two_pow_self

lemma nat_size_succ_le (n : ℕ) : (n + 1).size ≤ n.size + 1 := by
  apply Nat.size_le.mpr
  have hlt : n < 2 ^ n.size := Nat.size_le.mp le_rfl
  have h1 : 1 ≤ 2 ^ n.size := Nat.one_le_two_pow
  rw [pow_succ]
  omega

lemma nat_size_le_clog (R : ℕ) : R.size ≤ Nat.clog 2 (R + 2) := by
  apply Nat.size_le.mpr
  have h := Nat.le_pow_clog (by decide : 1 < 2) (R + 2)
  omega

/-- Encode a `Fin B`-valued vector `f : Fin n → Fin B` as a `Val.arr` of `valOfNat`. -/
def valOfFinNat {n B : ℕ} (f : Fin n → Fin B) : Val :=
  valOfFinVec (fun x : Fin B => valOfNat x.1) f

lemma valOfFinNat_inj {n B : ℕ} : Function.Injective (valOfFinNat (n := n) (B := B)) :=
  valOfFinVec_inj (fun _ _ h => Fin.ext (valOfNat_inj h))

lemma valOfFinNat_eq_arr {n B : ℕ} (f : Fin n → Fin B) :
    valOfFinNat f = .arr (List.ofFn fun i : Fin n => valOfNat (f i).1) := by
  simp [valOfFinNat, valOfFinVec, valOfList, List.map_ofFn, Function.comp_def]

lemma valOfFinVec_getD {α : Type*} {n : ℕ} (enc : α → Val) (f : Fin n → α)
    (i : ℕ) (hi : i < n) :
    ((List.ofFn f).map enc).getD i (.int 0) = enc (f ⟨i, hi⟩) := by
  simp [List.getD, hi]

lemma valOfFinVec_set {α : Type*} {n : ℕ} (enc : α → Val) (f : Fin n → α)
    (p : Fin n) (v : α) :
    ((List.ofFn f).map enc).set p.1 (enc v) = (List.ofFn (Function.update f p v)).map enc := by
  refine List.ext_getElem (by simp) fun i hi₁ hi₂ => ?_
  have hin : i < n := by simp at hi₁; exact hi₁
  simp only [List.getElem_set, List.getElem_map, List.getElem_ofFn]
  by_cases hp : p.1 = i
  · have hpeq : (⟨i, hin⟩ : Fin n) = p := Fin.ext hp.symm
    simp [hp, hpeq]
  · have hpne : (⟨i, hin⟩ : Fin n) ≠ p := fun h => hp (congrArg Fin.val h).symm
    simp [hp, hpne]

lemma valOfFinNat_getD {n B : ℕ} (f : Fin n → Fin B) (i : ℕ) (hi : i < n) :
    (List.ofFn fun j : Fin n => valOfNat (f j).1).getD i (.int 0) = valOfNat (f ⟨i, hi⟩).1 := by
  have h := valOfFinVec_getD (fun x : Fin B => valOfNat x.1) f i hi
  simpa [List.map_ofFn, Function.comp_def] using h

lemma valOfFinNat_set {n B : ℕ} (f : Fin n → Fin B) (p : Fin n) (v : Fin B) :
    (List.ofFn fun j : Fin n => valOfNat (f j).1).set p.1 (valOfNat v.1) =
      List.ofFn fun j : Fin n => valOfNat (Function.update f p v j).1 := by
  have h := valOfFinVec_set (fun x : Fin B => valOfNat x.1) f p v
  simpa [List.map_ofFn, Function.comp_def] using h

lemma valOfBits_eq_arr {n : ℕ} (b : Fin n → Bool) :
    valOfBits b = .arr (List.ofFn fun i : Fin n => valOfBool (b i)) := by
  simp [valOfBits, valOfFinVec, valOfList, List.map_ofFn, Function.comp_def]

lemma valOfBits_getD {n : ℕ} (b : Fin n → Bool) (i : ℕ) (hi : i < n) :
    (List.ofFn fun j : Fin n => valOfBool (b j)).getD i (.int 0) = valOfBool (b ⟨i, hi⟩) := by
  have h := valOfFinVec_getD valOfBool b i hi
  simpa [List.map_ofFn, Function.comp_def] using h

lemma valOfBits_set {n : ℕ} (b : Fin n → Bool) (p : Fin n) (v : Bool) :
    (List.ofFn fun j : Fin n => valOfBool (b j)).set p.1 (valOfBool v) =
      List.ofFn fun j : Fin n => valOfBool (Function.update b p v j) := by
  have h := valOfFinVec_set valOfBool b p v
  simpa [List.map_ofFn, Function.comp_def] using h

lemma bitLen_valOfFinNat_le {n B : ℕ} (f : Fin n → Fin B) :
    (valOfFinNat f).bitLen ≤ 1 + n * (B.size + 3) := by
  unfold valOfFinNat
  have h := bitLen_valOfFinVec_le (enc := fun x : Fin B => valOfNat x.1) (f := f) (B := B.size + 2)
    (fun i => by
      simp only [bitLen_valOfNat]
      have := nat_size_mono' (le_of_lt (f i).2)
      omega)
  simpa only [show 1 + (B.size + 2) = B.size + 3 by omega] using h

lemma bitLen_valOfFinNat_twoPow_le {n k : ℕ} (f : Fin n → Fin (2 ^ k)) :
    (valOfFinNat f).bitLen ≤ 1 + n * (k + 3) := by
  unfold valOfFinNat
  have h := bitLen_valOfFinVec_le (enc := fun x : Fin (2 ^ k) => valOfNat x.1) (f := f)
    (B := k + 2) (fun i => by
      simp only [bitLen_valOfNat]
      have := nat_size_lt_two_pow (f i).2
      omega)
  simpa only [show 1 + (k + 2) = k + 3 by omega] using h

lemma bitLen_replicate_val (n : ℕ) (v : Val) :
    (Val.arr (List.replicate n v)).bitLen = 1 + n * (1 + v.bitLen) := by
  simp [Val.bitLen_arr, List.map_replicate, List.sum_replicate]

lemma bitLen_range_nat_le (i n : ℕ) (hi : i ≤ n) :
    (Val.arr ((List.range i).map valOfNat)).bitLen ≤ 1 + n * (n.size + 3) := by
  have h := bitLen_valOfList_le (enc := valOfNat) (xs := List.range i) (B := n.size + 2) (by
    intro x hx
    rw [List.mem_range] at hx
    simp only [bitLen_valOfNat]
    have := nat_size_mono' (by omega : x ≤ n)
    omega)
  simp only [valOfList, List.length_range] at h
  have h1 : i * (1 + (n.size + 2)) ≤ n * (n.size + 3) := by
    have heq : 1 + (n.size + 2) = n.size + 3 := by omega
    rw [heq]
    exact Nat.mul_le_mul_right _ hi
  omega

lemma list_range_map_eq_ofFn (n : ℕ) :
    (List.range n).map valOfNat = List.ofFn (fun i : Fin n => valOfNat i.1) := by
  refine List.ext_getElem (by simp) fun i hi₁ hi₂ => ?_
  simp

/-! ### Straight-line assignment blocks and comparison helpers -/

/-- Strict integer comparison `a < b` encoded as `a + 1 ≤ b`. -/
def eLt (a b : Expr) : Expr := .le (.add a (.const 1)) b

/-- Equality to zero `a == 0`. -/
def eEq0 (a : Expr) : Expr := .eq a (.const 0)

/-- Right-nested sequence of register assignments. -/
def seqAssigns : List (ℕ × Expr) → DetProg
  | [] => .skip
  | [(dst, e)] => .assign dst e
  | (dst, e) :: rest => .seq (.assign dst e) (seqAssigns rest)

/-- Exact state transformer and bit cost of `seqAssigns`. -/
def evalAssigns (env : ℕ → Val) : List (ℕ × Expr) → (ℕ → Val) × ℕ
  | [] => (env, 1)
  | [(dst, e)] =>
      let (v, c) := evalExpr env e
      (envSet env dst v, c)
  | (dst, e) :: rest =>
      let (v, c) := evalExpr env e
      let (env', c') := evalAssigns (envSet env dst v) rest
      (env', 1 + c + c')

lemma seqAssigns_mods (xs : List (ℕ × Expr)) :
    (seqAssigns xs).mods ⊆ (xs.map Prod.fst).toFinset := by
  induction xs with
  | nil => simp [seqAssigns, Stmt.mods]
  | cons x rest ih =>
    cases rest with
    | nil => simp [seqAssigns, Stmt.mods]
    | cons y rest' =>
      intro r hr
      simp only [seqAssigns, Stmt.mods, Finset.mem_union, Finset.mem_singleton] at hr
      rw [List.map_cons, List.toFinset_cons, Finset.mem_insert]
      rcases hr with rfl | hr'
      · exact Or.inl rfl
      · exact Or.inr (ih hr')

lemma evalAssigns_cons_eq {env : ℕ → Val} {dst : ℕ} {e : Expr} {y : ℕ × Expr}
    {rest : List (ℕ × Expr)} {v : Val} {c : ℕ} (he : evalExpr env e = (v, c)) :
    evalAssigns env ((dst, e) :: y :: rest) =
      ((evalAssigns (envSet env dst v) (y :: rest)).1,
       1 + c + (evalAssigns (envSet env dst v) (y :: rest)).2) := by
  simp [evalAssigns, he]

lemma evalAssigns_singleton_eq {env : ℕ → Val} {dst : ℕ} {e : Expr} {v : Val} {c : ℕ}
    (he : evalExpr env e = (v, c)) :
    evalAssigns env [(dst, e)] = (envSet env dst v, c) := by
  simp [evalAssigns, he]

theorem detSpec_seqAssigns (xs : List (ℕ × Expr)) (Pre : (ℕ → Val) → Prop) :
    DetSpec (seqAssigns xs) Pre
      (fun env env' => env' = (evalAssigns env xs).1)
      (fun env => (evalAssigns env xs).2) := by
  induction xs generalizing Pre with
  | nil =>
    exact detSpec_skip Pre
  | cons x rest ih =>
    cases rest with
    | nil =>
      exact detSpec_assign x.1 x.2 Pre
    | cons y rest' =>
      refine detSpec_seq (detSpec_assign x.1 x.2 Pre)
        (ih (fun _ => True))
        (fun _ _ _ _ _ => trivial)
        (fun env env₁ env₂ _ hp₁ hp₂ _ _ => by
          subst hp₁; subst hp₂; rfl)
        (fun env env₁ _ hp₁ _ => by
          subst hp₁; exact le_rfl)

lemma evalExpr_const_zero (env : ℕ → Val) : evalExpr env (.const 0) = (valOfNat 0, 2) := by
  simp [evalExpr, valOfNat]

lemma evalExpr_const_one (env : ℕ → Val) : evalExpr env (.const 1) = (valOfNat 1, 3) := by
  have h1 : (1 : ℕ).size = 1 := by decide
  simp [evalExpr, valOfNat, h1]

lemma evalExpr_const_two (env : ℕ → Val) : evalExpr env (.const 2) = (valOfNat 2, 4) := by
  have h2 : (2 : ℕ).size = 2 := by decide
  simp [evalExpr, valOfNat, h2]

lemma evalExpr_emptyArr (env : ℕ → Val) : evalExpr env .emptyArr = (.arr [], 1) := rfl

lemma evalExpr_var (env : ℕ → Val) (r : ℕ) : evalExpr env (.var r) = (env r, (env r).bitLen) := rfl

lemma evalExpr_add_one (env : ℕ → Val) (rI : ℕ) {i : ℕ} (hI : env rI = valOfNat i) :
    evalExpr env (.add (.var rI) (.const 1)) = (valOfNat (i + 1), 2 * (valOfNat i).bitLen + 6) := by
  have h1 : (1 : ℕ).size = 1 := by decide
  simp only [evalExpr, hI, valOfNat, Val.bitLen_int, Int.natAbs_natCast, Int.natAbs_one, h1]
  exact Prod.ext (congrArg Val.int (by omega)) (by omega)

lemma evalExpr_add_nat (env : ℕ → Val) (rA rB : ℕ) {a b : ℕ}
    (hA : env rA = valOfNat a) (hB : env rB = valOfNat b) :
    evalExpr env (.add (.var rA) (.var rB)) =
      (valOfNat (a + b), 2 * (valOfNat a).bitLen + 2 * (valOfNat b).bitLen) := by
  simp only [evalExpr, hA, hB, valOfNat]
  exact Prod.ext (congrArg Val.int (by omega)) (by omega)

lemma evalExpr_sub_one (env : ℕ → Val) (rA : ℕ) {a : ℕ} (hA : env rA = valOfNat a) (ha : 1 ≤ a) :
    evalExpr env (.sub (.var rA) (.const 1)) = (valOfNat (a - 1), 2 * (valOfNat a).bitLen + 6) := by
  have h1 : (1 : ℕ).size = 1 := by decide
  simp only [evalExpr, hA, valOfNat, Val.bitLen_int, Int.natAbs_natCast, Int.natAbs_one, h1]
  exact Prod.ext (congrArg Val.int (by omega)) (by omega)

lemma evalExpr_sub_nat (env : ℕ → Val) (rA rB : ℕ) {a b : ℕ}
    (hA : env rA = valOfNat a) (hB : env rB = valOfNat b) (hba : b ≤ a) :
    evalExpr env (.sub (.var rA) (.var rB)) =
      (valOfNat (a - b), 2 * (valOfNat a).bitLen + 2 * (valOfNat b).bitLen) := by
  simp only [evalExpr, hA, hB, valOfNat]
  exact Prod.ext (congrArg Val.int (by omega)) (by omega)

lemma evalExpr_one_sub_bool (env : ℕ → Val) (rB : ℕ) {b : Bool} (hB : env rB = valOfBool b) :
    evalExpr env (.sub (.const 1) (.var rB)) = (valOfBool (!b), 6 + 2 * (valOfBool b).bitLen) := by
  have h1 : (1 : ℕ).size = 1 := by decide
  cases b <;> simp [evalExpr, hB, valOfBool, h1] <;> omega

lemma evalExpr_div_two (env : ℕ → Val) (rA : ℕ) {a : ℕ} (hA : env rA = valOfNat a) :
    evalExpr env (.div (.var rA) (.const 2)) = (valOfNat (a / 2), 5 * (valOfNat a).bitLen + 4) := by
  have h2a : (2 : ℤ).natAbs = 2 := rfl
  have h2 : (2 : ℕ).size = 2 := by decide
  simp only [evalExpr, hA, valOfNat, Val.bitLen_int, Int.natAbs_natCast, h2a, h2]
  exact Prod.ext (congrArg Val.int (by omega)) (by omega)

lemma evalExpr_mod_two (env : ℕ → Val) (rA : ℕ) {a : ℕ} (hA : env rA = valOfNat a) :
    evalExpr env (.mod (.var rA) (.const 2)) = (valOfNat (a % 2), 5 * (valOfNat a).bitLen + 4) := by
  have h2a : (2 : ℤ).natAbs = 2 := rfl
  have h2 : (2 : ℕ).size = 2 := by decide
  simp only [evalExpr, hA, valOfNat, Val.bitLen_int, Int.natAbs_natCast, h2a, h2]
  exact Prod.ext (congrArg Val.int (by omega)) (by omega)

lemma valOfNat_mod_two (a : ℕ) : valOfNat (a % 2) = valOfBool (decide (a % 2 = 1)) := by
  by_cases h : a % 2 = 1
  · simp [valOfNat, valOfBool, h]
  · have h0 : a % 2 = 0 := by omega
    simp [valOfNat, valOfBool, h0]

lemma valOfBool_eq_valOfNat (b : Bool) : valOfBool b = valOfNat (if b then 1 else 0) := by
  cases b <;> rfl

lemma evalExpr_get (env : ℕ → Val) (rA rI : ℕ) {xs : List Val} {i : ℕ}
    (hA : env rA = .arr xs) (hI : env rI = valOfNat i) :
    evalExpr env (.get (.var rA) (.var rI)) =
      (xs.getD i (.int 0), 2 * (Val.arr xs).bitLen + 2 * (valOfNat i).bitLen) := by
  simp only [evalExpr, hA, hI, valOfNat, Int.toNat_natCast]
  refine Prod.ext rfl (by omega)

lemma evalExpr_set (env : ℕ → Val) (rA rI rV : ℕ) {xs : List Val} {i : ℕ} {v : Val}
    (hA : env rA = .arr xs) (hI : env rI = valOfNat i) (hV : env rV = v) :
    evalExpr env (.set (.var rA) (.var rI) (.var rV)) =
      (.arr (xs.set i v), 2 * (Val.arr xs).bitLen + 2 * (valOfNat i).bitLen + 2 * v.bitLen) := by
  simp only [evalExpr, hA, hI, hV, valOfNat, Int.toNat_natCast]
  refine Prod.ext rfl (by omega)

lemma evalExpr_set_const1 (env : ℕ → Val) (rA rI : ℕ) {xs : List Val} {i : ℕ}
    (hA : env rA = .arr xs) (hI : env rI = valOfNat i) :
    evalExpr env (.set (.var rA) (.var rI) (.const 1)) =
      (.arr (xs.set i (valOfBool true)), 2 * (Val.arr xs).bitLen + 2 * (valOfNat i).bitLen + 6) := by
  have h1 : (1 : ℕ).size = 1 := by decide
  simp only [evalExpr, hA, hI, valOfNat, valOfBool, Val.bitLen_int, Int.natAbs_one, h1,
    Int.toNat_natCast, ↓reduceIte]
  refine Prod.ext rfl (by omega)

lemma evalExpr_push_var (env : ℕ → Val) (rA rV : ℕ) {xs : List Val} {v : Val}
    (hA : env rA = .arr xs) (hV : env rV = v) :
    evalExpr env (.push (.var rA) (.var rV)) =
      (.arr (xs ++ [v]), 2 * (Val.arr xs).bitLen + 2 * v.bitLen) := by
  simp only [evalExpr, hA, hV]
  refine Prod.ext rfl (by omega)

lemma evalExpr_push_const (env : ℕ → Val) (rA : ℕ) (v : Expr) {xs : List Val} {val : Val} {cv : ℕ}
    (hA : env rA = .arr xs) (hv : evalExpr env v = (val, cv)) :
    evalExpr env (.push (.var rA) v) =
      (.arr (xs ++ [val]), 2 * (Val.arr xs).bitLen + cv + val.bitLen) := by
  simp only [evalExpr, hA, hv]
  refine Prod.ext rfl (by omega)

lemma evalExpr_len (env : ℕ → Val) (rA : ℕ) {xs : List Val} (hA : env rA = .arr xs) :
    evalExpr env (.len (.var rA)) = (valOfNat xs.length, 2 * (Val.arr xs).bitLen) := by
  simp only [evalExpr, hA, valOfNat]
  refine Prod.ext rfl (by omega)

lemma evalExpr_shiftL_one (env : ℕ → Val) (rK : ℕ) {k : ℕ} (hK : env rK = valOfNat k) :
    evalExpr env (.shiftL (.const 1) (.var rK)) =
      (valOfNat (2 ^ k), (valOfNat k).bitLen + k + 7) := by
  have h1 : (1 : ℕ).size = 1 := by decide
  simp only [evalExpr, hK, valOfNat, Val.bitLen_int, Int.natAbs_one, Int.natAbs_natCast,
    Int.toNat_natCast, h1, one_mul]
  exact Prod.ext (congrArg Val.int (by push_cast; rfl)) (by omega)

lemma evalExpr_eLt_nat (env : ℕ → Val) (rI rN : ℕ) {i n : ℕ}
    (hI : env rI = valOfNat i) (hN : env rN = valOfNat n) :
    (evalExpr env (eLt (.var rI) (.var rN))).1.toBool = decide (i < n) ∧
    (evalExpr env (eLt (.var rI) (.var rN))).2 =
      2 * i.size + (i + 1).size + 2 * n.size + 16 := by
  have h1 : (1 : ℕ).size = 1 := by decide
  have hle : ((i : ℤ) + 1 ≤ (n : ℤ)) ↔ i < n := by omega
  have hadd : ((i : ℤ) + 1).natAbs = i + 1 := by omega
  simp only [eLt, evalExpr, hI, hN, valOfNat, Val.bitLen_int, Int.natAbs_natCast,
    Int.natAbs_one, h1, hadd, hle]
  refine ⟨?_, by omega⟩
  split_ifs with h <;> simp [h]

lemma evalExpr_eLt_nat_cost_le (env : ℕ → Val) (rI rN : ℕ) {i n : ℕ}
    (hI : env rI = valOfNat i) (hN : env rN = valOfNat n) (hin : i ≤ n) :
    (evalExpr env (eLt (.var rI) (.var rN))).2 ≤ 5 * n.size + 17 := by
  rw [(evalExpr_eLt_nat env rI rN hI hN).2]
  have hs1 := nat_size_mono' hin
  have hs2 := nat_size_succ_le i
  omega

lemma evalExpr_one_le_nat (env : ℕ → Val) (rT : ℕ) {t : ℕ} (hT : env rT = valOfNat t) :
    (evalExpr env (.le (.const 1) (.var rT))).1.toBool = decide (1 ≤ t) ∧
    (evalExpr env (.le (.const 1) (.var rT))).2 = 2 * (valOfNat t).bitLen + 6 := by
  have h1 : (1 : ℕ).size = 1 := by decide
  have hle : ((1 : ℤ) ≤ (t : ℤ)) ↔ 1 ≤ t := by omega
  simp only [evalExpr, hT, valOfNat, Val.bitLen_int, Int.natAbs_one, Int.natAbs_natCast, h1, hle]
  refine ⟨?_, by omega⟩
  split_ifs with h <;> simp [h]

lemma evalExpr_eEq0_get_bits (env : ℕ → Val) (rA rI : ℕ) {n i : ℕ} {f : Fin n → Bool}
    (hA : env rA = valOfBits f) (hI : env rI = valOfNat i) (hi : i < n) :
    (evalExpr env (eEq0 (.get (.var rA) (.var rI)))).1.toBool = !f ⟨i, hi⟩ ∧
    (evalExpr env (eEq0 (.get (.var rA) (.var rI)))).2 ≤
      2 * (valOfBits f).bitLen + 2 * (valOfNat i).bitLen + 10 := by
  have hget := evalExpr_get env rA rI (by rw [hA, valOfBits_eq_arr]) hI
  rw [valOfBits_getD f i hi, ← valOfBits_eq_arr] at hget
  unfold eEq0
  rw [evalExpr, hget, evalExpr_const_zero]
  dsimp only
  have hb := bitLen_valOfBool_le (f ⟨i, hi⟩)
  have h0 : (valOfNat 0).bitLen = 2 := by simp [valOfNat]
  rw [h0]
  refine ⟨?_, by omega⟩
  cases h : f ⟨i, hi⟩ <;> simp [valOfBool, valOfNat]

/-! ### Reusable `BitWhile` array initialisers (`progReplicateConst`, `progRange`, `progInvertPerm`) -/

/-- Build an array of `env rLen` copies of a constant expression `v` in `rOut`, using `rIdx`
as loop counter. -/
def progReplicateConst (rLen rOut rIdx : ℕ) (v : Expr) : DetProg :=
  .seq (seqAssigns [(rOut, .emptyArr), (rIdx, .const 0)])
    (.while (eLt (.var rIdx) (.var rLen))
      (seqAssigns [(rOut, .push (.var rOut) v),
                   (rIdx, .add (.var rIdx) (.const 1))]))

lemma progReplicateConst_mods (rLen rOut rIdx : ℕ) (v : Expr) :
    (progReplicateConst rLen rOut rIdx v).mods ⊆ {rOut, rIdx} := by
  intro r hr
  simp only [progReplicateConst, seqAssigns, Stmt.mods, Finset.mem_union,
    Finset.mem_singleton, Finset.mem_insert] at hr ⊢
  tauto

theorem progReplicateConst_spec (rLen rOut rIdx : ℕ) (v : Expr) (val : Val) (cv : ℕ)
    (hdisj1 : rOut ≠ rLen) (hdisj2 : rIdx ≠ rLen) (hdisj3 : rIdx ≠ rOut)
    (hv : ∀ env, evalExpr env v = (val, cv)) (n : ℕ) :
    DetSpec (progReplicateConst rLen rOut rIdx v)
      (fun env => env rLen = valOfNat n)
      (fun _ env' => env' rOut = .arr (List.replicate n val) ∧ env' rIdx = valOfNat n)
      (fun _ => n * (2 * (n * (1 + val.bitLen)) + 7 * n.size + cv + val.bitLen + 35) +
        (5 * n.size + 25)) := by
  set Inv : (ℕ → Val) → Prop := fun env =>
    env rLen = valOfNat n ∧
    ∃ i ≤ n, env rIdx = valOfNat i ∧ env rOut = .arr (List.replicate i val)
  set V : (ℕ → Val) → ℕ := fun env =>
    match natOfVal (env rIdx) with
    | some i => n - i
    | none => 0
  have hStepEval : ∀ env i, env rIdx = valOfNat i → env rOut = .arr (List.replicate i val) →
      evalAssigns env [(rOut, .push (.var rOut) v), (rIdx, .add (.var rIdx) (.const 1))] =
        (envSet (envSet env rOut (.arr (List.replicate (i + 1) val))) rIdx (valOfNat (i + 1)),
         1 + (2 * (Val.arr (List.replicate i val)).bitLen + cv + val.bitLen) +
           (2 * (valOfNat i).bitLen + 6)) := by
    intro env i hI hO
    have hp := evalExpr_push_const env rOut v hO (hv env)
    rw [← List.replicate_succ'] at hp
    rw [evalAssigns_cons_eq hp,
      evalAssigns_singleton_eq (evalExpr_add_one _ rIdx (by rw [envSet_ne _ hdisj3, hI]))]
  have hLoop := detSpec_while_uniform (eLt (.var rIdx) (.var rLen))
    (seqAssigns [(rOut, .push (.var rOut) v), (rIdx, .add (.var rIdx) (.const 1))])
    Inv V
    (fun env => (evalAssigns env
      [(rOut, .push (.var rOut) v), (rIdx, .add (.var rIdx) (.const 1))]).2)
    (2 * (n * (1 + val.bitLen)) + 7 * n.size + cv + val.bitLen + 35)
    (5 * n.size + 17)
    (detSpec_weaken (detSpec_seqAssigns _ _) (fun _ _ => trivial) (by
      rintro env env' ⟨⟨hL, i, hi, hI, hO⟩, hcond⟩ rfl _
      have hlt : i < n := by
        rw [(evalExpr_eLt_nat env rIdx rLen hI hL).1] at hcond
        exact of_decide_eq_true hcond
      rw [hStepEval env i hI hO]
      refine ⟨⟨by simp [envSet_ne _ hdisj2.symm, envSet_ne _ hdisj1.symm, hL],
        i + 1, by omega, by simp, by simp [envSet_ne _ hdisj3.symm]⟩, ?_⟩
      simp only [V, envSet_self, hI, natOfVal_valOfNat]
      omega)
      (fun _ _ => le_rfl))
    (by
      rintro env ⟨hL, i, hi, hI, hO⟩ _
      have hguard := evalExpr_eLt_nat_cost_le env rIdx rLen hI hL hi
      have hsi := nat_size_mono' hi
      have hbl : (Val.arr (List.replicate i val)).bitLen ≤ 1 + n * (1 + val.bitLen) := by
        rw [bitLen_replicate_val]
        have := Nat.mul_le_mul_right (1 + val.bitLen) hi
        omega
      rw [hStepEval env i hI hO]
      simp only [bitLen_valOfNat]
      omega)
    (by
      rintro env ⟨hL, i, hi, hI, _⟩ _
      exact evalExpr_eLt_nat_cost_le env rIdx rLen hI hL hi)
  refine detSpec_seq (detSpec_seqAssigns [(rOut, .emptyArr), (rIdx, .const 0)] _) hLoop ?_ ?_ ?_
  · rintro env env₁ hL rfl _
    rw [evalAssigns_cons_eq (evalExpr_emptyArr env), evalAssigns_singleton_eq (evalExpr_const_zero _)]
    exact ⟨by simp [envSet_ne _ hdisj2.symm, envSet_ne _ hdisj1.symm, hL],
      0, Nat.zero_le n, by simp, by simp [envSet_ne _ hdisj3.symm]⟩
  · rintro env env₁ env₂ _ _ ⟨⟨hL, i, hi, hI, hO⟩, hcond⟩ _ _
    have hnlt : ¬ i < n := by
      rw [(evalExpr_eLt_nat env₂ rIdx rLen hI hL).1] at hcond
      exact of_decide_eq_false hcond
    have hin : i = n := by omega
    subst hin
    exact ⟨hO, hI⟩
  · rintro env env₁ _ rfl _
    rw [evalAssigns_cons_eq (evalExpr_emptyArr env), evalAssigns_singleton_eq (evalExpr_const_zero _)]
    simp only [V, envSet_self, natOfVal_valOfNat, Nat.sub_zero]
    omega

/-- Build the identity array `[0, 1, …, n - 1]` in `rOut`, using `rIdx` as counter. -/
def progRange (rLen rOut rIdx : ℕ) : DetProg :=
  .seq (seqAssigns [(rOut, .emptyArr), (rIdx, .const 0)])
    (.while (eLt (.var rIdx) (.var rLen))
      (seqAssigns [(rOut, .push (.var rOut) (.var rIdx)),
                   (rIdx, .add (.var rIdx) (.const 1))]))

lemma progRange_mods (rLen rOut rIdx : ℕ) :
    (progRange rLen rOut rIdx).mods ⊆ {rOut, rIdx} := by
  intro r hr
  simp only [progRange, seqAssigns, Stmt.mods, Finset.mem_union,
    Finset.mem_singleton, Finset.mem_insert] at hr ⊢
  tauto

theorem progRange_spec (rLen rOut rIdx : ℕ)
    (hdisj1 : rOut ≠ rLen) (hdisj2 : rIdx ≠ rLen) (hdisj3 : rIdx ≠ rOut) (n : ℕ) :
    DetSpec (progRange rLen rOut rIdx)
      (fun env => env rLen = valOfNat n)
      (fun _ env' => env' rOut = valOfFinNat (fun i : Fin n => i) ∧ env' rIdx = valOfNat n)
      (fun _ => n * (2 * (n * (n.size + 3)) + 9 * n.size + 40) + (5 * n.size + 25)) := by
  set Inv : (ℕ → Val) → Prop := fun env =>
    env rLen = valOfNat n ∧
    ∃ i ≤ n, env rIdx = valOfNat i ∧ env rOut = .arr ((List.range i).map valOfNat)
  set V : (ℕ → Val) → ℕ := fun env =>
    match natOfVal (env rIdx) with
    | some i => n - i
    | none => 0
  have hStepEval : ∀ env i, env rIdx = valOfNat i →
      env rOut = .arr ((List.range i).map valOfNat) →
      evalAssigns env [(rOut, .push (.var rOut) (.var rIdx)), (rIdx, .add (.var rIdx) (.const 1))] =
        (envSet (envSet env rOut (.arr ((List.range (i + 1)).map valOfNat))) rIdx (valOfNat (i + 1)),
         1 + (2 * (Val.arr ((List.range i).map valOfNat)).bitLen + 2 * (valOfNat i).bitLen) +
           (2 * (valOfNat i).bitLen + 6)) := by
    intro env i hI hO
    have hp := evalExpr_push_var env rOut rIdx hO hI
    rw [show (List.range i).map valOfNat ++ [valOfNat i] = (List.range (i + 1)).map valOfNat by
        simp [List.range_succ]] at hp
    rw [evalAssigns_cons_eq hp,
      evalAssigns_singleton_eq (evalExpr_add_one _ rIdx (by rw [envSet_ne _ hdisj3, hI]))]
  have hLoop := detSpec_while_uniform (eLt (.var rIdx) (.var rLen))
    (seqAssigns [(rOut, .push (.var rOut) (.var rIdx)), (rIdx, .add (.var rIdx) (.const 1))])
    Inv V
    (fun env => (evalAssigns env
      [(rOut, .push (.var rOut) (.var rIdx)), (rIdx, .add (.var rIdx) (.const 1))]).2)
    (2 * (n * (n.size + 3)) + 9 * n.size + 40)
    (5 * n.size + 17)
    (detSpec_weaken (detSpec_seqAssigns _ _) (fun _ _ => trivial) (by
      rintro env env' ⟨⟨hL, i, hi, hI, hO⟩, hcond⟩ rfl _
      have hlt : i < n := by
        rw [(evalExpr_eLt_nat env rIdx rLen hI hL).1] at hcond
        exact of_decide_eq_true hcond
      rw [hStepEval env i hI hO]
      refine ⟨⟨by simp [envSet_ne _ hdisj2.symm, envSet_ne _ hdisj1.symm, hL],
        i + 1, by omega, by simp, by simp [envSet_ne _ hdisj3.symm]⟩, ?_⟩
      simp only [V, envSet_self, hI, natOfVal_valOfNat]
      omega)
      (fun _ _ => le_rfl))
    (by
      rintro env ⟨hL, i, hi, hI, hO⟩ _
      have hguard := evalExpr_eLt_nat_cost_le env rIdx rLen hI hL hi
      have hsi := nat_size_mono' hi
      have hbl := bitLen_range_nat_le i n hi
      rw [hStepEval env i hI hO]
      simp only [bitLen_valOfNat]
      omega)
    (by
      rintro env ⟨hL, i, hi, hI, _⟩ _
      exact evalExpr_eLt_nat_cost_le env rIdx rLen hI hL hi)
  refine detSpec_seq (detSpec_seqAssigns [(rOut, .emptyArr), (rIdx, .const 0)] _) hLoop ?_ ?_ ?_
  · rintro env env₁ hL rfl _
    rw [evalAssigns_cons_eq (evalExpr_emptyArr env), evalAssigns_singleton_eq (evalExpr_const_zero _)]
    exact ⟨by simp [envSet_ne _ hdisj2.symm, envSet_ne _ hdisj1.symm, hL],
      0, Nat.zero_le n, by simp, by simp [envSet_ne _ hdisj3.symm]⟩
  · rintro env env₁ env₂ _ _ ⟨⟨hL, i, hi, hI, hO⟩, hcond⟩ _ _
    have hnlt : ¬ i < n := by
      rw [(evalExpr_eLt_nat env₂ rIdx rLen hI hL).1] at hcond
      exact of_decide_eq_false hcond
    have hin : i = n := by omega
    subst hin
    refine ⟨?_, hI⟩
    rw [hO, list_range_map_eq_ofFn, valOfFinNat_eq_arr]
  · rintro env env₁ _ rfl _
    rw [evalAssigns_cons_eq (evalExpr_emptyArr env), evalAssigns_singleton_eq (evalExpr_const_zero _)]
    simp only [V, envSet_self, natOfVal_valOfNat, Nat.sub_zero]
    omega

/-- Invert a permutation array `σ` of `Fin n` (given `n` in `rN`, `σ` in `rSig`) into `rOut`.
Modifies only `rOut` and `base, base + 1`. -/
def progInvertPerm (rN rSig rOut base : ℕ) : DetProg :=
  .seq (progReplicateConst rN rOut base (.const 0))
    (.seq (.assign base (.const 0))
      (.while (eLt (.var base) (.var rN))
        (seqAssigns
          [(base + 1, .get (.var rSig) (.var base)),
           (rOut, .set (.var rOut) (.var (base + 1)) (.var base)),
           (base, .add (.var base) (.const 1))])))

lemma progInvertPerm_mods (rN rSig rOut base : ℕ) :
    (progInvertPerm rN rSig rOut base).mods ⊆ insert rOut (Finset.Ico base (base + 2)) := by
  intro r hr
  simp only [progInvertPerm, progReplicateConst, seqAssigns, Stmt.mods, Finset.mem_union,
    Finset.mem_singleton, Finset.mem_insert, Finset.mem_Ico] at hr ⊢
  omega

theorem progInvertPerm_spec (rN rSig rOut base : ℕ)
    (hN : rN < base) (hSig : rSig < base) (hOut : rOut < base)
    (hOutN : rOut ≠ rN) (hOutSig : rOut ≠ rSig)
    {n : ℕ} (π : Equiv.Perm (Fin n)) :
    DetSpec (progInvertPerm rN rSig rOut base)
      (fun env => env rN = valOfNat n ∧ env rSig = valOfFinNat (fun x => π x))
      (fun _ env' => env' rOut = valOfFinNat (fun y => π.symm y))
      (fun _ => 2 * n * (4 * (n * (n.size + 3)) + 15 * n.size + 60) + 15 * n.size + 80) := by
  set partialInv : ℕ → Fin n → ℕ := fun i y => if (π.symm y).1 < i then (π.symm y).1 else 0
  set Inv : (ℕ → Val) → Prop := fun env =>
    env rN = valOfNat n ∧ env rSig = valOfFinNat (fun x => π x) ∧
    ∃ i ≤ n, env base = valOfNat i ∧ env rOut = valOfFinVec valOfNat (partialInv i)
  set V : (ℕ → Val) → ℕ := fun env =>
    match natOfVal (env base) with
    | some i => n - i
    | none => 0
  have hbl_pInv : ∀ i, (valOfFinVec valOfNat (partialInv i)).bitLen ≤ 1 + n * (n.size + 3) := by
    intro i
    have h := bitLen_valOfFinVec_le (enc := valOfNat) (f := partialInv i) (B := n.size + 2)
      (fun y => by
        simp only [bitLen_valOfNat, partialInv]
        split_ifs
        · have := nat_size_mono' (le_of_lt (π.symm y).2); omega
        · simp)
    simpa only [show 1 + (n.size + 2) = n.size + 3 by omega] using h
  have hStepEval : ∀ env i (hlt : i < n),
      env rSig = valOfFinNat (fun x => π x) → env base = valOfNat i →
      env rOut = valOfFinVec valOfNat (partialInv i) →
      let y := π ⟨i, hlt⟩
      let e1 := envSet env (base + 1) (valOfNat y.1)
      let e2 := envSet e1 rOut (valOfFinVec valOfNat (partialInv (i + 1)))
      evalAssigns env
        [(base + 1, .get (.var rSig) (.var base)),
         (rOut, .set (.var rOut) (.var (base + 1)) (.var base)),
         (base, .add (.var base) (.const 1))] =
      (envSet e2 base (valOfNat (i + 1)),
       2 + (2 * (valOfFinNat (fun x => π x)).bitLen + 2 * (valOfNat i).bitLen) +
         (2 * (valOfFinVec valOfNat (partialInv i)).bitLen +
           2 * (valOfNat y.1).bitLen + 2 * (valOfNat i).bitLen) +
         (2 * (valOfNat i).bitLen + 6)) := by
    intro env i hlt hLS hI hO
    have hget := evalExpr_get env rSig base (by rw [hLS, valOfFinNat_eq_arr]) hI
    rw [valOfFinNat_getD (fun x => π x) i hlt, ← valOfFinNat_eq_arr] at hget
    have hsetEq : ((List.ofFn (partialInv i)).map valOfNat).set (π ⟨i, hlt⟩).1 (valOfNat i) =
        (List.ofFn (partialInv (i + 1))).map valOfNat := by
      rw [valOfFinVec_set valOfNat (partialInv i) (π ⟨i, hlt⟩) i]
      congr 2
      funext y
      simp only [Function.update, partialInv]
      by_cases hy : y = π ⟨i, hlt⟩
      · subst hy; simp
      · have hne_sym : (π.symm y).1 ≠ i := fun h =>
          hy (by rw [← (Fin.ext h : π.symm y = ⟨i, hlt⟩), Equiv.apply_symm_apply])
        have hiff : ((π.symm y).1 < i + 1) ↔ ((π.symm y).1 < i) := by omega
        simp [hy, hiff]
    have hset := evalExpr_set (envSet env (base + 1) (valOfNat (π ⟨i, hlt⟩).1)) rOut (base + 1) base
      (by rw [envSet_ne _ (by omega : rOut ≠ base + 1), hO]; rfl)
      (by rw [envSet_self])
      (by rw [envSet_ne _ (by omega : base ≠ base + 1), hI])
    rw [hsetEq] at hset
    change evalExpr _ _ =
      (valOfFinVec valOfNat (partialInv (i + 1)),
       2 * (valOfFinVec valOfNat (partialInv i)).bitLen + 2 * (valOfNat (π ⟨i, hlt⟩).1).bitLen +
         2 * (valOfNat i).bitLen) at hset
    have hadd := evalExpr_add_one
      (envSet (envSet env (base + 1) (valOfNat (π ⟨i, hlt⟩).1)) rOut
        (valOfFinVec valOfNat (partialInv (i + 1)))) base
      (by rw [envSet_ne _ (by omega : base ≠ rOut), envSet_ne _ (by omega : base ≠ base + 1), hI])
    rw [evalAssigns_cons_eq hget, evalAssigns_cons_eq hset, evalAssigns_singleton_eq hadd]
    have hη : (valOfFinNat fun x => π x).bitLen = (valOfFinNat ⇑π).bitLen := rfl
    exact Prod.ext rfl (by omega)
  have hLoop := detSpec_while_uniform (eLt (.var base) (.var rN))
    (seqAssigns
      [(base + 1, .get (.var rSig) (.var base)),
       (rOut, .set (.var rOut) (.var (base + 1)) (.var base)),
       (base, .add (.var base) (.const 1))])
    Inv V
    (fun env => (evalAssigns env
      [(base + 1, .get (.var rSig) (.var base)),
       (rOut, .set (.var rOut) (.var (base + 1)) (.var base)),
       (base, .add (.var base) (.const 1))]).2)
    (4 * (n * (n.size + 3)) + 15 * n.size + 60)
    (5 * n.size + 17)
    (detSpec_weaken (detSpec_seqAssigns _ _) (fun _ _ => trivial) (by
      rintro env env' ⟨⟨hLN, hLS, i, hi, hI, hO⟩, hcond⟩ rfl _
      have hlt : i < n := by
        rw [(evalExpr_eLt_nat env base rN hI hLN).1] at hcond
        exact of_decide_eq_true hcond
      rw [hStepEval env i hlt hLS hI hO]
      refine ⟨⟨by simp [envSet_ne _ (by omega : rN ≠ base), envSet_ne _ hOutN.symm,
            envSet_ne _ (by omega : rN ≠ base + 1), hLN],
          by simp [envSet_ne _ (by omega : rSig ≠ base), envSet_ne _ hOutSig.symm,
            envSet_ne _ (by omega : rSig ≠ base + 1), hLS],
          i + 1, by omega, by simp,
          by simp [envSet_ne _ (by omega : rOut ≠ base)]⟩, ?_⟩
      simp only [V, envSet_self, hI, natOfVal_valOfNat]
      omega)
      (fun _ _ => le_rfl))
    (by
      rintro env ⟨hLN, hLS, i, hi, hI, hO⟩ hcond
      have hlt : i < n := by
        rw [(evalExpr_eLt_nat env base rN hI hLN).1] at hcond
        exact of_decide_eq_true hcond
      have hguard := evalExpr_eLt_nat_cost_le env base rN hI hLN hi
      have hsi := nat_size_mono' hi
      have hsy := nat_size_mono' (le_of_lt (π ⟨i, hlt⟩).2)
      have hblS := bitLen_valOfFinNat_le (fun x => π x)
      have hblO := hbl_pInv i
      rw [hStepEval env i hlt hLS hI hO]
      simp only [bitLen_valOfNat]
      omega)
    (by
      rintro env ⟨hLN, _, i, hi, hI, _⟩ _
      exact evalExpr_eLt_nat_cost_le env base rN hI hLN hi)
  have hRep := detSpec_weaken
    (progReplicateConst_spec rN rOut base (.const 0) (.int 0) 2 hOutN (by omega)
      (by omega) (fun _ => evalExpr_const_zero _) n)
    (Pre' := fun env => env rN = valOfNat n ∧ env rSig = valOfFinNat (fun x => π x))
    (fun _ h => h.1) (fun _ _ _ hp _ => hp) (fun _ _ => le_rfl)
  have hStep2 := detSpec_seq
    (detSpec_assign base (.const 0)
      (fun env => env rN = valOfNat n ∧ env rSig = valOfFinNat (fun x => π x) ∧
        env rOut = .arr (List.replicate n (.int 0))))
    hLoop
    (Post := fun _ env' => env' rOut = valOfFinNat (fun y => π.symm y))
    (B := fun _ => 1 + 2 + (n * (4 * (n * (n.size + 3)) + 15 * n.size + 60) + (5 * n.size + 17)))
    (fun env env₁ ⟨hLN, hLS, hO₁⟩ hp₁ _ => by
      subst hp₁
      rw [evalExpr_const_zero]
      refine ⟨by simp [envSet_ne _ (by omega : rN ≠ base), hLN],
        by simp [envSet_ne _ (by omega : rSig ≠ base), hLS],
        0, Nat.zero_le n, by simp, ?_⟩
      rw [envSet_ne _ (by omega : rOut ≠ base), hO₁]
      simp only [valOfFinVec, valOfList]
      congr 1
      refine List.ext_getElem (by simp) fun i hi₁ hi₂ => ?_
      simp [partialInv, valOfNat])
    (fun env env₁ env₂ _ _ ⟨⟨hLN, _, i, hi, hI, hO⟩, hcond⟩ _ _ => by
      have hnlt : ¬ i < n := by
        rw [(evalExpr_eLt_nat env₂ base rN hI hLN).1] at hcond
        exact of_decide_eq_false hcond
      have hin : i = n := by omega
      subst hin
      rw [hO]
      simp only [valOfFinNat, valOfFinVec, valOfList]
      congr 1
      refine List.ext_getElem (by simp) fun j hj₁ hj₂ => ?_
      simp [partialInv])
    (fun env env₁ _ hp₁ _ => by
      subst hp₁
      rw [evalExpr_const_zero]
      simp only [V, envSet_self, natOfVal_valOfNat, Nat.sub_zero]
      omega)
  refine detSpec_seq hRep hStep2 ?_ (fun _ _ _ _ _ hp _ _ => hp) ?_
  · rintro env env₁ ⟨hLN, hLS⟩ ⟨hO₁, _⟩ hfr₁
    have hN₁ : env₁ rN = valOfNat n := by
      have hnot : rN ∉ (progReplicateConst rN rOut base (.const 0)).mods := fun hm => by
        have := progReplicateConst_mods rN rOut base (.const 0) hm
        simp only [Finset.mem_insert, Finset.mem_singleton] at this; omega
      rw [hfr₁ rN hnot, hLN]
    have hS₁ : env₁ rSig = valOfFinNat (fun x => π x) := by
      have hnot : rSig ∉ (progReplicateConst rN rOut base (.const 0)).mods := fun hm => by
        have := progReplicateConst_mods rN rOut base (.const 0) hm
        simp only [Finset.mem_insert, Finset.mem_singleton] at this; omega
      rw [hfr₁ rSig hnot, hLS]
    exact ⟨hN₁, hS₁, hO₁⟩
  · rintro env env₁ _ _ _
    simp only [Val.bitLen_int, Int.natAbs_zero, Nat.size_zero]
    have h1 : n * (n * 3) ≤ n * (n * (n.size + 3)) :=
      Nat.mul_le_mul_left n (Nat.mul_le_mul_left n (Nat.le_add_left 3 n.size))
    nlinarith

/-! ### Subroutine A: `progEnSet` -/

/-- Deterministic `BitWhile` program computing the `R`-bit enable array `en r = decide (∃ j, ℓ j = r)`
from `R` in `rR` and `ℓ : Fin h → Fin R` in `rEll`, storing the result in `rOut`.
Modifies only `rOut` and `base, base + 1, base + 2`. -/
def progEnSet (rR rEll rOut base : ℕ) : DetProg :=
  .seq (progReplicateConst rR rOut (base + 1) (.const 0))
    (.seq (seqAssigns [(base, .len (.var rEll)), (base + 1, .const 0)])
      (.while (eLt (.var (base + 1)) (.var base))
        (seqAssigns
          [(base + 2, .get (.var rEll) (.var (base + 1))),
           (rOut, .set (.var rOut) (.var (base + 2)) (.const 1)),
           (base + 1, .add (.var (base + 1)) (.const 1))])))

lemma progEnSet_mods (rR rEll rOut base : ℕ) :
    (progEnSet rR rEll rOut base).mods ⊆ insert rOut (Finset.Ico base (base + 3)) := by
  intro r hr
  simp only [progEnSet, progReplicateConst, seqAssigns, Stmt.mods, Finset.mem_union,
    Finset.mem_singleton, Finset.mem_insert, Finset.mem_Ico] at hr ⊢
  omega

/-- Exact `DetSpec` for `progEnSet` (no `h ≤ R` restriction needed). -/
theorem progEnSet_spec_raw (rR rEll rOut base : ℕ)
    (hR : rR < base) (hEll : rEll < base) (hOut : rOut < base)
    (hOutR : rOut ≠ rR) (hOutEll : rOut ≠ rEll)
    {R h : ℕ} (ℓ : Fin h → Fin R) :
    DetSpec (progEnSet rR rEll rOut base)
      (fun env => env rR = valOfNat R ∧ env rEll = valOfFinNat ℓ)
      (fun _ env' => env' rOut = valOfBits (fun r : Fin R => decide (∃ j : Fin h, ℓ j = r)))
      (fun _ =>
        R * (6 * R + 7 * R.size + 39) +
        h * (2 * (h * (R.size + 3)) + 8 * R + 9 * h.size + 2 * R.size + 52) +
        2 * (h * (R.size + 3)) + 5 * R.size + 5 * h.size + 65) := by
  set enUpTo : ℕ → Fin R → Bool := fun i r => decide (∃ j : Fin h, j.1 < i ∧ ℓ j = r)
  set Inv : (ℕ → Val) → Prop := fun env =>
    env rR = valOfNat R ∧ env rEll = valOfFinNat ℓ ∧ env base = valOfNat h ∧
    ∃ i ≤ h, env (base + 1) = valOfNat i ∧ env rOut = valOfBits (enUpTo i)
  set V : (ℕ → Val) → ℕ := fun env =>
    match natOfVal (env (base + 1)) with
    | some i => h - i
    | none => 0
  have hStepEval : ∀ env i (hlt : i < h),
      env rEll = valOfFinNat ℓ → env (base + 1) = valOfNat i →
      env rOut = valOfBits (enUpTo i) →
      let r := ℓ ⟨i, hlt⟩
      let e1 := envSet env (base + 2) (valOfNat r.1)
      let e2 := envSet e1 rOut (valOfBits (enUpTo (i + 1)))
      evalAssigns env
        [(base + 2, .get (.var rEll) (.var (base + 1))),
         (rOut, .set (.var rOut) (.var (base + 2)) (.const 1)),
         (base + 1, .add (.var (base + 1)) (.const 1))] =
      (envSet e2 (base + 1) (valOfNat (i + 1)),
       2 + (2 * (valOfFinNat ℓ).bitLen + 2 * (valOfNat i).bitLen) +
         (2 * (valOfBits (enUpTo i)).bitLen + 2 * (valOfNat r.1).bitLen + 6) +
         (2 * (valOfNat i).bitLen + 6)) := by
    intro env i hlt hLE hI hO
    have hget := evalExpr_get env rEll (base + 1) (by rw [hLE, valOfFinNat_eq_arr]) hI
    rw [valOfFinNat_getD ℓ i hlt, ← valOfFinNat_eq_arr] at hget
    have hsetEq : (List.ofFn fun r : Fin R => valOfBool (enUpTo i r)).set (ℓ ⟨i, hlt⟩).1
        (valOfBool true) = List.ofFn fun r : Fin R => valOfBool (enUpTo (i + 1) r) := by
      rw [valOfBits_set (enUpTo i) (ℓ ⟨i, hlt⟩) true]
      congr 1
      funext r
      congr 1
      by_cases hr : r = ℓ ⟨i, hlt⟩
      · subst hr
        rw [Function.update_self]
        symm; simp only [enUpTo, decide_eq_true_eq]
        exact ⟨⟨i, hlt⟩, Nat.lt_succ_self i, rfl⟩
      · rw [Function.update_of_ne hr]
        simp only [enUpTo]
        apply decide_eq_decide.mpr
        constructor
        · rintro ⟨j, hj, hlj⟩; exact ⟨j, Nat.lt_succ_of_lt hj, hlj⟩
        · rintro ⟨j, hj, hlj⟩
          rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hjl | hje
          · exact ⟨j, hjl, hlj⟩
          · exact absurd ((Fin.ext hje : j = (⟨i, hlt⟩ : Fin h)) ▸ hlj).symm hr
    have hset := evalExpr_set_const1 (envSet env (base + 2) (valOfNat (ℓ ⟨i, hlt⟩).1))
      rOut (base + 2)
      (by rw [envSet_ne _ (by omega : rOut ≠ base + 2), hO, valOfBits_eq_arr])
      (by rw [envSet_self])
    rw [hsetEq, ← valOfBits_eq_arr, ← valOfBits_eq_arr] at hset
    have hadd := evalExpr_add_one
      (envSet (envSet env (base + 2) (valOfNat (ℓ ⟨i, hlt⟩).1)) rOut (valOfBits (enUpTo (i + 1))))
      (base + 1)
      (by rw [envSet_ne _ (by omega : base + 1 ≠ rOut),
          envSet_ne _ (by omega : base + 1 ≠ base + 2), hI])
    rw [evalAssigns_cons_eq hget, evalAssigns_cons_eq hset, evalAssigns_singleton_eq hadd]
    exact Prod.ext rfl (by omega)
  have hLoop := detSpec_while_uniform (eLt (.var (base + 1)) (.var base))
    (seqAssigns
      [(base + 2, .get (.var rEll) (.var (base + 1))),
       (rOut, .set (.var rOut) (.var (base + 2)) (.const 1)),
       (base + 1, .add (.var (base + 1)) (.const 1))])
    Inv V
    (fun env => (evalAssigns env
      [(base + 2, .get (.var rEll) (.var (base + 1))),
       (rOut, .set (.var rOut) (.var (base + 2)) (.const 1)),
       (base + 1, .add (.var (base + 1)) (.const 1))]).2)
    (2 * (h * (R.size + 3)) + 8 * R + 9 * h.size + 2 * R.size + 52)
    (5 * h.size + 17)
    (detSpec_weaken (detSpec_seqAssigns _ _) (fun _ _ => trivial) (by
      rintro env env' ⟨⟨hLR, hLE, hLH, i, hi, hI, hO⟩, hcond⟩ rfl _
      have hlt : i < h := by
        rw [(evalExpr_eLt_nat env (base + 1) base hI hLH).1] at hcond
        exact of_decide_eq_true hcond
      rw [hStepEval env i hlt hLE hI hO]
      refine ⟨⟨by simp [envSet_ne _ (by omega : rR ≠ base + 1), envSet_ne _ hOutR.symm,
            envSet_ne _ (by omega : rR ≠ base + 2), hLR],
          by simp [envSet_ne _ (by omega : rEll ≠ base + 1), envSet_ne _ hOutEll.symm,
            envSet_ne _ (by omega : rEll ≠ base + 2), hLE],
          by simp [envSet_ne _ (by omega : base ≠ base + 1),
            envSet_ne _ (by omega : base ≠ rOut),
            envSet_ne _ (by omega : base ≠ base + 2), hLH],
          i + 1, by omega, by simp,
          by simp [envSet_ne _ (by omega : rOut ≠ base + 1)]⟩, ?_⟩
      simp only [V, envSet_self, hI, natOfVal_valOfNat]
      omega)
      (fun _ _ => le_rfl))
    (by
      rintro env ⟨_, hLE, hLH, i, hi, hI, hO⟩ hcond
      have hlt : i < h := by
        rw [(evalExpr_eLt_nat env (base + 1) base hI hLH).1] at hcond
        exact of_decide_eq_true hcond
      have hguard := evalExpr_eLt_nat_cost_le env (base + 1) base hI hLH hi
      have hsi := nat_size_mono' hi
      have hsr := nat_size_mono' (le_of_lt (ℓ ⟨i, hlt⟩).2)
      have hblE := bitLen_valOfFinNat_le ℓ
      have hblO := bitLen_valOfBits_le (enUpTo i)
      rw [hStepEval env i hlt hLE hI hO]
      simp only [bitLen_valOfNat]
      omega)
    (by
      rintro env ⟨_, _, hLH, i, hi, hI, _⟩ _
      exact evalExpr_eLt_nat_cost_le env (base + 1) base hI hLH hi)
  have hRep := detSpec_weaken
    (progReplicateConst_spec rR rOut (base + 1) (.const 0) (.int 0) 2 hOutR (by omega)
      (by omega) (fun _ => evalExpr_const_zero _) R)
    (Pre' := fun env => env rR = valOfNat R ∧ env rEll = valOfFinNat ℓ)
    (fun _ h => h.1) (fun _ _ _ hp _ => hp) (fun _ _ => le_rfl)
  have hStep2 := detSpec_seq
    (detSpec_seqAssigns [(base, .len (.var rEll)), (base + 1, .const 0)]
      (fun env => env rR = valOfNat R ∧ env rEll = valOfFinNat ℓ ∧
        env rOut = .arr (List.replicate R (.int 0))))
    hLoop
    (Post := fun _ env' => env' rOut = valOfBits (fun r : Fin R => decide (∃ j : Fin h, ℓ j = r)))
    (B := fun _ => h * (2 * (h * (R.size + 3)) + 8 * R + 9 * h.size + 2 * R.size + 52) +
      2 * (h * (R.size + 3)) + 5 * h.size + 25)
    (fun env env₁ ⟨hLR, hLE, hO₁⟩ hp₁ _ => by
      subst hp₁
      have hlen := evalExpr_len env rEll (by rw [hLE, valOfFinNat_eq_arr])
      simp only [List.length_ofFn, ← valOfFinNat_eq_arr] at hlen
      rw [evalAssigns_cons_eq hlen, evalAssigns_singleton_eq (evalExpr_const_zero _)]
      dsimp only
      refine ⟨by simp [envSet_ne _ (by omega : rR ≠ base + 1),
          envSet_ne _ (by omega : rR ≠ base), hLR],
        by simp [envSet_ne _ (by omega : rEll ≠ base + 1),
          envSet_ne _ (by omega : rEll ≠ base), hLE],
        by simp [envSet_ne _ (by omega : base ≠ base + 1)],
        0, Nat.zero_le h, by simp, ?_⟩
      rw [envSet_ne _ (by omega : rOut ≠ base + 1), envSet_ne _ (by omega : rOut ≠ base),
        hO₁, valOfBits_eq_arr]
      congr 1
      refine List.ext_getElem (by simp) fun i hi₁ hi₂ => ?_
      simp [enUpTo, valOfBool])
    (fun env env₁ env₂ _ _ ⟨⟨_, _, hLH, i, hi, hI, hO⟩, hcond⟩ _ _ => by
      have hnlt : ¬ i < h := by
        rw [(evalExpr_eLt_nat env₂ (base + 1) base hI hLH).1] at hcond
        exact of_decide_eq_false hcond
      have hih : i = h := by omega
      subst hih
      rw [hO]
      congr 1
      funext r
      simp [enUpTo])
    (fun env env₁ ⟨_, hLE, _⟩ hp₁ _ => by
      subst hp₁
      have hlen := evalExpr_len env rEll (by rw [hLE, valOfFinNat_eq_arr])
      simp only [List.length_ofFn, ← valOfFinNat_eq_arr] at hlen
      rw [evalAssigns_cons_eq hlen, evalAssigns_singleton_eq (evalExpr_const_zero _)]
      dsimp only
      have hblE := bitLen_valOfFinNat_le ℓ
      simp only [V, envSet_self, natOfVal_valOfNat, Nat.sub_zero]
      omega)
  refine detSpec_seq hRep hStep2 ?_ (fun _ _ _ _ _ hp _ _ => hp) ?_
  · rintro env env₁ ⟨hLR, hLE⟩ ⟨hO₁, _⟩ hfr₁
    have hR₁ : env₁ rR = valOfNat R := by
      have hnot : rR ∉ (progReplicateConst rR rOut (base + 1) (.const 0)).mods := fun hm => by
        have := progReplicateConst_mods rR rOut (base + 1) (.const 0) hm
        simp only [Finset.mem_insert, Finset.mem_singleton] at this; omega
      rw [hfr₁ rR hnot, hLR]
    have hE₁ : env₁ rEll = valOfFinNat ℓ := by
      have hnot : rEll ∉ (progReplicateConst rR rOut (base + 1) (.const 0)).mods := fun hm => by
        have := progReplicateConst_mods rR rOut (base + 1) (.const 0) hm
        simp only [Finset.mem_insert, Finset.mem_singleton] at this; omega
      rw [hfr₁ rEll hnot, hLE]
    exact ⟨hR₁, hE₁, hO₁⟩
  · rintro env env₁ _ _ _
    simp only [Val.bitLen_int, Int.natAbs_zero, Nat.size_zero]
    have hmul : R * (2 * (R * (1 + (0 + 2))) + 7 * R.size + 2 + (0 + 2) + 35) =
        R * (6 * R + 7 * R.size + 39) := by ring
    omega

/-- Clean `O(R * (h + R) * (Nat.clog 2 (R + 2) + 2))` specification for `progEnSet` whenever
`0 < R` and `h ≤ R`. -/
theorem progEnSet_spec (rR rEll rOut base : ℕ)
    (hR : rR < base) (hEll : rEll < base) (hOut : rOut < base)
    (hOutR : rOut ≠ rR) (hOutEll : rOut ≠ rEll)
    {R h : ℕ} (hRpos : 0 < R) (hhR : h ≤ R) (ℓ : Fin h → Fin R) :
    DetSpec (progEnSet rR rEll rOut base)
      (fun env => env rR = valOfNat R ∧ env rEll = valOfFinNat ℓ)
      (fun _ env' => env' rOut = valOfBits (fun r : Fin R => decide (∃ j : Fin h, ℓ j = r)))
      (fun _ => 140 * R * (h + R) * (Nat.clog 2 (R + 2) + 2)) := by
  refine detSpec_weaken (progEnSet_spec_raw rR rEll rOut base hR hEll hOut hOutR hOutEll ℓ)
    (fun _ h => h) (fun _ _ _ hp _ => hp) fun _ _ => ?_
  set c := Nat.clog 2 (R + 2) + 2
  have hRs : R.size ≤ c := le_trans (nat_size_le_clog R) (by omega)
  have hhs : h.size ≤ c := le_trans (nat_size_mono' hhR) hRs
  have hc2 : 2 ≤ c := by omega
  have hR1 : 1 ≤ R := hRpos
  have hRR : R ≤ R * (h + R) := by nlinarith
  have hhh : h * h ≤ R * (h + R) := by nlinarith
  have hRh : R * h ≤ R * (h + R) := by nlinarith
  have hR2 : R * R ≤ R * (h + R) := by nlinarith
  have h1 : 1 ≤ R * (h + R) := by nlinarith
  nlinarith

/-! ### Subroutine B: `progExtPerm` -/

/-- Pure transposition-update identities matching the imperative swap in `progExtPerm`. -/
private lemma update_perm_swap {B : ℕ} (σ : Equiv.Perm (Fin B)) (j v : Fin B) :
    Function.update (Function.update (fun x => σ x) j v) (σ.symm v) (σ j) =
      fun x => (σ.trans (Equiv.swap (σ j) v)) x := by
  funext x
  simp only [Equiv.trans_apply]
  by_cases huv : σ j = v
  · rw [← huv, Equiv.symm_apply_apply, Equiv.swap_self, Equiv.refl_apply]
    by_cases hxj : x = j
    · subst hxj; simp
    · simp [hxj]
  · have hne : σ.symm v ≠ j := fun h => huv (by rw [← h, Equiv.apply_symm_apply])
    by_cases hxp : x = σ.symm v
    · subst hxp; simp
    · by_cases hxj : x = j
      · subst hxj; simp [hne.symm]
      · have hs1 : σ x ≠ σ j := fun h => hxj (σ.injective h)
        have hs2 : σ x ≠ v := fun h => hxp (by rw [← h, Equiv.symm_apply_apply])
        simp [hxp, hxj, Equiv.swap_apply_of_ne_of_ne hs1 hs2]

private lemma update_perm_symm_swap {B : ℕ} (σ : Equiv.Perm (Fin B)) (j v : Fin B) :
    Function.update (Function.update (fun y => σ.symm y) v j) (σ j) (σ.symm v) =
      fun y => (σ.trans (Equiv.swap (σ j) v)).symm y := by
  funext y
  simp only [Equiv.symm_trans_apply, Equiv.symm_swap]
  by_cases huv : σ j = v
  · rw [← huv, Equiv.symm_apply_apply, Equiv.swap_self, Equiv.refl_apply]
    by_cases hyv : y = σ j
    · subst hyv; simp
    · simp [hyv]
  · by_cases hyu : y = σ j
    · subst hyu; simp
    · by_cases hyv : y = v
      · subst hyv; simp [Ne.symm huv]
      · simp [hyu, hyv, Equiv.swap_apply_of_ne_of_ne hyu hyv]

/-- Deterministic `BitWhile` program extending an injective array `f : Fin h → Fin (2 ^ k)`
(with `k` in `rK`, `f` in `rF`) to the permutation `extPermNat hh f h` in `rOut` (and its inverse
in `base + 1`). Modifies only `rOut` and `base .. base + 6`. -/
def progExtPerm (rK rF rOut base : ℕ) : DetProg :=
  .seq (.assign base (.shiftL (.const 1) (.var rK)))
    (.seq (progRange base rOut (base + 3))
      (.seq (progRange base (base + 1) (base + 3))
        (.seq (seqAssigns [(base + 2, .len (.var rF)), (base + 3, .const 0)])
          (.while (eLt (.var (base + 3)) (.var (base + 2)))
            (seqAssigns
              [(base + 4, .get (.var rF) (.var (base + 3))),
               (base + 5, .get (.var rOut) (.var (base + 3))),
               (base + 6, .get (.var (base + 1)) (.var (base + 4))),
               (rOut, .set (.var rOut) (.var (base + 3)) (.var (base + 4))),
               (rOut, .set (.var rOut) (.var (base + 6)) (.var (base + 5))),
               (base + 1, .set (.var (base + 1)) (.var (base + 4)) (.var (base + 3))),
               (base + 1, .set (.var (base + 1)) (.var (base + 5)) (.var (base + 6))),
               (base + 3, .add (.var (base + 3)) (.const 1))])))))

lemma progExtPerm_mods (rK rF rOut base : ℕ) :
    (progExtPerm rK rF rOut base).mods ⊆ insert rOut (Finset.Ico base (base + 7)) := by
  intro r hr
  simp only [progExtPerm, progRange, seqAssigns, Stmt.mods, Finset.mem_union,
    Finset.mem_singleton, Finset.mem_insert, Finset.mem_Ico] at hr ⊢
  omega

/-- Exact `DetSpec` for `progExtPerm`: outputs `extPermNat hh f h` in `rOut` (and its inverse in
`base + 1`) in `O((2 ^ k) ^ 2 * (k + 2))` bit operations. -/
theorem progExtPerm_spec (rK rF rOut base : ℕ)
    (hK : rK < base) (hF : rF < base) (hOut : rOut < base)
    (hOutK : rOut ≠ rK) (hOutF : rOut ≠ rF)
    {k h : ℕ} (hh : h ≤ 2 ^ k) (f : Fin h → Fin (2 ^ k)) :
    DetSpec (progExtPerm rK rF rOut base)
      (fun env => env rK = valOfNat k ∧ env rF = valOfFinNat f)
      (fun _ env' =>
        env' rOut = valOfFinNat (fun x => extPermNat hh f h x) ∧
        env' (base + 1) = valOfFinNat (fun y => (extPermNat hh f h).symm y))
      (fun _ => 250 * (2 ^ k) ^ 2 * (k + 2)) := by
  let B := 2 ^ k
  have hBmul : B * (k + 3) = 2 ^ k * (k + 3) := rfl
  have hBpos : 1 ≤ B := Nat.one_le_two_pow
  have hBsize : B.size ≤ k + 1 := nat_size_two_pow_le k
  have hHsize : h.size ≤ k + 1 := le_trans (nat_size_mono' hh) hBsize
  have hKsize : k.size ≤ k := nat_size_le_self' k
  set Inv : (ℕ → Val) → Prop := fun env =>
    env rK = valOfNat k ∧ env rF = valOfFinNat f ∧
    env base = valOfNat B ∧ env (base + 2) = valOfNat h ∧
    ∃ i ≤ h, env (base + 3) = valOfNat i ∧
      env rOut = valOfFinNat (fun x => extPermNat hh f i x) ∧
      env (base + 1) = valOfFinNat (fun y => (extPermNat hh f i).symm y)
  set V : (ℕ → Val) → ℕ := fun env =>
    match natOfVal (env (base + 3)) with
    | some i => h - i
    | none => 0
  set bodyList : List (ℕ × Expr) :=
    [(base + 4, .get (.var rF) (.var (base + 3))),
     (base + 5, .get (.var rOut) (.var (base + 3))),
     (base + 6, .get (.var (base + 1)) (.var (base + 4))),
     (rOut, .set (.var rOut) (.var (base + 3)) (.var (base + 4))),
     (rOut, .set (.var rOut) (.var (base + 6)) (.var (base + 5))),
     (base + 1, .set (.var (base + 1)) (.var (base + 4)) (.var (base + 3))),
     (base + 1, .set (.var (base + 1)) (.var (base + 5)) (.var (base + 6))),
     (base + 3, .add (.var (base + 3)) (.const 1))]
  have hStepEval : ∀ env i (hlt : i < h),
      env rF = valOfFinNat f → env (base + 3) = valOfNat i →
      env rOut = valOfFinNat (fun x => extPermNat hh f i x) →
      env (base + 1) = valOfFinNat (fun y => (extPermNat hh f i).symm y) →
      let σ := extPermNat hh f i
      let jF : Fin B := ⟨i, lt_of_lt_of_le hlt hh⟩
      let vF : Fin B := f ⟨i, hlt⟩
      let uF : Fin B := σ jF
      let pF : Fin B := σ.symm vF
      let sig1 := valOfFinNat (Function.update (fun x => σ x) jF vF)
      let inv1 := valOfFinNat (Function.update (fun y => σ.symm y) vF jF)
      let e1 := envSet env (base + 4) (valOfNat vF.1)
      let e2 := envSet e1 (base + 5) (valOfNat uF.1)
      let e3 := envSet e2 (base + 6) (valOfNat pF.1)
      let e4 := envSet e3 rOut sig1
      let e5 := envSet e4 rOut (valOfFinNat (fun x => extPermNat hh f (i + 1) x))
      let e6 := envSet e5 (base + 1) inv1
      let e7 := envSet e6 (base + 1) (valOfFinNat (fun y => (extPermNat hh f (i + 1)).symm y))
      (evalAssigns env bodyList).1 = envSet e7 (base + 3) (valOfNat (i + 1)) ∧
      (evalAssigns env bodyList).2 ≤ 14 * (B * (k + 3)) + 28 * k + 90 := by
    intro env i hlt hLF hJ hSig hInv
    set σ := extPermNat hh f i
    set jF : Fin B := ⟨i, lt_of_lt_of_le hlt hh⟩
    set vF : Fin B := f ⟨i, hlt⟩
    set uF : Fin B := σ jF
    set pF : Fin B := σ.symm vF
    set sig1 := valOfFinNat (Function.update (fun x => σ x) jF vF)
    set sig2 := valOfFinNat (fun x => extPermNat hh f (i + 1) x)
    set inv1 := valOfFinNat (Function.update (fun y => σ.symm y) vF jF)
    set inv2 := valOfFinNat (fun y => (extPermNat hh f (i + 1)).symm y)
    have hsig2Eq : valOfFinNat (Function.update (Function.update (fun x => σ x) jF vF) pF uF) =
        sig2 := by
      rw [update_perm_swap σ jF vF]; simp [sig2, extPermNat, hlt, σ, jF, vF]
    have hinv2Eq : valOfFinNat (Function.update (Function.update (fun y => σ.symm y) vF jF) uF pF) =
        inv2 := by
      rw [update_perm_symm_swap σ jF vF]; simp [inv2, extPermNat, hlt, σ, jF, vF]
    have hg1 := evalExpr_get env rF (base + 3) (by rw [hLF, valOfFinNat_eq_arr]) hJ
    rw [valOfFinNat_getD f i hlt, ← valOfFinNat_eq_arr] at hg1
    set e1 := envSet env (base + 4) (valOfNat vF.1)
    have hg2 := evalExpr_get e1 rOut (base + 3)
      (by dsimp only [e1]; rw [envSet_ne _ (by omega : rOut ≠ base + 4), hSig, valOfFinNat_eq_arr])
      (by dsimp only [e1]; rw [envSet_ne _ (by omega : base + 3 ≠ base + 4), hJ])
    rw [valOfFinNat_getD (fun x => σ x) i (lt_of_lt_of_le hlt hh), ← valOfFinNat_eq_arr] at hg2
    set e2 := envSet e1 (base + 5) (valOfNat uF.1)
    have hg3 := evalExpr_get e2 (base + 1) (base + 4)
      (by dsimp only [e2, e1]; rw [envSet_ne _ (by omega : base + 1 ≠ base + 5),
          envSet_ne _ (by omega : base + 1 ≠ base + 4), hInv, valOfFinNat_eq_arr])
      (by dsimp only [e2, e1]; rw [envSet_ne _ (by omega : base + 4 ≠ base + 5), envSet_self])
    rw [valOfFinNat_getD (fun y => σ.symm y) vF.1 vF.2, ← valOfFinNat_eq_arr] at hg3
    set e3 := envSet e2 (base + 6) (valOfNat pF.1)
    have hs1 := evalExpr_set e3 rOut (base + 3) (base + 4) (v := valOfNat vF.1)
      (by dsimp only [e3, e2, e1]; rw [envSet_ne _ (by omega : rOut ≠ base + 6),
          envSet_ne _ (by omega : rOut ≠ base + 5),
          envSet_ne _ (by omega : rOut ≠ base + 4), hSig, valOfFinNat_eq_arr])
      (by dsimp only [e3, e2, e1]; rw [envSet_ne _ (by omega : base + 3 ≠ base + 6),
          envSet_ne _ (by omega : base + 3 ≠ base + 5),
          envSet_ne _ (by omega : base + 3 ≠ base + 4), hJ])
      (by dsimp only [e3, e2, e1]; rw [envSet_ne _ (by omega : base + 4 ≠ base + 6),
          envSet_ne _ (by omega : base + 4 ≠ base + 5), envSet_self])
    rw [valOfFinNat_set (fun x => σ x) jF vF, ← valOfFinNat_eq_arr, ← valOfFinNat_eq_arr] at hs1
    set e4 := envSet e3 rOut sig1
    have hs2 := evalExpr_set e4 rOut (base + 6) (base + 5) (v := valOfNat uF.1)
      (by dsimp only [e4]; rw [envSet_self]; dsimp only [sig1]; rw [valOfFinNat_eq_arr])
      (by dsimp only [e4, e3]; rw [envSet_ne _ (by omega : base + 6 ≠ rOut), envSet_self])
      (by dsimp only [e4, e3, e2]; rw [envSet_ne _ (by omega : base + 5 ≠ rOut),
          envSet_ne _ (by omega : base + 5 ≠ base + 6), envSet_self])
    rw [valOfFinNat_set (Function.update (fun x => σ x) jF vF) pF uF,
      ← valOfFinNat_eq_arr, hsig2Eq, ← valOfFinNat_eq_arr] at hs2
    set e5 := envSet e4 rOut sig2
    have hs3 := evalExpr_set e5 (base + 1) (base + 4) (base + 3) (v := valOfNat i)
      (by dsimp only [e5, e4, e3, e2, e1]; rw [envSet_ne _ (by omega : base + 1 ≠ rOut),
          envSet_ne _ (by omega : base + 1 ≠ rOut),
          envSet_ne _ (by omega : base + 1 ≠ base + 6),
          envSet_ne _ (by omega : base + 1 ≠ base + 5),
          envSet_ne _ (by omega : base + 1 ≠ base + 4), hInv, valOfFinNat_eq_arr])
      (by dsimp only [e5, e4, e3, e2, e1]; rw [envSet_ne _ (by omega : base + 4 ≠ rOut),
          envSet_ne _ (by omega : base + 4 ≠ rOut),
          envSet_ne _ (by omega : base + 4 ≠ base + 6),
          envSet_ne _ (by omega : base + 4 ≠ base + 5), envSet_self])
      (by dsimp only [e5, e4, e3, e2, e1]; rw [envSet_ne _ (by omega : base + 3 ≠ rOut),
          envSet_ne _ (by omega : base + 3 ≠ rOut),
          envSet_ne _ (by omega : base + 3 ≠ base + 6),
          envSet_ne _ (by omega : base + 3 ≠ base + 5),
          envSet_ne _ (by omega : base + 3 ≠ base + 4), hJ])
    rw [valOfFinNat_set (fun y => σ.symm y) vF jF, ← valOfFinNat_eq_arr, ← valOfFinNat_eq_arr] at hs3
    set e6 := envSet e5 (base + 1) inv1
    have hs4 := evalExpr_set e6 (base + 1) (base + 5) (base + 6) (v := valOfNat pF.1)
      (by dsimp only [e6]; rw [envSet_self]; dsimp only [inv1]; rw [valOfFinNat_eq_arr])
      (by dsimp only [e6, e5, e4, e3, e2]; rw [envSet_ne _ (by omega : base + 5 ≠ base + 1),
          envSet_ne _ (by omega : base + 5 ≠ rOut),
          envSet_ne _ (by omega : base + 5 ≠ rOut),
          envSet_ne _ (by omega : base + 5 ≠ base + 6), envSet_self])
      (by dsimp only [e6, e5, e4, e3]; rw [envSet_ne _ (by omega : base + 6 ≠ base + 1),
          envSet_ne _ (by omega : base + 6 ≠ rOut),
          envSet_ne _ (by omega : base + 6 ≠ rOut), envSet_self])
    rw [valOfFinNat_set (Function.update (fun y => σ.symm y) vF jF) uF pF,
      ← valOfFinNat_eq_arr, hinv2Eq, ← valOfFinNat_eq_arr] at hs4
    set e7 := envSet e6 (base + 1) inv2
    have ha1 := evalExpr_add_one e7 (base + 3)
      (by dsimp only [e7, e6, e5, e4, e3, e2, e1]; rw [envSet_ne _ (by omega : base + 3 ≠ base + 1),
          envSet_ne _ (by omega : base + 3 ≠ base + 1),
          envSet_ne _ (by omega : base + 3 ≠ rOut),
          envSet_ne _ (by omega : base + 3 ≠ rOut),
          envSet_ne _ (by omega : base + 3 ≠ base + 6),
          envSet_ne _ (by omega : base + 3 ≠ base + 5),
          envSet_ne _ (by omega : base + 3 ≠ base + 4), hJ])
    have heval : evalAssigns env bodyList =
        (envSet e7 (base + 3) (valOfNat (i + 1)),
         7 + (2 * (valOfFinNat f).bitLen + 2 * (valOfNat i).bitLen) +
           (2 * (valOfFinNat (fun x => σ x)).bitLen + 2 * (valOfNat i).bitLen) +
           (2 * (valOfFinNat (fun y => σ.symm y)).bitLen + 2 * (valOfNat vF.1).bitLen) +
           (2 * (valOfFinNat (fun x => σ x)).bitLen + 2 * (valOfNat i).bitLen +
             2 * (valOfNat vF.1).bitLen) +
           (2 * sig1.bitLen + 2 * (valOfNat pF.1).bitLen + 2 * (valOfNat uF.1).bitLen) +
           (2 * (valOfFinNat (fun y => σ.symm y)).bitLen + 2 * (valOfNat vF.1).bitLen +
             2 * (valOfNat i).bitLen) +
           (2 * inv1.bitLen + 2 * (valOfNat uF.1).bitLen + 2 * (valOfNat pF.1).bitLen) +
           (2 * (valOfNat i).bitLen + 6)) := by
      simp only [bodyList]
      rw [evalAssigns_cons_eq hg1, evalAssigns_cons_eq hg2, evalAssigns_cons_eq hg3,
        evalAssigns_cons_eq hs1, evalAssigns_cons_eq hs2, evalAssigns_cons_eq hs3,
        evalAssigns_cons_eq hs4, evalAssigns_singleton_eq ha1]
      have hη1 : (valOfFinNat fun x => σ x).bitLen = (valOfFinNat ⇑σ).bitLen := rfl
      have hη2 : (valOfFinNat fun y => σ.symm y).bitLen = (valOfFinNat ⇑σ.symm).bitLen := rfl
      have hη3 : sig1.bitLen = (valOfFinNat (Function.update (fun x => σ x) jF vF)).bitLen := rfl
      have hη4 : inv1.bitLen = (valOfFinNat (Function.update (fun y => σ.symm y) vF jF)).bitLen := rfl
      exact Prod.ext rfl (by omega)
    rw [heval]
    refine ⟨rfl, ?_⟩
    have hblF : (valOfFinNat f).bitLen ≤ 1 + B * (k + 3) :=
      le_trans (bitLen_valOfFinNat_twoPow_le f) (by
        have := Nat.mul_le_mul_right (k + 3) hh; omega)
    have hblSig := bitLen_valOfFinNat_twoPow_le (fun x => σ x)
    have hblInv := bitLen_valOfFinNat_twoPow_le (fun y => σ.symm y)
    have hblSig1 : sig1.bitLen ≤ 1 + B * (k + 3) := bitLen_valOfFinNat_twoPow_le _
    have hblInv1 : inv1.bitLen ≤ 1 + B * (k + 3) := bitLen_valOfFinNat_twoPow_le _
    have hsi : i.size ≤ k := nat_size_lt_two_pow (lt_of_lt_of_le hlt hh)
    have hsv : vF.1.size ≤ k := nat_size_lt_two_pow vF.2
    have hsu : uF.1.size ≤ k := nat_size_lt_two_pow uF.2
    have hsp : pF.1.size ≤ k := nat_size_lt_two_pow pF.2
    simp only [bitLen_valOfNat]
    omega
  have hLoop := detSpec_while_uniform (eLt (.var (base + 3)) (.var (base + 2)))
    (seqAssigns bodyList) Inv V
    (fun env => (evalAssigns env bodyList).2)
    (14 * (B * (k + 3)) + 33 * k + 120)
    (5 * (k + 1) + 17)
    (detSpec_weaken (detSpec_seqAssigns _ _) (fun _ _ => trivial) (by
      rintro env env' ⟨⟨hLK, hLF, hLB, hLH, i, hi, hJ, hSig, hInv⟩, hcond⟩ rfl _
      have hlt : i < h := by
        rw [(evalExpr_eLt_nat env (base + 3) (base + 2) hJ hLH).1] at hcond
        exact of_decide_eq_true hcond
      obtain ⟨hEq, _⟩ := hStepEval env i hlt hLF hJ hSig hInv
      rw [hEq]
      refine ⟨⟨by simp [envSet_ne _ (by omega : rK ≠ base + 3),
            envSet_ne _ (by omega : rK ≠ base + 1), envSet_ne _ hOutK.symm,
            envSet_ne _ (by omega : rK ≠ base + 6), envSet_ne _ (by omega : rK ≠ base + 5),
            envSet_ne _ (by omega : rK ≠ base + 4), hLK],
          by simp [envSet_ne _ (by omega : rF ≠ base + 3),
            envSet_ne _ (by omega : rF ≠ base + 1), envSet_ne _ hOutF.symm,
            envSet_ne _ (by omega : rF ≠ base + 6), envSet_ne _ (by omega : rF ≠ base + 5),
            envSet_ne _ (by omega : rF ≠ base + 4), hLF],
          by simp [envSet_ne _ (by omega : base ≠ base + 3),
            envSet_ne _ (by omega : base ≠ base + 1), envSet_ne _ (by omega : base ≠ rOut),
            envSet_ne _ (by omega : base ≠ base + 6), envSet_ne _ (by omega : base ≠ base + 5),
            envSet_ne _ (by omega : base ≠ base + 4), hLB],
          by simp [envSet_ne _ (by omega : base + 2 ≠ base + 3),
            envSet_ne _ (by omega : base + 2 ≠ base + 1), envSet_ne _ (by omega : base + 2 ≠ rOut),
            envSet_ne _ (by omega : base + 2 ≠ base + 6), envSet_ne _ (by omega : base + 2 ≠ base + 5),
            envSet_ne _ (by omega : base + 2 ≠ base + 4), hLH],
          i + 1, by omega, by simp,
          by simp [envSet_ne _ (by omega : rOut ≠ base + 3),
            envSet_ne _ (by omega : rOut ≠ base + 1)],
          by simp [envSet_ne _ (by omega : base + 1 ≠ base + 3)]⟩, ?_⟩
      simp only [V, envSet_self, hJ, natOfVal_valOfNat]
      omega)
      (fun _ _ => le_rfl))
    (by
      rintro env ⟨_, hLF, _, hLH, i, hi, hJ, hSig, hInv⟩ hcond
      have hlt : i < h := by
        rw [(evalExpr_eLt_nat env (base + 3) (base + 2) hJ hLH).1] at hcond
        exact of_decide_eq_true hcond
      have hguard := evalExpr_eLt_nat_cost_le env (base + 3) (base + 2) hJ hLH hi
      obtain ⟨_, hcost⟩ := hStepEval env i hlt hLF hJ hSig hInv
      omega)
    (by
      rintro env ⟨_, _, _, hLH, i, hi, hJ, _, _⟩ _
      have hguard := evalExpr_eLt_nat_cost_le env (base + 3) (base + 2) hJ hLH hi
      omega)
  have hR1 := detSpec_weaken
    (progRange_spec base rOut (base + 3) (by omega) (by omega) (by omega) B)
    (Pre' := fun env => env rK = valOfNat k ∧ env rF = valOfFinNat f ∧ env base = valOfNat B)
    (fun _ h => h.2.2) (fun _ _ _ hp _ => hp) (fun _ _ => le_rfl)
  have hR2 := detSpec_weaken
    (progRange_spec base (base + 1) (base + 3) (by omega) (by omega) (by omega) B)
    (Pre' := fun env => env rK = valOfNat k ∧ env rF = valOfFinNat f ∧ env base = valOfNat B ∧
      env rOut = valOfFinNat (fun x : Fin B => x))
    (fun _ h => h.2.2.1) (fun _ _ _ hp _ => hp) (fun _ _ => le_rfl)
  have hS3 := detSpec_seq (detSpec_seqAssigns [(base + 2, .len (.var rF)), (base + 3, .const 0)]
      (fun env => env rK = valOfNat k ∧ env rF = valOfFinNat f ∧ env base = valOfNat B ∧
        env rOut = valOfFinNat (fun x : Fin B => x) ∧
        env (base + 1) = valOfFinNat (fun y : Fin B => y)))
    hLoop
    (Post := fun _ env' =>
      env' rOut = valOfFinNat (fun x => extPermNat hh f h x) ∧
      env' (base + 1) = valOfFinNat (fun y => (extPermNat hh f h).symm y))
    (by
      rintro env env₁ ⟨hLK, hLF, hLB, hO, hI⟩ rfl _
      have hlen := evalExpr_len env rF (by rw [hLF, valOfFinNat_eq_arr])
      simp only [List.length_ofFn, ← valOfFinNat_eq_arr] at hlen
      rw [evalAssigns_cons_eq hlen, evalAssigns_singleton_eq (evalExpr_const_zero _)]
      exact ⟨by simp [envSet_ne _ (by omega : rK ≠ base + 3),
          envSet_ne _ (by omega : rK ≠ base + 2), hLK],
        by simp [envSet_ne _ (by omega : rF ≠ base + 3),
          envSet_ne _ (by omega : rF ≠ base + 2), hLF],
        by simp [envSet_ne _ (by omega : base ≠ base + 3),
          envSet_ne _ (by omega : base ≠ base + 2), hLB],
        by simp [envSet_ne _ (by omega : base + 2 ≠ base + 3)],
        0, Nat.zero_le h, by simp,
        by simpa [envSet_ne _ (by omega : rOut ≠ base + 3),
          envSet_ne _ (by omega : rOut ≠ base + 2), extPermNat] using hO,
        by simpa [envSet_ne _ (by omega : base + 1 ≠ base + 3),
          envSet_ne _ (by omega : base + 1 ≠ base + 2), extPermNat] using hI⟩)
    (by
      rintro env env₁ env₂ _ _ ⟨⟨_, _, _, hLH, i, hi, hJ, hSig, hInv⟩, hcond⟩ _ _
      have hnlt : ¬ i < h := by
        rw [(evalExpr_eLt_nat env₂ (base + 3) (base + 2) hJ hLH).1] at hcond
        exact of_decide_eq_false hcond
      have hih : i = h := by omega
      subst hih
      exact ⟨hSig, hInv⟩)
    (B := fun _ => h * (14 * (B * (k + 3)) + 33 * k + 120) + 2 * (B * (k + 3)) + 5 * k + 40)
    (by
      rintro env env₁ ⟨_, hLF, _, _, _⟩ rfl _
      have hlen := evalExpr_len env rF (by rw [hLF, valOfFinNat_eq_arr])
      simp only [List.length_ofFn, ← valOfFinNat_eq_arr] at hlen
      rw [evalAssigns_cons_eq hlen, evalAssigns_singleton_eq (evalExpr_const_zero _)]
      have hblF : (valOfFinNat f).bitLen ≤ 1 + B * (k + 3) :=
        le_trans (bitLen_valOfFinNat_twoPow_le f) (by
          have := Nat.mul_le_mul_right (k + 3) hh; omega)
      simp only [V, envSet_self, natOfVal_valOfNat, Nat.sub_zero]
      omega)
  have hS2 := detSpec_seq hR2 hS3
    (Post := fun _ env' =>
      env' rOut = valOfFinNat (fun x => extPermNat hh f h x) ∧
      env' (base + 1) = valOfFinNat (fun y => (extPermNat hh f h).symm y))
    (by
      rintro env env₁ ⟨hLK, hLF, hLB, hO⟩ ⟨hI₁, _⟩ hfr
      have hnot : ∀ r, r ≠ base + 1 → r ≠ base + 3 →
          r ∉ (progRange base (base + 1) (base + 3)).mods := by
        intro r h1 h2 hm
        have := progRange_mods base (base + 1) (base + 3) hm
        simp only [Finset.mem_insert, Finset.mem_singleton] at this; omega
      exact ⟨by rw [hfr rK (hnot rK (by omega) (by omega)), hLK],
        by rw [hfr rF (hnot rF (by omega) (by omega)), hLF],
        by rw [hfr base (hnot base (by omega) (by omega)), hLB],
        by rw [hfr rOut (hnot rOut (by omega) (by omega)), hO], hI₁⟩)
    (fun _ _ _ _ _ hp _ _ => hp)
    (B := fun _ => 1 + (B * (2 * (B * (B.size + 3)) + 9 * B.size + 40) + (5 * B.size + 25)) +
      (h * (14 * (B * (k + 3)) + 33 * k + 120) + 2 * (B * (k + 3)) + 5 * k + 40))
    (fun _ _ _ _ _ => le_rfl)
  have hS1 := detSpec_seq hR1 hS2
    (Post := fun _ env' =>
      env' rOut = valOfFinNat (fun x => extPermNat hh f h x) ∧
      env' (base + 1) = valOfFinNat (fun y => (extPermNat hh f h).symm y))
    (by
      rintro env env₁ ⟨hLK, hLF, hLB⟩ ⟨hO₁, _⟩ hfr
      have hnot : ∀ r, r ≠ rOut → r ≠ base + 3 →
          r ∉ (progRange base rOut (base + 3)).mods := by
        intro r h1 h2 hm
        have := progRange_mods base rOut (base + 3) hm
        simp only [Finset.mem_insert, Finset.mem_singleton] at this; omega
      exact ⟨by rw [hfr rK (hnot rK hOutK.symm (by omega)), hLK],
        by rw [hfr rF (hnot rF hOutF.symm (by omega)), hLF],
        by rw [hfr base (hnot base (by omega) (by omega)), hLB], hO₁⟩)
    (fun _ _ _ _ _ hp _ _ => hp)
    (B := fun _ => 1 + (B * (2 * (B * (B.size + 3)) + 9 * B.size + 40) + (5 * B.size + 25)) +
      (1 + (B * (2 * (B * (B.size + 3)) + 9 * B.size + 40) + (5 * B.size + 25)) +
        (h * (14 * (B * (k + 3)) + 33 * k + 120) + 2 * (B * (k + 3)) + 5 * k + 40)))
    (fun _ _ _ _ _ => le_rfl)
  refine detSpec_seq (detSpec_assign base (.shiftL (.const 1) (.var rK)) _) hS1 ?_ ?_ ?_
  · rintro env env₁ ⟨hLK, hLF⟩ rfl _
    rw [evalExpr_shiftL_one env rK hLK]
    exact ⟨by simp [envSet_ne _ (by omega : rK ≠ base), hLK],
      by simp [envSet_ne _ (by omega : rF ≠ base), hLF], by simp [B]⟩
  · exact fun _ _ _ _ _ hp _ _ => hp
  · rintro env env₁ ⟨hLK, _⟩ _ _
    rw [evalExpr_shiftL_one env rK hLK]
    simp only [bitLen_valOfNat]
    have hB1 : B ≤ B * B := by nlinarith
    have hB2 : B ^ 2 = B * B := sq B
    have hBsq1 : 1 ≤ B * B := by nlinarith
    have hBBs : B * (B * (B.size + 3)) ≤ B * B * (k + 4) := by
      rw [← mul_assoc]
      exact Nat.mul_le_mul_left (B * B) (by omega)
    have hhB : h * (B * (k + 3)) ≤ B * B * (k + 3) := by
      rw [mul_assoc (B)]
      exact Nat.mul_le_mul_right (B * (k + 3)) hh
    have hhK : h * k ≤ B * B * k := by
      calc h * k ≤ B * k := Nat.mul_le_mul_right k hh
        _ ≤ B * B * k := Nat.mul_le_mul_right k hB1
    have hBsK : B * B.size ≤ B * B * (k + 1) := by
      calc B * B.size ≤ B * (k + 1) := Nat.mul_le_mul_left B hBsize
        _ ≤ B * B * (k + 1) := Nat.mul_le_mul_right (k + 1) hB1
    have hBk : B * (k + 3) ≤ B * B * (k + 3) := Nat.mul_le_mul_right (k + 3) hB1
    have hBB_k : B * B * (k + 4) ≤ 2 * (B * B * (k + 2)) := by
      have : k + 4 ≤ 2 * (k + 2) := by omega
      calc B * B * (k + 4) ≤ B * B * (2 * (k + 2)) := Nat.mul_le_mul_left _ this
        _ = 2 * (B * B * (k + 2)) := by ring
    have hBB_k3 : B * B * (k + 3) ≤ 2 * (B * B * (k + 2)) := by
      have : k + 3 ≤ 2 * (k + 2) := by omega
      calc B * B * (k + 3) ≤ B * B * (2 * (k + 2)) := Nat.mul_le_mul_left _ this
        _ = 2 * (B * B * (k + 2)) := by ring
    have hBB_k1 : B * B * (k + 1) ≤ B * B * (k + 2) := Nat.mul_le_mul_left _ (by omega)
    have hBB_k0 : B * B * k ≤ B * B * (k + 2) := Nat.mul_le_mul_left _ (by omega)
    have hBB_1 : B * B ≤ B * B * (k + 2) := Nat.le_mul_of_pos_right _ (by omega)
    have hk_BB : k + 2 ≤ B * B * (k + 2) := Nat.le_mul_of_pos_left _ hBsq1
    rw [hB2]
    nlinarith

end BitWhileHelpers

/-! ## Section 5: Certified `BitWhile` Beneš switch-setting compiler (`progSetBenes`) -/

section BenesMachine

/-! ### Helper: zero-entry counter and `progFlipBit` -/

/-- Count of `.int 0` entries in a `Val.arr`, matching `unvisCount` on `valOfBits`. -/
def valZeroCount : Val → ℕ
  | .arr xs => (xs.filter fun v => decide (v = .int 0)).length
  | _ => 0

lemma valZeroCount_valOfBits {m : ℕ} (vis : Fin m → Bool) :
    valZeroCount (valOfBits vis) = unvisCount vis := by
  rw [valOfBits_eq_arr]
  unfold valZeroCount unvisCount
  dsimp only
  have hofFn : (List.ofFn fun i : Fin m => valOfBool (vis i)) =
      (List.finRange m).map (fun i : Fin m => valOfBool (vis i)) := by
    refine List.ext_getElem (by simp) fun i hi₁ hi₂ => ?_
    simp
  rw [hofFn, List.filter_map, List.length_map]
  have hpred : ((fun v => decide (v = .int 0)) ∘ fun i : Fin m => valOfBool (vis i)) =
      (fun i : Fin m => !vis i) := by
    funext i; dsimp only [Function.comp_apply]; cases h : vis i <;> decide
  rw [hpred]
  have hnd : ((List.finRange m).filter fun i : Fin m => !vis i).Nodup :=
    (List.nodup_finRange m).filter _
  rw [← List.toFinset_card_of_nodup hnd]
  congr 1
  ext p
  simp [List.mem_finRange]

lemma flipBit_nat_formula {m : ℕ} (x : Fin (2 * m)) :
    (x.1 + 1 - x.1 % 2) - x.1 % 2 = (flipBit m x).1 := by
  simp only [flipBit_val]; omega

/-- Flip the LSB of `rVal` in place using temporary `rTmp` (`x ↦ 2 * (x / 2) + (1 - x % 2)`). -/
def progFlipBit (rVal rTmp : ℕ) : DetProg :=
  seqAssigns
    [(rTmp, .mod (.var rVal) (.const 2)),
     (rVal, .add (.var rVal) (.const 1)),
     (rVal, .sub (.var rVal) (.var rTmp)),
     (rVal, .sub (.var rVal) (.var rTmp))]

lemma progFlipBit_mods (rVal rTmp : ℕ) :
    (progFlipBit rVal rTmp).mods ⊆ {rVal, rTmp} := by
  intro r hr
  have h := seqAssigns_mods _ hr
  simp only [List.map_cons, List.map_nil, List.toFinset_cons, List.toFinset_nil,
    Finset.mem_insert, Finset.mem_singleton] at h ⊢
  tauto

theorem progFlipBit_spec (rVal rTmp : ℕ) (hne : rTmp ≠ rVal) {m : ℕ} (x : Fin (2 * m)) :
    DetSpec (progFlipBit rVal rTmp)
      (fun env => env rVal = valOfNat x.1)
      (fun _ env' => env' rVal = valOfNat (flipBit m x).1)
      (fun _ => 15 * (2 * m).size + 55) := by
  refine detSpec_weaken (detSpec_seqAssigns _ _) (fun _ _ => trivial) ?_ ?_
  · rintro env env' hV rfl _
    have hm := evalExpr_mod_two env rVal hV
    set e1 := envSet env rTmp (valOfNat (x.1 % 2))
    have ha := evalExpr_add_one e1 rVal (by dsimp only [e1]; rw [envSet_ne _ hne.symm, hV])
    set e2 := envSet e1 rVal (valOfNat (x.1 + 1))
    have hs1 := evalExpr_sub_nat e2 rVal rTmp
      (by dsimp only [e2]; rw [envSet_self])
      (by dsimp only [e2, e1]; rw [envSet_ne _ hne, envSet_self]) (by omega)
    set e3 := envSet e2 rVal (valOfNat (x.1 + 1 - x.1 % 2))
    have hs2 := evalExpr_sub_nat e3 rVal rTmp
      (by dsimp only [e3]; rw [envSet_self])
      (by dsimp only [e3, e2, e1]; rw [envSet_ne _ hne, envSet_ne _ hne, envSet_self]) (by omega)
    rw [evalAssigns_cons_eq hm, evalAssigns_cons_eq ha, evalAssigns_cons_eq hs1,
      evalAssigns_singleton_eq hs2]
    dsimp only
    rw [envSet_self, flipBit_nat_formula x]
  · intro env hV
    have hm := evalExpr_mod_two env rVal hV
    set e1 := envSet env rTmp (valOfNat (x.1 % 2))
    have ha := evalExpr_add_one e1 rVal (by dsimp only [e1]; rw [envSet_ne _ hne.symm, hV])
    set e2 := envSet e1 rVal (valOfNat (x.1 + 1))
    have hs1 := evalExpr_sub_nat e2 rVal rTmp
      (by dsimp only [e2]; rw [envSet_self])
      (by dsimp only [e2, e1]; rw [envSet_ne _ hne, envSet_self]) (by omega)
    set e3 := envSet e2 rVal (valOfNat (x.1 + 1 - x.1 % 2))
    have hs2 := evalExpr_sub_nat e3 rVal rTmp
      (by dsimp only [e3]; rw [envSet_self])
      (by dsimp only [e3, e2, e1]; rw [envSet_ne _ hne, envSet_ne _ hne, envSet_self]) (by omega)
    rw [evalAssigns_cons_eq hm, evalAssigns_cons_eq ha, evalAssigns_cons_eq hs1,
      evalAssigns_singleton_eq hs2]
    dsimp only
    have hsx : x.1.size ≤ (2 * m).size := nat_size_mono' (le_of_lt x.2)
    have hsx1 : (x.1 + 1).size ≤ (2 * m).size := nat_size_mono' (by omega)
    have hsxm : (x.1 + 1 - x.1 % 2).size ≤ (2 * m).size := nat_size_mono' (by omega)
    have hmod : (x.1 % 2).size ≤ 1 := Nat.size_le.mpr (by omega)
    simp only [bitLen_valOfNat]
    omega

/-! ### Pass 1 of `progBenesStep`: `progBenesColour` -/

/-- One cycle-tracing inner loop starting from `(rX, rP)`.
Scratch registers: `rY = base + 3`, `rTmp = base + 4` (with `rS = base`, `rX = base + 1`,
`rP = base + 2`). -/
def progBenesCycleLoop (rSig rInv rVis rA base : ℕ) : DetProg :=
  let rX := base + 1
  let rP := base + 2
  let rY := base + 3
  let rTmp := base + 4
  .while (eEq0 (.get (.var rVis) (.var rP)))
    (.seq
      (seqAssigns
        [(rVis, .set (.var rVis) (.var rP) (.const 1)),
         (rTmp, .mod (.var rX) (.const 2)),
         (rA,   .set (.var rA) (.var rP) (.var rTmp)),
         (rY,   .get (.var rSig) (.var rX))])
      (.seq (progFlipBit rY rTmp)
        (.seq (.assign rX (.get (.var rInv) (.var rY)))
          (.seq (progFlipBit rX rTmp)
            (.assign rP (.div (.var rX) (.const 2)))))))

lemma progBenesCycleLoop_mods (rSig rInv rVis rA base : ℕ) :
    (progBenesCycleLoop rSig rInv rVis rA base).mods ⊆
      insert rVis (insert rA (Finset.Ico (base + 1) (base + 5))) := by
  intro r hr
  simp only [progBenesCycleLoop, progFlipBit, seqAssigns, Stmt.mods, Finset.mem_union,
    Finset.mem_singleton, Finset.mem_insert, Finset.mem_Ico] at hr ⊢
  omega

/-- Complete Pass 1 (`progBenesColour`): computes `colourPairs σ` into `(rVis, rA)`.
Modifies only `rVis, rA` and `base .. base + 4`. -/
def progBenesColour (rM rSig rInv rVis rA base : ℕ) : DetProg :=
  .seq (progReplicateConst rM rVis base (.const 0))
    (.seq (progReplicateConst rM rA base (.const 0))
      (.seq (.assign base (.const 0))
        (.while (eLt (.var base) (.var rM))
          (.seq
            (.ite (eEq0 (.get (.var rVis) (.var base)))
              (.seq (seqAssigns [(base + 1, .add (.var base) (.var base)), (base + 2, .var base)])
                (progBenesCycleLoop rSig rInv rVis rA base))
              .skip)
            (.assign base (.add (.var base) (.const 1)))))))

lemma progBenesColour_mods (rM rSig rInv rVis rA base : ℕ) :
    (progBenesColour rM rSig rInv rVis rA base).mods ⊆
      insert rVis (insert rA (Finset.Ico base (base + 5))) := by
  intro r hr
  simp only [progBenesColour, progBenesCycleLoop, progReplicateConst, progFlipBit, seqAssigns,
    Stmt.mods, Finset.union_empty, Finset.mem_union, Finset.mem_singleton, Finset.mem_insert,
    Finset.mem_Ico] at hr ⊢
  omega

theorem progBenesCycleLoop_spec (rSig rInv rVis rA base : ℕ)
    (hSig : rSig < base) (hInv : rInv < base) (hVis : rVis < base) (hA : rA < base)
    (hVisSig : rVis ≠ rSig) (hVisInv : rVis ≠ rInv) (hASig : rA ≠ rSig) (hAInv : rA ≠ rInv)
    (hAVis : rA ≠ rVis)
    {m : ℕ} (σ : Equiv.Perm (Fin (2 * m)))
    (vis₀ a₀ : Fin m → Bool) (x₀ : Fin (2 * m)) :
    let target := walkCycle (cycleStep σ) m x₀ (vis₀, a₀)
    DetSpec (progBenesCycleLoop rSig rInv rVis rA base)
      (fun env =>
        env rSig = valOfFinNat (fun x => σ x) ∧
        env rInv = valOfFinNat (fun y => σ.symm y) ∧
        env rVis = valOfBits vis₀ ∧
        env rA = valOfBits a₀ ∧
        env (base + 1) = valOfNat x₀.1 ∧
        env (base + 2) = valOfNat (pairOf x₀).1)
      (fun _ env' => env' rVis = valOfBits target.1 ∧ env' rA = valOfBits target.2)
      (fun _ => m * (8 * (2 * m * ((2 * m).size + 3)) + 24 * m + 75 * (2 * m).size + 260) +
        (8 * m + 2 * (2 * m).size + 20)) := by
  intro target
  let M := 2 * m
  set rX := base + 1
  set rP := base + 2
  set rY := base + 3
  set rTmp := base + 4
  have hm_le : m ≤ M := by dsimp only [M]; omega
  have hms : m.size ≤ M.size := nat_size_mono' hm_le
  set Inv : (ℕ → Val) → Prop := fun env =>
    env rSig = valOfFinNat (fun x => σ x) ∧
    env rInv = valOfFinNat (fun y => σ.symm y) ∧
    ∃ (vis a : Fin m → Bool) (x : Fin (2 * m)),
      env rVis = valOfBits vis ∧ env rA = valOfBits a ∧
      env rX = valOfNat x.1 ∧ env rP = valOfNat (pairOf x).1 ∧
      walkCycle (cycleStep σ) (unvisCount vis) x (vis, a) = target
  set V : (ℕ → Val) → ℕ := fun env => valZeroCount (env rVis)
  -- Verify one iteration of the cycle body
  have hBody : DetSpec
      (.seq
        (seqAssigns
          [(rVis, .set (.var rVis) (.var rP) (.const 1)),
           (rTmp, .mod (.var rX) (.const 2)),
           (rA,   .set (.var rA) (.var rP) (.var rTmp)),
           (rY,   .get (.var rSig) (.var rX))])
        (.seq (progFlipBit rY rTmp)
          (.seq (.assign rX (.get (.var rInv) (.var rY)))
            (.seq (progFlipBit rX rTmp)
              (.assign rP (.div (.var rX) (.const 2)))))))
      (fun env => Inv env ∧ (evalExpr env (eEq0 (.get (.var rVis) (.var rP)))).1.toBool = true)
      (fun env env' => Inv env' ∧ V env' < V env)
      (fun _ => 8 * (2 * m * ((2 * m).size + 3)) + 16 * m + 70 * (2 * m).size + 230) := by
    intro env ⟨⟨hLS, hLI, vis, a, x, hVisE, hAE, hXE, hPE, hWalk⟩, hcond⟩
    have hvf : vis (pairOf x) = false := by
      have hc := (evalExpr_eEq0_get_bits env rVis rP hVisE hPE (pairOf x).2).1
      rw [hc] at hcond
      cases h : vis (pairOf x)
      · rfl
      · simp [h] at hcond
    set vis' := Function.update vis (pairOf x) true
    set a' := Function.update a (pairOf x) (sideOf x)
    set y := σ x
    set yF := flipBit m y
    set x' := σ.symm yF
    set xNext := flipBit m x'
    have hxNext : xNext = cycleStep σ x := rfl
    have hWalk' : walkCycle (cycleStep σ) (unvisCount vis') xNext (vis', a') = target := by
      have hdec := unvisCount_update_true vis hvf
      rw [← hWalk, ← hdec]
      simp only [walkCycle, hvf, Bool.false_eq_true, ↓reduceIte, hxNext, vis', a']
    -- Step 1: 4 assignments
    set p1 := seqAssigns
      [(rVis, .set (.var rVis) (.var rP) (.const 1)),
       (rTmp, .mod (.var rX) (.const 2)),
       (rA,   .set (.var rA) (.var rP) (.var rTmp)),
       (rY,   .get (.var rSig) (.var rX))]
    have hs1 := evalExpr_set_const1 env rVis rP (by rw [hVisE, valOfBits_eq_arr]) hPE
    rw [valOfBits_set vis (pairOf x) true, ← valOfBits_eq_arr, ← valOfBits_eq_arr] at hs1
    set e1 := envSet env rVis (valOfBits vis')
    have hm1 := evalExpr_mod_two e1 rX (by dsimp only [e1]; rw [envSet_ne _ (by omega : rX ≠ rVis), hXE])
    set e2 := envSet e1 rTmp (valOfNat (x.1 % 2))
    have hs2 := evalExpr_set e2 rA rP rTmp (v := valOfBool (sideOf x))
      (by dsimp only [e2, e1]; rw [envSet_ne _ (by omega : rA ≠ rTmp), envSet_ne _ hAVis, hAE, valOfBits_eq_arr])
      (by dsimp only [e2, e1]; rw [envSet_ne _ (by omega : rP ≠ rTmp), envSet_ne _ (by omega : rP ≠ rVis), hPE])
      (by dsimp only [e2]; rw [envSet_self, valOfNat_mod_two]; rfl)
    rw [valOfBits_set a (pairOf x) (sideOf x), ← valOfBits_eq_arr, ← valOfBits_eq_arr] at hs2
    set e3 := envSet e2 rA (valOfBits a')
    have hg1 := evalExpr_get e3 rSig rX
      (by dsimp only [e3, e2, e1]; rw [envSet_ne _ hASig.symm, envSet_ne _ (by omega : rSig ≠ rTmp),
          envSet_ne _ hVisSig.symm, hLS, valOfFinNat_eq_arr])
      (by dsimp only [e3, e2, e1]; rw [envSet_ne _ (by omega : rX ≠ rA),
          envSet_ne _ (by omega : rX ≠ rTmp), envSet_ne _ (by omega : rX ≠ rVis), hXE])
    rw [valOfFinNat_getD (fun z => σ z) x.1 x.2, ← valOfFinNat_eq_arr] at hg1
    set e4 := envSet e3 rY (valOfNat y.1)
    have hp1_eval : evalAssigns env
        [(rVis, .set (.var rVis) (.var rP) (.const 1)),
         (rTmp, .mod (.var rX) (.const 2)),
         (rA,   .set (.var rA) (.var rP) (.var rTmp)),
         (rY,   .get (.var rSig) (.var rX))] =
        (e4, 3 + (2 * (valOfBits vis).bitLen + 2 * (valOfNat (pairOf x).1).bitLen + 6) +
          (5 * (valOfNat x.1).bitLen + 4) +
          (2 * (valOfBits a).bitLen + 2 * (valOfNat (pairOf x).1).bitLen +
            2 * (valOfBool (sideOf x)).bitLen) +
          (2 * (valOfFinNat (fun z => σ z)).bitLen + 2 * (valOfNat x.1).bitLen)) := by
      rw [evalAssigns_cons_eq hs1, evalAssigns_cons_eq hm1, evalAssigns_cons_eq hs2,
        evalAssigns_singleton_eq hg1]
      have hη : (valOfFinNat fun z => σ z).bitLen = (valOfFinNat ⇑σ).bitLen := rfl
      exact Prod.ext rfl (by omega)
    -- Compose the 5 stages starting from `env`
    have hP5 := detSpec_assign rP (.div (.var rX) (.const 2))
      (fun e => e rSig = valOfFinNat (fun z => σ z) ∧ e rInv = valOfFinNat (fun w => σ.symm w) ∧
        e rVis = valOfBits vis' ∧ e rA = valOfBits a' ∧ e rX = valOfNat xNext.1)
    have hP4 := detSpec_seq
      (detSpec_weaken (progFlipBit_spec rX rTmp (by omega) x')
        (Pre' := fun e => e rSig = valOfFinNat (fun z => σ z) ∧
          e rInv = valOfFinNat (fun w => σ.symm w) ∧ e rVis = valOfBits vis' ∧
          e rA = valOfBits a' ∧ e rX = valOfNat x'.1)
        (fun _ h => h.2.2.2.2) (fun _ _ _ hp _ => hp) (fun _ _ => le_rfl))
      hP5
      (Post := fun _ e' => Inv e' ∧ V e' < V env)
      (B := fun _ => 1 + (15 * (2 * m).size + 55) + (5 * ((2 * m).size + 2) + 4))
      (by
        rintro e e₁ ⟨h1, h2, h3, h4, _⟩ hX' hfr
        have hnot : ∀ r, r ≠ rX → r ≠ rTmp → r ∉ (progFlipBit rX rTmp).mods := fun r hr1 hr2 hm => by
          have := progFlipBit_mods rX rTmp hm; simp at this; omega
        exact ⟨by rw [hfr rSig (hnot rSig (by omega) (by omega)), h1],
          by rw [hfr rInv (hnot rInv (by omega) (by omega)), h2],
          by rw [hfr rVis (hnot rVis (by omega) (by omega)), h3],
          by rw [hfr rA (hnot rA (by omega) (by omega)), h4], hX'⟩)
      (by
        rintro e e₁ e₂ ⟨h1, h2, h3, h4, _⟩ hX' hp₂ hfr _
        subst hp₂
        have hnot : ∀ r, r ≠ rX → r ≠ rTmp → r ∉ (progFlipBit rX rTmp).mods := fun r hr1 hr2 hm => by
          have := progFlipBit_mods rX rTmp hm; simp at this; omega
        have hd := evalExpr_div_two e₁ rX hX'
        rw [hd]
        dsimp only
        refine ⟨⟨by rw [envSet_ne _ (by omega : rSig ≠ rP), hfr rSig (hnot rSig (by omega) (by omega)), h1],
          by rw [envSet_ne _ (by omega : rInv ≠ rP), hfr rInv (hnot rInv (by omega) (by omega)), h2],
          vis', a', xNext,
          by rw [envSet_ne _ (by omega : rVis ≠ rP), hfr rVis (hnot rVis (by omega) (by omega)), h3],
          by rw [envSet_ne _ (by omega : rA ≠ rP), hfr rA (hnot rA (by omega) (by omega)), h4],
          by rw [envSet_ne _ (by omega : rX ≠ rP), hX'],
          by rw [envSet_self]; rfl, hWalk'⟩, ?_⟩
        simp only [V, envSet_ne _ (by omega : rVis ≠ rP),
          hfr rVis (hnot rVis (by omega) (by omega)), h3, hVisE, valZeroCount_valOfBits]
        have hdec : unvisCount vis' + 1 = unvisCount vis := unvisCount_update_true vis hvf
        omega)
      (by
        rintro e e₁ _ hX' _
        rw [evalExpr_div_two e₁ rX hX']
        dsimp only
        have hsx : (flipBit m x').1.size ≤ (2 * m).size := nat_size_mono' (le_of_lt (flipBit m x').2)
        simp only [bitLen_valOfNat]
        omega)
    have hP3 := detSpec_seq
      (detSpec_assign rX (.get (.var rInv) (.var rY))
        (fun e => e rSig = valOfFinNat (fun z => σ z) ∧ e rInv = valOfFinNat (fun w => σ.symm w) ∧
          e rVis = valOfBits vis' ∧ e rA = valOfBits a' ∧ e rY = valOfNat yF.1))
      hP4
      (Post := fun _ e' => Inv e' ∧ V e' < V env)
      (B := fun _ => 1 + (2 * (1 + 2 * m * ((2 * m).size + 3)) + 2 * ((2 * m).size + 2)) +
        (1 + (15 * (2 * m).size + 55) + (5 * ((2 * m).size + 2) + 4)))
      (by
        rintro e e₁ ⟨h1, h2, h3, h4, hY⟩ rfl _
        have hg := evalExpr_get e rInv rY (by rw [h2, valOfFinNat_eq_arr]) hY
        rw [valOfFinNat_getD (fun w => σ.symm w) yF.1 yF.2, ← valOfFinNat_eq_arr] at hg
        rw [hg]
        dsimp only
        exact ⟨by rw [envSet_ne _ (by omega : rSig ≠ rX), h1],
          by rw [envSet_ne _ (by omega : rInv ≠ rX), h2],
          by rw [envSet_ne _ (by omega : rVis ≠ rX), h3],
          by rw [envSet_ne _ (by omega : rA ≠ rX), h4],
          by rw [envSet_self]⟩)
      (fun _ _ _ _ _ hp _ _ => hp)
      (by
        rintro e e₁ ⟨_, h2, _, _, hY⟩ _ _
        have hg := evalExpr_get e rInv rY (by rw [h2, valOfFinNat_eq_arr]) hY
        rw [← valOfFinNat_eq_arr] at hg
        rw [hg]
        dsimp only
        have hblI := bitLen_valOfFinNat_le (fun w => σ.symm w)
        have hsy := nat_size_mono' (le_of_lt yF.2)
        have hη : (valOfFinNat fun w => σ.symm w).bitLen = (valOfFinNat ⇑σ.symm).bitLen := rfl
        simp only [bitLen_valOfNat]
        omega)
    have hP2 := detSpec_seq
      (detSpec_weaken (progFlipBit_spec rY rTmp (by omega) y)
        (Pre' := fun e => e rSig = valOfFinNat (fun z => σ z) ∧
          e rInv = valOfFinNat (fun w => σ.symm w) ∧ e rVis = valOfBits vis' ∧
          e rA = valOfBits a' ∧ e rY = valOfNat y.1)
        (fun _ h => h.2.2.2.2) (fun _ _ _ hp _ => hp) (fun _ _ => le_rfl))
      hP3
      (Post := fun _ e' => Inv e' ∧ V e' < V env)
      (B := fun _ => 1 + (15 * (2 * m).size + 55) +
        (1 + (2 * (1 + 2 * m * ((2 * m).size + 3)) + 2 * ((2 * m).size + 2)) +
          (1 + (15 * (2 * m).size + 55) + (5 * ((2 * m).size + 2) + 4))))
      (by
        rintro e e₁ ⟨h1, h2, h3, h4, _⟩ hY' hfr
        have hnot : ∀ r, r ≠ rY → r ≠ rTmp → r ∉ (progFlipBit rY rTmp).mods := fun r hr1 hr2 hm => by
          have := progFlipBit_mods rY rTmp hm; simp at this; omega
        exact ⟨by rw [hfr rSig (hnot rSig (by omega) (by omega)), h1],
          by rw [hfr rInv (hnot rInv (by omega) (by omega)), h2],
          by rw [hfr rVis (hnot rVis (by omega) (by omega)), h3],
          by rw [hfr rA (hnot rA (by omega) (by omega)), h4], hY'⟩)
      (fun _ _ _ _ _ hp _ _ => hp)
      (fun _ _ _ _ _ => le_rfl)
    have hP1 := detSpec_seq (detSpec_seqAssigns
        [(rVis, .set (.var rVis) (.var rP) (.const 1)),
         (rTmp, .mod (.var rX) (.const 2)),
         (rA,   .set (.var rA) (.var rP) (.var rTmp)),
         (rY,   .get (.var rSig) (.var rX))]
        (fun e => e = env))
      hP2
      (Post := fun _ e' => Inv e' ∧ V e' < V env)
      (B := fun _ => 8 * (2 * m * ((2 * m).size + 3)) + 16 * m + 70 * (2 * m).size + 230)
      (by
        rintro _ e₁ rfl rfl _
        rw [hp1_eval]
        dsimp only [e4, e3, e2, e1]
        exact ⟨by simp [envSet_ne _ (by omega : rSig ≠ rY), envSet_ne _ hASig.symm,
            envSet_ne _ (by omega : rSig ≠ rTmp), envSet_ne _ hVisSig.symm, hLS],
          by simp [envSet_ne _ (by omega : rInv ≠ rY), envSet_ne _ hAInv.symm,
            envSet_ne _ (by omega : rInv ≠ rTmp), envSet_ne _ hVisInv.symm, hLI],
          by simp [envSet_ne _ (by omega : rVis ≠ rY), envSet_ne _ hAVis.symm,
            envSet_ne _ (by omega : rVis ≠ rTmp)],
          by simp [envSet_ne _ (by omega : rA ≠ rY)],
          by simp⟩)
      (fun _ _ _ _ _ hp _ _ => hp)
      (by
        rintro _ e₁ rfl _ _
        rw [hp1_eval]
        dsimp only
        have hblV := bitLen_valOfBits_le vis
        have hblA := bitLen_valOfBits_le a
        have hblS := bitLen_valOfFinNat_le (fun z => σ z)
        have hblB := bitLen_valOfBool_le (sideOf x)
        have hη : (valOfFinNat fun z => σ z).bitLen = (valOfFinNat ⇑σ).bitLen := rfl
        have hsx : x.1.size ≤ (2 * m).size := nat_size_mono' (le_of_lt x.2)
        have hsp : (pairOf x).1.size ≤ (2 * m).size := nat_size_mono' (le_trans (le_of_lt (pairOf x).2) hm_le)
        simp only [bitLen_valOfNat]
        omega)
    exact hP1 env rfl
  have hLoop := detSpec_while_uniform (eEq0 (.get (.var rVis) (.var rP))) _ Inv V
    (fun _ => 8 * (2 * m * ((2 * m).size + 3)) + 16 * m + 70 * (2 * m).size + 230)
    (8 * (2 * m * ((2 * m).size + 3)) + 24 * m + 75 * (2 * m).size + 260)
    (8 * m + 2 * (2 * m).size + 20)
    hBody
    (by
      rintro env ⟨_, _, vis, _, x, hVisE, _, _, hPE, _⟩ _
      have hg := (evalExpr_eEq0_get_bits env rVis rP hVisE hPE (pairOf x).2).2
      have hblV := bitLen_valOfBits_le vis
      have hsp : (pairOf x).1.size ≤ (2 * m).size := nat_size_mono' (le_trans (le_of_lt (pairOf x).2) hm_le)
      simp only [bitLen_valOfNat] at hg
      omega)
    (by
      rintro env ⟨_, _, vis, _, x, hVisE, _, _, hPE, _⟩ _
      have hg := (evalExpr_eEq0_get_bits env rVis rP hVisE hPE (pairOf x).2).2
      have hblV := bitLen_valOfBits_le vis
      have hsp : (pairOf x).1.size ≤ (2 * m).size := nat_size_mono' (le_trans (le_of_lt (pairOf x).2) hm_le)
      simp only [bitLen_valOfNat] at hg
      omega)
  refine detSpec_weaken hLoop ?_ ?_ ?_
  · rintro env ⟨h1, h2, h3, h4, h5, h6⟩
    refine ⟨h1, h2, vis₀, a₀, x₀, h3, h4, h5, h6, ?_⟩
    exact walkCycle_fuel_irrel (cycleStep σ) (unvisCount vis₀) m x₀ vis₀ a₀ le_rfl (unvisCount_le vis₀)
  · rintro env env' _ ⟨⟨_, _, vis, a, x, hVisE, hAE, _, hPE, hWalk⟩, hcond⟩ _
    have hvt : vis (pairOf x) = true := by
      have hc := (evalExpr_eEq0_get_bits env' rVis rP hVisE hPE (pairOf x).2).1
      rw [hc] at hcond
      cases h : vis (pairOf x)
      · simp [h] at hcond
      · rfl
    have hEq : (vis, a) = target := by
      rw [← hWalk]
      cases hu : unvisCount vis with
      | zero => rfl
      | succ u => rw [walkCycle]; simp only [hvt, ↓reduceIte]
    rw [hVisE, hAE, ← hEq]
    exact ⟨rfl, rfl⟩
  · rintro env ⟨_, _, h3, _, _, _⟩
    have hV : V env ≤ m := by
      simp only [V, h3, valZeroCount_valOfBits]
      exact unvisCount_le vis₀
    have hmul := Nat.mul_le_mul_right
      (8 * (2 * m * ((2 * m).size + 3)) + 24 * m + 75 * (2 * m).size + 260) hV
    exact Nat.add_le_add_right hmul _

theorem progBenesColour_spec (rM rSig rInv rVis rA base : ℕ)
    (hM : rM < base) (hSig : rSig < base) (hInv : rInv < base)
    (hVis : rVis < base) (hA : rA < base)
    (hVisM : rVis ≠ rM) (hVisSig : rVis ≠ rSig) (hVisInv : rVis ≠ rInv)
    (hAM : rA ≠ rM) (hASig : rA ≠ rSig) (hAInv : rA ≠ rInv) (hAVis : rA ≠ rVis)
    {m : ℕ} (σ : Equiv.Perm (Fin (2 * m))) :
    DetSpec (progBenesColour rM rSig rInv rVis rA base)
      (fun env => env rM = valOfNat m ∧
        env rSig = valOfFinNat (fun x => σ x) ∧
        env rInv = valOfFinNat (fun y => σ.symm y))
      (fun _ env' => env' rVis = valOfBits (colourPairs σ).1 ∧ env' rA = valOfBits (colourPairs σ).2)
      (fun _ =>
        m * (m * (8 * (2 * m * ((2 * m).size + 3)) + 24 * m + 75 * (2 * m).size + 260) +
          16 * m + 18 * (2 * m).size + 100) +
        2 * (m * (6 * m + 7 * m.size + 39)) + 20 * (2 * m).size + 90) := by
  let M := 2 * m
  have hm_le : m ≤ M := by dsimp only [M]; omega
  have hms : m.size ≤ (2 * m).size := nat_size_mono' hm_le
  set stOf : ℕ → (Fin m → Bool) × (Fin m → Bool) :=
    fun s => colourPairsAux (cycleStep σ) s (fun _ => false, fun _ => false)
  set Inv : (ℕ → Val) → Prop := fun env =>
    env rM = valOfNat m ∧ env rSig = valOfFinNat (fun x => σ x) ∧
    env rInv = valOfFinNat (fun y => σ.symm y) ∧
    ∃ s ≤ m, env base = valOfNat s ∧
      env rVis = valOfBits (stOf s).1 ∧ env rA = valOfBits (stOf s).2
  set V : (ℕ → Val) → ℕ := fun env =>
    match natOfVal (env base) with
    | some s => m - s
    | none => 0
  let innerStepCost := m * (8 * (2 * m * ((2 * m).size + 3)) + 24 * m + 75 * (2 * m).size + 260) +
    (8 * m + 2 * (2 * m).size + 20)
  have hBody : DetSpec
      (.seq
        (.ite (eEq0 (.get (.var rVis) (.var base)))
          (.seq (seqAssigns [(base + 1, .add (.var base) (.var base)), (base + 2, .var base)])
            (progBenesCycleLoop rSig rInv rVis rA base))
          .skip)
        (.assign base (.add (.var base) (.const 1))))
      (fun env => Inv env ∧ (evalExpr env (eLt (.var base) (.var rM))).1.toBool = true)
      (fun env env' => Inv env' ∧ V env' < V env)
      (fun _ => innerStepCost + 8 * m + 10 * (2 * m).size + 55) := by
    intro env ⟨⟨hLM, hLS, hLI, s, hs, hS, hVisE, hAE⟩, hcond⟩
    have hlt : s < m := by
      rw [(evalExpr_eLt_nat env base rM hS hLM).1] at hcond
      exact of_decide_eq_true hcond
    have hThen : DetSpec
        (.seq (seqAssigns [(base + 1, .add (.var base) (.var base)), (base + 2, .var base)])
          (progBenesCycleLoop rSig rInv rVis rA base))
        (fun e => env = e ∧ (evalExpr e (eEq0 (.get (.var rVis) (.var base)))).1.toBool = true)
        (fun _ e' => e' rM = valOfNat m ∧ e' rSig = valOfFinNat (fun x => σ x) ∧
          e' rInv = valOfFinNat (fun y => σ.symm y) ∧ e' base = valOfNat s ∧
          e' rVis = valOfBits (stOf (s + 1)).1 ∧ e' rA = valOfBits (stOf (s + 1)).2)
        (fun _ => 1 + (1 + 4 * (valOfNat s).bitLen + (valOfNat s).bitLen) + innerStepCost) := by
      refine detSpec_seq
        (detSpec_seqAssigns [(base + 1, .add (.var base) (.var base)), (base + 2, .var base)] _)
        (progBenesCycleLoop_spec rSig rInv rVis rA base hSig hInv hVis hA hVisSig hVisInv hASig
          hAInv hAVis σ (stOf s).1 (stOf s).2 (portOf ⟨s, hlt⟩ false))
        ?_ ?_ ?_
      · rintro _ e₁ ⟨rfl, _⟩ rfl _
        have ha := evalExpr_add_nat env base base hS hS
        have hv : evalExpr (envSet env (base + 1) (valOfNat (s + s))) (.var base) =
            (valOfNat s, (valOfNat s).bitLen) := by
          rw [evalExpr_var, envSet_ne _ (by omega : base ≠ base + 1), hS]
        rw [evalAssigns_cons_eq ha, evalAssigns_singleton_eq hv]
        dsimp only
        refine ⟨by simp [envSet_ne _ (by omega : rSig ≠ base + 2),
            envSet_ne _ (by omega : rSig ≠ base + 1), hLS],
          by simp [envSet_ne _ (by omega : rInv ≠ base + 2),
            envSet_ne _ (by omega : rInv ≠ base + 1), hLI],
          by simp [envSet_ne _ (by omega : rVis ≠ base + 2),
            envSet_ne _ (by omega : rVis ≠ base + 1), hVisE],
          by simp [envSet_ne _ (by omega : rA ≠ base + 2),
            envSet_ne _ (by omega : rA ≠ base + 1), hAE],
          by simp [envSet_ne _ (by omega : base + 1 ≠ base + 2), portOf, Nat.two_mul],
          by simp [portOf, pairOf, pairEquiv]⟩
      · rintro _ e₁ e₂ ⟨rfl, hcb⟩ rfl ⟨hV2, hA2⟩ hfr₁ hfr₂
        have hnot1 : ∀ r, r ≠ base + 1 → r ≠ base + 2 →
            r ∉ (seqAssigns [(base + 1, .add (.var base) (.var base)), (base + 2, .var base)]).mods :=
          fun r hr1 hr2 hm => by
            have := seqAssigns_mods _ hm
            simp [hr1, hr2] at this
        have hnot2 : ∀ r, r ≠ rVis → r ≠ rA → r < base + 1 →
            r ∉ (progBenesCycleLoop rSig rInv rVis rA base).mods :=
          fun r hr1 hr2 hr3 hm => by
            have := progBenesCycleLoop_mods rSig rInv rVis rA base hm
            simp only [Finset.mem_insert, Finset.mem_Ico, hr1, hr2, false_or] at this; omega
        have hvsf : (stOf s).1 ⟨s, hlt⟩ = false := by
          have hc := (evalExpr_eEq0_get_bits env rVis base hVisE hS hlt).1
          rw [hc] at hcb
          cases h : (stOf s).1 ⟨s, hlt⟩
          · rfl
          · simp [h] at hcb
        have hstNext : stOf (s + 1) =
            walkCycle (cycleStep σ) m (portOf ⟨s, hlt⟩ false) (stOf s) := by
          simp only [stOf, colourPairsAux, hlt, ↓reduceDIte, hvsf, Bool.false_eq_true, ↓reduceIte]
        rw [hstNext]
        exact ⟨by rw [hfr₂ rM (hnot2 rM hVisM.symm hAM.symm (by omega)),
              hfr₁ rM (hnot1 rM (by omega) (by omega)), hLM],
          by rw [hfr₂ rSig (hnot2 rSig hVisSig.symm hASig.symm (by omega)),
              hfr₁ rSig (hnot1 rSig (by omega) (by omega)), hLS],
          by rw [hfr₂ rInv (hnot2 rInv hVisInv.symm hAInv.symm (by omega)),
              hfr₁ rInv (hnot1 rInv (by omega) (by omega)), hLI],
          by rw [hfr₂ base (hnot2 base (by omega) (by omega) (by omega)),
              hfr₁ base (hnot1 base (by omega) (by omega)), hS], hV2, hA2⟩
      · rintro _ e₁ ⟨rfl, _⟩ rfl _
        have ha := evalExpr_add_nat env base base hS hS
        have hv : evalExpr (envSet env (base + 1) (valOfNat (s + s))) (.var base) =
            (valOfNat s, (valOfNat s).bitLen) := by
          rw [evalExpr_var, envSet_ne _ (by omega : base ≠ base + 1), hS]
        rw [evalAssigns_cons_eq ha, evalAssigns_singleton_eq hv]
        dsimp only
        omega
    have hElse : DetSpec .skip
        (fun e => env = e ∧ (evalExpr e (eEq0 (.get (.var rVis) (.var base)))).1.toBool = false)
        (fun _ e' => e' rM = valOfNat m ∧ e' rSig = valOfFinNat (fun x => σ x) ∧
          e' rInv = valOfFinNat (fun y => σ.symm y) ∧ e' base = valOfNat s ∧
          e' rVis = valOfBits (stOf (s + 1)).1 ∧ e' rA = valOfBits (stOf (s + 1)).2)
        (fun _ => 1) := by
      refine detSpec_weaken (detSpec_skip _) (fun _ _ => trivial) ?_ (fun _ _ => le_rfl)
      rintro _ e' ⟨rfl, hcb⟩ he' _
      rw [he']
      have hvst : (stOf s).1 ⟨s, hlt⟩ = true := by
        have hc := (evalExpr_eEq0_get_bits env rVis base hVisE hS hlt).1
        rw [hc] at hcb
        cases h : (stOf s).1 ⟨s, hlt⟩
        · simp [h] at hcb
        · rfl
      have hstNext : stOf (s + 1) = stOf s := by
        simp only [stOf, colourPairsAux, hlt, ↓reduceDIte, hvst, ↓reduceIte]
      rw [hstNext]
      exact ⟨hLM, hLS, hLI, hS, hVisE, hAE⟩
    have hIte := detSpec_ite hThen hElse
    have hFull := detSpec_seq hIte
      (detSpec_assign base (.add (.var base) (.const 1)) (fun _ => True))
      (Post := fun _ e' => Inv e' ∧ V e' < V env)
      (B := fun _ => innerStepCost + 8 * m + 10 * (2 * m).size + 55)
      (fun _ _ _ _ _ => trivial)
      (by
        rintro _ e₁ e₂ rfl ⟨h1, h2, h3, h4, h5, h6⟩ rfl _ _
        rw [evalExpr_add_one e₁ base h4]
        dsimp only
        refine ⟨⟨by rw [envSet_ne _ (by omega : rM ≠ base), h1],
          by rw [envSet_ne _ (by omega : rSig ≠ base), h2],
          by rw [envSet_ne _ (by omega : rInv ≠ base), h3],
          s + 1, by omega, by rw [envSet_self],
          by rw [envSet_ne _ (by omega : rVis ≠ base), h5],
          by rw [envSet_ne _ (by omega : rA ≠ base), h6]⟩, ?_⟩
        simp only [V, envSet_self, hS, natOfVal_valOfNat]
        omega)
      (by
        rintro _ e₁ rfl ⟨_, _, _, h4, _, _⟩ _
        rw [evalExpr_add_one e₁ base h4]
        dsimp only
        have hg := (evalExpr_eEq0_get_bits env rVis base hVisE hS hlt).2
        have hblV := bitLen_valOfBits_le (stOf s).1
        have hss : s.size ≤ (2 * m).size := nat_size_mono' (le_trans (le_of_lt hlt) hm_le)
        simp only [bitLen_valOfNat] at hg ⊢
        split_ifs <;> omega)
    exact hFull env rfl
  have hLoop := detSpec_while_uniform (eLt (.var base) (.var rM)) _ Inv V
    (fun _ => innerStepCost + 8 * m + 10 * (2 * m).size + 55)
    (innerStepCost + 8 * m + 15 * (2 * m).size + 75)
    (5 * (2 * m).size + 17)
    hBody
    (by
      rintro env ⟨hLM, _, _, s, hs, hS, _, _⟩ _
      have hg := evalExpr_eLt_nat_cost_le env base rM hS hLM hs
      omega)
    (by
      rintro env ⟨hLM, _, _, s, hs, hS, _, _⟩ _
      have hg := evalExpr_eLt_nat_cost_le env base rM hS hLM hs
      omega)
  have hS3 := detSpec_seq
    (detSpec_assign base (.const 0)
      (fun env => env rM = valOfNat m ∧ env rSig = valOfFinNat (fun x => σ x) ∧
        env rInv = valOfFinNat (fun y => σ.symm y) ∧
        env rVis = .arr (List.replicate m (.int 0)) ∧ env rA = .arr (List.replicate m (.int 0))))
    hLoop
    (Post := fun _ env' => env' rVis = valOfBits (colourPairs σ).1 ∧
      env' rA = valOfBits (colourPairs σ).2)
    (B := fun _ => 1 + 2 + (m * (innerStepCost + 8 * m + 15 * (2 * m).size + 75) + (5 * (2 * m).size + 17)))
    (by
      rintro env env₁ ⟨h1, h2, h3, h4, h5⟩ rfl _
      rw [evalExpr_const_zero]
      dsimp only
      have hrep0 : Val.arr (List.replicate m (.int 0)) = valOfBits (fun _ : Fin m => false) := by
        rw [valOfBits_eq_arr]
        congr 1
        refine List.ext_getElem (by simp) fun i hi₁ hi₂ => ?_
        simp [valOfBool]
      exact ⟨by rw [envSet_ne _ (by omega : rM ≠ base), h1],
        by rw [envSet_ne _ (by omega : rSig ≠ base), h2],
        by rw [envSet_ne _ (by omega : rInv ≠ base), h3],
        0, Nat.zero_le m, by rw [envSet_self],
        by rw [envSet_ne _ (by omega : rVis ≠ base), h4, hrep0]; rfl,
        by rw [envSet_ne _ (by omega : rA ≠ base), h5, hrep0]; rfl⟩)
    (by
      rintro env env₁ env₂ _ _ ⟨⟨hLM, _, _, s, hs, hS, hVisE, hAE⟩, hcond⟩ _ _
      have hnlt : ¬ s < m := by
        rw [(evalExpr_eLt_nat env₂ base rM hS hLM).1] at hcond
        exact of_decide_eq_false hcond
      have hsm : s = m := by omega
      subst hsm
      exact ⟨hVisE, hAE⟩)
    (by
      rintro env env₁ _ rfl _
      rw [evalExpr_const_zero]
      dsimp only
      simp only [V, envSet_self, natOfVal_valOfNat, Nat.sub_zero]
      omega)
  have hRepA := detSpec_weaken
    (progReplicateConst_spec rM rA base (.const 0) (.int 0) 2 hAM (by omega) (by omega)
      (fun _ => evalExpr_const_zero _) m)
    (Pre' := fun env => env rM = valOfNat m ∧ env rSig = valOfFinNat (fun x => σ x) ∧
      env rInv = valOfFinNat (fun y => σ.symm y) ∧ env rVis = .arr (List.replicate m (.int 0)))
    (fun _ h => h.1) (fun _ _ _ hp _ => hp) (fun _ _ => le_rfl)
  have hS2 := detSpec_seq hRepA hS3
    (Post := fun _ env' => env' rVis = valOfBits (colourPairs σ).1 ∧
      env' rA = valOfBits (colourPairs σ).2)
    (B := fun _ => 1 + (m * (6 * m + 7 * m.size + 39) + (5 * m.size + 25)) +
      (1 + 2 + (m * (innerStepCost + 8 * m + 15 * (2 * m).size + 75) + (5 * (2 * m).size + 17))))
    (by
      rintro env env₁ ⟨h1, h2, h3, h4⟩ ⟨hA₁, _⟩ hfr
      have hnot : ∀ r, r ≠ rA → r ≠ base →
          r ∉ (progReplicateConst rM rA base (.const 0)).mods := fun r hr1 hr2 hm => by
        have := progReplicateConst_mods rM rA base (.const 0) hm; simp at this; omega
      exact ⟨by rw [hfr rM (hnot rM hAM.symm (by omega)), h1],
        by rw [hfr rSig (hnot rSig hASig.symm (by omega)), h2],
        by rw [hfr rInv (hnot rInv hAInv.symm (by omega)), h3],
        by rw [hfr rVis (hnot rVis hAVis.symm (by omega)), h4], hA₁⟩)
    (fun _ _ _ _ _ hp _ _ => hp)
    (by
      intro env env₁ _ _ _
      simp only [Val.bitLen_int, Int.natAbs_zero, Nat.size_zero]
      have hmul : m * (2 * (m * (1 + (0 + 2))) + 7 * m.size + 2 + (0 + 2) + 35) =
          m * (6 * m + 7 * m.size + 39) := by ring
      omega)
  have hRepV := detSpec_weaken
    (progReplicateConst_spec rM rVis base (.const 0) (.int 0) 2 hVisM (by omega) (by omega)
      (fun _ => evalExpr_const_zero _) m)
    (Pre' := fun env => env rM = valOfNat m ∧ env rSig = valOfFinNat (fun x => σ x) ∧
      env rInv = valOfFinNat (fun y => σ.symm y))
    (fun _ h => h.1) (fun _ _ _ hp _ => hp) (fun _ _ => le_rfl)
  refine detSpec_seq hRepV hS2 ?_ (fun _ _ _ _ _ hp _ _ => hp) ?_
  · rintro env env₁ ⟨h1, h2, h3⟩ ⟨hV₁, _⟩ hfr
    have hnot : ∀ r, r ≠ rVis → r ≠ base →
        r ∉ (progReplicateConst rM rVis base (.const 0)).mods := fun r hr1 hr2 hm => by
      have := progReplicateConst_mods rM rVis base (.const 0) hm; simp at this; omega
    exact ⟨by rw [hfr rM (hnot rM hVisM.symm (by omega)), h1],
      by rw [hfr rSig (hnot rSig hVisSig.symm (by omega)), h2],
      by rw [hfr rInv (hnot rInv hVisInv.symm (by omega)), h3], hV₁⟩
  · intro env env₁ _ _ _
    simp only [Val.bitLen_int, Int.natAbs_zero, Nat.size_zero]
    have hmul : m * (2 * (m * (1 + (0 + 2))) + 7 * m.size + 2 + (0 + 2) + 35) =
        m * (6 * m + 7 * m.size + 39) := by ring
    have hinner : m * (innerStepCost + 8 * m + 15 * (2 * m).size + 75) =
        m * (m * (8 * (2 * m * ((2 * m).size + 3)) + 24 * m + 75 * (2 * m).size + 260) +
          16 * m + 17 * (2 * m).size + 95) := by
      dsimp only [innerStepCost]; ring
    have hmono : m * (m * (8 * (2 * m * ((2 * m).size + 3)) + 24 * m + 75 * (2 * m).size + 260) +
          16 * m + 17 * (2 * m).size + 95) ≤
        m * (m * (8 * (2 * m * ((2 * m).size + 3)) + 24 * m + 75 * (2 * m).size + 260) +
          16 * m + 18 * (2 * m).size + 100) := by
      exact Nat.mul_le_mul_left m (by omega)
    omega

/-! ### Pass 2 of `progBenesStep`: `progBenesSplit` and combined `progBenesStep` -/

/-- Pass 2 (`progBenesSplit`): from `rM = m`, `rSig = σ`, `rA = cycleA σ`, computes
`rB = cycleB σ`, `rS0 = cycleS0 σ`, `rS1 = cycleS1 σ`.
Modifies only `rB, rS0, rS1` and `base .. base + 5`. -/
def progBenesSplit (rM rSig rA rB rS0 rS1 base : ℕ) : DetProg :=
  let rP := base
  let rTmp := base + 1
  let rX := base + 2
  let rY := base + 3
  let rQ := base + 4
  let rTmp2 := base + 5
  .seq (progReplicateConst rM rB rP (.const 0))
    (.seq (progReplicateConst rM rS0 rP (.const 0))
      (.seq (progReplicateConst rM rS1 rP (.const 0))
        (.seq (.assign rP (.const 0))
          (.while (eLt (.var rP) (.var rM))
            (.seq
              (seqAssigns
                [(rTmp,  .get (.var rA) (.var rP)),
                 (rX,    .add (.var rP) (.var rP)),
                 (rX,    .add (.var rX) (.var rTmp)),
                 (rY,    .get (.var rSig) (.var rX)),
                 (rQ,    .div (.var rY) (.const 2)),
                 (rS0,   .set (.var rS0) (.var rP) (.var rQ)),
                 (rTmp2, .mod (.var rY) (.const 2)),
                 (rB,    .set (.var rB) (.var rQ) (.var rTmp2))])
              (seqAssigns
                [(rTmp,  .sub (.const 1) (.var rTmp)),
                 (rX,    .add (.var rP) (.var rP)),
                 (rX,    .add (.var rX) (.var rTmp)),
                 (rY,    .get (.var rSig) (.var rX)),
                 (rQ,    .div (.var rY) (.const 2)),
                 (rS1,   .set (.var rS1) (.var rP) (.var rQ)),
                 (rP,    .add (.var rP) (.const 1))]))))))

lemma progBenesSplit_mods (rM rSig rA rB rS0 rS1 base : ℕ) :
    (progBenesSplit rM rSig rA rB rS0 rS1 base).mods ⊆
      insert rB (insert rS0 (insert rS1 (Finset.Ico base (base + 6)))) := by
  intro r hr
  simp only [progBenesSplit, progReplicateConst, seqAssigns, Stmt.mods, Finset.mem_union,
    Finset.mem_singleton, Finset.mem_insert, Finset.mem_Ico] at hr ⊢
  omega

theorem progBenesSplit_spec (rM rSig rA rB rS0 rS1 base : ℕ)
    (hM : rM < base) (hSig : rSig < base) (hA : rA < base)
    (hB : rB < base) (hS0 : rS0 < base) (hS1 : rS1 < base)
    (hBM : rB ≠ rM) (hBSig : rB ≠ rSig) (hBA : rB ≠ rA)
    (hS0M : rS0 ≠ rM) (hS0Sig : rS0 ≠ rSig) (hS0A : rS0 ≠ rA) (hS0B : rS0 ≠ rB)
    (hS1M : rS1 ≠ rM) (hS1Sig : rS1 ≠ rSig) (hS1A : rS1 ≠ rA) (hS1B : rS1 ≠ rB)
    (hS1S0 : rS1 ≠ rS0)
    {m : ℕ} (σ : Equiv.Perm (Fin (2 * m))) :
    DetSpec (progBenesSplit rM rSig rA rB rS0 rS1 base)
      (fun env => env rM = valOfNat m ∧
        env rSig = valOfFinNat (fun x => σ x) ∧
        env rA = valOfBits (cycleA σ))
      (fun _ env' =>
        env' rB = valOfBits (cycleB σ) ∧
        env' rS0 = valOfFinNat (fun p => cycleS0 σ p) ∧
        env' rS1 = valOfFinNat (fun p => cycleS1 σ p))
      (fun _ =>
        m * (12 * (2 * m * ((2 * m).size + 3)) + 36 * m + 65 * (2 * m).size + 240) +
        3 * (m * (6 * m + 7 * m.size + 39)) + 25 * (2 * m).size + 120) := by
  let M := 2 * m
  set rP := base
  set rTmp := base + 1
  set rX := base + 2
  set rY := base + 3
  set rQ := base + 4
  set rTmp2 := base + 5
  have hm_le : m ≤ 2 * m := by omega
  have hms : m.size ≤ (2 * m).size := nat_size_mono' hm_le
  set pS0 : ℕ → Fin m → ℕ := fun i p => if p.1 < i then (cycleS0 σ p).1 else 0
  set pS1 : ℕ → Fin m → ℕ := fun i p => if p.1 < i then (cycleS1 σ p).1 else 0
  set bOf : ℕ → Fin m → Bool := fun i => cycleBAux σ i (fun _ => false)
  have hbl_pS0 : ∀ i, (valOfFinVec valOfNat (pS0 i)).bitLen ≤ 1 + m * ((2 * m).size + 3) := by
    intro i
    have h := bitLen_valOfFinVec_le (enc := valOfNat) (f := pS0 i) (B := (2 * m).size + 2)
      (fun p => by
        simp only [bitLen_valOfNat, pS0]
        split_ifs
        · have := nat_size_mono' (le_trans (le_of_lt (cycleS0 σ p).2) hm_le); omega
        · simp)
    simpa only [show 1 + ((2 * m).size + 2) = (2 * m).size + 3 by omega] using h
  have hbl_pS1 : ∀ i, (valOfFinVec valOfNat (pS1 i)).bitLen ≤ 1 + m * ((2 * m).size + 3) := by
    intro i
    have h := bitLen_valOfFinVec_le (enc := valOfNat) (f := pS1 i) (B := (2 * m).size + 2)
      (fun p => by
        simp only [bitLen_valOfNat, pS1]
        split_ifs
        · have := nat_size_mono' (le_trans (le_of_lt (cycleS1 σ p).2) hm_le); omega
        · simp)
    simpa only [show 1 + ((2 * m).size + 2) = (2 * m).size + 3 by omega] using h
  set Inv : (ℕ → Val) → Prop := fun env =>
    env rM = valOfNat m ∧ env rSig = valOfFinNat (fun x => σ x) ∧
    env rA = valOfBits (cycleA σ) ∧
    ∃ i ≤ m, env rP = valOfNat i ∧
      env rB = valOfBits (bOf i) ∧
      env rS0 = valOfFinVec valOfNat (pS0 i) ∧
      env rS1 = valOfFinVec valOfNat (pS1 i)
  set V : (ℕ → Val) → ℕ := fun env =>
    match natOfVal (env rP) with
    | some i => m - i
    | none => 0
  set blk1 : List (ℕ × Expr) :=
    [(rTmp,  .get (.var rA) (.var rP)),
     (rX,    .add (.var rP) (.var rP)),
     (rX,    .add (.var rX) (.var rTmp)),
     (rY,    .get (.var rSig) (.var rX)),
     (rQ,    .div (.var rY) (.const 2)),
     (rS0,   .set (.var rS0) (.var rP) (.var rQ)),
     (rTmp2, .mod (.var rY) (.const 2)),
     (rB,    .set (.var rB) (.var rQ) (.var rTmp2))]
  set blk2 : List (ℕ × Expr) :=
    [(rTmp,  .sub (.const 1) (.var rTmp)),
     (rX,    .add (.var rP) (.var rP)),
     (rX,    .add (.var rX) (.var rTmp)),
     (rY,    .get (.var rSig) (.var rX)),
     (rQ,    .div (.var rY) (.const 2)),
     (rS1,   .set (.var rS1) (.var rP) (.var rQ)),
     (rP,    .add (.var rP) (.const 1))]
  have hBody : DetSpec (.seq (seqAssigns blk1) (seqAssigns blk2))
      (fun env => Inv env ∧ (evalExpr env (eLt (.var rP) (.var rM))).1.toBool = true)
      (fun env env' => Inv env' ∧ V env' < V env)
      (fun _ => 12 * (2 * m * ((2 * m).size + 3)) + 36 * m + 60 * (2 * m).size + 215) := by
    intro env ⟨⟨hLM, hLS, hLA, i, hi, hP, hBE, hS0E, hS1E⟩, hcond⟩
    have hlt : i < m := by
      rw [(evalExpr_eLt_nat env rP rM hP hLM).1] at hcond
      exact of_decide_eq_true hcond
    set p : Fin m := ⟨i, hlt⟩
    set bit0 : Bool := cycleA σ p
    set x0 : Fin (2 * m) := portOf p bit0
    set y0 : Fin (2 * m) := σ x0
    set q0 : Fin m := pairOf y0
    set bit1 : Bool := !bit0
    set x1 : Fin (2 * m) := portOf p bit1
    set y1 : Fin (2 * m) := σ x1
    set q1 : Fin m := pairOf y1
    -- Block 1 evaluation
    have hgA := evalExpr_get env rA rP (by rw [hLA, valOfBits_eq_arr]) hP
    rw [valOfBits_getD (cycleA σ) i hlt, ← valOfBits_eq_arr] at hgA
    set e1 := envSet env rTmp (valOfBool bit0)
    have ha1 := evalExpr_add_nat e1 rP rP
      (by dsimp only [e1]; rw [envSet_ne _ (by omega : rP ≠ rTmp), hP])
      (by dsimp only [e1]; rw [envSet_ne _ (by omega : rP ≠ rTmp), hP])
    set e2 := envSet e1 rX (valOfNat (i + i))
    have ha2 := evalExpr_add_nat e2 rX rTmp
      (by dsimp only [e2]; rw [envSet_self])
      (by dsimp only [e2, e1]; rw [envSet_ne _ (by omega : rTmp ≠ rX), envSet_self,
          valOfBool_eq_valOfNat])
    have hx0_eq : i + i + (if bit0 then 1 else 0) = x0.1 := by
      simp [x0, portOf, p]; omega
    rw [hx0_eq] at ha2
    set e3 := envSet e2 rX (valOfNat x0.1)
    have hgS0 := evalExpr_get e3 rSig rX
      (by dsimp only [e3, e2, e1]; rw [envSet_ne _ (by omega : rSig ≠ rX),
          envSet_ne _ (by omega : rSig ≠ rX), envSet_ne _ (by omega : rSig ≠ rTmp),
          hLS, valOfFinNat_eq_arr])
      (by dsimp only [e3]; rw [envSet_self])
    rw [valOfFinNat_getD (fun z => σ z) x0.1 x0.2, ← valOfFinNat_eq_arr] at hgS0
    set e4 := envSet e3 rY (valOfNat y0.1)
    have hd0 := evalExpr_div_two e4 rY (by dsimp only [e4]; rw [envSet_self])
    change evalExpr e4 _ = (valOfNat q0.1, 5 * (valOfNat y0.1).bitLen + 4) at hd0
    set e5 := envSet e4 rQ (valOfNat q0.1)
    have hsS0 := evalExpr_set e5 rS0 rP rQ (v := valOfNat q0.1)
      (by dsimp only [e5, e4, e3, e2, e1]; rw [envSet_ne _ (by omega : rS0 ≠ rQ),
          envSet_ne _ (by omega : rS0 ≠ rY), envSet_ne _ (by omega : rS0 ≠ rX),
          envSet_ne _ (by omega : rS0 ≠ rX), envSet_ne _ (by omega : rS0 ≠ rTmp), hS0E]; rfl)
      (by dsimp only [e5, e4, e3, e2, e1]; rw [envSet_ne _ (by omega : rP ≠ rQ),
          envSet_ne _ (by omega : rP ≠ rY), envSet_ne _ (by omega : rP ≠ rX),
          envSet_ne _ (by omega : rP ≠ rX), envSet_ne _ (by omega : rP ≠ rTmp), hP])
      (by dsimp only [e5]; rw [envSet_self])
    have hS0Eq : ((List.ofFn (pS0 i)).map valOfNat).set i (valOfNat q0.1) =
        (List.ofFn (pS0 (i + 1))).map valOfNat := by
      have h := valOfFinVec_set valOfNat (pS0 i) p q0.1
      rw [h]
      congr 2; funext p'
      by_cases hp' : p' = p
      · subst hp'; simp [pS0, p, q0, y0, x0, bit0, cycleS0, cycleS0Fun]
      · rw [Function.update_of_ne hp']
        have hne : p'.1 ≠ i := fun h => hp' (Fin.ext h)
        have hiff : (p'.1 < i + 1) ↔ (p'.1 < i) := by omega
        simp [pS0, hiff]
    rw [hS0Eq] at hsS0
    change evalExpr e5 _ = (valOfFinVec valOfNat (pS0 (i + 1)),
      2 * (valOfFinVec valOfNat (pS0 i)).bitLen + 2 * (valOfNat i).bitLen +
        2 * (valOfNat q0.1).bitLen) at hsS0
    set e6 := envSet e5 rS0 (valOfFinVec valOfNat (pS0 (i + 1)))
    have hm0 := evalExpr_mod_two e6 rY
      (by dsimp only [e6, e5, e4]; rw [envSet_ne _ (by omega : rY ≠ rS0),
          envSet_ne _ (by omega : rY ≠ rQ), envSet_self])
    set e7 := envSet e6 rTmp2 (valOfNat (y0.1 % 2))
    have hsB := evalExpr_set e7 rB rQ rTmp2 (v := valOfBool (sideOf y0))
      (by dsimp only [e7, e6, e5, e4, e3, e2, e1]; rw [envSet_ne _ (by omega : rB ≠ rTmp2),
          envSet_ne _ hS0B.symm, envSet_ne _ (by omega : rB ≠ rQ),
          envSet_ne _ (by omega : rB ≠ rY), envSet_ne _ (by omega : rB ≠ rX),
          envSet_ne _ (by omega : rB ≠ rX), envSet_ne _ (by omega : rB ≠ rTmp),
          hBE, valOfBits_eq_arr])
      (by dsimp only [e7, e6, e5]; rw [envSet_ne _ (by omega : rQ ≠ rTmp2),
          envSet_ne _ (by omega : rQ ≠ rS0), envSet_self])
      (by dsimp only [e7]; rw [envSet_self, valOfNat_mod_two]; rfl)
    have hBEq : (List.ofFn fun q : Fin m => valOfBool (bOf i q)).set q0.1
        (valOfBool (sideOf y0)) = List.ofFn fun q : Fin m => valOfBool (bOf (i + 1) q) := by
      rw [valOfBits_set (bOf i) q0 (sideOf y0)]
      congr 1; funext q; congr 1
      simp only [bOf, cycleBAux, hlt, ↓reduceDIte]
      rfl
    rw [hBEq, ← valOfBits_eq_arr, ← valOfBits_eq_arr] at hsB
    set e8 := envSet e7 rB (valOfBits (bOf (i + 1)))
    have hBlk1 : (evalAssigns env blk1).1 = e8 ∧
        (evalAssigns env blk1).2 ≤ 6 * (2 * m * ((2 * m).size + 3)) + 16 * m + 30 * (2 * m).size + 100 := by
      simp only [blk1]
      rw [evalAssigns_cons_eq hgA, evalAssigns_cons_eq ha1, evalAssigns_cons_eq ha2,
        evalAssigns_cons_eq hgS0, evalAssigns_cons_eq hd0, evalAssigns_cons_eq hsS0,
        evalAssigns_cons_eq hm0, evalAssigns_singleton_eq hsB]
      refine ⟨rfl, ?_⟩
      have hblA := bitLen_valOfBits_le (cycleA σ)
      have hblB := bitLen_valOfBits_le (bOf i)
      have hblS := bitLen_valOfFinNat_le (fun z => σ z)
      have hbl0 := hbl_pS0 i
      have hblBit0 := bitLen_valOfBool_le bit0
      have hblSide0 := bitLen_valOfBool_le (sideOf y0)
      have hη : (valOfFinNat fun z => σ z).bitLen = (valOfFinNat ⇑σ).bitLen := rfl
      have hsi : i.size ≤ (2 * m).size := nat_size_mono' (le_trans hi hm_le)
      have hsi2 : (i + i).size ≤ (2 * m).size := nat_size_mono' (by omega)
      have hsx0 : x0.1.size ≤ (2 * m).size := nat_size_mono' (le_of_lt x0.2)
      have hsy0 : y0.1.size ≤ (2 * m).size := nat_size_mono' (le_of_lt y0.2)
      have hsq0 : q0.1.size ≤ (2 * m).size := nat_size_mono' (le_trans (le_of_lt q0.2) hm_le)
      have hblBit0' : (valOfNat (if bit0 then 1 else 0)).bitLen ≤ 3 := by
        rw [← valOfBool_eq_valOfNat]; exact hblBit0
      have hmM : m * ((2 * m).size + 3) ≤ 2 * m * ((2 * m).size + 3) := Nat.mul_le_mul_right _ hm_le
      simp only [bitLen_valOfNat] at hblBit0' ⊢
      omega
    -- Block 2 evaluation from `e8`
    have hsSub := evalExpr_one_sub_bool e8 rTmp
      (by dsimp only [e8, e7, e6, e5, e4, e3, e2, e1]; rw [envSet_ne _ (by omega : rTmp ≠ rB),
          envSet_ne _ (by omega : rTmp ≠ rTmp2), envSet_ne _ (by omega : rTmp ≠ rS0),
          envSet_ne _ (by omega : rTmp ≠ rQ), envSet_ne _ (by omega : rTmp ≠ rY),
          envSet_ne _ (by omega : rTmp ≠ rX), envSet_ne _ (by omega : rTmp ≠ rX), envSet_self])
    set f1 := envSet e8 rTmp (valOfBool bit1)
    have hfP : f1 rP = valOfNat i := by
      dsimp only [f1, e8, e7, e6, e5, e4, e3, e2, e1]
      rw [envSet_ne _ (by omega : rP ≠ rTmp), envSet_ne _ (by omega : rP ≠ rB),
        envSet_ne _ (by omega : rP ≠ rTmp2), envSet_ne _ (by omega : rP ≠ rS0),
        envSet_ne _ (by omega : rP ≠ rQ), envSet_ne _ (by omega : rP ≠ rY),
        envSet_ne _ (by omega : rP ≠ rX), envSet_ne _ (by omega : rP ≠ rX),
        envSet_ne _ (by omega : rP ≠ rTmp), hP]
    have ha3 := evalExpr_add_nat f1 rP rP hfP hfP
    set f2 := envSet f1 rX (valOfNat (i + i))
    have ha4 := evalExpr_add_nat f2 rX rTmp
      (by dsimp only [f2]; rw [envSet_self])
      (by dsimp only [f2, f1]; rw [envSet_ne _ (by omega : rTmp ≠ rX), envSet_self,
          valOfBool_eq_valOfNat])
    have hx1_eq : i + i + (if bit1 then 1 else 0) = x1.1 := by
      simp [x1, portOf, p]; omega
    rw [hx1_eq] at ha4
    set f3 := envSet f2 rX (valOfNat x1.1)
    have hgS1 := evalExpr_get f3 rSig rX
      (by dsimp only [f3, f2, f1, e8, e7, e6, e5, e4, e3, e2, e1]
          rw [envSet_ne _ (by omega : rSig ≠ rX), envSet_ne _ (by omega : rSig ≠ rX),
            envSet_ne _ (by omega : rSig ≠ rTmp), envSet_ne _ hBSig.symm,
            envSet_ne _ (by omega : rSig ≠ rTmp2), envSet_ne _ hS0Sig.symm,
            envSet_ne _ (by omega : rSig ≠ rQ), envSet_ne _ (by omega : rSig ≠ rY),
            envSet_ne _ (by omega : rSig ≠ rX), envSet_ne _ (by omega : rSig ≠ rX),
            envSet_ne _ (by omega : rSig ≠ rTmp), hLS, valOfFinNat_eq_arr])
      (by dsimp only [f3]; rw [envSet_self])
    rw [valOfFinNat_getD (fun z => σ z) x1.1 x1.2, ← valOfFinNat_eq_arr] at hgS1
    set f4 := envSet f3 rY (valOfNat y1.1)
    have hd1 := evalExpr_div_two f4 rY (by dsimp only [f4]; rw [envSet_self])
    change evalExpr f4 _ = (valOfNat q1.1, 5 * (valOfNat y1.1).bitLen + 4) at hd1
    set f5 := envSet f4 rQ (valOfNat q1.1)
    have hsS1 := evalExpr_set f5 rS1 rP rQ (v := valOfNat q1.1)
      (by dsimp only [f5, f4, f3, f2, f1, e8, e7, e6, e5, e4, e3, e2, e1]
          rw [envSet_ne _ (by omega : rS1 ≠ rQ), envSet_ne _ (by omega : rS1 ≠ rY),
            envSet_ne _ (by omega : rS1 ≠ rX), envSet_ne _ (by omega : rS1 ≠ rX),
            envSet_ne _ (by omega : rS1 ≠ rTmp), envSet_ne _ hS1B,
            envSet_ne _ (by omega : rS1 ≠ rTmp2), envSet_ne _ hS1S0,
            envSet_ne _ (by omega : rS1 ≠ rQ), envSet_ne _ (by omega : rS1 ≠ rY),
            envSet_ne _ (by omega : rS1 ≠ rX), envSet_ne _ (by omega : rS1 ≠ rX),
            envSet_ne _ (by omega : rS1 ≠ rTmp), hS1E]; rfl)
      (by dsimp only [f5, f4, f3, f2]; rw [envSet_ne _ (by omega : rP ≠ rQ),
          envSet_ne _ (by omega : rP ≠ rY), envSet_ne _ (by omega : rP ≠ rX),
          envSet_ne _ (by omega : rP ≠ rX), hfP])
      (by dsimp only [f5]; rw [envSet_self])
    have hS1Eq : ((List.ofFn (pS1 i)).map valOfNat).set i (valOfNat q1.1) =
        (List.ofFn (pS1 (i + 1))).map valOfNat := by
      have h := valOfFinVec_set valOfNat (pS1 i) p q1.1
      rw [h]
      congr 2; funext p'
      by_cases hp' : p' = p
      · subst hp'; simp [pS1, p, q1, y1, x1, bit1, bit0, cycleS1, cycleS1Fun]
      · rw [Function.update_of_ne hp']
        have hne : p'.1 ≠ i := fun h => hp' (Fin.ext h)
        have hiff : (p'.1 < i + 1) ↔ (p'.1 < i) := by omega
        simp [pS1, hiff]
    rw [hS1Eq] at hsS1
    change evalExpr f5 _ = (valOfFinVec valOfNat (pS1 (i + 1)),
      2 * (valOfFinVec valOfNat (pS1 i)).bitLen + 2 * (valOfNat i).bitLen +
        2 * (valOfNat q1.1).bitLen) at hsS1
    set f6 := envSet f5 rS1 (valOfFinVec valOfNat (pS1 (i + 1)))
    have haP := evalExpr_add_one f6 rP
      (by dsimp only [f6, f5, f4, f3, f2]; rw [envSet_ne _ (by omega : rP ≠ rS1),
          envSet_ne _ (by omega : rP ≠ rQ), envSet_ne _ (by omega : rP ≠ rY),
          envSet_ne _ (by omega : rP ≠ rX), envSet_ne _ (by omega : rP ≠ rX), hfP])
    have hBlk2 : (evalAssigns e8 blk2).1 = envSet f6 rP (valOfNat (i + 1)) ∧
        (evalAssigns e8 blk2).2 ≤ 6 * (2 * m * ((2 * m).size + 3)) + 20 * m + 30 * (2 * m).size + 100 := by
      simp only [blk2]
      rw [evalAssigns_cons_eq hsSub, evalAssigns_cons_eq ha3, evalAssigns_cons_eq ha4,
        evalAssigns_cons_eq hgS1, evalAssigns_cons_eq hd1, evalAssigns_cons_eq hsS1,
        evalAssigns_singleton_eq haP]
      refine ⟨rfl, ?_⟩
      have hblS := bitLen_valOfFinNat_le (fun z => σ z)
      have hbl1 := hbl_pS1 i
      have hblBit0 := bitLen_valOfBool_le bit0
      have hblBit1 := bitLen_valOfBool_le bit1
      have hη : (valOfFinNat fun z => σ z).bitLen = (valOfFinNat ⇑σ).bitLen := rfl
      have hsi : i.size ≤ (2 * m).size := nat_size_mono' (le_trans hi hm_le)
      have hsi2 : (i + i).size ≤ (2 * m).size := nat_size_mono' (by omega)
      have hsx1 : x1.1.size ≤ (2 * m).size := nat_size_mono' (le_of_lt x1.2)
      have hsy1 : y1.1.size ≤ (2 * m).size := nat_size_mono' (le_of_lt y1.2)
      have hsq1 : q1.1.size ≤ (2 * m).size := nat_size_mono' (le_trans (le_of_lt q1.2) hm_le)
      have hblBit1' : (valOfNat (if bit1 then 1 else 0)).bitLen ≤ 3 := by
        rw [← valOfBool_eq_valOfNat]; exact hblBit1
      have hmM : m * ((2 * m).size + 3) ≤ 2 * m * ((2 * m).size + 3) := Nat.mul_le_mul_right _ hm_le
      simp only [bitLen_valOfNat] at hblBit1' ⊢
      omega
    have hSeq := detSpec_seq (detSpec_seqAssigns blk1 (fun e => env = e))
      (detSpec_seqAssigns blk2 (fun e => e8 = e))
      (Post := fun _ e' => Inv e' ∧ V e' < V env)
      (B := fun _ => 12 * (2 * m * ((2 * m).size + 3)) + 36 * m + 60 * (2 * m).size + 215)
      (by rintro _ e₁ rfl rfl _; exact hBlk1.1.symm)
      (by
        rintro _ e₁ e₂ rfl hp₁ hp₂ _ _
        subst hp₁; subst hp₂
        rw [hBlk1.1, hBlk2.1]
        refine ⟨⟨by
              dsimp only [f6, f5, f4, f3, f2, f1, e8, e7, e6, e5, e4, e3, e2, e1]
              simp [envSet_ne _ (by omega : rM ≠ rP), envSet_ne _ hS1M.symm,
                envSet_ne _ (by omega : rM ≠ rQ), envSet_ne _ (by omega : rM ≠ rY),
                envSet_ne _ (by omega : rM ≠ rX), envSet_ne _ (by omega : rM ≠ rTmp),
                envSet_ne _ hBM.symm, envSet_ne _ (by omega : rM ≠ rTmp2),
                envSet_ne _ hS0M.symm, hLM],
          by
              dsimp only [f6, f5, f4, f3, f2, f1, e8, e7, e6, e5, e4, e3, e2, e1]
              simp [envSet_ne _ (by omega : rSig ≠ rP), envSet_ne _ hS1Sig.symm,
                envSet_ne _ (by omega : rSig ≠ rQ), envSet_ne _ (by omega : rSig ≠ rY),
                envSet_ne _ (by omega : rSig ≠ rX), envSet_ne _ (by omega : rSig ≠ rTmp),
                envSet_ne _ hBSig.symm, envSet_ne _ (by omega : rSig ≠ rTmp2),
                envSet_ne _ hS0Sig.symm, hLS],
          by
              dsimp only [f6, f5, f4, f3, f2, f1, e8, e7, e6, e5, e4, e3, e2, e1]
              simp [envSet_ne _ (by omega : rA ≠ rP), envSet_ne _ hS1A.symm,
                envSet_ne _ (by omega : rA ≠ rQ), envSet_ne _ (by omega : rA ≠ rY),
                envSet_ne _ (by omega : rA ≠ rX), envSet_ne _ (by omega : rA ≠ rTmp),
                envSet_ne _ hBA.symm, envSet_ne _ (by omega : rA ≠ rTmp2),
                envSet_ne _ hS0A.symm, hLA],
          i + 1, by omega, by simp,
          by
              dsimp only [f6, f5, f4, f3, f2, f1, e8]
              simp [envSet_ne _ (by omega : rB ≠ rP), envSet_ne _ hS1B.symm,
                envSet_ne _ (by omega : rB ≠ rQ), envSet_ne _ (by omega : rB ≠ rY),
                envSet_ne _ (by omega : rB ≠ rX), envSet_ne _ (by omega : rB ≠ rTmp)],
          by
              dsimp only [f6, f5, f4, f3, f2, f1, e8, e7, e6]
              simp [envSet_ne _ (by omega : rS0 ≠ rP), envSet_ne _ hS1S0.symm,
                envSet_ne _ (by omega : rS0 ≠ rQ), envSet_ne _ (by omega : rS0 ≠ rY),
                envSet_ne _ (by omega : rS0 ≠ rX), envSet_ne _ (by omega : rS0 ≠ rTmp),
                envSet_ne _ hS0B, envSet_ne _ (by omega : rS0 ≠ rTmp2)],
          by
              dsimp only [f6]
              simp [envSet_ne _ (by omega : rS1 ≠ rP)]⟩, ?_⟩
        simp only [V, envSet_self, hP, natOfVal_valOfNat]
        omega)
      (by
        rintro _ e₁ rfl rfl _
        rw [hBlk1.1]
        have := hBlk1.2; have := hBlk2.2; omega)
    exact hSeq env rfl
  have hLoop := detSpec_while_uniform (eLt (.var rP) (.var rM)) _ Inv V
    (fun _ => 12 * (2 * m * ((2 * m).size + 3)) + 36 * m + 60 * (2 * m).size + 215)
    (12 * (2 * m * ((2 * m).size + 3)) + 36 * m + 65 * (2 * m).size + 240)
    (5 * (2 * m).size + 17)
    hBody
    (by
      rintro env ⟨hLM, _, _, i, hi, hP, _, _, _⟩ _
      have hg := evalExpr_eLt_nat_cost_le env rP rM hP hLM hi
      omega)
    (by
      rintro env ⟨hLM, _, _, i, hi, hP, _, _, _⟩ _
      have hg := evalExpr_eLt_nat_cost_le env rP rM hP hLM hi
      omega)
  have hrep0B : Val.arr (List.replicate m (.int 0)) = valOfBits (bOf 0) := by
    rw [valOfBits_eq_arr]; congr 1
    refine List.ext_getElem (by simp) fun i hi₁ hi₂ => ?_
    simp [bOf, cycleBAux, valOfBool]
  have hrep0S0 : Val.arr (List.replicate m (.int 0)) = valOfFinVec valOfNat (pS0 0) := by
    simp only [valOfFinVec, valOfList]; congr 1
    refine List.ext_getElem (by simp) fun i hi₁ hi₂ => ?_
    simp [pS0, valOfNat]
  have hrep0S1 : Val.arr (List.replicate m (.int 0)) = valOfFinVec valOfNat (pS1 0) := by
    simp only [valOfFinVec, valOfList]; congr 1
    refine List.ext_getElem (by simp) fun i hi₁ hi₂ => ?_
    simp [pS1, valOfNat]
  have hS4 := detSpec_seq
    (detSpec_assign rP (.const 0)
      (fun env => env rM = valOfNat m ∧ env rSig = valOfFinNat (fun x => σ x) ∧
        env rA = valOfBits (cycleA σ) ∧
        env rB = .arr (List.replicate m (.int 0)) ∧
        env rS0 = .arr (List.replicate m (.int 0)) ∧
        env rS1 = .arr (List.replicate m (.int 0))))
    hLoop
    (Post := fun _ env' => env' rB = valOfBits (cycleB σ) ∧
      env' rS0 = valOfFinNat (fun p => cycleS0 σ p) ∧
      env' rS1 = valOfFinNat (fun p => cycleS1 σ p))
    (B := fun _ => 1 + 2 +
      (m * (12 * (2 * m * ((2 * m).size + 3)) + 36 * m + 65 * (2 * m).size + 240) + (5 * (2 * m).size + 17)))
    (by
      rintro env env₁ ⟨h1, h2, h3, h4, h5, h6⟩ rfl _
      rw [evalExpr_const_zero]; dsimp only
      exact ⟨by rw [envSet_ne _ (by omega : rM ≠ rP), h1],
        by rw [envSet_ne _ (by omega : rSig ≠ rP), h2],
        by rw [envSet_ne _ (by omega : rA ≠ rP), h3],
        0, Nat.zero_le m, by rw [envSet_self],
        by rw [envSet_ne _ (by omega : rB ≠ rP), h4, hrep0B],
        by rw [envSet_ne _ (by omega : rS0 ≠ rP), h5, hrep0S0],
        by rw [envSet_ne _ (by omega : rS1 ≠ rP), h6, hrep0S1]⟩)
    (by
      rintro env env₁ env₂ _ _ ⟨⟨hLM, _, _, i, hi, hP, hBE, hS0E, hS1E⟩, hcond⟩ _ _
      have hnlt : ¬ i < m := by
        rw [(evalExpr_eLt_nat env₂ rP rM hP hLM).1] at hcond
        exact of_decide_eq_false hcond
      have him : i = m := by omega
      subst him
      refine ⟨hBE, ?_, ?_⟩
      · rw [hS0E]; simp only [valOfFinNat, valOfFinVec, valOfList]; congr 1
        refine List.ext_getElem (by simp) fun j hj₁ hj₂ => ?_; simp [pS0]
      · rw [hS1E]; simp only [valOfFinNat, valOfFinVec, valOfList]; congr 1
        refine List.ext_getElem (by simp) fun j hj₁ hj₂ => ?_; simp [pS1])
    (by
      rintro env env₁ _ rfl _
      rw [evalExpr_const_zero]; dsimp only
      simp only [V, envSet_self, natOfVal_valOfNat, Nat.sub_zero]; omega)
  have hRepS1 := detSpec_weaken
    (progReplicateConst_spec rM rS1 rP (.const 0) (.int 0) 2 hS1M (by omega) (by omega)
      (fun _ => evalExpr_const_zero _) m)
    (Pre' := fun env => env rM = valOfNat m ∧ env rSig = valOfFinNat (fun x => σ x) ∧
      env rA = valOfBits (cycleA σ) ∧ env rB = .arr (List.replicate m (.int 0)) ∧
      env rS0 = .arr (List.replicate m (.int 0)))
    (fun _ h => h.1) (fun _ _ _ hp _ => hp) (fun _ _ => le_rfl)
  have hS3 := detSpec_seq hRepS1 hS4
    (Post := fun _ env' => env' rB = valOfBits (cycleB σ) ∧
      env' rS0 = valOfFinNat (fun p => cycleS0 σ p) ∧
      env' rS1 = valOfFinNat (fun p => cycleS1 σ p))
    (B := fun _ => 1 + (m * (6 * m + 7 * m.size + 39) + (5 * m.size + 25)) +
      (1 + 2 + (m * (12 * (2 * m * ((2 * m).size + 3)) + 36 * m + 65 * (2 * m).size + 240) + (5 * (2 * m).size + 17))))
    (by
      rintro env env₁ ⟨h1, h2, h3, h4, h5⟩ ⟨h6, _⟩ hfr
      have hnot : ∀ r, r ≠ rS1 → r ≠ rP →
          r ∉ (progReplicateConst rM rS1 rP (.const 0)).mods := fun r hr1 hr2 hm => by
        have := progReplicateConst_mods rM rS1 rP (.const 0) hm; simp at this; omega
      exact ⟨by rw [hfr rM (hnot rM hS1M.symm (by omega)), h1],
        by rw [hfr rSig (hnot rSig hS1Sig.symm (by omega)), h2],
        by rw [hfr rA (hnot rA hS1A.symm (by omega)), h3],
        by rw [hfr rB (hnot rB hS1B.symm (by omega)), h4],
        by rw [hfr rS0 (hnot rS0 hS1S0.symm (by omega)), h5], h6⟩)
    (fun _ _ _ _ _ hp _ _ => hp)
    (by
      intro _ _ _ _ _
      simp only [Val.bitLen_int, Int.natAbs_zero, Nat.size_zero]
      have hmul : m * (2 * (m * (1 + (0 + 2))) + 7 * m.size + 2 + (0 + 2) + 35) =
          m * (6 * m + 7 * m.size + 39) := by ring
      omega)
  have hRepS0 := detSpec_weaken
    (progReplicateConst_spec rM rS0 rP (.const 0) (.int 0) 2 hS0M (by omega) (by omega)
      (fun _ => evalExpr_const_zero _) m)
    (Pre' := fun env => env rM = valOfNat m ∧ env rSig = valOfFinNat (fun x => σ x) ∧
      env rA = valOfBits (cycleA σ) ∧ env rB = .arr (List.replicate m (.int 0)))
    (fun _ h => h.1) (fun _ _ _ hp _ => hp) (fun _ _ => le_rfl)
  have hS2 := detSpec_seq hRepS0 hS3
    (Post := fun _ env' => env' rB = valOfBits (cycleB σ) ∧
      env' rS0 = valOfFinNat (fun p => cycleS0 σ p) ∧
      env' rS1 = valOfFinNat (fun p => cycleS1 σ p))
    (B := fun _ => 1 + (m * (6 * m + 7 * m.size + 39) + (5 * m.size + 25)) +
      (1 + (m * (6 * m + 7 * m.size + 39) + (5 * m.size + 25)) +
        (1 + 2 + (m * (12 * (2 * m * ((2 * m).size + 3)) + 36 * m + 65 * (2 * m).size + 240) + (5 * (2 * m).size + 17)))))
    (by
      rintro env env₁ ⟨h1, h2, h3, h4⟩ ⟨h5, _⟩ hfr
      have hnot : ∀ r, r ≠ rS0 → r ≠ rP →
          r ∉ (progReplicateConst rM rS0 rP (.const 0)).mods := fun r hr1 hr2 hm => by
        have := progReplicateConst_mods rM rS0 rP (.const 0) hm; simp at this; omega
      exact ⟨by rw [hfr rM (hnot rM hS0M.symm (by omega)), h1],
        by rw [hfr rSig (hnot rSig hS0Sig.symm (by omega)), h2],
        by rw [hfr rA (hnot rA hS0A.symm (by omega)), h3],
        by rw [hfr rB (hnot rB hS0B.symm (by omega)), h4], h5⟩)
    (fun _ _ _ _ _ hp _ _ => hp)
    (by
      intro _ _ _ _ _
      simp only [Val.bitLen_int, Int.natAbs_zero, Nat.size_zero]
      have hmul : m * (2 * (m * (1 + (0 + 2))) + 7 * m.size + 2 + (0 + 2) + 35) =
          m * (6 * m + 7 * m.size + 39) := by ring
      omega)
  have hRepB := detSpec_weaken
    (progReplicateConst_spec rM rB rP (.const 0) (.int 0) 2 hBM (by omega) (by omega)
      (fun _ => evalExpr_const_zero _) m)
    (Pre' := fun env => env rM = valOfNat m ∧ env rSig = valOfFinNat (fun x => σ x) ∧
      env rA = valOfBits (cycleA σ))
    (fun _ h => h.1) (fun _ _ _ hp _ => hp) (fun _ _ => le_rfl)
  refine detSpec_seq hRepB hS2 ?_ (fun _ _ _ _ _ hp _ _ => hp) ?_
  · rintro env env₁ ⟨h1, h2, h3⟩ ⟨h4, _⟩ hfr
    have hnot : ∀ r, r ≠ rB → r ≠ rP →
        r ∉ (progReplicateConst rM rB rP (.const 0)).mods := fun r hr1 hr2 hm => by
      have := progReplicateConst_mods rM rB rP (.const 0) hm; simp at this; omega
    exact ⟨by rw [hfr rM (hnot rM hBM.symm (by omega)), h1],
      by rw [hfr rSig (hnot rSig hBSig.symm (by omega)), h2],
      by rw [hfr rA (hnot rA hBA.symm (by omega)), h3], h4⟩
  · intro _ _ _ _ _
    simp only [Val.bitLen_int, Int.natAbs_zero, Nat.size_zero]
    have hmul : m * (2 * (m * (1 + (0 + 2))) + 7 * m.size + 2 + (0 + 2) + 35) =
        m * (6 * m + 7 * m.size + 39) := by ring
    omega

/-- Complete single-level Beneš decomposition step (`progBenesStep`): given `m` in `rM` and
`σ : Equiv.Perm (Fin (2 * m))` in `rSig`, computes `(D.a, D.b, D.σ₀, D.σ₁)` of `cycleDecomp m σ`
into `(rA, rB, rS0, rS1)`. Modifies only `{rA, rB, rS0, rS1} ∪ [base, base + 11)`. -/
def progBenesStep (rM rSig rA rB rS0 rS1 base : ℕ) : DetProg :=
  .seq (.assign base (.add (.var rM) (.var rM)))
    (.seq (progInvertPerm base rSig (base + 1) (base + 9))
      (.seq (progBenesColour rM rSig (base + 1) (base + 2) rA (base + 3))
        (progBenesSplit rM rSig rA rB rS0 rS1 (base + 3))))

lemma progBenesStep_mods (rM rSig rA rB rS0 rS1 base : ℕ) :
    (progBenesStep rM rSig rA rB rS0 rS1 base).mods ⊆
      insert rA (insert rB (insert rS0 (insert rS1 (Finset.Ico base (base + 11))))) := by
  intro r hr
  simp only [progBenesStep, progInvertPerm, progBenesColour, progBenesCycleLoop, progBenesSplit,
    progReplicateConst, progFlipBit, seqAssigns, Stmt.mods, Finset.union_empty, Finset.mem_union,
    Finset.mem_singleton, Finset.mem_insert, Finset.mem_Ico] at hr ⊢
  omega

theorem progBenesStep_spec (rM rSig rA rB rS0 rS1 base : ℕ)
    (hM : rM < base) (hSig : rSig < base) (hA : rA < base)
    (hB : rB < base) (hS0 : rS0 < base) (hS1 : rS1 < base)
    (hAM : rA ≠ rM) (hASig : rA ≠ rSig)
    (hBM : rB ≠ rM) (hBSig : rB ≠ rSig) (hBA : rB ≠ rA)
    (hS0M : rS0 ≠ rM) (hS0Sig : rS0 ≠ rSig) (hS0A : rS0 ≠ rA) (hS0B : rS0 ≠ rB)
    (hS1M : rS1 ≠ rM) (hS1Sig : rS1 ≠ rSig) (hS1A : rS1 ≠ rA) (hS1B : rS1 ≠ rB)
    (hS1S0 : rS1 ≠ rS0)
    {m : ℕ} (σ : Equiv.Perm (Fin (2 * m))) :
    let D := cycleDecomp m σ
    DetSpec (progBenesStep rM rSig rA rB rS0 rS1 base)
      (fun env => env rM = valOfNat m ∧ env rSig = valOfFinNat (fun x => σ x))
      (fun _ env' =>
        env' rA = valOfBits D.a ∧
        env' rB = valOfBits D.b ∧
        env' rS0 = valOfFinNat (fun p => D.σ₀ p) ∧
        env' rS1 = valOfFinNat (fun p => D.σ₁ p))
      (fun _ => 1800 * (m + 1) ^ 3 * ((2 * m).size + 3)) := by
  intro D
  have hSplit := progBenesSplit_spec rM rSig rA rB rS0 rS1 (base + 3)
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    hBM hBSig hBA hS0M hS0Sig hS0A hS0B hS1M hS1Sig hS1A hS1B hS1S0 σ
  have hCol := progBenesColour_spec rM rSig (base + 1) (base + 2) rA (base + 3)
    (by omega) (by omega) (by omega) (by omega) (by omega)
    (by omega) (by omega) (by omega) hAM hASig (by omega) (by omega) σ
  have hS2 := detSpec_seq hCol hSplit
    (Post := fun _ env' =>
      env' rA = valOfBits D.a ∧ env' rB = valOfBits D.b ∧
      env' rS0 = valOfFinNat (fun p => D.σ₀ p) ∧ env' rS1 = valOfFinNat (fun p => D.σ₁ p))
    (by
      rintro env env₁ ⟨h1, h2, _⟩ ⟨_, hA₁⟩ hfr
      have hnot : ∀ r, r ≠ base + 2 → r ≠ rA → r < base + 3 →
          r ∉ (progBenesColour rM rSig (base + 1) (base + 2) rA (base + 3)).mods :=
        fun r hr1 hr2 hr3 hm => by
          have := progBenesColour_mods rM rSig (base + 1) (base + 2) rA (base + 3) hm
          simp only [Finset.mem_insert, Finset.mem_Ico, hr1, hr2, false_or] at this; omega
      exact ⟨by rw [hfr rM (hnot rM (by omega) hAM.symm (by omega)), h1],
        by rw [hfr rSig (hnot rSig (by omega) hASig.symm (by omega)), h2], hA₁⟩)
    (by
      rintro env env₁ env₂ _ ⟨_, hA₁⟩ ⟨hB₂, h0₂, h1₂⟩ _ hfr₂
      have hnot : rA ∉ (progBenesSplit rM rSig rA rB rS0 rS1 (base + 3)).mods := fun hm => by
        have := progBenesSplit_mods rM rSig rA rB rS0 rS1 (base + 3) hm
        simp only [Finset.mem_insert, Finset.mem_Ico, hBA.symm, hS0A.symm, hS1A.symm,
          false_or] at this; omega
      exact ⟨by rw [hfr₂ rA hnot, hA₁]; rfl, hB₂, h0₂, h1₂⟩)
    (B := fun _ =>
      1 + (m * (m * (8 * (2 * m * ((2 * m).size + 3)) + 24 * m + 75 * (2 * m).size + 260) +
          16 * m + 18 * (2 * m).size + 100) +
        2 * (m * (6 * m + 7 * m.size + 39)) + 20 * (2 * m).size + 90) +
      (m * (12 * (2 * m * ((2 * m).size + 3)) + 36 * m + 65 * (2 * m).size + 240) +
        3 * (m * (6 * m + 7 * m.size + 39)) + 25 * (2 * m).size + 120))
    (fun _ _ _ _ _ => le_rfl)
  have hInv := detSpec_weaken
    (progInvertPerm_spec base rSig (base + 1) (base + 9)
      (by omega) (by omega) (by omega) (by omega) (by omega) σ)
    (Pre' := fun env => env rM = valOfNat m ∧ env base = valOfNat (2 * m) ∧
      env rSig = valOfFinNat (fun x => σ x))
    (fun _ h => ⟨h.2.1, h.2.2⟩) (fun _ _ _ hp _ => hp) (fun _ _ => le_rfl)
  have hS1 := detSpec_seq hInv hS2
    (Post := fun _ env' =>
      env' rA = valOfBits D.a ∧ env' rB = valOfBits D.b ∧
      env' rS0 = valOfFinNat (fun p => D.σ₀ p) ∧ env' rS1 = valOfFinNat (fun p => D.σ₁ p))
    (by
      rintro env env₁ ⟨h1, _, h3⟩ hInv₁ hfr
      have hnot : ∀ r, r ≠ base + 1 → r < base + 9 →
          r ∉ (progInvertPerm base rSig (base + 1) (base + 9)).mods := fun r hr1 hr2 hm => by
        have := progInvertPerm_mods base rSig (base + 1) (base + 9) hm
        simp only [Finset.mem_insert, Finset.mem_Ico, hr1, false_or] at this; omega
      exact ⟨by rw [hfr rM (hnot rM (by omega) (by omega)), h1],
        by rw [hfr rSig (hnot rSig (by omega) (by omega)), h3], hInv₁⟩)
    (fun _ _ _ _ _ hp _ _ => hp)
    (B := fun _ =>
      1 + (2 * (2 * m) * (4 * (2 * m * ((2 * m).size + 3)) + 15 * (2 * m).size + 60) +
        15 * (2 * m).size + 80) +
      (1 + (m * (m * (8 * (2 * m * ((2 * m).size + 3)) + 24 * m + 75 * (2 * m).size + 260) +
          16 * m + 18 * (2 * m).size + 100) +
        2 * (m * (6 * m + 7 * m.size + 39)) + 20 * (2 * m).size + 90) +
      (m * (12 * (2 * m * ((2 * m).size + 3)) + 36 * m + 65 * (2 * m).size + 240) +
        3 * (m * (6 * m + 7 * m.size + 39)) + 25 * (2 * m).size + 120)))
    (fun _ _ _ _ _ => le_rfl)
  refine detSpec_seq (detSpec_assign base (.add (.var rM) (.var rM)) _) hS1 ?_
    (fun _ _ _ _ _ hp _ _ => hp) ?_
  · rintro env env₁ ⟨h1, h2⟩ rfl _
    rw [evalExpr_add_nat env rM rM h1 h1]
    dsimp only
    exact ⟨by rw [envSet_ne _ (by omega : rM ≠ base), h1],
      by rw [envSet_self, Nat.two_mul],
      by rw [envSet_ne _ (by omega : rSig ≠ base), h2]⟩
  · rintro env env₁ ⟨h1, _⟩ _ _
    rw [evalExpr_add_nat env rM rM h1 h1]
    dsimp only
    set w := (2 * m).size + 3
    set C := (m + 1) ^ 3 * w
    have hw3 : 3 ≤ w := by omega
    have hms : m.size ≤ w := le_trans (nat_size_mono' (by omega : m ≤ 2 * m)) (by omega)
    have hms2 : (2 * m).size ≤ w := by omega
    have h1w : 1 ≤ w := by omega
    have hcub : (m + 1) ^ 3 = (m + 1) * (m + 1) * (m + 1) := by ring
    have h1c : 1 ≤ (m + 1) ^ 3 := by rw [hcub]; nlinarith
    have hmc : m ≤ (m + 1) ^ 3 := by rw [hcub]; nlinarith
    have hm2c : m * m ≤ (m + 1) ^ 3 := by rw [hcub]; nlinarith
    have hm3c : m * m * m ≤ (m + 1) ^ 3 := by rw [hcub]; nlinarith
    have h1C : 3 ≤ C := by
      have : 1 * 3 ≤ (m + 1) ^ 3 * w := Nat.mul_le_mul h1c hw3
      omega
    have hwC : w ≤ C := Nat.le_mul_of_pos_left w h1c
    have hmcC : m ≤ C := le_trans hmc (Nat.le_mul_of_pos_right _ h1w)
    have hm2C : m * m ≤ C := le_trans hm2c (Nat.le_mul_of_pos_right _ h1w)
    have hm3C : m * m * m ≤ C := le_trans hm3c (Nat.le_mul_of_pos_right _ h1w)
    have hmwC : m * w ≤ C := Nat.mul_le_mul_right w hmc
    have hm2wC : m * m * w ≤ C := Nat.mul_le_mul_right w hm2c
    have hm3wC : m * m * m * w ≤ C := Nat.mul_le_mul_right w hm3c
    have hmsC : m * m.size ≤ C := le_trans (Nat.mul_le_mul_left m hms) hmwC
    have hmM1C : m * (2 * m).size ≤ C := le_trans (Nat.mul_le_mul_left m hms2) hmwC
    have hmM2C : m * m * (2 * m).size ≤ C := le_trans (Nat.mul_le_mul_left (m * m) hms2) hm2wC
    simp only [bitLen_valOfNat]
    have hExpand :
        1 + (2 * (m.size + 2) + 2 * (m.size + 2)) +
          (1 + (2 * (2 * m) * (4 * (2 * m * w) + 15 * (2 * m).size + 60) +
              15 * (2 * m).size + 80) +
            (1 + (m * (m * (8 * (2 * m * w) + 24 * m + 75 * (2 * m).size + 260) +
                16 * m + 18 * (2 * m).size + 100) +
              2 * (m * (6 * m + 7 * m.size + 39)) + 20 * (2 * m).size + 90) +
            (m * (12 * (2 * m * w) + 36 * m + 65 * (2 * m).size + 240) +
              3 * (m * (6 * m + 7 * m.size + 39)) + 25 * (2 * m).size + 120))) =
        16 * (m * m * m * w) + 24 * (m * m * m) + 75 * (m * m * (2 * m).size) +
          56 * (m * m * w) + 342 * (m * m) + 143 * (m * (2 * m).size) +
          35 * (m * m.size) + 775 * m + 60 * (2 * m).size + 4 * m.size + 301 := by ring
    rw [hExpand]
    have hgoal : 1800 * (m + 1) ^ 3 * w = 1800 * C := by ring
    rw [hgoal]
    omega

/-! ### BFS decomposition (`progBenesBFS`), bottom-up assembly (`progBenesAssemble`), and `progSetBenes` -/

lemma evalExpr_get_zero (env : ℕ → Val) (rA : ℕ) {xs : List Val} (hA : env rA = .arr xs) :
    evalExpr env (.get (.var rA) (.const 0)) =
      (xs.getD 0 (.int 0), 2 * (Val.arr xs).bitLen + 4) := by
  simp only [evalExpr, hA, Val.bitLen_int, Int.natAbs_zero, Nat.size_zero, Int.toNat_zero]
  refine Prod.ext rfl (by omega)

lemma mul_two_pow_sub_eq {d k : ℕ} (hd : d ≤ k) : 2 ^ (k - d) * 2 ^ d = 2 ^ k := by
  rw [← pow_add, Nat.sub_add_cancel hd]

lemma valOfFinNat_conj_twoPowEquiv (d : ℕ) (π : Equiv.Perm (Fin (2 ^ (d + 1)))) :
    valOfFinNat (fun x : Fin (2 * 2 ^ d) =>
      ((twoPowEquiv d).trans (π.trans (twoPowEquiv d).symm)) x) =
    valOfFinNat (fun x : Fin (2 ^ (d + 1)) => π x) := by
  simp only [valOfFinNat, valOfFinVec, valOfList]
  congr 1
  refine List.ext_getElem (by simp [pow_succ, mul_comm]) fun i hi₁ hi₂ => ?_
  simp only [List.getElem_map, List.getElem_ofFn, Equiv.trans_apply, twoPowEquiv_symm_val]
  congr 2

lemma bitLen_valOfList_le {α : Type*} (enc : α → Val) (xs : List α) (B : ℕ)
    (hB : ∀ a ∈ xs, (enc a).bitLen ≤ B) :
    (valOfList enc xs).bitLen ≤ 1 + xs.length * (1 + B) := by
  induction xs with
  | nil => simp [valOfList]
  | cons a xs ih =>
    have ha := hB a (by simp)
    have hxs := ih (fun x hx => hB x (by simp [hx]))
    simp only [valOfList, List.map_cons, Val.bitLen_arr, List.sum_cons, List.length_cons] at hxs ⊢
    have hmul : (xs.length + 1) * (1 + B) = xs.length * (1 + B) + (1 + B) := by ring
    omega

lemma bitLen_arr_le_of_mem (xs : List Val) (B : ℕ) (hB : ∀ v ∈ xs, v.bitLen ≤ B) :
    (Val.arr xs).bitLen ≤ 1 + xs.length * (1 + B) := by
  have h := bitLen_valOfList_le id xs B hB
  simpa [valOfList] using h

lemma bitLen_arr_prefix_le (xs ys : List Val) :
    (Val.arr xs).bitLen ≤ (Val.arr (xs ++ ys)).bitLen := by
  simp only [Val.bitLen_arr, List.map_append, List.sum_append]
  omega

lemma bitLen_valOfPermList_le {d k : ℕ} (hd : d ≤ k)
    (ps : List (Equiv.Perm (Fin (2 ^ d)))) (hlen : ps.length ≤ 2 ^ (k - d)) :
    (valOfList (fun σ => valOfFinNat (fun x => σ x)) ps).bitLen ≤ 1 + 2 ^ k * (k + 6) := by
  have h1 := bitLen_valOfList_le (fun σ : Equiv.Perm (Fin (2 ^ d)) => valOfFinNat (fun x => σ x))
    ps (1 + 2 ^ d * (k + 4)) (fun σ _ => by
      have hbl := bitLen_valOfFinNat_le (fun x => σ x)
      have hη : (valOfFinNat fun x => σ x).bitLen = (valOfFinNat ⇑σ).bitLen := rfl
      have hsz : (2 ^ d).size ≤ k + 1 :=
        le_trans (nat_size_mono' (Nat.pow_le_pow_right (by decide) hd)) (nat_size_two_pow_le k)
      have hmul : 2 ^ d * ((2 ^ d).size + 3) ≤ 2 ^ d * (k + 4) :=
        Nat.mul_le_mul_left _ (by omega)
      omega)
  have hps_le : ps.length ≤ 2 ^ k :=
    le_trans hlen (Nat.pow_le_pow_right (by decide) (Nat.sub_le k d))
  have hprod : ps.length * 2 ^ d ≤ 2 ^ k := by
    calc ps.length * 2 ^ d ≤ 2 ^ (k - d) * 2 ^ d := Nat.mul_le_mul_right _ hlen
      _ = 2 ^ k := mul_two_pow_sub_eq hd
  have hmul : ps.length * (1 + (1 + 2 ^ d * (k + 4))) =
      2 * ps.length + (ps.length * 2 ^ d) * (k + 4) := by ring
  have hmul2 : (ps.length * 2 ^ d) * (k + 4) ≤ 2 ^ k * (k + 4) :=
    Nat.mul_le_mul_right _ hprod
  have hmul3 : 2 * 2 ^ k + 2 ^ k * (k + 4) = 2 ^ k * (k + 6) := by ring
  omega

lemma bitLen_valOfBitsList_le {d k : ℕ} (hd : d + 1 ≤ k)
    (fs : List (Fin (2 ^ d) → Bool)) (hlen : fs.length ≤ 2 ^ (k - (d + 1))) :
    (valOfList valOfBits fs).bitLen ≤ 1 + 6 * 2 ^ k := by
  have h1 := bitLen_valOfList_le valOfBits fs (1 + 4 * 2 ^ d) (fun f _ => bitLen_valOfBits_le f)
  have hfs_le : fs.length ≤ 2 ^ k :=
    le_trans hlen (Nat.pow_le_pow_right (by decide) (Nat.sub_le k (d + 1)))
  have hprod : fs.length * 2 ^ d ≤ 2 ^ k := by
    calc fs.length * 2 ^ d ≤ 2 ^ (k - (d + 1)) * 2 ^ d := Nat.mul_le_mul_right _ hlen
      _ ≤ 2 ^ (k - (d + 1)) * 2 ^ (d + 1) :=
          Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) (Nat.le_succ d))
      _ = 2 ^ k := mul_two_pow_sub_eq hd
  have hmul : fs.length * (1 + (1 + 4 * 2 ^ d)) = 2 * fs.length + 4 * (fs.length * 2 ^ d) := by ring
  omega

lemma bfsStepPerms_take_succ {d : ℕ} (ps : List (Equiv.Perm (Fin (2 ^ (d + 1)))))
    {j : ℕ} (hj : j < ps.length) :
    bfsStepPerms (ps.take (j + 1)) =
      bfsStepPerms (ps.take j) ++
        [(cycleDecompPow d ps[j]).σ₀, (cycleDecompPow d ps[j]).σ₁] := by
  simp only [bfsStepPerms, List.take_add_one, List.getElem?_eq_getElem hj, Option.toList_some,
    List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil]

lemma bfsStepInps_take_succ {d : ℕ} (ps : List (Equiv.Perm (Fin (2 ^ (d + 1)))))
    {j : ℕ} (hj : j < ps.length) :
    bfsStepInps (ps.take (j + 1)) =
      bfsStepInps (ps.take j) ++ [(cycleDecompPow d ps[j]).a] := by
  simp only [bfsStepInps, List.take_add_one, List.getElem?_eq_getElem hj, Option.toList_some,
    List.map_append, List.map_cons, List.map_nil]

lemma bfsStepOuts_take_succ {d : ℕ} (ps : List (Equiv.Perm (Fin (2 ^ (d + 1)))))
    {j : ℕ} (hj : j < ps.length) :
    bfsStepOuts (ps.take (j + 1)) =
      bfsStepOuts (ps.take j) ++ [(cycleDecompPow d ps[j]).b] := by
  simp only [bfsStepOuts, List.take_add_one, List.getElem?_eq_getElem hj, Option.toList_some,
    List.map_append, List.map_cons, List.map_nil]

/-- Structural drop characterization of `bfsRun` with zero dependent casts. -/
lemma bfsRun_drop_spec : ∀ (t d : ℕ) (ps : List (Equiv.Perm (Fin (2 ^ (d + t))))),
    ∃ ps_t : List (Equiv.Perm (Fin (2 ^ d))),
      ps_t.length = 2 ^ t * ps.length ∧
      (bfsRun (d + t) ps).2.1.drop t = (bfsRun d ps_t).2.1 ∧
      (bfsRun (d + t) ps).2.2.drop t = (bfsRun d ps_t).2.2 ∧
      (bfsRun (d + t) ps).1 = (bfsRun d ps_t).1
  | 0, d, ps => ⟨ps, by simp, rfl, rfl, rfl⟩
  | t + 1, d, ps => by
    obtain ⟨ps_t, hlen, h1, h2, h3⟩ := bfsRun_drop_spec t d (bfsStepPerms ps)
    refine ⟨ps_t, ?_, ?_, ?_, ?_⟩
    · rw [hlen, bfsStepPerms_length]
      generalize ps.length = m
      rw [pow_succ]; ring
    · change (bfsRun (d + t) (bfsStepPerms ps)).2.1.drop t = _
      exact h1
    · change (bfsRun (d + t) (bfsStepPerms ps)).2.2.drop t = _
      exact h2
    · exact h3

lemma bfsRun_mem_bitLen_le : ∀ (k : ℕ) (ps : List (Equiv.Perm (Fin (2 ^ k))))
    (B : ℕ) (hB : 2 ^ k * ps.length ≤ B),
    (∀ v ∈ (bfsRun k ps).2.1, v.bitLen ≤ 1 + 6 * B) ∧
    (∀ v ∈ (bfsRun k ps).2.2, v.bitLen ≤ 1 + 6 * B)
  | 0, _, _, _ => by simp [bfsRun]
  | k + 1, ps, B, hB => by
    have hnext : 2 ^ k * (bfsStepPerms ps).length ≤ B := by
      rw [bfsStepPerms_length]
      have hpow : 2 ^ (k + 1) * ps.length = 2 ^ k * (2 * ps.length) := by
        generalize ps.length = m; rw [pow_succ]; ring
      omega
    obtain ⟨ih1, ih2⟩ := bfsRun_mem_bitLen_le k (bfsStepPerms ps) B hnext
    have hps_le : ps.length ≤ B := by
      have : 1 ≤ 2 ^ (k + 1) := Nat.one_le_two_pow
      nlinarith
    have hprod : ps.length * 2 ^ k ≤ B := by
      have : 2 ^ k * ps.length ≤ 2 ^ (k + 1) * ps.length :=
        Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) (Nat.le_succ k))
      linarith
    have hlev : ∀ fs : List (Fin (2 ^ k) → Bool), fs.length = ps.length →
        (valOfList valOfBits fs).bitLen ≤ 1 + 6 * B := fun fs hlen => by
      have h1 := bitLen_valOfList_le valOfBits fs (1 + 4 * 2 ^ k) (fun f _ => bitLen_valOfBits_le f)
      rw [hlen] at h1
      have hmul : ps.length * (1 + (1 + 4 * 2 ^ k)) = 2 * ps.length + 4 * (ps.length * 2 ^ k) := by
        ring
      omega
    refine ⟨fun v hv => ?_, fun v hv => ?_⟩
    · simp only [bfsRun, List.mem_cons] at hv
      rcases hv with rfl | hv'
      · exact hlev _ (bfsStepInps_length ps)
      · exact ih1 v hv'
    · simp only [bfsRun, List.mem_cons] at hv
      rcases hv with rfl | hv'
      · exact hlev _ (bfsStepOuts_length ps)
      · exact ih2 v hv'

/-- Exact range-map characterization of `assembleStep`. -/
lemma assembleStep_eq_range : ∀ (c : ℕ) (inps outs trees : List Val),
    inps.length = c → outs.length = c → trees.length = 2 * c →
    assembleStep inps outs trees =
      (List.range c).map fun j =>
        Val.arr [inps.getD j (.int 0), trees.getD (2 * j) (.int 0),
          trees.getD (2 * j + 1) (.int 0), outs.getD j (.int 0)]
  | 0, inps, outs, trees, hi, ho, ht => by
    cases inps <;> cases outs <;> cases trees <;> simp_all [assembleStep]
  | c + 1, inps, outs, trees, hi, ho, ht => by
    rcases inps with _ | ⟨a, as⟩; · simp at hi
    rcases outs with _ | ⟨b, bs⟩; · simp at ho
    rcases trees with _ | ⟨t0, trees'⟩; · simp at ht
    rcases trees' with _ | ⟨t1, ts⟩; · simp at ht; omega
    simp only [List.length_cons] at hi ho ht
    have ih := assembleStep_eq_range c as bs ts (by omega) (by omega) (by omega)
    simp only [assembleStep, ih, List.range_succ_eq_map, List.map_cons, List.map_map]
    congr 1

lemma assembleAll_bfsRun_drop (k : ℕ) (π : Equiv.Perm (Fin (2 ^ k))) {t : ℕ} (ht : t ≤ k) :
    let res := bfsRun k [π]
    let T := assembleAll (res.2.1.drop t) (res.2.2.drop t) (List.replicate (2 ^ k) (.arr []))
    T.length = 2 ^ t ∧ (Val.arr T).bitLen ≤ 10 * (k + 1) * 2 ^ k := by
  obtain ⟨d, rfl⟩ : ∃ d, k = d + t := ⟨k - t, by omega⟩
  intro res T
  obtain ⟨ps_t, hlen, h1, h2, h3⟩ := bfsRun_drop_spec t d [π]
  simp only [List.length_singleton, mul_one] at hlen
  have hleaf : (bfsRun d ps_t).1.map (fun σ => valOfSwI 0 (benesSw 0 σ)) =
      List.replicate (2 ^ (d + t)) (.arr []) := by
    have hmap : ∀ (xs : List (Equiv.Perm (Fin 1))),
        xs.map (fun σ => valOfSwI 0 (benesSw 0 σ)) = List.replicate xs.length (.arr []) := by
      intro xs; induction xs with | nil => rfl | cons _ xs ih => simp [valOfSwI, ih, List.replicate_succ]
    rw [hmap, ← h3]
    have hl := (bfsRun_lengths (d + t) [π]).1
    simpa using hl
  have hTeq : T = ps_t.map (fun σ => valOfSwI d (benesSw d σ)) := by
    dsimp only [T, res]
    rw [h1, h2, ← hleaf]
    exact assembleAll_bfsRun d ps_t
  rw [hTeq]
  refine ⟨by simp [hlen], ?_⟩
  have hbl := bitLen_valOfList_le (fun σ => valOfSwI d (benesSw d σ)) ps_t
    (8 * (d + t + 1) * 2 ^ d) (fun σ _ => by
      have h := bitLen_valOfSwI_le d (benesSw d σ)
      exact le_trans h (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 8 (by omega))))
  change (valOfList (fun σ => valOfSwI d (benesSw d σ)) ps_t).bitLen ≤ _
  rw [hlen] at hbl
  have hpow1 : 2 ^ t * 2 ^ d = 2 ^ (d + t) := by rw [← pow_add, Nat.add_comm]
  have hpow2 : 2 ^ t ≤ 2 ^ (d + t) := Nat.pow_le_pow_right (by decide) (by omega)
  have hpow3 : 1 ≤ 2 ^ (d + t) := Nat.one_le_two_pow
  have hmul : 2 ^ t * (1 + 8 * (d + t + 1) * 2 ^ d) =
      2 ^ t + 8 * (d + t + 1) * (2 ^ t * 2 ^ d) := by ring
  rw [hmul, hpow1] at hbl
  have hkp : 1 ≤ d + t + 1 := Nat.succ_pos _
  nlinarith

lemma bfsRun_level_step (k : ℕ) (π : Equiv.Perm (Fin (2 ^ k))) {t : ℕ} (ht : t < k) :
    let res := bfsRun k [π]
    ∃ inpsL outsL : List Val,
      res.2.1.getD t (.int 0) = .arr inpsL ∧
      res.2.2.getD t (.int 0) = .arr outsL ∧
      inpsL.length = 2 ^ t ∧ outsL.length = 2 ^ t ∧
      (Val.arr inpsL).bitLen ≤ 1 + 6 * 2 ^ k ∧
      (Val.arr outsL).bitLen ≤ 1 + 6 * 2 ^ k ∧
      assembleAll (res.2.1.drop t) (res.2.2.drop t) (List.replicate (2 ^ k) (.arr [])) =
        assembleStep inpsL outsL
          (assembleAll (res.2.1.drop (t + 1)) (res.2.2.drop (t + 1))
            (List.replicate (2 ^ k) (.arr []))) := by
  obtain ⟨d, rfl⟩ : ∃ d, k = (d + 1) + t := ⟨k - (t + 1), by omega⟩
  intro res
  have hLenI : res.2.1.length = (d + 1) + t := (bfsRun_lengths ((d + 1) + t) [π]).2.1
  have hLenO : res.2.2.length = (d + 1) + t := (bfsRun_lengths ((d + 1) + t) [π]).2.2
  have hBfsMem := bfsRun_mem_bitLen_le ((d + 1) + t) [π] (2 ^ ((d + 1) + t)) (by simp)
  obtain ⟨ps_t, hps_len, hdI, hdO, _⟩ := bfsRun_drop_spec t (d + 1) [π]
  simp only [List.length_singleton, mul_one] at hps_len
  have hdropI : res.2.1.drop t = res.2.1[t]'(by omega) :: res.2.1.drop (t + 1) :=
    List.drop_eq_getElem_cons (by omega)
  have hdropO : res.2.2.drop t = res.2.2[t]'(by omega) :: res.2.2.drop (t + 1) :=
    List.drop_eq_getElem_cons (by omega)
  let inpsL := (bfsStepInps ps_t).map valOfBits
  let outsL := (bfsStepOuts ps_t).map valOfBits
  have hhI : res.2.1[t]'(by omega) = .arr inpsL := by
    have h := congrArg List.head? hdI
    rw [hdropI] at h
    simp only [bfsRun, valOfList, inpsL, List.head?_cons, Option.some.injEq] at h
    exact h
  have hhO : res.2.2[t]'(by omega) = .arr outsL := by
    have h := congrArg List.head? hdO
    rw [hdropO] at h
    simp only [bfsRun, valOfList, outsL, List.head?_cons, Option.some.injEq] at h
    exact h
  refine ⟨inpsL, outsL,
    by simp [List.getD, show t < res.2.1.length by omega, hhI],
    by simp [List.getD, show t < res.2.2.length by omega, hhO],
    by simp [inpsL, bfsStepInps_length, hps_len],
    by simp [outsL, bfsStepOuts_length, hps_len],
    by rw [← hhI]; exact hBfsMem.1 _ (List.getElem_mem _),
    by rw [← hhO]; exact hBfsMem.2 _ (List.getElem_mem _), ?_⟩
  rw [hdropI, hdropO, hhI, hhO]
  rfl

/-- Non-recursive BFS Beneš decomposition (`progBenesBFS`): given `rK = k` and
`rSigma = valOfFinNat π` for `π : Equiv.Perm (Fin (2 ^ k))`, computes the top-down level arrays
`rAllInps = .arr (bfsRun k [π]).2.1` and `rAllOuts = .arr (bfsRun k [π]).2.2`.
Modifies only `{rAllInps, rAllOuts} ∪ [base, base + 24)`. -/
def progBenesBFS (rK rSigma rAllInps rAllOuts base : ℕ) : DetProg :=
  let rD := base
  let rCount := base + 1
  let rCur := base + 2
  let rM := base + 3
  let rLevInps := base + 4
  let rLevOuts := base + 5
  let rNext := base + 6
  let rJ := base + 7
  let rSig := base + 8
  let rA := base + 9
  let rB := base + 10
  let rS0 := base + 11
  let rS1 := base + 12
  let stepBase := base + 13
  .seq
    (seqAssigns
      [(rD,       .var rK),
       (rCount,   .const 1),
       (rCur,     .emptyArr),
       (rCur,     .push (.var rCur) (.var rSigma)),
       (rAllInps, .emptyArr),
       (rAllOuts, .emptyArr)])
    (.while (.le (.const 1) (.var rD))
      (.seq
        (seqAssigns
          [(rD,       .sub (.var rD) (.const 1)),
           (rM,       .shiftL (.const 1) (.var rD)),
           (rLevInps, .emptyArr),
           (rLevOuts, .emptyArr),
           (rNext,    .emptyArr),
           (rJ,       .const 0)])
        (.seq
          (.while (eLt (.var rJ) (.var rCount))
            (.seq (.assign rSig (.get (.var rCur) (.var rJ)))
              (.seq (progBenesStep rM rSig rA rB rS0 rS1 stepBase)
                (seqAssigns
                  [(rLevInps, .push (.var rLevInps) (.var rA)),
                   (rLevOuts, .push (.var rLevOuts) (.var rB)),
                   (rNext,    .push (.var rNext) (.var rS0)),
                   (rNext,    .push (.var rNext) (.var rS1)),
                   (rJ,       .add (.var rJ) (.const 1))]))))
          (seqAssigns
            [(rAllInps, .push (.var rAllInps) (.var rLevInps)),
             (rAllOuts, .push (.var rAllOuts) (.var rLevOuts)),
             (rCur,     .var rNext),
             (rCount,   .add (.var rCount) (.var rCount))]))))

lemma progBenesBFS_mods (rK rSigma rAllInps rAllOuts base : ℕ) :
    (progBenesBFS rK rSigma rAllInps rAllOuts base).mods ⊆
      insert rAllInps (insert rAllOuts (Finset.Ico base (base + 24))) := by
  intro r hr
  simp only [progBenesBFS, progBenesStep, progInvertPerm, progBenesColour, progBenesCycleLoop,
    progBenesSplit, progReplicateConst, progFlipBit, seqAssigns, Stmt.mods, Finset.union_empty,
    Finset.mem_union, Finset.mem_singleton, Finset.mem_insert, Finset.mem_Ico] at hr ⊢
  omega

theorem progBenesBFS_spec (rK rSigma rAllInps rAllOuts base : ℕ)
    (hK : rK < base) (hSig : rSigma < base) (hAI : rAllInps < base) (hAO : rAllOuts < base)
    (hAIK : rAllInps ≠ rK) (hAISig : rAllInps ≠ rSigma)
    (hAOK : rAllOuts ≠ rK) (hAOSig : rAllOuts ≠ rSigma) (hAOI : rAllOuts ≠ rAllInps)
    {k : ℕ} (π : Equiv.Perm (Fin (2 ^ k))) :
    DetSpec (progBenesBFS rK rSigma rAllInps rAllOuts base)
      (fun env => env rK = valOfNat k ∧ env rSigma = valOfFinNat (fun x => π x))
      (fun _ env' =>
        env' rAllInps = .arr (bfsRun k [π]).2.1 ∧
        env' rAllOuts = .arr (bfsRun k [π]).2.2)
      (fun _ => 17000 * (2 ^ k) ^ 3 * (k + 2) ^ 2) := by
  let N := 2 ^ k
  set rD := base
  set rCount := base + 1
  set rCur := base + 2
  set rM := base + 3
  set rLevInps := base + 4
  set rLevOuts := base + 5
  set rNext := base + 6
  set rJ := base + 7
  set rSig := base + 8
  set rA := base + 9
  set rB := base + 10
  set rS0 := base + 11
  set rS1 := base + 12
  set stepBase := base + 13
  have hN1 : 1 ≤ 2 ^ k := Nat.one_le_two_pow
  have hk_sz : k.size ≤ k := nat_size_le_self' k
  have hN_sz : (2 ^ k).size ≤ k + 1 := nat_size_two_pow_le k
  have hBfsMem := bfsRun_mem_bitLen_le k [π] (2 ^ k) (by simp)
  set InvOut : (ℕ → Val) → Prop := fun env =>
    ∃ (d : ℕ) (_ : d ≤ k) (cur : List (Equiv.Perm (Fin (2 ^ d))))
      (prefInps prefOuts : List Val),
      env rD = valOfNat d ∧
      cur.length = 2 ^ (k - d) ∧
      env rCount = valOfNat cur.length ∧
      env rCur = valOfList (fun σ => valOfFinNat (fun x => σ x)) cur ∧
      env rAllInps = .arr prefInps ∧
      env rAllOuts = .arr prefOuts ∧
      prefInps ++ (bfsRun d cur).2.1 = (bfsRun k [π]).2.1 ∧
      prefOuts ++ (bfsRun d cur).2.2 = (bfsRun k [π]).2.2
  set VOut : (ℕ → Val) → ℕ := fun env =>
    match natOfVal (env rD) with
    | some d => d
    | none => 0
  set setupBlk : List (ℕ × Expr) :=
    [(rD,       .sub (.var rD) (.const 1)),
     (rM,       .shiftL (.const 1) (.var rD)),
     (rLevInps, .emptyArr),
     (rLevOuts, .emptyArr),
     (rNext,    .emptyArr),
     (rJ,       .const 0)]
  set finishBlk : List (ℕ × Expr) :=
    [(rAllInps, .push (.var rAllInps) (.var rLevInps)),
     (rAllOuts, .push (.var rAllOuts) (.var rLevOuts)),
     (rCur,     .var rNext),
     (rCount,   .add (.var rCount) (.var rCount))]
  set pushBlk : List (ℕ × Expr) :=
    [(rLevInps, .push (.var rLevInps) (.var rA)),
     (rLevOuts, .push (.var rLevOuts) (.var rB)),
     (rNext,    .push (.var rNext) (.var rS0)),
     (rNext,    .push (.var rNext) (.var rS1)),
     (rJ,       .add (.var rJ) (.const 1))]
  -- Outer loop body
  have hOutBody : DetSpec
      (.seq (seqAssigns setupBlk)
        (.seq
          (.while (eLt (.var rJ) (.var rCount))
            (.seq (.assign rSig (.get (.var rCur) (.var rJ)))
              (.seq (progBenesStep rM rSig rA rB rS0 rS1 stepBase)
                (seqAssigns pushBlk))))
          (seqAssigns finishBlk)))
      (fun env => InvOut env ∧ (evalExpr env (.le (.const 1) (.var rD))).1.toBool = true)
      (fun env env' => InvOut env' ∧ VOut env' < VOut env)
      (fun _ => 16000 * (2 ^ k) ^ 3 * (k + 2)) := by
    intro env ⟨⟨d1, hd1, cur, prefInps, prefOuts, hD, hcurLen, hCnt, hCur, hAI_E, hAO_E,
      hPrefI, hPrefO⟩, hcond⟩
    have hd1_pos : 1 ≤ d1 := by
      rw [(evalExpr_one_le_nat env rD hD).1] at hcond
      exact of_decide_eq_true hcond
    cases d1 with
    | zero => omega
    | succ d =>
      have hd_lt : d + 1 ≤ k := hd1
      have hd_le : d ≤ k := by omega
      have hcnt_le : cur.length ≤ 2 ^ k := by
        rw [hcurLen]; exact Nat.pow_le_pow_right (by decide) (Nat.sub_le k (d + 1))
      have hcur_bl : (valOfList (fun σ => valOfFinNat (fun x => σ x)) cur).bitLen ≤
          1 + 2 ^ k * (k + 6) := bitLen_valOfPermList_le hd_lt cur (le_of_eq hcurLen)
      have hprefI_bl : (Val.arr prefInps).bitLen ≤ 1 + k * (2 + 6 * 2 ^ k) := by
        have hlen_p : prefInps.length ≤ k := by
          have hl := congrArg List.length hPrefI
          simp only [List.length_append, (bfsRun_lengths k [π]).2.1] at hl; omega
        have hmem : ∀ v ∈ prefInps, v.bitLen ≤ 1 + 6 * 2 ^ k := fun v hv =>
          hBfsMem.1 v (by rw [← hPrefI]; exact List.mem_append_left _ hv)
        have hbl := bitLen_arr_le_of_mem prefInps (1 + 6 * 2 ^ k) hmem
        have hmul : prefInps.length * (1 + (1 + 6 * 2 ^ k)) ≤ k * (2 + 6 * 2 ^ k) := by
          simpa only [show 1 + (1 + 6 * 2 ^ k) = 2 + 6 * 2 ^ k by omega] using
            Nat.mul_le_mul_right (2 + 6 * 2 ^ k) hlen_p
        omega
      have hprefO_bl : (Val.arr prefOuts).bitLen ≤ 1 + k * (2 + 6 * 2 ^ k) := by
        have hlen_p : prefOuts.length ≤ k := by
          have hl := congrArg List.length hPrefO
          simp only [List.length_append, (bfsRun_lengths k [π]).2.2] at hl; omega
        have hmem : ∀ v ∈ prefOuts, v.bitLen ≤ 1 + 6 * 2 ^ k := fun v hv =>
          hBfsMem.2 v (by rw [← hPrefO]; exact List.mem_append_left _ hv)
        have hbl := bitLen_arr_le_of_mem prefOuts (1 + 6 * 2 ^ k) hmem
        have hmul : prefOuts.length * (1 + (1 + 6 * 2 ^ k)) ≤ k * (2 + 6 * 2 ^ k) := by
          simpa only [show 1 + (1 + 6 * 2 ^ k) = 2 + 6 * 2 ^ k by omega] using
            Nat.mul_le_mul_right (2 + 6 * 2 ^ k) hlen_p
        omega
      -- Inner loop invariant over `j = 0 .. cur.length`
      set InvIn : (ℕ → Val) → Prop := fun e =>
        e rD = valOfNat d ∧ e rM = valOfNat (2 ^ d) ∧
        e rCount = valOfNat cur.length ∧
        e rCur = valOfList (fun σ => valOfFinNat (fun x => σ x)) cur ∧
        e rAllInps = .arr prefInps ∧ e rAllOuts = .arr prefOuts ∧
        ∃ j ≤ cur.length, e rJ = valOfNat j ∧
          e rLevInps = valOfList valOfBits (bfsStepInps (cur.take j)) ∧
          e rLevOuts = valOfList valOfBits (bfsStepOuts (cur.take j)) ∧
          e rNext = valOfList (fun σ => valOfFinNat (fun x => σ x)) (bfsStepPerms (cur.take j))
      set VIn : (ℕ → Val) → ℕ := fun e =>
        match natOfVal (e rJ) with
        | some j => cur.length - j
        | none => 0
      set innerB := 1800 * (2 ^ d + 1) ^ 3 * (k + 4) + 25 * 2 ^ k * (k + 6) + 200
      have hInBody : DetSpec
          (.seq (.assign rSig (.get (.var rCur) (.var rJ)))
            (.seq (progBenesStep rM rSig rA rB rS0 rS1 stepBase)
              (seqAssigns pushBlk)))
          (fun e => InvIn e ∧ (evalExpr e (eLt (.var rJ) (.var rCount))).1.toBool = true)
          (fun e e' => InvIn e' ∧ VIn e' < VIn e)
          (fun _ => innerB) := by
        intro e ⟨⟨hID, hIM, hICnt, hICur, hIAI, hIAO, j, hj, hIJ, hILI, hILO, hINxt⟩, hIcond⟩
        have hjlt : j < cur.length := by
          rw [(evalExpr_eLt_nat e rJ rCount hIJ hICnt).1] at hIcond
          exact of_decide_eq_true hIcond
        set πj : Equiv.Perm (Fin (2 ^ (d + 1))) := cur[j]
        set σj : Equiv.Perm (Fin (2 * 2 ^ d)) :=
          (twoPowEquiv d).trans (πj.trans (twoPowEquiv d).symm)
        set Dj : CycleDecompData (2 ^ d) := cycleDecompPow d πj
        -- Step 3: pushBlk
        have hPush : DetSpec (seqAssigns pushBlk)
            (fun e₂ =>
              e₂ rD = valOfNat d ∧ e₂ rM = valOfNat (2 ^ d) ∧
              e₂ rCount = valOfNat cur.length ∧
              e₂ rCur = valOfList (fun σ => valOfFinNat (fun x => σ x)) cur ∧
              e₂ rAllInps = .arr prefInps ∧ e₂ rAllOuts = .arr prefOuts ∧
              e₂ rJ = valOfNat j ∧
              e₂ rLevInps = valOfList valOfBits (bfsStepInps (cur.take j)) ∧
              e₂ rLevOuts = valOfList valOfBits (bfsStepOuts (cur.take j)) ∧
              e₂ rNext = valOfList (fun σ => valOfFinNat (fun x => σ x)) (bfsStepPerms (cur.take j)) ∧
              e₂ rA = valOfBits Dj.a ∧ e₂ rB = valOfBits Dj.b ∧
              e₂ rS0 = valOfFinNat (fun p => Dj.σ₀ p) ∧ e₂ rS1 = valOfFinNat (fun p => Dj.σ₁ p))
            (fun _ e' => InvIn e' ∧ VIn e' < VIn e)
            (fun _ => 20 * 2 ^ k * (k + 6) + 120) := by
          refine detSpec_weaken (detSpec_seqAssigns pushBlk _) (fun _ _ => trivial) ?_ ?_
          · rintro e₂ e₃ ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14⟩ rfl _
            have hp1 := evalExpr_push_var e₂ rLevInps rA (v := valOfBits Dj.a) h8 h11
            set u1 := envSet e₂ rLevInps
              (.arr ((bfsStepInps (cur.take j)).map valOfBits ++ [valOfBits Dj.a]))
            have hp2 := evalExpr_push_var u1 rLevOuts rB (v := valOfBits Dj.b)
              (by dsimp only [u1]; rw [envSet_ne _ (by omega : rLevOuts ≠ rLevInps), h9]; rfl)
              (by dsimp only [u1]; rw [envSet_ne _ (by omega : rB ≠ rLevInps), h12])
            set u2 := envSet u1 rLevOuts
              (.arr ((bfsStepOuts (cur.take j)).map valOfBits ++ [valOfBits Dj.b]))
            have hp3 := evalExpr_push_var u2 rNext rS0 (v := valOfFinNat (fun p => Dj.σ₀ p))
              (by dsimp only [u2, u1]; rw [envSet_ne _ (by omega : rNext ≠ rLevOuts),
                  envSet_ne _ (by omega : rNext ≠ rLevInps), h10]; rfl)
              (by dsimp only [u2, u1]; rw [envSet_ne _ (by omega : rS0 ≠ rLevOuts),
                  envSet_ne _ (by omega : rS0 ≠ rLevInps), h13])
            set u3 := envSet u2 rNext
              (.arr ((bfsStepPerms (cur.take j)).map (fun σ => valOfFinNat (fun x => σ x)) ++
                [valOfFinNat (fun p => Dj.σ₀ p)]))
            have hp4 := evalExpr_push_var u3 rNext rS1 (v := valOfFinNat (fun p => Dj.σ₁ p))
              (by dsimp only [u3]; rw [envSet_self])
              (by dsimp only [u3, u2, u1]; rw [envSet_ne _ (by omega : rS1 ≠ rNext),
                  envSet_ne _ (by omega : rS1 ≠ rLevOuts),
                  envSet_ne _ (by omega : rS1 ≠ rLevInps), h14])
            set u4 := envSet u3 rNext
              (.arr (((bfsStepPerms (cur.take j)).map (fun σ => valOfFinNat (fun x => σ x)) ++
                [valOfFinNat (fun p => Dj.σ₀ p)]) ++ [valOfFinNat (fun p => Dj.σ₁ p)]))
            have hp5 := evalExpr_add_one u4 rJ
              (by dsimp only [u4, u3, u2, u1]; rw [envSet_ne _ (by omega : rJ ≠ rNext),
                  envSet_ne _ (by omega : rJ ≠ rNext), envSet_ne _ (by omega : rJ ≠ rLevOuts),
                  envSet_ne _ (by omega : rJ ≠ rLevInps), h7])
            simp only [pushBlk]
            rw [evalAssigns_cons_eq hp1, evalAssigns_cons_eq hp2, evalAssigns_cons_eq hp3,
              evalAssigns_cons_eq hp4, evalAssigns_singleton_eq hp5]
            dsimp only
            refine ⟨⟨by
                dsimp only [u4, u3, u2, u1]
                simp [envSet_ne _ (by omega : rD ≠ rJ), envSet_ne _ (by omega : rD ≠ rNext),
                  envSet_ne _ (by omega : rD ≠ rLevOuts), envSet_ne _ (by omega : rD ≠ rLevInps), h1],
              by
                dsimp only [u4, u3, u2, u1]
                simp [envSet_ne _ (by omega : rM ≠ rJ), envSet_ne _ (by omega : rM ≠ rNext),
                  envSet_ne _ (by omega : rM ≠ rLevOuts), envSet_ne _ (by omega : rM ≠ rLevInps), h2],
              by
                dsimp only [u4, u3, u2, u1]
                simp [envSet_ne _ (by omega : rCount ≠ rJ), envSet_ne _ (by omega : rCount ≠ rNext),
                  envSet_ne _ (by omega : rCount ≠ rLevOuts), envSet_ne _ (by omega : rCount ≠ rLevInps), h3],
              by
                dsimp only [u4, u3, u2, u1]
                simp [envSet_ne _ (by omega : rCur ≠ rJ), envSet_ne _ (by omega : rCur ≠ rNext),
                  envSet_ne _ (by omega : rCur ≠ rLevOuts), envSet_ne _ (by omega : rCur ≠ rLevInps), h4],
              by
                dsimp only [u4, u3, u2, u1]
                simp [envSet_ne _ (by omega : rAllInps ≠ rJ), envSet_ne _ (by omega : rAllInps ≠ rNext),
                  envSet_ne _ (by omega : rAllInps ≠ rLevOuts), envSet_ne _ (by omega : rAllInps ≠ rLevInps), h5],
              by
                dsimp only [u4, u3, u2, u1]
                simp [envSet_ne _ (by omega : rAllOuts ≠ rJ), envSet_ne _ (by omega : rAllOuts ≠ rNext),
                  envSet_ne _ (by omega : rAllOuts ≠ rLevOuts), envSet_ne _ (by omega : rAllOuts ≠ rLevInps), h6],
              j + 1, by omega, by simp,
              by
                dsimp only [u4, u3, u2, u1]
                simp only [envSet_ne _ (by omega : rLevInps ≠ rJ),
                  envSet_ne _ (by omega : rLevInps ≠ rNext),
                  envSet_ne _ (by omega : rLevInps ≠ rLevOuts), envSet_self]
                rw [bfsStepInps_take_succ cur hjlt]
                simp [valOfList, Dj, πj],
              by
                dsimp only [u4, u3, u2, u1]
                simp only [envSet_ne _ (by omega : rLevOuts ≠ rJ),
                  envSet_ne _ (by omega : rLevOuts ≠ rNext), envSet_self]
                rw [bfsStepOuts_take_succ cur hjlt]
                simp [valOfList, Dj, πj],
              by
                dsimp only [u4, u3]
                simp only [envSet_ne _ (by omega : rNext ≠ rJ), envSet_self]
                rw [bfsStepPerms_take_succ cur hjlt]
                simp [valOfList, List.append_assoc, Dj, πj]⟩, ?_⟩
            simp only [VIn, envSet_self, hIJ, natOfVal_valOfNat]
            omega
          · rintro e₂ ⟨_, _, _, _, _, _, h7, h8, h9, h10, h11, h12, h13, h14⟩
            have hp1 := evalExpr_push_var e₂ rLevInps rA (v := valOfBits Dj.a) h8 h11
            set u1 := envSet e₂ rLevInps
              (.arr ((bfsStepInps (cur.take j)).map valOfBits ++ [valOfBits Dj.a]))
            have hp2 := evalExpr_push_var u1 rLevOuts rB (v := valOfBits Dj.b)
              (by dsimp only [u1]; rw [envSet_ne _ (by omega : rLevOuts ≠ rLevInps), h9]; rfl)
              (by dsimp only [u1]; rw [envSet_ne _ (by omega : rB ≠ rLevInps), h12])
            set u2 := envSet u1 rLevOuts
              (.arr ((bfsStepOuts (cur.take j)).map valOfBits ++ [valOfBits Dj.b]))
            have hp3 := evalExpr_push_var u2 rNext rS0 (v := valOfFinNat (fun p => Dj.σ₀ p))
              (by dsimp only [u2, u1]; rw [envSet_ne _ (by omega : rNext ≠ rLevOuts),
                  envSet_ne _ (by omega : rNext ≠ rLevInps), h10]; rfl)
              (by dsimp only [u2, u1]; rw [envSet_ne _ (by omega : rS0 ≠ rLevOuts),
                  envSet_ne _ (by omega : rS0 ≠ rLevInps), h13])
            set u3 := envSet u2 rNext
              (.arr ((bfsStepPerms (cur.take j)).map (fun σ => valOfFinNat (fun x => σ x)) ++
                [valOfFinNat (fun p => Dj.σ₀ p)]))
            have hp4 := evalExpr_push_var u3 rNext rS1 (v := valOfFinNat (fun p => Dj.σ₁ p))
              (by dsimp only [u3]; rw [envSet_self])
              (by dsimp only [u3, u2, u1]; rw [envSet_ne _ (by omega : rS1 ≠ rNext),
                  envSet_ne _ (by omega : rS1 ≠ rLevOuts),
                  envSet_ne _ (by omega : rS1 ≠ rLevInps), h14])
            set u4 := envSet u3 rNext
              (.arr (((bfsStepPerms (cur.take j)).map (fun σ => valOfFinNat (fun x => σ x)) ++
                [valOfFinNat (fun p => Dj.σ₀ p)]) ++ [valOfFinNat (fun p => Dj.σ₁ p)]))
            have hp5 := evalExpr_add_one u4 rJ
              (by dsimp only [u4, u3, u2, u1]; rw [envSet_ne _ (by omega : rJ ≠ rNext),
                  envSet_ne _ (by omega : rJ ≠ rNext), envSet_ne _ (by omega : rJ ≠ rLevOuts),
                  envSet_ne _ (by omega : rJ ≠ rLevInps), h7])
            simp only [pushBlk]
            rw [evalAssigns_cons_eq hp1, evalAssigns_cons_eq hp2, evalAssigns_cons_eq hp3,
              evalAssigns_cons_eq hp4, evalAssigns_singleton_eq hp5]
            dsimp only
            have hblLI : (valOfList valOfBits (bfsStepInps (cur.take j))).bitLen ≤ 1 + 6 * 2 ^ k :=
              bitLen_valOfBitsList_le hd_lt _ (by simp [bfsStepInps_length, hcurLen])
            have hblLO : (valOfList valOfBits (bfsStepOuts (cur.take j))).bitLen ≤ 1 + 6 * 2 ^ k :=
              bitLen_valOfBitsList_le hd_lt _ (by simp [bfsStepOuts_length, hcurLen])
            have hlenNxt : (bfsStepPerms (cur.take j)).length ≤ 2 ^ (k - d) := by
              rw [bfsStepPerms_length, List.length_take, Nat.min_eq_left hj]
              have : 2 * cur.length = 2 ^ (k - d) := by
                rw [hcurLen, show k - d = (k - (d + 1)) + 1 by omega, pow_succ]; ring
              omega
            have hblNxt : (valOfList (fun σ => valOfFinNat (fun x => σ x))
                (bfsStepPerms (cur.take j))).bitLen ≤ 1 + 2 ^ k * (k + 6) :=
              bitLen_valOfPermList_le hd_le _ hlenNxt
            have hblA : (valOfBits Dj.a).bitLen ≤ 1 + 4 * 2 ^ k :=
              le_trans (bitLen_valOfBits_le Dj.a)
                (by have := Nat.pow_le_pow_right (by decide : 1 ≤ 2) hd_le; omega)
            have hblB : (valOfBits Dj.b).bitLen ≤ 1 + 4 * 2 ^ k :=
              le_trans (bitLen_valOfBits_le Dj.b)
                (by have := Nat.pow_le_pow_right (by decide : 1 ≤ 2) hd_le; omega)
            have hblS : ∀ σ : Equiv.Perm (Fin (2 ^ d)),
                (valOfFinNat (fun p => σ p)).bitLen ≤ 1 + 2 ^ k * (k + 4) := fun σ => by
              have h := bitLen_valOfFinNat_le (fun p => σ p)
              have hη : (valOfFinNat fun p => σ p).bitLen = (valOfFinNat ⇑σ).bitLen := rfl
              have hdp : 2 ^ d ≤ 2 ^ k := Nat.pow_le_pow_right (by decide) hd_le
              have hsz : (2 ^ d).size ≤ k + 1 := le_trans (nat_size_mono' hdp) hN_sz
              have hm : 2 ^ d * ((2 ^ d).size + 3) ≤ 2 ^ k * (k + 4) :=
                Nat.mul_le_mul hdp (by omega)
              omega
            have hblS0 := hblS Dj.σ₀
            have hblS1 := hblS Dj.σ₁
            have hblNxt1 : (Val.arr ((bfsStepPerms (cur.take j)).map
                (fun σ => valOfFinNat (fun x => σ x)) ++ [valOfFinNat (fun p => Dj.σ₀ p)])).bitLen =
                (valOfList (fun σ => valOfFinNat (fun x => σ x)) (bfsStepPerms (cur.take j))).bitLen +
                  (valOfFinNat (fun p => Dj.σ₀ p)).bitLen + 1 := Val.bitLen_push _ _
            have hsj : j.size ≤ k + 1 :=
              le_trans (nat_size_mono' (le_trans hj hcnt_le)) hN_sz
            have hNk : 2 ^ k * (k + 4) ≤ 2 ^ k * (k + 6) := Nat.mul_le_mul_left _ (by omega)
            have h6N : 6 * 2 ^ k ≤ 2 ^ k * (k + 6) := by
              have : 6 * 2 ^ k = 2 ^ k * 6 := by ring
              rw [this]; exact Nat.mul_le_mul_left _ (by omega)
            have hk_le : k + 6 ≤ 2 ^ k * (k + 6) := Nat.le_mul_of_pos_left _ hN1
            have h20 : 20 * 2 ^ k * (k + 6) = 20 * (2 ^ k * (k + 6)) := by ring
            simp only [valOfList, bitLen_valOfNat] at hblLI hblLO hblNxt hblNxt1 ⊢
            rw [hblNxt1, h20]
            omega
        -- Step 2: progBenesStep + pushBlk
        have hStep := detSpec_seq
          (detSpec_weaken (progBenesStep_spec rM rSig rA rB rS0 rS1 stepBase
              (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
              (by omega) (by omega) (by omega) (by omega) (by omega)
              (by omega) (by omega) (by omega) (by omega)
              (by omega) (by omega) (by omega) (by omega) (by omega) σj)
            (Pre' := fun e₁ =>
              e₁ rD = valOfNat d ∧ e₁ rM = valOfNat (2 ^ d) ∧
              e₁ rCount = valOfNat cur.length ∧
              e₁ rCur = valOfList (fun σ => valOfFinNat (fun x => σ x)) cur ∧
              e₁ rAllInps = .arr prefInps ∧ e₁ rAllOuts = .arr prefOuts ∧
              e₁ rJ = valOfNat j ∧
              e₁ rLevInps = valOfList valOfBits (bfsStepInps (cur.take j)) ∧
              e₁ rLevOuts = valOfList valOfBits (bfsStepOuts (cur.take j)) ∧
              e₁ rNext = valOfList (fun σ => valOfFinNat (fun x => σ x)) (bfsStepPerms (cur.take j)) ∧
              e₁ rSig = valOfFinNat (fun x => σj x))
            (fun _ h => ⟨h.2.1, h.2.2.2.2.2.2.2.2.2.2⟩)
            (fun _ _ _ hp _ => hp) (fun _ _ => le_rfl))
          hPush
          (Post := fun _ e' => InvIn e' ∧ VIn e' < VIn e)
          (B := fun _ => 1 + 1800 * (2 ^ d + 1) ^ 3 * (k + 4) + (20 * 2 ^ k * (k + 6) + 120))
          (by
            rintro e₁ e₂ ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, _⟩ ⟨hA, hB, h0, h1'⟩ hfr
            have hnot : ∀ r, r < rA → r ∉ (progBenesStep rM rSig rA rB rS0 rS1 stepBase).mods :=
              fun r hr hm => by
                have := progBenesStep_mods rM rSig rA rB rS0 rS1 stepBase hm
                simp only [Finset.mem_insert, Finset.mem_Ico] at this
                rcases this with rfl | rfl | rfl | rfl | ⟨_, _⟩ <;> omega
            exact ⟨by rw [hfr rD (hnot rD (by omega)), h1],
              by rw [hfr rM (hnot rM (by omega)), h2],
              by rw [hfr rCount (hnot rCount (by omega)), h3],
              by rw [hfr rCur (hnot rCur (by omega)), h4],
              by rw [hfr rAllInps (hnot rAllInps (by omega)), h5],
              by rw [hfr rAllOuts (hnot rAllOuts (by omega)), h6],
              by rw [hfr rJ (hnot rJ (by omega)), h7],
              by rw [hfr rLevInps (hnot rLevInps (by omega)), h8],
              by rw [hfr rLevOuts (hnot rLevOuts (by omega)), h9],
              by rw [hfr rNext (hnot rNext (by omega)), h10],
              hA, hB, h0, h1'⟩)
          (fun _ _ _ _ _ hp _ _ => hp)
          (by
            intro _ _ _ _ _
            have h2d : 2 * 2 ^ d ≤ 2 ^ k := by
              rw [show 2 * 2 ^ d = 2 ^ (d + 1) by rw [pow_succ]; ring]
              exact Nat.pow_le_pow_right (by decide) hd_lt
            have hsz : (2 * 2 ^ d).size ≤ k + 1 := le_trans (nat_size_mono' h2d) hN_sz
            have hmul := Nat.mul_le_mul_left (1800 * (2 ^ d + 1) ^ 3)
              (show (2 * 2 ^ d).size + 3 ≤ k + 4 by omega)
            omega)
        -- Step 1: rSig := get rCur rJ
        have hGet := detSpec_seq
          (detSpec_assign rSig (.get (.var rCur) (.var rJ)) (fun e₀ => e = e₀))
          hStep
          (Post := fun _ e' => InvIn e' ∧ VIn e' < VIn e)
          (B := fun _ => innerB)
          (by
            rintro _ e₁ rfl rfl _
            have hg := evalExpr_get e rCur rJ hICur hIJ
            have hgetD : (cur.map (fun σ => valOfFinNat (fun x => σ x))).getD j (.int 0) =
                valOfFinNat (fun x => σj x) := by
              have hj' : j < (cur.map (fun σ => valOfFinNat (fun x => σ x))).length := by
                simp [hjlt]
              simp only [List.getD, List.getElem?_eq_getElem hj', Option.getD_some,
                List.getElem_map]
              exact (valOfFinNat_conj_twoPowEquiv d πj).symm
            rw [hgetD] at hg
            rw [hg]
            dsimp only
            exact ⟨by rw [envSet_ne _ (by omega : rD ≠ rSig), hID],
              by rw [envSet_ne _ (by omega : rM ≠ rSig), hIM],
              by rw [envSet_ne _ (by omega : rCount ≠ rSig), hICnt],
              by rw [envSet_ne _ (by omega : rCur ≠ rSig), hICur],
              by rw [envSet_ne _ (by omega : rAllInps ≠ rSig), hIAI],
              by rw [envSet_ne _ (by omega : rAllOuts ≠ rSig), hIAO],
              by rw [envSet_ne _ (by omega : rJ ≠ rSig), hIJ],
              by rw [envSet_ne _ (by omega : rLevInps ≠ rSig), hILI],
              by rw [envSet_ne _ (by omega : rLevOuts ≠ rSig), hILO],
              by rw [envSet_ne _ (by omega : rNext ≠ rSig), hINxt],
              by rw [envSet_self]⟩)
          (fun _ _ _ _ _ hp _ _ => hp)
          (by
            rintro _ e₁ rfl _ _
            have hg := evalExpr_get e rCur rJ hICur hIJ
            rw [hg]
            dsimp only
            have hsj : j.size ≤ k + 1 :=
              le_trans (nat_size_mono' (le_trans hj hcnt_le)) hN_sz
            have hk_le : k + 6 ≤ 2 ^ k * (k + 6) := Nat.le_mul_of_pos_left _ hN1
            have h20 : 20 * 2 ^ k * (k + 6) = 20 * (2 ^ k * (k + 6)) := by ring
            have h25 : 25 * 2 ^ k * (k + 6) = 25 * (2 ^ k * (k + 6)) := by ring
            simp only [valOfList, bitLen_valOfNat] at hcur_bl ⊢
            dsimp only [innerB]
            rw [h20, h25]
            omega)
        exact hGet e rfl
      have hInLoop := detSpec_while_uniform (eLt (.var rJ) (.var rCount)) _ InvIn VIn
        (fun _ => innerB) (innerB + 5 * (k + 1) + 17) (5 * (k + 1) + 17) hInBody
        (by
          rintro e ⟨_, _, hICnt, _, _, _, j, hj, hIJ, _, _, _⟩ _
          have hg := evalExpr_eLt_nat_cost_le e rJ rCount hIJ hICnt hj
          have hcs : cur.length.size ≤ k + 1 := le_trans (nat_size_mono' hcnt_le) hN_sz
          omega)
        (by
          rintro e ⟨_, _, hICnt, _, _, _, j, hj, hIJ, _, _, _⟩ _
          have hg := evalExpr_eLt_nat_cost_le e rJ rCount hIJ hICnt hj
          have hcs : cur.length.size ≤ k + 1 := le_trans (nat_size_mono' hcnt_le) hN_sz
          omega)
      -- Combine inner loop with finishBlk
      have hFin : DetSpec (seqAssigns finishBlk)
          (fun e => InvIn e ∧ (evalExpr e (eLt (.var rJ) (.var rCount))).1.toBool = false)
          (fun _ e' => InvOut e' ∧ VOut e' < VOut env)
          (fun _ => 70 * 2 ^ k * (k + 2) + 80) := by
        refine detSpec_weaken (detSpec_seqAssigns finishBlk _) (fun _ _ => trivial) ?_ ?_
        · rintro e e' ⟨⟨hID, _, hICnt, _, hIAI, hIAO, j, hj, hIJ, hILI, hILO, hINxt⟩, hcond'⟩ rfl _
          have hnlt : ¬ j < cur.length := by
            rw [(evalExpr_eLt_nat e rJ rCount hIJ hICnt).1] at hcond'
            exact of_decide_eq_false hcond'
          have hjeq : j = cur.length := by omega
          subst hjeq
          rw [List.take_length] at hILI hILO hINxt
          have hp1 := evalExpr_push_var e rAllInps rLevInps
            (v := valOfList valOfBits (bfsStepInps cur)) hIAI hILI
          set u1 := envSet e rAllInps (.arr (prefInps ++ [valOfList valOfBits (bfsStepInps cur)]))
          have hp2 := evalExpr_push_var u1 rAllOuts rLevOuts
            (v := valOfList valOfBits (bfsStepOuts cur))
            (by dsimp only [u1]; rw [envSet_ne _ hAOI, hIAO])
            (by dsimp only [u1]; rw [envSet_ne _ (by omega : rLevOuts ≠ rAllInps), hILO])
          set u2 := envSet u1 rAllOuts (.arr (prefOuts ++ [valOfList valOfBits (bfsStepOuts cur)]))
          have hp3 : evalExpr u2 (.var rNext) =
              (valOfList (fun σ => valOfFinNat (fun x => σ x)) (bfsStepPerms cur),
               (valOfList (fun σ => valOfFinNat (fun x => σ x)) (bfsStepPerms cur)).bitLen) := by
            rw [evalExpr_var]; dsimp only [u2, u1]
            rw [envSet_ne _ (by omega : rNext ≠ rAllOuts),
              envSet_ne _ (by omega : rNext ≠ rAllInps), hINxt]
          set u3 := envSet u2 rCur (valOfList (fun σ => valOfFinNat (fun x => σ x)) (bfsStepPerms cur))
          have hp4 := evalExpr_add_nat u3 rCount rCount
            (by dsimp only [u3, u2, u1]; rw [envSet_ne _ (by omega : rCount ≠ rCur),
                envSet_ne _ (by omega : rCount ≠ rAllOuts),
                envSet_ne _ (by omega : rCount ≠ rAllInps), hICnt])
            (by dsimp only [u3, u2, u1]; rw [envSet_ne _ (by omega : rCount ≠ rCur),
                envSet_ne _ (by omega : rCount ≠ rAllOuts),
                envSet_ne _ (by omega : rCount ≠ rAllInps), hICnt])
          simp only [finishBlk]
          rw [evalAssigns_cons_eq hp1, evalAssigns_cons_eq hp2, evalAssigns_cons_eq hp3,
            evalAssigns_singleton_eq hp4]
          dsimp only
          have hNextLen : (bfsStepPerms cur).length = 2 ^ (k - d) := by
            rw [bfsStepPerms_length, hcurLen, show k - d = (k - (d + 1)) + 1 by omega, pow_succ]
            ring
          refine ⟨⟨d, hd_le, bfsStepPerms cur,
              prefInps ++ [valOfList valOfBits (bfsStepInps cur)],
              prefOuts ++ [valOfList valOfBits (bfsStepOuts cur)],
              by
                dsimp only [u3, u2, u1]
                simp [envSet_ne _ (by omega : rD ≠ rCount), envSet_ne _ (by omega : rD ≠ rCur),
                  envSet_ne _ (by omega : rD ≠ rAllOuts), envSet_ne _ (by omega : rD ≠ rAllInps), hID],
              hNextLen,
              by rw [envSet_self, bfsStepPerms_length, Nat.two_mul],
              by simp [envSet_ne _ (by omega : rCur ≠ rCount), u3],
              by
                dsimp only [u3, u2, u1]
                simp [envSet_ne _ (by omega : rAllInps ≠ rCount),
                  envSet_ne _ (by omega : rAllInps ≠ rCur), envSet_ne _ hAOI.symm],
              by
                dsimp only [u3, u2]
                simp [envSet_ne _ (by omega : rAllOuts ≠ rCount),
                  envSet_ne _ (by omega : rAllOuts ≠ rCur)],
              by rw [List.append_assoc]; exact hPrefI,
              by rw [List.append_assoc]; exact hPrefO⟩, ?_⟩
          have hDf : envSet u3 rCount (valOfNat (cur.length + cur.length)) rD = valOfNat d := by
            dsimp only [u3, u2, u1]
            simp [envSet_ne _ (by omega : rD ≠ rCount), envSet_ne _ (by omega : rD ≠ rCur),
              envSet_ne _ (by omega : rD ≠ rAllOuts), envSet_ne _ (by omega : rD ≠ rAllInps), hID]
          simp only [VOut, hDf, hD, natOfVal_valOfNat]
          omega
        · rintro e ⟨⟨_, _, hICnt, _, hIAI, hIAO, j, hj, hIJ, hILI, hILO, hINxt⟩, _⟩
          -- Note: `j` need not be `cur.length` for the cost bound since bitLen holds for all `j ≤ cur.length`!
          have hp1 := evalExpr_push_var e rAllInps rLevInps
            (v := valOfList valOfBits (bfsStepInps (cur.take j))) hIAI hILI
          set u1 := envSet e rAllInps (.arr (prefInps ++ [valOfList valOfBits (bfsStepInps (cur.take j))]))
          have hp2 := evalExpr_push_var u1 rAllOuts rLevOuts
            (v := valOfList valOfBits (bfsStepOuts (cur.take j)))
            (by dsimp only [u1]; rw [envSet_ne _ hAOI, hIAO])
            (by dsimp only [u1]; rw [envSet_ne _ (by omega : rLevOuts ≠ rAllInps), hILO])
          set u2 := envSet u1 rAllOuts (.arr (prefOuts ++ [valOfList valOfBits (bfsStepOuts (cur.take j))]))
          have hp3 : evalExpr u2 (.var rNext) =
              (valOfList (fun σ => valOfFinNat (fun x => σ x)) (bfsStepPerms (cur.take j)),
               (valOfList (fun σ => valOfFinNat (fun x => σ x)) (bfsStepPerms (cur.take j))).bitLen) := by
            rw [evalExpr_var]; dsimp only [u2, u1]
            rw [envSet_ne _ (by omega : rNext ≠ rAllOuts),
              envSet_ne _ (by omega : rNext ≠ rAllInps), hINxt]
          set u3 := envSet u2 rCur (valOfList (fun σ => valOfFinNat (fun x => σ x)) (bfsStepPerms (cur.take j)))
          have hp4 := evalExpr_add_nat u3 rCount rCount
            (by dsimp only [u3, u2, u1]; rw [envSet_ne _ (by omega : rCount ≠ rCur),
                envSet_ne _ (by omega : rCount ≠ rAllOuts),
                envSet_ne _ (by omega : rCount ≠ rAllInps), hICnt])
            (by dsimp only [u3, u2, u1]; rw [envSet_ne _ (by omega : rCount ≠ rCur),
                envSet_ne _ (by omega : rCount ≠ rAllOuts),
                envSet_ne _ (by omega : rCount ≠ rAllInps), hICnt])
          simp only [finishBlk]
          rw [evalAssigns_cons_eq hp1, evalAssigns_cons_eq hp2, evalAssigns_cons_eq hp3,
            evalAssigns_singleton_eq hp4]
          dsimp only
          have hblLI : (valOfList valOfBits (bfsStepInps (cur.take j))).bitLen ≤ 1 + 6 * 2 ^ k :=
            bitLen_valOfBitsList_le hd_lt _ (by simp [bfsStepInps_length, hcurLen])
          have hblLO : (valOfList valOfBits (bfsStepOuts (cur.take j))).bitLen ≤ 1 + 6 * 2 ^ k :=
            bitLen_valOfBitsList_le hd_lt _ (by simp [bfsStepOuts_length, hcurLen])
          have hlenNxt : (bfsStepPerms (cur.take j)).length ≤ 2 ^ (k - d) := by
            rw [bfsStepPerms_length, List.length_take, Nat.min_eq_left hj]
            have : 2 * cur.length = 2 ^ (k - d) := by
              rw [hcurLen, show k - d = (k - (d + 1)) + 1 by omega, pow_succ]; ring
            omega
          have hblNxt := bitLen_valOfPermList_le hd_le _ hlenNxt
          have hcs : cur.length.size ≤ k + 1 := le_trans (nat_size_mono' hcnt_le) hN_sz
          have hkN : k * (2 + 6 * 2 ^ k) ≤ 8 * (2 ^ k * (k + 2)) := by
            nlinarith only [hN1]
          have hN6 : 2 ^ k * (k + 6) ≤ 3 * (2 ^ k * (k + 2)) := by
            nlinarith only [hN1]
          have hN_le : 2 ^ k ≤ 2 ^ k * (k + 2) := Nat.le_mul_of_pos_right _ (by omega)
          have hk_le : k ≤ 2 ^ k * (k + 2) := by nlinarith only [hN1]
          have h70 : 70 * 2 ^ k * (k + 2) = 70 * (2 ^ k * (k + 2)) := by ring
          simp only [bitLen_valOfNat]
          rw [h70]
          omega
      have hMid := detSpec_seq hInLoop hFin
        (Post := fun _ e' => InvOut e' ∧ VOut e' < VOut env)
        (B := fun e => 1 + (VIn e * (innerB + 5 * (k + 1) + 17) + (5 * (k + 1) + 17)) +
          (70 * 2 ^ k * (k + 2) + 80))
        (fun _ _ _ hp _ => hp)
        (fun _ _ _ _ _ hp _ _ => hp)
        (fun _ _ _ _ _ => le_rfl)
      have hFull := detSpec_seq (detSpec_seqAssigns setupBlk (fun e => env = e)) hMid
        (Post := fun _ e' => InvOut e' ∧ VOut e' < VOut env)
        (B := fun _ => 16000 * (2 ^ k) ^ 3 * (k + 2))
        (by
          rintro _ e₁ rfl rfl _
          have hs1 := evalExpr_sub_one env rD hD (by omega)
          rw [Nat.add_sub_cancel] at hs1
          set u1 := envSet env rD (valOfNat d)
          have hs2 := evalExpr_shiftL_one u1 rD (by dsimp only [u1]; rw [envSet_self])
          set u2 := envSet u1 rM (valOfNat (2 ^ d))
          have hs3 := evalExpr_emptyArr u2
          set u3 := envSet u2 rLevInps (.arr [])
          have hs4 := evalExpr_emptyArr u3
          set u4 := envSet u3 rLevOuts (.arr [])
          have hs5 := evalExpr_emptyArr u4
          set u5 := envSet u4 rNext (.arr [])
          have hs6 := evalExpr_const_zero u5
          simp only [setupBlk]
          rw [evalAssigns_cons_eq hs1, evalAssigns_cons_eq hs2, evalAssigns_cons_eq hs3,
            evalAssigns_cons_eq hs4, evalAssigns_cons_eq hs5, evalAssigns_singleton_eq hs6]
          dsimp only
          exact ⟨by
              dsimp only [u5, u4, u3, u2, u1]
              simp [envSet_ne _ (by omega : rD ≠ rJ), envSet_ne _ (by omega : rD ≠ rNext),
                envSet_ne _ (by omega : rD ≠ rLevOuts), envSet_ne _ (by omega : rD ≠ rLevInps),
                envSet_ne _ (by omega : rD ≠ rM)],
            by
              dsimp only [u5, u4, u3, u2]
              simp [envSet_ne _ (by omega : rM ≠ rJ), envSet_ne _ (by omega : rM ≠ rNext),
                envSet_ne _ (by omega : rM ≠ rLevOuts), envSet_ne _ (by omega : rM ≠ rLevInps)],
            by
              dsimp only [u5, u4, u3, u2, u1]
              simp [envSet_ne _ (by omega : rCount ≠ rJ), envSet_ne _ (by omega : rCount ≠ rNext),
                envSet_ne _ (by omega : rCount ≠ rLevOuts), envSet_ne _ (by omega : rCount ≠ rLevInps),
                envSet_ne _ (by omega : rCount ≠ rM), envSet_ne _ (by omega : rCount ≠ rD), hCnt],
            by
              dsimp only [u5, u4, u3, u2, u1]
              simp [envSet_ne _ (by omega : rCur ≠ rJ), envSet_ne _ (by omega : rCur ≠ rNext),
                envSet_ne _ (by omega : rCur ≠ rLevOuts), envSet_ne _ (by omega : rCur ≠ rLevInps),
                envSet_ne _ (by omega : rCur ≠ rM), envSet_ne _ (by omega : rCur ≠ rD), hCur],
            by
              dsimp only [u5, u4, u3, u2, u1]
              simp [envSet_ne _ (by omega : rAllInps ≠ rJ), envSet_ne _ (by omega : rAllInps ≠ rNext),
                envSet_ne _ (by omega : rAllInps ≠ rLevOuts), envSet_ne _ (by omega : rAllInps ≠ rLevInps),
                envSet_ne _ (by omega : rAllInps ≠ rM), envSet_ne _ (by omega : rAllInps ≠ rD), hAI_E],
            by
              dsimp only [u5, u4, u3, u2, u1]
              simp [envSet_ne _ (by omega : rAllOuts ≠ rJ), envSet_ne _ (by omega : rAllOuts ≠ rNext),
                envSet_ne _ (by omega : rAllOuts ≠ rLevOuts), envSet_ne _ (by omega : rAllOuts ≠ rLevInps),
                envSet_ne _ (by omega : rAllOuts ≠ rM), envSet_ne _ (by omega : rAllOuts ≠ rD), hAO_E],
            0, Nat.zero_le _, by simp,
            by
              dsimp only [u5, u4, u3]
              simp [envSet_ne _ (by omega : rLevInps ≠ rJ), envSet_ne _ (by omega : rLevInps ≠ rNext),
                envSet_ne _ (by omega : rLevInps ≠ rLevOuts), valOfList, bfsStepInps],
            by
              dsimp only [u5, u4]
              simp [envSet_ne _ (by omega : rLevOuts ≠ rJ), envSet_ne _ (by omega : rLevOuts ≠ rNext),
                valOfList, bfsStepOuts],
            by
              dsimp only [u5]
              simp [envSet_ne _ (by omega : rNext ≠ rJ), valOfList, bfsStepPerms]⟩)
        (fun _ _ _ _ _ hp _ _ => hp)
        (by
          rintro _ e₁ rfl rfl _
          have hs1 := evalExpr_sub_one env rD hD (by omega)
          rw [Nat.add_sub_cancel] at hs1
          set u1 := envSet env rD (valOfNat d)
          have hs2 := evalExpr_shiftL_one u1 rD (by dsimp only [u1]; rw [envSet_self])
          set u2 := envSet u1 rM (valOfNat (2 ^ d))
          have hs3 := evalExpr_emptyArr u2
          set u3 := envSet u2 rLevInps (.arr [])
          have hs4 := evalExpr_emptyArr u3
          set u4 := envSet u3 rLevOuts (.arr [])
          have hs5 := evalExpr_emptyArr u4
          set u5 := envSet u4 rNext (.arr [])
          have hs6 := evalExpr_const_zero u5
          simp only [setupBlk]
          rw [evalAssigns_cons_eq hs1, evalAssigns_cons_eq hs2, evalAssigns_cons_eq hs3,
            evalAssigns_cons_eq hs4, evalAssigns_cons_eq hs5, evalAssigns_singleton_eq hs6]
          dsimp only
          have hV0 : VIn (envSet u5 rJ (valOfNat 0)) = cur.length := by
            simp [VIn, natOfVal_valOfNat]
          rw [hV0]
          -- Bound `cur.length * (2^d + 1)^3 ≤ 4 * (2^k)^3`
          have h2d_pos : 1 ≤ 2 ^ d := Nat.one_le_two_pow
          have h2d_le : 2 ^ d ≤ 2 ^ k := Nat.pow_le_pow_right (by decide) hd_le
          have hcub_le : (2 ^ d + 1) ^ 3 ≤ 4 * (2 ^ (d + 1)) * (2 ^ d) ^ 2 := by
            have hle : 2 ^ d + 1 ≤ 2 * 2 ^ d := by omega
            have h3 : (2 ^ d + 1) ^ 3 ≤ (2 * 2 ^ d) ^ 3 := Nat.pow_le_pow_left hle 3
            have heq : (2 * 2 ^ d) ^ 3 = 4 * (2 ^ (d + 1)) * (2 ^ d) ^ 2 := by rw [pow_succ]; ring
            omega
          have hcur_cub : cur.length * (2 ^ d + 1) ^ 3 ≤ 4 * (2 ^ k) ^ 3 := by
            calc cur.length * (2 ^ d + 1) ^ 3
                ≤ 2 ^ (k - (d + 1)) * (4 * 2 ^ (d + 1) * (2 ^ d) ^ 2) := by
                  rw [hcurLen]; exact Nat.mul_le_mul_left _ hcub_le
              _ = 4 * (2 ^ (k - (d + 1)) * 2 ^ (d + 1)) * (2 ^ d) ^ 2 := by ring
              _ = 4 * 2 ^ k * (2 ^ d) ^ 2 := by rw [mul_two_pow_sub_eq hd_lt]
              _ ≤ 4 * 2 ^ k * (2 ^ k) ^ 2 :=
                  Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h2d_le 2)
              _ = 4 * (2 ^ k) ^ 3 := by ring
          have hN2 : (2 ^ k) ^ 2 ≤ (2 ^ k) ^ 3 := by
            have : (2 ^ k) ^ 3 = (2 ^ k) ^ 2 * 2 ^ k := by ring
            rw [this]; exact Nat.le_mul_of_pos_right _ hN1
          have hN1_3 : 2 ^ k ≤ (2 ^ k) ^ 3 := by
            have : (2 ^ k) ^ 3 = 2 ^ k * (2 ^ k) ^ 2 := by ring
            rw [this]; exact Nat.le_mul_of_pos_right _ (by positivity)
          have hB1 : cur.length * (1800 * (2 ^ d + 1) ^ 3 * (k + 4)) ≤
              14400 * (2 ^ k) ^ 3 * (k + 2) := by
            calc cur.length * (1800 * (2 ^ d + 1) ^ 3 * (k + 4))
                = 1800 * (cur.length * (2 ^ d + 1) ^ 3) * (k + 4) := by ring
              _ ≤ 1800 * (4 * (2 ^ k) ^ 3) * (2 * (k + 2)) :=
                  Nat.mul_le_mul (Nat.mul_le_mul_left 1800 hcur_cub) (by omega)
              _ = 14400 * (2 ^ k) ^ 3 * (k + 2) := by ring
          have hB2 : cur.length * (25 * 2 ^ k * (k + 6)) ≤ 75 * (2 ^ k) ^ 3 * (k + 2) := by
            calc cur.length * (25 * 2 ^ k * (k + 6))
                ≤ 2 ^ k * (25 * 2 ^ k * (3 * (k + 2))) :=
                  Nat.mul_le_mul hcnt_le (Nat.mul_le_mul_left _ (by omega))
              _ = 75 * (2 ^ k) ^ 2 * (k + 2) := by ring
              _ ≤ 75 * (2 ^ k) ^ 3 * (k + 2) :=
                  Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 75 hN2)
          have hB3 : cur.length * (200 + 5 * (k + 1) + 17) ≤ 250 * (2 ^ k) ^ 3 * (k + 2) := by
            have h1 : 200 + 5 * (k + 1) + 17 ≤ 250 * (k + 2) := by omega
            calc cur.length * (200 + 5 * (k + 1) + 17)
                ≤ (2 ^ k) ^ 3 * (250 * (k + 2)) :=
                  Nat.mul_le_mul (le_trans hcnt_le hN1_3) h1
              _ = 250 * (2 ^ k) ^ 3 * (k + 2) := by ring
          have hExp : cur.length * (innerB + 5 * (k + 1) + 17) =
              cur.length * (1800 * (2 ^ d + 1) ^ 3 * (k + 4)) +
              cur.length * (25 * 2 ^ k * (k + 6)) +
              cur.length * (200 + 5 * (k + 1) + 17) := by dsimp only [innerB]; ring
          have hd_sz1 : (d + 1).size ≤ k := le_trans (nat_size_le_self' (d + 1)) hd_lt
          have hd_sz : d.size ≤ k := le_trans (nat_size_le_self' d) hd_le
          have hBase : 1 ≤ (2 ^ k) ^ 3 := le_trans hN1 hN1_3
          have hBig : 70 * 2 ^ k * (k + 2) ≤ 70 * (2 ^ k) ^ 3 * (k + 2) :=
            Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 70 hN1_3)
          have hkBase : k + 2 ≤ (2 ^ k) ^ 3 * (k + 2) := Nat.le_mul_of_pos_left _ hBase
          have hSmall : 1 + (1 + (2 * ((d + 1).size + 2) + 6) + (1 + (d.size + 2 + d + 7) +
              (1 + 1 + (1 + 1 + (1 + 1 + 2))))) + (1 + (5 * (k + 1) + 17) + 80) ≤
              200 * (2 ^ k) ^ 3 * (k + 2) := by
            have h200 : 200 * (2 ^ k) ^ 3 * (k + 2) = 200 * ((2 ^ k) ^ 3 * (k + 2)) := by ring
            rw [h200]; omega
          simp only [bitLen_valOfNat]
          rw [hExp]
          have hR1 : 16000 * (2 ^ k) ^ 3 * (k + 2) = 16000 * ((2 ^ k) ^ 3 * (k + 2)) := by ring
          have hR2 : 14400 * (2 ^ k) ^ 3 * (k + 2) = 14400 * ((2 ^ k) ^ 3 * (k + 2)) := by ring
          have hR3 : 75 * (2 ^ k) ^ 3 * (k + 2) = 75 * ((2 ^ k) ^ 3 * (k + 2)) := by ring
          have hR4 : 250 * (2 ^ k) ^ 3 * (k + 2) = 250 * ((2 ^ k) ^ 3 * (k + 2)) := by ring
          have hR5 : 70 * (2 ^ k) ^ 3 * (k + 2) = 70 * ((2 ^ k) ^ 3 * (k + 2)) := by ring
          have hR6 : 200 * (2 ^ k) ^ 3 * (k + 2) = 200 * ((2 ^ k) ^ 3 * (k + 2)) := by ring
          omega)
      exact hFull env rfl
  have hOutLoop := detSpec_while_uniform (.le (.const 1) (.var rD)) _ InvOut VOut
    (fun _ => 16000 * (2 ^ k) ^ 3 * (k + 2))
    (16000 * (2 ^ k) ^ 3 * (k + 2) + 2 * k + 12)
    (2 * k + 12)
    hOutBody
    (by
      rintro env ⟨d, hd, _, _, _, hD, _, _, _, _, _, _, _⟩ _
      rw [(evalExpr_one_le_nat env rD hD).2]
      have hds : d.size ≤ k := le_trans (nat_size_le_self' d) hd
      simp only [bitLen_valOfNat]; omega)
    (by
      rintro env ⟨d, hd, _, _, _, hD, _, _, _, _, _, _, _⟩ _
      rw [(evalExpr_one_le_nat env rD hD).2]
      have hds : d.size ≤ k := le_trans (nat_size_le_self' d) hd
      simp only [bitLen_valOfNat]; omega)
  -- Initialisation block before outer loop
  set initBlk : List (ℕ × Expr) :=
    [(rD,       .var rK),
     (rCount,   .const 1),
     (rCur,     .emptyArr),
     (rCur,     .push (.var rCur) (.var rSigma)),
     (rAllInps, .emptyArr),
     (rAllOuts, .emptyArr)]
  refine detSpec_seq (detSpec_seqAssigns initBlk _) hOutLoop ?_ ?_ ?_
  · rintro env env₁ ⟨hK_E, hS_E⟩ rfl _
    have hi1 : evalExpr env (.var rK) = (valOfNat k, (valOfNat k).bitLen) := by
      rw [evalExpr_var, hK_E]
    set u1 := envSet env rD (valOfNat k)
    have hi2 := evalExpr_const_one u1
    set u2 := envSet u1 rCount (valOfNat 1)
    have hi3 := evalExpr_emptyArr u2
    set u3 := envSet u2 rCur (.arr [])
    have hi4 := evalExpr_push_var u3 rCur rSigma (v := valOfFinNat (fun x => π x))
      (by dsimp only [u3]; rw [envSet_self])
      (by dsimp only [u3, u2, u1]; rw [envSet_ne _ (by omega : rSigma ≠ rCur),
          envSet_ne _ (by omega : rSigma ≠ rCount), envSet_ne _ (by omega : rSigma ≠ rD), hS_E])
    simp only [List.nil_append] at hi4
    set u4 := envSet u3 rCur (.arr [valOfFinNat (fun x => π x)])
    have hi5 := evalExpr_emptyArr u4
    set u5 := envSet u4 rAllInps (.arr [])
    have hi6 := evalExpr_emptyArr u5
    simp only [initBlk]
    rw [evalAssigns_cons_eq hi1, evalAssigns_cons_eq hi2, evalAssigns_cons_eq hi3,
      evalAssigns_cons_eq hi4, evalAssigns_cons_eq hi5, evalAssigns_singleton_eq hi6]
    dsimp only
    exact ⟨k, le_rfl, [π], [], [],
      by
        dsimp only [u5, u4, u3, u2, u1]
        simp [envSet_ne _ (by omega : rD ≠ rAllOuts), envSet_ne _ (by omega : rD ≠ rAllInps),
          envSet_ne _ (by omega : rD ≠ rCur), envSet_ne _ (by omega : rD ≠ rCount)],
      by simp,
      by
        dsimp only [u5, u4, u3, u2]
        simp [envSet_ne _ (by omega : rCount ≠ rAllOuts), envSet_ne _ (by omega : rCount ≠ rAllInps),
          envSet_ne _ (by omega : rCount ≠ rCur)],
      by
        dsimp only [u5, u4]
        simp [envSet_ne _ (by omega : rCur ≠ rAllOuts), envSet_ne _ (by omega : rCur ≠ rAllInps),
          valOfList],
      by dsimp only [u5]; simp [envSet_ne _ hAOI.symm],
      by simp, by simp, by simp⟩
  · rintro env env₁ env₂ _ _ ⟨⟨d, _, cur, prefInps, prefOuts, hD, _, _, _, hAI_E, hAO_E,
      hPrefI, hPrefO⟩, hcond⟩ _ _
    have hd0 : d = 0 := by
      rw [(evalExpr_one_le_nat env₂ rD hD).1] at hcond
      have := of_decide_eq_false hcond
      omega
    subst hd0
    simp only [bfsRun, List.append_nil] at hPrefI hPrefO
    exact ⟨by rw [hAI_E, hPrefI], by rw [hAO_E, hPrefO]⟩
  · rintro env env₁ ⟨hK_E, hS_E⟩ rfl _
    have hi1 : evalExpr env (.var rK) = (valOfNat k, (valOfNat k).bitLen) := by
      rw [evalExpr_var, hK_E]
    set u1 := envSet env rD (valOfNat k)
    have hi2 := evalExpr_const_one u1
    set u2 := envSet u1 rCount (valOfNat 1)
    have hi3 := evalExpr_emptyArr u2
    set u3 := envSet u2 rCur (.arr [])
    have hi4 := evalExpr_push_var u3 rCur rSigma (v := valOfFinNat (fun x => π x))
      (by dsimp only [u3]; rw [envSet_self])
      (by dsimp only [u3, u2, u1]; rw [envSet_ne _ (by omega : rSigma ≠ rCur),
          envSet_ne _ (by omega : rSigma ≠ rCount), envSet_ne _ (by omega : rSigma ≠ rD), hS_E])
    simp only [List.nil_append] at hi4
    set u4 := envSet u3 rCur (.arr [valOfFinNat (fun x => π x)])
    have hi5 := evalExpr_emptyArr u4
    set u5 := envSet u4 rAllInps (.arr [])
    have hi6 := evalExpr_emptyArr u5
    simp only [initBlk]
    rw [evalAssigns_cons_eq hi1, evalAssigns_cons_eq hi2, evalAssigns_cons_eq hi3,
      evalAssigns_cons_eq hi4, evalAssigns_cons_eq hi5, evalAssigns_singleton_eq hi6]
    dsimp only
    have hVk : VOut (envSet u5 rAllOuts (.arr [])) = k := by
      have hDk : envSet u5 rAllOuts (.arr []) rD = valOfNat k := by
        dsimp only [u5, u4, u3, u2, u1]
        simp [envSet_ne _ (by omega : rD ≠ rAllOuts), envSet_ne _ (by omega : rD ≠ rAllInps),
          envSet_ne _ (by omega : rD ≠ rCur), envSet_ne _ (by omega : rD ≠ rCount)]
      simp [VOut, hDk, natOfVal_valOfNat]
    rw [hVk]
    have hblS := bitLen_valOfFinNat_le (fun x => π x)
    have hη : (valOfFinNat fun x => π x).bitLen = (valOfFinNat ⇑π).bitLen := rfl
    have hblS' : (valOfFinNat fun x => π x).bitLen ≤ 1 + 2 ^ k * (k + 4) := by
      have hm := Nat.mul_le_mul_left (2 ^ k) (show (2 ^ k).size + 3 ≤ k + 4 by omega)
      omega
    have hN1_3 : 2 ^ k ≤ (2 ^ k) ^ 3 := by
      have : (2 ^ k) ^ 3 = 2 ^ k * (2 ^ k) ^ 2 := by ring
      rw [this]; exact Nat.le_mul_of_pos_right _ (by positivity)
    have hBase : 1 ≤ (2 ^ k) ^ 3 := le_trans hN1 hN1_3
    have hLoopBd : k * (16000 * (2 ^ k) ^ 3 * (k + 2) + 2 * k + 12) ≤
        16020 * (2 ^ k) ^ 3 * (k + 2) ^ 2 := by
      have h1 : 16000 * (2 ^ k) ^ 3 * (k + 2) + 2 * k + 12 ≤ 16020 * (2 ^ k) ^ 3 * (k + 2) := by
        nlinarith only [hBase]
      calc k * (16000 * (2 ^ k) ^ 3 * (k + 2) + 2 * k + 12)
          ≤ (k + 2) * (16020 * (2 ^ k) ^ 3 * (k + 2)) := Nat.mul_le_mul (by omega) h1
        _ = 16020 * (2 ^ k) ^ 3 * (k + 2) ^ 2 := by ring
    simp only [bitLen_valOfNat, Val.bitLen_arr, List.map_nil, List.sum_nil]
    nlinarith only [hLoopBd, hblS', hN1_3, hBase, hk_sz]

/-- One outer-loop body of `progBenesAssemble` combining level `t + 1` trees into level `t`. -/
private def progBenesAssembleBody (rAllInps rAllOuts base : ℕ) : DetProg :=
  let rCount := base
  let rTrees := base + 1
  let rT := base + 2
  let rLevInps := base + 3
  let rLevOuts := base + 4
  let rNext := base + 5
  let rJ := base + 6
  let rIdx := base + 7
  let rA := base + 8
  let rT0 := base + 9
  let rT1 := base + 10
  let rB := base + 11
  let rNode := base + 12
  .seq
    (seqAssigns
      [(rT,       .sub (.var rT) (.const 1)),
       (rCount,   .div (.var rCount) (.const 2)),
       (rLevInps, .get (.var rAllInps) (.var rT)),
       (rLevOuts, .get (.var rAllOuts) (.var rT)),
       (rNext,    .emptyArr),
       (rJ,       .const 0)])
    (.seq
      (.while (eLt (.var rJ) (.var rCount))
        (.seq
          (seqAssigns
            [(rA,   .get (.var rLevInps) (.var rJ)),
             (rIdx, .add (.var rJ) (.var rJ)),
             (rT0,  .get (.var rTrees) (.var rIdx)),
             (rIdx, .add (.var rIdx) (.const 1)),
             (rT1,  .get (.var rTrees) (.var rIdx)),
             (rB,   .get (.var rLevOuts) (.var rJ))])
          (seqAssigns
            [(rNode, .emptyArr),
             (rNode, .push (.var rNode) (.var rA)),
             (rNode, .push (.var rNode) (.var rT0)),
             (rNode, .push (.var rNode) (.var rT1)),
             (rNode, .push (.var rNode) (.var rB)),
             (rNext, .push (.var rNext) (.var rNode)),
             (rJ,    .add (.var rJ) (.const 1))])))
      (.assign rTrees (.var rNext)))

/-- Non-recursive bottom-up Beneš tree assembly (`progBenesAssemble`): given `rK = k`,
`rAllInps = .arr (bfsRun k [π]).2.1`, and `rAllOuts = .arr (bfsRun k [π]).2.2`, folds the
level arrays bottom-up into `rOut = valOfSwI k (benesSw k π)`.
Modifies only `{rOut} ∪ [base, base + 13)`. -/
def progBenesAssemble (rK rAllInps rAllOuts rOut base : ℕ) : DetProg :=
  let rCount := base
  let rTrees := base + 1
  let rT := base + 2
  .seq (.assign rCount (.shiftL (.const 1) (.var rK)))
    (.seq (progReplicateConst rCount rTrees rT .emptyArr)
      (.seq (.assign rT (.var rK))
        (.seq (.while (.le (.const 1) (.var rT)) (progBenesAssembleBody rAllInps rAllOuts base))
          (.assign rOut (.get (.var rTrees) (.const 0))))))

lemma progBenesAssemble_mods (rK rAllInps rAllOuts rOut base : ℕ) :
    (progBenesAssemble rK rAllInps rAllOuts rOut base).mods ⊆
      insert rOut (Finset.Ico base (base + 13)) := by
  intro r hr
  simp only [progBenesAssemble, progBenesAssembleBody, progReplicateConst, seqAssigns, Stmt.mods,
    Finset.mem_union, Finset.mem_singleton, Finset.mem_insert, Finset.mem_Ico] at hr ⊢
  omega

private theorem progBenesAssembleBody_spec (rAllInps rAllOuts base : ℕ)
    (hAI : rAllInps < base) (hAO : rAllOuts < base)
    {k : ℕ} (π : Equiv.Perm (Fin (2 ^ k))) :
    let allInps := (bfsRun k [π]).2.1
    let allOuts := (bfsRun k [π]).2.2
    let treesAt : ℕ → List Val := fun t =>
      assembleAll (allInps.drop t) (allOuts.drop t) (List.replicate (2 ^ k) (.arr []))
    let InvOut : (ℕ → Val) → Prop := fun env =>
      env rAllInps = .arr allInps ∧ env rAllOuts = .arr allOuts ∧
      ∃ t ≤ k, env (base + 2) = valOfNat t ∧ env base = valOfNat (2 ^ t) ∧
        env (base + 1) = .arr (treesAt t)
    let VOut : (ℕ → Val) → ℕ := fun env =>
      match natOfVal (env (base + 2)) with
      | some t => t
      | none => 0
    DetSpec (progBenesAssembleBody rAllInps rAllOuts base)
      (fun env => InvOut env ∧ (evalExpr env (.le (.const 1) (.var (base + 2)))).1.toBool = true)
      (fun env env' => InvOut env' ∧ VOut env' < VOut env)
      (fun _ => 600 * (2 ^ k) ^ 2 * (k + 2)) := by
  intro allInps allOuts treesAt InvOut VOut
  set rCount := base
  set rTrees := base + 1
  set rT := base + 2
  set rLevInps := base + 3
  set rLevOuts := base + 4
  set rNext := base + 5
  set rJ := base + 6
  set rIdx := base + 7
  set rA := base + 8
  set rT0 := base + 9
  set rT1 := base + 10
  set rB := base + 11
  set rNode := base + 12
  have hN1 : 1 ≤ 2 ^ k := Nat.one_le_two_pow
  have hN_sz : (2 ^ k).size ≤ k + 1 := nat_size_two_pow_le k
  have hLenI : allInps.length = k := (bfsRun_lengths k [π]).2.1
  have hLenO : allOuts.length = k := (bfsRun_lengths k [π]).2.2
  have hBfsMem := bfsRun_mem_bitLen_le k [π] (2 ^ k) (by simp)
  have hAllI_bl : (Val.arr allInps).bitLen ≤ 1 + k * (2 + 6 * 2 ^ k) := by
    have h := bitLen_arr_le_of_mem allInps (1 + 6 * 2 ^ k) hBfsMem.1
    rw [hLenI] at h
    simpa only [show 1 + (1 + 6 * 2 ^ k) = 2 + 6 * 2 ^ k by omega] using h
  have hAllO_bl : (Val.arr allOuts).bitLen ≤ 1 + k * (2 + 6 * 2 ^ k) := by
    have h := bitLen_arr_le_of_mem allOuts (1 + 6 * 2 ^ k) hBfsMem.2
    rw [hLenO] at h
    simpa only [show 1 + (1 + 6 * 2 ^ k) = 2 + 6 * 2 ^ k by omega] using h
  set setupBlk : List (ℕ × Expr) :=
    [(rT,       .sub (.var rT) (.const 1)),
     (rCount,   .div (.var rCount) (.const 2)),
     (rLevInps, .get (.var rAllInps) (.var rT)),
     (rLevOuts, .get (.var rAllOuts) (.var rT)),
     (rNext,    .emptyArr),
     (rJ,       .const 0)]
  set blk1 : List (ℕ × Expr) :=
    [(rA,   .get (.var rLevInps) (.var rJ)),
     (rIdx, .add (.var rJ) (.var rJ)),
     (rT0,  .get (.var rTrees) (.var rIdx)),
     (rIdx, .add (.var rIdx) (.const 1)),
     (rT1,  .get (.var rTrees) (.var rIdx)),
     (rB,   .get (.var rLevOuts) (.var rJ))]
  set blk2 : List (ℕ × Expr) :=
    [(rNode, .emptyArr),
     (rNode, .push (.var rNode) (.var rA)),
     (rNode, .push (.var rNode) (.var rT0)),
     (rNode, .push (.var rNode) (.var rT1)),
     (rNode, .push (.var rNode) (.var rB)),
     (rNext, .push (.var rNext) (.var rNode)),
     (rJ,    .add (.var rJ) (.const 1))]
  intro env ⟨⟨hAI_E, hAO_E, t1, ht1, hT, hCnt, hTr⟩, hcond⟩
  change env rT = valOfNat t1 at hT
  change env rCount = valOfNat (2 ^ t1) at hCnt
  change env rTrees = .arr (treesAt t1) at hTr
  have ht1_pos : 1 ≤ t1 := by
    rw [(evalExpr_one_le_nat env rT hT).1] at hcond
    exact of_decide_eq_true hcond
  cases t1 with
  | zero => omega
  | succ t =>
      have ht_lt : t < k := by omega
      have ht_le : t ≤ k := by omega
      obtain ⟨inpsL, outsL, hgetI, hgetO, hlI, hlO, hblI, hblO, hTrStep⟩ :=
        bfsRun_level_step k π ht_lt
      have hTrNext := assembleAll_bfsRun_drop k π ht1
      have hTrCur := assembleAll_bfsRun_drop k π ht_le
      have hTrLen : (treesAt (t + 1)).length = 2 * 2 ^ t := by
        rw [hTrNext.1, pow_succ]; ring
      let nodeOf : ℕ → Val := fun j =>
        Val.arr [inpsL.getD j (.int 0), (treesAt (t + 1)).getD (2 * j) (.int 0),
          (treesAt (t + 1)).getD (2 * j + 1) (.int 0), outsL.getD j (.int 0)]
      have hTrRange : treesAt t = (List.range (2 ^ t)).map nodeOf := by
        dsimp only [treesAt]
        rw [hTrStep]
        exact assembleStep_eq_range (2 ^ t) inpsL outsL (treesAt (t + 1)) hlI hlO hTrLen
      -- Inner loop invariant
      set InvIn : (ℕ → Val) → Prop := fun e =>
        e rAllInps = .arr allInps ∧ e rAllOuts = .arr allOuts ∧
        e rT = valOfNat t ∧ e rCount = valOfNat (2 ^ t) ∧
        e rTrees = .arr (treesAt (t + 1)) ∧
        e rLevInps = .arr inpsL ∧ e rLevOuts = .arr outsL ∧
        ∃ j ≤ 2 ^ t, e rJ = valOfNat j ∧ e rNext = .arr ((List.range j).map nodeOf)
      set VIn : (ℕ → Val) → ℕ := fun e =>
        match natOfVal (e rJ) with
        | some j => 2 ^ t - j
        | none => 0
      have hInBody : DetSpec (.seq (seqAssigns blk1) (seqAssigns blk2))
          (fun e => InvIn e ∧ (evalExpr e (eLt (.var rJ) (.var rCount))).1.toBool = true)
          (fun e e' => InvIn e' ∧ VIn e' < VIn e)
          (fun _ => 500 * (k + 2) * 2 ^ k) := by
        intro e ⟨⟨hIAI, hIAO, hIT, hICnt, hITr, hILI, hILO, j, hj, hIJ, hINxt⟩, hIcond⟩
        have hjlt : j < 2 ^ t := by
          rw [(evalExpr_eLt_nat e rJ rCount hIJ hICnt).1] at hIcond
          exact of_decide_eq_true hIcond
        set va := inpsL.getD j (.int 0)
        set vt0 := (treesAt (t + 1)).getD (2 * j) (.int 0)
        set vt1 := (treesAt (t + 1)).getD (2 * j + 1) (.int 0)
        set vb := outsL.getD j (.int 0)
        -- Block 1
        have hgA := evalExpr_get e rLevInps rJ hILI hIJ
        set u1 := envSet e rA va
        have ha1 := evalExpr_add_nat u1 rJ rJ
          (by dsimp only [u1]; rw [envSet_ne _ (by omega : rJ ≠ rA), hIJ])
          (by dsimp only [u1]; rw [envSet_ne _ (by omega : rJ ≠ rA), hIJ])
        have h2j : j + j = 2 * j := by omega
        rw [h2j] at ha1
        set u2 := envSet u1 rIdx (valOfNat (2 * j))
        have hg0 := evalExpr_get u2 rTrees rIdx
          (by dsimp only [u2, u1]; rw [envSet_ne _ (by omega : rTrees ≠ rIdx),
              envSet_ne _ (by omega : rTrees ≠ rA), hITr])
          (by dsimp only [u2]; rw [envSet_self])
        set u3 := envSet u2 rT0 vt0
        have ha2 := evalExpr_add_one u3 rIdx
          (by dsimp only [u3, u2]; rw [envSet_ne _ (by omega : rIdx ≠ rT0), envSet_self])
        set u4 := envSet u3 rIdx (valOfNat (2 * j + 1))
        have hg1 := evalExpr_get u4 rTrees rIdx
          (by dsimp only [u4, u3, u2, u1]; rw [envSet_ne _ (by omega : rTrees ≠ rIdx),
              envSet_ne _ (by omega : rTrees ≠ rT0), envSet_ne _ (by omega : rTrees ≠ rIdx),
              envSet_ne _ (by omega : rTrees ≠ rA), hITr])
          (by dsimp only [u4]; rw [envSet_self])
        set u5 := envSet u4 rT1 vt1
        have hgB := evalExpr_get u5 rLevOuts rJ
          (by dsimp only [u5, u4, u3, u2, u1]; rw [envSet_ne _ (by omega : rLevOuts ≠ rT1),
              envSet_ne _ (by omega : rLevOuts ≠ rIdx), envSet_ne _ (by omega : rLevOuts ≠ rT0),
              envSet_ne _ (by omega : rLevOuts ≠ rIdx), envSet_ne _ (by omega : rLevOuts ≠ rA), hILO])
          (by dsimp only [u5, u4, u3, u2, u1]; rw [envSet_ne _ (by omega : rJ ≠ rT1),
              envSet_ne _ (by omega : rJ ≠ rIdx), envSet_ne _ (by omega : rJ ≠ rT0),
              envSet_ne _ (by omega : rJ ≠ rIdx), envSet_ne _ (by omega : rJ ≠ rA), hIJ])
        set u6 := envSet u5 rB vb
        have hS_le : 2 ^ k ≤ (k + 1) * 2 ^ k := Nat.le_mul_of_pos_left _ (Nat.succ_pos k)
        have hS1 : 1 ≤ (k + 1) * 2 ^ k := le_trans hN1 hS_le
        have h2t_le : 2 ^ t ≤ 2 ^ k := Nat.pow_le_pow_right (by decide) ht_le
        have h2t1_le : 2 * 2 ^ t ≤ 2 ^ k := by
          rw [show 2 * 2 ^ t = 2 ^ (t + 1) by rw [pow_succ]; ring]
          exact Nat.pow_le_pow_right (by decide) ht1
        have hsj : j.size ≤ k + 1 := le_trans (nat_size_mono' (le_trans hj h2t_le)) hN_sz
        have hs2j : (2 * j).size ≤ k + 1 := le_trans (nat_size_mono' (by omega)) hN_sz
        have hs2j1 : (2 * j + 1).size ≤ k + 1 := le_trans (nat_size_mono' (by omega)) hN_sz
        have hBlk1 : (evalAssigns e blk1).1 = u6 ∧
            (evalAssigns e blk1).2 ≤ 70 * ((k + 1) * 2 ^ k) + 14 * k + 80 := by
          simp only [blk1]
          rw [evalAssigns_cons_eq hgA, evalAssigns_cons_eq ha1, evalAssigns_cons_eq hg0,
            evalAssigns_cons_eq ha2, evalAssigns_cons_eq hg1, evalAssigns_singleton_eq hgB]
          refine ⟨rfl, ?_⟩
          have hblT : (Val.arr (treesAt (t + 1))).bitLen ≤ 10 * ((k + 1) * 2 ^ k) := by
            simpa only [Nat.mul_assoc] using hTrNext.2
          simp only [bitLen_valOfNat]
          omega
        -- Block 2
        have hp0 := evalExpr_emptyArr u6
        set v1 := envSet u6 rNode (.arr [])
        have hp1 := evalExpr_push_var v1 rNode rA (v := va)
          (by dsimp only [v1]; rw [envSet_self])
          (by
            dsimp only [v1, u6, u5, u4, u3, u2, u1]
            simp [envSet_ne _ (by omega : rA ≠ rNode), envSet_ne _ (by omega : rA ≠ rB),
              envSet_ne _ (by omega : rA ≠ rT1), envSet_ne _ (by omega : rA ≠ rIdx),
              envSet_ne _ (by omega : rA ≠ rT0)])
        simp only [List.nil_append] at hp1
        set v2 := envSet v1 rNode (.arr [va])
        have hp2 := evalExpr_push_var v2 rNode rT0 (v := vt0)
          (by dsimp only [v2]; rw [envSet_self])
          (by
            dsimp only [v2, v1, u6, u5, u4, u3]
            simp [envSet_ne _ (by omega : rT0 ≠ rNode), envSet_ne _ (by omega : rT0 ≠ rB),
              envSet_ne _ (by omega : rT0 ≠ rT1), envSet_ne _ (by omega : rT0 ≠ rIdx)])
        simp only [List.cons_append, List.nil_append] at hp2
        set v3 := envSet v2 rNode (.arr [va, vt0])
        have hp3 := evalExpr_push_var v3 rNode rT1 (v := vt1)
          (by dsimp only [v3]; rw [envSet_self])
          (by
            dsimp only [v3, v2, v1, u6, u5]
            simp [envSet_ne _ (by omega : rT1 ≠ rNode), envSet_ne _ (by omega : rT1 ≠ rB)])
        simp only [List.cons_append, List.nil_append] at hp3
        set v4 := envSet v3 rNode (.arr [va, vt0, vt1])
        have hp4 := evalExpr_push_var v4 rNode rB (v := vb)
          (by dsimp only [v4]; rw [envSet_self])
          (by dsimp only [v4, v3, v2, v1, u6]; simp [envSet_ne _ (by omega : rB ≠ rNode)])
        simp only [List.cons_append, List.nil_append] at hp4
        change evalExpr v4 _ = (nodeOf j, _) at hp4
        set v5 := envSet v4 rNode (nodeOf j)
        have hp5 := evalExpr_push_var v5 rNext rNode (xs := (List.range j).map nodeOf) (v := nodeOf j)
          (by
            dsimp only [v5, v4, v3, v2, v1, u6, u5, u4, u3, u2, u1]
            simp [envSet_ne _ (by omega : rNext ≠ rNode), envSet_ne _ (by omega : rNext ≠ rB),
              envSet_ne _ (by omega : rNext ≠ rT1), envSet_ne _ (by omega : rNext ≠ rIdx),
              envSet_ne _ (by omega : rNext ≠ rT0), envSet_ne _ (by omega : rNext ≠ rA), hINxt])
          (by dsimp only [v5]; rw [envSet_self])
        set v6 := envSet v5 rNext (.arr ((List.range j).map nodeOf ++ [nodeOf j]))
        have hp6 := evalExpr_add_one v6 rJ (i := j)
          (by
            dsimp only [v6, v5, v4, v3, v2, v1, u6, u5, u4, u3, u2, u1]
            simp [envSet_ne _ (by omega : rJ ≠ rNext), envSet_ne _ (by omega : rJ ≠ rNode),
              envSet_ne _ (by omega : rJ ≠ rB), envSet_ne _ (by omega : rJ ≠ rT1),
              envSet_ne _ (by omega : rJ ≠ rIdx), envSet_ne _ (by omega : rJ ≠ rT0),
              envSet_ne _ (by omega : rJ ≠ rA), hIJ])
        have hBlk2 : (evalAssigns u6 blk2).1 = envSet v6 rJ (valOfNat (j + 1)) ∧
            (evalAssigns u6 blk2).2 ≤ 270 * ((k + 1) * 2 ^ k) + 2 * k + 120 := by
          simp only [blk2]
          rw [evalAssigns_cons_eq hp0, evalAssigns_cons_eq hp1, evalAssigns_cons_eq hp2,
            evalAssigns_cons_eq hp3, evalAssigns_cons_eq hp4, evalAssigns_cons_eq hp5,
            evalAssigns_singleton_eq hp6]
          refine ⟨rfl, ?_⟩
          have hblTNext : (Val.arr (treesAt (t + 1))).bitLen ≤ 10 * ((k + 1) * 2 ^ k) := by
            simpa only [Nat.mul_assoc] using hTrNext.2
          have hblTCur : (Val.arr (treesAt t)).bitLen ≤ 10 * ((k + 1) * 2 ^ k) := by
            simpa only [Nat.mul_assoc] using hTrCur.2
          have hbl_a : va.bitLen ≤ 7 * ((k + 1) * 2 ^ k) + 1 :=
            le_trans (Val.bitLen_getD_le inpsL j) (by omega)
          have hbl_b : vb.bitLen ≤ 7 * ((k + 1) * 2 ^ k) + 1 :=
            le_trans (Val.bitLen_getD_le outsL j) (by omega)
          have hbl_t0 : vt0.bitLen ≤ 10 * ((k + 1) * 2 ^ k) + 1 :=
            le_trans (Val.bitLen_getD_le (treesAt (t + 1)) (2 * j)) (by omega)
          have hbl_t1 : vt1.bitLen ≤ 10 * ((k + 1) * 2 ^ k) + 1 :=
            le_trans (Val.bitLen_getD_le (treesAt (t + 1)) (2 * j + 1)) (by omega)
          have hbl_nxt : (Val.arr ((List.range j).map nodeOf)).bitLen ≤ 10 * ((k + 1) * 2 ^ k) := by
            have hpref : (List.range j).map nodeOf ++
                ((List.range (2 ^ t - j)).map (nodeOf ∘ (j + ·))) = treesAt t := by
              rw [hTrRange, ← List.map_map, ← List.map_append]
              congr 1
              rw [← List.range_add, Nat.add_sub_of_le hj]
            have hle := bitLen_arr_prefix_le ((List.range j).map nodeOf)
              ((List.range (2 ^ t - j)).map (nodeOf ∘ (j + ·)))
            rw [hpref] at hle
            exact le_trans hle hblTCur
          have hbl_node : (nodeOf j).bitLen ≤ 34 * ((k + 1) * 2 ^ k) + 9 := by
            simp only [nodeOf, Val.bitLen_arr, List.map_cons, List.map_nil, List.sum_cons,
              List.sum_nil]
            change 1 + (1 + va.bitLen + (1 + vt0.bitLen + (1 + vt1.bitLen + (1 + vb.bitLen + 0)))) ≤ _
            omega
          simp only [Val.bitLen_arr, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
            bitLen_valOfNat] at hbl_nxt ⊢
          omega
        have hSeq := detSpec_seq (detSpec_seqAssigns blk1 (fun e₀ => e = e₀))
          (detSpec_seqAssigns blk2 (fun e₀ => u6 = e₀))
          (Post := fun _ e' => InvIn e' ∧ VIn e' < VIn e)
          (B := fun _ => 500 * (k + 2) * 2 ^ k)
          (by rintro _ e₁ rfl rfl _; exact hBlk1.1.symm)
          (by
            rintro _ e₁ e₂ rfl hp₁ hp₂ _ _
            subst hp₁; subst hp₂
            rw [hBlk1.1, hBlk2.1]
            refine ⟨⟨by
                  dsimp only [v6, v5, v4, v3, v2, v1, u6, u5, u4, u3, u2, u1]
                  simp [envSet_ne _ (by omega : rAllInps ≠ rJ), envSet_ne _ (by omega : rAllInps ≠ rNext),
                    envSet_ne _ (by omega : rAllInps ≠ rNode), envSet_ne _ (by omega : rAllInps ≠ rB),
                    envSet_ne _ (by omega : rAllInps ≠ rT1), envSet_ne _ (by omega : rAllInps ≠ rIdx),
                    envSet_ne _ (by omega : rAllInps ≠ rT0), envSet_ne _ (by omega : rAllInps ≠ rA), hIAI],
              by
                  dsimp only [v6, v5, v4, v3, v2, v1, u6, u5, u4, u3, u2, u1]
                  simp [envSet_ne _ (by omega : rAllOuts ≠ rJ), envSet_ne _ (by omega : rAllOuts ≠ rNext),
                    envSet_ne _ (by omega : rAllOuts ≠ rNode), envSet_ne _ (by omega : rAllOuts ≠ rB),
                    envSet_ne _ (by omega : rAllOuts ≠ rT1), envSet_ne _ (by omega : rAllOuts ≠ rIdx),
                    envSet_ne _ (by omega : rAllOuts ≠ rT0), envSet_ne _ (by omega : rAllOuts ≠ rA), hIAO],
              by
                  dsimp only [v6, v5, v4, v3, v2, v1, u6, u5, u4, u3, u2, u1]
                  simp [envSet_ne _ (by omega : rT ≠ rJ), envSet_ne _ (by omega : rT ≠ rNext),
                    envSet_ne _ (by omega : rT ≠ rNode), envSet_ne _ (by omega : rT ≠ rB),
                    envSet_ne _ (by omega : rT ≠ rT1), envSet_ne _ (by omega : rT ≠ rIdx),
                    envSet_ne _ (by omega : rT ≠ rT0), envSet_ne _ (by omega : rT ≠ rA), hIT],
              by
                  dsimp only [v6, v5, v4, v3, v2, v1, u6, u5, u4, u3, u2, u1]
                  simp [envSet_ne _ (by omega : rCount ≠ rJ), envSet_ne _ (by omega : rCount ≠ rNext),
                    envSet_ne _ (by omega : rCount ≠ rNode), envSet_ne _ (by omega : rCount ≠ rB),
                    envSet_ne _ (by omega : rCount ≠ rT1), envSet_ne _ (by omega : rCount ≠ rIdx),
                    envSet_ne _ (by omega : rCount ≠ rT0), envSet_ne _ (by omega : rCount ≠ rA), hICnt],
              by
                  dsimp only [v6, v5, v4, v3, v2, v1, u6, u5, u4, u3, u2, u1]
                  simp [envSet_ne _ (by omega : rTrees ≠ rJ), envSet_ne _ (by omega : rTrees ≠ rNext),
                    envSet_ne _ (by omega : rTrees ≠ rNode), envSet_ne _ (by omega : rTrees ≠ rB),
                    envSet_ne _ (by omega : rTrees ≠ rT1), envSet_ne _ (by omega : rTrees ≠ rIdx),
                    envSet_ne _ (by omega : rTrees ≠ rT0), envSet_ne _ (by omega : rTrees ≠ rA), hITr],
              by
                  dsimp only [v6, v5, v4, v3, v2, v1, u6, u5, u4, u3, u2, u1]
                  simp [envSet_ne _ (by omega : rLevInps ≠ rJ), envSet_ne _ (by omega : rLevInps ≠ rNext),
                    envSet_ne _ (by omega : rLevInps ≠ rNode), envSet_ne _ (by omega : rLevInps ≠ rB),
                    envSet_ne _ (by omega : rLevInps ≠ rT1), envSet_ne _ (by omega : rLevInps ≠ rIdx),
                    envSet_ne _ (by omega : rLevInps ≠ rT0), envSet_ne _ (by omega : rLevInps ≠ rA), hILI],
              by
                  dsimp only [v6, v5, v4, v3, v2, v1, u6, u5, u4, u3, u2, u1]
                  simp [envSet_ne _ (by omega : rLevOuts ≠ rJ), envSet_ne _ (by omega : rLevOuts ≠ rNext),
                    envSet_ne _ (by omega : rLevOuts ≠ rNode), envSet_ne _ (by omega : rLevOuts ≠ rB),
                    envSet_ne _ (by omega : rLevOuts ≠ rT1), envSet_ne _ (by omega : rLevOuts ≠ rIdx),
                    envSet_ne _ (by omega : rLevOuts ≠ rT0), envSet_ne _ (by omega : rLevOuts ≠ rA), hILO],
              j + 1, by omega, by simp,
              by dsimp only [v6]; rw [envSet_ne _ (by omega : rNext ≠ rJ), envSet_self,
                  List.range_succ, List.map_append]; rfl⟩, ?_⟩
            simp only [VIn, envSet_self, hIJ, natOfVal_valOfNat]; omega)
          (by
            rintro _ e₁ rfl rfl _
            rw [hBlk1.1]
            have h1 := hBlk1.2; have h2 := hBlk2.2
            nlinarith only [h1, h2, hN1])
        exact hSeq e rfl
      have hInLoop := detSpec_while_uniform (eLt (.var rJ) (.var rCount)) _ InvIn VIn
        (fun _ => 500 * (k + 2) * 2 ^ k)
        (500 * (k + 2) * 2 ^ k + 5 * (k + 1) + 17)
        (5 * (k + 1) + 17) hInBody
        (by
          rintro e ⟨_, _, _, hICnt, _, _, _, j, hj, hIJ, _⟩ _
          have hg := evalExpr_eLt_nat_cost_le e rJ rCount hIJ hICnt hj
          have h2s : (2 ^ t).size ≤ k + 1 :=
            le_trans (nat_size_mono' (Nat.pow_le_pow_right (by decide) ht_le)) hN_sz
          omega)
        (by
          rintro e ⟨_, _, _, hICnt, _, _, _, j, hj, hIJ, _⟩ _
          have hg := evalExpr_eLt_nat_cost_le e rJ rCount hIJ hICnt hj
          have h2s : (2 ^ t).size ≤ k + 1 :=
            le_trans (nat_size_mono' (Nat.pow_le_pow_right (by decide) ht_le)) hN_sz
          omega)
      have hMid := detSpec_seq hInLoop
        (detSpec_assign rTrees (.var rNext)
          (fun e => InvIn e ∧ (evalExpr e (eLt (.var rJ) (.var rCount))).1.toBool = false))
        (Post := fun _ e' => InvOut e' ∧ VOut e' < VOut env)
        (B := fun e => 1 + (VIn e * (500 * (k + 2) * 2 ^ k + 5 * (k + 1) + 17) + (5 * (k + 1) + 17)) +
          10 * (k + 1) * 2 ^ k)
        (fun _ _ _ hp _ => hp)
        (by
          rintro e e₁ e₂ _ ⟨⟨hIAI, hIAO, hIT, hICnt, _, _, _, j, hj, hIJ, hINxt⟩, hcond'⟩ rfl _ _
          have hnlt : ¬ j < 2 ^ t := by
            rw [(evalExpr_eLt_nat e₁ rJ rCount hIJ hICnt).1] at hcond'
            exact of_decide_eq_false hcond'
          have hjeq : j = 2 ^ t := by omega
          subst hjeq
          rw [evalExpr_var, hINxt, ← hTrRange]
          dsimp only
          refine ⟨⟨by rw [envSet_ne _ (by omega : rAllInps ≠ rTrees), hIAI],
            by rw [envSet_ne _ (by omega : rAllOuts ≠ rTrees), hIAO],
            t, ht_le, by rw [envSet_ne _ (by omega : rT ≠ rTrees), hIT],
            by rw [envSet_ne _ (by omega : rCount ≠ rTrees), hICnt],
            by rw [envSet_self]⟩, ?_⟩
          have hT' : envSet e₁ rTrees (.arr (treesAt t)) rT = valOfNat t := by
            rw [envSet_ne _ (by omega : rT ≠ rTrees), hIT]
          change (match natOfVal (envSet e₁ rTrees (.arr (treesAt t)) rT) with | some t => t | none => 0) <
            (match natOfVal (env rT) with | some t => t | none => 0)
          rw [hT', hT, natOfVal_valOfNat, natOfVal_valOfNat]
          exact Nat.lt_succ_self t)
        (by
          rintro e e₁ _ ⟨⟨_, _, _, hICnt, _, _, _, j, hj, hIJ, hINxt⟩, hcond'⟩ _
          have hnlt : ¬ j < 2 ^ t := by
            rw [(evalExpr_eLt_nat e₁ rJ rCount hIJ hICnt).1] at hcond'
            exact of_decide_eq_false hcond'
          have hjeq : j = 2 ^ t := by omega
          subst hjeq
          rw [evalExpr_var, hINxt, ← hTrRange]
          dsimp only
          have hblT : (Val.arr (treesAt t)).bitLen ≤ 10 * (k + 1) * 2 ^ k := hTrCur.2
          omega)
      have hFull := detSpec_seq (detSpec_seqAssigns setupBlk (fun e => env = e)) hMid
        (Post := fun _ e' => InvOut e' ∧ VOut e' < VOut env)
        (B := fun _ => 600 * (2 ^ k) ^ 2 * (k + 2))
        (by
          rintro _ e₁ rfl rfl _
          have hs1 := evalExpr_sub_one env rT hT (by omega)
          rw [Nat.add_sub_cancel] at hs1
          set u1 := envSet env rT (valOfNat t)
          have hs2 := evalExpr_div_two u1 rCount
            (by dsimp only [u1]; rw [envSet_ne _ (by omega : rCount ≠ rT), hCnt])
          have hdiv : 2 ^ (t + 1) / 2 = 2 ^ t := by
            rw [pow_succ]; exact Nat.mul_div_cancel _ (by decide)
          rw [hdiv] at hs2
          set u2 := envSet u1 rCount (valOfNat (2 ^ t))
          have hs3 := evalExpr_get u2 rAllInps rT
            (by dsimp only [u2, u1]; rw [envSet_ne _ (by omega : rAllInps ≠ rCount),
                envSet_ne _ (by omega : rAllInps ≠ rT), hAI_E])
            (by dsimp only [u2, u1]; rw [envSet_ne _ (by omega : rT ≠ rCount), envSet_self])
          rw [hgetI] at hs3
          set u3 := envSet u2 rLevInps (.arr inpsL)
          have hs4 := evalExpr_get u3 rAllOuts rT
            (by dsimp only [u3, u2, u1]; rw [envSet_ne _ (by omega : rAllOuts ≠ rLevInps),
                envSet_ne _ (by omega : rAllOuts ≠ rCount),
                envSet_ne _ (by omega : rAllOuts ≠ rT), hAO_E])
            (by dsimp only [u3, u2, u1]; rw [envSet_ne _ (by omega : rT ≠ rLevInps),
                envSet_ne _ (by omega : rT ≠ rCount), envSet_self])
          rw [hgetO] at hs4
          set u4 := envSet u3 rLevOuts (.arr outsL)
          have hs5 := evalExpr_emptyArr u4
          set u5 := envSet u4 rNext (.arr [])
          have hs6 := evalExpr_const_zero u5
          simp only [setupBlk]
          rw [evalAssigns_cons_eq hs1, evalAssigns_cons_eq hs2, evalAssigns_cons_eq hs3,
            evalAssigns_cons_eq hs4, evalAssigns_cons_eq hs5, evalAssigns_singleton_eq hs6]
          dsimp only
          exact ⟨by
              dsimp only [u5, u4, u3, u2, u1]
              simp [envSet_ne _ (by omega : rAllInps ≠ rJ), envSet_ne _ (by omega : rAllInps ≠ rNext),
                envSet_ne _ (by omega : rAllInps ≠ rLevOuts), envSet_ne _ (by omega : rAllInps ≠ rLevInps),
                envSet_ne _ (by omega : rAllInps ≠ rCount), envSet_ne _ (by omega : rAllInps ≠ rT), hAI_E],
            by
              dsimp only [u5, u4, u3, u2, u1]
              simp [envSet_ne _ (by omega : rAllOuts ≠ rJ), envSet_ne _ (by omega : rAllOuts ≠ rNext),
                envSet_ne _ (by omega : rAllOuts ≠ rLevOuts), envSet_ne _ (by omega : rAllOuts ≠ rLevInps),
                envSet_ne _ (by omega : rAllOuts ≠ rCount), envSet_ne _ (by omega : rAllOuts ≠ rT), hAO_E],
            by
              dsimp only [u5, u4, u3, u2, u1]
              simp [envSet_ne _ (by omega : rT ≠ rJ), envSet_ne _ (by omega : rT ≠ rNext),
                envSet_ne _ (by omega : rT ≠ rLevOuts), envSet_ne _ (by omega : rT ≠ rLevInps),
                envSet_ne _ (by omega : rT ≠ rCount)],
            by
              dsimp only [u5, u4, u3, u2]
              simp [envSet_ne _ (by omega : rCount ≠ rJ), envSet_ne _ (by omega : rCount ≠ rNext),
                envSet_ne _ (by omega : rCount ≠ rLevOuts), envSet_ne _ (by omega : rCount ≠ rLevInps)],
            by
              dsimp only [u5, u4, u3, u2, u1]
              simp [envSet_ne _ (by omega : rTrees ≠ rJ), envSet_ne _ (by omega : rTrees ≠ rNext),
                envSet_ne _ (by omega : rTrees ≠ rLevOuts), envSet_ne _ (by omega : rTrees ≠ rLevInps),
                envSet_ne _ (by omega : rTrees ≠ rCount), envSet_ne _ (by omega : rTrees ≠ rT), hTr],
            by
              dsimp only [u5, u4, u3]
              simp [envSet_ne _ (by omega : rLevInps ≠ rJ), envSet_ne _ (by omega : rLevInps ≠ rNext),
                envSet_ne _ (by omega : rLevInps ≠ rLevOuts)],
            by
              dsimp only [u5, u4]
              simp [envSet_ne _ (by omega : rLevOuts ≠ rJ), envSet_ne _ (by omega : rLevOuts ≠ rNext)],
            0, Nat.zero_le _, by simp,
            by dsimp only [u5]; simp [envSet_ne _ (by omega : rNext ≠ rJ)]⟩)
        (fun _ _ _ _ _ hp _ _ => hp)
        (by
          rintro _ e₁ rfl rfl _
          have hs1 := evalExpr_sub_one env rT hT (by omega)
          rw [Nat.add_sub_cancel] at hs1
          set u1 := envSet env rT (valOfNat t)
          have hs2 := evalExpr_div_two u1 rCount
            (by dsimp only [u1]; rw [envSet_ne _ (by omega : rCount ≠ rT), hCnt])
          have hdiv : 2 ^ (t + 1) / 2 = 2 ^ t := by
            rw [pow_succ]; exact Nat.mul_div_cancel _ (by decide)
          rw [hdiv] at hs2
          set u2 := envSet u1 rCount (valOfNat (2 ^ t))
          have hs3 := evalExpr_get u2 rAllInps rT
            (by dsimp only [u2, u1]; rw [envSet_ne _ (by omega : rAllInps ≠ rCount),
                envSet_ne _ (by omega : rAllInps ≠ rT), hAI_E])
            (by dsimp only [u2, u1]; rw [envSet_ne _ (by omega : rT ≠ rCount), envSet_self])
          set u3 := envSet u2 rLevInps (allInps.getD t (.int 0))
          have hs4 := evalExpr_get u3 rAllOuts rT
            (by dsimp only [u3, u2, u1]; rw [envSet_ne _ (by omega : rAllOuts ≠ rLevInps),
                envSet_ne _ (by omega : rAllOuts ≠ rCount),
                envSet_ne _ (by omega : rAllOuts ≠ rT), hAO_E])
            (by dsimp only [u3, u2, u1]; rw [envSet_ne _ (by omega : rT ≠ rLevInps),
                envSet_ne _ (by omega : rT ≠ rCount), envSet_self])
          set u4 := envSet u3 rLevOuts (allOuts.getD t (.int 0))
          have hs5 := evalExpr_emptyArr u4
          set u5 := envSet u4 rNext (.arr [])
          have hs6 := evalExpr_const_zero u5
          simp only [setupBlk]
          rw [evalAssigns_cons_eq hs1, evalAssigns_cons_eq hs2, evalAssigns_cons_eq hs3,
            evalAssigns_cons_eq hs4, evalAssigns_cons_eq hs5, evalAssigns_singleton_eq hs6]
          dsimp only
          have hV0 : VIn (envSet u5 rJ (valOfNat 0)) = 2 ^ t := by
            simp [VIn, natOfVal_valOfNat]
          rw [hV0]
          have h2t_le : 2 ^ t ≤ 2 ^ k := Nat.pow_le_pow_right (by decide) ht_le
          have h2t1_sz : (2 ^ (t + 1)).size ≤ k + 1 :=
            le_trans (nat_size_mono' (Nat.pow_le_pow_right (by decide) ht1)) hN_sz
          have ht1_sz : (t + 1).size ≤ k := le_trans (nat_size_le_self' (t + 1)) ht1
          have ht_sz : t.size ≤ k := le_trans (nat_size_le_self' t) ht_le
          have hN2 : 2 ^ k ≤ (2 ^ k) ^ 2 := by
            have : (2 ^ k) ^ 2 = 2 ^ k * 2 ^ k := by ring
            rw [this]; exact Nat.le_mul_of_pos_right _ hN1
          have hInMul : 2 ^ t * (500 * (k + 2) * 2 ^ k + 5 * (k + 1) + 17) ≤
              520 * (2 ^ k) ^ 2 * (k + 2) := by
            have h1 : 500 * (k + 2) * 2 ^ k + 5 * (k + 1) + 17 ≤ 520 * (k + 2) * 2 ^ k := by
              nlinarith only [hN1]
            calc 2 ^ t * (500 * (k + 2) * 2 ^ k + 5 * (k + 1) + 17)
                ≤ 2 ^ k * (520 * (k + 2) * 2 ^ k) := Nat.mul_le_mul h2t_le h1
              _ = 520 * (2 ^ k) ^ 2 * (k + 2) := by ring
          simp only [bitLen_valOfNat]
          nlinarith only [hInMul, hAllI_bl, hAllO_bl, hN1, hN2, h2t1_sz, ht1_sz, ht_sz])
      exact hFull env rfl

private lemma progBenesAssemble_arith (k N sN sk : ℕ)
    (hN1 : 1 ≤ N) (hN_sz : sN ≤ k + 1) (hk_sz : sk ≤ k) :
    1 + ((sk + 2) + k + 7) +
      (1 + (N * (2 * (N * 2) + 7 * sN + 37) + (5 * sN + 25)) +
        (1 + (sk + 2) +
          (1 + (k * (600 * N ^ 2 * (k + 2) + 2 * k + 12) + (2 * k + 12)) +
            (2 * (10 * (k + 1) * N) + 4)))) ≤
      750 * N ^ 2 * (k + 2) ^ 2 := by
  have hN2 : 1 ≤ N ^ 2 := Nat.one_le_pow 2 N hN1
  have hN12 : N ≤ N ^ 2 := by rw [sq]; exact Nat.le_mul_of_pos_right N hN1
  have hk12 : k + 2 ≤ (k + 2) ^ 2 := by rw [sq]; exact Nat.le_mul_of_pos_right _ (by omega)
  have h4le : 4 ≤ (k + 2) ^ 2 := by
    have : 2 * 2 ≤ (k + 2) * (k + 2) := Nat.mul_le_mul (by omega) (by omega)
    rw [sq]; exact this
  have hRepBd : N * (2 * (N * 2) + 7 * sN + 37) ≤ 50 * (N ^ 2 * (k + 2) ^ 2) := by
    have h1 : 2 * (N * 2) + 7 * sN + 37 ≤ 50 * (N * (k + 2)) := by
      have ha : N ≤ N * (k + 2) := Nat.le_mul_of_pos_right N (by omega)
      have hb : k + 2 ≤ N * (k + 2) := Nat.le_mul_of_pos_left _ hN1
      have hc : 2 ≤ N * (k + 2) := le_trans (by omega) hb
      omega
    have h2 : N * (2 * (N * 2) + 7 * sN + 37) ≤ N * (50 * (N * (k + 2))) :=
      Nat.mul_le_mul_left N h1
    have h3 : N * (50 * (N * (k + 2))) = 50 * (N ^ 2 * (k + 2)) := by ring
    have h4 : 50 * (N ^ 2 * (k + 2)) ≤ 50 * (N ^ 2 * (k + 2) ^ 2) :=
      Nat.mul_le_mul_left 50 (Nat.mul_le_mul_left (N ^ 2) hk12)
    omega
  have hLoopBd : k * (600 * N ^ 2 * (k + 2) + 2 * k + 12) ≤ 610 * (N ^ 2 * (k + 2) ^ 2) := by
    have h1 : 600 * N ^ 2 * (k + 2) + 2 * k + 12 ≤ 610 * (N ^ 2 * (k + 2)) := by
      have ha : k + 2 ≤ N ^ 2 * (k + 2) := Nat.le_mul_of_pos_left _ hN2
      have hr : 600 * N ^ 2 * (k + 2) = 600 * (N ^ 2 * (k + 2)) := by ring
      omega
    have h2 : k * (600 * N ^ 2 * (k + 2) + 2 * k + 12) ≤ (k + 2) * (610 * (N ^ 2 * (k + 2))) :=
      Nat.mul_le_mul (by omega) h1
    have h3 : (k + 2) * (610 * (N ^ 2 * (k + 2))) = 610 * (N ^ 2 * (k + 2) ^ 2) := by ring
    omega
  have hM1 : (k + 1) * N ≤ N ^ 2 * (k + 2) ^ 2 := by
    have hr : (k + 1) * N = N * (k + 1) := by ring
    rw [hr]; exact Nat.mul_le_mul hN12 (by omega)
  have hM2 : k + 2 ≤ N ^ 2 * (k + 2) ^ 2 := le_trans hk12 (Nat.le_mul_of_pos_left _ hN2)
  have hM3 : 4 ≤ N ^ 2 * (k + 2) ^ 2 := le_trans h4le (Nat.le_mul_of_pos_left _ hN2)
  have hM4 : 2 * (10 * (k + 1) * N) = 20 * ((k + 1) * N) := by ring
  have hGoal : 750 * N ^ 2 * (k + 2) ^ 2 = 750 * (N ^ 2 * (k + 2) ^ 2) := by ring
  rw [hM4, hGoal]
  omega

theorem progBenesAssemble_spec (rK rAllInps rAllOuts rOut base : ℕ)
    (hK : rK < base) (hAI : rAllInps < base) (hAO : rAllOuts < base) (hOut : rOut < base)
    {k : ℕ} (π : Equiv.Perm (Fin (2 ^ k))) :
    DetSpec (progBenesAssemble rK rAllInps rAllOuts rOut base)
      (fun env => env rK = valOfNat k ∧
        env rAllInps = .arr (bfsRun k [π]).2.1 ∧
        env rAllOuts = .arr (bfsRun k [π]).2.2)
      (fun _ env' => env' rOut = valOfSwI k (benesSw k π))
      (fun _ => 750 * (2 ^ k) ^ 2 * (k + 2) ^ 2) := by
  set rCount := base
  set rTrees := base + 1
  set rT := base + 2
  let allInps := (bfsRun k [π]).2.1
  let allOuts := (bfsRun k [π]).2.2
  have hN1 : 1 ≤ 2 ^ k := Nat.one_le_two_pow
  have hN_sz : (2 ^ k).size ≤ k + 1 := nat_size_two_pow_le k
  have hk_sz : k.size ≤ k := nat_size_le_self' k
  have hLenI : allInps.length = k := (bfsRun_lengths k [π]).2.1
  have hLenO : allOuts.length = k := (bfsRun_lengths k [π]).2.2
  let treesAt : ℕ → List Val := fun t =>
    assembleAll (allInps.drop t) (allOuts.drop t) (List.replicate (2 ^ k) (.arr []))
  let InvOut : (ℕ → Val) → Prop := fun env =>
    env rAllInps = .arr allInps ∧ env rAllOuts = .arr allOuts ∧
    ∃ t ≤ k, env (base + 2) = valOfNat t ∧ env base = valOfNat (2 ^ t) ∧
      env (base + 1) = .arr (treesAt t)
  let VOut : (ℕ → Val) → ℕ := fun env =>
    match natOfVal (env (base + 2)) with
    | some t => t
    | none => 0
  have hOutBody := progBenesAssembleBody_spec rAllInps rAllOuts base hAI hAO π
  have hOutLoop := detSpec_while_uniform (.le (.const 1) (.var (base + 2))) _ InvOut VOut
    (fun _ => 600 * (2 ^ k) ^ 2 * (k + 2))
    (600 * (2 ^ k) ^ 2 * (k + 2) + 2 * k + 12)
    (2 * k + 12)
    hOutBody
    (by
      rintro env ⟨_, _, t, ht, hT, _, _⟩ _
      rw [(evalExpr_one_le_nat env rT hT).2]
      have hts : t.size ≤ k := le_trans (nat_size_le_self' t) ht
      simp only [bitLen_valOfNat]; omega)
    (by
      rintro env ⟨_, _, t, ht, hT, _, _⟩ _
      rw [(evalExpr_one_le_nat env rT hT).2]
      have hts : t.size ≤ k := le_trans (nat_size_le_self' t) ht
      simp only [bitLen_valOfNat]; omega)
  -- Final get 0
  have hS4 := detSpec_seq hOutLoop
    (detSpec_assign rOut (.get (.var rTrees) (.const 0))
      (fun env => InvOut env ∧ (evalExpr env (.le (.const 1) (.var rT))).1.toBool = false))
    (Post := fun _ env' => env' rOut = valOfSwI k (benesSw k π))
    (B := fun env => 1 + (VOut env * (600 * (2 ^ k) ^ 2 * (k + 2) + 2 * k + 12) + (2 * k + 12)) +
      (2 * (10 * (k + 1) * 2 ^ k) + 4))
    (fun _ _ _ hp _ => hp)
    (by
      rintro env env₁ env₂ _ ⟨⟨_, _, t, _, hT, _, hTr⟩, hcond⟩ rfl _ _
      have ht0 : t = 0 := by
        rw [(evalExpr_one_le_nat env₁ rT hT).1] at hcond
        have := of_decide_eq_false hcond; omega
      subst ht0
      have hroot : treesAt 0 = [valOfSwI k (benesSw k π)] := by
        simpa only [treesAt, allInps, allOuts, List.drop_zero] using assembleAll_bfsRun_root k π
      rw [hroot] at hTr
      rw [evalExpr_get_zero env₁ rTrees hTr]
      simp only [envSet_self, List.getD, List.getElem?_cons_zero, Option.getD_some])
    (by
      rintro env env₁ _ ⟨⟨_, _, t, _, hT, _, hTr⟩, hcond⟩ _
      have ht0 : t = 0 := by
        rw [(evalExpr_one_le_nat env₁ rT hT).1] at hcond
        have := of_decide_eq_false hcond; omega
      subst ht0
      rw [evalExpr_get_zero env₁ rTrees hTr]
      dsimp only
      have hbl : (Val.arr (treesAt 0)).bitLen ≤ 10 * (k + 1) * 2 ^ k :=
        (assembleAll_bfsRun_drop k π (Nat.zero_le k)).2
      omega)
  -- Assign rT := rK
  have hS3 := detSpec_seq
    (detSpec_assign rT (.var rK)
      (fun env => env rK = valOfNat k ∧ env rAllInps = .arr allInps ∧
        env rAllOuts = .arr allOuts ∧ env rCount = valOfNat (2 ^ k) ∧
        env rTrees = .arr (List.replicate (2 ^ k) (.arr []))))
    hS4
    (Post := fun _ env' => env' rOut = valOfSwI k (benesSw k π))
    (B := fun _ => 1 + (k.size + 2) +
      (1 + (k * (600 * (2 ^ k) ^ 2 * (k + 2) + 2 * k + 12) + (2 * k + 12)) +
        (2 * (10 * (k + 1) * 2 ^ k) + 4)))
    (by
      rintro env env₁ ⟨h1, h2, h3, h4, h5⟩ rfl _
      rw [evalExpr_var, h1]; dsimp only
      have htrK : treesAt k = List.replicate (2 ^ k) (.arr []) := by
        simp only [treesAt, List.drop_eq_nil_of_le (le_of_eq hLenI),
          List.drop_eq_nil_of_le (le_of_eq hLenO), assembleAll]
      exact ⟨by rw [envSet_ne _ (by omega : rAllInps ≠ rT), h2],
        by rw [envSet_ne _ (by omega : rAllOuts ≠ rT), h3],
        k, le_rfl, by rw [envSet_self],
        by rw [envSet_ne _ (by omega : rCount ≠ rT), h4],
        by rw [envSet_ne _ (by omega : rTrees ≠ rT), h5, htrK]⟩)
    (fun _ _ _ _ _ hp _ _ => hp)
    (by
      rintro env env₁ ⟨h1, _, _, _, _⟩ rfl _
      rw [evalExpr_var, h1]; dsimp only
      simp only [VOut, ← show rT = base + 2 from rfl, envSet_self, natOfVal_valOfNat,
        bitLen_valOfNat]
      omega)
  -- Replicate 2^k empty arrays
  have hRep := detSpec_weaken
    (progReplicateConst_spec rCount rTrees rT .emptyArr (.arr []) 1 (by omega) (by omega) (by omega)
      (fun _ => evalExpr_emptyArr _) (2 ^ k))
    (Pre' := fun env => env rK = valOfNat k ∧ env rAllInps = .arr allInps ∧
      env rAllOuts = .arr allOuts ∧ env rCount = valOfNat (2 ^ k))
    (fun _ h => h.2.2.2) (fun _ _ _ hp _ => hp) (fun _ _ => le_rfl)
  have hS2 := detSpec_seq hRep hS3
    (Post := fun _ env' => env' rOut = valOfSwI k (benesSw k π))
    (B := fun _ =>
      1 + (2 ^ k * (2 * (2 ^ k * 2) + 7 * (2 ^ k).size + 37) + (5 * (2 ^ k).size + 25)) +
      (1 + (k.size + 2) +
        (1 + (k * (600 * (2 ^ k) ^ 2 * (k + 2) + 2 * k + 12) + (2 * k + 12)) +
          (2 * (10 * (k + 1) * 2 ^ k) + 4))))
    (by
      rintro env env₁ ⟨h1, h2, h3, h4⟩ ⟨hTr₁, _⟩ hfr
      have hnot : ∀ r, r ≠ rTrees → r ≠ rT →
          r ∉ (progReplicateConst rCount rTrees rT .emptyArr).mods := fun r hr1 hr2 hm => by
        have := progReplicateConst_mods rCount rTrees rT .emptyArr hm
        simp only [Finset.mem_insert, Finset.mem_singleton, hr1, hr2, or_self] at this
      exact ⟨by rw [hfr rK (hnot rK (by omega) (by omega)), h1],
        by rw [hfr rAllInps (hnot rAllInps (by omega) (by omega)), h2],
        by rw [hfr rAllOuts (hnot rAllOuts (by omega) (by omega)), h3],
        by rw [hfr rCount (hnot rCount (by omega) (by omega)), h4], hTr₁⟩)
    (fun _ _ _ _ _ hp _ _ => hp)
    (by
      intro _ _ _ _ _
      simp only [Val.bitLen_arr, List.map_nil, List.sum_nil, Nat.add_zero]
      have : 2 ^ k * (2 * (2 ^ k * (1 + 1)) + 7 * (2 ^ k).size + 1 + 1 + 35) =
          2 ^ k * (2 * (2 ^ k * 2) + 7 * (2 ^ k).size + 37) := by
        congr 1
      omega)
  -- Initial shiftL
  refine detSpec_seq (detSpec_assign rCount (.shiftL (.const 1) (.var rK)) _) hS2 ?_
    (fun _ _ _ _ _ hp _ _ => hp) ?_
  · rintro env env₁ ⟨h1, h2, h3⟩ rfl _
    rw [evalExpr_shiftL_one env rK h1]; dsimp only
    exact ⟨by rw [envSet_ne _ (by omega : rK ≠ rCount), h1],
      by rw [envSet_ne _ (by omega : rAllInps ≠ rCount), h2],
      by rw [envSet_ne _ (by omega : rAllOuts ≠ rCount), h3],
      by rw [envSet_self]⟩
  · rintro env env₁ ⟨h1, _, _⟩ _ _
    rw [evalExpr_shiftL_one env rK h1]; dsimp only
    simp only [bitLen_valOfNat]
    have hAr := progBenesAssemble_arith k (2 ^ k) (2 ^ k).size k.size hN1 hN_sz hk_sz
    omega

/-- **Complete certified `BitWhile` Beneš switch-setting compiler (`progSetBenes`)**:
given `k` in `rK` and permutation `π : Equiv.Perm (Fin (2 ^ k))` encoded via `valOfFinNat` in
`rSigma`, computes `valOfSwI k (benesSw k π)` into `rOut` using non-recursive BFS cycle-alternating
decomposition followed by bottom-up tree assembly.
Modifies only `{rOut} ∪ [base, base + 26)`. -/
def progSetBenes (rK rSigma rOut base : ℕ) : DetProg :=
  .seq (progBenesBFS rK rSigma base (base + 1) (base + 2))
    (progBenesAssemble rK base (base + 1) rOut (base + 2))

lemma progSetBenes_mods (rK rSigma rOut base : ℕ) :
    (progSetBenes rK rSigma rOut base).mods ⊆
      insert rOut (Finset.Ico base (base + 26)) := by
  intro r hr
  simp only [progSetBenes, Stmt.mods, Finset.mem_union] at hr
  rcases hr with h1 | h2
  · have := progBenesBFS_mods rK rSigma base (base + 1) (base + 2) h1
    simp only [Finset.mem_insert, Finset.mem_Ico] at this ⊢
    omega
  · have := progBenesAssemble_mods rK base (base + 1) rOut (base + 2) h2
    simp only [Finset.mem_insert, Finset.mem_Ico] at this ⊢
    omega

/-- **Main `DetSpec` theorem for `progSetBenes`**: computes `valOfSwI k (benesSw k π)` in
`O((2 ^ k) ^ 3 * (k + 2) ^ 2)` (and hence `O((2 ^ k) ^ 4 * (k + 2) ^ 3)`) bit operations. -/
theorem progSetBenes_spec (rK rSigma rOut base : ℕ)
    (hK : rK < base) (hSig : rSigma < base) (hOut : rOut < base)
    {k : ℕ} (π : Equiv.Perm (Fin (2 ^ k))) :
    DetSpec (progSetBenes rK rSigma rOut base)
      (fun env => env rK = valOfNat k ∧ env rSigma = valOfFinNat (fun x => π x))
      (fun _ env' => env' rOut = valOfSwI k (benesSw k π))
      (fun _ => 18000 * (2 ^ k) ^ 3 * (k + 2) ^ 2) := by
  have hBFS := progBenesBFS_spec rK rSigma base (base + 1) (base + 2)
    (by omega) (by omega) (by omega) (by omega)
    (by omega) (by omega) (by omega) (by omega) (by omega) π
  have hAsm := progBenesAssemble_spec rK base (base + 1) rOut (base + 2)
    (by omega) (by omega) (by omega) (by omega) π
  refine detSpec_seq hBFS hAsm ?_ (fun _ _ _ _ _ hp _ _ => hp) ?_
  · rintro env env₁ ⟨h1, _⟩ ⟨hI, hO⟩ hfr
    have hnot : rK ∉ (progBenesBFS rK rSigma base (base + 1) (base + 2)).mods := fun hm => by
      have := progBenesBFS_mods rK rSigma base (base + 1) (base + 2) hm
      simp only [Finset.mem_insert, Finset.mem_Ico] at this
      rcases this with h | h | ⟨_, _⟩ <;> omega
    exact ⟨by rw [hfr rK hnot, h1], hI, hO⟩
  · intro _ _ _ _ _
    have hN1 : 1 ≤ 2 ^ k := Nat.one_le_two_pow
    have hN23 : (2 ^ k) ^ 2 ≤ (2 ^ k) ^ 3 := by
      have : (2 ^ k) ^ 3 = (2 ^ k) ^ 2 * 2 ^ k := by ring
      rw [this]; exact Nat.le_mul_of_pos_right _ hN1
    have h3 : 1 ≤ (2 ^ k) ^ 3 := Nat.one_le_pow 3 _ hN1
    have hk : 1 ≤ (k + 2) ^ 2 := by rw [sq]; exact Nat.mul_pos (by omega) (by omega)
    have h1 : 1 ≤ (2 ^ k) ^ 3 * (k + 2) ^ 2 := Nat.mul_pos h3 hk
    have h750 : 750 * (2 ^ k) ^ 2 * (k + 2) ^ 2 ≤ 750 * ((2 ^ k) ^ 3 * (k + 2) ^ 2) := by
      have hr : 750 * (2 ^ k) ^ 2 * (k + 2) ^ 2 = 750 * ((2 ^ k) ^ 2 * (k + 2) ^ 2) := by ring
      rw [hr]; exact Nat.mul_le_mul_left 750 (Nat.mul_le_mul_right _ hN23)
    have h17 : 17000 * (2 ^ k) ^ 3 * (k + 2) ^ 2 = 17000 * ((2 ^ k) ^ 3 * (k + 2) ^ 2) := by ring
    have h18 : 18000 * (2 ^ k) ^ 3 * (k + 2) ^ 2 = 18000 * ((2 ^ k) ^ 3 * (k + 2) ^ 2) := by ring
    omega

/-- Combined correctness corollary linking `progSetBenes` directly to `Bank.runSw` via
`Bank.posIdx k`, with the exact `O((2 ^ k) ^ 4 * (k + 2) ^ 3)` bound. -/
theorem progSetBenes_spec_routed (rK rSigma rOut base : ℕ)
    (hK : rK < base) (hSig : rSigma < base) (hOut : rOut < base)
    {k : ℕ} (π : Equiv.Perm (Fin (2 ^ k))) :
    DetSpec (progSetBenes rK rSigma rOut base)
      (fun env => env rK = valOfNat k ∧ env rSigma = valOfFinNat (fun x => π x))
      (fun _ env' =>
        env' rOut = valOfSwI k (benesSw k π) ∧
        ∀ u : (Fin k → Bool) → Bool,
          Bank.runSw (benesSw k π) (Bank.net k) u = u ∘ (permToBits k π).symm)
      (fun _ => 18000 * (2 ^ k) ^ 4 * (k + 2) ^ 3) := by
  refine detSpec_weaken (progSetBenes_spec rK rSigma rOut base hK hSig hOut π)
    (fun _ h => h)
    (fun _ _ _ hOutEq _ => ⟨hOutEq, runSw_benesSw k π⟩)
    (fun _ _ => ?_)
  have hN1 : 1 ≤ 2 ^ k := Nat.one_le_two_pow
  have h34 : (2 ^ k) ^ 3 ≤ (2 ^ k) ^ 4 := by
    have : (2 ^ k) ^ 4 = (2 ^ k) ^ 3 * 2 ^ k := by ring
    rw [this]; exact Nat.le_mul_of_pos_right _ hN1
  have hk23 : (k + 2) ^ 2 ≤ (k + 2) ^ 3 := by
    have : (k + 2) ^ 3 = (k + 2) ^ 2 * (k + 2) := by ring
    rw [this]; exact Nat.le_mul_of_pos_right _ (by omega)
  exact Nat.mul_le_mul (Nat.mul_le_mul_left 18000 h34) hk23

end BenesMachine

end Graded.BankDet
