import GradedSynthesis.Lower.Quad
import Mathlib.Data.Fintype.Pigeonhole

/-!
# Eliminating variables from quadratic phase sums

For an affine `α : 𝔽₂^r → Y` and a quadratic `Q : 𝔽₂^r → ℤ/4` put
`psum α Q y = ∑_u [y = α u] i^{Q u}`.

* `elim_one`, `elim_multi`: summing over the solutions of affine equations `Λ u = l₀` is, up to a
  scalar, summing over all of `𝔽₂^{r'}` after an affine substitution `u = σ u'`, `r' ≤ r`.
* `reduce_step`: if `α` is not injective, one variable can be summed out: `psum α Q` is a scalar
  multiple of `psum α' Q'` with fewer variables. Pairing `u` with `u + d`, `α (u + d) = α u`, the
  two phases differ by `i^{c} (−1)^{β u}`: for odd `c` this is absorbed in a new quadratic phase,
  for even `c` it imposes the affine equation `β u = c / 2`.
* `reduce_inj`: every `psum α Q` is a scalar multiple of one with `α` injective.
-/

open Finset

namespace Graded

namespace Lower

/-! ### Sums over `𝔽₂^{r+1}` -/

lemma sum_insertNth {M : Type*} [AddCommMonoid M] {r : ℕ} (p : Fin (r + 1))
    (f : V (r + 1) → M) :
    ∑ u, f u = ∑ x : ZMod 2, ∑ u' : V r, f (Fin.insertNth p x u') := by
  rw [← Fintype.sum_prod_type']
  exact (Fintype.sum_equiv (Fin.insertNthEquiv (fun _ => ZMod 2) p) _ _ fun q => rfl).symm

lemma sum_zmod2 {M : Type*} [AddCommMonoid M] (f : ZMod 2 → M) : ∑ x, f x = f 0 + f 1 := by
  have : (Finset.univ : Finset (ZMod 2)) = {0, 1} := by decide
  rw [this, Finset.sum_pair (by decide)]

lemma insertNth_eq_add {r : ℕ} (p : Fin (r + 1)) (x : ZMod 2) (u' : V r) :
    (Fin.insertNth p x u' : V (r + 1)) = Fin.insertNth p 0 u' + Pi.single p x := by
  funext j
  rcases Fin.eq_self_or_eq_succAbove p j with rfl | ⟨i, rfl⟩
  · simp
  · simp [Fin.succAbove_ne]

/-- Inserting an affine coordinate into an affine tuple is affine. -/
lemma isAff_insertNth {X : Type*} [AddCommGroup X] {r : ℕ} (p : Fin (r + 1)) {g : X → ZMod 2}
    {h : X → V r} (hg : IsAff g) (hh : IsAff h) :
    IsAff (fun x => (Fin.insertNth p (g x) (h x) : V (r + 1))) := by
  refine isAff_pi fun j => ?_
  rcases Fin.eq_self_or_eq_succAbove p j with rfl | ⟨i, rfl⟩
  · simpa using hg
  · simpa using hh.apply i

lemma isAff_ins0 {r : ℕ} (p : Fin (r + 1)) :
    IsAff (fun u' : V r => (Fin.insertNth p 0 u' : V (r + 1))) :=
  isAff_insertNth p (isAff_const 0) isAff_id

/-- **Pairing.** If `d p = 1`, the sum over `𝔽₂^{r+1}` is the sum over the pairs
`{ins₀ u', ins₀ u' + d}`. -/
lemma sum_pair {M : Type*} [AddCommMonoid M] {r : ℕ} (p : Fin (r + 1)) (d : V (r + 1))
    (hd : d p = 1) (f : V (r + 1) → M) :
    ∑ u, f u = ∑ u' : V r, (f (Fin.insertNth p 0 u') + f (Fin.insertNth p 0 u' + d)) := by
  rw [sum_insertNth p, sum_zmod2, Finset.sum_add_distrib]
  congr 1
  set dd : V r := fun i => d (p.succAbove i)
  have h1 : ∀ u' : V r, (Fin.insertNth p 1 (u' + dd) : V (r + 1)) = Fin.insertNth p 0 u' + d := by
    intro u'
    funext j
    rcases Fin.eq_self_or_eq_succAbove p j with rfl | ⟨i, rfl⟩
    · simp [hd]
    · simp [dd]
  exact (Fintype.sum_equiv (Equiv.addRight dd) (fun u' => f (Fin.insertNth p 0 u' + d))
    (fun u' => f (Fin.insertNth p 1 u')) fun u' => by simp [h1]).symm

/-! ### Affine equations -/

/-- **One affine equation.** Summing over the solutions of `γ u = b` is, up to a scalar, summing
over `𝔽₂^{r'}` after an affine substitution. -/
theorem elim_one {r : ℕ} (γ : V r → ZMod 2) (hγ : IsAff γ) (b : ZMod 2) :
    ∃ (r' : ℕ) (σ : V r' → V r) (c : ℂ), r' ≤ r ∧ IsAff σ ∧
      ∀ g : V r → ℂ, ∑ u, (if γ u = b then g u else 0) = c * ∑ u', g (σ u') := by
  by_cases hc : ∀ u, γ u = γ 0
  · by_cases hb : γ 0 = b
    · refine ⟨r, id, 1, le_rfl, isAff_id, fun g => ?_⟩
      rw [one_mul]
      exact Finset.sum_congr rfl fun u _ => by rw [if_pos ((hc u).trans hb)]; rfl
    · refine ⟨r, id, 0, le_rfl, isAff_id, fun g => ?_⟩
      rw [zero_mul]
      exact Finset.sum_eq_zero fun u _ => by rw [if_neg (by rw [hc u]; exact hb)]
  push Not at hc
  obtain ⟨u0, hu0⟩ := hc
  obtain ⟨L, hL⟩ := hγ.exists_hom
  have hLu0 : L u0 ≠ 0 := by
    intro h0
    apply hu0
    have := hL 0 u0
    rw [zero_add, h0, add_zero] at this
    exact this
  -- a pivot
  obtain ⟨p, hp⟩ : ∃ p, L (Pi.single p 1) = 1 := by
    by_contra hno
    push Not at hno
    apply hLu0
    rw [V_eq_sum u0, map_sum]
    exact Finset.sum_eq_zero fun j _ => by
      rcases zmod2_cases (L (Pi.single j 1)) with h | h
      · exact h
      · exact absurd h (hno j)
  obtain ⟨r', rfl⟩ : ∃ r', r = r' + 1 := ⟨r - 1, by have := p.2; omega⟩
  have hLx : ∀ x : ZMod 2, L (Pi.single p x) = x := by
    intro x
    rcases zmod2_cases x with rfl | rfl
    · simp
    · exact hp
  have hγx : ∀ (x : ZMod 2) (u' : V r'), γ (Fin.insertNth p x u') = γ (Fin.insertNth p 0 u') + x :=
    fun x u' => by rw [insertNth_eq_add, hL, hLx]
  refine ⟨r', fun u' => Fin.insertNth p (b - γ (Fin.insertNth p 0 u')) u', 1, by omega,
    isAff_insertNth p ((isAff_const b).sub (hγ.comp (isAff_ins0 p))) isAff_id, fun g => ?_⟩
  rw [one_mul, sum_insertNth p, Finset.sum_comm]
  refine Finset.sum_congr rfl fun u' _ => ?_
  have e : ∀ x : ZMod 2, (if γ (Fin.insertNth p x u') = b then g (Fin.insertNth p x u') else 0) =
      if x = b - γ (Fin.insertNth p 0 u') then g (Fin.insertNth p x u') else 0 := by
    intro x
    rw [hγx x u']
    exact if_congr ⟨fun h => by rw [← h]; ring, fun h => by rw [h]; ring⟩ rfl rfl
  rw [Finset.sum_congr rfl fun x _ => e x, Finset.sum_ite_eq']
  exact if_pos (Finset.mem_univ _)

/-- **Several affine equations.** -/
theorem elim_multi {r : ℕ} {μ : Type*} [Fintype μ] (Λ : V r → μ → ZMod 2) (hΛ : IsAff Λ)
    (l₀ : μ → ZMod 2) :
    ∃ (r' : ℕ) (σ : V r' → V r) (c : ℂ), r' ≤ r ∧ IsAff σ ∧
      ∀ g : V r → ℂ, ∑ u, (if Λ u = l₀ then g u else 0) = c * ∑ u', g (σ u') := by
  classical
  have key : ∀ s : Finset μ, ∃ (r' : ℕ) (σ : V r' → V r) (c : ℂ), r' ≤ r ∧ IsAff σ ∧
      ∀ g : V r → ℂ, ∑ u, (if ∀ k ∈ s, Λ u k = l₀ k then g u else 0) =
        c * ∑ u', g (σ u') := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      exact ⟨r, id, 1, le_rfl, isAff_id, fun g => by simp⟩
    | insert k s hks ih =>
      obtain ⟨r₁, σ₁, c₁, hr₁, hσ₁, h₁⟩ := ih
      obtain ⟨r₂, σ₂, c₂, hr₂, hσ₂, h₂⟩ :=
        elim_one (fun u₁ => Λ (σ₁ u₁) k) ((hΛ.comp hσ₁).apply k) (l₀ k)
      refine ⟨r₂, fun u₂ => σ₁ (σ₂ u₂), c₁ * c₂, hr₂.trans hr₁, hσ₁.comp hσ₂, fun g => ?_⟩
      have e : ∀ u, (if ∀ k' ∈ insert k s, Λ u k' = l₀ k' then g u else 0) =
          if ∀ k' ∈ s, Λ u k' = l₀ k' then (if Λ u k = l₀ k then g u else 0) else 0 := by
        intro u
        have hi := Finset.forall_mem_insert k s (fun k' => Λ u k' = l₀ k')
        by_cases h1 : Λ u k = l₀ k <;> by_cases h2 : ∀ k' ∈ s, Λ u k' = l₀ k'
        · rw [if_pos (hi.2 ⟨h1, h2⟩), if_pos h2, if_pos h1]
        · rw [if_neg (fun h => h2 (hi.1 h).2), if_neg h2]
        · rw [if_neg (fun h => h1 (hi.1 h).1), if_pos h2, if_neg h1]
        · rw [if_neg (fun h => h1 (hi.1 h).1), if_neg h2]
      simp_rw [e]
      rw [h₁, h₂, mul_assoc]
  obtain ⟨r', σ, c, hr, hσ, h⟩ := key Finset.univ
  refine ⟨r', σ, c, hr, hσ, fun g => ?_⟩
  rw [← h]
  refine Finset.sum_congr rfl fun u _ => ?_
  simp [funext_iff]

/-! ### Quadratic phase sums -/

/-- `psum α Q y = ∑_u [y = α u] i^{Q u}`. -/
noncomputable def psum {Y : Type*} [DecidableEq Y] {r : ℕ} (α : V r → Y) (Q : V r → ZMod 4)
    (y : Y) : ℂ :=
  ∑ u, if y = α u then ipow (Q u) else 0

lemma ipow_pair_odd (q c₀ : ZMod 4) (hc : c₀ = 1 ∨ c₀ = 3) (b : ZMod 2) :
    ipow q + ipow (q + c₀ + 2 * lift2 b) = (1 + ipow c₀) * ipow (q - c₀ * lift2 b) := by
  have key : 1 + ipow c₀ * ipow (2 * lift2 b) = (1 + ipow c₀) * ipow (-(c₀ * lift2 b)) := by
    rcases hc with rfl | rfl <;> rcases zmod2_cases b with rfl | rfl <;>
      simp (config := {decide := true}) [ipow_eq, lift2] <;> ring_nf <;>
      simp [Complex.I_sq] <;> ring
  rw [ipow_add, ipow_add, sub_eq_add_neg, ipow_add]
  linear_combination ipow q * key

lemma ipow_two : ipow 2 = -1 := by
  rw [ipow_eq, if_neg (by decide), if_neg (by decide), if_pos rfl]

lemma ipow_pair_zero (q : ZMod 4) (b : ZMod 2) :
    ipow q + ipow (q + 0 + 2 * lift2 b) = if b = 0 then 2 * ipow q else 0 := by
  rcases zmod2_cases b with rfl | rfl
  · rw [if_pos rfl, lift2_zero, mul_zero, add_zero, add_zero]; ring
  · rw [if_neg (by decide), lift2_one, mul_one, add_zero, ipow_add, ipow_two]; ring

lemma ipow_pair_two (q : ZMod 4) (b : ZMod 2) :
    ipow q + ipow (q + 2 + 2 * lift2 b) = if b = 1 then 2 * ipow q else 0 := by
  rcases zmod2_cases b with rfl | rfl
  · rw [if_neg (by decide), lift2_zero, mul_zero, add_zero, ipow_add, ipow_two]; ring
  · rw [if_pos rfl, lift2_one, mul_one, ipow_add, ipow_add, ipow_two]; ring

/-- **One variable summed out** when `α` is not injective. -/
theorem reduce_step {Y : Type*} [AddCommGroup Y] [DecidableEq Y] {r : ℕ} (α : V r → Y)
    (Q : V r → ZMod 4) (hα : IsAff α) (hQ : IsQ Q) (hn : ¬ Function.Injective α) :
    ∃ (r' : ℕ) (α' : V r' → Y) (Q' : V r' → ZMod 4) (c : ℂ), r' < r ∧ IsAff α' ∧ IsQ Q' ∧
      ∀ y, psum α Q y = c * psum α' Q' y := by
  obtain ⟨L, hL⟩ := hα.exists_hom
  obtain ⟨u₁, u₂, h12, hne⟩ : ∃ u₁ u₂, α u₁ = α u₂ ∧ u₁ ≠ u₂ := by
    unfold Function.Injective at hn
    push Not at hn
    exact hn
  set d := u₁ - u₂ with hd
  have hLd : L d = 0 := by
    have e1 := hL u₂ d
    rw [hd, add_sub_cancel, h12] at e1
    have := congrArg (· - α u₂) e1
    simp only [sub_self, add_sub_cancel_left] at this
    exact this.symm
  have hαd : ∀ u, α (u + d) = α u := fun u => by rw [hL, hLd, add_zero]
  have hd0 : d ≠ 0 := fun h => hne (sub_eq_zero.1 h)
  obtain ⟨p, hp⟩ : ∃ p, d p = 1 := by
    by_contra hno
    push Not at hno
    apply hd0
    funext j
    rcases zmod2_cases (d j) with h | h
    · exact h
    · exact absurd h (hno j)
  obtain ⟨r₁, rfl⟩ : ∃ r₁, r = r₁ + 1 := ⟨r - 1, by have := p.2; omega⟩
  obtain ⟨β, hβ, -, hQd⟩ := hQ.deriv d
  set c₀ := Q d - Q 0
  set ρ : V r₁ → V (r₁ + 1) := fun u' => Fin.insertNth p 0 u' with hρ
  have hρa : IsAff ρ := isAff_ins0 p
  have hpair : ∀ y, psum α Q y = ∑ u' : V r₁, (if y = α (ρ u') then
      ipow (Q (ρ u')) + ipow (Q (ρ u') + c₀ + 2 * lift2 (β (ρ u'))) else 0) := by
    intro y
    unfold psum
    rw [sum_pair p d hp]
    refine Finset.sum_congr rfl fun u' _ => ?_
    rw [hαd, hQd]
    split_ifs <;> first | rfl | simp
  rcases zmod4_cases c₀ with h0 | h1 | h2 | h3
  · -- even: an equation `β = 0`
    obtain ⟨r₂, σ, c₂, hr₂, hσ, hσs⟩ :=
      elim_one (fun u' => β (ρ u')) (hβ.comp hρa) 0
    refine ⟨r₂, fun u₂ => α (ρ (σ u₂)), fun u₂ => Q (ρ (σ u₂)), 2 * c₂, by omega,
      (hα.comp hρa).comp hσ, (hQ.comp hρa).comp hσ, fun y => ?_⟩
    have hs := hσs (fun u' => if y = α (ρ u') then ipow (Q (ρ u')) else 0)
    rw [hpair, psum, mul_assoc, ← hs, Finset.mul_sum]
    refine Finset.sum_congr rfl fun u' _ => ?_
    rw [h0, ipow_pair_zero]
    split_ifs <;> ring
  · refine ⟨r₁, fun u' => α (ρ u'), fun u' => Q (ρ u') - c₀ * lift2 (β (ρ u')), 1 + ipow c₀,
      by omega, hα.comp hρa, (hQ.comp hρa).sub (isQ_lift _ (hβ.comp hρa)), fun y => ?_⟩
    rw [hpair, psum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun u' _ => ?_
    rw [mul_ite, mul_zero, ipow_pair_odd _ _ (Or.inl h1)]
  · -- even: an equation `β = 1`
    obtain ⟨r₂, σ, c₂, hr₂, hσ, hσs⟩ :=
      elim_one (fun u' => β (ρ u')) (hβ.comp hρa) 1
    refine ⟨r₂, fun u₂ => α (ρ (σ u₂)), fun u₂ => Q (ρ (σ u₂)), 2 * c₂, by omega,
      (hα.comp hρa).comp hσ, (hQ.comp hρa).comp hσ, fun y => ?_⟩
    have hs := hσs (fun u' => if y = α (ρ u') then ipow (Q (ρ u')) else 0)
    rw [hpair, psum, mul_assoc, ← hs, Finset.mul_sum]
    refine Finset.sum_congr rfl fun u' _ => ?_
    rw [h2, ipow_pair_two]
    split_ifs <;> ring
  · refine ⟨r₁, fun u' => α (ρ u'), fun u' => Q (ρ u') - c₀ * lift2 (β (ρ u')), 1 + ipow c₀,
      by omega, hα.comp hρa, (hQ.comp hρa).sub (isQ_lift _ (hβ.comp hρa)), fun y => ?_⟩
    rw [hpair, psum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun u' _ => ?_
    rw [mul_ite, mul_zero, ipow_pair_odd _ _ (Or.inr h3)]

/-- **Reduction to an injective parametrisation.** -/
theorem reduce_inj {Y : Type*} [AddCommGroup Y] [DecidableEq Y] :
    ∀ (r : ℕ) (α : V r → Y) (Q : V r → ZMod 4), IsAff α → IsQ Q →
      ∃ (r' : ℕ) (α' : V r' → Y) (Q' : V r' → ZMod 4) (c : ℂ), r' ≤ r ∧ IsAff α' ∧ IsQ Q' ∧
        Function.Injective α' ∧ ∀ y, psum α Q y = c * psum α' Q' y := by
  intro r
  induction r using Nat.strong_induction_on with
  | _ r ih =>
    intro α Q hα hQ
    by_cases hinj : Function.Injective α
    · exact ⟨r, α, Q, 1, le_rfl, hα, hQ, hinj, fun y => by rw [one_mul]⟩
    · obtain ⟨r₁, α₁, Q₁, c₁, hr₁, hα₁, hQ₁, h₁⟩ := reduce_step α Q hα hQ hinj
      obtain ⟨r₂, α₂, Q₂, c₂, hr₂, hα₂, hQ₂, hinj₂, h₂⟩ := ih r₁ hr₁ α₁ Q₁ hα₁ hQ₁
      exact ⟨r₂, α₂, Q₂, c₁ * c₂, by omega, hα₂, hQ₂, hinj₂, fun y => by
        rw [h₁, h₂, mul_assoc]⟩

/-- With an injective parametrisation, the values are `0` or a power of `i`. -/
lemma psum_of_injective {Y : Type*} [DecidableEq Y] {r : ℕ} {α : V r → Y} (Q : V r → ZMod 4)
    (hα : Function.Injective α) (y : Y) :
    psum α Q y = 0 ∨ ∃ s, psum α Q y = ipow s := by
  by_cases h : ∃ u, y = α u
  · obtain ⟨u, rfl⟩ := h
    right
    refine ⟨Q u, ?_⟩
    unfold psum
    rw [Finset.sum_eq_single u]
    · rw [if_pos rfl]
    · intro u' _ hu'
      rw [if_neg]
      intro h'
      exact hu' (hα h').symm
    · intro hu; exact absurd (Finset.mem_univ u) hu
  · left
    unfold psum
    exact Finset.sum_eq_zero fun u _ => by rw [if_neg (fun h' => h ⟨u, h'⟩)]

end Lower

end Graded
