import GradedSynthesis.Walsh.Seed
import Mathlib.LinearAlgebra.Lagrange

/-!
# The random signs of the change of basis (Appendix A.1)

The signs of a layer of Eq. (A4) are read from one fixed bit `λ` of the values of a polynomial
`f(ξ) = ∑_{j < m} c_j ξ^j` with `m` independent uniform coefficients in the field with `2^q`
elements. This file follows the proof of Lemma A.1.

* `exists_polyEval`: by interpolation the values of `f` at `m` distinct points can be prescribed.
* `prob_pattern`: at any set of `r ≤ m` positions each of the `2^r` patterns of signs has
  probability `2^{-r}`: any `m` signs of a layer are independent and uniform.
* `E_seed`: the coefficients encoded by a uniform string of random bits are independent and
  uniform.
* `seed_indep`, `seed_pattern`: the layers of one string are independent, and in every layer the
  signs are `m`-wise independent and uniform.
-/

open Finset

namespace Graded.Paper.RandomSigns

open Walsh

variable {K : Type*} [Field K] [Fintype K]

/-! ### One layer -/

omit [Fintype K] in
/-- **Interpolation.** The values of a polynomial of degree below `m` at up to `m` distinct points
can be prescribed. -/
theorem exists_polyEval {α : Type*} [DecidableEq α] {v : α → K} (hv : Function.Injective v)
    {m : ℕ} (hm : 0 < m) (X : Finset α) (hX : X.card ≤ m) (y : α → K) :
    ∃ c : Fin m → K, ∀ ξ ∈ X, polyEval c (v ξ) = y ξ := by
  set f := Lagrange.interpolate X v y
  have hd : f.natDegree < m := by
    rcases eq_or_ne f 0 with h0 | h0
    · rwa [h0, Polynomial.natDegree_zero]
    · rw [Polynomial.natDegree_lt_iff_degree_lt h0]
      exact (Lagrange.degree_interpolate_lt y hv.injOn).trans_le (by exact_mod_cast hX)
  refine ⟨fun j => f.coeff j, fun ξ hξ => ?_⟩
  rw [← Lagrange.eval_interpolate_at_node y hv.injOn hξ, Polynomial.eval_eq_sum_range' hd,
    Finset.sum_range]
  rfl

/-- The sign bits at the positions of `X`, as a homomorphism from the coefficients. -/
def signHom {α : Type*} (v : α → K) (lam : K →+ ZMod 2) (m : ℕ) (X : Finset α) :
    (Fin m → K) →+ (X → ZMod 2) where
  toFun c ξ := lam (polyEval c (v ξ))
  map_zero' := by
    funext ξ
    simp [polyEval]
  map_add' c c' := by
    funext ξ
    simp [polyEval, add_mul, Finset.sum_add_distrib]

/-- Each pattern of sign bits at `r ≤ m` distinct positions comes from the fraction `2^{-r}` of the
tuples of coefficients. -/
theorem card_pattern {α : Type*} [DecidableEq α] {v : α → K} (hv : Function.Injective v)
    (lam : K →+ ZMod 2) {u₀ : K} (hu : lam u₀ = 1) {m : ℕ} (hm : 0 < m) (X : Finset α)
    (hX : X.card ≤ m) (b : X → ZMod 2) :
    2 ^ X.card * #{c : Fin m → K | signHom v lam m X c = b} = Fintype.card (Fin m → K) := by
  have hsurj : ∀ b' : X → ZMod 2, b' ∈ Set.range (signHom v lam m X) := by
    intro b'
    obtain ⟨c, hc⟩ := exists_polyEval hv hm X hX
      fun ξ => if h : ξ ∈ X then (if b' ⟨ξ, h⟩ = 1 then u₀ else 0) else 0
    refine ⟨c, funext fun ξ => ?_⟩
    have h2 : ∀ z : ZMod 2, z ≠ 1 → z = 0 := by decide
    show lam (polyEval c (v ξ)) = b' ξ
    rw [hc ξ ξ.2, dif_pos ξ.2]
    split_ifs with h
    · rw [hu, h]
    · rw [map_zero, h2 _ h]
  have h := Finset.card_eq_sum_card_fiberwise (s := (univ : Finset (Fin m → K)))
    (t := univ) (f := signHom v lam m X) fun _ _ => mem_univ _
  rw [Finset.sum_congr rfl fun b' _ =>
    AddMonoidHom.card_fiber_eq_of_mem_range (signHom v lam m X) (hsurj b') (hsurj b),
    Finset.sum_const, card_univ, card_univ, smul_eq_mul] at h
  simpa using h.symm

/-- **The signs of a layer are `m`-wise independent and uniform.** For uniform coefficients, at any
set of `r ≤ m` positions every pattern `p` of signs has probability `2^{-r}`, the product of the
probabilities `1/2` of the single signs. -/
theorem prob_pattern {α : Type*} [DecidableEq α] {v : α → K} (hv : Function.Injective v)
    (lam : K →+ ZMod 2) {u₀ : K} (hu : lam u₀ = 1) {m : ℕ} (hm : 0 < m) (X : Finset α)
    (hX : X.card ≤ m) (p : α → Bool) :
    (unifLaw (Fin m → K)).P {c | ∀ ξ ∈ X, decide (lam (polyEval c (v ξ)) = 1) = p ξ} =
      (1 / 2) ^ X.card := by
  classical
  have hz : ∀ (z : ZMod 2) (b : Bool), decide (z = 1) = b ↔ z = if b then 1 else 0 := by decide
  have h := card_pattern hv lam hu hm X hX fun ξ : X => if p ξ then 1 else 0
  have hs : (univ.filter fun c : Fin m → K =>
      signHom v lam m X c = fun ξ : X => if p ξ then 1 else 0) =
      univ.filter fun c => ∀ ξ ∈ X, decide (lam (polyEval c (v ξ)) = 1) = p ξ := by
    refine Finset.filter_congr fun c _ => ?_
    simp only [hz, funext_iff, Subtype.forall]
    rfl
  rw [hs] at h
  rw [FinLaw.P_eq_sum]
  simp only [Set.mem_setOf_eq, unifLaw, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  rw [← h]
  have h0 : (Fintype.card (Fin m → K) : ℝ) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
  rw [← h] at h0
  push_cast at h0 ⊢
  rw [one_div_pow]
  field_simp [left_ne_zero_of_mul h0, right_ne_zero_of_mul h0]

/-! ### All layers from one string of random bits -/

variable {q : ℕ} (φ : Bits (Fin q) ≃ K) (lam : K →+ ZMod 2)

/-- The coefficients of the `N + 1` layers encoded by a uniform string of random bits are
independent and uniform. -/
theorem E_seed (N m : ℕ) (f : (Fin (N + 1) → Fin m → K) → ℝ) :
    (bitsLaw (seedLen N m q)).E (fun ω => f (seedEquiv φ N m ω)) =
      (FinLaw.pi fun _ : Fin (N + 1) => unifLaw (Fin m → K)).E f := by
  unfold FinLaw.E
  rw [← (seedEquiv φ N m).sum_comp]
  refine Finset.sum_congr rfl fun ω _ => ?_
  congr 1
  have hc := Fintype.card_congr (seedEquiv φ N m)
  rw [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin, Fintype.card_fun,
    Fintype.card_fin] at hc
  simp only [bitsLaw, FinLaw.pi, unifLaw, Finset.prod_const, card_univ, Fintype.card_fin]
  rw [one_div_pow]
  congr 1
  exact_mod_cast hc

/-- **The sign bit** at position `ξ` of layer `i`: the bit `λ` of `f_i(ξ)`, where the coefficients
of `f_i` are read from the string `ω`. -/
def seedSign (N m : ℕ) (ω : Bits (Fin (seedLen N m q))) (i : Fin (N + 1)) (ξ : Bits (Fin q)) :
    Bool :=
  decide (lam (polyEval (seedEquiv φ N m ω i) (φ ξ)) = 1)

/-- **The layers are independent.** -/
theorem seed_indep (N m : ℕ) :
    (bitsLaw (seedLen N m q)).Indep fun i ω => seedSign φ lam N m ω i := by
  intro f
  have h := ((FinLaw.indep_pi fun _ : Fin (N + 1) => unifLaw (Fin m → K)).comp
    fun _ c (ξ : Bits (Fin q)) => decide (lam (polyEval c (φ ξ)) = 1)) f
  rw [← E_seed φ N m] at h
  simp_rw [← E_seed φ N m] at h
  exact h

/-- **In every layer the signs are `m`-wise independent and uniform**: at any set of `r ≤ m`
positions each pattern of signs has probability `2^{-r}`. -/
theorem seed_pattern {u₀ : K} (hu : lam u₀ = 1) (N : ℕ) {m : ℕ} (hm : 0 < m) (i : Fin (N + 1))
    (X : Finset (Bits (Fin q))) (hX : X.card ≤ m) (p : Bits (Fin q) → Bool) :
    (bitsLaw (seedLen N m q)).P {ω | ∀ ξ ∈ X, seedSign φ lam N m ω i ξ = p ξ} =
      (1 / 2) ^ X.card := by
  classical
  rw [← prob_pattern φ.injective lam hu hm X hX p, FinLaw.P_eq_E, FinLaw.P_eq_E,
    ← FinLaw.E_pi_apply (fun _ : Fin (N + 1) => unifLaw (Fin m → K)) i, ← E_seed φ N m]
  rfl

end Graded.Paper.RandomSigns
