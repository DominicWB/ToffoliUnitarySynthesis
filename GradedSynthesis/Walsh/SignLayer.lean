import GradedSynthesis.Semantics.Registers
import GradedSynthesis.Haar.Axioms

/-!
# The sign layers of Appendix A

A sign layer of (A4) evaluates a polynomial of degree below `m` with `m` independent uniform
coefficients in a finite field `K` of characteristic two and reads one fixed linear bit `λ` of its
value. This file proves the exact average of a product of such signs and its matrix form.

* `weights_zero_of_powerSum`: for distinct field elements, vanishing weighted power sums of
  orders below their number force all weights to vanish.
* `sum_prod_sgnL`: summed over all `|K|^m` coefficient tuples, the product of the signs at the
  points of a tuple of length `m` is `|K|^m` if every value occurs an even number of times and `0`
  otherwise. If some value occurs oddly, some power sum `p_j` with `j < m` is nonzero, and
  translating the single coefficient `a_j` by `u / p_j` (with `λ u = 1`) negates every term.
* `EM_tensPow_signMat`: for the diagonal sign layer on `q`-bit strings (identified with `K` by any
  bijection) the average of the `m`-th tensor power is the coordinate projection `Π` onto tuples
  with even multiplicities (`evenProj`), and `Π² = Π` (`evenProj_mul_self`).

Nothing here uses the axioms of `Haar/Axioms.lean`; only the definition `tensPow` is used.
-/

open Matrix
open scoped BigOperators

set_option linter.unusedSectionVars false

namespace Graded

namespace Walsh

/-! ### Power sums detect weights -/

section PowerSum

variable {K : Type*} [Field K] [DecidableEq K]

/-- **Power sums detect weights.** If the weighted power sums `Σ_{x ∈ S} c_x x^j` vanish for all
`j < |S|`, every weight on `S` vanishes. -/
theorem weights_zero_of_powerSum (S : Finset K) (c : K → K)
    (h : ∀ j < S.card, ∑ x ∈ S, c x * x ^ j = 0) : ∀ x ∈ S, c x = 0 := by
  induction S using Finset.induction_on generalizing c with
  | empty => simp
  | insert b S hb ih =>
    rw [Finset.card_insert_of_notMem hb] at h
    have hS : ∀ x ∈ S, c x * (x - b) = 0 := by
      refine ih (fun x => c x * (x - b)) fun j hj => ?_
      have h1 := h (j + 1) (by omega)
      have h0 := h j (by omega)
      rw [Finset.sum_insert hb] at h1 h0
      have e : ∑ x ∈ S, c x * (x - b) * x ^ j =
          ∑ x ∈ S, c x * x ^ (j + 1) - b * ∑ x ∈ S, c x * x ^ j := by
        rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun x _ => by ring
      rw [e]
      linear_combination h1 - b * h0
    have hcS : ∀ x ∈ S, c x = 0 := fun x hx =>
      (mul_eq_zero.1 (hS x hx)).resolve_right (sub_ne_zero.2 fun e => hb (e ▸ hx))
    intro x hx
    rcases Finset.mem_insert.1 hx with rfl | hx
    · have h0 := h 0 (by omega)
      rw [Finset.sum_insert hb, Finset.sum_eq_zero fun y hy => by rw [hcS y hy, zero_mul]] at h0
      simpa using h0
    · exact hcS x hx

end PowerSum

/-! ### Multiplicities -/

/-- Every value of the tuple occurs an even number of times. -/
def EvenMult {α : Type*} [DecidableEq α] {n : ℕ} (x : Fin n → α) : Prop :=
  ∀ y, Even (Finset.univ.filter fun i => x i = y).card

instance decEvenMult {α : Type*} [DecidableEq α] [Fintype α] {n : ℕ} (x : Fin n → α) :
    Decidable (EvenMult x) := by
  unfold EvenMult; infer_instance

/-- Even multiplicities are preserved and reflected by an injective relabelling of values. -/
lemma evenMult_comp {α β : Type*} [DecidableEq α] [DecidableEq β] {n : ℕ} {f : α → β}
    (hf : Function.Injective f) (x : Fin n → α) : EvenMult (f ∘ x) ↔ EvenMult x := by
  constructor
  · intro h y
    simpa [hf.eq_iff] using h (f y)
  · intro h y
    by_cases hy : ∃ y', f y' = y
    · obtain ⟨y', rfl⟩ := hy
      simpa [hf.eq_iff] using h y'
    · have he : (Finset.univ.filter fun i => (f ∘ x) i = y) = ∅ :=
        Finset.filter_eq_empty_iff.2 fun i _ e => hy ⟨x i, e⟩
      rw [he]
      simp

/-! ### Signs of one layer -/

section Layer

variable {K : Type*} [Field K] [Fintype K] [DecidableEq K]

/-- The polynomial `P_a(X) = Σ_{j<m} a_j X^j` with coefficient tuple `a`, evaluated at `x`. -/
def polyEval {m : ℕ} (a : Fin m → K) (x : K) : K := ∑ j, a j * x ^ (j : ℕ)

/-- The sign `(-1)^{λ(P_a(x))}` of the layer with coefficients `a` at `x`. -/
def sgnL (lam : K →+ ZMod 2) {m : ℕ} (a : Fin m → K) (x : K) : ℂ :=
  sgn (lam (polyEval a x))

/-- The power sums `p_j = Σ_i x_i^j` of a tuple. -/
def pw {n : ℕ} (x : Fin n → K) (j : ℕ) : K := ∑ i, x i ^ j

/-- The product of the signs at the points of a tuple is the sign of `λ(Σ_j a_j p_j)`. -/
lemma prod_sgnL (lam : K →+ ZMod 2) {m : ℕ} (a : Fin m → K) {n : ℕ} (x : Fin n → K) :
    ∏ i, sgnL lam a (x i) = sgn (lam (∑ j, a j * pw x j)) := by
  unfold sgnL
  rw [← sgn_sum, ← map_sum]
  congr 2
  simp only [polyEval, pw, Finset.mul_sum]
  exact Finset.sum_comm

variable [CharP K 2]

/-- Power sums grouped by values: `p_j = Σ_y (mult y) y^j`. -/
lemma pw_eq_sum_image {n : ℕ} (x : Fin n → K) (j : ℕ) :
    pw x j = ∑ y ∈ Finset.univ.image x,
      ((Finset.univ.filter fun i => x i = y).card : K) * y ^ j := by
  unfold pw
  rw [Finset.sum_comp (fun y => y ^ j) x]
  simp [nsmul_eq_mul]

lemma pw_eq_zero_of_even {n : ℕ} {x : Fin n → K} (h : EvenMult x) (j : ℕ) : pw x j = 0 := by
  rw [pw_eq_sum_image]
  refine Finset.sum_eq_zero fun y _ => ?_
  have : ((Finset.univ.filter fun i => x i = y).card : K) = 0 :=
    (CharP.cast_eq_zero_iff K 2 _).2 (even_iff_two_dvd.1 (h y))
  rw [this, zero_mul]

/-- If some value occurs an odd number of times, some power sum of order below the length is
nonzero. -/
lemma exists_pw_ne_zero {n : ℕ} {x : Fin n → K} (h : ¬EvenMult x) : ∃ j < n, pw x j ≠ 0 := by
  by_contra hc
  push Not at hc
  apply h
  intro y
  by_cases hy : y ∈ Finset.univ.image x
  · have hw := weights_zero_of_powerSum (Finset.univ.image x)
      (fun y => ((Finset.univ.filter fun i => x i = y).card : K)) (fun j hj => by
        rw [← pw_eq_sum_image]
        exact hc j (lt_of_lt_of_le hj (Finset.card_image_le.trans (by simp)))) y hy
    exact even_iff_two_dvd.2 ((CharP.cast_eq_zero_iff K 2 _).1 hw)
  · rw [Finset.filter_eq_empty_iff.2 fun i _ e =>
      hy (Finset.mem_image.2 ⟨i, Finset.mem_univ _, e⟩)]
    simp

/-- **The exact average of a sign product.** Summed over all coefficient tuples, the product of
the signs at the points of a tuple of length `m` is `|K|^m` if every value occurs an even number
of times and `0` otherwise. -/
theorem sum_prod_sgnL (lam : K →+ ZMod 2) {u₀ : K} (hu : lam u₀ = 1) {m : ℕ} (x : Fin m → K) :
    ∑ a : Fin m → K, ∏ i, sgnL lam a (x i) =
      if EvenMult x then (Fintype.card K : ℂ) ^ m else 0 := by
  classical
  simp only [prod_sgnL]
  split_ifs with h
  · simp [pw_eq_zero_of_even h]
  · obtain ⟨j, hj, hp⟩ := exists_pw_ne_zero h
    let τ : (Fin m → K) ≃ (Fin m → K) := Equiv.addRight (Pi.single ⟨j, hj⟩ (u₀ / pw x j))
    have hτ : ∀ a, sgn (lam (∑ j', τ a j' * pw x j')) = -sgn (lam (∑ j', a j' * pw x j')) := by
      intro a
      have e : ∑ j', τ a j' * pw x j' = (∑ j', a j' * pw x j') + u₀ := by
        simp only [τ, Equiv.coe_addRight, Pi.add_apply, add_mul, Finset.sum_add_distrib]
        congr 1
        rw [Finset.sum_eq_single (⟨j, hj⟩ : Fin m)]
        · simp [div_mul_cancel₀ _ hp]
        · intro b _ hb
          simp [hb]
        · simp
      rw [e, map_add, hu, sgn_add, sgn_one, mul_neg_one]
    have hsum := Fintype.sum_equiv τ (fun a => sgn (lam (∑ j', τ a j' * pw x j')))
      (fun a => sgn (lam (∑ j', a j' * pw x j'))) fun a => rfl
    simp only [hτ, Finset.sum_neg_distrib] at hsum
    have h2 : (2 : ℂ) * ∑ a : Fin m → K, sgn (lam (∑ j', a j' * pw x j')) = 0 := by
      linear_combination -hsum
    simpa using h2

end Layer

/-! ### The uniform law -/

/-- The uniform law on a nonempty finite type. -/
noncomputable def unifLaw (Ω : Type*) [Fintype Ω] [Nonempty Ω] : FinLaw Ω where
  w _ := 1 / Fintype.card Ω
  nonneg _ := by positivity
  sum_one := by
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    have : (Fintype.card Ω : ℝ) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
    field_simp

lemma EM_unif {Ω : Type*} [Fintype Ω] [Nonempty Ω] {m n : Type*} (f : Ω → Matrix m n ℂ) :
    (unifLaw Ω).EM f = ((Fintype.card Ω : ℂ)⁻¹) • ∑ ω, f ω := by
  simp only [FinLaw.EM, unifLaw, Finset.smul_sum]
  congr 1
  funext ω
  push_cast
  rw [one_div]

/-- Relabelling by a bijection does not change a uniform average. -/
lemma EM_unif_equiv {Ω Ω' : Type*} [Fintype Ω] [Nonempty Ω] [Fintype Ω'] [Nonempty Ω']
    (e : Ω ≃ Ω') {m n : Type*} (f : Ω' → Matrix m n ℂ) :
    (unifLaw Ω).EM (fun ω => f (e ω)) = (unifLaw Ω').EM f := by
  rw [EM_unif, EM_unif, Fintype.card_congr e, e.sum_comp f]

/-! ### The matrix form -/

section Matrix

variable {K : Type*} [Field K] [Fintype K] [DecidableEq K] {q : ℕ}

/-- The diagonal sign layer on `q`-bit strings, identified with `K` by `φ`. -/
def signMat (φ : Bits (Fin q) ≃ K) (lam : K →+ ZMod 2) {m : ℕ} (a : Fin m → K) : Op (Fin q) :=
  Matrix.diagonal fun x => sgnL lam a (φ x)

/-- `Π`: the coordinate projection onto `m`-tuples of `q`-bit strings in which every value occurs
an even number of times. -/
noncomputable def evenProj (q m : ℕ) :
    Matrix (Fin m → Bits (Fin q)) (Fin m → Bits (Fin q)) ℂ :=
  Matrix.diagonal fun x => if EvenMult x then 1 else 0

/-- `Π² = Π`. -/
lemma evenProj_mul_self (q m : ℕ) : evenProj q m * evenProj q m = evenProj q m := by
  unfold evenProj
  rw [Matrix.diagonal_mul_diagonal]
  congr 1
  funext x
  split_ifs <;> simp

lemma signMat_mem_unitary (φ : Bits (Fin q) ≃ K) (lam : K →+ ZMod 2) {m : ℕ} (a : Fin m → K) :
    signMat φ lam a ∈ Matrix.unitaryGroup (Bits (Fin q)) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff, signMat, Matrix.star_eq_conjTranspose,
    Matrix.diagonal_conjTranspose, Matrix.diagonal_mul_diagonal]
  convert Matrix.diagonal_one
  simp only [Pi.star_apply, sgnL, star_sgn, sgn_mul_self]

variable [CharP K 2]

/-- **The average of a sign layer on `m` copies** (Appendix A): with `m` independent uniform
coefficients, `𝔼 S^{⊗m} = Π`. -/
theorem EM_tensPow_signMat (φ : Bits (Fin q) ≃ K) (lam : K →+ ZMod 2) {u₀ : K}
    (hu : lam u₀ = 1) (m : ℕ) :
    (unifLaw (Fin m → K)).EM (fun a => tensPow m (signMat φ lam a)) = evenProj q m := by
  classical
  ext x y
  rw [EM_unif, Matrix.smul_apply, Matrix.sum_apply]
  simp only [tensPow, Matrix.of_apply, signMat, Matrix.diagonal_apply, evenProj, smul_eq_mul]
  by_cases hxy : x = y
  · subst hxy
    simp only [if_true]
    have h := sum_prod_sgnL lam hu (φ ∘ x)
    simp only [Function.comp_apply] at h
    rw [h, Fintype.card_fun, Fintype.card_fin]
    by_cases he : EvenMult x
    · rw [if_pos ((evenMult_comp φ.injective x).2 he), if_pos he]
      push_cast
      rw [inv_mul_cancel₀ (pow_ne_zero _ (Nat.cast_ne_zero.2 Fintype.card_ne_zero))]
    · rw [if_neg (mt (evenMult_comp φ.injective x).1 he), if_neg he, mul_zero]
  · obtain ⟨s, hs⟩ : ∃ s, x s ≠ y s := by
      by_contra h
      push Not at h
      exact hxy (funext h)
    have h0 : ∀ a : Fin m → K,
        ∏ s', (if x s' = y s' then sgnL lam a (φ (x s')) else 0) = 0 :=
      fun a => Finset.prod_eq_zero (Finset.mem_univ s) (if_neg hs)
    simp [h0, hxy]

end Matrix

end Walsh

end Graded
