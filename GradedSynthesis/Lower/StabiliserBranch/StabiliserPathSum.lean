import GradedSynthesis.Lower.StabiliserBranch.SignedPauli
import Mathlib.Algebra.Module.ZMod

/-!
# Path-sum states are stabiliser states

A nonzero path-sum state `Ψ z = c ∑_u [z = α u] i^{Q u}`, with `α` affine and `Q` quadratic, is
a multiple of a stabiliser state (`exists_stabiliser_of_isPS`). After the reduction to an
injective `α` in `r` variables, `r` generators move the basis states along the image of `α` and
`|κ| - r` generators are products of `Z` operators that are constant on this image.
-/

open Matrix Finset

namespace Graded.Paper.Stabiliser

open Lower

variable {κ : Type*} [Fintype κ] [DecidableEq κ]

omit [DecidableEq κ] in
lemma psum_injective_apply {r : ℕ} {α : V r → κ → ZMod 2} (Q : V r → ZMod 4)
    (hα : Function.Injective α) (u : V r) : psum α Q (α u) = ipow (Q u) := by
  unfold psum
  rw [Finset.sum_eq_single u (fun u' _ hu' => if_neg fun h => hu' (hα h).symm)
    (fun h => absurd (mem_univ _) h), if_pos rfl]

omit [DecidableEq κ] in
lemma psum_eq_zero_of_notMem {r : ℕ} {α : V r → κ → ZMod 2} (Q : V r → ZMod 4)
    {y : κ → ZMod 2} (h : ∀ u, y ≠ α u) : psum α Q y = 0 :=
  Finset.sum_eq_zero fun u _ => if_neg (h u)

lemma ipow_mul_neg (a : ZMod 4) {b : ZMod 4} (h : a + b = 0) (x : ℂ) :
    x = ipow a * (ipow b * x) := by
  rw [← mul_assoc, ← ipow_add, h, ipow_zero, one_mul]

/-- **The generators of a path-sum state** with an injective parametrisation. -/
theorem exists_generators_psum {r : ℕ} (α : V r → κ → ZMod 2) (Q : V r → ZMod 4)
    (hα : IsAff α) (hQ : IsQ Q) (hinj : Function.Injective α) :
    ∃ g : κ → SignedPauli κ, LinearIndependent (ZMod 2) (fun i => (g i).vec) ∧
      Fixes g fun z => psum α Q (toZ z) := by
  classical
  set Ψ : Bits κ → ℂ := fun z => psum α Q (toZ z) with hΨdef
  -- the linear part of `α`
  obtain ⟨L₀, hL₀⟩ := hα.exists_hom
  set L : V r →ₗ[ZMod 2] (κ → ZMod 2) := L₀.toZModLinearMap 2 with hLdef
  have hL : ∀ u a, α (u + a) = α u + L a := hL₀
  have hLα : ∀ u, α u = α 0 + L u := fun u => by rw [← hL, zero_add]
  have hLinj : Function.Injective L := fun a b h => hinj (by rw [hLα a, hLα b, h])
  set e : Fin r → V r := fun i => Pi.single i 1 with he
  have heLI : LinearIndependent (ZMod 2) e := by
    have h1 := (Pi.basisFun (ZMod 2) (Fin r)).linearIndependent
    have h2 : ⇑(Pi.basisFun (ZMod 2) (Fin r)) = e := by
      funext i; exact Pi.basisFun_apply _ _ i
    rwa [h2] at h1
  set a : Fin r → κ → ZMod 2 := fun i => L (e i) with ha
  have haLI : LinearIndependent (ZMod 2) a := heLI.map' L (LinearMap.ker_eq_bot.2 hLinj)
  -- the state is nonzero
  have hne : Ψ ≠ 0 := by
    intro h0
    have h1 := congrFun h0 (fun k => decide (α 0 k = 1))
    have h2 : toZ (fun k => decide (α 0 k = 1)) = α 0 := by
      funext k
      have key : ∀ x : ZMod 2, bz (decide (x = 1)) = x := by decide
      exact key _
    rw [hΨdef] at h1
    simp only [h2] at h1
    rw [psum_injective_apply Q hinj] at h1
    exact ipow_ne_zero _ h1
  -- the generators that move the basis states
  have hX : ∀ i, ∃ P : SignedPauli κ, P.x = a i ∧ P.op *ᵥ Ψ = Ψ := by
    intro i
    obtain ⟨β, hβ, hβ0, hQβ⟩ := hQ.deriv (e i)
    obtain ⟨z, hz⟩ := exists_dot a haLI fun j => β (e j)
    have hzβ : ∀ u, z ⬝ᵥ L u = β u := by
      have h1 : IsAff fun u => z ⬝ᵥ L u := isAff_of_add fun x y => by
        rw [map_add, dotProduct_add]
      refine congrFun (IsAff.ext_V h1 hβ fun o => ?_)
      cases o with
      | none => simp [ev, hβ0]
      | some j => exact hz j
    set k : ZMod 4 := -(Q (e i) - Q 0) - tw z (α 0) with hk
    have hfix : Fix (a i) z k Ψ := by
      intro v
      by_cases hv : ∃ u, toZ v = α u
      · obtain ⟨u, hu⟩ := hv
        have h1 : toZ (shift (a i) v) = α (u + e i) := by rw [toZ_shift, hu, hL]
        simp only [hΨdef]
        rw [h1, hu, psum_injective_apply Q hinj, psum_injective_apply Q hinj, ← ipow_add, hQβ,
          hLα u, tw_add_right, hk]
        congr 1
        have h2 : tw z (L u) = 2 * lift2 (β u) := by rw [tw, hzβ]
        have h3 : 2 * lift2 (β u) + 2 * lift2 (β u) = (0 : ZMod 4) := by
          generalize β u = x; revert x; decide
        rw [h2]
        linear_combination -h3
      · push Not at hv
        have h1 : ∀ u, toZ (shift (a i) v) ≠ α u := by
          intro u hu
          refine hv (u + e i) ?_
          rw [hL, ← hu, toZ_shift, add_assoc, pi_add_self, add_zero]
        simp only [hΨdef]
        rw [psum_eq_zero_of_notMem Q hv, psum_eq_zero_of_notMem Q h1, mul_zero]
    obtain ⟨P, h1, -, h2⟩ := hfix.exists_signed hne
    exact ⟨P, h1, h2⟩
  choose PX hPX hPXfix using hX
  -- the generators that are products of `Z` operators
  set K := LinearMap.ker (Matrix.of a).mulVecLin with hK
  have hcard : Module.finrank (ZMod 2) K + r = Fintype.card κ := by
    have h1 := finrank_orth a haLI
    rwa [Fintype.card_fin] at h1
  set b := Module.finBasis (ZMod 2) K with hb
  have hKdot : ∀ w ∈ K, ∀ u, w ⬝ᵥ L u = 0 := by
    intro w hw
    have h1 : IsAff fun u => w ⬝ᵥ L u := isAff_of_add fun x y => by
      rw [map_add, dotProduct_add]
    refine congrFun (IsAff.ext_V h1 (isAff_const 0) fun o => ?_)
    cases o with
    | none => simp [ev]
    | some j =>
      rw [dotProduct_comm]
      exact congrFun (LinearMap.mem_ker.1 hw) j
  have hZ : ∀ l, ∃ P : SignedPauli κ, P.x = 0 ∧ P.z = (b l : κ → ZMod 2) ∧ P.op *ᵥ Ψ = Ψ := by
    intro l
    refine Fix.exists_signed (k := -tw (b l : κ → ZMod 2) (α 0)) (fun v => ?_) hne
    have hsh : shift 0 v = v := toZ_injective (by rw [toZ_shift, add_zero])
    rw [hsh]
    by_cases hv : ∃ u, toZ v = α u
    · obtain ⟨u, hu⟩ := hv
      have h2 : tw (b l : κ → ZMod 2) (L u) = 0 := by
        rw [tw, hKdot _ (b l).2, lift2_zero, mul_zero]
      rw [hu, hLα u, tw_add_right, h2, add_zero, neg_add_cancel, ipow_zero, one_mul]
    · push Not at hv
      simp only [hΨdef]
      rw [psum_eq_zero_of_notMem Q hv, mul_zero]
  choose PZ hPZx hPZz hPZfix using hZ
  -- together they are independent
  set G : Fin r ⊕ Fin (Module.finrank (ZMod 2) K) → SignedPauli κ := Sum.elim PX PZ with hG
  have hGLI : LinearIndependent (ZMod 2) fun j => (G j).vec := by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    rw [Fintype.sum_sum_type] at hc
    have h1 : ∑ i, c (Sum.inl i) • a i = 0 := by
      funext k
      have := congrFun hc (Sum.inl k)
      simpa [G, SignedPauli.vec, hPX, hPZx, Finset.sum_apply] using this
    have h2 := Fintype.linearIndependent_iff.1 haLI _ h1
    have h3 : ∑ l, c (Sum.inr l) • (b l : κ → ZMod 2) = 0 := by
      funext k
      have := congrFun hc (Sum.inr k)
      simpa [G, SignedPauli.vec, hPZz, h2, Finset.sum_apply] using this
    have h4 : LinearIndependent (ZMod 2) fun l => (b l : κ → ZMod 2) :=
      b.linearIndependent.map' K.subtype K.ker_subtype
    have h5 := Fintype.linearIndependent_iff.1 h4 _ h3
    rintro (i | l)
    · exact h2 i
    · exact h5 l
  have hGfix : ∀ j, (G j).op *ᵥ Ψ = Ψ := by
    rintro (i | l)
    · exact hPXfix i
    · exact hPZfix l
  have hE : Nonempty (κ ≃ Fin r ⊕ Fin (Module.finrank (ZMod 2) K)) :=
    ⟨Fintype.equivOfCardEq (by
      rw [Fintype.card_sum, Fintype.card_fin, Fintype.card_fin]; omega)⟩
  obtain ⟨E⟩ := hE
  exact ⟨fun i => G (E i), hGLI.comp E E.injective, fun i => hGfix (E i)⟩

lemma nsq_smul (c : ℂ) (ψ : Bits κ → ℂ) : nsq (c • ψ) = ‖c‖ ^ 2 * nsq ψ := by
  simp only [nsq, Pi.smul_apply, smul_eq_mul, norm_mul, mul_pow, Finset.mul_sum]

/-- A nonzero vector is a multiple of a unit vector. -/
lemma exists_unit_multiple {ψ : Bits κ → ℂ} (h : ψ ≠ 0) :
    ∃ c : ℂ, c ≠ 0 ∧ nsq (c • ψ) = 1 := by
  have h0 : 0 < nsq ψ := (nsq_nonneg ψ).lt_of_ne fun h' => h (nsq_eq_zero h'.symm)
  refine ⟨((Real.sqrt (nsq ψ))⁻¹ : ℝ), ?_, ?_⟩
  · exact_mod_cast (inv_pos.2 (Real.sqrt_pos.2 h0)).ne'
  · rw [nsq_smul, Complex.norm_real, Real.norm_eq_abs, sq_abs, inv_pow, Real.sq_sqrt h0.le,
      inv_mul_cancel₀ h0.ne']

/-- **A nonzero path-sum state is a multiple of a stabiliser state.** -/
theorem exists_stabiliser_of_isPS {Ψ : Bits κ → ℂ} (h : IsPS Ψ) (h0 : Ψ ≠ 0) :
    ∃ s : Bits κ → ℂ, IsStabiliserState s ∧ ∃ c : ℂ, c ≠ 0 ∧ Ψ = c • s := by
  classical
  obtain ⟨r, α, Q, c, hα, hQ, hΨ⟩ := h
  obtain ⟨r', α', Q', c', -, hα', hQ', hinj, hred⟩ := reduce_inj r α Q hα hQ
  obtain ⟨g, hg, hfix⟩ := exists_generators_psum α' Q' hα' hQ' hinj
  set φ : Bits κ → ℂ := fun z => psum α' Q' (toZ z) with hφ
  have hΨφ : Ψ = (c * c') • φ := by
    funext z
    rw [hΨ, hred, Pi.smul_apply, smul_eq_mul, mul_assoc]
  have hφ0 : φ ≠ 0 := by
    intro h'; exact h0 (by rw [hΨφ, h', smul_zero])
  have hcc : c * c' ≠ 0 := by
    intro h'; exact h0 (by rw [hΨφ, h', zero_smul])
  obtain ⟨d, hd, hdn⟩ := exists_unit_multiple hφ0
  have hfix' : Fixes g (d • φ) := fun i => by rw [mulVec_smul, hfix i]
  have hdφ : d • φ ≠ 0 := smul_ne_zero hd hφ0
  refine ⟨d • φ, ⟨hdn, g, fun i j => commute_of_fixes (hfix' i) (hfix' j) hdφ, hg, hfix'⟩,
    c * c' * d⁻¹, mul_ne_zero hcc (inv_ne_zero hd), ?_⟩
  rw [hΨφ, smul_smul, mul_assoc, inv_mul_cancel₀ hd, mul_one]

end Graded.Paper.Stabiliser
