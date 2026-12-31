import GradedSynthesis.Lower.StabiliserBranch.BranchInjection
import Mathlib.NumberTheory.Zsqrtd.GaussianInt

/-!
# Stabiliser states of the branches of a circuit of Clifford and Toffoli gates

The paper states Lemmas 10.2 and 10.3 for Clifford and `T` circuits (`CliffordTBranch`, `CliffordTSigns` and
`CliffordTRotation`). Here the same argument is carried out
for circuits of Clifford and Toffoli gates, for which the paper gives the bounds in the remark after
Proposition 10.4.

* `branch_injection` (as in Lemma 10.2): for a portion of a branch with `a` input qubits, `b` output
  qubits, `t` Toffoli gates and a nonzero unnormalised map `K`, there is a linear map `L` from
  `a + 3t` to `b` qubits, chosen before the input `φ`, with `L (φ ⊗ τ^{⊗t}) = 8^{-t/2} K φ`, and
  the Choi vector of `L` is proportional to a stabiliser state on `b + a + 3t` qubits.
* `branch_description` (as in Lemma 10.2): up to its scale, `K` is given by `m (2m + 1)` bits with
  `m = a + b + 3t`, whatever the numbers of measurements, Clifford gates and auxiliary qubits.
* `branch_amplitude_ratio` (as in Lemma 10.3): the nonzero output amplitudes of a branch with input
  `|0ⁿ⟩` have ratio between `8^{-t}` and `8^t`.
-/

open Matrix Finset

namespace Graded.Paper.Stabiliser

open Lower hiding Gate24
open GenModel DynCircGen Branch

/-! ### The Bell input and the output qubits -/

/-- The constant vector is a path sum. -/
lemma isPS_const_one (a : ℕ) : IsPS (fun _ : Bits (Fin a) => (1 : ℂ)) := by
  refine ⟨a, fun u => u, fun _ => 0, 1, isAff_id, isQ_const 0, fun z => ?_⟩
  rw [one_mul, psum, Finset.sum_ite_eq, if_pos (mem_univ _), ipow_zero]

/-- The input `∑_y |y⟩|y⟩` of a portion of a branch with a reference copy of its input. -/
noncomputable def bellIn {a : ℕ} {L : Finset ℕ} (e : Fin a ≃ Wr L) : Bits (Wr L ⊕ Fin a) → ℂ :=
  fun z => if z ∘ Sum.inl = (z ∘ Sum.inr) ∘ e.symm then 1 else 0

lemma isPS_bellIn {a : ℕ} {L : Finset ℕ} (e : Fin a ≃ Wr L) : IsPS (bellIn e) := by
  refine ((isPS_const_one a).pullback (Sum.elim e.symm id : Wr L ⊕ Fin a → Fin a) Sum.inr
    fun _ => rfl).congr fun z => if_congr ⟨fun h k => ?_, fun h => funext fun w => h (Sum.inl w)⟩
      rfl rfl
  rcases k with w | k
  · exact congrFun h w
  · rfl

lemma actR_bellIn {α : Type*} {a : ℕ} {L : Finset ℕ} (e : Fin a ≃ Wr L)
    (M : Matrix (Bits α) (Bits (Wr L)) ℂ) (x : Bits α) (y : Bits (Fin a)) :
    actR M (bellIn e) (Sum.elim x y) = M x (y ∘ e.symm) := by
  unfold actR bellIn
  rw [Finset.sum_eq_single (y ∘ e.symm)]
  · simp
  · intro w _ hw
    rw [if_neg (by simpa using hw), mul_zero]
  · intro h; exact absurd (mem_univ _) h

/-- Reading the output qubits and discarding the others preserves path sums. -/
lemma isPS_actR_outG {ρ : Type} [Fintype ρ] [DecidableEq ρ] {b : ℕ} {L : Finset ℕ}
    {out : Fin b → ℕ} (hinj : Function.Injective out) (hout : ∀ i, out i ∈ L)
    (u : Bits (Wr (restG L out))) {φ : Bits (Wr L ⊕ ρ) → ℂ} (hφ : IsPS φ) :
    IsPS (actR (outG L out u) φ) := by
  classical
  set j : Fin b → Wr L := fun i => ⟨out i, hout i⟩ with hj
  have hji : Function.Injective j := fun i i' h => hinj (congrArg Subtype.val h)
  set v : Bits (Wr L) := fun w => if h : w.1 ∈ restG L out then u ⟨w.1, h⟩ else false with hv
  refine isPS_actR_restrict hφ j hji v _ fun x z => if_congr ?_ rfl rfl
  constructor
  · rintro ⟨h1, h2⟩
    funext w
    by_cases hw : ∃ i, j i = w
    · obtain ⟨i, rfl⟩ := hw
      rw [hji.extend_apply]
      exact h1 i (hout i)
    · have hr : w.1 ∈ restG L out :=
        Finset.mem_filter.2 ⟨w.2, fun i hi => hw ⟨i, Subtype.ext hi⟩⟩
      rw [Function.extend_apply' _ _ _ hw, hv]
      simp only [hr, dif_pos]
      exact h2 ⟨w.1, hr⟩
  · rintro rfl
    refine ⟨fun i _ => hji.extend_apply x v i, fun r => ?_⟩
    have hr := Finset.mem_filter.1 r.2
    have hw : ¬ ∃ i, j i = ⟨r.1, hr.1⟩ := by
      rintro ⟨i, hi⟩
      exact hr.2 i (congrArg Subtype.val hi)
    rw [Function.extend_apply' _ _ _ hw, hv]
    simp only [r.2, dif_pos]

/-! ### The injection lemma -/

section Main

variable {a b t : ℕ}

/-- Splitting a sum over the joint input into the data input and the phase inputs. -/
lemma sum_joint {α β : Type*} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
    (f : Bits (α ⊕ β) → ℂ) : ∑ q, f q = ∑ y, ∑ m, f (Sum.elim y m) := by
  rw [← Fintype.sum_prod_type']
  exact Fintype.sum_equiv (Equiv.sumArrowEquivProdArrow α β Bool) _ _ fun q => by
    change f q = f (Sum.elim (q ∘ Sum.inl) (q ∘ Sum.inr))
    rw [Sum.elim_comp_inl_inr]

/-- The path-sum state of a portion of a branch with `t` Toffoli gates. -/
lemma exists_pathSum (p : Portion a b) (ht : p.tofCount = t) :
    ∃ Ψ : Bits (Fin b ⊕ (Fin a ⊕ Fin t × Fin 3)) → ℂ, IsPS Ψ ∧ ∀ x y,
      ∑ m, Ψ (Sum.elim x (Sum.elim y m)) * taus (Fin t) m =
        (((Real.sqrt 8)⁻¹ ^ t : ℝ) : ℂ) * p.map x y := by
  obtain ⟨J, i1, i2, Ψ, hJ, hΨ, hrel⟩ :=
    contraction p.ops p.live p.valid (bellIn p.inp) (isPS_bellIn p.inp)
  have ht' : tofs p.ops = t := ht
  rw [ht'] at hJ hrel
  let e : J ≃ Fin t := Fintype.equivFinOfCardEq hJ
  have hΨ1 := isPS_actR_outG p.out_injective p.out_live p.rest hΨ
  let E : Fin b ⊕ (Fin a ⊕ Fin t × Fin 3) ≃ Fin b ⊕ (Fin a ⊕ J × Fin 3) :=
    Equiv.sumCongr (Equiv.refl _) (Equiv.sumCongr (Equiv.refl _)
      (Equiv.prodCongr e.symm (Equiv.refl _)))
  refine ⟨_, hΨ1.reindex E, fun x y => ?_⟩
  let F : Bits (J × Fin 3) ≃ Bits (Fin t × Fin 3) :=
    Equiv.arrowCongr (Equiv.prodCongr e (Equiv.refl _)) (Equiv.refl _)
  have hF : ∀ m : Bits (J × Fin 3), taus (Fin t) (F m) = taus J m := by
    intro m
    refine (Fintype.prod_equiv e _ _ fun j => ?_).symm
    refine congrArg tau (funext fun i => ?_)
    change m (j, i) = m (e.symm (e j), i)
    rw [e.symm_apply_apply]
  rw [← Fintype.sum_equiv F (fun m => actR (outG (after p.live p.ops) p.out p.rest) Ψ
    (Sum.elim x (Sum.elim y m)) * taus J m) _ fun m => by
      rw [hF]
      refine congrArg (· * _) (congrArg _ (funext fun k => ?_))
      rcases k with k | k | ⟨j, i⟩
      · rfl
      · rfl
      · change m (j, i) = m (e.symm (e j), i)
        rw [e.symm_apply_apply]]
  have h1 : ∀ m, actR (outG (after p.live p.ops) p.out p.rest) Ψ (Sum.elim x (Sum.elim y m)) =
      ∑ z, outG (after p.live p.ops) p.out p.rest x z * Ψ (Sum.elim z (Sum.elim y m)) := fun m => by
    simp only [actR, Sum.elim_comp_inl, Sum.elim_comp_inr]
  simp_rw [h1, Finset.sum_mul]
  rw [Finset.sum_comm]
  have h2 : ∀ z, ∑ m, outG (after p.live p.ops) p.out p.rest x z * Ψ (Sum.elim z (Sum.elim y m)) *
      taus J m = outG (after p.live p.ops) p.out p.rest x z *
        ((((Real.sqrt 8)⁻¹ ^ t : ℝ) : ℂ) * mapOn p.live p.ops z (y ∘ p.inp.symm)) := by
    intro z
    rw [← actR_bellIn p.inp (mapOn p.live p.ops) z y, ← hrel, Finset.mul_sum]
    exact sum_congr rfl fun m _ => by ring
  simp_rw [h2]
  change _ = _ * (outG (after p.live p.ops) p.out p.rest * mapOn p.live p.ops) x _
  rw [Matrix.mul_apply, Finset.mul_sum]
  exact sum_congr rfl fun z _ => by ring

/-- **Stabiliser representation of a portion of a branch** with Toffoli gates (as in Lemma 10.2). Consider a portion of a
branch with `a` input qubits, `b` output qubits and `t` Toffoli gates, whose unnormalised linear
map `K` is not zero. There is a linear map `L` from `q = a + 3t` qubits to `b` qubits, chosen
before the input, such that `L (|φ⟩ ⊗ |τ⟩^{⊗t}) = 8^{-t/2} K |φ⟩` for every input `|φ⟩`, and its
Choi vector `C_L = 2^{-q/2} ∑_y L|y⟩ ⊗ |y⟩` is proportional to a stabiliser state on `b + q`
qubits. -/
theorem branch_injection (p : Portion a b) (ht : p.tofCount = t) (hp : p.map ≠ 0) :
    ∃ L : Matrix (Bits (Fin b)) (Bits (Fin a ⊕ Fin t × Fin 3)) ℂ,
      (∀ φ : Bits (Fin a) → ℂ, L *ᵥ tensor φ (taus (Fin t)) =
        (((Real.sqrt 8)⁻¹ ^ t : ℝ) : ℂ) • p.map *ᵥ φ) ∧
      ∃ s, IsStabiliserState s ∧ ∃ c : ℂ, c ≠ 0 ∧ choi L = c • s := by
  obtain ⟨Ψ, hΨ, hrel⟩ := exists_pathSum p ht
  have h8 : ((((Real.sqrt 8)⁻¹ ^ t : ℝ)) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.2 (pow_ne_zero _ (by positivity))
  have hΨ0 : Ψ ≠ 0 := by
    rintro rfl
    refine hp (Matrix.ext fun x y => ?_)
    have h := hrel x y
    simp only [Pi.zero_apply, zero_mul, Finset.sum_const_zero] at h
    exact (mul_eq_zero.1 h.symm).resolve_left h8
  refine ⟨Matrix.of fun x q => Ψ (Sum.elim x q), fun φ => ?_, ?_⟩
  · funext x
    rw [Pi.smul_apply, smul_eq_mul]
    simp only [mulVec, dotProduct, of_apply, tensor]
    rw [sum_joint, Finset.mul_sum]
    refine sum_congr rfl fun y _ => ?_
    rw [← mul_assoc, ← hrel, Finset.sum_mul]
    exact sum_congr rfl fun m _ => by
      rw [Sum.elim_comp_inl, Sum.elim_comp_inr]; ring
  · obtain ⟨s, hs, c, hc, hΨs⟩ := exists_stabiliser_of_isPS hΨ hΨ0
    refine ⟨s, hs, (((Real.sqrt (2 ^ Fintype.card (Fin a ⊕ Fin t × Fin 3)))⁻¹ : ℝ) : ℂ) * c,
      mul_ne_zero (Complex.ofReal_ne_zero.2 (by positivity)) hc, funext fun w => ?_⟩
    rw [choi, of_apply, Sum.elim_comp_inl_inr, hΨs, Pi.smul_apply, Pi.smul_apply, smul_eq_mul,
      smul_eq_mul, mul_assoc]

/-- The number of qubits of the stabiliser state. -/
lemma card_qubits (a b t : ℕ) :
    Fintype.card (Fin b ⊕ (Fin a ⊕ Fin t × Fin 3)) = a + b + 3 * t := by
  simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]
  ring

/-- **The description of a portion of a branch** with Toffoli gates (as in Lemma 10.2). For given `a`, `b` and `t` there is
one decoder such that the map `K ≠ 0` of every portion of a branch with `a` input qubits, `b`
output qubits and `t` Toffoli gates is, up to its scale, the value of the decoder at
`m (2m + 1)` bits, `m = a + b + 3t`. The numbers of measurements, Clifford gates and auxiliary
qubits do not enter. -/
theorem branch_description (a b t : ℕ) :
    ∃ dec : (Fin ((a + b + 3 * t) * (2 * (a + b + 3 * t) + 1)) → Bool) →
        Matrix (Bits (Fin b)) (Bits (Fin a)) ℂ,
      ∀ p : Portion a b, p.tofCount = t → p.map ≠ 0 →
        ∃ s, ∃ c : ℂ, c ≠ 0 ∧ dec s = c • p.map := by
  have hcard : Fintype.card (Fin ((a + b + 3 * t) * (2 * (a + b + 3 * t) + 1)) → Bool) =
      Fintype.card (Fin b ⊕ (Fin a ⊕ Fin t × Fin 3) →
        SignedPauli (Fin b ⊕ (Fin a ⊕ Fin t × Fin 3))) := by
    rw [card_generators, card_qubits, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
  let e := Fintype.equivOfCardEq hcard
  refine ⟨fun s => Matrix.of fun x y => ∑ m, decodeGenerators (e s) (Sum.elim x (Sum.elim y m)) *
    taus (Fin t) m, fun p ht hp => ?_⟩
  obtain ⟨Ψ, hΨ, hrel⟩ := exists_pathSum p ht
  have h8 : ((((Real.sqrt 8)⁻¹ ^ t : ℝ)) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.2 (pow_ne_zero _ (by positivity))
  have hΨ0 : Ψ ≠ 0 := by
    rintro rfl
    refine hp (Matrix.ext fun x y => ?_)
    have h := hrel x y
    simp only [Pi.zero_apply, zero_mul, Finset.sum_const_zero] at h
    exact (mul_eq_zero.1 h.symm).resolve_left h8
  obtain ⟨s, hs, c, hc, hΨs⟩ := exists_stabiliser_of_isPS hΨ hΨ0
  obtain ⟨g, d, hd, hg⟩ := hs.exists_decode
  refine ⟨e.symm g, d * c⁻¹ * (((Real.sqrt 8)⁻¹ ^ t : ℝ) : ℂ),
    mul_ne_zero (mul_ne_zero hd (inv_ne_zero hc)) h8, Matrix.ext fun x y => ?_⟩
  change ∑ m, decodeGenerators (e (e.symm g)) (Sum.elim x (Sum.elim y m)) * taus (Fin t) m = _
  rw [e.apply_symm_apply, Matrix.smul_apply, smul_eq_mul, mul_assoc, ← hrel, Finset.mul_sum]
  refine sum_congr rfl fun m _ => ?_
  rw [hg, hΨs]
  simp only [Pi.smul_apply, smul_eq_mul]
  field_simp

/-! ### The ratio of two output amplitudes -/

/-- The unit `i^s` as a Gaussian integer. -/
def gpow (s : ZMod 4) : GaussianInt := (⟨0, 1⟩ : GaussianInt) ^ s.val

lemma gpow_toComplex (s : ZMod 4) : GaussianInt.toComplex (gpow s) = ipow s := by
  have h1 : GaussianInt.toComplex ⟨0, 1⟩ = Complex.I := by
    rw [GaussianInt.toComplex_def₂]
    refine Complex.ext ?_ ?_ <;> simp
  rw [gpow, map_pow, h1]
  revert s
  intro s
  fin_cases s <;> simp [ipow, ZMod.val]

/-- A nonzero Gaussian integer has absolute value at least one. -/
lemma one_le_norm_gaussian {x : GaussianInt} (h : GaussianInt.toComplex x ≠ 0) :
    1 ≤ ‖GaussianInt.toComplex x‖ := by
  have hx : x ≠ 0 := by rintro rfl; exact h (map_zero _)
  have h1 : (1 : ℝ) ≤ ‖GaussianInt.toComplex x‖ ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, ← GaussianInt.intCast_real_norm]
    exact_mod_cast GaussianInt.norm_pos.2 hx
  nlinarith [norm_nonneg (GaussianInt.toComplex x)]

/-- A phase state has amplitudes `±8^{-t/2}`. -/
lemma taus_eq (t : ℕ) (m : Bits (Fin t × Fin 3)) : ∃ s : ZMod 4,
    taus (Fin t) m = (((Real.sqrt 8)⁻¹ ^ t : ℝ) : ℂ) * ipow s := by
  have h1 : ∀ y : Bits (Fin 3), ∃ s : ZMod 4, tau y = ((Real.sqrt 8)⁻¹ : ℝ) * ipow s := by
    intro y
    unfold tau
    split_ifs
    · exact ⟨2, by rw [ipow_two]⟩
    · exact ⟨0, by rw [ipow_zero]⟩
  choose f hf using h1
  refine ⟨∑ j, f fun i => m (j, i), ?_⟩
  rw [taus, ipow_sum]
  simp_rw [hf]
  rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  push_cast
  rfl

/-- **The output amplitudes of a branch**: for the input `|0ⁿ⟩` they are a common factor times
Gaussian integers of absolute value at most `8^t`. -/
theorem exists_gaussian_amplitudes (p : Portion a b) (ht : p.tofCount = t) :
    ∃ (c : ℂ) (g : Bits (Fin b) → GaussianInt),
      (∀ z, p.map z (fun _ => false) = c * GaussianInt.toComplex (g z)) ∧
      ∀ z, ‖GaussianInt.toComplex (g z)‖ ≤ 8 ^ t := by
  classical
  obtain ⟨Ψ, hΨ, hrel⟩ := exists_pathSum p ht
  have h8 : ((((Real.sqrt 8)⁻¹ ^ t : ℝ)) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.2 (pow_ne_zero _ (by positivity))
  by_cases hΨ0 : Ψ = 0
  · refine ⟨0, fun _ => 0, fun z => ?_, fun z => by rw [map_zero, norm_zero]; positivity⟩
    have h := hrel z fun _ => false
    rw [hΨ0] at h
    simp only [Pi.zero_apply, zero_mul, Finset.sum_const_zero] at h
    rw [zero_mul]
    exact (mul_eq_zero.1 h.symm).resolve_left h8
  obtain ⟨s, hs, c, hc, hΨs⟩ := exists_stabiliser_of_isPS hΨ hΨ0
  obtain ⟨u₀, hu₀⟩ : ∃ u, s u ≠ 0 := by
    by_contra h
    push Not at h
    exact hΨ0 (by rw [hΨs, show s = 0 from funext h, smul_zero])
  have hs1 : ∀ u, ∃ g : GaussianInt, s u = s u₀ * GaussianInt.toComplex g ∧
      ‖GaussianInt.toComplex g‖ ≤ 1 := by
    intro u
    by_cases hu : s u = 0
    · exact ⟨0, by rw [hu, map_zero, mul_zero], by rw [map_zero, norm_zero]; exact zero_le_one⟩
    · obtain ⟨k, hk⟩ := hs.amplitude hu hu₀
      exact ⟨gpow k, by rw [gpow_toComplex, hk, mul_comm], by rw [gpow_toComplex, norm_ipow]⟩
  choose f hf hf1 using hs1
  choose σ hσ using taus_eq t
  refine ⟨c * s u₀, fun z => ∑ m, f (Sum.elim z (Sum.elim (fun _ => false) m)) * gpow (σ m),
    fun z => ?_, fun z => ?_⟩
  · have h := hrel z fun _ => false
    refine mul_left_cancel₀ h8 (h.symm.trans ?_)
    rw [map_sum, Finset.mul_sum, Finset.mul_sum]
    refine sum_congr rfl fun m _ => ?_
    rw [hΨs, Pi.smul_apply, smul_eq_mul, hf, hσ, map_mul, gpow_toComplex]
    ring
  · rw [map_sum]
    refine (_root_.norm_sum_le _ _).trans ?_
    refine (Finset.sum_le_sum fun m _ => ?_ : _ ≤ ∑ _ : Bits (Fin t × Fin 3), (1 : ℝ)).trans ?_
    · rw [map_mul, norm_mul, gpow_toComplex, norm_ipow, mul_one]
      exact hf1 _
    · rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one, Fintype.card_fun,
        Fintype.card_bool, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, mul_comm, pow_mul]
      norm_num

/-- **Amplitude ratios** with Toffoli gates (as in Lemma 10.3). Consider a branch with input `|0ⁿ⟩`, probability `q > 0`
and normalised output `χ`. If the branch has `t` Toffoli gates, then for any two nonzero
amplitudes of `χ` the ratio of the absolute values is at least `8^{-t}` and at most `8^t`. -/
theorem branch_amplitude_ratio {n : ℕ} (p : Portion n b) (ht : p.tofCount = t)
    (χ : Bits (Fin b) → ℂ) (_hχ : nsq χ = 1) {q : ℝ} (hq : 0 < q)
    (hout : p.map *ᵥ Pi.single (fun _ => false) 1 = ((Real.sqrt q : ℝ) : ℂ) • χ)
    {z z' : Bits (Fin b)} (hz : χ z ≠ 0) (hz' : χ z' ≠ 0) :
    ((8 : ℝ) ^ t)⁻¹ ≤ ‖χ z‖ / ‖χ z'‖ ∧ ‖χ z‖ / ‖χ z'‖ ≤ 8 ^ t := by
  obtain ⟨c, g, hg, hg1⟩ := exists_gaussian_amplitudes p ht
  have hq0 : ((Real.sqrt q : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (Real.sqrt_pos.2 hq).ne'
  have hχ' : ∀ w, χ w = (((Real.sqrt q : ℝ) : ℂ)⁻¹ * c) * GaussianInt.toComplex (g w) := by
    intro w
    have h := congrFun hout w
    rw [mulVec_single_one, col_apply, hg, Pi.smul_apply, smul_eq_mul] at h
    rw [mul_assoc, h, inv_mul_cancel_left₀ hq0]
  generalize ((Real.sqrt q : ℝ) : ℂ)⁻¹ * c = d at hχ'
  have hz1 := hz
  have hz1' := hz'
  rw [hχ'] at hz1 hz1'
  have hd0 : d ≠ 0 := left_ne_zero_of_mul hz1
  have e : ‖χ z‖ / ‖χ z'‖ = ‖GaussianInt.toComplex (g z)‖ / ‖GaussianInt.toComplex (g z')‖ := by
    rw [hχ' z, hχ' z', norm_mul, norm_mul, mul_div_mul_left _ _ (norm_ne_zero_iff.2 hd0)]
  have h1 := one_le_norm_gaussian (right_ne_zero_of_mul hz1)
  have h1' := one_le_norm_gaussian (right_ne_zero_of_mul hz1')
  have hpos : 0 < ‖GaussianInt.toComplex (g z')‖ := by linarith
  rw [e]
  constructor
  · rw [le_div_iff₀ hpos]
    calc ((8 : ℝ) ^ t)⁻¹ * ‖GaussianInt.toComplex (g z')‖ ≤ ((8 : ℝ) ^ t)⁻¹ * 8 ^ t := by
          gcongr; exact hg1 z'
      _ = 1 := inv_mul_cancel₀ (by positivity)
      _ ≤ _ := h1
  · rw [div_le_iff₀ hpos]
    calc _ ≤ (8 : ℝ) ^ t * 1 := by rw [mul_one]; exact hg1 z
      _ ≤ _ := by gcongr

end Main

end Graded.Paper.Stabiliser
