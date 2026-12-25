import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.CStarAlgebra.Matrix

/-!
# An explicit net of the unit ball of `ℂ^ι`, operator norms from nets, scalar inequalities

Generic infrastructure.

* `netSet ι`: an explicit `1/8`-net of the unit ball of `ℂ^ι` with at most `2^{20|ι|}` points.
  (The manuscript uses a `1/4`-net of size `9^{2z}`; any net of size `e^{O(z)}` gives the same
  exponential tail with different absolute constants.)
* `opNorm_le_of_netSet`: `‖R‖ ≤ 2 max_{net} |⟨v_{t₁}, R v_{t₂}⟩|`.
* scalar inequalities used by Hoeffding's lemma.
-/

open Matrix
open scoped Matrix.Norms.L2Operator

namespace Graded

namespace DAux

/-! ### An explicit net of the unit ball of `ℂ^ι` -/

section Net

variable (ι : Type*) [Fintype ι] [DecidableEq ι]

/-- Value of a sign/magnitude pair. -/
def smv (p : Bool × ℕ) : ℝ := if p.1 then -(p.2 : ℝ) else (p.2 : ℝ)

/-- Lattice spacing of the net: `η = 1/(8√(2|ι|))`. -/
noncomputable def netEta : ℝ := 1 / (8 * Real.sqrt (2 * Fintype.card ι))

/-- Bound on the total magnitude of a net index. -/
def netM : ℕ := 16 * Fintype.card ι

/-- The net point of an index: sign/magnitude lattice coordinates of the real and imaginary
parts, scaled by `η`. -/
noncomputable def netVec (t : ι → (Bool × ℕ) × (Bool × ℕ)) : ι → ℂ :=
  fun i => ⟨netEta ι * smv (t i).1, netEta ι * smv (t i).2⟩

/-- The box of sign/magnitude pairs of one coordinate. -/
def netBox : Finset ((Bool × ℕ) × (Bool × ℕ)) :=
  ((Finset.univ : Finset Bool) ×ˢ Finset.range (netM ι + 1)) ×ˢ
    ((Finset.univ : Finset Bool) ×ˢ Finset.range (netM ι + 1))

/-- **The net**: lattice points of total magnitude at most `netM` inside the unit ball. -/
noncomputable def netSet : Finset (ι → (Bool × ℕ) × (Bool × ℕ)) :=
  (Fintype.piFinset fun _ : ι => netBox ι).filter
    fun t => ∑ i, ((t i).1.2 + (t i).2.2) ≤ netM ι ∧ ∑ i, Complex.normSq (netVec ι t i) ≤ 1

omit [DecidableEq ι] in
lemma sum_netBox_le :
    ∑ p ∈ netBox ι, (1 / 2 : ℝ) ^ p.1.2 * (1 / 2 : ℝ) ^ p.2.2 ≤ 16 := by
  unfold netBox
  rw [Finset.sum_product]
  simp_rw [← Finset.mul_sum]
  rw [← Finset.sum_mul]
  have h1 : ∑ q ∈ (Finset.univ : Finset Bool) ×ˢ Finset.range (netM ι + 1), (1 / 2 : ℝ) ^ q.2 ≤ 4 := by
    rw [Finset.sum_product, Fintype.sum_bool]
    have := sum_geometric_two_le (netM ι + 1)
    linarith
  have h0 : 0 ≤ ∑ q ∈ (Finset.univ : Finset Bool) ×ˢ Finset.range (netM ι + 1), (1 / 2 : ℝ) ^ q.2 :=
    Finset.sum_nonneg fun _ _ => by positivity
  nlinarith

/-- **Cardinality of the net**: at most `2^{20|ι|}` points. -/
lemma card_netSet_le : (netSet ι).card ≤ 2 ^ (20 * Fintype.card ι) := by
  set M := netM ι
  set g : (Bool × ℕ) × (Bool × ℕ) → ℝ := fun p => (1 / 2 : ℝ) ^ p.1.2 * (1 / 2 : ℝ) ^ p.2.2
  have key : ((netSet ι).card : ℝ) ≤
      ∑ t ∈ Fintype.piFinset (fun _ : ι => netBox ι), (2 : ℝ) ^ M * ∏ i, g (t i) := by
    unfold netSet
    rw [Finset.card_filter]
    push_cast
    refine Finset.sum_le_sum fun t _ => ?_
    split_ifs with h
    · have hprod : ∏ i, g (t i) = (1 / 2 : ℝ) ^ (∑ i, ((t i).1.2 + (t i).2.2)) := by
        simp only [g, ← pow_add, Finset.prod_pow_eq_pow_sum]
      rw [hprod]
      have h2 : (1 / 2 : ℝ) ^ M ≤ (1 / 2 : ℝ) ^ (∑ i, ((t i).1.2 + (t i).2.2)) :=
        pow_le_pow_of_le_one (by norm_num) (by norm_num) h.1
      calc (1 : ℝ) = 2 ^ M * (1 / 2) ^ M := by rw [← mul_pow]; norm_num
        _ ≤ 2 ^ M * (1 / 2 : ℝ) ^ (∑ i, ((t i).1.2 + (t i).2.2)) := by gcongr
    · positivity
  rw [← Finset.mul_sum, Finset.sum_prod_piFinset] at key
  have h16 : ∏ _i : ι, ∑ p ∈ netBox ι, g p ≤ 16 ^ Fintype.card ι := by
    rw [Finset.prod_const, Finset.card_univ]
    exact pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ => by positivity) (sum_netBox_le ι) _
  have hfin : ((netSet ι).card : ℝ) ≤ 2 ^ (20 * Fintype.card ι) := by
    calc ((netSet ι).card : ℝ) ≤ 2 ^ M * 16 ^ Fintype.card ι := by
          refine key.trans ?_
          gcongr
      _ = 2 ^ (20 * Fintype.card ι) := by
          simp only [M, netM]
          rw [show (16 : ℝ) = 2 ^ 4 by norm_num, ← pow_mul, ← pow_add]
          ring_nf
  exact_mod_cast hfin

/-- Rounding towards zero to the lattice `ηℤ`, in sign/magnitude form. -/
noncomputable def rnd (η a : ℝ) : Bool × ℕ := (decide (a < 0), ⌊|a| / η⌋₊)

lemma rnd_bounds {η : ℝ} (hη : 0 < η) (a : ℝ) :
    |a - η * smv (rnd η a)| ≤ η ∧ (η * smv (rnd η a)) ^ 2 ≤ a ^ 2 ∧
      ((rnd η a).2 : ℝ) ≤ |a| / η := by
  have hq : 0 ≤ |a| / η := div_nonneg (abs_nonneg a) hη.le
  have h1 : ((⌊|a| / η⌋₊ : ℕ) : ℝ) ≤ |a| / η := Nat.floor_le hq
  have h2 : |a| / η < (⌊|a| / η⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one _
  have h1' : η * (⌊|a| / η⌋₊ : ℝ) ≤ |a| := by
    rw [le_div_iff₀ hη] at h1; linarith
  have h2' : |a| < η * (⌊|a| / η⌋₊ : ℝ) + η := by
    rw [div_lt_iff₀ hη] at h2; linarith
  have hm0 : 0 ≤ η * (⌊|a| / η⌋₊ : ℝ) := by positivity
  refine ⟨?_, ?_, h1⟩
  · unfold smv rnd
    by_cases ha : a < 0
    · simp only [ha, decide_true, if_true]
      have hab : |a| = -a := abs_of_neg ha
      rw [abs_le]; constructor <;> linarith
    · simp only [ha, decide_false, Bool.false_eq_true, if_false]
      push Not at ha
      have hab : |a| = a := abs_of_nonneg ha
      rw [abs_le]; constructor <;> linarith
  · unfold smv rnd
    have hsq : (η * (⌊|a| / η⌋₊ : ℝ)) ^ 2 ≤ |a| ^ 2 := pow_le_pow_left₀ hm0 h1' 2
    rw [sq_abs] at hsq
    by_cases ha : a < 0
    · simp only [ha, decide_true, if_true]
      calc (η * -(⌊|a| / η⌋₊ : ℝ)) ^ 2 = (η * (⌊|a| / η⌋₊ : ℝ)) ^ 2 := by ring
        _ ≤ a ^ 2 := hsq
    · simp only [ha, decide_false, Bool.false_eq_true, if_false]
      exact hsq

omit [DecidableEq ι] in
lemma netEta_pos (hd : 0 < Fintype.card ι) : 0 < netEta ι := by
  unfold netEta
  have : 0 < Real.sqrt (2 * Fintype.card ι) := Real.sqrt_pos.2 (by positivity)
  positivity

omit [DecidableEq ι] in
lemma netEta_sq (hd : 0 < Fintype.card ι) :
    netEta ι ^ 2 = 1 / (128 * Fintype.card ι) := by
  unfold netEta
  rw [div_pow, mul_pow, Real.sq_sqrt (by positivity)]
  ring

/-- Elementary arithmetic–geometric mean bound: `2|r| ≤ κ r² + 1/κ`. -/
lemma two_abs_le (r : ℝ) {κ : ℝ} (hκ : 0 < κ) : 2 * |r| ≤ κ * r ^ 2 + 1 / κ := by
  have h : 0 ≤ (κ * |r| - 1) ^ 2 := sq_nonneg _
  have h2 : κ * (κ * r ^ 2 + 1 / κ - 2 * |r|) = (κ * |r| - 1) ^ 2 := by
    field_simp
    rw [← sq_abs r]
    ring
  have h3 : 0 ≤ κ * r ^ 2 + 1 / κ - 2 * |r| := by
    by_contra hneg
    push Not at hneg
    have : κ * (κ * r ^ 2 + 1 / κ - 2 * |r|) < 0 := mul_neg_of_pos_of_neg hκ hneg
    linarith
  linarith

omit [DecidableEq ι] in
/-- `Σ_i (|Re u_i| + |Im u_i|) ≤ √(2|ι|)` on the unit ball. -/
lemma sum_abs_re_im_le (hd : 0 < Fintype.card ι) (u : ι → ℂ)
    (hu : ∑ i, Complex.normSq (u i) ≤ 1) :
    ∑ i, (|(u i).re| + |(u i).im|) ≤ Real.sqrt (2 * Fintype.card ι) := by
  obtain ⟨κ, hκdef⟩ : ∃ κ, κ = Real.sqrt (2 * Fintype.card ι) := ⟨_, rfl⟩
  rw [← hκdef]
  have hκ : 0 < κ := by rw [hκdef]; exact Real.sqrt_pos.2 (by positivity)
  have hκ2 : κ ^ 2 = 2 * Fintype.card ι := by rw [hκdef]; exact Real.sq_sqrt (by positivity)
  have hpt : ∀ i, 2 * (|(u i).re| + |(u i).im|) ≤ κ * Complex.normSq (u i) + 2 / κ := by
    intro i
    have a1 := two_abs_le (u i).re hκ
    have a2 := two_abs_le (u i).im hκ
    rw [Complex.normSq_apply]
    have e : κ * ((u i).re * (u i).re + (u i).im * (u i).im) + 2 / κ =
        (κ * (u i).re ^ 2 + 1 / κ) + (κ * (u i).im ^ 2 + 1 / κ) := by ring
    rw [e]
    linarith
  have hsum : 2 * ∑ i, (|(u i).re| + |(u i).im|) ≤ κ * 1 + 2 * Fintype.card ι / κ := by
    rw [Finset.mul_sum]
    calc ∑ i, 2 * (|(u i).re| + |(u i).im|) ≤ ∑ i, (κ * Complex.normSq (u i) + 2 / κ) :=
          Finset.sum_le_sum fun i _ => hpt i
      _ = κ * ∑ i, Complex.normSq (u i) + 2 * Fintype.card ι / κ := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
            nsmul_eq_mul]
          ring
      _ ≤ κ * 1 + 2 * Fintype.card ι / κ := by gcongr
  have h2 : 2 * (Fintype.card ι : ℝ) / κ = κ := by
    rw [← hκ2]; field_simp
  linarith

/-- **Covering**: every vector of the unit ball is within `1/8` of a net point. -/
lemma netSet_cover (hd : 0 < Fintype.card ι) (u : ι → ℂ) (hu : ∑ i, Complex.normSq (u i) ≤ 1) :
    ∃ t ∈ netSet ι, ∑ i, Complex.normSq (u i - netVec ι t i) ≤ 1 / 64 := by
  set η := netEta ι with hηdef
  have hη : 0 < η := netEta_pos ι hd
  set t : ι → (Bool × ℕ) × (Bool × ℕ) := fun i => (rnd η (u i).re, rnd η (u i).im) with htdef
  have hsumR : (∑ i, ((t i).1.2 + (t i).2.2 : ℕ) : ℝ) ≤ (netM ι : ℝ) := by
    push_cast
    have hb : ∀ i, (((t i).1.2 : ℝ) + ((t i).2.2 : ℝ)) ≤ (|(u i).re| + |(u i).im|) / η := by
      intro i
      have e1 := (rnd_bounds hη (u i).re).2.2
      have e2 := (rnd_bounds hη (u i).im).2.2
      rw [add_div]
      exact add_le_add e1 e2
    calc ∑ i, (((t i).1.2 : ℝ) + ((t i).2.2 : ℝ)) ≤ ∑ i, (|(u i).re| + |(u i).im|) / η :=
          Finset.sum_le_sum fun i _ => hb i
      _ = (∑ i, (|(u i).re| + |(u i).im|)) / η := by rw [Finset.sum_div]
      _ ≤ Real.sqrt (2 * Fintype.card ι) / η := by
          gcongr; exact sum_abs_re_im_le ι hd u hu
      _ = (netM ι : ℝ) := by
          rw [hηdef, netEta, div_div_eq_mul_div, div_one, netM]
          have : Real.sqrt (2 * Fintype.card ι) * Real.sqrt (2 * Fintype.card ι) =
              2 * Fintype.card ι := Real.mul_self_sqrt (by positivity)
          push_cast
          nlinarith
  have hsum : ∑ i, ((t i).1.2 + (t i).2.2) ≤ netM ι := by exact_mod_cast hsumR
  have hnorm : ∀ i, Complex.normSq (netVec ι t i) ≤ Complex.normSq (u i) := by
    intro i
    simp only [netVec, Complex.normSq_mk, htdef]
    have e1 := (rnd_bounds hη (u i).re).2.1
    have e2 := (rnd_bounds hη (u i).im).2.1
    rw [Complex.normSq_apply]
    nlinarith
  refine ⟨t, ?_, ?_⟩
  · unfold netSet
    rw [Finset.mem_filter]
    refine ⟨?_, hsum, (Finset.sum_le_sum fun i _ => hnorm i).trans hu⟩
    rw [Fintype.mem_piFinset]
    intro i
    have hi : (t i).1.2 + (t i).2.2 ≤ netM ι :=
      le_trans (Finset.single_le_sum (f := fun j => (t j).1.2 + (t j).2.2)
        (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)) hsum
    simp only [netBox, Finset.mem_product, Finset.mem_univ, Finset.mem_range, true_and]
    omega
  · have hpt : ∀ i, Complex.normSq (u i - netVec ι t i) ≤ 2 * η ^ 2 := by
      intro i
      have e1 := (rnd_bounds hη (u i).re).1
      have e2 := (rnd_bounds hη (u i).im).1
      have s1 : ((u i).re - η * smv (rnd η (u i).re)) ^ 2 ≤ η ^ 2 := by
        rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) e1 2
      have s2 : ((u i).im - η * smv (rnd η (u i).im)) ^ 2 ≤ η ^ 2 := by
        rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) e2 2
      rw [Complex.normSq_apply]
      simp only [Complex.sub_re, Complex.sub_im, netVec, htdef]
      nlinarith
    calc ∑ i, Complex.normSq (u i - netVec ι t i) ≤ ∑ _i : ι, 2 * η ^ 2 :=
          Finset.sum_le_sum fun i _ => hpt i
      _ = 1 / 64 := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hηdef, netEta_sq ι hd]
          field_simp
          norm_num

omit [DecidableEq ι] in
lemma euclid_norm_sq (x : ι → ℂ) : ‖WithLp.toLp 2 x‖ ^ 2 = ∑ i, Complex.normSq (x i) := by
  rw [EuclideanSpace.norm_sq_eq]
  exact Finset.sum_congr rfl fun i _ => by rw [Complex.sq_norm]

lemma norm_netVec_le (t : ι → (Bool × ℕ) × (Bool × ℕ)) (ht : t ∈ netSet ι) :
    ‖WithLp.toLp 2 (netVec ι t)‖ ≤ 1 := by
  have h := (Finset.mem_filter.1 ht).2.2
  have h2 : ‖WithLp.toLp 2 (netVec ι t)‖ ^ 2 ≤ 1 := by rw [euclid_norm_sq]; exact h
  nlinarith [norm_nonneg (WithLp.toLp 2 (netVec ι t))]

lemma netSet_cover_euclid (hd : 0 < Fintype.card ι) (u : EuclideanSpace ℂ ι) (hu : ‖u‖ ≤ 1) :
    ∃ t ∈ netSet ι, ‖u - WithLp.toLp 2 (netVec ι t)‖ ≤ 1 / 8 := by
  have hu' : ∑ i, Complex.normSq (u i) ≤ 1 := by
    have h1 : ‖u‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg u]
    rw [EuclideanSpace.norm_sq_eq] at h1
    refine le_trans (le_of_eq ?_) h1
    exact Finset.sum_congr rfl fun i _ => by rw [Complex.sq_norm]
  obtain ⟨t, ht, hc⟩ := netSet_cover ι hd (fun i => u i) hu'
  refine ⟨t, ht, ?_⟩
  have h2 : ‖u - WithLp.toLp 2 (netVec ι t)‖ ^ 2 ≤ (1 / 8) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    refine le_trans (le_of_eq ?_) (hc.trans (by norm_num))
    exact Finset.sum_congr rfl fun i _ => by rw [Complex.sq_norm]; rfl
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) (by norm_num) two_ne_zero).1 h2

end Net

/-! ### Operator norms from nets -/

/-- **Norm from a net**: if every vector of the unit sphere is within `1/8` of a point of `N`, the
points of `N` lie in the unit ball and `|⟨v, T z⟩| ≤ τ` on `N × N`, then `‖T‖ ≤ 2τ`. -/
lemma opNorm_le_of_net {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (T : E →L[ℂ] E) (N : Set E) (hcov : ∀ u : E, ‖u‖ = 1 → ∃ v ∈ N, ‖u - v‖ ≤ 1 / 8)
    (hN : ∀ v ∈ N, ‖v‖ ≤ 1) {τ : ℝ} (hτ : 0 ≤ τ)
    (h : ∀ v ∈ N, ∀ z ∈ N, ‖inner ℂ v (T z)‖ ≤ τ) : ‖T‖ ≤ 2 * τ := by
  have key : ∀ x : E, ‖x‖ = 1 → ‖T x‖ ≤ τ + ‖T‖ / 4 := by
    intro x hx
    rcases eq_or_ne (T x) 0 with h0 | h0
    · rw [h0, norm_zero]; positivity
    have hy : 0 < ‖T x‖ := norm_pos_iff.2 h0
    set u : E := ((‖T x‖⁻¹ : ℝ) : ℂ) • T x with hudef
    have hu : ‖u‖ = 1 := by
      rw [hudef, norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_inv, abs_norm,
        inv_mul_cancel₀ hy.ne']
    obtain ⟨v, hvN, hv⟩ := hcov u hu
    obtain ⟨z, hzN, hz⟩ := hcov x hx
    have e1 : ‖T x‖ = ‖inner ℂ u (T x)‖ := by
      rw [hudef, inner_smul_left, inner_self_eq_norm_sq_to_K]
      simp only [Complex.conj_ofReal, norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs,
        abs_inv, abs_norm, RCLike.norm_ofReal]
      rw [sq, ← mul_assoc, inv_mul_cancel₀ hy.ne', one_mul]
    have e2 : inner ℂ u (T x) = inner ℂ v (T z) + inner ℂ (u - v) (T x) +
        inner ℂ v (T (x - z)) := by
      rw [inner_sub_left, map_sub, inner_sub_right]; ring
    have b1 : ‖inner ℂ (u - v) (T x)‖ ≤ ‖T‖ / 8 := by
      calc ‖inner ℂ (u - v) (T x)‖ ≤ ‖u - v‖ * ‖T x‖ := norm_inner_le_norm _ _
        _ ≤ (1 / 8) * (‖T‖ * ‖x‖) := by
            gcongr
            exact T.le_opNorm x
        _ = ‖T‖ / 8 := by rw [hx]; ring
    have b2 : ‖inner ℂ v (T (x - z))‖ ≤ ‖T‖ / 8 := by
      calc ‖inner ℂ v (T (x - z))‖ ≤ ‖v‖ * ‖T (x - z)‖ := norm_inner_le_norm _ _
        _ ≤ 1 * (‖T‖ * ‖x - z‖) := by
            gcongr
            · exact hN v hvN
            · exact T.le_opNorm _
        _ ≤ 1 * (‖T‖ * (1 / 8)) := by gcongr
        _ = ‖T‖ / 8 := by ring
    calc ‖T x‖ = ‖inner ℂ u (T x)‖ := e1
      _ ≤ ‖inner ℂ v (T z)‖ + ‖inner ℂ (u - v) (T x)‖ + ‖inner ℂ v (T (x - z))‖ := by
          rw [e2]; exact norm_add₃_le
      _ ≤ τ + ‖T‖ / 8 + ‖T‖ / 8 := by
          gcongr
          exact h v hvN z hzN
      _ = τ + ‖T‖ / 4 := by ring
  have h2 : ‖T‖ ≤ τ + ‖T‖ / 4 :=
    ContinuousLinearMap.opNorm_le_of_unit_norm (by positivity) key
  linarith [norm_nonneg T]

/-- **Norm of a matrix from the net**: `‖R‖ ≤ 2 max_{t₁,t₂ ∈ netSet} |⟨v_{t₁}, R v_{t₂}⟩|`. -/
lemma opNorm_le_of_netSet {ι : Type*} [Fintype ι] [DecidableEq ι] (hd : 0 < Fintype.card ι)
    (R : Matrix ι ι ℂ) {τ : ℝ} (hτ : 0 ≤ τ)
    (h : ∀ t₁ ∈ netSet ι, ∀ t₂ ∈ netSet ι,
      ‖(R *ᵥ netVec ι t₂) ⬝ᵥ star (netVec ι t₁)‖ ≤ τ) : ‖R‖ ≤ 2 * τ := by
  rw [← Matrix.l2_opNorm_toEuclideanCLM]
  refine opNorm_le_of_net (Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ) R)
    {v | ∃ t ∈ netSet ι, v = WithLp.toLp 2 (netVec ι t)} ?_ ?_ hτ ?_
  · intro u hu
    obtain ⟨t, ht, hc⟩ := netSet_cover_euclid ι hd u hu.le
    exact ⟨_, ⟨t, ht, rfl⟩, hc⟩
  · rintro v ⟨t, ht, rfl⟩
    exact norm_netVec_le ι t ht
  · rintro v ⟨t₁, ht₁, rfl⟩ z ⟨t₂, ht₂, rfl⟩
    rw [Matrix.toEuclideanCLM_toLp, EuclideanSpace.inner_toLp_toLp]
    exact h t₁ ht₁ t₂ ht₂

/-! ### Scalar inequalities -/

/-- Convexity of `exp` on `[-M, M]`. -/
lemma exp_mul_le_chord {M x lam : ℝ} (hM : 0 < M) (hx : |x| ≤ M) :
    Real.exp (lam * x) ≤
      (M - x) / (2 * M) * Real.exp (-(lam * M)) + (M + x) / (2 * M) * Real.exp (lam * M) := by
  have hx' := abs_le.1 hx
  have ha : 0 ≤ (M - x) / (2 * M) := div_nonneg (by linarith) (by positivity)
  have hb : 0 ≤ (M + x) / (2 * M) := div_nonneg (by linarith) (by positivity)
  have hab : (M - x) / (2 * M) + (M + x) / (2 * M) = 1 := by
    field_simp; ring
  have h := convexOn_exp.2 (Set.mem_univ (-(lam * M))) (Set.mem_univ (lam * M)) ha hb hab
  simp only [smul_eq_mul] at h
  have e : (M - x) / (2 * M) * -(lam * M) + (M + x) / (2 * M) * (lam * M) = lam * x := by
    field_simp; ring
  rw [e] at h
  exact h

/-- `(e^{-y} + e^{y})/2 ≤ e^{y²/2}`. -/
lemma exp_add_exp_neg_le (y : ℝ) : (Real.exp (-y) + Real.exp y) / 2 ≤ Real.exp (y ^ 2 / 2) := by
  have h := Real.cosh_le_exp_half_sq y
  rw [Real.cosh_eq] at h
  linarith

lemma two_pow_le_exp (n : ℕ) : (2 : ℝ) ^ n ≤ Real.exp n := by
  have h2 : (2 : ℝ) ≤ Real.exp 1 := by
    have := Real.add_one_le_exp (1 : ℝ); linarith
  calc (2 : ℝ) ^ n ≤ Real.exp 1 ^ n := pow_le_pow_left₀ (by norm_num) h2 n
    _ = Real.exp n := by rw [← Real.exp_nat_mul, mul_one]

/-- `(x+2)^4 e^{-x} ≤ 200` for `x ≥ 0`. -/
lemma pow_four_mul_exp_neg_le {x : ℝ} (hx : 0 ≤ x) : (x + 2) ^ 4 * Real.exp (-x) ≤ 200 := by
  have h1 := Real.pow_div_factorial_le_exp (x + 2) (by linarith) 4
  have h4 : ((Nat.factorial 4 : ℕ) : ℝ) = 24 := by norm_num [Nat.factorial]
  rw [h4] at h1
  have he2 : Real.exp 2 ≤ 7.4 := by
    have h := Real.exp_one_lt_d9
    have : Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
    rw [this]
    nlinarith [Real.exp_pos 1]
  have hsplit : Real.exp (x + 2) = Real.exp x * Real.exp 2 := Real.exp_add x 2
  have hpos : 0 < Real.exp x := Real.exp_pos x
  have h2 : (x + 2) ^ 4 ≤ 24 * 7.4 * Real.exp x := by
    have := mul_le_mul_of_nonneg_left he2 hpos.le
    nlinarith
  rw [Real.exp_neg]
  rw [mul_inv_le_iff₀ hpos]
  nlinarith

end DAux

end Graded
