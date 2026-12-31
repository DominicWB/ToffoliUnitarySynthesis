import GradedSynthesis.Lower.GoodInput
import GradedSynthesis.Lower.Amplitude
import GradedSynthesis.Lower.GateLower

/-!
# The gate-count lower bound: the additive `ℓ` term

Let `U₀` rotate `|0⟩` to `a |0⟩ + b |1⟩`, `a = √(1 − 4ε)`, `b = 2√ε`. On the input `|0⟩` some
refined branch `K` has an output `ψ = K |0⟩ ≠ 0` with squared overlap at least
`(1 − ε/2) ‖ψ‖²` with `a |bin 0⟩ + b |bin 1⟩` (`exists_good_branch_input`). For `ε ≤ 1/64` the
amplitudes `A = ψ(bin 0)` and `B = ψ(bin 1)` satisfy `B ≠ 0` and `|B| ≤ 6 √ε |A|`
(`ratio_lemma`: with `P = a A + b B` and `Q = b A − a B`, `|P|² + |Q|² = |A|² + |B|²`).

For an elementary circuit, `B = z 2^{−h/2}` with a nonzero Gaussian integer `z` and `h` the number
of Hadamard gates on the record (`evalPath_GIh`), while `|A| ≤ 1`. Hence `2^{−h} ≤ 36 ε`, so
`h ≥ ℓ − 6`: the record has at least `ℓ − 6` operations (`gate_ell`).
-/

open Matrix
open scoped Kronecker

namespace Graded

namespace Lower

/-- **The amplitude ratio.** -/
theorem ratio_lemma {A B : ℂ} {S ε : ℝ} (hε : 0 < ε) (hε' : ε ≤ 1 / 64) (hS : 0 < S)
    (hAB : ‖A‖ ^ 2 + ‖B‖ ^ 2 ≤ S)
    (h : (1 - ε / 2) * S ≤
      ‖(Real.sqrt (1 - 4 * ε) : ℂ) * A + ((2 * Real.sqrt ε : ℝ) : ℂ) * B‖ ^ 2) :
    B ≠ 0 ∧ ‖B‖ ≤ 6 * Real.sqrt ε * ‖A‖ := by
  set r := Real.sqrt ε with hr
  set a := Real.sqrt (1 - 4 * ε) with ha
  set s := Real.sqrt S with hs
  have hr0 : 0 < r := Real.sqrt_pos.2 hε
  have hr2 : r ^ 2 = ε := Real.sq_sqrt hε.le
  have hr8 : r ≤ 1 / 8 := by
    rw [hr, show (1 : ℝ) / 8 = Real.sqrt (1 / 64) by
      rw [show (1 : ℝ) / 64 = (1 / 8) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_le_sqrt hε'
  have ha2 : a ^ 2 = 1 - 4 * ε := Real.sq_sqrt (by linarith)
  have ha0 : 0 ≤ a := Real.sqrt_nonneg _
  have ha23 : 2 / 3 ≤ a := by
    have : (2 / 3 : ℝ) ^ 2 ≤ a ^ 2 := by rw [ha2]; nlinarith
    exact (pow_le_pow_iff_left₀ (by norm_num) ha0 two_ne_zero).1 this
  have hs0 : 0 < s := Real.sqrt_pos.2 hS
  have hs2 : s ^ 2 = S := Real.sq_sqrt hS.le
  set P := (a : ℂ) * A + ((2 * r : ℝ) : ℂ) * B with hP
  set Q := ((2 * r : ℝ) : ℂ) * A - (a : ℂ) * B with hQ
  -- `|P|² + |Q|² = |A|² + |B|²`
  have hPQ : ‖P‖ ^ 2 + ‖Q‖ ^ 2 = ‖A‖ ^ 2 + ‖B‖ ^ 2 := by
    have hab : a ^ 2 + (2 * r) ^ 2 = 1 := by rw [ha2, mul_pow, hr2]; ring
    simp only [hP, hQ, Complex.sq_norm, Complex.normSq_apply, Complex.add_re, Complex.add_im,
      Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, sub_zero, add_zero]
    linear_combination (A.re ^ 2 + A.im ^ 2 + B.re ^ 2 + B.im ^ 2) * hab
  have hQ2 : ‖Q‖ ^ 2 ≤ ε * S / 2 := by nlinarith
  have hA_le : ‖A‖ ≤ s := by
    rw [← Real.sqrt_sq (norm_nonneg A), hs]
    exact Real.sqrt_le_sqrt (by nlinarith [sq_nonneg ‖B‖])
  have hB_le : ‖B‖ ≤ s := by
    rw [← Real.sqrt_sq (norm_nonneg B), hs]
    exact Real.sqrt_le_sqrt (by nlinarith [sq_nonneg ‖A‖])
  -- `|A| ≥ s/2`
  have hP_ge : (63 / 64) * s ≤ ‖P‖ := by
    have h1 : ((63 / 64) * s) ^ 2 ≤ ‖P‖ ^ 2 := by
      rw [mul_pow, hs2]
      nlinarith
    exact (pow_le_pow_iff_left₀ (by positivity) (norm_nonneg P) two_ne_zero).1 h1
  have hP_le : ‖P‖ ≤ ‖A‖ + 2 * r * s := by
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
      Real.norm_eq_abs, abs_of_nonneg ha0, abs_of_nonneg (by positivity)]
    have : a ≤ 1 := by
      have : a ^ 2 ≤ 1 ^ 2 := by rw [ha2]; nlinarith
      exact (pow_le_pow_iff_left₀ ha0 zero_le_one two_ne_zero).1 this
    nlinarith [norm_nonneg A, norm_nonneg B]
  have hA2 : s / 2 ≤ ‖A‖ := by nlinarith
  -- `|Q| ≤ √2 r |A|`
  have hQ_le : ‖Q‖ ^ 2 ≤ 2 * r ^ 2 * ‖A‖ ^ 2 := by
    have : S ≤ 4 * ‖A‖ ^ 2 := by rw [← hs2]; nlinarith
    rw [← hr2] at hQ2
    nlinarith
  -- `a B = b A − Q`
  have haB : (a : ℂ) * B = ((2 * r : ℝ) : ℂ) * A - Q := by rw [hQ]; ring
  have hnaB : a * ‖B‖ = ‖((2 * r : ℝ) : ℂ) * A - Q‖ := by
    rw [← haB, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg ha0]
  have hbA : ‖((2 * r : ℝ) : ℂ) * A‖ = 2 * r * ‖A‖ := by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  have hApos : 0 < ‖A‖ := by linarith
  constructor
  · -- `B ≠ 0`: `a |B| ≥ 2 r |A| − |Q| > 0`
    intro hB0
    rw [hB0, norm_zero, mul_zero] at hnaB
    have h1 := norm_sub_norm_le (((2 * r : ℝ) : ℂ) * A) Q
    rw [← hnaB, hbA] at h1
    have h2 : ‖Q‖ ^ 2 < (2 * r * ‖A‖) ^ 2 := by
      have : 0 < r ^ 2 * ‖A‖ ^ 2 := by positivity
      nlinarith
    have h3 : ‖Q‖ < 2 * r * ‖A‖ :=
      (pow_lt_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).1 h2
    linarith
  · -- `|B| ≤ 6 r |A|`
    have h1 : a * ‖B‖ ≤ 2 * r * ‖A‖ + ‖Q‖ := by
      rw [hnaB]
      exact (norm_sub_le _ _).trans (by rw [hbA])
    have h2 : ‖Q‖ ≤ 2 * r * ‖A‖ := by
      have e : (2 * r * ‖A‖) ^ 2 = 2 * r ^ 2 * ‖A‖ ^ 2 + 2 * (r * ‖A‖) ^ 2 := by ring
      have : ‖Q‖ ^ 2 ≤ (2 * r * ‖A‖) ^ 2 := by
        rw [e]; linarith [sq_nonneg (r * ‖A‖)]
      exact (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).1 this
    have h3 : a * ‖B‖ ≤ 4 * r * ‖A‖ := by linarith
    have h4 : 2 / 3 * ‖B‖ ≤ a * ‖B‖ := mul_le_mul_of_nonneg_right ha23 (norm_nonneg B)
    linarith

/-! ### The bound on one record -/

lemma had_sum_le_length {ι : Type*} (p : List (Step ι)) : (p.map Step.had).sum ≤ p.length := by
  induction p with
  | nil => simp
  | cons s p ih =>
    simp only [List.map_cons, List.sum_cons, List.length_cons]
    have : s.had ≤ 1 := by
      rcases s with g | ⟨i, b⟩
      · cases g <;> simp [Step.had]
      · simp [Step.had]
    omega

lemma kron_one_mulVec_e0 {α : Type*} {N : ℕ} (hN : 0 < N) (K : Matrix α (Fin N) ℂ)
    (x : α) (t : Fin 1) :
    ((K ⊗ₖ (1 : Matrix (Fin 1) (Fin 1) ℂ)) *ᵥ
      fun p : Fin N × Fin 1 => if (p.1 : ℕ) = 0 then (1 : ℂ) else 0) (x, t) =
      K x ⟨0, hN⟩ := by
  simp only [mulVec, dotProduct, Fintype.sum_prod_type, kroneckerMap_apply, Matrix.one_apply,
    Fin.fin_one_eq_zero t]
  rw [Finset.sum_eq_single ⟨0, hN⟩]
  · simp
  · intro j _ hj
    have : (j : ℕ) ≠ 0 := fun h => hj (Fin.ext h)
    simp [this]
  · simp

lemma sum_star_Jn_mul {n N : ℕ} (R : Matrix (Fin N) (Fin N) ℂ)
    (K : Matrix (Bits (Fin n)) (Fin N) ℂ) (j j' : Fin N) :
    ∑ x, star ((Jn n N * R) x j) * K x j' = ∑ i, star (R i j) * K (binEnc n i) j' := by
  classical
  simp only [Jn, bemb_mul_apply]
  have h1 : ∀ x : Bits (Fin n),
      star (∑ i : Fin N, if x = binEnc n i then R i j else 0) * K x j' =
        ∑ i : Fin N, if x = binEnc n i then star (R i j) * K x j' else 0 := by
    intro x
    rw [star_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    split_ifs <;> simp
  simp only [h1]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_ite_eq', if_pos (Finset.mem_univ _)]

lemma binEnc_zero_ne_one (n : ℕ) (hn : 1 ≤ n) : binEnc n 0 ≠ binEnc n 1 := by
  intro h
  have := congrFun h ⟨0, hn⟩
  simp [binEnc] at this

/-- **One record resolves the precision**: for small `ε`, some target needs a record with at
least `ℓ − 6` operations. -/
theorem gate_ell {N : ℕ} (hN : 2 ≤ N) {ε : ℝ} (hε0 : 0 < ε) (hε' : ε ≤ 1 / 64)
    (F : Matrix (Fin N) (Fin N) ℂ → AdaptiveCircuit N)
    (hF : ∀ U ∈ Matrix.unitaryGroup (Fin N) ℂ, (F U).circ.Elem ∧ (F U).Approximates U ε) :
    ∃ U ∈ Matrix.unitaryGroup (Fin N) ℂ, ell ε ≤ (F U).circ.opCount + 6 := by
  classical
  obtain ⟨d, rfl⟩ : ∃ d, N = d + 1 := ⟨N - 1, by omega⟩
  have hd : 1 ≤ d := by omega
  set a₀ := Real.sqrt (1 - 4 * ε) with ha₀
  set b₀ := 2 * Real.sqrt ε with hb₀
  have hab : a₀ ^ 2 + b₀ ^ 2 = 1 := by
    rw [ha₀, hb₀, mul_pow, Real.sq_sqrt (by linarith), Real.sq_sqrt hε0.le]; ring
  set w : Fin (d + 1) → ℂ := fun i =>
    if (i : ℕ) = 0 then (a₀ : ℂ) else if (i : ℕ) = 1 then (b₀ : ℂ) else 0 with hw
  have hw0 : w ⟨0, by omega⟩ = (a₀ : ℂ) := by simp [hw]
  have hw1 : w ⟨1, by omega⟩ = (b₀ : ℂ) := by simp [hw]
  have hwz : ∀ i : Fin (d + 1), i ≠ ⟨0, by omega⟩ → i ≠ ⟨1, by omega⟩ → w i = 0 := by
    intro i h0 h1
    have h0' : (i : ℕ) ≠ 0 := fun h => h0 (Fin.ext h)
    have h1' : (i : ℕ) ≠ 1 := fun h => h1 (Fin.ext h)
    simp only [hw]
    rw [if_neg h0', if_neg h1']
  have hsum2 : ∀ f : Fin (d + 1) → ℂ, (∀ i, i ≠ ⟨0, by omega⟩ → i ≠ ⟨1, by omega⟩ → f i = 0) →
      ∑ i, f i = f ⟨0, by omega⟩ + f ⟨1, by omega⟩ := by
    intro f hf
    rw [← Finset.sum_subset (Finset.subset_univ {⟨0, by omega⟩, ⟨1, by omega⟩})
      (fun i _ hi => by
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hi
        exact hf i hi.1 hi.2)]
    rw [Finset.sum_pair (by simp [Fin.ext_iff])]
  have hwn : nsq w = 1 := by
    have : ((nsq w : ℝ) : ℂ) = 1 := by
      rw [← ip_self, ip, hsum2 _ (fun i h0 h1 => by rw [hwz i h0 h1]; simp), hw0, hw1]
      simp only [Complex.star_def, Complex.conj_ofReal]
      rw [← Complex.ofReal_mul, ← Complex.ofReal_mul, ← Complex.ofReal_add, ← sq, ← sq, hab]
      simp
    exact_mod_cast this
  obtain ⟨R, hR, hRcol0⟩ := exists_unitary_firstCol w hwn
  have hRcol : ∀ i, R i ⟨0, by omega⟩ = w i := fun i => hRcol0 i
  refine ⟨R, hR, ?_⟩
  obtain ⟨hElem, hApprox⟩ := hF R hR
  set a := F R
  set u : Fin (d + 1) × Fin 1 → ℂ := fun p => if (p.1 : ℕ) = 0 then 1 else 0 with hu
  have hun : nsq u = 1 := by
    simp only [nsq, hu, Fintype.sum_prod_type, Fin.sum_univ_succ (n := d), Fin.val_zero,
      Fin.val_succ]
    simp
  obtain ⟨i, v, hψ0, hgood⟩ := exists_good_branch_input a hR hApprox u hun
  set K := a.branch i v
  set A := K (binEnc a.n 0) ⟨0, by omega⟩
  set B := K (binEnc a.n 1) ⟨0, by omega⟩
  have hn1 : 1 ≤ a.n := by
    have h := a.dim_le
    by_contra h0
    have h00 : a.n = 0 := by omega
    have : (2 : ℕ) ^ a.n = 1 := by rw [h00]; rfl
    omega
  have hbin : binEnc a.n 0 ≠ binEnc a.n 1 := binEnc_zero_ne_one a.n hn1
  -- the output and the overlap in coordinates
  have hψ : ∀ p, ((K ⊗ₖ (1 : Matrix (Fin 1) (Fin 1) ℂ)) *ᵥ u) p = K p.1 ⟨0, by omega⟩ :=
    fun p => kron_one_mulVec_e0 (by omega) K p.1 p.2
  have hφ : ∀ p, ((a.ideal R ⊗ₖ (1 : Matrix (Fin 1) (Fin 1) ℂ)) *ᵥ u) p =
      a.ideal R p.1 ⟨0, by omega⟩ :=
    fun p => kron_one_mulVec_e0 (by omega) (a.ideal R) p.1 p.2
  have hip : ip ((a.ideal R ⊗ₖ (1 : Matrix (Fin 1) (Fin 1) ℂ)) *ᵥ u)
      ((K ⊗ₖ (1 : Matrix (Fin 1) (Fin 1) ℂ)) *ᵥ u) = (a₀ : ℂ) * A + ((b₀ : ℝ) : ℂ) * B := by
    simp only [ip, hψ, hφ, Fintype.sum_prod_type, Finset.univ_unique, Finset.sum_singleton]
    rw [ideal_eq, sum_star_Jn_mul,
      hsum2 _ (fun j h0 h1 => by rw [hRcol, hwz j h0 h1]; simp), hRcol, hRcol, hw0, hw1]
    simp only [Complex.star_def, Complex.conj_ofReal]
    rfl
  have hnsq : ‖A‖ ^ 2 + ‖B‖ ^ 2 ≤ nsq ((K ⊗ₖ (1 : Matrix (Fin 1) (Fin 1) ℂ)) *ᵥ u) := by
    simp only [nsq, hψ, Fintype.sum_prod_type, Finset.univ_unique, Finset.sum_singleton]
    have := Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.subset_univ {binEnc a.n 0, binEnc a.n 1})
      (f := fun x => ‖K x ⟨0, by omega⟩‖ ^ 2) (fun x _ _ => by positivity)
    rw [Finset.sum_pair hbin] at this
    exact this
  have hSpos : 0 < nsq ((K ⊗ₖ (1 : Matrix (Fin 1) (Fin 1) ℂ)) *ᵥ u) := by
    rcases (nsq_nonneg ((K ⊗ₖ (1 : Matrix (Fin 1) (Fin 1) ℂ)) *ᵥ u)).lt_or_eq with h | h
    · exact h
    · exact absurd (nsq_eq_zero h.symm) hψ0
  rw [hip] at hgood
  obtain ⟨hB0, hBA⟩ := ratio_lemma hε0 hε' hSpos hnsq (by
    rw [show ((b₀ : ℝ) : ℂ) = ((2 * Real.sqrt ε : ℝ) : ℂ) by rw [hb₀]] at hgood
    exact hgood)
  -- `|A| ≤ 1` by completeness
  have hA1 : ‖A‖ ≤ 1 := by
    have hc := congrFun (congrFun (Circuit.sum_branch_conjTranspose_mul a) ⟨0, by omega⟩)
      ⟨0, by omega⟩
    simp only [Matrix.sum_apply, Matrix.mul_apply, conjTranspose_apply, Matrix.one_apply_eq]
      at hc
    have hterm : ∀ i v, ∀ x, 0 ≤ (star (a.branch i v x ⟨0, by omega⟩) *
        a.branch i v x ⟨0, by omega⟩).re := by
      intro i v x
      rw [Complex.star_def, Complex.conj_mul']
      norm_cast; positivity
    have hre := congrArg Complex.re hc
    simp only [Complex.re_sum, Complex.one_re] at hre
    have h1 : (star A * A).re ≤ 1 := by
      rw [← hre]
      calc (star A * A).re ≤ ∑ x, (star (K x ⟨0, by omega⟩) * K x ⟨0, by omega⟩).re :=
            Finset.single_le_sum (f := fun x => (star (K x ⟨0, by omega⟩) *
              K x ⟨0, by omega⟩).re) (fun x _ => hterm i v x) (Finset.mem_univ _)
        _ ≤ ∑ v, ∑ x, (star (a.branch i v x ⟨0, by omega⟩) *
              a.branch i v x ⟨0, by omega⟩).re :=
            Finset.single_le_sum (f := fun v => ∑ x, (star (a.branch i v x ⟨0, by omega⟩) *
              a.branch i v x ⟨0, by omega⟩).re)
              (fun v _ => Finset.sum_nonneg fun x _ => hterm i v x) (Finset.mem_univ v)
        _ ≤ _ := Finset.single_le_sum (f := fun i => ∑ v, ∑ x,
              (star (a.branch i v x ⟨0, by omega⟩) * a.branch i v x ⟨0, by omega⟩).re)
              (fun i _ => Finset.sum_nonneg fun v _ => Finset.sum_nonneg fun x _ => hterm i v x)
              (Finset.mem_univ i)
    rw [Complex.star_def, Complex.conj_mul'] at h1
    norm_cast at h1
    nlinarith [norm_nonneg A]
  -- the amplitude `B` is a Gaussian integer times `2^{−h/2}`
  set p := Circuit.pathOf a i
  have hpElem : ∀ s ∈ p, s.Elem := elem_of_mem_cpaths hElem p (Circuit.pathOf_mem a i)
  have hBpath : B = evalPath p (a.joinBits (binEnc a.n 1) v) (Circuit.inBits a ⟨0, by omega⟩) :=
    Circuit.branch_eq_evalPath a i v _ _
  obtain ⟨z, hz, hzB⟩ := evalPath_GIh p hpElem (a.joinBits (binEnc a.n 1) v)
    (Circuit.inBits a ⟨0, by omega⟩)
  rw [← hBpath] at hzB
  set h := (p.map Step.had).sum
  have hz0 : z ≠ 0 := by
    intro h0; apply hB0; rw [hzB, h0, zero_mul]
  have hz1 := hz.one_le_norm hz0
  have hc : ‖invSqrt2‖ ^ 2 = 1 / 2 := by
    rw [invSqrt2, Complex.norm_real, Real.norm_eq_abs, sq_abs, inv_pow,
      Real.sq_sqrt (by norm_num)]
    norm_num
  have hBnorm : (1 / 2 : ℝ) ^ h ≤ ‖B‖ ^ 2 := by
    rw [hzB, norm_mul, norm_pow, mul_pow, ← pow_mul, mul_comm h 2, pow_mul, hc]
    have : (1 : ℝ) ≤ ‖z‖ ^ 2 := by nlinarith
    nlinarith [pow_pos (by norm_num : (0 : ℝ) < 1 / 2) h]
  have hB36 : ‖B‖ ^ 2 ≤ 36 * ε := by
    have h1 : ‖B‖ ≤ 6 * Real.sqrt ε := by
      calc ‖B‖ ≤ 6 * Real.sqrt ε * ‖A‖ := hBA
        _ ≤ 6 * Real.sqrt ε * 1 := by gcongr
        _ = 6 * Real.sqrt ε := by ring
    have h2 := pow_le_pow_left₀ (norm_nonneg B) h1 2
    rw [mul_pow, Real.sq_sqrt hε0.le] at h2
    linarith
  -- hence `ℓ ≤ h + 6`
  have hpow : (1 / 2 : ℝ) ^ h ≤ 36 * ε := hBnorm.trans hB36
  have hhG : (h : ℝ) ≤ a.circ.opCount := by
    have := (had_sum_le_length p).trans (length_le_opCount a.circ p (Circuit.pathOf_mem a i))
    exact_mod_cast this
  have hℓ : ell ε ≤ h + 6 := by
    have h2e : (2 : ℝ) ^ ell ε = 1 / ε := two_rpow_ell hε0
    have : (2 : ℝ) ^ ell ε ≤ (2 : ℝ) ^ ((h : ℝ) + 6) := by
      rw [h2e, Real.rpow_add (by norm_num), Real.rpow_natCast]
      have h64 : (2 : ℝ) ^ (6 : ℝ) = 64 := by norm_num
      rw [h64, div_le_iff₀ hε0]
      have h2h : (2 : ℝ) ^ h * (1 / 2) ^ h = 1 := by rw [← mul_pow]; norm_num
      have : (0 : ℝ) < 2 ^ h := by positivity
      nlinarith
    exact (Real.rpow_le_rpow_left_iff (by norm_num)).1 this
  linarith

end Lower

end Graded
