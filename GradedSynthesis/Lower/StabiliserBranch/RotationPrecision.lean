import GradedSynthesis.Lower.StabiliserBranch.BranchStabiliser
import GradedSynthesis.Lower.StabiliserBranch.WholeBranch

/-!
# The Toffoli count of a small rotation of one qubit

The paper states this bound for Clifford and `T` circuits (`CliffordTRotation`). Here the same argument is carried out
for circuits of Clifford and Toffoli gates, for which the paper gives the bounds in the remark after
Proposition 10.4.

Section 10.4 of the paper. For `0 < ε ≤ 1/16` consider a rotation of the last qubit that maps
`|0ⁿ⟩` to `ψ_ε = √(1-4ε) |0ⁿ⟩ + 2 √ε |0ⁿ⁻¹1⟩`. If a circuit approximates it to diamond error `ε`,
some branch has a normalised output `χ` with squared overlap at least `1 - ε/2` with `ψ_ε`. Hence
`√ε ≤ |χ₁| ≤ 3√ε` and `|χ₀| ≥ 1/2` for the two amplitudes, and
`branch_amplitude_ratio` gives `t ≥ (1/6) log₂ (1/ε) - (1/3) log₂ 6` for the number `t` of Toffoli gates of that branch.

* `smallState`: the vector `ψ_ε`; `lastRotation`: the rotation of the last qubit.
* `rotation_output`: the normalised output of the chosen branch and its two amplitudes.
* `rotation_branch`: the chosen branch, its two amplitudes and its Toffoli count, for every
  unitary whose first column is `ψ_ε`.
* `rotation_toffoli`: the bound for the rotation of the last of `n` qubits.
-/

open Matrix
open scoped Kronecker

namespace Graded.Paper.Stabiliser

open Lower hiding Gate24
open GenModel DynCircGen Branch

/-! ### Two unit vectors with a large overlap -/

/-- Two unit vectors with squared overlap at least `1 - ε/2` have amplitudes whose absolute values
differ by at most `√ε`. -/
lemma amplitude_close {ι : Type*} [Fintype ι] {ψ χ : ι → ℂ} (hψ : nsq ψ = 1) (hχ : nsq χ = 1)
    {ε : ℝ} (hε0 : 0 ≤ ε) (h : 1 - ε / 2 ≤ ‖ip ψ χ‖ ^ 2) (z : ι) :
    |‖χ z‖ - ‖ψ z‖| ≤ Real.sqrt ε := by
  set r := ‖ip ψ χ‖ with hr
  have hr0 : 0 ≤ r := norm_nonneg _
  -- the phase that makes the overlap real and nonnegative
  obtain ⟨ω, hω, hωr⟩ : ∃ ω : ℂ, ‖ω‖ = 1 ∧ ω * ip ψ χ = (r : ℂ) := by
    by_cases h0 : ip ψ χ = 0
    · exact ⟨1, norm_one, by rw [hr, h0]; simp⟩
    · have hr1 : r ≠ 0 := norm_ne_zero_iff.2 h0
      refine ⟨star (ip ψ χ) / r, ?_, ?_⟩
      · rw [norm_div, norm_star, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hr0, ← hr,
          div_self hr1]
      · have h2 : star (ip ψ χ) * ip ψ χ = ((r : ℂ)) ^ 2 := by
          rw [Complex.star_def, Complex.conj_mul', ← hr]
        rw [div_mul_eq_mul_div, h2, sq, mul_div_assoc, div_self (Complex.ofReal_ne_zero.2 hr1),
          mul_one]
  -- the squared distance
  have hd : nsq (fun i => ψ i - ω * χ i) = 2 - 2 * r := by
    have h1 : ((nsq fun i => ψ i - ω * χ i : ℝ) : ℂ) = ((2 - 2 * r : ℝ) : ℂ) := by
      have h2 : ip (fun i => ψ i - ω * χ i) (fun i => ψ i - ω * χ i) =
          ip ψ ψ - ω * ip ψ χ - star (ω * ip ψ χ) + star ω * ω * ip χ χ := by
        have h3 : star (ω * ip ψ χ) = star ω * ip χ ψ := by rw [star_mul', star_ip]
        rw [h3]
        simp only [ip, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [star_sub, star_mul']
        ring
      have h4 : star ω * ω = 1 := by
        rw [Complex.star_def, Complex.conj_mul', hω]; norm_num
      rw [← ip_self, h2, hωr, h4, ip_self, ip_self, hψ, hχ, Complex.star_def, Complex.conj_ofReal]
      push_cast
      ring
    exact_mod_cast h1
  have hr2 : 1 - ε / 2 ≤ r := by
    have h1 : r ^ 2 ≤ 1 := by
      have := norm_ip_sq_le ψ χ
      rwa [hψ, hχ, one_mul] at this
    nlinarith
  have h1 : ‖ψ z - ω * χ z‖ ^ 2 ≤ ε := by
    have h2 : ‖ψ z - ω * χ z‖ ^ 2 ≤ nsq (fun i => ψ i - ω * χ i) :=
      Finset.single_le_sum (f := fun i => ‖ψ i - ω * χ i‖ ^ 2) (fun i _ => by positivity)
        (Finset.mem_univ z)
    rw [hd] at h2
    linarith
  have h2 : ‖ψ z - ω * χ z‖ ≤ Real.sqrt ε := Real.le_sqrt_of_sq_le h1
  have h3 := abs_norm_sub_norm_le (ψ z) (ω * χ z)
  rw [norm_mul, hω, one_mul] at h3
  rw [abs_sub_comm]
  exact h3.trans h2

/-! ### The target state and the rotation -/

/-- The state `ψ_ε = √(1-4ε) |0^k⟩ + 2 √ε |0^{k-1} 1⟩`. -/
noncomputable def smallState (k : ℕ) (ε : ℝ) : Bits (Fin k) → ℂ :=
  fun z => if z = binEnc k 0 then ((Real.sqrt (1 - 4 * ε) : ℝ) : ℂ)
    else if z = binEnc k 1 then ((2 * Real.sqrt ε : ℝ) : ℂ) else 0

lemma binEnc_one_ne {k : ℕ} (hk : 1 ≤ k) : binEnc k 1 ≠ binEnc k 0 := by
  intro h
  have := congrFun h ⟨0, hk⟩
  simp [binEnc] at this

lemma smallState_zero (k : ℕ) (ε : ℝ) :
    smallState k ε (binEnc k 0) = ((Real.sqrt (1 - 4 * ε) : ℝ) : ℂ) := if_pos rfl

lemma smallState_one {k : ℕ} (hk : 1 ≤ k) (ε : ℝ) :
    smallState k ε (binEnc k 1) = ((2 * Real.sqrt ε : ℝ) : ℂ) := by
  rw [smallState, if_neg (binEnc_one_ne hk), if_pos rfl]

lemma nsq_smallState {k : ℕ} (hk : 1 ≤ k) {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1 / 4) :
    nsq (smallState k ε) = 1 := by
  rw [nsq, ← Finset.sum_subset (Finset.subset_univ {binEnc k 0, binEnc k 1}) fun z _ hz => by
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hz
    rw [smallState, if_neg hz.1, if_neg hz.2, norm_zero]; norm_num,
    Finset.sum_pair (binEnc_one_ne hk).symm, smallState_zero, smallState_one hk,
    Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs,
    Real.sq_sqrt (by linarith), mul_pow, Real.sq_sqrt hε0]
  ring

/-- The rotation of one qubit with first column `(√(1-4ε), 2√ε)`. -/
noncomputable def smallRotation (ε : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![((Real.sqrt (1 - 4 * ε) : ℝ) : ℂ), -((2 * Real.sqrt ε : ℝ) : ℂ);
     ((2 * Real.sqrt ε : ℝ) : ℂ), ((Real.sqrt (1 - 4 * ε) : ℝ) : ℂ)]

lemma smallRotation_mem {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1 / 4) :
    smallRotation ε ∈ unitaryGroup (Fin 2) ℂ := by
  rw [mem_unitaryGroup_iff]
  have h1 : (((Real.sqrt (1 - 4 * ε) : ℝ) : ℂ)) * ((Real.sqrt (1 - 4 * ε) : ℝ) : ℂ) +
      ((2 * Real.sqrt ε : ℝ) : ℂ) * ((2 * Real.sqrt ε : ℝ) : ℂ) = 1 := by
    rw [← Complex.ofReal_mul, ← Complex.ofReal_mul, ← Complex.ofReal_add,
      Real.mul_self_sqrt (by linarith),
      show 2 * Real.sqrt ε * (2 * Real.sqrt ε) = 4 * (Real.sqrt ε * Real.sqrt ε) by ring,
      Real.mul_self_sqrt hε0]
    push_cast; ring
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [smallRotation, star_eq_conjTranspose, Matrix.mul_apply, Fin.sum_univ_two,
      conjTranspose_apply, of_apply, cons_val', cons_val_zero, cons_val_one, Fin.zero_eta,
      Fin.mk_one, Fin.isValue, map_neg, Complex.star_def, Complex.conj_ofReal, one_apply_eq, ne_eq,
      zero_ne_one, one_ne_zero, not_false_eq_true, one_apply_ne, cons_val_fin_one] <;>
    first
      | linear_combination h1
      | ring

/-- **The rotation of the last qubit** on `n + 1` qubits: the identity on the first `n` qubits and
`smallRotation ε` on the last one. The basis state `|j⟩` is given by the binary digits of `j`, the
last qubit being the digit of weight one. -/
noncomputable def lastRotation (n : ℕ) (ε : ℝ) : Matrix (Fin (2 ^ (n + 1))) (Fin (2 ^ (n + 1))) ℂ :=
  Matrix.reindex (finProdFinEquiv (m := 2 ^ n) (n := 2)) (finProdFinEquiv (m := 2 ^ n) (n := 2))
    ((1 : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ) ⊗ₖ smallRotation ε)

lemma one_kronecker_mem {m : ℕ} {R : Matrix (Fin 2) (Fin 2) ℂ} (hR : R ∈ unitaryGroup (Fin 2) ℂ) :
    Matrix.reindex (finProdFinEquiv (m := m) (n := 2)) (finProdFinEquiv (m := m) (n := 2))
      ((1 : Matrix (Fin m) (Fin m) ℂ) ⊗ₖ R) ∈ unitaryGroup (Fin (m * 2)) ℂ := by
  have h1 := (mem_unitaryGroup_iff).1 hR
  rw [mem_unitaryGroup_iff, star_eq_conjTranspose, conjTranspose_reindex,
    conjTranspose_kronecker, conjTranspose_one, reindex_apply, reindex_apply]
  refine (submatrix_mul_equiv _ _ _ _ _).trans ?_
  rw [← mul_kronecker_mul, Matrix.one_mul, ← star_eq_conjTranspose, h1, one_kronecker_one,
    submatrix_one_equiv]

lemma lastRotation_mem (n : ℕ) {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1 / 4) :
    lastRotation n ε ∈ unitaryGroup (Fin (2 ^ (n + 1))) ℂ :=
  one_kronecker_mem (smallRotation_mem hε0 hε1)

/-- The rotation of the last qubit maps `|0ⁿ⁺¹⟩` to `ψ_ε`. -/
lemma lastRotation_col (n : ℕ) (ε : ℝ) (i : Fin (2 ^ (n + 1))) :
    lastRotation n ε i ⟨0, by positivity⟩ =
      if (i : ℕ) = 0 then ((Real.sqrt (1 - 4 * ε) : ℝ) : ℂ)
      else if (i : ℕ) = 1 then ((2 * Real.sqrt ε : ℝ) : ℂ) else 0 := by
  obtain ⟨⟨a, b⟩, rfl⟩ := (finProdFinEquiv (m := 2 ^ n) (n := 2)).surjective i
  have h0 : (⟨0, by positivity⟩ : Fin (2 ^ (n + 1))) =
      finProdFinEquiv (m := 2 ^ n) (n := 2) (⟨0, by positivity⟩, 0) := by
    apply Fin.ext
    simp [finProdFinEquiv]
  rw [h0, lastRotation, reindex_apply, submatrix_apply, Equiv.symm_apply_apply,
    Equiv.symm_apply_apply, kroneckerMap_apply]
  have hv : ((finProdFinEquiv (m := 2 ^ n) (n := 2) (a, b) : Fin (2 ^ n * 2)) : ℕ) =
      b.1 + 2 * a.1 := rfl
  have hv' : ((finProdFinEquiv (m := 2 ^ n) (n := 2) (a, b) : Fin (2 ^ (n + 1))) : ℕ) =
      b.1 + 2 * a.1 := rfl
  rw [hv']
  by_cases ha : a.1 = 0
  · have ha' : a = ⟨0, by positivity⟩ := Fin.ext ha
    rw [ha', one_apply_eq, one_mul]
    fin_cases b
    · simp [smallRotation]
    · simp [smallRotation]
  · have ha' : a ≠ ⟨0, by positivity⟩ := fun h => ha (congrArg Fin.val h)
    rw [one_apply_ne ha', zero_mul, if_neg (by omega), if_neg (by have := b.2; omega)]

/-! ### The branch and its Toffoli count -/

/-- The arithmetic of the ratio: `8^{-t} ≤ 6 √ε` gives `t ≥ (1/6) log₂ (1/ε) - (1/3) log₂ 6`. -/
lemma toffoli_of_ratio {t : ℕ} {ε : ℝ} (hε : 0 < ε) (h : ((8 : ℝ) ^ t)⁻¹ ≤ 6 * Real.sqrt ε) :
    1 / 6 * Real.logb 2 (1 / ε) - 1 / 3 * Real.logb 2 6 ≤ t := by
  have h1 := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) (by positivity) h
  have h8 : Real.logb 2 8 = 3 := by
    rw [show (8 : ℝ) = 2 ^ (3 : ℝ) by norm_num, Real.logb_rpow (by norm_num) (by norm_num)]
  rw [Real.logb_inv, Real.logb_pow, h8, Real.logb_mul (by norm_num) (Real.sqrt_pos.2 hε).ne',
    Real.sqrt_eq_rpow, Real.logb_rpow_eq_mul_logb_of_pos hε] at h1
  rw [one_div ε, Real.logb_inv]
  linarith

/-- The first basis vector has norm one. -/
lemma nsq_single_one {ι : Type*} [Fintype ι] [DecidableEq ι] (j : ι) :
    nsq (Pi.single j (1 : ℂ)) = 1 := by
  rw [nsq, Finset.sum_eq_single j (fun i _ hi => by
    rw [Pi.single_eq_of_ne hi, norm_zero]; norm_num) (fun h => absurd (Finset.mem_univ _) h),
    Pi.single_eq_same, norm_one, one_pow]

/-- **The output of the chosen branch of a small rotation** (Section 10.4). Let `K` be the Kraus
operator of a branch whose output for the input `|0ⁿ⟩` is not zero and has relative squared overlap
at least `1 - ε/2` with the ideal output, and let `M` be its part on the first `k` output qubits.
The output of `M` has a squared norm `q > 0`, and after normalisation it is a vector `χ` with
squared overlap at least `1 - ε/2` with `ψ_ε` and amplitudes `√ε ≤ |χ₁| ≤ 3 √ε`, `|χ₀| ≥ 1/2`. -/
theorem rotation_output {N : ℕ} (hN : 2 ≤ N) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 16)
    {U : Matrix (Fin N) (Fin N) ℂ}
    (hU0 : ∀ i : Fin N, U i ⟨0, by omega⟩ = if (i : ℕ) = 0 then ((Real.sqrt (1 - 4 * ε) : ℝ) : ℂ)
      else if (i : ℕ) = 1 then ((2 * Real.sqrt ε : ℝ) : ℂ) else 0)
    {k n : ℕ} (hk1 : 1 ≤ k) (hkn : k ≤ n) {K : Matrix (Bits (Fin n)) (Fin N) ℂ}
    (hK0 : K *ᵥ Pi.single ⟨0, by omega⟩ 1 ≠ 0)
    (hgood : (1 - ε / 2) * nsq (K *ᵥ Pi.single ⟨0, by omega⟩ 1) ≤
      ‖ip (Jn n N *ᵥ (U *ᵥ Pi.single ⟨0, by omega⟩ 1)) (K *ᵥ Pi.single ⟨0, by omega⟩ 1)‖ ^ 2)
    {M : Matrix (Bits (Fin k)) (Bits (Fin k)) ℂ}
    (hM : ∀ (x : Bits (Fin k)) (j : Fin N),
      M x (binEnc k j) = K (extB x) j) :
    ∃ (q : ℝ) (χ : Bits (Fin k) → ℂ), 0 < q ∧ nsq χ = 1 ∧
      M *ᵥ Pi.single (fun _ => false) 1 = ((Real.sqrt q : ℝ) : ℂ) • χ ∧
      1 - ε / 2 ≤ ‖ip (smallState k ε) χ‖ ^ 2 ∧
      Real.sqrt ε ≤ ‖χ (binEnc _ 1)‖ ∧ ‖χ (binEnc _ 1)‖ ≤ 3 * Real.sqrt ε ∧
      1 / 2 ≤ ‖χ (binEnc _ 0)‖ := by
  set j₀ : Fin N := ⟨0, by omega⟩ with hj₀
  have hb0 : (fun _ => false : Bits (Fin k)) = binEnc k 0 := by
    funext l; simp [binEnc]
  set v : Bits (Fin k) → ℂ := M *ᵥ Pi.single (fun _ => false) 1 with hv
  have hvK : ∀ x, v x = (K *ᵥ Pi.single j₀ 1) (extB x) := by
    intro x
    rw [hv, mulVec_single_one, mulVec_single_one, col_apply, col_apply, hb0]
    exact hM x j₀
  -- the ideal output lives on the first `k` qubits
  have hext : Function.Injective (extB : Bits (Fin k) → Bits (Fin n)) := by
    intro x x' h
    funext l
    have h1 := congrFun h ⟨l.1, l.2.trans_le hkn⟩
    simpa [extB, l.2] using h1
  have hideal : ∀ w : Bits (Fin n) → ℂ,
      ip (Jn n N *ᵥ (U *ᵥ Pi.single j₀ 1)) w = ip (smallState k ε) fun x => w (extB x) := by
    intro w
    have h1 : Jn n N *ᵥ (U *ᵥ Pi.single j₀ 1) = fun x => ∑ i : Fin N, if x = binEnc n i then
        U i j₀ else 0 := by
      funext x
      rw [mulVec_single_one, mulVec, dotProduct]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Jn, bemb_apply, col_apply, ite_mul, one_mul, zero_mul]
    have h2 : ip (Jn n N *ᵥ (U *ᵥ Pi.single j₀ 1)) w =
        ∑ i, star (U i j₀) * w (binEnc n i) := by
      rw [h1, ip]
      simp_rw [star_sum, Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.sum_eq_single (binEnc n i)]
      · rw [if_pos rfl]
      · intro x _ hx
        rw [if_neg hx, star_zero, zero_mul]
      · intro h; exact absurd (Finset.mem_univ _) h
    rw [h2]
    set i₀ : Fin N := ⟨0, by omega⟩
    set i₁ : Fin N := ⟨1, by omega⟩
    have h01 : i₀ ≠ i₁ := fun h => by simpa [i₀, i₁] using congrArg Fin.val h
    rw [← Finset.sum_subset (Finset.subset_univ {i₀, i₁}) fun i _ hi => by
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hi
      rw [hU0, if_neg fun h => hi.1 (Fin.ext h), if_neg fun h => hi.2 (Fin.ext h), star_zero,
        zero_mul], Finset.sum_pair h01, hU0, hU0, if_pos rfl, if_neg (by simp [i₁]), if_pos rfl]
    rw [ip, ← Finset.sum_subset (Finset.subset_univ {binEnc k 0, binEnc k 1}) fun z _ hz => by
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hz
      rw [smallState, if_neg hz.1, if_neg hz.2, star_zero, zero_mul],
      Finset.sum_pair (binEnc_one_ne hk1).symm, smallState_zero, smallState_one hk1,
      extB_binEnc (by positivity), extB_binEnc (Nat.one_lt_two_pow (by omega))]
  have hle : nsq v ≤ nsq (K *ᵥ Pi.single j₀ 1) := by
    have h1 : nsq v = ∑ z ∈ Finset.univ.image (extB : Bits (Fin k) → Bits (Fin n)),
        ‖(K *ᵥ Pi.single j₀ 1) z‖ ^ 2 := by
      rw [Finset.sum_image fun x _ x' _ h => hext h, nsq]
      exact Finset.sum_congr rfl fun x _ => by rw [hvK]
    rw [h1]
    exact Finset.sum_le_univ_sum_of_nonneg fun z => by positivity
  have hgood' : (1 - ε / 2) * nsq v ≤ ‖ip (smallState k ε) v‖ ^ 2 := by
    rw [hideal, show (fun x => (K *ᵥ Pi.single j₀ 1) (extB x)) = v from
      funext fun x => (hvK x).symm] at hgood
    exact (mul_le_mul_of_nonneg_left hle (by linarith)).trans hgood
  have hv0 : v ≠ 0 := by
    intro h0
    have h1 : (fun x : Bits (Fin k) => (K *ᵥ Pi.single j₀ 1) (extB x)) = 0 := by
      rw [← h0]; exact funext fun x => (hvK x).symm
    rw [hideal, h1] at hgood
    have h2 : ip (smallState k ε) 0 = 0 := by simp [ip]
    rw [h2, norm_zero] at hgood
    have h3 : 0 < nsq (K *ᵥ Pi.single j₀ 1) := lt_of_le_of_ne (nsq_nonneg _) fun h =>
      hK0 (nsq_eq_zero h.symm)
    nlinarith
  have hq : 0 < nsq v := lt_of_le_of_ne (nsq_nonneg _) fun h => hv0 (nsq_eq_zero h.symm)
  have hs : ((Real.sqrt (nsq v) : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (Real.sqrt_pos.2 hq).ne'
  set χ : Bits (Fin k) → ℂ := ((Real.sqrt (nsq v) : ℝ) : ℂ)⁻¹ • v with hχ
  have hvχ : v = ((Real.sqrt (nsq v) : ℝ) : ℂ) • χ := by
    rw [hχ, smul_smul, mul_inv_cancel₀ hs, one_smul]
  have hns : ‖((Real.sqrt (nsq v) : ℝ) : ℂ)⁻¹‖ ^ 2 = (nsq v)⁻¹ := by
    rw [norm_inv, inv_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs, Real.sq_sqrt hq.le]
  have hχ1 : nsq χ = 1 := by rw [hχ, nsq_smul, hns, inv_mul_cancel₀ hq.ne']
  have hover : 1 - ε / 2 ≤ ‖ip (smallState k ε) χ‖ ^ 2 := by
    have h1 : ip (smallState k ε) χ =
        ((Real.sqrt (nsq v) : ℝ) : ℂ)⁻¹ * ip (smallState k ε) v := by
      simp only [ip, hχ, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => by ring
    rw [h1, norm_mul, mul_pow, hns, inv_mul_eq_div, le_div_iff₀ hq]
    exact hgood'
  have hclose := amplitude_close (nsq_smallState hk1 hε0.le (by linarith)) hχ1 hε0.le hover
  have hc1 := abs_le.1 (hclose (binEnc k 1))
  have hc0 := abs_le.1 (hclose (binEnc k 0))
  have hse : 0 < Real.sqrt ε := Real.sqrt_pos.2 hε0
  rw [smallState_one hk1, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity)] at hc1
  rw [smallState_zero, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (Real.sqrt_nonneg _)] at hc0
  have h1 : Real.sqrt ε ≤ 1 / 4 := by
    rw [Real.sqrt_le_left (by norm_num)]
    linarith
  have h2 : 3 / 4 ≤ Real.sqrt (1 - 4 * ε) := Real.le_sqrt_of_sq_le (by linarith)
  have hA1 : Real.sqrt ε ≤ ‖χ (binEnc k 1)‖ := by linarith [hc1.1]
  have hA3 : ‖χ (binEnc k 1)‖ ≤ 3 * Real.sqrt ε := by linarith [hc1.2]
  have hA0 : 1 / 2 ≤ ‖χ (binEnc k 0)‖ := by linarith [hc0.1]
  exact ⟨nsq v, χ, hq, hχ1, hvχ, hover, hA1, hA3, hA0⟩

/-- **The chosen branch of a small rotation** (Section 10.4). Let `0 < ε ≤ 1/16`, let `U` be a
unitary that maps `|0ⁿ⟩` to `ψ_ε`, and let a circuit approximate `U` to diamond error `ε`. Some
branch `P` of the circuit, with the first `⌈log₂ N⌉` output qubits of the circuit as its output
(`wholePortion`) and of nonzero probability `q`, has a normalised output `χ` with squared overlap
at least `1 - ε/2` with `ψ_ε`; its amplitudes satisfy `√ε ≤ |χ₁| ≤ 3 √ε` and `|χ₀| ≥ 1/2`; and it has
`t ≥ (1/6) log₂ (1/ε) - (1/3) log₂ 6` Toffoli gates. -/
theorem rotation_branch {N : ℕ} (hN : 2 ≤ N) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 16)
    {U : Matrix (Fin N) (Fin N) ℂ} (hU : U ∈ unitaryGroup (Fin N) ℂ)
    (hU0 : ∀ i : Fin N, U i ⟨0, by omega⟩ = if (i : ℕ) = 0 then ((Real.sqrt (1 - 4 * ε) : ℝ) : ℂ)
      else if (i : ℕ) = 1 then ((2 * Real.sqrt ε : ℝ) : ℂ) else 0)
    (p : PaperCircuitGen24 N) (hw : p.WF) (hc : CliffordToffoli p.prog)
    (ha : p.Approximates U ε) :
    ∃ (P : Portion (Nat.clog 2 N) (Nat.clog 2 N)) (q : ℝ) (χ : Bits (Fin (Nat.clog 2 N)) → ℂ),
      P.tofCount ≤ p.tofCount ∧
      (∃ (ops : List BranchOp) (out : Fin p.n → ℕ) (hv : ValidOps (Finset.range p.n) ops)
          (hinj : Function.Injective out) (hout : ∀ i, out i ∈ after (Finset.range p.n) ops)
          (u : Bits (Wr (restG (after (Finset.range p.n) ops) out))),
        IsBranch (Finset.range p.n) p.prog ops out ∧
        P = wholePortion (Nat.clog_le_of_le_pow p.dim_le)
          (after_extra (Nat.clog_le_of_le_pow p.dim_le)) hv hinj hout u) ∧
      0 < q ∧ nsq χ = 1 ∧
      P.map *ᵥ Pi.single (fun _ => false) 1 = ((Real.sqrt q : ℝ) : ℂ) • χ ∧
      1 - ε / 2 ≤ ‖ip (smallState (Nat.clog 2 N) ε) χ‖ ^ 2 ∧
      Real.sqrt ε ≤ ‖χ (binEnc _ 1)‖ ∧ ‖χ (binEnc _ 1)‖ ≤ 3 * Real.sqrt ε ∧
      1 / 2 ≤ ‖χ (binEnc _ 0)‖ ∧
      1 / 6 * Real.logb 2 (1 / ε) - 1 / 3 * Real.logb 2 6 ≤ P.tofCount := by
  obtain ⟨K, hK, hK0, hgood⟩ := exists_good_branch_vector p hw hU ha
    (Pi.single ⟨0, by omega⟩ 1) (nsq_single_one _)
  obtain ⟨P, hP, hPb, hPK⟩ := exists_portion_of_kraus p hw hc hK
  obtain ⟨q, χ, hq, hχ1, hvχ, hover, hA1, hA3, hA0⟩ :=
    rotation_output hN hε0 hε1 hU0 (Nat.clog_pos (by norm_num) hN)
      (Nat.clog_le_of_le_pow p.dim_le) hK0 hgood hPK
  refine ⟨P, q, χ, hP, hPb, hq, hχ1, hvχ, hover, hA1, hA3, hA0, toffoli_of_ratio hε0 ?_⟩
  have hr := (branch_amplitude_ratio P rfl χ hχ1 hq hvχ (z := binEnc _ 1) (z' := binEnc _ 0)
    (norm_pos_iff.1 ((Real.sqrt_pos.2 hε0).trans_le hA1)) (norm_pos_iff.1 (by linarith))).1
  refine hr.trans ?_
  rw [div_le_iff₀ (by linarith)]
  nlinarith [Real.sqrt_nonneg ε]

/-- **The additive term for a small rotation**: a circuit that approximates to diamond error
`ε ≤ 1/16` a unitary with first column `ψ_ε` has at least
`(1/6) log₂ (1/ε) - (1/3) log₂ 6` Toffoli gates. -/
theorem rotation_toffoli_of_col {N : ℕ} (hN : 2 ≤ N) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 16)
    {U : Matrix (Fin N) (Fin N) ℂ} (hU : U ∈ unitaryGroup (Fin N) ℂ)
    (hU0 : ∀ i : Fin N, U i ⟨0, by omega⟩ = if (i : ℕ) = 0 then ((Real.sqrt (1 - 4 * ε) : ℝ) : ℂ)
      else if (i : ℕ) = 1 then ((2 * Real.sqrt ε : ℝ) : ℂ) else 0)
    (p : PaperCircuitGen24 N) (hw : p.WF) (he : p.Elem) (ha : p.Approximates U ε) :
    1 / 6 * Real.logb 2 (1 / ε) - 1 / 3 * Real.logb 2 6 ≤ p.tofCount := by
  obtain ⟨P, _, _, hP, -, -, -, -, -, -, -, -, ht⟩ :=
    rotation_branch hN hε0 hε1 hU hU0 p hw (cliffordToffoli_of_elem he) ha
  exact ht.trans (by exact_mod_cast hP)

/-- **The Toffoli count of the rotation of the last qubit** (Section 10.4): on `n + 1` qubits,
for `0 < ε ≤ 1/16`, every circuit approximating the rotation to diamond error `ε` has at least
`(1/6) log₂ (1/ε) - (1/3) log₂ 6` Toffoli gates. -/
theorem rotation_toffoli (n : ℕ) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 16)
    (p : PaperCircuitGen24 (2 ^ (n + 1))) (hw : p.WF) (he : p.Elem)
    (ha : p.Approximates (lastRotation n ε) ε) :
    1 / 6 * Real.logb 2 (1 / ε) - 1 / 3 * Real.logb 2 6 ≤ p.tofCount :=
  rotation_toffoli_of_col (by rw [pow_succ]; have := Nat.one_le_two_pow (n := n); omega) hε0 hε1
    (lastRotation_mem n hε0.le (by linarith)) (lastRotation_col n ε) p hw he ha

end Graded.Paper.Stabiliser
