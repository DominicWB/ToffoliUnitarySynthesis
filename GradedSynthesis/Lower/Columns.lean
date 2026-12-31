import GradedSynthesis.Lower.GoodRay
import GradedSynthesis.Lower.Family

/-!
# What one ray says about the target

A ray `P` (the normalised output of a branch up to phase, `AdaptiveCircuit.rayOf`) serves the
unitary `U` if its *score* `N ⟨φ_U, P φ_U⟩` is at least `(1 − ε/2) N`, where `φ_U` is the ideal
output on the maximally entangled input (`exists_good_ray`: every approximating circuit has a ray
serving its target).

* `score_rayOf`: the score of the ray of `K` is `|⟨J U, K⟩_F|² / ‖K‖_F²`.
* `col_sum_ge` (**the column condition**): if `|⟨J U, K⟩_F|² ≥ c ‖K‖_F²`, then
  `∑_j |⟨u_j, w_j⟩|² ≥ c`, where `u_j` are the columns of `U` and the targets `w_j` (the columns of
  `K` restricted to the image of `J` and divided by the column norms of `K`) depend only on `K`
  and have norm at most one (Cauchy–Schwarz over the columns).
* `card_good_cols`: with `c = (1 − ε/2) N`, at least half of the columns satisfy
  `|⟨u_j, w_j⟩|² ≥ 1 − ε`.
* `trace_ge_of_common` (**one ray serves only nearby unitaries**): if one ray serves `U` and `U'`,
  then `|tr (Uᴴ U')| ≥ N (1 − ε)` (`two_overlap`).
* `card_le_of_fibers`: a map from a finite set into `S` whose fibres have at most `B` points
  shows `|L| ≤ |S| B`.
-/

open Matrix

namespace Graded

namespace Lower

/-- The score `N ⟨φ_U, P φ_U⟩` of a ray `P` on `n` data qubits for the target `U`. -/
noncomputable def score {N : ℕ}
    (s : Σ n : ℕ, Matrix (Bits (Fin n) × Fin N) (Bits (Fin n) × Fin N) ℂ)
    (U : Matrix (Fin N) (Fin N) ℂ) : ℝ :=
  (∑ p, ∑ q, star (vecOf (Jn s.1 N * U) p) * s.2 p q * vecOf (Jn s.1 N * U) q).re

lemma score_rayOf {n N : ℕ} (K : Matrix (Bits (Fin n)) (Fin N) ℂ)
    (U : Matrix (Fin N) (Fin N) ℂ) :
    score ⟨n, AdaptiveCircuit.rayOf K⟩ U = ‖frobIP (Jn n N * U) K‖ ^ 2 / fnsq K := by
  unfold score
  simp only [AdaptiveCircuit.rayOf, Matrix.of_apply]
  set A := vecOf (Jn n N * U)
  have hf : ((∑ x, ∑ j, ‖K x j‖ ^ 2 : ℝ) : ℂ) = (fnsq K : ℂ) := rfl
  rw [hf]
  have h1 : (∑ p, ∑ q, star (A p) * (K p.1 p.2 * star (K q.1 q.2) / (fnsq K : ℂ)) * A q) =
      (ip A (vecOf K) * star (ip A (vecOf K))) / (fnsq K : ℂ) := by
    rw [star_ip, ip, ip, Finset.sum_mul_sum, Finset.sum_div]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun q _ => ?_
    simp only [vecOf]
    ring
  rw [h1, ip_vecOf, Complex.star_def, Complex.mul_conj', ← Complex.ofReal_pow,
    ← Complex.ofReal_div, Complex.ofReal_re]

/-- A good ray: every approximating circuit has a ray whose score is at least `(1 − ε/2) N`. -/
theorem exists_good_ray {N : ℕ} (hN : 0 < N) (a : AdaptiveCircuit N)
    {U : Matrix (Fin N) (Fin N) ℂ} (hU : U ∈ Matrix.unitaryGroup (Fin N) ℂ) {ε : ℝ}
    (h : a.Approximates U ε) : ∃ s ∈ a.rays, (1 - ε / 2) * N ≤ score s U := by
  obtain ⟨i, v, hK, hgood⟩ := exists_good_branch hN a hU h
  refine ⟨⟨a.n, AdaptiveCircuit.rayOf (a.branch i v)⟩, ⟨i, v, hK, rfl⟩, ?_⟩
  rw [score_rayOf, le_div_iff₀ (fnsq_pos hK)]
  exact hgood

/-- The score of the ray of a nonzero `K` bounds the overlap of `K` with `J U`. -/
lemma frob_of_score {n N : ℕ} {K : Matrix (Bits (Fin n)) (Fin N) ℂ} (hK : K ≠ 0)
    {U : Matrix (Fin N) (Fin N) ℂ} {c : ℝ} (h : c ≤ score ⟨n, AdaptiveCircuit.rayOf K⟩ U) :
    c * fnsq K ≤ ‖frobIP (Jn n N * U) K‖ ^ 2 := by
  rw [score_rayOf, le_div_iff₀ (fnsq_pos hK)] at h
  exact h

/-! ### The column condition -/

/-- The column norms of `K`. -/
noncomputable def colNorm {α : Type*} [Fintype α] {N : ℕ} (K : Matrix α (Fin N) ℂ)
    (j : Fin N) : ℝ :=
  Real.sqrt (∑ x, ‖K x j‖ ^ 2)

/-- The column targets of `K`: column `j` of `Jᴴ K`, divided by the norm of column `j` of `K`. -/
noncomputable def colTarget {n N : ℕ} (K : Matrix (Bits (Fin n)) (Fin N) ℂ) (j : Fin N) :
    Fin N → ℂ :=
  fun i => K (binEnc n i) j / (colNorm K j : ℂ)

lemma sum_binEnc_le {n N : ℕ} (hN : N ≤ 2 ^ n) (f : Bits (Fin n) → ℝ) (hf : ∀ x, 0 ≤ f x) :
    ∑ i : Fin N, f (binEnc n i) ≤ ∑ x, f x := by
  classical
  have hinj := binEnc_injective' hN
  rw [← Finset.sum_image (f := f) (fun i _ j _ h => hinj h)]
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun x _ _ => hf x

lemma nsq_colTarget_le {n N : ℕ} (hN : N ≤ 2 ^ n) (K : Matrix (Bits (Fin n)) (Fin N) ℂ)
    (j : Fin N) : nsq (colTarget K j) ≤ 1 := by
  have hs : (colNorm K j) ^ 2 = ∑ x, ‖K x j‖ ^ 2 :=
    Real.sq_sqrt (Finset.sum_nonneg fun x _ => by positivity)
  unfold nsq colTarget
  simp only [norm_div, Complex.norm_real, Real.norm_eq_abs, div_pow, sq_abs]
  rw [← Finset.sum_div]
  rcases (sq_nonneg (colNorm K j)).lt_or_eq with hpos | hzero
  · rw [div_le_one hpos, hs]
    exact sum_binEnc_le hN (fun x => ‖K x j‖ ^ 2) fun x => by positivity
  · rw [← hzero, div_zero]; exact zero_le_one

/-- `K (bin i) j = ‖K_{·j}‖ · (colTarget K j) i`. -/
lemma entry_eq_colNorm_mul {n N : ℕ} (K : Matrix (Bits (Fin n)) (Fin N) ℂ) (j : Fin N)
    (i : Fin N) : K (binEnc n i) j = (colNorm K j : ℂ) * colTarget K j i := by
  unfold colTarget
  by_cases h0 : colNorm K j = 0
  · have hs : ∑ x, ‖K x j‖ ^ 2 = 0 := by
      have := Real.sq_sqrt (Finset.sum_nonneg fun x (_ : x ∈ Finset.univ) =>
        (by positivity : (0 : ℝ) ≤ ‖K x j‖ ^ 2))
      rw [← this]
      unfold colNorm at h0
      rw [h0]; ring
    have hx := (Finset.sum_eq_zero_iff_of_nonneg (fun x _ => by positivity)).1 hs (binEnc n i)
      (Finset.mem_univ _)
    have : K (binEnc n i) j = 0 := by simpa using hx
    rw [this, h0]; simp
  · have : (colNorm K j : ℂ) ≠ 0 := by exact_mod_cast h0
    field_simp

lemma sum_colNorm_sq {α : Type*} [Fintype α] {N : ℕ} (K : Matrix α (Fin N) ℂ) :
    ∑ j, colNorm K j ^ 2 = fnsq K := by
  unfold colNorm fnsq
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun j _ => Real.sq_sqrt (Finset.sum_nonneg fun x _ => by positivity)

/-- `⟨J U, K⟩_F = ∑_j ‖K_{·j}‖ ⟨u_j, w_j⟩`. -/
lemma frobIP_Jn_eq {n N : ℕ} (K : Matrix (Bits (Fin n)) (Fin N) ℂ)
    (U : Matrix (Fin N) (Fin N) ℂ) :
    frobIP (Jn n N * U) K = ∑ j, (colNorm K j : ℂ) * colIP U j (colTarget K j) := by
  classical
  unfold frobIP colIP ip
  simp only [Jn, bemb_mul_apply]
  have h1 : ∀ (x : Bits (Fin n)) (j : Fin N),
      star (∑ i : Fin N, if x = binEnc n i then U i j else 0) * K x j =
        ∑ i : Fin N, if x = binEnc n i then star (U i j) * K x j else 0 := by
    intro x j
    rw [star_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    split_ifs <;> simp
  simp only [h1]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_ite_eq', if_pos (Finset.mem_univ _), entry_eq_colNorm_mul K j i]
  ring

/-- **The column condition.** If `|⟨J U, K⟩_F|² ≥ c ‖K‖_F²` with `K ≠ 0`, then the columns of
`U` satisfy `∑_j |⟨u_j, w_j⟩|² ≥ c` for the targets `w_j = colTarget K j`. -/
theorem col_sum_ge {n N : ℕ} {K : Matrix (Bits (Fin n)) (Fin N) ℂ} (hK : K ≠ 0)
    {U : Matrix (Fin N) (Fin N) ℂ} {c : ℝ} (h : c * fnsq K ≤ ‖frobIP (Jn n N * U) K‖ ^ 2) :
    c ≤ ∑ j, ‖colIP U j (colTarget K j)‖ ^ 2 := by
  have hpos := fnsq_pos hK
  have hcs : ‖frobIP (Jn n N * U) K‖ ^ 2 ≤
      fnsq K * ∑ j, ‖colIP U j (colTarget K j)‖ ^ 2 := by
    rw [frobIP_Jn_eq]
    have h1 : ‖∑ j, (colNorm K j : ℂ) * colIP U j (colTarget K j)‖ ≤
        ∑ j, colNorm K j * ‖colIP U j (colTarget K j)‖ := by
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => ?_)
      have hc0 : 0 ≤ colNorm K j := Real.sqrt_nonneg _
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hc0]
    have h2 := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (colNorm K)
      (fun j => ‖colIP U j (colTarget K j)‖)
    rw [sum_colNorm_sq] at h2
    calc ‖∑ j, (colNorm K j : ℂ) * colIP U j (colTarget K j)‖ ^ 2
        ≤ (∑ j, colNorm K j * ‖colIP U j (colTarget K j)‖) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) h1 2
      _ ≤ _ := h2
  have := h.trans hcs
  rw [mul_comm c] at this
  exact le_of_mul_le_mul_left this hpos

/-- **Half of the columns are good.** If `∑_j x_j ≥ (1 − ε/2) N` with `x_j ≤ 1` and `ε > 0`, at
least half of the `x_j` are at least `1 − ε`. -/
lemma card_good_cols {N : ℕ} (x : Fin N → ℝ) (hx : ∀ j, x j ≤ 1) {ε : ℝ} (hε : 0 < ε)
    (h : (1 - ε / 2) * N ≤ ∑ j, x j) :
    N ≤ 2 * (Finset.univ.filter fun j => 1 - ε ≤ x j).card := by
  classical
  set G := Finset.univ.filter fun j => 1 - ε ≤ x j
  have hle : ∑ j, x j ≤ ∑ j, (if 1 - ε ≤ x j then (1 : ℝ) else 1 - ε) := by
    refine Finset.sum_le_sum fun j _ => ?_
    split_ifs with hj
    · exact hx j
    · push Not at hj; exact hj.le
  rw [Finset.sum_ite, Finset.sum_const, Finset.sum_const, nsmul_eq_mul, nsmul_eq_mul,
    mul_one] at hle
  have hc : ((Finset.univ.filter fun j => ¬ 1 - ε ≤ x j).card : ℝ) = N - G.card := by
    have := Finset.card_filter_add_card_filter_not (s := Finset.univ)
      (fun j : Fin N => 1 - ε ≤ x j)
    rw [Finset.card_univ, Fintype.card_fin] at this
    have : ((Finset.univ.filter fun j => ¬ 1 - ε ≤ x j).card : ℝ) + G.card = N := by
      rw [add_comm]; exact_mod_cast this
    linarith
  rw [hc] at hle
  have : (N : ℝ) ≤ 2 * G.card := by nlinarith
  exact_mod_cast this

/-! ### One ray serves only nearby unitaries -/

lemma norm_frobIP_comm {α β : Type*} [Fintype α] [Fintype β] (A B : Matrix α β ℂ) :
    ‖frobIP A B‖ = ‖frobIP B A‖ := by
  rw [← ip_vecOf, ← ip_vecOf, norm_ip_comm]

lemma ip_scale {ι : Type*} [Fintype ι] (c d : ℂ) (u w : ι → ℂ) :
    ip (fun p => c * u p) (fun p => d * w p) = star c * d * ip u w := by
  simp only [ip, star_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun p _ => by ring

lemma nsq_scale {ι : Type*} [Fintype ι] (c : ℝ) (u : ι → ℂ) :
    nsq (fun p => (c : ℂ) * u p) = c ^ 2 * nsq u := by
  simp only [nsq, norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs,
    Finset.mul_sum]

/-- **One ray serves only nearby unitaries.** If the ray of `K` serves both `U` and `U'` at level
`ε`, then `|tr (Uᴴ U')| ≥ N (1 − ε)`. -/
theorem trace_ge_of_common {n N : ℕ} (hN : N ≤ 2 ^ n) (hN0 : 0 < N)
    {K : Matrix (Bits (Fin n)) (Fin N) ℂ} (hK : K ≠ 0) {U U' : Matrix (Fin N) (Fin N) ℂ}
    (hU : U ∈ Matrix.unitaryGroup (Fin N) ℂ) (hU' : U' ∈ Matrix.unitaryGroup (Fin N) ℂ)
    {ε : ℝ} (hε : 0 ≤ ε)
    (h1 : (1 - ε / 2) * N * fnsq K ≤ ‖frobIP (Jn n N * U) K‖ ^ 2)
    (h2 : (1 - ε / 2) * N * fnsq K ≤ ‖frobIP (Jn n N * U') K‖ ^ 2) :
    N * (1 - ε) ≤ ‖(Uᴴ * U').trace‖ := by
  have hNr : (0 : ℝ) < N := Nat.cast_pos.2 hN0
  have hf := fnsq_pos hK
  set t : ℝ := (Real.sqrt (fnsq K))⁻¹ with ht
  have ht2 : t ^ 2 = 1 / fnsq K := by
    rw [ht, inv_pow, Real.sq_sqrt hf.le, one_div]
  set ψ := fun p => (t : ℂ) * vecOf K p
  have hψ : nsq ψ = 1 := by
    rw [nsq_scale, nsq_vecOf, ht2, div_mul_cancel₀ _ hf.ne']
  have hunit : ∀ V : Matrix (Fin N) (Fin N) ℂ, V ∈ Matrix.unitaryGroup (Fin N) ℂ →
      nsq (outVec (Jn n N * V)) = 1 := by
    intro V hV
    rw [nsq_outVec, fnsq_Jn_mul hN hV, div_self hNr.ne']
  have hov : ∀ V : Matrix (Fin N) (Fin N) ℂ,
      (1 - ε / 2) * N * fnsq K ≤ ‖frobIP (Jn n N * V) K‖ ^ 2 →
      1 - ε / 2 ≤ ‖ip ψ (outVec (Jn n N * V))‖ ^ 2 := by
    intro V hV
    have e1 : ip ψ (outVec (Jn n N * V)) = star (t : ℂ) * (sN N : ℂ) *
        ip (vecOf K) (vecOf (Jn n N * V)) := ip_scale _ _ _ _
    rw [e1, ip_vecOf, norm_mul, norm_mul, norm_star, Complex.norm_real, Complex.norm_real,
      Real.norm_eq_abs, Real.norm_eq_abs, mul_pow, mul_pow, sq_abs, sq_abs, ht2, sN_sq,
      norm_frobIP_comm]
    rw [show 1 / fnsq K * (1 / (N : ℝ)) * ‖frobIP (Jn n N * V) K‖ ^ 2 =
      ‖frobIP (Jn n N * V) K‖ ^ 2 / (N * fnsq K) by field_simp]
    rw [le_div_iff₀ (by positivity)]
    linarith
  have hδ : (0 : ℝ) ≤ ε / 2 := by linarith
  have key := two_overlap_ip (hunit U hU) (hunit U' hU') hψ hδ (hov U h1) (hov U' h2)
  rw [ip_outVec, frobIP_eq_trace, conjTranspose_mul, Matrix.mul_assoc,
    ← Matrix.mul_assoc (Jn n N)ᴴ, Jn_isometry hN, Matrix.one_mul, norm_div,
    Complex.norm_natCast] at key
  rw [le_div_iff₀ hNr] at key
  linarith

/-! ### Counting through fibres -/

/-- If every point of a finite type is mapped into `S` and every fibre has at most `B` points,
then the type has at most `|S| B` points. -/
lemma card_le_of_fibers {L σ : Type*} [Fintype L] [DecidableEq σ] (S : Finset σ) (g : L → σ)
    (hg : ∀ l, g l ∈ S) {B : ℝ} (hB0 : 0 ≤ B)
    (hB : ∀ l₀, ((Finset.univ.filter fun l => g l = g l₀).card : ℝ) ≤ B) :
    (Fintype.card L : ℝ) ≤ S.card * B := by
  classical
  have h := Finset.card_eq_sum_card_fiberwise (f := g) (s := Finset.univ) (t := S)
    (fun l _ => hg l)
  rw [Finset.card_univ] at h
  rw [h]
  push_cast
  calc ∑ s ∈ S, ((Finset.univ.filter fun l => g l = s).card : ℝ) ≤ ∑ _s ∈ S, B := by
        refine Finset.sum_le_sum fun s _ => ?_
        rcases (Finset.univ.filter fun l => g l = s).eq_empty_or_nonempty with he | ⟨l₀, hl₀⟩
        · rw [he, Finset.card_empty, Nat.cast_zero]; exact hB0
        · have hs : g l₀ = s := (Finset.mem_filter.1 hl₀).2
          rw [← hs]; exact hB l₀
    _ = S.card * B := by rw [Finset.sum_const, nsmul_eq_mul]

end Lower

end Graded
