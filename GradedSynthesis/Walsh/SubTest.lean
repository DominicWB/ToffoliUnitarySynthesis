import GradedSynthesis.Walsh.VecTest
import GradedSynthesis.Sec3.Spectral

/-!
# The subspace statistic as a bilinear form (Appendix A)

For a coordinate set `S`, a Hermitian projection `T` and `Y = P_S V T`, the statistic
`trStat S T n V = ‖Z^n‖_F²` of `Z = Y Y^† = P_S V T V^† P_S` lies between `‖Y‖^{4n}` and
`|S| ‖Y‖^{4n}` (`norm_pow_le_trStat`, `trStat_le`). It equals `Tr Z^{2n}`, the cyclic sum
`Σ_k Π_c Z_{k_c k_{c+1}}` (`trace_pow_eq_cyc`), and for a real `V` the bilinear form
`⟨w, V^{⊗4n} v⟩` with the cyclic output weights `testWc` and the input `testV T`
(`trStat_eq_bilin`). With `‖w‖² = |S|^{2n}` and `‖v‖² = ‖T‖_F^{4n}`, the moment comparison (A6)
transfers its average from the Haar measure to the words (A4) (`walsh_trStat_transfer`).
-/

open Matrix
open scoped Matrix.Norms.L2Operator

set_option linter.unusedSectionVars false

namespace Graded

namespace Walsh

/-! ### Powers of a Hermitian matrix -/

section Herm

variable {X : Type} [Fintype X] [DecidableEq X]

/-- `‖Z^r‖ = ‖Z‖^r` for Hermitian `Z` and `r ≥ 1`. -/
lemma norm_pow_herm {Z : Matrix X X ℂ} (hZ : Zᴴ = Z) {r : ℕ} (hr : 0 < r) :
    ‖Z ^ r‖ = ‖Z‖ ^ r := by
  apply le_antisymm (norm_pow_le' Z hr)
  rcases (norm_nonneg Z).lt_or_eq with hpos | hzero
  · have h1 := Sec3.norm_pow_two_pow hZ r
    have hle : r ≤ 2 ^ r := (Nat.lt_two_pow_self).le
    have h2 : ‖Z ^ 2 ^ r‖ ≤ ‖Z ^ r‖ * ‖Z‖ ^ (2 ^ r - r) := by
      have e : Z ^ 2 ^ r = Z ^ r * Z ^ (2 ^ r - r) := by
        rw [← pow_add, Nat.add_sub_cancel' hle]
      rw [e]
      refine (norm_mul_le _ _).trans ?_
      rcases (Nat.eq_zero_or_pos (2 ^ r - r)) with h0 | h0
      · rw [h0, pow_zero, pow_zero]
        exact mul_le_mul_of_nonneg_left (by
          by_cases hX : IsEmpty X
          · simp [Subsingleton.elim (1 : Matrix X X ℂ) 0]
          · rw [not_isEmpty_iff] at hX; simp) (norm_nonneg _)
      · exact mul_le_mul_of_nonneg_left (norm_pow_le' Z h0) (norm_nonneg _)
    rw [h1] at h2
    have h3 : ‖Z‖ ^ 2 ^ r = ‖Z‖ ^ r * ‖Z‖ ^ (2 ^ r - r) := by
      rw [← pow_add, Nat.add_sub_cancel' hle]
    rw [h3] at h2
    exact le_of_mul_le_mul_right h2 (pow_pos hpos _)
  · rw [← hzero, zero_pow hr.ne']
    exact norm_nonneg _

end Herm

/-! ### The statistic -/

section Stat

variable {X : Type} [Fintype X] [DecidableEq X]

/-- `trStat S T n V = ‖Z^n‖_F²` with `Z = P_S V T V^† P_S`. -/
noncomputable def trStat (S : Finset X) (T : Matrix X X ℂ) (n : ℕ) (V : Matrix X X ℂ) : ℝ :=
  fnorm (Sec3.zstat S T V ^ n) ^ 2

lemma zstat_herm (S : Finset X) {T : Matrix X X ℂ} (hTh : Tᴴ = T) (V : Matrix X X ℂ) :
    (Sec3.zstat S T V)ᴴ = Sec3.zstat S T V := by
  simp only [Sec3.zstat, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, hTh,
    Sec3.dproj_conjTranspose, Matrix.mul_assoc]

/-- `‖P_S V T‖^{4n} ≤ trStat`. -/
theorem norm_pow_le_trStat (S : Finset X) {T : Matrix X X ℂ} (hT : T * T = T) (hTh : Tᴴ = T)
    (V : Matrix X X ℂ) {n : ℕ} (hn : 0 < n) :
    ‖Sec3.dproj S * V * T‖ ^ (4 * n) ≤ trStat S T n V := by
  have hZ : Sec3.zstat S T V = (Sec3.dproj S * V * T) * (Sec3.dproj S * V * T)ᴴ :=
    Sec3.zstat_eq S hT hTh V
  have hnZ : ‖Sec3.zstat S T V‖ = ‖Sec3.dproj S * V * T‖ ^ 2 := by
    rw [hZ, norm_mul_conjTranspose_self, sq]
  have h1 : ‖Sec3.zstat S T V ^ n‖ = ‖Sec3.dproj S * V * T‖ ^ (2 * n) := by
    rw [norm_pow_herm (zstat_herm S hTh V) hn, hnZ, ← pow_mul]
  unfold trStat
  calc ‖Sec3.dproj S * V * T‖ ^ (4 * n) = ‖Sec3.zstat S T V ^ n‖ ^ 2 := by
        rw [h1, ← pow_mul]; ring_nf
    _ ≤ fnorm (Sec3.zstat S T V ^ n) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) (Net.norm_le_fnorm _) 2

/-- `trStat ≤ |S| ‖P_S V T‖^{4n}`. -/
theorem trStat_le (S : Finset X) {T : Matrix X X ℂ} (hT : T * T = T) (hTh : Tᴴ = T)
    (V : Matrix X X ℂ) {n : ℕ} (hn : 0 < n) :
    trStat S T n V ≤ S.card * ‖Sec3.dproj S * V * T‖ ^ (4 * n) := by
  have hZ : Sec3.zstat S T V = (Sec3.dproj S * V * T) * (Sec3.dproj S * V * T)ᴴ :=
    Sec3.zstat_eq S hT hTh V
  have hnZ : ‖Sec3.zstat S T V‖ = ‖Sec3.dproj S * V * T‖ ^ 2 := by
    rw [hZ, norm_mul_conjTranspose_self, sq]
  have h1 : ‖Sec3.zstat S T V ^ n‖ = ‖Sec3.dproj S * V * T‖ ^ (2 * n) := by
    rw [norm_pow_herm (zstat_herm S hTh V) hn, hnZ, ← pow_mul]
  have hrows : ∀ i ∉ S, ∀ j, (Sec3.zstat S T V ^ n) i j = 0 := by
    intro i hi j
    obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
    rw [pow_succ', Sec3.zstat, Matrix.mul_assoc, Matrix.mul_assoc, Matrix.mul_assoc,
      Matrix.mul_assoc]
    simp [Sec3.dproj, Matrix.diagonal_mul, hi]
  unfold trStat
  calc fnorm (Sec3.zstat S T V ^ n) ^ 2 ≤ S.card * ‖Sec3.zstat S T V ^ n‖ ^ 2 :=
        Sec3.fnorm_sq_le_rows S _ hrows
    _ = S.card * ‖Sec3.dproj S * V * T‖ ^ (4 * n) := by
        rw [h1, ← pow_mul]; ring_nf

end Stat

/-! ### Traces of powers as cyclic sums -/

section Cyc

variable {I : Type} [Fintype I] [DecidableEq I]

/-- **Paths**: `(H^{m+1})_{ab} = Σ_p Π_c H_{(a,p)_c, (p,b)_c}`. -/
lemma pow_succ_apply_eq_sum (H : Matrix I I ℂ) : ∀ (m : ℕ) (a b : I),
    (H ^ (m + 1)) a b = ∑ p : Fin m → I, ∏ c : Fin (m + 1),
      H ((Fin.cons a p : Fin (m + 1) → I) c) ((Fin.snoc p b : Fin (m + 1) → I) c)
  | 0, a, b => by
    simp [Fin.snoc]
  | m + 1, a, b => by
    rw [pow_succ, Matrix.mul_apply]
    simp_rw [pow_succ_apply_eq_sum H m a, Finset.sum_mul]
    symm
    rw [← (Fin.snocEquiv fun _ => I).sum_comp, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun p _ => ?_
    have e : (Fin.snocEquiv fun _ => I) (j, p) = (Fin.snoc p j : Fin (m + 1) → I) :=
      funext fun c => rfl
    rw [e, Fin.prod_univ_castSucc]
    simp only [Fin.cons_snoc_eq_snoc_cons, Fin.snoc_castSucc, Fin.snoc_last]

lemma snoc_eq_cons_rotate {m : ℕ} (a : I) (p : Fin m → I) (c : Fin (m + 1)) :
    (Fin.snoc p a : Fin (m + 1) → I) c = (Fin.cons a p : Fin (m + 1) → I) (finRotate (m + 1) c) := by
  induction c using Fin.lastCases with
  | last => rw [Fin.snoc_last, finRotate_last, Fin.cons_zero]
  | cast c =>
    rw [Fin.snoc_castSucc, finRotate_apply, Fin.coeSucc_eq_succ, Fin.cons_succ]

/-- **The trace of a power as a cyclic sum**: `Tr H^{m+1} = Σ_k Π_c H_{k_c, k_{c+1}}`. -/
theorem trace_pow_eq_cyc (H : Matrix I I ℂ) (m : ℕ) :
    Matrix.trace (H ^ (m + 1)) =
      ∑ k : Fin (m + 1) → I, ∏ c, H (k c) (k (finRotate (m + 1) c)) := by
  simp only [Matrix.trace, Matrix.diag]
  simp_rw [pow_succ_apply_eq_sum H m]
  rw [← (Fin.consEquiv fun _ => I).sum_comp, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun p _ => ?_
  simp only [Fin.consEquiv_apply]
  exact Finset.prod_congr rfl fun c _ => by rw [snoc_eq_cons_rotate]

end Cyc

/-! ### The cyclic output weights -/

section CycW

variable {I : Type} [Fintype I] [DecidableEq I] {t : ℕ}

/-- The cyclic output weights: `w(K) = Π_c 1_S(K_c)` if `K_{t+c} = K_{c+1}` for all `c`,
else `0`. -/
def testWc (t : ℕ) (S : Finset I) (K : Fin (2 * t) → I) : ℂ :=
  if (∀ c : Fin t, K (eT t (.inr c)) = K (eT t (.inl (finRotate t c)))) then
    ∏ c : Fin t, (if K (eT t (.inl c)) ∈ S then 1 else 0) else 0

lemma testWc_joinT (S : Finset I) (k₁ k₂ : Fin t → I) :
    testWc t S (joinT k₁ k₂) =
      if k₂ = k₁ ∘ finRotate t then ∏ c, (if k₁ c ∈ S then (1 : ℂ) else 0) else 0 := by
  simp only [testWc, joinT_inl, joinT_inr]
  congr 1
  exact propext ⟨fun h => funext h, fun h c => congrFun h c⟩

/-- **The cyclic bilinear form.** -/
theorem bilin_testWc_testV (S : Finset I) (X : I → I → ℂ) (V : Matrix I I ℂ) :
    testWc t S ⬝ᵥ (tensPow (2 * t) V *ᵥ testV t X) =
      ∑ k : Fin t → I, ∏ c, ((if k c ∈ S then 1 else 0) *
        ∑ α, ∑ β, V (k c) α * V (k (finRotate t c)) β * X α β) := by
  simp only [dotProduct, Matrix.mulVec, tensPow, Matrix.of_apply]
  rw [sum_two_mul]
  simp_rw [testWc_joinT]
  simp only [ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [sum_two_mul]
  simp_rw [testV_joinT, prod_two_mul, joinT_inl, joinT_inr]
  have : ∀ a b : Fin t → I, (∏ l, V (k l) (a l)) * (∏ l, V ((k ∘ finRotate t) l) (b l)) *
      ∏ l, X (a l) (b l) = ∏ l, (V (k l) (a l) * V (k (finRotate t l)) (b l) * X (a l) (b l)) := by
    intro a b; rw [← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]; rfl
  simp_rw [this]
  rw [sum_sum_prod_eq_prod (fun l α β => V (k l) α * V (k (finRotate t l)) β * X α β),
    ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun c _ => ?_
  split_ifs <;> ring

lemma nsq_testWc (S : Finset I) : nsq (testWc t S) = (S.card : ℝ) ^ t := by
  unfold nsq
  rw [sum_two_mul]
  simp_rw [testWc_joinT]
  have e : ∀ k₁ : Fin t → I, ∑ k₂ : Fin t → I,
      Complex.normSq (if k₂ = k₁ ∘ finRotate t then ∏ c, (if k₁ c ∈ S then (1 : ℂ) else 0)
        else 0) = ∏ c, (if k₁ c ∈ S then (1 : ℝ) else 0) := by
    intro k₁
    rw [Finset.sum_eq_single (k₁ ∘ finRotate t) (fun k₂ _ h => by rw [if_neg h, map_zero])
      (fun h => absurd (Finset.mem_univ _) h), if_pos rfl, map_prod]
    refine Finset.prod_congr rfl fun c _ => ?_
    split_ifs <;> simp
  simp_rw [e]
  rw [sum_prod_eq_pow (M := ℝ) (fun κ => if κ ∈ S then (1 : ℝ) else 0)]
  simp

end CycW

/-! ### The statistic as a bilinear form, and its transfer -/

section Transfer

variable {I : Type} [Fintype I] [DecidableEq I]

lemma fnorm_sq_eq_trace (A : Matrix I I ℂ) : ((fnorm A ^ 2 : ℝ) : ℂ) = Matrix.trace (Aᴴ * A) := by
  rw [fnorm_sq]
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.conjTranspose_apply]
  push_cast
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
  rw [Complex.star_def, mul_comm, Complex.mul_conj']

/-- **`trStat` as a cyclic bilinear form**, for a real matrix `V` and a Hermitian `T`. -/
theorem trStat_eq_bilin (S : Finset I) {T : Matrix I I ℂ} (hTh : Tᴴ = T) {V : Matrix I I ℂ}
    (hre : ∀ a b, (V a b).im = 0) {n : ℕ} (hn : 0 < n) :
    ((trStat S T n V : ℝ) : ℂ) =
      testWc (2 * n) S ⬝ᵥ (tensPow (2 * (2 * n)) V *ᵥ testV (2 * n) (fun α β => T α β)) := by
  have hH : (Sec3.zstat S T V ^ n)ᴴ = Sec3.zstat S T V ^ n := by
    rw [Matrix.conjTranspose_pow, zstat_herm S hTh V]
  have h1 : ((trStat S T n V : ℝ) : ℂ) = Matrix.trace (Sec3.zstat S T V ^ ((2 * n - 1) + 1)) := by
    unfold trStat
    rw [fnorm_sq_eq_trace, hH, ← pow_add, show 2 * n - 1 + 1 = n + n by omega]
  rw [h1, trace_pow_eq_cyc, bilin_testWc_testV]
  have hm : 2 * n - 1 + 1 = 2 * n := by omega
  rw [hm]
  refine Finset.sum_congr rfl fun k _ => ?_
  have hV : ∀ a b, (starRingEnd ℂ) (V a b) = V a b := fun a b => by
    apply Complex.ext <;> simp [hre]
  have hG : ∀ i j, (V * T * Vᴴ) i j = ∑ α, ∑ β, V i α * V j β * T α β := by
    intro i j
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Complex.star_def, hV,
      Finset.sum_mul]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun β _ => Finset.sum_congr rfl fun α _ => by ring
  simp only [Sec3.zstat_eq_mask, Matrix.of_apply, ite_mul, one_mul, zero_mul, hG]
  rw [Finset.prod_ite_zero, Finset.prod_ite_zero]
  congr 1
  apply propext
  constructor
  · intro h c hc; exact (h c hc).1
  · intro h c hc
    exact ⟨h c hc, h _ (Finset.mem_univ _)⟩

/-- **Transfer of the subspace statistic**: for `t = 2n`, `(4t²)^8 ≤ 2^q`, a Hermitian `T` and any
Haar measure `μ`, the average of `trStat` under the words (A4) is within
`√(|S|^t) z^{-3t} √(‖T‖_F^{2t})` of its Haar average. -/
theorem walsh_trStat_transfer {q : ℕ} (hq : q ≠ 0) {n : ℕ} (hn0 : 0 < n)
    (hz : (4 * ((2 * n : ℕ) : ℝ) ^ 2) ^ 8 ≤ (2 : ℝ) ^ q) (S : Finset (Bits (Fin q)))
    {T : Matrix (Bits (Fin q)) (Bits (Fin q)) ℂ} (hTh : Tᴴ = T)
    (μ : MeasureTheory.Measure (OGrp (Bits (Fin q)))) (hμ : IsOHaar μ) :
    (bitsLaw (seedLen (8 * (2 * n)) (2 * (2 * n)) q)).E
        (fun ω => trStat S T n (walshWord q hq (2 * n) ω)) ≤
      ∫ O, trStat S T n (cplx O) ∂μ +
        Real.sqrt ((S.card : ℝ) ^ (2 * n)) * (((2 : ℝ) ^ q) ^ (2 * n))⁻¹ ^ 3 *
          Real.sqrt ((fnorm T ^ 2) ^ (2 * n)) := by
  haveI := hμ.prob
  set t := 2 * n with ht
  set w := testWc t S
  set v := testV t (fun α β => T α β)
  have hword : ∀ ω, ((trStat S T n (walshWord q hq t ω) : ℝ) : ℂ) =
      w ⬝ᵥ (tensPow (2 * t) (walshWord q hq t ω) *ᵥ v) := fun ω =>
    trStat_eq_bilin S hTh (walshWord_real hq t ω) hn0
  have hE : (((bitsLaw (seedLen (8 * t) (2 * t) q)).E
      (fun ω => trStat S T n (walshWord q hq t ω)) : ℝ) : ℂ) =
      w ⬝ᵥ (basisMoment hq t *ᵥ v) := by
    rw [basisMoment, ← EC_dot_mulVec]
    have e : (fun ω => w ⬝ᵥ (tensPow (2 * t) (walshWord q hq t ω) *ᵥ v)) =
        fun ω => ((trStat S T n (walshWord q hq t ω) : ℝ) : ℂ) :=
      funext fun ω => (hword ω).symm
    rw [e]
    simp only [FinLaw.E, FinLaw.EC]
    push_cast
    rfl
  have hhaar : ∀ O : OGrp (Bits (Fin q)), ((trStat S T n (cplx O) : ℝ) : ℂ) =
      w ⬝ᵥ (tensPow (2 * t) (cplx O) *ᵥ v) := fun O =>
    trStat_eq_bilin S hTh (fun a b => by simp [cplx]) hn0
  have hH : ((∫ O, trStat S T n (cplx O) ∂μ : ℝ) : ℂ) = w ⬝ᵥ (oMom μ (2 * t) *ᵥ v) := by
    rw [← integral_dot_mulVec, ← integral_complex_ofReal]
    simp_rw [hhaar]
  have h1 : ‖w ⬝ᵥ (basisMoment hq t *ᵥ v) - w ⬝ᵥ (oMom μ (2 * t) *ᵥ v)‖ ≤
      Real.sqrt ((S.card : ℝ) ^ t) * (((2 : ℝ) ^ q) ^ t)⁻¹ ^ 3 *
        Real.sqrt ((fnorm T ^ 2) ^ t) := by
    rw [← dotProduct_sub]
    refine (norm_dot_le _ _).trans ?_
    have hA := walsh_haar_A2 hq (by omega) hz μ hμ v
    have hw : nsq w = (S.card : ℝ) ^ t := nsq_testWc S
    have hv : nsq v = (fnorm T ^ 2) ^ t := by
      rw [nsq_testV, fnorm_sq]
      congr 1
      exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by
        rw [Complex.normSq_eq_norm_sq]
    rw [hw]
    calc Real.sqrt ((S.card : ℝ) ^ t) *
          Real.sqrt (nsq (basisMoment hq t *ᵥ v - oMom μ (2 * t) *ᵥ v))
        ≤ Real.sqrt ((S.card : ℝ) ^ t) *
            Real.sqrt (((((2 : ℝ) ^ q) ^ t)⁻¹ ^ 3) ^ 2 * nsq v) :=
          mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hA) (Real.sqrt_nonneg _)
      _ = _ := by
          rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity), hv]; ring
  have h2 := (Complex.abs_re_le_norm _).trans h1
  rw [← hE, ← hH, ← Complex.ofReal_sub, Complex.ofReal_re] at h2
  linarith [le_abs_self ((bitsLaw (seedLen (8 * t) (2 * t) q)).E
      (fun ω => trStat S T n (walshWord q hq t ω)) - ∫ O, trStat S T n (cplx O) ∂μ)]

end Transfer

end Walsh

end Graded
