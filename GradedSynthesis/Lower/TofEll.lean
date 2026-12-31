import GradedSynthesis.Lower.TofLower
import GradedSynthesis.Lower.GateEll

/-!
# The Toffoli-count lower bound: the additive `ℓ` term

The decoded path-sum states have values `0` or powers of `i` (`IsPS.exists_code`), so every entry
of the matrix of a description is a sum of at most `2^t` powers of `ζ = e^{iπ/4}`, `t ≤ 7T`
(`sum_eighth`). With the test of `gate_ell` (`exists_ratio_branch`: two entries `A, B` of one
compressed branch with `B ≠ 0` and `|B| ≤ 6 √ε |A|`) and the eighth-root sum bound
(`eighth_sum_bound`), the common scalar cancels and `2^{−2t} ≤ |B| / |A| ≤ 6 √ε`, so
`ℓ ≤ 4t + 6 ≤ 28 T + 6` (`tof_ell`).
-/

open Matrix
open scoped Kronecker

namespace Graded

namespace Lower

/-! ### Eighth roots of unity -/

lemma omega8_eq_zeta : omega8 = zeta := by
  rw [omega8_eq, zeta, invSqrt2, Complex.ofReal_inv, div_eq_inv_mul]

lemma zeta_pow_eight : zeta ^ 8 = 1 := by
  rw [show 8 = 2 * 4 by rfl, pow_mul, zeta_sq, Complex.I_pow_four]

lemma omega8inv_eq_zeta : omega8inv = zeta ^ 7 := by
  have h1 : omega8inv * zeta = 1 := by rw [← omega8_eq_zeta]; exact omega8inv_mul_omega8
  have h2 : zeta ^ 7 * zeta = 1 := by rw [← pow_succ]; exact zeta_pow_eight
  have hz : zeta ≠ 0 := by
    intro h; rw [h] at h2; simp at h2
  exact mul_right_cancel₀ hz (h1.trans h2.symm)

lemma ipow_eq_zeta (s : ZMod 4) : ipow s = zeta ^ (2 * s.val) := by
  rw [ipow, pow_mul, zeta_sq]

/-- The exponent of `zphase`. -/
def zexp {t : ℕ} (σ : Fin t → Bool) (m : Bits (Fin t)) : ℕ :=
  ∑ l, if m l then (if σ l then 1 else 7) else 0

lemma zphase_eq {t : ℕ} (σ : Fin t → Bool) (m : Bits (Fin t)) :
    zphase σ m = zeta ^ zexp σ m := by
  unfold zphase zexp
  rw [← Finset.prod_pow_eq_pow_sum]
  refine Finset.prod_congr rfl fun l _ => ?_
  cases m l <;> cases σ l <;> simp [omega8_eq_zeta, omega8inv_eq_zeta]

/-- **Sums of signed phases** of values `0` or powers of `i` are sums of at most `2^t` powers
of `ζ`. -/
lemma sum_eighth {t : ℕ} (σ : Fin t → Bool) (f : Bits (Fin t) → ℂ)
    (hf : ∀ m, f m = 0 ∨ ∃ s, f m = ipow s) :
    ∃ es : List ℕ, es.length ≤ 2 ^ t ∧ ∑ m, zphase σ m * f m = (es.map (zeta ^ ·)).sum := by
  classical
  set S := Finset.univ.filter (fun m => f m ≠ 0)
  have hs : ∀ m ∈ S, ∃ s, f m = ipow s := fun m hm => by
    rcases hf m with h | h
    · exact absurd h (Finset.mem_filter.1 hm).2
    · exact h
  set e : Bits (Fin t) → ℕ := fun m =>
    if h : ∃ s, f m = ipow s then zexp σ m + 2 * h.choose.val else 0
  refine ⟨S.toList.map e, ?_, ?_⟩
  · rw [List.length_map, Finset.length_toList]
    calc S.card ≤ Finset.univ.card := Finset.card_le_univ S
      _ = 2 ^ t := by simp
  · rw [List.map_map, Finset.sum_map_toList]
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun m => f m ≠ 0)]
    rw [Finset.sum_eq_zero (s := Finset.univ.filter (fun m => ¬ f m ≠ 0)) (fun m hm => by
      rw [not_not.1 (Finset.mem_filter.1 hm).2, mul_zero]), add_zero]
    refine Finset.sum_congr rfl fun m hm => ?_
    obtain ⟨s, hsm⟩ := hs m hm
    have hex : ∃ s, f m = ipow s := ⟨s, hsm⟩
    simp only [Function.comp, e, dif_pos hex]
    rw [zphase_eq, pow_add, ← ipow_eq_zeta, ← hex.choose_spec]

/-! ### The test for the ratio of two amplitudes -/

/-- **Two amplitudes with a small ratio** (the test of `gate_ell`). -/
theorem exists_ratio_branch {N : ℕ} (hN : 2 ≤ N) {ε : ℝ} (hε0 : 0 < ε) (hε' : ε ≤ 1 / 64)
    (F : Matrix (Fin N) (Fin N) ℂ → AdaptiveCircuit N)
    (hF : ∀ U ∈ Matrix.unitaryGroup (Fin N) ℂ, (F U).Approximates U ε) :
    ∃ U ∈ Matrix.unitaryGroup (Fin N) ℂ, ∃ i v,
      compressK ((F U).branch i v) ⟨1, by omega⟩ ⟨0, by omega⟩ ≠ 0 ∧
      ‖compressK ((F U).branch i v) ⟨1, by omega⟩ ⟨0, by omega⟩‖ ≤
        6 * Real.sqrt ε * ‖compressK ((F U).branch i v) ⟨0, by omega⟩ ⟨0, by omega⟩‖ := by
  classical
  obtain ⟨d, rfl⟩ : ∃ d, N = d + 1 := ⟨N - 1, by omega⟩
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
  have hApprox := hF R hR
  set a := F R
  set u : Fin (d + 1) × Fin 1 → ℂ := fun p => if (p.1 : ℕ) = 0 then 1 else 0 with hu
  have hun : nsq u = 1 := by
    simp only [nsq, hu, Fintype.sum_prod_type, Fin.sum_univ_succ (n := d), Fin.val_zero,
      Fin.val_succ]
    simp
  obtain ⟨i, v, hψ0, hgood⟩ := exists_good_branch_input a hR hApprox u hun
  refine ⟨i, v, ?_⟩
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
  exact ratio_lemma hε0 hε' hSpos hnsq (by
    rw [show ((b₀ : ℝ) : ℂ) = ((2 * Real.sqrt ε : ℝ) : ℂ) by rw [hb₀]] at hgood
    exact hgood)

/-! ### The bound -/

/-- **The additive `ℓ` term of the Toffoli count**: `ℓ ≤ 28 T + 6` for `ε ≤ 1/64`. -/
theorem tof_ell {N : ℕ} (hN : 2 ≤ N) {ε : ℝ} (hε0 : 0 < ε) (hε' : ε ≤ 1 / 64)
    (F : Matrix (Fin N) (Fin N) ℂ → AdaptiveCircuit N)
    (hF : ∀ U ∈ Matrix.unitaryGroup (Fin N) ℂ, (F U).circ.Elem ∧ (F U).Approximates U ε)
    (T : ℕ) (hT : ∀ U ∈ Matrix.unitaryGroup (Fin N) ℂ, (F U).circ.tofCount ≤ T) :
    ell ε ≤ 28 * T + 6 := by
  obtain ⟨U, hU, i, v, hB0, hBA⟩ := exists_ratio_branch hN hε0 hε' F fun U hU => (hF U hU).2
  obtain ⟨d, c, hd, hvals⟩ := exists_tofDesc (F U) (hF U hU).1 (hT U hU) i v
  set A := compressK ((F U).branch i v) ⟨0, by omega⟩ ⟨0, by omega⟩
  set B := compressK ((F U).branch i v) ⟨1, by omega⟩ ⟨0, by omega⟩
  have hA : A = c * d.eval N ⟨0, by omega⟩ ⟨0, by omega⟩ := by
    simp only [A, hd, Matrix.smul_apply, smul_eq_mul]
  have hB : B = c * d.eval N ⟨1, by omega⟩ ⟨0, by omega⟩ := by
    simp only [B, hd, Matrix.smul_apply, smul_eq_mul]
  have ht : (d.1 : ℕ) ≤ 7 * T := by have := d.1.2; omega
  obtain ⟨esA, hlenA, hsA⟩ := sum_eighth d.2.2 _ fun m => hvals (Sum.elim (binK _ 0)
    (Sum.elim (binK _ 0) m))
  obtain ⟨esB, hlenB, hsB⟩ := sum_eighth d.2.2 _ fun m => hvals (Sum.elim (binK _ 1)
    (Sum.elim (binK _ 0) m))
  have hA' : d.eval N ⟨0, by omega⟩ ⟨0, by omega⟩ = (esA.map (zeta ^ ·)).sum := by
    rw [TofDesc.eval, Matrix.of_apply, ← hsA]
  have hB' : d.eval N ⟨1, by omega⟩ ⟨0, by omega⟩ = (esB.map (zeta ^ ·)).sum := by
    rw [TofDesc.eval, Matrix.of_apply, ← hsB]
  -- the nonzero amplitudes
  have hc : c ≠ 0 := by intro h0; apply hB0; rw [hB, h0, zero_mul]
  have hBs : (esB.map (zeta ^ ·)).sum ≠ 0 := by
    intro h0; apply hB0; rw [hB, hB', h0, mul_zero]
  have hAs : (esA.map (zeta ^ ·)).sum ≠ 0 := by
    intro h0
    apply hB0
    have : ‖B‖ ≤ 0 := by rw [hA, hA', h0, mul_zero, norm_zero, mul_zero] at hBA; exact hBA
    exact norm_le_zero_iff.1 this
  obtain ⟨hBlow, -⟩ := eighth_sum_bound d.1 esB hlenB hBs
  obtain ⟨-, hAup⟩ := eighth_sum_bound d.1 esA hlenA hAs
  -- the ratio
  set t := (d.1 : ℕ)
  have hc0 : 0 < ‖c‖ := norm_pos_iff.2 hc
  have hratio : (2⁻¹ : ℝ) ^ t ≤ 6 * Real.sqrt ε * 2 ^ t := by
    have h1 : ‖c‖ * (2⁻¹ : ℝ) ^ t ≤ ‖B‖ := by
      rw [hB, hB', norm_mul]; exact mul_le_mul_of_nonneg_left hBlow hc0.le
    have h2 : ‖A‖ ≤ ‖c‖ * 2 ^ t := by
      rw [hA, hA', norm_mul]; exact mul_le_mul_of_nonneg_left hAup hc0.le
    have h3 : ‖c‖ * (2⁻¹ : ℝ) ^ t ≤ ‖c‖ * (6 * Real.sqrt ε * 2 ^ t) := by
      calc ‖c‖ * (2⁻¹ : ℝ) ^ t ≤ ‖B‖ := h1
        _ ≤ 6 * Real.sqrt ε * ‖A‖ := hBA
        _ ≤ 6 * Real.sqrt ε * (‖c‖ * 2 ^ t) := by gcongr
        _ = ‖c‖ * (6 * Real.sqrt ε * 2 ^ t) := by ring
    exact le_of_mul_le_mul_left h3 hc0
  -- hence `1/ε ≤ 36 · 2^{4t} ≤ 2^{4t + 6}`
  have h2t : (0 : ℝ) < 2 ^ t := by positivity
  have hprod : (2 : ℝ) ^ t * (2⁻¹ : ℝ) ^ t = 1 := by rw [← mul_pow]; norm_num
  have hsq : 1 ≤ 6 * Real.sqrt ε * (2 ^ t) ^ 2 := by
    have := mul_le_mul_of_nonneg_left hratio h2t.le
    rw [hprod] at this
    nlinarith
  have hs2 : Real.sqrt ε ^ 2 = ε := Real.sq_sqrt hε0.le
  have hinv : 1 / ε ≤ (2 : ℝ) ^ ((4 * t + 6 : ℕ) : ℝ) := by
    rw [Real.rpow_natCast, div_le_iff₀ hε0]
    have h4 : (1 : ℝ) ≤ 36 * ε * ((2 : ℝ) ^ t) ^ 4 := by
      have := mul_le_mul hsq hsq (by norm_num) (by positivity)
      nlinarith
    calc (1 : ℝ) ≤ 36 * ε * ((2 : ℝ) ^ t) ^ 4 := h4
      _ ≤ 64 * ε * ((2 : ℝ) ^ t) ^ 4 := by gcongr; norm_num
      _ = (2 : ℝ) ^ (4 * t + 6) * ε := by rw [← pow_mul, pow_add]; ring
  have hℓ : ell ε ≤ ((4 * t + 6 : ℕ) : ℝ) := by
    rw [← two_rpow_ell hε0] at hinv
    exact (Real.rpow_le_rpow_left_iff (by norm_num)).1 hinv
  have ht' : (t : ℝ) ≤ 7 * T := by exact_mod_cast ht
  push_cast at hℓ
  linarith

end Lower

end Graded
