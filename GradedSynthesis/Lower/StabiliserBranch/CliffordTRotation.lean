import GradedSynthesis.Closures.DynamicModel.PossibleOutcomes
import GradedSynthesis.Lower.StabiliserBranch.CliffordTBranch
import GradedSynthesis.Lower.StabiliserBranch.RotationPrecision
import GradedSynthesis.Lower.TofEll

/-!
# Output amplitudes and the `T` count of a small rotation

Section 10.4 of the paper: Lemma 10.3 and the bound for a small rotation.

* `exists_eighth_amplitudes`: for the input `|0ⁿ⟩` the output amplitudes of a branch with `t` gates
  `T` or `T†` are a common factor times sums of at most `2^t` eighth roots of unity.
* `branch_amplitude_ratio_cliffordT` (Lemma 10.3): two nonzero output amplitudes differ in absolute
  value by a factor between `4^{-t}` and `4^t`.
* `rotation_branch_cliffordT`: the chosen branch for a small rotation of one qubit, with
  `t ≥ (1/4) log₂ (1/ε) - (1/2) log₂ 6`.
* `rotation_t_count`: this bound for the rotation of the last of `n + 1` qubits and the measurement
  outcomes that can occur.
-/

open Matrix

namespace Graded.Paper.Stabiliser

open Lower hiding Gate24
open GenModel DynCircGen Branch

variable {a b t : ℕ}

/-- The product of the states `|τ_±⟩` has the amplitudes `2^{-t/2}` times a product of phases. -/
lemma tausT_eq (σ : Fin t → Bool) (m : Bits (Fin t)) :
    tausT σ m = (((Real.sqrt 2)⁻¹ ^ t : ℝ) : ℂ) * zphase (fun j => !σ j) m := by
  have h : ∀ j, tauT (σ j) (fun _ => m j) = (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) *
      if m j then (if !σ j then omega8 else omega8inv) else 1 := by
    intro j
    rw [tauT, tPhase]
    cases σ j <;> rfl
  rw [tausT, Finset.prod_congr rfl fun j _ => h j, Finset.prod_mul_distrib, Finset.prod_const,
    Finset.card_univ, Fintype.card_fin, zphase]
  push_cast
  rfl

/-- **The output amplitudes of a branch with `T` gates** (Eq. (311)): for the input `|0ⁿ⟩` they are
a common factor times sums of at most `2^t` eighth roots of unity. -/
theorem exists_eighth_amplitudes (p : PortionT a b) (ht : p.tCount = t) :
    ∃ (c : ℂ) (es : Bits (Fin b) → List ℕ),
      (∀ z, p.map z (fun _ => false) = c * ((es z).map (zeta ^ ·)).sum) ∧
      ∀ z, (es z).length ≤ 2 ^ t := by
  classical
  obtain ⟨σ, Ψ, hΨ, hrel⟩ := exists_pathSum_cliffordT p ht
  have h2 := sqrt_two_pow_ne_zero t
  by_cases hΨ0 : Ψ = 0
  · refine ⟨0, fun _ => [], fun z => ?_, fun z => Nat.zero_le _⟩
    have h := hrel z fun _ => false
    rw [hΨ0] at h
    simp only [Pi.zero_apply, zero_mul, Finset.sum_const_zero] at h
    rw [zero_mul]
    exact (mul_eq_zero.1 h.symm).resolve_left h2
  obtain ⟨s, hs, c, -, hΨs⟩ := exists_stabiliser_of_isPS hΨ hΨ0
  obtain ⟨u₀, hu₀⟩ : ∃ u, s u ≠ 0 := by
    by_contra h
    push Not at h
    exact hΨ0 (by rw [hΨs, show s = 0 from funext h, smul_zero])
  have hf : ∀ u, s u / s u₀ = 0 ∨ ∃ k, s u / s u₀ = ipow k := by
    intro u
    by_cases hu : s u = 0
    · exact .inl (by rw [hu, zero_div])
    · obtain ⟨k, hk⟩ := hs.amplitude hu hu₀
      exact .inr ⟨k, by rw [hk, mul_div_cancel_right₀ _ hu₀]⟩
  choose es hlen hsum using fun z : Bits (Fin b) => sum_eighth (fun j => !σ j)
    (fun m => s (Sum.elim z (Sum.elim (fun _ => false) m)) / s u₀) fun m => hf _
  refine ⟨c * s u₀, es, fun z => ?_, hlen⟩
  refine mul_left_cancel₀ h2 ((hrel z fun _ => false).symm.trans ?_)
  rw [← hsum, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [hΨs, Pi.smul_apply, smul_eq_mul, tausT_eq]
  field_simp

/-- **Amplitude ratios** (Lemma 10.3). Consider a branch with input `|0ⁿ⟩`, probability `q > 0`
and normalised output `χ`. If the branch has `t` gates `T` or `T†`, then for any two nonzero
amplitudes of `χ` the ratio of the absolute values is at least `4^{-t}` and at most `4^t`. -/
theorem branch_amplitude_ratio_cliffordT {n : ℕ} (p : PortionT n b) (ht : p.tCount = t)
    (χ : Bits (Fin b) → ℂ) (_hχ : nsq χ = 1) {q : ℝ} (hq : 0 < q)
    (hout : p.map *ᵥ Pi.single (fun _ => false) 1 = ((Real.sqrt q : ℝ) : ℂ) • χ)
    {z z' : Bits (Fin b)} (hz : χ z ≠ 0) (hz' : χ z' ≠ 0) :
    ((4 : ℝ) ^ t)⁻¹ ≤ ‖χ z‖ / ‖χ z'‖ ∧ ‖χ z‖ / ‖χ z'‖ ≤ 4 ^ t := by
  obtain ⟨c, es, hes, hlen⟩ := exists_eighth_amplitudes p ht
  have hq0 : ((Real.sqrt q : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (Real.sqrt_pos.2 hq).ne'
  have hχ' : ∀ w, χ w = (((Real.sqrt q : ℝ) : ℂ)⁻¹ * c) * ((es w).map (zeta ^ ·)).sum := by
    intro w
    have h := congrFun hout w
    rw [mulVec_single_one, col_apply, hes, Pi.smul_apply, smul_eq_mul] at h
    rw [mul_assoc, h, inv_mul_cancel_left₀ hq0]
  generalize ((Real.sqrt q : ℝ) : ℂ)⁻¹ * c = d at hχ'
  have hz1 := hz
  have hz1' := hz'
  rw [hχ'] at hz1 hz1'
  have hd0 : d ≠ 0 := left_ne_zero_of_mul hz1
  have e : ‖χ z‖ / ‖χ z'‖ =
      ‖((es z).map (zeta ^ ·)).sum‖ / ‖((es z').map (zeta ^ ·)).sum‖ := by
    rw [hχ' z, hχ' z', norm_mul, norm_mul, mul_div_mul_left _ _ (norm_ne_zero_iff.2 hd0)]
  obtain ⟨hl, hu⟩ := eighth_sum_bound t (es z) (hlen z) (right_ne_zero_of_mul hz1)
  obtain ⟨hl', hu'⟩ := eighth_sum_bound t (es z') (hlen z') (right_ne_zero_of_mul hz1')
  have h0 : (0 : ℝ) < 2⁻¹ ^ t := by positivity
  have hpos := h0.trans_le hl'
  have h4 : (4 : ℝ) ^ t = 2 ^ t * 2 ^ t := by rw [← mul_pow]; norm_num
  have h1 : (2 : ℝ)⁻¹ ^ t * 2 ^ t = 1 := by rw [← mul_pow]; norm_num
  rw [e]
  constructor
  · rw [le_div_iff₀ hpos]
    calc ((4 : ℝ) ^ t)⁻¹ * ‖((es z').map (zeta ^ ·)).sum‖ ≤ ((4 : ℝ) ^ t)⁻¹ * 2 ^ t := by gcongr
      _ = 2⁻¹ ^ t := by rw [h4, mul_inv, mul_assoc, inv_mul_cancel₀ (by positivity), mul_one,
          inv_pow]
      _ ≤ _ := hl
  · rw [div_le_iff₀ hpos]
    calc _ ≤ (2 : ℝ) ^ t := hu
      _ = 4 ^ t * 2⁻¹ ^ t := by rw [h4, mul_assoc, mul_comm ((2 : ℝ) ^ t) (2⁻¹ ^ t), h1, mul_one]
      _ ≤ _ := by gcongr

/-- The arithmetic of the ratio: `4^{-t} ≤ 6 √ε` gives `t ≥ (1/4) log₂ (1/ε) - (1/2) log₂ 6`. -/
lemma t_count_of_ratio {ε : ℝ} (hε : 0 < ε) (h : ((4 : ℝ) ^ t)⁻¹ ≤ 6 * Real.sqrt ε) :
    1 / 4 * Real.logb 2 (1 / ε) - 1 / 2 * Real.logb 2 6 ≤ t := by
  have h1 := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) (by positivity) h
  have h4 : Real.logb 2 4 = 2 := by
    rw [show (4 : ℝ) = 2 ^ (2 : ℝ) by norm_num, Real.logb_rpow (by norm_num) (by norm_num)]
  rw [Real.logb_inv, Real.logb_pow, h4, Real.logb_mul (by norm_num) (Real.sqrt_pos.2 hε).ne',
    Real.sqrt_eq_rpow, Real.logb_rpow_eq_mul_logb_of_pos hε] at h1
  rw [one_div ε, Real.logb_inv]
  linarith

/-- **The chosen branch of a small rotation, for `T` gates** (Section 10.4). Let `0 < ε ≤ 1/16`, let
`U` be a unitary that maps `|0ⁿ⟩` to `ψ_ε`, and let a Clifford and `T` circuit approximate `U` to
diamond error `ε`. Some branch `P` of the circuit, with the first `⌈log₂ N⌉` output qubits of the
circuit as its output (`wholePortionT`) and of nonzero probability `q`, has a normalised output `χ`
with squared overlap at least `1 - ε/2` with `ψ_ε`; its amplitudes satisfy `√ε ≤ |χ₁| ≤ 3 √ε` and
`|χ₀| ≥ 1/2`; and it has `t ≥ (1/4) log₂ (1/ε) - (1/2) log₂ 6` gates `T` or `T†`. -/
theorem rotation_branch_cliffordT {N : ℕ} (hN : 2 ≤ N) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 16)
    {U : Matrix (Fin N) (Fin N) ℂ} (hU : U ∈ unitaryGroup (Fin N) ℂ)
    (hU0 : ∀ i : Fin N, U i ⟨0, by omega⟩ = if (i : ℕ) = 0 then ((Real.sqrt (1 - 4 * ε) : ℝ) : ℂ)
      else if (i : ℕ) = 1 then ((2 * Real.sqrt ε : ℝ) : ℂ) else 0)
    (p : PaperCircuitGen24 N) (hw : p.WF) (hc : p.NoToffoli) (ha : p.Approximates U ε) :
    ∃ (P : PortionT (Nat.clog 2 N) (Nat.clog 2 N)) (q : ℝ) (χ : Bits (Fin (Nat.clog 2 N)) → ℂ),
      P.tCount ≤ p.tcount ∧
      (∃ (ops : List BranchOp) (out : Fin p.n → ℕ) (hv : ValidOpsT (Finset.range p.n) ops)
          (hinj : Function.Injective out) (hout : ∀ i, out i ∈ after (Finset.range p.n) ops)
          (u : Bits (Wr (restG (after (Finset.range p.n) ops) out))),
        IsBranch (Finset.range p.n) p.prog ops out ∧
        P = wholePortionT (Nat.clog_le_of_le_pow p.dim_le)
          (after_extra (Nat.clog_le_of_le_pow p.dim_le)) hv hinj hout u) ∧
      0 < q ∧ nsq χ = 1 ∧
      P.map *ᵥ Pi.single (fun _ => false) 1 = ((Real.sqrt q : ℝ) : ℂ) • χ ∧
      1 - ε / 2 ≤ ‖ip (smallState (Nat.clog 2 N) ε) χ‖ ^ 2 ∧
      Real.sqrt ε ≤ ‖χ (binEnc _ 1)‖ ∧ ‖χ (binEnc _ 1)‖ ≤ 3 * Real.sqrt ε ∧
      1 / 2 ≤ ‖χ (binEnc _ 0)‖ ∧
      1 / 4 * Real.logb 2 (1 / ε) - 1 / 2 * Real.logb 2 6 ≤ P.tCount := by
  obtain ⟨K, hK, hK0, hgood⟩ := exists_good_branch_vector p hw hU ha
    (Pi.single ⟨0, by omega⟩ 1) (nsq_single_one _)
  obtain ⟨P, ops, out, hv, hinj, hout, u, hP, hb, hPw, hPK⟩ := exists_wholePortionT_of_kraus p hw hc hK
  obtain ⟨q, χ, hq, hχ1, hvχ, hover, hA1, hA3, hA0⟩ :=
    rotation_output hN hε0 hε1 hU0 (Nat.clog_pos (by norm_num) hN)
      (Nat.clog_le_of_le_pow p.dim_le) hK0 hgood hPK
  refine ⟨P, q, χ, hP, ⟨ops, out, hv, hinj, hout, u, hb, hPw⟩, hq, hχ1, hvχ, hover, hA1, hA3, hA0, t_count_of_ratio hε0 ?_⟩
  have hr := (branch_amplitude_ratio_cliffordT P rfl χ hχ1 hq hvχ (z := binEnc _ 1)
    (z' := binEnc _ 0) (norm_pos_iff.1 ((Real.sqrt_pos.2 hε0).trans_le hA1))
    (norm_pos_iff.1 (by linarith))).1
  refine hr.trans ?_
  rw [div_le_iff₀ (by linarith)]
  nlinarith [Real.sqrt_nonneg ε]

/-- **The `T` count of the rotation of the last qubit** (Section 10.4): on `n + 1` qubits, for
`0 < ε ≤ 1/16`, every Clifford and `T` circuit approximating the rotation to diamond error `ε` has
at least `(1/4) log₂ (1/ε) - (1/2) log₂ 6` gates `T` or `T†` for some sequence of measurement
outcomes that can occur. -/
theorem rotation_t_count (n : ℕ) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 16)
    (p : PaperCircuitGen24 (2 ^ (n + 1))) (hw : p.WF) (hc : p.NoToffoli)
    (ha : p.Approximates (lastRotation n ε) ε) :
    1 / 4 * Real.logb 2 (1 / ε) - 1 / 2 * Real.logb 2 6 ≤ p.tcountPoss := by
  obtain ⟨-, hw', -, hc', ha', -, ht', -, -⟩ := p.prune_spec (by positivity) hw
  obtain ⟨P, _, _, hP, -, -, -, -, -, -, -, -, ht⟩ := rotation_branch_cliffordT
    (by rw [pow_succ]; have := Nat.one_le_two_pow (n := n); omega) hε0 hε1
    (lastRotation_mem n hε0.le (by linarith)) (lastRotation_col n ε) p.prune hw' (hc' hc)
    ((ha' _ _).2 ha)
  exact ht.trans (by exact_mod_cast hP.trans_eq ht')

end Graded.Paper.Stabiliser
