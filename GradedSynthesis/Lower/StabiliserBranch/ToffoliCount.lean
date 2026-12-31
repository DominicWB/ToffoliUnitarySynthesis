import GradedSynthesis.Lower.StabiliserBranch.BranchStabiliser
import GradedSynthesis.Lower.StabiliserBranch.WholeBranch

/-!
# The Toffoli count from the stabiliser description of a branch

The paper states this argument for Clifford and `T` circuits (`CliffordTLower`). Here the same argument is carried out
for circuits of Clifford and Toffoli gates, for which the paper gives the bounds in the remark after
Proposition 10.4.

As in Section 10.3 of the paper, by `branch_description` the output of an entire branch is given, up to a global
phase, by `m (2m + 1)` bits, `m = 2 ⌈log₂ N⌉ + 3 T`. Comparing with the number of output states
that are needed (Lemma 10.1) gives `(2n + 3T)² = Ω(N² log (1/ε))`
(`description_count`), and `T = Ω(N √(log (1/ε)))` (`toffoli_main`).
-/

open Matrix

namespace Graded.Paper.Stabiliser

open Lower hiding Gate24
open GenModel DynCircGen Branch

variable {N : ℕ}

/-- The compressed map of a branch, `(i, j) ↦ K (bin i) j`, as the map of a portion of a
branch. -/
lemma portion_compress {p : PaperCircuitGen24 N} {K : Matrix (Bits (Fin p.n)) (Fin N) ℂ}
    {P : Portion (Nat.clog 2 N) (Nat.clog 2 N)}
    (h : ∀ (x : Bits (Fin (Nat.clog 2 N))) (j : Fin N),
      P.map x (binEnc (Nat.clog 2 N) j) = K (extB x) j) :
    (Matrix.of fun i j : Fin N => P.map (binEnc (Nat.clog 2 N) i) (binEnc (Nat.clog 2 N) j)) =
      compressK K := by
  ext i j
  rw [of_apply, h, extB_binEnc (i.2.trans_le (Nat.le_pow_clog (by norm_num) N))]
  rfl

/-- The descriptions of the branches with at most `T` Toffoli gates. -/
abbrev BranchCode (k T : ℕ) :=
  Σ t : Fin (T + 1), Fin ((k + k + 3 * t.1) * (2 * (k + k + 3 * t.1) + 1)) → Bool

lemma card_branchCode (k T : ℕ) :
    Fintype.card (BranchCode k T) ≤ 2 ^ (4 * (2 * k + 3 * T) ^ 2) := by
  rw [Fintype.card_sigma]
  have h1 : ∀ t : Fin (T + 1), Fintype.card
      (Fin ((k + k + 3 * t.1) * (2 * (k + k + 3 * t.1) + 1)) → Bool) ≤
      2 ^ ((2 * k + 3 * T) * (2 * (2 * k + 3 * T) + 1)) := by
    intro t
    rw [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
    have ht : k + k + 3 * t.1 ≤ 2 * k + 3 * T := by have := t.2; omega
    exact Nat.pow_le_pow_right (by norm_num) (Nat.mul_le_mul ht (by omega))
  refine (Finset.sum_le_sum fun t _ => h1 t).trans ?_
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
  have h2 : T + 1 ≤ 2 ^ T := Nat.lt_two_pow_self
  refine (Nat.mul_le_mul_right _ h2).trans ?_
  rw [← pow_add]
  refine Nat.pow_le_pow_right (by norm_num) ?_
  rcases Nat.eq_zero_or_pos (2 * k + 3 * T) with h | h
  · have : T = 0 := by omega
    rw [h, this]; norm_num
  · have h3 : T ≤ 2 * k + 3 * T := by omega
    nlinarith

/-- **The bits of a branch against the number of output states** (Section 10.3): if
circuits with at most `T` Toffoli gates approximate every unitary of dimension `N` to diamond
error `ε` and `N² log₂ (1/ε) ≥ 2^21`, then `(2 ⌈log₂ N⌉ + 3T)² ≥ N² log₂ (1/ε) / 2^20`. -/
theorem description_count (hN : 2 ≤ N) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 2)
    (hL : (2 : ℝ) ^ 21 ≤ (N : ℝ) ^ 2 * ell ε)
    (F : Matrix (Fin N) (Fin N) ℂ → PaperCircuitGen24 N)
    (hF : ∀ U ∈ unitaryGroup (Fin N) ℂ, (F U).WF ∧ (F U).Elem ∧ (F U).Approximates U ε)
    (T : ℕ) (hT : ∀ U ∈ unitaryGroup (Fin N) ℂ, (F U).tofCount ≤ T) :
    (N : ℝ) ^ 2 * ell ε / 2 ^ 20 ≤ (2 * (Nat.clog 2 N : ℝ) + 3 * T) ^ 2 := by
  set k := Nat.clog 2 N with hk
  choose dec hdec using branch_description k k
  let val : BranchCode k T → Matrix (Fin N) (Fin N) ℂ := fun d =>
    Matrix.of fun i j => dec d.1 d.2 (binEnc k i) (binEnc k j)
  have hvol := volume_of_desc hN hε0 hε1 hL val fun U hU => by
    obtain ⟨hw, he, ha⟩ := hF U hU
    obtain ⟨K, hK, hK0, hgood⟩ := exists_good_branch_bell (by omega) (F U) hw hU
      (by linarith) ha
    obtain ⟨P, hP, -, hPK⟩ := exists_portion_of_kraus (F U) hw (cliffordToffoli_of_elem he) hK
    have hc := portion_compress hPK
    have hP0 : P.map ≠ 0 := by
      intro h0
      refine hK0 (hc.symm.trans (Matrix.ext fun i j => ?_))
      rw [of_apply, h0]; rfl
    obtain ⟨s, c, hc0, hs⟩ := hdec P.tofCount P rfl hP0
    have hv : val ⟨⟨P.tofCount, Nat.lt_succ_of_le (hP.trans (hT U hU))⟩, s⟩ =
        c • compressK K := by
      rw [← hc]
      ext i j
      change dec P.tofCount s _ _ = c • P.map _ _
      rw [hs]; rfl
    refine ⟨⟨⟨P.tofCount, Nat.lt_succ_of_le (hP.trans (hT U hU))⟩, s⟩, ?_⟩
    rw [hv]
    exact ⟨smul_ne_zero hc0 hK0, serves_smul hgood c⟩
  have hcard : (Fintype.card (BranchCode k T) : ℝ) ≤
      (2 : ℝ) ^ ((4 * (2 * k + 3 * T) ^ 2 : ℕ) : ℝ) := by
    rw [Real.rpow_natCast]
    exact_mod_cast card_branchCode k T
  have h := (Real.rpow_le_rpow_left_iff (by norm_num : (1 : ℝ) < 2)).1 (hvol.trans hcard)
  push_cast at h
  linarith

/-- `T = Ω(N √ℓ)` from `(2k + 3T)² = Ω(N² ℓ)` and `k = O(√N)`. -/
lemma main_of_square {k T : ℕ} {ℓ : ℝ} (hℓ : 1 ≤ ℓ) (hk : (k : ℝ) ≤ 4 * Real.sqrt N)
    (hL : (2 : ℝ) ^ 100 ≤ (N : ℝ) ^ 2 * ℓ)
    (h : (N : ℝ) ^ 2 * ℓ / 2 ^ 20 ≤ (2 * (k : ℝ) + 3 * T) ^ 2) :
    (N : ℝ) * Real.sqrt ℓ / 2 ^ 13 ≤ T := by
  set S := (N : ℝ) * Real.sqrt ℓ with hS
  have hN0 : (0 : ℝ) ≤ N := Nat.cast_nonneg N
  have hS0 : 0 ≤ S := by positivity
  have hS2 : S ^ 2 = (N : ℝ) ^ 2 * ℓ := by rw [hS, mul_pow, Real.sq_sqrt (by linarith)]
  have h50 : (2 : ℝ) ^ 50 ≤ S := by
    refine le_of_sq_le_sq ?_ hS0
    rw [hS2]; norm_num at hL ⊢; exact hL
  have hNS : (N : ℝ) ≤ S := by
    have : 1 ≤ Real.sqrt ℓ := by rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt hℓ
    nlinarith
  have h1 : S / 2 ^ 10 ≤ 2 * (k : ℝ) + 3 * T := by
    refine le_of_sq_le_sq ?_ (by positivity)
    refine le_trans (le_of_eq ?_) h
    rw [div_pow, hS2]; norm_num
  have h2 : Real.sqrt N ≤ S / 2 ^ 15 := by
    rw [Real.sqrt_le_left (by positivity)]
    refine hNS.trans ?_
    rw [div_pow, le_div_iff₀ (by positivity)]
    have : S * (2 ^ 15) ^ 2 ≤ S * S := by
      refine mul_le_mul_of_nonneg_left (le_trans (by norm_num) h50) hS0
    nlinarith
  have h3 : (2 : ℝ) * k ≤ S / 2 ^ 12 := by
    have : (2 : ℝ) * k ≤ 8 * (S / 2 ^ 15) := by linarith
    refine this.trans (le_of_eq ?_); ring
  have h4 : S / 2 ^ 10 = 4 * (S / 2 ^ 12) := by ring
  have h5 : S / 2 ^ 13 = S / 2 ^ 12 / 2 := by ring
  rw [h5]
  linarith

/-- **The first term of the Toffoli count** (Section 10.3) for every `N ≥ 2` with
`N² log₂ (1/ε) ≥ 2^100`. -/
theorem toffoli_main_term (hN : 2 ≤ N) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 2)
    (hL : (2 : ℝ) ^ 100 ≤ (N : ℝ) ^ 2 * ell ε)
    (F : Matrix (Fin N) (Fin N) ℂ → PaperCircuitGen24 N)
    (hF : ∀ U ∈ unitaryGroup (Fin N) ℂ, (F U).WF ∧ (F U).Elem ∧ (F U).Approximates U ε)
    (T : ℕ) (hT : ∀ U ∈ unitaryGroup (Fin N) ℂ, (F U).tofCount ≤ T) :
    (N : ℝ) * Real.sqrt (ell ε) / 2 ^ 13 ≤ T :=
  main_of_square (one_le_ell hε0 hε1) (clog_le_four_sqrt hN) hL
    (description_count hN hε0 hε1 (le_trans (by norm_num) hL) F hF T hT)

/-- **The Toffoli count of Section 10.3**: for `N = 2ⁿ`, `(2n + 3T)² = Ω(N² log (1/ε))` and hence
`T = Ω(N √(log (1/ε)))`, as `N² log (1/ε) → ∞`. The constants are absolute. -/
theorem toffoli_main : ∃ c L₀ : ℝ, 0 < c ∧ ∀ n : ℕ, 1 ≤ n → ∀ ε : ℝ, 0 < ε → ε ≤ 1 / 2 →
    L₀ ≤ ((2 ^ n : ℕ) : ℝ) ^ 2 * ell ε →
    ∀ F : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ → PaperCircuitGen24 (2 ^ n),
      (∀ U ∈ unitaryGroup (Fin (2 ^ n)) ℂ, (F U).WF ∧ (F U).Elem ∧ (F U).Approximates U ε) →
      ∀ T : ℕ, (∀ U ∈ unitaryGroup (Fin (2 ^ n)) ℂ, (F U).tofCount ≤ T) →
        c * (((2 ^ n : ℕ) : ℝ) ^ 2 * ell ε) ≤ (2 * n + 3 * T : ℝ) ^ 2 ∧
        c * (((2 ^ n : ℕ) : ℝ) * Real.sqrt (ell ε)) ≤ T := by
  refine ⟨1 / 2 ^ 20, 2 ^ 100, by positivity, fun n hn ε hε0 hε1 hL F hF T hT => ?_⟩
  have hN : 2 ≤ 2 ^ n := by
    calc 2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ n := Nat.pow_le_pow_right (by norm_num) hn
  have h1 := description_count hN hε0 hε1 (le_trans (by norm_num) hL) F hF T hT
  have h2 := toffoli_main_term hN hε0 hε1 hL F hF T hT
  rw [Nat.clog_pow 2 n (by norm_num)] at h1
  refine ⟨by linarith, le_trans ?_ h2⟩
  have h3 : 0 ≤ ((2 ^ n : ℕ) : ℝ) * Real.sqrt (ell ε) := by positivity
  have h4 : ((2 ^ n : ℕ) : ℝ) * Real.sqrt (ell ε) / 2 ^ 13 =
      2 ^ 7 * (1 / 2 ^ 20 * (((2 ^ n : ℕ) : ℝ) * Real.sqrt (ell ε))) := by ring
  rw [h4]
  nlinarith

end Graded.Paper.Stabiliser
