import GradedSynthesis.Exact.InputRound
import GradedSynthesis.Algo.ImplementedX

/-! A bounded representation at the precision of the abstract. -/

open Matrix
open scoped Matrix.Norms.L2Operator

namespace Graded.Algo.X.Bridge

theorem numerator_bits {a : ℤ} {b : ℕ} (ha : |a| ≤ 2 ^ b) :
    a.natAbs.size ≤ b + 1 := by
  have he : a.natAbs ≤ 2 ^ b := by exact_mod_cast (show (a.natAbs : ℤ) ≤ 2 ^ b by simpa using ha)
  apply Nat.size_le.mpr
  rw [pow_succ]
  have : 0 < 2 ^ b := by positivity
  omega

theorem bounded_input {N : ℕ} (p : ℕ) {U : Matrix (Fin N) (Fin N) ℂ}
    (hU : U ∈ Matrix.unitaryGroup (Fin N) ℂ) :
    ∃ M : InMat N, M.size ≤ Nat.clog 2 N + p + 7 ∧
      (∀ i j, (M i j).re.exp = (M i j).im.exp) ∧
      ‖M.val - U‖ ≤ (1 / 2 : ℝ) ^ (p + 6) := by
  obtain ⟨A, ha, _, hnorm⟩ := Exact.exists_dyadic_input U (entry_norm_bound_of_unitary hU)
    (ρ := (1 / 2 : ℝ) ^ (p + 6)) (by positivity)
  have hc : ⌈((1 / 2 : ℝ) ^ (p + 6))⁻¹⌉₊ = 2 ^ (p + 6) := by
    rw [← inv_pow, one_div, inv_inv]
    exact_mod_cast Nat.ceil_natCast (R := ℝ) (2 ^ (p + 6))
  rw [hc, Nat.clog_pow 2 _ (by norm_num)] at ha
  choose a b ha' hb' hre him using ha
  let e := Nat.clog 2 N + (p + 6)
  let M : InMat N := fun i j => ⟨⟨a i j, e⟩, ⟨b i j, e⟩⟩
  refine ⟨M, ?_, fun _ _ => rfl, ?_⟩
  · unfold InMat.size
    refine Finset.sup_le fun ij _ => ?_
    have h1 := numerator_bits (ha' ij.1 ij.2)
    have h2 := numerator_bits (hb' ij.1 ij.2)
    simp only [M, DyC.size, Dy.size, e]
    omega
  · have he : M.val = A := by
      ext i j
      apply Complex.ext
      · exact (hre i j).symm
      · exact (him i j).symm
    rwa [he]

theorem expected_two_parameters :
    ∃ (C : ℝ) (k : ℕ), 0 < C ∧ ∀ N p : ℕ, 2 ≤ N → 1 ≤ p →
      ∀ U ∈ Matrix.unitaryGroup (Fin N) ℂ,
        ∃ M : InMat N, M.size ≤ Nat.clog 2 N + p + 7 ∧
          ‖M.val - U‖ ≤ (1 / 2 : ℝ) ^ (p + 6) ∧
          ∀ r, Rnd.ecost (implX rkIX N p M r) ≤ C * ((2 * (N + p) + 9 : ℕ) : ℝ) ^ k := by
  obtain ⟨C, _, k, hC, _, h⟩ := implX_specNP
  refine ⟨C, k, hC, fun N p hn hp U hu => ?_⟩
  obtain ⟨M, hs, _, hm⟩ := bounded_input p hu
  refine ⟨M, hs, hm, fun r => ((h N p M hn hp U hu hm).1 r).trans ?_⟩
  have hl : Nat.clog 2 N ≤ N := Nat.clog_le_of_le_pow Nat.lt_two_pow_self.le
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Nat.cast_nonneg _)
    (Nat.cast_le.mpr (by omega)) _) hC.le

end Graded.Algo.X.Bridge
