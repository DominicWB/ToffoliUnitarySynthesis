import GradedSynthesis.Sec11.Uni.Assembly
import GradedSynthesis.Sec11.Uni.Params

/-!
# Cost of the combination unitary before amplification

`Layout.cV_cost` states the cost clause `T, W = O(d √P + P)` of the combination unitary
`𝒱₀ = Hc · (∑_s |s⟩⟨s| ⊗ prog(X_{q(s)})) · Hc` with explicit constants: for `q ≥ q₀` (`d = 2^q`),
`P ≥ 1` coins and `L = ⌈log₂ (P + 1)⌉` label bits, the forward and actual-adjoint circuits each have
non-Clifford count at most `12 P + 4 + C₀ d √(2P)`, on a wire set `G` of size at most
`C₀ d (√(2P) + 1) + 3P` (this wire set also holds the reflection ancillas of the amplification
rounds). It composes the coherent selection of the interface (`FixedAccuracyCompiler.family`), the
label gadget (`tcount_cV`), `2^L ≤ 2P` (`Params.label_facts`) and the wire count `card_G`.

The final count of `uniform_construction` composes the same pieces inline; this statement is
not on its proof path.

This module belongs to the construction with a cubic amplification step, described in
docs/CUBIC_CONSTRUCTION.md.
-/

open Matrix
open scoped Matrix.Norms.L2Operator

namespace Graded

namespace Layout

/-- **Cost of the combination unitary** (`T, W = O(d √P + P)` for `𝒱₀`), with
explicit constants: for every family of contraction targets indexed by the labels, there are
forward and actual-adjoint circuits on `G` implementing
`𝒱₀ = Hc · (∑_s |s⟩⟨s| ⊗ prog(tgt (q(s)))) · Hc` and its adjoint, each with non-Clifford count
at most `12 P + 4 + C₀ 2^q √(2P)`, and `|G| ≤ C₀ 2^q √(2P) + 3P + C₀ 2^q`. -/
theorem cV_cost (F : FixedAccuracyCompiler) {q P : ℕ} (hq : F.q₀ ≤ q) (hP : 1 ≤ P)
    (tgt : Bits (Fin (Nat.clog 2 (P + 1))) → Op (Fin q)) (htgt : ∀ x, ‖tgt x‖ ≤ 1) :
    ∃ (t : ℕ) (cf ca : Circ ((Fin (Nat.clog 2 (P + 1)) ⊕
        Q q (F.work (Fintype.card (Fin q)))) ⊕ Fin t)),
      Implements (cV (P := P) cf) Eg
        (Hc * selectOp (fun s : Bits (Fin P) =>
          F.prog (Fin q) (tgt (binEnc (Nat.clog 2 (P + 1)) (firstOne P s)))) * Hc) ∧
      Implements (cV (P := P) ca) Eg
        (Hc * selectOp (fun s : Bits (Fin P) =>
          F.prog (Fin q) (tgt (binEnc (Nat.clog 2 (P + 1)) (firstOne P s)))) * Hc)ᴴ ∧
      ((cV (P := P) cf).tcount : ℝ) ≤ 12 * P + 4 + F.C₀ * (2 ^ q * Real.sqrt (2 * P)) ∧
      ((cV (P := P) ca).tcount : ℝ) ≤ 12 * P + 4 + F.C₀ * (2 ^ q * Real.sqrt (2 * P)) ∧
      (Fintype.card (G q P (Nat.clog 2 (P + 1)) t (F.work (Fintype.card (Fin q)))) : ℝ) ≤
        F.C₀ * (2 ^ q * Real.sqrt (2 * P)) + 3 * P + F.C₀ * 2 ^ q := by
  have hq' : F.q₀ ≤ Fintype.card (Fin q) := by rw [Fintype.card_fin]; exact hq
  obtain ⟨t, cf, ca, hcf, hca, htf, hta, hw⟩ :=
    F.family (Fin q) hq' (Nat.clog 2 (P + 1)) tgt htgt
  have hcard : (2 : ℝ) ^ Fintype.card (Fin q) = 2 ^ q := by rw [Fintype.card_fin]
  rw [hcard] at htf hta hw
  have hC0 : 0 ≤ F.C₀ := by
    have h := F.work_le 0
    rw [pow_zero, mul_one] at h
    exact (Nat.cast_nonneg _).trans h
  obtain ⟨-, hLP⟩ := Params.label_facts hP
  have hLPr : (2 : ℝ) ^ Nat.clog 2 (P + 1) ≤ 2 * P := by exact_mod_cast hLP
  have hX : F.C₀ * (2 ^ q * Real.sqrt (2 ^ Nat.clog 2 (P + 1))) ≤
      F.C₀ * (2 ^ q * Real.sqrt (2 * P)) :=
    mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hLPr) (by positivity)) hC0
  have hV := implements_cV (k := q) (P := P) (L := Nat.clog 2 (P + 1)) (t := t)
    (a := F.work (Fintype.card (Fin q))) hcf
  have hVA := implements_cVA (k := q) (P := P) (L := Nat.clog 2 (P + 1)) (t := t)
    (a := F.work (Fintype.card (Fin q))) hcf hca
  refine ⟨t, cf, ca, ?_, ?_, ?_, ?_, ?_⟩
  · exact hV
  · exact hVA
  · have h := tcount_cV (P := P) cf
    have hr : ((cV (P := P) cf : Circ (G q P (Nat.clog 2 (P + 1)) t
        (F.work (Fintype.card (Fin q))))).tcount : ℝ) ≤ 2 * (6 * P + 2) + cf.tcount := by
      exact_mod_cast h
    linarith
  · have h := tcount_cV (P := P) ca
    have hr : ((cV (P := P) ca : Circ (G q P (Nat.clog 2 (P + 1)) t
        (F.work (Fintype.card (Fin q))))).tcount : ℝ) ≤ 2 * (6 * P + 2) + ca.tcount := by
      exact_mod_cast h
    linarith
  · have e : Fintype.card ((Fin (Nat.clog 2 (P + 1)) ⊕ Q q (F.work (Fintype.card (Fin q)))) ⊕
        Fin t) = Nat.clog 2 (P + 1) + (q + F.work (Fintype.card (Fin q))) + t := by
      simp only [Q, D, Fintype.card_sum, Fintype.card_fin]
    have hw' : ((Nat.clog 2 (P + 1) + (q + F.work (Fintype.card (Fin q))) + t : ℕ) : ℝ) ≤
        F.C₀ * (2 ^ q * Real.sqrt (2 ^ Nat.clog 2 (P + 1))) := by
      rw [← e]; exact hw
    have hG : Fintype.card (G q P (Nat.clog 2 (P + 1)) t (F.work (Fintype.card (Fin q)))) =
        (Nat.clog 2 (P + 1) + (q + F.work (Fintype.card (Fin q))) + t) + 3 * P +
          F.work (Fintype.card (Fin q)) := by
      rw [card_G]; omega
    have ha' : (F.work (Fintype.card (Fin q)) : ℝ) ≤ F.C₀ * 2 ^ q := by
      have h := F.work_le (Fintype.card (Fin q))
      rw [hcard] at h
      exact h
    rw [hG]
    push_cast
    push_cast at hw'
    linarith

end Layout

end Graded
