import GradedSynthesis.Precision.Circuit
import GradedSynthesis.Precision.BinSelect

/-!
# Preparation of the geometric superposition (Lemma 9.1)

Let `P = 2^(k+1)`. On an index register of `k = log₂(P/2)` qubits and two coin qubits, the circuit
`Coins.prep k` applies a unitary `PREP` with

`PREP |0,00⟩ = ∑_{x < P/2} 2^(-x-1) (|x,10⟩ + |x,11⟩ + |x,01⟩) + 2^(-P/2) |0,00⟩`.

* `ket x z₁ z₂`: the basis state `|x, z₁z₂⟩` of the two registers; `ket_injective`: for
  `x < P/2` these states are distinct, hence orthonormal.
* `geometric_preparation`: Lemma 9.1, for the circuit and for the circuit read backwards, which
  applies the adjoint of `PREP`. Neither circuit has a measurement.
-/

open Matrix

namespace Graded.Paper.GeometricPreparation

open Coins

/-- The basis state `|x, z₁z₂⟩` of the index register of `k` qubits and the two coins. -/
noncomputable def ket {k : ℕ} (x : ℕ) (z₁ z₂ : Bool) : Bits (Fin k ⊕ Fin 2) → ℂ :=
  Pi.single (enc x (z₁, z₂)) 1

/-- The states `|x, z₁z₂⟩` with `x < 2^k` are distinct basis states. -/
theorem ket_injective {k x x' : ℕ} (hx : x < 2 ^ k) (hx' : x' < 2 ^ k) {z₁ z₂ z₁' z₂' : Bool}
    (h : (ket x z₁ z₂ : Bits (Fin k ⊕ Fin 2) → ℂ) = ket x' z₁' z₂') :
    x = x' ∧ z₁ = z₁' ∧ z₂ = z₂' := by
  have he : (enc x (z₁, z₂) : Bits (Fin k ⊕ Fin 2)) = enc x' (z₁', z₂') := by
    by_contra hne
    have := congrFun h (enc x (z₁, z₂))
    simp [ket, hne] at this
  refine ⟨Nat.eq_of_testBit_eq fun i => ?_, by simpa [enc] using congrFun he (Sum.inr 0),
    by simpa [enc] using congrFun he (Sum.inr 1)⟩
  by_cases hi : i < k
  · simpa [enc] using congrFun he (Sum.inl ⟨i, hi⟩)
  · have hk : 2 ^ k ≤ 2 ^ i := Nat.pow_le_pow_right (by norm_num) (by omega)
    rw [Nat.testBit_lt_two_pow (hx.trans_le hk), Nat.testBit_lt_two_pow (hx'.trans_le hk)]

/-- `Rlog k` maps `|0,00⟩` to the state of the lemma. -/
private theorem column (k : ℕ) :
    Rlog k *ᵥ ket 0 false false =
      ∑ x ∈ Finset.range (2 ^ k),
        (2⁻¹ : ℂ) ^ (x + 1) • (ket x true false + ket x true true + ket x false true) +
      (2⁻¹ : ℂ) ^ (2 ^ k) • ket 0 false false := by
  have h0 : (enc 0 (false, false) : Bits (Fin k ⊕ Fin 2)) = fun _ => false := by
    funext v
    rcases v with i | j <;> simp [enc]
  funext y
  rw [ket, Matrix.mulVec_single_one, Matrix.col_apply, h0, Rlog_col]
  simp only [Pi.add_apply, Finset.sum_apply, Pi.smul_apply, ket, Pi.single_apply,
    Fintype.sum_prod_type, Fintype.sum_bool, smul_eq_mul, mul_ite, mul_one, mul_zero]
  congr 1
  refine Finset.sum_congr rfl fun x _ => ?_
  simp only [Bool.or_true, Bool.or_false, Bool.false_eq_true, true_and, false_and,
    if_false, mul_add, mul_ite, mul_one, mul_zero]
  ring

/-- `Rlog k` is unitary. -/
private theorem unitary (k : ℕ) : Rlog k ∈ Matrix.unitaryGroup (Bits (Fin k ⊕ Fin 2)) ℂ := by
  have hU : Circ.listOp (prep k) ∈ Matrix.unitaryGroup (Bits (CW k)) ℂ := Amp.listOp_mem_unitary _
  have hE := cleanEmb_isometry (Fin k ⊕ Fin 2) (Tmp k)
  have hR := Amp.intertwine_conjTranspose hU hE prep_mul_Ec
  rw [Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose]
  calc (Rlog k)ᴴ * Rlog k = (Ec k)ᴴ * (Ec k * (Rlog k)ᴴ) * Rlog k := by
        rw [← Matrix.mul_assoc (Ec k)ᴴ, hE, Matrix.one_mul]
    _ = (Ec k)ᴴ * ((Circ.listOp (prep k))ᴴ * (Ec k * Rlog k)) := by
        rw [← hR]; simp only [Matrix.mul_assoc]
    _ = (Ec k)ᴴ * (((Circ.listOp (prep k))ᴴ * Circ.listOp (prep k)) * Ec k) := by
        rw [← prep_mul_Ec]; simp only [Matrix.mul_assoc]
    _ = 1 := by
        rw [← Matrix.star_eq_conjTranspose, (Matrix.mem_unitaryGroup_iff').1 hU,
          Matrix.one_mul, hE]

/-- **Lemma 9.1 (preparation of the geometric superposition).** Let `P = 2^(k+1)`, so that the
index register has `k = log₂(P/2)` qubits. There is a unitary `PREP` on the index register and the
two coins such that:

* `PREP |0,00⟩ = ∑_{x < P/2} 2^(-x-1) (|x,10⟩ + |x,11⟩ + |x,01⟩) + 2^(-P/2) |0,00⟩`;
* the gates `prep k` apply `PREP`, and the same gates in reverse order apply its adjoint, exactly
  and without measurements: for arbitrary inputs to the index and coin registers, the temporary
  qubits start in `|0⟩` and are returned to `|0⟩`;
* in either direction all gates are elementary, there are `19 P - 18` of them, `6 P - 8` of these
  are Toffoli gates, and there are `2 log₂ P + 4` qubits, the temporary ones included.

The count here is that of the Toffoli instructions; `geometric_preparation_cliffordT` gives the
bounds for the `T` count of the paper. -/
theorem geometric_preparation {k P : ℕ} (hP : P = 2 ^ (k + 1)) :
    ∃ PREP ∈ Matrix.unitaryGroup (Bits (Fin k ⊕ Fin 2)) ℂ,
      PREP *ᵥ ket 0 false false =
        ∑ x ∈ Finset.range (P / 2),
          (2⁻¹ : ℂ) ^ (x + 1) • (ket x true false + ket x true true + ket x false true) +
        (2⁻¹ : ℂ) ^ (P / 2) • ket 0 false false ∧
      (Circ.listOp (prep k) * cleanEmb (Fin k ⊕ Fin 2) (Tmp k) =
          cleanEmb (Fin k ⊕ Fin 2) (Tmp k) * PREP ∧
        (∀ g ∈ prep k, g.Elem) ∧ (prep k).length = 19 * P - 18 ∧
        ((prep k).map Gate.tof).sum = 6 * P - 8) ∧
      (Circ.listOp (prep k).reverse * cleanEmb (Fin k ⊕ Fin 2) (Tmp k) =
          cleanEmb (Fin k ⊕ Fin 2) (Tmp k) * PREPᴴ ∧
        (∀ g ∈ (prep k).reverse, g.Elem) ∧ (prep k).reverse.length = 19 * P - 18 ∧
        ((prep k).reverse.map Gate.tof).sum = 6 * P - 8) ∧
      Fintype.card ((Fin k ⊕ Fin 2) ⊕ Tmp k) = 2 * Nat.log 2 P + 4 := by
  subst hP
  have hel : ∀ g ∈ prep k, g.Elem := Precision.elem_of_ofList prep_elem
  have hlen : (prep k).length = 19 * 2 ^ (k + 1) - 18 := by
    have h := opCount_prep (k := k)
    rw [Circ.opCount_ofList] at h
    rw [pow_succ]
    omega
  have htof : ((prep k).map Gate.tof).sum = 6 * 2 ^ (k + 1) - 8 := by
    have h := tofCount_prep (k := k)
    rw [Circ.tofCount_ofList] at h
    rw [pow_succ]
    omega
  have hhalf : 2 ^ (k + 1) / 2 = 2 ^ k := by
    rw [pow_succ]
    omega
  refine ⟨Rlog k, unitary k, by rw [hhalf]; exact column k, ⟨prep_mul_Ec, hel, hlen, htof⟩,
    ⟨?_, fun g hg => hel g (List.mem_reverse.1 hg), by rw [List.length_reverse, hlen],
      by rw [List.map_reverse, List.sum_reverse, htof]⟩, ?_⟩
  · rw [Amp.listOp_reverse_eq (Amp.prep_gates k)]
    exact Amp.intertwine_conjTranspose (Amp.listOp_mem_unitary _) (cleanEmb_isometry _ _)
      prep_mul_Ec
  · rw [Nat.log_pow (by norm_num), card_CW]
    ring

end Graded.Paper.GeometricPreparation
