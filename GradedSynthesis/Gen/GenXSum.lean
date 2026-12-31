import GradedSynthesis.Gen.CallXBound
import GradedSynthesis.Level.AsymSum
import GradedSynthesis.Level.AsymPoly

/-!
# Polynomial bounds of the unrolled recursion (Theorem 2.2)

The bounds `Acall`, `ncall` and `Scall` of the recursive description unroll at the plan of the
schedule into sums over the depths `j ≤ k` of the local parts at the internal labels `λ_j`,
weighted by the numbers of invocations `E_j`, plus the leaf term (Gen/CallXBound.lean). With
`λ_j ≤ 1 + I_j` and `Σ_{j ≤ k} E_j 2^{I_j} ≤ 2d` (Eqs. (214)–(216)):

* `two_pow_unL_le`: `2^{λ_j} ≤ 2 · 2^{I_j}`; `unL_le`: `λ_j ≤ l + 1`;
* `EE_leaf_le`: the leaf term `E_{k+1} 2^{λ_{k+1}} ≤ 3 · 2^{10} d²`;
* **`unrolled_le`**: if the local parts at the labels `λ` are at most `Q · 2^λ`, the unrolled sum
  is at most `2^{12} Q d²`, where `d = 2^l`;
* **`Acall_poly`**, **`ncall_poly`**, **`Scall_poly`**: the bounds of the recursive description
  at the root (`Li = 0`): `2^{12} (Q_A + (k + 1) c_r Q_n) d²`, `2^{12} Q_n d²` and `2^{12} Q_S d²`
  when the local costs, evaluation counts and sizes at the labels `λ ≤ l + 1` are at most
  `Q_A 2^λ`, `Q_n 2^λ` and `Q_S 2^λ`.
-/

open Finset

namespace Graded

namespace Gen

open Graded.Level Graded.Level.Pub Graded.Depth

namespace CallRec

variable {l : ℕ} (hl : 4095 ≤ l)

include hl

/-- The internal labels are at most `l`. -/
lemma II_le_l {j : ℕ} (hj : j ≤ kk l) : II l j ≤ l := by
  have h1 := two_pow_II_le_d hl hj
  have h2 : 2 ^ II l j ≤ 2 ^ l := le_trans (Nat.le_mul_of_pos_left _ (by omega)) h1
  exact (Nat.pow_le_pow_iff_right (by norm_num)).1 h2

/-- `2^{λ_j} ≤ 2 · 2^{I_j}`. -/
lemma two_pow_unL_le {j : ℕ} (hj : j ≤ kk l + 1) :
    2 ^ unL (dLab (plan l)) (kk l) 0 j ≤ 2 * 2 ^ II l j := by
  have h := unL_plan_le hl j hj
  calc 2 ^ unL (dLab (plan l)) (kk l) 0 j ≤ 2 ^ (1 + II l j) :=
        Nat.pow_le_pow_right (by norm_num) h
    _ = 2 * 2 ^ II l j := by rw [pow_add, pow_one]

/-- The labels of the unrolled recursion are at most `l + 1`. -/
lemma unL_le {j : ℕ} (hj : j ≤ kk l + 1) : unL (dLab (plan l)) (kk l) 0 j ≤ l + 1 := by
  rcases j with _ | j
  · simp [unL]
  · rw [unL_plan hl j (by omega)]
    have := II_le_l hl (j := j) (by omega)
    omega

/-- **The leaf term**: `E_{k+1} 2^{λ_{k+1}} ≤ 3 · 2^{10} d²`. -/
lemma EE_leaf_le :
    EE l (kk l + 1) * 2 ^ unL (dLab (plan l)) (kk l) 0 (kk l + 1) ≤ 3 * 2 ^ 10 * (2 ^ l) ^ 2 := by
  rw [unL_plan hl (kk l) le_rfl, EE_succ]
  have h1 := EE_two_pow_II_le hl (le_refl (kk l))
  have h4 := pow_four_mul_le hl
  have h3 : (l + 1) ^ 3 * 4 ^ LL l ≤ (l + 1) ^ 4 * 4 ^ LL l :=
    Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by omega) (by omega))
  have hE : EE l (kk l) * 2 ^ II l (kk l) ≤ 2 ^ l := h1.trans (h3.trans h4)
  have hf : fc l (kk l) ≤ l + 9 := by
    have := hcL_le hl 0
    rwa [hcL_eq_fc, Nat.sub_zero] at this
  have hF : 2 ^ fc l (kk l) ≤ 2 ^ 9 * 2 ^ l := by
    calc 2 ^ fc l (kk l) ≤ 2 ^ (l + 9) := Nat.pow_le_pow_right (by norm_num) hf
      _ = 2 ^ 9 * 2 ^ l := by rw [pow_add, mul_comm]
  calc 3 * 2 ^ fc l (kk l) * EE l (kk l) * 2 ^ (1 + II l (kk l))
      = 6 * 2 ^ fc l (kk l) * (EE l (kk l) * 2 ^ II l (kk l)) := by
        rw [pow_add, pow_one]; ring
    _ ≤ 6 * (2 ^ 9 * 2 ^ l) * 2 ^ l := Nat.mul_le_mul (Nat.mul_le_mul_left _ hF) hE
    _ = 3 * 2 ^ 10 * (2 ^ l) ^ 2 := by ring

/-- **The unrolled sums are polynomial**: if the local parts at the labels `λ_j` are at most
`Q · 2^{λ_j}` and the leaf part at most `Q · 2^{λ_{k+1}}`, the unrolled sum is at most
`2^{12} Q d²`. -/
theorem unrolled_le (f : ℕ → ℕ → ℕ) (g : ℕ → ℕ) (Q : ℕ)
    (hf : ∀ j, j ≤ kk l → f (kk l - j) (unL (dLab (plan l)) (kk l) 0 j) ≤
      Q * 2 ^ unL (dLab (plan l)) (kk l) 0 j)
    (hg : g (unL (dLab (plan l)) (kk l) 0 (kk l + 1)) ≤
      Q * 2 ^ unL (dLab (plan l)) (kk l) 0 (kk l + 1)) :
    ∑ j ∈ range (kk l + 1), EE l j * f (kk l - j) (unL (dLab (plan l)) (kk l) 0 j) +
        EE l (kk l + 1) * g (unL (dLab (plan l)) (kk l) 0 (kk l + 1)) ≤
      2 ^ 12 * Q * (2 ^ l) ^ 2 := by
  have hs : ∑ j ∈ range (kk l + 1), EE l j * f (kk l - j) (unL (dLab (plan l)) (kk l) 0 j) ≤
      ∑ j ∈ range (kk l + 1), 2 * Q * (EE l j * 2 ^ II l j) := by
    refine sum_le_sum fun j hj => ?_
    have hj' : j ≤ kk l := by have := mem_range.1 hj; omega
    have e1 := hf j hj'
    have e2 := two_pow_unL_le hl (j := j) (by omega)
    calc EE l j * f (kk l - j) (unL (dLab (plan l)) (kk l) 0 j)
        ≤ EE l j * (Q * (2 * 2 ^ II l j)) :=
          Nat.mul_le_mul_left _ (e1.trans (Nat.mul_le_mul_left _ e2))
      _ = 2 * Q * (EE l j * 2 ^ II l j) := by ring
  have hs2 : ∑ j ∈ range (kk l + 1), 2 * Q * (EE l j * 2 ^ II l j) ≤ 2 * Q * (2 * 2 ^ l) := by
    rw [← mul_sum]
    exact Nat.mul_le_mul_left _ (sum_EE_II_le hl)
  have hL : EE l (kk l + 1) * g (unL (dLab (plan l)) (kk l) 0 (kk l + 1)) ≤
      Q * (3 * 2 ^ 10 * (2 ^ l) ^ 2) := by
    calc EE l (kk l + 1) * g (unL (dLab (plan l)) (kk l) 0 (kk l + 1))
        ≤ EE l (kk l + 1) * (Q * 2 ^ unL (dLab (plan l)) (kk l) 0 (kk l + 1)) :=
          Nat.mul_le_mul_left _ hg
      _ = Q * (EE l (kk l + 1) * 2 ^ unL (dLab (plan l)) (kk l) 0 (kk l + 1)) := by ring
      _ ≤ Q * (3 * 2 ^ 10 * (2 ^ l) ^ 2) := Nat.mul_le_mul_left _ (EE_leaf_le hl)
  have hd : 2 ^ l ≤ (2 ^ l) ^ 2 := by
    rw [sq]; exact Nat.le_mul_of_pos_left _ (by positivity)
  calc _ ≤ 2 * Q * (2 * 2 ^ l) + Q * (3 * 2 ^ 10 * (2 ^ l) ^ 2) := Nat.add_le_add (hs.trans hs2) hL
    _ ≤ 2 * Q * (2 * (2 ^ l) ^ 2) + Q * (3 * 2 ^ 10 * (2 ^ l) ^ 2) := by gcongr
    _ ≤ 2 ^ 12 * Q * (2 ^ l) ^ 2 := by nlinarith [Nat.zero_le (Q * (2 ^ l) ^ 2)]

section Root

variable (AL nL : ℕ → ℕ → ℕ → ℕ) (AI nI : ℕ → ℕ → ℕ → ℕ → ℕ)

/-- **The evaluation count of the recursive description at the root**: `2^{12} Q_n d²`. -/
theorem ncall_poly (Lr Lc Qn : ℕ)
    (hI : ∀ h L, h ≤ kk l → L ≤ l + 1 → nI h Lr Lc L ≤ Qn * 2 ^ L)
    (hL : ∀ L, L ≤ l + 1 → nL Lr Lc L ≤ Qn * 2 ^ L) :
    ncall (plan l) nL nI (kk l + 1) Lr Lc 0 ≤ 2 ^ 12 * Qn * (2 ^ l) ^ 2 :=
  (ncall_unroll nL nI Lr Lc).trans (unrolled_le hl (fun h L => nI h Lr Lc L)
    (fun L => nL Lr Lc L) Qn
    (fun j hj => hI _ _ (Nat.sub_le _ _) (unL_le hl (by omega)))
    (hL _ (unL_le hl le_rfl)))

/-- **The fixed cost of the recursive description at the root**:
`2^{12} (Q_A + (k + 1) c_r Q_n) d²`. -/
theorem Acall_poly (Lr Lc QA Qn cr : ℕ)
    (hAI : ∀ h L, h ≤ kk l → L ≤ l + 1 → AI h Lr Lc L ≤ QA * 2 ^ L)
    (hAL : ∀ L, L ≤ l + 1 → AL Lr Lc L ≤ QA * 2 ^ L)
    (hI : ∀ h L, h ≤ kk l → L ≤ l + 1 → nI h Lr Lc L ≤ Qn * 2 ^ L)
    (hL : ∀ L, L ≤ l + 1 → nL Lr Lc L ≤ Qn * 2 ^ L) :
    Acall (plan l) AL nL AI nI cr (kk l + 1) Lr Lc 0 ≤
      2 ^ 12 * QA * (2 ^ l) ^ 2 + (kk l + 1) * cr * (2 ^ 12 * Qn * (2 ^ l) ^ 2) := by
  have h1 := Acall_le (plan l) AL nL AI nI cr (kk l + 1) Lr Lc 0
  have h2 := (Acall_unroll AL nL AI nI Lr Lc).trans (unrolled_le hl (fun h L => AI h Lr Lc L)
    (fun L => AL Lr Lc L) QA
    (fun j hj => hAI _ _ (Nat.sub_le _ _) (unL_le hl (by omega)))
    (hAL _ (unL_le hl le_rfl)))
  have h3 := ncall_poly hl nL nI Lr Lc Qn hI hL
  calc _ ≤ Acall (plan l) AL nL AI nI 0 (kk l + 1) Lr Lc 0 +
        (kk l + 1) * cr * ncall (plan l) nL nI (kk l + 1) Lr Lc 0 := h1
    _ ≤ _ := Nat.add_le_add h2 (Nat.mul_le_mul_left _ h3)

variable (SL : ℕ → ℕ → ℕ → ℕ) (SI : ℕ → ℕ → ℕ → ℕ → ℕ) in
/-- **The size of the recursive description at the root**: `2^{12} Q_S d²`. -/
theorem Scall_poly (Lr Lc QS : ℕ)
    (hI : ∀ h L, h ≤ kk l → L ≤ l + 1 → SI h Lr Lc L ≤ QS * 2 ^ L)
    (hL : ∀ L, L ≤ l + 1 → SL Lr Lc L ≤ QS * 2 ^ L) :
    Scall (plan l) SL SI (kk l + 1) Lr Lc 0 ≤ 2 ^ 12 * QS * (2 ^ l) ^ 2 :=
  (Scall_unroll SL SI Lr Lc).trans (unrolled_le hl (fun h L => SI h Lr Lc L)
    (fun L => SL Lr Lc L) QS
    (fun j hj => hI _ _ (Nat.sub_le _ _) (unL_le hl (by omega)))
    (hL _ (unL_le hl le_rfl)))

end Root

end CallRec

end Gen

end Graded
