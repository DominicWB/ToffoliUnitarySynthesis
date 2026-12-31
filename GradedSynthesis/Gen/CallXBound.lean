import GradedSynthesis.Gen.CallRecCost
import GradedSynthesis.Level.AsymUnroll

/-!
# The costs and sizes of the recursive description, unrolled (Theorem 2.2)

The bounds `Acall`, `ncall` and `Scall` of Gen/CallRecCost.lean follow the recursion of the
call circuits: at height `h + 1` the local part plus `3 · 2^{hc}` times the bound of a child call
with `Lin (h + 1) + 1` more internal label bits. As for the operation counts of the call circuits
(Level/AsymUnroll.lean), they unroll from the root height into sums over the depths `j ≤ k` of
the local parts at the internal labels `λ_j`, weighted by the numbers of invocations `E_j`:

* `Acall_le`: the cost of the numbering evaluations of the children (`cr` per level) is at most
  `h · cr` per evaluation: `Acall … cr h ≤ Acall … 0 h + h · cr · ncall h`;
* **`Acall_unroll`**, **`ncall_unroll`**, **`Scall_unroll`**: at the plan of the schedule and the
  root (`Li = 0`), the unrolled sums.
-/

open Finset

namespace Graded

namespace Gen

open Exec Graded.Level Graded.Level.Pub Graded.Round Graded.Depth Graded.Prog

namespace CallRec

variable {l : ℕ} (P : Plan l)
  (AL nL : ℕ → ℕ → ℕ → ℕ) (AI nI : ℕ → ℕ → ℕ → ℕ → ℕ)

/-- **The evaluations of the numbering cost at most `h · cr` more per evaluation.** -/
theorem Acall_le (cr : ℕ) : ∀ h Lr Lc Li,
    Acall P AL nL AI nI cr h Lr Lc Li ≤
      Acall P AL nL AI nI 0 h Lr Lc Li + h * cr * ncall P nL nI h Lr Lc Li
  | 0, Lr, Lc, Li => by simp [Acall]
  | h + 1, Lr, Lc, Li => by
    have ih := Acall_le cr h Lr Lc (Lch P h Li)
    simp only [Acall, ncall, mul_zero, add_zero]
    set S := 3 * 2 ^ hcL l h
    set a := Acall P AL nL AI nI cr h Lr Lc (Lch P h Li)
    set a0 := Acall P AL nL AI nI 0 h Lr Lc (Lch P h Li)
    set n := ncall P nL nI h Lr Lc (Lch P h Li)
    have e : (h + 1) * cr * (nI h Lr Lc Li + S * n) ≥ S * (h * cr * n) + S * (n * cr) := by
      have : (h + 1) * cr * (S * n) = S * (h * cr * n) + S * (n * cr) := by ring
      nlinarith [Nat.zero_le ((h + 1) * cr * nI h Lr Lc Li)]
    calc AI h Lr Lc Li + S * (a + n * cr)
        ≤ AI h Lr Lc Li + S * (a0 + h * cr * n + n * cr) := by gcongr
      _ = AI h Lr Lc Li + S * a0 + (S * (h * cr * n) + S * (n * cr)) := by ring
      _ ≤ AI h Lr Lc Li + S * a0 + (h + 1) * cr * (nI h Lr Lc Li + S * n) := by omega

lemma Lch_eq (h Li : ℕ) : Lch P h Li = Li + dLab P h := by
  show Li + P.Lin (h + 1) + 1 = Li + (P.Lin (h + 1) + 1)
  omega

/-- **The fixed costs of the recursive description, unrolled** at the plan of the schedule. -/
theorem Acall_unroll (Lr Lc : ℕ) :
    Acall (plan l) AL nL AI nI 0 (kk l + 1) Lr Lc 0 ≤
      ∑ j ∈ range (kk l + 1), EE l j * AI (kk l - j) Lr Lc (unL (dLab (plan l)) (kk l) 0 j) +
        EE l (kk l + 1) * AL Lr Lc (unL (dLab (plan l)) (kk l) 0 (kk l + 1)) := by
  have h := unroll_le_leaf (X := fun h L => Acall (plan l) AL nL AI nI 0 h Lr Lc L)
    (A := fun h L => AI h Lr Lc L) (M := mulI l) (δ := dLab (plan l)) (K := kk l)
    (fun h L => by
      show Acall (plan l) AL nL AI nI 0 (h + 1) Lr Lc L ≤ _
      simp only [Acall, mul_zero, add_zero, Lch_eq, mulI]
      exact le_rfl) 0
  rw [unE_plan (kk l + 1) le_rfl] at h
  refine h.trans (le_of_eq ?_)
  congr 1
  refine sum_congr rfl fun j hj => ?_
  rw [unE_plan j (by have := mem_range.1 hj; omega)]

/-- **The numbering evaluations of the recursive description, unrolled.** -/
theorem ncall_unroll (Lr Lc : ℕ) :
    ncall (plan l) nL nI (kk l + 1) Lr Lc 0 ≤
      ∑ j ∈ range (kk l + 1), EE l j * nI (kk l - j) Lr Lc (unL (dLab (plan l)) (kk l) 0 j) +
        EE l (kk l + 1) * nL Lr Lc (unL (dLab (plan l)) (kk l) 0 (kk l + 1)) := by
  have h := unroll_le_leaf (X := fun h L => ncall (plan l) nL nI h Lr Lc L)
    (A := fun h L => nI h Lr Lc L) (M := mulI l) (δ := dLab (plan l)) (K := kk l)
    (fun h L => by
      show ncall (plan l) nL nI (h + 1) Lr Lc L ≤ _
      simp only [ncall, Lch_eq, mulI]
      exact le_rfl) 0
  rw [unE_plan (kk l + 1) le_rfl] at h
  refine h.trans (le_of_eq ?_)
  congr 1
  refine sum_congr rfl fun j hj => ?_
  rw [unE_plan j (by have := mem_range.1 hj; omega)]

variable (SL : ℕ → ℕ → ℕ → ℕ) (SI : ℕ → ℕ → ℕ → ℕ → ℕ) in
/-- **The size of the recursive description, unrolled.** -/
theorem Scall_unroll (Lr Lc : ℕ) :
    Scall (plan l) SL SI (kk l + 1) Lr Lc 0 ≤
      ∑ j ∈ range (kk l + 1), EE l j * SI (kk l - j) Lr Lc (unL (dLab (plan l)) (kk l) 0 j) +
        EE l (kk l + 1) * SL Lr Lc (unL (dLab (plan l)) (kk l) 0 (kk l + 1)) := by
  have h := unroll_le_leaf (X := fun h L => Scall (plan l) SL SI h Lr Lc L)
    (A := fun h L => SI h Lr Lc L) (M := mulI l) (δ := dLab (plan l)) (K := kk l)
    (fun h L => by
      show Scall (plan l) SL SI (h + 1) Lr Lc L ≤ _
      simp only [Scall, Lch_eq, mulI]
      exact le_rfl) 0
  rw [unE_plan (kk l + 1) le_rfl] at h
  refine h.trans (le_of_eq ?_)
  congr 1
  refine sum_congr rfl fun j hj => ?_
  rw [unE_plan j (by have := mem_range.1 hj; omega)]

end CallRec

end Gen

end Graded
