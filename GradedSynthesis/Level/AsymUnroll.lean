import GradedSynthesis.Level.AsymRec
import GradedSynthesis.Level.WPlan

/-!
# Unrolling the cost recursion from the root (Section 7.4)

A recursion `X (h + 1) L ≤ A h L + M h · X h (L + δ h)` (the costs of a call at height `h + 1` with
`L` internal label bits: its local costs, `M h` child calls, each with `δ h` more label bits)
unrolls from the top height `K + 1` into a sum over the depths `j ≤ K`:

`X (K + 1) L₀ ≤ Σ_{j ≤ K} e_j A (K - j) λ_j + e_{K+1} X 0 λ_{K+1}`,

with the multiplicities `e_0 = 1`, `e_{j+1} = M (K - j) e_j` and the labels `λ_0 = L₀`,
`λ_{j+1} = λ_j + δ (K - j)` (`unroll_le`).

For the plans of the schedule (`Pub.plan l`, `K = k = kk l`) the multiplicities are the numbers of
invocations `E_j` (`unE_plan`: `e_j = E_j`, `E_{j+1} = 3 s_j E_j`) and, from the root (`λ_0 = 0`),
the internal label of a call at depth `j + 1` has `1 + I_j` bits (`unL_plan`): the cell labels of
`a_i` bits and one direction bit at each depth `i < j`, and the root's direction.
-/

open Finset

set_option linter.unusedSectionVars false

namespace Graded

namespace Level

open Prog Round Depth

section Unroll

variable (M δ : ℕ → ℕ) (K : ℕ)

/-- The multiplicities from the top: `e_0 = 1`, `e_{j+1} = M (K - j) e_j`. -/
def unE : ℕ → ℕ
  | 0 => 1
  | j + 1 => M (K - j) * unE j

/-- The labels from the top: `λ_0 = L₀`, `λ_{j+1} = λ_j + δ (K - j)`. -/
def unL (L₀ : ℕ) : ℕ → ℕ
  | 0 => L₀
  | j + 1 => unL L₀ j + δ (K - j)

variable {M δ K}

/-- **Unrolling a cost recursion from the top height `K + 1`.** -/
theorem unroll_le {X A : ℕ → ℕ → ℕ}
    (hX : ∀ h L, X (h + 1) L ≤ A h L + M h * X h (L + δ h)) (L₀ : ℕ) :
    ∀ J, J ≤ K + 1 → X (K + 1) L₀ ≤
      ∑ j ∈ range J, unE M K j * A (K - j) (unL δ K L₀ j) +
        unE M K J * X (K + 1 - J) (unL δ K L₀ J)
  | 0, _ => by simp [unE, unL]
  | J + 1, hJ => by
    have ih := unroll_le hX L₀ J (by omega)
    have e1 : K + 1 - J = (K - J) + 1 := by omega
    have e2 : K + 1 - (J + 1) = K - J := by omega
    have hs := hX (K - J) (unL δ K L₀ J)
    rw [← e1] at hs
    rw [sum_range_succ, e2]
    simp only [unE, unL]
    calc X (K + 1) L₀ ≤ ∑ j ∈ range J, unE M K j * A (K - j) (unL δ K L₀ j) +
          unE M K J * X (K + 1 - J) (unL δ K L₀ J) := ih
      _ ≤ ∑ j ∈ range J, unE M K j * A (K - j) (unL δ K L₀ j) +
          unE M K J * (A (K - J) (unL δ K L₀ J) +
            M (K - J) * X (K - J) (unL δ K L₀ J + δ (K - J))) :=
          Nat.add_le_add_left (Nat.mul_le_mul_left _ hs) _
      _ = _ := by ring

/-- **The unrolled recursion** down to the leaves. -/
theorem unroll_le_leaf {X A : ℕ → ℕ → ℕ}
    (hX : ∀ h L, X (h + 1) L ≤ A h L + M h * X h (L + δ h)) (L₀ : ℕ) :
    X (K + 1) L₀ ≤ ∑ j ∈ range (K + 1), unE M K j * A (K - j) (unL δ K L₀ j) +
      unE M K (K + 1) * X 0 (unL δ K L₀ (K + 1)) := by
  have h := unroll_le hX L₀ (K + 1) le_rfl
  rwa [Nat.sub_self] at h

end Unroll

/-! ### The plans of the schedule -/

section Plan

open Pub

variable {l : ℕ} (hl : 4095 ≤ l)

/-- The number of time slots of an invocation at height `h + 1` is `s_{k-h}`. -/
lemma hcL_eq_fc (l h : ℕ) : hcL l h = fc l (kk l - h) := rfl

/-- The multiplicities of the costs of the invocations. -/
def mulI (l : ℕ) (h : ℕ) : ℕ := 3 * 2 ^ hcL l h

/-- The label growth of the plan. -/
def dLab (P : Plan l) (h : ℕ) : ℕ := P.Lin (h + 1) + 1

/-- **The multiplicities are the numbers of invocations**: `e_j = E_j` for `j ≤ k + 1`. -/
lemma unE_plan : ∀ j, j ≤ kk l + 1 → unE (mulI l) (kk l) j = EE l j
  | 0, _ => rfl
  | j + 1, hj => by
    have ih := unE_plan j (by omega)
    simp only [unE, ih, mulI, EE_succ]
    have : hcL l (kk l - j) = fc l j := by
      show fc l (kk l - (kk l - j)) = fc l j
      rw [Nat.sub_sub_self (by omega)]
    rw [this]

include hl in
/-- **The internal labels from the root**: a call at depth `j + 1 ≤ k + 1` has `1 + I_j` internal
label bits. -/
lemma unL_plan : ∀ j, j ≤ kk l → unL (dLab (plan l)) (kk l) 0 (j + 1) = 1 + II l j
  | 0, _ => by
    simp only [unL, dLab, II, range_zero, sum_empty, Nat.sub_zero]
    rw [plan_Lin_top hl]
    rfl
  | j + 1, hj => by
    have ih := unL_plan j (by omega)
    have e : unL (dLab (plan l)) (kk l) 0 (j + 1 + 1) =
        unL (dLab (plan l)) (kk l) 0 (j + 1) + dLab (plan l) (kk l - (j + 1)) := rfl
    rw [e, ih, II_succ]
    unfold dLab
    rw [show kk l - (j + 1) + 1 = kk l - j by omega, plan_Lin hl (by omega : kk l - j ≤ kk l),
      Nat.sub_sub_self (by omega : j ≤ kk l)]
    ring

include hl in
/-- The internal label of a call at depth `j ≤ k + 1` has at most `1 + I_j` bits. -/
lemma unL_plan_le (j : ℕ) (hj : j ≤ kk l + 1) :
    unL (dLab (plan l)) (kk l) 0 j ≤ 1 + II l j := by
  rcases j with _ | j
  · simp [unL]
  · rw [unL_plan hl j (by omega), II_succ]
    omega

end Plan

/-! ### The unrolled bounds -/

section Bounds

open Pub

variable {l : ℕ} (P : Plan l) (Lr Lc : ℕ)

/-- The local Toffoli costs of an invocation at height `h + 1`, with its time slots. -/
noncomputable def AT (h Li : ℕ) : ℕ := locT P h Lr Lc Li + 2 * wordT l h Lc + 2 ^ hcL l h * slotT l h

/-- The local operation costs of an invocation at height `h + 1`, with its time slots. -/
noncomputable def AO (h Li : ℕ) : ℕ :=
  locO P h Lr Lc Li + 2 * wordO P h Lr Lc Li + 2 ^ hcL l h * slotO l h

lemma Tn_rec (h Li : ℕ) :
    Tn P (h + 1) Lr Lc Li ≤ AT P Lr Lc h Li + mulI l h * Tn P h Lr Lc (Li + dLab P h) := by
  rw [Tn_succ]
  have e : Lch P h Li = Li + dLab P h := by
    show Li + P.Lin (h + 1) + 1 = Li + (P.Lin (h + 1) + 1)
    omega
  rw [e]
  unfold AT mulI
  apply le_of_eq
  ring

lemma On_rec (h Li : ℕ) :
    On P (h + 1) Lr Lc Li ≤ AO P Lr Lc h Li + mulI l h * On P h Lr Lc (Li + dLab P h) := by
  rw [On_succ]
  have e : Lch P h Li = Li + dLab P h := by
    show Li + P.Lin (h + 1) + 1 = Li + (P.Lin (h + 1) + 1)
    omega
  rw [e]
  unfold AO mulI
  apply le_of_eq
  ring

lemma Wn_rec (h Li : ℕ) :
    Wn P (h + 1) Lr Lc Li ≤ locW P h Lr Lc Li + (fun _ => 1) h * Wn P h Lr Lc (Li + dLab P h) := by
  rw [Wn_succ]
  have e : Lch P h Li = Li + dLab P h := by
    show Li + P.Lin (h + 1) + 1 = Li + (P.Lin (h + 1) + 1)
    omega
  rw [e]
  simp

variable {P}

/-- The multiplicities of the wire recursion are one. -/
lemma unE_one (K : ℕ) : ∀ j, unE (fun _ => 1) K j = 1
  | 0 => rfl
  | j + 1 => by simp only [unE, unE_one K j, one_mul]

variable (hl : 4095 ≤ l)
include hl

/-- **The Toffoli bound of the root call, unrolled**: the local costs of the `E_j` invocations at
every depth `j ≤ k`, with internal labels `λ_j`, and the `E_{k+1}` leaf-level calls. -/
theorem Tn_unroll :
    Tn (plan l) (kk l + 1) Lr Lc 0 ≤
      ∑ j ∈ range (kk l + 1), EE l j * AT (plan l) Lr Lc (kk l - j)
          (unL (dLab (plan l)) (kk l) 0 j) +
        EE l (kk l + 1) * leafTn (plan l) Lc := by
  have h := unroll_le_leaf (X := fun h L => Tn (plan l) h Lr Lc L) (A := AT (plan l) Lr Lc)
    (M := mulI l) (δ := dLab (plan l)) (K := kk l) (fun h L => Tn_rec (plan l) Lr Lc h L) 0
  rw [unE_plan (kk l + 1) le_rfl] at h
  refine h.trans (le_of_eq ?_)
  congr 1
  refine sum_congr rfl fun j hj => ?_
  rw [unE_plan j (by have := mem_range.1 hj; omega)]

/-- **The operation bound of the root call, unrolled.** -/
theorem On_unroll :
    On (plan l) (kk l + 1) Lr Lc 0 ≤
      ∑ j ∈ range (kk l + 1), EE l j * AO (plan l) Lr Lc (kk l - j)
          (unL (dLab (plan l)) (kk l) 0 j) +
        EE l (kk l + 1) * leafOn (plan l) Lr Lc (unL (dLab (plan l)) (kk l) 0 (kk l + 1)) := by
  have h := unroll_le_leaf (X := fun h L => On (plan l) h Lr Lc L) (A := AO (plan l) Lr Lc)
    (M := mulI l) (δ := dLab (plan l)) (K := kk l) (fun h L => On_rec (plan l) Lr Lc h L) 0
  rw [unE_plan (kk l + 1) le_rfl] at h
  refine h.trans (le_of_eq ?_)
  congr 1
  refine sum_congr rfl fun j hj => ?_
  rw [unE_plan j (by have := mem_range.1 hj; omega)]

omit hl in
/-- **The wire bound of the root call, unrolled**: the local wires of one invocation at every
depth `j ≤ k` and those of one leaf-level call. -/
theorem Wn_unroll :
    Wn (plan l) (kk l + 1) Lr Lc 0 ≤
      ∑ j ∈ range (kk l + 1), locW (plan l) (kk l - j) Lr Lc (unL (dLab (plan l)) (kk l) 0 j) +
        leafWn (plan l) Lr Lc (unL (dLab (plan l)) (kk l) 0 (kk l + 1)) := by
  have h := unroll_le_leaf (X := fun h L => Wn (plan l) h Lr Lc L)
    (A := fun h L => locW (plan l) h Lr Lc L) (M := fun _ => 1) (δ := dLab (plan l))
    (K := kk l) (fun h L => Wn_rec (plan l) Lr Lc h L) 0
  simp only [unE_one, one_mul] at h
  exact h

end Bounds

end Level

end Graded
