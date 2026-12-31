import GradedSynthesis.Closures.PaperForms.CallCosts
import GradedSynthesis.Level.SelectionCost.SelectionToffoli
import GradedSynthesis.Level.SelectionCost.SelectionOperations

/-!
# The sums over the calls of a single program (Section 7.4)

One application of a program of dimension `d = 2^l` makes `E_ℓ` calls at depth `ℓ`. The bounds of
Lemma 7.4 on the instruction bits, the operations and the indicators of all the calls:

* `instructionBits l`: the number `Σ_e K_e` of instruction bits, `bitsRead_root`: it is the number
  counted along the calls, and `instructionBits_le`: it is `O(d)`;
* `opsApart_root_le`: the operations apart from the binary linear maps are `O(d)` for a fixed
  program;
* `indicators l ℓ`: the number `A_τ` of indicators of a call at depth `ℓ`, and
  `sum_indicators_le`: `Σ_τ A_τ = O(d^{98/100} n^4)`; `card_callIndicators_eq` and
  `indicatorCount_root`: the circuits compute exactly these numbers of indicators;
* `mapInputs_le_indicators`, `indicatorSum_le`: the qubits that the linear maps of the calls read
  are at most these numbers of indicators, for each call and in total.
-/

namespace Graded.Paper.SingleProgram

open Finset Level Level.Pub Prog Round Depth Supply Bank SelectionCost ControlledPrograms

/-- **Unrolling an exact recursion** from the top height `K + 1`. -/
theorem unroll_eq {M δ : ℕ → ℕ} {K : ℕ} {X A : ℕ → ℕ → ℕ}
    (hX : ∀ h L, X (h + 1) L = A h L + M h * X h (L + δ h)) (L₀ : ℕ) :
    ∀ J, J ≤ K + 1 → X (K + 1) L₀ =
      ∑ j ∈ range J, unE M K j * A (K - j) (unL δ K L₀ j) +
        unE M K J * X (K + 1 - J) (unL δ K L₀ J)
  | 0, _ => by simp [unE, unL]
  | J + 1, hJ => by
    have e1 : K + 1 - J = K - J + 1 := by omega
    have e2 : K + 1 - (J + 1) = K - J := by omega
    rw [unroll_eq hX L₀ J (by omega), e1, hX, sum_range_succ, e2]
    simp only [unE, unL]
    ring

/-- The recursion of the calls of the schedule, unrolled: `E_j` calls at depth `j`. -/
theorem unroll_plan {l : ℕ} {X A : ℕ → ℕ → ℕ}
    (hX : ∀ h L, X (h + 1) L = A h L + mulI l h * X h (L + dLab (plan l) h)) :
    X (kk l + 1) 0 = ∑ j ∈ range (kk l + 1), EE l j * A (kk l - j) (lab l j) +
      EE l (kk l + 1) * X 0 (lab l (kk l + 1)) := by
  have h := unroll_eq (K := kk l) hX 0 (kk l + 1) le_rfl
  rw [Nat.sub_self, unE_plan _ le_rfl] at h
  rw [h]
  congr 1
  refine sum_congr rfl fun j hj => ?_
  rw [unE_plan j (by have := mem_range.1 hj; omega)]

/-! ### The instruction bits -/

/-- **The number `Σ_e K_e` of instruction bits** read in one application of a fixed program, a
repeated lookup that erases bits counted separately. Each of the `E_j` calls at depth `j` reads the
`rS` random bits of its two changes of basis (four times each: two lookups, each of them erased).
For `j ≥ 1` it also reads the words of `kr = 2w + 1` correction bits of its own phase state (four
times) and the `ancN` settings of its routing networks (twice). At the root, `j = 0`, the phase
operations prepare the phase states directly, so there is no such correction and no routing. Each of
the `E_{k+1}` leaf calls reads the corrections of its two phase states. -/
noncomputable def instructionBits (l : ℕ) : ℕ :=
  ∑ j ∈ range (kk l + 1), EE l j * ((if j = 0 then 0 else 4 * (plan l).kr (kk l - j + 1) +
      2 * BatchW.ancN ((plan l).sp (kk l - j)).rt.k ((plan l).sp (kk l - j)).Rb) +
      8 * rS l (kk l - j)) +
    EE l (kk l + 1) * (8 * (plan l).kr 0)

/-- The bits read by a call at height `k + 1` that consumes a phase state of its own. -/
lemma bitsRead_unroll (l : ℕ) : bitsRead (plan l) (kk l + 1) 0 =
    ∑ j ∈ range (kk l + 1), EE l j * (4 * (plan l).kr (kk l - j + 1) +
      2 * BatchW.ancN ((plan l).sp (kk l - j)).rt.k ((plan l).sp (kk l - j)).Rb +
      8 * rS l (kk l - j)) + EE l (kk l + 1) * (8 * (plan l).kr 0) := by
  have h := unroll_plan (l := l) (X := fun h _ => bitsRead (plan l) h 0)
    (A := fun h _ => localBits (plan l) h 0) fun h L => rfl
  rw [h]
  simp only [localBits, bitsRead, pow_zero, one_mul]

/-- **The bits counted along the calls**: the circuit at the root reads the random bits of its two
changes of basis, and each of its `3 s_0` calls reads the bits counted by `bitsRead`. -/
theorem bitsRead_root (l : ℕ) : 8 * (2 ^ 0 * rS l (kk l)) +
    mulI l (kk l) * bitsRead (plan l) (kk l) 0 = instructionBits l := by
  have h := bitsRead_unroll l
  have e : bitsRead (plan l) (kk l + 1) 0 = 4 * (2 ^ 0 * (plan l).kr (kk l + 1)) +
      2 * BatchW.ancN ((plan l).sp (kk l)).rt.k ((plan l).sp (kk l)).Rb +
        8 * (2 ^ 0 * rS l (kk l)) + mulI l (kk l) * bitsRead (plan l) (kk l) 0 := rfl
  rw [e, sum_range_succ'] at h
  unfold instructionBits
  rw [sum_range_succ']
  simp only [EE_zero, Nat.sub_zero, if_true, Nat.succ_ne_zero, if_false, pow_zero, one_mul] at h ⊢
  omega

/-- **The instruction bits are `O(d)`.** -/
theorem instructionBits_le : ∃ C : ℕ, ∀ l, 4095 ≤ l → instructionBits l ≤ C * 2 ^ l := by
  suffices h : ∃ C : ℕ, ∀ l, 4095 ≤ l → bitsRead (plan l) (kk l + 1) 0 ≤ C * 2 ^ l by
    obtain ⟨C, hC⟩ := h
    refine ⟨C, fun l hl => le_trans ?_ (hC l hl)⟩
    rw [← bitsRead_root, bitsRead, localBits]
    omega
  obtain ⟨C, hC⟩ := lookup_outputs_le
  obtain ⟨A, hA⟩ := exists_sum_bounds
  refine ⟨C + 2 * (7 + 3 * A) * A, fun l hl => ?_⟩
  obtain ⟨-, -, hW, -, -, hR⟩ := hA l hl
  have h1 := hC l hl 0
  have h2 : ∑ j ∈ range (kk l + 1), EE l j *
      (2 * BatchW.ancN ((plan l).sp (kk l - j)).rt.k ((plan l).sp (kk l - j)).Rb) ≤
      ∑ j ∈ range (kk l + 1), 2 * (7 + 3 * A) * (EE l j * (plan l).wid (kk l - j + 1)) := by
    refine sum_le_sum fun j _ => ?_
    have r := hR (kk l - j) (Nat.sub_le _ _)
    have a := Level.ancN_le ((plan l).sp (kk l - j)).rt.k ((plan l).sp (kk l - j)).Rb
    have b := Rb_le_wid_succ (plan l) (kk l - j)
    have c := one_le_wid (plan l) (kk l - j + 1)
    have e := (Nat.le_mul_of_pos_left (((plan l).sp (kk l - j)).rt.k *
      2 ^ ((plan l).sp (kk l - j)).rt.k) (one_le_wid (plan l) (kk l - j))).trans r
    have f : BatchW.ancN ((plan l).sp (kk l - j)).rt.k ((plan l).sp (kk l - j)).Rb ≤
        (7 + 3 * A) * (plan l).wid (kk l - j + 1) := by
      rw [Nat.add_mul, Nat.mul_assoc]; omega
    calc _ ≤ EE l j * (2 * ((7 + 3 * A) * (plan l).wid (kk l - j + 1))) :=
          Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ f)
      _ = _ := by ring
  rw [← mul_sum] at h2
  have h3 := h2.trans (Nat.mul_le_mul_left _ hW)
  have e : bitsRead (plan l) (kk l + 1) 0 = bSum l 0 + ∑ j ∈ range (kk l + 1), EE l j *
      (2 * BatchW.ancN ((plan l).sp (kk l - j)).rt.k ((plan l).sp (kk l - j)).Rb) := by
    rw [bitsRead_unroll]
    unfold bSum
    simp only [pow_zero, one_mul]
    rw [add_right_comm, ← sum_add_distrib]
    congr 1
    exact sum_congr rfl fun j _ => by ring
  rw [e, Nat.add_mul]
  rw [pow_zero, one_mul] at h1
  exact Nat.add_le_add h1 (h3.trans (le_of_eq (by ring)))

/-! ### The operations apart from the linear maps -/

/-- The CNOT gates of the linear maps of a call at height `h`, in the bounds of `On`. -/
noncomputable def mapGates {l : ℕ} (P : Plan l) (Lr Lc : ℕ) : ℕ → ℕ → ℕ
  | 0, Li => 8 * RB (2 ^ Lr * 2 ^ Li) (2 ^ Lc * P.kr 0)
  | h + 1, Li =>
      (4 * RB (2 ^ Lr * 2 ^ Li) (2 ^ Lc * P.kr (h + 1)) +
        8 * RB (2 ^ Lr * 2 ^ (Li + dLab P h)) (2 ^ Lc * rS l h) +
        2 * (BatchW.ancN (P.sp h).rt.k (P.sp h).Rb * (P.sp h).M)) +
      mulI l h * mapGates P Lr Lc h (Li + dLab P h)

/-- The operation bound of a call is the sum of its two parts. -/
lemma On_eq_add {l : ℕ} (P : Plan l) (Lr Lc : ℕ) : ∀ h Li : ℕ,
    On P h Lr Lc Li = opsApart P h Lr Lc Li + mapGates P Lr Lc h Li
  | 0, Li => by
    rw [On_zero, leafOn, corrLen_eq, opsApart, mapGates]
    ring
  | h + 1, Li => by
    have e : Lch P h Li = Li + dLab P h := by
      show Li + P.Lin (h + 1) + 1 = Li + (P.Lin (h + 1) + 1)
      omega
    rw [On_succ, wordO_eq, opsApart, mapGates, On_eq_add P Lr Lc h, e]
    unfold locO supO localOps supplyOps basisOps mulI
    rw [corrLen_eq]
    ring

/-- **The operations apart from the binary linear maps** of the root call are
`O((1 + 2^{L_r} + 2^{L_c}) d)`; for a fixed program, `L_r = L_c = 0`, this is `O(d)`. -/
theorem opsApart_root_le : ∃ C : ℕ, ∀ l, 4095 ≤ l → ∀ Lr Lc : ℕ,
    opsApart (plan l) (kk l + 1) Lr Lc 0 ≤ C * ((1 + 2 ^ Lr + 2 ^ Lc) * 2 ^ l) := by
  obtain ⟨C, hC⟩ := operations_split
  refine ⟨C, fun l hl Lr Lc => ?_⟩
  have h1 := hC l hl Lr Lc
  have h2 := unroll_plan (l := l) (X := mapGates (plan l) Lr Lc) fun h L => rfl
  have h3 : mapGates (plan l) Lr Lc (kk l + 1) 0 = anSum l + rdSum l Lr Lc := by
    rw [h2]
    unfold anSum rdSum
    simp only [mapGates]
    rw [← add_assoc, ← sum_add_distrib]
    congr 1
    refine sum_congr rfl fun j hj => ?_
    have e : lab l j + dLab (plan l) (kk l - j) = lab l (j + 1) := rfl
    rw [e]
    ring
  rw [On_eq_add, h3] at h1
  omega

/-! ### The indicators -/

/-- **The number `A_τ` of indicators of a call at depth `ℓ`.** Its internal label has `1 + I_ℓ`
bits: the cell indices selected at the earlier depths, padded to a power of two, one bit per depth
for the direction, and the direction of the call itself. The indicators are kept twice, alone and
combined with the row of the program. -/
def indicators (l ℓ : ℕ) : ℕ := 2 * 2 ^ (1 + II l ℓ)

/-- The number of indicators in terms of the registers for the label alone and for the label with
the row, for a fixed program. -/
theorem indicators_eq_card {l : ℕ} (hl : 4095 ≤ l) {ℓ : ℕ} (hℓ : ℓ ≤ kk l) :
    indicators l ℓ = Fintype.card (Bits (Fin (Lch (plan l) (kk l - ℓ) (lab l ℓ)))) +
      Fintype.card (Bits (Fin 0) × Bits (Fin (Lch (plan l) (kk l - ℓ) (lab l ℓ)))) := by
  have h : ∀ n : ℕ, Fintype.card (Bits (Fin n)) + Fintype.card (Bits (Fin 0) × Bits (Fin n)) =
      2 * 2 ^ n := fun n => by
    simp only [Fintype.card_prod, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin, pow_zero,
      one_mul]
    ring
  have e : Lch (plan l) (kk l - ℓ) (lab l ℓ) = 1 + II l ℓ := unL_plan hl ℓ hℓ
  exact (congrArg (fun n => 2 * 2 ^ n) e).symm.trans (h _).symm

/-- **The other decoders of a call.** To prepare its phase states a call also decodes the group and
the entry, two parts of the label of its smaller calls. These are `M + q²` further indicators, where
`M` is the number of groups, Eq. (187), and `q²` the number of programs in a group. They are at most
as many as the values of that label, and they are not needed in the circuit of Lemma 7.1, whose
phase states are given. -/
theorem supply_decoders_le {l : ℕ} (P : Plan l) (h Li : ℕ) :
    (P.sp h).M + (P.sp h).q * (P.sp h).q ≤ 2 ^ Lch P h Li := by
  have hM := two_pow_gI P h
  have hq := two_pow_kI P h
  have hM1 : 1 ≤ 2 ^ P.gI h := Nat.one_le_two_pow
  have hq1 : 1 ≤ 2 ^ P.kI h := Nat.one_le_two_pow
  have hx : 1 ≤ 2 ^ Li := Nat.one_le_two_pow
  have e : 2 ^ Lch P h Li = 2 * (2 ^ Li * (2 ^ P.gI h * 2 ^ P.kI h)) := by
    have : Lch P h Li = Li + (P.gI h + P.kI h) + 1 := rfl
    rw [this, pow_succ, pow_add, pow_add]
    ring
  have h1 : 2 ^ P.gI h ≤ 2 ^ P.gI h * 2 ^ P.kI h := Nat.le_mul_of_pos_right _ hq1
  have h2 : 2 ^ P.kI h ≤ 2 ^ P.gI h * 2 ^ P.kI h := Nat.le_mul_of_pos_left _ hM1
  have h3 : 2 ^ P.gI h * 2 ^ P.kI h ≤ 2 ^ Li * (2 ^ P.gI h * 2 ^ P.kI h) :=
    Nat.le_mul_of_pos_left _ hx
  rw [← hM, ← hq, e]
  omega

/-- **The number `A_τ` is the number of indicators that the circuit computes**: a call at depth `ℓ`
for a fixed program sets exactly `indicators l ℓ` qubits with its decoders `prepI`, padding included
(`callIndicators`, `prepI_computes`). -/
theorem card_callIndicators_eq {l : ℕ} (hl : 4095 ≤ l) {ℓ : ℕ} (hℓ : ℓ ≤ kk l) (Lc : ℕ)
    (Scc : Type) [Fintype Scc] [DecidableEq Scc] [Rk Scc] :
    (callIndicators (plan l) (kk l - ℓ) 0 Lc (lab l ℓ) Scc).card = indicators l ℓ := by
  have e : Lch (plan l) (kk l - ℓ) (lab l ℓ) = 1 + II l ℓ := unL_plan hl ℓ hℓ
  rw [card_callIndicators, e, indicators]
  ring

/-- **The indicators of all calls**: the root circuit for a fixed program computes, with all its
smaller calls, exactly `Σ_{ℓ ≤ k} E_ℓ A_ℓ` indicators, which is the sum `Σ_τ A_τ` over the
calls. -/
theorem indicatorCount_root {l : ℕ} (hl : 4095 ≤ l) :
    indicatorCount (plan l) 0 (kk l + 1) 0 =
      ∑ ℓ ∈ range (kk l + 1), EE l ℓ * indicators l ℓ := by
  have h := unroll_plan (l := l) (X := indicatorCount (plan l) 0)
    (A := fun h L => 2 ^ Lch (plan l) h L + 2 ^ 0 * 2 ^ Lch (plan l) h L) fun h L => rfl
  have e3 : ∀ L, indicatorCount (plan l) 0 0 L = 0 := fun _ => rfl
  rw [h, e3, Nat.mul_zero, Nat.add_zero]
  refine sum_congr rfl fun ℓ hℓ => ?_
  have e : Lch (plan l) (kk l - ℓ) (lab l ℓ) = 1 + II l ℓ :=
    unL_plan hl ℓ (Nat.lt_succ_iff.1 (mem_range.1 hℓ))
  rw [e, indicators]
  ring

/-- **The indicators bound what the linear maps read**, for one call: at depth `1 ≤ ℓ ≤ k` its
instruction maps read at most `A_τ` qubits. These are the indicators that the call is given and
those that it computes, the indicators of the groups and three auxiliary qubits. -/
theorem mapInputs_le_indicators {l : ℕ} (hl : 4095 ≤ l) {ℓ : ℕ} (h1 : 1 ≤ ℓ) (hℓ : ℓ ≤ kk l) :
    mapInputs (plan l) (kk l - ℓ) 0 (lab l ℓ) ≤ indicators l ℓ := by
  have e : Lch (plan l) (kk l - ℓ) (lab l ℓ) = 1 + II l ℓ := unL_plan hl ℓ hℓ
  have e2 : Lch (plan l) (kk l - ℓ) (lab l ℓ) =
    lab l ℓ + ((plan l).gI (kk l - ℓ) + (plan l).kI (kk l - ℓ)) + 1 := rfl
  have hM := two_pow_gI (plan l) (kk l - ℓ)
  have hq := two_pow_kI (plan l) (kk l - ℓ)
  have hM1 := one_le_M (plan l) (kk l - ℓ)
  have hq2 : 2 ≤ ((plan l).sp (kk l - ℓ)).q := by
    rw [plan_q hl (by omega)]
    exact two_le_qq hl (by omega)
  have hx : 1 ≤ 2 ^ lab l ℓ := Nat.one_le_two_pow
  have e3 : 2 ^ Lch (plan l) (kk l - ℓ) (lab l ℓ) = 2 * (2 ^ lab l ℓ * (((plan l).sp (kk l - ℓ)).M *
      (((plan l).sp (kk l - ℓ)).q * ((plan l).sp (kk l - ℓ)).q))) := by
    rw [e2, pow_succ, pow_add, pow_add, hM, hq]
    ring
  have h4 : 4 ≤ ((plan l).sp (kk l - ℓ)).q * ((plan l).sp (kk l - ℓ)).q := Nat.mul_le_mul hq2 hq2
  have h5 : 2 ^ lab l ℓ * (((plan l).sp (kk l - ℓ)).M * 4) ≤ 2 ^ lab l ℓ *
      (((plan l).sp (kk l - ℓ)).M * (((plan l).sp (kk l - ℓ)).q * ((plan l).sp (kk l - ℓ)).q)) :=
    Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ h4)
  have h6 : 2 ^ lab l ℓ ≤ 2 ^ lab l ℓ * ((plan l).sp (kk l - ℓ)).M := Nat.le_mul_of_pos_right _ hM1
  have h7 : ((plan l).sp (kk l - ℓ)).M ≤ 2 ^ lab l ℓ * ((plan l).sp (kk l - ℓ)).M :=
    Nat.le_mul_of_pos_left _ hx
  have h8 : 2 ^ lab l ℓ * (((plan l).sp (kk l - ℓ)).M * 4) =
    4 * (2 ^ lab l ℓ * ((plan l).sp (kk l - ℓ)).M) := by ring
  unfold indicators mapInputs
  rw [← e, pow_zero, one_mul, one_mul]
  omega

/-- **The indicators bound what the linear maps read**, for all calls together: the qubits read by
the changes of basis at the root, with the auxiliary qubit for the lookups of its calls
`2^{1 + I_0} + 2` of them, and those counted by `indicatorSum` for its `3 s_0` calls are at most
`Σ_τ A_τ`. -/
theorem indicatorSum_le {l : ℕ} (hl : 4095 ≤ l) :
    2 ^ Lch (plan l) (kk l) 0 + 2 ≤ indicators l 0 ∧
      2 ^ Lch (plan l) (kk l) 0 + 2 +
          mulI l (kk l) * indicatorSum (plan l) 0 (kk l) (Lch (plan l) (kk l) 0) ≤
        ∑ ℓ ∈ range (kk l + 1), EE l ℓ * indicators l ℓ := by
  have e : Lch (plan l) (kk l) 0 = 1 + II l 0 := unL_plan hl 0 (Nat.zero_le _)
  have h0 : 2 ^ Lch (plan l) (kk l) 0 + 2 ≤ indicators l 0 := by
    have : 2 ≤ 2 ^ (1 + II l 0) := by
      rw [pow_add]
      exact Nat.le_mul_of_pos_right _ (Nat.two_pow_pos _)
    rw [e, indicators]
    omega
  refine ⟨h0, ?_⟩
  have h := unroll_plan (l := l) (X := indicatorSum (plan l) 0)
    (A := fun h L => mapInputs (plan l) h 0 L) fun h L => rfl
  have e1 : indicatorSum (plan l) 0 (kk l + 1) 0 = mapInputs (plan l) (kk l) 0 0 +
    mulI l (kk l) * indicatorSum (plan l) 0 (kk l) (Lch (plan l) (kk l) 0) := rfl
  have e2 : lab l 0 = 0 := rfl
  have e3 : ∀ L, indicatorSum (plan l) 0 0 L = 0 := fun _ => rfl
  rw [e1, sum_range_succ', EE_zero, one_mul, Nat.sub_zero, e2, e3, Nat.mul_zero] at h
  rw [sum_range_succ', EE_zero, one_mul]
  have h2 : ∑ j ∈ range (kk l), EE l (j + 1) *
      mapInputs (plan l) (kk l - (j + 1)) 0 (lab l (j + 1)) ≤
      ∑ j ∈ range (kk l), EE l (j + 1) * indicators l (j + 1) :=
    sum_le_sum fun j hj => Nat.mul_le_mul_left _
      (mapInputs_le_indicators hl (Nat.succ_pos j) (mem_range.1 hj))
  omega

/-- **The indicators of all calls**: `Σ_τ A_τ ≤ 8 n^4 d^{98/100}`, `n = l + 1`. -/
theorem sum_indicators_le {l : ℕ} (hl : 4095 ≤ l) :
    ((∑ ℓ ∈ range (kk l + 1), EE l ℓ * indicators l ℓ : ℕ) : ℝ) ≤
      8 * (((l : ℝ) + 1) ^ 4 * ((2 : ℝ) ^ l) ^ ((98 : ℝ) / 100)) := by
  have h := sum_labels_le_rpow hl
  have e : ∑ ℓ ∈ range (kk l + 1), EE l ℓ * indicators l ℓ =
      4 * (1 + ∑ j ∈ Icc 1 (kk l), EE l j * 2 ^ II l j) := by
    have h1 : ∑ ℓ ∈ range (kk l + 1), EE l ℓ * indicators l ℓ =
        4 * ∑ j ∈ range (kk l + 1), EE l j * 2 ^ II l j := by
      rw [mul_sum]
      exact sum_congr rfl fun j _ => by unfold indicators; rw [pow_add]; ring
    have h2 : range (kk l + 1) = insert 0 (Icc 1 (kk l)) := by
      ext j; simp only [mem_range, mem_insert, mem_Icc]; omega
    rw [h1, h2, sum_insert (by simp), EE_zero, II_zero, pow_zero, one_mul]
  have h1 : (1 : ℝ) ≤ ((l : ℝ) + 1) ^ 4 * ((2 : ℝ) ^ l) ^ ((98 : ℝ) / 100) :=
    one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by linarith [Nat.cast_nonneg (α := ℝ) l]))
      (Real.one_le_rpow (one_le_pow₀ (by norm_num)) (by norm_num))
  rw [e, Nat.cast_mul, Nat.cast_add]
  push_cast at h ⊢
  linarith

end Graded.Paper.SingleProgram
