import GradedSynthesis.Closures.HighPrecisionMachine.Select
import GradedSynthesis.Closures.SuppliedListMachine.Lookup
import GradedSynthesis.Closures.SuppliedListMachine.Nodes

/-!
# The selection circuit for a given list of programs

Given any `m ≥ 1` programs of Proposition 3.1 and a table that sets the mode of each program for
each setting of `k` control qubits, `selDesc` describes a circuit for the selection of Eq. (40): the
mode lookup, the selection circuit written by the selection compiler of Theorem 2.2, and the lookup
again. The list is padded to `2 ^ ⌈log m⌉` programs.

* `selDesc_spec`: the circuit is elementary and implements the selection for arbitrary inputs;
* `selDesc_counts`: it satisfies Eqs. (42) and (43), with a factor `2 ^ k` for the control register;
* `wireNum`: the numbers of the wires in the description that our program writes.
-/

open Matrix

open scoped Matrix.Norms.L2Operator

set_option synthInstance.maxSize 4096

namespace Graded.Paper.SuppliedListMachine

open Precision Precision.Bin CompileV3 HighPrecisionMachine

/-- The number of label qubits for `m` programs. -/
abbrev labels (m : ℕ) : ℕ := Nat.clog 2 m

/-- The wires of the selection circuit for `m` programs on `q` data qubits. -/
abbrev Wires (CS : CompiledSelect) (q m k : ℕ) : Type :=
  SelWires k (labels m) (Fin q ⊕ Fin (Round.concWork q)) (tmpB CS q (labels m))

section Description

variable (CS : CompiledSelect) {q m k : ℕ} (hq : 4095 ≤ q) (hm : 0 < m)
  (xs : Fin m → Program q) (μ : Fin m → Bits (Fin k) → Bits (Fin 2))

/-- **The description of the selection circuit of Eq. (40)** for the programs `xs` and the mode
table `μ`. -/
noncomputable def selDesc : CircuitDesc (Wires CS q m k) :=
  .seq (.gates (lookup (modeTab μ)))
    (.seq ((leafD CS hq (labels m) (padArr hm xs)).map selMap) (.gates (lookup (modeTab μ))))

lemma selDesc_noCrossDep : (selDesc CS hq hm xs μ).NoCrossDep :=
  ⟨trivial, CircuitDesc.noCrossDep_map _ (leafD_noCrossDep CS hq _ _), trivial⟩

/-- The circuit is the lookup, the selection and the lookup again. -/
lemma selDesc_circ : (selDesc CS hq hm xs μ).circ = (Circ.ofList (lookup (modeTab μ))).seq
    (((leafD CS hq (labels m) (padArr hm xs)).circ.map selMap).seq
      (Circ.ofList (lookup (modeTab μ)))) := by
  have h : ((leafD CS hq (labels m) (padArr hm xs)).map
      (selMap (k := k) (R := Fin q ⊕ Fin (Round.concWork q)))).NoCrossDep :=
    CircuitDesc.noCrossDep_map _ (leafD_noCrossDep CS hq _ _)
  rw [selDesc, CircuitDesc.circ_seq _ _ (by exact ⟨h, trivial⟩),
    CircuitDesc.circ_seq _ _ (by exact trivial), CircuitDesc.circ_map selMap_injective,
    CircuitDesc.circ_gates]

/-- **The circuit implements the selection.** It consists of elementary gates. For arbitrary inputs
to the control register, the label, the data and the persistent work it applies the selection of
Eq. (40) up to a scalar for every measurement record, with all temporary wires starting and ending
in `|0⟩`. -/
theorem selDesc_spec : (selDesc CS hq hm xs μ).circ.Elem ∧
    Implements (selDesc CS hq hm xs μ).circ
      (cleanEmb (Fin k ⊕ (Fin (labels m) ⊕ (Fin q ⊕ Fin (Round.concWork q))))
        (Fin 2 ⊕ (LkT (rL (labels m)) (cL (labels m)) k ⊕ Fin (tmpB CS q (labels m)))))
      (binSel (fun j => finUnitC (xs j)) μ) := by
  obtain ⟨he, hi⟩ := leafD_spec CS hq (labels m) (padArr hm xs)
  rw [selDesc_circ]
  refine ⟨(Circ.elem_ofList (lookup_elem _)).seq
    ((he.map selMap_injective).seq (Circ.elem_ofList (lookup_elem _))), ?_⟩
  rw [binSel_eq_ctlSel _ μ (fun y => finUnitC (padArr hm xs y))
    (fun y h => by simp only [padArr, dif_pos h])]
  exact implements_around _ _ hi

/-- The constant in the bounds on the selection circuit. -/
noncomputable def Clist (CS : CompiledSelect) : ℝ := 2 * (41 * CS.C_sel + 5000)

lemma Clist_pos : 0 < Clist CS := by unfold Clist; have := CS.one_le_C_sel; linarith

/-- The bound (43) for the padded list, compared with the terms of the lookup and with the bound
for the given list. -/
private lemma padded_le {q m : ℕ} (hq : 1 ≤ q) (hm : 0 < m) :
    0 ≤ ((2 : ℝ) ^ q) ^ 2 * 2 ^ labels m / Real.logb 2 (2 + 2 ^ q * 2 ^ labels m) ∧
      2 ^ q * Real.sqrt (2 ^ labels m) ≤
        8 * (((2 : ℝ) ^ q) ^ 2 * 2 ^ labels m / Real.logb 2 (2 + 2 ^ q * 2 ^ labels m)) ∧
      2 ^ labels m / Real.logb 2 (2 + ((2 ^ cL (labels m) * 2 : ℕ) : ℝ)) ≤
        ((2 : ℝ) ^ q) ^ 2 * 2 ^ labels m / Real.logb 2 (2 + 2 ^ q * 2 ^ labels m) ∧
      ((2 : ℝ) ^ q) ^ 2 * 2 ^ labels m / Real.logb 2 (2 + 2 ^ q * 2 ^ labels m) ≤
        2 * (((2 : ℝ) ^ q) ^ 2 * m / Real.logb 2 (2 + 2 ^ q * m)) := by
  have h43 := logb_le_logb_cL hq (labels m)
  have hmL : (m : ℝ) ≤ 2 ^ labels m := by exact_mod_cast le_two_pow_clog m
  have hLm : (2 : ℝ) ^ labels m ≤ 2 * m := by exact_mod_cast (two_pow_clog_lt hm).le
  have hd1 : (1 : ℝ) ≤ 2 ^ q := one_le_pow₀ (by norm_num)
  have hM1 : (1 : ℝ) ≤ 2 ^ labels m := one_le_pow₀ (by norm_num)
  have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hlb0 : 0 < Real.logb 2 (2 + ((2 ^ cL (labels m) * 2 : ℕ) : ℝ)) :=
    Real.logb_pos (by norm_num) (by
      have : (0 : ℝ) ≤ ((2 ^ cL (labels m) * 2 : ℕ) : ℝ) := Nat.cast_nonneg _
      linarith)
  generalize Real.logb 2 (2 + ((2 ^ cL (labels m) * 2 : ℕ) : ℝ)) = lb at *
  generalize (2 : ℝ) ^ q = d at *
  generalize (2 : ℝ) ^ labels m = M at *
  have hlog : 0 < Real.logb 2 (2 + d * M) := Real.logb_pos (by norm_num) (by nlinarith)
  have hlogm : 0 < Real.logb 2 (2 + d * m) := Real.logb_pos (by norm_num) (by nlinarith)
  refine ⟨by positivity, Upper.sqrt_le_div_logb hd1 hM1, ?_, ?_⟩
  · rw [div_le_div_iff₀ hlb0 hlog]
    have := mul_le_mul_of_nonneg_left h43 (by linarith : 0 ≤ M)
    linarith
  · rw [← mul_div_assoc]
    refine div_le_div₀ (by positivity) ?_ hlogm (Real.logb_le_logb_of_le (by norm_num)
      (by positivity) ?_)
    · have := mul_le_mul_of_nonneg_left hLm (by positivity : (0 : ℝ) ≤ d ^ 2)
      linarith
    · have := mul_le_mul_of_nonneg_left hmL (by linarith : 0 ≤ d)
      linarith

/-- **The costs of the selection circuit**, Eqs. (42) and (43): the number of Toffoli gates and the
number of qubits are `O(2 ^ k d √m)`, and the number of elementary operations together with the
number of qubits is `O(2 ^ k d ^ 2 m / log (2 + d m))`, for `d = 2 ^ q`. -/
theorem selDesc_counts :
    ((selDesc CS hq hm xs μ).circ.tofCount : ℝ) ≤
        Clist CS * 2 ^ k * (2 ^ q * Real.sqrt m) ∧
      (Fintype.card (Wires CS q m k) : ℝ) ≤ Clist CS * 2 ^ k * (2 ^ q * Real.sqrt m) ∧
      ((selDesc CS hq hm xs μ).circ.opCount : ℝ) + Fintype.card (Wires CS q m k) ≤
        Clist CS * 2 ^ k *
          (((2 : ℝ) ^ q) ^ 2 * m / Real.logb 2 (2 + 2 ^ q * m)) := by
  have htof := leafD_tofCount CS hq (labels m) (padArr hm xs)
  have hops := leafD_opCount CS hq (labels m) (padArr hm xs)
  have hper := persistent_le CS hq (labels m) (xs ⟨0, hm⟩)
  have htmp := tmpB_le CS (q := q) (labels m)
  have hC := CS.one_le_C_sel
  have hlT := tof_lookup_le (R := Fin q ⊕ Fin (Round.concWork q)) (t := tmpB CS q (labels m))
    (modeTab (L := labels m) μ)
  have hlG := length_lookup_le (R := Fin q ⊕ Fin (Round.concWork q)) (t := tmpB CS q (labels m))
    (modeTab (L := labels m) μ)
  have hext := (Nat.cast_le (α := ℝ)).2 (extra_le (k := k) (L := labels m))
  have hcard : (Fintype.card (Wires CS q m k) : ℝ) = _ := congrArg Nat.cast
    (card_BW (k := k) (L := labels m) (R := Fin q ⊕ Fin (Round.concWork q))
      (t := tmpB CS q (labels m)))
  have hin : (Fintype.card ((Fin 2 ⊕ (Fin (labels m) ⊕ (Fin q ⊕ Fin (Round.concWork q)))) ⊕
      Fin (tmpB CS q (labels m))) : ℝ) =
      ((2 + labels m + q + Round.concWork q : ℕ) : ℝ) + tmpB CS q (labels m) := by
    simp only [Fintype.card_sum, Fintype.card_fin]
    push_cast
    ring
  rw [Nat.cast_add, hin] at hcard
  have hT : (selDesc CS hq hm xs μ).circ.tofCount = 2 * ((lookup (modeTab μ) :
      List (Gate (Wires CS q m k))).map Gate.tof).sum +
      (leafD CS hq (labels m) (padArr hm xs)).circ.tofCount := by
    rw [selDesc_circ, Circ.tofCount_seq, Circ.tofCount_seq, Circ.tofCount_map,
      Circ.tofCount_ofList]
    ring
  have hG : (selDesc CS hq hm xs μ).circ.opCount = 2 * (lookup (modeTab μ) :
      List (Gate (Wires CS q m k))).length +
      (leafD CS hq (labels m) (padArr hm xs)).circ.opCount := by
    rw [selDesc_circ, Circ.opCount_seq, Circ.opCount_seq, Circ.opCount_map, Circ.opCount_ofList]
    ring
  rw [hT, hG]
  generalize ((lookup (modeTab μ) : List (Gate (Wires CS q m k))).map Gate.tof).sum = T₀ at *
  generalize (lookup (modeTab μ) : List (Gate (Wires CS q m k))).length = G₀ at *
  generalize (leafD CS hq (labels m) (padArr hm xs)).circ.tofCount = T₁ at *
  generalize (leafD CS hq (labels m) (padArr hm xs)).circ.opCount = G₁ at *
  generalize (Fintype.card (Wires CS q m k) : ℝ) = Wd at *
  have hlT' : (T₀ : ℝ) ≤ 10 * ((2 : ℝ) ^ k * 2 ^ rL (labels m)) := by exact_mod_cast hlT
  -- common quantities
  set d : ℝ := 2 ^ q with hd
  set M : ℝ := 2 ^ labels m with hMdef
  set sM : ℝ := Real.sqrt M with hsM
  have hd1 : (1 : ℝ) ≤ d := one_le_pow₀ (by norm_num)
  have hM1 : (1 : ℝ) ≤ M := one_le_pow₀ (by norm_num)
  have hk1 : (1 : ℝ) ≤ 2 ^ k := one_le_pow₀ (by norm_num)
  have hs0 : 0 ≤ sM := Real.sqrt_nonneg _
  have hdk : d * sM ≤ 2 ^ k * (d * sM) := le_mul_of_one_le_left (by positivity) hk1
  have hrow : (2 : ℝ) ^ k * 2 ^ rL (labels m) ≤ 2 * (2 ^ k * (d * sM)) := by
    have h1 : (2 : ℝ) ^ rL (labels m) ≤ 2 * (d * sM) :=
      (two_pow_rL_le _).trans (by nlinarith)
    have := mul_le_mul_of_nonneg_left h1 (by positivity : (0 : ℝ) ≤ 2 ^ k)
    linarith
  have hCk : CS.C_sel * (d * sM) ≤ CS.C_sel * (2 ^ k * (d * sM)) :=
    mul_le_mul_of_nonneg_left hdk (by linarith)
  have hX0 : 0 ≤ 2 ^ k * (d * sM) := by positivity
  -- from the padded list to the given list
  have hsm : sM ≤ 2 * Real.sqrt m := by
    refine (sqrt_two_pow_clog_le hm).trans (mul_le_mul_of_nonneg_right ?_ (Real.sqrt_nonneg _))
    rw [Real.sqrt_le_left (by norm_num)]
    norm_num
  have hpass : 2 ^ k * (d * sM) ≤ 2 * (2 ^ k * (d * Real.sqrt m)) := by
    have := mul_le_mul_of_nonneg_left hsm (by positivity : (0 : ℝ) ≤ 2 ^ k * d)
    linarith
  have hY0 : 0 ≤ 2 ^ k * (d * Real.sqrt m) := by positivity
  have hwid : Wd ≤ (5 * CS.C_sel + 20) * (2 ^ k * (d * sM)) := by
    push_cast at hext hcard hper
    linarith
  refine ⟨?_, ?_, ?_⟩
  · push_cast
    calc 2 * (T₀ : ℝ) + T₁ ≤ (CS.C_sel + 40) * (2 ^ k * (d * sM)) := by linarith
      _ ≤ (CS.C_sel + 40) * (2 * (2 ^ k * (d * Real.sqrt m))) :=
          mul_le_mul_of_nonneg_left hpass (by linarith)
      _ ≤ Clist CS * 2 ^ k * (d * Real.sqrt m) := by unfold Clist; nlinarith
  · calc Wd ≤ (5 * CS.C_sel + 20) * (2 ^ k * (d * sM)) := hwid
      _ ≤ (5 * CS.C_sel + 20) * (2 * (2 ^ k * (d * Real.sqrt m))) :=
          mul_le_mul_of_nonneg_left hpass (by linarith)
      _ ≤ Clist CS * 2 ^ k * (d * Real.sqrt m) := by unfold Clist; nlinarith
  · obtain ⟨hB0, hsB, hMB, hBm⟩ := padded_le (q := q) (by omega) hm
    simp only [← hd, ← hMdef, ← hsM] at hB0 hsB hMB hBm
    generalize d ^ 2 * M / Real.logb 2 (2 + d * M) = B at *
    generalize d ^ 2 * m / Real.logb 2 (2 + d * m) = B' at *
    generalize M / Real.logb 2 (2 + ((2 ^ cL (labels m) * 2 : ℕ) : ℝ)) = Q at *
    have hkB0 : 0 ≤ 2 ^ k * B := by positivity
    have hXB : 2 ^ k * (d * sM) ≤ 8 * (2 ^ k * B) := by
      have := mul_le_mul_of_nonneg_left hsB (by positivity : (0 : ℝ) ≤ 2 ^ k)
      linarith only [this]
    have hMk : 2 ^ k * Q ≤ 2 ^ k * B := mul_le_mul_of_nonneg_left hMB (by positivity)
    have hBk : CS.C_sel * B ≤ CS.C_sel * (2 ^ k * B) :=
      mul_le_mul_of_nonneg_left (le_mul_of_one_le_left hB0 hk1) (by linarith only [hC])
    have hWB := mul_le_mul_of_nonneg_left hXB (by linarith only [hC] : 0 ≤ 5 * CS.C_sel + 20)
    have h1 : 2 * (G₀ : ℝ) ≤ 4544 * (2 ^ k * B) := by linarith only [hlG, hrow, hXB, hMk]
    push_cast
    calc 2 * (G₀ : ℝ) + G₁ + Wd ≤ (41 * CS.C_sel + 5000) * (2 ^ k * B) := by
          linarith only [h1, hops, hBk, hwid, hWB, hkB0]
      _ ≤ (41 * CS.C_sel + 5000) * (2 ^ k * (2 * B')) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hBm (by positivity))
            (by linarith only [hC])
      _ = Clist CS * 2 ^ k * B' := by unfold Clist; ring

end Description

/-! ### The numbers of the wires -/

section Numbers

/-- The number of a bit string in the order of the lookup tables. -/
def bitsIdx {n : ℕ} (a : Bits (Fin n)) : ℕ := ((Prop21.bitsEquivFin n).symm a).1

lemma bitsIdx_lt {n : ℕ} (a : Bits (Fin n)) : bitsIdx a < 2 ^ n :=
  ((Prop21.bitsEquivFin n).symm a).2

lemma bitsIdx_inj {n : ℕ} {a b : Bits (Fin n)} (h : bitsIdx a = bitsIdx b) : a = b :=
  (Prop21.bitsEquivFin n).symm.injective (Fin.ext h)

@[simp] lemma bitsIdx_bitsEquivFin {n : ℕ} (i : Fin (2 ^ n)) :
    bitsIdx (Prop21.bitsEquivFin n i) = i.1 := by simp [bitsIdx]

/-- The numbers of the temporaries of the lookup. -/
def lookupNum {r c k : ℕ} : LkT r c k → ℕ
  | .inl a => bitsIdx a
  | .inr (.inl a) => 2 ^ r + bitsIdx a
  | .inr (.inr (.inl a)) => 2 ^ r + 2 ^ c + bitsIdx a
  | .inr (.inr (.inr (.inl p))) => 2 ^ r + 2 ^ c + 2 ^ k + (bitsIdx p.1 * 2 ^ k + bitsIdx p.2)
  | .inr (.inr (.inr (.inr (.inl p)))) =>
      2 ^ r + 2 ^ c + 2 ^ k + 2 ^ r * 2 ^ k + (bitsIdx p.1 * 2 + p.2)
  | .inr (.inr (.inr (.inr (.inr _)))) => 2 ^ r + 2 ^ c + 2 ^ k + 2 ^ r * 2 ^ k + 2 ^ c * 2

private lemma mul_add_lt {a b K n : ℕ} (ha : a < n) (hb : b < K) : a * K + b < n * K :=
  calc a * K + b < (a + 1) * K := by rw [Nat.succ_mul]; omega
    _ ≤ n * K := Nat.mul_le_mul_right _ ha

private lemma mul_add_inj {a b a' b' K : ℕ} (hb : b < K) (hb' : b' < K)
    (h : a * K + b = a' * K + b') : a = a' ∧ b = b' := by
  have hK : 0 < K := by omega
  have h1 := congrArg (· / K) h
  have h2 := congrArg (· % K) h
  simp only [Nat.mul_comm _ K, Nat.mul_add_div hK, Nat.div_eq_of_lt hb, Nat.div_eq_of_lt hb',
    Nat.mul_add_mod, Nat.mod_eq_of_lt hb, Nat.mod_eq_of_lt hb'] at h1 h2
  exact ⟨by omega, h2⟩

lemma lookupNum_lt {r c k : ℕ} (u : LkT r c k) : lookupNum u < Fintype.card (LkT r c k) := by
  have hcard : Fintype.card (LkT r c k) =
      2 ^ r + 2 ^ c + 2 ^ k + 2 ^ r * 2 ^ k + 2 ^ c * 2 + 1 := by
    simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fun, Fintype.card_bool,
      Fintype.card_fin, Fintype.card_unit]
    ring
  rw [hcard]
  have := Nat.two_pow_pos r
  have := Nat.two_pow_pos c
  have := Nat.two_pow_pos k
  rcases u with a | a | a | p | p | _ <;> simp only [lookupNum]
  · have := bitsIdx_lt a; omega
  · have := bitsIdx_lt a; omega
  · have := bitsIdx_lt a; omega
  · have := mul_add_lt (bitsIdx_lt p.1) (bitsIdx_lt p.2); omega
  · have := mul_add_lt (bitsIdx_lt p.1) p.2.2; omega
  · omega

lemma lookupNum_injective {r c k : ℕ} :
    Function.Injective (lookupNum (r := r) (c := c) (k := k)) := by
  intro u v h
  have := Nat.two_pow_pos r
  have := Nat.two_pow_pos c
  have := Nat.two_pow_pos k
  have h4 (p : Bits (Fin r) × Bits (Fin k)) := mul_add_lt (bitsIdx_lt p.1) (bitsIdx_lt p.2)
  have h5 (p : Bits (Fin c) × Fin 2) := mul_add_lt (bitsIdx_lt p.1) p.2.2
  rcases u with a | a | a | p | p | _ <;> rcases v with b | b | b | p' | p' | _ <;>
    simp only [lookupNum] at h
  all_goals first
    | rfl
    | (exfalso
       try have := bitsIdx_lt a
       try have := bitsIdx_lt b
       try have := h4 p
       try have := h5 p
       try have := h4 p'
       try have := h5 p'
       omega)
    | (have := bitsIdx_inj (a := a) (b := b) (by omega); subst this; rfl)
    | skip
  · obtain ⟨e1, e2⟩ := mul_add_inj (bitsIdx_lt p.2) (bitsIdx_lt p'.2) (Nat.add_left_cancel h)
    rw [Prod.ext (bitsIdx_inj e1) (bitsIdx_inj e2)]
  · obtain ⟨e1, e2⟩ := mul_add_inj p.2.2 p'.2.2 (Nat.add_left_cancel h)
    rw [Prod.ext (bitsIdx_inj e1) (Fin.ext e2)]

/-- **The numbers of the wires.** The two mode wires come first, then the label, the data, the
persistent work and the temporaries of the selection, as in the output of the selection compiler,
then the control register and the temporaries of the lookup. -/
noncomputable def wireNum (q L k t : ℕ) : SelWires k L (Fin q ⊕ Fin (Round.concWork q)) t → ℕ
  | .inl (.inl j) => 2 + L + q + Round.concWork q + t + j.1
  | .inl (.inr (.inl l)) => 2 + l.1
  | .inl (.inr (.inr (.inl j))) => 2 + L + j.1
  | .inl (.inr (.inr (.inr w))) => 2 + L + q + w.1
  | .inr (.inl i) => i.1
  | .inr (.inr (.inl u)) => 2 + L + q + Round.concWork q + t + k + lookupNum u
  | .inr (.inr (.inr s)) => 2 + L + q + Round.concWork q + s.1

lemma wireNum_lt {q L k t : ℕ} (x : SelWires k L (Fin q ⊕ Fin (Round.concWork q)) t) :
    wireNum q L k t x < Fintype.card (SelWires k L (Fin q ⊕ Fin (Round.concWork q)) t) := by
  have hcard : Fintype.card (SelWires k L (Fin q ⊕ Fin (Round.concWork q)) t) =
      2 + L + q + Round.concWork q + t + k + Fintype.card (LkT (rL L) (cL L) k) := by
    simp only [Fintype.card_sum, Fintype.card_fin]
    ring
  rw [hcard]
  rcases x with (j | l | j | w) | i | u | s <;> simp only [wireNum]
  · have := j.2; omega
  · have := l.2; omega
  · have := j.2; omega
  · have := w.2; omega
  · have := i.2; omega
  · have := lookupNum_lt u; omega
  · have := s.2; omega

lemma wireNum_injective {q L k t : ℕ} : Function.Injective (wireNum q L k t) := by
  intro x y h
  rcases x with (j | l | j | w) | i | u | s <;> rcases y with (j' | l' | j' | w') | i' | u' | s' <;>
    simp only [wireNum] at h
  all_goals first
    | (exfalso; omega)
    | (have := lookupNum_injective (Nat.add_left_cancel h); subst this; rfl)
    | (congr 1; first
        | (congr 1; exact Fin.ext (by omega))
        | (congr 2; exact Fin.ext (by omega))
        | (congr 3; exact Fin.ext (by omega)))

/-- The selection compiler numbers its wires in the same way. -/
lemma wireNum_selMap (q L k t : ℕ) :
    wireNum q L k t ∘ selMap = selWireIdx q L t := by
  funext x
  rcases x with (i | l | j | w) | s <;> simp [wireNum, selMap, selWireIdx, concWorkC_eq]

end Numbers

end Graded.Paper.SuppliedListMachine
