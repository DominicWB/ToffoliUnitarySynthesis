import GradedSynthesis.Prog.Bridge
import GradedSynthesis.Micro.FSM

/-!
# The exact leaf circuit (Section 4, "Realising the rounded matrix exactly")

A rounded leaf matrix has entries `g (n_{ik} + i n'_{ik})` with integer coefficients `n_q`
(`q = (i, k, part)`). With `g = 2^{-m}` and `∑_q |n_q| ≤ 2^m` (Eq. (10) divided by `g`):

* `m` address qubits are prepared uniformly (`HcG`);
* in the public order of the coordinates `q` (index `p` with the binary digits of row, column and
  part, `coordOf`), consecutive address intervals of lengths `|n_q|` are allocated; `asg a`
  decodes an address into the lookup state `found p s` (coordinate index and sign) or `rem r`
  ("unused"). This is the lookup `Micro.lk` of the decoder scan of the unary programme
  (`Micro/FSM.lean`), so the circuit computes exactly this state;
* on a used address with coordinate `(i, k, part)` and sign, the phase
  `ω = ±1` or `±i` and the permutation `|x, t⟩ ↦ |x ⊕ i ⊕ k, t ⊕ [x ≠ k]⟩` act on the data `x` and
  one signal flag `t` (the original `x` is tested before its XOR); on an unused address the flag
  is flipped;
* the Hadamards are undone.

`leafOp_block`: the clean block (address and flag zero) is `2^{-m} ∑_a` of the signed matrix
units, which is exactly `2^{-m} ∑_q n_q ω_q |i⟩⟨k|`, the rounded matrix (`leafU_block`).
-/

open Matrix

set_option synthInstance.maxSize 2048

namespace Graded

namespace Prog

open Logical

variable {bexp m : ℕ}

/-! ### Coordinates and addresses -/

/-- Leaf coordinates on qubits: row, column, imaginary part. -/
abbrev LQb (bexp : ℕ) := Bits (Fin bexp) × Bits (Fin bexp) × Bool

/-- Number of bits of a coordinate index. -/
abbrev k2 (bexp : ℕ) : ℕ := 2 * bexp + 1

/-- **The public order of the coordinates**: the coordinate with index `p` has the binary digits
of `p` as its row (digits `0, …, bexp-1`), column (digits `bexp, …, 2 bexp - 1`) and part (digit
`2 bexp`). -/
def coordOf (bexp : ℕ) (p : ℕ) : LQb bexp :=
  (fun i => p.testBit i, fun i => p.testBit (bexp + i), p.testBit (2 * bexp))

/-- The binary digits of the index of a coordinate. -/
def idxBits (q : LQb bexp) (i : ℕ) : Bool :=
  if h : i < bexp then q.1 ⟨i, h⟩ else
    if h' : i < 2 * bexp then q.2.1 ⟨i - bexp, by omega⟩ else
      if i = 2 * bexp then q.2.2 else false

/-- The index of a coordinate. -/
def idxOf (q : LQb bexp) : ℕ := Micro.bv (k2 bexp) (idxBits q)

lemma idxOf_lt (q : LQb bexp) : idxOf q < 2 ^ k2 bexp := Micro.bv_lt _ _

lemma coordOf_idxOf (q : LQb bexp) : coordOf bexp (idxOf q) = q := by
  obtain ⟨a, b, c⟩ := q
  have hk : k2 bexp = 2 * bexp + 1 := rfl
  simp only [coordOf, idxOf, Micro.testBit_bv]
  refine Prod.ext (funext fun i => ?_) (Prod.ext (funext fun i => ?_) ?_)
  · have h1 : (i : ℕ) < k2 bexp := by have := i.isLt; omega
    simp only [h1, decide_true, Bool.true_and, idxBits, dif_pos i.isLt]
  · have h1 : bexp + (i : ℕ) < k2 bexp := by have := i.isLt; omega
    have h2 : ¬ bexp + (i : ℕ) < bexp := by omega
    have h3 : bexp + (i : ℕ) < 2 * bexp := by have := i.isLt; omega
    simp only [h1, decide_true, Bool.true_and, idxBits, dif_neg h2, dif_pos h3]
    congr 1
    ext; simp
  · have h1 : 2 * bexp < k2 bexp := by omega
    simp only [h1, decide_true, Bool.true_and, idxBits]
    rcases Nat.eq_zero_or_pos bexp with h0 | h0
    · subst h0; simp
    · rw [dif_neg (by omega), dif_neg (by omega)]
      simp

lemma idxOf_coordOf {p : ℕ} (hp : p < 2 ^ k2 bexp) : idxOf (coordOf bexp p) = p := by
  have hk : k2 bexp = 2 * bexp + 1 := rfl
  unfold idxOf
  rw [Micro.bv_congr (b' := p.testBit) (fun i hi => ?_), Micro.bv_testBit hp]
  unfold idxBits coordOf
  by_cases h1 : i < bexp
  · rw [dif_pos h1]
  · rw [dif_neg h1]
    by_cases h2 : i < 2 * bexp
    · rw [dif_pos h2]
      simp only
      congr 1
      omega
    · rw [dif_neg h2, if_pos (by omega)]
      simp only
      congr 1
      omega

/-- Sums over the coordinates as sums over their indices. -/
lemma sum_coordOf {M : Type*} [AddCommMonoid M] (f : LQb bexp → M) :
    ∑ p ∈ Finset.range (2 ^ k2 bexp), f (coordOf bexp p) = ∑ q, f q := by
  apply Finset.sum_nbij' (coordOf bexp) idxOf
  · intro p _; exact Finset.mem_univ _
  · intro q _; exact Finset.mem_range.2 (idxOf_lt q)
  · intro p hp; exact idxOf_coordOf (Finset.mem_range.1 hp)
  · intro q _; exact coordOf_idxOf q
  · intro p _; rfl

/-- Binary value of a bit string (any fixed bijection; used for public enumerations). -/
def addrEqv (m : ℕ) : Bits (Fin m) ≃ Fin (2 ^ m) :=
  (Equiv.arrowCongr (Equiv.refl (Fin m)) finTwoEquiv.symm).trans finFunctionFinEquiv

/-- The value of an address. -/
def aval (a : Bits (Fin m)) : ℕ := Micro.bv m (fun i => if h : i < m then a ⟨i, h⟩ else false)

/-- The address of a value. -/
def abits (m v : ℕ) : Bits (Fin m) := fun i => v.testBit i

lemma aval_lt (a : Bits (Fin m)) : aval a < 2 ^ m := Micro.bv_lt _ _

lemma abits_aval (a : Bits (Fin m)) : abits m (aval a) = a := by
  funext i
  simp only [abits, aval, Micro.testBit_bv, i.isLt, decide_true, Bool.true_and, dif_pos]

lemma aval_abits {v : ℕ} (hv : v < 2 ^ m) : aval (abits m v) = v := by
  unfold aval abits
  rw [Micro.bv_congr (b' := v.testBit) (fun i hi => by rw [dif_pos hi]), Micro.bv_testBit hv]

/-- Sums over the addresses as sums over their values. -/
lemma sum_aval {M : Type*} [AddCommMonoid M] (f : ℕ → M) :
    ∑ a : Bits (Fin m), f (aval a) = ∑ v ∈ Finset.range (2 ^ m), f v := by
  symm
  apply Finset.sum_nbij' (abits m) aval
  · intro v _; exact Finset.mem_univ _
  · intro a _; exact Finset.mem_range.2 (aval_lt a)
  · intro v hv; exact aval_abits (Finset.mem_range.1 hv)
  · intro a _; exact abits_aval a
  · intro v hv; rw [aval_abits (Finset.mem_range.1 hv)]

variable (nq : LQb bexp → ℤ)

/-- The interval lengths `|n_q|` in the public order. -/
def mag (p : ℕ) : ℕ := (nq (coordOf bexp p)).natAbs

/-- The signs in the public order. -/
def sgnL (p : ℕ) : Bool := decide (nq (coordOf bexp p) < 0)

/-- The items of the lookup: `(interval length, coordinate index, sign)` in the public order. -/
def itemsL : List (ℕ × ℕ × Bool) := Micro.items 0 (sgnL nq) (fun _ => 0) (mag nq) (2 ^ k2 bexp)

/-- The total length of the intervals. -/
def tot : ℕ := ∑ q : LQb bexp, (nq q).natAbs

lemma itemTotal_itemsL : Micro.itemTotal (itemsL nq) = tot nq := by
  unfold Micro.itemTotal itemsL Micro.items tot
  rw [← sum_coordOf (fun q => (nq q).natAbs)]
  generalize 2 ^ k2 bexp = N
  induction N with
  | zero => simp
  | succ N ih =>
    rw [List.range_succ, List.map_append, List.map_append, List.sum_append, ih,
      Finset.sum_range_succ]
    simp [mag]

/-- **The address decoder**: the lookup state of an address, `found p s` for the coordinate
index `p` and sign `s` of a used address, `rem r` for an unused one. -/
def asg (a : Bits (Fin m)) : Micro.LSt := Micro.lk (itemsL nq) (.rem (aval a))

/-! ### The branch operators -/

/-- The flag wire. -/
def fL : Unit ⊕ Fin bexp := .inl ()

/-- First step: flip the flag unless the data equals the column `k`. -/
def stepT (k : Bits (Fin bexp)) (z : Bits (Unit ⊕ Fin bexp)) : Bits (Unit ⊕ Fin bexp) :=
  Sum.elim (fun _ => xor (z fL) (decide (z ∘ Sum.inr ≠ k))) (z ∘ Sum.inr)

/-- Second step: `x ↦ x ⊕ i ⊕ k`. -/
def stepX (i k : Bits (Fin bexp)) (z : Bits (Unit ⊕ Fin bexp)) : Bits (Unit ⊕ Fin bexp) :=
  Sum.elim (fun _ => z fL) (bxor (bxor (z ∘ Sum.inr) i) k)

lemma stepT_invol (k : Bits (Fin bexp)) (z : Bits (Unit ⊕ Fin bexp)) :
    stepT k (stepT k z) = z := by
  funext v; rcases v with u | i
  · cases u; simp [stepT, fL]
  · rfl

lemma stepX_invol (i k : Bits (Fin bexp)) (z : Bits (Unit ⊕ Fin bexp)) :
    stepX i k (stepX i k z) = z := by
  funext v; rcases v with u | b
  · cases u; rfl
  · simp only [stepX, Sum.elim_inr, Function.comp_apply, bxor]
    cases z (.inr b) <;> cases i b <;> cases k b <;> rfl

/-- The phase of a coordinate with a sign: `±1` (real part) or `±i` (imaginary part). -/
noncomputable def phs (q : LQb bexp) (neg : Bool) : ℂ :=
  (if neg then -1 else 1) * (if q.2.2 then Complex.I else 1)

/-- The operator on flag ⊕ data selected by a lookup state. -/
noncomputable def MsL (L : Micro.LSt) : Op (Unit ⊕ Fin bexp) :=
  match L with
  | .rem _ => mono (xFun fL) fun _ => 1
  | .found p s => phs (coordOf bexp p) s •
      (mono (stepX (coordOf bexp p).1 (coordOf bexp p).2.1) (fun _ => 1) *
        mono (stepT (coordOf bexp p).2.1) fun _ => 1)

/-- The operator on flag ⊕ data selected by an address. -/
noncomputable def Ms (a : Bits (Fin m)) : Op (Unit ⊕ Fin bexp) := MsL (asg nq a)

lemma mono_invol_mem_unitaryGroup {α : Type*} [Fintype α] [DecidableEq α] {φ : α → α}
    (hφ : ∀ a, φ (φ a) = a) : (mono φ fun _ => 1 : Matrix α α ℂ) ∈ Matrix.unitaryGroup α ℂ := by
  have := mono_equiv_mem_unitaryGroup (⟨φ, φ, hφ, hφ⟩ : α ≃ α) (fun _ => 1) (fun _ => by simp)
  simpa using this

lemma phs_norm (q : LQb bexp) (neg : Bool) : star (phs q neg) * phs q neg = 1 := by
  rcases q with ⟨i, k, p⟩
  cases neg <;> cases p <;> simp [phs, Complex.ext_iff]

lemma MsL_mem_unitaryGroup (L : Micro.LSt) :
    (MsL L : Op (Unit ⊕ Fin bexp)) ∈ Matrix.unitaryGroup _ ℂ := by
  unfold MsL
  split
  · exact mono_invol_mem_unitaryGroup (fun z => by
      funext v; simp [xFun, Function.update_apply]; split_ifs <;> simp_all)
  · rename_i p s
    have h1 := mul_mem (mono_invol_mem_unitaryGroup (stepX_invol (coordOf bexp p).1
      (coordOf bexp p).2.1)) (mono_invol_mem_unitaryGroup (stepT_invol (bexp := bexp)
        (coordOf bexp p).2.1))
    rw [Matrix.mem_unitaryGroup_iff, star_eq_conjTranspose, conjTranspose_smul, Matrix.smul_mul,
      Matrix.mul_smul, smul_smul, ← star_eq_conjTranspose, (Matrix.mem_unitaryGroup_iff).1 h1,
      mul_comm, phs_norm, one_smul]

lemma Ms_mem_unitaryGroup (a : Bits (Fin m)) : Ms nq a ∈ Matrix.unitaryGroup _ ℂ :=
  MsL_mem_unitaryGroup _

/-! ### The flag compression -/

/-- The clean-flag embedding of the data. -/
noncomputable def fEmbL : Matrix (Bits (Unit ⊕ Fin bexp)) (Bits (Fin bexp)) ℂ :=
  bemb (zeroExt Sum.inr)

lemma zeroExt_inr_flag (x : Bits (Fin bexp)) :
    zeroExt (Sum.inr : Fin bexp → Unit ⊕ Fin bexp) x = Sum.elim (fun _ => false) x := by
  funext v; rcases v with u | b
  · exact zeroExt_apply_of_not_mem _ _ (by rintro ⟨a, ha⟩; cases ha)
  · exact zeroExt_apply_image Sum.inr_injective x b

/-- The matrix unit `|i⟩⟨k|`. -/
def munit (i k : Bits (Fin bexp)) : Matrix (Bits (Fin bexp)) (Bits (Fin bexp)) ℂ :=
  Matrix.of fun x' x => if x' = i ∧ x = k then 1 else 0

lemma fc_used (q : LQb bexp) (ω : ℂ) :
    (fEmbL (bexp := bexp))ᴴ * (ω • (mono (stepX q.1 q.2.1) (fun _ => 1) * mono (stepT q.2.1) fun _ => 1)) *
      fEmbL = ω • munit q.1 q.2.1 := by
  ext x' x
  unfold fEmbL
  rw [compress_apply, Matrix.smul_apply, Matrix.smul_apply, mono_mul_mono]
  simp only [mono_apply, munit, Matrix.of_apply, smul_eq_mul, mul_one, Function.comp_apply]
  rw [zeroExt_inr_flag, zeroExt_inr_flag]
  congr 1
  by_cases hk : x = q.2.1
  · by_cases hi : x' = q.1
    · rw [if_pos, if_pos ⟨hi, hk⟩]
      funext v; rcases v with u | b
      · cases u; simp [stepX, stepT, fL, hk]
      · simp only [Sum.elim_inr, stepX, stepT, Function.comp_apply, bxor, hk, hi]
        cases q.1 b <;> cases q.2.1 b <;> rfl
    · rw [if_neg, if_neg (fun h => hi h.1)]
      intro h
      apply hi
      funext b
      have := congrFun h (.inr b)
      simp only [Sum.elim_inr, stepX, stepT, Function.comp_apply, bxor, hk] at this
      rw [this]; cases q.1 b <;> cases q.2.1 b <;> rfl
  · rw [if_neg, if_neg (fun h => hk h.2)]
    intro h
    have := congrFun h (.inl ())
    simp [stepX, stepT, fL, hk] at this

lemma fc_unused :
    (fEmbL (bexp := bexp))ᴴ * (mono (xFun fL) fun _ => 1 : Op (Unit ⊕ Fin bexp)) *
      fEmbL (bexp := bexp) = 0 := by
  ext x' x
  unfold fEmbL
  rw [compress_apply, mono_apply, Matrix.zero_apply, if_neg]
  intro h
  have := congrFun h fL
  rw [zeroExt_inr_flag, zeroExt_inr_flag] at this
  simp [xFun, fL] at this

/-- The compression of a branch operator. -/
noncomputable def FL (L : Micro.LSt) : Matrix (Bits (Fin bexp)) (Bits (Fin bexp)) ℂ :=
  match L with
  | .rem _ => 0
  | .found p s => phs (coordOf bexp p) s • munit (coordOf bexp p).1 (coordOf bexp p).2.1

lemma fc_MsL (L : Micro.LSt) :
    (fEmbL (bexp := bexp))ᴴ * MsL L * fEmbL (bexp := bexp) = FL L := by
  cases L with
  | found p s => exact fc_used _ _
  | rem r => exact fc_unused

/-! ### Counting the addresses -/

lemma list_sum_range {M : Type*} [AddCommMonoid M] (g : ℕ → M) (N : ℕ) :
    ((List.range N).map g).sum = ∑ p ∈ Finset.range N, g p := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [List.range_succ, List.map_append, List.sum_append, ih, Finset.sum_range_succ]
    simp

/-- **Sum over the addresses**: every coordinate is hit by `|n_q|` addresses. -/
lemma sum_asg (f : Micro.LSt → Matrix (Bits (Fin bexp)) (Bits (Fin bexp)) ℂ)
    (hf : ∀ r, f (.rem r) = 0) (htot : tot nq ≤ 2 ^ m) :
    ∑ a : Bits (Fin m), f (asg nq a) =
      ∑ q : LQb bexp, ((nq q).natAbs : ℂ) • f (.found (idxOf q) (decide (nq q < 0))) := by
  unfold asg
  rw [sum_aval (fun v => f (Micro.lk (itemsL nq) (.rem v))), Micro.sum_lk f hf (itemsL nq)
    (2 ^ m) (by rw [itemTotal_itemsL]; exact htot)]
  unfold itemsL Micro.items
  rw [List.map_map, list_sum_range,
    ← sum_coordOf (fun q => ((nq q).natAbs : ℂ) • f (.found (idxOf q) (decide (nq q < 0))))]
  apply Finset.sum_congr rfl
  intro p hp
  rw [idxOf_coordOf (Finset.mem_range.1 hp)]
  simp only [Function.comp_apply, pow_zero, mul_one, zero_add, mag, sgnL]
  rw [← Nat.cast_smul_eq_nsmul ℂ]

/-! ### The leaf operator and its block -/

/-- **The leaf operator** on address ⊕ (flag ⊕ data). -/
noncomputable def leafOp : Op (Fin m ⊕ (Unit ⊕ Fin bexp)) :=
  HcG m (Unit ⊕ Fin bexp) * selectOp (Ms nq) * HcG m (Unit ⊕ Fin bexp)

lemma leafOp_mem_unitaryGroup : leafOp (m := m) nq ∈ Matrix.unitaryGroup _ ℂ :=
  mul_mem (mul_mem HcG_mem_unitaryGroup
    (selectOp_mem_unitaryGroup' _ (Ms_mem_unitaryGroup nq))) HcG_mem_unitaryGroup

/-- The rounded matrix with integer coefficients `n`: `2^{-m} ∑_q n_q ω_q |i⟩⟨k|`. -/
noncomputable def roundMat (m : ℕ) : Matrix (Bits (Fin bexp)) (Bits (Fin bexp)) ℂ :=
  Matrix.of fun x' x => (1 / 2 : ℂ) ^ m * ((nq (x', x, false) : ℂ) + Complex.I * nq (x', x, true))

lemma phs_mul_cnt (q : LQb bexp) :
    ((nq q).natAbs : ℂ) * phs q (decide (nq q < 0)) =
      (nq q : ℂ) * (if q.2.2 then Complex.I else 1) := by
  unfold phs
  have hcast : ((nq q).natAbs : ℂ) = (((nq q).natAbs : ℤ) : ℂ) := (Int.cast_natCast _).symm
  by_cases hneg : nq q < 0
  · rw [decide_eq_true hneg, if_pos rfl, hcast, ← Int.natAbs_neg,
      Int.natAbs_of_nonneg (show 0 ≤ -nq q by omega)]
    push_cast; ring
  · rw [decide_eq_false hneg, hcast, Int.natAbs_of_nonneg (show 0 ≤ nq q by omega)]
    simp

/-- The clean embedding of the leaf: address and flag zero. -/
noncomputable def Jl : Matrix (Bits (Fin m ⊕ (Unit ⊕ Fin bexp))) (Bits (Fin bexp)) ℂ :=
  bemb (zeroExt (Sum.inr : (Unit ⊕ Fin bexp) → Fin m ⊕ (Unit ⊕ Fin bexp))) * fEmbL

/-- **The clean block of the leaf operator is the rounded matrix**, when the intervals fit. -/
theorem leafOp_block (htot : tot nq ≤ 2 ^ m) :
    (Jl (m := m))ᴴ * leafOp nq * Jl = roundMat nq m := by
  have hs := sandwichG (P := m) (R := Unit ⊕ Fin bexp) (Ms nq)
  have e1 : (Jl (m := m))ᴴ * leafOp nq * Jl = (fEmbL)ᴴ * ((bemb (zeroExt (Sum.inr :
      (Unit ⊕ Fin bexp) → Fin m ⊕ (Unit ⊕ Fin bexp))))ᴴ * leafOp nq *
      bemb (zeroExt Sum.inr)) * fEmbL := by
    unfold Jl; rw [conjTranspose_mul]; simp only [Matrix.mul_assoc]
  rw [e1]
  unfold leafOp
  rw [hs, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_sum, Matrix.sum_mul]
  have e2 : ∀ a : Bits (Fin m), (fEmbL (bexp := bexp))ᴴ * Ms nq a * fEmbL = FL (asg nq a) :=
    fun a => fc_MsL _
  simp_rw [e2]
  rw [sum_asg nq FL (fun r => rfl) htot]
  ext x' x
  simp only [FL, coordOf_idxOf, Matrix.smul_apply, Matrix.sum_apply, smul_eq_mul, munit,
    Matrix.of_apply, roundMat]
  congr 1
  rw [Fintype.sum_prod_type, Finset.sum_eq_single x']
  · rw [Fintype.sum_prod_type, Finset.sum_eq_single x]
    · rw [Fintype.sum_bool]
      simp only [and_self, if_true, mul_one]
      rw [phs_mul_cnt, phs_mul_cnt]
      simp only [if_true, Bool.false_eq_true, if_false, mul_one]
      ring
    · intro y _ hy
      apply Finset.sum_eq_zero
      intro b _
      rw [if_neg (fun h => hy h.2.symm), mul_zero, mul_zero]
    · simp
  · intro y _ hy
    apply Finset.sum_eq_zero
    intro p _
    rw [if_neg (fun h => hy h.1.symm), mul_zero, mul_zero]
  · simp

/-! ### The leaf in the programme layout -/

/-- Leaf work wires: address, then flag. -/
abbrev LW (m : ℕ) := Fin m ⊕ Unit

/-- Relabelling of the leaf wires as work ⊕ data. -/
def eL : Fin m ⊕ (Unit ⊕ Fin bexp) ≃ LW m ⊕ Fin bexp := (Equiv.sumAssoc _ _ _).symm

lemma eL_Jl : bemb (zeroExt (eL (m := m) (bexp := bexp))) * Jl = Jw (LW m) (Fin bexp) := by
  unfold Jl fEmbL Jw
  rw [bemb_mul_bemb, bemb_mul_bemb]
  congr 1
  funext x
  rw [Function.comp_apply, Function.comp_apply, zeroExt_equiv]
  funext v
  rcases v with (i | u) | b
  · show zeroExt Sum.inr _ (Sum.inl i) = false
    exact zeroExt_apply_of_not_mem _ _ (by rintro ⟨a, ha⟩; cases ha)
  · show zeroExt Sum.inr _ (Sum.inr (Sum.inl u)) = false
    rw [zeroExt_apply_image Sum.inr_injective]
    exact zeroExt_apply_of_not_mem _ _ (by rintro ⟨a, ha⟩; cases ha)
  · show zeroExt Sum.inr _ (Sum.inr (Sum.inr b)) = x b
    rw [zeroExt_apply_image Sum.inr_injective, zeroExt_apply_image Sum.inr_injective]

/-- **The leaf programme** on work ⊕ data. -/
noncomputable def leafU : Op (LW m ⊕ Fin bexp) := liftOp eL (leafOp nq)

lemma leafU_mem_unitaryGroup : leafU (m := m) nq ∈ Matrix.unitaryGroup _ ℂ :=
  liftOp_mem_unitaryGroup eL.injective (leafOp_mem_unitaryGroup nq)

/-- **The clean block of the leaf programme is the rounded matrix** (when the intervals fit). -/
theorem leafU_block (htot : tot nq ≤ 2 ^ m) :
    (Jw (LW m) (Fin bexp))ᴴ * leafU nq * Jw (LW m) (Fin bexp) = roundMat nq m := by
  unfold leafU
  rw [compress_liftOp eL.injective _ _ _ eL_Jl]
  exact leafOp_block nq htot

end Prog

end Graded
