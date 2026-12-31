import GradedSynthesis.Algo.XArith
import GradedSynthesis.Walsh.Seed

/-!
# Counted arithmetic in the binary field `GF(2^q)` (Appendix A, Section 8)

The coefficients and the points of the sign layers of the basis words (A4) are elements of the
field `GF q` with `2^q` elements, read in the binary polynomial basis `1, α, …, α^{q-1}` of the
generator `α` whose minimal polynomial is the least irreducible binary polynomial
`Field.irrPoly q` of degree `q` (`Walsh.gfPB`). An element is kept as its **mask**: the natural
number whose bit `i` is its coordinate on `α^i`. All operations are executed in the counted monad
`Exec.Cnt`; one operation on two natural numbers `a, b` is charged `cN a b`, as in
`Gen/Core.lean`.

* `gfOf q a = (ofMask a)(α)`: the element of the mask `a`. For `a < 2^q` it is `gfPhi q hq` of
  the bits of `a` (**`gfOf_eq_gfPhi`**: the coordinates of `gfPhi` are the bits of the mask), and
  the output bit `gfBit` of it is bit `0` of the mask (**`gfBit_gfOf`**).
* `mxorC`: the sum, an exclusive or of masks (`gfOf_xor`).
* `clmulC a b k`: the carry-less product, `k` rounds of a bit test, a shift and an exclusive or;
  for `b < 2^k` its polynomial is `ofMask a · ofMask b` (`ofMask_clmulF`).
* `gfMulC q m a b`: **the product in `GF q`**, the carry-less product reduced modulo the field
  mask `m = Field.irrMask q` by the counted remainder `Field.pmodC`; **`gfOf_gfMulM`**
  (with `gfMulC_val`): `gfOf (a b) = gfOf a · gfOf b`, and the result is again below `2^q`
  (`gfMulM_lt`).
* `gfPowC`: powers by repeated products (`gfOf_gfPowC`); `hornerC`: the value `Σ_j c_j x^j` of a
  polynomial with coefficients in the field (`Walsh.polyEval`) by Horner's rule
  (**`gfOf_hornerC`**); `gfBitC`: the output bit, one counted test of bit `0`.

**Costs**: with all masks below `2^q`, every operation acts on numbers below `2^(2q)` and costs
at most `cB(2q)`: a product costs at most `9 q cB(2q)` (`gfMulC_cost_le`), a power `x^k` at most
`9 k q cB(2q)` and the evaluation of a polynomial with `k` coefficients at most `10 k q cB(2q)`
(`hornerC_cost_le`).
-/

open Polynomial
open scoped BigOperators

namespace Graded

namespace Algo

namespace X

open Exec

/-! ### Counted operations on masks -/

/-- A counted exclusive or of two masks (the sum of binary polynomials). -/
def mxorC (a b : ℕ) : Cnt ℕ := ⟨a ^^^ b, cN a b⟩

/-- A counted shift of a mask by `k` places (the product with `X^k`, or with `2^k`). -/
def mshlC (a k : ℕ) : Cnt ℕ := ⟨a <<< k, cN a (2 ^ k)⟩

@[simp] lemma mxorC_val (a b : ℕ) : (mxorC a b).val = a ^^^ b := rfl
@[simp] lemma mxorC_cost (a b : ℕ) : (mxorC a b).cost = cN a b := rfl
@[simp] lemma mshlC_val (a k : ℕ) : (mshlC a k).val = a <<< k := rfl
@[simp] lemma mshlC_cost (a k : ℕ) : (mshlC a k).cost = cN a (2 ^ k) := rfl

lemma two_pow_le_two_pow' {a b : ℕ} (h : a ≤ b) : 2 ^ a ≤ 2 ^ b :=
  Nat.pow_le_pow_right (by norm_num) h

lemma lt_two_pow_mono {x a b : ℕ} (hx : x < 2 ^ a) (h : a ≤ b) : x < 2 ^ b :=
  hx.trans_le (two_pow_le_two_pow' h)

lemma shiftLeft_lt {a q k : ℕ} (ha : a < 2 ^ q) : a <<< k < 2 ^ (q + k) := by
  rw [Nat.shiftLeft_eq, pow_add]
  exact Nat.mul_lt_mul_of_pos_right ha (Nat.two_pow_pos k)

/-! ### The element of a mask -/

/-- **The element of `GF q` with mask `a`**: the binary polynomial `ofMask a` at the generator
`α` of the polynomial basis. -/
noncomputable def gfOf (q a : ℕ) : Walsh.GF q := aeval (Walsh.gfPB q).gen (Field.ofMask a)

@[simp] lemma gfOf_zero (q : ℕ) : gfOf q 0 = 0 := by simp [gfOf]

/-- **The sum is the exclusive or of the masks.** -/
lemma gfOf_xor (q a b : ℕ) : gfOf q (a ^^^ b) = gfOf q a + gfOf q b := by
  simp [gfOf, Field.ofMask_xor]

/-- **Reduction modulo the field mask does not change the element.** -/
lemma gfOf_pmodM {q : ℕ} (hq : q ≠ 0) (a : ℕ) :
    gfOf q (Field.pmodM a (Field.irrMask q)) = gfOf q a := by
  unfold gfOf
  rw [Field.ofMask_pmodM]
  exact aeval_modByMonic_eq_self_of_root (Field.aeval_gfPBirr_gen hq)

/-- `boolZ` reads a bit as `0` or `1`. -/
lemma boolZ_eq (b : Bool) : Walsh.boolZ b = if b then 1 else 0 := rfl

/-- **The coordinates of `gfPhi` are the bits of the mask**: for `a < 2^q`, the element of the mask
`a` is `gfPhi q hq` of its `q` bits. -/
theorem gfOf_eq_gfPhi {q : ℕ} (hq : q ≠ 0) {a : ℕ} (ha : a < 2 ^ q) :
    gfOf q a = Walsh.gfPhi q hq (fun i => a.testBit i) := by
  have hdeg : (Field.ofMask a).natDegree < q := by
    rw [Field.natDegree_ofMask]
    have := Nat.size_le.2 ha
    omega
  have e1 : Walsh.gfPhi q hq (fun i => a.testBit i) =
      ∑ i : Fin q, Walsh.boolZ (a.testBit i) • Walsh.gfBasis q hq i := by
    rw [← Module.Basis.equivFun_symm_apply]; rfl
  rw [e1, gfOf, aeval_eq_sum_range' hdeg,
    ← Fin.sum_univ_eq_sum_range (fun i => (Field.ofMask a).coeff i • (Walsh.gfPB q).gen ^ i) q]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Field.coeff_ofMask, Walsh.gfBasis_apply, boolZ_eq]

/-- The output bit of `gfPhi` is the bit of `α^0`. -/
lemma gfBit_gfPhi {q : ℕ} (hq : q ≠ 0) (x : Bits (Fin q)) :
    Walsh.gfBit q hq (Walsh.gfPhi q hq x) = bv (x ⟨0, Nat.pos_of_ne_zero hq⟩) := by
  have e1 : Walsh.gfPhi q hq x = (Walsh.gfBasis q hq).equivFun.symm (fun i => Walsh.boolZ (x i)) :=
    rfl
  show (Walsh.gfBasis q hq).equivFun (Walsh.gfPhi q hq x) ⟨0, Nat.pos_of_ne_zero hq⟩ = _
  rw [e1, LinearEquiv.apply_symm_apply]
  rfl

/-- **The output bit is bit `0` of the mask.** -/
theorem gfBit_gfOf {q : ℕ} (hq : q ≠ 0) {a : ℕ} (ha : a < 2 ^ q) :
    Walsh.gfBit q hq (gfOf q a) = bv (a.testBit 0) := by
  rw [gfOf_eq_gfPhi hq ha, gfBit_gfPhi]

/-! ### Carry-less products -/

/-- The carry-less product of the mask `a` with the lowest `k` bits of `b`. -/
def clmulF (a b : ℕ) : ℕ → ℕ
  | 0 => 0
  | k + 1 => clmulF a b k ^^^ (if b.testBit k then a <<< k else 0)

/-- The polynomial of the lowest `k` bits. -/
lemma ofMask_eq_sum_range {b k : ℕ} (hk : b.size ≤ k) :
    Field.ofMask b = ∑ i ∈ Finset.range k, if b.testBit i then (X : (ZMod 2)[X]) ^ i else 0 := by
  ext j
  rw [Field.coeff_ofMask, finsetSum_coeff]
  simp only [apply_ite (fun p : (ZMod 2)[X] => p.coeff j), coeff_X_pow, coeff_zero]
  rw [Finset.sum_eq_single j]
  · by_cases hj : j < k
    · simp
    · rw [Field.testBit_eq_false_of_size_le (by omega)]
      simp
  · intro i _ hij
    simp [Ne.symm hij]
  · intro hj
    rw [Finset.mem_range] at hj
    rw [Field.testBit_eq_false_of_size_le (by omega)]
    simp

lemma ofMask_clmulF_sum (a b : ℕ) : ∀ k, Field.ofMask (clmulF a b k) =
    Field.ofMask a * ∑ i ∈ Finset.range k, if b.testBit i then (X : (ZMod 2)[X]) ^ i else 0
  | 0 => by simp [clmulF]
  | k + 1 => by
    rw [clmulF, Field.ofMask_xor, ofMask_clmulF_sum a b k, Finset.sum_range_succ, mul_add]
    congr 1
    split_ifs
    · rw [Field.ofMask_shiftLeft, mul_comm]
    · simp

/-- **The carry-less product is the product of binary polynomials** once `b < 2^k`. -/
theorem ofMask_clmulF (a : ℕ) {b k : ℕ} (hb : b < 2 ^ k) :
    Field.ofMask (clmulF a b k) = Field.ofMask a * Field.ofMask b := by
  rw [ofMask_clmulF_sum, ← ofMask_eq_sum_range (Nat.size_le.2 hb)]

lemma clmulF_lt {a q : ℕ} (ha : a < 2 ^ q) (b : ℕ) : ∀ k, clmulF a b k < 2 ^ (q + k)
  | 0 => by simp [clmulF]
  | k + 1 => by
    rw [clmulF]
    refine Nat.xor_lt_two_pow (lt_two_pow_mono (clmulF_lt ha b k) (by omega)) ?_
    split_ifs
    · exact lt_two_pow_mono (shiftLeft_lt ha) (by omega)
    · exact Nat.two_pow_pos _

/-- **The counted carry-less product** with `k` rounds: per round a bit test of `b`, the shift of
`a` and an exclusive or. -/
def clmulC (a b : ℕ) : ℕ → Cnt ℕ
  | 0 => pure 0
  | k + 1 => do
    let r ← clmulC a b k
    let t ← Gen.testBitC b k
    let s ← mshlC a k
    mxorC r (if t then s else 0)

@[simp] lemma clmulC_val (a b : ℕ) : ∀ k, (clmulC a b k).val = clmulF a b k
  | 0 => rfl
  | k + 1 => by
    simp only [clmulC, val_bind, clmulC_val a b k, Gen.testBitC_val, mshlC_val, mxorC_val,
      clmulF]

/-- **The cost of the counted carry-less product**: three operations per round on numbers below
`2^Z`. -/
lemma clmulC_cost_le {a b q Z : ℕ} (ha : a < 2 ^ q) (hb : b < 2 ^ Z) :
    ∀ k, q + k ≤ Z → k ≤ Z → (clmulC a b k).cost ≤ 3 * k * cB Z
  | 0, _, _ => by simp [clmulC]
  | k + 1, hk, hk' => by
    have ih := clmulC_cost_le ha hb k (by omega) (by omega)
    have hr : clmulF a b k < 2 ^ Z := lt_two_pow_mono (clmulF_lt ha b k) (by omega)
    have hs : a <<< k < 2 ^ Z := lt_two_pow_mono (shiftLeft_lt ha) (by omega)
    have h1 : cN b k ≤ cB Z := cN_le_cB hb (lt_two_pow_mono Nat.lt_two_pow_self (by omega))
    have h2 : cN a (2 ^ k) ≤ cB Z :=
      cN_le_cB (lt_two_pow_mono ha (by omega)) (Nat.pow_lt_pow_right (by norm_num) (by omega))
    have h3 : cN (clmulF a b k) (if b.testBit k then a <<< k else 0) ≤ cB Z := by
      refine cN_le_cB hr ?_
      split_ifs
      · exact hs
      · exact Nat.two_pow_pos _
    simp only [clmulC, cost_bind, clmulC_val, Gen.testBitC_cost, Gen.testBitC_val, mshlC_cost,
      mshlC_val, mxorC_cost]
    nlinarith

/-! ### Products in `GF q` -/

/-- The product of masks in `GF q`: the carry-less product reduced modulo the field mask `m`. -/
def gfMulM (q m a b : ℕ) : ℕ := Field.pmodM (clmulF a b q) m

/-- **The counted product in `GF q`**: the carry-less product, then the counted remainder modulo
the field mask `m`. -/
def gfMulC (q m a b : ℕ) : Cnt ℕ := do
  let c ← clmulC a b q
  Field.pmodC c m

@[simp] lemma gfMulC_val (q m a b : ℕ) : (gfMulC q m a b).val = gfMulM q m a b := by
  simp [gfMulC, gfMulM]

lemma size_irrMask (q : ℕ) : (Field.irrMask q).size = q + 1 :=
  Field.size_eq_of_mem (Field.two_pow_le_irrMask q) (Field.irrMask_lt q)

/-- **The product of masks below `2^q` is again below `2^q`.** -/
lemma gfMulM_lt (q a b : ℕ) : gfMulM q (Field.irrMask q) a b < 2 ^ q := by
  have h := Field.size_pmodM_lt (clmulF a b q) (Field.irrMask_ne_zero q)
  rw [size_irrMask] at h
  exact Nat.size_le.1 (by unfold gfMulM; omega)

/-- **The product of masks is the product in the field.** -/
theorem gfOf_gfMulM {q : ℕ} (hq : q ≠ 0) (a : ℕ) {b : ℕ} (hb : b < 2 ^ q) :
    gfOf q (gfMulM q (Field.irrMask q) a b) = gfOf q a * gfOf q b := by
  rw [gfMulM, gfOf_pmodM hq, gfOf, ofMask_clmulF a hb, map_mul]
  rfl

/-- **The cost of a product in `GF q`**: at most `9 q` operations on numbers below `2^(2q)`. -/
theorem gfMulC_cost_le {q a b : ℕ} (hq : 1 ≤ q) (ha : a < 2 ^ q) (hb : b < 2 ^ q) :
    (gfMulC q (Field.irrMask q) a b).cost ≤ 9 * q * cB (2 * q) := by
  have h1 := clmulC_cost_le (Z := 2 * q) ha (lt_two_pow_mono hb (by omega)) q (by omega)
    (by omega)
  have hc : clmulF a b q < 2 ^ (2 * q) := lt_two_pow_mono (clmulF_lt ha b q) (by omega)
  have hm : Field.irrMask q < 2 ^ (2 * q) :=
    lt_two_pow_mono (Field.irrMask_lt q) (by omega)
  have h2 := Field.pmodC_cost_le hc hm
  simp only [gfMulC, cost_bind, clmulC_val]
  nlinarith

/-! ### Powers -/

/-- **The counted power** `x^k` in `GF q`, by `k` products. -/
def gfPowC (q m x : ℕ) : ℕ → Cnt ℕ
  | 0 => pure 1
  | k + 1 => do
    let p ← gfPowC q m x k
    gfMulC q m p x

lemma gfPowC_lt {q : ℕ} (hq : q ≠ 0) (x : ℕ) :
    ∀ k, (gfPowC q (Field.irrMask q) x k).val < 2 ^ q
  | 0 => by
    simp only [gfPowC, val_pure]
    exact Nat.one_lt_two_pow hq
  | k + 1 => by
    simp only [gfPowC, val_bind, gfMulC_val]
    exact gfMulM_lt _ _ _

/-- **The counted power is the power in the field.** -/
theorem gfOf_gfPowC {q : ℕ} (hq : q ≠ 0) {x : ℕ} (hx : x < 2 ^ q) :
    ∀ k, gfOf q (gfPowC q (Field.irrMask q) x k).val = gfOf q x ^ k
  | 0 => by simp [gfPowC, gfOf, Field.ofMask_one]
  | k + 1 => by
    simp only [gfPowC, val_bind, gfMulC_val]
    rw [gfOf_gfMulM hq _ hx, gfOf_gfPowC hq hx k, pow_succ]

/-- The cost of a power: `k` products. -/
theorem gfPowC_cost_le {q x : ℕ} (hq : 1 ≤ q) (hx : x < 2 ^ q) :
    ∀ k, (gfPowC q (Field.irrMask q) x k).cost ≤ k * (9 * q * cB (2 * q))
  | 0 => by simp [gfPowC]
  | k + 1 => by
    have ih := gfPowC_cost_le hq hx k
    have h := gfMulC_cost_le hq (gfPowC_lt (by omega) x k) hx
    simp only [gfPowC, cost_bind]
    nlinarith

/-! ### Evaluation of polynomials -/

/-- **Counted evaluation by Horner's rule** of the polynomial with the coefficient masks
`c 0, …, c (k-1)` at the mask `x`: `c 0 + x (c 1 + x (⋯))`. -/
def hornerC (q m x : ℕ) : (k : ℕ) → (Fin k → ℕ) → Cnt ℕ
  | 0, _ => pure 0
  | k + 1, c => do
    let r ← hornerC q m x k (fun j => c j.succ)
    let p ← gfMulC q m r x
    mxorC (c 0) p

lemma hornerC_lt {q : ℕ} (x : ℕ) :
    ∀ (k : ℕ) (c : Fin k → ℕ), (∀ j, c j < 2 ^ q) →
      (hornerC q (Field.irrMask q) x k c).val < 2 ^ q
  | 0, _, _ => by simp [hornerC]
  | k + 1, c, hc => by
    simp only [hornerC, val_bind, gfMulC_val, mxorC_val]
    exact Nat.xor_lt_two_pow (hc 0) (gfMulM_lt _ _ _)

/-- **The counted evaluation is `polyEval`** of the coefficients at the point. -/
theorem gfOf_hornerC {q : ℕ} (hq : q ≠ 0) {x : ℕ} (hx : x < 2 ^ q) :
    ∀ (k : ℕ) (c : Fin k → ℕ), gfOf q (hornerC q (Field.irrMask q) x k c).val =
      Walsh.polyEval (fun j => gfOf q (c j)) (gfOf q x)
  | 0, _ => by simp [hornerC, Walsh.polyEval]
  | k + 1, c => by
    simp only [hornerC, val_bind, gfMulC_val, mxorC_val]
    rw [gfOf_xor, gfOf_gfMulM hq _ hx, gfOf_hornerC hq hx k]
    simp only [Walsh.polyEval, Fin.sum_univ_succ, Fin.val_zero, pow_zero, mul_one, Fin.val_succ,
      pow_succ, Finset.sum_mul]
    congr 1
    refine Finset.sum_congr rfl fun j _ => ?_
    ring

/-- **The cost of the evaluation**: at most `10 q` operations on numbers below `2^(2q)` per
coefficient. -/
theorem hornerC_cost_le {q x : ℕ} (hq : 1 ≤ q) (hx : x < 2 ^ q) :
    ∀ (k : ℕ) (c : Fin k → ℕ), (∀ j, c j < 2 ^ q) →
      (hornerC q (Field.irrMask q) x k c).cost ≤ k * (10 * q * cB (2 * q))
  | 0, _, _ => by simp [hornerC]
  | k + 1, c, hc => by
    have ih := hornerC_cost_le hq hx k (fun j => c j.succ) (fun j => hc j.succ)
    have hr := hornerC_lt (q := q) x k (fun j => c j.succ) (fun j => hc j.succ)
    have h1 := gfMulC_cost_le hq hr hx
    have h2 : cN (c 0) (gfMulM q (Field.irrMask q) (hornerC q (Field.irrMask q) x k
        (fun j => c j.succ)).val x) ≤ cB (2 * q) :=
      cN_le_cB (lt_two_pow_mono (hc 0) (by omega)) (lt_two_pow_mono (gfMulM_lt _ _ _) (by omega))
    have h3 : 1 ≤ cB (2 * q) := one_le_cB _
    simp only [hornerC, cost_bind, mxorC_cost, gfMulC_val]
    nlinarith

/-! ### The output bit -/

/-- **The counted output bit**: the lowest bit of the mask, one counted bit test. -/
def gfBitC (a : ℕ) : Cnt Bool := Gen.testBitC a 0

lemma gfBitC_val (a : ℕ) : (gfBitC a).val = a.testBit 0 := rfl

lemma gfBitC_cost (a : ℕ) : (gfBitC a).cost = cN a 0 := rfl

/-- **The counted output bit is `gfBit`** of the element. -/
theorem gfBit_gfBitC {q : ℕ} (hq : q ≠ 0) {a : ℕ} (ha : a < 2 ^ q) :
    Walsh.gfBit q hq (gfOf q a) = bv (gfBitC a).val := by
  rw [gfBitC_val, gfBit_gfOf hq ha]

end X

end Algo

end Graded
