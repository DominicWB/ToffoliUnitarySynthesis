import GradedSynthesis.Gen.BasicReg
import GradedSynthesis.Walsh.FieldDet

/-!
# Counted generation of the field arithmetic circuits (Lemma A.1)

The sign layers of the basis words (A4) evaluate polynomials over `GF(2^q)` by Horner's rule with
reversible multiply-add steps (`Walsh.mulAddL`, `Walsh.evL`). This file gives the generators of
these gate lists on wire numbers (`Gen/Reg.lean`): a counted function whose value is the gate list
relabelled by any numbering `f` that the counted wire families compute.

The only public data of the field circuits are the **reduction columns** `R_{bk} = [α^k]_b`
(`Walsh.redCol`): column `k` is the mask of `X^k` modulo the least irreducible binary polynomial
of degree `q`, whose mask `Field.irrMask q` is found by the counted search `Field.irrC`
(`Field.irrC_val`, `Field.irrC_cost_le`); its bits are the coordinates of `α^k`
(`Walsh.redCol_eq_bit`).

* `xorCW`, `sizeCW`, `shlCW`: counted exclusive or, bit length and left shift of masks, each
  charged `Exec.cN` on its operands (the shift by `s` as the product with `2^s`).
* `Field.pmodFR`, `Field.pmodMR`: the counted reduction loop `Field.pmodF` and remainder
  `Field.pmodM` of binary polynomials on masks, from these operations
  (`Field.pmodMR_val`, `Field.pmodMR_cost_le`: at most `(6Z + 1) cB(Z + 1)` for operands below
  `2^Z`).
* `Walsh.redColR M k`: the counted reduction column `k` of the field mask `M`, the remainder of
  `2^k` modulo `M`; for `M = Field.irrMask q` its bit `b` is `R_{bk} = 1` (`redColR_testBit`);
  `Walsh.redColBR`: the entries as a counted `Bool` matrix (`redColBR_val`).
* `Walsh.kIdxR`, `Walsh.addLR`, `Walsh.convLR`, `Walsh.redLR`, `Walsh.mulAddLR`: the index of
  the convolution `Walsh.kIdx'` and the gate lists `Walsh.addL`, `Walsh.convL`, `Walsh.redL`,
  `Walsh.mulAddL` of one multiply-add step.
* `Walsh.evLR`: Horner evaluation `Walsh.evL`, generated in its unrolled form (`evL_eq`): the
  multiply-add steps `j = m − 1, …, 0`.

Every generator has a relational value lemma (`*_val`) and an explicit cost bound
(`*_cost_le`): with all operands below `2^Z`, `q + q ≤ Z` and wire families of cost at most `cw`,
one multiply-add step costs at most `(2q + 1)(Z + 1)(12 cB(Z + 1) + 7 cw + 9)`.
-/

namespace Graded

namespace Gen

open Exec

/-! ### Counted operations on masks -/

/-- A counted exclusive or of two masks (the sum of binary polynomials). -/
def xorCW (a b : ℕ) : Cnt ℕ := ⟨a ^^^ b, cN a b⟩

/-- A counted bit length. -/
def sizeCW (a : ℕ) : Cnt ℕ := ⟨a.size, cN a 0⟩

/-- A counted left shift by `s` places, charged as the product with `2^s`. -/
def shlCW (a s : ℕ) : Cnt ℕ := ⟨a <<< s, cN a (2 ^ s)⟩

@[simp] lemma xorCW_val (a b : ℕ) : (xorCW a b).val = a ^^^ b := rfl
@[simp] lemma xorCW_cost (a b : ℕ) : (xorCW a b).cost = cN a b := rfl
@[simp] lemma sizeCW_val (a : ℕ) : (sizeCW a).val = a.size := rfl
@[simp] lemma sizeCW_cost (a : ℕ) : (sizeCW a).cost = cN a 0 := rfl
@[simp] lemma shlCW_val (a s : ℕ) : (shlCW a s).val = a <<< s := rfl
@[simp] lemma shlCW_cost (a s : ℕ) : (shlCW a s).cost = cN a (2 ^ s) := rfl

/-! ### The counted remainder of binary polynomials -/

namespace Field

/-- **The counted reduction loop** (`Field.pmodF`): while `x` has at least as many bits as `b`,
add to it the divisor `b` shifted to the bit length of `x`. Each round computes the two bit
lengths and compares them, and unless it stops, the shift, the shifted divisor and the exclusive
or, all as counted operations. -/
def pmodFR (b : ℕ) : ℕ → ℕ → Cnt ℕ
  | 0, x => pure x
  | f + 1, x => do
    let sx ← sizeCW x
    let sb ← sizeCW b
    let c ← ltC sx sb
    if c then pure x else do
      let s ← subC sx sb
      let y ← shlCW b s
      let z ← xorCW x y
      pmodFR b f z

/-- **The counted remainder of binary polynomials on masks** (`Field.pmodM`): the counted loop
with fuel the counted bit length of `a`. -/
def pmodMR (a b : ℕ) : Cnt ℕ := do
  let s ← sizeCW a
  pmodFR b s a

theorem pmodFR_val (b : ℕ) : ∀ f x : ℕ, (pmodFR b f x).val = Graded.Field.pmodF b f x
  | 0, _ => rfl
  | f + 1, x => by
    simp only [pmodFR, Graded.Field.pmodF, val_bind, sizeCW_val, ltC_val]
    by_cases h : x.size < b.size
    · simp [h]
    · simp only [h, decide_false, Bool.false_eq_true, if_false, val_bind, subC_val, shlCW_val,
        xorCW_val]
      exact pmodFR_val b f _

/-- **The counted remainder is the remainder of binary polynomials on masks.** -/
@[simp] theorem pmodMR_val (a b : ℕ) : (pmodMR a b).val = Graded.Field.pmodM a b := by
  simp only [pmodMR, val_bind, sizeCW_val]
  exact pmodFR_val b _ _

/-- Each round of the counted loop costs at most six operations on numbers below `2^(Z+1)`. -/
theorem pmodFR_cost_le {b Z : ℕ} (hb : b < 2 ^ Z) :
    ∀ f x : ℕ, x < 2 ^ Z → (pmodFR b f x).cost ≤ 6 * f * cB (Z + 1)
  | 0, _, _ => by simp [pmodFR]
  | f + 1, x, hx => by
    have hZ1 : cB Z ≤ cB (Z + 1) := cB_mono (by omega)
    have hsx : x.size < 2 ^ Z := (Nat.size_le.2 hx).trans_lt Nat.lt_two_pow_self
    have hsb : b.size < 2 ^ Z := (Nat.size_le.2 hb).trans_lt Nat.lt_two_pow_self
    have h0 : (0 : ℕ) < 2 ^ Z := Nat.two_pow_pos Z
    have c1 : cN x 0 ≤ cB Z := cN_le_cB hx h0
    have c2 : cN b 0 ≤ cB Z := cN_le_cB hb h0
    have c3 : cN x.size b.size ≤ cB Z := cN_le_cB hsx hsb
    simp only [pmodFR, cost_bind, sizeCW_cost, sizeCW_val, ltC_cost, ltC_val]
    by_cases h : x.size < b.size
    · simp only [h, decide_true, if_true, cost_pure]
      have e : 6 * (f + 1) * cB (Z + 1) = 6 * ((f + 1) * cB (Z + 1)) := by ring
      have hf : cB (Z + 1) ≤ (f + 1) * cB (Z + 1) := Nat.le_mul_of_pos_left _ (by omega)
      omega
    · simp only [h, decide_false, Bool.false_eq_true, if_false, cost_bind, subC_cost, subC_val,
        shlCW_cost, shlCW_val, xorCW_cost, xorCW_val]
      have hle : b.size ≤ x.size := not_lt.1 h
      have hy := Graded.Field.shift_lt_two_pow hx hle
      have c4 : cN x.size b.size ≤ cB Z := c3
      have hs : x.size - b.size ≤ Z := (Nat.sub_le _ _).trans (Nat.size_le.2 hx)
      have hp : 2 ^ (x.size - b.size) < 2 ^ (Z + 1) :=
        Nat.pow_lt_pow_right (by norm_num) (by omega)
      have hb1 : b < 2 ^ (Z + 1) := hb.trans (Nat.pow_lt_pow_right (by norm_num) (by omega))
      have c5 : cN b (2 ^ (x.size - b.size)) ≤ cB (Z + 1) := cN_le_cB hb1 hp
      have c6 : cN x (b <<< (x.size - b.size)) ≤ cB Z := cN_le_cB hx hy
      have ih := pmodFR_cost_le hb f _ (Nat.xor_lt_two_pow hx hy)
      have e : 6 * (f + 1) * cB (Z + 1) = 6 * f * cB (Z + 1) + 6 * cB (Z + 1) := by ring
      omega

/-- **The cost of the counted remainder**: for `a, b < 2^Z`, at most `(6Z + 1) cB(Z + 1)`. -/
theorem pmodMR_cost_le {a b Z : ℕ} (ha : a < 2 ^ Z) (hb : b < 2 ^ Z) :
    (pmodMR a b).cost ≤ (6 * Z + 1) * cB (Z + 1) := by
  have h1 := pmodFR_cost_le hb a.size a ha
  have hs : a.size ≤ Z := Nat.size_le.2 ha
  have h0 : cN a 0 ≤ cB Z := cN_le_cB ha (Nat.two_pow_pos Z)
  have hZ1 : cB Z ≤ cB (Z + 1) := cB_mono (by omega)
  have h2 : 6 * a.size * cB (Z + 1) ≤ 6 * Z * cB (Z + 1) := by gcongr
  have e : (6 * Z + 1) * cB (Z + 1) = 6 * Z * cB (Z + 1) + cB (Z + 1) := by ring
  simp only [pmodMR, cost_bind, sizeCW_cost, sizeCW_val]
  omega

end Field

/-! ### The reduction columns -/

namespace Walsh

variable {ι : Type*}

/-- **The counted reduction column `k`** of the field mask `M`: the remainder of `X^k`, the mask
`2^k`, modulo the binary polynomial of `M`. For `M = Field.irrMask q` its bits are the coordinates
of `α^k` (`redColR_testBit`). -/
def redColR (M k : ℕ) : Cnt ℕ := do
  let p ← pow2C k
  Field.pmodMR p M

@[simp] lemma redColR_val (M k : ℕ) : (redColR M k).val = Graded.Field.pmodM (2 ^ k) M := by
  simp [redColR, pow2C_val]

/-- **The bits of the counted reduction columns are the reduction columns** `R_{bk}` of the
multiply-add circuit. -/
theorem redColR_testBit {q : ℕ} (hq : q ≠ 0) (k : Fin (q + q)) (b : Fin q) :
    (redColR (Graded.Field.irrMask q) k).val.testBit b =
      decide (Graded.Walsh.redCol hq b k = 1) := by
  rw [redColR_val, Graded.Walsh.redCol_eq_bit hq]
  cases (Graded.Field.pmodM (2 ^ (k : ℕ)) (Graded.Field.irrMask q)).testBit b <;> decide

/-- **The reduction columns as a counted `Bool` matrix**: entry `(b, k)` is bit `b` of the counted
column `k`. -/
def redColBR (M b k : ℕ) : Cnt Bool := do
  let c ← redColR M k
  testBitC c b

theorem redColBR_val {q : ℕ} (hq : q ≠ 0) (b : Fin q) (k : Fin (q + q)) :
    (redColBR (Graded.Field.irrMask q) b k).val = decide (Graded.Walsh.redCol hq b k = 1) := by
  simp only [redColBR, val_bind, testBitC_val]
  exact redColR_testBit hq k b

lemma redColR_lt {M k Z : ℕ} (hk : k < Z) (hM : M < 2 ^ Z) : (redColR M k).val < 2 ^ Z := by
  rw [redColR_val]
  exact Graded.Field.pmodM_lt_two_pow (Nat.pow_lt_pow_right (by norm_num) hk) hM

/-- The cost of a counted reduction column: for `k < Z` and `M < 2^Z`, at most
`(7Z + 1) cB(Z + 1)`. -/
theorem redColR_cost_le {M k Z : ℕ} (hk : k < Z) (hM : M < 2 ^ Z) :
    (redColR M k).cost ≤ (7 * Z + 1) * cB (Z + 1) := by
  have h1 := pow2C_cost_le k
  have h2 := Field.pmodMR_cost_le (Nat.pow_lt_pow_right (by norm_num) hk : 2 ^ k < 2 ^ Z) hM
  have h3 : k * cB (k + 1) ≤ Z * cB (Z + 1) :=
    Nat.mul_le_mul (by omega) (cB_mono (by omega))
  have e : (7 * Z + 1) * cB (Z + 1) = Z * cB (Z + 1) + (6 * Z + 1) * cB (Z + 1) := by ring
  simp only [redColR, cost_bind, pow2C_val]
  omega

theorem redColBR_cost_le {M b k Z : ℕ} (hk : k < Z) (hM : M < 2 ^ Z) (hb : b < 2 ^ Z) :
    (redColBR M b k).cost ≤ (7 * Z + 2) * cB (Z + 1) := by
  have h1 := redColR_cost_le hk hM
  have h2 : cN (redColR M k).val b ≤ cB Z := cN_le_cB (redColR_lt hk hM) hb
  have h3 : cB Z ≤ cB (Z + 1) := cB_mono (by omega)
  have e : (7 * Z + 2) * cB (Z + 1) = (7 * Z + 1) * cB (Z + 1) + cB (Z + 1) := by ring
  simp only [redColBR, cost_bind, testBitC_cost]
  omega

/-! ### The gate lists of one multiply-add step -/

/-- **The counted index `i + j`** of the convolution (`Walsh.kIdx'`). -/
def kIdxR (i j : ℕ) : Cnt ℕ := addN i j

lemma kIdxR_val {q : ℕ} (i j : Fin q) : (kIdxR i j).val = (Graded.Walsh.kIdx' i j : ℕ) := rfl

@[simp] lemma kIdxR_val' (i j : ℕ) : (kIdxR i j).val = i + j := rfl

@[simp] lemma kIdxR_cost (i j : ℕ) : (kIdxR i j).cost = cN i j := rfl

/-- One gate of the addend: `h_b ⊕= a_b`. -/
def addGR (aR hR : ℕ → Cnt ℕ) (b : ℕ) : Cnt (Gate ℕ) := do
  let x ← aR b
  let y ← hR b
  pure (Gate.cnot x y)

/-- **The counted addend** (`Walsh.addL`): `h_b ⊕= a_b` for `b = 0, …, q − 1`. -/
def addLR (q : ℕ) (aR hR : ℕ → Cnt ℕ) : Cnt (List (Gate ℕ)) :=
  forC q (addGR aR hR)

/-- One gate of the convolution: `c_{i+j} ⊕= x_i y_j`. -/
def convGR (xR yR cR : ℕ → Cnt ℕ) (i j : ℕ) : Cnt (Gate ℕ) := do
  let a ← xR i
  let b ← yR j
  let k ← kIdxR i j
  let c ← cR k
  pure (Gate.toffoli a b c)

/-- **The counted convolution** (`Walsh.convL`): `c_{i+j} ⊕= x_i y_j`, `i` outer. -/
def convLR (q : ℕ) (xR yR cR : ℕ → Cnt ℕ) : Cnt (List (Gate ℕ)) :=
  forFlatC q fun i => forC q (convGR xR yR cR i)

/-- One step of the reduction: the CNOT `c_k → h_b` if bit `b` of the column mask `col` is set,
and nothing otherwise. -/
def redGR (cR hR : ℕ → Cnt ℕ) (k col b : ℕ) : Cnt (List (Gate ℕ)) := do
  let e ← testBitC col b
  if e then do
    let x ← cR k
    let y ← hR b
    pure [Gate.cnot x y]
  else pure []

/-- The reduction gates of column `k`: the counted column, then the steps `b = 0, …, q − 1`. -/
def redKR (q M : ℕ) (cR hR : ℕ → Cnt ℕ) (k : ℕ) : Cnt (List (Gate ℕ)) := do
  let col ← redColR M k
  forFlatC q (redGR cR hR k col)

/-- **The counted reduction** (`Walsh.redL`) with the field mask `M`: for each column
`k = 0, …, 2q − 1` the counted reduction column, and for each `b = 0, …, q − 1` the CNOT
`c_k → h_b` when bit `b` of the column is set. -/
def redLR (q M : ℕ) (cR hR : ℕ → Cnt ℕ) : Cnt (List (Gate ℕ)) := do
  let n ← addN q q
  forFlatC n (redKR q M cR hR)

/-- **One counted multiply-add step** (`Walsh.mulAddL`): convolution, reduction, addend. -/
def mulAddLR (q M : ℕ) (xR yR cR hR aR : ℕ → Cnt ℕ) : Cnt (List (Gate ℕ)) := do
  let l₁ ← convLR q xR yR cR
  let l₂ ← redLR q M cR hR
  let l₃ ← addLR q aR hR
  let l₄ ← appendC l₂ l₃
  appendC l₁ l₄

/-- The addend relabelled by `f`. -/
theorem addLR_val (f : ι → ℕ) {q : ℕ} (a h : Fin q → ι) (aR hR : ℕ → Cnt ℕ)
    (ha : ∀ b : Fin q, (aR b).val = f (a b)) (hh : ∀ b : Fin q, (hR b).val = f (h b)) :
    (addLR q aR hR).val = (Graded.Walsh.addL a h).map (Gate.map f) := by
  rw [addLR, forC_val, Graded.Walsh.addL, List.map_map]
  refine List.map_congr_left fun b _ => ?_
  simp [addGR, ha b, hh b, Gate.map]

/-- The convolution relabelled by `f`. -/
theorem convLR_val (f : ι → ℕ) {q : ℕ} (x y : Fin q → ι) (c : Fin (q + q) → ι)
    (xR yR cR : ℕ → Cnt ℕ) (hx : ∀ i : Fin q, (xR i).val = f (x i))
    (hy : ∀ j : Fin q, (yR j).val = f (y j)) (hc : ∀ k : Fin (q + q), (cR k).val = f (c k)) :
    (convLR q xR yR cR).val = (Graded.Walsh.convL x y c).map (Gate.map f) := by
  rw [convLR, forFlatC_val, Graded.Walsh.convL, List.map_flatMap]
  refine List.flatMap_congr fun i _ => ?_
  rw [forC_val, List.map_map]
  refine List.map_congr_left fun j _ => ?_
  have hk := hc (Graded.Walsh.kIdx' i j)
  rw [← kIdxR_val] at hk
  simp only [convGR, val_bind, val_pure, Function.comp_apply, Gate.map, hx i, hy j, hk]

/-- The reduction relabelled by `f`, for the field mask `M = Field.irrMask q`. -/
theorem redLR_val (f : ι → ℕ) {q : ℕ} (hq : q ≠ 0) {M : ℕ} (hM : M = Graded.Field.irrMask q)
    (c : Fin (q + q) → ι) (h : Fin q → ι) (cR hR : ℕ → Cnt ℕ)
    (hc : ∀ k : Fin (q + q), (cR k).val = f (c k)) (hh : ∀ b : Fin q, (hR b).val = f (h b)) :
    (redLR q M cR hR).val = (Graded.Walsh.redL hq c h).map (Gate.map f) := by
  subst hM
  simp only [redLR, val_bind, addN_val]
  rw [forFlatC_val, Graded.Walsh.redL, List.map_flatMap]
  refine List.flatMap_congr fun k _ => ?_
  simp only [redKR, val_bind]
  rw [forFlatC_val, List.map_flatMap]
  refine List.flatMap_congr fun b _ => ?_
  have e : (Graded.Field.pmodM (2 ^ (k : ℕ)) (Graded.Field.irrMask q)).testBit b =
      decide (Graded.Walsh.redCol hq b k = 1) := by
    rw [← redColR_val]
    exact redColR_testBit hq k b
  simp only [redGR, val_bind, testBitC_val, redColR_val, e]
  by_cases hr : Graded.Walsh.redCol hq b k = 1
  · simp [hr, hc k, hh b, Gate.map]
  · simp [hr]

/-- **One multiply-add step relabelled by `f`**, for the field mask `M = Field.irrMask q`. -/
theorem mulAddLR_val (f : ι → ℕ) {q : ℕ} (hq : q ≠ 0) {M : ℕ} (hM : M = Graded.Field.irrMask q)
    (x y : Fin q → ι) (c : Fin (q + q) → ι) (h a : Fin q → ι) (xR yR cR hR aR : ℕ → Cnt ℕ)
    (hx : ∀ i : Fin q, (xR i).val = f (x i)) (hy : ∀ j : Fin q, (yR j).val = f (y j))
    (hc : ∀ k : Fin (q + q), (cR k).val = f (c k)) (hh : ∀ b : Fin q, (hR b).val = f (h b))
    (ha : ∀ b : Fin q, (aR b).val = f (a b)) :
    (mulAddLR q M xR yR cR hR aR).val = (Graded.Walsh.mulAddL hq x y c h a).map (Gate.map f) := by
  simp only [mulAddLR, val_bind, appendC_val, Graded.Walsh.mulAddL, List.map_append]
  rw [convLR_val f x y c xR yR cR hx hy hc, redLR_val f hq hM c h cR hR hc hh,
    addLR_val f a h aR hR ha hh]

/-! ### Horner evaluation -/

/-- **Horner evaluation unrolled**: the multiply-add steps `H j ⊕= A j + x · H (j+1)` for
`j = m − 1, …, 0`. -/
lemma evL_eq {q : ℕ} (hq : q ≠ 0) (x : Fin q → ι) : ∀ (m : ℕ) (A : Fin m → Fin q → ι)
    (H : Fin (m + 1) → Fin q → ι) (C : Fin m → Fin (q + q) → ι),
    Graded.Walsh.evL hq x m A H C = (List.finRange m).reverse.flatMap fun j =>
      Graded.Walsh.mulAddL hq x (H j.succ) (C j) (H j.castSucc) (A j)
  | 0, _, _, _ => by simp [Graded.Walsh.evL]
  | m + 1, A, H, C => by
    rw [Graded.Walsh.evL, evL_eq hq x m, List.finRange_succ, List.reverse_cons,
      List.flatMap_append, ← List.map_reverse, List.flatMap_map]
    simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, Function.comp_apply]
    congr 1

/-- One step of Horner evaluation: the multiply-add `H j ⊕= A j + x · H (j+1)`. -/
def evStepR (q M : ℕ) (xR : ℕ → Cnt ℕ) (AR HR CR : ℕ → ℕ → Cnt ℕ) (j : ℕ) :
    Cnt (List (Gate ℕ)) := do
  let j₁ ← addN j 1
  mulAddLR q M xR (HR j₁) (CR j) (HR j) (AR j)

/-- **Counted Horner evaluation** (`Walsh.evL`): input register `xR`, coefficient registers
`AR j`, value registers `HR j` and convolution registers `CR j`; the multiply-add steps for
`j = m − 1, …, 0`. -/
def evLR (q M : ℕ) (xR : ℕ → Cnt ℕ) (m : ℕ) (AR HR CR : ℕ → ℕ → Cnt ℕ) :
    Cnt (List (Gate ℕ)) := do
  let js ← Gen.rangeC m
  let rs ← reverseC js
  flatMapC (evStepR q M xR AR HR CR) rs

/-- **Horner evaluation relabelled by `f`**, for the field mask `M = Field.irrMask q`. -/
theorem evLR_val (f : ι → ℕ) {q : ℕ} (hq : q ≠ 0) {M : ℕ} (hM : M = Graded.Field.irrMask q)
    (x : Fin q → ι) (m : ℕ) (A : Fin m → Fin q → ι) (H : Fin (m + 1) → Fin q → ι)
    (C : Fin m → Fin (q + q) → ι) (xR : ℕ → Cnt ℕ) (AR HR CR : ℕ → ℕ → Cnt ℕ)
    (hx : ∀ i : Fin q, (xR i).val = f (x i))
    (hA : ∀ (j : Fin m) (b : Fin q), (AR j b).val = f (A j b))
    (hH : ∀ (j : Fin (m + 1)) (b : Fin q), (HR j b).val = f (H j b))
    (hC : ∀ (j : Fin m) (k : Fin (q + q)), (CR j k).val = f (C j k)) :
    (evLR q M xR m AR HR CR).val = (Graded.Walsh.evL hq x m A H C).map (Gate.map f) := by
  rw [evL_eq hq x m A H C, List.map_flatMap]
  simp only [evLR, evStepR, val_bind, reverseC_val, flatMapC_val, rangeC_val', addN_val]
  rw [← RkOrd.map_val_finRange, ← List.map_reverse, List.flatMap_map]
  refine List.flatMap_congr fun j _ => ?_
  refine mulAddLR_val f hq hM x (H j.succ) (C j) (H j.castSucc) (A j) _ _ _ _ _ hx
    (fun b => ?_) (fun k => hC j k) (fun b => ?_) (fun b => hA j b)
  · rw [← Fin.val_succ]
    exact hH j.succ b
  · rw [show (j : ℕ) = (j.castSucc : ℕ) from rfl]
    exact hH j.castSucc b

/-! ### Lengths -/

/-- A counted concatenating loop of pieces of length at most `L` has length at most `m L`. -/
lemma length_forFlatC_le {β : Type} (m : ℕ) (g : ℕ → Cnt (List β)) (L : ℕ)
    (h : ∀ i, i < m → (g i).val.length ≤ L) : (forFlatC m g).val.length ≤ m * L := by
  rw [forFlatC_val, List.length_flatMap]
  have := List.sum_le_card_nsmul ((List.finRange m).map fun i : Fin m => (g i).val.length) L
    (fun x hx => by
      obtain ⟨j, -, rfl⟩ := List.mem_map.1 hx
      exact h j j.isLt)
  simpa using this

lemma length_addLR (q : ℕ) (aR hR : ℕ → Cnt ℕ) : (addLR q aR hR).val.length = q :=
  length_forC_val _ _

lemma length_convLR_le (q : ℕ) (xR yR cR : ℕ → Cnt ℕ) :
    (convLR q xR yR cR).val.length ≤ q * q :=
  length_forFlatC_le q _ q fun _ _ => (length_forC_val q _).le

lemma length_redGR_le (cR hR : ℕ → Cnt ℕ) (k col b : ℕ) :
    (redGR cR hR k col b).val.length ≤ 1 := by
  simp only [redGR, val_bind]
  split <;> simp

lemma length_redKR_le (q M : ℕ) (cR hR : ℕ → Cnt ℕ) (k : ℕ) :
    (redKR q M cR hR k).val.length ≤ q := by
  simp only [redKR, val_bind]
  simpa using length_forFlatC_le q _ 1 fun b _ => length_redGR_le cR hR k _ b

lemma length_redLR_le (q M : ℕ) (cR hR : ℕ → Cnt ℕ) :
    (redLR q M cR hR).val.length ≤ (q + q) * q := by
  simp only [redLR, val_bind, addN_val]
  exact length_forFlatC_le _ _ q fun k _ => length_redKR_le q M cR hR k

/-- **Gate count of one counted multiply-add step**: at most `3q² + q`. -/
lemma length_mulAddLR_le (q M : ℕ) (xR yR cR hR aR : ℕ → Cnt ℕ) :
    (mulAddLR q M xR yR cR hR aR).val.length ≤ 3 * q * q + q := by
  simp only [mulAddLR, val_bind, appendC_val, List.length_append, length_addLR]
  have h1 := length_convLR_le q xR yR cR
  have h2 := length_redLR_le q M cR hR
  have e : 3 * q * q = q * q + (q + q) * q := by ring
  omega

/-- **Gate count of counted Horner evaluation**: at most `m (3q² + q)`. -/
lemma length_evLR_le (q M : ℕ) (xR : ℕ → Cnt ℕ) (m : ℕ) (AR HR CR : ℕ → ℕ → Cnt ℕ) :
    (evLR q M xR m AR HR CR).val.length ≤ m * (3 * q * q + q) := by
  simp only [evLR, val_bind, reverseC_val, rangeC_val']
  rw [length_flatMapC_val]
  have := List.sum_le_card_nsmul (((List.range m).reverse).map fun j =>
      (evStepR q M xR AR HR CR j).val.length) (3 * q * q + q) (fun x hx => by
    obtain ⟨j, -, rfl⟩ := List.mem_map.1 hx
    simp only [evStepR, val_bind]
    exact length_mulAddLR_le _ _ _ _ _ _ _)
  simpa using this

/-! ### Costs -/

/-- The cost of the counted addend, for families of cost at most `cw`. -/
theorem addLR_cost_le {Z : ℕ} (q : ℕ) (aR hR : ℕ → Cnt ℕ) (cw : ℕ) (hq : q < 2 ^ Z)
    (ha : ∀ b, b < q → (aR b).cost ≤ cw) (hh : ∀ b, b < q → (hR b).cost ≤ cw) :
    (addLR q aR hR).cost ≤ q * (cB Z + 2 * cw + 1) :=
  forC_cost_le q _ hq fun b hb => by
    simp only [addGR, cost_bind, cost_pure, add_zero]
    have := ha b hb
    have := hh b hb
    omega

/-- The cost of the counted convolution, for families of cost at most `cw`: at most
`q (q + 1)(2 cB Z + 3 cw + 2)`. -/
theorem convLR_cost_le {Z : ℕ} (q : ℕ) (xR yR cR : ℕ → Cnt ℕ) (cw : ℕ) (hq : q + q < 2 ^ Z)
    (hx : ∀ i, i < q → (xR i).cost ≤ cw) (hy : ∀ j, j < q → (yR j).cost ≤ cw)
    (hc : ∀ k, k < q + q → (cR k).cost ≤ cw) :
    (convLR q xR yR cR).cost ≤ q * (q + 1) * (2 * cB Z + 3 * cw + 2) := by
  have hq' : q < 2 ^ Z := by omega
  have hin : ∀ i, i < q → (forC q (convGR xR yR cR i)).cost ≤
      q * (cB Z + (3 * cw + cB Z) + 1) := fun i hi =>
    forC_cost_le q _ hq' fun j hj => by
      simp only [convGR, cost_bind, kIdxR_cost, kIdxR_val', cost_pure, add_zero]
      have h1 := hx i hi
      have h2 := hy j hj
      have h3 := hc (i + j) (by omega)
      have h4 : cN i j ≤ cB Z := cN_le_cB (by omega) (by omega)
      omega
  have hout := forFlatC_cost_le (Z := Z) (B := q * (cB Z + (3 * cw + cB Z) + 1) + (q + 1))
    q (fun i => forC q (convGR xR yR cR i)) hq' fun i hi => by
      have := hin i hi
      rw [length_forC_val]
      omega
  calc (convLR q xR yR cR).cost
      ≤ q * (cB Z + (q * (cB Z + (3 * cw + cB Z) + 1) + (q + 1))) := hout
    _ ≤ q * ((q + 1) * (2 * cB Z + 3 * cw + 2)) := by
        apply Nat.mul_le_mul_left
        have e1 : (q + 1) * (2 * cB Z + 3 * cw + 2) =
            q * (2 * cB Z + 3 * cw + 2) + (2 * cB Z + 3 * cw + 2) := by ring
        have e2 : q * (cB Z + (3 * cw + cB Z) + 1) + q = q * (2 * cB Z + 3 * cw + 2) := by ring
        omega
    _ = q * (q + 1) * (2 * cB Z + 3 * cw + 2) := by ring

lemma redGR_cost_le {Z : ℕ} (cR hR : ℕ → Cnt ℕ) (k col b cw : ℕ) (hcol : col < 2 ^ Z)
    (hb : b < 2 ^ Z) (hc : (cR k).cost ≤ cw) (hh : (hR b).cost ≤ cw) :
    (redGR cR hR k col b).cost ≤ cB Z + 2 * cw := by
  have h1 : cN col b ≤ cB Z := cN_le_cB hcol hb
  simp only [redGR, cost_bind, testBitC_cost, testBitC_val]
  split
  · simp only [cost_bind, cost_pure]
    omega
  · simp only [cost_pure]
    omega

lemma redKR_cost_le {Z : ℕ} (q M : ℕ) (cR hR : ℕ → Cnt ℕ) (k cw : ℕ) (hk : k < Z)
    (hqZ : q < 2 ^ Z) (hMZ : M < 2 ^ Z) (hc : (cR k).cost ≤ cw)
    (hh : ∀ b, b < q → (hR b).cost ≤ cw) :
    (redKR q M cR hR k).cost ≤ (7 * Z + 1) * cB (Z + 1) + q * (2 * cB Z + 2 * cw + 2) := by
  have h1 := redColR_cost_le hk hMZ
  have hcol := redColR_lt hk hMZ
  have h2 := forFlatC_cost_le (Z := Z) (B := cB Z + 2 * cw + 2) q
    (redGR cR hR k (redColR M k).val) hqZ fun b hb => by
      have := redGR_cost_le cR hR k _ b cw hcol (by omega) hc (hh b hb)
      have := length_redGR_le cR hR k (redColR M k).val b
      omega
  simp only [redKR, cost_bind]
  have e : q * (cB Z + (cB Z + 2 * cw + 2)) = q * (2 * cB Z + 2 * cw + 2) := by ring
  omega

/-- **The cost of the counted reduction**: with `q + q ≤ Z`, the field mask below `2^Z` and
families of cost at most `cw`, at most `(2q + 1)(Z + 1)(9 cB(Z + 1) + 2 cw + 4)`. -/
theorem redLR_cost_le {Z : ℕ} (q M : ℕ) (cR hR : ℕ → Cnt ℕ) (cw : ℕ) (hqZ : q + q ≤ Z)
    (hMZ : M < 2 ^ Z) (hc : ∀ k, k < q + q → (cR k).cost ≤ cw)
    (hh : ∀ b, b < q → (hR b).cost ≤ cw) :
    (redLR q M cR hR).cost ≤ (q + q + 1) * (Z + 1) * (9 * cB (Z + 1) + 2 * cw + 4) := by
  have hZ2 : q + q < 2 ^ Z := lt_of_le_of_lt hqZ Nat.lt_two_pow_self
  have hB : cB Z ≤ cB (Z + 1) := cB_mono (by omega)
  have hqZ' : q ≤ Z := by omega
  have hk : ∀ k, k < q + q → (redKR q M cR hR k).cost + ((redKR q M cR hR k).val.length + 1) ≤
      (7 * Z + 1) * cB (Z + 1) + q * (2 * cB Z + 2 * cw + 2) + (q + 1) := by
    intro k hk
    have h1 := redKR_cost_le q M cR hR k cw (by omega) (by omega) hMZ (hc k hk) hh
    have h2 := length_redKR_le q M cR hR k
    omega
  have hl := forFlatC_cost_le (Z := Z)
    (B := (7 * Z + 1) * cB (Z + 1) + q * (2 * cB Z + 2 * cw + 2) + (q + 1)) (q + q)
    (redKR q M cR hR) hZ2 hk
  have h0 : cN q q ≤ cB Z := cN_le_cB (by omega) (by omega)
  have h3 : q * cB Z ≤ Z * cB (Z + 1) := Nat.mul_le_mul hqZ' hB
  have h4 : q * cw ≤ Z * cw := Nat.mul_le_mul_right _ hqZ'
  have h5 : cB Z + ((7 * Z + 1) * cB (Z + 1) + q * (2 * cB Z + 2 * cw + 2) + (q + 1)) ≤
      (Z + 1) * (9 * cB (Z + 1) + 2 * cw + 4) := by
    linarith only [h3, h4, hB, hqZ', Nat.zero_le (cB (Z + 1)), Nat.zero_le cw, Nat.zero_le Z,
      Nat.zero_le (Z * cB (Z + 1)), Nat.zero_le (Z * cw)]
  have hl' : (forFlatC (q + q) (redKR q M cR hR)).cost ≤
      (q + q) * ((Z + 1) * (9 * cB (Z + 1) + 2 * cw + 4)) :=
    hl.trans (Nat.mul_le_mul_left _ h5)
  have hX0 : cB Z ≤ (Z + 1) * (9 * cB (Z + 1) + 2 * cw + 4) := by
    linarith only [hB, Nat.zero_le (cB (Z + 1)), Nat.zero_le cw, Nat.zero_le Z,
      Nat.zero_le (Z * cB (Z + 1)), Nat.zero_le (Z * cw)]
  simp only [redLR, cost_bind, addN_cost, addN_val]
  rw [show (q + q + 1) * (Z + 1) * (9 * cB (Z + 1) + 2 * cw + 4) =
    (q + q + 1) * ((Z + 1) * (9 * cB (Z + 1) + 2 * cw + 4)) by ring]
  generalize (Z + 1) * (9 * cB (Z + 1) + 2 * cw + 4) = X at *
  calc cN q q + (forFlatC (q + q) (redKR q M cR hR)).cost ≤ X + (q + q) * X := by omega
    _ = (q + q + 1) * X := by ring

/-- **The cost of one counted multiply-add step**: with `q + q ≤ Z`, the field mask below `2^Z`
and families of cost at most `cw`, at most `(2q + 1)(Z + 1)(12 cB(Z + 1) + 7 cw + 9)`. -/
theorem mulAddLR_cost_le {Z : ℕ} (q M : ℕ) (xR yR cR hR aR : ℕ → Cnt ℕ) (cw : ℕ)
    (hqZ : q + q ≤ Z) (hMZ : M < 2 ^ Z) (hx : ∀ i, i < q → (xR i).cost ≤ cw)
    (hy : ∀ j, j < q → (yR j).cost ≤ cw) (hc : ∀ k, k < q + q → (cR k).cost ≤ cw)
    (hh : ∀ b, b < q → (hR b).cost ≤ cw) (ha : ∀ b, b < q → (aR b).cost ≤ cw) :
    (mulAddLR q M xR yR cR hR aR).cost ≤
      (q + q + 1) * (Z + 1) * (12 * cB (Z + 1) + 7 * cw + 9) := by
  have hZ2 : q + q < 2 ^ Z := lt_of_le_of_lt hqZ Nat.lt_two_pow_self
  have hB : cB Z ≤ cB (Z + 1) := cB_mono (by omega)
  have hqZ' : q ≤ Z := by omega
  have h1 := convLR_cost_le q xR yR cR cw hZ2 hx hy hc
  have h2 := redLR_cost_le q M cR hR cw hqZ hMZ hc hh
  have h3 := addLR_cost_le q aR hR cw (by omega : q < 2 ^ Z) ha hh
  have l1 := length_convLR_le q xR yR cR
  have l2 := length_redLR_le q M cR hR
  have h1' : q * (q + 1) * (2 * cB Z + 3 * cw + 2) ≤
      (q + q + 1) * (Z + 1) * (2 * cB (Z + 1) + 3 * cw + 2) :=
    Nat.mul_le_mul (Nat.mul_le_mul (by omega) (by omega)) (by omega)
  have hPq : q + q + 1 ≤ (q + q + 1) * (Z + 1) := Nat.le_mul_of_pos_right _ (by omega)
  have h3' : q * (cB Z + 2 * cw + 1) ≤ (q + q + 1) * (Z + 1) * (cB (Z + 1) + 2 * cw + 1) :=
    Nat.mul_le_mul (by omega) (by omega)
  have hqq : q * q ≤ q * Z := Nat.mul_le_mul_left _ hqZ'
  have eP : (q + q + 1) * (Z + 1) = 2 * (q * Z) + 2 * q + Z + 1 := by ring
  have hl1 : q * q + 1 ≤ (q + q + 1) * (Z + 1) := by omega
  have hl2 : (q + q) * q + 1 ≤ (q + q + 1) * (Z + 1) := by
    have e2 : (q + q) * q = 2 * (q * q) := by ring
    omega
  simp only [mulAddLR, cost_bind, appendC_cost, appendC_val]
  generalize (q + q + 1) * (Z + 1) = P at *
  generalize cB (Z + 1) = B1 at *
  calc (convLR q xR yR cR).cost + ((redLR q M cR hR).cost + ((addLR q aR hR).cost +
        (((redLR q M cR hR).val.length + 1) + ((convLR q xR yR cR).val.length + 1))))
      ≤ P * (2 * B1 + 3 * cw + 2) + (P * (9 * B1 + 2 * cw + 4) + (P * (B1 + 2 * cw + 1) +
          (P + P))) := by omega
    _ = P * (12 * B1 + 7 * cw + 9) := by ring

/-- **The cost of counted Horner evaluation**: with `q + q ≤ Z`, `m + 1 < 2^Z`, the field mask
below `2^Z` and families of cost at most `cw`, at most
`m (2q + 1)(Z + 1)(15 cB(Z + 1) + 7 cw + 12)`. -/
theorem evLR_cost_le {Z : ℕ} (q M : ℕ) (xR : ℕ → Cnt ℕ) (m : ℕ) (AR HR CR : ℕ → ℕ → Cnt ℕ)
    (cw : ℕ) (hqZ : q + q ≤ Z) (hMZ : M < 2 ^ Z) (hmZ : m + 1 < 2 ^ Z)
    (hx : ∀ i, i < q → (xR i).cost ≤ cw)
    (hA : ∀ j, j < m → ∀ b, b < q → (AR j b).cost ≤ cw)
    (hH : ∀ j, j < m + 1 → ∀ b, b < q → (HR j b).cost ≤ cw)
    (hC : ∀ j, j < m → ∀ k, k < q + q → (CR j k).cost ≤ cw) :
    (evLR q M xR m AR HR CR).cost ≤
      m * ((q + q + 1) * (Z + 1) * (15 * cB (Z + 1) + 7 * cw + 12)) := by
  have hB : cB Z ≤ cB (Z + 1) := cB_mono (by omega)
  have hqZ' : q ≤ Z := by omega
  have hstep : ∀ j ∈ (reverseC (Gen.rangeC m).val).val,
      (evStepR q M xR AR HR CR j).cost + ((evStepR q M xR AR HR CR j).val.length + 1) ≤
        cB Z + (q + q + 1) * (Z + 1) * (12 * cB (Z + 1) + 7 * cw + 9) +
          (3 * q * q + q + 1) := by
    intro j hj
    rw [reverseC_val, List.mem_reverse, rangeC_val', List.mem_range] at hj
    have h1 : cN j 1 ≤ cB Z := cN_le_cB (by omega) (by omega)
    have h2 := mulAddLR_cost_le q M xR (HR (j + 1)) (CR j) (HR j) (AR j) cw hqZ hMZ hx
      (hH (j + 1) (by omega)) (hC j hj) (hH j (by omega)) (hA j hj)
    have h3 := length_mulAddLR_le q M xR (HR (j + 1)) (CR j) (HR j) (AR j)
    simp only [evStepR, cost_bind, addN_cost, addN_val, val_bind]
    omega
  have hl := flatMapC_cost_le (evStepR q M xR AR HR CR) _ hstep
  have hlen : (reverseC (Gen.rangeC m).val).val.length = m := by
    rw [reverseC_val, List.length_reverse, rangeC_val', List.length_range]
  rw [hlen] at hl
  have hr := rangeC_cost_le' (Z := Z) (n := m) (by omega)
  have hrl : (Gen.rangeC m).val.length = m := by rw [rangeC_val', List.length_range]
  have hP1 : 1 ≤ (q + q + 1) * (Z + 1) := Nat.mul_pos (by omega) (by omega)
  have hPq : 3 * q * q + q + 2 ≤ 3 * ((q + q + 1) * (Z + 1)) := by
    have hqq : q * q ≤ q * Z := Nat.mul_le_mul_left _ hqZ'
    have eP : (q + q + 1) * (Z + 1) = 2 * (q * Z) + 2 * q + Z + 1 := by ring
    have e3 : 3 * q * q = 3 * (q * q) := by ring
    omega
  have hPB : 2 * cB Z ≤ (q + q + 1) * (Z + 1) * (3 * cB (Z + 1)) := by
    have := Nat.mul_le_mul_right (3 * cB (Z + 1)) hP1
    omega
  simp only [evLR, cost_bind, reverseC_cost, hrl]
  generalize (q + q + 1) * (Z + 1) = P at *
  generalize cB (Z + 1) = B1 at *
  have hfin : cB Z + P * (12 * B1 + 7 * cw + 9) + (3 * q * q + q + 1) + cB Z + 1 ≤
      P * (15 * B1 + 7 * cw + 12) := by
    have e : P * (15 * B1 + 7 * cw + 12) = P * (12 * B1 + 7 * cw + 9) + P * (3 * B1) + 3 * P := by
      ring
    omega
  calc (Gen.rangeC m).cost + (m + (flatMapC (evStepR q M xR AR HR CR)
        (reverseC (Gen.rangeC m).val).val).cost)
      ≤ m * cB Z + (m + m * (cB Z + P * (12 * B1 + 7 * cw + 9) + (3 * q * q + q + 1))) := by
        omega
    _ = m * (cB Z + P * (12 * B1 + 7 * cw + 9) + (3 * q * q + q + 1) + cB Z + 1) := by ring
    _ ≤ m * (P * (15 * B1 + 7 * cw + 12)) := Nat.mul_le_mul_left _ hfin

end Walsh

end Gen

end Graded
