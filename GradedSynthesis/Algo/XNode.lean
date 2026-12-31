import GradedSynthesis.Algo.XWord
import GradedSynthesis.Algo.XTest
import GradedSynthesis.Algo.Cert

/-!
# The local test of the basis search, executed (Section 8)

At an internal node of height `h + 1` the compiler of Theorem 2.2 draws a seed pair and accepts
it when every cell target `T_c = α⁻¹ (V A W†)_c` passes the operator envelope `‖T_c‖ ≤ a_h` and
the Frobenius envelope `τ(T_c) ≤ τ_h` (`NodeOK`, Eqs. (100)–(101)). This file executes the test with
exact counted arithmetic from an explicit target: a Gaussian dyadic matrix `X` at the exponent
`e` with `(toC e X)(ρ ·, ρ ·) = A`, `ρ = rkIx (shp l) (h + 1)` the ranking of the node index.

* `hintRC`, `normTestRC`: the integer test matrix of `Algo/XTest.lean` read in the order of the
  real coordinates used by `hintF` (`realIdx`, the explicit ranking of `ι ⊕ ι`): **`hintRC_val`**:
  its value is exactly `hintF ((toC e X)(ρ ·, ρ ·)) e num den`; **`normTestRC_val`**: the executed
  test decides `‖(toC e X)(ρ ·, ρ ·)‖ ≤ θ` for `θ² = num/den`; `normTestRC_cost_le`: its cost is
  the counted test matrix plus the charge `Psd.psdCost` of `hintF`.
* `nodeProdC`: the two words of the seed pair (`Algo/XWord.lean`), the products `V X W†` and the
  alignment by `2^{kAl}`, `kAl = 2 (EW − 4tq) + aI`; **`toC_nodeProdC`**: at the exponent
  `e + 2 EW` it is `α⁻¹ V A W†` with the node bases of `nodeT` (`1/α = 2^{aI}`).
* `cellD`: the block of a cell, through the counted block indices `x ↦ x + D i`;
  **`toC_cellD`**: `(toC (e + 2 EW) (cellD P c))(ρ_h ·, ρ_h ·) = tgt α (nodeT sd) A c`;
  `childrenC`: **the explicit child targets** of all cells, on which the search recurses
  (`toC_childrenC`), at the exponent `e + 2 EW = Et l E h` for `e = Et l E (h + 1)`.
* `nodeTestC`: the counted conjunction over the cells of the executed operator-norm test and the
  Frobenius test (`Algo/XTest.lean`) with the thresholds `a_h² = aNum/aDen`, `τ_h² = tNum/tDen`
  (`Algo/Cert.lean`); **`nodeTestC_val`**: its value is `bdec (NodeOK hl (walshFam l) A sd)`.
* **`nodeTestC_cost_le`**: its cost is at most the explicit bound `nodeArithX` (words, products,
  alignment, cell indices, test matrices and Frobenius sums; every operation on numbers below
  explicit powers of two) plus the charges `Psd.psdCost` of `hintF` of the cell targets at the
  exponent `e + 2 EW`; at `e = Et l E (h + 1)` this is the sum charged in `tcC`
  (`nodeTestC_cost_le_tcC_psd`). The comparison of `nodeArithX` with the charge `nodeArith`, and
  hence the bound by `tcC` itself, is `Algo/XNodeCost.lean`.
-/

open Matrix
open scoped Matrix.Norms.L2Operator BigOperators

set_option synthInstance.maxSize 2048

namespace Graded

namespace Algo

namespace X

open Exec

/-! ### The operator-norm test in the order of `hintF` -/

section Real

variable {ι : Type} [Fintype ι] [DecidableEq ι] [Rk ι] {n : ℕ}

/-- The index order of `hintF` (`realIdx`, the explicit ranking of `ι ⊕ ι`), then `ρ` on both
summands. -/
def hEqvR (ρ : ι ≃ Fin n) : Fin (Fintype.card (ι ⊕ ι)) ≃ Fin n ⊕ Fin n :=
  (realIdx ι).symm.trans (Equiv.sumCongr ρ ρ)

/-- **The counted integer test matrix in the order of `hintF`**: `hintC`, read along `hEqvR ρ`
(a relabelling of the indices, no arithmetic). -/
def hintRC (ρ : ι ≃ Fin n) (X : DM n n) (e num den : ℕ) :
    Cnt (Matrix (Fin (Fintype.card (ι ⊕ ι))) (Fin (Fintype.card (ι ⊕ ι))) ℤ) := do
  let K ← hintC X e num den
  pure (K.submatrix (hEqvR ρ) (hEqvR ρ))

/-- **The counted test matrix is `hintF`** of `Y = (toC e X)(ρ ·, ρ ·)`. -/
theorem hintRC_val (ρ : ι ≃ Fin n) (X : DM n n) (e num den : ℕ) :
    (hintRC ρ X e num den).val = hintF ((toC e X).submatrix ρ ρ) e num den := by
  ext k l
  have hk : ∀ x, hEqvR ρ x = Equiv.sumCongr ρ ρ ((realIdx ι).symm x) := fun _ => rfl
  simp only [hintRC, val_bind, val_pure, hintC_val, hintF, Matrix.submatrix_apply,
    Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Matrix.mul_apply,
    Matrix.transpose_apply, hk, (Equiv.sumCongr ρ ρ).injective.eq_iff]
  congr 2
  rw [← (Equiv.sumCongr ρ ρ).sum_comp]
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [gR_submatrix, gR_submatrix]
  rfl

omit [DecidableEq ι] in
lemma hintRC_cost (ρ : ι ≃ Fin n) (X : DM n n) (e num den : ℕ) :
    (hintRC ρ X e num den).cost = (hintC X e num den).cost := by
  simp [hintRC]

/-- **The executed operator-norm test** in the order of `hintF`: the counted test matrix, then the
executed elimination `psdQC`. -/
def normTestRC (ρ : ι ≃ Fin n) (X : DM n n) (e num den : ℕ) : Cnt Bool := do
  let K ← hintRC ρ X e num den
  psdQC _ (Psd.ofInt K)

/-- **The executed operator-norm test decides `‖Y‖ ≤ θ`**, equality included, for
`Y = (toC e X)(ρ ·, ρ ·)` and `θ ≥ 0` with `θ² = num/den`. -/
theorem normTestRC_val (ρ : ι ≃ Fin n) (X : DM n n) (e : ℕ) {θ : ℝ} (hθ : 0 ≤ θ)
    {num den : ℕ} (hden : 0 < den) (hq : θ ^ 2 = num / den) :
    (normTestRC ρ X e num den).val = decide (‖(toC e X).submatrix ρ ρ‖ ≤ θ) := by
  obtain ⟨w, hw⟩ := exists_bnd X
  have h := normTest_iff ((toC e X).submatrix ρ ρ) ((mgd_toC e hw).submatrix ρ ρ) hθ hden hq
  simp only [normTestRC, val_bind, psdQC_val, hintRC_val]
  rw [Bool.eq_iff_iff, h, decide_eq_true_iff]

/-- **The executed cost of the operator-norm test**: the counted test matrix, then at most the
charge `Psd.psdCost` of `hintF`. -/
theorem normTestRC_cost_le (ρ : ι ≃ Fin n) (X : DM n n) (e num den : ℕ) :
    (normTestRC ρ X e num den).cost ≤ (hintC X e num den).cost +
      Psd.psdCost _ (Psd.ofInt (hintF ((toC e X).submatrix ρ ρ) e num den)) := by
  simp only [normTestRC, cost_bind, hintRC_cost]
  rw [hintRC_val]
  exact Nat.add_le_add_left (psdQC_cost_le _ _) _

end Real

/-! ### The product at a node -/

section Node

open Round Prog Sec5 Depth

variable {l : ℕ} (hl : 4095 ≤ l)

/-- The alignment of the product `V A W†` (exponent `e + 2 · 4tq`) to the exponent `e + 2 EW` of
the cell targets, with the factor `1/α = 2^{aI}`. -/
def kAl (l h : ℕ) : ℕ := 2 * (EW l - eWd l h) + aI l h

/-- **The counted product `α⁻¹ V A W†`** at the node of height `h + 1`: the words of the seed pair
in the order of the ranks, two counted products and the alignment by `2^{kAl}`. -/
def nodeProdC (l h : ℕ) {r : ℕ} (sd : Bits (Fin r) × Bits (Fin r))
    (X : DM ((shp l).dim (h + 1)) ((shp l).dim (h + 1))) :
    Cnt (DM ((shp l).dim (h + 1)) ((shp l).dim (h + 1))) := do
  let V ← nodeWordC l h sd.1
  let W ← nodeWordC l h sd.2
  let P₁ ← mulD V X
  let Wh ← ctD W
  let P ← mulD P₁ Wh
  shlD (kAl l h) P

include hl in
lemma eWd_le_EW {h : ℕ} (hh : h < kk l + 1) : eWd l h ≤ EW l := by
  have hq := (bal_conds hl hh).2.2
  unfold eWd EW tW
  calc 4 * (2 * (l + 1)) * (uB l h + bB l h) ≤ 4 * (2 * (l + 1)) * (l + 1) :=
        Nat.mul_le_mul_left _ (by omega)
    _ = 8 * (l + 1) ^ 2 := by ring

/-- **The counted product is `α⁻¹ V A W†`** with the node bases of `nodeT`, at the exponent
`e + 2 EW` of the cell targets. -/
theorem toC_nodeProdC {h : ℕ} (hh : h < kk l + 1) (sd : SeedPair (walshFam l) h)
    {e : ℕ} {X : DM ((shp l).dim (h + 1)) ((shp l).dim (h + 1))} {A : Mat (shp l) (h + 1)}
    (hX : (toC e X).submatrix (rkIx (shp l) (h + 1)) (rkIx (shp l) (h + 1)) = A) :
    (toC (e + 2 * EW l) (nodeProdC l h sd X).val).submatrix (rkIx (shp l) (h + 1))
        (rkIx (shp l) (h + 1)) =
      ((alS l h : ℂ))⁻¹ • ((nodeT hl sd).V * A * (nodeT hl sd).Wᴴ) := by
  set ρ := rkIx (shp l) (h + 1)
  set V := (nodeWordC l h sd.1).val
  set W := (nodeWordC l h sd.2).val
  have hle := eWd_le_EW hl hh
  have hV : (toC (eWd l h) V).submatrix ρ ρ = (nodeT hl sd).V := toC_nodeWordC hl hh sd.1
  have hW : (toC (eWd l h) W).submatrix ρ ρ = (nodeT hl sd).W := toC_nodeWordC hl hh sd.2
  have hP : toC (eWd l h + e + eWd l h) (mulD (mulD V X).val (ctD W).val).val =
      toC (eWd l h) V * toC e X * (toC (eWd l h) W)ᴴ := by
    rw [toC_mulD, toC_mulD, toC_ctD]
  have hE : e + 2 * EW l = (eWd l h + e + eWd l h) + 2 * (EW l - eWd l h) := by omega
  have h2 : toC (e + 2 * EW l) (mulD (mulD V X).val (ctD W).val).val =
      ((2 : ℂ) ^ (2 * (EW l - eWd l h)))⁻¹ •
        (toC (eWd l h) V * toC e X * (toC (eWd l h) W)ᴴ) := by
    rw [hE, toC_exp, hP]
  have h1 := toC_shlD' (e + 2 * EW l) (kAl l h) (mulD (mulD V X).val (ctD W).val).val
  rw [h2, smul_smul] at h1
  have e1 : ((2 : ℂ) ^ kAl l h * ((2 : ℂ) ^ (2 * (EW l - eWd l h)))⁻¹) = (2 : ℂ) ^ aI l h := by
    rw [kAl, pow_add, mul_comm, ← mul_assoc, inv_mul_cancel₀ (pow_ne_zero _ two_ne_zero),
      one_mul]
  simp only [nodeProdC, val_bind]
  rw [h1, e1, alS_inv hl h]
  show (2 : ℂ) ^ aI l h • ((toC (eWd l h) V * toC e X * (toC (eWd l h) W)ᴴ).submatrix ρ ρ) = _
  rw [← Matrix.submatrix_mul_equiv _ _ _ ρ, ← Matrix.submatrix_mul_equiv _ _ _ ρ,
    ← Matrix.conjTranspose_submatrix, hV, hW, hX]

/-! ### Cells -/

/-- **The counted row indices of block `i`**: `x ↦ x + D i`, a product, a sum and the reading as
an index per row. -/
def blkTabC (D R : ℕ) (i : Fin R) : Cnt (Fin D → Fin (R * D)) :=
  tabC D fun x => do
    let o ← Gen.mulC D i
    let v ← addN x o
    finC (R * D) (Nat.mul_pos (Fin.pos i) (Fin.pos x)) v

lemma blkTabC_val (D R : ℕ) (i : Fin R) (x : Fin D) :
    (((blkTabC D R i).val x : Fin (R * D)) : ℕ) = x + D * i := by
  simp only [blkTabC, tabC_val, val_bind, Gen.mulC_val, addN_val, finC_val]
  apply Nat.mod_eq_of_lt
  have h1 := x.isLt
  have h2 := i.isLt
  calc (x : ℕ) + D * i < D + D * i := by omega
    _ = D * (i + 1) := by ring
    _ ≤ D * R := Nat.mul_le_mul_left _ h2
    _ = R * D := by ring

/-- **The counted block of a cell** `c = (i, j)`: the counted row indices of the blocks `i` and
`j`, then the submatrix. -/
def cellD {D R : ℕ} (P : DM (R * D) (R * D)) (c : Fin R × Fin R) : Cnt (DM D D) := do
  let ri ← blkTabC D R c.1
  let rj ← blkTabC D R c.2
  subMD ri rj P

lemma cellD_val {D R : ℕ} (P : DM (R * D) (R * D)) (c : Fin R × Fin R) (x y : Fin D) :
    (cellD P c).val x y = P ((blkTabC D R c.1).val x) ((blkTabC D R c.2).val y) := by
  simp only [cellD, val_bind, subMD_val]

/-- **The explicit child targets**: the counted block of cell `c` of the counted product is the
cell target `tgt α (nodeT sd) A c`, at the exponent `e + 2 EW`, in the order of the ranks of the
child index. -/
theorem toC_cellD {h : ℕ} (hh : h < kk l + 1) (sd : SeedPair (walshFam l) h)
    {e : ℕ} {X : DM ((shp l).dim (h + 1)) ((shp l).dim (h + 1))} {A : Mat (shp l) (h + 1)}
    (hX : (toC e X).submatrix (rkIx (shp l) (h + 1)) (rkIx (shp l) (h + 1)) = A)
    (c : Cell (shp l) h) :
    (toC (e + 2 * EW l) (cellD (nodeProdC l h sd X).val c).val).submatrix (rkIx (shp l) h)
        (rkIx (shp l) h) =
      Round.tgt (alS l) (nodeT hl sd) A c := by
  have hP := toC_nodeProdC hl hh sd hX
  ext x y
  have hxy := congrFun (congrFun hP (c.1, x)) (c.2, y)
  simp only [Matrix.submatrix_apply, Matrix.smul_apply] at hxy
  unfold Round.tgt
  rw [Matrix.smul_apply, blkOf_apply, ← hxy]
  simp only [Matrix.submatrix_apply, toC_apply]
  rw [cellD_val]
  have e1 : ∀ (i : Fin ((shp l).R h)) (z : Ix (shp l) h),
      (blkTabC ((shp l).dim h) ((shp l).R h) i).val (rkIx (shp l) h z) =
        rkIx (shp l) (h + 1) (i, z) := by
    intro i z
    apply Fin.ext
    rw [blkTabC_val, rkIx_succ]
  rw [e1, e1]

/-- **The counted child targets** of a node: the counted product, then the counted block of every
cell, in the order of the block indices. -/
def childrenC (l h : ℕ) {r : ℕ} (sd : Bits (Fin r) × Bits (Fin r))
    (X : DM ((shp l).dim (h + 1)) ((shp l).dim (h + 1))) :
    Cnt (Cell (shp l) h → DM ((shp l).dim h) ((shp l).dim h)) := do
  let P ← nodeProdC l h sd X
  let T ← tabC ((shp l).R h) fun i => tabC ((shp l).R h) fun j => cellD P (i, j)
  pure fun c => T c.1 c.2

lemma childrenC_val (l h : ℕ) {r : ℕ} (sd : Bits (Fin r) × Bits (Fin r))
    (X : DM ((shp l).dim (h + 1)) ((shp l).dim (h + 1))) (c : Cell (shp l) h) :
    (childrenC l h sd X).val c = (cellD (nodeProdC l h sd X).val c).val := by
  simp [childrenC]

/-- **The explicit child targets on which the search recurses**: at the exponent `e + 2 EW`
(`Et l E h` for a target at `Et l E (h + 1)`, `Et_succ`), in the order of the ranks of the child
index, the counted child target of cell `c` is `tgt α (nodeT sd) A c`. -/
theorem toC_childrenC {h : ℕ} (hh : h < kk l + 1) (sd : SeedPair (walshFam l) h)
    {e : ℕ} {X : DM ((shp l).dim (h + 1)) ((shp l).dim (h + 1))} {A : Mat (shp l) (h + 1)}
    (hX : (toC e X).submatrix (rkIx (shp l) (h + 1)) (rkIx (shp l) (h + 1)) = A)
    (c : Cell (shp l) h) :
    (toC (e + 2 * EW l) ((childrenC l h sd X).val c)).submatrix (rkIx (shp l) h)
        (rkIx (shp l) h) =
      Round.tgt (alS l) (nodeT hl sd) A c := by
  rw [childrenC_val]; exact toC_cellD hl hh sd hX c

/-! ### The node test -/

/-- **The executed tests of one cell target** at the exponent `E`: the operator-norm test with
`a_h² = aNum/aDen`, then (if it passes) the Frobenius test with `τ_h² = tNum/tDen`. -/
def cellTestC (l h E : ℕ) (T : DM ((shp l).dim h) ((shp l).dim h)) : Cnt Bool := do
  let a ← normTestRC (rkIx (shp l) h) T E (aNum l h) (aDen l h)
  if a then frobTestC T E ((shp l).dim h) (tNum l h) (tDen l h) else pure false

lemma aS_nonneg (l h : ℕ) : 0 ≤ aS l h := by
  unfold aS; exact (Depth.aa_pos _ _).le

/-- **The executed tests of a cell decide the envelopes (100)–(101)** of the represented cell
target. -/
theorem cellTestC_val (l h E : ℕ) (T : DM ((shp l).dim h) ((shp l).dim h)) :
    (cellTestC l h E T).val = decide (‖(toC E T).submatrix (rkIx (shp l) h) (rkIx (shp l) h)‖ ≤
      aS l h ∧ tau ((shp l).dim h) ((toC E T).submatrix (rkIx (shp l) h) (rkIx (shp l) h)) ≤
        tauS l h) := by
  have hden : 0 < aDen l h := by unfold aDen; positivity
  have htden : 0 < tDen l h := by unfold tDen; positivity
  have h1 := normTestRC_val (rkIx (shp l) h) T E (aS_nonneg l h) hden (aS_sq l h)
  have h2 := frobTestC_val (rkIx (shp l) h) T E (Sec5.dim_pos (shp l) h) (tauS_nonneg l h) htden
    (tauS_sq l h)
  simp only [cellTestC, val_bind]
  rw [h1]
  by_cases ha : ‖(toC E T).submatrix (rkIx (shp l) h) (rkIx (shp l) h)‖ ≤ aS l h
  · rw [decide_eq_true ha, if_pos rfl, h2]
    simp [ha]
  · rw [decide_eq_false ha]
    simp [ha]

/-- **The executed node test**: the counted product `α⁻¹ V A W†`, then for every cell (in the
order of the block indices, stopping at the first failure) its counted block and the executed
tests at the exponent `e + 2 EW`. -/
def nodeTestC (l h e : ℕ) {r : ℕ} (sd : Bits (Fin r) × Bits (Fin r))
    (X : DM ((shp l).dim (h + 1)) ((shp l).dim (h + 1))) : Cnt Bool := do
  let P ← nodeProdC l h sd X
  allC ((shp l).R h) fun i => allC ((shp l).R h) fun j => do
    let T ← cellD P (i, j)
    cellTestC l h (e + 2 * EW l) T

/-- **The executed node test decides the compiler's local test `NodeOK`** at every node of the
layout, for every explicit target `X` at an exponent `e` representing `A`. -/
theorem nodeTestC_val {h : ℕ} (hh : h < kk l + 1) (sd : SeedPair (walshFam l) h)
    {e : ℕ} {X : DM ((shp l).dim (h + 1)) ((shp l).dim (h + 1))} {A : Mat (shp l) (h + 1)}
    (hX : (toC e X).submatrix (rkIx (shp l) (h + 1)) (rkIx (shp l) (h + 1)) = A) :
    (nodeTestC l h e sd X).val = bdec (NodeOK hl (walshFam l) A sd) := by
  rw [Bool.eq_iff_iff, bdec_eq_true]
  simp only [nodeTestC, val_bind, allC_val, decide_eq_true_eq, cellTestC_val]
  unfold NodeOK
  constructor
  · intro H c
    have := H c.1 c.2
    rwa [toC_cellD hl hh sd hX] at this
  · intro H i j
    rw [toC_cellD hl hh sd hX (i, j)]
    exact H (i, j)

/-! ### Costs -/

include hl in
/-- The dimension at the node of height `h + 1` is `2^{u + β}`. -/
lemma dim_node {h : ℕ} (hh : h < kk l + 1) : (shp l).dim (h + 1) = 2 ^ (uB l h + bB l h) := by
  rw [dim_shp hl (h + 1) (by omega)]
  congr 1
  have e : kk l + 1 - h = kk l - h + 1 := by omega
  show zexp l (kk l + 1 - (h + 1)) = uu l (kk l - h) + zexp l (kk l + 1 - h)
  rw [e, ← zexp_succ hl (by omega : kk l - h ≤ kk l)]
  congr 1
  omega

include hl in
lemma one_le_q {h : ℕ} (hh : h < kk l + 1) : 1 ≤ uB l h + bB l h := by
  have := (bal_conds hl hh).2.1
  omega

/-- The width of the numerators of the words: `1 + (q + 2) 8t` bits, `q = u + β`. -/
def wWd (l h : ℕ) : ℕ := 1 + (uB l h + bB l h + 2) * (8 * tW l)

lemma bnd_nodeWordC (l h : ℕ) {r : ℕ} (s : Bits (Fin r)) : Bnd (wWd l h) (nodeWordC l h s).val := by
  simp only [nodeWordC, val_bind]
  refine bnd_subMD _ _ ?_
  simp only [wordC, val_bind]
  exact bnd_wordLoopC s (bnd_walshD _) (8 * tW l)

/-- The width of `V X`. -/
def wPr₁ (l h w : ℕ) : ℕ := wWd l h + w + 1 + Nat.clog 2 ((shp l).dim (h + 1))

/-- The width of `V X W†`. -/
def wPr (l h w : ℕ) : ℕ := wPr₁ l h w + wWd l h + 1 + Nat.clog 2 ((shp l).dim (h + 1))

/-- The width of the cell targets. -/
def wCl (l h w : ℕ) : ℕ := wPr l h w + kAl l h

lemma bnd_nodeProdC (l h : ℕ) {r : ℕ} (sd : Bits (Fin r) × Bits (Fin r)) {w : ℕ}
    {X : DM ((shp l).dim (h + 1)) ((shp l).dim (h + 1))} (hX : Bnd w X) :
    Bnd (wCl l h w) (nodeProdC l h sd X).val := by
  simp only [nodeProdC, val_bind]
  exact bnd_shlD _ (bnd_mulD (bnd_mulD (bnd_nodeWordC l h sd.1) hX)
    (bnd_ctD (bnd_nodeWordC l h sd.2)))

/-- The bound of `nodeWordC_cost_le`. -/
def nodeWordB (l h : ℕ) : ℕ :=
  2 ^ (uB l h + bB l h) * (2 ^ (uB l h + bB l h) *
      ((2 * (uB l h + bB l h) + 1) * cB (wZ (uB l h + bB l h) (tW l)) + 1) + 1) +
    (8 * tW l + 1) * layerB (uB l h + bB l h) (tW l) +
    2 ^ (uB l h + bB l h) * ((4 * (h + 1) + 1) * cB (uB l h + bB l h + 1) + 1) +
    2 ^ (uB l h + bB l h) * (2 ^ (uB l h + bB l h) + 1)

/-- **The bound on the arithmetic of the product at a node**: two words, two products, a
conjugate transpose and the alignment (`n = dim (h + 1)`). -/
def nodeProdB (l h w : ℕ) : ℕ :=
  2 * nodeWordB l h +
    (shp l).dim (h + 1) * ((shp l).dim (h + 1) *
      (8 * (shp l).dim (h + 1) * cB (wPr₁ l h w) + 1) + 1) +
    (shp l).dim (h + 1) * ((shp l).dim (h + 1) * (cB (wWd l h) + 1) + 1) +
    (shp l).dim (h + 1) * ((shp l).dim (h + 1) *
      (8 * (shp l).dim (h + 1) * cB (wPr l h w) + 1) + 1) +
    (shp l).dim (h + 1) * ((shp l).dim (h + 1) * (2 * cB (wCl l h w + 1) + 1) + 1)

include hl in
/-- **The cost of the counted product at a node.** -/
theorem nodeProdC_cost_le {h : ℕ} (hh : h < kk l + 1) {r : ℕ} (sd : Bits (Fin r) × Bits (Fin r))
    {w : ℕ} {X : DM ((shp l).dim (h + 1)) ((shp l).dim (h + 1))} (hX : Bnd w X) :
    (nodeProdC l h sd X).cost ≤ nodeProdB l h w := by
  have hq := one_le_q hl hh
  have hd := dim_node hl hh
  have hV := bnd_nodeWordC l h sd.1
  have hW := bnd_nodeWordC l h sd.2
  have c1 := nodeWordC_cost_le hq hd sd.1
  have c2 := nodeWordC_cost_le hq hd sd.2
  have c3 := mulD_cost_le hV hX
  have c4 := ctD_cost_le hW
  have c5 := mulD_cost_le (bnd_mulD hV hX) (bnd_ctD hW)
  have c6 := shlD_cost_le (kAl l h) (bnd_mulD (bnd_mulD hV hX) (bnd_ctD hW))
  simp only [nodeProdC, cost_bind]
  unfold nodeProdB nodeWordB wCl wPr wPr₁
  omega

/-- **The bound on the arithmetic of one cell** with targets at the exponent `E` and width `w`:
the counted block indices, the block, the counted test matrix `hintC` and the Frobenius test. -/
def cellArithB (l h E w : ℕ) : ℕ :=
  2 * ((shp l).dim h * (3 * cB (Nat.clog 2 ((shp l).dim (h + 1)) + 1) + 1)) +
    (shp l).dim h * ((shp l).dim h + 1) +
    (16 * ((shp l).dim h + 1) ^ 3 + 2 * E) * cB (zH ((shp l).dim h) E w (aNum l h) (aDen l h)) +
    (4 * ((shp l).dim h + 1) ^ 2 + 2 * E + 1) *
      cB (zF ((shp l).dim h) E w ((shp l).dim h) (tNum l h) (tDen l h))

lemma blkTabC_cost_le (D R : ℕ) (i : Fin R) {Z : ℕ} (hZ : R * D < 2 ^ Z) :
    (blkTabC D R i).cost ≤ D * (3 * cB Z + 1) := by
  refine tabC_cost_le _ fun x => ?_
  have hx := x.isLt
  have hi := i.isLt
  have hDi : D * i + D ≤ R * D := by
    have := Nat.mul_le_mul_left D (show (i : ℕ) + 1 ≤ R by omega)
    linarith
  have h1 : Exec.cN D i ≤ cB Z := cN_le_cB (by nlinarith) (by nlinarith)
  have h2 : Exec.cN x (D * i) ≤ cB Z := cN_le_cB (by omega) (by omega)
  have h3 : Exec.cN (x + D * i) (R * D) ≤ cB Z := cN_le_cB (by omega) hZ
  simp only [cost_bind, Gen.mulC_cost, addN_cost, finC_cost, Gen.mulC_val, addN_val]
  omega

lemma cellD_cost_le {D R : ℕ} (P : DM (R * D) (R * D)) (c : Fin R × Fin R) {Z : ℕ}
    (hZ : R * D < 2 ^ Z) :
    (cellD P c).cost ≤ 2 * (D * (3 * cB Z + 1)) + D * (D + 1) := by
  have h1 := blkTabC_cost_le D R c.1 hZ
  have h2 := blkTabC_cost_le D R c.2 hZ
  have h3 := subMD_cost_le (blkTabC D R c.1).val (blkTabC D R c.2).val P
  simp only [cellD, cost_bind]
  omega

lemma cellTestC_cost_le (l h E : ℕ) {w : ℕ} {T : DM ((shp l).dim h) ((shp l).dim h)}
    (hT : Bnd w T) :
    (cellTestC l h E T).cost ≤
      (16 * ((shp l).dim h + 1) ^ 3 + 2 * E) * cB (zH ((shp l).dim h) E w (aNum l h) (aDen l h)) +
      Psd.psdCost _ (Psd.ofInt (hintF ((toC E T).submatrix (rkIx (shp l) h) (rkIx (shp l) h)) E
        (aNum l h) (aDen l h))) +
      (4 * ((shp l).dim h + 1) ^ 2 + 2 * E + 1) *
        cB (zF ((shp l).dim h) E w ((shp l).dim h) (tNum l h) (tDen l h)) := by
  have h1 := normTestRC_cost_le (rkIx (shp l) h) T E (aNum l h) (aDen l h)
  have h2 := hintC_cost_le hT E (aNum l h) (aDen l h)
  have h3 := frobTestC_cost_le hT E ((shp l).dim h) (tNum l h) (tDen l h)
  simp only [cellTestC, cost_bind]
  split_ifs
  · omega
  · simp only [cost_pure]; omega

/-- **The explicit bound on the arithmetic of the executed node test**: the product at the node
and, for each of the `R_h²` cells, the cell arithmetic at the exponent `e + 2 EW`. -/
def nodeArithX (l h e w : ℕ) : ℕ :=
  nodeProdB l h w + (shp l).R h * (shp l).R h * cellArithB l h (e + 2 * EW l) (wCl l h w)

/-- **The cost of the executed node test**: at most the explicit arithmetic `nodeArithX` plus the
charges `Psd.psdCost` of the exact operator-norm tests of all cell targets at the exponent
`e + 2 EW`, for an explicit target `X` of width `w` at the exponent `e` representing `A`. -/
theorem nodeTestC_cost_le {h : ℕ} (hh : h < kk l + 1) (sd : SeedPair (walshFam l) h)
    {e w : ℕ} {X : DM ((shp l).dim (h + 1)) ((shp l).dim (h + 1))} {A : Mat (shp l) (h + 1)}
    (hX : (toC e X).submatrix (rkIx (shp l) (h + 1)) (rkIx (shp l) (h + 1)) = A)
    (hw : Bnd w X) :
    (nodeTestC l h e sd X).cost ≤ nodeArithX l h e w +
      ∑ c : Cell (shp l) h, Psd.psdCost _ (Psd.ofInt (hintF (Round.tgt (alS l) (nodeT hl sd) A c)
        (e + 2 * EW l) (aNum l h) (aDen l h))) := by
  simp only [nodeTestC, cost_bind]
  unfold nodeArithX
  set P := (nodeProdC l h sd X).val
  have hP := bnd_nodeProdC l h sd hw
  have hn : (shp l).R h * (shp l).dim h < 2 ^ (Nat.clog 2 ((shp l).dim (h + 1)) + 1) := by
    show (shp l).dim (h + 1) < _
    exact lt_of_le_of_lt (Nat.le_pow_clog (by norm_num) _)
      (Nat.pow_lt_pow_right (by norm_num) (by omega))
  have hcell : ∀ i j : Fin ((shp l).R h), (do
      let T ← cellD P (i, j)
      cellTestC l h (e + 2 * EW l) T).cost ≤ cellArithB l h (e + 2 * EW l) (wCl l h w) +
        Psd.psdCost _ (Psd.ofInt (hintF (Round.tgt (alS l) (nodeT hl sd) A (i, j))
          (e + 2 * EW l) (aNum l h) (aDen l h))) := by
    intro i j
    have h1 := cellD_cost_le P (i, j) hn
    have hT : Bnd (wCl l h w) (cellD P (i, j)).val := by
      simp only [cellD, val_bind]
      exact bnd_subMD _ _ hP
    have h2 := cellTestC_cost_le l h (e + 2 * EW l) hT
    rw [toC_cellD hl hh sd hX (i, j)] at h2
    simp only [cost_bind]
    unfold cellArithB
    omega
  have hall : (allC ((shp l).R h) fun i => allC ((shp l).R h) fun j => do
      let T ← cellD P (i, j)
      cellTestC l h (e + 2 * EW l) T).cost ≤
      ∑ i : Fin ((shp l).R h), ∑ j : Fin ((shp l).R h),
        (cellArithB l h (e + 2 * EW l) (wCl l h w) +
          Psd.psdCost _ (Psd.ofInt (hintF (Round.tgt (alS l) (nodeT hl sd) A (i, j))
            (e + 2 * EW l) (aNum l h) (aDen l h)))) :=
    (allC_cost_le _ _).trans (Finset.sum_le_sum fun i _ =>
      (allC_cost_le _ _).trans (Finset.sum_le_sum fun j _ => hcell i j))
  have hprod := nodeProdC_cost_le hl hh sd hw
  have hsum : ∑ i : Fin ((shp l).R h), ∑ j : Fin ((shp l).R h),
      (cellArithB l h (e + 2 * EW l) (wCl l h w) +
        Psd.psdCost _ (Psd.ofInt (hintF (Round.tgt (alS l) (nodeT hl sd) A (i, j))
          (e + 2 * EW l) (aNum l h) (aDen l h)))) =
      (shp l).R h * (shp l).R h * cellArithB l h (e + 2 * EW l) (wCl l h w) +
      ∑ c : Cell (shp l) h, Psd.psdCost _ (Psd.ofInt (hintF (Round.tgt (alS l) (nodeT hl sd) A c)
        (e + 2 * EW l) (aNum l h) (aDen l h))) := by
    rw [Fintype.sum_prod_type]
    simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      smul_eq_mul]
    ring
  omega

/-- **At the exponents of the compiler**: for a target at the exponent `Et l E (h + 1)`, the
charges of the exact tests in the cost of the executed node test are exactly the sum charged in
`tcC` (`Algo/Compile.lean`). -/
theorem nodeTestC_cost_le_tcC_psd {E h : ℕ} (hh : h < kk l + 1) (sd : SeedPair (walshFam l) h)
    {w : ℕ} {X : DM ((shp l).dim (h + 1)) ((shp l).dim (h + 1))} {A : Mat (shp l) (h + 1)}
    (hX : (toC (Et l E (h + 1)) X).submatrix (rkIx (shp l) (h + 1)) (rkIx (shp l) (h + 1)) = A)
    (hw : Bnd w X) :
    (nodeTestC l h (Et l E (h + 1)) sd X).cost ≤ nodeArithX l h (Et l E (h + 1)) w +
      (tcC hl E h A sd - nodeArith l E h) := by
  have h1 := nodeTestC_cost_le hl hh sd hX hw
  rw [Et_succ hh] at h1
  unfold tcC
  omega

end Node

end X

end Algo

end Graded
