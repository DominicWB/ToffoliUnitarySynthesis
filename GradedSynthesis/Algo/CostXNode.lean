import GradedSynthesis.Algo.CompileX

/-!
# The executed node test of the compiler within its charge (Section 8, Theorem 2.2)

The executed compiler of Theorem 2.2 charges a draw at a node of height `h + 1` the count of the
executed node test `testX` (`Algo/CompileX.lean`) at the canonical numerators of the target
(`tcO`, `Algo/SimX.lean`): the exact local test `nodeTestC` (deciding `NodeOK`), the child targets
`childrenC`, the two basis words `nodeWordC` aligned to the exponent `EW` by `shlD`, and at
height `1` the leaf tables `leafTabC` of the `R²` children. The compiler `compile` of
`Algo/Compile.lean` charges `tcC`, bounded by `Tn l E h` (`Algo.tc_le`).

* `wCl_le`: the cell targets of the executed product have width at most three units
  `S = Et + wT + EW` of the charge `nodeArith`.
* `node_extra_le`: the child targets, the two words and their alignment cost at most
  `5 nodeArith l E h` (the products of the node test are charged once in `nodeArith`, and the
  executed node test computes them a second time for the children).
* `leafTabs_le`: at height `1` the `R²` leaf tables cost at most `nodeArith l E 0`
  (`(2(e − g) + 4) cB(4S + 2) ≤ 64 cQ(S)` per coordinate, `2 b²` coordinates per child, and
  `134 (R b)² ≤ 4 (R b)³`).
* **`tcO_le`**: for every admissible target (`Adm E (h + 1) A`, the invariant of the basis
  search) and every seed pair, the charge of the executed compiler is at most `7 Tn l E h`.
-/

open Matrix
open scoped Matrix.Norms.L2Operator

set_option synthInstance.maxSize 2048

namespace Graded

namespace Algo

namespace X

open Exec Round Sec5 Depth Prog

/-! ### Canonical numerators -/

/-- **The canonical numerators represent the target and have its width.** -/
lemma repI_ofI {l e w h : ℕ} {A : Mat (shp l) h} (hA : MGD e w A) :
    RepI e h (ofI e h A) A ∧ Bnd w (ofI e h A) := by
  have hA' : MGD e w (A.submatrix (rkIx (shp l) h).symm (rkIx (shp l) h).symm) :=
    hA.submatrix _ _
  refine ⟨?_, bnd_ofM hA'⟩
  unfold RepI ofI
  rw [toC_ofM hA', Matrix.submatrix_submatrix]
  simp

/-- The arithmetic of the cell blocks: `R (R (x + 1) + 1) ≤ 2 R² y` for `x ≤ y`, `2 ≤ y`. -/
lemma tab_sq_le {R x y : ℕ} (hxy : x ≤ y) (hy : 2 ≤ y) :
    R * (R * (x + 1) + 1) ≤ 2 * (R * R * y) := by
  have e : R * (R * (x + 1) + 1) = R * R * x + R * R + R := by ring
  have h1 : R * R * x ≤ R * R * y := Nat.mul_le_mul_left _ hxy
  have h2 : R ≤ R * R := Nat.le_mul_self R
  have h3 : R * R * 2 ≤ R * R * y := Nat.mul_le_mul_left _ hy
  omega

section Layout

variable {l : ℕ} (hl : 4095 ≤ l)
include hl

lemma one_thousand_le_dim0 : 1000 ≤ (shp l).dim 0 := by
  have hb : (l + 1) ^ 5 ≤ (shp l).dim 0 := by
    show (l + 1) ^ 5 ≤ 2 ^ Nat.clog 2 ((l + 1) ^ 5)
    exact Nat.le_pow_clog (by norm_num) _
  have := Nat.le_self_pow (by norm_num : 5 ≠ 0) (l + 1)
  omega

/-- The words have width at most `4 EW + 1`. -/
lemma wWd_le {h : ℕ} (hh : h < kk l + 1) : wWd l h ≤ 4 * EW l + 1 := by
  have hq := (bal_conds hl hh).2.2
  have hEW : EW l = 8 * (l + 1) ^ 2 := rfl
  have htW : tW l = 2 * (l + 1) := rfl
  unfold wWd
  rw [hEW, htW]
  have : (uB l h + bB l h + 2) * (8 * (2 * (l + 1))) ≤ (l + 2) * (16 * (l + 1)) := by
    rw [show 8 * (2 * (l + 1)) = 16 * (l + 1) by ring]
    exact Nat.mul_le_mul_right _ (by omega)
  nlinarith

/-- **The width of the cell targets** at the exponents of the compiler is at most three units
`S = Et + wT + EW` of the charge `nodeArith`. -/
lemma wCl_le {E h : ℕ} (hh : h < kk l + 1) :
    wCl l h (Et l E (h + 1) + 1) ≤ 3 * (Et l E h + wT l E h + EW l) := by
  have hEt : Et l E h = Et l E (h + 1) + 2 * EW l := (Et_succ hh).symm
  have hwWd := wWd_le hl hh
  have hkAl : kAl l h ≤ 2 * EW l + aI l h := by unfold kAl; omega
  have e1 : wCl l h (Et l E (h + 1) + 1) = 2 * wWd l h + Et l E (h + 1) + 3 +
      2 * Nat.clog 2 ((shp l).dim (h + 1)) + kAl l h := by
    unfold wCl wPr wPr₁; ring
  have hS : Et l E h + wT l E h + EW l =
      2 * Et l E (h + 1) + 5 * EW l + aI l h + 2 * Nat.clog 2 ((shp l).dim (h + 1)) + 7 := by
    unfold wT tgtW; rw [hEt]; ring
  rw [e1, hS]
  omega

/-- The word at a node costs at most `nodeWordB`. -/
lemma nodeWordC_cost_le' {h : ℕ} (hh : h < kk l + 1) {r : ℕ} (s : Bits (Fin r)) :
    (nodeWordC l h s).cost ≤ nodeWordB l h := by
  unfold nodeWordB
  exact nodeWordC_cost_le (one_le_q hl hh) (dim_node hl hh) s

omit hl in
/-- The cell rows of the executed product: `cellD` costs at most the first two terms of
`cellArithB`. -/
lemma cellD_le_cellArithB {h : ℕ} (e w : ℕ) :
    2 * ((shp l).dim h * (3 * cB (Nat.clog 2 ((shp l).dim (h + 1)) + 1) + 1)) +
      (shp l).dim h * ((shp l).dim h + 1) ≤ cellArithB l h e w := by
  unfold cellArithB
  omega

omit hl in
/-- The alignment of a word costs at most `nodeProdB`. -/
lemma shl_word_le {h : ℕ} (w : ℕ) {r : ℕ} (s : Bits (Fin r)) :
    (shlD (EW l - eWd l h) (nodeWordC l h s).val).cost ≤ nodeProdB l h w := by
  have h1 := shlD_cost_le (EW l - eWd l h) (bnd_nodeWordC l h s)
  have h2 : wWd l h + (EW l - eWd l h) + 1 ≤ wCl l h w + 1 := by
    unfold wCl wPr kAl; omega
  have h3 : (shp l).dim (h + 1) * ((shp l).dim (h + 1) *
      (2 * cB (wWd l h + (EW l - eWd l h) + 1) + 1) + 1) ≤
      (shp l).dim (h + 1) * ((shp l).dim (h + 1) * (2 * cB (wCl l h w + 1) + 1) + 1) := by
    have := cB_mono h2
    gcongr
  unfold nodeProdB
  omega

/-- **The child targets, the two words and their alignment** cost at most `5 nodeArith`. -/
lemma node_extra_le {E h : ℕ} (hh : h < kk l + 1) (sd : SeedPair (walshFam l) h)
    {X : DM ((shp l).dim (h + 1)) ((shp l).dim (h + 1))} (hw : Bnd (Et l E (h + 1) + 1) X) :
    (childrenC l h sd X).cost + (nodeWordC l h sd.1).cost + (nodeWordC l h sd.2).cost +
      (shlD (EW l - eWd l h) (nodeWordC l h sd.1).val).cost +
      (shlD (EW l - eWd l h) (nodeWordC l h sd.2).val).cost ≤ 5 * nodeArith l E h := by
  have hAX := nodeArithX_le hl (E := E) hh
  have hnAX : nodeArithX l h (Et l E (h + 1)) (Et l E (h + 1) + 1) =
      nodeProdB l h (Et l E (h + 1) + 1) + (shp l).R h * (shp l).R h *
        cellArithB l h (Et l E (h + 1) + 2 * EW l) (wCl l h (Et l E (h + 1) + 1)) := rfl
  -- the child targets
  have hP := nodeProdC_cost_le hl hh sd hw
  have hn : (shp l).R h * (shp l).dim h < 2 ^ (Nat.clog 2 ((shp l).dim (h + 1)) + 1) := by
    show (shp l).dim (h + 1) < _
    exact lt_of_le_of_lt (Nat.le_pow_clog (by norm_num) _)
      (Nat.pow_lt_pow_right (by norm_num) (by omega))
  have htab : (tabC ((shp l).R h) fun i => tabC ((shp l).R h) fun j =>
      cellD (nodeProdC l h sd X).val (i, j)).cost ≤ (shp l).R h * ((shp l).R h *
        (2 * ((shp l).dim h * (3 * cB (Nat.clog 2 ((shp l).dim (h + 1)) + 1) + 1)) +
          (shp l).dim h * ((shp l).dim h + 1) + 1) + 1) :=
    tabC_cost_le _ fun i => tabC_cost_le _ fun j => cellD_cost_le _ (i, j) hn
  have hD1 : 1 ≤ (shp l).dim h := dim_pos _ h
  have hDD : 2 ≤ (shp l).dim h * ((shp l).dim h + 1) := by nlinarith
  have hcc := cellD_le_cellArithB (l := l) (h := h) (Et l E (h + 1) + 2 * EW l)
    (wCl l h (Et l E (h + 1) + 1))
  have htab' := htab.trans (tab_sq_le (R := (shp l).R h) hcc (by omega))
  have hch : (childrenC l h sd X).cost = (nodeProdC l h sd X).cost +
      (tabC ((shp l).R h) fun i => tabC ((shp l).R h) fun j =>
        cellD (nodeProdC l h sd X).val (i, j)).cost := by
    simp only [childrenC, cost_bind, cost_pure, add_zero]
  -- the words
  have hV := nodeWordC_cost_le' hl hh sd.1
  have hW := nodeWordC_cost_le' hl hh sd.2
  have hWB : 2 * nodeWordB l h ≤ nodeProdB l h (Et l E (h + 1) + 1) := by
    unfold nodeProdB; omega
  -- the alignment of the words
  have hs1 := shl_word_le (l := l) (h := h) (Et l E (h + 1) + 1) sd.1
  have hs2 := shl_word_le (l := l) (h := h) (Et l E (h + 1) + 1) sd.2
  rw [hch]
  omega

/-- **The leaf tables of the children at height `1`** cost at most `nodeArith l E 0`. -/
lemma leafTabs_le {E : ℕ} (sd : SeedPair (walshFam l) 0)
    {X : DM ((shp l).dim 1) ((shp l).dim 1)} (hw : Bnd (Et l E 1 + 1) X) :
    (tabC ((shp l).R 0) fun i => tabC ((shp l).R 0) fun j =>
      leafTabC (shp l) (Et l E 0) (gridExp l) ((childrenC l 0 sd X).val (i, j))).cost ≤
      nodeArith l E 0 := by
  obtain ⟨S, hS⟩ : ∃ S, S = Et l E 0 + wT l E 0 + EW l := ⟨_, rfl⟩
  have hwS : wCl l 0 (Et l E 1 + 1) ≤ 3 * S := by
    rw [hS]; exact wCl_le hl (E := E) (h := 0) (by omega)
  have hgxe : gridExp l ≤ Et l E 0 := by
    have h1 := gridExp_le hl
    have h2 : 2 * EW l ≤ Et l E 0 := by
      unfold Et
      have : 1 ≤ kk l + 1 - 0 := by omega
      nlinarith
    have h3 : 2 * l + 16 ≤ 2 * EW l := by
      have : EW l = 8 * (l + 1) ^ 2 := rfl
      nlinarith
    omega
  have heS : Et l E 0 ≤ S := by omega
  -- the children have width `wCl`
  have hch : ∀ c, Bnd (wCl l 0 (Et l E 1 + 1)) ((childrenC l 0 sd X).val c) := by
    intro c
    rw [childrenC_val]
    simp only [cellD, val_bind]
    exact bnd_subMD _ _ (bnd_nodeProdC l 0 sd hw)
  have hcell : ∀ i j : Fin ((shp l).R 0),
      (leafTabC (shp l) (Et l E 0) (gridExp l) ((childrenC l 0 sd X).val (i, j))).cost ≤
        leafTabB (Rk.card (LQ (shp l))) (Et l E 0) (gridExp l) (wCl l 0 (Et l E 1 + 1)) :=
    fun i j => leafTabC_cost_le (hch (i, j))
  have htab := tabC_cost_le _ fun i => tabC_cost_le _ fun j => hcell i j
  generalize hLB : leafTabB (Rk.card (LQ (shp l))) (Et l E 0) (gridExp l)
    (wCl l 0 (Et l E 1 + 1)) = LB at htab
  -- the bound of one leaf table
  have hcQ1 : 16 ≤ Psd.cQ S := by
    unfold Psd.cQ
    have : 1 ≤ (S + 1) ^ 3 := Nat.one_le_pow _ _ (by omega)
    omega
  have hcBS : cB S ≤ Psd.cQ S := by
    unfold cB Psd.cQ
    have k1 : (2 * S + 1) ^ 2 ≤ (2 * (S + 1)) ^ 2 := Nat.pow_le_pow_left (by omega) 2
    have k2 : (S + 1) ^ 2 ≤ (S + 1) ^ 3 := Nat.pow_le_pow_right (by omega) (by norm_num)
    have k3 : (2 * (S + 1)) ^ 2 = 4 * (S + 1) ^ 2 := by ring
    omega
  have hSlt : S < 2 ^ S := Nat.lt_two_pow_self
  have hN1 : Exec.cN (Et l E 0) (gridExp l) ≤ Psd.cQ S :=
    (cN_le_cB (by omega) (by omega)).trans hcBS
  have hN2 : Exec.cN (gridExp l) (Et l E 0) ≤ Psd.cQ S :=
    (cN_le_cB (by omega) (by omega)).trans hcBS
  have hZ : wCl l 0 (Et l E 1 + 1) + (gridExp l - Et l E 0) + (Et l E 0 - gridExp l) + 2 ≤
      4 * S + 2 := by omega
  have hcoord : (2 * (Et l E 0 - gridExp l) + 4) * cB (wCl l 0 (Et l E 1 + 1) +
      (gridExp l - Et l E 0) + (Et l E 0 - gridExp l) + 2) ≤ 64 * Psd.cQ S := by
    have k1 : cB (wCl l 0 (Et l E 1 + 1) + (gridExp l - Et l E 0) + (Et l E 0 - gridExp l) + 2)
        ≤ 4 * (8 * (S + 1)) ^ 2 := by
      refine (cB_mono hZ).trans ?_
      unfold cB
      have : 2 * (4 * S + 2) + 1 ≤ 8 * (S + 1) := by omega
      have := Nat.pow_le_pow_left this 2
      omega
    calc _ ≤ (4 * (S + 1)) * (4 * (8 * (S + 1)) ^ 2) := Nat.mul_le_mul (by omega) k1
      _ = 64 * Psd.cQ S := by unfold Psd.cQ; ring
  have hn : Rk.card (LQ (shp l)) = 2 * ((shp l).dim 0 * (shp l).dim 0) := by
    rw [Rk.card_eq_fintypeCard]
    simp only [Sec5.LQ, Fintype.card_prod, Fintype.card_bool]
    rw [Sec5.card_Ix]
    ring
  obtain ⟨D, hD⟩ : ∃ D, D = (shp l).dim 0 := ⟨_, rfl⟩
  have hDD : 1 ≤ D * D := Nat.one_le_iff_ne_zero.2 (Nat.mul_ne_zero
    (by rw [hD]; exact (dim_pos _ 0).ne') (by rw [hD]; exact (dim_pos _ 0).ne'))
  have hB : LB + 2 ≤ 134 * (D * D) * Psd.cQ S := by
    rw [← hLB]
    unfold leafTabB
    rw [hn, ← hD]
    have k2 : 2 * (D * D) * ((2 * (Et l E 0 - gridExp l) + 4) * cB (wCl l 0 (Et l E 1 + 1) +
        (gridExp l - Et l E 0) + (Et l E 0 - gridExp l) + 2) + 1) ≤
        2 * (D * D) * (64 * Psd.cQ S + 1) := Nat.mul_le_mul_left _ (by omega)
    have k1 : 2 * (D * D) * (64 * Psd.cQ S + 1) = 128 * (D * D * Psd.cQ S) + 2 * (D * D) := by
      ring
    have k3 : D * D ≤ D * D * Psd.cQ S := Nat.le_mul_of_pos_right _ (by omega)
    have k4 : Psd.cQ S ≤ D * D * Psd.cQ S := Nat.le_mul_of_pos_left _ (by omega)
    have k5 : 134 * (D * D) * Psd.cQ S = 134 * (D * D * Psd.cQ S) := by ring
    omega
  -- the tabulation
  generalize (tabC ((shp l).R 0) fun i => tabC ((shp l).R 0) fun j =>
    leafTabC (shp l) (Et l E 0) (gridExp l) ((childrenC l 0 sd X).val (i, j))).cost = Tc at htab ⊢
  obtain ⟨R, hR⟩ : ∃ R, R = (shp l).R 0 := ⟨_, rfl⟩
  rw [← hR] at htab
  have hT : R * (R * (LB + 1) + 1) ≤ 134 * ((R * D) * (R * D)) * Psd.cQ S := by
    have e1 : R * (R * (LB + 1) + 1) = R * R * (LB + 1) + R := by ring
    have e2 : R * R * (LB + 2) = R * R * (LB + 1) + R * R := by ring
    have h2 : R ≤ R * R := Nat.le_mul_self R
    have h3 : R * R * (LB + 2) ≤ R * R * (134 * (D * D) * Psd.cQ S) := Nat.mul_le_mul_left _ hB
    have e3 : R * R * (134 * (D * D) * Psd.cQ S) = 134 * ((R * D) * (R * D)) * Psd.cQ S := by
      ring
    omega
  have hdim1 : (shp l).dim (0 + 1) = R * D := by rw [hR, hD]; rfl
  have hRD : 1000 ≤ R * D := by
    have := one_thousand_le_dim0 hl
    have hR1 : 1 ≤ R := by rw [hR]; exact (shp l).hR 0
    rw [← hD] at this
    calc 1000 ≤ D := this
      _ = 1 * D := (one_mul D).symm
      _ ≤ R * D := Nat.mul_le_mul_right _ hR1
  have hfin : 134 * ((R * D) * (R * D)) * Psd.cQ S ≤ nodeArith l E 0 := by
    have e1 : nodeArith l E 0 = (2 * wordOps l + 4 * ((shp l).dim (0 + 1)) ^ 3) *
        Psd.cQ (Et l E 0 + wT l E 0 + EW l) := rfl
    rw [e1, hdim1, ← hS]
    have k1 : 134 * ((R * D) * (R * D)) ≤ 4 * (R * D) ^ 3 := by
      have h1 : 134 * ((R * D) * (R * D)) ≤ (4 * (R * D)) * ((R * D) * (R * D)) :=
        Nat.mul_le_mul_right _ (by omega)
      have h2 : (4 * (R * D)) * ((R * D) * (R * D)) = 4 * (R * D) ^ 3 := by ring
      omega
    have k2 : 4 * (R * D) ^ 3 ≤ 2 * wordOps l + 4 * (R * D) ^ 3 := by omega
    exact Nat.mul_le_mul_right _ (k1.trans k2)
  exact (htab.trans hT).trans hfin

/-- **The executed node test costs at most `7 Tn`** at every admissible target represented by
numerators of width `Et + 1` at the exponent `Et l E (h + 1)`. -/
theorem testX_cost_le (E : ℕ) : ∀ (h : ℕ) (X : TX l (h + 1)) (A : Mat (shp l) (h + 1))
    (sd : SeedPair (walshFam l) h), Adm E (h + 1) A → RepI (Et l E (h + 1)) (h + 1) X A →
    Bnd (Et l E (h + 1) + 1) X → (testX E h X sd).cost ≤ 7 * Tn l E h
  | 0, X, A, sd, hA, hX, hw => by
    have hh : 0 < kk l + 1 := by omega
    have h1 : (nodeTestC l 0 (Et l E 1) sd X).cost ≤ Tn l E 0 :=
      (nodeTestC_cost_le_tcC_adm hl hh sd hX hA).trans (tc_le hl E 0 A sd hA)
    have h2 := node_extra_le hl (E := E) hh sd hw
    have h3 := leafTabs_le hl (E := E) sd hw
    have h4 : nodeArith l E 0 ≤ Tn l E 0 := by unfold Tn; omega
    simp only [testX, cost_bind, cost_pure]
    omega
  | h + 1, X, A, sd, hA, hX, hw => by
    have hh : h + 1 < kk l + 1 := by have := hA.1; omega
    have h1 : (nodeTestC l (h + 1) (Et l E (h + 2)) sd X).cost ≤ Tn l E (h + 1) :=
      (nodeTestC_cost_le_tcC_adm hl hh sd hX hA).trans (tc_le hl E (h + 1) A sd hA)
    have h2 := node_extra_le hl (E := E) hh sd hw
    have h4 : nodeArith l E (h + 1) ≤ Tn l E (h + 1) := by unfold Tn; omega
    simp only [testX, cost_bind, cost_pure]
    omega

/-- **The charge of a draw in the executed compiler is at most `7 Tn l E h`** (Theorem 2.2):
for every admissible target `A` (`Adm E (h + 1) A`, the invariant of the basis
search) and every seed pair, the count of the executed node test at the canonical numerators of
`A` is at most seven times the bound `Tn` of the charge `tcC` of `compile`. -/
theorem tcO_le (E h : ℕ) (A : Mat (shp l) (h + 1)) (sd : SeedPair (walshFam l) h)
    (hA : Adm E (h + 1) A) : tcO (searchOps hl E) h A sd ≤ 7 * Tn l E h := by
  obtain ⟨hX, hw⟩ := repI_ofI (l := l) hA.2.2.2
  exact testX_cost_le hl E h (ofI (Et l E (h + 1)) (h + 1) A) A sd hA hX hw

end Layout

end X

end Algo

end Graded
