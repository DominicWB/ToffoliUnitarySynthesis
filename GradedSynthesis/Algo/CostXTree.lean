import GradedSynthesis.Algo.CompileX
import GradedSynthesis.Algo.CostXNode

/-!
# The executed leaf strings and actual blocks within the charge `attArith` (Section 8)

The executed attempt of the compiler of Theorem 2.2 (`postX`, `Algo/StageX.lean`) first computes,
below the canonical explicit tree of a tree of seeds (`canonTree`), the leaf strings and the
rounded leaf matrices (`postTree`), then the actual block of Eq. (104) (`blockX`, the counted
recursion `blkC` of `Algo/XBlock.lean`). The compiler `compile` charges this arithmetic
`attArith` (`Algo/Compile.lean`): `(12 · 2^l + 16)` products of order `2 · 2^l` per internal
node on numbers of `U = eB + wB + 2 EW` bits, and one operation on numbers of
`wT + g + 1` bits per leaf coordinate.

* `forget_canonTree`, `treeRep_canonTree`: the canonical explicit tree of a tree of seeds `S`
  below a target `A` has the seeds `S` and represents the targets of `A` (`TreeRep`), when the
  internal targets pass the operator envelopes (`Fixed`) and `A` is Gaussian dyadic of width
  `wT` at the exponent `Et`.
* `postTree_zero_cost_le`, **`postTree_cost_le`**: under the leaf Frobenius envelope
  `τ_b ≤ 2λ` (which bounds the unary parts of the leaf codes, `Round.tot_le_384`) the leaf
  strings and rounded matrices cost at most `300 |LQ| cQ(wT + g + 1)` per leaf, plus
  `2 · 4^l` per internal node for the loops.
* `trBnd_postTree`: the leaf blocks have width `wB 0` and the aligned words width
  `wVX h = wWd + (EW − eWd) ≤ 5 EW + 1`.
* `wBX_le`: **the executed widths of the actual blocks are at most six times the widths `wB` of
  Eq. (246)** (by induction on the height: the colour sum `𝒢` multiplies the width by
  `3 · 2^{cb}` in both recursions).
* **`cTree_le`**, `blockX_cost_le`: the counted recursion costs at most
  `nodes · (216 nodeAtt + 2 · 4^l)`, `nodeAtt = (12 · 2^l + 16) (2 · 2^l)³ cQ(U)` the charge of one
  internal node in `attArith` (`attArith_eq`).
-/

open Matrix
open scoped Matrix.Norms.L2Operator

set_option synthInstance.maxSize 2048

namespace Graded

namespace Algo

namespace X

open Exec Round Sec5 Depth Prog

/-! ### Units of cost -/

lemma cB_le_cQ (S : ℕ) : cB S ≤ Psd.cQ S := by
  unfold cB Psd.cQ
  have k1 : (2 * S + 1) ^ 2 ≤ (2 * (S + 1)) ^ 2 := Nat.pow_le_pow_left (by omega) 2
  have k2 : (S + 1) ^ 2 ≤ (S + 1) ^ 3 := Nat.pow_le_pow_right (by omega) (by norm_num)
  have k3 : (2 * (S + 1)) ^ 2 = 4 * (S + 1) ^ 2 := by ring
  omega

lemma cN_le_cQ {a b S : ℕ} (ha : a ≤ S) (hb : b ≤ S) : Exec.cN a b ≤ Psd.cQ S := by
  have hS : S < 2 ^ S := Nat.lt_two_pow_self
  exact (cN_le_cB (by omega) (by omega)).trans (cB_le_cQ S)

lemma cB_two_le_cQ {Z S : ℕ} (h : Z ≤ 2 * S) : cB Z ≤ 4 * Psd.cQ S := by
  refine (cB_mono h).trans ?_
  unfold cB Psd.cQ
  have k1 : (2 * (2 * S) + 1) ^ 2 ≤ (4 * (S + 1)) ^ 2 := Nat.pow_le_pow_left (by omega) 2
  have k2 : (S + 1) ^ 2 ≤ (S + 1) ^ 3 := Nat.pow_le_pow_right (by omega) (by norm_num)
  have k3 : (4 * (S + 1)) ^ 2 = 16 * (S + 1) ^ 2 := by ring
  omega

lemma sixteen_le_cQ (S : ℕ) : 16 ≤ Psd.cQ S := by
  unfold Psd.cQ
  have : 1 ≤ (S + 1) ^ 3 := Nat.one_le_pow _ _ (by omega)
  omega

/-- `cQ(c s) ≤ c³ cQ(s)` for `c ≥ 1`. -/
lemma cQ_mul_le {c s : ℕ} (hc : 1 ≤ c) : Psd.cQ (c * s) ≤ c ^ 3 * Psd.cQ s := by
  unfold Psd.cQ
  have h1 : c * s + 1 ≤ c * (s + 1) := by nlinarith
  have h2 := Nat.pow_le_pow_left h1 3
  have e : c ^ 3 * (16 * (s + 1) ^ 3) = 16 * (c * (s + 1)) ^ 3 := by ring
  omega

/-- One level of a counted loop over the `R²` cells: `R (R (a + b + 1) + 1) ≤ R² a + R² b + C`
for `R² + R ≤ C`. -/
lemma node_step_le {R a b C : ℕ} (hRR : R * R + R ≤ C) :
    R * (R * (a + b + 1) + 1) ≤ R * R * a + R * R * b + C := by
  have e : R * (R * (a + b + 1) + 1) = R * R * a + R * R * b + (R * R + R) := by ring
  omega

/-! ### Sizes of the layout -/

lemma card_LQ_eq (l : ℕ) :
    Fintype.card (Sec5.LQ (shp l)) = 2 * (2 ^ bexp l * 2 ^ bexp l) := by
  simp only [Sec5.LQ, Fintype.card_prod, Fintype.card_bool]
  rw [Sec5.card_Ix]
  have hb : (shp l).dim 0 = 2 ^ bexp l := rfl
  rw [hb]
  ring

/-- The width of the words aligned to the exponent `EW`. -/
def wVX (l h : ℕ) : ℕ := wWd l h + (EW l - eWd l h)

section Layout

variable {l : ℕ} (hl : 4095 ≤ l) (E : ℕ)
include hl

lemma gridExp_le_Et0 : gridExp l ≤ Et l E 0 := by
  have h1 := gridExp_le hl
  have h2 : 2 * EW l ≤ Et l E 0 := by
    unfold Et
    have : 1 ≤ kk l + 1 - 0 := by omega
    nlinarith
  have h3 : 2 * l + 16 ≤ 2 * EW l := by
    have : EW l = 8 * (l + 1) ^ 2 := rfl
    nlinarith
  omega

omit hl in
lemma Et0_lt_wT0 : Et l E 0 + 1 ≤ wT l E 0 ∧ 2 * EW l ≤ wT l E 0 := by
  have h1 : Et l E (0 + 1) + 2 * EW l = Et l E 0 := Et_succ (h := 0) (by omega)
  unfold wT tgtW
  omega

/-! ### The canonical explicit tree -/

/-- **The seeds of the canonical explicit tree** are the given seeds. -/
lemma forget_canonTree : ∀ (h : ℕ) (S : STree (walshFam l) h) (A : Mat (shp l) h),
    forget (searchOps hl E) h (canonTree (searchOps hl E) h S A) = S
  | 0, _, _ => rfl
  | h + 1, S, A => by
    obtain ⟨sd, ch⟩ := S
    show (sd, fun c => forget (searchOps hl E) h
      (canonTree (searchOps hl E) h (ch c) (tgt (alS l) (nodeT hl sd) A c))) = (sd, ch)
    congr 1
    funext c
    exact forget_canonTree h (ch c) _

/-- **The canonical explicit tree represents the targets** below `A`, when the internal targets
pass the operator envelopes and `A` has width `wT` at the exponent `Et`. -/
theorem treeRep_canonTree : ∀ (h : ℕ), h ≤ kk l + 1 → ∀ (S : STree (walshFam l) h)
    (A : Mat (shp l) h), Fixed (alS l) (aS l) h (basesT hl h S) A →
    MGD (Et l E h) (wT l E h) A →
    TreeRep (searchOps hl E) h (canonTree (searchOps hl E) h S A) A
  | 0, _, _, _, _, hA => ⟨(repI_ofI hA).1, rfl⟩
  | h + 1, hh, S, A, hF, hA => by
    obtain ⟨-, -, hn, hch⟩ := hF
    have hA1 : MGD (Et l E (h + 1)) (Et l E (h + 1) + 1) A :=
      hA.of_norm (hn.trans (aS_le_one l (h + 1)))
    refine ⟨rfl, fun c => ?_⟩
    have hc := tgt_gd hl (by omega) S.1 hA1 c
    rw [Et_succ (by omega)] at hc
    exact treeRep_canonTree h (by omega) (S.2 c) _ (hch c) hc

/-! ### The leaf strings and rounded leaf matrices -/

/-- **The cost of the leaf string and the rounded matrix of one leaf**, under the leaf Frobenius
envelope: at most `300 |LQ| cQ(wT + g + 1)`. -/
theorem postTree_zero_cost_le (x : XT (searchOps hl E) 0) {A : Mat (shp l) 0}
    (ω : Om (shp l) 0) (hX : RepX (Et l E 0) x.1 A) (hw : Bnd (wT l E 0) x.1)
    (hτ : tau (shp l).b A ≤ 2 * lamS l 0) :
    (postTree 0 x ω).cost ≤
      300 * (Fintype.card (Sec5.LQ (shp l)) * Psd.cQ (wT l E 0 + gridExp l + 1)) := by
  have hgx := gridExp_le_Et0 hl E
  obtain ⟨hEw, hEW⟩ := Et0_lt_wT0 (l := l) E
  have hbl := bexp_lt hl
  have hEWl : 2 * l + 16 ≤ 2 * EW l := by
    have : EW l = 8 * (l + 1) ^ 2 := rfl
    nlinarith
  simp only [postTree, cost_bind, cost_pure, add_zero]
  -- the counts
  have hn := card_LQ_eq l
  have hnb : Rk.card (LQb (bexp l)) = Fintype.card (Sec5.LQ (shp l)) := by
    rw [card_LQb, Rk.card_eq_fintypeCard]
  have hD : Rk.card (Ix (shp l) 0) = 2 ^ bexp l := by rw [rk_card_Ix]; rfl
  have hk2 : 2 ^ k2 (bexp l) = Fintype.card (Sec5.LQ (shp l)) := by rw [two_pow_k2, hn]; ring
  have hKL : KL l = 21 * (2 ^ bexp l * 2 ^ bexp l) := by unfold KL; ring
  have hb1 : bexp l < 2 ^ bexp l := Nat.lt_two_pow_self
  have hb0 : 1 ≤ 2 ^ bexp l := Nat.one_le_two_pow
  have hD10 : 10 ≤ 2 ^ bexp l := by
    have := one_thousand_le_dim0 hl
    have e : (shp l).dim 0 = 2 ^ bexp l := rfl
    omega
  -- the four costs
  have h1 : (nqC l (Et l E 0) (gridExp l) x.1 ω).cost ≤ Exec.cN (Et l E 0) (gridExp l) +
      Exec.cN (gridExp l) (Et l E 0) + Fintype.card (Sec5.LQ (shp l)) *
        (3 * cB (wT l E 0 + (gridExp l - Et l E 0) + (Et l E 0 - gridExp l) + 1) + 1) :=
    (nqC_cost_le (e := Et l E 0) (gx := gridExp l) hw ω).trans (le_of_eq (by rw [hnb]))
  have h2 : (leafStrC (bexp l) (KL l) (nqC l (Et l E 0) (gridExp l) x.1 ω).val).cost ≤
      (leafCodeC (bexp l) (nqC l (Et l E 0) (gridExp l) x.1 ω).val).cost +
        21 * (2 ^ bexp l * 2 ^ bexp l) := by
    rw [leafStrC_cost, hKL]
  have h3 : (leafCodeC (bexp l) (nqC l (Et l E 0) (gridExp l) x.1 ω).val).cost ≤
      (49 * Fintype.card (Sec5.LQ (shp l)) + bexp l + 9) *
        cB (wT l E 0 + (gridExp l - Et l E 0) + 1 + 2 * bexp l + 8) +
        3 * (384 * (2 ^ bexp l * 2 ^ bexp l)) :=
    (leafCodeC_nqC_cost_le_sched hX hw hτ ω).trans (le_of_eq (by rw [hk2, sq]))
  have h4 : (rndC (shp l) (Et l E 0) (gridExp l) x.1 ω).cost ≤ Exec.cN (Et l E 0) (gridExp l) +
      Exec.cN (gridExp l) (Et l E 0) + 2 ^ bexp l * (2 ^ bexp l *
        (6 * cB (wT l E 0 + (gridExp l - Et l E 0) + (Et l E 0 - gridExp l) + 1) + 1) + 1) :=
    (rndC_cost_le (sh := shp l) (e := Et l E 0) (gx := gridExp l) hw ω).trans
      (le_of_eq (by rw [hD]))
  -- the units
  have hq16 := sixteen_le_cQ (wT l E 0 + gridExp l + 1)
  have c1 : Exec.cN (Et l E 0) (gridExp l) ≤ Psd.cQ (wT l E 0 + gridExp l + 1) :=
    cN_le_cQ (by omega) (by omega)
  have c2 : Exec.cN (gridExp l) (Et l E 0) ≤ Psd.cQ (wT l E 0 + gridExp l + 1) :=
    cN_le_cQ (by omega) (by omega)
  have c3 : cB (wT l E 0 + (gridExp l - Et l E 0) + (Et l E 0 - gridExp l) + 1) ≤
      4 * Psd.cQ (wT l E 0 + gridExp l + 1) := cB_two_le_cQ (by omega)
  have c4 : cB (wT l E 0 + (gridExp l - Et l E 0) + 1 + 2 * bexp l + 8) ≤
      4 * Psd.cQ (wT l E 0 + gridExp l + 1) := cB_two_le_cQ (by omega)
  generalize Psd.cQ (wT l E 0 + gridExp l + 1) = q at *
  generalize cB (wT l E 0 + (gridExp l - Et l E 0) + (Et l E 0 - gridExp l) + 1) = b1 at *
  generalize cB (wT l E 0 + (gridExp l - Et l E 0) + 1 + 2 * bexp l + 8) = b2 at *
  generalize Fintype.card (Sec5.LQ (shp l)) = n at *
  generalize 2 ^ bexp l = D at *
  have hDD : 1 ≤ D * D := Nat.one_le_iff_ne_zero.2 (Nat.mul_ne_zero (by omega) (by omega))
  have hnq : 1 ≤ n * q := Nat.one_le_iff_ne_zero.2 (Nat.mul_ne_zero (by omega) (by omega))
  have hqnq : q ≤ n * q := Nat.le_mul_of_pos_left _ (by omega)
  have hnnq : n ≤ n * q := Nat.le_mul_of_pos_right _ (by omega)
  -- the rounded coefficients
  have t1 : n * (3 * b1 + 1) ≤ 13 * (n * q) :=
    calc n * (3 * b1 + 1) ≤ n * (13 * q) := Nat.mul_le_mul_left n (by omega)
      _ = 13 * (n * q) := by ring
  -- the leaf code
  have t2 : (49 * n + bexp l + 9) * b2 ≤ 200 * (n * q) := by
    have k0 : 10 * D ≤ D * D := Nat.mul_le_mul_right D hD10
    have k1 : 49 * n + bexp l + 9 ≤ 50 * n := by omega
    calc (49 * n + bexp l + 9) * b2 ≤ (50 * n) * (4 * q) := Nat.mul_le_mul k1 c4
      _ = 200 * (n * q) := by ring
  have t3 : 3 * (384 * (D * D)) + 21 * (D * D) ≤ 37 * (n * q) := by
    have k2 : n * 16 ≤ n * q := Nat.mul_le_mul_left n hq16
    omega
  -- the rounded matrix
  have t4 : D * (D * (6 * b1 + 1) + 1) ≤ 13 * (n * q) := by
    have e1 : D * (D * (6 * b1 + 1) + 1) = D * D * (6 * b1 + 1) + D := by ring
    have k1 : D ≤ D * D := Nat.le_mul_self D
    have k2 : D * D * (6 * b1 + 1) ≤ D * D * (24 * q + 1) :=
      Nat.mul_le_mul_left _ (by omega)
    have k3 : D * D * (24 * q + 1) + D * D ≤ 13 * (n * q) := by
      have e2 : D * D * (24 * q + 1) + D * D = 12 * (n * q) + n := by rw [hn]; ring
      rw [e2]; omega
    omega
  omega

/-- **The cost of the leaf strings and rounded matrices below a node**: under the operator
envelopes, the leaf Frobenius envelope and the width `wT` at `Et`, at most
`300 |LQ| cQ(wT + g + 1)` per leaf and `2 · 4^l` per internal node. -/
theorem postTree_cost_le : ∀ (h : ℕ), h ≤ kk l + 1 → ∀ (S : STree (walshFam l) h)
    (A : Mat (shp l) h) (ω : Om (shp l) h), Fixed (alS l) (aS l) h (basesT hl h S) A →
    LeafTau (alS l) (2 * lamS l 0) h (basesT hl h S) A → MGD (Et l E h) (wT l E h) A →
    (postTree h (canonTree (searchOps hl E) h S A) ω).cost ≤
      leaves l h * (300 * (Fintype.card (Sec5.LQ (shp l)) *
        Psd.cQ (wT l E 0 + gridExp l + 1))) + nodes l h * (2 * (2 ^ l) ^ 2)
  | 0, _, S, A, ω, _, hτ, hA => by
    have h0 := postTree_zero_cost_le hl E (canonTree (searchOps hl E) 0 S A) ω
      (repI_zero_iff.1 (repI_ofI hA).1) (repI_ofI hA).2 hτ
    simp only [leaves, nodes, one_mul, zero_mul, add_zero]
    exact h0
  | h + 1, hh, S, A, ω, hF, hτ, hA => by
    obtain ⟨-, -, hn, hch⟩ := hF
    have hA1 : MGD (Et l E (h + 1)) (Et l E (h + 1) + 1) A :=
      hA.of_norm (hn.trans (aS_le_one l (h + 1)))
    have hc : ∀ c, (postTree h ((canonTree (searchOps hl E) (h + 1) S A).2.2 c) (ω c)).cost ≤
        leaves l h * (300 * (Fintype.card (Sec5.LQ (shp l)) *
          Psd.cQ (wT l E 0 + gridExp l + 1))) + nodes l h * (2 * (2 ^ l) ^ 2) := by
      intro c
      have hgd := tgt_gd hl (by omega) S.1 hA1 c
      rw [Et_succ (by omega)] at hgd
      exact postTree_cost_le h (by omega) (S.2 c) _ (ω c) (hch c) (hτ c) hgd
    have ht := tabCellC_cost_le _ hc
    have e : (postTree (h + 1) (canonTree (searchOps hl E) (h + 1) S A) ω).cost =
        (tabCellC fun c => postTree h ((canonTree (searchOps hl E) (h + 1) S A).2.2 c)
          (ω c)).cost := by
      simp only [postTree, cost_bind, cost_pure, add_zero]
    rw [e]
    refine ht.trans ?_
    have hR := R_le hl h
    have hRR : (shp l).R h * (shp l).R h + (shp l).R h ≤ 2 * (2 ^ l) ^ 2 := by
      have k1 : (shp l).R h * (shp l).R h ≤ (2 ^ l) ^ 2 := by
        rw [sq]; exact Nat.mul_le_mul hR hR
      have k2 : (shp l).R h ≤ (shp l).R h * (shp l).R h := Nat.le_mul_self _
      omega
    calc _ ≤ (shp l).R h * (shp l).R h * (leaves l h * (300 * (Fintype.card (Sec5.LQ (shp l)) *
          Psd.cQ (wT l E 0 + gridExp l + 1)))) + (shp l).R h * (shp l).R h *
          (nodes l h * (2 * (2 ^ l) ^ 2)) + 2 * (2 ^ l) ^ 2 := node_step_le hRR
      _ = _ := by simp only [leaves, nodes]; ring

/-! ### Widths of the explicit data of the actual blocks -/

omit hl in
/-- The node data of the executed node test: the two words aligned to `EW`. -/
lemma testX_words (h : ℕ) (X : TX l (h + 1)) (sd : SeedPair (walshFam l) h) :
    (testX E h X sd).val.2.1 = ((shlD (EW l - eWd l h) (nodeWordC l h sd.1).val).val,
      (shlD (EW l - eWd l h) (nodeWordC l h sd.2).val).val) := by
  cases h <;> simp only [testX, val_bind, val_pure]

/-- **The explicit data of the actual block have the widths** `wB 0` at the leaves and
`wVX h` for the bases at the nodes of height `h + 1`. -/
theorem trBnd_postTree : ∀ (h : ℕ), h ≤ kk l + 1 → ∀ (S : STree (walshFam l) h)
    (A : Mat (shp l) h) (ω : Om (shp l) h), Fixed (alS l) (aS l) h (basesT hl h S) A →
    MGD (Et l E h) (wT l E h) A →
    TrBnd (wB l E 0) (wVX l) (wVX l) h (postTree h (canonTree (searchOps hl E) h S A) ω).val.2
  | 0, _, S, A, ω, _, hA => by
    show Bnd (wB l E 0) (rndC (shp l) (Et l E 0) (gridExp l) (ofI (Et l E 0) 0 A) ω).val
    have hgx := gridExp_le_Et0 hl E
    refine (bnd_rndC (repI_ofI hA).2 ω).mono ?_
    show wT l E 0 + (gridExp l - Et l E 0) + 1 ≤ wT l E 0 + gridExp l + 1
    omega
  | h + 1, hh, S, A, ω, hF, hA => by
    obtain ⟨-, -, hn, hch⟩ := hF
    have hA1 : MGD (Et l E (h + 1)) (Et l E (h + 1) + 1) A :=
      hA.of_norm (hn.trans (aS_le_one l (h + 1)))
    simp only [postTree, val_bind, val_pure, tabCellC_val]
    refine ⟨?_, ?_, fun c => ?_⟩
    · show Bnd (wVX l h) (castD (rkcard_Ix (shp l) (h + 1))
        (testX E h (canonX E (h + 1) A) S.1).val.2.1.1)
      rw [testX_words]
      exact fun i j => bnd_shlD _ (bnd_nodeWordC l h S.1.1) _ _
    · show Bnd (wVX l h) (castD (rkcard_Ix (shp l) (h + 1))
        (testX E h (canonX E (h + 1) A) S.1).val.2.1.2)
      rw [testX_words]
      exact fun i j => bnd_shlD _ (bnd_nodeWordC l h S.1.2) _ _
    · have hgd := tgt_gd hl (by omega) S.1 hA1 c
      rw [Et_succ (by omega)] at hgd
      exact trBnd_postTree h (by omega) (S.2 c) _ (ω c) (hch c) hgd

/-! ### The executed widths against Eq. (246) -/

lemma wVX_le {h : ℕ} (hh : h < kk l + 1) : wVX l h ≤ 5 * EW l + 1 := by
  have := wWd_le hl hh
  unfold wVX
  omega

omit hl in
lemma wB_le_succ (h : ℕ) : wB l E h ≤ wB l E (h + 1) := by
  show wB l E h ≤ wStep l h (eB l h) (wB l E h)
  unfold wStep
  have h1 : 3 * max (wB l E h) (eB l h + (jcL l h + 1)) +
      3 * Nat.clog 2 (2 * (shp l).dim (h + 1)) + 17 ≤
      2 ^ cbS l h * (3 * max (wB l E h) (eB l h + (jcL l h + 1)) +
        3 * Nat.clog 2 (2 * (shp l).dim (h + 1)) + 17) :=
    Nat.le_mul_of_pos_left _ (by positivity)
  have h2 : wB l E h ≤ max (wB l E h) (eB l h + (jcL l h + 1)) := le_max_left _ _
  omega

omit hl in
lemma wB_mono {h h' : ℕ} (hh : h ≤ h') : wB l E h ≤ wB l E h' :=
  monotone_nat_of_le_succ (wB_le_succ (l := l) E) hh

/-- **The executed widths of the actual blocks are at most six times the widths of
Eq. (246).** -/
theorem wBX_le : ∀ (h : ℕ), h ≤ kk l + 1 →
    wBX (shp l) (cbS l) (gridExp l) (wB l E 0) (fun _ => EW l) (fun _ => EW l) (jcL l)
      (wVX l) (wVX l) h ≤ 6 * wB l E h
  | 0, _ => by
    show wB l E 0 ≤ 6 * wB l E 0
    omega
  | h + 1, hh => by
    have ih := wBX_le h (by omega)
    have hV := wVX_le hl (h := h) (by omega)
    have e1 : wBX (shp l) (cbS l) (gridExp l) (wB l E 0) (fun _ => EW l) (fun _ => EW l)
        (jcL l) (wVX l) (wVX l) (h + 1) = wNode (Rk.card (Ix (shp l) (h + 1))) (cbS l h)
          (eB l h) (jcL l h) (wVX l h) (wVX l h) (wBX (shp l) (cbS l) (gridExp l) (wB l E 0)
            (fun _ => EW l) (fun _ => EW l) (jcL l) (wVX l) (wVX l) h) := by
      rw [wBX, eBX_eq_eB]
    rw [e1]
    show _ ≤ 6 * wStep l h (eB l h) (wB l E h)
    unfold wNode wG wF wOL wPp wStep
    rw [rk_card_Ix, ← two_mul]
    generalize wBX (shp l) (cbS l) (gridExp l) (wB l E 0) (fun _ => EW l) (fun _ => EW l)
      (jcL l) (wVX l) (wVX l) h = W at *
    have hM : max (W + 1) (eB l h + (jcL l h + 1) + 1) ≤
        6 * max (wB l E h) (eB l h + (jcL l h + 1)) + 1 := by omega
    generalize max (W + 1) (eB l h + (jcL l h + 1) + 1) = M1 at *
    generalize max (wB l E h) (eB l h + (jcL l h + 1)) = M at *
    generalize 2 ^ cbS l h = P at *
    generalize Nat.clog 2 (2 * (shp l).dim (h + 1)) = c2 at *
    generalize Nat.clog 2 ((shp l).dim (h + 1)) = c1 at *
    have k1 : P * M1 ≤ P * (6 * M + 1) := Nat.mul_le_mul_left P hM
    nlinarith [Nat.zero_le (P * c2), Nat.zero_le (P * M), Nat.zero_le P]

/-! ### The cost of the actual blocks -/

/-- The charge of one internal node in `attArith`. -/
noncomputable def nodeAtt (l E : ℕ) : ℕ :=
  (12 * 2 ^ l + 16) * (2 * 2 ^ l) ^ 3 *
    Psd.cQ (eB l (kk l + 1) + wB l E (kk l + 1) + 2 * EW l)

omit hl in
lemma attArith_eq : attArith l E = nodes l (kk l + 1) * nodeAtt l E +
    leaves l (kk l + 1) * Fintype.card (Sec5.LQ (shp l)) *
      Psd.cQ (wT l E 0 + gridExp l + 1) := by
  unfold attArith nodeAtt; ring

omit hl in
lemma two_sq_le_nodeAtt : 2 * (2 ^ l) ^ 2 ≤ nodeAtt l E := by
  unfold nodeAtt
  have h1 : 1 ≤ 2 ^ l := Nat.one_le_two_pow
  have h2 := sixteen_le_cQ (eB l (kk l + 1) + wB l E (kk l + 1) + 2 * EW l)
  have h3 : 2 * (2 ^ l) ^ 2 ≤ (2 * 2 ^ l) ^ 3 := by
    have : (2 * 2 ^ l) ^ 3 = 8 * (2 ^ l) ^ 3 := by ring
    have k : (2 ^ l) ^ 2 ≤ (2 ^ l) ^ 3 := Nat.pow_le_pow_right h1 (by norm_num)
    omega
  have h4 : (2 * 2 ^ l) ^ 3 ≤ (12 * 2 ^ l + 16) * (2 * 2 ^ l) ^ 3 :=
    Nat.le_mul_of_pos_left _ (by positivity)
  have h5 : (12 * 2 ^ l + 16) * (2 * 2 ^ l) ^ 3 ≤ (12 * 2 ^ l + 16) * (2 * 2 ^ l) ^ 3 *
      Psd.cQ (eB l (kk l + 1) + wB l E (kk l + 1) + 2 * EW l) :=
    Nat.le_mul_of_pos_right _ (by omega)
  omega

/-- **The cost bound of the counted recursion** at the widths of the executed data: at most
`216 nodeAtt + 2 · 4^l` per internal node. -/
theorem cTree_le : ∀ (h : ℕ), h ≤ kk l + 1 →
    cTree l (gridExp l) (wB l E 0) (fun _ => EW l) (fun _ => EW l) (wVX l) (wVX l) h ≤
      nodes l h * (216 * nodeAtt l E + 2 * (2 ^ l) ^ 2)
  | 0, _ => by simp [cTree, nodes]
  | h + 1, hh => by
    have ih := cTree_le h (by omega)
    have hR := R_le hl h
    have hRR : (shp l).R h * (shp l).R h + (shp l).R h ≤ 2 * (2 ^ l) ^ 2 := by
      have k1 : (shp l).R h * (shp l).R h ≤ (2 ^ l) ^ 2 := by
        rw [sq]; exact Nat.mul_le_mul hR hR
      have k2 : (shp l).R h ≤ (shp l).R h * (shp l).R h := Nat.le_mul_self _
      omega
    -- the node
    have hN : Rk.card (Ix (shp l) (h + 1)) ≤ 2 ^ l := by
      rw [rk_card_Ix]; exact dim_le hl (by omega)
    have hcb : 2 ^ cbS l h ≤ 2 ^ l := (two_pow_cbS_le hl h).trans hN
    have hZ := wBX_le hl E (h + 1) hh
    have hZU : wBX (shp l) (cbS l) (gridExp l) (wB l E 0) (fun _ => EW l) (fun _ => EW l)
        (jcL l) (wVX l) (wVX l) (h + 1) ≤
        6 * (eB l (kk l + 1) + wB l E (kk l + 1) + 2 * EW l) := by
      have := wB_mono (l := l) E hh
      omega
    have hZ6 : 6 ≤ wBX (shp l) (cbS l) (gridExp l) (wB l E 0) (fun _ => EW l) (fun _ => EW l)
        (jcL l) (wVX l) (wVX l) (h + 1) := by
      show 6 ≤ wNode _ _ _ _ _ _ _
      unfold wNode wG
      omega
    have hN1 : 1 ≤ 2 * Rk.card (Ix (shp l) (h + 1)) := by
      have := le_trans Nat.one_le_two_pow (two_pow_cbS_le hl h)
      omega
    have hmB := mB_le_cQ hN1 hZ6
    have hnode : (12 * 2 ^ cbS l h + 16) * mB (2 * Rk.card (Ix (shp l) (h + 1)))
        (wBX (shp l) (cbS l) (gridExp l) (wB l E 0) (fun _ => EW l) (fun _ => EW l) (jcL l)
          (wVX l) (wVX l) (h + 1)) ≤ 216 * nodeAtt l E := by
      calc _ ≤ (12 * 2 ^ l + 16) * ((2 * Rk.card (Ix (shp l) (h + 1))) ^ 3 *
            Psd.cQ (wBX (shp l) (cbS l) (gridExp l) (wB l E 0) (fun _ => EW l)
              (fun _ => EW l) (jcL l) (wVX l) (wVX l) (h + 1))) :=
            Nat.mul_le_mul (by omega) hmB
        _ ≤ (12 * 2 ^ l + 16) * ((2 * 2 ^ l) ^ 3 *
            Psd.cQ (6 * (eB l (kk l + 1) + wB l E (kk l + 1) + 2 * EW l))) :=
            Nat.mul_le_mul_left _ (Nat.mul_le_mul (Nat.pow_le_pow_left (by omega) 3)
              (Psd.cQ_mono hZU))
        _ ≤ (12 * 2 ^ l + 16) * ((2 * 2 ^ l) ^ 3 *
            (6 ^ 3 * Psd.cQ (eB l (kk l + 1) + wB l E (kk l + 1) + 2 * EW l))) :=
            Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (cQ_mul_le (by norm_num)))
        _ = 216 * nodeAtt l E := by unfold nodeAtt; ring
    have e : cTree l (gridExp l) (wB l E 0) (fun _ => EW l) (fun _ => EW l) (wVX l) (wVX l)
        (h + 1) = (shp l).R h * ((shp l).R h * (cTree l (gridExp l) (wB l E 0) (fun _ => EW l)
          (fun _ => EW l) (wVX l) (wVX l) h + 1) + 1) + (12 * 2 ^ cbS l h + 16) *
          mB (2 * Rk.card (Ix (shp l) (h + 1))) (wBX (shp l) (cbS l) (gridExp l) (wB l E 0)
            (fun _ => EW l) (fun _ => EW l) (jcL l) (wVX l) (wVX l) (h + 1)) := rfl
    rw [e]
    have k1 : (shp l).R h * ((shp l).R h * (cTree l (gridExp l) (wB l E 0) (fun _ => EW l)
        (fun _ => EW l) (wVX l) (wVX l) h + 1) + 1) ≤ (shp l).R h * ((shp l).R h *
          (nodes l h * (216 * nodeAtt l E + 2 * (2 ^ l) ^ 2) + 0 + 1) + 1) := by
      gcongr
      omega
    have k2 := node_step_le (a := nodes l h * (216 * nodeAtt l E + 2 * (2 ^ l) ^ 2)) (b := 0)
      hRR
    have k3 : nodes l (h + 1) * (216 * nodeAtt l E + 2 * (2 ^ l) ^ 2) =
        (shp l).R h * (shp l).R h * (nodes l h * (216 * nodeAtt l E + 2 * (2 ^ l) ^ 2)) +
          (216 * nodeAtt l E + 2 * (2 ^ l) ^ 2) := by
      simp only [nodes]; ring
    rw [k3]
    simp only [mul_zero, add_zero] at k1 k2
    omega

/-- **The cost of the actual block of a canonical explicit tree** (Eq. (104)), for a root target
of width `wT` at `Et` whose internal targets pass the operator envelopes. -/
theorem blockX_cost_le (S : STree (walshFam l) (kk l + 1)) (A : Mat (shp l) (kk l + 1))
    (ω : Om (shp l) (kk l + 1)) (hF : Fixed (alS l) (aS l) (kk l + 1) (basesT hl _ S) A)
    (hA : MGD (Et l E (kk l + 1)) (wT l E (kk l + 1)) A) :
    (blockX (postTree (kk l + 1) (canonTree (searchOps hl E) (kk l + 1) S A) ω).val.2).cost ≤
      nodes l (kk l + 1) * (216 * nodeAtt l E + 2 * (2 ^ l) ^ 2) :=
  (blkC_cost_le hl (kk l + 1) _ (trBnd_postTree hl E (kk l + 1) le_rfl S A ω hF hA)).trans
    (cTree_le hl E (kk l + 1) le_rfl)

end Layout

end X

end Algo

end Graded
