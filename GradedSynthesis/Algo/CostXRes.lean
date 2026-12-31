import GradedSynthesis.Algo.StageX
import GradedSynthesis.Algo.CostXNode

/-!
# The executed residual update within its charge (Section 8, Eq. (249))

The executed compiler of Theorem 2.2 charges the residual update `2 (A − B)` of a stage the
count of the executed residual `residX` (`Algo/StageX.lean`) at the canonical numerators of the
target `A` (exponent `E`) and the canonical numerators of the clean block `B = decBlock x` of the
description at the exponent `E + 1` (`rcO`, `Algo/SimX.lean`). The compiler `compile` charges
`resArith l E` (`Algo/Compile.lean`).

* `norm_decBlock_entry`: every entry of the clean block of **every** description has modulus at
  most `1` (a compression `J† U J` of the decoded unitary by the clean-work isometry);
* `bnd_ofMat_of_entry`: hence its numerators at the exponent `e` are below `2^{e + 1}`;
* `residX_cost_le`: the executed residual (a shift and a difference of `n × n` numerators below
  `2^{E + 3}`) costs at most `2 n (n (2 cB(E + 3) + 1) + 1)`;
* **`rcO_le`**: for every target of the invariant `Inv E` and **every** description `x`, the
  charge of the executed residual update is at most `4 resArith l E`.
-/

open Matrix
open scoped Matrix.Norms.L2Operator

set_option synthInstance.maxSize 2048

namespace Graded

namespace Algo

namespace X

open Exec Round Sec5 Depth Prog

/-! ### The clean blocks are bounded -/

/-- **Every entry of the clean block of a description has modulus at most `1`.** -/
lemma norm_decBlock_entry {l : ℕ} (hl : 4095 ≤ l) (x : FDesc (walshFam l) (kk l + 1))
    (i j : Ix (shp l) (kk l + 1)) : ‖decBlock hl x i j‖ ≤ 1 := by
  have hU : ‖decU hl (kk l + 1) x‖ ≤ 1 :=
    opNorm_le_one_of_unitary (decU_mem_unitaryGroup hl (kk l + 1) x)
  have hJ : ‖Logical.Jw (WWL l) (DWL l)‖ ≤ 1 := by
    have h1 := Matrix.l2_opNorm_conjTranspose_mul_self (Logical.Jw (WWL l) (DWL l))
    rw [Logical.Jw_isometry] at h1
    have h2 : ‖(1 : Matrix (Bits (DWL l)) (Bits (DWL l)) ℂ)‖ ≤ 1 :=
      opNorm_le_one_of_unitary (Submonoid.one_mem _)
    have h3 := norm_nonneg (Logical.Jw (WWL l) (DWL l))
    nlinarith
  have hJt : ‖(Logical.Jw (WWL l) (DWL l))ᴴ‖ ≤ 1 := by
    rw [Matrix.l2_opNorm_conjTranspose]; exact hJ
  have hM : ‖(Logical.Jw (WWL l) (DWL l))ᴴ * decU hl (kk l + 1) x *
      Logical.Jw (WWL l) (DWL l)‖ ≤ 1 := by
    have k1 := Matrix.l2_opNorm_mul ((Logical.Jw (WWL l) (DWL l))ᴴ * decU hl (kk l + 1) x)
      (Logical.Jw (WWL l) (DWL l))
    have k2 := Matrix.l2_opNorm_mul (Logical.Jw (WWL l) (DWL l))ᴴ (decU hl (kk l + 1) x)
    have k3 : ‖(Logical.Jw (WWL l) (DWL l))ᴴ‖ * ‖decU hl (kk l + 1) x‖ ≤ 1 := by
      have := norm_nonneg (decU hl (kk l + 1) x)
      nlinarith [norm_nonneg (Logical.Jw (WWL l) (DWL l))ᴴ]
    have k4 : ‖(Logical.Jw (WWL l) (DWL l))ᴴ * decU hl (kk l + 1) x‖ *
        ‖Logical.Jw (WWL l) (DWL l)‖ ≤ 1 := by
      have := norm_nonneg ((Logical.Jw (WWL l) (DWL l))ᴴ * decU hl (kk l + 1) x)
      nlinarith [norm_nonneg (Logical.Jw (WWL l) (DWL l))]
    linarith
  unfold decBlock
  rw [toIx_apply]
  exact (norm_entry_le _ _ _).trans hM

/-- **Numerators of a matrix with entries of modulus at most `1`** at the exponent `e` are below
`2^{e + 1}`. -/
lemma bnd_ofMat_of_entry {ι : Type} [Rk ι] {e : ℕ} {B : Matrix ι ι ℂ}
    (hB : ∀ i j, ‖B i j‖ ≤ 1) : Bnd (e + 1) (ofMat e B) := by
  have key : ∀ y : ℝ, |y| ≤ 1 → |⌊y * 2 ^ e⌋| < (2 : ℤ) ^ (e + 1) := by
    intro y hy
    have h2 : (0 : ℝ) < 2 ^ e := by positivity
    obtain ⟨hy1, hy2⟩ := abs_le.1 hy
    have f1 : ⌊y * 2 ^ e⌋ ≤ (2 : ℤ) ^ e := by
      have h3 := Int.floor_le (y * 2 ^ e)
      have h4 : (⌊y * 2 ^ e⌋ : ℝ) ≤ (((2 : ℤ) ^ e : ℤ) : ℝ) := by push_cast; nlinarith
      exact_mod_cast h4
    have f2 : -(2 : ℤ) ^ e ≤ ⌊y * 2 ^ e⌋ := by
      rw [Int.le_floor]; push_cast; nlinarith
    have f3 : (2 : ℤ) ^ e < 2 ^ (e + 1) := by
      rw [pow_succ]
      have : (0 : ℤ) < 2 ^ e := by positivity
      linarith
    rw [abs_lt]; constructor <;> linarith
  intro a b
  exact ⟨key _ ((Complex.abs_re_le_norm _).trans (hB _ _)),
    key _ ((Complex.abs_im_le_norm _).trans (hB _ _))⟩

/-! ### The executed residual -/

lemma bnd_castD {a b w : ℕ} (hab : b = a) {X : DM a a} (hX : Bnd w X) : Bnd w (castD hab X) :=
  fun _ _ => hX _ _

/-- `n (n (a + 1) + 1) ≤ D² (a + 2)` for `n ≤ D`. -/
lemma sq_cell_le {n D a : ℕ} (hn : n ≤ D) : n * (n * (a + 1) + 1) ≤ D ^ 2 * (a + 2) := by
  have e1 : n * (n * (a + 1) + 1) = n * n * (a + 1) + n := by ring
  have e2 : n * n * (a + 2) = n * n * (a + 1) + n * n := by ring
  have h1 := Nat.le_mul_self n
  have h2 : n * n * (a + 2) ≤ D ^ 2 * (a + 2) := by
    rw [sq]; exact Nat.mul_le_mul_right _ (Nat.mul_le_mul hn hn)
  omega

/-- `2 cB(E + 3) + 2 ≤ 2 cQ(S)` for `E + 3 ≤ S`. -/
lemma two_cB_le_cQ {E S : ℕ} (h : E + 3 ≤ S) : 2 * cB (E + 3) + 2 ≤ 2 * Psd.cQ S := by
  unfold cB Psd.cQ
  have k1 : 2 * (E + 3) + 1 ≤ 2 * (S + 1) := by omega
  have k2 := Nat.pow_le_pow_left k1 2
  have k3 : (2 * (S + 1)) ^ 2 = 4 * (S + 1) ^ 2 := by ring
  have k4 : (S + 1) ^ 2 * 4 ≤ (S + 1) ^ 2 * (S + 1) :=
    Nat.mul_le_mul_left _ (by omega)
  have k5 : (S + 1) ^ 2 * (S + 1) = (S + 1) ^ 3 := by ring
  have k6 : 1 ≤ (S + 1) ^ 2 := Nat.one_le_pow _ _ (by omega)
  omega

section Layout

variable {l : ℕ} (hl : 4095 ≤ l)

/-- **The cost of the executed residual**: a shift and a difference of numerators below
`2^{E + 3}`, for a target of width `E + 1` and a block of width `E + 2`. -/
lemma residX_cost_le {E : ℕ} {X : TX l (kk l + 1)} (hX : Bnd (E + 1) X) {B : BXX l}
    (hB : Bnd (E + 2) B) :
    (residX X B).cost ≤ 2 * (Rk.card (Ix (shp l) (kk l + 1)) *
      (Rk.card (Ix (shp l) (kk l + 1)) * (2 * cB (E + 3) + 1) + 1)) := by
  have hX' := bnd_castD (rkcard_Ix (shp l) (kk l + 1)) hX
  have h1 := shlD_cost_le 1 hX'
  rw [show E + 1 + 1 + 1 = E + 3 by ring] at h1
  have h2 := subD_cost_le (bnd_shlD 1 hX') hB
  have h3 : max (E + 1 + 1) (E + 2) ≤ E + 3 := by omega
  have h4 := cB_mono h3
  have h5 : Rk.card (Ix (shp l) (kk l + 1)) * (Rk.card (Ix (shp l) (kk l + 1)) *
      (2 * cB (max (E + 1 + 1) (E + 2)) + 1) + 1) ≤ Rk.card (Ix (shp l) (kk l + 1)) *
      (Rk.card (Ix (shp l) (kk l + 1)) * (2 * cB (E + 3) + 1) + 1) := by gcongr
  simp only [residX, cost_bind, cost_pure]
  omega

include hl in
/-- **The charge of a residual update in the executed compiler is at most `4 resArith l E`**:
for every target `A` of the invariant `Inv E` and every description `x`, the count of the
executed residual `2 A − 2 B` at the canonical numerators of `A` (exponent `E`) and of the
clean block `B` of `x` (exponent `E + 1`) is at most four times the charge `resArith` of
`compile`. -/
theorem rcO_le {E : ℕ} (hE : eB l (kk l + 1) ≤ E) (A : Mat (shp l) (kk l + 1))
    (x : FDesc (walshFam l) (kk l + 1)) (hA : Inv E A) :
    rcO (stageOps (hl := hl) hE) A x ≤ 4 * resArith l E := by
  show (residX (ofI (Et l E (kk l + 1)) (kk l + 1) A) (canonBE (hl := hl) (E := E) x)).cost ≤ _
  have hA' : MGD (Et l E (kk l + 1)) (E + 1) A := MGD.cast (Et_root E).symm le_rfl hA.2
  have hX := (repI_ofI (l := l) hA').2
  have hB : Bnd (E + 1 + 1) (canonBE (hl := hl) (E := E) x) :=
    bnd_ofMat_of_entry (norm_decBlock_entry hl x)
  have h1 := residX_cost_le (l := l) hX hB
  have hnl : Rk.card (Ix (shp l) (kk l + 1)) ≤ 2 ^ l := by
    rw [rk_card_Ix]; exact dim_le hl le_rfl
  have hcB : 2 * cB (E + 3) + 2 ≤ 2 * Psd.cQ (E + wB l E (kk l + 1) + 4) :=
    two_cB_le_cQ (by omega)
  calc (residX (ofI (Et l E (kk l + 1)) (kk l + 1) A) (canonBE (hl := hl) (E := E) x)).cost
      ≤ 2 * (Rk.card (Ix (shp l) (kk l + 1)) *
          (Rk.card (Ix (shp l) (kk l + 1)) * (2 * cB (E + 3) + 1) + 1)) := h1
    _ ≤ 2 * ((2 ^ l) ^ 2 * (2 * cB (E + 3) + 2)) := Nat.mul_le_mul_left _ (sq_cell_le hnl)
    _ ≤ 2 * ((2 ^ l) ^ 2 * (2 * Psd.cQ (E + wB l E (kk l + 1) + 4))) :=
        Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hcB)
    _ = 4 * resArith l E := by unfold resArith; ring

end Layout

end X

end Algo

end Graded
