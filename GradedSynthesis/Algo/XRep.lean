import GradedSynthesis.Algo.XMat
import GradedSynthesis.Algo.XRank

/-!
# Explicit matrices on ranked indices (Section 8)

The executed compiler of Theorem 2.2 keeps a matrix `A : Matrix ι ι ℂ` on a ranked index `ι`
(`Rk`: the data index `Ix sh k`, the cells, the leaf coordinates; `Algo/XRank.lean`) as the
integer numerators `X : DM (Rk.card ι) (Rk.card ι)` of its entries at a common exponent `e`,
in the order of the ranks: `RepX e X A` states `A i j = toC e X (rk i) (rk j)` for all `i, j`.

* `RepX.unique`: the numerators of a represented matrix are determined by the exponent;
* `repX_ofMat`: every matrix with entries in `2^{−e} ℤ[i]` (`MGD e w`) is represented by the
  numerators `ofMat e A` at that exponent; `RepX.eq_ofMat` identifies a representation with it;
* `RepX.add`, `RepX.sub`, `RepX.shl`: the counted sum, difference and scalings
  (`Algo/XMat.lean`) represent the sum, difference and scalings.
-/

open Matrix

namespace Graded

namespace Algo

namespace X

open Exec

variable {ι : Type} [Rk ι]

/-- **`X` at the exponent `e` represents `A`** through the ranks of the index. -/
def RepX (e : ℕ) (X : DM (Rk.card ι) (Rk.card ι)) (A : Matrix ι ι ℂ) : Prop :=
  ∀ i j, toC e X (Rk.rk i) (Rk.rk j) = A i j

/-- The represented matrix of numerators at an exponent. -/
noncomputable def matOf (e : ℕ) (X : DM (Rk.card ι) (Rk.card ι)) : Matrix ι ι ℂ :=
  fun i j => toC e X (Rk.rk i) (Rk.rk j)

lemma repX_matOf (e : ℕ) (X : DM (Rk.card ι) (Rk.card ι)) : RepX e X (matOf (ι := ι) e X) :=
  fun _ _ => rfl

lemma RepX.eq_matOf {e : ℕ} {X : DM (Rk.card ι) (Rk.card ι)} {A : Matrix ι ι ℂ}
    (h : RepX e X A) : A = matOf e X := by
  funext i j; exact (h i j).symm

/-- The numerators of a matrix at an exponent, in the order of the ranks. -/
noncomputable def ofMat (e : ℕ) (A : Matrix ι ι ℂ) : DM (Rk.card ι) (Rk.card ι) :=
  ofM e (A.submatrix Rk.unrk Rk.unrk)

lemma repX_ofMat {e w : ℕ} {A : Matrix ι ι ℂ} (hA : MGD e w A) : RepX e (ofMat e A) A := by
  intro i j
  have hA' : MGD e w (A.submatrix (Rk.unrk : Fin (Rk.card ι) → ι) Rk.unrk) := fun a b => hA _ _
  have := congrFun (congrFun (toC_ofM hA') (Rk.rk i)) (Rk.rk j)
  rw [ofMat, this]
  simp [Rk.unrk_rk]

/-- **The numerators of a represented matrix are determined by the exponent.** -/
lemma RepX.unique {e : ℕ} {X Y : DM (Rk.card ι) (Rk.card ι)} {A : Matrix ι ι ℂ}
    (hX : RepX e X A) (hY : RepX e Y A) : X = Y := by
  funext a b
  have h1 := hX (Rk.unrk a) (Rk.unrk b)
  have h2 := hY (Rk.unrk a) (Rk.unrk b)
  rw [Rk.rk_unrk, Rk.rk_unrk] at h1 h2
  have h := h1.trans h2.symm
  have hre := congrArg (fun z : ℂ => z.re * 2 ^ e) h
  have him := congrArg (fun z : ℂ => z.im * 2 ^ e) h
  simp only [toC, Matrix.of_apply] at hre him
  rw [gdv_re, gdv_re] at hre
  rw [gdv_im, gdv_im] at him
  exact Prod.ext (by exact_mod_cast hre) (by exact_mod_cast him)

lemma RepX.eq_ofMat {e w : ℕ} {X : DM (Rk.card ι) (Rk.card ι)} {A : Matrix ι ι ℂ}
    (hX : RepX e X A) (hA : MGD e w A) : X = ofMat e A :=
  hX.unique (repX_ofMat hA)

/-- The represented matrix at `e` is `MGD e w` when the numerators are below `2^w`. -/
lemma RepX.mgd {e w : ℕ} {X : DM (Rk.card ι) (Rk.card ι)} {A : Matrix ι ι ℂ}
    (hX : RepX e X A) (hw : Bnd w X) : MGD e w A := by
  intro i j
  rw [← hX i j]
  exact mgd_toC e hw _ _

lemma RepX.add {e : ℕ} {X Y : DM (Rk.card ι) (Rk.card ι)} {A B : Matrix ι ι ℂ}
    (hX : RepX e X A) (hY : RepX e Y B) : RepX e (addD X Y).val (A + B) := by
  intro i j
  rw [addD_val, Matrix.add_apply, ← hX i j, ← hY i j]
  simp only [toC]
  exact gdv_add _ _ _ _ _

lemma RepX.sub {e : ℕ} {X Y : DM (Rk.card ι) (Rk.card ι)} {A B : Matrix ι ι ℂ}
    (hX : RepX e X A) (hY : RepX e Y B) : RepX e (subD X Y).val (A - B) := by
  intro i j
  rw [subD_val, Matrix.sub_apply, ← hX i j, ← hY i j]
  simp only [toC]
  exact gdv_sub _ _ _ _ _

lemma RepX.shl {e : ℕ} (k : ℕ) {X : DM (Rk.card ι) (Rk.card ι)} {A : Matrix ι ι ℂ}
    (hX : RepX e X A) : RepX e (shlD k X).val ((2 : ℂ) ^ k • A) := by
  intro i j
  rw [toC_shlD', Matrix.smul_apply, hX i j, Matrix.smul_apply]

lemma RepX.align {e E : ℕ} (hE : e ≤ E) {X : DM (Rk.card ι) (Rk.card ι)} {A : Matrix ι ι ℂ}
    (hX : RepX e X A) : RepX E (alignD e E X).val A := by
  intro i j
  rw [toC_alignD hE, hX i j]

lemma RepX.exp {e : ℕ} (k : ℕ) {X : DM (Rk.card ι) (Rk.card ι)} {A : Matrix ι ι ℂ}
    (hX : RepX e X A) : RepX (e + k) X (((2 : ℂ) ^ k)⁻¹ • A) := by
  intro i j
  rw [toC_exp, Matrix.smul_apply, Matrix.smul_apply, hX i j]

end X

end Algo

end Graded
