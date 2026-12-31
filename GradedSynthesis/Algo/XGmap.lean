import GradedSynthesis.Algo.XRep
import GradedSynthesis.Sec2.Fifth

/-!
# The four-scale map `𝒢` executed (Sections 4.2–4.3, Eqs. (60) and (68); Section 8)

The graded map `𝓕(B) = −i [P(H(B)_{s−1}) ⋯ P(H(B)_0)]₀₁` (Eq. (60), `Sec2.Fmap`) and the four-scale
combination `𝒢(B) = (12 𝓕(B) − 𝓕(2B) − 𝓕((1+i)B) − 𝓕((1−i)B))/16` (Eq. (68), `Sec2.Gmap`) are
computed on explicit Gaussian dyadic numerators in the counted monad. A matrix `B` on a ranked
index `β` is kept as numerators `X` at an exponent `e` (`RepX e X B`, `Algo/XRep.lean`).

**Colourings as data.** A colouring `γ : β → Col h` is given by its table on the ranks,
`gt : Fin |β| → Col h`, with `ColRep gt γ : gt (rk b) = γ b`; colours stay `h`-bit strings. The
colour of a cell is tested bit by bit (`colEqC`: an exclusive or and a comparison per bit), and
`cpartC gt t` keeps the cells of colour `t` (`RepX.cpart`: the colour part `cpart γ t`).

**Executed maps and their exponents** (input `B` at exponent `e`; exponents are never read from
the data):

* `hdD`: the dilation `H(B)` on `β ⊕ β` (grade zero first) at exponent `e` (`RepX.Hd`); the table
  of both grades is the concatenation `catC gt gt` (`ColRep.gcol`); `blk01D`: the `01` block
  (`RepX.blk01`);
* `ppC`: `P(Y) = (1 + iY)(1 − Y²/2)` with two products, at exponent `3e + 1` (`RepX.Pp`; `Y²/2` is
  `Y²` read at exponent `2e + 1`);
* `oProdC`: the ordered product `P(Y_{s−1}) ⋯ P(Y_0)`, a loop over the counted colour list
  `colListC h = colList h` in that order, the first colour leftmost, at exponent `2^h (3e + 1)`,
  the sum of the exponents of its `2^h` factors (`RepX.oProd`);
* `fmapC`: `𝓕(B)` at exponent `eF h e = 2^h (3e + 1)` (`RepX.Fmap`);
* `gmapC`: `𝒢(B)` at exponent `eG h e = 2^h (3e + 1) + 4`, the division by `16` being an exponent
  change (`RepX.Gmap`).

**Widths** (`Bnd`; input numerators below `2^w`, order `n`): `P(Y)` below `2^{wPp}`,
`wPp m e w = 3 max(w, e + 1) + 2⌈log₂ m⌉ + 4`; a product of `N` factors below `2^{wOL}`,
`wOL = N (wPp + 1 + ⌈log₂ m⌉) + 1`; `𝓕(B)` below `2^{wF}` (`wOL` at order `2n` with `N = 2^h`);
`𝒢(B)` below `2^{wG}`, `wG = wF(w + 1) + 7` (`bnd_gmapC`).

**Costs.** Let `mB m Z = m (m (8 m cB(Z) + 1) + 1)` bound one product of order `m`
(`mulD_cost_le`) and `aB m Z = m (m (2 cB(Z) + 1) + 1)` one entrywise operation, all numerators
below `2^Z`. Then `ppC` costs at most `2 mB + 3 aB`, the ordered product at most
`2^h (3 mB + 4 aB + 5) + 5 aB` and `𝓕(B)` at most `2^h (3 mB + 4 aB + 5) + 11 aB`. **`𝒢(B)` costs at
most `2^h (12 mB + 16 aB + 20) + 51 aB` at order `2n`** for `Z ≥ wG` and `h ≤ Z`
(`gmapC_cost_le`); these are the `12 s` products of the four maps `𝓕`.
-/

open Matrix
open scoped BigOperators

namespace Graded

namespace Algo

namespace X

open Exec
open Sec2 hiding cB

/-! ### Entrywise operations -/

section Entrywise

variable {m n : ℕ}

/-- **A counted zero matrix**: one operation per cell. -/
def zeroD (m n : ℕ) : Cnt (DM m n) := tab2C m n fun _ _ => pure (0, 0)

lemma zeroD_val (m n : ℕ) : (zeroD m n).val = fun _ _ => (0, 0) := by
  simp [zeroD]

@[simp] lemma toC_zeroD (e m n : ℕ) : toC e (zeroD m n).val = 0 := by
  ext i j; simp [zeroD_val, gdv]

lemma bnd_zeroD (w m n : ℕ) : Bnd w (zeroD m n).val := fun i j => by
  simp only [zeroD_val, abs_zero]
  exact ⟨pow_pos two_pos w, pow_pos two_pos w⟩

lemma zeroD_cost_le (m n : ℕ) : (zeroD m n).cost ≤ m * (n + 1) := by
  have := tab2C_cost_le (m := m) (n := n) (B := 0)
    (fun (_ : Fin m) (_ : Fin n) => (pure (0, 0) : Cnt (ℤ × ℤ))) fun _ _ => le_refl _
  simpa [zeroD] using this

/-- **A counted multiplication by `i`**: `(a + b i) i = −b + a i`, one negation per entry. -/
def mulID (X : DM m n) : Cnt (DM m n) :=
  tab2C m n fun i j => do
    let b ← negZ (X i j).2
    pure (b, (X i j).1)

/-- **A counted multiplication by `−i`**: `(a + b i)(−i) = b − a i`, one negation per entry. -/
def mulNID (X : DM m n) : Cnt (DM m n) :=
  tab2C m n fun i j => do
    let a ← negZ (X i j).1
    pure ((X i j).2, a)

/-- **A counted multiplication by `1 + i`**: `(a + b i)(1 + i) = (a − b) + (a + b) i`. -/
def mulPID (X : DM m n) : Cnt (DM m n) :=
  tab2C m n fun i j => do
    let a ← subZ (X i j).1 (X i j).2
    let b ← addZ (X i j).1 (X i j).2
    pure (a, b)

/-- **A counted multiplication by `1 − i`**: `(a + b i)(1 − i) = (a + b) + (b − a) i`. -/
def mulMID (X : DM m n) : Cnt (DM m n) :=
  tab2C m n fun i j => do
    let a ← addZ (X i j).1 (X i j).2
    let b ← subZ (X i j).2 (X i j).1
    pure (a, b)

/-- **A counted multiplication by an integer** `c`: two products per entry. -/
def smulZD (c : ℤ) (X : DM m n) : Cnt (DM m n) :=
  tab2C m n fun i j => do
    let a ← mulZ c (X i j).1
    let b ← mulZ c (X i j).2
    pure (a, b)

lemma mulID_val (X : DM m n) : (mulID X).val = fun i j => (-(X i j).2, (X i j).1) := by
  simp [mulID]

lemma mulNID_val (X : DM m n) : (mulNID X).val = fun i j => ((X i j).2, -(X i j).1) := by
  simp [mulNID]

lemma mulPID_val (X : DM m n) :
    (mulPID X).val = fun i j => ((X i j).1 - (X i j).2, (X i j).1 + (X i j).2) := by
  simp [mulPID]

lemma mulMID_val (X : DM m n) :
    (mulMID X).val = fun i j => ((X i j).1 + (X i j).2, (X i j).2 - (X i j).1) := by
  simp [mulMID]

lemma smulZD_val (c : ℤ) (X : DM m n) :
    (smulZD c X).val = fun i j => (c * (X i j).1, c * (X i j).2) := by
  simp [smulZD]

@[simp] lemma toC_mulID (e : ℕ) (X : DM m n) : toC e (mulID X).val = Complex.I • toC e X := by
  ext i j
  simp only [mulID_val, toC_apply, Matrix.smul_apply, smul_eq_mul, gdv]
  rw [← mul_div_assoc]
  congr 1
  push_cast
  linear_combination (-((X i j).2 : ℂ)) * Complex.I_sq

@[simp] lemma toC_mulNID (e : ℕ) (X : DM m n) :
    toC e (mulNID X).val = (-Complex.I) • toC e X := by
  ext i j
  simp only [mulNID_val, toC_apply, Matrix.smul_apply, smul_eq_mul, gdv]
  rw [← mul_div_assoc]
  congr 1
  push_cast
  linear_combination ((X i j).2 : ℂ) * Complex.I_sq

@[simp] lemma toC_mulPID (e : ℕ) (X : DM m n) :
    toC e (mulPID X).val = (1 + Complex.I) • toC e X := by
  ext i j
  simp only [mulPID_val, toC_apply, Matrix.smul_apply, smul_eq_mul, gdv]
  rw [← mul_div_assoc]
  congr 1
  push_cast
  linear_combination (-((X i j).2 : ℂ)) * Complex.I_sq

@[simp] lemma toC_mulMID (e : ℕ) (X : DM m n) :
    toC e (mulMID X).val = (1 - Complex.I) • toC e X := by
  ext i j
  simp only [mulMID_val, toC_apply, Matrix.smul_apply, smul_eq_mul, gdv]
  rw [← mul_div_assoc]
  congr 1
  push_cast
  linear_combination ((X i j).2 : ℂ) * Complex.I_sq

@[simp] lemma toC_smulZD (e : ℕ) (c : ℤ) (X : DM m n) :
    toC e (smulZD c X).val = (c : ℂ) • toC e X := by
  ext i j
  simp only [smulZD_val, toC_apply, Matrix.smul_apply, smul_eq_mul, gdv]
  rw [← mul_div_assoc]
  congr 1
  push_cast
  ring

lemma bnd_mulID {w : ℕ} {X : DM m n} (hX : Bnd w X) : Bnd w (mulID X).val := fun i j => by
  rw [mulID_val]; simp only [abs_neg]; exact ⟨(hX i j).2, (hX i j).1⟩

lemma bnd_mulNID {w : ℕ} {X : DM m n} (hX : Bnd w X) : Bnd w (mulNID X).val := fun i j => by
  rw [mulNID_val]; simp only [abs_neg]; exact ⟨(hX i j).2, (hX i j).1⟩

lemma bnd_mulPID {w : ℕ} {X : DM m n} (hX : Bnd w X) : Bnd (w + 1) (mulPID X).val :=
  fun i j => by
    rw [mulPID_val]
    have h1 := abs_sub_lt (hX i j).1 (hX i j).2
    have h2 := GD.abs_add_lt (hX i j).1 (hX i j).2
    rw [max_self] at h1 h2
    exact ⟨h1, h2⟩

lemma bnd_mulMID {w : ℕ} {X : DM m n} (hX : Bnd w X) : Bnd (w + 1) (mulMID X).val :=
  fun i j => by
    rw [mulMID_val]
    have h1 := GD.abs_add_lt (hX i j).1 (hX i j).2
    have h2 := abs_sub_lt (hX i j).2 (hX i j).1
    rw [max_self] at h1 h2
    exact ⟨h1, h2⟩

lemma bnd_smulZD {c : ℤ} {k w : ℕ} (hc : |c| < 2 ^ k) {X : DM m n} (hX : Bnd w X) :
    Bnd (k + w) (smulZD c X).val := fun i j => by
  rw [smulZD_val]
  exact ⟨abs_mul_lt hc (hX i j).1, abs_mul_lt hc (hX i j).2⟩

lemma mulID_cost_le {w : ℕ} {X : DM m n} (hX : Bnd w X) :
    (mulID X).cost ≤ m * (n * (cB w + 1) + 1) :=
  tab2C_cost_le _ fun i j => by
    simp only [cost_bind, negZ_cost, cost_pure, add_zero]
    exact cZ0_le (hX i j).2

lemma mulNID_cost_le {w : ℕ} {X : DM m n} (hX : Bnd w X) :
    (mulNID X).cost ≤ m * (n * (cB w + 1) + 1) :=
  tab2C_cost_le _ fun i j => by
    simp only [cost_bind, negZ_cost, cost_pure, add_zero]
    exact cZ0_le (hX i j).1

lemma mulPID_cost_le {w : ℕ} {X : DM m n} (hX : Bnd w X) :
    (mulPID X).cost ≤ m * (n * (2 * cB w + 1) + 1) :=
  tab2C_cost_le _ fun i j => by
    simp only [cost_bind, subZ_cost, addZ_cost, cost_pure, add_zero]
    have h1 := cZ_le (hX i j).1 (hX i j).2
    omega

lemma mulMID_cost_le {w : ℕ} {X : DM m n} (hX : Bnd w X) :
    (mulMID X).cost ≤ m * (n * (2 * cB w + 1) + 1) :=
  tab2C_cost_le _ fun i j => by
    simp only [cost_bind, subZ_cost, addZ_cost, cost_pure, add_zero]
    have h1 := cZ_le (hX i j).1 (hX i j).2
    have h2 := cZ_le (hX i j).2 (hX i j).1
    omega

lemma smulZD_cost_le {c : ℤ} {k w : ℕ} (hc : |c| < 2 ^ k) {X : DM m n} (hX : Bnd w X) :
    (smulZD c X).cost ≤ m * (n * (2 * cB (max k w) + 1) + 1) :=
  tab2C_cost_le _ fun i j => by
    simp only [cost_bind, mulZ_cost, cost_pure, add_zero]
    have h1 := cZ_le (abs_lt_max_left w hc) (abs_lt_max_right k (hX i j).1)
    have h2 := cZ_le (abs_lt_max_left w hc) (abs_lt_max_right k (hX i j).2)
    omega

end Entrywise

/-! ### Representations on a ranked index -/

section Rep

variable {ι : Type} [Rk ι]

lemma RepX.congr_exp {e e' : ℕ} (h : e = e') {X : DM (Rk.card ι) (Rk.card ι)}
    {A : Matrix ι ι ℂ} (hX : RepX e X A) : RepX e' X A := h ▸ hX

lemma RepX.congr_mat {e : ℕ} {X : DM (Rk.card ι) (Rk.card ι)} {A B : Matrix ι ι ℂ}
    (h : A = B) (hX : RepX e X A) : RepX e X B := h ▸ hX

lemma RepX.mulI {e : ℕ} {X : DM (Rk.card ι) (Rk.card ι)} {A : Matrix ι ι ℂ}
    (hX : RepX e X A) : RepX e (mulID X).val (Complex.I • A) := by
  intro i j; rw [toC_mulID, Matrix.smul_apply, Matrix.smul_apply, hX i j]

lemma RepX.mulNI {e : ℕ} {X : DM (Rk.card ι) (Rk.card ι)} {A : Matrix ι ι ℂ}
    (hX : RepX e X A) : RepX e (mulNID X).val ((-Complex.I) • A) := by
  intro i j; rw [toC_mulNID, Matrix.smul_apply, Matrix.smul_apply, hX i j]

lemma RepX.mulPI {e : ℕ} {X : DM (Rk.card ι) (Rk.card ι)} {A : Matrix ι ι ℂ}
    (hX : RepX e X A) : RepX e (mulPID X).val ((1 + Complex.I) • A) := by
  intro i j; rw [toC_mulPID, Matrix.smul_apply, Matrix.smul_apply, hX i j]

lemma RepX.mulMI {e : ℕ} {X : DM (Rk.card ι) (Rk.card ι)} {A : Matrix ι ι ℂ}
    (hX : RepX e X A) : RepX e (mulMID X).val ((1 - Complex.I) • A) := by
  intro i j; rw [toC_mulMID, Matrix.smul_apply, Matrix.smul_apply, hX i j]

lemma RepX.smulZ {e : ℕ} (c : ℤ) {X : DM (Rk.card ι) (Rk.card ι)} {A : Matrix ι ι ℂ}
    (hX : RepX e X A) : RepX e (smulZD c X).val ((c : ℂ) • A) := by
  intro i j; rw [toC_smulZD, Matrix.smul_apply, Matrix.smul_apply, hX i j]

lemma RepX.ct {e : ℕ} {X : DM (Rk.card ι) (Rk.card ι)} {A : Matrix ι ι ℂ}
    (hX : RepX e X A) : RepX e (ctD X).val Aᴴ := by
  intro i j
  rw [toC_ctD, Matrix.conjTranspose_apply, Matrix.conjTranspose_apply, hX j i]

lemma repX_zeroD (e : ℕ) : RepX (ι := ι) e (zeroD (Rk.card ι) (Rk.card ι)).val 0 := by
  intro i j; rw [toC_zeroD]; rfl

/-- **The product of represented matrices** is represented by the counted product, at the sum of
the exponents. -/
lemma RepX.mul [Fintype ι] {e e' : ℕ} {X Y : DM (Rk.card ι) (Rk.card ι)} {A B : Matrix ι ι ℂ}
    (hX : RepX e X A) (hY : RepX e' Y B) : RepX (e + e') (mulD X Y).val (A * B) := by
  intro i j
  rw [toC_mulD, Matrix.mul_apply, Matrix.mul_apply, ← Equiv.sum_comp (Rk.eqv ι)]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [show (Rk.eqv ι) k = Rk.rk k from rfl, hX i k, hY k j]

/-- The counted identity represents the identity at exponent `0`. -/
lemma repX_oneD [DecidableEq ι] : RepX (ι := ι) 0 (oneD (Rk.card ι)).val 1 := by
  intro i j
  rw [toC_oneD, Matrix.one_apply, Matrix.one_apply]
  by_cases h : i = j
  · subst h; simp
  · rw [if_neg (fun h' => h (Rk.rk_injective h')), if_neg h]

end Rep

/-! ### Colourings as data and colour parts -/

section Colour

/-- **A colouring given by its table on the ranks**: the index of rank `r` has colour `gt r`. -/
def ColRep {ι : Type} [Rk ι] {h : ℕ} (gt : Fin (Rk.card ι) → Col h) (γ : ι → Col h) : Prop :=
  ∀ i, gt (Rk.rk i) = γ i

/-- One bit of the colour test: an exclusive or and a comparison of bits (two operations). -/
def bitEqC (a b c : Bool) : Cnt Bool := ⟨decide (xor a b = c), 2⟩

/-- **The counted colour test** `x + y = t` of `h`-bit colours, bit by bit, stopping at the first
differing bit. -/
def colEqC {h : ℕ} (x y t : Col h) : Cnt Bool := allC h fun b => bitEqC (x b) (y b) (t b)

lemma colEqC_val {h : ℕ} (x y t : Col h) : (colEqC x y t).val = decide (cxor x y = t) := by
  rw [colEqC, allC_val, decide_eq_decide]
  constructor
  · intro H
    funext b
    have := H b
    simpa [bitEqC] using this
  · rintro rfl b
    simp [bitEqC]

lemma colEqC_cost_le {h : ℕ} (x y t : Col h) : (colEqC x y t).cost ≤ 2 * h := by
  refine (allC_cost_le h _).trans ?_
  simp [bitEqC, mul_comm]

/-- **The counted colour part** `M_t` (Section 4.1): the entries of the cells of colour `t` of the
colouring with table `gt`, the others zero. -/
def cpartC {n h : ℕ} (gt : Fin n → Col h) (t : Col h) (X : DM n n) : Cnt (DM n n) :=
  tab2C n n fun i j => do
    let c ← colEqC (gt i) (gt j) t
    pure (if c then X i j else (0, 0))

lemma cpartC_val {n h : ℕ} (gt : Fin n → Col h) (t : Col h) (X : DM n n) :
    (cpartC gt t X).val = fun i j => if cxor (gt i) (gt j) = t then X i j else (0, 0) := by
  funext i j
  simp only [cpartC, tab2C_val, val_bind, colEqC_val, val_pure, decide_eq_true_eq]

lemma bnd_cpartC {n h w : ℕ} (gt : Fin n → Col h) (t : Col h) {X : DM n n} (hX : Bnd w X) :
    Bnd w (cpartC gt t X).val := fun i j => by
  rw [cpartC_val]
  dsimp only
  split_ifs
  · exact hX i j
  · simp only [abs_zero]; exact ⟨pow_pos two_pos w, pow_pos two_pos w⟩

lemma cpartC_cost_le {n h : ℕ} (gt : Fin n → Col h) (t : Col h) (X : DM n n) :
    (cpartC gt t X).cost ≤ n * (n * (2 * h + 1) + 1) :=
  tab2C_cost_le _ fun i j => by
    simp only [cost_bind, cost_pure, add_zero]
    exact colEqC_cost_le _ _ _

variable {ι : Type} [Rk ι] [Fintype ι] [DecidableEq ι]

/-- **The colour part is represented by the counted colour part.** -/
lemma RepX.cpart {e h : ℕ} {gt : Fin (Rk.card ι) → Col h} {γ : ι → Col h} (hg : ColRep gt γ)
    (t : Col h) {X : DM (Rk.card ι) (Rk.card ι)} {A : Matrix ι ι ℂ} (hX : RepX e X A) :
    RepX e (cpartC gt t X).val (Sec2.cpart γ t A) := by
  intro i j
  rw [cpartC_val, toC_apply, cpart_apply, hg i, hg j]
  split_ifs
  · exact hX i j
  · simp [gdv]

end Colour

/-! ### The dilation and the `01` block -/

section Dilation

variable {n : ℕ}

/-- **The counted dilation** `H(B) = [[0, B], [B†, 0]]` over `Fin n ⊕ Fin n` (in the order of the
ranks of `β ⊕ β`: grade zero first). -/
def hdD (X : DM n n) : Cnt (DM (n + n) (n + n)) := do
  let Z ← zeroD n n
  let Xt ← ctD X
  blocksD Z X Xt Z

/-- **The counted `01` block**: rows of grade zero, columns of grade one. -/
def blk01D (X : DM (n + n) (n + n)) : Cnt (DM n n) := subMD (Fin.castAdd n) (Fin.natAdd n) X

lemma bnd_hdD {w : ℕ} {X : DM n n} (hX : Bnd w X) : Bnd w (hdD X).val := by
  simp only [hdD, val_bind]
  exact bnd_blocksD (bnd_zeroD w n n) hX (bnd_ctD hX) (bnd_zeroD w n n)

lemma bnd_blk01D {w : ℕ} {X : DM (n + n) (n + n)} (hX : Bnd w X) : Bnd w (blk01D X).val :=
  bnd_subMD _ _ hX

lemma hdD_cost_le {w : ℕ} {X : DM n n} (hX : Bnd w X) :
    (hdD X).cost ≤ 2 * (n * (n * (cB w + 1) + 1)) + (n + n) * (n + n + 2) := by
  simp only [hdD, cost_bind, blocksD_cost]
  have h1 := zeroD_cost_le n n
  have h2 := ctD_cost_le hX
  have h3 : n * (n + 1) ≤ n * (n * (cB w + 1) + 1) := by
    have := one_le_cB w
    gcongr
    nlinarith
  omega

lemma blk01D_cost_le (X : DM (n + n) (n + n)) : (blk01D X).cost ≤ n * (n + 1) :=
  subMD_cost_le _ _ X

variable {β : Type} [Rk β]

lemma rk_inl_eq (a : β) :
    (Rk.rk (Sum.inl a : β ⊕ β) : Fin (Rk.card (β ⊕ β))) = Fin.castAdd (Rk.card β) (Rk.rk a) :=
  rfl

lemma rk_inr_eq (a : β) :
    (Rk.rk (Sum.inr a : β ⊕ β) : Fin (Rk.card (β ⊕ β))) = Fin.natAdd (Rk.card β) (Rk.rk a) :=
  rfl

/-- **The dilation is represented by the counted dilation.** -/
lemma RepX.Hd {e : ℕ} {X : DM (Rk.card β) (Rk.card β)} {A : Matrix β β ℂ} (hX : RepX e X A) :
    RepX (ι := β ⊕ β) e (hdD X).val (Sec2.Hd A) := by
  intro i j
  have hct := hX.ct
  rcases i with a | a <;> rcases j with b | b <;>
    simp only [hdD, val_bind, toC_apply, blocksD_val, rk_inl_eq, rk_inr_eq, Fin.append_left,
      Fin.append_right, Sec2.Hd, Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂,
      Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂, zeroD_val, Matrix.zero_apply]
  · simp [gdv]
  · exact hX a b
  · exact hct a b
  · simp [gdv]

/-- **The colouring of both grades** (`gcol`) has the concatenated table. -/
lemma ColRep.gcol {h : ℕ} {gt : Fin (Rk.card β) → Col h} {γ : β → Col h} (hg : ColRep gt γ) :
    ColRep (ι := β ⊕ β) (Fin.append gt gt) (gcol γ) := by
  intro i
  rcases i with a | a
  · rw [rk_inl_eq, Fin.append_left]; exact hg a
  · rw [rk_inr_eq, Fin.append_right]; exact hg a

variable [Fintype β] [DecidableEq β]

/-- **The `01` block is represented by the counted `01` block.** -/
lemma RepX.blk01 {e : ℕ} {X : DM (Rk.card β + Rk.card β) (Rk.card β + Rk.card β)}
    {M : Matrix (β ⊕ β) (β ⊕ β) ℂ} (hX : RepX (ι := β ⊕ β) e X M) :
    RepX e (blk01D X).val (Sec2.blk01 M) := by
  intro a b
  rw [blk01D, toC_subMD, Matrix.submatrix_apply, blk01_apply]
  exact hX (Sum.inl a) (Sum.inr b)

end Dilation

/-! ### The polynomial `P` -/

section Pp

variable {m : ℕ}

/-- **The counted polynomial** `P(Y) = (1 + iY)(1 − Y²/2)` of Eq. (58) for `Y` at exponent `e`,
with the identity at the exponents `e` and `2e + 1` given (`I₁`, `I₂`): two products; the result is
at exponent `3e + 1` (`Y²/2` is `Y²` read at exponent `2e + 1`). -/
def ppC (I₁ I₂ X : DM m m) : Cnt (DM m m) := do
  let Z ← mulD X X
  let R ← subD I₂ Z
  let iX ← mulID X
  let L ← addD I₁ iX
  mulD L R

/-- The identity at exponent `e`: the counted identity, shifted by `e` places. -/
def oneAtD (m e : ℕ) : Cnt (DM m m) := do
  let I ← oneD m
  alignD 0 e I

lemma bnd_oneAtD (m e : ℕ) : Bnd (e + 1) (oneAtD m e).val := by
  simp only [oneAtD, val_bind]
  have := bnd_alignD 0 e (bnd_oneD m)
  rw [Nat.sub_zero] at this
  exact this.mono (by omega)

lemma oneAtD_cost_le (m e : ℕ) :
    (oneAtD m e).cost ≤ m * (m * (cN m m + 1) + 1) + m * (m * (2 * cB (e + 2) + 1) + 1) := by
  simp only [oneAtD, cost_bind]
  have h1 := oneD_cost_le m
  have h2 := alignD_cost_le 0 e (bnd_oneD m)
  rw [Nat.sub_zero, show 1 + e + 1 = e + 2 by ring] at h2
  omega

variable {ι : Type} [Rk ι] [DecidableEq ι]

lemma repX_oneAtD (e : ℕ) : RepX (ι := ι) e (oneAtD (Rk.card ι) e).val 1 := by
  simp only [oneAtD, val_bind]
  exact repX_oneD.align (Nat.zero_le e)

variable [Fintype ι]

/-- **`P(Y)` is represented by the counted polynomial**, at exponent `3e + 1`. -/
lemma RepX.Pp {e : ℕ} {I₁ I₂ X : DM (Rk.card ι) (Rk.card ι)} (h₁ : RepX e I₁ 1)
    (h₂ : RepX (2 * e + 1) I₂ 1) {A : Matrix ι ι ℂ} (hX : RepX e X A) :
    RepX (3 * e + 1) (ppC I₁ I₂ X).val (Sec2.Pp A) := by
  have hZ : RepX (2 * e + 1) (mulD X X).val (((2 : ℂ) ^ 1)⁻¹ • (A * A)) :=
    ((hX.mul hX).exp 1).congr_exp (by ring)
  have hR := h₂.sub hZ
  have hL := h₁.add hX.mulI
  have hP := hL.mul hR
  have e1 : ((2 : ℂ) ^ 1)⁻¹ = 1 / 2 := by norm_num
  rw [e1] at hP
  exact hP.congr_exp (by ring)

end Pp

/-! ### The ordered product over the colours -/

section OProd

/-- **The counted colour list** `colList h` (binary values `2^h − 1, …, 1, 0`): one operation per
colour produced and per concatenated cell. -/
def colListC : (h : ℕ) → Cnt (List (Col h))
  | 0 => pure [fun i => i.elim0]
  | h + 1 => do
    let l ← colListC h
    let a ← Gen.mapC (fun t => pure (csnoc t true)) l
    let b ← Gen.mapC (fun t => pure (csnoc t false)) l
    Gen.appendC a b

lemma colListC_val : ∀ h, (colListC h).val = colList h
  | 0 => rfl
  | h + 1 => by
    simp only [colListC, val_bind, Gen.mapC_val, val_pure, Gen.appendC_val, colListC_val h,
      colList]

lemma mapC_pure_cost {α β : Type} (f : α → β) (l : List α) :
    (Gen.mapC (fun a => (pure (f a) : Cnt β)) l).cost = l.length := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    simp only [Gen.mapC, cost_bind, cost_pure, cost_tick, ih, List.length_cons]
    ring

lemma colListC_cost_le : ∀ h, (colListC h).cost ≤ 4 * 2 ^ h
  | 0 => by simp [colListC]
  | h + 1 => by
    have ih := colListC_cost_le h
    simp only [colListC, cost_bind, mapC_pure_cost, Gen.appendC_cost, Gen.mapC_val, val_pure,
      List.length_map, colListC_val, colList_length', pow_succ]
    have : 1 ≤ 2 ^ h := Nat.one_le_two_pow
    omega

/-- **The counted ordered product** over a list of colours `t₁, …, t_N`: `P(Y_{t₁}) ⋯ P(Y_{t_N})`
(the first colour leftmost; the empty product is the identity), one step of the loop per colour;
`I₁`, `I₂` are the identity at the exponents `e`, `2e + 1`. -/
def oProdL {m h : ℕ} (gt : Fin m → Col h) (I₁ I₂ X : DM m m) : List (Col h) → Cnt (DM m m)
  | [] => oneD m
  | t :: ts => do
    let Xt ← cpartC gt t X
    let P ← ppC I₁ I₂ Xt
    let Q ← oProdL gt I₁ I₂ X ts
    tick 1
    mulD P Q

/-- **The counted ordered product** `P(Y_{s−1}) ⋯ P(Y_0)` (Eq. (60)) of `Y` at exponent `e` over the
`s = 2^h` colours of the table `gt`, in the order of `colList h`. -/
def oProdC {m h : ℕ} (gt : Fin m → Col h) (e : ℕ) (X : DM m m) : Cnt (DM m m) := do
  let I₁ ← oneAtD m e
  let I₂ ← oneAtD m (2 * e + 1)
  let l ← colListC h
  oProdL gt I₁ I₂ X l

variable {ι : Type} [Rk ι] [Fintype ι] [DecidableEq ι]

/-- The ordered product over a list of colours: `N` factors at exponent `3e + 1`. -/
theorem RepX.oProdL {e h : ℕ} {gt : Fin (Rk.card ι) → Col h} {γ : ι → Col h}
    (hg : ColRep gt γ) {I₁ I₂ X : DM (Rk.card ι) (Rk.card ι)} (h₁ : RepX e I₁ 1)
    (h₂ : RepX (2 * e + 1) I₂ 1) {A : Matrix ι ι ℂ} (hX : RepX e X A) :
    ∀ ts : List (Col h), RepX (ts.length * (3 * e + 1)) (oProdL gt I₁ I₂ X ts).val
      ((ts.map fun t => Sec2.Pp (Sec2.cpart γ t A)).prod)
  | [] => by
    simp only [List.length_nil, zero_mul, List.map_nil, List.prod_nil]
    exact repX_oneD
  | t :: ts => by
    have hP := RepX.Pp h₁ h₂ (hX.cpart hg t)
    have hQ := RepX.oProdL hg h₁ h₂ hX ts
    have hPQ := hP.mul hQ
    simp only [Graded.Algo.X.oProdL, val_bind, List.map_cons, List.prod_cons, List.length_cons]
    exact hPQ.congr_exp (by ring)

/-- **The ordered product is represented by the counted ordered product**, at exponent
`2^h (3e + 1)` (the `2^h` factors `P(Y_t)` at exponent `3e + 1` each). -/
theorem RepX.oProd {e h : ℕ} {gt : Fin (Rk.card ι) → Col h} {γ : ι → Col h}
    (hg : ColRep gt γ) {X : DM (Rk.card ι) (Rk.card ι)} {A : Matrix ι ι ℂ} (hX : RepX e X A) :
    RepX (2 ^ h * (3 * e + 1)) (oProdC gt e X).val (Sec2.oProd h γ A) := by
  have := RepX.oProdL hg (repX_oneAtD e) (repX_oneAtD (2 * e + 1)) hX (colList h)
  rw [colList_length'] at this
  simp only [oProdC, val_bind, colListC_val]
  exact this

end OProd

/-! ### The graded map `𝓕` and the four-scale map `𝒢` -/

section Maps

/-- **The counted graded map** `𝓕(B) = −i [P(H(B)_{s−1}) ⋯ P(H(B)_0)]₀₁` (Eq. (60)) of `B` at
exponent `e`, colouring table `gt`: the dilation, the table of both grades, the ordered product
over the colours, the `01` block, the factor `−i`. -/
def fmapC {n h : ℕ} (gt : Fin n → Col h) (e : ℕ) (X : DM n n) : Cnt (DM n n) := do
  let Y ← hdD X
  let g₂ ← catC gt gt
  let O ← oProdC g₂ e Y
  let B ← blk01D O
  mulNID B

/-- **The counted four-scale map** `𝒢(B) = (12 𝓕(B) − 𝓕(2B) − 𝓕((1+i)B) − 𝓕((1−i)B))/16`
(Eq. (68)) of `B` at exponent `e`; the division by `16` is the exponent change `+4`. -/
def gmapC {n h : ℕ} (gt : Fin n → Col h) (e : ℕ) (X : DM n n) : Cnt (DM n n) := do
  let F₁ ← fmapC gt e X
  let X₂ ← shlD 1 X
  let F₂ ← fmapC gt e X₂
  let X₃ ← mulPID X
  let F₃ ← fmapC gt e X₃
  let X₄ ← mulMID X
  let F₄ ← fmapC gt e X₄
  let T ← smulZD 12 F₁
  let S₁ ← subD T F₂
  let S₂ ← subD S₁ F₃
  subD S₂ F₄

/-- The exponent of `𝓕(B)` for `B` at exponent `e`: `s (3e + 1)` (the degree `3s`). -/
def eF (h e : ℕ) : ℕ := 2 ^ h * (3 * e + 1)

/-- The exponent of `𝒢(B)` for `B` at exponent `e`: `s (3e + 1) + 4`. -/
def eG (h e : ℕ) : ℕ := eF h e + 4

variable {β : Type} [Rk β] [Fintype β] [DecidableEq β]

/-- **`𝓕(B)` is represented by the counted graded map**, at exponent `eF h e = 2^h (3e + 1)`. -/
theorem RepX.Fmap {e h : ℕ} {gt : Fin (Rk.card β) → Col h} {γ : β → Col h} (hg : ColRep gt γ)
    {X : DM (Rk.card β) (Rk.card β)} {A : Matrix β β ℂ} (hX : RepX e X A) :
    RepX (eF h e) (fmapC gt e X).val (Sec2.Fmap γ A) := by
  have hg₂ : ColRep (ι := β ⊕ β) (catC gt gt).val (gcol γ) := by
    rw [catC_val]; exact hg.gcol
  have hO := RepX.oProd hg₂ hX.Hd
  have hF := hO.blk01.mulNI
  simp only [fmapC, val_bind]
  exact hF

/-- **`𝒢(B)` is represented by the counted four-scale map**, at exponent
`eG h e = 2^h (3e + 1) + 4`. -/
theorem RepX.Gmap {e h : ℕ} {gt : Fin (Rk.card β) → Col h} {γ : β → Col h} (hg : ColRep gt γ)
    {X : DM (Rk.card β) (Rk.card β)} {A : Matrix β β ℂ} (hX : RepX e X A) :
    RepX (eG h e) (gmapC gt e X).val (Sec2.Gmap γ A) := by
  have h₁ := RepX.Fmap hg hX
  have h₂ := RepX.Fmap hg ((hX.shl 1).congr_mat (by rw [pow_one]))
  have h₃ := RepX.Fmap hg hX.mulPI
  have h₄ := RepX.Fmap hg hX.mulMI
  have hT := (h₁.smulZ 12).congr_mat (by push_cast; rfl)
  have hS := ((hT.sub h₂).sub h₃).sub h₄
  have hG := hS.exp 4
  have e1 : ((2 : ℂ) ^ 4)⁻¹ = 1 / 16 := by norm_num
  rw [e1] at hG
  simp only [gmapC, val_bind]
  exact hG

end Maps

/-! ### Widths -/

section Widths

/-- The width of `P(Y)` for `Y` of order `m`, width `w` at exponent `e`. -/
def wPp (m e w : ℕ) : ℕ := 3 * max w (e + 1) + 2 * Nat.clog 2 m + 4

/-- The width of a product of `N` factors `P(Y_t)` of order `m`. -/
def wOL (m e w N : ℕ) : ℕ := N * (wPp m e w + 1 + Nat.clog 2 m) + 1

/-- The width of `𝓕(B)` for `B` of order `n`, width `w` at exponent `e`, `2^h` colours. -/
def wF (n h e w : ℕ) : ℕ := wOL (n + n) e w (2 ^ h)

/-- The width of `𝒢(B)` for `B` of order `n`, width `w` at exponent `e`, `2^h` colours. -/
def wG (n h e w : ℕ) : ℕ := wF n h e (w + 1) + 7

lemma wPp_mono {m e w w' : ℕ} (h : w ≤ w') : wPp m e w ≤ wPp m e w' := by
  unfold wPp; omega

lemma wOL_mono {m e w w' N : ℕ} (h : w ≤ w') : wOL m e w N ≤ wOL m e w' N := by
  unfold wOL
  have := wPp_mono (m := m) (e := e) h
  gcongr

lemma wOL_mono_N {m e w N N' : ℕ} (h : N ≤ N') : wOL m e w N ≤ wOL m e w N' := by
  unfold wOL; gcongr

lemma wPp_le_wOL {m e w N : ℕ} (hN : 1 ≤ N) : wPp m e w + 1 + Nat.clog 2 m ≤ wOL m e w N := by
  unfold wOL
  have : wPp m e w + 1 + Nat.clog 2 m ≤ N * (wPp m e w + 1 + Nat.clog 2 m) :=
    Nat.le_mul_of_pos_left _ hN
  omega

lemma wF_mono {n h e w w' : ℕ} (hw : w ≤ w') : wF n h e w ≤ wF n h e w' := wOL_mono hw

lemma wPp_le_wF (n h e w : ℕ) :
    wPp (n + n) e w + 1 + Nat.clog 2 (n + n) ≤ wF n h e w :=
  wPp_le_wOL Nat.one_le_two_pow

variable {m : ℕ}

/-- **Width of `P(Y)`**: `3 max(w, e + 1) + 2 ⌈log₂ m⌉ + 4`. -/
lemma bnd_ppC {e w : ℕ} {I₁ I₂ X : DM m m} (h₁ : Bnd (e + 1) I₁) (h₂ : Bnd (2 * e + 2) I₂)
    (hX : Bnd w X) : Bnd (wPp m e w) (ppC I₁ I₂ X).val := by
  simp only [ppC, val_bind]
  have hR := bnd_subD h₂ (bnd_mulD hX hX)
  have hL := bnd_addD h₁ (bnd_mulID hX)
  exact (bnd_mulD hL hR).mono (by unfold wPp; omega)

/-- **Width of a product of `N` factors** `P(Y_t)`: `N (wPp + 1 + ⌈log₂ m⌉) + 1`. -/
theorem bnd_oProdL {h e w : ℕ} (gt : Fin m → Col h) {I₁ I₂ X : DM m m} (h₁ : Bnd (e + 1) I₁)
    (h₂ : Bnd (2 * e + 2) I₂) (hX : Bnd w X) :
    ∀ ts : List (Col h), Bnd (wOL m e w ts.length) (oProdL gt I₁ I₂ X ts).val
  | [] => by
    simp only [oProdL, List.length_nil, wOL, zero_mul, zero_add]
    exact bnd_oneD m
  | t :: ts => by
    have hP := bnd_ppC h₁ h₂ (bnd_cpartC gt t hX)
    have hQ := bnd_oProdL gt h₁ h₂ hX ts
    simp only [oProdL, val_bind, List.length_cons]
    exact (bnd_mulD hP hQ).mono (by unfold wOL; rw [Nat.succ_mul]; omega)

lemma bnd_oProdC {h e w : ℕ} (gt : Fin m → Col h) {X : DM m m} (hX : Bnd w X) :
    Bnd (wOL m e w (2 ^ h)) (oProdC gt e X).val := by
  have := bnd_oProdL gt (bnd_oneAtD m e) (by simpa using bnd_oneAtD m (2 * e + 1)) hX
    (colList h)
  rw [colList_length'] at this
  simp only [oProdC, val_bind, colListC_val]
  exact this

variable {n : ℕ}

/-- **Width of `𝓕(B)`.** -/
lemma bnd_fmapC {h e w : ℕ} (gt : Fin n → Col h) {X : DM n n} (hX : Bnd w X) :
    Bnd (wF n h e w) (fmapC gt e X).val := by
  simp only [fmapC, val_bind]
  exact bnd_mulNID (bnd_blk01D (bnd_oProdC _ (bnd_hdD hX)))

/-- **Width of `𝒢(B)`**: `wF (w + 1) + 7`. -/
lemma bnd_gmapC {h e w : ℕ} (gt : Fin n → Col h) {X : DM n n} (hX : Bnd w X) :
    Bnd (wG n h e w) (gmapC gt e X).val := by
  simp only [gmapC, val_bind]
  have h₁ := (bnd_fmapC gt (e := e) hX).mono (wF_mono (Nat.le_add_right w 1))
  have h₂ := bnd_fmapC gt (e := e) (bnd_shlD 1 hX)
  have h₃ := bnd_fmapC gt (e := e) (bnd_mulPID hX)
  have h₄ := bnd_fmapC gt (e := e) (bnd_mulMID hX)
  have hT := bnd_smulZD (c := 12) (k := 4) (by norm_num) h₁
  exact (bnd_subD (bnd_subD (bnd_subD hT h₂) h₃) h₄).mono (by unfold wG; omega)

end Widths

/-! ### Costs -/

section Costs

/-- **The cost bound of one product** of order `m` with all numerators below `2^Z`
(`mulD_cost_le`). -/
def mB (m Z : ℕ) : ℕ := m * (m * (8 * m * cB Z + 1) + 1)

/-- **The cost bound of one entrywise operation** of order `m` with all numerators below `2^Z`
(sums, differences, shifts, masks, conjugate transposes, the identity). -/
def aB (m Z : ℕ) : ℕ := m * (m * (2 * cB Z + 1) + 1)

lemma aB_mono {m m' Z Z' : ℕ} (hm : m ≤ m') (hZ : Z ≤ Z') : aB m Z ≤ aB m' Z' := by
  unfold aB; have := cB_mono hZ; gcongr

lemma mB_mono {m m' Z Z' : ℕ} (hm : m ≤ m') (hZ : Z ≤ Z') : mB m Z ≤ mB m' Z' := by
  unfold mB; have := cB_mono hZ; gcongr

lemma le_cB (Z : ℕ) : Z ≤ cB Z := by unfold cB; nlinarith

lemma lt_two_pow_of_clog {m Z : ℕ} (hZ : Nat.clog 2 m + 1 ≤ Z) : m < 2 ^ Z :=
  lt_of_le_of_lt (Nat.le_pow_clog (by norm_num) m)
    (Nat.pow_lt_pow_right (by norm_num) (by omega))

variable {m : ℕ}

lemma mulD_cost_le' {w w' Z : ℕ} {X Y : DM m m} (hX : Bnd w X) (hY : Bnd w' Y)
    (hZ : w + w' + 1 + Nat.clog 2 m ≤ Z) : (mulD X Y).cost ≤ mB m Z :=
  (mulD_cost_le hX hY).trans (by unfold mB; have := cB_mono hZ; gcongr)

lemma addD_cost_le' {w w' Z : ℕ} {X Y : DM m m} (hX : Bnd w X) (hY : Bnd w' Y)
    (hZ : max w w' ≤ Z) : (addD X Y).cost ≤ aB m Z :=
  (addD_cost_le hX hY).trans (by unfold aB; have := cB_mono hZ; gcongr)

lemma subD_cost_le' {w w' Z : ℕ} {X Y : DM m m} (hX : Bnd w X) (hY : Bnd w' Y)
    (hZ : max w w' ≤ Z) : (subD X Y).cost ≤ aB m Z :=
  (subD_cost_le hX hY).trans (by unfold aB; have := cB_mono hZ; gcongr)

lemma shlD_cost_le' {w k Z : ℕ} {X : DM m m} (hX : Bnd w X) (hZ : w + k + 1 ≤ Z) :
    (shlD k X).cost ≤ aB m Z :=
  (shlD_cost_le k hX).trans (by unfold aB; have := cB_mono hZ; gcongr)

lemma mulID_cost_le' {w Z : ℕ} {X : DM m m} (hX : Bnd w X) (hZ : w ≤ Z) :
    (mulID X).cost ≤ aB m Z :=
  (mulID_cost_le hX).trans (by unfold aB; have := cB_mono hZ; gcongr; omega)

lemma mulNID_cost_le' {w Z : ℕ} {X : DM m m} (hX : Bnd w X) (hZ : w ≤ Z) :
    (mulNID X).cost ≤ aB m Z :=
  (mulNID_cost_le hX).trans (by unfold aB; have := cB_mono hZ; gcongr; omega)

lemma mulPID_cost_le' {w Z : ℕ} {X : DM m m} (hX : Bnd w X) (hZ : w ≤ Z) :
    (mulPID X).cost ≤ aB m Z :=
  (mulPID_cost_le hX).trans (by unfold aB; have := cB_mono hZ; gcongr)

lemma mulMID_cost_le' {w Z : ℕ} {X : DM m m} (hX : Bnd w X) (hZ : w ≤ Z) :
    (mulMID X).cost ≤ aB m Z :=
  (mulMID_cost_le hX).trans (by unfold aB; have := cB_mono hZ; gcongr)

lemma smulZD_cost_le' {c : ℤ} {k w Z : ℕ} (hc : |c| < 2 ^ k) {X : DM m m} (hX : Bnd w X)
    (hZ : max k w ≤ Z) : (smulZD c X).cost ≤ aB m Z :=
  (smulZD_cost_le hc hX).trans (by unfold aB; have := cB_mono hZ; gcongr)

lemma ctD_cost_le' {w Z : ℕ} {X : DM m m} (hX : Bnd w X) (hZ : w ≤ Z) :
    (ctD X).cost ≤ aB m Z :=
  (ctD_cost_le hX).trans (by unfold aB; have := cB_mono hZ; gcongr; omega)

lemma oneD_cost_le' {Z : ℕ} (hZ : Nat.clog 2 m + 1 ≤ Z) : (oneD m).cost ≤ aB m Z := by
  refine (oneD_cost_le m).trans ?_
  have h1 : cN m m ≤ cB Z := cN_le_cB (lt_two_pow_of_clog hZ) (lt_two_pow_of_clog hZ)
  unfold aB; gcongr; omega

lemma small_le_aB {m Z : ℕ} : m * (m + 1) ≤ aB m Z := by
  unfold aB
  have := one_le_cB Z
  gcongr
  nlinarith

lemma cpartC_cost_le' {h Z : ℕ} (gt : Fin m → Col h) (t : Col h) (X : DM m m) (hZ : h ≤ Z) :
    (cpartC gt t X).cost ≤ aB m Z := by
  refine (cpartC_cost_le gt t X).trans ?_
  have := (le_cB Z)
  unfold aB; gcongr; omega

lemma oneAtD_cost_le' {e Z : ℕ} (hZ : Nat.clog 2 m + 1 ≤ Z) (he : e + 2 ≤ Z) :
    (oneAtD m e).cost ≤ 2 * aB m Z := by
  simp only [oneAtD, cost_bind]
  have h1 := oneD_cost_le' hZ
  have h2 := alignD_cost_le 0 e (bnd_oneD m)
  rw [Nat.sub_zero, show 1 + e + 1 = e + 2 by ring] at h2
  have h3 : m * (m * (2 * cB (e + 2) + 1) + 1) ≤ aB m Z := by
    unfold aB; have := cB_mono he; gcongr
  omega

/-- **The cost of `P(Y)`**: two products and three entrywise operations. -/
lemma ppC_cost_le {e w Z : ℕ} {I₁ I₂ X : DM m m} (h₁ : Bnd (e + 1) I₁)
    (h₂ : Bnd (2 * e + 2) I₂) (hX : Bnd w X) (hZ : wPp m e w ≤ Z) :
    (ppC I₁ I₂ X).cost ≤ 2 * mB m Z + 3 * aB m Z := by
  simp only [ppC, cost_bind]
  unfold wPp at hZ
  have c1 := mulD_cost_le' hX hX (Z := Z) (by omega)
  have c2 := subD_cost_le' h₂ (bnd_mulD hX hX) (Z := Z) (by omega)
  have c3 := mulID_cost_le' hX (Z := Z) (by omega)
  have c4 := addD_cost_le' h₁ (bnd_mulID hX) (Z := Z) (by omega)
  have c5 := mulD_cost_le' (bnd_addD h₁ (bnd_mulID hX)) (bnd_subD h₂ (bnd_mulD hX hX))
    (Z := Z) (by omega)
  omega

/-- **The cost of the ordered product over `N` colours**: per colour a colour part, `P` (two
products) and one product with the partial product; the identity at the end. -/
theorem oProdL_cost_le {h e w Z : ℕ} (gt : Fin m → Col h) {I₁ I₂ X : DM m m}
    (h₁ : Bnd (e + 1) I₁) (h₂ : Bnd (2 * e + 2) I₂) (hX : Bnd w X) (hh : h ≤ Z)
    (hP : wPp m e w ≤ Z) :
    ∀ ts : List (Col h), wOL m e w ts.length ≤ Z →
      (oProdL gt I₁ I₂ X ts).cost ≤ ts.length * (3 * mB m Z + 4 * aB m Z + 1) + aB m Z
  | [], _ => by
    simp only [oProdL, List.length_nil, zero_mul, zero_add]
    exact oneD_cost_le' (by unfold wPp at hP; omega)
  | t :: ts, hZ => by
    have hZ' : wOL m e w ts.length ≤ Z :=
      (wOL_mono_N (by simp)).trans hZ
    have ih := oProdL_cost_le gt h₁ h₂ hX hh hP ts hZ'
    have c1 := cpartC_cost_le' gt t X hh
    have c2 := ppC_cost_le h₁ h₂ (bnd_cpartC gt t hX) hP
    have c3 := mulD_cost_le' (bnd_ppC h₁ h₂ (bnd_cpartC gt t hX)) (bnd_oProdL gt h₁ h₂ hX ts)
      (Z := Z) (by
        have := hZ
        simp only [wOL, List.length_cons] at this ⊢
        rw [Nat.succ_mul] at this
        omega)
    simp only [oProdL, cost_bind, cost_tick, List.length_cons]
    rw [Nat.succ_mul]
    omega

/-- **The cost of the ordered product over the `2^h` colours**: at most
`2^h (3 mB + 4 aB + 5) + 5 aB` (`3 · 2^h` products). -/
theorem oProdC_cost_le {h e w Z : ℕ} (gt : Fin m → Col h) {X : DM m m} (hX : Bnd w X)
    (hh : h ≤ Z) (hZ : wOL m e w (2 ^ h) ≤ Z) :
    (oProdC gt e X).cost ≤ 2 ^ h * (3 * mB m Z + 4 * aB m Z + 5) + 5 * aB m Z := by
  have hP : wPp m e w ≤ Z := by
    have := wPp_le_wOL (m := m) (e := e) (w := w) (Nat.one_le_two_pow (n := h)); omega
  have hP' := hP
  unfold wPp at hP'
  have c1 := oneAtD_cost_le' (m := m) (e := e) (Z := Z) (by omega) (by omega)
  have c2 := oneAtD_cost_le' (m := m) (e := 2 * e + 1) (Z := Z) (by omega) (by omega)
  have c3 := colListC_cost_le h
  have c4 := oProdL_cost_le gt (bnd_oneAtD m e) (by simpa using bnd_oneAtD m (2 * e + 1)) hX hh
    hP (colList h) (by rw [colList_length']; exact hZ)
  rw [colList_length'] at c4
  simp only [oProdC, cost_bind, colListC_val]
  have e1 : 2 ^ h * (3 * mB m Z + 4 * aB m Z + 5) =
      2 ^ h * (3 * mB m Z + 4 * aB m Z + 1) + 4 * 2 ^ h := by ring
  omega

variable {n : ℕ}

/-- **The cost of `𝓕(B)`**: at most `2^h (3 mB + 4 aB + 5) + 11 aB` at order `2n`. -/
theorem fmapC_cost_le {h e w Z : ℕ} (gt : Fin n → Col h) {X : DM n n} (hX : Bnd w X)
    (hh : h ≤ Z) (hZ : wF n h e w ≤ Z) :
    (fmapC gt e X).cost ≤
      2 ^ h * (3 * mB (n + n) Z + 4 * aB (n + n) Z + 5) + 11 * aB (n + n) Z := by
  have hP := (wPp_le_wF n h e w).trans hZ
  unfold wPp at hP
  have c1 := hdD_cost_le hX
  have hn : n ≤ n + n := by omega
  have c1a : n * (n * (cB w + 1) + 1) ≤ aB (n + n) Z :=
    le_trans (by unfold aB; have := cB_mono (show w ≤ Z by omega); gcongr; omega)
      (aB_mono hn le_rfl)
  have c1b : (n + n) * (n + n + 2) ≤ aB (n + n) Z := by
    unfold aB
    rcases Nat.eq_zero_or_pos n with h0 | h0
    · subst h0; simp
    · have := one_le_cB Z
      refine Nat.mul_le_mul_left _ ?_
      nlinarith
  have c2 : (catC gt gt).cost = n + n := catC_cost gt gt
  have c2a : n + n ≤ aB (n + n) Z := by
    have := small_le_aB (m := n + n) (Z := Z); nlinarith
  have c3 := oProdC_cost_le (catC gt gt).val (bnd_hdD hX) hh hZ (e := e)
  have c4 := blk01D_cost_le (oProdC (catC gt gt).val e (hdD X).val).val
  have c4a : n * (n + 1) ≤ aB (n + n) Z := small_le_aB.trans (aB_mono hn le_rfl)
  have c5 := mulNID_cost_le' (bnd_blk01D (bnd_oProdC (catC gt gt).val (e := e) (bnd_hdD hX)))
    (le_trans (le_refl _) hZ)
  have c5a := c5.trans (aB_mono hn le_rfl)
  simp only [fmapC, cost_bind]
  omega

/-- **The cost of `𝒢(B)`**: four maps `𝓕` (`12 · 2^h` products of order `2n`) and seven
entrywise operations: at most `2^h (12 mB + 16 aB + 20) + 51 aB` at order `2n`, for all numerators
below `2^Z`, `Z ≥ wG`. -/
theorem gmapC_cost_le {h e w Z : ℕ} (gt : Fin n → Col h) {X : DM n n} (hX : Bnd w X)
    (hh : h ≤ Z) (hZ : wG n h e w ≤ Z) :
    (gmapC gt e X).cost ≤
      2 ^ h * (12 * mB (n + n) Z + 16 * aB (n + n) Z + 20) + 51 * aB (n + n) Z := by
  have hn : n ≤ n + n := by omega
  have hw1 : wF n h e w ≤ wF n h e (w + 1) := wF_mono (Nat.le_add_right w 1)
  have hF : wF n h e (w + 1) ≤ Z := by unfold wG at hZ; omega
  have hP := (wPp_le_wF n h e (w + 1)).trans hF
  unfold wPp at hP
  have c1 := fmapC_cost_le gt (e := e) hX hh (hw1.trans hF)
  have c2 := fmapC_cost_le gt (e := e) (bnd_shlD 1 hX) hh hF
  have c3 := fmapC_cost_le gt (e := e) (bnd_mulPID hX) hh hF
  have c4 := fmapC_cost_le gt (e := e) (bnd_mulMID hX) hh hF
  have d1 := (shlD_cost_le' (k := 1) hX (Z := Z) (by omega)).trans (aB_mono hn le_rfl)
  have d2 := (mulPID_cost_le' hX (Z := Z) (by omega)).trans (aB_mono hn le_rfl)
  have d3 := (mulMID_cost_le' hX (Z := Z) (by omega)).trans (aB_mono hn le_rfl)
  have b1 := bnd_fmapC gt (e := e) hX
  have b2 := bnd_fmapC gt (e := e) (bnd_shlD 1 hX)
  have b3 := bnd_fmapC gt (e := e) (bnd_mulPID hX)
  have b4 := bnd_fmapC gt (e := e) (bnd_mulMID hX)
  have hT := bnd_smulZD (c := 12) (k := 4) (by norm_num) b1
  have d4 := (smulZD_cost_le' (c := 12) (k := 4) (by norm_num) b1 (Z := Z)
    (by unfold wG at hZ; omega)).trans (aB_mono hn le_rfl)
  have d5 := (subD_cost_le' hT b2 (Z := Z) (by unfold wG at hZ; omega)).trans
    (aB_mono hn le_rfl)
  have hS1 := bnd_subD hT b2
  have d6 := (subD_cost_le' hS1 b3 (Z := Z) (by unfold wG at hZ; omega)).trans
    (aB_mono hn le_rfl)
  have hS2 := bnd_subD hS1 b3
  have d7 := (subD_cost_le' hS2 b4 (Z := Z) (by unfold wG at hZ; omega)).trans
    (aB_mono hn le_rfl)
  simp only [gmapC, cost_bind]
  have e1 : 2 ^ h * (12 * mB (n + n) Z + 16 * aB (n + n) Z + 20) =
      4 * (2 ^ h * (3 * mB (n + n) Z + 4 * aB (n + n) Z + 5)) := by ring
  omega

end Costs

end X

end Algo

end Graded
