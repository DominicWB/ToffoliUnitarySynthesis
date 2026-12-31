import GradedSynthesis.Algo.XLeafFrac
import GradedSynthesis.Algo.XRep

/-!
# The leaf rounding, executed (Sections 5.4, 5.5 and 8)

The leaf targets of the compiler of Theorem 2.2 are kept as numerators `X` at a common natural
exponent `e` (`RepX e X A`, `Algo/XRep.lean`), and the leaf grid is `g = 2^{−gx}` with a natural
exponent `gx` (in the compiler `gx = gridExp l` and `g = gS l`).

* **Coordinates on the grid.** A coordinate `q` of `A` is `leafNum X q / 2^e`
  (`coord_eq_leafNum`: the real or imaginary numerator of the entry), so on the grid it is
  `coord A q / g = gridNum e gx X q / 2^{e − gx}` with the integer
  `gridNum e gx X q = leafNum X q · 2^{gx − e}` (`coord_div_grid`, truncated differences: for
  `gx ≥ e` the value is the integer `gridNum`, `coord_div_grid_of_le`).
* **The leaf draw.** `leafTabC`: the counted table of the coin parameters `(fracT, fracJ)` of all
  coordinates on the grid, in the order of their ranks (`leafTabC_val`, by `fracC` of
  `Algo/XLeafFrac.lean`; at most `e − gx` fair bits per coordinate, `leafTabC_le`);
  `drawLeafX tab`: one dyadic coin per coordinate with the parameters of its entry, the coins
  independent and drawn in the order of the ranks (`piRk`, an explicit form of `Rnd.piR`,
  `piRk_eq`). **`drawLeafX_leafTabC`**: for every represented leaf target the executed draw is
  exactly the program `drawOm g 0 B A` of `Algo/Stage.lean`.
* **Heights.** `LTab l h`: the tree of leaf tables (a table at height `0`, one subtree per ordered
  cell above); `drawOmX`: independent draws over the cells, as `drawOm`; `LTgt l h`: the tree of
  explicit leaf targets; `RepLT e h B A X`: it represents the leaf targets of `A` below the bases
  `B` (by recursion through the cell targets `tgt`, as `DyL`); `tabLT`: the counted tree of leaf
  tables. **`drawOmX_tabLT`**: `drawOmX h (tabLT e gx h X) = drawOm g h B A`; `dyL_of_repLT`:
  the represented leaf targets are dyadic on the grid with exponent `e − gx` (`DyL`), so the
  executed draws have the leaf law of Section 5 (`hasLaw_drawOmX_tabLT`) and cost at most
  `e − gx` coins per coordinate (`ecost_drawOmX_tabLT`).
* **The rounded leaf matrix.** `rcoefC`: the counted rounded coefficient `⌊y⌋ + [ω]` of one
  coordinate, `y = coord A q / g` (`rcoefC_coord`); `rndC`: all of them, at the exponent `gx`.
  **`repX_rndC`**: they represent the rounded matrix `rnd g A ω` of Section 5 at the exponent
  `gx`; `bnd_rndC`: they are below `2^{w + (gx − e) + 1}` for inputs below `2^w`.

Costs (`leafTabC_cost_le`, `tabLT_cost_le`, `rcoefC_cost_le`, `rndC_cost_le`): for input
numerators below `2^w` every integer operation is on numbers below `2^Z`,
`Z = w + (gx − e) + (e − gx) + 2`, and each coordinate costs at most `(2(e − gx) + 4) cB(Z)`
in the leaf table and `3 cB(Z)` in the rounded matrix.
-/

open Matrix

namespace Graded

namespace Algo

namespace X

open Exec Round Sec5

variable {sh : Shape}

/-! ### Coordinates on the grid -/

/-- **The numerator of a leaf coordinate**: the real (`false`) or imaginary (`true`) numerator of
its entry. -/
def leafNum (X : DM (Rk.card (Ix sh 0)) (Rk.card (Ix sh 0))) (q : LQ sh) : ℤ :=
  if q.2.2 then (X (Rk.rk q.1) (Rk.rk q.2.1)).2 else (X (Rk.rk q.1) (Rk.rk q.2.1)).1

/-- A coordinate of a represented leaf matrix is its numerator over `2^e`. -/
lemma coord_eq_leafNum {e : ℕ} {X : DM (Rk.card (Ix sh 0)) (Rk.card (Ix sh 0))}
    {A : Mat sh 0} (hX : RepX e X A) (q : LQ sh) : coord A q = (leafNum X q : ℝ) / 2 ^ e := by
  unfold coord leafNum
  rw [← hX q.1 q.2.1, toC_apply]
  split_ifs
  · rw [eq_div_iff (by positivity)]; exact gdv_im e _
  · rw [eq_div_iff (by positivity)]; exact gdv_re e _

lemma abs_leafNum_lt {w : ℕ} {X : DM (Rk.card (Ix sh 0)) (Rk.card (Ix sh 0))} (hX : Bnd w X)
    (q : LQ sh) : |leafNum X q| < 2 ^ w := by
  unfold leafNum
  split_ifs
  · exact (hX _ _).2
  · exact (hX _ _).1

/-- **The grid numerator of a coordinate**: `leafNum X q · 2^{gx − e}`. -/
def gridNum (e gx : ℕ) (X : DM (Rk.card (Ix sh 0)) (Rk.card (Ix sh 0))) (q : LQ sh) : ℤ :=
  leafNum X q * 2 ^ (gx - e)

/-- **A coordinate on the grid `2^{−gx}`** of a matrix represented at the exponent `e` is
`gridNum / 2^{e − gx}`, an integer if `gx ≥ e`. -/
theorem coord_div_grid {e gx : ℕ} {X : DM (Rk.card (Ix sh 0)) (Rk.card (Ix sh 0))}
    {A : Mat sh 0} (hX : RepX e X A) (q : LQ sh) :
    coord A q / (1 / 2 : ℝ) ^ gx = (gridNum e gx X q : ℝ) / 2 ^ (e - gx) := by
  rw [coord_eq_leafNum hX, gridNum, div_pow, one_pow]
  push_cast
  rcases le_total gx e with h | h
  · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h
    rw [Nat.sub_eq_zero_of_le (Nat.le_add_right gx d), Nat.add_sub_cancel_left, pow_zero,
      mul_one, pow_add]
    field_simp
  · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h
    rw [Nat.add_sub_cancel_left, Nat.sub_eq_zero_of_le (Nat.le_add_right e d), pow_zero,
      div_one, pow_add]
    field_simp

/-- **On a grid at least as fine as the exponent of the target** (`e ≤ gx`) every coordinate is
the integer `gridNum`. -/
lemma coord_div_grid_of_le {e gx : ℕ} {X : DM (Rk.card (Ix sh 0)) (Rk.card (Ix sh 0))}
    {A : Mat sh 0} (hX : RepX e X A) (h : e ≤ gx) (q : LQ sh) :
    coord A q / (1 / 2 : ℝ) ^ gx = gridNum e gx X q := by
  rw [coord_div_grid hX q, Nat.sub_eq_zero_of_le h, pow_zero, div_one]

/-- The coordinates of a represented leaf matrix on the grid are dyadic with exponent `e − gx`. -/
lemma isDy_coord {e gx : ℕ} {X : DM (Rk.card (Ix sh 0)) (Rk.card (Ix sh 0))} {A : Mat sh 0}
    (hX : RepX e X A) (q : LQ sh) : IsDy (e - gx) (coord A q / (1 / 2 : ℝ) ^ gx) :=
  ⟨gridNum e gx X q, by rw [coord_div_grid hX q, div_mul_cancel₀ _ (by positivity)]⟩

/-! ### The leaf draw -/

/-- **The counted leaf table**: the coin parameters `(fracT, fracJ)` of all coordinates of a leaf
target on the grid `2^{−gx}`, in the order of the ranks of the coordinates; per coordinate a
shift and `fracC`. -/
def leafTabC (sh : Shape) (e gx : ℕ) (X : DM (Rk.card (Ix sh 0)) (Rk.card (Ix sh 0))) :
    Cnt (Fin (Rk.card (LQ sh)) → ℕ × ℕ) := do
  let s ← Gen.subC e gx
  let d ← Gen.subC gx e
  tabC (Rk.card (LQ sh)) fun k => do
    let n ← shlZ (leafNum X (Rk.unrk k)) d
    fracC s n

/-- **The entries of the leaf table** are the coin parameters of the coordinates on the grid. -/
theorem leafTabC_val {e gx : ℕ} {X : DM (Rk.card (Ix sh 0)) (Rk.card (Ix sh 0))}
    {A : Mat sh 0} (hX : RepX e X A) (q : LQ sh) :
    (leafTabC sh e gx X).val (Rk.rk q) =
      (fracT (coord A q / (1 / 2 : ℝ) ^ gx), fracJ (coord A q / (1 / 2 : ℝ) ^ gx)) := by
  simp only [leafTabC, val_bind, Gen.subC_val, tabC_val, shlZ_val, Rk.unrk_rk, fracC_val]
  rw [coord_div_grid hX q, gridNum]

/-- **Width of the leaf table**: at most `e − gx` fair bits per coordinate, and thresholds
`j < 2^t`. -/
lemma leafTabC_le (sh : Shape) (e gx : ℕ) (X : DM (Rk.card (Ix sh 0)) (Rk.card (Ix sh 0)))
    (k : Fin (Rk.card (LQ sh))) :
    ((leafTabC sh e gx X).val k).1 ≤ e - gx ∧
      ((leafTabC sh e gx X).val k).2 < 2 ^ ((leafTabC sh e gx X).val k).1 := by
  simp only [leafTabC, val_bind, Gen.subC_val, tabC_val]
  exact fracC_le _ _

/-- The bound of the cost of one leaf table with `n` coordinates. -/
def leafTabB (n e gx w : ℕ) : ℕ :=
  cN e gx + cN gx e + n * ((2 * (e - gx) + 4) * cB (w + (gx - e) + (e - gx) + 2) + 1)

/-- **The cost of the leaf table**: for numerators below `2^w`, at most
`(2(e − gx) + 4) cB(Z)` per coordinate, `Z = w + (gx − e) + (e − gx) + 2`. -/
theorem leafTabC_cost_le {w e gx : ℕ} {X : DM (Rk.card (Ix sh 0)) (Rk.card (Ix sh 0))}
    (hX : Bnd w X) : (leafTabC sh e gx X).cost ≤ leafTabB (Rk.card (LQ sh)) e gx w := by
  unfold leafTabB
  set Z := w + (gx - e) + (e - gx) + 2 with hZ
  have hcell : ∀ k : Fin (Rk.card (LQ sh)),
      (shlZ (leafNum X (Rk.unrk k)) (gx - e) >>= fun n => fracC (e - gx) n).cost ≤
        (2 * (e - gx) + 4) * cB Z := by
    intro k
    have hc := abs_leafNum_lt hX (Rk.unrk k)
    have c1 := cZs_le (abs_lt_mono hc (show w ≤ Z by omega)) (show gx - e < Z by omega)
    have c2 := fracC_cost_le (e - gx) (abs_shl_lt hc (gx - e))
    have e2 : w + (gx - e) + (e - gx) + 2 = Z := rfl
    rw [e2] at c2
    simp only [cost_bind, shlZ_cost, shlZ_val]
    calc _ ≤ cB Z + (2 * (e - gx) + 3) * cB Z := Nat.add_le_add c1 c2
      _ = (2 * (e - gx) + 4) * cB Z := by ring
  have ht := tabC_cost_le _ hcell
  simp only [leafTabC, cost_bind, Gen.subC_cost, Gen.subC_val]
  omega

/-- **Independent draws in the order of the ranks**: an explicit form of `Rnd.piR`
(`piRk_eq`). -/
def piRk {ι β : Type} [Rk ι] (rs : ι → Rnd β) : Rnd (ι → β) :=
  Rnd.bind (Rnd.piFin (Rk.card ι) fun k => rs (Rk.unrk k)) fun x => Rnd.ret fun j => x (Rk.rk j)

lemma piRk_eq_aux {ι β : Type} [Rk ι] (rs : ι → Rnd β) {n : ℕ} (h : Rk.card ι = n) :
    Rnd.bind (Rnd.piFin n fun k => rs ((Rk.eqvOfCard h).symm k))
      (fun x => Rnd.ret fun j => x (Rk.eqvOfCard h j)) = piRk rs := by
  subst h
  rfl

/-- **`piRk` is `Rnd.piR`.** -/
theorem piRk_eq {ι β : Type} [Fintype ι] [Rk ι] (rs : ι → Rnd β) : piRk rs = Rnd.piR rs :=
  (piRk_eq_aux rs Rk.card_eq_fintypeCard).symm

/-- **The executed leaf draw** from a leaf table: independent dyadic coins (`Rnd.bernR`), the coin
of the coordinate `q` with the parameters of the entry of rank `rk q`. -/
def drawLeafX (tab : Fin (Rk.card (LQ sh)) → ℕ × ℕ) : Rnd (LQ sh → Bool) :=
  piRk fun q => Rnd.bernR (tab (Rk.rk q)).1 (tab (Rk.rk q)).2

lemma drawLeafX_eq (tab : Fin (Rk.card (LQ sh)) → ℕ × ℕ) :
    drawLeafX tab = Rnd.piR fun q : LQ sh => Rnd.bernR (tab (Rk.rk q)).1 (tab (Rk.rk q)).2 :=
  piRk_eq _

/-- **The executed leaf draw is the leaf draw of Section 5.4**: for every leaf target `A`
represented by `X` at the exponent `e`, the draw from the counted leaf table is exactly the
program `drawOm g 0 B A` on the grid `g = 2^{−gx}`. -/
theorem drawLeafX_leafTabC {l e gx : ℕ}
    {X : DM (Rk.card (Ix (shp l) 0)) (Rk.card (Ix (shp l) 0))} {A : Mat (shp l) 0}
    (hX : RepX e X A) (B : Bases (shp l) (cbS l) 0) :
    drawLeafX (leafTabC (shp l) e gx X).val = drawOm ((1 / 2 : ℝ) ^ gx) 0 B A := by
  rw [drawLeafX_eq, drawOm]
  congr 1
  funext q
  rw [leafTabC_val hX q]

/-- **The same on the grid of the schedule** (`gS l = 2^{−gridExp l}`). -/
theorem drawLeafX_leafTabC_gS {l e : ℕ}
    {X : DM (Rk.card (Ix (shp l) 0)) (Rk.card (Ix (shp l) 0))} {A : Mat (shp l) 0}
    (hX : RepX e X A) (B : Bases (shp l) (cbS l) 0) :
    drawLeafX (leafTabC (shp l) e (gridExp l) X).val = drawOm (gS l) 0 B A :=
  drawLeafX_leafTabC hX B

/-! ### The leaf draws below a node -/

/-- **The tree of leaf tables** below height `h`: a leaf table at height `0`, one subtree per
ordered cell above. -/
abbrev LTab (l : ℕ) : ℕ → Type
  | 0 => Fin (Rk.card (LQ (shp l))) → ℕ × ℕ
  | h + 1 => Cell (shp l) h → LTab l h

/-- **The executed leaf draws** of a tree of leaf tables: independent draws over the ordered
cells, as `drawOm`. -/
def drawOmX {l : ℕ} : (h : ℕ) → LTab l h → Rnd (Om (shp l) h)
  | 0, T => drawLeafX T
  | h + 1, T => piRk fun c => drawOmX h (T c)

/-- **The tree of explicit leaf targets** below height `h`: the numerators of a leaf target at
height `0`, one subtree per ordered cell above. -/
abbrev LTgt (l : ℕ) : ℕ → Type
  | 0 => DM (Rk.card (Ix (shp l) 0)) (Rk.card (Ix (shp l) 0))
  | h + 1 => Cell (shp l) h → LTgt l h

/-- **The explicit leaf targets represent the leaf targets of `A` below the bases `B`** at the
common exponent `e`, by recursion through the cell targets `tgt` (as `DyL`). -/
def RepLT {l : ℕ} (e : ℕ) :
    (h : ℕ) → Bases (shp l) (cbS l) h → Mat (shp l) h → LTgt l h → Prop
  | 0, _, A, X => RepX e X A
  | h + 1, B, A, X => ∀ c, RepLT e h (B.2 c) (Round.tgt (alS l) B.1 A c) (X c)

/-- All numerators of all explicit leaf targets are below `2^w`. -/
def BndLT {l : ℕ} (w : ℕ) : (h : ℕ) → LTgt l h → Prop
  | 0, X => Bnd w X
  | h + 1, X => ∀ c, BndLT w h (X c)

/-- **A counted tabulation over the ordered cells**, row by row, one more operation per cell and
row. -/
def tabCellC {k : ℕ} {α : Type} (f : Cell sh k → Cnt α) : Cnt (Cell sh k → α) := do
  let T ← tabC (sh.R k) fun i => tabC (sh.R k) fun j => f (i, j)
  pure fun c => T c.1 c.2

@[simp] lemma tabCellC_val {k : ℕ} {α : Type} (f : Cell sh k → Cnt α) :
    (tabCellC f).val = fun c => (f c).val := by
  simp [tabCellC]

lemma tabCellC_cost_le {k B : ℕ} {α : Type} (f : Cell sh k → Cnt α)
    (h : ∀ c, (f c).cost ≤ B) : (tabCellC f).cost ≤ sh.R k * (sh.R k * (B + 1) + 1) := by
  simp only [tabCellC, cost_bind, cost_pure, add_zero]
  exact tabC_cost_le _ fun i => tabC_cost_le _ fun j => h _

/-- **The counted tree of leaf tables** of a tree of explicit leaf targets. -/
def tabLT {l : ℕ} (e gx : ℕ) : (h : ℕ) → LTgt l h → Cnt (LTab l h)
  | 0, X => leafTabC (shp l) e gx X
  | h + 1, X => tabCellC fun c => tabLT e gx h (X c)

/-- **The executed leaf draws are the leaf draws of Section 5.4** below every node: for a tree of
explicit leaf targets representing the leaf targets of `A` below the bases `B`, the draws from
the counted tree of leaf tables are exactly `drawOm g h B A`, `g = 2^{−gx}`. -/
theorem drawOmX_tabLT {l : ℕ} (e gx : ℕ) : ∀ (h : ℕ) (B : Bases (shp l) (cbS l) h)
    (A : Mat (shp l) h) (X : LTgt l h), RepLT e h B A X →
      drawOmX h (tabLT e gx h X).val = drawOm ((1 / 2 : ℝ) ^ gx) h B A
  | 0, B, A, X, hX => drawLeafX_leafTabC hX B
  | h + 1, B, A, X, hX => by
    have hv : (tabLT e gx (h + 1) X).val = fun c => (tabLT e gx h (X c)).val := by
      rw [tabLT, tabCellC_val]
    rw [hv, drawOmX, piRk_eq, drawOm]
    congr 1
    funext c
    exact drawOmX_tabLT e gx h (B.2 c) _ (X c) (hX c)

/-- **The same on the grid of the schedule** (`gS l = 2^{−gridExp l}`). -/
theorem drawOmX_tabLT_gS {l : ℕ} (e h : ℕ) (B : Bases (shp l) (cbS l) h) (A : Mat (shp l) h)
    (X : LTgt l h) (hX : RepLT e h B A X) :
    drawOmX h (tabLT e (gridExp l) h X).val = drawOm (gS l) h B A :=
  drawOmX_tabLT e (gridExp l) h B A X hX

/-- **The represented leaf targets are dyadic** on the grid `2^{−gx}` with exponent `e − gx`
(`DyL`, the hypothesis of `hasLaw_drawOm` and `ecost_drawOm`). -/
theorem dyL_of_repLT {l : ℕ} (e gx : ℕ) : ∀ (h : ℕ) (B : Bases (shp l) (cbS l) h)
    (A : Mat (shp l) h) (X : LTgt l h), RepLT e h B A X →
      DyL ((1 / 2 : ℝ) ^ gx) (e - gx) h B A
  | 0, _, _, _, hX => fun q => isDy_coord hX q
  | h + 1, B, _, X, hX => fun c => dyL_of_repLT e gx h (B.2 c) _ (X c) (hX c)

/-- **The executed leaf draws have the leaf law of Section 5** (`Round.law`). -/
theorem hasLaw_drawOmX_tabLT {l : ℕ} (e gx h : ℕ) (B : Bases (shp l) (cbS l) h)
    (A : Mat (shp l) h) (X : LTgt l h) (hX : RepLT e h B A X) :
    Rnd.HasLaw (drawOmX h (tabLT e gx h X).val) (law ((1 / 2 : ℝ) ^ gx) (alS l) h B A) := by
  rw [drawOmX_tabLT e gx h B A X hX]
  exact hasLaw_drawOm _ _ h B A (dyL_of_repLT e gx h B A X hX)

/-- **The executed leaf draws cost at most `e − gx` fair coins per real coordinate.** -/
theorem ecost_drawOmX_tabLT {l : ℕ} (e gx h : ℕ) (B : Bases (shp l) (cbS l) h)
    (A : Mat (shp l) h) (X : LTgt l h) (hX : RepLT e h B A X) :
    Rnd.ecost (drawOmX h (tabLT e gx h X).val) ≤
      (leaves l h * Fintype.card (LQ (shp l)) : ℕ) * ((e - gx : ℕ) : ℝ) := by
  rw [drawOmX_tabLT e gx h B A X hX]
  exact ecost_drawOm _ _ h B A (dyL_of_repLT e gx h B A X hX)

lemma leaves_pos (l : ℕ) : ∀ h, 0 < leaves l h
  | 0 => Nat.one_pos
  | h + 1 => Nat.mul_pos (Nat.mul_pos ((shp l).hR h) ((shp l).hR h)) (leaves_pos l h)

/-- **The cost of the tree of leaf tables**: at most the bound of one leaf table and two
operations per level for every leaf. -/
theorem tabLT_cost_le {l : ℕ} (e gx w : ℕ) : ∀ (h : ℕ) (X : LTgt l h), BndLT w h X →
    (tabLT e gx h X).cost ≤ leaves l h * (leafTabB (Rk.card (LQ (shp l))) e gx w + 2 * h)
  | 0, X, hX => by
    rw [tabLT, leaves, one_mul, mul_zero, add_zero]
    exact leafTabC_cost_le hX
  | h + 1, X, hX => by
    have hc := tabCellC_cost_le (fun c => tabLT e gx h (X c))
      (fun c => tabLT_cost_le e gx w h (X c) (hX c))
    rw [tabLT]
    refine hc.trans ?_
    set R := (shp l).R h
    set L := leaves l h
    set C := leafTabB (Rk.card (LQ (shp l))) e gx w + 2 * h
    have hR : 1 ≤ R := (shp l).hR h
    have hL : 1 ≤ L := leaves_pos l h
    have h1 : R ≤ R * R := Nat.le_mul_self R
    have h2 : R * R ≤ R * R * L := Nat.le_mul_of_pos_right _ hL
    have e1 : R * (R * (L * C + 1) + 1) = R * R * L * C + (R * R + R) := by ring
    have e2 : leaves l (h + 1) * (leafTabB (Rk.card (LQ (shp l))) e gx w + 2 * (h + 1)) =
        R * R * L * C + 2 * (R * R * L) := by
      simp only [leaves, R, L, C]; ring
    rw [e1, e2]
    omega

/-! ### The rounded leaf matrix -/

/-- **The counted rounded coefficient** of a coordinate with numerator `c`: the grid numerator
`c 2^d`, its floor division by `2^s`, plus the rounding direction. -/
def rcoefC (s d : ℕ) (c : ℤ) (up : Bool) : Cnt ℤ := do
  let n ← shlZ c d
  let f ← shrZ n s
  addZ f (if up then 1 else 0)

lemma rcoefC_val (s d : ℕ) (c : ℤ) (up : Bool) :
    (rcoefC s d c up).val = c * 2 ^ d / 2 ^ s + if up then 1 else 0 := rfl

lemma floor_intCast_div_two_pow (a : ℤ) (s : ℕ) : ⌊(a : ℝ) / 2 ^ s⌋ = a / 2 ^ s := by
  have h := Int.floor_div_natCast (k := ℝ) (a : ℝ) (2 ^ s)
  rw [Int.floor_intCast] at h
  exact_mod_cast h

/-- **The rounded coefficient of a coordinate** is `⌊coord A q / g⌋ + [up]` on the grid
`g = 2^{−gx}`. -/
theorem rcoefC_coord {e gx : ℕ} {X : DM (Rk.card (Ix sh 0)) (Rk.card (Ix sh 0))}
    {A : Mat sh 0} (hX : RepX e X A) (q : LQ sh) (up : Bool) :
    (rcoefC (e - gx) (gx - e) (leafNum X q) up).val =
      ⌊coord A q / (1 / 2 : ℝ) ^ gx⌋ + if up then 1 else 0 := by
  rw [rcoefC_val, coord_div_grid hX q, floor_intCast_div_two_pow, gridNum]

lemma abs_rcoefC_lt {w : ℕ} (s d : ℕ) {c : ℤ} (hc : |c| < 2 ^ w) (up : Bool) :
    |(rcoefC s d c up).val| < 2 ^ (w + d + 1) := by
  rw [rcoefC_val]
  have h1 : |c * 2 ^ d / 2 ^ s| < 2 ^ (w + d) :=
    lt_of_le_of_lt (Int.abs_ediv_le_abs _ _) (abs_shl_lt hc d)
  have h2 : (2 : ℤ) ^ (w + d + 1) = 2 ^ (w + d) * 2 := pow_succ _ _
  have h3 : (1 : ℤ) ≤ 2 ^ (w + d) := one_le_pow₀ (by norm_num)
  rw [abs_lt] at h1 ⊢
  split_ifs <;> constructor <;> linarith [h1.1, h1.2]

/-- **The cost of a rounded coefficient**: three operations on numbers below `2^{w + d + s + 1}`
for `|c| < 2^w`. -/
lemma rcoefC_cost_le {w : ℕ} (s d : ℕ) {c : ℤ} (hc : |c| < 2 ^ w) (up : Bool) :
    (rcoefC s d c up).cost ≤ 3 * cB (w + d + s + 1) := by
  set Z := w + d + s + 1
  have hcZ : |c| < 2 ^ Z := abs_lt_mono hc (by omega)
  have hn : |c * 2 ^ d| < 2 ^ Z := abs_lt_mono (abs_shl_lt hc d) (by omega)
  have hf : |c * 2 ^ d / 2 ^ s| < 2 ^ Z := lt_of_le_of_lt (Int.abs_ediv_le_abs _ _) hn
  have hu : |(if up then (1 : ℤ) else 0)| < 2 ^ Z := by
    have h1 : (2 : ℤ) ^ 1 ≤ 2 ^ Z := two_pow_le_two_pow (by omega)
    have h0 : (0 : ℤ) < 2 ^ Z := by positivity
    split_ifs
    · rw [abs_one]; linarith
    · rw [abs_zero]; exact h0
  have c1 := cZs_le hcZ (show d < Z by omega)
  have c2 := cZs_le hn (show s < Z by omega)
  have c3 := cZ_le hf hu
  simp only [rcoefC, cost_bind, shlZ_cost, shrZ_cost, addZ_cost, shlZ_val, shrZ_val]
  omega

/-- **The counted rounded leaf matrix** on the grid `2^{−gx}`: the numerators `⌊y⌋ + [ω]` of the
real and imaginary parts of all entries, at the exponent `gx`. -/
def rndC (sh : Shape) (e gx : ℕ) (X : DM (Rk.card (Ix sh 0)) (Rk.card (Ix sh 0)))
    (ω : LQ sh → Bool) : Cnt (DM (Rk.card (Ix sh 0)) (Rk.card (Ix sh 0))) := do
  let s ← Gen.subC e gx
  let d ← Gen.subC gx e
  tab2C _ _ fun i j => do
    let a ← rcoefC s d (X i j).1 (ω (Rk.unrk i, Rk.unrk j, false))
    let b ← rcoefC s d (X i j).2 (ω (Rk.unrk i, Rk.unrk j, true))
    pure (a, b)

lemma rndC_val (sh : Shape) (e gx : ℕ) (X : DM (Rk.card (Ix sh 0)) (Rk.card (Ix sh 0)))
    (ω : LQ sh → Bool) : (rndC sh e gx X ω).val = fun i j =>
      ((rcoefC (e - gx) (gx - e) (X i j).1 (ω (Rk.unrk i, Rk.unrk j, false))).val,
        (rcoefC (e - gx) (gx - e) (X i j).2 (ω (Rk.unrk i, Rk.unrk j, true))).val) := by
  simp only [rndC, val_bind, Gen.subC_val, tab2C_val, val_pure]

lemma rv_grid (gx : ℕ) (x : ℝ) (up : Bool) :
    Sec5.rv ((1 / 2 : ℝ) ^ gx) x up =
      ((⌊x / (1 / 2 : ℝ) ^ gx⌋ + if up then 1 else 0 : ℤ) : ℝ) / 2 ^ gx := by
  unfold Sec5.rv
  push_cast
  rw [div_pow, one_pow]
  field_simp

/-- **The counted rounded matrix represents the rounded matrix** `rnd g A ω` of Section 5 at the
exponent `gx`, `g = 2^{−gx}`: its numerators are `⌊y⌋ + [ω]` for the coordinates `y` on the
grid. -/
theorem repX_rndC {e gx : ℕ} {X : DM (Rk.card (Ix sh 0)) (Rk.card (Ix sh 0))} {A : Mat sh 0}
    (hX : RepX e X A) (ω : LQ sh → Bool) :
    RepX gx (rndC sh e gx X ω).val (rnd ((1 / 2 : ℝ) ^ gx) A ω) := by
  intro a a'
  have h1 := rcoefC_coord (gx := gx) hX (a, a', false) (ω (a, a', false))
  have h2 := rcoefC_coord (gx := gx) hX (a, a', true) (ω (a, a', true))
  have n1 : leafNum X (a, a', false) = (X (Rk.rk a) (Rk.rk a')).1 := rfl
  have n2 : leafNum X (a, a', true) = (X (Rk.rk a) (Rk.rk a')).2 := rfl
  have c1 : coord A (a, a', false) = (A a a').re := rfl
  have c2 : coord A (a, a', true) = (A a a').im := rfl
  rw [n1, c1] at h1
  rw [n2, c2] at h2
  rw [toC_apply, rndC_val]
  simp only [Rk.unrk_rk]
  rw [h1, h2]
  apply Complex.ext
  · rw [show (rnd ((1 / 2 : ℝ) ^ gx) A ω a a').re =
        Sec5.rv ((1 / 2 : ℝ) ^ gx) (A a a').re (ω (a, a', false)) from rfl, rv_grid,
      eq_div_iff (by positivity)]
    exact gdv_re gx _
  · rw [show (rnd ((1 / 2 : ℝ) ^ gx) A ω a a').im =
        Sec5.rv ((1 / 2 : ℝ) ^ gx) (A a a').im (ω (a, a', true)) from rfl, rv_grid,
      eq_div_iff (by positivity)]
    exact gdv_im gx _

/-- **The same on the grid of the schedule** (`gS l = 2^{−gridExp l}`). -/
theorem repX_rndC_gS {l e : ℕ} {X : DM (Rk.card (Ix (shp l) 0)) (Rk.card (Ix (shp l) 0))}
    {A : Mat (shp l) 0} (hX : RepX e X A) (ω : LQ (shp l) → Bool) :
    RepX (gridExp l) (rndC (shp l) e (gridExp l) X ω).val (rnd (gS l) A ω) :=
  repX_rndC hX ω

/-- **Width of the rounded matrix**: below `2^{w + (gx − e) + 1}` for numerators below `2^w`. -/
lemma bnd_rndC {w e gx : ℕ} {X : DM (Rk.card (Ix sh 0)) (Rk.card (Ix sh 0))} (hX : Bnd w X)
    (ω : LQ sh → Bool) : Bnd (w + (gx - e) + 1) (rndC sh e gx X ω).val := by
  intro i j
  rw [rndC_val]
  exact ⟨abs_rcoefC_lt _ _ (hX i j).1 _, abs_rcoefC_lt _ _ (hX i j).2 _⟩

/-- **The cost of the rounded matrix**: two rounded coefficients per entry. -/
theorem rndC_cost_le {w e gx : ℕ} {X : DM (Rk.card (Ix sh 0)) (Rk.card (Ix sh 0))}
    (hX : Bnd w X) (ω : LQ sh → Bool) :
    (rndC sh e gx X ω).cost ≤ cN e gx + cN gx e + Rk.card (Ix sh 0) *
      (Rk.card (Ix sh 0) * (6 * cB (w + (gx - e) + (e - gx) + 1) + 1) + 1) := by
  have ht := tab2C_cost_le (B := 6 * cB (w + (gx - e) + (e - gx) + 1))
    (fun i j => do
      let a ← rcoefC (e - gx) (gx - e) (X i j).1 (ω (Rk.unrk i, Rk.unrk j, false))
      let b ← rcoefC (e - gx) (gx - e) (X i j).2 (ω (Rk.unrk i, Rk.unrk j, true))
      pure (a, b)) fun i j => by
    have c1 := rcoefC_cost_le (e - gx) (gx - e) (hX i j).1 (ω (Rk.unrk i, Rk.unrk j, false))
    have c2 := rcoefC_cost_le (e - gx) (gx - e) (hX i j).2 (ω (Rk.unrk i, Rk.unrk j, true))
    simp only [cost_bind, cost_pure, add_zero]
    omega
  simp only [rndC, cost_bind, Gen.subC_cost, Gen.subC_val]
  omega

end X

end Algo

end Graded
