import GradedSynthesis.Algo.XGmap
import GradedSynthesis.Algo.Sizes

/-!
# The actual block of Eq. (104) executed (Sections 5.2 and 8)

The actual block of a node at height `h + 1` (Eq. (104), `Round.blk`) is `V† 𝒢(2α [C_c]) W`, where
`[C_c]` is the array of the actual blocks of the cells (`Sec5.asm`). Here it is computed on explicit
Gaussian dyadic numerators in the counted monad (`Algo/XRep.lean`, `Algo/XGmap.lean`).

* **Ranks of `Fin R × Fin n`** (row-major, the order of `Rk.instProd`): `splitC` (one quotient
  and one remainder) and `joinC` (one product and one sum). **`asmC`**: the assembly `[C_c]`
  (`RepX.asm`); **`blkOfC`**: the block of a cell (`RepX.blkOf`).
* **`nodeC`**: from the numerators of the bases `V`, `W` (exponents `eV`, `eW`), of the children's
  actual blocks (one exponent `e_c`) and a colouring table, with `2α = 2^{-(j+1)}`. It assembles,
  reads the assembly at the exponent `e_c + j + 1` (the scaling by `2α` moves no data), applies
  `𝒢` and multiplies by `V†` and `W`. **`repX_nodeC`**: the result is the actual block at the
  exponent `eNode eV eW hc j e_c = eV + (2^{hc} (3 (e_c + j + 1) + 1) + 4) + eW`.
* **The layout for `l ≥ 4095`** (`shp l`, `cbS l`, `alS l = 2^{-(jcL + 2)}`): the colouring `nodeCol (grpL hl h)`
  reads the group bits of the block index. These are the low bits of its rank (`grpL_testBit`, from
  `encBL`/`grpB`). `nodeColC` tabulates them from `⌊r / n⌋` (`colRep_nodeColC`). **`blkNodeC`**,
  **`repX_blkNodeC`**: the actual block of a node of the layout whose colouring reads the group
  bits. `eNode_EW`: with the bases at the exponent `EW` of the basis words, one node is `eStep` of
  Eq. (246).
* **The recursion** over explicit trees `XTr` (leaf blocks given, the bases of every node):
  `blkGC` (generic) and `blkC` (layout) compute the cells' blocks in a counted loop and then the
  node. **`repX_blkGC`**, **`repX_blkC`** (under the representation and colouring hypotheses of the cited declarations): the counted block of every
  subtree is the actual block `Round.blk`, at the exponent `eBX h`. **`eBX_eq_eB`**: with the leaf
  blocks at the grid exponent and the bases at `EW`, this is the exponent `eB l h` of
  `Algo/Sizes.lean`.
* **Widths**: `bnd_nodeC` (`wNode`), `bnd_blkGC` (`wBX`).
* **Costs under the operand, width and layout hypotheses of the cited declarations** (`mB`, `aB` of `Algo/XGmap.lean`): `nodeC_cost_le` gives `12 · 2^{hc}` products of
  `𝒢` of order `2N`, two products of order `N` and `54` entrywise operations.
  **`blkNodeC_cost_le`**: with `s = 2^{cbS} ≤ N` colours, a node of the layout costs at most
  `(12 s + 16) mB(2N, Z)` for `Z` at least the width of its result, hence
  (**`blkNodeC_cost_le_cQ`**) at most `(12 s + 16) (2N)³ cQ(Z)`, the form of the charge
  `attArith` (`Algo/Compile.lean`). **`blkC_cost_le`**: the cost of the whole recursion is at
  most the explicit recursion `cTree` in the dimensions, exponents and widths.
-/

open Matrix
open scoped BigOperators

namespace Graded

namespace Algo

namespace X

open Exec
open Sec2 hiding cB

/-! ### Ranks of `Fin R × Fin n` -/

section Index

variable {R n : ℕ}

lemma pos_of_fin_mul (r : Fin (R * n)) : 0 < n := by
  have hr : (r : ℕ) < R * n := r.isLt
  rcases Nat.eq_zero_or_pos n with h | h
  · subst h; simp at hr
  · exact h

lemma pos_of_fin_mul' (r : Fin (R * n)) : 0 < R := by
  have hr : (r : ℕ) < R * n := r.isLt
  rcases Nat.eq_zero_or_pos R with h | h
  · subst h; simp at hr
  · exact h

/-- **The block index and the inner rank of a rank** `r = x + n i` of `Fin R × Fin n` (row-major
order, `Rk.instProd`): one counted quotient and one counted remainder. -/
def splitC (r : Fin (R * n)) : Cnt (Fin R × Fin n) :=
  ⟨(⟨(Gen.divC r n).val, Nat.div_lt_of_lt_mul (lt_of_lt_of_eq r.isLt (Nat.mul_comm R n))⟩,
    ⟨(Gen.modC r n).val, Nat.mod_lt _ (pos_of_fin_mul r)⟩),
    (Gen.divC r n).cost + (Gen.modC r n).cost⟩

/-- **The rank `x + n i` of `(i, x)`** in `Fin R × Fin n`: one counted product and one counted
sum. -/
def joinC (i : Fin R) (x : Fin n) : Cnt (Fin (R * n)) :=
  ⟨⟨(addN x (Gen.mulC n i).val).val, by
      have := (finProdFinEquiv (i, x)).isLt
      rwa [finProdFinEquiv_apply_val] at this⟩,
    (Gen.mulC n i).cost + (addN x (Gen.mulC n i).val).cost⟩

lemma splitC_val (r : Fin (R * n)) : (splitC r).val = finProdFinEquiv.symm r := by
  rw [finProdFinEquiv_symm_apply]
  ext
  · simp [splitC, Fin.coe_divNat]
  · simp [splitC, Fin.coe_modNat]

lemma joinC_val (i : Fin R) (x : Fin n) : (joinC i x).val = finProdFinEquiv (i, x) := by
  ext
  simp [joinC, finProdFinEquiv_apply_val]

lemma splitC_cost_le {Z : ℕ} (hZ : R * n < 2 ^ Z) (r : Fin (R * n)) :
    (splitC r).cost ≤ 2 * cB Z := by
  have hr : (r : ℕ) < 2 ^ Z := lt_trans r.isLt hZ
  have hn : n < 2 ^ Z := lt_of_le_of_lt (Nat.le_mul_of_pos_left n (pos_of_fin_mul' r)) hZ
  have := cN_le_cB hr hn
  show cN r n + cN r n ≤ 2 * cB Z
  omega

lemma joinC_cost_le {Z : ℕ} (hZ : R * n < 2 ^ Z) (i : Fin R) (x : Fin n) :
    (joinC i x).cost ≤ 2 * cB Z := by
  have hR : 0 < R := lt_of_le_of_lt (Nat.zero_le _) i.isLt
  have hn0 : 0 < n := lt_of_le_of_lt (Nat.zero_le _) x.isLt
  have hn : n < 2 ^ Z := lt_of_le_of_lt (Nat.le_mul_of_pos_left n hR) hZ
  have hi : (i : ℕ) < 2 ^ Z :=
    lt_of_le_of_lt (le_trans i.isLt.le (Nat.le_mul_of_pos_right R hn0)) hZ
  have hx : (x : ℕ) < 2 ^ Z := lt_trans x.isLt hn
  have hxi : (x : ℕ) + n * i < R * n := by
    have := (finProdFinEquiv (i, x)).isLt
    rwa [finProdFinEquiv_apply_val] at this
  have hni : n * i < 2 ^ Z := by omega
  have h1 := cN_le_cB hn hi
  have h2 := cN_le_cB hx hni
  show cN n i + cN x (n * i) ≤ 2 * cB Z
  omega

/-- **The counted assembly** `[C_c]` (`Sec5.asm`) of cell matrices of order `n`: the block index
and the inner rank of every rank (`splitC`), then one operation per entry. -/
def asmC (Xc : Fin R × Fin R → DM n n) : Cnt (DM (R * n) (R * n)) := do
  let sp ← tabC (R * n) splitC
  tab2C (R * n) (R * n) fun r s => pure (Xc ((sp r).1, (sp s).1) (sp r).2 (sp s).2)

/-- **The counted block of cell `c`** (`Sec5.blkOf`) of a matrix of order `R n`: the ranks of the
rows of block row `c.1` and of the columns of block column `c.2` (`joinC`), then one operation per
entry. -/
def blkOfC (X : DM (R * n) (R * n)) (c : Fin R × Fin R) : Cnt (DM n n) := do
  let ri ← tabC n fun x => joinC c.1 x
  let rj ← tabC n fun y => joinC c.2 y
  subMD ri rj X

lemma asmC_val (Xc : Fin R × Fin R → DM n n) :
    (asmC Xc).val = fun r s => Xc ((finProdFinEquiv.symm r).1, (finProdFinEquiv.symm s).1)
      (finProdFinEquiv.symm r).2 (finProdFinEquiv.symm s).2 := by
  simp [asmC, splitC_val]

lemma blkOfC_val (X : DM (R * n) (R * n)) (c : Fin R × Fin R) :
    (blkOfC X c).val = fun x y => X (finProdFinEquiv (c.1, x)) (finProdFinEquiv (c.2, y)) := by
  simp [blkOfC, subMD_val, joinC_val]

lemma bnd_asmC {w : ℕ} {Xc : Fin R × Fin R → DM n n} (hc : ∀ c, Bnd w (Xc c)) :
    Bnd w (asmC Xc).val := fun r s => by
  rw [asmC_val]; exact hc _ _ _

lemma bnd_blkOfC {w : ℕ} {X : DM (R * n) (R * n)} (hX : Bnd w X) (c : Fin R × Fin R) :
    Bnd w (blkOfC X c).val := fun x y => by
  rw [blkOfC_val]; exact hX _ _

lemma asmC_cost_le {Z : ℕ} (hZ : R * n < 2 ^ Z) (Xc : Fin R × Fin R → DM n n) :
    (asmC Xc).cost ≤ R * n * (2 * cB Z + 1) + R * n * (R * n + 1) := by
  simp only [asmC, cost_bind]
  have h1 := tabC_cost_le (B := 2 * cB Z) splitC (splitC_cost_le hZ)
  have h2 := tab2C_cost_le (B := 0) (fun (r s : Fin (R * n)) => (pure (Xc
    (((tabC (R * n) splitC).val r).1, ((tabC (R * n) splitC).val s).1)
    ((tabC (R * n) splitC).val r).2 ((tabC (R * n) splitC).val s).2) : Cnt (ℤ × ℤ)))
    fun _ _ => le_refl _
  simp only [zero_add, mul_one] at h2
  omega

lemma blkOfC_cost_le {Z : ℕ} (hZ : R * n < 2 ^ Z) (X : DM (R * n) (R * n))
    (c : Fin R × Fin R) : (blkOfC X c).cost ≤ 2 * (n * (2 * cB Z + 1)) + n * (n + 1) := by
  simp only [blkOfC, cost_bind]
  have h1 := tabC_cost_le (B := 2 * cB Z) (fun x => joinC c.1 x) (joinC_cost_le hZ c.1)
  have h2 := tabC_cost_le (B := 2 * cB Z) (fun y => joinC c.2 y) (joinC_cost_le hZ c.2)
  have h3 := subMD_cost_le ((tabC n fun x => joinC c.1 x).val)
    ((tabC n fun y => joinC c.2 y).val) X
  omega

end Index

/-! ### Assembly and cell blocks on the data index -/

section Data

open Sec5

variable {sh : Shape}

/-- The rank of `(i, y)` in the data index at height `k + 1`. -/
lemma rk_Ix_succ {k : ℕ} (p : Ix sh (k + 1)) :
    (Rk.rk p : Fin (Rk.card (Ix sh (k + 1)))) = finProdFinEquiv (p.1, Rk.rk p.2) := rfl

/-- **The assembly is represented by the counted assembly.** -/
theorem RepX.asm {k ec : ℕ} {Xc : Cell sh k → DM (Rk.card (Ix sh k)) (Rk.card (Ix sh k))}
    {C : Cell sh k → Mat sh k} (hC : ∀ c, RepX ec (Xc c) (C c)) :
    RepX (ι := Ix sh (k + 1)) ec (asmC Xc).val (Sec5.asm C) := by
  intro p q
  rw [asmC_val, toC_apply, rk_Ix_succ, rk_Ix_succ, Equiv.symm_apply_apply,
    Equiv.symm_apply_apply, Sec5.asm_apply]
  exact hC (p.1, q.1) p.2 q.2

/-- **The cell blocks are represented by the counted cell blocks.** -/
theorem RepX.blkOf {k e : ℕ} {X : DM (Rk.card (Ix sh (k + 1))) (Rk.card (Ix sh (k + 1)))}
    {M : Mat sh (k + 1)} (hX : RepX e X M) (c : Cell sh k) :
    RepX e (blkOfC (R := sh.R k) (n := Rk.card (Ix sh k)) X c).val (Sec5.blkOf M c) := by
  intro x y
  rw [blkOfC_val, toC_apply, Sec5.blkOf_apply]
  exact hX (c.1, x) (c.2, y)

end Data

/-! ### The actual block of a node -/

section Node

open Sec5

variable {sh : Shape} {cb : ℕ → ℕ}

/-- The exponent of the actual block of a node: `eV + (s (3 (e_c + j + 1) + 1) + 4) + eW` for the
bases at the exponents `eV`, `eW`, the children's blocks at `e_c`, `s = 2^{hc}` colours and
`2α = 2^{-(j+1)}`. -/
def eNode (eV eW hc j ec : ℕ) : ℕ := eV + eG hc (ec + (j + 1)) + eW

/-- **The counted actual block of a node** (Eq. (104)), `V† 𝒢(2α [C_c]) W`, from the numerators of
the bases, of the children's actual blocks (all at the exponent `ec`) and the colouring table
`gt`, for `2α = 2^{-(j+1)}`: the assembly, then `𝒢` of the assembly read at the exponent
`ec + j + 1` (the scaling by `2α` moves no data), then two products. -/
def nodeC {R n hc : ℕ} (ec j : ℕ) (gt : Fin (R * n) → Col hc) (XV XW : DM (R * n) (R * n))
    (Xc : Fin R × Fin R → DM n n) : Cnt (DM (R * n) (R * n)) := do
  let A ← asmC Xc
  let G ← gmapC gt (ec + (j + 1)) A
  let Vt ← ctD XV
  let VG ← mulD Vt G
  mulD VG XW

lemma two_smul_al_smul {j : ℕ} {a : ℝ} (ha : a = (1 / 2) ^ (j + 2)) {ι : Type*}
    (M : Matrix ι ι ℂ) : (2 : ℂ) • ((a : ℂ) • M) = ((2 : ℂ) ^ (j + 1))⁻¹ • M := by
  rw [smul_smul, ha]
  congr 1
  push_cast
  rw [pow_succ (1 / 2 : ℂ) (j + 1), one_div, inv_pow]
  field_simp

/-- **The actual block of a node is represented by the counted node** (Eq. (104)): for the bases
`V`, `W` represented at `eV`, `eW`, the children's actual blocks at `ec`, the colouring read from
the table `gt` and `α = 2^{-(j+2)}`, at the exponent `eNode eV eW (cb h) j ec`. -/
theorem repX_nodeC {g : ℝ} {al : ℕ → ℝ} {h ec j eV eW : ℕ} (hal : al h = (1 / 2) ^ (j + 2))
    (B : Round.Bases sh cb (h + 1)) (A : Mat sh (h + 1)) (ω : Round.Om sh (h + 1))
    {gt : Fin (Rk.card (Ix sh (h + 1))) → Col (cb h)} (hg : ColRep gt B.1.γ)
    {XV XW : DM (Rk.card (Ix sh (h + 1))) (Rk.card (Ix sh (h + 1)))}
    (hV : RepX eV XV B.1.V) (hW : RepX eW XW B.1.W)
    {Xc : Cell sh h → DM (Rk.card (Ix sh h)) (Rk.card (Ix sh h))}
    (hc : ∀ c, RepX ec (Xc c) (Round.blk g al h (B.2 c) (Round.tgt al B.1 A c) (ω c))) :
    RepX (eNode eV eW (cb h) j ec)
      (nodeC (R := sh.R h) (n := Rk.card (Ix sh h)) ec j gt XV XW Xc).val
      (Round.blk g al (h + 1) B A ω) := by
  have hA := (RepX.asm hc).exp (j + 1)
  rw [← two_smul_al_smul hal] at hA
  have hR := (hV.ct.mul (RepX.Gmap hg hA)).mul hW
  simp only [nodeC, val_bind]
  exact hR

/-! ### The colouring of the layout -/

/-- **The counted colouring table of a node of the layout** at height `k + 1`: for every rank `r`
of `Ix (k + 1) = Fin R × Ix k` the `hc` group bits of its block index `⌊r / n⌋` (one quotient and
`hc` bit tests). -/
def nodeColC (R n hc : ℕ) : Cnt (Fin (R * n) → Col hc) :=
  tabC (R * n) fun r => do
    let q ← Gen.divC r n
    tabC hc fun b => Gen.testBitC q b

lemma nodeColC_val (R n hc : ℕ) (r : Fin (R * n)) (b : Fin hc) :
    (nodeColC R n hc).val r b = ((r : ℕ) / n).testBit b := by
  simp [nodeColC]

lemma nodeColC_cost_le {R n hc Z : ℕ} (hZ : R * n < 2 ^ Z) (hcZ : hc < 2 ^ Z) :
    (nodeColC R n hc).cost ≤ R * n * (cB Z + hc * (cB Z + 1) + 1) := by
  refine tabC_cost_le _ fun r => ?_
  have hr : (r : ℕ) < 2 ^ Z := lt_trans r.isLt hZ
  have hn : n < 2 ^ Z := lt_of_le_of_lt (Nat.le_mul_of_pos_left n (pos_of_fin_mul' r)) hZ
  have hq : (r : ℕ) / n < 2 ^ Z := lt_of_le_of_lt (Nat.div_le_self _ _) hr
  simp only [cost_bind, Gen.divC_cost, Gen.divC_val]
  have h1 := cN_le_cB hr hn
  have h2 := tabC_cost_le (B := cB Z) (fun b : Fin hc => Gen.testBitC ((r : ℕ) / n) b)
    fun b => by
      simp only [Gen.testBitC_cost]
      exact cN_le_cB hq (lt_trans b.isLt hcZ)
  omega

open Round in
/-- **The group bits of a block index** of the layout (`grpL`, read from `encBL`/`grpB`) are the low
bits of the index: bit `b` of `grpL hl h i` is bit `b` of `i`. -/
theorem grpL_testBit {l : ℕ} (hl : 4095 ≤ l) (h : ℕ) (i : Fin ((shp l).R h)) (b : Fin (hcL l h)) :
    grpL hl h i b = (i : ℕ).testBit b := by
  simp only [grpL, Prog.grpB, Function.comp_apply, encBL, Rk.eqvOfCard, Equiv.symm_trans_apply]
  rw [Nat.testBit_eq_decide_div_mod_eq]
  simp only [Rk.eqv, Equiv.coe_fn_symm_mk, finCongr_symm, finCongr_apply]
  show (Rk.unrk (α := Bits (Prog.FW (hcL l h) (jcL l h))) (Fin.cast _ i)) (Sum.inl b) = _
  simp only [Rk.unrk, Equiv.arrowCongr_symm, Equiv.arrowCongr_apply, Function.comp_apply,
    Equiv.symm_symm, Equiv.refl_symm, Equiv.refl_apply]
  rw [finFunctionFinEquiv_symm_apply_val]
  rfl

open Round in
/-- **The counted table represents the colouring of the layout** `nodeCol (grpL hl h)`: the rank of
`(i, y)` is `rk y + n i`, whose quotient by `n` is `i`. -/
theorem colRep_nodeColC {l : ℕ} (hl : 4095 ≤ l) (h : ℕ) :
    ColRep (ι := Ix (shp l) (h + 1))
      (nodeColC ((shp l).R h) (Rk.card (Ix (shp l) h)) (cbS l h)).val
      (Sec2.nodeCol (grpL hl h)) := by
  intro p
  funext b
  rw [nodeColC_val, rk_Ix_succ, finProdFinEquiv_apply_val]
  have hy : (Rk.rk p.2 : ℕ) < Rk.card (Ix (shp l) h) := (Rk.rk p.2).isLt
  have hn : 0 < Rk.card (Ix (shp l) h) := lt_of_le_of_lt (Nat.zero_le _) hy
  simp only
  rw [Nat.add_mul_div_left _ _ hn, Nat.div_eq_of_lt hy, zero_add]
  exact (grpL_testBit hl h p.1 b).symm

/-- **The counted actual block of a node of the layout** at height `h + 1`: the colouring table of
the group bits (`nodeColC`), then `nodeC` with `2α = 2^{-(jc + 1)}`. -/
def blkNodeC (l h ec : ℕ)
    (XV XW : DM (Rk.card (Ix (Round.shp l) (h + 1))) (Rk.card (Ix (Round.shp l) (h + 1))))
    (Xc : Cell (Round.shp l) h → DM (Rk.card (Ix (Round.shp l) h)) (Rk.card (Ix (Round.shp l) h))) :
    Cnt (DM (Rk.card (Ix (Round.shp l) (h + 1))) (Rk.card (Ix (Round.shp l) (h + 1)))) := do
  let gt ← nodeColC ((Round.shp l).R h) (Rk.card (Ix (Round.shp l) h)) (Round.cbS l h)
  nodeC ec (Round.jcL l h) gt XV XW Xc

open Round in
/-- **The actual block of a node of the layout is represented by the counted node**: for a node
whose colouring reads the group bits (`nodeCol (grpL hl h)`, as in `ColOK`), bases represented at
`eV`, `eW` and children's actual blocks at `ec`, at the exponent
`eNode eV eW (cbS l h) (jcL l h) ec` (`α = alS l h = 2^{-(jc + 2)}`, `alS_eq`). -/
theorem repX_blkNodeC {l : ℕ} (hl : 4095 ≤ l) {g : ℝ} {h ec eV eW : ℕ}
    (B : Bases (shp l) (cbS l) (h + 1)) (A : Mat (shp l) (h + 1)) (ω : Om (shp l) (h + 1))
    (hcol : B.1.γ = Sec2.nodeCol (grpL hl h))
    {XV XW : DM (Rk.card (Ix (shp l) (h + 1))) (Rk.card (Ix (shp l) (h + 1)))}
    (hV : RepX eV XV B.1.V) (hW : RepX eW XW B.1.W)
    {Xc : Cell (shp l) h → DM (Rk.card (Ix (shp l) h)) (Rk.card (Ix (shp l) h))}
    (hc : ∀ c, RepX ec (Xc c) (blk g (alS l) h (B.2 c) (tgt (alS l) B.1 A c) (ω c))) :
    RepX (eNode eV eW (cbS l h) (jcL l h) ec) (blkNodeC l h ec XV XW Xc).val
      (blk g (alS l) (h + 1) B A ω) := by
  have hg : ColRep (nodeColC ((shp l).R h) (Rk.card (Ix (shp l) h)) (cbS l h)).val B.1.γ := by
    rw [hcol]; exact colRep_nodeColC hl h
  have := repX_nodeC (alS_eq hl h) B A ω hg hV hW hc
  simp only [blkNodeC, val_bind]
  exact this

/-- With the bases at the exponent `EW` of the basis words, one node raises the exponent as
`eStep` of Eq. (246) (`Algo/Sizes.lean`). -/
lemma eNode_EW (l h e : ℕ) :
    eNode (EW l) (EW l) (Round.cbS l h) (Round.jcL l h) e = eStep l h e := by
  unfold eNode eG eF eStep
  ring

end Node

/-! ### The recursion over a tree -/

section Tree

open Sec5

variable {sh : Shape} {cb : ℕ → ℕ}

/-- **Explicit data of a subtree of height `h`**: at a leaf the numerators of its actual (rounded)
block; at an internal node the numerators of its bases `V`, `W` and one subtree per cell. -/
abbrev XTr (sh : Shape) : ℕ → Type
  | 0 => DM (Rk.card (Ix sh 0)) (Rk.card (Ix sh 0))
  | h + 1 => (DM (Rk.card (Ix sh (h + 1))) (Rk.card (Ix sh (h + 1))) ×
      DM (Rk.card (Ix sh (h + 1))) (Rk.card (Ix sh (h + 1)))) × (Cell sh h → XTr sh h)

/-- The exponents of the executed actual blocks: `eL` at the leaves and `eNode` at the internal
nodes (bases at `eV h`, `eW h`, colour bits `cb h`, `2α_h = 2^{-(j h + 1)}`). -/
def eBX (cb : ℕ → ℕ) (eL : ℕ) (eV eW j : ℕ → ℕ) : ℕ → ℕ
  | 0 => eL
  | h + 1 => eNode (eV h) (eW h) (cb h) (j h) (eBX cb eL eV eW j h)

/-- **The counted actual blocks of a subtree** (Eq. (104)), bottom-up: the leaf blocks are given; at
an internal node the actual blocks of all cells (a counted loop over the cells), the colouring
table `gtC h`, then the node (`nodeC`). -/
def blkGC (eL : ℕ) (eV eW j : ℕ → ℕ)
    (gtC : ∀ h, Cnt (Fin (Rk.card (Ix sh (h + 1))) → Col (cb h))) :
    (h : ℕ) → XTr sh h → Cnt (DM (Rk.card (Ix sh h)) (Rk.card (Ix sh h)))
  | 0, T => pure T
  | h + 1, T => do
    let C ← tab2C (sh.R h) (sh.R h) fun i i' => blkGC eL eV eW j gtC h (T.2 (i, i'))
    let gt ← gtC h
    nodeC (eBX cb eL eV eW j h) (j h) gt T.1.1 T.1.2 fun c => C c.1 c.2

/-- **The explicit tree represents the abstract one**: the leaf blocks at the exponent `eL`, the
bases of every internal node at `eV h`, `eW h`, and the colouring of every node read from the
table computed by `gtC h`. -/
def TrRep (g : ℝ) (al : ℕ → ℝ) (eL : ℕ) (eV eW : ℕ → ℕ)
    (gtC : ∀ h, Cnt (Fin (Rk.card (Ix sh (h + 1))) → Col (cb h))) :
    (h : ℕ) → XTr sh h → Round.Bases sh cb h → Mat sh h → Round.Om sh h → Prop
  | 0, T, _, A, ω => RepX eL T (Sec5.rnd g A ω)
  | h + 1, T, B, A, ω => RepX (eV h) T.1.1 B.1.V ∧ RepX (eW h) T.1.2 B.1.W ∧
      ColRep (gtC h).val B.1.γ ∧
      ∀ c, TrRep g al eL eV eW gtC h (T.2 c) (B.2 c) (Round.tgt al B.1 A c) (ω c)

/-- **The actual blocks are represented by the counted recursion** (by induction on the height):
for `α_h = 2^{-(j h + 2)}` and an explicit tree representing the abstract one, the counted block
of every subtree is at the exponent `eBX h`. -/
theorem repX_blkGC {g : ℝ} {al : ℕ → ℝ} {eL : ℕ} {eV eW j : ℕ → ℕ}
    {gtC : ∀ h, Cnt (Fin (Rk.card (Ix sh (h + 1))) → Col (cb h))}
    (hal : ∀ h, al h = (1 / 2) ^ (j h + 2)) :
    ∀ (h : ℕ) (T : XTr sh h) (B : Round.Bases sh cb h) (A : Mat sh h) (ω : Round.Om sh h),
      TrRep g al eL eV eW gtC h T B A ω →
        RepX (eBX cb eL eV eW j h) (blkGC eL eV eW j gtC h T).val (Round.blk g al h B A ω)
  | 0, _, _, _, _, hT => hT
  | h + 1, T, B, A, ω, ⟨hV, hW, hg, hch⟩ => by
    have hc : ∀ c : Cell sh h, RepX (eBX cb eL eV eW j h)
        ((tab2C (sh.R h) (sh.R h) fun i i' => blkGC eL eV eW j gtC h (T.2 (i, i'))).val c.1 c.2)
        (Round.blk g al h (B.2 c) (Round.tgt al B.1 A c) (ω c)) := by
      intro c
      rw [tab2C_val]
      exact repX_blkGC hal h (T.2 c) (B.2 c) _ (ω c) (hch c)
    have := repX_nodeC (hal h) B A ω hg hV hW hc
    simp only [blkGC, val_bind]
    exact this

/-- The exact cost of one level of the recursion: the cells' subtrees, the loop over the cells,
the colouring table and the node. -/
lemma blkGC_cost_succ (eL : ℕ) (eV eW j : ℕ → ℕ)
    (gtC : ∀ h, Cnt (Fin (Rk.card (Ix sh (h + 1))) → Col (cb h))) (h : ℕ) (T : XTr sh (h + 1)) :
    (blkGC eL eV eW j gtC (h + 1) T).cost =
      (∑ i : Fin (sh.R h), ((∑ i' : Fin (sh.R h), (blkGC eL eV eW j gtC h (T.2 (i, i'))).cost)
        + sh.R h)) + sh.R h + (gtC h).cost +
      (nodeC (eBX cb eL eV eW j h) (j h) (gtC h).val T.1.1 T.1.2 fun c =>
        (tab2C (sh.R h) (sh.R h) fun i i' => blkGC eL eV eW j gtC h (T.2 (i, i'))).val
          c.1 c.2).cost := by
  simp only [blkGC, cost_bind, tab2C, tabC_cost]
  ring

/-! ### The layout -/

open Round

/-- The colouring tables of the layout: the group bits (`nodeColC`). -/
def gtL (l h : ℕ) : Cnt (Fin (Rk.card (Ix (shp l) (h + 1))) → Col (cbS l h)) :=
  nodeColC ((shp l).R h) (Rk.card (Ix (shp l) h)) (cbS l h)

/-- **The counted actual blocks of a subtree of the layout**: `blkGC` with `2α_h = 2^{-(jc_h + 1)}`
and the colouring tables of the group bits. -/
def blkC (l eL : ℕ) (eV eW : ℕ → ℕ) :
    (h : ℕ) → XTr (shp l) h → Cnt (DM (Rk.card (Ix (shp l) h)) (Rk.card (Ix (shp l) h))) :=
  blkGC (cb := cbS l) eL eV eW (jcL l) (gtL l)

/-- The representation of the explicit data of a subtree of the layout: the leaf blocks (computed
by the leaf rounding) at the exponent `eL` and the bases of every internal node at `eV h`,
`eW h`. -/
def TrRepL (l : ℕ) (g : ℝ) (eL : ℕ) (eV eW : ℕ → ℕ) :
    (h : ℕ) → XTr (shp l) h → Bases (shp l) (cbS l) h → Mat (shp l) h → Om (shp l) h → Prop
  | 0, T, _, A, ω => RepX eL T (Sec5.rnd g A ω)
  | h + 1, T, B, A, ω => RepX (eV h) T.1.1 B.1.V ∧ RepX (eW h) T.1.2 B.1.W ∧
      ∀ c, TrRepL l g eL eV eW h (T.2 c) (B.2 c) (tgt (alS l) B.1 A c) (ω c)

lemma trRep_of_L {l : ℕ} (hl : 4095 ≤ l) {g : ℝ} {eL : ℕ} {eV eW : ℕ → ℕ} :
    ∀ (h : ℕ) (T : XTr (shp l) h) (B : Bases (shp l) (cbS l) h) (A : Mat (shp l) h)
      (ω : Om (shp l) h), ColOK (grpL hl) h B → TrRepL l g eL eV eW h T B A ω →
        TrRep g (alS l) eL eV eW (gtL l) h T B A ω
  | 0, _, _, _, _, _, hT => hT
  | h + 1, T, B, A, ω, ⟨hcol, hcolc⟩, ⟨hV, hW, hch⟩ =>
    ⟨hV, hW, by rw [hcol]; exact colRep_nodeColC hl h,
      fun c => trRep_of_L hl h (T.2 c) (B.2 c) _ (ω c) (hcolc c) (hch c)⟩

/-- **The actual blocks of the layout are represented by the counted recursion**: for a tree whose
colourings read the group bits (`ColOK`) and explicit data representing its leaf blocks and
bases, the counted block of every subtree is the actual block of Eq. (104) at the exponent
`eBX (cbS l) eL eV eW (jcL l) h`. -/
theorem repX_blkC {l : ℕ} (hl : 4095 ≤ l) {g : ℝ} {eL : ℕ} {eV eW : ℕ → ℕ} (h : ℕ)
    (T : XTr (shp l) h) (B : Bases (shp l) (cbS l) h) (A : Mat (shp l) h) (ω : Om (shp l) h)
    (hcol : ColOK (grpL hl) h B) (hT : TrRepL l g eL eV eW h T B A ω) :
    RepX (eBX (cbS l) eL eV eW (jcL l) h) (blkC l eL eV eW h T).val (blk g (alS l) h B A ω) :=
  repX_blkGC (fun k => alS_eq hl k) h T B A ω (trRep_of_L hl h T B A ω hcol hT)

/-- **The exponents are those of Eq. (246)**: with the leaf blocks at the grid exponent and the
bases at the exponent `EW` of the basis words, the executed block at height `h` is at the exponent
`eB l h` of `Algo/Sizes.lean`. -/
theorem eBX_eq_eB (l : ℕ) : ∀ h, eBX (cbS l) (gridExp l) (fun _ => EW l) (fun _ => EW l) (jcL l) h =
    eB l h
  | 0 => rfl
  | h + 1 => by
    rw [eBX, eBX_eq_eB l h, eNode_EW]
    rfl

/-- **The executed blocks at the exponents of Eq. (246)**: for `l ≥ 4095` with `ColOK` and `TrRepL`, the leaf blocks at the grid exponent
and the bases at the exponent `EW` give the counted block of every subtree as the actual block at the
exponent `eB l h`. -/
theorem repX_blkC_eB {l : ℕ} (hl : 4095 ≤ l) {g : ℝ} (h : ℕ) (T : XTr (shp l) h)
    (B : Bases (shp l) (cbS l) h) (A : Mat (shp l) h) (ω : Om (shp l) h)
    (hcol : ColOK (grpL hl) h B)
    (hT : TrRepL l g (gridExp l) (fun _ => EW l) (fun _ => EW l) h T B A ω) :
    RepX (eB l h) (blkC l (gridExp l) (fun _ => EW l) (fun _ => EW l) h T).val
      (blk g (alS l) h B A ω) :=
  (repX_blkC hl h T B A ω hcol hT).congr_exp (eBX_eq_eB l h)

end Tree

/-! ### Widths and costs of a node -/

section NodeCost

/-- The width of the actual block of a node of order `N`: `wV + wG + wW + 2 (1 + ⌈log₂ N⌉)` for the
bases below `2^{wV}`, `2^{wW}` and the children's blocks below `2^{wc}`, at the exponent `ec`. -/
def wNode (N hc ec j wV wW wc : ℕ) : ℕ :=
  wV + wG N hc (ec + (j + 1)) wc + 1 + Nat.clog 2 N + wW + 1 + Nat.clog 2 N

lemma four_le_cB (Z : ℕ) : 4 ≤ cB Z := by
  unfold cB
  have := Nat.one_le_pow 2 (2 * Z + 1) (by omega)
  omega

lemma lin_le_aB (m Z : ℕ) : m * (2 * cB Z + 1) ≤ aB m Z := by
  unfold aB
  rcases Nat.eq_zero_or_pos m with h | h
  · subst h; simp
  · refine Nat.mul_le_mul_left _ ?_
    nlinarith

/-- **Three products' worth of entrywise operations**: `3 m aB ≤ mB`. -/
lemma three_mul_aB_le (m Z : ℕ) : 3 * m * aB m Z ≤ mB m Z := by
  unfold aB mB
  have hc : 4 ≤ cB Z := four_le_cB Z
  rcases Nat.eq_zero_or_pos m with h | h
  · subst h; simp
  · have h1 : m ^ 3 * 4 ≤ m ^ 3 * cB Z := Nat.mul_le_mul_left _ hc
    have h2 : m ^ 2 ≤ m ^ 3 := Nat.pow_le_pow_right h (by norm_num)
    have h3 : m ≤ m ^ 2 := by nlinarith
    nlinarith

/-- **Width of the actual block of a node.** -/
lemma bnd_nodeC {R n hc : ℕ} (ec j : ℕ) (gt : Fin (R * n) → Col hc)
    {XV XW : DM (R * n) (R * n)} {Xc : Fin R × Fin R → DM n n} {wV wW wc : ℕ}
    (hV : Bnd wV XV) (hW : Bnd wW XW) (hXc : ∀ c, Bnd wc (Xc c)) :
    Bnd (wNode (R * n) hc ec j wV wW wc) (nodeC ec j gt XV XW Xc).val := by
  simp only [nodeC, val_bind]
  have hG := bnd_gmapC gt (e := ec + (j + 1)) (bnd_asmC hXc)
  exact (bnd_mulD (bnd_mulD (bnd_ctD hV) hG) hW).mono (by unfold wNode; omega)

/-- **The cost of a node**: `𝒢` (`12 · 2^{hc}` products of order `2N`), the assembly, a conjugate
transpose and two products of order `N = R n`, all numerators below `2^Z`. -/
theorem nodeC_cost_le {R n hc : ℕ} (ec j : ℕ) (gt : Fin (R * n) → Col hc)
    {XV XW : DM (R * n) (R * n)} {Xc : Fin R × Fin R → DM n n} {wV wW wc Z : ℕ}
    (hV : Bnd wV XV) (hW : Bnd wW XW) (hXc : ∀ c, Bnd wc (Xc c)) (hh : hc ≤ Z)
    (hZ : wNode (R * n) hc ec j wV wW wc ≤ Z) :
    (nodeC ec j gt XV XW Xc).cost ≤
      2 ^ hc * (12 * mB (2 * (R * n)) Z + 16 * aB (2 * (R * n)) Z + 20) +
        2 * mB (2 * (R * n)) Z + 54 * aB (2 * (R * n)) Z := by
  have hN : R * n ≤ 2 * (R * n) := by omega
  have hNN : R * n + R * n = 2 * (R * n) := by ring
  unfold wNode at hZ
  have hlt : R * n < 2 ^ Z := lt_two_pow_of_clog (by omega)
  have c1 := asmC_cost_le hlt Xc
  have c1a := (lin_le_aB (R * n) Z).trans (aB_mono hN le_rfl)
  have c1b := (small_le_aB (m := R * n) (Z := Z)).trans (aB_mono hN le_rfl)
  have c2 := gmapC_cost_le gt (e := ec + (j + 1)) (bnd_asmC hXc) hh (Z := Z) (by omega)
  rw [hNN] at c2
  have hG := bnd_gmapC gt (e := ec + (j + 1)) (bnd_asmC hXc)
  have c3 := (ctD_cost_le' hV (Z := Z) (by omega)).trans (aB_mono hN le_rfl)
  have c4 := (mulD_cost_le' (bnd_ctD hV) hG (Z := Z) (by omega)).trans (mB_mono hN le_rfl)
  have c5 := (mulD_cost_le' (bnd_mulD (bnd_ctD hV) hG) hW (Z := Z) (by omega)).trans
    (mB_mono hN le_rfl)
  simp only [nodeC, cost_bind]
  omega

/-- **The comparison with the charge of Section 8**: if the number `s` of colours is at most the
order `N`, the bound of `nodeC_cost_le` with one more entrywise operation (the colouring table) is
at most `12 s + 16` products of order `2N`: the entrywise operations cost at most `14` products. -/
lemma node_bound_le {N s Z : ℕ} (hs : s ≤ N) (hN : 1 ≤ N) :
    s * (12 * mB (2 * N) Z + 16 * aB (2 * N) Z + 20) + 2 * mB (2 * N) Z + 55 * aB (2 * N) Z ≤
      (12 * s + 16) * mB (2 * N) Z := by
  have k1 : s * aB (2 * N) Z ≤ N * aB (2 * N) Z := Nat.mul_le_mul_right _ hs
  have k2 : aB (2 * N) Z ≤ N * aB (2 * N) Z := Nat.le_mul_of_pos_left _ hN
  have k3 : 6 * (N * aB (2 * N) Z) ≤ mB (2 * N) Z := by
    have := three_mul_aB_le (2 * N) Z
    have e : 3 * (2 * N) * aB (2 * N) Z = 6 * (N * aB (2 * N) Z) := by ring
    omega
  have k4 : 10 * N ≤ mB (2 * N) Z := by
    have hc := four_le_cB Z
    have h1 : 64 ≤ 8 * (2 * N) * cB Z := by nlinarith
    have h2 : 5 ≤ 2 * N * (8 * (2 * N) * cB Z + 1) + 1 := by nlinarith
    calc 10 * N = 2 * N * 5 := by ring
      _ ≤ 2 * N * (2 * N * (8 * (2 * N) * cB Z + 1) + 1) := Nat.mul_le_mul_left _ h2
  have e1 : s * (12 * mB (2 * N) Z + 16 * aB (2 * N) Z + 20) =
      12 * (s * mB (2 * N) Z) + 16 * (s * aB (2 * N) Z) + 20 * s := by ring
  have e2 : (12 * s + 16) * mB (2 * N) Z = 12 * (s * mB (2 * N) Z) + 16 * mB (2 * N) Z := by
    ring
  omega

/-- **The products of order `M` in the cost model of Section 8**: `mB M Z ≤ M³ cQ(Z)` for `Z ≥ 6`
(`cQ s = 16 (s + 1)³`, `Algo/PsdSize.lean`). -/
lemma mB_le_cQ {M Z : ℕ} (hM : 1 ≤ M) (hZ : 6 ≤ Z) : mB M Z ≤ M ^ 3 * Psd.cQ Z := by
  have hp : 8 * cB Z + 2 ≤ Psd.cQ Z := by
    obtain ⟨t, rfl⟩ : ∃ t, Z = t + 6 := ⟨Z - 6, by omega⟩
    unfold cB Psd.cQ
    ring_nf
    omega
  have h2 : M ^ 2 ≤ M ^ 3 := Nat.pow_le_pow_right hM (by norm_num)
  have h3 : M ≤ M ^ 3 := by
    calc M = M ^ 1 := (pow_one M).symm
      _ ≤ M ^ 3 := Nat.pow_le_pow_right hM (by norm_num)
  calc mB M Z = 8 * cB Z * M ^ 3 + M ^ 2 + M := by unfold mB; ring
    _ ≤ M ^ 3 * (8 * cB Z + 2) := by nlinarith
    _ ≤ M ^ 3 * Psd.cQ Z := Nat.mul_le_mul_left _ hp

open Sec5

/-- The number of ranks of the data index is its dimension. -/
lemma rk_card_Ix (sh : Shape) (k : ℕ) : Rk.card (Ix sh k) = sh.dim k := by
  rw [Rk.card_eq_fintypeCard, card_Ix]

open Round in
/-- The number `s = 2^{cb}` of colours of a node of the layout is at most its order. -/
lemma two_pow_cbS_le {l : ℕ} (hl : 4095 ≤ l) (h : ℕ) :
    2 ^ cbS l h ≤ Rk.card (Ix (shp l) (h + 1)) := by
  have h1 : 2 ^ cbS l h ≤ (shp l).R h :=
    Nat.pow_le_pow_right (by norm_num) (ff_le_uu hl h)
  have h2 : 1 ≤ Rk.card (Ix (shp l) h) := by
    rw [rk_card_Ix]; exact dim_pos _ h
  calc 2 ^ cbS l h ≤ (shp l).R h := h1
    _ ≤ (shp l).R h * Rk.card (Ix (shp l) h) := Nat.le_mul_of_pos_right _ h2

open Round in
/-- **The cost of a node of the layout** (colouring table and node): at most
`(12 s + 16)` products of order `2N` (`s = 2^{cb}` colours, `N` the order at height `h + 1`), all
numerators below `2^Z` for `Z` at least the width `wNode` of the result; compare `attArith` of
`Algo/Compile.lean`. -/
theorem blkNodeC_cost_le {l : ℕ} (hl : 4095 ≤ l) {h ec : ℕ}
    {XV XW : DM (Rk.card (Ix (shp l) (h + 1))) (Rk.card (Ix (shp l) (h + 1)))}
    {Xc : Cell (shp l) h → DM (Rk.card (Ix (shp l) h)) (Rk.card (Ix (shp l) h))}
    {wV wW wc Z : ℕ} (hV : Bnd wV XV) (hW : Bnd wW XW) (hXc : ∀ c, Bnd wc (Xc c))
    (hZ : wNode (Rk.card (Ix (shp l) (h + 1))) (cbS l h) ec (jcL l h) wV wW wc ≤ Z) :
    (blkNodeC l h ec XV XW Xc).cost ≤
      (12 * 2 ^ cbS l h + 16) * mB (2 * Rk.card (Ix (shp l) (h + 1))) Z := by
  have hs := two_pow_cbS_le hl h
  have hN1 : 1 ≤ Rk.card (Ix (shp l) (h + 1)) := le_trans Nat.one_le_two_pow hs
  have hZ' := hZ
  unfold wNode at hZ'
  have hcl : cbS l h ≤ Nat.clog 2 (Rk.card (Ix (shp l) (h + 1))) := by
    have := hs.trans (Nat.le_pow_clog (by norm_num : 1 < 2) (Rk.card (Ix (shp l) (h + 1))))
    exact (Nat.pow_le_pow_iff_right (by norm_num : 1 < 2)).1 this
  have hlt : Rk.card (Ix (shp l) (h + 1)) < 2 ^ Z := lt_two_pow_of_clog (by omega)
  have hcb : cbS l h < 2 ^ Z := lt_of_lt_of_le (Nat.lt_two_pow_self) (hs.trans hlt.le)
  have c1 := nodeColC_cost_le (R := (shp l).R h) (n := Rk.card (Ix (shp l) h)) hlt hcb
  have c1a : (shp l).R h * Rk.card (Ix (shp l) h) * (cB Z + cbS l h * (cB Z + 1) + 1) ≤
      aB (2 * Rk.card (Ix (shp l) (h + 1))) Z := by
    have hc1 : cbS l h + 1 ≤ Rk.card (Ix (shp l) (h + 1)) :=
      lt_of_lt_of_le Nat.lt_two_pow_self hs
    have e : (shp l).R h * Rk.card (Ix (shp l) h) = Rk.card (Ix (shp l) (h + 1)) := rfl
    rw [e]
    have k1 := Nat.mul_le_mul_right (cB Z + 1) hc1
    have e2 : (cbS l h + 1) * (cB Z + 1) = cB Z + cbS l h * (cB Z + 1) + 1 := by ring
    rw [e2] at k1
    have k2 := Nat.mul_le_mul_left (Rk.card (Ix (shp l) (h + 1))) k1
    refine k2.trans ?_
    unfold aB
    ring_nf
    omega
  have c2 : (nodeC (R := (shp l).R h) (n := Rk.card (Ix (shp l) h)) ec (jcL l h)
      (nodeColC ((shp l).R h) (Rk.card (Ix (shp l) h)) (cbS l h)).val XV XW Xc).cost ≤
      2 ^ cbS l h * (12 * mB (2 * Rk.card (Ix (shp l) (h + 1))) Z +
        16 * aB (2 * Rk.card (Ix (shp l) (h + 1))) Z + 20) +
        2 * mB (2 * Rk.card (Ix (shp l) (h + 1))) Z +
          54 * aB (2 * Rk.card (Ix (shp l) (h + 1))) Z :=
    nodeC_cost_le (R := (shp l).R h) (n := Rk.card (Ix (shp l) h)) ec (jcL l h)
      (nodeColC ((shp l).R h) (Rk.card (Ix (shp l) h)) (cbS l h)).val hV hW hXc (by omega) hZ
  have c3 := node_bound_le (Z := Z) hs hN1
  simp only [blkNodeC, cost_bind]
  omega

open Round in
/-- **The cost of a node of the layout in the cost model of Section 8**: under the hypotheses of `blkNodeC_cost_le_cQ` including `l ≥ 4095` and operand bounds, at most
`(12 s + 16) (2N)³ cQ(Z)`, the form of `attArith` (`Algo/Compile.lean`). -/
theorem blkNodeC_cost_le_cQ {l : ℕ} (hl : 4095 ≤ l) {h ec : ℕ}
    {XV XW : DM (Rk.card (Ix (shp l) (h + 1))) (Rk.card (Ix (shp l) (h + 1)))}
    {Xc : Cell (shp l) h → DM (Rk.card (Ix (shp l) h)) (Rk.card (Ix (shp l) h))}
    {wV wW wc Z : ℕ} (hV : Bnd wV XV) (hW : Bnd wW XW) (hXc : ∀ c, Bnd wc (Xc c))
    (hZ : wNode (Rk.card (Ix (shp l) (h + 1))) (cbS l h) ec (jcL l h) wV wW wc ≤ Z) :
    (blkNodeC l h ec XV XW Xc).cost ≤
      (12 * 2 ^ cbS l h + 16) * ((2 * Rk.card (Ix (shp l) (h + 1))) ^ 3 * Psd.cQ Z) := by
  refine (blkNodeC_cost_le hl hV hW hXc hZ).trans (Nat.mul_le_mul_left _ (mB_le_cQ ?_ ?_))
  · have := le_trans Nat.one_le_two_pow (two_pow_cbS_le hl h); omega
  · unfold wNode wG at hZ; omega

end NodeCost

/-! ### Widths and costs of the recursion -/

section TreeCost

open Sec5

variable {sh : Shape} {cb : ℕ → ℕ}

/-- The widths of the executed actual blocks: `wL` at the leaves and `wNode` at the internal nodes
(bases below `2^{wV h}`, `2^{wW h}`). -/
def wBX (sh : Shape) (cb : ℕ → ℕ) (eL wL : ℕ) (eV eW j wV wW : ℕ → ℕ) : ℕ → ℕ
  | 0 => wL
  | h + 1 => wNode (Rk.card (Ix sh (h + 1))) (cb h) (eBX cb eL eV eW j h) (j h) (wV h) (wW h)
      (wBX sh cb eL wL eV eW j wV wW h)

/-- The widths of the explicit data: the leaf blocks below `2^{wL}` and the bases of every internal
node below `2^{wV h}`, `2^{wW h}`. -/
def TrBnd (wL : ℕ) (wV wW : ℕ → ℕ) : (h : ℕ) → XTr sh h → Prop
  | 0, T => Bnd wL T
  | h + 1, T => Bnd (wV h) T.1.1 ∧ Bnd (wW h) T.1.2 ∧ ∀ c, TrBnd wL wV wW h (T.2 c)

/-- **Widths of the executed actual blocks** (by induction on the height). -/
theorem bnd_blkGC {eL wL : ℕ} {eV eW j wV wW : ℕ → ℕ}
    {gtC : ∀ h, Cnt (Fin (Rk.card (Ix sh (h + 1))) → Col (cb h))} :
    ∀ (h : ℕ) (T : XTr sh h), TrBnd wL wV wW h T →
      Bnd (wBX sh cb eL wL eV eW j wV wW h) (blkGC eL eV eW j gtC h T).val
  | 0, _, hT => hT
  | h + 1, T, ⟨hV, hW, hch⟩ => by
    have hc : ∀ c : Cell sh h, Bnd (wBX sh cb eL wL eV eW j wV wW h)
        ((tab2C (sh.R h) (sh.R h) fun i i' => blkGC eL eV eW j gtC h (T.2 (i, i'))).val
          c.1 c.2) := by
      intro c
      rw [tab2C_val]
      exact bnd_blkGC h (T.2 c) (hch c)
    simp only [blkGC, val_bind]
    exact bnd_nodeC _ _ _ hV hW hc

open Round

/-- **The cost bound of the executed recursion of the layout**: at a node of height `h + 1` the
loop over the `R²` cells, the subtrees, and at most `12 s + 16` products of order `2N` with all
numerators below `2^{wBX (h + 1)}` (`blkNodeC_cost_le`). -/
def cTree (l eL wL : ℕ) (eV eW wV wW : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | h + 1 => (shp l).R h * ((shp l).R h * (cTree l eL wL eV eW wV wW h + 1) + 1) +
      (12 * 2 ^ cbS l h + 16) * mB (2 * Rk.card (Ix (shp l) (h + 1)))
        (wBX (shp l) (cbS l) eL wL eV eW (jcL l) wV wW (h + 1))

/-- **The cost of the executed recursion of the layout** is at most `cTree` (by induction on the
height), for explicit data with the widths `wL`, `wV`, `wW`. -/
theorem blkC_cost_le {l : ℕ} (hl : 4095 ≤ l) {eL wL : ℕ} {eV eW wV wW : ℕ → ℕ} :
    ∀ (h : ℕ) (T : XTr (shp l) h), TrBnd wL wV wW h T →
      (blkC l eL eV eW h T).cost ≤ cTree l eL wL eV eW wV wW h
  | 0, _, _ => le_refl 0
  | h + 1, T, ⟨hV, hW, hch⟩ => by
    have ih : ∀ i i' : Fin ((shp l).R h),
        (blkC l eL eV eW h (T.2 (i, i'))).cost ≤ cTree l eL wL eV eW wV wW h :=
      fun i i' => blkC_cost_le hl h (T.2 (i, i')) (hch (i, i'))
    have c1 := tab2C_cost_le (fun i i' => blkC l eL eV eW h (T.2 (i, i'))) ih
    have hc : ∀ c : Cell (shp l) h, Bnd (wBX (shp l) (cbS l) eL wL eV eW (jcL l) wV wW h)
        ((tab2C ((shp l).R h) ((shp l).R h) fun i i' => blkC l eL eV eW h (T.2 (i, i'))).val
          c.1 c.2) := by
      intro c
      rw [tab2C_val]
      exact bnd_blkGC h (T.2 c) (hch c)
    have c2 := blkNodeC_cost_le hl (ec := eBX (cbS l) eL eV eW (jcL l) h) hV hW hc
      (Z := wBX (shp l) (cbS l) eL wL eV eW (jcL l) wV wW (h + 1)) le_rfl
    have e : (blkC l eL eV eW (h + 1) T).cost =
        (tab2C ((shp l).R h) ((shp l).R h) fun i i' => blkC l eL eV eW h (T.2 (i, i'))).cost +
          (blkNodeC l h (eBX (cbS l) eL eV eW (jcL l) h) T.1.1 T.1.2 fun c =>
            (tab2C ((shp l).R h) ((shp l).R h) fun i i' =>
              blkC l eL eV eW h (T.2 (i, i'))).val c.1 c.2).cost := rfl
    rw [e, cTree]
    omega

end TreeCost

end X

end Algo

end Graded
