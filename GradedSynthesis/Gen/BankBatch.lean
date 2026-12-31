import GradedSynthesis.Gen.BankRoute
import GradedSynthesis.Bank.Batch

/-!
# Counted generation of one bank for a sequential template (Section 6.4)

The preparation `Bank.BatchW.pre τ m rt` of Section 6.4 is the CNOT layer `loads`
(copies of the event ports into the tile ports, and parity loads, from the one-hot indicators, of
the routing settings of the two destination lists of every alternative into the shared
ancillas), followed by the left and the right routing scatter (Lemma 6.2) mapped by `fL`, `fR`.
This file generates it on wire numbers, together with the dense bank matrix `F̂` as a counted
data family.

* **Data.** The tile enumeration `τ` is a counted family `τR t` (event, row block, column block);
  the widths `wR e`; the bank `mR a t` (left and right endpoints); the neighbours `nbrR r l`
  (ranks); the coefficient matrices `FR a e i j` (a bit whose `bv` is the entry).
* **Wires.** A numbering `f` of the wires `BatchW` is given by one counted family per
  constructor used, on the ranks of its arguments: `pAR e i`, `pBR e i` (event ports), `indR a`
  (indicators), `tAR t i`, `tBR t i` (tile ports), `bLR r i`, `bRR r i` (banks), `ancR g`
  (shared ancillas). The wires are listed in the order of their enumeration by `elems_batchW`.
  The shared ancillas are numbered by `ancE` (`rk_ancE_*`); the routing wires of the left and
  right scatter (`fL`, `fR`) are the banks, the tile ports and the ancillas at the offsets `2^k`,
  `2^k + k 2^k`, `2^k + k 2^k + 3R`, `2^k + 2k 2^k + 3R` (`swOR`, `enOR`; `fL_fam`, `fR_fam`).
* `srcAR`, `srcBR` (`srcA`, `srcB`), `lstLR`, `lstRR`, `ancNR`, `bankLR`, `bankRR`;
  `ancTabR`: **the settings of an alternative on the shared ancillas**, the table of
  `ancSet m rt a` (`ancTabR_val`, from the counted settings of `Gen/BankRoute.lean`);
  `srcAncR` (`srcAnc`; with `srcAR`, `srcBR` the non-empty cases of `ctrls`, `loads_eq`),
  `fanInR` (the CNOT fan-in `Circ.xorInto` over a list of keys), `loadsR` (`loads`,
  **`loadsR_val`**) and **`preR`** (`pre`, **`preR_val`**: the preparation relabelled by `f`);
  `testsR`: an explicit counted decision of the routing tests `Tests m rt` (`testsR_val`).
* `nblkR`, `tileMatR`, `tileOfR`, `Fhat0R`, `FhatR`: the tiles and the dense matrix `F̂`
  (**`bv_FhatR`**).

Costs: `*_cost_le`, with the explicit bounds `ancTabB`, `loadsB`, `preB`.
-/

namespace Graded

namespace Gen

namespace Bank

open Exec Graded.Bank Graded.Bank.BatchW

/-! ### Numbers of blocks, tiles and the dense matrix -/

section Tiles

/-- **The counted number of blocks** `nblk w q = ⌈w / q⌉`. -/
def nblkR (w q : ℕ) : Cnt ℕ := do
  let s ← addN w q
  let t ← subC s 1
  divC t q

@[simp] lemma nblkR_val (w q : ℕ) : (nblkR w q).val = nblk w q := rfl

lemma nblkR_cost_le {w q Z : ℕ} (hw : w + q + 1 < 2 ^ Z) : (nblkR w q).cost ≤ 3 * cB Z := by
  have h1 : cN w q ≤ cB Z := cN_le_cB (by omega) (by omega)
  have h2 : cN (w + q) 1 ≤ cB Z := cN_le_cB (by omega) (by omega)
  have h3 : cN (w + q - 1) q ≤ cB Z := cN_le_cB (by omega) (by omega)
  simp only [nblkR, cost_bind, addN_cost, addN_val, subC_cost, subC_val, divC_cost]
  omega

/-- **A counted tile entry** `tileMat q F I J i j` of a matrix of width `w` with counted entries
`FR` (zero on the padding). -/
def tileMatR (q w : ℕ) (FR : ℕ → ℕ → Cnt Bool) (I J i j : ℕ) : Cnt Bool := do
  let a ← mulC I q
  let x ← addN a i
  let b ← mulC J q
  let y ← addN b j
  let c₁ ← ltC x w
  let c₂ ← ltC y w
  if c₁ && c₂ then FR x y else pure false

lemma bv_tileMatR {q w : ℕ} (F : Matrix (Fin w) (Fin w) (ZMod 2)) (FR : ℕ → ℕ → Cnt Bool)
    (hF : ∀ i j : Fin w, bv (FR i j).val = F i j) (I J : ℕ) (i j : Fin q) :
    bv (tileMatR q w FR I J i j).val = tileMat q F I J i j := by
  simp only [tileMatR, val_bind, mulC_val, addN_val, ltC_val, tileMat]
  split_ifs with h1 h2 h2
  · exact hF ⟨_, h2.1⟩ ⟨_, h2.2⟩
  · exfalso
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h1
    exact h2 h1
  · exfalso
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h1
    exact h1 h2
  · rfl

lemma tileMatR_cost_le {q w Z cF : ℕ} {FR : ℕ → ℕ → Cnt Bool} {I J i j : ℕ}
    (hI : I < 2 ^ Z) (hJ : J < 2 ^ Z) (hq : q < 2 ^ Z) (hx : I * q + i < 2 ^ Z)
    (hy : J * q + j < 2 ^ Z) (hw : w < 2 ^ Z)
    (hFc : ∀ x y, x < w → y < w → (FR x y).cost ≤ cF) :
    (tileMatR q w FR I J i j).cost ≤ 6 * cB Z + cF := by
  have h1 : cN I q ≤ cB Z := cN_le_cB hI hq
  have h2 : cN (I * q) i ≤ cB Z := cN_le_cB (by omega) (by omega)
  have h3 : cN J q ≤ cB Z := cN_le_cB hJ hq
  have h4 : cN (J * q) j ≤ cB Z := cN_le_cB (by omega) (by omega)
  have h5 : cN (I * q + i) w ≤ cB Z := cN_le_cB hx hw
  have h6 : cN (J * q + j) w ≤ cB Z := cN_le_cB hy hw
  simp only [tileMatR, cost_bind, mulC_cost, mulC_val, addN_cost, addN_val, ltC_cost, ltC_val]
  split_ifs with hc
  · have := hFc (I * q + i) (J * q + j) (by simp at hc; omega) (by simp at hc; omega)
    omega
  · simp only [cost_pure]; omega

variable {H : ℕ} {w : Fin H → ℕ} {M R q h : ℕ}

/-- **A counted entry of tile `t` of alternative `a`** (`tileOf`). -/
def tileOfR (q : ℕ) (τR : ℕ → Cnt (ℕ × ℕ × ℕ)) (wR : ℕ → Cnt ℕ)
    (FR : ℕ → ℕ → ℕ → ℕ → Cnt Bool) (a t i j : ℕ) : Cnt Bool := do
  let x ← τR t
  let we ← wR x.1
  tileMatR q we (FR a x.1) x.2.1 x.2.2 i j

lemma bv_tileOfR (τ : Fin h ≃ TileIdx w q)
    (F : Fin M → (e : Fin H) → Matrix (Fin (w e)) (Fin (w e)) (ZMod 2))
    (τR : ℕ → Cnt (ℕ × ℕ × ℕ)) (wR : ℕ → Cnt ℕ) (FR : ℕ → ℕ → ℕ → ℕ → Cnt Bool)
    (hτ : ∀ t : Fin h, (τR t).val = (((τ t).1 : ℕ), ((τ t).2.1 : ℕ), ((τ t).2.2 : ℕ)))
    (hw : ∀ e : Fin H, (wR e).val = w e)
    (hF : ∀ (a : Fin M) (e : Fin H) (i j : Fin (w e)), bv (FR a e i j).val = F a e i j)
    (a : Fin M) (t : Fin h) (i j : Fin q) :
    bv (tileOfR q τR wR FR a t i j).val = tileOf τ F a t i j := by
  simp only [tileOfR, val_bind, hτ t, hw]
  exact bv_tileMatR (F a (τ t).1) (FR a (τ t).1) (hF a (τ t).1) _ _ i j

lemma tileOfR_cost_le {τR : ℕ → Cnt (ℕ × ℕ × ℕ)} {wR : ℕ → Cnt ℕ}
    {FR : ℕ → ℕ → ℕ → ℕ → Cnt Bool} {Z cτ cw cF : ℕ} {a t i j : ℕ}
    (hτc : (τR t).cost ≤ cτ) (hwc : (wR (τR t).val.1).cost ≤ cw)
    (hI : (τR t).val.2.1 < 2 ^ Z) (hJ : (τR t).val.2.2 < 2 ^ Z) (hq : q < 2 ^ Z)
    (hx : (τR t).val.2.1 * q + i < 2 ^ Z) (hy : (τR t).val.2.2 * q + j < 2 ^ Z)
    (hwZ : (wR (τR t).val.1).val < 2 ^ Z) (hFc : ∀ e x y, (FR a e x y).cost ≤ cF) :
    (tileOfR q τR wR FR a t i j).cost ≤ cτ + cw + 6 * cB Z + cF := by
  simp only [tileOfR, cost_bind]
  have := tileMatR_cost_le (FR := FR a (τR t).val.1) (cF := cF) hI hJ hq hx hy hwZ
    (fun x y _ _ => hFc _ x y)
  omega

/-- **A counted entry of the dense bank matrix** `Fhat0`: the parity, over the alternatives and
the tiles placed in the block `(r, r')`, of the tile entries. -/
def Fhat0R (M h q : ℕ) (mR : ℕ → ℕ → Cnt (ℕ × ℕ)) (τR : ℕ → Cnt (ℕ × ℕ × ℕ))
    (wR : ℕ → Cnt ℕ) (FR : ℕ → ℕ → ℕ → ℕ → Cnt Bool) (r i r' j : ℕ) : Cnt Bool := do
  let as ← Gen.rangeC M
  let ts ← Gen.rangeC h
  parityC (fun a => parityC (fun t => do
    let p ← mR a t
    let c₁ ← eqN p.1 r
    let c₂ ← eqN p.2 r'
    if c₁ && c₂ then tileOfR q τR wR FR a t i j else pure false) ts) as

lemma bv_Fhat0R (τ : Fin h ≃ TileIdx w q) (m : Fin M → Fin h → Fin R × Fin R)
    (F : Fin M → (e : Fin H) → Matrix (Fin (w e)) (Fin (w e)) (ZMod 2))
    (mR : ℕ → ℕ → Cnt (ℕ × ℕ)) (τR : ℕ → Cnt (ℕ × ℕ × ℕ)) (wR : ℕ → Cnt ℕ)
    (FR : ℕ → ℕ → ℕ → ℕ → Cnt Bool)
    (hm : ∀ (a : Fin M) (t : Fin h), (mR a t).val = (((m a t).1 : ℕ), ((m a t).2 : ℕ)))
    (hτ : ∀ t : Fin h, (τR t).val = (((τ t).1 : ℕ), ((τ t).2.1 : ℕ), ((τ t).2.2 : ℕ)))
    (hw : ∀ e : Fin H, (wR e).val = w e)
    (hF : ∀ (a : Fin M) (e : Fin H) (i j : Fin (w e)), bv (FR a e i j).val = F a e i j)
    (r : Fin R) (i : Fin q) (r' : Fin R) (j : Fin q) :
    bv (Fhat0R M h q mR τR wR FR r i r' j).val = Fhat0 τ m F (r, i) (r', j) := by
  simp only [Fhat0R, val_bind, rangeC_val', bv_parityC, Fhat0, Fin.sum_univ_def]
  simp only [← map_val_finRange M, ← map_val_finRange h, List.map_map]
  congr 1
  refine List.map_congr_left fun a _ => ?_
  simp only [Function.comp_apply]
  congr 1
  refine List.map_congr_left fun t _ => ?_
  simp only [Function.comp_apply, hm a t, eqN_val]
  by_cases he : m a t = (r, r')
  · rw [if_pos he]
    have h1 : ((m a t).1 : ℕ) = r := by rw [he]
    have h2 : ((m a t).2 : ℕ) = r' := by rw [he]
    simp only [h1, h2, decide_true, Bool.and_self, if_true]
    exact bv_tileOfR τ F τR wR FR hτ hw hF a t i j
  · rw [if_neg he]
    have : (decide (((m a t).1 : ℕ) = r) && decide (((m a t).2 : ℕ) = r')) = false := by
      rw [Bool.and_eq_false_iff]
      by_cases h1 : ((m a t).1 : ℕ) = r
      · right
        simp only [decide_eq_false_iff_not]
        intro h2
        exact he (Prod.ext (Fin.ext h1) (Fin.ext h2))
      · left; simpa using h1
    rw [this]
    rfl

/-- **A counted entry of the dense bank matrix** `F̂` on the flattened banks. -/
def FhatR (M h q : ℕ) (mR : ℕ → ℕ → Cnt (ℕ × ℕ)) (τR : ℕ → Cnt (ℕ × ℕ × ℕ))
    (wR : ℕ → Cnt ℕ) (FR : ℕ → ℕ → ℕ → ℕ → Cnt Bool) (p p' : ℕ) : Cnt Bool := do
  let r ← divC p q
  let i ← modC p q
  let r' ← divC p' q
  let j ← modC p' q
  Fhat0R M h q mR τR wR FR r i r' j

lemma finProdFinEquiv_symm_val {a b : ℕ} (p : Fin (a * b)) :
    ((finProdFinEquiv.symm p).1 : ℕ) = p / b ∧ ((finProdFinEquiv.symm p).2 : ℕ) = p % b := by
  constructor <;> simp [finProdFinEquiv]

/-- **The counted entries of the dense bank matrix** `F̂` (Section 6.4). -/
theorem bv_FhatR (τ : Fin h ≃ TileIdx w q) (m : Fin M → Fin h → Fin R × Fin R)
    (F : Fin M → (e : Fin H) → Matrix (Fin (w e)) (Fin (w e)) (ZMod 2))
    (mR : ℕ → ℕ → Cnt (ℕ × ℕ)) (τR : ℕ → Cnt (ℕ × ℕ × ℕ)) (wR : ℕ → Cnt ℕ)
    (FR : ℕ → ℕ → ℕ → ℕ → Cnt Bool)
    (hm : ∀ (a : Fin M) (t : Fin h), (mR a t).val = (((m a t).1 : ℕ), ((m a t).2 : ℕ)))
    (hτ : ∀ t : Fin h, (τR t).val = (((τ t).1 : ℕ), ((τ t).2.1 : ℕ), ((τ t).2.2 : ℕ)))
    (hw : ∀ e : Fin H, (wR e).val = w e)
    (hF : ∀ (a : Fin M) (e : Fin H) (i j : Fin (w e)), bv (FR a e i j).val = F a e i j)
    (p p' : Fin (R * q)) :
    bv (FhatR M h q mR τR wR FR p p').val = Fhat τ m F p p' := by
  simp only [FhatR, val_bind, divC_val, modC_val, Fhat]
  obtain ⟨e1, e2⟩ := finProdFinEquiv_symm_val p
  obtain ⟨e3, e4⟩ := finProdFinEquiv_symm_val p'
  rw [← e1, ← e2, ← e3, ← e4]
  exact bv_Fhat0R τ m F mR τR wR FR hm hτ hw hF _ _ _ _

end Tiles

/-! ### Wires: the shared ancillas and the banks -/

section Wires

/-- **The counted number of shared ancillas** `ancN k R = 2^k + 2 (k 2^k + 3R)`. -/
def ancNR (k R : ℕ) : Cnt ℕ := do
  let P ← pow2C k
  let kP ← mulC k P
  let R₃ ← mulC 3 R
  let s ← addN kP R₃
  let s₂ ← mulC 2 s
  addN P s₂

@[simp] lemma ancNR_val (k R : ℕ) : (ancNR k R).val = ancN k R := by
  simp [ancNR, pow2C_val, ancN]

lemma rk_ancE_mid (k R : ℕ) (p : Fin k → Bool) :
    ((ancE k R (Sum.inl p) : Fin (ancN k R)) : ℕ) = Rk.rk p := rfl

lemma rk_ancE_swL (k R : ℕ) (s : SwI k) :
    ((ancE k R (Sum.inr (Sum.inl (Sum.inl s))) : Fin (ancN k R)) : ℕ) = 2 ^ k + Rk.rk s := rfl

lemma rk_ancE_enL (k R : ℕ) (r : Fin R) (l : Fin 3) :
    ((ancE k R (Sum.inr (Sum.inl (Sum.inr (r, l)))) : Fin (ancN k R)) : ℕ) =
      2 ^ k + k * 2 ^ k + (l + 3 * r) := by
  show 2 ^ k + (Rk.card (SwI k) + (l + 3 * r)) = _
  linarith [card_rk_SwI k]

lemma rk_ancE_swR (k R : ℕ) (s : SwI k) :
    ((ancE k R (Sum.inr (Sum.inr (Sum.inl s))) : Fin (ancN k R)) : ℕ) =
      2 ^ k + k * 2 ^ k + 3 * R + Rk.rk s := by
  show 2 ^ k + ((Rk.card (SwI k) + R * 3) + Rk.rk s) = _
  linarith [card_rk_SwI k]

lemma rk_ancE_enR (k R : ℕ) (r : Fin R) (l : Fin 3) :
    ((ancE k R (Sum.inr (Sum.inr (Sum.inr (r, l)))) : Fin (ancN k R)) : ℕ) =
      2 ^ k + k * 2 ^ k + 3 * R + k * 2 ^ k + (l + 3 * r) := by
  show 2 ^ k + ((Rk.card (SwI k) + R * 3) + (Rk.card (SwI k) + (l + 3 * r))) = _
  linarith [card_rk_SwI k]

lemma ancE_symm_rk (k R : ℕ) (g : Fin (ancN k R)) :
    ((Rk.rk ((ancE k R).symm g) : Fin (Rk.card (AncRole k R))) : ℕ) = g := by
  have := Rk.eqvOfCard_apply (Rk.card_eq_fintypeCard.trans (card_AncRole k R)) ((ancE k R).symm g)
  rw [show Rk.eqvOfCard (Rk.card_eq_fintypeCard.trans (card_AncRole k R)) = ancE k R from rfl,
    Equiv.apply_symm_apply] at this
  exact this.symm

/-- The counted switch family of a scatter: the ancilla at offset `o`. -/
def swOR (o : ℕ) (ancR : ℕ → Cnt ℕ) (s : ℕ) : Cnt ℕ := do
  let x ← addN o s
  ancR x

/-- The counted link-enable family of a scatter: the ancilla at offset `o` plus `l + 3r`. -/
def enOR (o : ℕ) (ancR : ℕ → Cnt ℕ) (r l : ℕ) : Cnt ℕ := do
  let t ← mulC 3 r
  let u ← addN l t
  let x ← addN o u
  ancR x

/-- **The counted left bank register** `bankL` (word-major). -/
def bankLR (q : ℕ) (bLR : ℕ → ℕ → Cnt ℕ) (p : ℕ) : Cnt ℕ := do
  let r ← divC p q
  let i ← modC p q
  bLR r i

/-- **The counted right bank register** `bankR` (word-major). -/
def bankRR (q : ℕ) (bRR : ℕ → ℕ → Cnt ℕ) (p : ℕ) : Cnt ℕ := do
  let r ← divC p q
  let i ← modC p q
  bRR r i

variable {H : ℕ} {w : Fin H → ℕ} {M R q h K ng : ℕ}

lemma bankLR_val (f : BatchW H w M R q h K ng → ℕ) (bLR : ℕ → ℕ → Cnt ℕ)
    (hbL : ∀ (r : Fin R) (i : Fin q), (bLR r i).val = f (bL r i)) (p : Fin (R * q)) :
    (bankLR q bLR p).val = f (bankL p) := by
  simp only [bankLR, val_bind, divC_val, modC_val, bankL]
  obtain ⟨e1, e2⟩ := finProdFinEquiv_symm_val p
  rw [← e1, ← e2, hbL]

lemma bankRR_val (f : BatchW H w M R q h K ng → ℕ) (bRR : ℕ → ℕ → Cnt ℕ)
    (hbR : ∀ (r : Fin R) (i : Fin q), (bRR r i).val = f (bR r i)) (p : Fin (R * q)) :
    (bankRR q bRR p).val = f (bankR p) := by
  simp only [bankRR, val_bind, divC_val, modC_val, bankR]
  obtain ⟨e1, e2⟩ := finProdFinEquiv_symm_val p
  rw [← e1, ← e2, hbR]

/-- **The counted left destination list** `lstL m a`. -/
def lstLR (mR : ℕ → ℕ → Cnt (ℕ × ℕ)) (a t : ℕ) : Cnt ℕ := do
  let p ← mR a t
  pure p.1

/-- **The counted right destination list** `lstR m a`. -/
def lstRR (mR : ℕ → ℕ → Cnt (ℕ × ℕ)) (a t : ℕ) : Cnt ℕ := do
  let p ← mR a t
  pure p.2

lemma lstLR_val (m : Fin M → Fin h → Fin R × Fin R) (mR : ℕ → ℕ → Cnt (ℕ × ℕ))
    (hm : ∀ (a : Fin M) (t : Fin h), (mR a t).val = (((m a t).1 : ℕ), ((m a t).2 : ℕ)))
    (a : Fin M) (t : Fin h) : (lstLR mR a t).val = lstL m a t := by
  simp [lstLR, hm a t, lstL]

lemma lstRR_val (m : Fin M → Fin h → Fin R × Fin R) (mR : ℕ → ℕ → Cnt (ℕ × ℕ))
    (hm : ∀ (a : Fin M) (t : Fin h), (mR a t).val = (((m a t).1 : ℕ), ((m a t).2 : ℕ)))
    (a : Fin M) (t : Fin h) : (lstRR mR a t).val = lstR m a t := by
  simp [lstRR, hm a t, lstR]

end Wires

/-! ### The settings on the shared ancillas -/

section Anc

variable {M R h : ℕ}

/-- **The counted settings of alternative `a` on the shared ancillas** (`ancSet`): zero on the
intermediate wires, then the switch settings and link enables of the left list, then those of
the right list. -/
def ancTabR (R h k : ℕ) (mR : ℕ → ℕ → Cnt (ℕ × ℕ)) (nbrR : ℕ → ℕ → Cnt ℕ) (a : ℕ) :
    Cnt (List Bool) := do
  let P ← pow2C k
  let z ← replC P false
  let sL ← swSetR k h nbrR (lstLR mR a)
  let eL ← enSetR R h nbrR (lstLR mR a)
  let sR ← swSetR k h nbrR (lstRR mR a)
  let eR ← enSetR R h nbrR (lstRR mR a)
  let x₁ ← appendC sL eL
  let x₂ ← appendC sR eR
  let x₃ ← appendC x₁ x₂
  appendC z x₃

/-- **The counted settings are the table of `ancSet m rt a`** on the ancilla roles. -/
theorem ancTabR_val (m : Fin M → Fin h → Fin R × Fin R) (rt : Router R h)
    (mR : ℕ → ℕ → Cnt (ℕ × ℕ)) (nbrR : ℕ → ℕ → Cnt ℕ)
    (hm : ∀ (a : Fin M) (t : Fin h), (mR a t).val = (((m a t).1 : ℕ), ((m a t).2 : ℕ)))
    (hnbr : ∀ (r : Fin R) (l : Fin 3), (nbrR r l).val = Rk.rk (rt.nbr r l)) (a : Fin M) :
    (ancTabR R h rt.k mR nbrR a).val = tabE (AncRole rt.k R) (ancSet m rt a) := by
  simp only [ancTabR, val_bind, appendC_val, pow2C_val, replC_val]
  rw [swSetR_val rt nbrR _ hnbr (lstL m a) (lstLR_val m mR hm a),
    enSetR_val rt nbrR _ hnbr (lstL m a) (lstLR_val m mR hm a),
    swSetR_val rt nbrR _ hnbr (lstR m a) (lstRR_val m mR hm a),
    enSetR_val rt nbrR _ hnbr (lstR m a) (lstRR_val m mR hm a)]
  rw [tabE_sum, tabE_sum, tabE_sum, tabE_sum]
  congr 1
  show List.replicate (2 ^ rt.k) false = List.ofFn fun _ : Fin (Rk.card (Fin rt.k → Bool)) => false
  rw [List.ofFn_const]
  rfl

/-- **The counted controls of ancilla `g`** (`srcAnc`): the indicators of the alternatives
whose setting at `g` is on, from the tables `Ts` of the alternatives. -/
def srcAncR (M : ℕ) (indR : ℕ → Cnt ℕ) (Ts : List (List Bool)) (g : ℕ) : Cnt (List ℕ) := do
  let as ← Gen.rangeC M
  let sel ← filterC (fun a => do
    let T ← nthC [] Ts a
    nthC false T g) as
  mapC indR sel

theorem srcAncR_val {H : ℕ} {w : Fin H → ℕ} {q K : ℕ} (m : Fin M → Fin h → Fin R × Fin R)
    (rt : Router R h) (f : BatchW H w M R q h K (ancN rt.k R) → ℕ) (indR : ℕ → Cnt ℕ)
    (hind : ∀ a : Fin M, (indR a).val = f (ind a)) (g : Fin (ancN rt.k R)) :
    (srcAncR M indR ((List.finRange M).map fun a => tabE (AncRole rt.k R) (ancSet m rt a))
      g).val = (srcAnc m rt g).map f := by
  simp only [srcAncR, val_bind, mapC_val, filterC_val, rangeC_val', srcAnc, List.map_map]
  rw [← map_val_finRange, List.filter_map, List.map_map]
  congr 1
  · funext a
    exact hind a
  · congr 1
    funext a
    simp only [Function.comp_apply, nthC_val, getD_map_finRange]
    rw [← ancE_symm_rk rt.k R g, getD_tabE]

end Anc

/-! ### The loads and the preparation -/

section Pre

/-- **A counted CNOT fan-in** (`Circ.xorInto`) over a list of keys: target `vR x`, controls
`csR x`. -/
def fanInR {α : Type} (ks : List α) (vR : α → Cnt ℕ) (csR : α → Cnt (List ℕ)) :
    Cnt (List (Gate ℕ)) :=
  flatMapC (fun x => do
    let v ← vR x
    let cs ← csR x
    mapC (fun c => pure (Gate.cnot c v)) cs) ks

theorem fanInR_val {ι A : Type*} {α : Type} (f : ι → ℕ) (key : A → α) (as : List A) (v : A → ι)
    (cs : ι → List ι) (vR : α → Cnt ℕ) (csR : α → Cnt (List ℕ))
    (hv : ∀ a ∈ as, (vR (key a)).val = f (v a))
    (hcs : ∀ a ∈ as, (csR (key a)).val = (cs (v a)).map f) :
    (fanInR (as.map key) vR csR).val = (Circ.xorInto (as.map v) cs).map (Gate.map f) := by
  rw [fanInR, flatMapC_val, Circ.xorInto, List.flatMap_map, List.flatMap_map, List.map_flatMap]
  refine List.flatMap_congr fun a ha => ?_
  simp only [val_bind, mapC_val, val_pure, hv a ha, hcs a ha, List.map_map]
  rfl

/-- The counted pairs `(t, i)` of `Fin h × Fin q` in their enumeration order. -/
def tpairsR (h q : ℕ) : Cnt (List (ℕ × ℕ)) := do
  let ts ← Gen.rangeC h
  flatMapC (fun t => do
    let is ← Gen.rangeC q
    mapC (fun i => pure (t, i)) is) ts

lemma tpairsR_val (h q : ℕ) :
    (tpairsR h q).val = (Enum.list : List (Fin h × Fin q)).map fun p => ((p.1 : ℕ), (p.2 : ℕ)) := by
  simp only [tpairsR, val_bind, flatMapC_val, mapC_val, rangeC_val', val_pure, Enum.list_prod,
    Enum.list_fin, List.map_flatMap, List.map_map]
  rw [← map_val_finRange h, List.flatMap_map]
  refine List.flatMap_congr fun t _ => ?_
  rw [← map_val_finRange q, List.map_map]
  rfl

/-- **The counted control of a tile row port** (`srcA`): the event-port bit of the block, none
for padding. -/
def srcAR (q : ℕ) (τR : ℕ → Cnt (ℕ × ℕ × ℕ)) (wR : ℕ → Cnt ℕ) (pAR : ℕ → ℕ → Cnt ℕ) (t i : ℕ) :
    Cnt (List ℕ) := do
  let x ← τR t
  let a ← mulC x.2.1 q
  let b ← addN a i
  let we ← wR x.1
  let c ← ltC b we
  if c then do
    let y ← pAR x.1 b
    pure [y]
  else pure []

/-- **The counted control of a tile column port** (`srcB`). -/
def srcBR (q : ℕ) (τR : ℕ → Cnt (ℕ × ℕ × ℕ)) (wR : ℕ → Cnt ℕ) (pBR : ℕ → ℕ → Cnt ℕ) (t j : ℕ) :
    Cnt (List ℕ) := do
  let x ← τR t
  let a ← mulC x.2.2 q
  let b ← addN a j
  let we ← wR x.1
  let c ← ltC b we
  if c then do
    let y ← pBR x.1 b
    pure [y]
  else pure []

variable {H : ℕ} {w : Fin H → ℕ} {M R q h K : ℕ}

theorem srcAR_val {ng : ℕ} (τ : Fin h ≃ TileIdx w q) (f : BatchW H w M R q h K ng → ℕ)
    (τR : ℕ → Cnt (ℕ × ℕ × ℕ)) (wR : ℕ → Cnt ℕ) (pAR : ℕ → ℕ → Cnt ℕ)
    (hτ : ∀ t : Fin h, (τR t).val = (((τ t).1 : ℕ), ((τ t).2.1 : ℕ), ((τ t).2.2 : ℕ)))
    (hw : ∀ e : Fin H, (wR e).val = w e)
    (hpA : ∀ (e : Fin H) (i : Fin (w e)), (pAR e i).val = f (portA e i)) (t : Fin h) (i : Fin q) :
    (srcAR q τR wR pAR t i).val = (srcA τ t i).map f := by
  simp only [srcAR, val_bind, hτ t, mulC_val, addN_val, hw, ltC_val, srcA]
  by_cases hI : ((τ t).2.1 : ℕ) * q + i < w (τ t).1
  · rw [dif_pos hI]
    simp only [hI, decide_true, if_true, val_bind, val_pure, List.map_cons, List.map_nil]
    exact congrArg (fun x => [x]) (hpA (τ t).1 ⟨_, hI⟩)
  · rw [dif_neg hI]
    simp [hI]

theorem srcBR_val {ng : ℕ} (τ : Fin h ≃ TileIdx w q) (f : BatchW H w M R q h K ng → ℕ)
    (τR : ℕ → Cnt (ℕ × ℕ × ℕ)) (wR : ℕ → Cnt ℕ) (pBR : ℕ → ℕ → Cnt ℕ)
    (hτ : ∀ t : Fin h, (τR t).val = (((τ t).1 : ℕ), ((τ t).2.1 : ℕ), ((τ t).2.2 : ℕ)))
    (hw : ∀ e : Fin H, (wR e).val = w e)
    (hpB : ∀ (e : Fin H) (i : Fin (w e)), (pBR e i).val = f (portB e i)) (t : Fin h) (j : Fin q) :
    (srcBR q τR wR pBR t j).val = (srcB τ t j).map f := by
  simp only [srcBR, val_bind, hτ t, mulC_val, addN_val, hw, ltC_val, srcB]
  by_cases hJ : ((τ t).2.2 : ℕ) * q + j < w (τ t).1
  · rw [dif_pos hJ]
    simp only [hJ, decide_true, if_true, val_bind, val_pure, List.map_cons, List.map_nil]
    exact congrArg (fun x => [x]) (hpB (τ t).1 ⟨_, hJ⟩)
  · rw [dif_neg hJ]
    simp [hJ]

/-- The wires of a bank event in their enumeration order, constructor by constructor. -/
lemma elems_batchW {ng : ℕ} : (Enum.elems : List (BatchW H w M R q h K ng)) =
    (Enum.list : List (Σ e : Fin H, Fin (w e))).map (fun x => portA x.1 x.2) ++
    ((Enum.list : List (Σ e : Fin H, Fin (w e))).map (fun x => portB x.1 x.2) ++
    ((List.finRange M).map ind ++
    ((Enum.list : List (Fin h × Fin q)).map (fun p => tA p.1 p.2) ++
    ((Enum.list : List (Fin h × Fin q)).map (fun p => tB p.1 p.2) ++
    ((Enum.list : List (Fin h × Fin K)).map (fun p => iL p.1 p.2) ++
    ((Enum.list : List (Fin h × Fin K)).map (fun p => iR p.1 p.2) ++
    ((Enum.list : List (Fin R × Fin q)).map (fun p => bL p.1 p.2) ++
    ((Enum.list : List (Fin R × Fin q)).map (fun p => bR p.1 p.2) ++
    (List.finRange ng).map anc)))))))) := by
  rw [Enum.elems_eq]
  show (Enum.list : List _).map (proxyE (H := H) (w := w) (M := M) (R := R) (q := q) (h := h)
    (K := K) (ng := ng)).symm = _
  simp only [Enum.list_sum, List.map_append, List.map_map]
  rfl

lemma xorInto_append {ι : Type*} (l₁ l₂ : List ι) (cs : ι → List ι) :
    Circ.xorInto (l₁ ++ l₂) cs = Circ.xorInto l₁ cs ++ Circ.xorInto l₂ cs := by
  simp [Circ.xorInto]

lemma xorInto_nil_of {ι : Type*} (l : List ι) (cs : ι → List ι) (h : ∀ v ∈ l, cs v = []) :
    Circ.xorInto l cs = [] := by
  simp only [Circ.xorInto, List.flatMap_eq_nil_iff]
  intro v hv
  rw [h v hv]
  rfl

/-- **The loads, segment by segment**: the copies into the tile row ports, into the tile column
ports, and the parity loads into the shared ancillas (the other wires have no controls). -/
lemma loads_eq (τ : Fin h ≃ TileIdx w q) (m : Fin M → Fin h → Fin R × Fin R) (rt : Router R h) :
    loads (K := K) τ m rt =
      Circ.xorInto ((Enum.list : List (Fin h × Fin q)).map fun p => tA p.1 p.2) (ctrls τ m rt) ++
      (Circ.xorInto ((Enum.list : List (Fin h × Fin q)).map fun p => tB p.1 p.2) (ctrls τ m rt) ++
        Circ.xorInto ((List.finRange (ancN rt.k R)).map anc) (ctrls τ m rt)) := by
  have hnil : ∀ {β : Type} (l : List β) (g : β → BatchW H w M R q h K (ancN rt.k R)),
      (∀ x, ctrls τ m rt (g x) = []) → Circ.xorInto (l.map g) (ctrls τ m rt) = [] := by
    intro β l g hg
    refine xorInto_nil_of _ _ fun v hv => ?_
    obtain ⟨x, -, rfl⟩ := List.mem_map.1 hv
    exact hg x
  rw [loads, elems_batchW]
  simp only [xorInto_append]
  rw [hnil _ (fun x : (Σ e : Fin H, Fin (w e)) => portA x.1 x.2) (fun _ => rfl),
    hnil _ (fun x : (Σ e : Fin H, Fin (w e)) => portB x.1 x.2) (fun _ => rfl),
    hnil _ ind (fun _ => rfl), hnil _ (fun p : Fin h × Fin K => iL p.1 p.2) (fun _ => rfl),
    hnil _ (fun p : Fin h × Fin K => iR p.1 p.2) (fun _ => rfl),
    hnil _ (fun p : Fin R × Fin q => bL p.1 p.2) (fun _ => rfl),
    hnil _ (fun p : Fin R × Fin q => bR p.1 p.2) (fun _ => rfl)]
  simp only [List.nil_append]

/-- **The counted loads** (`loads`): copies into the tile row ports, into the tile column ports,
and the parity loads of the settings of all alternatives into the shared ancillas. -/
def loadsR (M R h q k : ℕ) (τR : ℕ → Cnt (ℕ × ℕ × ℕ)) (wR : ℕ → Cnt ℕ)
    (mR : ℕ → ℕ → Cnt (ℕ × ℕ)) (nbrR pAR pBR tAR tBR : ℕ → ℕ → Cnt ℕ) (indR ancR : ℕ → Cnt ℕ) :
    Cnt (List (Gate ℕ)) := do
  let ps ← tpairsR h q
  let gA ← fanInR ps (fun p => tAR p.1 p.2) (fun p => srcAR q τR wR pAR p.1 p.2)
  let gB ← fanInR ps (fun p => tBR p.1 p.2) (fun p => srcBR q τR wR pBR p.1 p.2)
  let as ← Gen.rangeC M
  let Ts ← mapC (ancTabR R h k mR nbrR) as
  let n ← ancNR k R
  let gs ← Gen.rangeC n
  let gC ← fanInR gs ancR (srcAncR M indR Ts)
  let x ← appendC gB gC
  appendC gA x

/-- **The counted loads relabelled by `f`.** -/
theorem loadsR_val (τ : Fin h ≃ TileIdx w q) (m : Fin M → Fin h → Fin R × Fin R)
    (rt : Router R h) (f : BatchW H w M R q h K (ancN rt.k R) → ℕ)
    (τR : ℕ → Cnt (ℕ × ℕ × ℕ)) (wR : ℕ → Cnt ℕ) (mR : ℕ → ℕ → Cnt (ℕ × ℕ))
    (nbrR pAR pBR tAR tBR : ℕ → ℕ → Cnt ℕ) (indR ancR : ℕ → Cnt ℕ)
    (hτ : ∀ t : Fin h, (τR t).val = (((τ t).1 : ℕ), ((τ t).2.1 : ℕ), ((τ t).2.2 : ℕ)))
    (hw : ∀ e : Fin H, (wR e).val = w e)
    (hm : ∀ (a : Fin M) (t : Fin h), (mR a t).val = (((m a t).1 : ℕ), ((m a t).2 : ℕ)))
    (hnbr : ∀ (r : Fin R) (l : Fin 3), (nbrR r l).val = Rk.rk (rt.nbr r l))
    (hpA : ∀ (e : Fin H) (i : Fin (w e)), (pAR e i).val = f (portA e i))
    (hpB : ∀ (e : Fin H) (i : Fin (w e)), (pBR e i).val = f (portB e i))
    (htA : ∀ (t : Fin h) (i : Fin q), (tAR t i).val = f (tA t i))
    (htB : ∀ (t : Fin h) (i : Fin q), (tBR t i).val = f (tB t i))
    (hind : ∀ a : Fin M, (indR a).val = f (ind a))
    (hanc : ∀ g : Fin (ancN rt.k R), (ancR g).val = f (anc g)) :
    (loadsR M R h q rt.k τR wR mR nbrR pAR pBR tAR tBR indR ancR).val =
      (loads (K := K) τ m rt).map (Gate.map f) := by
  have hTs : ((List.range M).map fun a => (ancTabR R h rt.k mR nbrR a).val) =
      (List.finRange M).map fun a => tabE (AncRole rt.k R) (ancSet m rt a) := by
    rw [map_range_eq]
    exact List.map_congr_left fun a _ => ancTabR_val m rt mR nbrR hm hnbr a
  simp only [loadsR, val_bind, appendC_val, mapC_val, rangeC_val', ancNR_val]
  rw [hTs, loads_eq, List.map_append, List.map_append, tpairsR_val]
  congr 1
  · exact fanInR_val f (fun p : Fin h × Fin q => ((p.1 : ℕ), (p.2 : ℕ))) _
      (fun p => tA p.1 p.2) _ _ _
      (fun p _ => htA p.1 p.2) (fun p _ => srcAR_val τ f τR wR pAR hτ hw hpA p.1 p.2)
  congr 1
  · exact fanInR_val f (fun p : Fin h × Fin q => ((p.1 : ℕ), (p.2 : ℕ))) _
      (fun p => tB p.1 p.2) _ _ _
      (fun p _ => htB p.1 p.2) (fun p _ => srcBR_val τ f τR wR pBR hτ hw hpB p.1 p.2)
  · rw [← map_val_finRange]
    exact fanInR_val f Fin.val _ anc _ _ _ (fun g _ => hanc g)
      (fun g _ => srcAncR_val m rt f indR hind g)

/-- **The families of the left scatter**: the routing wires mapped by `fL` are the left bank,
the tile row ports and the shared ancillas (intermediate wires at `0`, switches at `2^k`, link
enables at `2^k + k 2^k`). -/
lemma fL_fam (rt : Router R h) (f : BatchW H w M R q h K (ancN rt.k R) → ℕ)
    (bLR tAR : ℕ → ℕ → Cnt ℕ) (ancR : ℕ → Cnt ℕ)
    (hbL : ∀ (r : Fin R) (i : Fin q), (bLR r i).val = f (bL r i))
    (htA : ∀ (t : Fin h) (i : Fin q), (tAR t i).val = f (tA t i))
    (hanc : ∀ g : Fin (ancN rt.k R), (ancR g).val = f (anc g)) :
    (∀ (r : Fin R) (b : Fin q), (bLR r b).val = (f ∘ fL rt.k) (RtW.bank r b)) ∧
    (∀ (j : Fin h) (b : Fin q), (tAR j b).val = (f ∘ fL rt.k) (RtW.src j b)) ∧
    (∀ p : Fin rt.k → Bool, (ancR (Rk.rk p)).val = (f ∘ fL rt.k) (RtW.mid p)) ∧
    (∀ s : SwI rt.k, (swOR (2 ^ rt.k) ancR (Rk.rk s)).val = (f ∘ fL rt.k) (RtW.sw s)) ∧
    (∀ (r : Fin R) (l : Fin 3),
      (enOR (2 ^ rt.k + rt.k * 2 ^ rt.k) ancR r l).val = (f ∘ fL rt.k) (RtW.en r l)) := by
  refine ⟨fun r b => hbL r b, fun j b => htA j b, fun p => hanc (ancE rt.k R (Sum.inl p)),
    fun s => ?_, fun r l => ?_⟩
  · simp only [swOR, val_bind, addN_val, Function.comp_apply, fL]
    rw [← rk_ancE_swL rt.k R s]
    exact hanc _
  · simp only [enOR, val_bind, mulC_val, addN_val, Function.comp_apply, fL]
    rw [show 2 ^ rt.k + rt.k * 2 ^ rt.k + ((l : ℕ) + 3 * r) =
      ((ancE rt.k R (Sum.inr (Sum.inl (Sum.inr (r, l)))) : Fin _) : ℕ) from
        (rk_ancE_enL rt.k R r l).symm]
    exact hanc _

/-- **The families of the right scatter**: the right bank, the tile column ports and the shared
ancillas (switches at `2^k + k 2^k + 3R`, link enables at `2^k + 2k 2^k + 3R`). -/
lemma fR_fam (rt : Router R h) (f : BatchW H w M R q h K (ancN rt.k R) → ℕ)
    (bRR tBR : ℕ → ℕ → Cnt ℕ) (ancR : ℕ → Cnt ℕ)
    (hbR : ∀ (r : Fin R) (i : Fin q), (bRR r i).val = f (bR r i))
    (htB : ∀ (t : Fin h) (i : Fin q), (tBR t i).val = f (tB t i))
    (hanc : ∀ g : Fin (ancN rt.k R), (ancR g).val = f (anc g)) :
    (∀ (r : Fin R) (b : Fin q), (bRR r b).val = (f ∘ fR rt.k) (RtW.bank r b)) ∧
    (∀ (j : Fin h) (b : Fin q), (tBR j b).val = (f ∘ fR rt.k) (RtW.src j b)) ∧
    (∀ p : Fin rt.k → Bool, (ancR (Rk.rk p)).val = (f ∘ fR rt.k) (RtW.mid p)) ∧
    (∀ s : SwI rt.k, (swOR (2 ^ rt.k + rt.k * 2 ^ rt.k + 3 * R) ancR (Rk.rk s)).val =
      (f ∘ fR rt.k) (RtW.sw s)) ∧
    (∀ (r : Fin R) (l : Fin 3),
      (enOR (2 ^ rt.k + rt.k * 2 ^ rt.k + 3 * R + rt.k * 2 ^ rt.k) ancR r l).val =
        (f ∘ fR rt.k) (RtW.en r l)) := by
  refine ⟨fun r b => hbR r b, fun j b => htB j b, fun p => hanc (ancE rt.k R (Sum.inl p)),
    fun s => ?_, fun r l => ?_⟩
  · simp only [swOR, val_bind, addN_val, Function.comp_apply, fR]
    rw [show 2 ^ rt.k + rt.k * 2 ^ rt.k + 3 * R + (Rk.rk s : ℕ) =
      ((ancE rt.k R (Sum.inr (Sum.inr (Sum.inl s))) : Fin _) : ℕ) from
        (rk_ancE_swR rt.k R s).symm]
    exact hanc _
  · simp only [enOR, val_bind, mulC_val, addN_val, Function.comp_apply, fR]
    rw [show 2 ^ rt.k + rt.k * 2 ^ rt.k + 3 * R + rt.k * 2 ^ rt.k + ((l : ℕ) + 3 * r) =
      ((ancE rt.k R (Sum.inr (Sum.inr (Sum.inr (r, l)))) : Fin _) : ℕ) from
        (rk_ancE_enR rt.k R r l).symm]
    exact hanc _

/-- **An explicit counted decision of the routing tests of a bank** (`Tests m rt`, decided
classically in `Batch.lean`): both destination lists of every alternative pass the routing
checker. -/
def testsR (M h : ℕ) (nbrR : ℕ → ℕ → Cnt ℕ) (mR : ℕ → ℕ → Cnt (ℕ × ℕ)) : Cnt Bool := do
  let as ← Gen.rangeC M
  let r ← findC (fun a => do
    let b₁ ← asgR h nbrR (lstLR mR a)
    let b₂ ← asgR h nbrR (lstRR mR a)
    pure (!(b₁ && b₂))) as
  pure r.isNone

/-- **The counted tests decide the routing tests of the bank.** -/
theorem testsR_val (m : Fin M → Fin h → Fin R × Fin R) (rt : Router R h)
    (mR : ℕ → ℕ → Cnt (ℕ × ℕ)) (nbrR : ℕ → ℕ → Cnt ℕ)
    (hm : ∀ (a : Fin M) (t : Fin h), (mR a t).val = (((m a t).1 : ℕ), ((m a t).2 : ℕ)))
    (hnbr : ∀ (r : Fin R) (l : Fin 3), (nbrR r l).val = Rk.rk (rt.nbr r l)) :
    (testsR M h nbrR mR).val = true ↔ Tests m rt := by
  simp only [testsR, val_bind, val_pure, findC_val, rangeC_val', Option.isNone_iff_eq_none,
    List.find?_eq_none, List.mem_range, Tests]
  constructor
  · intro H a
    have := H a a.isLt
    rw [asgR_val rt nbrR _ hnbr (lstL m a) (lstLR_val m mR hm a),
      asgR_val rt nbrR _ hnbr (lstR m a) (lstRR_val m mR hm a)] at this
    simpa using this
  · intro H a ha
    have := H ⟨a, ha⟩
    have e1 := asgR_val rt nbrR (lstLR mR a) hnbr (lstL m ⟨a, ha⟩)
      (fun t => lstLR_val m mR hm ⟨a, ha⟩ t)
    have e2 := asgR_val rt nbrR (lstRR mR a) hnbr (lstR m ⟨a, ha⟩)
      (fun t => lstRR_val m mR hm ⟨a, ha⟩ t)
    rw [e1, e2]
    simpa using this

lemma map_map_gate {ι κ : Type*} (g : ι → κ) (f : κ → ℕ) (l : List (Gate ι)) :
    (l.map (Gate.map g)).map (Gate.map f) = l.map (Gate.map (f ∘ g)) := by
  rw [List.map_map]
  congr 1
  funext x
  cases x <;> rfl

/-- **The counted preparation** (`pre`, Section 6.4): the loads, then the left scatter on the
left bank, the tile row ports and the ancillas, then the right scatter on the right bank, the
tile column ports and the ancillas. -/
def preR (M R h q k : ℕ) (τR : ℕ → Cnt (ℕ × ℕ × ℕ)) (wR : ℕ → Cnt ℕ)
    (mR : ℕ → ℕ → Cnt (ℕ × ℕ)) (nbrR pAR pBR tAR tBR bLR bRR : ℕ → ℕ → Cnt ℕ)
    (indR ancR : ℕ → Cnt ℕ) : Cnt (List (Gate ℕ)) := do
  let P ← pow2C k
  let kP ← mulC k P
  let o₁ ← addN P kP
  let R₃ ← mulC 3 R
  let o₂ ← addN o₁ R₃
  let o₃ ← addN o₂ kP
  let ld ← loadsR M R h q k τR wR mR nbrR pAR pBR tAR tBR indR ancR
  let rL ← routeR R h q k nbrR bLR tAR (enOR o₁ ancR) ancR (swOR P ancR)
  let rR ← routeR R h q k nbrR bRR tBR (enOR o₃ ancR) ancR (swOR o₂ ancR)
  let a ← appendC ld rL
  appendC a rR

/-- **The counted preparation relabelled by `f`** (Section 6.4): for every numbering `f` of the
wires of the bank event computed by the families. -/
theorem preR_val (τ : Fin h ≃ TileIdx w q) (m : Fin M → Fin h → Fin R × Fin R)
    (rt : Router R h) (f : BatchW H w M R q h K (ancN rt.k R) → ℕ)
    (τR : ℕ → Cnt (ℕ × ℕ × ℕ)) (wR : ℕ → Cnt ℕ) (mR : ℕ → ℕ → Cnt (ℕ × ℕ))
    (nbrR pAR pBR tAR tBR bLR bRR : ℕ → ℕ → Cnt ℕ) (indR ancR : ℕ → Cnt ℕ)
    (hτ : ∀ t : Fin h, (τR t).val = (((τ t).1 : ℕ), ((τ t).2.1 : ℕ), ((τ t).2.2 : ℕ)))
    (hw : ∀ e : Fin H, (wR e).val = w e)
    (hm : ∀ (a : Fin M) (t : Fin h), (mR a t).val = (((m a t).1 : ℕ), ((m a t).2 : ℕ)))
    (hnbr : ∀ (r : Fin R) (l : Fin 3), (nbrR r l).val = Rk.rk (rt.nbr r l))
    (hpA : ∀ (e : Fin H) (i : Fin (w e)), (pAR e i).val = f (portA e i))
    (hpB : ∀ (e : Fin H) (i : Fin (w e)), (pBR e i).val = f (portB e i))
    (htA : ∀ (t : Fin h) (i : Fin q), (tAR t i).val = f (tA t i))
    (htB : ∀ (t : Fin h) (i : Fin q), (tBR t i).val = f (tB t i))
    (hbL : ∀ (r : Fin R) (i : Fin q), (bLR r i).val = f (bL r i))
    (hbR : ∀ (r : Fin R) (i : Fin q), (bRR r i).val = f (bR r i))
    (hind : ∀ a : Fin M, (indR a).val = f (ind a))
    (hanc : ∀ g : Fin (ancN rt.k R), (ancR g).val = f (anc g)) :
    (preR M R h q rt.k τR wR mR nbrR pAR pBR tAR tBR bLR bRR indR ancR).val =
      (pre (K := K) τ m rt).map (Gate.map f) := by
  simp only [preR, val_bind, appendC_val, pow2C_val, mulC_val, addN_val]
  rw [loadsR_val τ m rt f τR wR mR nbrR pAR pBR tAR tBR indR ancR hτ hw hm hnbr hpA hpB htA htB
    hind hanc]
  rw [pre, List.map_append, List.map_append, map_map_gate, map_map_gate]
  congr 2
  · refine routeR_val rt (f ∘ fL rt.k) nbrR bLR tAR _ ancR _ hnbr (fun r b => hbL r b)
      (fun j b => htA j b) (fun p => hanc (ancE rt.k R (Sum.inl p))) (fun s => ?_) (fun r l => ?_)
    · simp only [swOR, val_bind, addN_val, Function.comp_apply, fL]
      rw [← rk_ancE_swL rt.k R s]
      exact hanc _
    · simp only [enOR, val_bind, mulC_val, addN_val, Function.comp_apply, fL]
      rw [show 2 ^ rt.k + rt.k * 2 ^ rt.k + ((l : ℕ) + 3 * r) =
        ((ancE rt.k R (Sum.inr (Sum.inl (Sum.inr (r, l)))) : Fin _) : ℕ) from
          (rk_ancE_enL rt.k R r l).symm]
      exact hanc _
  · refine routeR_val rt (f ∘ fR rt.k) nbrR bRR tBR _ ancR _ hnbr (fun r b => hbR r b)
      (fun j b => htB j b) (fun p => hanc (ancE rt.k R (Sum.inl p))) (fun s => ?_) (fun r l => ?_)
    · simp only [swOR, val_bind, addN_val, Function.comp_apply, fR]
      rw [show 2 ^ rt.k + rt.k * 2 ^ rt.k + 3 * R + (Rk.rk s : ℕ) =
        ((ancE rt.k R (Sum.inr (Sum.inr (Sum.inl s))) : Fin _) : ℕ) from
          (rk_ancE_swR rt.k R s).symm]
      exact hanc _
    · simp only [enOR, val_bind, mulC_val, addN_val, Function.comp_apply, fR]
      rw [show 2 ^ rt.k + rt.k * 2 ^ rt.k + 3 * R + rt.k * 2 ^ rt.k + ((l : ℕ) + 3 * r) =
        ((ancE rt.k R (Sum.inr (Sum.inr (Sum.inr (r, l)))) : Fin _) : ℕ) from
          (rk_ancE_enR rt.k R r l).symm]
      exact hanc _

end Pre

/-! ### Costs -/

section Cost

variable {H : ℕ} {w : Fin H → ℕ} {M R q h K : ℕ} {Z c : ℕ}

/-- A tile block `I < nblk w q` and a position `i < q` stay below `w + q`. -/
lemma blk_lt {w q I i : ℕ} (hI : I < nblk w q) (hi : i < q) : I * q + i < w + q ∧ I < w + q := by
  have h1 := mul_nblk_le w q
  have h2 : q * (I + 1) ≤ q * nblk w q := Nat.mul_le_mul_left _ hI
  constructor
  · have : I * q + q ≤ w + q - 1 := by nlinarith
    omega
  · have : I ≤ I * q := Nat.le_mul_of_pos_right _ (by omega)
    have : I * q + q ≤ w + q - 1 := by nlinarith
    omega

lemma srcAR_cost_le (τ : Fin h ≃ TileIdx w q) (τR : ℕ → Cnt (ℕ × ℕ × ℕ)) (wR : ℕ → Cnt ℕ)
    (pAR : ℕ → ℕ → Cnt ℕ)
    (hτ : ∀ t : Fin h, (τR t).val = (((τ t).1 : ℕ), ((τ t).2.1 : ℕ), ((τ t).2.2 : ℕ)))
    (hw : ∀ e : Fin H, (wR e).val = w e) (hwZ : ∀ e : Fin H, w e + q < 2 ^ Z)
    (hτc : ∀ t : Fin h, (τR t).cost ≤ c) (hwc : ∀ e : Fin H, (wR e).cost ≤ c)
    (hpc : ∀ (e : Fin H) (i : Fin (w e)), (pAR e i).cost ≤ c) (t : Fin h) (i : Fin q) :
    (srcAR q τR wR pAR t i).cost ≤ 3 * c + 3 * cB Z := by
  obtain ⟨hb, hI⟩ := blk_lt (τ t).2.1.isLt i.isLt
  have hZ := hwZ (τ t).1
  have c1 : cN ((τ t).2.1 : ℕ) q ≤ cB Z := cN_le_cB (by omega) (by omega)
  have c2 : cN (((τ t).2.1 : ℕ) * q) i ≤ cB Z := cN_le_cB (by omega) (by omega)
  have c3 : cN (((τ t).2.1 : ℕ) * q + i) (w (τ t).1) ≤ cB Z := cN_le_cB (by omega) (by omega)
  have e1 := hτc t
  have e2 := hwc (τ t).1
  simp only [srcAR, cost_bind, mulC_cost, mulC_val, addN_cost, addN_val, ltC_cost, ltC_val, hτ t,
    hw]
  split_ifs with hc
  · simp only [decide_eq_true_eq] at hc
    have e3 : (pAR (τ t).1 (((τ t).2.1 : ℕ) * q + i)).cost ≤ c := hpc (τ t).1 ⟨_, hc⟩
    simp only [cost_bind, cost_pure]
    omega
  · simp only [cost_pure]; omega

lemma srcBR_cost_le (τ : Fin h ≃ TileIdx w q) (τR : ℕ → Cnt (ℕ × ℕ × ℕ)) (wR : ℕ → Cnt ℕ)
    (pBR : ℕ → ℕ → Cnt ℕ)
    (hτ : ∀ t : Fin h, (τR t).val = (((τ t).1 : ℕ), ((τ t).2.1 : ℕ), ((τ t).2.2 : ℕ)))
    (hw : ∀ e : Fin H, (wR e).val = w e) (hwZ : ∀ e : Fin H, w e + q < 2 ^ Z)
    (hτc : ∀ t : Fin h, (τR t).cost ≤ c) (hwc : ∀ e : Fin H, (wR e).cost ≤ c)
    (hpc : ∀ (e : Fin H) (i : Fin (w e)), (pBR e i).cost ≤ c) (t : Fin h) (j : Fin q) :
    (srcBR q τR wR pBR t j).cost ≤ 3 * c + 3 * cB Z := by
  obtain ⟨hb, hI⟩ := blk_lt (τ t).2.2.isLt j.isLt
  have hZ := hwZ (τ t).1
  have c1 : cN ((τ t).2.2 : ℕ) q ≤ cB Z := cN_le_cB (by omega) (by omega)
  have c2 : cN (((τ t).2.2 : ℕ) * q) j ≤ cB Z := cN_le_cB (by omega) (by omega)
  have c3 : cN (((τ t).2.2 : ℕ) * q + j) (w (τ t).1) ≤ cB Z := cN_le_cB (by omega) (by omega)
  have e1 := hτc t
  have e2 := hwc (τ t).1
  simp only [srcBR, cost_bind, mulC_cost, mulC_val, addN_cost, addN_val, ltC_cost, ltC_val, hτ t,
    hw]
  split_ifs with hc
  · simp only [decide_eq_true_eq] at hc
    have e3 : (pBR (τ t).1 (((τ t).2.2 : ℕ) * q + j)).cost ≤ c := hpc (τ t).1 ⟨_, hc⟩
    simp only [cost_bind, cost_pure]
    omega
  · simp only [cost_pure]; omega

lemma length_srcAR_le (q : ℕ) (τR : ℕ → Cnt (ℕ × ℕ × ℕ)) (wR : ℕ → Cnt ℕ) (pAR : ℕ → ℕ → Cnt ℕ)
    (t i : ℕ) : (srcAR q τR wR pAR t i).val.length ≤ 1 := by
  simp only [srcAR, val_bind]
  split_ifs <;> simp

lemma length_srcBR_le (q : ℕ) (τR : ℕ → Cnt (ℕ × ℕ × ℕ)) (wR : ℕ → Cnt ℕ) (pBR : ℕ → ℕ → Cnt ℕ)
    (t j : ℕ) : (srcBR q τR wR pBR t j).val.length ≤ 1 := by
  simp only [srcBR, val_bind]
  split_ifs <;> simp

lemma fanInR_cost_le {α : Type} (ks : List α) (vR : α → Cnt ℕ) (csR : α → Cnt (List ℕ))
    (cv cc L : ℕ) (hv : ∀ x ∈ ks, (vR x).cost ≤ cv) (hc : ∀ x ∈ ks, (csR x).cost ≤ cc)
    (hL : ∀ x ∈ ks, (csR x).val.length ≤ L) :
    (fanInR ks vR csR).cost ≤ ks.length * (cv + cc + 2 * L + 1) :=
  flatMapC_cost_le _ ks fun x hx => by
    have h1 := hv x hx
    have h2 := hc x hx
    have h3 := hL x hx
    simp only [cost_bind, val_bind, mapC_cost, mapC_val, cost_pure, List.map_const',
      List.sum_replicate, smul_eq_mul, mul_zero, List.length_map, zero_add]
    omega

lemma length_fanInR_le {α : Type} (ks : List α) (vR : α → Cnt ℕ) (csR : α → Cnt (List ℕ))
    (L : ℕ) (hL : ∀ x ∈ ks, (csR x).val.length ≤ L) :
    (fanInR ks vR csR).val.length ≤ ks.length * L :=
  Matching.length_flatMapC_le _ ks L fun x hx => by
    simp only [val_bind, mapC_val, val_pure, List.length_map]
    exact hL x hx

lemma tpairsR_cost_le {h q : ℕ} (hh : h < 2 ^ Z) (hq : q < 2 ^ Z) :
    (tpairsR h q).cost ≤ h * cB Z + h * (q * cB Z + 2 * q + 1) := by
  simp only [tpairsR, cost_bind, rangeC_val']
  refine Nat.add_le_add (rangeC_cost_le' hh) (le_trans (flatMapC_cost_le _ (List.range h)
    (B := q * cB Z + 2 * q + 1) fun t _ => ?_) (by simp))
  simp only [cost_bind, val_bind, rangeC_val', mapC_val, List.length_map, List.length_range]
  have c1 := rangeC_cost_le' hq
  have c2 := mapC_cost_le (fun i => (pure (t, i) : Cnt (ℕ × ℕ))) (List.range q) (B := 0)
    fun _ _ => le_refl _
  rw [List.length_range] at c2
  omega

lemma length_tpairsR (h q : ℕ) : (tpairsR h q).val.length = h * q := by
  rw [tpairsR_val, List.length_map, Enum.list_prod]
  simp [Enum.list_fin, List.length_flatMap]

lemma srcAncR_cost_le {M : ℕ} {indR : ℕ → Cnt ℕ} {Ts : List (List Bool)} {g n : ℕ}
    (hM : M < 2 ^ Z) (hg : g < n) (hind : ∀ a, a < M → (indR a).cost ≤ c) :
    (srcAncR M indR Ts g).cost ≤ M * cB Z + M * (M + n + 1) + M * (c + 1) := by
  simp only [srcAncR, cost_bind, rangeC_val']
  have c1 := rangeC_cost_le' hM
  have c2 := filterC_cost_le (fun a => do
    let T ← nthC [] Ts a
    nthC false T g) (List.range M) (B := M + n) fun a ha => by
      rw [List.mem_range] at ha
      simp only [cost_bind]
      have := nthC_cost_le [] Ts a
      have := nthC_cost_le false (nthC [] Ts a).val g
      omega
  rw [List.length_range] at c2
  have hsub : ∀ a ∈ (filterC (fun a => do
      let T ← nthC [] Ts a
      nthC false T g) (List.range M)).val, a < M := by
    intro a ha
    rw [filterC_val, List.mem_filter, List.mem_range] at ha
    exact ha.1
  have hlen : (filterC (fun a => do
      let T ← nthC [] Ts a
      nthC false T g) (List.range M)).val.length ≤ M := by
    rw [filterC_val]
    exact le_trans (List.length_filter_le _ _) (by simp)
  have c3 := mapC_cost_le indR _ (B := c) fun a ha => hind a (hsub a ha)
  have c4 := Nat.mul_le_mul_right (c + 1) hlen
  omega

lemma length_srcAncR_le {M : ℕ} {indR : ℕ → Cnt ℕ} {Ts : List (List Bool)} {g : ℕ} :
    (srcAncR M indR Ts g).val.length ≤ M := by
  simp only [srcAncR, val_bind, mapC_val, List.length_map, filterC_val, rangeC_val']
  exact le_trans (List.length_filter_le _ _) (by simp)

lemma ancN_eq (k R : ℕ) : ancN k R = 2 ^ k + 2 * (k * 2 ^ k + 3 * R) := rfl

lemma ancNR_cost_le {k R : ℕ} (hk : k + 2 ≤ Z) (hn : ancN k R < 2 ^ Z) :
    (ancNR k R).cost ≤ k * cB Z + 5 * cB Z := by
  have hd := ancN_eq k R
  have hP1 : 1 ≤ 2 ^ k := Nat.one_le_two_pow
  have hP : 2 ^ k ≤ ancN k R := by omega
  have hkP : k * 2 ^ k ≤ ancN k R := by omega
  have hR3 : 3 * R ≤ ancN k R := by omega
  have hk' : k < 2 ^ k := Nat.lt_two_pow_self
  have c0 := pow2C_cost_le k
  have c0' : k * cB (k + 1) ≤ k * cB Z := Nat.mul_le_mul_left _ (cB_mono (by omega))
  have c1 : cN k (2 ^ k) ≤ cB Z := cN_le_cB (by omega) (by omega)
  have c2 : cN 3 R ≤ cB Z := cN_le_cB (by
    have : 2 ^ 2 ≤ 2 ^ Z := Nat.pow_le_pow_right (by norm_num) (by omega)
    omega) (by omega)
  have c3 : cN (k * 2 ^ k) (3 * R) ≤ cB Z := cN_le_cB (by omega) (by omega)
  have c4 : cN 2 (k * 2 ^ k + 3 * R) ≤ cB Z := cN_le_cB (by
    have : 2 ^ 2 ≤ 2 ^ Z := Nat.pow_le_pow_right (by norm_num) (by omega)
    omega) (by omega)
  have c5 : cN (2 ^ k) (2 * (k * 2 ^ k + 3 * R)) ≤ cB Z := cN_le_cB (by omega)
    (by omega)
  simp only [ancNR, cost_bind, pow2C_val, mulC_cost, mulC_val, addN_cost, addN_val]
  omega

/-- The cost bound of the settings of one alternative. -/
def ancTabB (R h k Z c : ℕ) : ℕ :=
  k * cB Z + 2 ^ k * (cB Z + 1) + 2 * swSetB h k Z c c + 2 * enSetB R h Z c c +
    (3 * (k * 2 ^ k) + 3 * R + 2 ^ k + 4)

lemma ancTabR_cost_le (m : Fin M → Fin h → Fin R × Fin R) (rt : Router R h)
    (mR : ℕ → ℕ → Cnt (ℕ × ℕ)) (nbrR : ℕ → ℕ → Cnt ℕ)
    (hm : ∀ (a : Fin M) (t : Fin h), (mR a t).val = (((m a t).1 : ℕ), ((m a t).2 : ℕ)))
    (hnbr : ∀ (r : Fin R) (l : Fin 3), (nbrR r l).val = Rk.rk (rt.nbr r l))
    (hh : h + 1 < 2 ^ Z) (hkZ : 2 * rt.k + 2 ≤ Z) (hR : 3 * R + 3 < 2 ^ Z)
    (hmc : ∀ a t, a < M → t < h → (mR a t).cost ≤ c)
    (hnc : ∀ r l, r < R → l < 3 → (nbrR r l).cost ≤ c) (a : Fin M) :
    (ancTabR R h rt.k mR nbrR a).cost ≤ ancTabB R h rt.k Z c := by
  have hP : 2 ^ rt.k < 2 ^ Z := Nat.pow_lt_pow_right (by norm_num) (by omega)
  have c0 := pow2C_cost_le rt.k
  have c0' : rt.k * cB (rt.k + 1) ≤ rt.k * cB Z := Nat.mul_le_mul_left _ (cB_mono (by omega))
  have c1 := replC_cost_le (n := 2 ^ rt.k) false hP
  have hLc : ∀ j, j < h → (lstLR mR a j).cost ≤ c := fun j hj => by
    simp only [lstLR, cost_bind, cost_pure, add_zero]; exact hmc a j a.isLt hj
  have hRc : ∀ j, j < h → (lstRR mR a j).cost ≤ c := fun j hj => by
    simp only [lstRR, cost_bind, cost_pure, add_zero]; exact hmc a j a.isLt hj
  have c2 := swSetR_cost_le rt nbrR _ hnbr (lstL m a) (lstLR_val m mR hm a) hh hkZ hLc hnc
  have c3 := enSetR_cost_le rt nbrR _ hnbr (lstL m a) (lstLR_val m mR hm a) hh hR (by omega)
    hLc hnc
  have c4 := swSetR_cost_le rt nbrR _ hnbr (lstR m a) (lstRR_val m mR hm a) hh hkZ hRc hnc
  have c5 := enSetR_cost_le rt nbrR _ hnbr (lstR m a) (lstRR_val m mR hm a) hh hR (by omega)
    hRc hnc
  simp only [ancTabR, cost_bind, appendC_cost, appendC_val, pow2C_val, List.length_append,
    replC_val, List.length_replicate]
  rw [swSetR_val rt nbrR _ hnbr (lstL m a) (lstLR_val m mR hm a),
    enSetR_val rt nbrR _ hnbr (lstL m a) (lstLR_val m mR hm a),
    swSetR_val rt nbrR _ hnbr (lstR m a) (lstRR_val m mR hm a)]
  simp only [length_tabE, card_rk_SwI, Rk.card_prod, Rk.card_fin]
  unfold ancTabB
  nlinarith

/-- The cost bound of the loads. -/
def loadsB (M R h q k Z c : ℕ) : ℕ :=
  (h * cB Z + h * (q * cB Z + 2 * q + 1)) + 2 * (h * q * (4 * c + 3 * cB Z + 3)) +
    (M * cB Z + M * (ancTabB R h k Z c + 1)) + (k * cB Z + 5 * cB Z) +
    (ancN k R * cB Z + ancN k R * (c + (M * cB Z + M * (M + ancN k R + 1) + M * (c + 1)) +
      2 * M + 1)) + (h * q + 1 + (h * q + 1))

/-- **The cost of the counted loads.** -/
theorem loadsR_cost_le (τ : Fin h ≃ TileIdx w q) (m : Fin M → Fin h → Fin R × Fin R)
    (rt : Router R h) (τR : ℕ → Cnt (ℕ × ℕ × ℕ)) (wR : ℕ → Cnt ℕ) (mR : ℕ → ℕ → Cnt (ℕ × ℕ))
    (nbrR pAR pBR tAR tBR : ℕ → ℕ → Cnt ℕ) (indR ancR : ℕ → Cnt ℕ)
    (hτ : ∀ t : Fin h, (τR t).val = (((τ t).1 : ℕ), ((τ t).2.1 : ℕ), ((τ t).2.2 : ℕ)))
    (hw : ∀ e : Fin H, (wR e).val = w e)
    (hm : ∀ (a : Fin M) (t : Fin h), (mR a t).val = (((m a t).1 : ℕ), ((m a t).2 : ℕ)))
    (hnbr : ∀ (r : Fin R) (l : Fin 3), (nbrR r l).val = Rk.rk (rt.nbr r l))
    (hwZ : ∀ e : Fin H, w e + q < 2 ^ Z) (hh : h + 1 < 2 ^ Z) (hq : q < 2 ^ Z)
    (hM : M < 2 ^ Z) (hkZ : 2 * rt.k + 2 ≤ Z) (hR : 3 * R + 3 < 2 ^ Z)
    (hn : ancN rt.k R < 2 ^ Z)
    (hτc : ∀ t : Fin h, (τR t).cost ≤ c) (hwc : ∀ e : Fin H, (wR e).cost ≤ c)
    (hmc : ∀ a t, a < M → t < h → (mR a t).cost ≤ c)
    (hnc : ∀ r l, r < R → l < 3 → (nbrR r l).cost ≤ c)
    (hpAc : ∀ (e : Fin H) (i : Fin (w e)), (pAR e i).cost ≤ c)
    (hpBc : ∀ (e : Fin H) (i : Fin (w e)), (pBR e i).cost ≤ c)
    (htAc : ∀ t i, t < h → i < q → (tAR t i).cost ≤ c)
    (htBc : ∀ t i, t < h → i < q → (tBR t i).cost ≤ c)
    (hindc : ∀ a, a < M → (indR a).cost ≤ c) (hancc : ∀ g, g < ancN rt.k R → (ancR g).cost ≤ c) :
    (loadsR M R h q rt.k τR wR mR nbrR pAR pBR tAR tBR indR ancR).cost ≤
      loadsB M R h q rt.k Z c := by
  have hps : ∀ p ∈ (tpairsR h q).val, p.1 < h ∧ p.2 < q := by
    intro p hp
    rw [tpairsR_val, List.mem_map] at hp
    obtain ⟨x, -, rfl⟩ := hp
    exact ⟨x.1.isLt, x.2.isLt⟩
  have c1 := tpairsR_cost_le (h := h) (q := q) (by omega) hq
  have c2 := fanInR_cost_le (tpairsR h q).val (fun p => tAR p.1 p.2)
    (fun p => srcAR q τR wR pAR p.1 p.2) c (3 * c + 3 * cB Z) 1
    (fun p hp => htAc p.1 p.2 (hps p hp).1 (hps p hp).2)
    (fun p hp => srcAR_cost_le τ τR wR pAR hτ hw hwZ hτc hwc hpAc ⟨p.1, (hps p hp).1⟩
      ⟨p.2, (hps p hp).2⟩)
    (fun p _ => length_srcAR_le _ _ _ _ _ _)
  have c3 := fanInR_cost_le (tpairsR h q).val (fun p => tBR p.1 p.2)
    (fun p => srcBR q τR wR pBR p.1 p.2) c (3 * c + 3 * cB Z) 1
    (fun p hp => htBc p.1 p.2 (hps p hp).1 (hps p hp).2)
    (fun p hp => srcBR_cost_le τ τR wR pBR hτ hw hwZ hτc hwc hpBc ⟨p.1, (hps p hp).1⟩
      ⟨p.2, (hps p hp).2⟩)
    (fun p _ => length_srcBR_le _ _ _ _ _ _)
  have l2 := length_fanInR_le (tpairsR h q).val (fun p => tAR p.1 p.2)
    (fun p => srcAR q τR wR pAR p.1 p.2) 1 (fun p _ => length_srcAR_le _ _ _ _ _ _)
  have l3 := length_fanInR_le (tpairsR h q).val (fun p => tBR p.1 p.2)
    (fun p => srcBR q τR wR pBR p.1 p.2) 1 (fun p _ => length_srcBR_le _ _ _ _ _ _)
  rw [length_tpairsR] at c2 c3 l2 l3
  have c4 := rangeC_cost_le' hM
  have c5 := mapC_cost_le (ancTabR R h rt.k mR nbrR) (List.range M) (B := ancTabB R h rt.k Z c)
    fun a ha => ancTabR_cost_le m rt mR nbrR hm hnbr hh hkZ hR hmc hnc ⟨a, List.mem_range.1 ha⟩
  rw [List.length_range] at c5
  have c6 := ancNR_cost_le (k := rt.k) (R := R) (Z := Z) (by omega) hn
  have c7 := rangeC_cost_le' hn
  have c8 := fanInR_cost_le (List.range (ancN rt.k R)) ancR
    (srcAncR M indR (List.map (fun a => (ancTabR R h rt.k mR nbrR a).val) (List.range M)))
    c (M * cB Z + M * (M + ancN rt.k R + 1) + M * (c + 1)) M
    (fun g hg => hancc g (List.mem_range.1 hg))
    (fun g hg => srcAncR_cost_le hM (List.mem_range.1 hg) hindc)
    (fun g _ => length_srcAncR_le)
  rw [List.length_range] at c8
  simp only [loadsR, cost_bind, appendC_cost, appendC_val, mapC_val, rangeC_val', ancNR_val]
  unfold loadsB
  have e : h * q * 1 = h * q := by ring
  rw [e] at l2 l3
  linarith

lemma length_loadsR_le (M R h q k : ℕ) (τR : ℕ → Cnt (ℕ × ℕ × ℕ)) (wR : ℕ → Cnt ℕ)
    (mR : ℕ → ℕ → Cnt (ℕ × ℕ)) (nbrR pAR pBR tAR tBR : ℕ → ℕ → Cnt ℕ) (indR ancR : ℕ → Cnt ℕ) :
    (loadsR M R h q k τR wR mR nbrR pAR pBR tAR tBR indR ancR).val.length ≤
      2 * (h * q) + ancN k R * M := by
  have l2 := length_fanInR_le (tpairsR h q).val (fun p => tAR p.1 p.2)
    (fun p => srcAR q τR wR pAR p.1 p.2) 1 (fun p _ => length_srcAR_le _ _ _ _ _ _)
  have l3 := length_fanInR_le (tpairsR h q).val (fun p => tBR p.1 p.2)
    (fun p => srcBR q τR wR pBR p.1 p.2) 1 (fun p _ => length_srcBR_le _ _ _ _ _ _)
  have l4 := length_fanInR_le (List.range (ancN k R)) ancR
    (srcAncR M indR (List.map (fun a => (ancTabR R h k mR nbrR a).val) (List.range M))) M
    (fun g _ => length_srcAncR_le)
  rw [length_tpairsR] at l2 l3
  rw [List.length_range] at l4
  simp only [loadsR, val_bind, appendC_val, mapC_val, rangeC_val', ancNR_val, List.length_append]
  omega

/-- The cost bound of the preparation. -/
def preB (M R h q k Z c : ℕ) : ℕ :=
  k * cB Z + 5 * cB Z + loadsB M R h q k Z c +
    2 * (q * (cB Z + planeB R h k Z (c + 3 * cB Z) + 2 * h + 6 * (k * 2 ^ k) + 3 * R + 1)) +
    (2 * (h * q) + ancN k R * M + 1) +
    (2 * (h * q) + ancN k R * M + q * (2 * h + 6 * (k * 2 ^ k) + 3 * R) + 1)

/-- **The cost of the counted preparation** (Section 6.4): the loads, two routing scatters, the
offsets and the concatenations. -/
theorem preR_cost_le (τ : Fin h ≃ TileIdx w q) (m : Fin M → Fin h → Fin R × Fin R)
    (rt : Router R h) (τR : ℕ → Cnt (ℕ × ℕ × ℕ)) (wR : ℕ → Cnt ℕ) (mR : ℕ → ℕ → Cnt (ℕ × ℕ))
    (nbrR pAR pBR tAR tBR bLR bRR : ℕ → ℕ → Cnt ℕ) (indR ancR : ℕ → Cnt ℕ)
    (hτ : ∀ t : Fin h, (τR t).val = (((τ t).1 : ℕ), ((τ t).2.1 : ℕ), ((τ t).2.2 : ℕ)))
    (hw : ∀ e : Fin H, (wR e).val = w e)
    (hm : ∀ (a : Fin M) (t : Fin h), (mR a t).val = (((m a t).1 : ℕ), ((m a t).2 : ℕ)))
    (hnbr : ∀ (r : Fin R) (l : Fin 3), (nbrR r l).val = Rk.rk (rt.nbr r l))
    (hwZ : ∀ e : Fin H, w e + q < 2 ^ Z) (hh : h + 1 < 2 ^ Z) (hq : q < 2 ^ Z)
    (hM : M < 2 ^ Z) (hkZ : 2 * rt.k + 2 ≤ Z) (hR : 3 * R + 3 < 2 ^ Z)
    (hn : ancN rt.k R < 2 ^ Z)
    (hτc : ∀ t : Fin h, (τR t).cost ≤ c) (hwc : ∀ e : Fin H, (wR e).cost ≤ c)
    (hmc : ∀ a t, a < M → t < h → (mR a t).cost ≤ c)
    (hnc : ∀ r l, r < R → l < 3 → (nbrR r l).cost ≤ c)
    (hpAc : ∀ (e : Fin H) (i : Fin (w e)), (pAR e i).cost ≤ c)
    (hpBc : ∀ (e : Fin H) (i : Fin (w e)), (pBR e i).cost ≤ c)
    (htAc : ∀ t i, t < h → i < q → (tAR t i).cost ≤ c)
    (htBc : ∀ t i, t < h → i < q → (tBR t i).cost ≤ c)
    (hbLc : ∀ r i, r < R → i < q → (bLR r i).cost ≤ c)
    (hbRc : ∀ r i, r < R → i < q → (bRR r i).cost ≤ c)
    (hindc : ∀ a, a < M → (indR a).cost ≤ c) (hancc : ∀ g, g < ancN rt.k R → (ancR g).cost ≤ c) :
    (preR M R h q rt.k τR wR mR nbrR pAR pBR tAR tBR bLR bRR indR ancR).cost ≤
      preB M R h q rt.k Z c := by
  have hd := ancN_eq rt.k R
  have hP1 : 1 ≤ 2 ^ rt.k := Nat.one_le_two_pow
  have hP : 2 ^ rt.k ≤ ancN rt.k R := by omega
  have hkP : rt.k * 2 ^ rt.k ≤ ancN rt.k R := by omega
  have hR3 : 3 * R ≤ ancN rt.k R := by omega
  have hk' : rt.k < 2 ^ rt.k := Nat.lt_two_pow_self
  have hhk := rt.hh
  have h4 : 3 < 2 ^ Z := by
    have : 2 ^ 2 ≤ 2 ^ Z := Nat.pow_le_pow_right (by norm_num) (by omega)
    omega
  -- offsets
  have c0 := pow2C_cost_le rt.k
  have c0' : rt.k * cB (rt.k + 1) ≤ rt.k * cB Z := Nat.mul_le_mul_left _ (cB_mono (by omega))
  have o1 : cN rt.k (2 ^ rt.k) ≤ cB Z := cN_le_cB (by omega) (by omega)
  have o2 : cN (2 ^ rt.k) (rt.k * 2 ^ rt.k) ≤ cB Z := cN_le_cB (by omega) (by omega)
  have o3 : cN 3 R ≤ cB Z := cN_le_cB h4 (by omega)
  have o4 : cN (2 ^ rt.k + rt.k * 2 ^ rt.k) (3 * R) ≤ cB Z := cN_le_cB (by omega) (by omega)
  have o5 : cN (2 ^ rt.k + rt.k * 2 ^ rt.k + 3 * R) (rt.k * 2 ^ rt.k) ≤ cB Z :=
    cN_le_cB (by omega) (by omega)
  -- loads
  have cL := loadsR_cost_le τ m rt τR wR mR nbrR pAR pBR tAR tBR indR ancR hτ hw hm hnbr hwZ hh
    hq hM hkZ hR hn hτc hwc hmc hnc hpAc hpBc htAc htBc hindc hancc
  have lL := length_loadsR_le M R h q rt.k τR wR mR nbrR pAR pBR tAR tBR indR ancR
  -- the scatters
  have hnv : ∀ r l, r < R → l < 3 → (nbrR r l).val < 2 ^ rt.k := by
    intro r l hr hl
    have := hnbr ⟨r, hr⟩ ⟨l, hl⟩
    simp only at this
    rw [this]
    exact rk_bits_lt _
  have hen : ∀ o, o + 3 * R ≤ ancN rt.k R → ∀ r l, r < R → l < 3 →
      (enOR o ancR r l).cost ≤ c + 3 * cB Z := by
    intro o ho r l hr hl
    have e1 : cN 3 r ≤ cB Z := cN_le_cB h4 (by omega)
    have e2 : cN l (3 * r) ≤ cB Z := cN_le_cB (by omega) (by omega)
    have e3 : cN o (l + 3 * r) ≤ cB Z := cN_le_cB (by omega) (by omega)
    have e4 := hancc (o + (l + 3 * r)) (by omega)
    simp only [enOR, cost_bind, mulC_cost, mulC_val, addN_cost, addN_val]
    omega
  have hsw : ∀ o, o + rt.k * 2 ^ rt.k ≤ ancN rt.k R → ∀ s, s < rt.k * 2 ^ rt.k →
      (swOR o ancR s).cost ≤ c + 3 * cB Z := by
    intro o ho s hs
    have e1 : cN o s ≤ cB Z := cN_le_cB (by omega) (by omega)
    have e2 := hancc (o + s) (by omega)
    simp only [swOR, cost_bind, addN_cost, addN_val]
    omega
  have cRL := routeR_cost_le (Z := Z) (c := c + 3 * cB Z) (nbrR := nbrR) (bankR := bLR)
    (srcR := tAR) (enR := enOR (2 ^ rt.k + rt.k * 2 ^ rt.k) ancR) (midR := ancR)
    (swR := swOR (2 ^ rt.k) ancR) (by omega) (by omega) hq hhk (by omega)
    (fun r l hr hl => by have := hnc r l hr hl; omega) hnv
    (fun r b hr hb => by have := hbLc r b hr hb; omega)
    (fun j b hj hb => by have := htAc j b hj hb; omega)
    (hen _ (by omega)) (fun p hp => by have := hancc p (by omega); omega)
    (hsw _ (by omega))
  have cRR := routeR_cost_le (Z := Z) (c := c + 3 * cB Z) (nbrR := nbrR) (bankR := bRR)
    (srcR := tBR) (enR := enOR (2 ^ rt.k + rt.k * 2 ^ rt.k + 3 * R + rt.k * 2 ^ rt.k) ancR)
    (midR := ancR) (swR := swOR (2 ^ rt.k + rt.k * 2 ^ rt.k + 3 * R) ancR)
    (by omega) (by omega) hq hhk (by omega)
    (fun r l hr hl => by have := hnc r l hr hl; omega) hnv
    (fun r b hr hb => by have := hbRc r b hr hb; omega)
    (fun j b hj hb => by have := htBc j b hj hb; omega)
    (hen _ (by omega)) (fun p hp => by have := hancc p (by omega); omega)
    (hsw _ (by omega))
  simp only [preR, cost_bind, pow2C_val, mulC_cost, mulC_val, addN_cost, addN_val, appendC_cost,
    appendC_val, List.length_append, length_routeR]
  unfold preB
  have e1 : rt.k * 2 ^ rt.k + rt.k * 2 ^ rt.k = 2 * (rt.k * 2 ^ rt.k) := by ring
  nlinarith

/-- The cost of an entry of the dense bank matrix `F̂₀`: `M h` placements tested, each with one
tile entry. -/
theorem Fhat0R_cost_le (τ : Fin h ≃ TileIdx w q) (m : Fin M → Fin h → Fin R × Fin R)
    (mR : ℕ → ℕ → Cnt (ℕ × ℕ)) (τR : ℕ → Cnt (ℕ × ℕ × ℕ)) (wR : ℕ → Cnt ℕ)
    (FR : ℕ → ℕ → ℕ → ℕ → Cnt Bool)
    (hm : ∀ (a : Fin M) (t : Fin h), (mR a t).val = (((m a t).1 : ℕ), ((m a t).2 : ℕ)))
    (hτ : ∀ t : Fin h, (τR t).val = (((τ t).1 : ℕ), ((τ t).2.1 : ℕ), ((τ t).2.2 : ℕ)))
    (hw : ∀ e : Fin H, (wR e).val = w e) {cF : ℕ}
    (hwZ : ∀ e : Fin H, w e + q < 2 ^ Z) (hM : M < 2 ^ Z) (hh : h < 2 ^ Z) (hR : R < 2 ^ Z)
    (hτc : ∀ t : Fin h, (τR t).cost ≤ c) (hwc : ∀ e : Fin H, (wR e).cost ≤ c)
    (hmc : ∀ a t, a < M → t < h → (mR a t).cost ≤ c) (hFc : ∀ a e x y, (FR a e x y).cost ≤ cF)
    {r i r' j : ℕ} (hr : r < 2 ^ Z) (hr' : r' < 2 ^ Z) (hi : i < q) (hj : j < q) :
    (Fhat0R M h q mR τR wR FR r i r' j).cost ≤
      M * cB Z + h * cB Z + M * (h * (3 * c + 8 * cB Z + cF + 1) + 1) := by
  simp only [Fhat0R, cost_bind, rangeC_val']
  have c1 := rangeC_cost_le' hM
  have c2 := rangeC_cost_le' hh
  refine le_trans (Nat.add_le_add c1 (Nat.add_le_add c2 (parityC_cost_le _ (List.range M)
    (B := h * (3 * c + 8 * cB Z + cF + 1)) fun a ha => ?_))) (le_of_eq (by simp; ring))
  rw [List.mem_range] at ha
  refine le_trans (parityC_cost_le _ (List.range h) (B := 3 * c + 8 * cB Z + cF) fun t ht => ?_)
    (by simp)
  rw [List.mem_range] at ht
  have hv := hm ⟨a, ha⟩ ⟨t, ht⟩
  have hτv := hτ ⟨t, ht⟩
  simp only at hv hτv
  have e0 := hmc a t ha ht
  have hv1 : (mR a t).val.1 < 2 ^ Z := by
    rw [hv]; exact lt_trans (m ⟨a, ha⟩ ⟨t, ht⟩).1.isLt hR
  have hv2 : (mR a t).val.2 < 2 ^ Z := by
    rw [hv]; exact lt_trans (m ⟨a, ha⟩ ⟨t, ht⟩).2.isLt hR
  have e1 : cN (mR a t).val.1 r ≤ cB Z := cN_le_cB hv1 hr
  have e2 : cN (mR a t).val.2 r' ≤ cB Z := cN_le_cB hv2 hr'
  simp only [cost_bind, eqN_cost]
  split_ifs
  · obtain ⟨hb1, hI1⟩ := blk_lt (τ ⟨t, ht⟩).2.1.isLt hi
    obtain ⟨hb2, hI2⟩ := blk_lt (τ ⟨t, ht⟩).2.2.isLt hj
    have hZe := hwZ (τ ⟨t, ht⟩).1
    have p1 : (τR t).val.1 = (τ ⟨t, ht⟩).1 := by rw [hτv]
    have p2 : (τR t).val.2.1 = (τ ⟨t, ht⟩).2.1 := by rw [hτv]
    have p3 : (τR t).val.2.2 = (τ ⟨t, ht⟩).2.2 := by rw [hτv]
    have p4 : (wR (τR t).val.1).val = w (τ ⟨t, ht⟩).1 := by rw [p1, hw]
    have e3 := tileOfR_cost_le (q := q) (τR := τR) (wR := wR) (FR := FR) (Z := Z) (cτ := c)
      (cw := c) (cF := cF) (a := a) (t := t) (i := i) (j := j) (hτc ⟨t, ht⟩)
      (by rw [p1]; exact hwc _) (by rw [p2]; omega) (by rw [p3]; omega)
      (by omega) (by rw [p2]; omega) (by rw [p3]; omega)
      (by rw [p4]; omega) (fun e x y => hFc a e x y)
    omega
  · simp only [cost_pure]; omega

/-- The cost of an entry of the dense bank matrix `F̂`. -/
theorem FhatR_cost_le (τ : Fin h ≃ TileIdx w q) (m : Fin M → Fin h → Fin R × Fin R)
    (mR : ℕ → ℕ → Cnt (ℕ × ℕ)) (τR : ℕ → Cnt (ℕ × ℕ × ℕ)) (wR : ℕ → Cnt ℕ)
    (FR : ℕ → ℕ → ℕ → ℕ → Cnt Bool)
    (hm : ∀ (a : Fin M) (t : Fin h), (mR a t).val = (((m a t).1 : ℕ), ((m a t).2 : ℕ)))
    (hτ : ∀ t : Fin h, (τR t).val = (((τ t).1 : ℕ), ((τ t).2.1 : ℕ), ((τ t).2.2 : ℕ)))
    (hw : ∀ e : Fin H, (wR e).val = w e) {cF : ℕ}
    (hwZ : ∀ e : Fin H, w e + q < 2 ^ Z) (hM : M < 2 ^ Z) (hh : h < 2 ^ Z) (hR : R < 2 ^ Z)
    (hRq : R * q < 2 ^ Z)
    (hτc : ∀ t : Fin h, (τR t).cost ≤ c) (hwc : ∀ e : Fin H, (wR e).cost ≤ c)
    (hmc : ∀ a t, a < M → t < h → (mR a t).cost ≤ c) (hFc : ∀ a e x y, (FR a e x y).cost ≤ cF)
    {p p' : ℕ} (hp : p < R * q) (hp' : p' < R * q) :
    (FhatR M h q mR τR wR FR p p').cost ≤
      4 * cB Z + (M * cB Z + h * cB Z + M * (h * (3 * c + 8 * cB Z + cF + 1) + 1)) := by
  have hq0 : 0 < q := by
    rcases Nat.eq_zero_or_pos q with hq | hq
    · subst hq; simp at hp
    · exact hq
  have hq : q < 2 ^ Z := lt_of_le_of_lt (Nat.le_mul_of_pos_left q (by
    rcases Nat.eq_zero_or_pos R with h0 | h0
    · subst h0; simp at hp
    · exact h0)) hRq
  have d1 : p / q < R := (Nat.div_lt_iff_lt_mul hq0).2 hp
  have d2 : p' / q < R := (Nat.div_lt_iff_lt_mul hq0).2 hp'
  have m1 : p % q < q := Nat.mod_lt _ hq0
  have m2 : p' % q < q := Nat.mod_lt _ hq0
  have c1 : cN p q ≤ cB Z := cN_le_cB (by omega) hq
  have c2 : cN p' q ≤ cB Z := cN_le_cB (by omega) hq
  have c3 := Fhat0R_cost_le τ m mR τR wR FR hm hτ hw hwZ hM hh hR hτc hwc hmc hFc
    (r := p / q) (r' := p' / q) (by omega) (by omega) m1 m2
  simp only [FhatR, cost_bind, divC_cost, divC_val, modC_cost, modC_val]
  omega

lemma bankLR_cost_le {bLR : ℕ → ℕ → Cnt ℕ} {p : ℕ} (hp : p < R * q) (hRq : R * q < 2 ^ Z)
    (hc : ∀ r i, r < R → i < q → (bLR r i).cost ≤ c) :
    (bankLR q bLR p).cost ≤ 2 * cB Z + c := by
  have hq0 : 0 < q := by
    rcases Nat.eq_zero_or_pos q with hq | hq
    · subst hq; simp at hp
    · exact hq
  have hq : q < 2 ^ Z := lt_of_le_of_lt (Nat.le_mul_of_pos_left q (by
    rcases Nat.eq_zero_or_pos R with h0 | h0
    · subst h0; simp at hp
    · exact h0)) hRq
  have c1 : cN p q ≤ cB Z := cN_le_cB (by omega) hq
  have c2 := hc (p / q) (p % q) ((Nat.div_lt_iff_lt_mul hq0).2 hp) (Nat.mod_lt _ hq0)
  simp only [bankLR, cost_bind, divC_cost, divC_val, modC_cost, modC_val]
  omega

lemma bankRR_cost_le {bRR : ℕ → ℕ → Cnt ℕ} {p : ℕ} (hp : p < R * q) (hRq : R * q < 2 ^ Z)
    (hc : ∀ r i, r < R → i < q → (bRR r i).cost ≤ c) :
    (bankRR q bRR p).cost ≤ 2 * cB Z + c := by
  have hq0 : 0 < q := by
    rcases Nat.eq_zero_or_pos q with hq | hq
    · subst hq; simp at hp
    · exact hq
  have hq : q < 2 ^ Z := lt_of_le_of_lt (Nat.le_mul_of_pos_left q (by
    rcases Nat.eq_zero_or_pos R with h0 | h0
    · subst h0; simp at hp
    · exact h0)) hRq
  have c1 : cN p q ≤ cB Z := cN_le_cB (by omega) hq
  have c2 := hc (p / q) (p % q) ((Nat.div_lt_iff_lt_mul hq0).2 hp) (Nat.mod_lt _ hq0)
  simp only [bankRR, cost_bind, divC_cost, divC_val, modC_cost, modC_val]
  omega

lemma lstLR_cost_le {mR : ℕ → ℕ → Cnt (ℕ × ℕ)} {a t : ℕ} : (lstLR mR a t).cost = (mR a t).cost := by
  simp [lstLR]

lemma lstRR_cost_le {mR : ℕ → ℕ → Cnt (ℕ × ℕ)} {a t : ℕ} : (lstRR mR a t).cost = (mR a t).cost := by
  simp [lstRR]

/-- The cost of the counted tests of a bank: `2M` runs of the routing checker. -/
theorem testsR_cost_le (m : Fin M → Fin h → Fin R × Fin R) (rt : Router R h)
    (mR : ℕ → ℕ → Cnt (ℕ × ℕ)) (nbrR : ℕ → ℕ → Cnt ℕ)
    (hm : ∀ (a : Fin M) (t : Fin h), (mR a t).val = (((m a t).1 : ℕ), ((m a t).2 : ℕ)))
    (hnbr : ∀ (r : Fin R) (l : Fin 3), (nbrR r l).val = Rk.rk (rt.nbr r l))
    (hh : h + 1 < 2 ^ Z) (hk : rt.k ≤ Z) (hM : M < 2 ^ Z)
    (hmc : ∀ a t, a < M → t < h → (mR a t).cost ≤ c)
    (hnc : ∀ r l, r < R → l < 3 → (nbrR r l).cost ≤ c) :
    (testsR M h nbrR mR).cost ≤
      M * cB Z + M * (2 * (120 * (h + 1) ^ 4 * (h + 1 + cB Z + (c + c))) + 1) := by
  simp only [testsR, cost_bind, cost_pure, add_zero, rangeC_val']
  refine Nat.add_le_add (rangeC_cost_le' hM) (le_trans (findC_cost_le _ (List.range M)
    (B := 2 * (120 * (h + 1) ^ 4 * (h + 1 + cB Z + (c + c)))) fun a ha => ?_) (by simp))
  rw [List.mem_range] at ha
  have e1 := asgR_cost_le rt nbrR (lstLR mR a) hnbr (lstL m ⟨a, ha⟩)
    (fun t => lstLR_val m mR hm ⟨a, ha⟩ t) hh hk
    (fun j hj => by rw [lstLR_cost_le]; exact hmc a j ha hj) hnc
  have e2 := asgR_cost_le rt nbrR (lstRR mR a) hnbr (lstR m ⟨a, ha⟩)
    (fun t => lstRR_val m mR hm ⟨a, ha⟩ t) hh hk
    (fun j hj => by rw [lstRR_cost_le]; exact hmc a j ha hj) hnc
  simp only [cost_bind, cost_pure, add_zero]
  omega

end Cost


end Bank

end Gen

end Graded
