import GradedSynthesis.Gen.BasicCode
import GradedSynthesis.Supply.Joint

/-!
# Counted generation of the supply of three phase states (Section 6.3, Eqs. (169), (170))

The registers of the supply are placed by an injective map `W.e : Reg L q H w → ι`
(`Supply.Wires`); a numbering `f` of the wires is computed on the ranks (`Rk`) of the registers
by one counted family `eR` (`(eR (rk v)).val = f (W.e v)`), so that `f ∘ W.e` is the counted
numbering of the placement. In `Reg L q H w = Fin L ⊕ (Fin q × Fin q) ⊕ Fin q ⊕ Fin q ⊕
(Fin q × Fin q) ⊕ (Fin q × Fin q) ⊕ (Fin H × Fin 3 × Fin (w + w)) ⊕ (Fin H × Enc q × Fin (w + w))`
the registers have the offsets `0`, `L`, `L + q²`, `L + q² + q`, `L + q² + 2q`, `L + 2q² + 2q`,
`L + 3q² + 2q` and `L + 3q² + 2q + 6wH` (`regCard` is the number of all register wires).

* Wire maps: `pIRk`, `rFRk`, `cFRk`, `t1Rk`, `t2Rk`, `yWRk`, `sWRk` compute the ranks in `Reg` of
  the wires `Wires.pI`, `rF`, `cF`, `t1`, `t2`, `yW`, `sW` from the ranks of their arguments (the
  label `Wires.lab i` has rank `i`, and `Wires.e` is the numbering itself); `labR`, `pIR`, …, `sWR`
  are the wire numbers (`*_val`).
* Gate lists: `rcIdxR`, `tIdxR`, `cbIdxR` (the index lists `rcIdx`, `tIdx`, `cbIdx`, as ranks, or
  triples of ranks for `cbIdx`), `rcBlkR`, `tBlkR`, `flagGR`, `flagsR` (the flag wires of a stored
  matrix), `copyBlkR`, `copyGR`, **`fwdR`** (the forward part `Wires.fwd`) and `hYR` (the
  Hadamards `Wires.hY`). Each value lemma states that the generated list is the abstract list
  relabelled by `f`; the cost lemmas bound the charges for `regCard < 2^Z` (and `H + 2w < 2^Z`),
  e.g. `fwdR_cost_le`: at most `(H + 1)(q + 1)²(2w + 1)(150 cB Z + 15 c_e + 60)`.
* `Wires.circ ph = ofList fwd ; ph ; ofList fwd.reverse` sequences the forward part, the
  implementation `ph` of the joint phase (a consumption of a phase state) and the reversed forward
  part; its gate-list parts are `fwdR` and `fwdRevR`.
-/

namespace Graded

namespace Gen

open Exec

namespace Supply

open Graded.Supply (Reg)

/-- **The number of register wires of the supply**, `|Reg L q H w|`. -/
def regCard (L q H w : ℕ) : ℕ :=
  L + (q * q + (q + (q + (q * q + (q * q + (H * (3 * (w + w)) +
    H * ((q * q + (q + q)) * (w + w))))))))

lemma card_reg (L q H w : ℕ) : Rk.card (Reg L q H w) = regCard L q H w := rfl

lemma cN_le_of_le {a b R Z : ℕ} (ha : a ≤ R) (hb : b ≤ R) (hR : R < 2 ^ Z) : cN a b ≤ cB Z :=
  cN_le_cB (by omega) (by omega)

/-! ### Ranks of the registers -/

section Ranks

/-- **The counted rank of the entry indicator** `pI p` from the rank of `p`: `L + p`. -/
def pIRk (L p : ℕ) : Cnt ℕ := addN L p

/-- **The counted rank of the row flag** `rF a`: `L + (q² + a)`. -/
def rFRk (L q a : ℕ) : Cnt ℕ := do
  let qq ← mulC q q
  let s ← addN qq a
  addN L s

/-- **The counted rank of the column flag** `cF b`: `L + (q² + (q + b))`. -/
def cFRk (L q b : ℕ) : Cnt ℕ := do
  let qq ← mulC q q
  let s ← addN q b
  let s' ← addN qq s
  addN L s'

/-- **The counted rank of the entry flag** `t1 p` from the rank of `p`. -/
def t1Rk (L q p : ℕ) : Cnt ℕ := do
  let qq ← mulC q q
  let s ← addN q p
  let s' ← addN q s
  let s'' ← addN qq s'
  addN L s''

/-- **The counted rank of the entry flag** `t2 p` from the rank of `p`. -/
def t2Rk (L q p : ℕ) : Cnt ℕ := do
  let qq ← mulC q q
  let s ← addN qq p
  let s₁ ← addN q s
  let s₂ ← addN q s₁
  let s₃ ← addN qq s₂
  addN L s₃

/-- **The counted rank of `(c, d, β)` in `Fin H × Fin 3 × Fin (w + w)`**: `β + 2w d + 6w c`. -/
def yIdxRk (w c d β : ℕ) : Cnt ℕ := do
  let ww ← addN w w
  let wd ← mulC ww d
  let x₀ ← addN β wd
  let w3 ← mulC 3 ww
  let wc ← mulC w3 c
  addN x₀ wc

/-- **The counted rank of `(c, k, β)` in `Fin H × Enc q × Fin (w + w)`**, `k` the rank of the
stored matrix: `β + 2w k + (q² + 2q) 2w c`. -/
def sIdxRk (q w c k β : ℕ) : Cnt ℕ := do
  let ww ← addN w w
  let wk ← mulC ww k
  let x₀ ← addN β wk
  let qq ← mulC q q
  let q2 ← addN q q
  let nE ← addN qq q2
  let ew ← mulC nE ww
  let ewc ← mulC ew c
  addN x₀ ewc

/-- The offset `L + 3q² + 2q` of the destination pairs, added to `x`. -/
def yOffR (L q x : ℕ) : Cnt ℕ := do
  let qq ← mulC q q
  let s₁ ← addN qq x
  let s₂ ← addN qq s₁
  let s₃ ← addN q s₂
  let s₄ ← addN q s₃
  let s₅ ← addN qq s₄
  addN L s₅

/-- **The counted rank of bit `β` of the destination pair `d` of triple `c`** (`yW c d β`). -/
def yWRk (L q w c d β : ℕ) : Cnt ℕ := do
  let x ← yIdxRk w c d β
  yOffR L q x

/-- **The counted rank of bit `β` of the stored register `(c, k)`** (`sW c k β`), `k` the rank of
the stored matrix in `Enc q`. -/
def sWRk (L q H w c k β : ℕ) : Cnt ℕ := do
  let x ← sIdxRk q w c k β
  let ww ← addN w w
  let w3 ← mulC 3 ww
  let hy ← mulC H w3
  let y ← addN hy x
  yOffR L q y

variable {L q H w : ℕ}

lemma pIRk_val (p : Fin q × Fin q) :
    (pIRk L (Rk.rk p)).val = (Rk.rk (Sum.inr (Sum.inl p) : Reg L q H w) : ℕ) := rfl

lemma rFRk_val (a : Fin q) :
    (rFRk L q a).val = (Rk.rk (Sum.inr (Sum.inr (Sum.inl a)) : Reg L q H w) : ℕ) := rfl

lemma cFRk_val (b : Fin q) :
    (cFRk L q b).val = (Rk.rk (Sum.inr (Sum.inr (Sum.inr (Sum.inl b))) : Reg L q H w) : ℕ) :=
  rfl

lemma t1Rk_val (p : Fin q × Fin q) :
    (t1Rk L q (Rk.rk p)).val =
      (Rk.rk (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl p)))) : Reg L q H w) : ℕ) := rfl

lemma t2Rk_val (p : Fin q × Fin q) :
    (t2Rk L q (Rk.rk p)).val =
      (Rk.rk (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl p))))) : Reg L q H w) : ℕ) :=
  rfl

lemma yWRk_val (c : Fin H) (d : Fin 3) (β : Fin (w + w)) :
    (yWRk L q w c d β).val = (Rk.rk (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr
      (Sum.inl (c, d, β))))))) : Reg L q H w) : ℕ) := by
  simp only [yWRk, yIdxRk, yOffR, val_bind, mulC_val, addN_val, Rk.rk_inr, Rk.rk_inl,
    Rk.rk_pair, Rk.card_fin, Rk.rk_fin, Rk.card_prod, Rk.card_sum]

lemma sWRk_val (c : Fin H) (k : Parity.Enc q) (β : Fin (w + w)) :
    (sWRk L q H w c (Rk.rk k) β).val = (Rk.rk (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr
      (Sum.inr (Sum.inr (c, k, β))))))) : Reg L q H w) : ℕ) := by
  simp only [sWRk, sIdxRk, yOffR, val_bind, mulC_val, addN_val, Rk.rk_inr, Rk.rk_pair,
    Rk.card_fin, Rk.rk_fin, Rk.card_prod, Rk.card_sum]

end Ranks

/-! ### The wires -/

section WireNums

variable {ι : Type*} {L q H w : ℕ}

/-- **The counted label wire** `lab i`: the numbering at rank `i`. -/
def labR (eR : ℕ → Cnt ℕ) (i : ℕ) : Cnt ℕ := eR i
/-- **The counted entry indicator** `pI p`, from the rank of `p`. -/
def pIR (L : ℕ) (eR : ℕ → Cnt ℕ) (p : ℕ) : Cnt ℕ := pIRk L p >>= eR
/-- **The counted row flag** `rF a`. -/
def rFR (L q : ℕ) (eR : ℕ → Cnt ℕ) (a : ℕ) : Cnt ℕ := rFRk L q a >>= eR
/-- **The counted column flag** `cF b`. -/
def cFR (L q : ℕ) (eR : ℕ → Cnt ℕ) (b : ℕ) : Cnt ℕ := cFRk L q b >>= eR
/-- **The counted entry flag** `t1 p`, from the rank of `p`. -/
def t1R (L q : ℕ) (eR : ℕ → Cnt ℕ) (p : ℕ) : Cnt ℕ := t1Rk L q p >>= eR
/-- **The counted entry flag** `t2 p`, from the rank of `p`. -/
def t2R (L q : ℕ) (eR : ℕ → Cnt ℕ) (p : ℕ) : Cnt ℕ := t2Rk L q p >>= eR
/-- **The counted destination bit** `yW c d β`. -/
def yWR (L q w : ℕ) (eR : ℕ → Cnt ℕ) (c d β : ℕ) : Cnt ℕ := yWRk L q w c d β >>= eR
/-- **The counted stored bit** `sW c k β`, `k` the rank of the stored matrix. -/
def sWR (L q H w : ℕ) (eR : ℕ → Cnt ℕ) (c k β : ℕ) : Cnt ℕ := sWRk L q H w c k β >>= eR

variable (W : Graded.Supply.Wires ι L q H w) (f : ι → ℕ) (eR : ℕ → Cnt ℕ)
  (he : ∀ v : Reg L q H w, (eR (Rk.rk v)).val = f (W.e v))
include he

lemma labR_val (i : Fin L) : (labR eR i).val = f (W.lab i) := he (Sum.inl i)

lemma pIR_val (p : Fin q × Fin q) : (pIR L eR (Rk.rk p)).val = f (W.pI p) := by
  rw [pIR, val_bind, pIRk_val (H := H) (w := w), he]; rfl

lemma rFR_val (a : Fin q) : (rFR L q eR a).val = f (W.rF a) := by
  rw [rFR, val_bind, rFRk_val (H := H) (w := w), he]; rfl

lemma cFR_val (b : Fin q) : (cFR L q eR b).val = f (W.cF b) := by
  rw [cFR, val_bind, cFRk_val (H := H) (w := w), he]; rfl

lemma t1R_val (p : Fin q × Fin q) : (t1R L q eR (Rk.rk p)).val = f (W.t1 p) := by
  rw [t1R, val_bind, t1Rk_val (H := H) (w := w), he]; rfl

lemma t2R_val (p : Fin q × Fin q) : (t2R L q eR (Rk.rk p)).val = f (W.t2 p) := by
  rw [t2R, val_bind, t2Rk_val (H := H) (w := w), he]; rfl

lemma yWR_val (c : Fin H) (d : Fin 3) (β : Fin (w + w)) :
    (yWR L q w eR c d β).val = f (W.yW c d β) := by
  rw [yWR, val_bind, yWRk_val (L := L) (q := q), he]; rfl

lemma sWR_val (c : Fin H) (k : Parity.Enc q) (β : Fin (w + w)) :
    (sWR L q H w eR c (Rk.rk k) β).val = f (W.sW c k β) := by
  rw [sWR, val_bind, sWRk_val (L := L), he]; rfl

end WireNums

/-! ### Costs of the wire numbers -/

section WireCosts

variable {L q H w Z ce : ℕ} (eR : ℕ → Cnt ℕ)

lemma pIR_cost_le (hZ : regCard L q H w < 2 ^ Z)
    (he : ∀ r, r < regCard L q H w → (eR r).cost ≤ ce) {p : ℕ} (hp : p < q * q) :
    (pIR L eR p).cost ≤ cB Z + ce := by
  simp only [pIR, pIRk, cost_bind, addN_cost, addN_val]
  unfold regCard at hZ he
  have h1 : cN L p ≤ cB Z := cN_le_cB (by omega) (by omega)
  have h2 := he (L + p) (by omega)
  omega

lemma rFR_cost_le (hZ : regCard L q H w < 2 ^ Z)
    (he : ∀ r, r < regCard L q H w → (eR r).cost ≤ ce) {a : ℕ} (ha : a < q) :
    (rFR L q eR a).cost ≤ 3 * cB Z + ce := by
  simp only [rFR, rFRk, cost_bind, val_bind, mulC_cost, mulC_val, addN_cost, addN_val]
  unfold regCard at hZ he
  have h1 : cN q q ≤ cB Z := cN_le_cB (by omega) (by omega)
  have h2 : cN (q * q) a ≤ cB Z := cN_le_cB (by omega) (by omega)
  have h3 : cN L (q * q + a) ≤ cB Z := cN_le_cB (by omega) (by omega)
  have h4 := he (L + (q * q + a)) (by omega)
  omega

lemma cFR_cost_le (hZ : regCard L q H w < 2 ^ Z)
    (he : ∀ r, r < regCard L q H w → (eR r).cost ≤ ce) {b : ℕ} (hb : b < q) :
    (cFR L q eR b).cost ≤ 4 * cB Z + ce := by
  simp only [cFR, cFRk, cost_bind, val_bind, mulC_cost, mulC_val, addN_cost, addN_val]
  unfold regCard at hZ he
  have h1 : cN q q ≤ cB Z := cN_le_cB (by omega) (by omega)
  have h2 : cN q b ≤ cB Z := cN_le_cB (by omega) (by omega)
  have h3 : cN (q * q) (q + b) ≤ cB Z := cN_le_cB (by omega) (by omega)
  have h4 : cN L (q * q + (q + b)) ≤ cB Z := cN_le_cB (by omega) (by omega)
  have h5 := he (L + (q * q + (q + b))) (by omega)
  omega

lemma t1R_cost_le (hZ : regCard L q H w < 2 ^ Z)
    (he : ∀ r, r < regCard L q H w → (eR r).cost ≤ ce) {p : ℕ} (hp : p < q * q) :
    (t1R L q eR p).cost ≤ 5 * cB Z + ce := by
  simp only [t1R, t1Rk, cost_bind, val_bind, mulC_cost, mulC_val, addN_cost, addN_val]
  unfold regCard at hZ he
  have h1 : cN q q ≤ cB Z := cN_le_cB (by omega) (by omega)
  have h2 : cN q p ≤ cB Z := cN_le_cB (by omega) (by omega)
  have h3 : cN q (q + p) ≤ cB Z := cN_le_cB (by omega) (by omega)
  have h4 : cN (q * q) (q + (q + p)) ≤ cB Z := cN_le_cB (by omega) (by omega)
  have h5 : cN L (q * q + (q + (q + p))) ≤ cB Z := cN_le_cB (by omega) (by omega)
  have h6 := he (L + (q * q + (q + (q + p)))) (by omega)
  omega

lemma t2R_cost_le (hZ : regCard L q H w < 2 ^ Z)
    (he : ∀ r, r < regCard L q H w → (eR r).cost ≤ ce) {p : ℕ} (hp : p < q * q) :
    (t2R L q eR p).cost ≤ 6 * cB Z + ce := by
  simp only [t2R, t2Rk, cost_bind, val_bind, mulC_cost, mulC_val, addN_cost, addN_val]
  unfold regCard at hZ he
  have h1 : cN q q ≤ cB Z := cN_le_cB (by omega) (by omega)
  have h2 : cN (q * q) p ≤ cB Z := cN_le_cB (by omega) (by omega)
  have h3 : cN q (q * q + p) ≤ cB Z := cN_le_cB (by omega) (by omega)
  have h4 : cN q (q + (q * q + p)) ≤ cB Z := cN_le_cB (by omega) (by omega)
  have h5 : cN (q * q) (q + (q + (q * q + p))) ≤ cB Z := cN_le_cB (by omega) (by omega)
  have h6 : cN L (q * q + (q + (q + (q * q + p)))) ≤ cB Z := cN_le_cB (by omega) (by omega)
  have h7 := he (L + (q * q + (q + (q + (q * q + p))))) (by omega)
  omega

/-- The offset additions cost at most `7 cB Z` when the total stays below `2^Z`. -/
lemma yOffR_cost_le {x : ℕ} (hR : L + (q * q + (q + (q + (q * q + (q * q + x))))) < 2 ^ Z) :
    (yOffR L q x).cost ≤ 7 * cB Z := by
  simp only [yOffR, cost_bind, mulC_cost, mulC_val, addN_cost, addN_val]
  have e1 : cN q q ≤ cB Z := cN_le_cB (by omega) (by omega)
  have e2 : cN (q * q) x ≤ cB Z := cN_le_cB (by omega) (by omega)
  have e3 : cN (q * q) (q * q + x) ≤ cB Z := cN_le_cB (by omega) (by omega)
  have e4 : cN q (q * q + (q * q + x)) ≤ cB Z := cN_le_cB (by omega) (by omega)
  have e5 : cN q (q + (q * q + (q * q + x))) ≤ cB Z := cN_le_cB (by omega) (by omega)
  have e6 : cN (q * q) (q + (q + (q * q + (q * q + x)))) ≤ cB Z := cN_le_cB (by omega) (by omega)
  have e7 : cN L (q * q + (q + (q + (q * q + (q * q + x))))) ≤ cB Z :=
    cN_le_cB (by omega) (by omega)
  omega

lemma yOffR_val (x : ℕ) :
    (yOffR L q x).val = L + (q * q + (q + (q + (q * q + (q * q + x))))) := rfl

lemma yIdxRk_val' (w c d β : ℕ) :
    (yIdxRk w c d β).val = β + (w + w) * d + 3 * (w + w) * c := rfl

lemma sIdxRk_val' (q w c k β : ℕ) :
    (sIdxRk q w c k β).val = β + (w + w) * k + (q * q + (q + q)) * (w + w) * c := rfl

/-- The rank of a destination bit costs at most `6 cB Z` and stays below `6wH`. -/
lemma yIdxRk_cost_le {c d β : ℕ} (hc : c < H) (hd : d < 3) (hβ : β < w + w)
    (hR : H * (3 * (w + w)) < 2 ^ Z) :
    (yIdxRk w c d β).cost ≤ 6 * cB Z ∧ (yIdxRk w c d β).val < H * (3 * (w + w)) := by
  have hH : 3 * (w + w) ≤ H * (3 * (w + w)) := Nat.le_mul_of_pos_left _ (by omega)
  have hwd : (w + w) * d ≤ (w + w) * 2 := Nat.mul_le_mul_left _ (by omega)
  have hwc : 3 * (w + w) * (c + 1) ≤ 3 * (w + w) * H := Nat.mul_le_mul_left _ (by omega)
  have hc' : c ≤ H * (3 * (w + w)) := by
    have : H ≤ H * (3 * (w + w)) := Nat.le_mul_of_pos_right _ (by omega)
    omega
  rw [Nat.mul_add, Nat.mul_one, Nat.mul_comm (3 * (w + w)) H] at hwc
  rw [yIdxRk_val']
  refine ⟨?_, by omega⟩
  simp only [yIdxRk, cost_bind, mulC_cost, mulC_val, addN_cost, addN_val]
  have e1 : cN w w ≤ cB Z := cN_le_cB (by omega) (by omega)
  have e2 : cN (w + w) d ≤ cB Z := cN_le_cB (by omega) (by omega)
  have e3 : cN β ((w + w) * d) ≤ cB Z := cN_le_cB (by omega) (by omega)
  have e4 : cN 3 (w + w) ≤ cB Z := cN_le_cB (by omega) (by omega)
  have e5 : cN (3 * (w + w)) c ≤ cB Z := cN_le_cB (by omega) (by omega)
  have e6 : cN (β + (w + w) * d) (3 * (w + w) * c) ≤ cB Z := cN_le_cB (by omega) (by omega)
  omega

/-- The rank of a stored bit costs at most `9 cB Z` and stays below `(q² + 2q) 2w H`. -/
lemma sIdxRk_cost_le {c k β : ℕ} (hc : c < H) (hk : k < q * q + (q + q)) (hβ : β < w + w)
    (hR : H * ((q * q + (q + q)) * (w + w)) < 2 ^ Z) :
    (sIdxRk q w c k β).cost ≤ 9 * cB Z ∧
      (sIdxRk q w c k β).val < H * ((q * q + (q + q)) * (w + w)) := by
  have hE1 : (q * q + (q + q)) * (w + w) ≤ H * ((q * q + (q + q)) * (w + w)) :=
    Nat.le_mul_of_pos_left _ (by omega)
  have hE2 : q * q + (q + q) ≤ (q * q + (q + q)) * (w + w) := Nat.le_mul_of_pos_right _ (by omega)
  have hE3 : w + w ≤ (q * q + (q + q)) * (w + w) := Nat.le_mul_of_pos_left _ (by omega)
  have hwk : (w + w) * (k + 1) ≤ (w + w) * (q * q + (q + q)) := Nat.mul_le_mul_left _ (by omega)
  have hec : (q * q + (q + q)) * (w + w) * (c + 1) ≤ (q * q + (q + q)) * (w + w) * H :=
    Nat.mul_le_mul_left _ (by omega)
  have hc' : c ≤ H * ((q * q + (q + q)) * (w + w)) := by
    have : H ≤ H * ((q * q + (q + q)) * (w + w)) := Nat.le_mul_of_pos_right _ (by
      have : 1 ≤ (q * q + (q + q)) := by omega
      have : 1 ≤ w + w := by omega
      nlinarith)
    omega
  rw [Nat.mul_add, Nat.mul_one, Nat.mul_comm (w + w) (q * q + (q + q))] at hwk
  rw [Nat.mul_add, Nat.mul_one, Nat.mul_comm ((q * q + (q + q)) * (w + w)) H] at hec
  rw [sIdxRk_val']
  refine ⟨?_, by omega⟩
  simp only [sIdxRk, cost_bind, mulC_cost, mulC_val, addN_cost, addN_val]
  have e1 : cN w w ≤ cB Z := cN_le_cB (by omega) (by omega)
  have e2 : cN (w + w) k ≤ cB Z := cN_le_cB (by omega) (by omega)
  have e3 : cN β ((w + w) * k) ≤ cB Z := cN_le_cB (by omega) (by omega)
  have hq : q ≤ q * q + (q + q) := by omega
  have e4 : cN q q ≤ cB Z := cN_le_cB (by omega) (by omega)
  have e6 : cN (q * q) (q + q) ≤ cB Z := cN_le_cB (by omega) (by omega)
  have e7 : cN (q * q + (q + q)) (w + w) ≤ cB Z := cN_le_cB (by omega) (by omega)
  have e8 : cN ((q * q + (q + q)) * (w + w)) c ≤ cB Z := cN_le_cB (by omega) (by omega)
  have e9 : cN (β + (w + w) * k) ((q * q + (q + q)) * (w + w) * c) ≤ cB Z :=
    cN_le_cB (by omega) (by omega)
  omega

lemma yWR_cost_le (hZ : regCard L q H w < 2 ^ Z)
    (he : ∀ r, r < regCard L q H w → (eR r).cost ≤ ce) {c d β : ℕ} (hc : c < H) (hd : d < 3)
    (hβ : β < w + w) : (yWR L q w eR c d β).cost ≤ 13 * cB Z + ce := by
  unfold regCard at hZ he
  obtain ⟨h1, h2⟩ := yIdxRk_cost_le (Z := Z) hc hd hβ (by omega)
  have h3 := yOffR_cost_le (L := L) (q := q) (Z := Z) (x := (yIdxRk w c d β).val) (by omega)
  have h4 := he (yOffR L q (yIdxRk w c d β).val).val (by rw [yOffR_val]; omega)
  simp only [yWR, yWRk, cost_bind, val_bind]
  omega

lemma sWR_cost_le (hZ : regCard L q H w < 2 ^ Z)
    (he : ∀ r, r < regCard L q H w → (eR r).cost ≤ ce) {c k β : ℕ} (hc : c < H)
    (hk : k < q * q + (q + q)) (hβ : β < w + w) :
    (sWR L q H w eR c k β).cost ≤ 20 * cB Z + ce := by
  unfold regCard at hZ he
  obtain ⟨h1, h2⟩ := sIdxRk_cost_le (Z := Z) hc hk hβ (by omega)
  have hH : 3 * (w + w) ≤ H * (3 * (w + w)) := Nat.le_mul_of_pos_left _ (by omega)
  have hH' : H ≤ H * (3 * (w + w)) := Nat.le_mul_of_pos_right _ (by omega)
  have e1 : cN w w ≤ cB Z := cN_le_cB (by omega) (by omega)
  have e2 : cN 3 (w + w) ≤ cB Z := cN_le_cB (by omega) (by omega)
  have e3 : cN H (3 * (w + w)) ≤ cB Z := cN_le_cB (by omega) (by omega)
  have e4 : cN (H * (3 * (w + w))) (sIdxRk q w c k β).val ≤ cB Z :=
    cN_le_cB (by omega) (by omega)
  have h3 := yOffR_cost_le (L := L) (q := q) (Z := Z)
    (x := H * (3 * (w + w)) + (sIdxRk q w c k β).val) (by omega)
  have h4 := he (yOffR L q (H * (3 * (w + w)) + (sIdxRk q w c k β).val)).val
    (by rw [yOffR_val]; omega)
  simp only [sWR, sWRk, cost_bind, val_bind, mulC_cost, mulC_val, addN_cost, addN_val]
  omega

end WireCosts

/-! ### The flag computation -/

section Flags

variable {ι : Type*} {L q H w : ℕ}

/-- **The counted row and column indices** (`Wires.rcIdx q`), as ranks in `Fin q ⊕ Fin q`. -/
def rcIdxR (q : ℕ) : Cnt (List ℕ) := do
  let as ← Gen.rangeC q
  let bs ← mapC (fun b => addN q b) as
  appendC as bs

theorem rcIdxR_val (q : ℕ) :
    (rcIdxR q).val = (Graded.Supply.Wires.rcIdx q).map fun i => (Rk.rk i : ℕ) := by
  simp only [rcIdxR, val_bind, mapC_val, rangeC_val', addN_val, appendC_val,
    Graded.Supply.Wires.rcIdx, List.map_append, List.map_map]
  rw [← RkOrd.map_val_finRange, List.map_map]
  rfl

/-- **The counted row or column block** (`Wires.rcBlk i`), `r` the rank of `i : Fin q ⊕ Fin q`:
the CNOTs from the indicators of row `r` into the row flag, or of column `r − q` into the column
flag. -/
def rcBlkR (L q : ℕ) (eR : ℕ → Cnt ℕ) (r : ℕ) : Cnt (List (Gate ℕ)) := do
  let c ← ltC r q
  if c then do
    let t ← rFR L q eR r
    forC q fun b => do
      let qa ← mulC q r
      let p ← addN b qa
      let s ← pIR L eR p
      pure (Gate.cnot s t)
  else do
    let b ← subC r q
    let t ← cFR L q eR b
    forC q fun a => do
      let qa ← mulC q a
      let p ← addN b qa
      let s ← pIR L eR p
      pure (Gate.cnot s t)

/-- The entry indicator `pI (a, b)` from the ranks `a`, `b`. -/
lemma pIR_pair_val (W : Graded.Supply.Wires ι L q H w) (f : ι → ℕ) (eR : ℕ → Cnt ℕ)
    (he : ∀ v : Reg L q H w, (eR (Rk.rk v)).val = f (W.e v)) (a b : Fin q) :
    (pIR L eR ((b : ℕ) + q * a)).val = f (W.pI (a, b)) := by
  have h := pIR_val W f eR he (a, b)
  simp only [Rk.rk_pair, Rk.rk_fin, Rk.card_fin] at h
  exact h

theorem rcBlkR_val (W : Graded.Supply.Wires ι L q H w) (f : ι → ℕ) (eR : ℕ → Cnt ℕ)
    (he : ∀ v : Reg L q H w, (eR (Rk.rk v)).val = f (W.e v)) (i : Fin q ⊕ Fin q) :
    (rcBlkR L q eR (Rk.rk i)).val = (W.rcBlk i).map (Gate.map f) := by
  rcases i with a | b
  · have ha : (a : ℕ) < q := a.isLt
    have hr : ((Rk.rk (Sum.inl a : Fin q ⊕ Fin q) : Fin _) : ℕ) = a := rfl
    rw [hr]
    simp only [rcBlkR, val_bind, ltC_val, decide_eq_true ha, if_true, forC_val, mulC_val,
      addN_val, val_pure, rFR_val W f eR he a]
    rw [Graded.Supply.Wires.rcBlk, List.map_map]
    refine List.map_congr_left fun b _ => ?_
    simp only [Function.comp_apply, pIR_pair_val W f eR he a b, Gate.map]
  · have hb : ¬ (q + (b : ℕ) < q) := by omega
    have hr : ((Rk.rk (Sum.inr b : Fin q ⊕ Fin q) : Fin _) : ℕ) = q + b := rfl
    rw [hr]
    simp only [rcBlkR, val_bind, ltC_val, decide_eq_false hb, Bool.false_eq_true, if_false,
      subC_val, Nat.add_sub_cancel_left, forC_val, mulC_val, addN_val, val_pure,
      cFR_val W f eR he b]
    rw [Graded.Supply.Wires.rcBlk, List.map_map]
    refine List.map_congr_left fun a _ => ?_
    simp only [Function.comp_apply, pIR_pair_val W f eR he a b, Gate.map]

lemma length_rcBlkR (L q : ℕ) (eR : ℕ → Cnt ℕ) (r : ℕ) : (rcBlkR L q eR r).val.length = q := by
  simp only [rcBlkR, val_bind]
  split <;> simp only [val_bind, length_forC_val]

/-- **The counted entry indices, twice** (`Wires.tIdx q`), as ranks in
`(Fin q × Fin q) ⊕ (Fin q × Fin q)`. -/
def tIdxR (q : ℕ) : Cnt (List ℕ) := do
  let ps ← forFlatC q fun a => do
    let qa ← mulC q a
    forC q fun b => addN b qa
  let qq ← mulC q q
  let rs ← mapC (fun r => addN qq r) ps
  appendC ps rs

lemma pairsR_val (q : ℕ) :
    (forFlatC q fun a => do
      let qa ← mulC q a
      forC q fun b => addN b qa).val =
      (List.finRange q ×ˢ List.finRange q).map fun p => (Rk.rk p : ℕ) := by
  rw [forFlatC_val]
  show _ = ((List.finRange q).flatMap fun a => (List.finRange q).map (Prod.mk a)).map _
  rw [List.map_flatMap]
  refine List.flatMap_congr fun a _ => ?_
  simp only [val_bind, mulC_val, forC_val, addN_val, List.map_map]
  refine List.map_congr_left fun b _ => ?_
  simp only [Function.comp_apply, Rk.rk_pair, Rk.rk_fin, Rk.card_fin]

theorem tIdxR_val (q : ℕ) :
    (tIdxR q).val = (Graded.Supply.Wires.tIdx q).map fun i => (Rk.rk i : ℕ) := by
  simp only [tIdxR, val_bind, pairsR_val, mapC_val, mulC_val, addN_val, appendC_val,
    Graded.Supply.Wires.tIdx, List.map_append, List.map_map]
  rfl

/-- **The counted entry-flag block** (`Wires.tBlk i`), `r` the rank of `i`. -/
def tBlkR (L q : ℕ) (eR : ℕ → Cnt ℕ) (r : ℕ) : Cnt (List (Gate ℕ)) := do
  let qq ← mulC q q
  let c ← ltC r qq
  if c then do
    let a ← divC r q
    let x ← rFR L q eR a
    let t ← t1R L q eR r
    let s ← pIR L eR r
    pure [Gate.cnot x t, Gate.cnot s t]
  else do
    let r' ← subC r qq
    let b ← modC r' q
    let x ← cFR L q eR b
    let t ← t2R L q eR r'
    let s ← pIR L eR r'
    pure [Gate.cnot x t, Gate.cnot s t]

lemma rk_pair_val (p : Fin q × Fin q) : (Rk.rk p : ℕ) = (p.2 : ℕ) + q * p.1 := by
  obtain ⟨a, b⟩ := p
  simp only [Rk.rk_pair, Rk.rk_fin, Rk.card_fin]

lemma rk_pair_div (p : Fin q × Fin q) : (Rk.rk p : ℕ) / q = p.1 := by
  rw [rk_pair_val]
  have hq : 0 < q := Nat.pos_of_ne_zero (by rintro rfl; exact p.1.elim0)
  rw [Nat.add_mul_div_left _ _ hq, Nat.div_eq_of_lt p.2.isLt, Nat.zero_add]

lemma rk_pair_mod (p : Fin q × Fin q) : (Rk.rk p : ℕ) % q = p.2 := by
  rw [rk_pair_val, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt p.2.isLt]

lemma rk_pair_lt (p : Fin q × Fin q) : (Rk.rk p : ℕ) < q * q := (Rk.rk p).isLt

theorem tBlkR_val (W : Graded.Supply.Wires ι L q H w) (f : ι → ℕ) (eR : ℕ → Cnt ℕ)
    (he : ∀ v : Reg L q H w, (eR (Rk.rk v)).val = f (W.e v))
    (i : (Fin q × Fin q) ⊕ (Fin q × Fin q)) :
    (tBlkR L q eR (Rk.rk i)).val = (W.tBlk i).map (Gate.map f) := by
  rcases i with p | p
  · have hr : ((Rk.rk (Sum.inl p : (Fin q × Fin q) ⊕ (Fin q × Fin q)) : Fin _) : ℕ) =
        Rk.rk p := rfl
    rw [hr]
    have h1 : (rFR L q eR ((Rk.rk p : ℕ) / q)).val = f (W.rF p.1) := by
      rw [rk_pair_div]; exact rFR_val W f eR he p.1
    simp only [tBlkR, val_bind, mulC_val, ltC_val, decide_eq_true (rk_pair_lt p), if_true,
      divC_val, h1, t1R_val W f eR he p, pIR_val W f eR he p, val_pure,
      Graded.Supply.Wires.tBlk, List.map_cons, List.map_nil, Gate.map]
  · have hr : ((Rk.rk (Sum.inr p : (Fin q × Fin q) ⊕ (Fin q × Fin q)) : Fin _) : ℕ) =
        q * q + Rk.rk p := rfl
    rw [hr]
    have hlt : ¬ (q * q + (Rk.rk p : ℕ) < q * q) := by omega
    have h1 : (cFR L q eR ((Rk.rk p : ℕ) % q)).val = f (W.cF p.2) := by
      rw [rk_pair_mod]; exact cFR_val W f eR he p.2
    simp only [tBlkR, val_bind, mulC_val, ltC_val, decide_eq_false hlt, Bool.false_eq_true,
      if_false, subC_val, Nat.add_sub_cancel_left, modC_val, h1, t2R_val W f eR he p,
      pIR_val W f eR he p, val_pure, Graded.Supply.Wires.tBlk, List.map_cons, List.map_nil,
      Gate.map]

lemma length_tBlkR (L q : ℕ) (eR : ℕ → Cnt ℕ) (r : ℕ) : (tBlkR L q eR r).val.length = 2 := by
  simp only [tBlkR, val_bind]
  split <;> simp only [val_bind, val_pure, List.length_cons, List.length_nil]

/-- **The counted flag computation** (`Wires.flagG`): the row and column blocks, then the
entry-flag blocks. -/
def flagGR (L q : ℕ) (eR : ℕ → Cnt ℕ) : Cnt (List (Gate ℕ)) := do
  let rc ← rcIdxR q
  let l₁ ← flatMapC (rcBlkR L q eR) rc
  let ti ← tIdxR q
  let l₂ ← flatMapC (tBlkR L q eR) ti
  appendC l₁ l₂

/-- **The flag computation, relabelled by `f`.** -/
theorem flagGR_val (W : Graded.Supply.Wires ι L q H w) (f : ι → ℕ) (eR : ℕ → Cnt ℕ)
    (he : ∀ v : Reg L q H w, (eR (Rk.rk v)).val = f (W.e v)) :
    (flagGR L q eR).val = W.flagG.map (Gate.map f) := by
  simp only [flagGR, val_bind, flatMapC_val, appendC_val, rcIdxR_val, tIdxR_val,
    List.flatMap_map, Graded.Supply.Wires.flagG, List.map_append, List.map_flatMap]
  congr 1
  · exact List.flatMap_congr fun i _ => rcBlkR_val W f eR he i
  · exact List.flatMap_congr fun i _ => tBlkR_val W f eR he i

end Flags

/-! ### The controlled copies -/

section Copies

variable {ι : Type*} {L q H w : ℕ}

/-- **The counted flags of a stored matrix** (`Wires.flags k`), `r` the rank of `k : Enc q`: the
destination index and the flag wire, for a member the indicator and the two entry flags, for a
row or column sum the row or column flag. -/
def flagsR (L q : ℕ) (eR : ℕ → Cnt ℕ) (r : ℕ) : Cnt (List (ℕ × ℕ)) := do
  let qq ← mulC q q
  let c ← ltC r qq
  if c then do
    let x ← pIR L eR r
    let y ← t1R L q eR r
    let z ← t2R L q eR r
    pure [(0, x), (1, y), (2, z)]
  else do
    let s ← subC r qq
    let c' ← ltC s q
    if c' then do
      let x ← rFR L q eR s
      pure [(1, x)]
    else do
      let s' ← subC s q
      let x ← cFR L q eR s'
      pure [(2, x)]

theorem flagsR_val (W : Graded.Supply.Wires ι L q H w) (f : ι → ℕ) (eR : ℕ → Cnt ℕ)
    (he : ∀ v : Reg L q H w, (eR (Rk.rk v)).val = f (W.e v)) (k : Parity.Enc q) :
    (flagsR L q eR (Rk.rk k)).val = (W.flags k).map fun x => ((x.1 : ℕ), f x.2) := by
  rcases k with p | a | b
  · have hr : ((Rk.rk (Sum.inl p : Parity.Enc q) : Fin _) : ℕ) = Rk.rk p := rfl
    rw [hr]
    simp only [flagsR, val_bind, mulC_val, ltC_val, decide_eq_true (rk_pair_lt p), if_true,
      pIR_val W f eR he p, t1R_val W f eR he p, t2R_val W f eR he p, val_pure,
      Graded.Supply.Wires.flags, List.map_cons, List.map_nil]
    rfl
  · have hr : ((Rk.rk (Sum.inr (Sum.inl a) : Parity.Enc q) : Fin _) : ℕ) = q * q + a := rfl
    rw [hr]
    have h1 : ¬ (q * q + (a : ℕ) < q * q) := by omega
    simp only [flagsR, val_bind, mulC_val, ltC_val, decide_eq_false h1, Bool.false_eq_true,
      if_false, subC_val, Nat.add_sub_cancel_left, decide_eq_true a.isLt, if_true,
      rFR_val W f eR he a, val_pure, Graded.Supply.Wires.flags, List.map_cons, List.map_nil]
    rfl
  · have hr : ((Rk.rk (Sum.inr (Sum.inr b) : Parity.Enc q) : Fin _) : ℕ) = q * q + (q + b) := rfl
    rw [hr]
    have h1 : ¬ (q * q + (q + (b : ℕ)) < q * q) := by omega
    have h2 : ¬ (q + (b : ℕ) < q) := by omega
    simp only [flagsR, val_bind, mulC_val, ltC_val, decide_eq_false h1, Bool.false_eq_true,
      if_false, subC_val, Nat.add_sub_cancel_left, decide_eq_false h2, cFR_val W f eR he b,
      val_pure, Graded.Supply.Wires.flags, List.map_cons, List.map_nil]
    rfl

lemma flagsR_fst_lt (L q : ℕ) (eR : ℕ → Cnt ℕ) (r : ℕ) :
    (flagsR L q eR r).val.length ≤ 3 ∧ ∀ x ∈ (flagsR L q eR r).val, x.1 < 3 := by
  simp only [flagsR, val_bind]
  split
  · simp only [val_bind, val_pure, List.length_cons, List.length_nil, List.mem_cons,
      List.not_mem_nil, or_false]
    refine ⟨by omega, ?_⟩
    rintro x (rfl | rfl | rfl) <;> simp
  · simp only [val_bind]
    split
    · simp only [val_bind, val_pure, List.length_cons, List.length_nil, List.mem_cons,
        List.not_mem_nil, or_false]
      exact ⟨by omega, by rintro x rfl; simp⟩
    · simp only [val_bind, val_pure, List.length_cons, List.length_nil, List.mem_cons,
        List.not_mem_nil, or_false]
      exact ⟨by omega, by rintro x rfl; simp⟩

/-- **The counted bits of all stored registers** (`Wires.cbIdx q H w`), as triples of ranks
`(c, rank of k, β)`, in the same order. -/
def cbIdxR (q H w : ℕ) : Cnt (List (ℕ × ℕ × ℕ)) := do
  let ks ← Parity.encListR q
  let ww ← addN w w
  forFlatC H fun c => flatMapC (fun k => forC ww fun β => pure (c, k, β)) ks

theorem cbIdxR_val (q H w : ℕ) :
    (cbIdxR q H w).val = (Graded.Supply.Wires.cbIdx q H w).map
      fun x => ((x.1 : ℕ), (Rk.rk x.2.1 : ℕ), (x.2.2 : ℕ)) := by
  simp only [cbIdxR, val_bind, Parity.encListR_val, addN_val, forFlatC_val, flatMapC_val,
    forC_val, val_pure]
  show _ = ((List.finRange H).flatMap fun c => ((Parity.encList q).flatMap fun k =>
    (List.finRange (w + w)).map (Prod.mk k)).map (Prod.mk c)).map _
  rw [List.map_flatMap]
  refine List.flatMap_congr fun c _ => ?_
  rw [List.flatMap_map, List.map_map, List.map_flatMap]
  refine List.flatMap_congr fun k _ => ?_
  rw [List.map_map]
  rfl

/-- **The counted controlled copies into one stored bit** (`Wires.copyBlk x`), `x` given by the
triple of ranks `(c, k, β)`. -/
def copyBlkR (L q H w : ℕ) (eR : ℕ → Cnt ℕ) (x : ℕ × ℕ × ℕ) : Cnt (List (Gate ℕ)) := do
  let fs ← flagsR L q eR x.2.1
  let s ← sWR L q H w eR x.1 x.2.1 x.2.2
  mapC (fun fl => do
    let y ← yWR L q w eR x.1 fl.1 x.2.2
    pure (Gate.toffoli fl.2 y s)) fs

theorem copyBlkR_val (W : Graded.Supply.Wires ι L q H w) (f : ι → ℕ) (eR : ℕ → Cnt ℕ)
    (he : ∀ v : Reg L q H w, (eR (Rk.rk v)).val = f (W.e v))
    (x : Fin H × Parity.Enc q × Fin (w + w)) :
    (copyBlkR L q H w eR ((x.1 : ℕ), (Rk.rk x.2.1 : ℕ), (x.2.2 : ℕ))).val =
      (W.copyBlk x).map (Gate.map f) := by
  simp only [copyBlkR, val_bind, flagsR_val W f eR he, sWR_val W f eR he, mapC_val, val_pure,
    Graded.Supply.Wires.copyBlk, List.map_map]
  refine List.map_congr_left fun fl _ => ?_
  simp only [Function.comp_apply, yWR_val W f eR he, Gate.map]

/-- **The counted controlled copies** (`Wires.copyG`). -/
def copyGR (L q H w : ℕ) (eR : ℕ → Cnt ℕ) : Cnt (List (Gate ℕ)) := do
  let xs ← cbIdxR q H w
  flatMapC (copyBlkR L q H w eR) xs

theorem copyGR_val (W : Graded.Supply.Wires ι L q H w) (f : ι → ℕ) (eR : ℕ → Cnt ℕ)
    (he : ∀ v : Reg L q H w, (eR (Rk.rk v)).val = f (W.e v)) :
    (copyGR L q H w eR).val = W.copyG.map (Gate.map f) := by
  simp only [copyGR, val_bind, flatMapC_val, cbIdxR_val, List.flatMap_map,
    Graded.Supply.Wires.copyG, List.map_flatMap]
  exact List.flatMap_congr fun x _ => copyBlkR_val W f eR he x

/-- **The counted forward part of the supply** (`Wires.fwd`): the flags, then the copies. -/
def fwdR (L q H w : ℕ) (eR : ℕ → Cnt ℕ) : Cnt (List (Gate ℕ)) := do
  let fl ← flagGR L q eR
  let cp ← copyGR L q H w eR
  appendC fl cp

/-- **The forward part of the supply, relabelled by `f`.** -/
theorem fwdR_val (W : Graded.Supply.Wires ι L q H w) (f : ι → ℕ) (eR : ℕ → Cnt ℕ)
    (he : ∀ v : Reg L q H w, (eR (Rk.rk v)).val = f (W.e v)) :
    (fwdR L q H w eR).val = W.fwd.map (Gate.map f) := by
  simp only [fwdR, val_bind, appendC_val, flagGR_val W f eR he, copyGR_val W f eR he,
    Graded.Supply.Wires.fwd, List.map_append]

/-- **The counted reversed forward part** (`Wires.fwd.reverse`, the last part of `Wires.circ`). -/
def fwdRevR (L q H w : ℕ) (eR : ℕ → Cnt ℕ) : Cnt (List (Gate ℕ)) := do
  let l ← fwdR L q H w eR
  reverseC l

theorem fwdRevR_val (W : Graded.Supply.Wires ι L q H w) (f : ι → ℕ) (eR : ℕ → Cnt ℕ)
    (he : ∀ v : Reg L q H w, (eR (Rk.rk v)).val = f (W.e v)) :
    (fwdRevR L q H w eR).val = W.fwd.reverse.map (Gate.map f) := by
  simp only [fwdRevR, val_bind, reverseC_val, fwdR_val W f eR he, List.map_reverse]

/-- **The counted Hadamards on all destination pairs** (`Wires.hY`). -/
def hYR (L q H w : ℕ) (eR : ℕ → Cnt ℕ) : Cnt (List (Gate ℕ)) := do
  let ww ← addN w w
  forFlatC H fun c => forFlatC 3 fun d => hRegR ww fun β => yWR L q w eR c d β

theorem hYR_val (W : Graded.Supply.Wires ι L q H w) (f : ι → ℕ) (eR : ℕ → Cnt ℕ)
    (he : ∀ v : Reg L q H w, (eR (Rk.rk v)).val = f (W.e v)) :
    (hYR L q H w eR).val = W.hY.map (Gate.map f) := by
  simp only [hYR, val_bind, addN_val, forFlatC_val]
  show _ = List.map (Gate.map f) (List.flatMap (fun cd => Circ.hReg (W.yW cd.1 cd.2))
    ((List.finRange H).flatMap fun c => (List.finRange 3).map (Prod.mk c)))
  rw [List.flatMap_assoc, List.map_flatMap]
  refine List.flatMap_congr fun c _ => ?_
  rw [List.flatMap_map, List.map_flatMap]
  refine List.flatMap_congr fun d _ => ?_
  exact hRegR_val f (W.yW c d) _ fun β => yWR_val W f eR he c d β

end Copies

/-! ### Lengths and costs of the gate lists -/

section GateCosts

variable {L q H w Z ce : ℕ} (eR : ℕ → Cnt ℕ)

lemma length_rcIdxR (q : ℕ) : (rcIdxR q).val.length = q + q := by
  rw [rcIdxR_val, List.length_map]
  simp [Graded.Supply.Wires.rcIdx]

lemma mem_rcIdxR {q r : ℕ} (hr : r ∈ (rcIdxR q).val) : r < q + q := by
  rw [rcIdxR_val] at hr
  obtain ⟨i, -, rfl⟩ := List.mem_map.1 hr
  exact (Rk.rk i).isLt

lemma rcIdxR_cost_le (q : ℕ) (hZ : q + q < 2 ^ Z) : (rcIdxR q).cost ≤ (q + 1) * (2 * cB Z + 2) := by
  simp only [rcIdxR, cost_bind, appendC_cost]
  have h1 := rangeC_cost_le' (n := q) (Z := Z) (by omega)
  have hlen : (Gen.rangeC q).val.length = q := by rw [rangeC_val', List.length_range]
  have h2 := mapC_cost_le (fun b => addN q b) (Gen.rangeC q).val (B := cB Z) fun b hb => by
    rw [rangeC_val', List.mem_range] at hb
    simp only [addN_cost]
    exact cN_le_cB (by omega) (by omega)
  rw [hlen] at h2
  rw [hlen]
  nlinarith

lemma rcBlkR_cost_le (hZ : regCard L q H w < 2 ^ Z)
    (he : ∀ r, r < regCard L q H w → (eR r).cost ≤ ce) {r : ℕ} (hr : r < q + q) :
    (rcBlkR L q eR r).cost ≤ (q + 1) * (6 * cB Z + ce + 1) := by
  have hR := hZ
  unfold regCard at hR
  have hfor : ∀ (a₀ : ℕ), a₀ < q → ∀ (t : ℕ) (g : ℕ → ℕ),
      (∀ x, x < q → g x < q) → (forC q fun x => do
        let qa ← mulC q (g x)
        let p ← addN (if a₀ = a₀ then x else x) qa
        let s ← pIR L eR p
        pure (Gate.cnot s t)).cost ≤ q * (4 * cB Z + ce + 1) := by
    intro a₀ _ t g hg
    have := forC_cost_le (Z := Z) (B := 3 * cB Z + ce) q (fun x => do
        let qa ← mulC q (g x)
        let p ← addN (if a₀ = a₀ then x else x) qa
        let s ← pIR L eR p
        pure (Gate.cnot s t)) (by omega) fun x hx => by
      simp only [if_true, cost_bind, mulC_cost, mulC_val, addN_cost, addN_val, cost_pure]
      have hgx := hg x hx
      have hqg : q * g x + q ≤ q * q := by
        have : q * (g x + 1) ≤ q * q := Nat.mul_le_mul_left _ (by omega)
        nlinarith
      have c1 : cN q (g x) ≤ cB Z := cN_le_cB (by omega) (by omega)
      have c2 : cN x (q * g x) ≤ cB Z := cN_le_cB (by omega) (by omega)
      have c3 := pIR_cost_le eR hZ he (p := x + q * g x) (by omega)
      omega
    calc _ ≤ q * (cB Z + (3 * cB Z + ce) + 1) := this
      _ = q * (4 * cB Z + ce + 1) := by ring
  simp only [rcBlkR, cost_bind, ltC_cost, ltC_val]
  have c0 : cN r q ≤ cB Z := cN_le_cB (by omega) (by omega)
  by_cases hc : r < q
  · rw [if_pos (decide_eq_true hc)]
    simp only [cost_bind]
    have h1 := rFR_cost_le eR hZ he hc
    have h2 := hfor r hc (rFR L q eR r).val (fun _ => r) (fun _ _ => hc)
    simp only [if_true] at h2
    nlinarith
  · rw [if_neg (by simpa using hc)]
    simp only [cost_bind, subC_cost, subC_val]
    have c1 : cN r q ≤ cB Z := c0
    have h1 := cFR_cost_le eR hZ he (b := r - q) (by omega)
    have h2 : (forC q fun a => do
        let qa ← mulC q a
        let p ← addN (r - q) qa
        let s ← pIR L eR p
        pure (Gate.cnot s (cFR L q eR (r - q)).val)).cost ≤ q * (4 * cB Z + ce + 1) := by
      have := forC_cost_le (Z := Z) (B := 3 * cB Z + ce) q (fun a => do
          let qa ← mulC q a
          let p ← addN (r - q) qa
          let s ← pIR L eR p
          pure (Gate.cnot s (cFR L q eR (r - q)).val)) (by omega) fun a ha => by
        simp only [cost_bind, mulC_cost, mulC_val, addN_cost, addN_val, cost_pure]
        have hqa : q * a + q ≤ q * q := by
          have : q * (a + 1) ≤ q * q := Nat.mul_le_mul_left _ (by omega)
          nlinarith
        have d1 : cN q a ≤ cB Z := cN_le_cB (by omega) (by omega)
        have d2 : cN (r - q) (q * a) ≤ cB Z := cN_le_cB (by omega) (by omega)
        have d3 := pIR_cost_le eR hZ he (p := r - q + q * a) (by omega)
        omega
      calc _ ≤ q * (cB Z + (3 * cB Z + ce) + 1) := this
        _ = q * (4 * cB Z + ce + 1) := by ring
    nlinarith

lemma length_tIdxR (q : ℕ) : (tIdxR q).val.length = q * q + q * q := by
  rw [tIdxR_val, List.length_map]
  simp [Graded.Supply.Wires.tIdx, List.length_product]

lemma mem_tIdxR {q r : ℕ} (hr : r ∈ (tIdxR q).val) : r < q * q + q * q := by
  rw [tIdxR_val] at hr
  obtain ⟨i, -, rfl⟩ := List.mem_map.1 hr
  exact (Rk.rk i).isLt

lemma tIdxR_cost_le (q : ℕ) (hZ : q * q + q * q < 2 ^ Z) :
    (tIdxR q).cost ≤ (q + 1) * (q + 1) * (3 * cB Z + 4) := by
  have hq : q ≤ q * q := Nat.le_mul_self q
  have h1 := forFlatC_cost_le (Z := Z) (B := cB Z + q * (2 * cB Z + 1) + q + 1) q
    (fun a => do
      let qa ← mulC q a
      forC q fun b => addN b qa) (by omega) fun a ha => by
    have hqa : q * a + q ≤ q * q := by
      have : q * (a + 1) ≤ q * q := Nat.mul_le_mul_left _ (by omega)
      nlinarith
    have c1 : cN q a ≤ cB Z := cN_le_cB (by omega) (by omega)
    have c2 := forC_cost_le (Z := Z) (B := cB Z) q (fun b => addN b (q * a)) (by omega)
      fun b hb => by simp only [addN_cost]; exact cN_le_cB (by omega) (by omega)
    simp only [cost_bind, mulC_cost, mulC_val, val_bind, length_forC_val]
    calc cN q a + (forC q fun b => addN b (q * a)).cost + (q + 1) ≤
        cB Z + q * (cB Z + cB Z + 1) + (q + 1) := by omega
      _ = cB Z + q * (2 * cB Z + 1) + q + 1 := by ring
  have hp := pairsR_val q
  have hlen : (forFlatC q fun a => do
      let qa ← mulC q a
      forC q fun b => addN b qa).val.length = q * q := by
    rw [hp, List.length_map, List.length_product, List.length_finRange]
  have hmem : ∀ r ∈ (forFlatC q fun a => do
      let qa ← mulC q a
      forC q fun b => addN b qa).val, r < q * q := by
    intro r hr
    rw [hp] at hr
    obtain ⟨p, -, rfl⟩ := List.mem_map.1 hr
    exact rk_pair_lt p
  have h2 := mapC_cost_le (fun r => addN (q * q) r) (forFlatC q fun a => do
      let qa ← mulC q a
      forC q fun b => addN b qa).val (B := cB Z) fun r hr => by
    simp only [addN_cost]
    exact cN_le_cB (by omega) (by have := hmem r hr; omega)
  rw [hlen] at h2
  have c0 : cN q q ≤ cB Z := cN_le_cB (by omega) (by omega)
  simp only [tIdxR, cost_bind, mulC_cost, mulC_val, appendC_cost, hlen]
  generalize cB Z = B at *
  nlinarith

lemma tBlkR_cost_le (hZ : regCard L q H w < 2 ^ Z)
    (he : ∀ r, r < regCard L q H w → (eR r).cost ≤ ce) {r : ℕ} (hr : r < q * q + q * q) :
    (tBlkR L q eR r).cost ≤ 15 * cB Z + 3 * ce := by
  have hR := hZ
  unfold regCard at hR
  have hq : q ≤ q * q := Nat.le_mul_self q
  have hqpos : 0 < q := by
    rcases Nat.eq_zero_or_pos q with h | h
    · subst h; simp at hr
    · exact h
  have c0 : cN q q ≤ cB Z := cN_le_cB (by omega) (by omega)
  have c1 : cN r (q * q) ≤ cB Z := cN_le_cB (by omega) (by omega)
  simp only [tBlkR, cost_bind, mulC_cost, mulC_val, ltC_cost, ltC_val]
  by_cases hc : r < q * q
  · rw [if_pos (decide_eq_true hc)]
    simp only [cost_bind, divC_cost, divC_val, cost_pure]
    have hdiv : r / q < q := (Nat.div_lt_iff_lt_mul hqpos).2 hc
    have d1 : cN r q ≤ cB Z := cN_le_cB (by omega) (by omega)
    have d2 := rFR_cost_le eR hZ he hdiv
    have d3 := t1R_cost_le eR hZ he hc
    have d4 := pIR_cost_le eR hZ he hc
    omega
  · rw [if_neg (by simpa using hc)]
    simp only [cost_bind, subC_cost, subC_val, modC_cost, modC_val, cost_pure]
    have d1 : cN r (q * q) ≤ cB Z := c1
    have d2 : cN (r - q * q) q ≤ cB Z := cN_le_cB (by omega) (by omega)
    have d3 := cFR_cost_le eR hZ he (b := (r - q * q) % q) (Nat.mod_lt _ hqpos)
    have d4 := t2R_cost_le eR hZ he (p := r - q * q) (by omega)
    have d5 := pIR_cost_le eR hZ he (p := r - q * q) (by omega)
    omega

/-- **The cost of the flag computation**, for `regCard < 2^Z` and the numbering costing at most
`ce` on the register ranks. -/
theorem flagGR_cost_le (hZ : regCard L q H w < 2 ^ Z)
    (he : ∀ r, r < regCard L q H w → (eR r).cost ≤ ce) :
    (flagGR L q eR).cost ≤ (q + 1) * (q + 1) * (50 * cB Z + 8 * ce + 20) := by
  have hR := hZ
  unfold regCard at hR
  have h1 := rcIdxR_cost_le (Z := Z) q (by omega)
  have h2 := flatMapC_cost_le (rcBlkR L q eR) (rcIdxR q).val
    (B := (q + 1) * (6 * cB Z + ce + 1) + (q + 1)) fun r hr => by
      have := rcBlkR_cost_le eR hZ he (mem_rcIdxR hr)
      rw [length_rcBlkR]
      omega
  rw [length_rcIdxR] at h2
  have h3 := tIdxR_cost_le (Z := Z) q (by omega)
  have h4 := flatMapC_cost_le (tBlkR L q eR) (tIdxR q).val (B := 15 * cB Z + 3 * ce + 3)
    fun r hr => by
      have := tBlkR_cost_le eR hZ he (mem_tIdxR hr)
      rw [length_tBlkR]
      omega
  rw [length_tIdxR] at h4
  have hl : (flatMapC (rcBlkR L q eR) (rcIdxR q).val).val.length = (q + q) * q := by
    rw [length_flatMapC_val]
    simp only [length_rcBlkR, List.map_const', List.sum_replicate, length_rcIdxR, smul_eq_mul]
  simp only [flagGR, cost_bind, appendC_cost, hl]
  generalize cB Z = B at *
  nlinarith [Nat.zero_le (q * ce), Nat.zero_le (q * B), Nat.zero_le (q * q * ce),
    Nat.zero_le (q * q * B)]

lemma flagsR_cost_le (hZ : regCard L q H w < 2 ^ Z)
    (he : ∀ r, r < regCard L q H w → (eR r).cost ≤ ce) {r : ℕ} (hr : r < q * q + (q + q)) :
    (flagsR L q eR r).cost ≤ 14 * cB Z + 3 * ce := by
  have hR := hZ
  unfold regCard at hR
  have c0 : cN q q ≤ cB Z := cN_le_cB (by omega) (by omega)
  have c1 : cN r (q * q) ≤ cB Z := cN_le_cB (by omega) (by omega)
  simp only [flagsR, cost_bind, mulC_cost, mulC_val, ltC_cost, ltC_val]
  by_cases hc : r < q * q
  · rw [if_pos (decide_eq_true hc)]
    simp only [cost_bind, cost_pure]
    have d1 := pIR_cost_le eR hZ he hc
    have d2 := t1R_cost_le eR hZ he hc
    have d3 := t2R_cost_le eR hZ he hc
    omega
  · rw [if_neg (by simpa using hc)]
    simp only [cost_bind, subC_cost, subC_val, ltC_cost, ltC_val]
    have d1 : cN (r - q * q) q ≤ cB Z := cN_le_cB (by omega) (by omega)
    by_cases hc' : r - q * q < q
    · rw [if_pos (decide_eq_true hc')]
      simp only [cost_bind, cost_pure]
      have d2 := rFR_cost_le eR hZ he hc'
      omega
    · rw [if_neg (by simpa using hc')]
      simp only [cost_bind, subC_cost, subC_val, cost_pure]
      have d2 := cFR_cost_le eR hZ he (b := r - q * q - q) (by omega)
      omega

lemma length_cbIdxR (q H w : ℕ) :
    (cbIdxR q H w).val.length = H * ((q * q + (q + q)) * (w + w)) := by
  rw [cbIdxR_val, List.length_map]
  simp only [Graded.Supply.Wires.cbIdx, List.length_product, List.length_finRange,
    Parity.length_encList]
  ring

lemma mem_cbIdxR {q H w : ℕ} {x : ℕ × ℕ × ℕ} (hx : x ∈ (cbIdxR q H w).val) :
    x.1 < H ∧ x.2.1 < q * q + (q + q) ∧ x.2.2 < w + w := by
  rw [cbIdxR_val] at hx
  obtain ⟨⟨c, k, β⟩, -, rfl⟩ := List.mem_map.1 hx
  exact ⟨c.isLt, (Rk.rk k).isLt, β.isLt⟩

lemma cbIdxR_cost_le (q H w : ℕ) (hq : q * q + 2 * q < 2 ^ Z) (hHw : H + (w + w) < 2 ^ Z) :
    (cbIdxR q H w).cost ≤ (q + 1) * (q + 1) * (7 * cB Z + 4) + cB Z +
      H * (cB Z + (q * q + 2 * q) * ((w + w) * (cB Z + 2) + 1) +
        (q * q + 2 * q) * (w + w) + 1) := by
  have h1 := Parity.encListR_cost_le (Z := Z) q hq
  have hk := Parity.length_encListR q
  have c0 : cN w w ≤ cB Z := cN_le_cB (by omega) (by omega)
  have hin : ∀ (c : ℕ), (flatMapC (fun k => forC (w + w) fun β => pure (c, k, β))
      (Parity.encListR q).val).cost ≤ (q * q + 2 * q) * ((w + w) * (cB Z + 2) + 1) ∧
      (flatMapC (fun k => forC (w + w) fun β => pure (c, k, β))
        (Parity.encListR q).val).val.length = (q * q + 2 * q) * (w + w) := by
    intro c
    constructor
    · have := flatMapC_cost_le (fun k => forC (w + w) fun β => (pure (c, k, β) : Cnt _))
        (Parity.encListR q).val (B := (w + w) * (cB Z + 2) + 1) fun k _ => by
          have := forC_cost_le (Z := Z) (B := 0) (w + w)
            (fun β => (pure (c, k, β) : Cnt (ℕ × ℕ × ℕ))) (by omega) fun _ _ => le_refl _
          rw [length_forC_val]
          nlinarith
      rwa [hk] at this
    · rw [length_flatMapC_val]
      simp only [length_forC_val, List.map_const', List.sum_replicate, hk, smul_eq_mul]
  have h2 := forFlatC_cost_le (Z := Z) (B := (q * q + 2 * q) * ((w + w) * (cB Z + 2) + 1) +
      ((q * q + 2 * q) * (w + w) + 1)) H
    (fun c => flatMapC (fun k => forC (w + w) fun β => pure (c, k, β)) (Parity.encListR q).val)
    (by omega) fun c _ => by
      obtain ⟨d1, d2⟩ := hin c
      rw [d2]
      omega
  simp only [cbIdxR, cost_bind, addN_cost, addN_val]
  calc (Parity.encListR q).cost + (cN w w + _) ≤ (q + 1) * (q + 1) * (7 * cB Z + 4) +
        (cB Z + H * (cB Z + ((q * q + 2 * q) * ((w + w) * (cB Z + 2) + 1) +
          ((q * q + 2 * q) * (w + w) + 1)))) := by omega
    _ = _ := by ring

lemma copyBlkR_cost_le (hZ : regCard L q H w < 2 ^ Z)
    (he : ∀ r, r < regCard L q H w → (eR r).cost ≤ ce) {x : ℕ × ℕ × ℕ} (hc : x.1 < H)
    (hk : x.2.1 < q * q + (q + q)) (hβ : x.2.2 < w + w) :
    (copyBlkR L q H w eR x).cost ≤ 73 * cB Z + 7 * ce + 3 ∧
      (copyBlkR L q H w eR x).val.length ≤ 3 := by
  obtain ⟨hl, hfst⟩ := flagsR_fst_lt L q eR x.2.1
  constructor
  · simp only [copyBlkR, cost_bind]
    have h1 := flagsR_cost_le eR hZ he hk
    have h2 := sWR_cost_le eR hZ he hc hk hβ
    have h3 := mapC_cost_le (fun fl => do
      let y ← yWR L q w eR x.1 fl.1 x.2.2
      pure (Gate.toffoli fl.2 y (sWR L q H w eR x.1 x.2.1 x.2.2).val))
      (flagsR L q eR x.2.1).val (B := 13 * cB Z + ce) fun fl hfl => by
        simp only [cost_bind, cost_pure]
        have := yWR_cost_le eR hZ he hc (hfst fl hfl) hβ
        omega
    have h4 : (flagsR L q eR x.2.1).val.length * (13 * cB Z + ce + 1) ≤
        3 * (13 * cB Z + ce + 1) := Nat.mul_le_mul_right _ hl
    omega
  · simp only [copyBlkR, val_bind, mapC_val, List.length_map]
    exact hl

/-- **The cost of the controlled copies.** -/
theorem copyGR_cost_le (hZ : regCard L q H w < 2 ^ Z) (hHw : H + (w + w) < 2 ^ Z)
    (he : ∀ r, r < regCard L q H w → (eR r).cost ≤ ce) :
    (copyGR L q H w eR).cost ≤ (q + 1) * (q + 1) * (7 * cB Z + 4) + cB Z +
      H * (cB Z + (q * q + 2 * q) * ((w + w) * (cB Z + 2) + 1) +
        (q * q + 2 * q) * (w + w) + 1) +
      H * ((q * q + (q + q)) * (w + w)) * (73 * cB Z + 7 * ce + 7) := by
  have hR := hZ
  unfold regCard at hR
  have h1 := cbIdxR_cost_le (Z := Z) q H w (by omega) hHw
  have h2 := flatMapC_cost_le (copyBlkR L q H w eR) (cbIdxR q H w).val
    (B := 73 * cB Z + 7 * ce + 7) fun x hx => by
      obtain ⟨hc, hk, hβ⟩ := mem_cbIdxR hx
      obtain ⟨d1, d2⟩ := copyBlkR_cost_le eR hZ he hc hk hβ
      omega
  rw [length_cbIdxR] at h2
  simp only [copyGR, cost_bind]
  omega

lemma length_flagGR (L q : ℕ) (eR : ℕ → Cnt ℕ) :
    (flagGR L q eR).val.length = 6 * (q * q) := by
  simp only [flagGR, val_bind, appendC_val, List.length_append, length_flatMapC_val,
    length_rcBlkR, length_tBlkR, List.map_const', List.sum_replicate, length_rcIdxR,
    length_tIdxR, smul_eq_mul]
  ring

/-- **The cost of the forward part of the supply**: for `regCard L q H w < 2^Z`,
`H + 2w < 2^Z` and the numbering costing at most `ce` on the register ranks,
at most `(H + 1) (q + 1)² (2w + 1) (150 cB Z + 15 ce + 60)`. -/
theorem fwdR_cost_le (hZ : regCard L q H w < 2 ^ Z) (hHw : H + (w + w) < 2 ^ Z)
    (he : ∀ r, r < regCard L q H w → (eR r).cost ≤ ce) :
    (fwdR L q H w eR).cost ≤
      (H + 1) * ((q + 1) * (q + 1)) * (w + w + 1) * (150 * cB Z + 15 * ce + 60) := by
  have h1 := flagGR_cost_le eR hZ he
  have h2 := copyGR_cost_le eR hZ hHw he
  simp only [fwdR, cost_bind, appendC_cost, length_flagGR]
  set A := (q + 1) * (q + 1) with hA
  have hA1 : 1 ≤ A := Nat.one_le_iff_ne_zero.2 (by positivity)
  have hE : q * q + 2 * q ≤ A := by rw [hA]; nlinarith
  have hE' : q * q + (q + q) ≤ A := by omega
  have hqq : 6 * (q * q) + 1 ≤ 7 * A := by rw [hA]; nlinarith
  set P := (H + 1) * A * (w + w + 1) with hP
  have hAP : A ≤ P := by
    rw [hP]
    have : A ≤ (H + 1) * A := Nat.le_mul_of_pos_left _ (by omega)
    exact this.trans (Nat.le_mul_of_pos_right _ (by omega))
  have hHP : H * (A * (w + w)) ≤ P := by
    rw [hP]
    have : H * (A * (w + w)) ≤ (H + 1) * (A * (w + w + 1)) :=
      Nat.mul_le_mul (by omega) (Nat.mul_le_mul_left _ (by omega))
    calc H * (A * (w + w)) ≤ (H + 1) * (A * (w + w + 1)) := this
      _ = (H + 1) * A * (w + w + 1) := by ring
  have hHP' : H * A ≤ P := by
    rw [hP]
    have : H * A ≤ (H + 1) * A := Nat.mul_le_mul_right _ (by omega)
    exact this.trans (Nat.le_mul_of_pos_right _ (by omega))
  have k1 : H * ((q * q + (q + q)) * (w + w)) ≤ P :=
    (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hE')).trans hHP
  have k2 : H * ((q * q + 2 * q) * (w + w)) ≤ P :=
    (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hE)).trans hHP
  have k3 : H * (q * q + 2 * q) ≤ P := (Nat.mul_le_mul_left _ hE).trans hHP'
  have k4 : H ≤ P := (Nat.le_mul_of_pos_right _ (by omega)).trans hHP'
  generalize cB Z = B at *
  have e1 : H * (B + (q * q + 2 * q) * ((w + w) * (B + 2) + 1) + (q * q + 2 * q) * (w + w) + 1) =
      H * B + H * ((q * q + 2 * q) * (w + w)) * B + 2 * (H * ((q * q + 2 * q) * (w + w))) +
        H * (q * q + 2 * q) + H * ((q * q + 2 * q) * (w + w)) + H := by ring
  rw [e1] at h2
  have m1 : A * (50 * B + 8 * ce + 20) ≤ P * (50 * B + 8 * ce + 20) := Nat.mul_le_mul_right _ hAP
  have m2 : A * (7 * B + 4) ≤ P * (7 * B + 4) := Nat.mul_le_mul_right _ hAP
  have m3 : H * B ≤ P * B := Nat.mul_le_mul_right _ k4
  have m4 : H * ((q * q + 2 * q) * (w + w)) * B ≤ P * B := Nat.mul_le_mul_right _ k2
  have m5 : H * ((q * q + (q + q)) * (w + w)) * (73 * B + 7 * ce + 7) ≤
      P * (73 * B + 7 * ce + 7) := Nat.mul_le_mul_right _ k1
  have m6 : B ≤ P * B := Nat.le_mul_of_pos_left _ (by omega)
  nlinarith

lemma length_fwdR (L q H w : ℕ) (eR : ℕ → Cnt ℕ) :
    (fwdR L q H w eR).val.length = 6 * (q * q) + H * (w + w) * (3 * (q * q) + 2 * q) := by
  let W : Graded.Supply.Wires (Fin (Rk.card (Reg L q H w))) L q H w :=
    ⟨fun v => Rk.rk v, Rk.rk_injective⟩
  rw [fwdR_val W (fun i => (eR i).val) eR (fun _ => rfl), List.length_map, W.length_fwd]

/-- The cost of the reversed forward part: the forward part and one operation per gate. -/
theorem fwdRevR_cost_le (hZ : regCard L q H w < 2 ^ Z) (hHw : H + (w + w) < 2 ^ Z)
    (he : ∀ r, r < regCard L q H w → (eR r).cost ≤ ce) :
    (fwdRevR L q H w eR).cost ≤
      (H + 1) * ((q + 1) * (q + 1)) * (w + w + 1) * (150 * cB Z + 15 * ce + 60) +
        (6 * (q * q) + H * (w + w) * (3 * (q * q) + 2 * q)) := by
  simp only [fwdRevR, cost_bind, reverseC_cost]
  have h1 := fwdR_cost_le eR hZ hHw he
  have h2 := length_fwdR L q H w eR
  omega

/-- **The cost of the Hadamards on the destination pairs**, for `regCard L q H w < 2^Z` and
`H + 2w + 3 < 2^Z`. -/
theorem hYR_cost_le (hZ : regCard L q H w < 2 ^ Z) (hHw : H + (w + w) + 3 < 2 ^ Z)
    (he : ∀ r, r < regCard L q H w → (eR r).cost ≤ ce) :
    (hYR L q H w eR).cost ≤ (H + 1) * (w + w + 1) * (60 * cB Z + 3 * ce + 20) := by
  have c0 : cN w w ≤ cB Z := cN_le_cB (by omega) (by omega)
  have hin : ∀ c, c < H → ∀ d, d < 3 →
      (hRegR (w + w) fun β => yWR L q w eR c d β).cost ≤ (w + w) * (14 * cB Z + ce + 1) ∧
      (hRegR (w + w) fun β => yWR L q w eR c d β).val.length = w + w := by
    intro c hc d hd
    constructor
    · have := hRegR_cost_le (Z := Z) (w + w) (fun β => yWR L q w eR c d β) (13 * cB Z + ce)
        (by omega) fun β hβ => yWR_cost_le eR hZ he hc hd hβ
      calc _ ≤ (w + w) * (cB Z + (13 * cB Z + ce) + 1) := this
        _ = (w + w) * (14 * cB Z + ce + 1) := by ring
    · simp only [hRegR, length_forC_val]
  have hmid : ∀ c, c < H →
      (forFlatC 3 fun d => hRegR (w + w) fun β => yWR L q w eR c d β).cost ≤
        3 * (cB Z + ((w + w) * (14 * cB Z + ce + 1) + (w + w) + 1)) ∧
      (forFlatC 3 fun d => hRegR (w + w) fun β => yWR L q w eR c d β).val.length =
        3 * (w + w) := by
    intro c hc
    constructor
    · refine forFlatC_cost_le (Z := Z) 3 _ (by omega) fun d hd => ?_
      obtain ⟨d1, d2⟩ := hin c hc d hd
      omega
    · rw [forFlatC_val, List.length_flatMap]
      have : ∀ d : Fin 3, (hRegR (w + w) fun β => yWR L q w eR c d β).val.length = w + w :=
        fun d => (hin c hc d d.isLt).2
      simp only [this, List.map_const', List.sum_replicate, List.length_finRange, smul_eq_mul]
  have h2 := forFlatC_cost_le (Z := Z) (B := 3 * (cB Z + ((w + w) * (14 * cB Z + ce + 1) +
      (w + w) + 1)) + (3 * (w + w) + 1)) H
    (fun c => forFlatC 3 fun d => hRegR (w + w) fun β => yWR L q w eR c d β) (by omega)
    fun c hc => by
      obtain ⟨d1, d2⟩ := hmid c hc
      rw [d2]
      omega
  simp only [hYR, cost_bind, addN_cost, addN_val]
  generalize cB Z = B at *
  nlinarith [Nat.zero_le (H * (w + w) * B), Nat.zero_le (H * (w + w) * ce),
    Nat.zero_le (H * B), Nat.zero_le (H * (w + w)), Nat.zero_le ((w + w) * B)]

end GateCosts

end Supply

end Gen

end Graded
