import GradedSynthesis.Gen.BasicGray
import GradedSynthesis.Gen.Reg
import GradedSynthesis.Level.ELoad
import GradedSynthesis.Level.ERoot

/-!
# Counted generation of the external-label gadgets (Section 7.5, Eqs. (220)–(223))

Generators on wire numbers (`Gen/Reg.lean`) for the gadgets that act under an external label
split into a row `i` (`L_r` bits) and a column `j` (`L_c` bits):

* `log2C`, `blockLenC`: the counted logarithm `⌊log₂ b⌋` (by halving) and the block length
  `Gray.blockLen b = max 1 ⌊log₂ b⌋` of the linear maps (Lemma 7.5);
* `Ext.tofListR`, `Ext.pairTofR`: Toffoli layers (`Ext.tofList`) over a list of ranks, and over
  all pairs of a product type in the order of its enumeration (`Ext.univL`, `RkOrd`), the rank
  `r` of a pair `(a, b)` being split into `r / |β| = rk a` and `r % |β| = rk b`;
* `Ext.gLayerR`, `Ext.gPrepR`: the combined indicators `g (a, b) = R a ∧ e b` and their
  preparation (the decoder `decoderR` followed by the layer);
* `Ext.readMatR`, `Ext.readMapR`, `Ext.selLayerR`, `Ext.extReadR`: a table read under the
  external label (Eq. (222)); the table `T a l b` is a counted data family on the ranks of the
  row, the column, the internal label and the bit index;
* `Ext.corrTabR`, `Ext.corrLoadR`: the correction word `((Q + Qᵀ) s, sᵀ Q s)` of a label
  (Eq. (161)) as a counted data family, from a counted family of matrices, and its loader;
* `Ext.copyAR`, `Ext.copyBR`, `Ext.rootCopiesR`, `Ext.rootMatR`, `Ext.rootMapR`, `Ext.rootPrepR`:
  the root phase preparation (Eq. (220)).

The index `Ext.pairIdx` of the pairs `(row, internal value)` and the index `LeafCall.rIdx` of the
word bits are the explicit rankings, so on ranks they are the identity (`rk_rIdx`, `rk_pairIdx`).
Every generator has a relational value lemma (`*_val`) for an arbitrary numbering `f` and an
explicit cost bound (`*_cost_le`).
-/

namespace Graded

namespace Gen

open Exec

/-! ### The counted logarithm and the block length -/

/-- `⌊log₂ n⌋` by halving, with fuel `k`. -/
def log2Aux : ℕ → ℕ → Cnt ℕ
  | 0, _ => pure 0
  | k + 1, n => do
    let c ← ltC n 2
    if c then pure 0 else do
      let q ← divC n 2
      let l ← log2Aux k q
      addN l 1

/-- **The counted logarithm** `⌊log₂ n⌋` (`Nat.log 2 n`), by halving. -/
def log2C (n : ℕ) : Cnt ℕ := log2Aux n n

/-- **The counted block length** `Gray.blockLen b = max 1 ⌊log₂ b⌋`. -/
def blockLenC (b : ℕ) : Cnt ℕ := do
  let l ← log2C b
  let c ← ltC l 1
  pure (if c then 1 else l)

lemma log2Aux_val : ∀ k n, n ≤ k → (log2Aux k n).val = Nat.log 2 n
  | 0, n, h => by
    obtain rfl : n = 0 := by omega
    rfl
  | k + 1, n, h => by
    by_cases hn : n < 2
    · simp [log2Aux, hn, Nat.log_of_lt hn]
    · have hq : n / 2 ≤ k := by omega
      simp only [log2Aux, val_bind, ltC_val, hn, decide_false, Bool.false_eq_true, if_false,
        divC_val, addN_val, log2Aux_val k (n / 2) hq]
      rw [Nat.log_of_one_lt_of_le (n := n) (by norm_num) (by omega)]

lemma log2C_val (n : ℕ) : (log2C n).val = Nat.log 2 n := log2Aux_val n n le_rfl

lemma blockLenC_val (b : ℕ) : (blockLenC b).val = Gray.blockLen b := by
  simp only [blockLenC, val_bind, log2C_val, ltC_val, val_pure, Gray.blockLen]
  by_cases h : Nat.log 2 b < 1
  · simp only [h, decide_true, if_true]
    omega
  · simp only [h, decide_false, Bool.false_eq_true, if_false]
    omega

lemma log2Aux_cost_le {Z : ℕ} (h2 : 2 < 2 ^ Z) :
    ∀ k n, n ≤ k → n < 2 ^ Z → (log2Aux k n).cost ≤ (Nat.log 2 n + 1) * (3 * cB Z)
  | 0, n, _, _ => by simp [log2Aux]
  | k + 1, n, h, hZ => by
    by_cases hn : n < 2
    · simp only [log2Aux, cost_bind, ltC_cost, ltC_val, hn, decide_true, if_true, cost_pure]
      have := cN_le_cB hZ h2
      nlinarith
    · have hq : n / 2 ≤ k := by omega
      have hqZ : n / 2 < 2 ^ Z := lt_of_le_of_lt (Nat.div_le_self _ _) hZ
      have ih := log2Aux_cost_le h2 k (n / 2) hq hqZ
      simp only [log2Aux, cost_bind, ltC_cost, ltC_val, hn, decide_false, Bool.false_eq_true,
        if_false, divC_cost, divC_val, addN_cost, log2Aux_val k (n / 2) hq]
      rw [Nat.log_of_one_lt_of_le (n := n) (by norm_num) (by omega)]
      have h1 := cN_le_cB hZ h2
      have hl : Nat.log 2 (n / 2) < 2 ^ Z := lt_of_le_of_lt (Nat.log_le_self 2 _) hqZ
      have h3 := cN_le_cB hl (show 1 < 2 ^ Z by omega)
      nlinarith

/-- The cost of the counted logarithm of `n < 2^Z`: at most `3 Z cB Z`. -/
lemma log2C_cost_le {Z n : ℕ} (h2 : 2 < 2 ^ Z) (hn : n < 2 ^ Z) :
    (log2C n).cost ≤ Z * (3 * cB Z) := by
  have h := log2Aux_cost_le h2 n n le_rfl hn
  have hl : Nat.log 2 n < Z := by
    rcases Nat.eq_zero_or_pos n with rfl | hpos
    · simp only [Nat.log_zero_right]
      by_contra hZ
      have : Z = 0 := by omega
      subst this
      norm_num at h2
    · exact Nat.log_lt_of_lt_pow (by omega) hn
  calc (log2C n).cost ≤ (Nat.log 2 n + 1) * (3 * cB Z) := h
    _ ≤ Z * (3 * cB Z) := Nat.mul_le_mul_right _ (by omega)

/-- The cost of the counted block length of `b < 2^Z`: at most `(3 Z + 1) cB Z`. -/
lemma blockLenC_cost_le {Z b : ℕ} (h2 : 2 < 2 ^ Z) (hb : b < 2 ^ Z) :
    (blockLenC b).cost ≤ (3 * Z + 1) * cB Z := by
  simp only [blockLenC, cost_bind, ltC_cost, log2C_val, cost_pure]
  have h1 := log2C_cost_le h2 hb
  have hl : Nat.log 2 b < 2 ^ Z := lt_of_le_of_lt (Nat.log_le_self 2 _) hb
  have h3 := cN_le_cB hl (show 1 < 2 ^ Z by omega)
  nlinarith

lemma blockLen_le (b : ℕ) : Gray.blockLen b ≤ b + 1 := by
  unfold Gray.blockLen
  have := Nat.log_le_self 2 b
  omega

lemma pow_blockLen_le (b : ℕ) : 2 ^ Gray.blockLen b ≤ b + 2 := by
  unfold Gray.blockLen
  rcases Nat.lt_or_ge b 2 with hb | hb
  · rw [Nat.log_of_lt hb]
    norm_num
  · have h1 : 1 ≤ Nat.log 2 b := Nat.le_log_of_pow_le (by norm_num) (by simpa using hb)
    rw [max_eq_right h1]
    have := Nat.pow_log_le_self 2 (show b ≠ 0 by omega)
    omega

lemma blockLen_lt {Z b : ℕ} (hZ : 1 ≤ Z) (hb : b < 2 ^ Z) : Gray.blockLen b ≤ Z := by
  unfold Gray.blockLen
  rcases Nat.eq_zero_or_pos b with rfl | hpos
  · simp only [Nat.log_zero_right]
    omega
  · have := Nat.log_lt_of_lt_pow (show b ≠ 0 by omega) hb
    omega

/-! ### Ranks of pairs and of the explicit indices -/

section Ranks

variable {α β : Type}

lemma rk_pair_div [Rk α] [Rk β] (p : α × β) :
    (Rk.rk p : ℕ) / Rk.card β = Rk.rk p.1 := by
  obtain ⟨a, b⟩ := p
  rw [Rk.rk_pair]
  have hb := (Rk.rk b).isLt
  rw [Nat.add_mul_div_left _ _ (by omega), Nat.div_eq_of_lt hb, zero_add]

lemma rk_pair_mod [Rk α] [Rk β] (p : α × β) :
    (Rk.rk p : ℕ) % Rk.card β = Rk.rk p.2 := by
  obtain ⟨a, b⟩ := p
  rw [Rk.rk_pair]
  have hb := (Rk.rk b).isLt
  rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hb]

lemma rk_eqvOfCard_symm [Rk α] {n : ℕ} (h : Rk.card α = n) (i : Fin n) :
    ((Rk.rk ((Rk.eqvOfCard h).symm i) : Fin (Rk.card α)) : ℕ) = i := by
  have := congrArg Fin.val ((Rk.eqvOfCard h).apply_symm_apply i)
  rw [Rk.eqvOfCard_apply] at this
  exact this

/-- `LeafCall.rIdx` is the explicit ranking: the rank of the pair of index `i` is `i`. -/
lemma rk_rIdx (al K : ℕ) (i : Fin (2 ^ al * K)) :
    ((Rk.rk (LeafCall.rIdx al K i) : Fin (Rk.card (Bits (Fin al) × Fin K))) : ℕ) = i :=
  rk_eqvOfCard_symm _ i

/-- `Ext.pairIdx` is the explicit ranking: the rank of the pair of index `j` is `j`. -/
lemma rk_pairIdx (Lr Li : ℕ) (j : Fin (2 ^ Lr * 2 ^ Li)) :
    ((Rk.rk (Ext.pairIdx Lr Li j) : Fin (Rk.card (Bits (Fin Lr) × Bits (Fin Li)))) : ℕ) = j :=
  rk_eqvOfCard_symm _ j

lemma card_bits (n : ℕ) : Rk.card (Bits (Fin n)) = 2 ^ n := rfl

/-- **The ranks of `Ext.univL`**, in order: `0, …, card − 1`. -/
lemma map_rk_univL [Rk α] [Enum α] [RkOrd α] :
    (Ext.univL α).map (fun a => (Rk.rk a : ℕ)) = List.range (Rk.card α) := by
  rw [Ext.univL, Enum.elems_eq]
  exact RkOrd.ranks

lemma div_lt_of_lt_mul' {r nA nB : ℕ} (h : r < nA * nB) : r / nB < nA :=
  Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact h)

lemma mod_lt_of_lt_mul' {r nA nB : ℕ} (h : r < nA * nB) : r % nB < nB := by
  rcases Nat.eq_zero_or_pos nB with rfl | hpos
  · simp at h
  · exact Nat.mod_lt _ hpos

end Ranks

namespace Ext

/-! ### Toffoli layers -/

section Layers

variable {ι : Type*} {α β : Type}

/-- **The counted Toffoli layer** (`Ext.tofList`) over a list of ranks `rs`: the controls and the
target of the entry of rank `r` are `c₁R r`, `c₂R r`, `tR r`. -/
def tofListR (rs : List ℕ) (c₁R c₂R tR : ℕ → Cnt ℕ) : Cnt (List (Gate ℕ)) :=
  mapC (fun r => do
    let a ← c₁R r
    let b ← c₂R r
    let c ← tR r
    pure (Gate.toffoli a b c)) rs

/-- The Toffoli layer relabelled by `f`. -/
theorem tofListR_val [Rk α] (f : ι → ℕ) (l : List α) (c₁ c₂ t : α → ι) (c₁R c₂R tR : ℕ → Cnt ℕ)
    (h₁ : ∀ p ∈ l, (c₁R (Rk.rk p)).val = f (c₁ p)) (h₂ : ∀ p ∈ l, (c₂R (Rk.rk p)).val = f (c₂ p))
    (ht : ∀ p ∈ l, (tR (Rk.rk p)).val = f (t p)) :
    (tofListR (l.map fun p => (Rk.rk p : ℕ)) c₁R c₂R tR).val =
      (Ext.tofList l c₁ c₂ t).map (Gate.map f) := by
  simp only [tofListR, mapC_val, List.map_map, Ext.tofList]
  refine List.map_congr_left fun p hp => ?_
  simp [h₁ p hp, h₂ p hp, ht p hp, Gate.map]

lemma length_tofListR (rs : List ℕ) (c₁R c₂R tR : ℕ → Cnt ℕ) :
    (tofListR rs c₁R c₂R tR).val.length = rs.length := by
  simp [tofListR]

/-- The cost of the Toffoli layer: the three families and one per entry. -/
theorem tofListR_cost_le (rs : List ℕ) (c₁R c₂R tR : ℕ → Cnt ℕ) {c : ℕ}
    (h : ∀ r ∈ rs, (c₁R r).cost + (c₂R r).cost + (tR r).cost ≤ c) :
    (tofListR rs c₁R c₂R tR).cost ≤ rs.length * (c + 1) :=
  mapC_cost_le _ rs fun r hr => by
    simp only [cost_bind, cost_pure, add_zero]
    have := h r hr
    omega

/-- **A counted layer of gates over all pairs** `(a, b)` of a product, in the order of its
enumeration: the ranks `r = 0, …, nA nB − 1`, split into `r / nB` and `r % nB`, and the gate
`gR (r / nB) (r % nB) r`. -/
def pairTofR (nA nB : ℕ) (gR : ℕ → ℕ → ℕ → Cnt (Gate ℕ)) : Cnt (List (Gate ℕ)) := do
  let N ← mulC nA nB
  let rs ← Gen.rangeC N
  mapC (fun r => do
    let a ← divC r nB
    let b ← modC r nB
    gR a b r) rs

/-- The layer over all pairs is the map over `Ext.univL` of the gates at the ranks. -/
theorem pairTofR_val [Rk α] [Enum α] [RkOrd α] [Rk β] [Enum β] [RkOrd β]
    (gR : ℕ → ℕ → ℕ → Cnt (Gate ℕ)) :
    (pairTofR (Rk.card α) (Rk.card β) gR).val =
      (Ext.univL (α × β)).map fun p => (gR (Rk.rk p.1) (Rk.rk p.2) (Rk.rk p)).val := by
  simp only [pairTofR, val_bind, mulC_val, mapC_val, divC_val, modC_val, rangeC_val']
  rw [← Rk.card_prod, ← map_rk_univL, List.map_map]
  refine List.map_congr_left fun p _ => ?_
  simp only [Function.comp_apply, rk_pair_div, rk_pair_mod]

lemma length_pairTofR (nA nB : ℕ) (gR : ℕ → ℕ → ℕ → Cnt (Gate ℕ)) :
    (pairTofR nA nB gR).val.length = nA * nB := by
  simp [pairTofR, rangeC_val']

/-- The cost of the layer over all pairs: the product, the counter, the two divisions and the
gate of every rank, and one per entry. -/
theorem pairTofR_cost_le {Z : ℕ} (nA nB : ℕ) (gR : ℕ → ℕ → ℕ → Cnt (Gate ℕ)) {cg : ℕ}
    (hA : nA < 2 ^ Z) (hB : nB < 2 ^ Z) (hN : nA * nB < 2 ^ Z)
    (hg : ∀ r, r < nA * nB → (gR (r / nB) (r % nB) r).cost ≤ cg) :
    (pairTofR nA nB gR).cost ≤ cB Z + nA * nB * (3 * cB Z + cg + 1) := by
  simp only [pairTofR, cost_bind, mulC_cost, mulC_val]
  have h1 := cN_le_cB hA hB
  have h2 := rangeC_cost_le' hN
  have h3 := mapC_cost_le (fun r => do
    let a ← divC r nB
    let b ← modC r nB
    gR a b r) (Gen.rangeC (nA * nB)).val (B := 2 * cB Z + cg) fun r hr => by
      rw [rangeC_val', List.mem_range] at hr
      simp only [cost_bind, divC_cost, divC_val, modC_cost, modC_val]
      have e1 := cN_le_cB (lt_trans hr hN) hB
      have e2 := hg r hr
      omega
  rw [rangeC_val', List.length_range] at h3
  have e : nA * nB * (3 * cB Z + cg + 1) = nA * nB * cB Z + nA * nB * (2 * cB Z + cg + 1) := by
    ring
  rw [rangeC_val']
  omega

end Layers

/-! ### The combined indicators (`Ext.gLayer`, `Ext.gPrep`) -/

section Prep

variable {ι : Type*} {Lr Li : ℕ}

/-- **The counted layer of combined indicators** (`Ext.gLayer`): for the pair of rank `r`
(row rank `r / 2^{L_i}`, internal rank `r % 2^{L_i}`) the Toffoli gate
`R (r / 2^{L_i}) ∧ e (r % 2^{L_i}) → g r`. -/
def gLayerR (Lr Li : ℕ) (RR eR gR : ℕ → Cnt ℕ) : Cnt (List (Gate ℕ)) := do
  let pLr ← pow2C Lr
  let pLi ← pow2C Li
  pairTofR pLr pLi fun a b r => do
    let x ← RR a
    let y ← eR b
    let t ← gR r
    pure (Gate.toffoli x y t)

/-- The layer of combined indicators relabelled by `f`. -/
theorem gLayerR_val (f : ι → ℕ) (R : Bits (Fin Lr) → ι) (e : Bits (Fin Li) → ι)
    (g : Bits (Fin Lr) × Bits (Fin Li) → ι) (RR eR gR : ℕ → Cnt ℕ)
    (hR : ∀ a, (RR (Rk.rk a)).val = f (R a)) (he : ∀ b, (eR (Rk.rk b)).val = f (e b))
    (hg : ∀ p, (gR (Rk.rk p)).val = f (g p)) :
    (gLayerR Lr Li RR eR gR).val = (Ext.gLayer R e g).map (Gate.map f) := by
  simp only [gLayerR, val_bind, pow2C_val]
  rw [← card_bits Lr, ← card_bits Li, pairTofR_val, Ext.gLayer, Ext.tofList, List.map_map]
  refine List.map_congr_left fun p _ => ?_
  simp [hR, he, hg, Gate.map]

lemma length_gLayerR (Lr Li : ℕ) (RR eR gR : ℕ → Cnt ℕ) :
    (gLayerR Lr Li RR eR gR).val.length = 2 ^ Lr * 2 ^ Li := by
  simp [gLayerR, length_pairTofR, pow2C_val]

/-- The cost of the layer of combined indicators. -/
theorem gLayerR_cost_le {Z : ℕ} (Lr Li : ℕ) (RR eR gR : ℕ → Cnt ℕ) {cr ce cg : ℕ}
    (hLr : Lr + 1 ≤ Z) (hLi : Li + 1 ≤ Z) (hN : 2 ^ Lr * 2 ^ Li < 2 ^ Z)
    (hR : ∀ a, a < 2 ^ Lr → (RR a).cost ≤ cr) (he : ∀ b, b < 2 ^ Li → (eR b).cost ≤ ce)
    (hg : ∀ r, r < 2 ^ Lr * 2 ^ Li → (gR r).cost ≤ cg) :
    (gLayerR Lr Li RR eR gR).cost ≤
      (Lr + Li + 1) * cB Z + 2 ^ Lr * 2 ^ Li * (3 * cB Z + cr + ce + cg + 1) := by
  simp only [gLayerR, cost_bind, pow2C_val]
  have hp1 := pow2C_cost_le Lr
  have hp2 := pow2C_cost_le Li
  have hc1 : cB (Lr + 1) ≤ cB Z := cB_mono hLr
  have hc2 : cB (Li + 1) ≤ cB Z := cB_mono hLi
  have hA : 2 ^ Lr < 2 ^ Z := Nat.pow_lt_pow_right (by norm_num) (by omega)
  have hB : 2 ^ Li < 2 ^ Z := Nat.pow_lt_pow_right (by norm_num) (by omega)
  have hL := pairTofR_cost_le (Z := Z) (2 ^ Lr) (2 ^ Li) (fun a b r => do
    let x ← RR a
    let y ← eR b
    let t ← gR r
    pure (Gate.toffoli x y t)) (cg := cr + ce + cg) hA hB hN fun r hr => by
      simp only [cost_bind, cost_pure, add_zero]
      have e1 := hR _ (div_lt_of_lt_mul' hr)
      have e2 := he _ (mod_lt_of_lt_mul' hr)
      have e3 := hg r hr
      omega
  have m1 : Lr * cB (Lr + 1) ≤ Lr * cB Z := Nat.mul_le_mul_left _ hc1
  have m2 : Li * cB (Li + 1) ≤ Li * cB Z := Nat.mul_le_mul_left _ hc2
  have e : (Lr + Li + 1) * cB Z = Lr * cB Z + Li * cB Z + cB Z := by ring
  have e' : 2 ^ Lr * 2 ^ Li * (3 * cB Z + (cr + ce + cg) + 1) =
      2 ^ Lr * 2 ^ Li * (3 * cB Z + cr + ce + cg + 1) := by ring
  omega

/-- **The counted preparation of the combined indicators** (`Ext.gPrep`): the decoder of the
internal label into `e`, then the layer of combined indicators. -/
def gPrepR (Lr Li : ℕ) (yiR RR eR gR : ℕ → Cnt ℕ) : Cnt (List (Gate ℕ)) := do
  let d ← decoderR Li yiR eR
  let l ← gLayerR Lr Li RR eR gR
  appendC d l

/-- The preparation of the combined indicators relabelled by `f`. -/
theorem gPrepR_val (f : ι → ℕ) (yi : Fin Li → ι) (R : Bits (Fin Lr) → ι) (e : Bits (Fin Li) → ι)
    (g : Bits (Fin Lr) × Bits (Fin Li) → ι) (yiR RR eR gR : ℕ → Cnt ℕ)
    (hyi : ∀ i : Fin Li, (yiR i).val = f (yi i))
    (hR : ∀ a, (RR (Rk.rk a)).val = f (R a)) (he : ∀ b, (eR (Rk.rk b)).val = f (e b))
    (hg : ∀ p, (gR (Rk.rk p)).val = f (g p)) :
    (gPrepR Lr Li yiR RR eR gR).val = (Ext.gPrep yi R e g).map (Gate.map f) := by
  simp only [gPrepR, val_bind, appendC_val, Ext.gPrep, List.map_append]
  rw [decoderR_val f Li yi e yiR eR hyi he, gLayerR_val f R e g RR eR gR hR he hg]

/-- The cost of the preparation of the combined indicators. -/
theorem gPrepR_cost_le {Z : ℕ} (Lr Li : ℕ) (yiR RR eR gR : ℕ → Cnt ℕ) {cy cr ce cg : ℕ}
    (hLr : Lr + 1 ≤ Z) (hLi : Li + 1 ≤ Z) (hN : 2 ^ Lr * 2 ^ Li < 2 ^ Z)
    (hyi : ∀ i, i < Li → (yiR i).cost ≤ cy)
    (hR : ∀ a, a < 2 ^ Lr → (RR a).cost ≤ cr) (he : ∀ b, b < 2 ^ Li → (eR b).cost ≤ ce)
    (hg : ∀ r, r < 2 ^ Lr * 2 ^ Li → (gR r).cost ≤ cg) :
    (gPrepR Lr Li yiR RR eR gR).cost ≤
      2 ^ (Li + 1) * (cy + ce + (Li + 1) * (8 * cB Z + 8)) + 2 ^ (Li + 1) +
        (Lr + Li + 1) * cB Z + 2 ^ Lr * 2 ^ Li * (3 * cB Z + cr + ce + cg + 1) := by
  simp only [gPrepR, cost_bind, appendC_cost]
  have h1 := decoderR_cost_le (Z := Z) Li yiR eR cy ce hLi hyi he
  have h2 := gLayerR_cost_le Lr Li RR eR gR hLr hLi hN hR he hg
  have hl : (decoderR Li yiR eR).val.length + 1 ≤ 2 ^ (Li + 1) := by
    rw [decoderR_val id Li (fun i => (yiR i).val) (fun a => (eR (Rk.rk a)).val) yiR eR
      (fun _ => rfl) (fun _ => rfl), List.length_map, length_decoder]
    have := Nat.one_le_two_pow (n := Li + 1)
    omega
  omega

end Prep

/-! ### The linear maps of Lemma 7.5 with the block length `max 1 ⌊log₂ b⌋` -/

section Map

variable {ι : Type*}

/-- **The counted linear map with block length `Gray.blockLen b`**, bounded polynomially:
`2^{blockLen b} ≤ b + 2` and `blockLen b ≤ Z`. -/
theorem xorMapR_blockLen_cost_le {Z : ℕ} (a b : ℕ) (BR : ℕ → ℕ → Cnt Bool) (xR yR : ℕ → Cnt ℕ)
    (c : ℕ) {cb cx cy : ℕ} (hZ : 1 ≤ Z) (ha : a < 2 ^ Z) (hb : b < 2 ^ Z)
    (hB : ∀ i j, i < b → j < a → (BR i j).cost ≤ cb)
    (hx : ∀ j, j < a → (xR j).cost ≤ cx) (hy : ∀ i, i < b → (yR i).cost ≤ cy) :
    (Gray.xorMapR (Gray.blockLen b) a b BR xR yR c).cost ≤ (a + b) * cB Z + a * (2 * Z + 1) +
      a * (b * (Z * (2 * cb + 3) + cy + 2) + (2 * b + 4) * (cx + 5) + Z * (4 * b + 8) + 1) := by
  have h := Gray.xorMapR_cost_le (Gray.blockLen b) a b BR xR yR c ha hb hB hx hy
  have hr := blockLen_lt hZ hb
  have hp := pow_blockLen_le b
  have e1 : 2 ^ (Gray.blockLen b + 1) ≤ 2 * b + 4 := by rw [pow_succ]; omega
  have e2 : 2 ^ (Gray.blockLen b + 2) ≤ 4 * b + 8 := by rw [pow_succ, pow_succ]; omega
  have m1 : a * (2 * Gray.blockLen b + 1) ≤ a * (2 * Z + 1) := by gcongr
  have m2 : b * (Gray.blockLen b * (2 * cb + 3) + cy + 2) ≤ b * (Z * (2 * cb + 3) + cy + 2) := by
    gcongr
  have m3 : 2 ^ (Gray.blockLen b + 1) * (cx + 5) ≤ (2 * b + 4) * (cx + 5) := by gcongr
  have m4 : Gray.blockLen b * 2 ^ (Gray.blockLen b + 2) ≤ Z * (4 * b + 8) := by gcongr
  have m5 : a * (b * (Gray.blockLen b * (2 * cb + 3) + cy + 2) +
      2 ^ (Gray.blockLen b + 1) * (cx + 5) + Gray.blockLen b * 2 ^ (Gray.blockLen b + 2) + 1) ≤
      a * (b * (Z * (2 * cb + 3) + cy + 2) + (2 * b + 4) * (cx + 5) + Z * (4 * b + 8) + 1) := by
    exact Nat.mul_le_mul_left _ (by omega)
  omega

lemma div_blockLen_le (a b : ℕ) : (a + Gray.blockLen b - 1) / Gray.blockLen b ≤ a := by
  have hr := Gray.blockLen_pos b
  have : (a + Gray.blockLen b - 1) / Gray.blockLen b < a + 1 := by
    rw [Nat.div_lt_iff_lt_mul hr]
    have h1 : a ≤ a * Gray.blockLen b := Nat.le_mul_of_pos_right a hr
    have h2 : (a + 1) * Gray.blockLen b = a * Gray.blockLen b + Gray.blockLen b := by ring
    omega
  omega

/-- The linear map circuit with block length `Gray.blockLen b` has at most `3 a b` gates. -/
lemma length_xorMap_blockLen_le' {a b : ℕ} (B : Fin b → Fin a → Bool) (x : Fin a → ι)
    (y : Fin b → ι) (c : ι) : (Gray.xorMap (Gray.blockLen b) B x y c).length ≤ 3 * (a * b) := by
  have h := Gray.length_xorMap_blockLen_le B x y c
  have h2 := div_blockLen_le a b
  calc _ ≤ (a + Gray.blockLen b - 1) / Gray.blockLen b * (3 * b) := h
    _ ≤ a * (3 * b) := Nat.mul_le_mul_right _ h2
    _ = 3 * (a * b) := by ring

/-- The counted linear map with block length `Gray.blockLen b` has at most `3 a b` gates. -/
lemma length_xorMapR_blockLen_le (a b : ℕ) (BR : ℕ → ℕ → Cnt Bool) (xR yR : ℕ → Cnt ℕ)
    (c : ℕ) : (Gray.xorMapR (Gray.blockLen b) a b BR xR yR c).val.length ≤ 3 * (a * b) := by
  have h : (Gray.xorMapR (Gray.blockLen b) a b BR xR yR c).val = _ :=
    Gray.xorMapR_val id (Gray.blockLen b) (fun (i : Fin b) (j : Fin a) => (BR i j).val)
      (fun j : Fin a => (xR j).val) (fun i : Fin b => (yR i).val) c BR xR yR (fun _ _ => rfl)
      (fun _ => rfl) (fun _ => rfl)
  rw [h, List.length_map]
  exact length_xorMap_blockLen_le' _ _ _ _

end Map

/-! ### Table reads under an external label (Eq. (222)) -/

section Read

variable {ι : Type*} {Lr Lc Li n : ℕ}

/-- **The counted matrix of the column words** (`Ext.readMat`): entry `(i, j)` is bit `i % n`
of the table at the row rank `j / 2^{L_i}`, the column rank `i / n` and the internal rank
`j % 2^{L_i}` (`pLi = 2^{L_i}`). -/
def readMatR (n pLi : ℕ) (TR : ℕ → ℕ → ℕ → ℕ → Cnt Bool) (i j : ℕ) : Cnt Bool := do
  let l ← divC i n
  let k ← modC i n
  let a ← divC j pLi
  let b ← modC j pLi
  TR a l b k

lemma readMatR_val (T : Bits (Fin Lr) → Bits (Fin Lc) → Bits (Fin Li) → Bits (Fin n))
    (TR : ℕ → ℕ → ℕ → ℕ → Cnt Bool)
    (hT : ∀ a l b (k : Fin n), (TR (Rk.rk a) (Rk.rk l) (Rk.rk b) k).val = T a l b k)
    (i : Fin (2 ^ Lc * n)) (j : Fin (2 ^ Lr * 2 ^ Li)) :
    (readMatR n (2 ^ Li) TR i j).val = Ext.readMat T i j := by
  simp only [readMatR, val_bind, divC_val, modC_val]
  have e1 : (i : ℕ) / n = Rk.rk (LeafCall.rIdx Lc n i).1 := by
    rw [← rk_rIdx Lc n i]; exact rk_pair_div _
  have e2 : (i : ℕ) % n = (LeafCall.rIdx Lc n i).2 := by
    rw [← rk_rIdx Lc n i]; exact rk_pair_mod _
  have e3 : (j : ℕ) / 2 ^ Li = Rk.rk (Ext.pairIdx Lr Li j).1 := by
    rw [← rk_pairIdx Lr Li j]; exact rk_pair_div _
  have e4 : (j : ℕ) % 2 ^ Li = Rk.rk (Ext.pairIdx Lr Li j).2 := by
    rw [← rk_pairIdx Lr Li j]; exact rk_pair_mod _
  rw [e1, e2, e3, e4, hT]
  rfl

lemma readMatR_cost_le {Z : ℕ} (n pLi : ℕ) (TR : ℕ → ℕ → ℕ → ℕ → Cnt Bool) (i j : ℕ) {ct : ℕ}
    (hi : i < 2 ^ Z) (hj : j < 2 ^ Z) (hn : n < 2 ^ Z) (hp : pLi < 2 ^ Z)
    (hT : (TR (j / pLi) (i / n) (j % pLi) (i % n)).cost ≤ ct) :
    (readMatR n pLi TR i j).cost ≤ 4 * cB Z + ct := by
  simp only [readMatR, cost_bind, divC_cost, modC_cost, divC_val, modC_val]
  have h1 := cN_le_cB hi hn
  have h2 := cN_le_cB hj hp
  omega

/-- **The counted column words** (`Ext.readMap`): the linear map of the readMat on the combined
indicators `gR` (ranks of the pairs `(row, internal value)`) into the words `wdR` (ranks of the
pairs `(column, bit)`), with block length `Gray.blockLen (2^{L_c} n)` and auxiliary wire `aux`. -/
def readMapR (Lr Lc Li n : ℕ) (TR : ℕ → ℕ → ℕ → ℕ → Cnt Bool) (gR wdR : ℕ → Cnt ℕ) (aux : ℕ) :
    Cnt (List (Gate ℕ)) := do
  let pLr ← pow2C Lr
  let pLc ← pow2C Lc
  let pLi ← pow2C Li
  let na ← mulC pLr pLi
  let nb ← mulC pLc n
  let r ← blockLenC nb
  Gray.xorMapR r na nb (readMatR n pLi TR) gR wdR aux

/-- The column words relabelled by `f`. -/
theorem readMapR_val (f : ι → ℕ) (T : Bits (Fin Lr) → Bits (Fin Lc) → Bits (Fin Li) → Bits (Fin n))
    (g : Bits (Fin Lr) × Bits (Fin Li) → ι) (wd : Bits (Fin Lc) × Fin n → ι) (aux : ι)
    (TR : ℕ → ℕ → ℕ → ℕ → Cnt Bool) (gR wdR : ℕ → Cnt ℕ)
    (hT : ∀ a l b (k : Fin n), (TR (Rk.rk a) (Rk.rk l) (Rk.rk b) k).val = T a l b k)
    (hg : ∀ p, (gR (Rk.rk p)).val = f (g p)) (hwd : ∀ q, (wdR (Rk.rk q)).val = f (wd q)) :
    (readMapR Lr Lc Li n TR gR wdR (f aux)).val = (Ext.readMap T g wd aux).map (Gate.map f) := by
  simp only [readMapR, val_bind, pow2C_val, mulC_val, blockLenC_val]
  exact Gray.xorMapR_val f _ (Ext.readMat T) (g ∘ Ext.pairIdx Lr Li) (wd ∘ LeafCall.rIdx Lc n)
    aux _ gR wdR (fun i j => readMatR_val T TR hT i j)
    (fun j => by have := hg (Ext.pairIdx Lr Li j); rwa [rk_pairIdx] at this)
    (fun i => by have := hwd (LeafCall.rIdx Lc n i); rwa [rk_rIdx] at this)

lemma length_readMapR (Lr Lc Li n : ℕ) (TR : ℕ → ℕ → ℕ → ℕ → Cnt Bool) (gR wdR : ℕ → Cnt ℕ)
    (aux : ℕ) : (readMapR Lr Lc Li n TR gR wdR aux).val.length ≤
      3 * (2 ^ Lr * 2 ^ Li * (2 ^ Lc * n)) := by
  simp only [readMapR, val_bind, pow2C_val, mulC_val, blockLenC_val]
  exact length_xorMapR_blockLen_le _ _ _ _ _ _

/-- **The cost of the column words**, for `A = 2^{L_r} 2^{L_i}` inputs and `B = 2^{L_c} n`
outputs below `2^Z`: a table family of cost at most `ct`, combined indicators of cost at most
`cg` and words of cost at most `cw`. -/
theorem readMapR_cost_le {Z : ℕ} (Lr Lc Li n : ℕ) (TR : ℕ → ℕ → ℕ → ℕ → Cnt Bool)
    (gR wdR : ℕ → Cnt ℕ) (aux : ℕ) {ct cg cw : ℕ} (hZ : 2 ≤ Z) (hLr : Lr + 1 ≤ Z)
    (hLc : Lc + 1 ≤ Z) (hLi : Li + 1 ≤ Z) (hA : 2 ^ Lr * 2 ^ Li < 2 ^ Z)
    (hB : 2 ^ Lc * n < 2 ^ Z)
    (hT : ∀ a l b k, a < 2 ^ Lr → l < 2 ^ Lc → b < 2 ^ Li → k < n → (TR a l b k).cost ≤ ct)
    (hg : ∀ r, r < 2 ^ Lr * 2 ^ Li → (gR r).cost ≤ cg)
    (hwd : ∀ r, r < 2 ^ Lc * n → (wdR r).cost ≤ cw) :
    (readMapR Lr Lc Li n TR gR wdR aux).cost ≤ (6 * Z + 3) * cB Z +
      ((2 ^ Lr * 2 ^ Li + 2 ^ Lc * n) * cB Z + 2 ^ Lr * 2 ^ Li * (2 * Z + 1) +
        2 ^ Lr * 2 ^ Li * (2 ^ Lc * n * (Z * (2 * (4 * cB Z + ct) + 3) + cw + 2) +
          (2 * (2 ^ Lc * n) + 4) * (cg + 5) + Z * (4 * (2 ^ Lc * n) + 8) + 1)) := by
  simp only [readMapR, cost_bind, mulC_cost, pow2C_val, mulC_val]
  have h2 : 2 < 2 ^ Z := by
    have : 2 ^ 2 ≤ 2 ^ Z := Nat.pow_le_pow_right (by norm_num) hZ
    omega
  have hpr : 2 ^ Lr < 2 ^ Z := Nat.pow_lt_pow_right (by norm_num) (by omega)
  have hpc : 2 ^ Lc < 2 ^ Z := Nat.pow_lt_pow_right (by norm_num) (by omega)
  have hpi : 2 ^ Li < 2 ^ Z := Nat.pow_lt_pow_right (by norm_num) (by omega)
  have hn : n < 2 ^ Z := lt_of_le_of_lt (Nat.le_mul_of_pos_left n (Nat.two_pow_pos Lc)) hB
  have c1 := pow2C_cost_le Lr
  have c2 := pow2C_cost_le Lc
  have c3 := pow2C_cost_le Li
  have d1 : Lr * cB (Lr + 1) ≤ Z * cB Z := Nat.mul_le_mul (by omega) (cB_mono hLr)
  have d2 : Lc * cB (Lc + 1) ≤ Z * cB Z := Nat.mul_le_mul (by omega) (cB_mono hLc)
  have d3 : Li * cB (Li + 1) ≤ Z * cB Z := Nat.mul_le_mul (by omega) (cB_mono hLi)
  have c4 := cN_le_cB hpr hpi
  have c5 := cN_le_cB hpc hn
  have c6 := blockLenC_cost_le h2 hB
  rw [blockLenC_val]
  have c7 := xorMapR_blockLen_cost_le (Z := Z) (2 ^ Lr * 2 ^ Li) (2 ^ Lc * n)
    (readMatR n (2 ^ Li) TR) gR wdR aux (cb := 4 * cB Z + ct) (cx := cg) (cy := cw) (by omega)
    hA hB (fun i j hi hj => readMatR_cost_le n (2 ^ Li) TR i j (lt_trans hi hB) (lt_trans hj hA)
      hn hpi (hT _ _ _ _ (div_lt_of_lt_mul' hj) (div_lt_of_lt_mul' hi) (mod_lt_of_lt_mul' hj)
        (mod_lt_of_lt_mul' hi))) hg hwd
  have e : (6 * Z + 3) * cB Z = 3 * (Z * cB Z) + 2 * cB Z + (3 * Z + 1) * cB Z := by ring
  omega

/-- **The counted selection of the column word** (`Ext.selLayer`): for the pair `(l, k)` of rank
`r` (column rank `r / n`, bit `r % n`) the Toffoli gate `C l ∧ wd (l, k) → tg k`. -/
def selLayerR (Lc n : ℕ) (CR wdR tgR : ℕ → Cnt ℕ) : Cnt (List (Gate ℕ)) := do
  let pLc ← pow2C Lc
  pairTofR pLc n fun l k r => do
    let x ← CR l
    let y ← wdR r
    let t ← tgR k
    pure (Gate.toffoli x y t)

/-- The selection of the column word relabelled by `f`. -/
theorem selLayerR_val (f : ι → ℕ) (C : Bits (Fin Lc) → ι) (wd : Bits (Fin Lc) × Fin n → ι)
    (tg : Fin n → ι) (CR wdR tgR : ℕ → Cnt ℕ) (hC : ∀ l, (CR (Rk.rk l)).val = f (C l))
    (hwd : ∀ q, (wdR (Rk.rk q)).val = f (wd q)) (htg : ∀ k : Fin n, (tgR k).val = f (tg k)) :
    (selLayerR Lc n CR wdR tgR).val = (Ext.selLayer C wd tg).map (Gate.map f) := by
  simp only [selLayerR, val_bind, pow2C_val]
  have h := pairTofR_val (α := Bits (Fin Lc)) (β := Fin n) fun l k r => do
    let x ← CR l
    let y ← wdR r
    let t ← tgR k
    pure (Gate.toffoli x y t)
  simp only [card_bits, Rk.card_fin] at h
  rw [h, Ext.selLayer, Ext.tofList, List.map_map]
  refine List.map_congr_left fun p _ => ?_
  simp [hC, hwd, htg, Gate.map]

lemma length_selLayerR (Lc n : ℕ) (CR wdR tgR : ℕ → Cnt ℕ) :
    (selLayerR Lc n CR wdR tgR).val.length = 2 ^ Lc * n := by
  simp [selLayerR, length_pairTofR, pow2C_val]

/-- The cost of the selection of the column word. -/
theorem selLayerR_cost_le {Z : ℕ} (Lc n : ℕ) (CR wdR tgR : ℕ → Cnt ℕ) {cc cw ctg : ℕ}
    (hLc : Lc + 1 ≤ Z) (hB : 2 ^ Lc * n < 2 ^ Z)
    (hC : ∀ l, l < 2 ^ Lc → (CR l).cost ≤ cc) (hwd : ∀ r, r < 2 ^ Lc * n → (wdR r).cost ≤ cw)
    (htg : ∀ k, k < n → (tgR k).cost ≤ ctg) :
    (selLayerR Lc n CR wdR tgR).cost ≤
      (Lc + 1) * cB Z + 2 ^ Lc * n * (3 * cB Z + cc + cw + ctg + 1) := by
  simp only [selLayerR, cost_bind, pow2C_val]
  have hpc : 2 ^ Lc < 2 ^ Z := Nat.pow_lt_pow_right (by norm_num) (by omega)
  have hn : n < 2 ^ Z := lt_of_le_of_lt (Nat.le_mul_of_pos_left n (Nat.two_pow_pos Lc)) hB
  have c1 := pow2C_cost_le Lc
  have d1 : Lc * cB (Lc + 1) ≤ Lc * cB Z := Nat.mul_le_mul_left _ (cB_mono hLc)
  have c2 := pairTofR_cost_le (Z := Z) (2 ^ Lc) n (fun l k r => do
    let x ← CR l
    let y ← wdR r
    let t ← tgR k
    pure (Gate.toffoli x y t)) (cg := cc + cw + ctg) hpc hn hB fun r hr => by
      simp only [cost_bind, cost_pure, add_zero]
      have e1 := hC _ (div_lt_of_lt_mul' hr)
      have e2 := hwd r hr
      have e3 := htg _ (mod_lt_of_lt_mul' hr)
      omega
  have e : (Lc + 1) * cB Z = Lc * cB Z + cB Z := by ring
  have e' : 2 ^ Lc * n * (3 * cB Z + (cc + cw + ctg) + 1) =
      2 ^ Lc * n * (3 * cB Z + cc + cw + ctg + 1) := by ring
  omega

/-- **The counted table read under an external label** (`Ext.extRead`, Eq. (222)): the column
words, the selection of the word of the column into the target `tgR`, and the column words
again (the same list). -/
def extReadR (Lr Lc Li n : ℕ) (TR : ℕ → ℕ → ℕ → ℕ → Cnt Bool) (gR CR wdR : ℕ → Cnt ℕ) (aux : ℕ)
    (tgR : ℕ → Cnt ℕ) : Cnt (List (Gate ℕ)) := do
  let m ← readMapR Lr Lc Li n TR gR wdR aux
  let s ← selLayerR Lc n CR wdR tgR
  let ms ← appendC m s
  appendC ms m

/-- **The table read relabelled by `f`.** -/
theorem extReadR_val (f : ι → ℕ) (T : Bits (Fin Lr) → Bits (Fin Lc) → Bits (Fin Li) → Bits (Fin n))
    (g : Bits (Fin Lr) × Bits (Fin Li) → ι) (C : Bits (Fin Lc) → ι)
    (wd : Bits (Fin Lc) × Fin n → ι) (aux : ι) (tg : Fin n → ι)
    (TR : ℕ → ℕ → ℕ → ℕ → Cnt Bool) (gR CR wdR tgR : ℕ → Cnt ℕ)
    (hT : ∀ a l b (k : Fin n), (TR (Rk.rk a) (Rk.rk l) (Rk.rk b) k).val = T a l b k)
    (hg : ∀ p, (gR (Rk.rk p)).val = f (g p)) (hC : ∀ l, (CR (Rk.rk l)).val = f (C l))
    (hwd : ∀ q, (wdR (Rk.rk q)).val = f (wd q)) (htg : ∀ k : Fin n, (tgR k).val = f (tg k)) :
    (extReadR Lr Lc Li n TR gR CR wdR (f aux) tgR).val =
      (Ext.extRead T g C wd aux tg).map (Gate.map f) := by
  simp only [extReadR, val_bind, appendC_val, Ext.extRead, List.map_append]
  rw [readMapR_val f T g wd aux TR gR wdR hT hg hwd, selLayerR_val f C wd tg CR wdR tgR hC hwd htg]

lemma length_extReadR_le (Lr Lc Li n : ℕ) (TR : ℕ → ℕ → ℕ → ℕ → Cnt Bool)
    (gR CR wdR : ℕ → Cnt ℕ) (aux : ℕ) (tgR : ℕ → Cnt ℕ) :
    (extReadR Lr Lc Li n TR gR CR wdR aux tgR).val.length ≤
      6 * (2 ^ Lr * 2 ^ Li * (2 ^ Lc * n)) + 2 ^ Lc * n := by
  simp only [extReadR, val_bind, appendC_val, List.length_append, length_selLayerR]
  have := length_readMapR Lr Lc Li n TR gR wdR aux
  omega

/-- **The cost of the table read**: the column words once (the list is reused), the selection and
the two concatenations. -/
theorem extReadR_cost_le {Z : ℕ} (Lr Lc Li n : ℕ) (TR : ℕ → ℕ → ℕ → ℕ → Cnt Bool)
    (gR CR wdR : ℕ → Cnt ℕ) (aux : ℕ) (tgR : ℕ → Cnt ℕ) {ct cg cc cw ctg : ℕ} (hZ : 2 ≤ Z)
    (hLr : Lr + 1 ≤ Z) (hLc : Lc + 1 ≤ Z) (hLi : Li + 1 ≤ Z) (hA : 2 ^ Lr * 2 ^ Li < 2 ^ Z)
    (hB : 2 ^ Lc * n < 2 ^ Z)
    (hT : ∀ a l b k, a < 2 ^ Lr → l < 2 ^ Lc → b < 2 ^ Li → k < n → (TR a l b k).cost ≤ ct)
    (hg : ∀ r, r < 2 ^ Lr * 2 ^ Li → (gR r).cost ≤ cg) (hC : ∀ l, l < 2 ^ Lc → (CR l).cost ≤ cc)
    (hwd : ∀ r, r < 2 ^ Lc * n → (wdR r).cost ≤ cw) (htg : ∀ k, k < n → (tgR k).cost ≤ ctg) :
    (extReadR Lr Lc Li n TR gR CR wdR aux tgR).cost ≤ (6 * Z + 3) * cB Z +
      ((2 ^ Lr * 2 ^ Li + 2 ^ Lc * n) * cB Z + 2 ^ Lr * 2 ^ Li * (2 * Z + 1) +
        2 ^ Lr * 2 ^ Li * (2 ^ Lc * n * (Z * (2 * (4 * cB Z + ct) + 3) + cw + 2) +
          (2 * (2 ^ Lc * n) + 4) * (cg + 5) + Z * (4 * (2 ^ Lc * n) + 8) + 1)) +
      ((Lc + 1) * cB Z + 2 ^ Lc * n * (3 * cB Z + cc + cw + ctg + 1)) +
      (6 * (2 ^ Lr * 2 ^ Li * (2 ^ Lc * n)) + 2 ^ Lc * n + 2) := by
  simp only [extReadR, cost_bind, appendC_cost, appendC_val, List.length_append,
    length_selLayerR]
  have h1 := readMapR_cost_le Lr Lc Li n TR gR wdR aux hZ hLr hLc hLi hA hB hT hg hwd
  have h2 := selLayerR_cost_le Lc n CR wdR tgR hLc hB hC hwd htg
  have h3 := length_readMapR Lr Lc Li n TR gR wdR aux
  omega

end Read

/-! ### Correction words (Eq. (161)) -/

section Corr

variable {ι : Type*} {Lr Lc Li : ℕ}

/-- **A counted exclusive-or** of a counted bit family over a list of indices: one operation
per entry. -/
def xorListC (bR : ℕ → Cnt Bool) : List ℕ → Cnt Bool
  | [] => pure false
  | i :: is => do
    let b ← bR i
    let r ← xorListC bR is
    tick 1
    pure (xor b r)

/-- **The counted exclusive-or over `0, …, m − 1`.** -/
def xorRangeC (m : ℕ) (bR : ℕ → Cnt Bool) : Cnt Bool := do
  let is ← Gen.rangeC m
  xorListC bR is

lemma bv_xorListC (bR : ℕ → Cnt Bool) :
    ∀ l : List ℕ, bv (xorListC bR l).val = (l.map fun i => bv (bR i).val).sum
  | [] => rfl
  | i :: l => by
    simp only [xorListC, val_bind, val_pure, bv_xor, bv_xorListC bR l, List.map_cons,
      List.sum_cons]

lemma bv_xorRangeC (m : ℕ) (bR : ℕ → Cnt Bool) :
    bv (xorRangeC m bR).val = ∑ j : Fin m, bv (bR j).val := by
  simp only [xorRangeC, val_bind, rangeC_val', bv_xorListC]
  rw [Fin.sum_univ_eq_sum_range (fun j => bv (bR j).val), ← List.sum_toFinset _ List.nodup_range,
    List.toFinset_range]

lemma xorListC_cost (bR : ℕ → Cnt Bool) :
    ∀ l : List ℕ, (xorListC bR l).cost = (l.map fun i => (bR i).cost).sum + l.length
  | [] => rfl
  | i :: l => by
    simp only [xorListC, cost_bind, cost_tick, cost_pure, xorListC_cost bR l, List.map_cons,
      List.sum_cons, List.length_cons]
    ring

lemma xorRangeC_cost_le {Z : ℕ} (m : ℕ) (bR : ℕ → Cnt Bool) {cb : ℕ} (hm : m < 2 ^ Z)
    (hb : ∀ j, j < m → (bR j).cost ≤ cb) : (xorRangeC m bR).cost ≤ m * (cB Z + cb + 1) := by
  simp only [xorRangeC, cost_bind, xorListC_cost, rangeC_val', List.length_range]
  have h1 := rangeC_cost_le' hm
  have h2 := List.sum_le_card_nsmul ((List.range m).map fun i => (bR i).cost) cb (fun x hx => by
    obtain ⟨j, hj, rfl⟩ := List.mem_map.1 hx
    exact hb j (List.mem_range.1 hj))
  simp only [List.length_map, List.length_range, smul_eq_mul] at h2
  have e : m * (cB Z + cb + 1) = m * cB Z + m * cb + m := by ring
  omega

lemma decide_bv_eq_one (b : Bool) : decide (bv b = 1) = b := by
  cases b <;> decide

/-- **The counted correction word** (`Ext.corrTab`) of the outcome `sR` as a data family on the
ranks of the row `a`, the column `l`, the internal label `b` and the bit `k ≤ m`: for `k < m` the
bit `k` of `(Q + Qᵀ) s`, for `k = m` the scalar bit `sᵀ Q s`. The matrices are a counted family
`QR a l b i j` (`decide (Q a l b i j = 1)`). -/
def corrTabR (m : ℕ) (QR : ℕ → ℕ → ℕ → ℕ → ℕ → Cnt Bool) (sR : ℕ → Cnt Bool)
    (a l b k : ℕ) : Cnt Bool := do
  let c ← ltC k m
  if c then
    xorRangeC m fun j => do
      let q₁ ← QR a l b k j
      let q₂ ← QR a l b j k
      let s ← sR j
      pure (xor q₁ q₂ && s)
  else
    xorRangeC m fun i => do
      let si ← sR i
      let row ← xorRangeC m fun j => do
        let q ← QR a l b i j
        let sj ← sR j
        pure (q && sj)
      pure (si && row)

/-- The counted correction word is the correction word. -/
theorem corrTabR_val {m : ℕ}
    (Q : Bits (Fin Lr) → Bits (Fin Lc) → Bits (Fin Li) → Matrix (Fin m) (Fin m) (ZMod 2))
    (s : Bits (Fin m)) (QR : ℕ → ℕ → ℕ → ℕ → ℕ → Cnt Bool) (sR : ℕ → Cnt Bool)
    (hQ : ∀ a l b (i j : Fin m),
      (QR (Rk.rk a) (Rk.rk l) (Rk.rk b) i j).val = decide (Q a l b i j = 1))
    (hs : ∀ j : Fin m, (sR j).val = s j) (a : Bits (Fin Lr)) (l : Bits (Fin Lc))
    (b : Bits (Fin Li)) (k : Fin (m + 1)) :
    (corrTabR m QR sR (Rk.rk a) (Rk.rk l) (Rk.rk b) k).val = Ext.corrTab Q s a l b k := by
  induction k using Fin.addCases with
  | left k =>
    have hk : ((Fin.castAdd 1 k : Fin (m + 1)) : ℕ) < m := by simp
    simp only [corrTabR, val_bind, ltC_val, hk, decide_true, if_true, Ext.corrTab,
      Fin.append_left, matVecBits]
    rw [← decide_bv_eq_one (xorRangeC _ _).val, bv_xorRangeC]
    congr 1
    refine congrArg (· = 1) (Finset.sum_congr rfl fun j _ => ?_)
    simp only [val_bind, val_pure, Fin.val_castAdd]
    rw [show (k : ℕ) = ((k : Fin m) : ℕ) from rfl, hQ, hQ, hs, bv_and, bv_xor,
      bv_decide_eq_one, bv_decide_eq_one]
    simp [Matrix.add_apply, Matrix.transpose_apply]
  | right k =>
    have hk : ¬(((Fin.natAdd m k : Fin (m + 1)) : ℕ) < m) := by simp
    simp only [corrTabR, val_bind, ltC_val, hk, decide_false, Bool.false_eq_true, if_false,
      Ext.corrTab, Fin.append_right, zquad, Circ.zbil]
    rw [← decide_bv_eq_one (xorRangeC _ _).val, bv_xorRangeC]
    congr 1
    refine congrArg (· = 1) (Finset.sum_congr rfl fun i _ => ?_)
    simp only [val_bind, val_pure, bv_and, bv_xorRangeC, hs, hQ, bv_decide_eq_one,
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    ring

/-- The cost of a bit of the counted correction word: at most `m² (cq + 2 cs + cB Z + 1)` and the
two loops. -/
theorem corrTabR_cost_le {Z : ℕ} (m : ℕ) (QR : ℕ → ℕ → ℕ → ℕ → ℕ → Cnt Bool)
    (sR : ℕ → Cnt Bool) (a l b k : ℕ) {cq cs : ℕ} (hm : m < 2 ^ Z) (hk : k < 2 ^ Z)
    (hQ : ∀ i j, i < m → j < m → (QR a l b i j).cost ≤ cq) (hs : ∀ j, j < m → (sR j).cost ≤ cs) :
    (corrTabR m QR sR a l b k).cost ≤ cB Z + m * (cB Z + m * (cB Z + cq + cs + 1) + cs + 2 * cq +
      cs + 1) := by
  have h0 := cN_le_cB hk hm
  by_cases hkm : k < m
  · simp only [corrTabR, cost_bind, ltC_cost, ltC_val, hkm, decide_true, if_true]
    have h := xorRangeC_cost_le (Z := Z) m (fun j => do
      let q₁ ← QR a l b k j
      let q₂ ← QR a l b j k
      let s ← sR j
      pure (xor q₁ q₂ && s)) (cb := 2 * cq + cs) hm fun j hj => by
        simp only [cost_bind, cost_pure, add_zero]
        have := hQ k j hkm hj
        have := hQ j k hj hkm
        have := hs j hj
        omega
    have e : m * (cB Z + m * (cB Z + cq + cs + 1) + cs + 2 * cq + cs + 1) =
        m * (cB Z + (2 * cq + cs) + 1) + m * (m * (cB Z + cq + cs + 1) + cs) := by ring
    omega
  · simp only [corrTabR, cost_bind, ltC_cost, ltC_val, hkm, decide_false, Bool.false_eq_true,
      if_false]
    have h := xorRangeC_cost_le (Z := Z) m (fun i => do
      let si ← sR i
      let row ← xorRangeC m fun j => do
        let q ← QR a l b i j
        let sj ← sR j
        pure (q && sj)
      pure (si && row)) (cb := cs + m * (cB Z + (cq + cs) + 1)) hm fun i hi => by
        simp only [cost_bind, cost_pure, add_zero]
        have h1 := hs i hi
        have h2 := xorRangeC_cost_le (Z := Z) m (fun j => do
          let q ← QR a l b i j
          let sj ← sR j
          pure (q && sj)) (cb := cq + cs) hm fun j hj => by
            simp only [cost_bind, cost_pure, add_zero]
            have := hQ i j hi hj
            have := hs j hj
            omega
        omega
    have e : m * (cB Z + m * (cB Z + cq + cs + 1) + cs + 2 * cq + cs + 1) =
        m * (cB Z + (cs + m * (cB Z + (cq + cs) + 1)) + 1) + m * (2 * cq + cs) := by ring
    omega

/-- **The counted target of the correction word**: the word register `cR` (`k < m`) followed by
the scalar wire `c₀` (`Fin.append c fun _ => c₀`). -/
def appendWR (m : ℕ) (cR : ℕ → Cnt ℕ) (c₀ k : ℕ) : Cnt ℕ := do
  let b ← ltC k m
  if b then cR k else pure c₀

lemma appendWR_val (f : ι → ℕ) {m : ℕ} (c : Fin m → ι) (c₀ : ι) (cR : ℕ → Cnt ℕ)
    (hc : ∀ i : Fin m, (cR i).val = f (c i)) (k : Fin (m + 1)) :
    (appendWR m cR (f c₀) k).val = f (Fin.append c (fun _ : Fin 1 => c₀) k) := by
  induction k using Fin.addCases with
  | left k =>
    have hk : ((Fin.castAdd 1 k : Fin (m + 1)) : ℕ) < m := by simp
    simp only [appendWR, val_bind, ltC_val, hk, decide_true, if_true, Fin.append_left]
    exact hc k
  | right k =>
    have hk : ¬(((Fin.natAdd m k : Fin (m + 1)) : ℕ) < m) := by simp
    simp only [appendWR, val_bind, ltC_val, hk, decide_false, Bool.false_eq_true, if_false,
      Fin.append_right, val_pure]

lemma appendWR_cost_le {Z : ℕ} (m : ℕ) (cR : ℕ → Cnt ℕ) (c₀ k : ℕ) {cc : ℕ} (hm : m < 2 ^ Z)
    (hk : k < 2 ^ Z) (hc : ∀ i, i < m → (cR i).cost ≤ cc) :
    (appendWR m cR c₀ k).cost ≤ cB Z + cc := by
  have h0 := cN_le_cB hk hm
  by_cases hkm : k < m
  · simp only [appendWR, cost_bind, ltC_cost, ltC_val, hkm, decide_true, if_true]
    have := hc k hkm
    omega
  · simp only [appendWR, cost_bind, ltC_cost, ltC_val, hkm, decide_false, Bool.false_eq_true,
      if_false, cost_pure]
    omega

/-- **The counted loader of the correction word** (`Ext.corrLoad`) of the outcome `sR`: the
table read of the counted correction words into the word register `cR` followed by the scalar
wire `c₀`. -/
def corrLoadR (Lr Lc Li m : ℕ) (QR : ℕ → ℕ → ℕ → ℕ → ℕ → Cnt Bool) (gR CR wdR : ℕ → Cnt ℕ)
    (aux : ℕ) (cR : ℕ → Cnt ℕ) (c₀ : ℕ) (sR : ℕ → Cnt Bool) : Cnt (List (Gate ℕ)) := do
  let m₁ ← addN m 1
  extReadR Lr Lc Li m₁ (corrTabR m QR sR) gR CR wdR aux (appendWR m cR c₀)

/-- **The loader of the correction word relabelled by `f`.** -/
theorem corrLoadR_val {ι : Type} (f : ι → ℕ) {m : ℕ}
    (Q : Bits (Fin Lr) → Bits (Fin Lc) → Bits (Fin Li) → Matrix (Fin m) (Fin m) (ZMod 2))
    (g : Bits (Fin Lr) × Bits (Fin Li) → ι) (C : Bits (Fin Lc) → ι)
    (wd : Bits (Fin Lc) × Fin (m + 1) → ι) (aux : ι) (c : Fin m → ι) (c₀ : ι) (s : Bits (Fin m))
    (QR : ℕ → ℕ → ℕ → ℕ → ℕ → Cnt Bool) (gR CR wdR cR : ℕ → Cnt ℕ) (sR : ℕ → Cnt Bool)
    (hQ : ∀ a l b (i j : Fin m),
      (QR (Rk.rk a) (Rk.rk l) (Rk.rk b) i j).val = decide (Q a l b i j = 1))
    (hs : ∀ j : Fin m, (sR j).val = s j)
    (hg : ∀ p, (gR (Rk.rk p)).val = f (g p)) (hC : ∀ l, (CR (Rk.rk l)).val = f (C l))
    (hwd : ∀ q, (wdR (Rk.rk q)).val = f (wd q)) (hc : ∀ i : Fin m, (cR i).val = f (c i)) :
    (corrLoadR Lr Lc Li m QR gR CR wdR (f aux) cR (f c₀) sR).val =
      (Ext.corrLoad Q g C wd aux c c₀ s).map (Gate.map f) := by
  simp only [corrLoadR, val_bind, addN_val, Ext.corrLoad]
  exact extReadR_val f (Ext.corrTab Q s) g C wd aux _ _ gR CR wdR _
    (fun a l b k => corrTabR_val Q s QR sR hQ hs a l b k) hg hC hwd
    (fun k => appendWR_val f c c₀ cR hc k)

/-- The cost of the loader of the correction word (`n = m + 1` word bits). -/
theorem corrLoadR_cost_le {Z : ℕ} (Lr Lc Li m : ℕ) (QR : ℕ → ℕ → ℕ → ℕ → ℕ → Cnt Bool)
    (gR CR wdR : ℕ → Cnt ℕ) (aux : ℕ) (cR : ℕ → Cnt ℕ) (c₀ : ℕ) (sR : ℕ → Cnt Bool)
    {cq cs cg cc cw cc' : ℕ} (hZ : 2 ≤ Z) (hLr : Lr + 1 ≤ Z) (hLc : Lc + 1 ≤ Z)
    (hLi : Li + 1 ≤ Z) (hA : 2 ^ Lr * 2 ^ Li < 2 ^ Z) (hB : 2 ^ Lc * (m + 1) < 2 ^ Z)
    (hQ : ∀ a l b i j, a < 2 ^ Lr → l < 2 ^ Lc → b < 2 ^ Li → i < m → j < m →
      (QR a l b i j).cost ≤ cq) (hs : ∀ j, j < m → (sR j).cost ≤ cs)
    (hg : ∀ r, r < 2 ^ Lr * 2 ^ Li → (gR r).cost ≤ cg) (hC : ∀ l, l < 2 ^ Lc → (CR l).cost ≤ cc)
    (hwd : ∀ r, r < 2 ^ Lc * (m + 1) → (wdR r).cost ≤ cw)
    (hc : ∀ i, i < m → (cR i).cost ≤ cc') :
    (corrLoadR Lr Lc Li m QR gR CR wdR aux cR c₀ sR).cost ≤ cB Z + ((6 * Z + 3) * cB Z +
      ((2 ^ Lr * 2 ^ Li + 2 ^ Lc * (m + 1)) * cB Z + 2 ^ Lr * 2 ^ Li * (2 * Z + 1) +
        2 ^ Lr * 2 ^ Li * (2 ^ Lc * (m + 1) * (Z * (2 * (4 * cB Z + (cB Z + m * (cB Z +
          m * (cB Z + cq + cs + 1) + cs + 2 * cq + cs + 1))) + 3) + cw + 2) +
          (2 * (2 ^ Lc * (m + 1)) + 4) * (cg + 5) + Z * (4 * (2 ^ Lc * (m + 1)) + 8) + 1)) +
      ((Lc + 1) * cB Z + 2 ^ Lc * (m + 1) * (3 * cB Z + cc + cw + (cB Z + cc') + 1)) +
      (6 * (2 ^ Lr * 2 ^ Li * (2 ^ Lc * (m + 1))) + 2 ^ Lc * (m + 1) + 2)) := by
  have hm1 : m + 1 < 2 ^ Z :=
    lt_of_le_of_lt (Nat.le_mul_of_pos_left (m + 1) (Nat.two_pow_pos Lc)) hB
  simp only [corrLoadR, cost_bind, addN_cost, addN_val]
  have h0 := cN_le_cB (show m < 2 ^ Z by omega) (show 1 < 2 ^ Z by omega)
  have h1 := extReadR_cost_le (Z := Z) Lr Lc Li (m + 1) (corrTabR m QR sR) gR CR wdR aux
    (appendWR m cR c₀) hZ hLr hLc hLi hA hB
    (fun a l b k ha hl hb hk => corrTabR_cost_le (Z := Z) m QR sR a l b k (by omega) (by omega)
      (fun i j hi hj => hQ a l b i j ha hl hb hi hj) hs) hg hC hwd
    (fun k hk => appendWR_cost_le (Z := Z) m cR c₀ k (by omega) (by omega) hc)
  omega

end Corr

/-! ### The root phase preparation (Eq. (220)) -/

section Root

variable {ι : Type*} {Lr Lc w : ℕ}

/-- **The counted copies of the first half of the resource** (`Ext.copyA`): for the pair `(a, k)`
of rank `r` the Toffoli gate `R (r / w) ∧ res (r % w) → A r`. -/
def copyAR (Lr w : ℕ) (RR resR AR : ℕ → Cnt ℕ) : Cnt (List (Gate ℕ)) := do
  let pLr ← pow2C Lr
  pairTofR pLr w fun a k r => do
    let x ← RR a
    let y ← resR k
    let t ← AR r
    pure (Gate.toffoli x y t)

/-- **The counted copies of the second half of the resource** (`Ext.copyB`): for the pair
`(l, k)` of rank `r` the Toffoli gate `C (r / w) ∧ res (w + r % w) → B r`. -/
def copyBR (Lc w : ℕ) (CR resR BR : ℕ → Cnt ℕ) : Cnt (List (Gate ℕ)) := do
  let pLc ← pow2C Lc
  pairTofR pLc w fun l k r => do
    let x ← CR l
    let k' ← addN w k
    let y ← resR k'
    let t ← BR r
    pure (Gate.toffoli x y t)

theorem copyAR_val (f : ι → ℕ) (R : Bits (Fin Lr) → ι) (res : Fin (w + w) → ι)
    (A : Bits (Fin Lr) × Fin w → ι) (RR resR AR : ℕ → Cnt ℕ)
    (hR : ∀ a, (RR (Rk.rk a)).val = f (R a)) (hres : ∀ k : Fin (w + w), (resR k).val = f (res k))
    (hA : ∀ p, (AR (Rk.rk p)).val = f (A p)) :
    (copyAR Lr w RR resR AR).val = (Ext.copyA R res A).map (Gate.map f) := by
  simp only [copyAR, val_bind, pow2C_val]
  have h := pairTofR_val (α := Bits (Fin Lr)) (β := Fin w) fun a k r => do
    let x ← RR a
    let y ← resR k
    let t ← AR r
    pure (Gate.toffoli x y t)
  simp only [card_bits, Rk.card_fin] at h
  rw [h, Ext.copyA, Ext.tofList, List.map_map]
  refine List.map_congr_left fun p _ => ?_
  have e := hres (Fin.castAdd w p.2)
  simp only [Fin.val_castAdd] at e
  simp [hR, e, hA, Gate.map]

theorem copyBR_val (f : ι → ℕ) (C : Bits (Fin Lc) → ι) (res : Fin (w + w) → ι)
    (B : Bits (Fin Lc) × Fin w → ι) (CR resR BR : ℕ → Cnt ℕ)
    (hC : ∀ l, (CR (Rk.rk l)).val = f (C l)) (hres : ∀ k : Fin (w + w), (resR k).val = f (res k))
    (hB : ∀ q, (BR (Rk.rk q)).val = f (B q)) :
    (copyBR Lc w CR resR BR).val = (Ext.copyB C res B).map (Gate.map f) := by
  simp only [copyBR, val_bind, pow2C_val]
  have h := pairTofR_val (α := Bits (Fin Lc)) (β := Fin w) fun l k r => do
    let x ← CR l
    let k' ← addN w k
    let y ← resR k'
    let t ← BR r
    pure (Gate.toffoli x y t)
  simp only [card_bits, Rk.card_fin] at h
  rw [h, Ext.copyB, Ext.tofList, List.map_map]
  refine List.map_congr_left fun q _ => ?_
  have e := hres (Fin.natAdd w q.2)
  simp only [Fin.val_natAdd] at e
  simp [hC, e, hB, Gate.map]

lemma length_copyAR (Lr w : ℕ) (RR resR AR : ℕ → Cnt ℕ) :
    (copyAR Lr w RR resR AR).val.length = 2 ^ Lr * w := by
  simp [copyAR, length_pairTofR, pow2C_val]

lemma length_copyBR (Lc w : ℕ) (CR resR BR : ℕ → Cnt ℕ) :
    (copyBR Lc w CR resR BR).val.length = 2 ^ Lc * w := by
  simp [copyBR, length_pairTofR, pow2C_val]

theorem copyAR_cost_le {Z : ℕ} (Lr w : ℕ) (RR resR AR : ℕ → Cnt ℕ) {cr cres ca : ℕ}
    (hLr : Lr + 1 ≤ Z) (hA : 2 ^ Lr * w < 2 ^ Z)
    (hR : ∀ a, a < 2 ^ Lr → (RR a).cost ≤ cr) (hres : ∀ k, k < w + w → (resR k).cost ≤ cres)
    (hAc : ∀ r, r < 2 ^ Lr * w → (AR r).cost ≤ ca) :
    (copyAR Lr w RR resR AR).cost ≤
      (Lr + 1) * cB Z + 2 ^ Lr * w * (3 * cB Z + cr + cres + ca + 1) := by
  simp only [copyAR, cost_bind, pow2C_val]
  have hp : 2 ^ Lr < 2 ^ Z := Nat.pow_lt_pow_right (by norm_num) (by omega)
  have hw : w < 2 ^ Z := lt_of_le_of_lt (Nat.le_mul_of_pos_left w (Nat.two_pow_pos Lr)) hA
  have c1 := pow2C_cost_le Lr
  have d1 : Lr * cB (Lr + 1) ≤ Lr * cB Z := Nat.mul_le_mul_left _ (cB_mono hLr)
  have c2 := pairTofR_cost_le (Z := Z) (2 ^ Lr) w (fun a k r => do
    let x ← RR a
    let y ← resR k
    let t ← AR r
    pure (Gate.toffoli x y t)) (cg := cr + cres + ca) hp hw hA fun r hr => by
      simp only [cost_bind, cost_pure, add_zero]
      have e1 := hR _ (div_lt_of_lt_mul' hr)
      have e2 := hres (r % w) (by have := mod_lt_of_lt_mul' hr; omega)
      have e3 := hAc r hr
      omega
  have e : (Lr + 1) * cB Z = Lr * cB Z + cB Z := by ring
  have e' : 2 ^ Lr * w * (3 * cB Z + (cr + cres + ca) + 1) =
      2 ^ Lr * w * (3 * cB Z + cr + cres + ca + 1) := by ring
  omega

theorem copyBR_cost_le {Z : ℕ} (Lc w : ℕ) (CR resR BR : ℕ → Cnt ℕ) {cc cres cb : ℕ}
    (hLc : Lc + 1 ≤ Z) (hB : 2 ^ Lc * w < 2 ^ Z) (hww : w + w < 2 ^ Z)
    (hC : ∀ l, l < 2 ^ Lc → (CR l).cost ≤ cc) (hres : ∀ k, k < w + w → (resR k).cost ≤ cres)
    (hBc : ∀ r, r < 2 ^ Lc * w → (BR r).cost ≤ cb) :
    (copyBR Lc w CR resR BR).cost ≤
      (Lc + 1) * cB Z + 2 ^ Lc * w * (4 * cB Z + cc + cres + cb + 1) := by
  simp only [copyBR, cost_bind, pow2C_val]
  have hp : 2 ^ Lc < 2 ^ Z := Nat.pow_lt_pow_right (by norm_num) (by omega)
  have hw : w < 2 ^ Z := by omega
  have c1 := pow2C_cost_le Lc
  have d1 : Lc * cB (Lc + 1) ≤ Lc * cB Z := Nat.mul_le_mul_left _ (cB_mono hLc)
  have c2 := pairTofR_cost_le (Z := Z) (2 ^ Lc) w (fun l k r => do
    let x ← CR l
    let k' ← addN w k
    let y ← resR k'
    let t ← BR r
    pure (Gate.toffoli x y t)) (cg := cB Z + cc + cres + cb) hp hw hB fun r hr => by
      simp only [cost_bind, cost_pure, add_zero, addN_val, addN_cost]
      have hk := mod_lt_of_lt_mul' hr
      have e0 := cN_le_cB hw (show r % w < 2 ^ Z by omega)
      have e1 := hC _ (div_lt_of_lt_mul' hr)
      have e2 := hres (w + r % w) (by omega)
      have e3 := hBc r hr
      omega
  have e : (Lc + 1) * cB Z = Lc * cB Z + cB Z := by ring
  have e' : 2 ^ Lc * w * (3 * cB Z + (cB Z + cc + cres + cb) + 1) =
      2 ^ Lc * w * (4 * cB Z + cc + cres + cb + 1) := by ring
  omega

/-- **The counted controlled copies** (`Ext.rootCopies`). -/
def rootCopiesR (Lr Lc w : ℕ) (RR CR resR AR BR : ℕ → Cnt ℕ) : Cnt (List (Gate ℕ)) := do
  let a ← copyAR Lr w RR resR AR
  let b ← copyBR Lc w CR resR BR
  appendC a b

theorem rootCopiesR_val (f : ι → ℕ) (R : Bits (Fin Lr) → ι) (C : Bits (Fin Lc) → ι)
    (res : Fin (w + w) → ι) (A : Bits (Fin Lr) × Fin w → ι) (B : Bits (Fin Lc) × Fin w → ι)
    (RR CR resR AR BR : ℕ → Cnt ℕ)
    (hR : ∀ a, (RR (Rk.rk a)).val = f (R a)) (hC : ∀ l, (CR (Rk.rk l)).val = f (C l))
    (hres : ∀ k : Fin (w + w), (resR k).val = f (res k))
    (hA : ∀ p, (AR (Rk.rk p)).val = f (A p)) (hB : ∀ q, (BR (Rk.rk q)).val = f (B q)) :
    (rootCopiesR Lr Lc w RR CR resR AR BR).val =
      (Ext.rootCopies R C res A B).map (Gate.map f) := by
  simp only [rootCopiesR, val_bind, appendC_val, Ext.rootCopies, List.map_append]
  rw [copyAR_val f R res A RR resR AR hR hres hA, copyBR_val f C res B CR resR BR hC hres hB]

lemma length_rootCopiesR (Lr Lc w : ℕ) (RR CR resR AR BR : ℕ → Cnt ℕ) :
    (rootCopiesR Lr Lc w RR CR resR AR BR).val.length = 2 ^ Lr * w + 2 ^ Lc * w := by
  simp [rootCopiesR, length_copyAR, length_copyBR]

theorem rootCopiesR_cost_le {Z : ℕ} (Lr Lc w : ℕ) (RR CR resR AR BR : ℕ → Cnt ℕ)
    {cr cc cres ca cb : ℕ} (hLr : Lr + 1 ≤ Z) (hLc : Lc + 1 ≤ Z) (hA : 2 ^ Lr * w < 2 ^ Z)
    (hB : 2 ^ Lc * w < 2 ^ Z) (hww : w + w < 2 ^ Z)
    (hR : ∀ a, a < 2 ^ Lr → (RR a).cost ≤ cr) (hC : ∀ l, l < 2 ^ Lc → (CR l).cost ≤ cc)
    (hres : ∀ k, k < w + w → (resR k).cost ≤ cres)
    (hAc : ∀ r, r < 2 ^ Lr * w → (AR r).cost ≤ ca) (hBc : ∀ r, r < 2 ^ Lc * w → (BR r).cost ≤ cb) :
    (rootCopiesR Lr Lc w RR CR resR AR BR).cost ≤
      (Lr + 1) * cB Z + 2 ^ Lr * w * (3 * cB Z + cr + cres + ca + 1) +
        ((Lc + 1) * cB Z + 2 ^ Lc * w * (4 * cB Z + cc + cres + cb + 1)) + (2 ^ Lr * w + 1) := by
  simp only [rootCopiesR, cost_bind, appendC_cost, length_copyAR]
  have h1 := copyAR_cost_le Lr w RR resR AR hLr hA hR hres hAc
  have h2 := copyBR_cost_le Lc w CR resR BR hLc hB hww hC hres hBc
  omega

/-- **The counted block matrix of the root map** (`Ext.rootMat`): entry `(i, j)` is entry
`(j % w, i % w)` of the matrix at row rank `j / w` and column rank `i / w`, from a counted family
`FR a l k k'` (`decide (F a l k k' = 1)`). -/
def rootMatR (w : ℕ) (FR : ℕ → ℕ → ℕ → ℕ → Cnt Bool) (i j : ℕ) : Cnt Bool := do
  let l ← divC i w
  let k' ← modC i w
  let a ← divC j w
  let k ← modC j w
  FR a l k k'

lemma rootMatR_val (Fm : Bits (Fin Lr) → Bits (Fin Lc) → Matrix (Fin w) (Fin w) (ZMod 2))
    (FR : ℕ → ℕ → ℕ → ℕ → Cnt Bool)
    (hF : ∀ a l (k k' : Fin w), (FR (Rk.rk a) (Rk.rk l) k k').val = decide (Fm a l k k' = 1))
    (i : Fin (2 ^ Lc * w)) (j : Fin (2 ^ Lr * w)) :
    (rootMatR w FR i j).val = Ext.rootMat Fm i j := by
  simp only [rootMatR, val_bind, divC_val, modC_val]
  have e1 : (i : ℕ) / w = Rk.rk (LeafCall.rIdx Lc w i).1 := by
    rw [← rk_rIdx Lc w i]; exact rk_pair_div _
  have e2 : (i : ℕ) % w = (LeafCall.rIdx Lc w i).2 := by
    rw [← rk_rIdx Lc w i]; exact rk_pair_mod _
  have e3 : (j : ℕ) / w = Rk.rk (LeafCall.rIdx Lr w j).1 := by
    rw [← rk_rIdx Lr w j]; exact rk_pair_div _
  have e4 : (j : ℕ) % w = (LeafCall.rIdx Lr w j).2 := by
    rw [← rk_rIdx Lr w j]; exact rk_pair_mod _
  rw [e1, e2, e3, e4, hF]
  rfl

/-- **The counted root linear map** (`Ext.rootMap`): `B ⊕= M A` with block length
`Gray.blockLen (2^{L_c} w)`. -/
def rootMapR (Lr Lc w : ℕ) (FR : ℕ → ℕ → ℕ → ℕ → Cnt Bool) (AR BR : ℕ → Cnt ℕ) (aux : ℕ) :
    Cnt (List (Gate ℕ)) := do
  let pLr ← pow2C Lr
  let pLc ← pow2C Lc
  let na ← mulC pLr w
  let nb ← mulC pLc w
  let r ← blockLenC nb
  Gray.xorMapR r na nb (rootMatR w FR) AR BR aux

theorem rootMapR_val (f : ι → ℕ)
    (Fm : Bits (Fin Lr) → Bits (Fin Lc) → Matrix (Fin w) (Fin w) (ZMod 2))
    (A : Bits (Fin Lr) × Fin w → ι) (B : Bits (Fin Lc) × Fin w → ι) (aux : ι)
    (FR : ℕ → ℕ → ℕ → ℕ → Cnt Bool) (AR BR : ℕ → Cnt ℕ)
    (hF : ∀ a l (k k' : Fin w), (FR (Rk.rk a) (Rk.rk l) k k').val = decide (Fm a l k k' = 1))
    (hA : ∀ p, (AR (Rk.rk p)).val = f (A p)) (hB : ∀ q, (BR (Rk.rk q)).val = f (B q)) :
    (rootMapR Lr Lc w FR AR BR (f aux)).val = (Ext.rootMap Fm A B aux).map (Gate.map f) := by
  simp only [rootMapR, val_bind, pow2C_val, mulC_val, blockLenC_val]
  exact Gray.xorMapR_val f _ (Ext.rootMat Fm) (A ∘ LeafCall.rIdx Lr w) (B ∘ LeafCall.rIdx Lc w)
    aux _ AR BR (fun i j => rootMatR_val Fm FR hF i j)
    (fun j => by have := hA (LeafCall.rIdx Lr w j); rwa [rk_rIdx] at this)
    (fun i => by have := hB (LeafCall.rIdx Lc w i); rwa [rk_rIdx] at this)

lemma length_rootMapR (Lr Lc w : ℕ) (FR : ℕ → ℕ → ℕ → ℕ → Cnt Bool) (AR BR : ℕ → Cnt ℕ)
    (aux : ℕ) : (rootMapR Lr Lc w FR AR BR aux).val.length ≤ 3 * (2 ^ Lr * w * (2 ^ Lc * w)) := by
  simp only [rootMapR, val_bind, pow2C_val, mulC_val, blockLenC_val]
  exact length_xorMapR_blockLen_le _ _ _ _ _ _

/-- The cost of the root linear map, for `A = 2^{L_r} w` inputs and `B = 2^{L_c} w` outputs
below `2^Z`. -/
theorem rootMapR_cost_le {Z : ℕ} (Lr Lc w : ℕ) (FR : ℕ → ℕ → ℕ → ℕ → Cnt Bool)
    (AR BR : ℕ → Cnt ℕ) (aux : ℕ) {cf ca cb : ℕ} (hZ : 2 ≤ Z) (hLr : Lr + 1 ≤ Z)
    (hLc : Lc + 1 ≤ Z) (hA : 2 ^ Lr * w < 2 ^ Z) (hB : 2 ^ Lc * w < 2 ^ Z)
    (hF : ∀ a l k k', a < 2 ^ Lr → l < 2 ^ Lc → k < w → k' < w → (FR a l k k').cost ≤ cf)
    (hAc : ∀ r, r < 2 ^ Lr * w → (AR r).cost ≤ ca) (hBc : ∀ r, r < 2 ^ Lc * w → (BR r).cost ≤ cb) :
    (rootMapR Lr Lc w FR AR BR aux).cost ≤ (5 * Z + 3) * cB Z +
      ((2 ^ Lr * w + 2 ^ Lc * w) * cB Z + 2 ^ Lr * w * (2 * Z + 1) +
        2 ^ Lr * w * (2 ^ Lc * w * (Z * (2 * (4 * cB Z + cf) + 3) + cb + 2) +
          (2 * (2 ^ Lc * w) + 4) * (ca + 5) + Z * (4 * (2 ^ Lc * w) + 8) + 1)) := by
  simp only [rootMapR, cost_bind, mulC_cost, pow2C_val, mulC_val]
  have h2 : 2 < 2 ^ Z := by
    have : 2 ^ 2 ≤ 2 ^ Z := Nat.pow_le_pow_right (by norm_num) hZ
    omega
  have hpr : 2 ^ Lr < 2 ^ Z := Nat.pow_lt_pow_right (by norm_num) (by omega)
  have hpc : 2 ^ Lc < 2 ^ Z := Nat.pow_lt_pow_right (by norm_num) (by omega)
  have hw : w < 2 ^ Z := lt_of_le_of_lt (Nat.le_mul_of_pos_left w (Nat.two_pow_pos Lc)) hB
  have c1 := pow2C_cost_le Lr
  have c2 := pow2C_cost_le Lc
  have d1 : Lr * cB (Lr + 1) ≤ Z * cB Z := Nat.mul_le_mul (by omega) (cB_mono hLr)
  have d2 : Lc * cB (Lc + 1) ≤ Z * cB Z := Nat.mul_le_mul (by omega) (cB_mono hLc)
  have c4 := cN_le_cB hpr hw
  have c5 := cN_le_cB hpc hw
  have c6 := blockLenC_cost_le h2 hB
  rw [blockLenC_val]
  have c7 := xorMapR_blockLen_cost_le (Z := Z) (2 ^ Lr * w) (2 ^ Lc * w)
    (rootMatR w FR) AR BR aux (cb := 4 * cB Z + cf) (cx := ca) (cy := cb) (by omega)
    hA hB (fun i j hi hj => by
      simp only [rootMatR, cost_bind, divC_cost, modC_cost, divC_val, modC_val]
      have e1 := cN_le_cB (lt_trans hi hB) hw
      have e2 := cN_le_cB (lt_trans hj hA) hw
      have e3 := hF _ _ _ _ (div_lt_of_lt_mul' hj) (div_lt_of_lt_mul' hi) (mod_lt_of_lt_mul' hj)
        (mod_lt_of_lt_mul' hi)
      omega) hAc hBc
  have e : (5 * Z + 3) * cB Z = 2 * (Z * cB Z) + 2 * cB Z + (3 * Z + 1) * cB Z := by ring
  omega

/-- **The counted root phase preparation** (`Ext.rootPrep`, Eq. (220)): Hadamards on the resource,
the controlled copies, Hadamards on the column copies around the root linear map, and the copies
undone (the reversed list). -/
def rootPrepR (Lr Lc w : ℕ) (FR : ℕ → ℕ → ℕ → ℕ → Cnt Bool) (RR CR resR AR BR : ℕ → Cnt ℕ)
    (aux : ℕ) : Cnt (List (Gate ℕ)) := do
  let ww ← addN w w
  let h₁ ← hRegR ww resR
  let cp ← rootCopiesR Lr Lc w RR CR resR AR BR
  let pLc ← pow2C Lc
  let nb ← mulC pLc w
  let h₂ ← hRegR nb BR
  let mp ← rootMapR Lr Lc w FR AR BR aux
  let rv ← reverseC cp
  let x₁ ← appendC h₁ cp
  let x₂ ← appendC x₁ h₂
  let x₃ ← appendC x₂ mp
  let x₄ ← appendC x₃ h₂
  appendC x₄ rv

/-- **The root phase preparation relabelled by `f`.** -/
theorem rootPrepR_val (f : ι → ℕ)
    (Fm : Bits (Fin Lr) → Bits (Fin Lc) → Matrix (Fin w) (Fin w) (ZMod 2))
    (R : Bits (Fin Lr) → ι) (C : Bits (Fin Lc) → ι) (res : Fin (w + w) → ι)
    (A : Bits (Fin Lr) × Fin w → ι) (B : Bits (Fin Lc) × Fin w → ι) (aux : ι)
    (FR : ℕ → ℕ → ℕ → ℕ → Cnt Bool) (RR CR resR AR BR : ℕ → Cnt ℕ)
    (hF : ∀ a l (k k' : Fin w), (FR (Rk.rk a) (Rk.rk l) k k').val = decide (Fm a l k k' = 1))
    (hR : ∀ a, (RR (Rk.rk a)).val = f (R a)) (hC : ∀ l, (CR (Rk.rk l)).val = f (C l))
    (hres : ∀ k : Fin (w + w), (resR k).val = f (res k))
    (hA : ∀ p, (AR (Rk.rk p)).val = f (A p)) (hB : ∀ q, (BR (Rk.rk q)).val = f (B q)) :
    (rootPrepR Lr Lc w FR RR CR resR AR BR (f aux)).val =
      (Ext.rootPrep Fm R C res A B aux).map (Gate.map f) := by
  simp only [rootPrepR, val_bind, addN_val, pow2C_val, mulC_val, appendC_val, reverseC_val,
    Ext.rootPrep, List.map_append, List.map_reverse]
  rw [hRegR_val f res resR hres, rootCopiesR_val f R C res A B RR CR resR AR BR hR hC hres hA hB,
    hRegR_val f (B ∘ LeafCall.rIdx Lc w) BR
      (fun i => by have := hB (LeafCall.rIdx Lc w i); rwa [rk_rIdx] at this),
    rootMapR_val f Fm A B aux FR AR BR hF hA hB]

/-- The cost of the root phase preparation. -/
theorem rootPrepR_cost_le {Z : ℕ} (Lr Lc w : ℕ) (FR : ℕ → ℕ → ℕ → ℕ → Cnt Bool)
    (RR CR resR AR BR : ℕ → Cnt ℕ) (aux : ℕ) {cf cr cc cres ca cb : ℕ} (hZ : 2 ≤ Z)
    (hLr : Lr + 1 ≤ Z) (hLc : Lc + 1 ≤ Z) (hA : 2 ^ Lr * w < 2 ^ Z) (hB : 2 ^ Lc * w < 2 ^ Z)
    (hww : w + w < 2 ^ Z)
    (hF : ∀ a l k k', a < 2 ^ Lr → l < 2 ^ Lc → k < w → k' < w → (FR a l k k').cost ≤ cf)
    (hR : ∀ a, a < 2 ^ Lr → (RR a).cost ≤ cr) (hC : ∀ l, l < 2 ^ Lc → (CR l).cost ≤ cc)
    (hres : ∀ k, k < w + w → (resR k).cost ≤ cres)
    (hAc : ∀ r, r < 2 ^ Lr * w → (AR r).cost ≤ ca) (hBc : ∀ r, r < 2 ^ Lc * w → (BR r).cost ≤ cb) :
    (rootPrepR Lr Lc w FR RR CR resR AR BR aux).cost ≤
      cB Z + (w + w) * (cB Z + cres + 1) +
      ((Lr + 1) * cB Z + 2 ^ Lr * w * (3 * cB Z + cr + cres + ca + 1) +
        ((Lc + 1) * cB Z + 2 ^ Lc * w * (4 * cB Z + cc + cres + cb + 1)) + (2 ^ Lr * w + 1)) +
      (Lc + 1) * cB Z + 2 ^ Lc * w * (cB Z + cb + 1) +
      ((5 * Z + 3) * cB Z + ((2 ^ Lr * w + 2 ^ Lc * w) * cB Z + 2 ^ Lr * w * (2 * Z + 1) +
        2 ^ Lr * w * (2 ^ Lc * w * (Z * (2 * (4 * cB Z + cf) + 3) + cb + 2) +
          (2 * (2 ^ Lc * w) + 4) * (ca + 5) + Z * (4 * (2 ^ Lc * w) + 8) + 1))) +
      (6 * (w + w + (2 ^ Lr * w + 2 ^ Lc * w) + 2 ^ Lc * w) +
        3 * (3 * (2 ^ Lr * w * (2 ^ Lc * w))) + 5) := by
  simp only [rootPrepR, cost_bind, addN_cost, addN_val, pow2C_val, mulC_cost, mulC_val,
    appendC_cost, appendC_val, reverseC_cost, List.length_append]
  have hpc : 2 ^ Lc < 2 ^ Z := Nat.pow_lt_pow_right (by norm_num) (by omega)
  have hw : w < 2 ^ Z := by omega
  have c0 := cN_le_cB hw hw
  have c1 := hRegR_cost_le (w + w) resR cres hww hres
  have c2 := rootCopiesR_cost_le Lr Lc w RR CR resR AR BR hLr hLc hA hB hww hR hC hres hAc hBc
  have c3 := pow2C_cost_le Lc
  have d3 : Lc * cB (Lc + 1) ≤ Lc * cB Z := Nat.mul_le_mul_left _ (cB_mono hLc)
  have c4 := cN_le_cB hpc hw
  have c5 := hRegR_cost_le (2 ^ Lc * w) BR cb hB hBc
  have c6 := rootMapR_cost_le Lr Lc w FR AR BR aux hZ hLr hLc hA hB hF hAc hBc
  have l1 : (hRegR (w + w) resR).val.length = w + w := by
    rw [hRegR_val id (fun i : Fin (w + w) => (resR i).val) resR (fun _ => rfl), List.length_map]
    simp [Circ.hReg, Circ.hLayer]
  have l2 : (hRegR (2 ^ Lc * w) BR).val.length = 2 ^ Lc * w := by
    rw [hRegR_val id (fun i : Fin (2 ^ Lc * w) => (BR i).val) BR (fun _ => rfl), List.length_map]
    simp [Circ.hReg, Circ.hLayer]
  have l3 := length_rootCopiesR Lr Lc w RR CR resR AR BR
  have l4 := length_rootMapR Lr Lc w FR AR BR aux
  have e : (Lc + 1) * cB Z = Lc * cB Z + cB Z := by ring
  have e2 : 2 ^ Lc * w * (cB Z + cb + 1) = 2 ^ Lc * w * (cB Z + cb + 1) := rfl
  rw [l1, l2, l3]
  omega

end Root

end Ext

end Gen

end Graded
