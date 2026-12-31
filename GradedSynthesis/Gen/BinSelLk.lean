import GradedSynthesis.Precision.BinSelect
import GradedSynthesis.Gen.LvlExt
import GradedSynthesis.Gen.BankBase
import Mathlib.Tactic.Zify

/-!
# Counted generation of the mode lookup of the binary selection (Proposition 8.2(ii))

The binary selection circuit of Proposition 3.1(ii) (Eq. (41), `Precision.Bin.binCirc`) is the
mode lookup `Bin.lkGates tab`, one coherent selector with modes, and the mode lookup again. The
mode lookup splits the label `y` of `L` bits into a row of `⌈L/2⌉` bits and a column of `⌊L/2⌋`
bits, decodes both into one-hot indicators, combines the setting `a` of the `k` control qubits
with the row indicators (`Ext.gPrep`), reads the two bits of the mode `tab y a` into the two mode
wires by the row and column instruction read of Eqs. (222)–(223) (`Ext.extRead`), and erases the
indicators. This file generates it on numbered wires:

* `rk_joinRC`: the label with row `r` and column `c` has rank `rk r + 2^{⌈L/2⌉} rk c`;
* `LkO`, `lkOffC`: the offsets of the blocks of the lookup temporaries `Bin.LkT` (row, column and
  setting indicators, combined indicators, column words, auxiliary wire) in their ranking;
* `lkPreR`, **`lkGatesR`**, **`lkGatesR_val`**: the counted lookup for any numbering `g` of the
  wires of `Bin.BW` given by counted families on the control bits, the label bits, the mode
  wires and the ranks of the lookup temporaries, and a counted table `TR` on the ranks of the row,
  the column and the setting; its value is `(Bin.lkGates tab).map (Gate.map g)`;
* `modeTabR`, `modeTabR_val`: the counted table of the effective modes `modeTab μ` of a mode
  table `μ` of `m` labels, given by a counted family `μR` on the label value, the rank of the
  setting and the bit; `modeLkR`, **`modeLkR_val`**: the lookup of `Bin.lkGates (modeTab μ)`;
* `length_lkGatesR_le`, `length_modeLkR_le`: at most `30 · 2^L 2^k` gates;
* `lkE`, `lkGatesR_cost_le'`, **`lkGatesR_cost_le`**, **`modeLkR_cost_le`**: the cost of the
  generators for operands below `2^Z` and families of cost at most `c`: at most
  `2^9 · 2^L 2^k (Z + 1)(cB Z + c + 1)` for `lkGatesR` (the table at most `c` per entry) and
  `2^{12} · 2^L 2^k (Z + 1)(cB Z + c + 1)` for `modeLkR` (the mode table at most `c` per entry);
* `modeList`, `modeListR`, `modeListR_val`, `modeListR_cost_le`: the mode table as a list of
  `2 · 2^k m` bits and its counted reader, of cost at most `4 cB Z + 2 · 2^k m` per entry.
-/

namespace Graded

namespace Gen

namespace BinSel

open Exec Graded.Precision

/-! ### Ranks of labels and of the lookup temporaries -/

/-- The value of a bit string is its rank. -/
lemma bitsVal_eq_rk {n : ℕ} (z : Bits (Fin n)) : Precision.bitsVal z = (Rk.rk z : ℕ) := by
  unfold Precision.bitsVal
  rw [Rk.rk_fun, finFunctionFinEquiv_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  cases z i <;> rfl

/-- **The rank of a label from its row and column**: `rk r + 2^{⌈L/2⌉} rk c`. -/
lemma rk_joinRC {L : ℕ} (r : Bits (Fin (Bin.rL L))) (c : Bits (Fin (Bin.cL L))) :
    ((Rk.rk (Bin.joinRC r c) : Fin (Rk.card (Bits (Fin L)))) : ℕ) =
      (Rk.rk r : ℕ) + 2 ^ Bin.rL L * (Rk.rk c : ℕ) := by
  have hL := Bin.rL_add_cL L
  rw [Rk.rk_fun, Rk.rk_fun, Rk.rk_fun, ← Fin.sum_congr' _ hL, Fin.sum_univ_add, Finset.mul_sum]
  congr 1
  · refine Finset.sum_congr rfl fun i _ => ?_
    simp only [Bin.joinRC, Fin.val_cast, Fin.val_castAdd, Rk.card_bool]
    rw [dif_pos i.isLt]
  · refine Finset.sum_congr rfl fun j _ => ?_
    simp only [Bin.joinRC, Fin.val_cast, Fin.val_natAdd, Rk.card_bool, pow_add]
    rw [dif_neg (by omega)]
    have hc : (⟨Bin.rL L + (j : ℕ) - Bin.rL L, by have := j.isLt; omega⟩ : Fin (Bin.cL L)) = j :=
      Fin.ext (by simp)
    rw [hc]
    ring

/-- The value of the label with row `r` and column `c`. -/
lemma bitsVal_joinRC {L : ℕ} (r : Bits (Fin (Bin.rL L))) (c : Bits (Fin (Bin.cL L))) :
    Precision.bitsVal (Bin.joinRC r c) = (Rk.rk r : ℕ) + 2 ^ Bin.rL L * (Rk.rk c : ℕ) := by
  rw [bitsVal_eq_rk, rk_joinRC]

section LkRanks

variable {Lr Lc k : ℕ}

/-- The number of lookup temporaries. -/
lemma card_LkT : Rk.card (Bin.LkT Lr Lc k) =
    2 ^ Lr + (2 ^ Lc + (2 ^ k + (2 ^ Lr * 2 ^ k + (2 ^ Lc * 2 + 1)))) := rfl

/-- The rank of a row indicator. -/
lemma rk_lkRow (a : Bits (Fin Lr)) :
    ((Rk.rk (Sum.inl a : Bin.LkT Lr Lc k) : Fin (Rk.card (Bin.LkT Lr Lc k))) : ℕ) =
      (Rk.rk a : ℕ) := rfl

/-- The rank of a column indicator. -/
lemma rk_lkCol (c : Bits (Fin Lc)) :
    ((Rk.rk (Sum.inr (Sum.inl c) : Bin.LkT Lr Lc k) : Fin (Rk.card (Bin.LkT Lr Lc k))) : ℕ) =
      2 ^ Lr + (Rk.rk c : ℕ) := rfl

/-- The rank of a setting indicator. -/
lemma rk_lkSet (b : Bits (Fin k)) :
    ((Rk.rk (Sum.inr (Sum.inr (Sum.inl b)) : Bin.LkT Lr Lc k) :
      Fin (Rk.card (Bin.LkT Lr Lc k))) : ℕ) = 2 ^ Lr + 2 ^ Lc + (Rk.rk b : ℕ) := by
  show 2 ^ Lr + (2 ^ Lc + (Rk.rk b : ℕ)) = _
  omega

/-- The rank of a combined indicator. -/
lemma rk_lkCmb (p : Bits (Fin Lr) × Bits (Fin k)) :
    ((Rk.rk (Sum.inr (Sum.inr (Sum.inr (Sum.inl p))) : Bin.LkT Lr Lc k) :
      Fin (Rk.card (Bin.LkT Lr Lc k))) : ℕ) = 2 ^ Lr + 2 ^ Lc + 2 ^ k + (Rk.rk p : ℕ) := by
  show 2 ^ Lr + (2 ^ Lc + (2 ^ k + (Rk.rk p : ℕ))) = _
  omega

/-- The rank of a column word bit. -/
lemma rk_lkWrd (q : Bits (Fin Lc) × Fin 2) :
    ((Rk.rk (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl q)))) : Bin.LkT Lr Lc k) :
      Fin (Rk.card (Bin.LkT Lr Lc k))) : ℕ) =
      2 ^ Lr + 2 ^ Lc + 2 ^ k + 2 ^ Lr * 2 ^ k + (Rk.rk q : ℕ) := by
  show 2 ^ Lr + (2 ^ Lc + (2 ^ k + (2 ^ Lr * 2 ^ k + (Rk.rk q : ℕ)))) = _
  omega

/-- The rank of the auxiliary wire. -/
lemma rk_lkAux :
    ((Rk.rk (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr ())))) : Bin.LkT Lr Lc k) :
      Fin (Rk.card (Bin.LkT Lr Lc k))) : ℕ) =
      2 ^ Lr + 2 ^ Lc + 2 ^ k + 2 ^ Lr * 2 ^ k + 2 ^ Lc * 2 := by
  show 2 ^ Lr + (2 ^ Lc + (2 ^ k + (2 ^ Lr * 2 ^ k + (2 ^ Lc * 2 + 0)))) = _
  omega

end LkRanks

/-! ### The generator -/

/-- **The offsets of the blocks of the lookup temporaries** in their ranking: column indicators,
setting indicators, combined indicators, column words and the auxiliary wire (the row
indicators come first, at offset `0`). -/
structure LkO where
  /-- The column indicators. -/
  oC : ℕ
  /-- The setting indicators. -/
  oS : ℕ
  /-- The combined indicators. -/
  oG : ℕ
  /-- The column words. -/
  oW : ℕ
  /-- The auxiliary wire. -/
  oA : ℕ

/-- **The counted offsets** of the lookup temporaries for a row of `L_r` bits, a column of `L_c`
bits and `k` control qubits. -/
def lkOffC (Lr Lc k : ℕ) : Cnt LkO := do
  let pr ← pow2C Lr
  let pc ← pow2C Lc
  let pk ← pow2C k
  let s ← addN pr pc
  let g ← addN s pk
  let rk ← mulC pr pk
  let w ← addN g rk
  let c2 ← mulC pc 2
  let a ← addN w c2
  pure ⟨pr, s, g, w, a⟩

/-- The offsets of the lookup temporaries. -/
lemma lkOffC_val (Lr Lc k : ℕ) : (lkOffC Lr Lc k).val =
    ⟨2 ^ Lr, 2 ^ Lr + 2 ^ Lc, 2 ^ Lr + 2 ^ Lc + 2 ^ k, 2 ^ Lr + 2 ^ Lc + 2 ^ k + 2 ^ Lr * 2 ^ k,
      2 ^ Lr + 2 ^ Lc + 2 ^ k + 2 ^ Lr * 2 ^ k + 2 ^ Lc * 2⟩ := by
  simp only [lkOffC, val_bind, pow2C_val, addN_val, mulC_val, val_pure]

/-- **The counted indicator preparation of the lookup** (`Bin.lkPre`): the decoders of the row
(label bits `0, …, L_r − 1`) and of the column (label bits `L_r, …`) into the row and column
indicators, then the setting indicators and the combined indicators (`Ext.gPrepR`). The wires
are numbered by the counted families `setR` (control bits), `labR` (label bits) and `tmpR` (ranks
of the lookup temporaries). -/
def lkPreR (Lr Lc k : ℕ) (O : LkO) (setR labR tmpR : ℕ → Cnt ℕ) : Cnt (List (Gate ℕ)) := do
  let d₁ ← decoderR Lr labR tmpR
  let d₂ ← decoderR Lc (fun i => do let j ← addN Lr i; labR j)
    (fun c => do let r ← addN O.oC c; tmpR r)
  let d₃ ← Ext.gPrepR Lr k setR tmpR (fun b => do let r ← addN O.oS b; tmpR r)
    (fun p => do let r ← addN O.oG p; tmpR r)
  let d ← appendC d₁ d₂
  appendC d d₃

/-- **The counted mode lookup** (`Bin.lkGates`): the indicator preparation, the instruction read of
Eqs. (222)–(223) of the counted table `TR` (on the ranks of the row, the column and the setting, and
the bit) into the mode wires (`mdR`), and the indicator preparation reversed. -/
def lkGatesR (Lr Lc k : ℕ) (TR : ℕ → ℕ → ℕ → ℕ → Cnt Bool) (setR labR mdR tmpR : ℕ → Cnt ℕ) :
    Cnt (List (Gate ℕ)) := do
  let O ← lkOffC Lr Lc k
  let pre ← lkPreR Lr Lc k O setR labR tmpR
  let ax ← tmpR O.oA
  let rd ← Ext.extReadR Lr Lc k 2 TR (fun p => do let r ← addN O.oG p; tmpR r)
    (fun c => do let r ← addN O.oC c; tmpR r) (fun q => do let r ← addN O.oW q; tmpR r) ax mdR
  let rev ← reverseC pre
  let a ← appendC pre rd
  appendC a rev

section Value

variable {k L : ℕ} {R : Type} {t : ℕ}

/-- The hypotheses on the counted families of a numbering `g` of the wires of `Bin.BW`. -/
structure LkNum (g : Bin.BW k L R t → ℕ) (setR labR mdR tmpR : ℕ → Cnt ℕ) : Prop where
  set : ∀ i : Fin k, (setR i).val = g (Bin.setB i)
  lab : ∀ i : Fin L, (labR i).val = g (Bin.labB i)
  md : ∀ i : Fin 2, (mdR i).val = g (Bin.mdW i)
  tmp : ∀ u : Bin.LkT (Bin.rL L) (Bin.cL L) k, (tmpR (Rk.rk u)).val = g (Bin.tmpW u)

/-- **The counted indicator preparation is the indicator preparation relabelled by `g`.** -/
theorem lkPreR_val (g : Bin.BW k L R t → ℕ) {setR labR mdR tmpR : ℕ → Cnt ℕ}
    (hg : LkNum g setR labR mdR tmpR) :
    (lkPreR (Bin.rL L) (Bin.cL L) k (lkOffC (Bin.rL L) (Bin.cL L) k).val setR labR tmpR).val =
      (Bin.lkPre : List (Gate (Bin.BW k L R t))).map (Gate.map g) := by
  rw [lkOffC_val]
  have h1 := decoderR_val g (Bin.rL L) Bin.rowB Bin.rowW labR tmpR
    (fun i => hg.lab ⟨i, lt_of_lt_of_le i.isLt (Bin.rL_le L)⟩) (fun a => hg.tmp (Sum.inl a))
  have h2 := decoderR_val g (Bin.cL L) Bin.colB Bin.colW
    (fun i => do let j ← addN (Bin.rL L) i; labR j)
    (fun c => do let r ← addN (2 ^ Bin.rL L) c; tmpR r)
    (fun i => by
      simp only [val_bind, addN_val]
      exact hg.lab ⟨Bin.rL L + i, by have := Bin.rL_add_cL L; have := i.isLt; omega⟩)
    (fun c => by
      simp only [val_bind, addN_val]
      rw [← rk_lkCol (k := k)]
      exact hg.tmp _)
  have h3 := Ext.gPrepR_val g Bin.setB Bin.rowW Bin.setW Bin.cmbW setR tmpR
    (fun b => do let r ← addN (2 ^ Bin.rL L + 2 ^ Bin.cL L) b; tmpR r)
    (fun p => do let r ← addN (2 ^ Bin.rL L + 2 ^ Bin.cL L + 2 ^ k) p; tmpR r)
    hg.set (fun a => hg.tmp (Sum.inl a))
    (fun b => by
      simp only [val_bind, addN_val]
      rw [← rk_lkSet (Lr := Bin.rL L) (Lc := Bin.cL L)]
      exact hg.tmp _)
    (fun p => by
      simp only [val_bind, addN_val]
      rw [← rk_lkCmb (Lr := Bin.rL L) (Lc := Bin.cL L)]
      exact hg.tmp _)
  simp only [lkPreR, val_bind, appendC_val, Bin.lkPre, List.map_append]
  rw [h1, h2, h3]

/-- **The counted lookup is the mode lookup relabelled by `g`**: for counted families computing
a numbering `g` of the wires of `Bin.BW` and a counted table computing `Bin.tabRC tab` on the
ranks, the value of `lkGatesR` is `(Bin.lkGates tab).map (Gate.map g)`. -/
theorem lkGatesR_val (g : Bin.BW k L R t → ℕ) (tab : Bits (Fin L) → Bits (Fin k) → Bits (Fin 2))
    (TR : ℕ → ℕ → ℕ → ℕ → Cnt Bool) {setR labR mdR tmpR : ℕ → Cnt ℕ}
    (hT : ∀ a l b (j : Fin 2), (TR (Rk.rk a) (Rk.rk l) (Rk.rk b) j).val = Bin.tabRC tab a l b j)
    (hg : LkNum g setR labR mdR tmpR) :
    (lkGatesR (Bin.rL L) (Bin.cL L) k TR setR labR mdR tmpR).val =
      (Bin.lkGates tab : List (Gate (Bin.BW k L R t))).map (Gate.map g) := by
  have hpre := lkPreR_val g hg
  have hax : (tmpR (lkOffC (Bin.rL L) (Bin.cL L) k).val.oA).val = g Bin.auxW := by
    rw [lkOffC_val]
    simp only
    rw [← rk_lkAux (Lr := Bin.rL L) (Lc := Bin.cL L) (k := k)]
    exact hg.tmp _
  have hrd := Ext.extReadR_val g (Bin.tabRC tab) Bin.cmbW Bin.colW Bin.wrdW Bin.auxW Bin.mdW TR
    (fun p => do let r ← addN (lkOffC (Bin.rL L) (Bin.cL L) k).val.oG p; tmpR r)
    (fun c => do let r ← addN (lkOffC (Bin.rL L) (Bin.cL L) k).val.oC c; tmpR r)
    (fun q => do let r ← addN (lkOffC (Bin.rL L) (Bin.cL L) k).val.oW q; tmpR r) mdR hT
    (fun p => by
      simp only [val_bind, addN_val, lkOffC_val]
      rw [← rk_lkCmb (Lr := Bin.rL L) (Lc := Bin.cL L)]
      exact hg.tmp _)
    (fun c => by
      simp only [val_bind, addN_val, lkOffC_val]
      rw [← rk_lkCol (k := k)]
      exact hg.tmp _)
    (fun q => by
      simp only [val_bind, addN_val, lkOffC_val]
      rw [← rk_lkWrd (Lr := Bin.rL L) (Lc := Bin.cL L) (k := k)]
      exact hg.tmp _) hg.md
  simp only [lkGatesR, val_bind, appendC_val, reverseC_val]
  rw [hax, hpre, hrd, Bin.lkGates, List.map_append, List.map_append, List.map_reverse]

end Value

/-! ### The table of the effective modes -/

/-- **The counted table of the effective modes** (`modeTab`): at the ranks `a` of the row, `l`
of the column and `b` of the setting and the bit `j`, the label value `v = a + 2^{L_r} l`
(`pr = 2^{L_r}`), then bit `j` of the mode of the label `v` read from the counted mode table
`μR` if `v < m`, and the disabled mode otherwise. -/
def modeTabR (pr m : ℕ) (μR : ℕ → ℕ → ℕ → Cnt Bool) (a l b j : ℕ) : Cnt Bool := do
  let s ← mulC pr l
  let v ← addN a s
  let c ← ltC v m
  if c then μR v b j else pure false

/-- **The counted table computes the effective modes** of a mode table `μ` read by `μR`. -/
lemma modeTabR_val {m k L : ℕ} (μ : Fin m → Bits (Fin k) → Bits (Fin 2))
    (μR : ℕ → ℕ → ℕ → Cnt Bool)
    (hμ : ∀ (v : ℕ) (hv : v < m) (b : Bits (Fin k)) (j : Fin 2),
      (μR v (Rk.rk b) j).val = μ ⟨v, hv⟩ b j)
    (a : Bits (Fin (Bin.rL L))) (l : Bits (Fin (Bin.cL L))) (b : Bits (Fin k)) (j : Fin 2) :
    (modeTabR (2 ^ Bin.rL L) m μR (Rk.rk a) (Rk.rk l) (Rk.rk b) j).val =
      Bin.tabRC (modeTab μ) a l b j := by
  have hv := bitsVal_joinRC a l
  simp only [modeTabR, val_bind, mulC_val, addN_val, ltC_val]
  unfold Bin.tabRC modeTab
  by_cases h : (Rk.rk a : ℕ) + 2 ^ Bin.rL L * (Rk.rk l : ℕ) < m
  · have h' : Precision.bitsVal (Bin.joinRC a l) < m := by rw [hv]; exact h
    rw [dif_pos h']
    simp only [h, decide_true, if_true]
    rw [hμ _ h]
    have e : (⟨(Rk.rk a : ℕ) + 2 ^ Bin.rL L * (Rk.rk l : ℕ), h⟩ : Fin m) =
        ⟨Precision.bitsVal (Bin.joinRC a l), h'⟩ := Fin.ext hv.symm
    rw [e]
  · have h' : ¬ Precision.bitsVal (Bin.joinRC a l) < m := by rw [hv]; exact h
    rw [dif_neg h']
    simp only [h, decide_false, Bool.false_eq_true, if_false, val_pure]
    rfl

/-- **The counted lookup of the effective modes**: `lkGatesR` with the counted table `modeTabR`
of the mode table read by `μR`, for the label width `L` (`L_c = ⌊L/2⌋`, `L_r = L − L_c`). -/
def modeLkR (L k m : ℕ) (μR : ℕ → ℕ → ℕ → Cnt Bool) (setR labR mdR tmpR : ℕ → Cnt ℕ) :
    Cnt (List (Gate ℕ)) := do
  let Lc ← divC L 2
  let Lr ← subC L Lc
  let pr ← pow2C Lr
  lkGatesR Lr Lc k (modeTabR pr m μR) setR labR mdR tmpR

/-- **The counted lookup of the effective modes is `Bin.lkGates (modeTab μ)` relabelled by the
numbering `g`.** -/
theorem modeLkR_val {k L m : ℕ} {R : Type} {t : ℕ} (g : Bin.BW k L R t → ℕ)
    (μ : Fin m → Bits (Fin k) → Bits (Fin 2)) (μR : ℕ → ℕ → ℕ → Cnt Bool)
    (hμ : ∀ (v : ℕ) (hv : v < m) (b : Bits (Fin k)) (j : Fin 2),
      (μR v (Rk.rk b) j).val = μ ⟨v, hv⟩ b j)
    {setR labR mdR tmpR : ℕ → Cnt ℕ} (hg : LkNum g setR labR mdR tmpR) :
    (modeLkR L k m μR setR labR mdR tmpR).val =
      (Bin.lkGates (modeTab μ) : List (Gate (Bin.BW k L R t))).map (Gate.map g) := by
  have e1 : L - L / 2 = Bin.rL L := rfl
  have e2 : L / 2 = Bin.cL L := rfl
  simp only [modeLkR, val_bind, divC_val, subC_val, pow2C_val, e1, e2]
  exact lkGatesR_val g (modeTab μ) _ (modeTabR_val (L := L) μ μR hμ) hg

/-! ### Lengths and costs -/

/-- The number of gates of the counted decoder. -/
lemma length_decoderR (k : ℕ) (xR eR : ℕ → Cnt ℕ) :
    (decoderR k xR eR).val.length = 2 ^ (k + 1) - 1 := by
  rw [decoderR_val id k (fun i => (xR i).val) (fun a => (eR (Rk.rk a)).val) xR eR
    (fun _ => rfl) (fun _ => rfl), List.length_map, length_decoder]

/-- The number of gates of the counted indicator preparation. -/
lemma length_lkPreR (Lr Lc k : ℕ) (O : LkO) (setR labR tmpR : ℕ → Cnt ℕ) :
    (lkPreR Lr Lc k O setR labR tmpR).val.length =
      (2 ^ (Lr + 1) - 1) + (2 ^ (Lc + 1) - 1) + ((2 ^ (k + 1) - 1) + 2 ^ Lr * 2 ^ k) := by
  simp only [lkPreR, Ext.gPrepR, val_bind, appendC_val, List.length_append, length_decoderR,
    Ext.length_gLayerR]

/-- A bound on the number of gates of the counted indicator preparation. -/
lemma length_lkPreR_le (Lr Lc k : ℕ) (O : LkO) (setR labR tmpR : ℕ → Cnt ℕ) :
    (lkPreR Lr Lc k O setR labR tmpR).val.length ≤
      2 * 2 ^ Lr + 2 * 2 ^ Lc + 2 * 2 ^ k + 2 ^ Lr * 2 ^ k := by
  rw [length_lkPreR, pow_succ, pow_succ, pow_succ]
  omega

/-- The cost of the offsets: at most `(L_r + L_c + k + 6) cB Z`. -/
lemma lkOffC_cost_le {Z : ℕ} (Lr Lc k : ℕ) (hZ : Lr + Lc + k + 2 ≤ Z)
    (hN : Rk.card (Bin.LkT Lr Lc k) < 2 ^ Z) :
    (lkOffC Lr Lc k).cost ≤ (Lr + Lc + k + 6) * cB Z := by
  rw [card_LkT] at hN
  have ha : 0 < 2 ^ Lr := Nat.two_pow_pos _
  have hb : 0 < 2 ^ Lc := Nat.two_pow_pos _
  have he : 0 < 2 ^ k := Nat.two_pow_pos _
  have hae : 0 < 2 ^ Lr * 2 ^ k := Nat.mul_pos ha he
  have p1 := pow2C_cost_le Lr
  have p2 := pow2C_cost_le Lc
  have p3 := pow2C_cost_le k
  have q1 : Lr * cB (Lr + 1) ≤ Lr * cB Z := Nat.mul_le_mul_left _ (cB_mono (by omega))
  have q2 : Lc * cB (Lc + 1) ≤ Lc * cB Z := Nat.mul_le_mul_left _ (cB_mono (by omega))
  have q3 : k * cB (k + 1) ≤ k * cB Z := Nat.mul_le_mul_left _ (cB_mono (by omega))
  have h2 : 2 < 2 ^ Z := by
    have : 2 ^ 2 ≤ 2 ^ Z := Nat.pow_le_pow_right (by norm_num) (by omega)
    omega
  simp only [lkOffC, cost_bind, addN_cost, mulC_cost, pow2C_val, addN_val, mulC_val, cost_pure]
  have c1 := cN_le_cB (show 2 ^ Lr < 2 ^ Z by omega) (show 2 ^ Lc < 2 ^ Z by omega)
  have c2 := cN_le_cB (show 2 ^ Lr + 2 ^ Lc < 2 ^ Z by omega) (show 2 ^ k < 2 ^ Z by omega)
  have c3 := cN_le_cB (show 2 ^ Lr < 2 ^ Z by omega) (show 2 ^ k < 2 ^ Z by omega)
  have c4 := cN_le_cB (show 2 ^ Lr + 2 ^ Lc + 2 ^ k < 2 ^ Z by omega)
    (show 2 ^ Lr * 2 ^ k < 2 ^ Z by omega)
  have c5 := cN_le_cB (show 2 ^ Lc < 2 ^ Z by omega) h2
  have c6 := cN_le_cB (show 2 ^ Lr + 2 ^ Lc + 2 ^ k + 2 ^ Lr * 2 ^ k < 2 ^ Z by omega)
    (show 2 ^ Lc * 2 < 2 ^ Z by omega)
  have e : (Lr + Lc + k + 6) * cB Z = Lr * cB Z + Lc * cB Z + k * cB Z + 6 * cB Z := by ring
  omega

/-- **The number of gates of the counted lookup**: at most `30 · 2^{L_r} 2^{L_c} 2^k`. -/
theorem length_lkGatesR_le (Lr Lc k : ℕ) (TR : ℕ → ℕ → ℕ → ℕ → Cnt Bool)
    (setR labR mdR tmpR : ℕ → Cnt ℕ) :
    (lkGatesR Lr Lc k TR setR labR mdR tmpR).val.length ≤ 30 * (2 ^ Lr * 2 ^ Lc * 2 ^ k) := by
  simp only [lkGatesR, val_bind, appendC_val, reverseC_val, List.length_append,
    List.length_reverse]
  have h1 := length_lkPreR_le Lr Lc k (lkOffC Lr Lc k).val setR labR tmpR
  have h2 := Ext.length_extReadR_le Lr Lc k 2 TR
    (fun p => do let r ← addN (lkOffC Lr Lc k).val.oG p; tmpR r)
    (fun c => do let r ← addN (lkOffC Lr Lc k).val.oC c; tmpR r)
    (fun q => do let r ← addN (lkOffC Lr Lc k).val.oW q; tmpR r)
    (tmpR (lkOffC Lr Lc k).val.oA).val mdR
  have ha : 1 ≤ 2 ^ Lr := Nat.one_le_two_pow
  have hb : 1 ≤ 2 ^ Lc := Nat.one_le_two_pow
  have he : 1 ≤ 2 ^ k := Nat.one_le_two_pow
  generalize 2 ^ Lr = a at *
  generalize 2 ^ Lc = b at *
  generalize 2 ^ k = e at *
  have p1 : a ≤ a * b * e := by
    calc a = a * 1 * 1 := by ring
      _ ≤ a * b * e := Nat.mul_le_mul (Nat.mul_le_mul le_rfl hb) he
  have p2 : b ≤ a * b * e := by
    calc b = 1 * b * 1 := by ring
      _ ≤ a * b * e := Nat.mul_le_mul (Nat.mul_le_mul ha le_rfl) he
  have p3 : e ≤ a * b * e := by
    calc e = 1 * 1 * e := by ring
      _ ≤ a * b * e := Nat.mul_le_mul (Nat.mul_le_mul ha hb) le_rfl
  have p4 : a * e ≤ a * b * e := by
    calc a * e = a * 1 * e := by ring
      _ ≤ a * b * e := Nat.mul_le_mul (Nat.mul_le_mul le_rfl hb) le_rfl
  have p5 : a * e * (b * 2) = 2 * (a * b * e) := by ring
  rw [p5] at h2
  omega

/-- **The polynomial cost bound of the counted lookup** in the widths `x`, `y`, `z` of the row,
the column and the setting, the powers `a = 2^x`, `b = 2^y`, `e = 2^z`, the bit length `Z`,
`C = cB Z` and the cost `c` of the families. -/
def lkE (x y z a b e Z C c : ℕ) : ℕ :=
  (x + y + z + 6) * C +
  (a * 2 * (c + c + (x + 1) * (8 * C + 8)) +
  b * 2 * (C + c + (C + c) + (y + 1) * (8 * C + 8)) +
  (e * 2 * (c + (C + c) + (z + 1) * (8 * C + 8)) + e * 2 + (x + z + 1) * C +
    a * e * (3 * C + c + (C + c) + (C + c) + 1)) +
  (a * 2 + (a * 2 + b * 2))) + c +
  ((6 * Z + 3) * C + ((a * e + b * 2) * C + a * e * (2 * Z + 1) +
    a * e * (b * 2 * (Z * (2 * (4 * C + c) + 3) + (C + c) + 2) +
      (2 * (b * 2) + 4) * ((C + c) + 5) + Z * (4 * (b * 2) + 8) + 1)) +
    ((y + 1) * C + b * 2 * (3 * C + (C + c) + (C + c) + c + 1)) +
    (6 * (a * e * (b * 2)) + b * 2 + 2)) +
  3 * (2 * a + 2 * b + 2 * e + a * e) + (6 * (a * e * (b * 2)) + b * 2) + 2

/-- **The cost of the counted lookup** (exact polynomial form `lkE`), for operands below `2^Z`
(`L_r + L_c + k + 2 ≤ Z` and fewer than `2^Z` lookup temporaries) and families of cost at most
`c` on their arguments (the table on the ranks of the row, the column, the setting and the bit). -/
theorem lkGatesR_cost_le' {Z c : ℕ} (Lr Lc k : ℕ) (TR : ℕ → ℕ → ℕ → ℕ → Cnt Bool)
    (setR labR mdR tmpR : ℕ → Cnt ℕ) (hZ : Lr + Lc + k + 2 ≤ Z)
    (hN : Rk.card (Bin.LkT Lr Lc k) < 2 ^ Z)
    (hs : ∀ i, i < k → (setR i).cost ≤ c) (hl : ∀ i, i < Lr + Lc → (labR i).cost ≤ c)
    (hm : ∀ i, i < 2 → (mdR i).cost ≤ c)
    (ht : ∀ r, r < Rk.card (Bin.LkT Lr Lc k) → (tmpR r).cost ≤ c)
    (hT : ∀ a l b j, a < 2 ^ Lr → l < 2 ^ Lc → b < 2 ^ k → j < 2 → (TR a l b j).cost ≤ c) :
    (lkGatesR Lr Lc k TR setR labR mdR tmpR).cost ≤
      lkE Lr Lc k (2 ^ Lr) (2 ^ Lc) (2 ^ k) Z (cB Z) c := by
  have hcard := card_LkT (Lr := Lr) (Lc := Lc) (k := k)
  have ha : 0 < 2 ^ Lr := Nat.two_pow_pos _
  have hb : 0 < 2 ^ Lc := Nat.two_pow_pos _
  have he : 0 < 2 ^ k := Nat.two_pow_pos _
  have hae : 0 < 2 ^ Lr * 2 ^ k := Nat.mul_pos ha he
  have hlt : ∀ x, x < Rk.card (Bin.LkT Lr Lc k) → x < 2 ^ Z := fun x hx => lt_trans hx hN
  have fam : ∀ o x, o + x < Rk.card (Bin.LkT Lr Lc k) →
      (do let r ← addN o x; tmpR r : Cnt ℕ).cost ≤ cB Z + c := by
    intro o x hox
    have c1 := cN_le_cB (hlt o (by omega)) (hlt x (by omega))
    have c2 := ht _ hox
    simp only [cost_bind, addN_cost, addN_val]
    omega
  have hLZ : Lr + Lc < 2 ^ Z := lt_of_lt_of_le (Nat.lt_two_pow_self) (Nat.pow_le_pow_right
    (by norm_num) (by omega))
  have c0 := lkOffC_cost_le Lr Lc k hZ hN
  have d1 := decoderR_cost_le (Z := Z) Lr labR tmpR c c (by omega) (fun i hi => hl i (by omega))
    (fun r hr => ht r (by omega))
  have d2 := decoderR_cost_le (Z := Z) Lc (fun i => do let j ← addN Lr i; labR j)
    (fun c' => do let r ← addN (2 ^ Lr) c'; tmpR r) (cB Z + c) (cB Z + c) (by omega)
    (fun i hi => by
      have c1 := cN_le_cB (show Lr < 2 ^ Z by omega) (show i < 2 ^ Z by omega)
      have c2 := hl (Lr + i) (by omega)
      simp only [cost_bind, addN_cost, addN_val]
      omega)
    (fun r hr => fam _ _ (by omega))
  have d3 := Ext.gPrepR_cost_le (Z := Z) Lr k setR tmpR
    (fun b => do let r ← addN (2 ^ Lr + 2 ^ Lc) b; tmpR r)
    (fun p => do let r ← addN (2 ^ Lr + 2 ^ Lc + 2 ^ k) p; tmpR r)
    (cy := c) (cr := c) (ce := cB Z + c) (cg := cB Z + c) (by omega) (by omega) (by omega) hs
    (fun r hr => ht r (by omega)) (fun r hr => fam _ _ (by omega)) (fun r hr => fam _ _ (by omega))
  have rd := Ext.extReadR_cost_le (Z := Z) Lr Lc k 2 TR
    (fun p => do let r ← addN (2 ^ Lr + 2 ^ Lc + 2 ^ k) p; tmpR r)
    (fun c' => do let r ← addN (2 ^ Lr) c'; tmpR r)
    (fun q => do let r ← addN (2 ^ Lr + 2 ^ Lc + 2 ^ k + 2 ^ Lr * 2 ^ k) q; tmpR r)
    (tmpR (2 ^ Lr + 2 ^ Lc + 2 ^ k + 2 ^ Lr * 2 ^ k + 2 ^ Lc * 2)).val mdR
    (ct := c) (cg := cB Z + c) (cc := cB Z + c) (cw := cB Z + c) (ctg := c) (by omega)
    (by omega) (by omega) (by omega) (by omega) (by omega) hT
    (fun r hr => fam _ _ (by omega)) (fun r hr => fam _ _ (by omega))
    (fun r hr => fam _ _ (by omega)) hm
  have lrd := Ext.length_extReadR_le Lr Lc k 2 TR
    (fun p => do let r ← addN (2 ^ Lr + 2 ^ Lc + 2 ^ k) p; tmpR r)
    (fun c' => do let r ← addN (2 ^ Lr) c'; tmpR r)
    (fun q => do let r ← addN (2 ^ Lr + 2 ^ Lc + 2 ^ k + 2 ^ Lr * 2 ^ k) q; tmpR r)
    (tmpR (2 ^ Lr + 2 ^ Lc + 2 ^ k + 2 ^ Lr * 2 ^ k + 2 ^ Lc * 2)).val mdR
  have hax := ht (2 ^ Lr + 2 ^ Lc + 2 ^ k + 2 ^ Lr * 2 ^ k + 2 ^ Lc * 2) (by omega)
  have l1 := length_decoderR Lr labR tmpR
  have l2 := length_decoderR Lc (fun i => do let j ← addN Lr i; labR j)
    (fun c' => do let r ← addN (2 ^ Lr) c'; tmpR r)
  have lpre := length_lkPreR_le Lr Lc k
    ⟨2 ^ Lr, 2 ^ Lr + 2 ^ Lc, 2 ^ Lr + 2 ^ Lc + 2 ^ k, 2 ^ Lr + 2 ^ Lc + 2 ^ k + 2 ^ Lr * 2 ^ k,
      2 ^ Lr + 2 ^ Lc + 2 ^ k + 2 ^ Lr * 2 ^ k + 2 ^ Lc * 2⟩ setR labR tmpR
  simp only [pow_succ] at d1 d2 d3
  have hpre : (lkPreR Lr Lc k
      ⟨2 ^ Lr, 2 ^ Lr + 2 ^ Lc, 2 ^ Lr + 2 ^ Lc + 2 ^ k, 2 ^ Lr + 2 ^ Lc + 2 ^ k + 2 ^ Lr * 2 ^ k,
        2 ^ Lr + 2 ^ Lc + 2 ^ k + 2 ^ Lr * 2 ^ k + 2 ^ Lc * 2⟩ setR labR tmpR).cost ≤
      2 ^ Lr * 2 * (c + c + (Lr + 1) * (8 * cB Z + 8)) +
      2 ^ Lc * 2 * (cB Z + c + (cB Z + c) + (Lc + 1) * (8 * cB Z + 8)) +
      (2 ^ k * 2 * (c + (cB Z + c) + (k + 1) * (8 * cB Z + 8)) + 2 ^ k * 2 +
        (Lr + k + 1) * cB Z + 2 ^ Lr * 2 ^ k * (3 * cB Z + c + (cB Z + c) + (cB Z + c) + 1)) +
      (2 ^ Lr * 2 + (2 ^ Lr * 2 + 2 ^ Lc * 2)) := by
    simp only [lkPreR, cost_bind, appendC_cost, appendC_val, List.length_append, l1, l2]
    simp only [pow_succ]
    omega
  simp only [lkGatesR, cost_bind, appendC_cost, reverseC_cost, appendC_val, List.length_append,
    lkOffC_val]
  unfold lkE
  generalize (lkPreR Lr Lc k
      ⟨2 ^ Lr, 2 ^ Lr + 2 ^ Lc, 2 ^ Lr + 2 ^ Lc + 2 ^ k, 2 ^ Lr + 2 ^ Lc + 2 ^ k + 2 ^ Lr * 2 ^ k,
        2 ^ Lr + 2 ^ Lc + 2 ^ k + 2 ^ Lr * 2 ^ k + 2 ^ Lc * 2⟩ setR labR tmpR) = PR at *
  omega

/-- `lkE` is monotone in the widths. -/
lemma lkE_mono {x y z x' y' z' a b e Z C c : ℕ} (hx : x ≤ x') (hy : y ≤ y') (hz : z ≤ z') :
    lkE x y z a b e Z C c ≤ lkE x' y' z' a b e Z C c := by
  unfold lkE
  gcongr

/-- The polynomial `lkE` at widths `Z` is dominated coefficientwise. -/
lemma lkE_le (a b e Z C c : ℕ) :
    lkE Z Z Z (a + 1) (b + 1) (e + 1) Z C c ≤
      2 ^ 9 * ((a + 1) * (b + 1) * (e + 1)) * ((Z + 1) * (C + c + 1)) := by
  unfold lkE
  zify
  rw [← sub_nonneg]
  ring_nf
  positivity

/-- **The cost of the counted lookup**: at most `2^9 · 2^{L_r} 2^{L_c} 2^k (Z + 1)(cB Z + c + 1)`
for operands below `2^Z` and families of cost at most `c`. -/
theorem lkGatesR_cost_le {Z c : ℕ} (Lr Lc k : ℕ) (TR : ℕ → ℕ → ℕ → ℕ → Cnt Bool)
    (setR labR mdR tmpR : ℕ → Cnt ℕ) (hZ : Lr + Lc + k + 2 ≤ Z)
    (hN : Rk.card (Bin.LkT Lr Lc k) < 2 ^ Z)
    (hs : ∀ i, i < k → (setR i).cost ≤ c) (hl : ∀ i, i < Lr + Lc → (labR i).cost ≤ c)
    (hm : ∀ i, i < 2 → (mdR i).cost ≤ c)
    (ht : ∀ r, r < Rk.card (Bin.LkT Lr Lc k) → (tmpR r).cost ≤ c)
    (hT : ∀ a l b j, a < 2 ^ Lr → l < 2 ^ Lc → b < 2 ^ k → j < 2 → (TR a l b j).cost ≤ c) :
    (lkGatesR Lr Lc k TR setR labR mdR tmpR).cost ≤
      2 ^ 9 * (2 ^ Lr * 2 ^ Lc * 2 ^ k) * ((Z + 1) * (cB Z + c + 1)) := by
  have h1 := lkGatesR_cost_le' Lr Lc k TR setR labR mdR tmpR hZ hN hs hl hm ht hT
  have h2 := lkE_mono (x := Lr) (y := Lc) (z := k) (x' := Z) (y' := Z) (z' := Z)
    (a := 2 ^ Lr) (b := 2 ^ Lc) (e := 2 ^ k) (Z := Z) (C := cB Z) (c := c) (by omega) (by omega)
    (by omega)
  obtain ⟨a, ha⟩ : ∃ a, 2 ^ Lr = a + 1 :=
    ⟨2 ^ Lr - 1, by have := Nat.one_le_two_pow (n := Lr); omega⟩
  obtain ⟨b, hb⟩ : ∃ b, 2 ^ Lc = b + 1 :=
    ⟨2 ^ Lc - 1, by have := Nat.one_le_two_pow (n := Lc); omega⟩
  obtain ⟨e, he⟩ : ∃ e, 2 ^ k = e + 1 := ⟨2 ^ k - 1, by have := Nat.one_le_two_pow (n := k); omega⟩
  have h3 := lkE_le a b e Z (cB Z) c
  rw [ha, hb, he] at h1 h2 ⊢
  exact h1.trans (h2.trans h3)

/-- The cost of an entry of the counted table of the effective modes: at most `3 cB Z + c` for
operands below `2^Z` and a counted mode table of cost at most `c`. -/
lemma modeTabR_cost_le {Z c : ℕ} (pr m : ℕ) (μR : ℕ → ℕ → ℕ → Cnt Bool) {a l b j : ℕ}
    (hpr : pr < 2 ^ Z) (hl : l < 2 ^ Z) (hs : pr * l < 2 ^ Z) (has : a + pr * l < 2 ^ Z)
    (hm : m < 2 ^ Z) (hμ : a + pr * l < m → (μR (a + pr * l) b j).cost ≤ c) :
    (modeTabR pr m μR a l b j).cost ≤ 3 * cB Z + c := by
  have c1 := cN_le_cB hpr hl
  have c2 := cN_le_cB (show a < 2 ^ Z by omega) hs
  have c3 := cN_le_cB has hm
  simp only [modeTabR, cost_bind, mulC_cost, mulC_val, addN_cost, addN_val, ltC_cost, ltC_val]
  by_cases h : a + pr * l < m
  · have := hμ h
    simp only [h, decide_true, if_true]
    omega
  · simp only [h, decide_false, Bool.false_eq_true, if_false, cost_pure]
    omega

/-- **The cost of the counted lookup of the effective modes**: at most
`2^{12} · 2^L 2^k (Z + 1)(cB Z + c + 1)` for operands below `2^Z` (`L + k + 2 ≤ Z`, fewer than
`2^Z` lookup temporaries, `m < 2^Z`) and families and a counted mode table of cost at most `c`. -/
theorem modeLkR_cost_le {Z c : ℕ} (L k m : ℕ) (μR : ℕ → ℕ → ℕ → Cnt Bool)
    (setR labR mdR tmpR : ℕ → Cnt ℕ) (hZ : L + k + 2 ≤ Z)
    (hN : Rk.card (Bin.LkT (Bin.rL L) (Bin.cL L) k) < 2 ^ Z) (hm : m < 2 ^ Z)
    (hs : ∀ i, i < k → (setR i).cost ≤ c) (hl : ∀ i, i < L → (labR i).cost ≤ c)
    (hmd : ∀ i, i < 2 → (mdR i).cost ≤ c)
    (ht : ∀ r, r < Rk.card (Bin.LkT (Bin.rL L) (Bin.cL L) k) → (tmpR r).cost ≤ c)
    (hμ : ∀ v b j, v < m → b < 2 ^ k → j < 2 → (μR v b j).cost ≤ c) :
    (modeLkR L k m μR setR labR mdR tmpR).cost ≤
      2 ^ 12 * (2 ^ L * 2 ^ k) * ((Z + 1) * (cB Z + c + 1)) := by
  have hL := Bin.rL_add_cL L
  have e1 : L - L / 2 = Bin.rL L := rfl
  have e2 : L / 2 = Bin.cL L := rfl
  have hLZ : 2 ^ L < 2 ^ Z := Nat.pow_lt_pow_right (by norm_num) (by omega)
  have hZZ : Z < 2 ^ Z := Nat.lt_two_pow_self
  have hpL : 2 ^ Bin.rL L * 2 ^ Bin.cL L = 2 ^ L := by rw [← pow_add, hL]
  have hp := pow2C_cost_le (Bin.rL L)
  have hq : Bin.rL L * cB (Bin.rL L + 1) ≤ Z * cB Z :=
    Nat.mul_le_mul (by omega) (cB_mono (by omega))
  have c1 := cN_le_cB (show L < 2 ^ Z by omega) (show 2 < 2 ^ Z by
    have : 2 ^ 2 ≤ 2 ^ Z := Nat.pow_le_pow_right (by norm_num) (by omega)
    omega)
  have c2 := cN_le_cB (show L < 2 ^ Z by omega) (show Bin.cL L < 2 ^ Z by omega)
  have hlk := lkGatesR_cost_le (Z := Z) (c := 3 * cB Z + c) (Bin.rL L) (Bin.cL L) k
    (modeTabR (2 ^ Bin.rL L) m μR) setR labR mdR tmpR (by omega) hN
    (fun i hi => (hs i hi).trans (by omega)) (fun i hi => (hl i (by omega)).trans (by omega))
    (fun i hi => (hmd i hi).trans (by omega)) (fun r hr => (ht r hr).trans (by omega))
    (fun a l b j ha hl' hb hj => by
      have hs' : 2 ^ Bin.rL L * l < 2 ^ L := by
        rw [← hpL]; exact Nat.mul_lt_mul_of_pos_left hl' (Nat.two_pow_pos _)
      have has : a + 2 ^ Bin.rL L * l < 2 ^ L := by
        rw [← hpL]
        have : 2 ^ Bin.rL L * l + 2 ^ Bin.rL L ≤ 2 ^ Bin.rL L * 2 ^ Bin.cL L := by
          rw [← Nat.mul_succ]; exact Nat.mul_le_mul_left _ hl'
        omega
      exact modeTabR_cost_le (2 ^ Bin.rL L) m μR
        (Nat.pow_lt_pow_right (by norm_num) (by omega))
        (lt_trans hl' (Nat.pow_lt_pow_right (by norm_num) (by omega))) (lt_trans hs' hLZ)
        (lt_trans has hLZ) hm (fun h => hμ _ _ _ h hb hj))
  rw [hpL] at hlk
  simp only [modeLkR, cost_bind, divC_cost, subC_cost, divC_val, subC_val, e1, e2, pow2C_val]
  obtain ⟨P, hP⟩ : ∃ P, 2 ^ L * 2 ^ k = P + 1 :=
    ⟨2 ^ L * 2 ^ k - 1, by have := Nat.mul_pos (Nat.two_pow_pos L) (Nat.two_pow_pos k); omega⟩
  rw [hP] at hlk ⊢
  have key : cB Z + (cB Z + Z * cB Z) +
      2 ^ 9 * (P + 1) * ((Z + 1) * (cB Z + (3 * cB Z + c) + 1)) ≤
      2 ^ 12 * (P + 1) * ((Z + 1) * (cB Z + c + 1)) := by
    generalize cB Z = C
    zify
    rw [← sub_nonneg]
    ring_nf
    positivity
  omega

/-- **The number of gates of the counted lookup of the effective modes**: at most
`30 · 2^L 2^k`. -/
theorem length_modeLkR_le (L k m : ℕ) (μR : ℕ → ℕ → ℕ → Cnt Bool)
    (setR labR mdR tmpR : ℕ → Cnt ℕ) :
    (modeLkR L k m μR setR labR mdR tmpR).val.length ≤ 30 * (2 ^ L * 2 ^ k) := by
  have h := length_lkGatesR_le (L - L / 2) (L / 2) k (modeTabR (2 ^ (L - L / 2)) m μR) setR labR
    mdR tmpR
  have e : 2 ^ (L - L / 2) * 2 ^ (L / 2) = 2 ^ L := by rw [← pow_add]; congr 1; omega
  rw [e] at h
  simpa only [modeLkR, val_bind, divC_val, subC_val, pow2C_val] using h

/-! ### The mode table as a list -/

/-- The entry of index `n` of the list of a mode table: bit `n mod 2` of the mode of the label
`⌊n/2⌋ / 2^k` at the setting of rank `⌊n/2⌋ mod 2^k` (`false` beyond the labels). -/
noncomputable def modeAt {m k : ℕ} (μ : Fin m → Bits (Fin k) → Bits (Fin 2)) (n : ℕ) : Bool :=
  if h : n / 2 / 2 ^ k < m then
    μ ⟨n / 2 / 2 ^ k, h⟩ (Rk.unrk ⟨n / 2 % 2 ^ k, Nat.mod_lt _ (Nat.two_pow_pos k)⟩)
      ⟨n % 2, Nat.mod_lt _ (by norm_num)⟩
  else false

/-- **The mode table as a list of bits**: the bit `j` of the mode of the label `v` at the setting
`a` at the position `2 (2^k v + rk a) + j`. -/
noncomputable def modeList {m k : ℕ} (μ : Fin m → Bits (Fin k) → Bits (Fin 2)) : List Bool :=
  (List.range (m * 2 ^ k * 2)).map (modeAt μ)

/-- **The counted reader of the mode table list** `tl` (`pk = 2^k`): the position
`2 (pk v + b) + j`, then the entry. -/
def modeListR (pk : ℕ) (tl : List Bool) (v b j : ℕ) : Cnt Bool := do
  let s ← mulC v pk
  let t ← addN s b
  let u ← mulC t 2
  let x ← addN u j
  Bank.nthC false tl x

/-- **The counted reader reads the mode table.** -/
lemma modeListR_val {m k : ℕ} (μ : Fin m → Bits (Fin k) → Bits (Fin 2)) (v : ℕ) (hv : v < m)
    (b : Bits (Fin k)) (j : Fin 2) :
    (modeListR (2 ^ k) (modeList μ) v (Rk.rk b) j).val = μ ⟨v, hv⟩ b j := by
  have hb : ((Rk.rk b : Fin (Rk.card (Bits (Fin k)))) : ℕ) < 2 ^ k := (Rk.rk b).isLt
  have hj := j.isLt
  set r := ((Rk.rk b : Fin (Rk.card (Bits (Fin k)))) : ℕ) with hr
  have hidx : (v * 2 ^ k + r) * 2 + j < m * 2 ^ k * 2 := by
    have : v * 2 ^ k + r < m * 2 ^ k := by
      calc v * 2 ^ k + r < v * 2 ^ k + 2 ^ k := by omega
        _ = (v + 1) * 2 ^ k := by ring
        _ ≤ m * 2 ^ k := Nat.mul_le_mul_right _ hv
    omega
  simp only [modeListR, val_bind, mulC_val, addN_val, Bank.nthC_val, modeList]
  rw [List.getD_eq_getElem _ _ (by simpa using hidx), List.getElem_map, List.getElem_range]
  have e1 : ((v * 2 ^ k + r) * 2 + (j : ℕ)) / 2 = v * 2 ^ k + r := by omega
  have e2 : (v * 2 ^ k + r) / 2 ^ k = v := by
    rw [Nat.add_comm, Nat.add_mul_div_right _ _ (Nat.two_pow_pos k), Nat.div_eq_of_lt hb]
    simp
  have e3 : (v * 2 ^ k + r) % 2 ^ k = r := by
    rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hb]
  have e4 : ((v * 2 ^ k + r) * 2 + (j : ℕ)) % 2 = j := by omega
  unfold modeAt
  rw [dif_pos (by rw [e1, e2]; exact hv)]
  have f2 : (⟨((v * 2 ^ k + r) * 2 + (j : ℕ)) / 2 % 2 ^ k,
      Nat.mod_lt _ (Nat.two_pow_pos k)⟩ : Fin (Rk.card (Bits (Fin k)))) = Rk.rk b :=
    Fin.ext (by simp only; rw [e1, e3])
  have f1 : (⟨((v * 2 ^ k + r) * 2 + (j : ℕ)) / 2 / 2 ^ k, by rw [e1, e2]; exact hv⟩ : Fin m) =
      ⟨v, hv⟩ := Fin.ext (by simp only; rw [e1, e2])
  have f3 : (⟨((v * 2 ^ k + r) * 2 + (j : ℕ)) % 2, Nat.mod_lt _ (by norm_num)⟩ : Fin 2) = j :=
    Fin.ext e4
  rw [f1, f2, Rk.unrk_rk, f3]

/-- The cost of the counted reader of the mode table list: at most `4 cB Z + 2 · 2^k m` for
operands below `2^Z`. -/
lemma modeListR_cost_le {Z m k : ℕ} (μ : Fin m → Bits (Fin k) → Bits (Fin 2)) {v b j : ℕ}
    (hv : v < m) (hb : b < 2 ^ k) (hj : j < 2) (hZ : m * 2 ^ k * 2 < 2 ^ Z) :
    (modeListR (2 ^ k) (modeList μ) v b j).cost ≤ 4 * cB Z + m * 2 ^ k * 2 := by
  have hidx : (v * 2 ^ k + b) * 2 + j < m * 2 ^ k * 2 := by
    have : v * 2 ^ k + b < m * 2 ^ k := by
      calc v * 2 ^ k + b < v * 2 ^ k + 2 ^ k := by omega
        _ = (v + 1) * 2 ^ k := by ring
        _ ≤ m * 2 ^ k := Nat.mul_le_mul_right _ hv
    omega
  have hk : 1 ≤ 2 ^ k := Nat.one_le_two_pow
  have hvk : v * 2 ^ k ≤ v * 2 ^ k + b := Nat.le_add_right _ _
  have hm : m ≤ m * 2 ^ k * 2 := by
    calc m = m * 1 * 1 := by ring
      _ ≤ m * 2 ^ k * 2 := Nat.mul_le_mul (Nat.mul_le_mul_left _ hk) (by norm_num)
  have h2k : 2 ^ k ≤ m * 2 ^ k * 2 := by
    calc 2 ^ k = 1 * 2 ^ k * 1 := by ring
      _ ≤ m * 2 ^ k * 2 := Nat.mul_le_mul (Nat.mul_le_mul_right _ (by omega)) (by norm_num)
  have c1 := cN_le_cB (show v < 2 ^ Z by omega) (show 2 ^ k < 2 ^ Z by omega)
  have c2 := cN_le_cB (show v * 2 ^ k < 2 ^ Z by omega) (show b < 2 ^ Z by omega)
  have c3 := cN_le_cB (show v * 2 ^ k + b < 2 ^ Z by omega) (show 2 < 2 ^ Z by omega)
  have c4 := cN_le_cB (show (v * 2 ^ k + b) * 2 < 2 ^ Z by omega) (show j < 2 ^ Z by omega)
  have c5 := Bank.nthC_cost_le false (modeList μ) ((v * 2 ^ k + b) * 2 + j)
  simp only [modeListR, cost_bind, mulC_cost, addN_cost, mulC_val, addN_val]
  omega

end BinSel

end Gen

end Graded
