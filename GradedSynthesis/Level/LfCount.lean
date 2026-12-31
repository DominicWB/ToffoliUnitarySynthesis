import GradedSynthesis.Level.LfCall

/-!
# Resources of a leaf-level call

The circuit of a leaf-level call (`Plan.leafC`, `Level/LfCall.lean`) is the selected leaf call of
Section 7.1: two XOR lookups of width `w = wd ah al K` (Eq. (187)), each consuming one phase state
with the corrections of Eq. (161), and the leaf circuit between them. Every correction reads its
correction word of `2w + 1` bits under the outer label (Eq. (222)).

* `Lf.corrLen`: the bound on the gates of one correction, uniform in the table: two reads, each
  of two rectangular linear maps with `a = 2^{L_r} 2^{L_i}` inputs and `b = 2^{L_c} (2w + 1)`
  outputs (`⌈a / r⌉ · 3 b` gates each, `r = max 1 ⌊log₂ b⌋`, Eq. (228)) and `b` Toffoli gates,
  and the `2w + 1` gates applying the word.
* `Lf.counts_circ`: on every record, at most `2 (6w + 2 · 2^{L_c} (2w + 1))` Toffoli gates and
  `2 (18w + corrLen)` operations besides those of the leaf circuit.
* `Plan.counts_leafC`: the same at the layout `l`, with the leaf circuit of
  `Micro.counts_leafCircB`.
* `Plan.card_leafCW`: the number of wires of a leaf-level call.
-/

open Matrix

set_option linter.unusedSectionVars false
set_option synthInstance.maxSize 4096

namespace Graded

namespace Level

namespace Lf

open SelLeaf Colour
open LeafCall (wd)

/-- **The gates of one correction**, uniform in the table (Eq. (228)): two reads of a word of `n`
bits under the outer label, each two linear maps of at most `⌈a / r⌉ · 3 b` gates and `b` Toffoli
gates (`a = 2^{L_r} 2^{L_i}`, `b = 2^{L_c} n`, `r = max 1 ⌊log₂ b⌋`), and the `n` gates applying the
word. -/
def corrLen (Lr Lc Li n : ℕ) : ℕ :=
  2 * (2 * ((2 ^ Lr * 2 ^ Li + Gray.blockLen (2 ^ Lc * n) - 1) / Gray.blockLen (2 ^ Lc * n) *
    (3 * (2 ^ Lc * n))) + 2 ^ Lc * n) + n

variable {bexp m K Lr Lc Li ah al : ℕ}

/-- **Toffoli gates of one correction**: the read of the word and its reversal,
`2^{L_c} (2w + 1)` each. -/
lemma tof_corr (D : DescL Lr Lc Li ah al K) (b : Bool) (s : Bits (Fin (wd ah al K + wd ah al K))) :
    ((corr (bexp := bexp) (m := m) D b s).map Gate.tof).sum = 2 * (2 ^ Lc * kw ah al K) := by
  rw [← Circ.tofCount_ofList]
  exact Ext.tofCount_extCorr (lkQr D) iGW iCW wdW axW cR c0R (W b).port s

/-- **Gates of one correction**, uniform in the table. -/
lemma length_corr_le (D : DescL Lr Lc Li ah al K) (b : Bool)
    (s : Bits (Fin (wd ah al K + wd ah al K))) :
    (corr (bexp := bexp) (m := m) D b s).length ≤ corrLen Lr Lc Li (kw ah al K) := by
  unfold corr corrLen
  dsimp only [kw]
  rw [length_wordCorr, Ext.corrLoad]
  have := Ext.length_extRead_le (Ext.corrTab (lkQr D) s) iGW iCW wdW axW
    (Fin.append (cR : Fin (wd ah al K + wd ah al K) → LfW bexp m K Lr Lc Li ah al)
      fun _ : Fin 1 => c0R)
  omega

/-- **Resources of a leaf-level call**: on every record, at most the two lookups' `6w` Toffoli
gates and their corrections' `2 · 2^{L_c} (2w + 1)` each, plus the leaf circuit's; at most the two
lookups' `18w` operations and their corrections' `corrLen` each, plus the leaf circuit's. -/
theorem counts_circ (hK : 1 ≤ K) (P : BProg (Fin (K + m)) (Micro.nD bexp m K) (Micro.DecO bexp))
    (D : DescL Lr Lc Li ah al K) :
    (circ (Lr := Lr) (Lc := Lc) (Li := Li) P D).tofCount ≤
        2 * (6 * wd ah al K + 2 * (2 ^ Lc * kw ah al K)) + (Micro.leafCirc P).tofCount ∧
      (circ (Lr := Lr) (Lc := Lc) (Li := Li) P D).opCount ≤
        2 * (18 * wd ah al K + corrLen Lr Lc Li (kw ah al K)) + (Micro.leafCirc P).opCount := by
  obtain ⟨t₁, o₁⟩ := (W false).counts_circ_le hK (corr (bexp := bexp) (m := m) D false) _ _
    (fun s => (tof_corr D false s).le) (fun s => length_corr_le D false s)
  obtain ⟨t₂, o₂⟩ := (W true).counts_circ_le hK (corr (bexp := bexp) (m := m) D true) _ _
    (fun s => (tof_corr D true s).le) (fun s => length_corr_le D true s)
  rw [circ_eq]
  simp only [Circ.tofCount_map, Circ.opCount_map, call, Circ.tofCount_seq, Circ.opCount_seq, cI]
  constructor <;> omega

end Lf

namespace Plan

open Prog Round Depth

variable {l : ℕ} (P : Plan l) {F : SeedFamily l}

/-- **Resources of a leaf-level call at the layout `l`**: on every record, at most
`2 (6 w_0 + 2 · 2^{L_c} k_0)` Toffoli gates for the two lookups and their corrections
(`w_0 = wid 0`, `k_0 = kr 0 = 2 w_0 + 1`) and those of the leaf circuit
(`Micro.counts_leafCircB`); at most `2 (18 w_0 + corrLen)` operations and three times the leaf
circuit's bound. -/
theorem counts_leafC {Lr Lc Li : ℕ} (desc : P.DescF (F := F) 0 Lr Lc Li) :
    (P.leafC desc).tofCount ≤ 2 * (6 * P.wid 0 + 2 * (2 ^ Lc * P.kr 0)) +
        (50 + 2 * gridExp l + 16 * (2 + (17 + 7 * gridExp l + 8 * bexp l) * KL l) +
          48 * bexp l) ∧
      (P.leafC desc).opCount ≤ 2 * (18 * P.wid 0 + Lf.corrLen Lr Lc Li (P.kr 0)) +
        3 * (50 + 2 * gridExp l + 16 * (2 + (17 + 7 * gridExp l + 8 * bexp l) * KL l) +
          48 * bexp l) := by
  obtain ⟨t, o⟩ := Lf.counts_circ (bexp := bexp l) (m := gridExp l) (K := KL l) (Lr := Lr)
    (Lc := Lc) (Li := Li) (ah := P.ah) (al := P.al) (one_le_KL l)
    (Micro.decP7 (bexp l) (gridExp l) (KL l)) desc
  have h := Micro.counts_leafCircB (bexp l) (gridExp l) (KL l)
  exact ⟨t.trans (Nat.add_le_add_left h.1 _), o.trans (Nat.add_le_add_left h.2.1 _)⟩

/-- **Wires of a leaf-level call**: the read-only region (the outer label of `L_r + L_c + L_i`
bits, `2^{L_r}` row, `2^{L_c}` column and `2^{L_r} 2^{L_i}` combined indicators, `2^{L_c}` words and
the target word of `k_0 = kr 0 = 2 w_0 + 1` bits, the auxiliary wire), the inner label of
`ah + al` bits, the two mode wires, the leaf data (`gridExp l + 1` work wires and `bexp l` data
wires), the two resource registers of `2 w_0` wires (`w_0 = wid 0`) and the scratch of the
selected leaf call (the program register of `KL l` bits, the interpreter temporaries
`Micro.tL`, the two ports of `w_0` wires and the `2^{al}` low indicators). -/
theorem card_leafCW (Lr Lc Li : ℕ) :
    Fintype.card (P.CW 0 Lr Lc Li P.LfSc) =
      (Lr + Lc + Li) + (2 ^ Lr + 2 ^ Lc + 2 ^ Lr * 2 ^ Li) + (2 ^ Lc * P.kr 0 + P.kr 0 + 1) +
        (P.ah + P.al) + 2 + (gridExp l + 1 + bexp l) + 2 * (2 * P.wid 0) +
        (KL l + Micro.tL (bexp l) (gridExp l) (KL l) + 2 * P.wid 0 + 2 ^ P.al) := by
  have hw : LeafCall.wd P.ah P.al (KL l) = P.wid 0 := rfl
  have hn : nbOf 0 = 2 := rfl
  have hL : P.Lin 0 = P.ah + P.al := rfl
  simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, Fintype.card_unit,
    Fintype.card_fun, Fintype.card_bool]
  rw [hn, hL, hw]
  ring

end Plan

end Level

end Graded
