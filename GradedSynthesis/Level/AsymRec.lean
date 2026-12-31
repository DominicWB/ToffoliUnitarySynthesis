import GradedSynthesis.Level.ICnt
import GradedSynthesis.Level.IWordCnt

/-!
# The cost recursion of the calls (Section 7)

The bounds on the Toffoli gates (`Tn`), the wires (`Wn`) and the operations (`On`) of a call at
height `h` with `L_r` row bits, `L_c` column bits and `L_i` internal label bits, by recursion on
the height:

* height `0`: the leaf-level call (`Plan.counts_leafC`, `Plan.card_leafCW`): two XOR lookups of
  width `w_0` with their corrections and the leaf circuit (Eq. (186));
* height `h + 1`: an invocation (`invC`, `Level/ICnt.lean`) with the two basis words of
  `Level/IWordCnt.lean` and `s = 2^{hcL l h}` time slots of three child calls each, whose outer
  label has the `L_i' = L_i + Lin (h + 1) + 1` internal bits of the full child label: the local
  costs `locT`, `locO`, the words and `s (3 X_child + slot)`. The child calls share their scratch,
  so the wires are `locW` plus those of one child call.

* `tofCount_invC_le_Tn`, `opCount_invC_le_On`, `card_CW_succ_le_Wn`: the steps of the recursion
  for the circuits of the invocations with the words of the seed family (A4);
* `tofCount_leafC_le_Tn`, `opCount_leafC_le_On`, `card_leafCW_eq_Wn`: its base.
-/

open Matrix

set_option linter.unusedSectionVars false
set_option synthInstance.maxSize 65536

namespace Graded

namespace Level

open Prog Round Depth Supply Bank Colour

section Defs

variable {l : ℕ}

/-- **The Toffoli bound of the leaf circuit** with seven remainder bits (`Micro.counts_leafCircB`
at the layout `l`). -/
noncomputable def leafKn (l : ℕ) : ℕ :=
  50 + 2 * gridExp l + 16 * (2 + (17 + 7 * gridExp l + 8 * bexp l) * KL l) + 48 * bexp l

/-- **The Toffoli bound of a leaf-level call** (`Plan.counts_leafC`): the two lookups of width
`w_0` with their corrections (`2^{L_c} kr 0` Toffoli gates per read) and the leaf circuit. -/
noncomputable def leafTn (P : Plan l) (Lc : ℕ) : ℕ :=
  2 * (6 * P.wid 0 + 2 * (2 ^ Lc * P.kr 0)) + leafKn l

/-- **The operation bound of a leaf-level call** (`Plan.counts_leafC`). -/
noncomputable def leafOn (P : Plan l) (Lr Lc Li : ℕ) : ℕ :=
  2 * (18 * P.wid 0 + Lf.corrLen Lr Lc Li (P.kr 0)) + 3 * leafKn l

/-- **The wires of a leaf-level call** (`Plan.card_leafCW`). -/
noncomputable def leafWn (P : Plan l) (Lr Lc Li : ℕ) : ℕ :=
  (Lr + Lc + Li) + (2 ^ Lr + 2 ^ Lc + 2 ^ Lr * 2 ^ Li) + (2 ^ Lc * P.kr 0 + P.kr 0 + 1) +
    (P.ah + P.al) + 2 + (gridExp l + 1 + bexp l) + 2 * (2 * P.wid 0) +
    (KL l + Micro.tL (bexp l) (gridExp l) (KL l) + 2 * P.wid 0 + 2 ^ P.al)

/-- **The Toffoli bound of a basis word** of an invocation at height `h + 1`
(`tofCount_wordI_le`): the two seed loads of `2^{L_c} r` Toffoli gates, `r = rS l h`, and the
`273 n⁴` of the coherent circuit (A4), `n = l + 1`. -/
def wordT (l h Lc : ℕ) : ℕ := 2 * (2 ^ Lc * rS l h) + 273 * (l + 1) ^ 4

/-- **The operation bound of a basis word** (`opCount_wordI_le'`): the two seed loads, each two
linear maps with `a = 2^{L_r} 2^{L_i'}` inputs and `b = 2^{L_c} r` outputs (uniformly in the
table, with the block length of the Gray-code maps) and `b` Toffoli gates, the two copies of the
enable and the `1366 n⁴` operations of the coherent circuit (A4). -/
def wordO (P : Plan l) (h Lr Lc Li : ℕ) : ℕ :=
  2 * (2 * ((2 ^ Lr * 2 ^ Lch P h Li + Gray.blockLen (2 ^ Lc * rS l h) - 1) /
    Gray.blockLen (2 ^ Lc * rS l h) * (3 * (2 ^ Lc * rS l h))) + 2 ^ Lc * rS l h) + 2 +
    1366 * (l + 1) ^ 4

/-- **The Toffoli bound of a call at height `h`** with `L_r`, `L_c`, `L_i` label bits: a leaf-level
call at height `0`; at height `h + 1` the local gates of the invocation, the two basis words and
`s (3 T_child + slotT)` for the `s = 2^{hcL l h}` time slots, the child calls having the full child
label of `L_i + Lin (h + 1) + 1` internal bits. -/
noncomputable def Tn (P : Plan l) : ℕ → ℕ → ℕ → ℕ → ℕ
  | 0, _, Lc, _ => leafTn P Lc
  | h + 1, Lr, Lc, Li =>
      locT P h Lr Lc Li + 2 * wordT l h Lc + 2 ^ hcL l h * (3 * Tn P h Lr Lc (Lch P h Li) + slotT l h)

/-- **The wire bound of a call at height `h`**: a leaf-level call at height `0`; at height `h + 1`
the wires `locW` of the invocation and those of one child call, whose scratch all child calls
share. -/
noncomputable def Wn (P : Plan l) : ℕ → ℕ → ℕ → ℕ → ℕ
  | 0, Lr, Lc, Li => leafWn P Lr Lc Li
  | h + 1, Lr, Lc, Li => locW P h Lr Lc Li + Wn P h Lr Lc (Lch P h Li)

/-- **The operation bound of a call at height `h`** (as `Tn`, with the reads bounded uniformly in
their tables by the block forms of the Gray-code linear maps, Eq. (227)). -/
noncomputable def On (P : Plan l) : ℕ → ℕ → ℕ → ℕ → ℕ
  | 0, Lr, Lc, Li => leafOn P Lr Lc Li
  | h + 1, Lr, Lc, Li =>
      locO P h Lr Lc Li + 2 * wordO P h Lr Lc Li +
        2 ^ hcL l h * (3 * On P h Lr Lc (Lch P h Li) + slotO l h)

lemma Tn_zero (P : Plan l) (Lr Lc Li : ℕ) : Tn P 0 Lr Lc Li = leafTn P Lc := rfl

lemma Tn_succ (P : Plan l) (h Lr Lc Li : ℕ) :
    Tn P (h + 1) Lr Lc Li = locT P h Lr Lc Li + 2 * wordT l h Lc +
      2 ^ hcL l h * (3 * Tn P h Lr Lc (Lch P h Li) + slotT l h) := rfl

lemma Wn_zero (P : Plan l) (Lr Lc Li : ℕ) : Wn P 0 Lr Lc Li = leafWn P Lr Lc Li := rfl

lemma Wn_succ (P : Plan l) (h Lr Lc Li : ℕ) :
    Wn P (h + 1) Lr Lc Li = locW P h Lr Lc Li + Wn P h Lr Lc (Lch P h Li) := rfl

lemma On_zero (P : Plan l) (Lr Lc Li : ℕ) : On P 0 Lr Lc Li = leafOn P Lr Lc Li := rfl

lemma On_succ (P : Plan l) (h Lr Lc Li : ℕ) :
    On P (h + 1) Lr Lc Li = locO P h Lr Lc Li + 2 * wordO P h Lr Lc Li +
      2 ^ hcL l h * (3 * On P h Lr Lc (Lch P h Li) + slotO l h) := rfl

end Defs

/-! ### The base of the recursion -/

section Base

variable {l : ℕ} (P : Plan l) {F : SeedFamily l}

/-- **The Toffoli gates of a leaf-level call** are at most `Tn P 0`. -/
theorem tofCount_leafC_le_Tn {Lr Lc Li : ℕ} (desc : P.DescF (F := F) 0 Lr Lc Li) :
    (P.leafC desc).tofCount ≤ Tn P 0 Lr Lc Li :=
  (P.counts_leafC desc).1

/-- **The operations of a leaf-level call** are at most `On P 0`. -/
theorem opCount_leafC_le_On {Lr Lc Li : ℕ} (desc : P.DescF (F := F) 0 Lr Lc Li) :
    (P.leafC desc).opCount ≤ On P 0 Lr Lc Li :=
  (P.counts_leafC desc).2

/-- **The wires of a leaf-level call** are `Wn P 0`. -/
theorem card_leafCW_eq_Wn (Lr Lc Li : ℕ) :
    Fintype.card (P.CW 0 Lr Lc Li P.LfSc) = Wn P 0 Lr Lc Li :=
  P.card_leafCW Lr Lc Li

end Base

/-! ### The steps of the recursion -/

section Step

variable {l : ℕ} (P : Plan l) (hl : 4095 ≤ l) (h Lr Lc Li : ℕ) (Scc : Type) [Fintype Scc]
  [DecidableEq Scc] [Rk Scc]

/-- **The Toffoli step**: if every child call has at most `Tn P h` Toffoli gates (for the full
child label), the invocation with the two basis words of the seed family (A4) has at most
`Tn P (h + 1)`. -/
theorem tofCount_invC_le_Tn (hh : h ≤ P.top) (hk : h ≤ kk l)
    (desc : P.DescF (F := walshFam l) (h + 1) Lr Lc Li)
    (cs : Fin (2 ^ hcL l h) → Circ (P.CW h Lr Lc (Lch P h Li) Scc))
    (hcs : ∀ i, P.CallRec hl (childDesc P hl h Lr Lc Li desc i) (cs i) (teleWeights (P.A h)))
    (hT : ∀ i, (cs i).tofCount ≤ Tn P h Lr Lc (Lch P h Li)) :
    (invC P hl h Lr Lc Li Scc hh desc cs hcs (wordI P hl h hk Lr Lc Li Scc desc 0)
      (wordI P hl h hk Lr Lc Li Scc desc 1)).tofCount ≤ Tn P (h + 1) Lr Lc Li := by
  have h0 := tofCount_wordI_le P hl h hk Lr Lc Li Scc desc 0
  have h1 := tofCount_wordI_le P hl h hk Lr Lc Li Scc desc 1
  have hI := tofCount_invC_le P hl h Lr Lc Li Scc hh desc cs hcs
    (wordI P hl h hk Lr Lc Li Scc desc 0) (wordI P hl h hk Lr Lc Li Scc desc 1) hT
  rw [Tn_succ]
  unfold wordT
  omega

/-- **The operation step**: if every child call has at most `On P h` operations, the invocation
with the two basis words of the seed family (A4) has at most `On P (h + 1)`. -/
theorem opCount_invC_le_On (hh : h ≤ P.top) (hk : h ≤ kk l)
    (desc : P.DescF (F := walshFam l) (h + 1) Lr Lc Li)
    (cs : Fin (2 ^ hcL l h) → Circ (P.CW h Lr Lc (Lch P h Li) Scc))
    (hcs : ∀ i, P.CallRec hl (childDesc P hl h Lr Lc Li desc i) (cs i) (teleWeights (P.A h)))
    (hO : ∀ i, (cs i).opCount ≤ On P h Lr Lc (Lch P h Li)) :
    (invC P hl h Lr Lc Li Scc hh desc cs hcs (wordI P hl h hk Lr Lc Li Scc desc 0)
      (wordI P hl h hk Lr Lc Li Scc desc 1)).opCount ≤ On P (h + 1) Lr Lc Li := by
  have h0 := opCount_wordI_le' P hl h hk Lr Lc Li Scc desc 0
  have h1 := opCount_wordI_le' P hl h hk Lr Lc Li Scc desc 1
  have hI := opCount_invC_le P hl h Lr Lc Li Scc hh desc cs hcs
    (wordI P hl h hk Lr Lc Li Scc desc 0) (wordI P hl h hk Lr Lc Li Scc desc 1) hO
  rw [On_succ]
  unfold wordO
  omega

omit [DecidableEq Scc] [Rk Scc] in
/-- The scratch of the child calls is part of their wires. -/
lemma card_le_card_CW (h' Lr' Lc' Li' : ℕ) :
    Fintype.card Scc ≤ Fintype.card (P.CW h' Lr' Lc' Li' Scc) :=
  Fintype.card_le_of_injective (CallW.sc : Scc → P.CW h' Lr' Lc' Li' Scc) fun a b hab => by
    simpa [CallW.sc] using hab

/-- **The wire step**: if the wires of a child call with scratch `Scc` are at most `Wn P h`, the
wires of the invocation (whose child calls share the scratch `Scc`) are at most `Wn P (h + 1)`. -/
theorem card_CW_succ_le_Wn
    (hW : Fintype.card (P.CW h Lr Lc (Lch P h Li) Scc) ≤ Wn P h Lr Lc (Lch P h Li)) :
    Fintype.card (P.CW (h + 1) Lr Lc Li (ScN P h Lr Lc Li Scc)) ≤ Wn P (h + 1) Lr Lc Li := by
  have e := card_IW P h Lr Lc Li Scc
  have hs := card_le_card_CW P Scc h Lr Lc (Lch P h Li)
  change Fintype.card (IW P h Lr Lc Li Scc) ≤ _
  rw [e, Wn_succ]
  omega

end Step

end Level

end Graded
