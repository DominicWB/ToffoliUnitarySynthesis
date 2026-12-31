import GradedSynthesis.Level.Call

/-!
# The wires of one colour operation with an abstract call

One colour operation of a node (Sections 4.2–4.4, Eqs. (58), (64) and (68)) whose three selected
calls are calls of the level below (`Level.Call`), on a single wire set `CWg`:

* persistent wires `PPg`: the read-only region `Ro` of the calls (it contains the label of the
  selected description; at the leaf it also holds the correction workspace), four selector wires,
  the direction and the enable of the operation, and the node's signal ⊕ graded data `WN ⊕ DQ`
  (coins, flag, second address register `r`, child work `CW`, grade, first address register `p`,
  child data `CD`);
* ancillas `PAg`: the scratch `Sc` of a call (shared by the three calls), the two mode wires of
  the calls, the resource registers of the three calls (`nb` registers of `2·wr` qubits per
  call), and the outputs and work wires of three computed-bit registers (`n1`, `n2`, `n3` work
  wires).

The read-only region `Rc` of a call is placed by an embedding `ro` into the read-only region `Ro`
of the colour ⊕ the colour's own direction and enable wires (`rmC`): a call may read the
direction of the colour itself, as the compact table of a colour selected by the direction does.
The inner label `Fin Li` of a call is placed on the **compact address** wires (the first register
`p` and the `j` intra-group bits of `r`, `LeafCall.AdG h j`) by an embedding `ad`: for a call of a
node `ad` is the identification `eAd` of the `h + 2j` address bits, at the leaf it is the split
of the compact address into its high and low parts (`eAdLeaf`). The `h` group bits of `r` are
read only by the colour test. `callG ro ad d` places call `d` (`d = 0, 1, 2`): its read-only
region through `ro`, its inner label on the address wires through `ad`, its modes on the calls'
mode wires, its persistent wires on the child work and data, its resource `(b, i)` on the slot
`(d, b, i)` and its scratch on the shared scratch. The family of child operators selected through
the call is `famG ro ad U`: at the read-only value and modes `x` of the colour and the pair
`(p, r)`, the operator `U` of `x` read through `ro` and the compact address of `(p, r)` read
through `ad`.
-/

open Matrix

set_option linter.unusedSectionVars false
set_option synthInstance.maxSize 16384

namespace Graded

namespace Level

open Prog Colour

section Types

variable (Ro : Type) (h j : ℕ) (CW CD Sc : Type) (nb wr n1 n2 n3 : ℕ)

/-- The persistent wires: read-only region (label), selector, direction and enable, then the
node's wires. -/
abbrev PPg : Type := (Ro ⊕ (Fin 4 ⊕ Fin 2)) ⊕ (WN h j CW ⊕ DQ h j CD)

/-- The ancillas: the shared scratch of the calls, their two mode wires, the resource registers
of the three calls and three computed-bit registers (outputs ⊕ work). -/
abbrev PAg : Type :=
  Sc ⊕ (Fin 2 ⊕ ((Fin 3 × (Fin nb × Fin (wr + wr))) ⊕
    ((Fin 6 ⊕ Fin n1) ⊕ ((Fin 1 ⊕ Fin n2) ⊕ (Fin 1 ⊕ Fin n3)))))

/-- **The wires of one colour operation with an abstract call.** -/
abbrev CWg : Type := PPg Ro h j CW CD ⊕ PAg Sc nb wr n1 n2 n3

end Types

/-- **The full compact address as an inner label**: bit `i` of the inner label is the `i`-th
wire of `p` followed by the intra-group bits of `r` (the placement for a call of a node). -/
def eAd (h j : ℕ) : Fin (h + 2 * j) ≃ LeafCall.AdG h j :=
  (finCongr (by ring : h + 2 * j = (h + j) + j)).trans
    (finSumFinEquiv.symm.trans (Equiv.sumCongr finSumFinEquiv.symm (Equiv.refl _)))

/-- **The split compact address as an inner label** (the placement for a leaf call): the first
`hiA h j β` bits of the inner label are the high part and the last `loA h j β` bits the low part
of the compact address, split by `Colour.eA`. -/
noncomputable def eAdLeaf (h j β : ℕ) : Fin (hiA h j β + loA h j β) ≃ LeafCall.AdG h j :=
  finSumFinEquiv.symm.trans (eA h j β).symm

/-- **The compact address of a pair** `(p, r)` read as an inner label through `ad`. -/
def adrG {h j Li : ℕ} (ad : Fin Li ↪ LeafCall.AdG h j) (p r : Bits (FW h j)) : Bits (Fin Li) :=
  addrC p r ∘ ad

/-- **The read-only value and the modes of a control value** `c` of a colour (read-only region,
selector, direction and enable): the read-only value, then the direction and the enable. -/
def rmS {Ro : Type} (c : Bits (Ro ⊕ (Fin 4 ⊕ Fin 2))) : Bits (Ro ⊕ Fin 2) :=
  Sum.elim (c ∘ Sum.inl) (c ∘ Sum.inr ∘ Sum.inr)

/-- **The child family selected through a call**: at the read-only value and modes `x` of the
colour and the pair `(p, r)`, the call's operator of the value `x ∘ ro` of its read-only region
and of the compact address of `(p, r)` read through `ad`. -/
def famG {Ro Rc : Type} {h j Li : ℕ} {CX : Type} (ro : Rc ↪ Ro ⊕ Fin 2)
    (ad : Fin Li ↪ LeafCall.AdG h j) (U : Bits (Rc ⊕ Fin Li) → Op CX) (x : Bits (Ro ⊕ Fin 2))
    (p r : Bits (FW h j)) : Op CX :=
  U (Sum.elim (x ∘ ro) (adrG ad p r))

namespace CWg

variable {Ro : Type} {h j : ℕ} {CW CD Sc : Type} {nb wr n1 n2 n3 : ℕ}

/-! ### Named wires -/

section Names

variable (Ro h j CW CD Sc nb wr n1 n2 n3)

/-- The read-only region (label). -/
def labC (i : Ro) : CWg Ro h j CW CD Sc nb wr n1 n2 n3 := .inl (.inl (.inl i))
/-- The selector wires. -/
def selC (s : Fin 4) : CWg Ro h j CW CD Sc nb wr n1 n2 n3 := .inl (.inl (.inr (.inl s)))
/-- The direction (`0`) and the enable (`1`). -/
def mdC (i : Fin 2) : CWg Ro h j CW CD Sc nb wr n1 n2 n3 := .inl (.inl (.inr (.inr i)))
/-- The node's wires. -/
def nodC (v : WN h j CW ⊕ DQ h j CD) : CWg Ro h j CW CD Sc nb wr n1 n2 n3 := .inl (.inr v)
/-- The coins. -/
def coinC (c : Fin 2) : CWg Ro h j CW CD Sc nb wr n1 n2 n3 :=
  nodC Ro h j CW CD Sc nb wr n1 n2 n3 (.inl (.inl c))
/-- The flag. -/
def flagC : CWg Ro h j CW CD Sc nb wr n1 n2 n3 :=
  nodC Ro h j CW CD Sc nb wr n1 n2 n3 (.inl (.inr (.inl ())))
/-- The second address register. -/
def rC (v : FW h j) : CWg Ro h j CW CD Sc nb wr n1 n2 n3 :=
  nodC Ro h j CW CD Sc nb wr n1 n2 n3 (.inl (.inr (.inr (.inl v))))
/-- The child work. -/
def cwC (x : CW) : CWg Ro h j CW CD Sc nb wr n1 n2 n3 :=
  nodC Ro h j CW CD Sc nb wr n1 n2 n3 (.inl (.inr (.inr (.inr x))))
/-- The grade. -/
def gC : CWg Ro h j CW CD Sc nb wr n1 n2 n3 := nodC Ro h j CW CD Sc nb wr n1 n2 n3 (.inr (.inl ()))
/-- The first address register. -/
def pC (v : FW h j) : CWg Ro h j CW CD Sc nb wr n1 n2 n3 :=
  nodC Ro h j CW CD Sc nb wr n1 n2 n3 (.inr (.inr (.inl v)))
/-- The child data. -/
def cdC (d : CD) : CWg Ro h j CW CD Sc nb wr n1 n2 n3 :=
  nodC Ro h j CW CD Sc nb wr n1 n2 n3 (.inr (.inr (.inr d)))
/-- The shared scratch of the calls. -/
def scC (v : Sc) : CWg Ro h j CW CD Sc nb wr n1 n2 n3 := .inr (.inl v)
/-- The calls' mode wires (`modeOp`: `(1, 0)` forward, `(0, 1)` adjoint). -/
def muC (i : Fin 2) : CWg Ro h j CW CD Sc nb wr n1 n2 n3 := .inr (.inr (.inl i))
/-- The resource registers: register `b` of call `d`. -/
def resC (d : Fin 3) (b : Fin nb) (k : Fin (wr + wr)) : CWg Ro h j CW CD Sc nb wr n1 n2 n3 :=
  .inr (.inr (.inr (.inl (d, b, k))))
/-- The first computed-bit register (outputs ⊕ work). -/
def l1C (v : Fin 6 ⊕ Fin n1) : CWg Ro h j CW CD Sc nb wr n1 n2 n3 :=
  .inr (.inr (.inr (.inr (.inl v))))
/-- The second computed-bit register. -/
def l2C (v : Fin 1 ⊕ Fin n2) : CWg Ro h j CW CD Sc nb wr n1 n2 n3 :=
  .inr (.inr (.inr (.inr (.inr (.inl v)))))
/-- The third computed-bit register. -/
def l3C (v : Fin 1 ⊕ Fin n3) : CWg Ro h j CW CD Sc nb wr n1 n2 n3 :=
  .inr (.inr (.inr (.inr (.inr (.inr v)))))

/-- The read-only region ⊕ the direction (`0`) and the enable (`1`) of the colour. -/
def rmC (x : Ro ⊕ Fin 2) : CWg Ro h j CW CD Sc nb wr n1 n2 n3 :=
  Sum.elim (labC Ro h j CW CD Sc nb wr n1 n2 n3) (mdC Ro h j CW CD Sc nb wr n1 n2 n3) x

/-- The child wires: child work, then child data. -/
def qL : CW ⊕ CD → CWg Ro h j CW CD Sc nb wr n1 n2 n3 :=
  Sum.elim (cwC Ro h j CW CD Sc nb wr n1 n2 n3) (cdC Ro h j CW CD Sc nb wr n1 n2 n3)

end Names

lemma qL_injective : Function.Injective (qL Ro h j CW CD Sc nb wr n1 n2 n3) := by
  rintro (a | a) (b | b) hab <;> simp_all [qL, cwC, cdC, nodC]

lemma rmC_injective : Function.Injective (rmC Ro h j CW CD Sc nb wr n1 n2 n3) := by
  rintro (a | a) (b | b) hab <;> simp_all [rmC, labC, mdC]

/-- The compact address among the node's wires: `p`, then the intra-group bits of `r`. -/
def adN : LeafCall.AdG h j → WN h j CW ⊕ DQ h j CD
  | .inl v => .inr (.inr (.inl v))
  | .inr u => .inl (.inr (.inr (.inl (.inr u))))

/-- **The compact address wires**: `p`, then the intra-group bits of `r`. -/
def adC (x : LeafCall.AdG h j) : CWg Ro h j CW CD Sc nb wr n1 n2 n3 :=
  nodC Ro h j CW CD Sc nb wr n1 n2 n3 (adN x)

lemma adN_injective : Function.Injective (adN (h := h) (j := j) (CW := CW) (CD := CD)) := by
  rintro (v | u) (v' | u') hvu <;> simp_all [adN]

lemma adC_injective : Function.Injective (adC (Ro := Ro) (h := h) (j := j) (CW := CW) (CD := CD)
    (Sc := Sc) (nb := nb) (wr := wr) (n1 := n1) (n2 := n2) (n3 := n3)) := by
  intro x y hxy
  simp only [adC, nodC, Sum.inl.injEq, Sum.inr.injEq] at hxy
  exact adN_injective hxy

lemma adC_inl (v : FW h j) : adC (Ro := Ro) (CW := CW) (CD := CD) (Sc := Sc) (nb := nb) (wr := wr)
    (n1 := n1) (n2 := n2) (n3 := n3) (.inl v) = pC Ro h j CW CD Sc nb wr n1 n2 n3 v := rfl

lemma adC_inr (u : Fin j) : adC (Ro := Ro) (CW := CW) (CD := CD) (Sc := Sc) (nb := nb) (wr := wr)
    (n1 := n1) (n2 := n2) (n3 := n3) (.inr u) = rC Ro h j CW CD Sc nb wr n1 n2 n3 (.inr u) := rfl

/-! ### The placement of a call -/

/-- **The placement of call `d`**: read-only region through `ro` on the read-only region and the
mode wires of the colour, inner label on the compact address wires through `ad`, modes on the
calls' mode wires, persistent wires on the child wires, resource `(b, i)` on the slot `(d, b, i)`
and scratch on the shared scratch. -/
def callG {Rc : Type} {Li : ℕ} (ro : Rc ↪ Ro ⊕ Fin 2) (ad : Fin Li ↪ LeafCall.AdG h j)
    (d : Fin 3) : CallW Rc Li (CW ⊕ CD) nb wr Sc → CWg Ro h j CW CD Sc nb wr n1 n2 n3
  | .inl (.inl i) => rmC Ro h j CW CD Sc nb wr n1 n2 n3 (ro i)
  | .inl (.inr i) => adC (ad i)
  | .inr (.inl i) => muC Ro h j CW CD Sc nb wr n1 n2 n3 i
  | .inr (.inr (.inl (.inl x))) => cwC Ro h j CW CD Sc nb wr n1 n2 n3 x
  | .inr (.inr (.inl (.inr x))) => cdC Ro h j CW CD Sc nb wr n1 n2 n3 x
  | .inr (.inr (.inr (.inl bk))) => resC Ro h j CW CD Sc nb wr n1 n2 n3 d bk.1 bk.2
  | .inr (.inr (.inr (.inr s))) => scC Ro h j CW CD Sc nb wr n1 n2 n3 s

lemma callG_injective {Rc : Type} {Li : ℕ} (ro : Rc ↪ Ro ⊕ Fin 2)
    (ad : Fin Li ↪ LeafCall.AdG h j) (d : Fin 3) :
    Function.Injective (callG (CW := CW) (CD := CD) (Sc := Sc) (nb := nb) (wr := wr)
      (n1 := n1) (n2 := n2) (n3 := n3) ro ad d) := by
  have he := ad.injective
  have hr := ro.injective
  intro x y hxy
  rcases x with (i | i) | (i | ((x | x) | (⟨b, k⟩ | s))) <;>
  rcases y with (i' | i') | (i' | ((y | y) | (⟨b', k'⟩ | s'))) <;>
  simp only [callG] at hxy <;>
  first
  | (have e := hr (rmC_injective hxy); subst e; rfl)
  | (have e := he (adC_injective hxy); subst e; rfl)
  | (revert hxy
     (try generalize ro i = a)
     (try generalize ro i' = a')
     (try generalize ad i = a)
     (try generalize ad i' = a')
     (try rcases a with a | a) <;> (try rcases a' with a' | a') <;>
       simp [rmC, labC, mdC, adC, adN, nodC, muC, cwC, cdC, resC, scC])

/-- The persistent wires of a call are the child wires. -/
lemma callG_per {Rc : Type} {Li : ℕ} (ro : Rc ↪ Ro ⊕ Fin 2) (ad : Fin Li ↪ LeafCall.AdG h j)
    (d : Fin 3) :
    callG (CW := CW) (CD := CD) (Sc := Sc) (nb := nb) (wr := wr) (n1 := n1) (n2 := n2)
      (n3 := n3) ro ad d ∘ CallW.per = qL Ro h j CW CD Sc nb wr n1 n2 n3 := by
  funext x; rcases x with x | x <;> rfl

/-- The selected-child space of the node inside the wires. -/
def qC : XQ h j CW CD → CWg Ro h j CW CD Sc nb wr n1 n2 n3 :=
  fun v => nodC Ro h j CW CD Sc nb wr n1 n2 n3 (eP (.inr (.inr v)))

lemma qC_injective : Function.Injective (qC (Ro := Ro) (h := h) (j := j) (CW := CW) (CD := CD)
    (Sc := Sc) (nb := nb) (wr := wr) (n1 := n1) (n2 := n2) (n3 := n3)) := by
  intro x y hxy
  simp only [qC, nodC, Sum.inl.injEq, Sum.inr.injEq] at hxy
  have := eP.injective hxy
  simpa using this

end CWg

end Level

end Graded
