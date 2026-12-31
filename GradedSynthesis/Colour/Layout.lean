import GradedSynthesis.Colour.Blk
import GradedSynthesis.Lookup.SelMap
import GradedSynthesis.GNode.FourScale
import GradedSynthesis.LeafCall.Wires

/-!
# The wires of one colour operation at the last internal level

One colour operation of a node at height one (Section 4.4) on a single wire set `CWr`:

* persistent wires `PP`: the label of the selected description, four selector wires, the
  direction and the enable of the operation, and the node's signal ⊕ graded data `WN ⊕ DQ`
  (coins, flag, second address register `r`, child work, grade, first address register `p`,
  child data);
* ancillas `PA`: the scratch of the selected leaf call (program register, interpreter
  temporaries, correction workspace, ports, low indicators), the two mode wires of the call,
  the six resource registers (two per call), and the outputs and work wires of three computed
  bit registers (`n1`, `n2`, `n3` work wires).

The leaf lookup reads the **compact address** `LeafCall.AdG h j`: the first register `p` and the
`j` intra-group bits of `r`, `n = h + 2j` bits, split by `eA h j bexp` into a high part of
`hiA h j bexp = n - a` bits and a low part of `loA h j bexp = a = ⌊(n - 2·bexp - 4)/2⌋` bits.
The `h` group bits of `r` are read only by the colour test; the lookup width is
`wd (hiA h j bexp) (loA h j bexp) K`.

`callC d` places the selected leaf call `d` (`d = 0, 1, 2`): its label on the label, its high
and low address on the compact address wires (`adC`), its leaf wires on the child work and data,
its modes on the mode wires and its two resources on the slots `(d, false)`, `(d, true)`; all
calls share every other wire.
-/

open Matrix

set_option linter.unusedSectionVars false
set_option synthInstance.maxSize 16384

namespace Graded

namespace Colour

open Prog SelLeaf

/-! ### The compact address and its split -/

/-- The low length of the compact address, `a = ⌊(n - 2β - 4)/2⌋` with `n = h + 2j`
(natural-number subtraction). -/
def loA (h j β : ℕ) : ℕ := (h + 2 * j - 2 * β - 4) / 2

/-- The high length of the compact address, `n - a`. -/
def hiA (h j β : ℕ) : ℕ := h + 2 * j - loA h j β

lemma hiA_add_loA (h j β : ℕ) : hiA h j β + loA h j β = h + 2 * j := by
  unfold hiA loA
  omega

lemma card_AdG (h j : ℕ) : Fintype.card (LeafCall.AdG h j) = h + 2 * j := by
  simp only [LeafCall.AdG, FW, Fintype.card_sum, Fintype.card_fin]
  omega

/-- **The split of the compact address** into its high and low parts. -/
noncomputable def eA (h j β : ℕ) : LeafCall.AdG h j ≃ Fin (hiA h j β) ⊕ Fin (loA h j β) :=
  LeafCall.eAdOf _ _ _ (by rw [hiA_add_loA, card_AdG])

/-- **The compact address** of a pair: `p` and the intra-group bits of `r`. -/
def addrC {h j : ℕ} (p r : Bits (FW h j)) : Bits (LeafCall.AdG h j) := Sum.elim p (r ∘ Sum.inr)

variable (bexp m K L h j : ℕ) (C : Type) [Fintype C] [DecidableEq C] (n1 n2 n3 : ℕ)

/-- The persistent wires: label, selector, direction and enable, then the node's wires. -/
abbrev PP : Type := (Fin L ⊕ (Fin 4 ⊕ Fin 2)) ⊕ (WN h j (LW m) ⊕ DQ h j (Fin bexp))

/-- The call's scratch: program register, interpreter temporaries, correction workspace,
ports and low indicators. -/
abbrev ScW : Type :=
  (Fin K ⊕ Fin (Micro.tL bexp m K)) ⊕
    (C ⊕ (Fin (LeafCall.wd (hiA h j bexp) (loA h j bexp) K) ⊕
      (Fin (LeafCall.wd (hiA h j bexp) (loA h j bexp) K) ⊕ Bits (Fin (loA h j bexp)))))

/-- The ancillas: the call's scratch, its two mode wires, the six resource registers and three
computed-bit registers (outputs ⊕ work). -/
abbrev PA : Type :=
  ScW bexp m K h j C ⊕ (Fin 2 ⊕ ((Fin 3 × (Bool × Fin (LeafCall.wd (hiA h j bexp) (loA h j bexp) K +
    LeafCall.wd (hiA h j bexp) (loA h j bexp) K))) ⊕
      ((Fin 6 ⊕ Fin n1) ⊕ ((Fin 1 ⊕ Fin n2) ⊕ (Fin 1 ⊕ Fin n3)))))

/-- **The wires of one colour operation.** -/
abbrev CWr : Type := PP bexp m L h j ⊕ PA bexp m K h j C n1 n2 n3

variable {bexp m K L h j C n1 n2 n3}

/-! ### Named wires -/

section Names

variable (bexp m K L h j C n1 n2 n3)

/-- The label. -/
def labC (i : Fin L) : CWr bexp m K L h j C n1 n2 n3 := .inl (.inl (.inl i))
/-- The selector wires. -/
def selC (s : Fin 4) : CWr bexp m K L h j C n1 n2 n3 := .inl (.inl (.inr (.inl s)))
/-- The direction (`0`) and the enable (`1`). -/
def mdC (i : Fin 2) : CWr bexp m K L h j C n1 n2 n3 := .inl (.inl (.inr (.inr i)))
/-- The node's wires. -/
def nodC (v : WN h j (LW m) ⊕ DQ h j (Fin bexp)) : CWr bexp m K L h j C n1 n2 n3 := .inl (.inr v)
/-- The coins. -/
def coinC (c : Fin 2) : CWr bexp m K L h j C n1 n2 n3 := nodC bexp m K L h j C n1 n2 n3 (.inl (.inl c))
/-- The flag. -/
def flagC : CWr bexp m K L h j C n1 n2 n3 := nodC bexp m K L h j C n1 n2 n3 (.inl (.inr (.inl ())))
/-- The second address register. -/
def rC (v : FW h j) : CWr bexp m K L h j C n1 n2 n3 :=
  nodC bexp m K L h j C n1 n2 n3 (.inl (.inr (.inr (.inl v))))
/-- The child work. -/
def cwC (w : LW m) : CWr bexp m K L h j C n1 n2 n3 :=
  nodC bexp m K L h j C n1 n2 n3 (.inl (.inr (.inr (.inr w))))
/-- The grade. -/
def gC : CWr bexp m K L h j C n1 n2 n3 := nodC bexp m K L h j C n1 n2 n3 (.inr (.inl ()))
/-- The first address register. -/
def pC (v : FW h j) : CWr bexp m K L h j C n1 n2 n3 :=
  nodC bexp m K L h j C n1 n2 n3 (.inr (.inr (.inl v)))
/-- The child data. -/
def cdC (d : Fin bexp) : CWr bexp m K L h j C n1 n2 n3 :=
  nodC bexp m K L h j C n1 n2 n3 (.inr (.inr (.inr d)))
/-- The call's scratch. -/
def scC (v : ScW bexp m K h j C) : CWr bexp m K L h j C n1 n2 n3 := .inr (.inl v)
/-- The call's mode wires. -/
def muC (i : Fin 2) : CWr bexp m K L h j C n1 n2 n3 := .inr (.inr (.inl i))
/-- The resource registers. -/
def resC (d : Fin 3) (b : Bool) (k : Fin (LeafCall.wd (hiA h j bexp) (loA h j bexp) K +
    LeafCall.wd (hiA h j bexp) (loA h j bexp) K)) : CWr bexp m K L h j C n1 n2 n3 :=
  .inr (.inr (.inr (.inl (d, b, k))))
/-- The first computed-bit register (outputs ⊕ work). -/
def l1C (v : Fin 6 ⊕ Fin n1) : CWr bexp m K L h j C n1 n2 n3 := .inr (.inr (.inr (.inr (.inl v))))
/-- The second computed-bit register. -/
def l2C (v : Fin 1 ⊕ Fin n2) : CWr bexp m K L h j C n1 n2 n3 :=
  .inr (.inr (.inr (.inr (.inr (.inl v)))))
/-- The third computed-bit register. -/
def l3C (v : Fin 1 ⊕ Fin n3) : CWr bexp m K L h j C n1 n2 n3 :=
  .inr (.inr (.inr (.inr (.inr (.inr v)))))

end Names

/-- The block-index wires as one register of `h + j` bits. -/
def eF (h j : ℕ) : Fin (h + j) ≃ FW h j := finSumFinEquiv.symm

/-- The compact address among the node's wires: `p`, then the intra-group bits of `r`. -/
def adN : LeafCall.AdG h j → WN h j (LW m) ⊕ DQ h j (Fin bexp)
  | .inl v => .inr (.inr (.inl v))
  | .inr u => .inl (.inr (.inr (.inl (.inr u))))

/-- **The compact address wires**: `p`, then the intra-group bits of `r`. -/
def adC (x : LeafCall.AdG h j) : CWr bexp m K L h j C n1 n2 n3 :=
  nodC bexp m K L h j C n1 n2 n3 (adN x)

lemma adN_injective : Function.Injective (adN (bexp := bexp) (m := m) (h := h) (j := j)) := by
  rintro (v | u) (v' | u') hvu <;> simp_all [adN]

lemma adC_injective : Function.Injective (adC (bexp := bexp) (m := m) (K := K) (L := L)
    (h := h) (j := j) (C := C) (n1 := n1) (n2 := n2) (n3 := n3)) := by
  intro x y hxy
  simp only [adC, nodC, Sum.inl.injEq, Sum.inr.injEq] at hxy
  exact adN_injective hxy

lemma adC_inl (v : FW h j) : adC (bexp := bexp) (m := m) (K := K) (L := L) (C := C) (n1 := n1)
    (n2 := n2) (n3 := n3) (.inl v) = pC bexp m K L h j C n1 n2 n3 v := rfl

lemma adC_inr (u : Fin j) : adC (bexp := bexp) (m := m) (K := K) (L := L) (C := C) (n1 := n1)
    (n2 := n2) (n3 := n3) (.inr u) = rC bexp m K L h j C n1 n2 n3 (.inr u) := rfl

section AdN

variable (x : LeafCall.AdG h j)

@[simp] lemma adN_ne_cw (w : LW m) :
    adN (bexp := bexp) x ≠ .inl (.inr (.inr (.inr w))) := by
  rcases x with v | u <;> simp [adN]

@[simp] lemma cw_ne_adN (w : LW m) :
    (.inl (.inr (.inr (.inr w))) : WN h j (LW m) ⊕ DQ h j (Fin bexp)) ≠ adN x := by
  rcases x with v | u <;> simp [adN]

@[simp] lemma adN_ne_cd (e : Fin bexp) :
    adN (m := m) x ≠ .inr (.inr (.inr e)) := by
  rcases x with v | u <;> simp [adN]

@[simp] lemma cd_ne_adN (e : Fin bexp) :
    (.inr (.inr (.inr e)) : WN h j (LW m) ⊕ DQ h j (Fin bexp)) ≠ adN x := by
  rcases x with v | u <;> simp [adN]

@[simp] lemma adN_eA_iff (x y : Fin (hiA h j bexp) ⊕ Fin (loA h j bexp)) :
    adN (bexp := bexp) (m := m) ((eA h j bexp).symm x) = adN ((eA h j bexp).symm y) ↔ x = y :=
  ⟨fun hxy => (eA h j bexp).symm.injective (adN_injective hxy), fun hxy => by rw [hxy]⟩

end AdN

/-- **The placement of call `d`.** -/
noncomputable def callC (d : Fin 3) :
    SW bexp m K L (hiA h j bexp) (loA h j bexp) C → CWr bexp m K L h j C n1 n2 n3
  | .inl (.inl (.inl (.inl μ))) => muC bexp m K L h j C n1 n2 n3 μ
  | .inl (.inl (.inl (.inr (.inl k)))) => scC bexp m K L h j C n1 n2 n3 (.inl (.inl k))
  | .inl (.inl (.inl (.inr (.inr (.inl w))))) => cwC bexp m K L h j C n1 n2 n3 w
  | .inl (.inl (.inl (.inr (.inr (.inr x))))) => cdC bexp m K L h j C n1 n2 n3 x
  | .inl (.inl (.inr τ)) => scC bexp m K L h j C n1 n2 n3 (.inl (.inr τ))
  | .inl (.inr c) => scC bexp m K L h j C n1 n2 n3 (.inr (.inl c))
  | .inr (.inl i) => labC bexp m K L h j C n1 n2 n3 i
  | .inr (.inr (.inl a)) => adC ((eA h j bexp).symm (.inl a))
  | .inr (.inr (.inr (.inl a))) => adC ((eA h j bexp).symm (.inr a))
  | .inr (.inr (.inr (.inr (.inl t)))) => scC bexp m K L h j C n1 n2 n3 (.inr (.inr (.inl t)))
  | .inr (.inr (.inr (.inr (.inr (.inl t))))) =>
      scC bexp m K L h j C n1 n2 n3 (.inr (.inr (.inr (.inl t))))
  | .inr (.inr (.inr (.inr (.inr (.inr (.inl β)))))) =>
      scC bexp m K L h j C n1 n2 n3 (.inr (.inr (.inr (.inr β))))
  | .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl k))))))) =>
      resC bexp m K L h j C n1 n2 n3 d false k
  | .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr k))))))) =>
      resC bexp m K L h j C n1 n2 n3 d true k

lemma callC_injective (d : Fin 3) :
    Function.Injective (callC (bexp := bexp) (m := m) (K := K) (L := L) (h := h) (j := j)
      (C := C) (n1 := n1) (n2 := n2) (n3 := n3) d) := by
  intro x y hxy
  rcases x with (((μ | k | w | x) | τ) | c) | (i | a | a | t | t | β | k | k) <;>
  rcases y with (((μ' | k' | w' | x') | τ') | c') | (i' | a' | a' | t' | t' | β' | k' | k') <;>
  simp_all [callC, muC, scC, cwC, cdC, labC, adC, nodC, resC]

/-- The selected-child space of the node inside the wires. -/
def qC : XQ h j (LW m) (Fin bexp) → CWr bexp m K L h j C n1 n2 n3 :=
  fun v => nodC bexp m K L h j C n1 n2 n3 (eP (.inr (.inr v)))

lemma qC_injective : Function.Injective (qC (bexp := bexp) (m := m) (K := K) (L := L) (h := h)
    (j := j) (C := C) (n1 := n1) (n2 := n2) (n3 := n3)) := by
  intro x y hxy
  simp only [qC, nodC, Sum.inl.injEq, Sum.inr.injEq] at hxy
  have := eP.injective hxy
  simpa using this

end Colour

end Graded
