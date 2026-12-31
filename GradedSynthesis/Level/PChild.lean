import GradedSynthesis.Level.PMidT

/-!
# The enabled direction-selected child with an abstract call

On the wires of one colour operation (`Level/PLayout.lean`), the selection `selT U t` of
Section 4.1, controlled by a computed enable, is one
selected call between classical gate lists:

1. the colour test: a Boolean program (`colQ`, `2h` gates) loads `e = qe ∧ colour(p, r) = t`
   from the enable `qe` and the group bits of the two address registers into a fresh wire;
2. the call's mode wires receive `(e ∧ g, e ∧ ¬g)` (`muG`), `g` the grade, so that the call
   applies `U_{pr}` on grade one, `U_{pr}ᴴ` on grade zero and the identity when `e` is false
   (`modeOp`, Eq. (D4));
3. the selected call;
4. the mode wires are erased, the grade is flipped by `e`, and the colour test is uncomputed.

All gates are `X`, CNOT or Toffoli. `liftOp_callG_callOp`: a call placed by `callG ro ad d` acts as
the register-local operator `callA ro ad U` on the child wires. `child_nf`: on inputs whose computed
wires and mode wires are clean, the steps around the call's operator act as the normal form
`mono (togC t) 1 * blk qL (achild t ro ad U)`: the grade flipped where `e` holds, and on the child
wires `U` or `Uᴴ` of the read-only value and modes and the compact address (`famG ro ad U`).
-/

open Matrix

set_option linter.unusedSectionVars false
set_option synthInstance.maxSize 16384

namespace Graded

namespace Level

namespace CWg

open Prog Node Logical Colour

/-! ### The steps of the enabled child -/

variable {Ro : Type} [Fintype Ro] [DecidableEq Ro] {h j : ℕ} {CW CD Sc : Type} [Fintype CW] [DecidableEq CW]
  [Fintype CD] [DecidableEq CD] [Fintype Sc] [DecidableEq Sc] {nb wr : ℕ} {n1 n3 : ℕ}

section Steps

variable (Ro h j CW CD Sc nb wr n1 n3)

/-- The computed enable of the call (output of the colour test). -/
def enC : CWg Ro h j CW CD Sc nb wr n1 (2 * h) n3 := l2C Ro h j CW CD Sc nb wr n1 (2 * h) n3 (.inl 0)

/-- The enable of the single call of `Q_t` (output `0` of the branch controls). -/
def qeC : CWg Ro h j CW CD Sc nb wr n1 (2 * h) n3 := l1C Ro h j CW CD Sc nb wr n1 (2 * h) n3 (.inl 0)

/-- The inputs of the colour test: the enable `qe`, the group bits of `p` and of `r`. -/
def inpCol : Fin (2 * h + 1) → CWg Ro h j CW CD Sc nb wr n1 (2 * h) n3 :=
  (Sum.elim (fun _ => qeC Ro h j CW CD Sc nb wr n1 n3)
    (Sum.elim (fun i => pC Ro h j CW CD Sc nb wr n1 (2 * h) n3 (.inl i))
      (fun i => rC Ro h j CW CD Sc nb wr n1 (2 * h) n3 (.inl i)))) ∘ (eIQ h).symm

/-- The outputs and work wires of the colour test. -/
def l2W (t : Fin h → Bool) : Fin 1 ⊕ Fin (colQGates h t).length →
    CWg Ro h j CW CD Sc nb wr n1 (2 * h) n3 :=
  fun v => l2C Ro h j CW CD Sc nb wr n1 (2 * h) n3 (Sum.map id (finCongr (length_colQGates h t)) v)

/-- **The colour test**, loaded into its register. -/
noncomputable def colL (t : Fin h → Bool) : List (Gate (CWg Ro h j CW CD Sc nb wr n1 (2 * h) n3)) :=
  ploadC (inpCol Ro h j CW CD Sc nb wr n1 n3) (l2W Ro h j CW CD Sc nb wr n1 n3 t) (colQ h t)

/-- **The mode wires of the call**: `(e ∧ g, e ∧ ¬g)` from the computed enable and the grade. -/
def muG : List (Gate (CWg Ro h j CW CD Sc nb wr n1 (2 * h) n3)) :=
  [Gate.toffoli (enC Ro h j CW CD Sc nb wr n1 n3) (gC Ro h j CW CD Sc nb wr n1 (2 * h) n3)
      (muC Ro h j CW CD Sc nb wr n1 (2 * h) n3 0),
    Gate.x (gC Ro h j CW CD Sc nb wr n1 (2 * h) n3),
    Gate.toffoli (enC Ro h j CW CD Sc nb wr n1 n3) (gC Ro h j CW CD Sc nb wr n1 (2 * h) n3)
      (muC Ro h j CW CD Sc nb wr n1 (2 * h) n3 1),
    Gate.x (gC Ro h j CW CD Sc nb wr n1 (2 * h) n3)]

/-- The grade flip where the call is enabled. -/
def flipG : List (Gate (CWg Ro h j CW CD Sc nb wr n1 (2 * h) n3)) :=
  [Gate.cnot (enC Ro h j CW CD Sc nb wr n1 n3) (gC Ro h j CW CD Sc nb wr n1 (2 * h) n3)]

/-- The gates before the call of the child. -/
noncomputable def childPre (t : Fin h → Bool) : List (Gate (CWg Ro h j CW CD Sc nb wr n1 (2 * h) n3)) :=
  colL Ro h j CW CD Sc nb wr n1 n3 t ++ muG Ro h j CW CD Sc nb wr n1 n3

/-- The gates after the call of the child. -/
noncomputable def childPost (t : Fin h → Bool) : List (Gate (CWg Ro h j CW CD Sc nb wr n1 (2 * h) n3)) :=
  (muG Ro h j CW CD Sc nb wr n1 n3).reverse ++ flipG Ro h j CW CD Sc nb wr n1 n3 ++
    (colL Ro h j CW CD Sc nb wr n1 n3 t).reverse

/-- The first address register `p` read on the colour wires. -/
def pV (z : Bits (CWg Ro h j CW CD Sc nb wr n1 (2 * h) n3)) : Bits (FW h j) :=
  fun v => z (pC Ro h j CW CD Sc nb wr n1 (2 * h) n3 v)

/-- The second address register `r` read on the colour wires. -/
def rV (z : Bits (CWg Ro h j CW CD Sc nb wr n1 (2 * h) n3)) : Bits (FW h j) :=
  fun v => z (rC Ro h j CW CD Sc nb wr n1 (2 * h) n3 v)

/-- Reading the compact address wires. -/
lemma read_adC (z : Bits (CWg Ro h j CW CD Sc nb wr n1 (2 * h) n3)) (x : LeafCall.AdG h j) :
    z (adC (CD := CD) (CW := CW) (nb := nb) (wr := wr) (Ro := Ro) (Sc := Sc) (n1 := n1) (n2 := 2 * h) (n3 := n3)
      x) = addrC (pV Ro h j CW CD Sc nb wr n1 n3 z) (rV Ro h j CW CD Sc nb wr n1 n3 z) x := by
  rcases x with v | u <;> rfl

/-- The grade flip of the child where it is enabled. -/
def togC (t : Fin h → Bool) (z : Bits (CWg Ro h j CW CD Sc nb wr n1 (2 * h) n3)) :
    Bits (CWg Ro h j CW CD Sc nb wr n1 (2 * h) n3) :=
  condX (z (qeC Ro h j CW CD Sc nb wr n1 n3) && colY t (yOf Ro h j CW CD Sc nb wr n1 (2 * h) n3 z))
    (gC Ro h j CW CD Sc nb wr n1 (2 * h) n3) z

/-- The child operator where it is enabled. -/
noncomputable def achild (t : Fin h → Bool) {Rc : Type} {Li : ℕ} (ro : Rc ↪ Ro ⊕ Fin 2)
    (ad : Fin Li ↪ LeafCall.AdG h j) (U : Bits (Rc ⊕ Fin Li) → Op (CW ⊕ CD))
    (z : Bits (CWg Ro h j CW CD Sc nb wr n1 (2 * h) n3)) : Op (CW ⊕ CD) :=
  AQ (famG ro ad U (rmV Ro h j CW CD Sc nb wr n1 (2 * h) n3 z)) t
    (z (qeC Ro h j CW CD Sc nb wr n1 n3)) (yOf Ro h j CW CD Sc nb wr n1 (2 * h) n3 z)

/-- **The operator of a placed call** on the colour wires: the call's operator of the read-only
value and modes read through `ro` and of the compact address of `(p, r)` read through `ad`, in
the mode of the calls' mode wires. -/
noncomputable def callA {Rc : Type} {Li : ℕ} (ro : Rc ↪ Ro ⊕ Fin 2)
    (ad : Fin Li ↪ LeafCall.AdG h j) (U : Bits (Rc ⊕ Fin Li) → Op (CW ⊕ CD))
    (z : Bits (CWg Ro h j CW CD Sc nb wr n1 (2 * h) n3)) : Op (CW ⊕ CD) :=
  modeOp (famG ro ad U (rmV Ro h j CW CD Sc nb wr n1 (2 * h) n3 z)
      (pV Ro h j CW CD Sc nb wr n1 n3 z) (rV Ro h j CW CD Sc nb wr n1 n3 z))
    (fun i => z (muC Ro h j CW CD Sc nb wr n1 (2 * h) n3 i))

end Steps

/-! ### Distinctness of the wires -/

lemma inpCol_l2_injective (t : Fin h → Bool) :
    Function.Injective (Sum.elim (inpCol Ro h j CW CD Sc nb wr n1 n3)
      (l2W Ro h j CW CD Sc nb wr n1 n3 t)) := by
  have hin : Function.Injective (inpCol Ro h j CW CD Sc nb wr n1 n3) := by
    unfold inpCol
    refine Function.Injective.comp ?_ (eIQ h).symm.injective
    rintro (u | (u | u)) (v | (v | v)) hab <;> simp_all [qeC, l1C, pC, rC, nodC]
    exact Subsingleton.elim (α := Fin 1) _ _
  rintro (a | a) (b | b) hab
  · rw [hin hab]
  · exfalso
    simp only [Sum.elim_inl, Sum.elim_inr, inpCol, Function.comp_apply] at hab
    generalize (eIQ h).symm a = u at hab
    rcases u with u | (u | u) <;> rcases b with b | b <;>
      simp [qeC, l1C, pC, rC, nodC, l2W, l2C] at hab
  · exfalso
    simp only [Sum.elim_inl, Sum.elim_inr, inpCol, Function.comp_apply] at hab
    generalize (eIQ h).symm b = u at hab
    rcases u with u | (u | u) <;> rcases a with a | a <;>
      simp [qeC, l1C, pC, rC, nodC, l2W, l2C] at hab
  · simp only [Sum.elim_inr] at hab
    rcases a with a | a <;> rcases b with b | b <;> simp_all [l2W, l2C]

/-! ### The call on the colour wires -/

/-- **A placed call on the colour wires** is its selected operator on the child wires, in the
mode of the calls' mode wires, read from the read-only region and the modes of the colour and
from the compact address wires. -/
lemma liftOp_callG_callOp {Rc : Type} [Fintype Rc] [DecidableEq Rc] {Li : ℕ}
    (ro : Rc ↪ Ro ⊕ Fin 2) (ad : Fin Li ↪ LeafCall.AdG h j) (d : Fin 3)
    (U : Bits (Rc ⊕ Fin Li) → Op (CW ⊕ CD)) :
    liftOp (callG (CW := CW) (CD := CD) (Sc := Sc) (nb := nb) (wr := wr) (n1 := n1) (n2 := 2 * h)
        (n3 := n3) ro ad d)
        (callOp U : Op (CallW Rc Li (CW ⊕ CD) nb wr Sc)) =
      blk (qL Ro h j CW CD Sc nb wr n1 (2 * h) n3) (callA Ro h j CW CD Sc nb wr n1 n3 ro ad U) := by
  unfold callOp
  rw [liftOp_blk (callG_injective ro ad d), callG_per]
  congr 1
  funext z
  unfold callA famG
  congr 1
  congr 1
  funext x
  rcases x with i | i
  · show z (rmC Ro h j CW CD Sc nb wr n1 (2 * h) n3 (ro i)) =
      rmV Ro h j CW CD Sc nb wr n1 (2 * h) n3 z (ro i)
    generalize ro i = y
    rcases y with y | y <;> rfl
  · exact read_adC Ro h j CW CD Sc nb wr n1 n3 z (ad i)

/-! ### The enabled child in normal form -/

section ChildNF

lemma muG_classical : ∀ g ∈ muG Ro h j CW CD Sc nb wr n1 n3, Circ.Classical g := by
  intro g hg
  simp only [muG, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl <;> trivial

lemma flipG_classical : ∀ g ∈ flipG Ro h j CW CD Sc nb wr n1 n3, Circ.Classical g := by
  intro g hg
  simp only [flipG, List.mem_cons, List.not_mem_nil, or_false] at hg
  subst hg; trivial

lemma colL_classical (t : Fin h → Bool) :
    ∀ g ∈ colL Ro h j CW CD Sc nb wr n1 n3 t, Circ.Classical g := ploadC_classical _ _ _

/-- The wires of the colour test are not child wires. -/
lemma colL_frame (t : Fin h → Bool) :
    Circ.Frame (colL Ro h j CW CD Sc nb wr n1 n3 t)
      (fun w => ¬∃ a, qL Ro h j CW CD Sc nb wr n1 (2 * h) n3 a = w) := by
  refine (ploadC_frame _ _ _).mono ?_
  rintro w ⟨u, rfl⟩ ⟨a, ha⟩
  rcases u with u | u
  · simp only [Sum.elim_inl, inpCol, Function.comp_apply] at ha
    generalize (eIQ h).symm u = x at ha
    rcases a with a | a <;> rcases x with x | (x | x) <;>
      simp [qL, cwC, cdC, nodC, qeC, l1C, pC, rC] at ha
  · rcases a with a | a <;> rcases u with u | u <;> simp [qL, cwC, cdC, nodC, l2W, l2C] at ha

lemma muG_frame : Circ.Frame (muG Ro h j CW CD Sc nb wr n1 n3)
    (fun w => ¬∃ a, qL Ro h j CW CD Sc nb wr n1 (2 * h) n3 a = w) := by
  intro g hg w hw ⟨a, ha⟩
  simp only [muG, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl <;>
    simp only [Gate.wires, List.mem_cons, List.not_mem_nil, or_false] at hw <;>
    rcases hw with rfl | rfl | rfl <;> rcases a with a | a <;>
    simp [qL, cwC, cdC, nodC, enC, l2C, gC, muC] at ha

lemma flipG_frame : Circ.Frame (flipG Ro h j CW CD Sc nb wr n1 n3)
    (fun w => ¬∃ a, qL Ro h j CW CD Sc nb wr n1 (2 * h) n3 a = w) := by
  intro g hg w hw ⟨a, ha⟩
  simp only [flipG, List.mem_cons, List.not_mem_nil, or_false] at hg
  subst hg
  simp only [Gate.wires, List.mem_cons, List.not_mem_nil, or_false] at hw
  rcases hw with rfl | rfl <;> rcases a with a | a <;> simp [qL, cwC, cdC, nodC, enC, l2C, gC] at ha

lemma muC_ne_enC (i : Fin 2) : muC Ro h j CW CD Sc nb wr n1 (2 * h) n3 i ≠ enC Ro h j CW CD Sc nb wr n1 n3 := by
  simp [muC, enC, l2C]

lemma muC_ne_gC (i : Fin 2) : muC Ro h j CW CD Sc nb wr n1 (2 * h) n3 i ≠ gC Ro h j CW CD Sc nb wr n1 (2 * h) n3 := by
  simp [muC, gC, nodC]

lemma enC_ne_gC : enC Ro h j CW CD Sc nb wr n1 n3 ≠ gC Ro h j CW CD Sc nb wr n1 (2 * h) n3 := by
  simp [enC, gC, nodC, l2C]

lemma listFn_muG_mu0 (y : Bits (CWg Ro h j CW CD Sc nb wr n1 (2 * h) n3)) :
    Circ.listFn (muG Ro h j CW CD Sc nb wr n1 n3) y (muC Ro h j CW CD Sc nb wr n1 (2 * h) n3 0) =
      xor (y (muC Ro h j CW CD Sc nb wr n1 (2 * h) n3 0))
        (y (enC Ro h j CW CD Sc nb wr n1 n3) && y (gC Ro h j CW CD Sc nb wr n1 (2 * h) n3)) := by
  have h01 : muC Ro h j CW CD Sc nb wr n1 (2 * h) n3 0 ≠ muC Ro h j CW CD Sc nb wr n1 (2 * h) n3 1 := by
    simp [muC]
  simp only [muG, Circ.listFn_cons, Circ.listFn_nil, Function.comp_apply, id, Gate.fn,
    tofFun, xFun]
  simp [Function.update, muC_ne_gC, h01, Ne.symm (muC_ne_enC _), Ne.symm (muC_ne_gC _)]

lemma listFn_muG_mu1 (y : Bits (CWg Ro h j CW CD Sc nb wr n1 (2 * h) n3)) :
    Circ.listFn (muG Ro h j CW CD Sc nb wr n1 n3) y (muC Ro h j CW CD Sc nb wr n1 (2 * h) n3 1) =
      xor (y (muC Ro h j CW CD Sc nb wr n1 (2 * h) n3 1))
        (y (enC Ro h j CW CD Sc nb wr n1 n3) && !y (gC Ro h j CW CD Sc nb wr n1 (2 * h) n3)) := by
  have h01 : muC Ro h j CW CD Sc nb wr n1 (2 * h) n3 0 ≠ muC Ro h j CW CD Sc nb wr n1 (2 * h) n3 1 := by
    simp [muC]
  simp only [muG, Circ.listFn_cons, Circ.listFn_nil, Function.comp_apply, id, Gate.fn,
    tofFun, xFun]
  simp [Function.update, muC_ne_gC, enC_ne_gC, Ne.symm (muC_ne_enC _), Ne.symm (muC_ne_gC _),
    Ne.symm h01]

lemma listFn_muG_other (y : Bits (CWg Ro h j CW CD Sc nb wr n1 (2 * h) n3))
    (w : CWg Ro h j CW CD Sc nb wr n1 (2 * h) n3) (h0 : w ≠ muC Ro h j CW CD Sc nb wr n1 (2 * h) n3 0)
    (h1 : w ≠ muC Ro h j CW CD Sc nb wr n1 (2 * h) n3 1) :
    Circ.listFn (muG Ro h j CW CD Sc nb wr n1 n3) y w = y w := by
  simp only [muG, Circ.listFn_cons, Circ.listFn_nil, Function.comp_apply, id, Gate.fn,
    tofFun, xFun]
  by_cases hg : w = gC Ro h j CW CD Sc nb wr n1 (2 * h) n3
  · subst hg
    simp [Function.update, Ne.symm (muC_ne_enC _), Ne.symm (muC_ne_gC _)]
  · simp [Function.update, Ne.symm (muC_ne_enC _), Ne.symm (muC_ne_gC _), h0, h1, hg]

lemma listFn_flipG (y : Bits (CWg Ro h j CW CD Sc nb wr n1 (2 * h) n3)) :
    Circ.listFn (flipG Ro h j CW CD Sc nb wr n1 n3) y =
      condX (y (enC Ro h j CW CD Sc nb wr n1 n3)) (gC Ro h j CW CD Sc nb wr n1 (2 * h) n3) y := by
  simp only [flipG, Circ.listFn_cons, Circ.listFn_nil, Function.comp_apply, id, Gate.fn,
    cnotFun, if_neg enC_ne_gC]
  cases hy : y (enC Ro h j CW CD Sc nb wr n1 n3)
  · simp [condX]
  · simp [condX, xFun]

/-- The value of the colour test on clean outputs. -/
lemma listFn_colL_en (t : Fin h → Bool) (z : Bits (CWg Ro h j CW CD Sc nb wr n1 (2 * h) n3))
    (hz : ∀ v, z (l2C Ro h j CW CD Sc nb wr n1 (2 * h) n3 v) = false) :
    Circ.listFn (colL Ro h j CW CD Sc nb wr n1 n3 t) z (enC Ro h j CW CD Sc nb wr n1 n3) =
      (z (qeC Ro h j CW CD Sc nb wr n1 n3) &&
        colY t (yOf Ro h j CW CD Sc nb wr n1 (2 * h) n3 z)) := by
  have hz' : ∀ v, z (l2W Ro h j CW CD Sc nb wr n1 n3 t v) = false := fun v => hz _
  have e := ploadC_apply_out (inpCol_l2_injective t) (colQ h t) z hz' 0
  have e2 : z ∘ inpCol Ro h j CW CD Sc nb wr n1 n3 =
      (z ∘ Sum.elim (fun _ => qeC Ro h j CW CD Sc nb wr n1 n3)
        (Sum.elim (fun i => pC Ro h j CW CD Sc nb wr n1 (2 * h) n3 (.inl i))
          (fun i => rC Ro h j CW CD Sc nb wr n1 (2 * h) n3 (.inl i)))) ∘ (eIQ h).symm := rfl
  rw [e2, colQ_eval_inp] at e
  exact e

lemma colL_frame_inp (t : Fin h → Bool) :
    Circ.Frame (colL Ro h j CW CD Sc nb wr n1 n3 t)
      (fun w => ∃ u, Sum.elim (inpCol Ro h j CW CD Sc nb wr n1 n3) (l2W Ro h j CW CD Sc nb wr n1 n3 t) u = w) :=
  ploadC_frame _ _ _

lemma gC_not_colL (t : Fin h → Bool) :
    ¬∃ u, Sum.elim (inpCol Ro h j CW CD Sc nb wr n1 n3) (l2W Ro h j CW CD Sc nb wr n1 n3 t) u =
      gC Ro h j CW CD Sc nb wr n1 (2 * h) n3 := by
  rintro ⟨u, hu⟩
  rcases u with u | u
  · simp only [Sum.elim_inl, inpCol, Function.comp_apply] at hu
    generalize (eIQ h).symm u = x at hu
    rcases x with x | (x | x) <;> simp [qeC, l1C, pC, rC, gC, nodC] at hu
  · simp [l2W, l2C, gC, nodC] at hu

/-- Wires that the colour test does not write keep their values. -/
lemma listFn_colL_off (t : Fin h → Bool) (z : Bits (CWg Ro h j CW CD Sc nb wr n1 (2 * h) n3))
    (hz : ∀ v, z (l2C Ro h j CW CD Sc nb wr n1 (2 * h) n3 v) = false)
    (w : CWg Ro h j CW CD Sc nb wr n1 (2 * h) n3) (hw : ∀ v, l2C Ro h j CW CD Sc nb wr n1 (2 * h) n3 v ≠ w) :
    Circ.listFn (colL Ro h j CW CD Sc nb wr n1 n3 t) z w = z w :=
  ploadC_apply_of_not_out (inpCol_l2_injective t) (colQ h t) z (fun _ => hz _)
    (fun _ => hw _)

/-- **The enabled child in normal form**: on inputs with a clean colour-test register and clean
mode wires, the colour test, the mode wires, the operator of the placed call, the erasure of the
mode wires, the grade flip and the uncomputation of the colour test act as the grade flip where
the call is enabled and the child operator `U_{pr}` or `U_{pr}ᴴ` of the family `famG ro ad U` at the
read-only value and the modes. -/
theorem child_nf (t : Fin h → Bool)
    {Rc : Type} {Li : ℕ} (ro : Rc ↪ Ro ⊕ Fin 2) (ad : Fin Li ↪ LeafCall.AdG h j)
    (U : Bits (Rc ⊕ Fin Li) → Op (CW ⊕ CD)) {Kc : Type*}
    (X : Matrix (Bits (CWg Ro h j CW CD Sc nb wr n1 (2 * h) n3)) Kc ℂ)
    (hX : ∀ z k, X z k ≠ 0 → (∀ v, z (l2C Ro h j CW CD Sc nb wr n1 (2 * h) n3 v) = false) ∧
      ∀ i, z (muC Ro h j CW CD Sc nb wr n1 (2 * h) n3 i) = false) :
    Circ.listOp (childPost Ro h j CW CD Sc nb wr n1 n3 t) *
        (blk (qL Ro h j CW CD Sc nb wr n1 (2 * h) n3) (callA Ro h j CW CD Sc nb wr n1 n3 ro ad U) *
          (Circ.listOp (childPre Ro h j CW CD Sc nb wr n1 n3 t) * X)) =
      mono (togC Ro h j CW CD Sc nb wr n1 n3 t) (fun _ => 1) *
        (blk (qL Ro h j CW CD Sc nb wr n1 (2 * h) n3) (achild Ro h j CW CD Sc nb wr n1 n3 t ro ad U) * X) := by
  have hq := qL_injective (CD := CD) (CW := CW) (nb := nb) (wr := wr) (Ro := Ro) (h := h) (j := j) (Sc := Sc)
    (n1 := n1) (n2 := 2 * h) (n3 := n3)
  have hclPre : ∀ g ∈ childPre Ro h j CW CD Sc nb wr n1 n3 t, Circ.Classical g := by
    intro g hg
    rcases List.mem_append.1 hg with hg | hg
    · exact colL_classical t g hg
    · exact muG_classical g hg
  have hclPost : ∀ g ∈ childPost Ro h j CW CD Sc nb wr n1 n3 t, Circ.Classical g := by
    intro g hg
    rcases List.mem_append.1 hg with hg | hg
    · rcases List.mem_append.1 hg with hg | hg
      · exact muG_classical g (List.mem_reverse.1 hg)
      · exact flipG_classical g hg
    · exact colL_classical t g (List.mem_reverse.1 hg)
  have hfrPre : Circ.Frame (childPre Ro h j CW CD Sc nb wr n1 n3 t)
      (fun w => ¬∃ a, qL Ro h j CW CD Sc nb wr n1 (2 * h) n3 a = w) :=
    (colL_frame t).append muG_frame
  have hfrPost : Circ.Frame (childPost Ro h j CW CD Sc nb wr n1 n3 t)
      (fun w => ¬∃ a, qL Ro h j CW CD Sc nb wr n1 (2 * h) n3 a = w) :=
    (muG_frame.reverse.append flipG_frame).append (colL_frame t).reverse
  rw [Circ.listOp_classical _ hclPre, Circ.listOp_classical _ hclPost,
    ← Matrix.mul_assoc (blk _ _), blk_mul_mono hq (offQ_listFn _ hfrPre) (readsOff_const _),
    Matrix.mul_assoc, ← Matrix.mul_assoc (mono _ _), mono_mul_mono]
  have hcond : ReadsOff (qL Ro h j CW CD Sc nb wr n1 (2 * h) n3)
      (fun z => z (qeC Ro h j CW CD Sc nb wr n1 n3) && colY t (yOf Ro h j CW CD Sc nb wr n1 (2 * h) n3 z)) := by
    intro z v
    show (Function.extend _ v z _ && _) = _
    rw [yOf_extend_qL, colY_extend, extend_apply_off]
    rintro ⟨a, ha⟩
    rcases a with a | a <;> simp [qL, cwC, cdC, nodC, qeC, l1C] at ha
  have hgq : ¬∃ a, qL Ro h j CW CD Sc nb wr n1 (2 * h) n3 a = gC Ro h j CW CD Sc nb wr n1 (2 * h) n3 := by
    rintro ⟨a, ha⟩
    rcases a with a | a <;> simp [qL, cwC, cdC, nodC, gC] at ha
  refine nf_mul_eq hq ((offQ_listFn _ hfrPost).comp (offQ_listFn _ hfrPre))
    (offQ_condX hgq hcond) (fun z v => rfl) (readsOff_const _) X _ hX ?_
  rintro z ⟨hl2, hmu⟩
  set y1 := Circ.listFn (colL Ro h j CW CD Sc nb wr n1 n3 t) z with hy1
  have hen : y1 (enC Ro h j CW CD Sc nb wr n1 n3) =
      (z (qeC Ro h j CW CD Sc nb wr n1 n3) && colY t (yOf Ro h j CW CD Sc nb wr n1 (2 * h) n3 z)) :=
    listFn_colL_en t z hl2
  have hoff : ∀ w, (∀ v, l2C Ro h j CW CD Sc nb wr n1 (2 * h) n3 v ≠ w) → y1 w = z w :=
    fun w hw => listFn_colL_off t z hl2 w hw
  refine ⟨?_, by simp, ?_⟩
  · -- the permutation
    show Circ.listFn (childPost Ro h j CW CD Sc nb wr n1 n3 t)
      (Circ.listFn (childPre Ro h j CW CD Sc nb wr n1 n3 t) z) = _
    simp only [childPre, childPost, Circ.listFn_append, Function.comp_apply]
    rw [← hy1, Circ.listFn_reverse_apply, listFn_flipG, hen,
      listFn_condX_comm (colL_frame_inp t).reverse (gC_not_colL t), hy1,
      Circ.listFn_reverse_apply]
  · -- the child operator
    show callA Ro h j CW CD Sc nb wr n1 n3 ro ad U
      (Circ.listFn (childPre Ro h j CW CD Sc nb wr n1 n3 t) z) = _
    simp only [childPre, Circ.listFn_append, Function.comp_apply]
    rw [← hy1]
    have hlab : rmV Ro h j CW CD Sc nb wr n1 (2 * h) n3
        (Circ.listFn (muG Ro h j CW CD Sc nb wr n1 n3) y1) = rmV Ro h j CW CD Sc nb wr n1 (2 * h) n3 z := by
      funext x
      rcases x with i | i
      · show Circ.listFn _ y1 _ = z _
        rw [listFn_muG_other _ _ (by simp [labC, muC]) (by simp [labC, muC]),
          hoff _ (by simp [labC, l2C])]
      · show Circ.listFn _ y1 _ = z _
        rw [listFn_muG_other _ _ (by simp [mdC, muC]) (by simp [mdC, muC]),
          hoff _ (by simp [mdC, l2C])]
    have hp : pV Ro h j CW CD Sc nb wr n1 n3 (Circ.listFn (muG Ro h j CW CD Sc nb wr n1 n3) y1) =
        pV Ro h j CW CD Sc nb wr n1 n3 z := by
      funext v
      show Circ.listFn _ y1 _ = z _
      rw [listFn_muG_other _ _ (by simp [pC, muC, nodC]) (by simp [pC, muC, nodC]),
        hoff _ (by simp [pC, l2C, nodC])]
    have hr : rV Ro h j CW CD Sc nb wr n1 n3 (Circ.listFn (muG Ro h j CW CD Sc nb wr n1 n3) y1) =
        rV Ro h j CW CD Sc nb wr n1 n3 z := by
      funext v
      show Circ.listFn _ y1 _ = z _
      rw [listFn_muG_other _ _ (by simp [rC, muC, nodC]) (by simp [rC, muC, nodC]),
        hoff _ (by simp [rC, l2C, nodC])]
    have hg : y1 (gC Ro h j CW CD Sc nb wr n1 (2 * h) n3) = z (gC Ro h j CW CD Sc nb wr n1 (2 * h) n3) :=
      hoff _ (by simp [gC, l2C, nodC])
    have hm0 : y1 (muC Ro h j CW CD Sc nb wr n1 (2 * h) n3 0) = false := by
      rw [hoff _ (by simp [muC, l2C]), hmu 0]
    have hm1 : y1 (muC Ro h j CW CD Sc nb wr n1 (2 * h) n3 1) = false := by
      rw [hoff _ (by simp [muC, l2C]), hmu 1]
    unfold callA
    rw [hlab, hp, hr]
    have hm0' : Circ.listFn (muG Ro h j CW CD Sc nb wr n1 n3) y1 (muC Ro h j CW CD Sc nb wr n1 (2 * h) n3 0) =
        ((z (qeC Ro h j CW CD Sc nb wr n1 n3) && colY t (yOf Ro h j CW CD Sc nb wr n1 (2 * h) n3 z)) &&
          z (gC Ro h j CW CD Sc nb wr n1 (2 * h) n3)) := by
      rw [listFn_muG_mu0, hm0, hen, hg, Bool.false_xor]
    have hm1' : Circ.listFn (muG Ro h j CW CD Sc nb wr n1 n3) y1 (muC Ro h j CW CD Sc nb wr n1 (2 * h) n3 1) =
        ((z (qeC Ro h j CW CD Sc nb wr n1 n3) && colY t (yOf Ro h j CW CD Sc nb wr n1 (2 * h) n3 z)) &&
          !z (gC Ro h j CW CD Sc nb wr n1 (2 * h) n3)) := by
      rw [listFn_muG_mu1, hm1, hen, hg, Bool.false_xor]
    have hmu' : (fun i => Circ.listFn (muG Ro h j CW CD Sc nb wr n1 n3) y1
        (muC Ro h j CW CD Sc nb wr n1 (2 * h) n3 i)) =
        ![(z (qeC Ro h j CW CD Sc nb wr n1 n3) && colY t (yOf Ro h j CW CD Sc nb wr n1 (2 * h) n3 z)) &&
            z (gC Ro h j CW CD Sc nb wr n1 (2 * h) n3),
          (z (qeC Ro h j CW CD Sc nb wr n1 n3) && colY t (yOf Ro h j CW CD Sc nb wr n1 (2 * h) n3 z)) &&
            !z (gC Ro h j CW CD Sc nb wr n1 (2 * h) n3)] := by
      funext i
      fin_cases i
      · exact hm0'
      · exact hm1'
    rw [hmu']
    have hcol : colourQ t (yOf Ro h j CW CD Sc nb wr n1 (2 * h) n3 z ∘ Sum.inr) =
        colY t (yOf Ro h j CW CD Sc nb wr n1 (2 * h) n3 z) := rfl
    have hgz : (yOf Ro h j CW CD Sc nb wr n1 (2 * h) n3 z ∘ Sum.inr) gW =
        z (gC Ro h j CW CD Sc nb wr n1 (2 * h) n3) := rfl
    unfold achild AQ selA famG modeOp
    rw [hcol, hgz]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
    generalize z (qeC Ro h j CW CD Sc nb wr n1 n3) = a
    generalize colY t (yOf Ro h j CW CD Sc nb wr n1 (2 * h) n3 z) = b
    generalize z (gC Ro h j CW CD Sc nb wr n1 (2 * h) n3) = c
    cases a <;> cases b <;> cases c <;> simp <;> rfl

end ChildNF

end CWg

end Level

end Graded
