import GradedSynthesis.Level.PChild

/-!
# The branch controls and the middle of one execution with an abstract call

The branch controls of one execution of the four-scale average (Section 4.4, Eq. (65)) are
computed by one Boolean program (`Colour.brQ`) from the direction, the enable, the two coins and
the four selector wires: the common enable of the call of `Q_t`, the enables of the sector sign
before and after the call, the enable of the flag flip, and two phase bits (`i` and `-1`) that
give the branch phase `brPh`. `mid_eq`: on inputs with clean computed registers and clean mode
wires, the gates of the middle before the call (`preMid`: branch controls, sector sign before the
call, colour test, mode wires), the placed call's operator and the gates after it (`postMid`:
erasure of the mode wires, grade flip, uncomputation of the colour test, sector sign after the
call, flag flip, the two phases, uncomputation of the branch controls) act as the logical middle
`midT` of the family `famG ro ad U` selected through the call.
-/

open Matrix

set_option linter.unusedSectionVars false
set_option synthInstance.maxSize 16384

namespace Graded

namespace Level

namespace CWg

open Prog Node Logical Colour

section Mid

variable {Ro : Type} [Fintype Ro] [DecidableEq Ro] {h j : ℕ} {CW CD Sc : Type} [Fintype CW] [DecidableEq CW]
  [Fintype CD] [DecidableEq CD] [Fintype Sc] [DecidableEq Sc] {nb wr : ℕ} {n3 : ℕ}

section Defs

variable (Ro h j CW CD Sc nb wr n3)

/-- The inputs of the branch controls: direction and enable, coins, selector. -/
def inpB : Fin 8 → CWg Ro h j CW CD Sc nb wr 23 (2 * h) n3 :=
  (Sum.elim (mdC Ro h j CW CD Sc nb wr 23 (2 * h) n3)
    (Sum.elim (coinC Ro h j CW CD Sc nb wr 23 (2 * h) n3) (selC Ro h j CW CD Sc nb wr 23 (2 * h) n3))) ∘
    eIB.symm

/-- The outputs and work wires of the branch controls. -/
def l1W (df : Bool) : Fin 6 ⊕ Fin (brGates df).length → CWg Ro h j CW CD Sc nb wr 23 (2 * h) n3 :=
  fun v => l1C Ro h j CW CD Sc nb wr 23 (2 * h) n3 (Sum.map id (finCongr (length_brGates df)) v)

/-- **The branch controls**, loaded into their register. -/
noncomputable def L1 (df : Bool) : List (Gate (CWg Ro h j CW CD Sc nb wr 23 (2 * h) n3)) :=
  ploadC (inpB Ro h j CW CD Sc nb wr n3) (l1W Ro h j CW CD Sc nb wr n3 df) (brQ df)

/-- An output of the branch controls. -/
def outC (o : Fin 6) : CWg Ro h j CW CD Sc nb wr 23 (2 * h) n3 := l1C Ro h j CW CD Sc nb wr 23 (2 * h) n3 (.inl o)

/-- The sector sign before the call (adjoint direction). -/
def czA : List (Gate (CWg Ro h j CW CD Sc nb wr 23 (2 * h) n3)) :=
  [Gate.cz (outC Ro h j CW CD Sc nb wr n3 1) (gC Ro h j CW CD Sc nb wr 23 (2 * h) n3)]

/-- The sector sign after the call (forward direction), the flag flip and the two phases. -/
def tailG : List (Gate (CWg Ro h j CW CD Sc nb wr 23 (2 * h) n3)) :=
  [Gate.cz (outC Ro h j CW CD Sc nb wr n3 2) (gC Ro h j CW CD Sc nb wr 23 (2 * h) n3),
    Gate.cnot (outC Ro h j CW CD Sc nb wr n3 3) (flagC Ro h j CW CD Sc nb wr 23 (2 * h) n3),
    Gate.s (outC Ro h j CW CD Sc nb wr n3 4), Gate.z (outC Ro h j CW CD Sc nb wr n3 5)]

/-- **The gates of the middle before the call.** -/
noncomputable def preMid (df : Bool) (t : Fin h → Bool) :
    List (Gate (CWg Ro h j CW CD Sc nb wr 23 (2 * h) n3)) :=
  L1 Ro h j CW CD Sc nb wr n3 df ++ czA Ro h j CW CD Sc nb wr n3 ++ childPre Ro h j CW CD Sc nb wr 23 n3 t

/-- **The gates of the middle after the call.** -/
noncomputable def postMid (df : Bool) (t : Fin h → Bool) :
    List (Gate (CWg Ro h j CW CD Sc nb wr 23 (2 * h) n3)) :=
  childPost Ro h j CW CD Sc nb wr 23 n3 t ++ tailG Ro h j CW CD Sc nb wr n3 ++
    (L1 Ro h j CW CD Sc nb wr n3 df).reverse

end Defs

lemma inpB_l1_injective (df : Bool) :
    Function.Injective (Sum.elim (inpB Ro h j CW CD Sc nb wr n3) (l1W Ro h j CW CD Sc nb wr n3 df)) := by
  have hin : Function.Injective (inpB Ro h j CW CD Sc nb wr n3) := by
    unfold inpB
    refine Function.Injective.comp ?_ eIB.symm.injective
    rintro (u | (u | u)) (v | (v | v)) hab <;> simp_all [mdC, coinC, selC, nodC]
  rintro (a | a) (b | b) hab
  · rw [hin hab]
  · exfalso
    simp only [Sum.elim_inl, Sum.elim_inr, inpB, Function.comp_apply] at hab
    generalize eIB.symm a = u at hab
    rcases u with u | (u | u) <;> rcases b with b | b <;>
      simp [mdC, coinC, selC, nodC, l1W, l1C] at hab
  · exfalso
    simp only [Sum.elim_inl, Sum.elim_inr, inpB, Function.comp_apply] at hab
    generalize eIB.symm b = u at hab
    rcases u with u | (u | u) <;> rcases a with a | a <;>
      simp [mdC, coinC, selC, nodC, l1W, l1C] at hab
  · simp only [Sum.elim_inr] at hab
    rcases a with a | a <;> rcases b with b | b <;> simp_all [l1W, l1C]

lemma L1_classical (df : Bool) : ∀ g ∈ L1 Ro h j CW CD Sc nb wr n3 df, Circ.Classical g :=
  ploadC_classical _ _ _

lemma L1_frame_inp (df : Bool) :
    Circ.Frame (L1 Ro h j CW CD Sc nb wr n3 df)
      (fun w => ∃ u, Sum.elim (inpB Ro h j CW CD Sc nb wr n3) (l1W Ro h j CW CD Sc nb wr n3 df) u = w) :=
  ploadC_frame _ _ _

/-- The values of the branch controls on clean outputs. -/
lemma listFn_L1_out (df : Bool) (z : Bits (CWg Ro h j CW CD Sc nb wr 23 (2 * h) n3))
    (hz : ∀ v, z (l1C Ro h j CW CD Sc nb wr 23 (2 * h) n3 v) = false) (o : Fin 6) :
    Circ.listFn (L1 Ro h j CW CD Sc nb wr n3 df) z (outC Ro h j CW CD Sc nb wr n3 o) =
      brSpec df (z (mdC Ro h j CW CD Sc nb wr 23 (2 * h) n3 0)) (enV Ro h j CW CD Sc nb wr 23 (2 * h) n3 z)
        (coinV Ro h j CW CD Sc nb wr 23 (2 * h) n3 z) (selV Ro h j CW CD Sc nb wr 23 (2 * h) n3 z) o := by
  have e := ploadC_apply_out (inpB_l1_injective df) (brQ df) z (fun v => hz _) o
  have e2 : z ∘ inpB Ro h j CW CD Sc nb wr n3 =
      (z ∘ Sum.elim (mdC Ro h j CW CD Sc nb wr 23 (2 * h) n3)
        (Sum.elim (coinC Ro h j CW CD Sc nb wr 23 (2 * h) n3) (selC Ro h j CW CD Sc nb wr 23 (2 * h) n3))) ∘
        eIB.symm := rfl
  rw [e2, brQ_eval_inp] at e
  exact e

/-- Wires that the branch controls do not write keep their values. -/
lemma listFn_L1_off (df : Bool) (z : Bits (CWg Ro h j CW CD Sc nb wr 23 (2 * h) n3))
    (hz : ∀ v, z (l1C Ro h j CW CD Sc nb wr 23 (2 * h) n3 v) = false)
    (w : CWg Ro h j CW CD Sc nb wr 23 (2 * h) n3) (hw : ∀ v, l1C Ro h j CW CD Sc nb wr 23 (2 * h) n3 v ≠ w) :
    Circ.listFn (L1 Ro h j CW CD Sc nb wr n3 df) z w = z w :=
  ploadC_apply_of_not_out (inpB_l1_injective df) (brQ df) z (fun _ => hz _) (fun _ => hw _)

end Mid

/-! ### The middle of one execution equals the logical middle -/

variable {Ro : Type} [Fintype Ro] [DecidableEq Ro] {h j : ℕ} {CW CD Sc : Type} [Fintype CW] [DecidableEq CW]
  [Fintype CD] [DecidableEq CD] [Fintype Sc] [DecidableEq Sc] {nb wr : ℕ} {n3 : ℕ}

lemma czA_noH : Circ.NoH (czA Ro h j CW CD Sc nb wr n3) := by
  intro g hg
  simp only [czA, List.mem_cons, List.not_mem_nil, or_false] at hg
  subst hg; rfl

lemma tailG_noH : Circ.NoH (tailG Ro h j CW CD Sc nb wr n3) := by
  intro g hg
  simp only [tailG, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl <;> rfl

lemma outC_ne_gC (o : Fin 6) :
    outC Ro h j CW CD Sc nb wr n3 o ≠ gC Ro h j CW CD Sc nb wr 23 (2 * h) n3 := by
  simp [outC, l1C, gC, nodC]

lemma outC_ne_flagC (o : Fin 6) :
    outC Ro h j CW CD Sc nb wr n3 o ≠ flagC Ro h j CW CD Sc nb wr 23 (2 * h) n3 := by
  simp [outC, l1C, flagC, nodC]

lemma listFn_czA (y : Bits (CWg Ro h j CW CD Sc nb wr 23 (2 * h) n3)) :
    Circ.listFn (czA Ro h j CW CD Sc nb wr n3) y = y := rfl

lemma listPh_czA (y : Bits (CWg Ro h j CW CD Sc nb wr 23 (2 * h) n3)) :
    Circ.listPh (czA Ro h j CW CD Sc nb wr n3) y =
      if y (outC Ro h j CW CD Sc nb wr n3 1) && y (gC Ro h j CW CD Sc nb wr 23 (2 * h) n3) then -1 else 1 := by
  simp [czA, Circ.listPh, Gate.ph, czPhase]

lemma listFn_tailG (y : Bits (CWg Ro h j CW CD Sc nb wr 23 (2 * h) n3)) :
    Circ.listFn (tailG Ro h j CW CD Sc nb wr n3) y =
      condX (y (outC Ro h j CW CD Sc nb wr n3 3)) (flagC Ro h j CW CD Sc nb wr 23 (2 * h) n3) y := by
  simp only [tailG, Circ.listFn_cons, Circ.listFn_nil, Function.comp_apply, id, Gate.fn,
    cnotFun, if_neg (outC_ne_flagC 3)]
  cases hy : y (outC Ro h j CW CD Sc nb wr n3 3)
  · simp [condX]
  · simp [condX, xFun]

lemma listPh_tailG (y : Bits (CWg Ro h j CW CD Sc nb wr 23 (2 * h) n3)) :
    Circ.listPh (tailG Ro h j CW CD Sc nb wr n3) y =
      (if y (outC Ro h j CW CD Sc nb wr n3 5) then -1 else 1) *
        (if y (outC Ro h j CW CD Sc nb wr n3 4) then Complex.I else 1) *
        (if y (outC Ro h j CW CD Sc nb wr n3 2) && y (gC Ro h j CW CD Sc nb wr 23 (2 * h) n3) then -1
          else 1) := by
  have h43 : outC Ro h j CW CD Sc nb wr n3 4 ≠ flagC Ro h j CW CD Sc nb wr 23 (2 * h) n3 := outC_ne_flagC 4
  have h53 : outC Ro h j CW CD Sc nb wr n3 5 ≠ flagC Ro h j CW CD Sc nb wr 23 (2 * h) n3 := outC_ne_flagC 5
  simp only [tailG, Circ.listPh, Gate.ph, Gate.fn, id, czPhase, phaseOn, cnotFun,
    if_neg (outC_ne_flagC 3)]
  rw [Function.update_of_ne h43, Function.update_of_ne h53]
  ring

/-- **The phase of the middle** from the values of the branch controls. -/
lemma tail_phase (df : Bool) (t : Fin h → Bool) (lz z : Bits (CWg Ro h j CW CD Sc nb wr 23 (2 * h) n3))
    (hqe : lz (qeC Ro h j CW CD Sc nb wr 23 n3) = qbV Ro h j CW CD Sc nb wr 23 (2 * h) n3 z)
    (hy : yOf Ro h j CW CD Sc nb wr 23 (2 * h) n3 lz = yOf Ro h j CW CD Sc nb wr 23 (2 * h) n3 z)
    (h1 : lz (outC Ro h j CW CD Sc nb wr n3 1) =
      (zbV Ro h j CW CD Sc nb wr 23 (2 * h) n3 z && dirV Ro h j CW CD Sc nb wr 23 (2 * h) n3 df z))
    (h2 : lz (outC Ro h j CW CD Sc nb wr n3 2) =
      (zbV Ro h j CW CD Sc nb wr 23 (2 * h) n3 z && !dirV Ro h j CW CD Sc nb wr 23 (2 * h) n3 df z))
    (h4 : lz (outC Ro h j CW CD Sc nb wr n3 4) =
      (enV Ro h j CW CD Sc nb wr 23 (2 * h) n3 z && coinV Ro h j CW CD Sc nb wr 23 (2 * h) n3 z 0 &&
        (!coinV Ro h j CW CD Sc nb wr 23 (2 * h) n3 z 1 ||
          decide (sclV Ro h j CW CD Sc nb wr 23 (2 * h) n3 z = 1))))
    (h5 : lz (outC Ro h j CW CD Sc nb wr n3 5) =
      xor ((enV Ro h j CW CD Sc nb wr 23 (2 * h) n3 z && coinV Ro h j CW CD Sc nb wr 23 (2 * h) n3 z 0 &&
        (!coinV Ro h j CW CD Sc nb wr 23 (2 * h) n3 z 1 ||
          decide (sclV Ro h j CW CD Sc nb wr 23 (2 * h) n3 z = 1))) &&
            dirV Ro h j CW CD Sc nb wr 23 (2 * h) n3 df z)
        (enV Ro h j CW CD Sc nb wr 23 (2 * h) n3 z && coinV Ro h j CW CD Sc nb wr 23 (2 * h) n3 z 0 &&
          coinV Ro h j CW CD Sc nb wr 23 (2 * h) n3 z 1 &&
          decide (sclV Ro h j CW CD Sc nb wr 23 (2 * h) n3 z = 2)))
    (hg : lz (gC Ro h j CW CD Sc nb wr 23 (2 * h) n3) = z (gC Ro h j CW CD Sc nb wr 23 (2 * h) n3)) :
    (1 : ℂ) * (Circ.listPh (tailG Ro h j CW CD Sc nb wr n3)
        (togC Ro h j CW CD Sc nb wr 23 n3 t (Circ.listFn (czA Ro h j CW CD Sc nb wr n3) lz)) *
      (1 * (Circ.listPh (czA Ro h j CW CD Sc nb wr n3) lz * 1))) =
      θT Ro h j CW CD Sc nb wr 23 (2 * h) n3 df t z := by
  rw [listFn_czA, listPh_czA, listPh_tailG]
  unfold togC
  rw [hqe, hy]
  have e5 := condX_apply_ne (qbV Ro h j CW CD Sc nb wr 23 (2 * h) n3 z &&
    colY t (yOf Ro h j CW CD Sc nb wr 23 (2 * h) n3 z)) (outC_ne_gC (CD := CD) (CW := CW) (nb := nb) (wr := wr)
      (Ro := Ro) (h := h) (j := j) (Sc := Sc) (n3 := n3) 5) lz
  have e4 := condX_apply_ne (qbV Ro h j CW CD Sc nb wr 23 (2 * h) n3 z &&
    colY t (yOf Ro h j CW CD Sc nb wr 23 (2 * h) n3 z)) (outC_ne_gC (CD := CD) (CW := CW) (nb := nb) (wr := wr)
      (Ro := Ro) (h := h) (j := j) (Sc := Sc) (n3 := n3) 4) lz
  have e2 := condX_apply_ne (qbV Ro h j CW CD Sc nb wr 23 (2 * h) n3 z &&
    colY t (yOf Ro h j CW CD Sc nb wr 23 (2 * h) n3 z)) (outC_ne_gC (CD := CD) (CW := CW) (nb := nb) (wr := wr)
      (Ro := Ro) (h := h) (j := j) (Sc := Sc) (n3 := n3) 2) lz
  have eg := condX_apply_self (qbV Ro h j CW CD Sc nb wr 23 (2 * h) n3 z &&
    colY t (yOf Ro h j CW CD Sc nb wr 23 (2 * h) n3 z)) (gC Ro h j CW CD Sc nb wr 23 (2 * h) n3) lz
  have hyg : yOf Ro h j CW CD Sc nb wr 23 (2 * h) n3 z (Sum.inr gW) =
      z (gC Ro h j CW CD Sc nb wr 23 (2 * h) n3) := rfl
  simp only [e5, e4, e2, eg, h1, h2, h4, h5, hg]
  unfold θT θZ
  simp only [brPh_spec, πQ_apply_gW, hyg]
  exact phase_id _ _ _ _ _ _

/-! ### Frames off the child wires -/

lemma L1_frame_qL (df : Bool) :
    Circ.Frame (L1 Ro h j CW CD Sc nb wr n3 df)
      (fun w => ¬∃ a, qL Ro h j CW CD Sc nb wr 23 (2 * h) n3 a = w) := by
  refine (L1_frame_inp df).mono ?_
  rintro w ⟨u, rfl⟩ ⟨a, ha⟩
  rcases u with u | u
  · simp only [Sum.elim_inl, inpB, Function.comp_apply] at ha
    generalize eIB.symm u = x at ha
    rcases a with a | a <;> rcases x with x | (x | x) <;>
      simp [qL, cwC, cdC, nodC, mdC, coinC, selC] at ha
  · rcases a with a | a <;> rcases u with u | u <;> simp [qL, cwC, cdC, nodC, l1W, l1C] at ha

lemma czA_frame_qL : Circ.Frame (czA Ro h j CW CD Sc nb wr n3)
    (fun w => ¬∃ a, qL Ro h j CW CD Sc nb wr 23 (2 * h) n3 a = w) := by
  intro g hg w hw ⟨a, ha⟩
  simp only [czA, List.mem_cons, List.not_mem_nil, or_false] at hg
  subst hg
  simp only [Gate.wires, List.mem_cons, List.not_mem_nil, or_false] at hw
  rcases hw with rfl | rfl <;> rcases a with a | a <;> simp [qL, cwC, cdC, nodC, outC, l1C, gC] at ha

lemma tailG_frame_qL : Circ.Frame (tailG Ro h j CW CD Sc nb wr n3)
    (fun w => ¬∃ a, qL Ro h j CW CD Sc nb wr 23 (2 * h) n3 a = w) := by
  intro g hg w hw ⟨a, ha⟩
  simp only [tailG, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl <;>
    simp only [Gate.wires, List.mem_cons, List.not_mem_nil, or_false] at hw <;>
    rcases hw with rfl | rfl <;> rcases a with a | a <;>
    simp [qL, cwC, cdC, nodC, outC, l1C, gC, flagC] at ha

lemma flagC_not_L1 (df : Bool) :
    ¬∃ u, Sum.elim (inpB Ro h j CW CD Sc nb wr n3) (l1W Ro h j CW CD Sc nb wr n3 df) u =
      flagC Ro h j CW CD Sc nb wr 23 (2 * h) n3 := by
  rintro ⟨u, hu⟩
  rcases u with u | u
  · simp only [Sum.elim_inl, inpB, Function.comp_apply] at hu
    generalize eIB.symm u = x at hu
    rcases x with x | (x | x) <;> simp [mdC, coinC, selC, flagC, nodC] at hu
  · simp [l1W, l1C, flagC, nodC] at hu

lemma gC_not_L1 (df : Bool) :
    ¬∃ u, Sum.elim (inpB Ro h j CW CD Sc nb wr n3) (l1W Ro h j CW CD Sc nb wr n3 df) u =
      gC Ro h j CW CD Sc nb wr 23 (2 * h) n3 := by
  rintro ⟨u, hu⟩
  rcases u with u | u
  · simp only [Sum.elim_inl, inpB, Function.comp_apply] at hu
    generalize eIB.symm u = x at hu
    rcases x with x | (x | x) <;> simp [mdC, coinC, selC, gC, nodC] at hu
  · simp [l1W, l1C, gC, nodC] at hu

lemma offQ_togC (t : Fin h → Bool) :
    OffQ (qL Ro h j CW CD Sc nb wr 23 (2 * h) n3) (togC Ro h j CW CD Sc nb wr 23 n3 t) := by
  have hcond : ReadsOff (qL Ro h j CW CD Sc nb wr 23 (2 * h) n3)
      (fun z => z (qeC Ro h j CW CD Sc nb wr 23 n3) && colY t (yOf Ro h j CW CD Sc nb wr 23 (2 * h) n3 z)) := by
    intro z v
    show (Function.extend _ v z _ && _) = _
    rw [yOf_extend_qL, colY_extend, extend_apply_off]
    rintro ⟨a, ha⟩
    rcases a with a | a <;> simp [qL, cwC, cdC, nodC, qeC, l1C] at ha
  have hgq : ¬∃ a, qL Ro h j CW CD Sc nb wr 23 (2 * h) n3 a = gC Ro h j CW CD Sc nb wr 23 (2 * h) n3 := by
    rintro ⟨a, ha⟩
    rcases a with a | a <;> simp [qL, cwC, cdC, nodC, gC] at ha
  exact offQ_condX hgq hcond

section ExtQL

variable (z : Bits (CWg Ro h j CW CD Sc nb wr 23 (2 * h) n3)) (v : Bits (CW ⊕ CD))

lemma extQ_selC (s : Fin 4) :
    Function.extend (qL Ro h j CW CD Sc nb wr 23 (2 * h) n3) v z (selC Ro h j CW CD Sc nb wr 23 (2 * h) n3 s) =
      z (selC Ro h j CW CD Sc nb wr 23 (2 * h) n3 s) := by
  apply extend_apply_off; rintro ⟨a, ha⟩; rcases a with a | a <;> simp [qL, cwC, cdC, nodC, selC] at ha

lemma extQ_mdC (i : Fin 2) :
    Function.extend (qL Ro h j CW CD Sc nb wr 23 (2 * h) n3) v z (mdC Ro h j CW CD Sc nb wr 23 (2 * h) n3 i) =
      z (mdC Ro h j CW CD Sc nb wr 23 (2 * h) n3 i) := by
  apply extend_apply_off; rintro ⟨a, ha⟩; rcases a with a | a <;> simp [qL, cwC, cdC, nodC, mdC] at ha

lemma extQ_coinC (c : Fin 2) :
    Function.extend (qL Ro h j CW CD Sc nb wr 23 (2 * h) n3) v z (coinC Ro h j CW CD Sc nb wr 23 (2 * h) n3 c) =
      z (coinC Ro h j CW CD Sc nb wr 23 (2 * h) n3 c) := by
  apply extend_apply_off; rintro ⟨a, ha⟩; rcases a with a | a <;> simp [qL, cwC, cdC, nodC, coinC] at ha

lemma extQ_labC (i : Ro) :
    Function.extend (qL Ro h j CW CD Sc nb wr 23 (2 * h) n3) v z (labC Ro h j CW CD Sc nb wr 23 (2 * h) n3 i) =
      z (labC Ro h j CW CD Sc nb wr 23 (2 * h) n3 i) := by
  apply extend_apply_off; rintro ⟨a, ha⟩; rcases a with a | a <;> simp [qL, cwC, cdC, nodC, labC] at ha

end ExtQL

lemma readsOff_ctl {β : Type*} (F : Bits (Fin 4) → Bool → Bool → Bits (Fin 2) → β) :
    ReadsOff (qL Ro h j CW CD Sc nb wr 23 (2 * h) n3)
      (fun z => F (selV Ro h j CW CD Sc nb wr 23 (2 * h) n3 z) (z (mdC Ro h j CW CD Sc nb wr 23 (2 * h) n3 0))
        (enV Ro h j CW CD Sc nb wr 23 (2 * h) n3 z) (coinV Ro h j CW CD Sc nb wr 23 (2 * h) n3 z)) := by
  intro z v
  have e1 : selV Ro h j CW CD Sc nb wr 23 (2 * h) n3 (Function.extend (qL Ro h j CW CD Sc nb wr 23 (2 * h) n3) v z) =
      selV Ro h j CW CD Sc nb wr 23 (2 * h) n3 z := funext fun s => extQ_selC z v s
  have e2 : coinV Ro h j CW CD Sc nb wr 23 (2 * h) n3 (Function.extend (qL Ro h j CW CD Sc nb wr 23 (2 * h) n3) v z) =
      coinV Ro h j CW CD Sc nb wr 23 (2 * h) n3 z := funext fun c => extQ_coinC z v c
  show F _ _ _ _ = F _ _ _ _
  rw [e1, e2, extQ_mdC, enV, enV, extQ_mdC]

lemma offQ_πT (t : Fin h → Bool) :
    OffQ (qL Ro h j CW CD Sc nb wr 23 (2 * h) n3) (πT Ro h j CW CD Sc nb wr 23 (2 * h) n3 t) := by
  have hfq : ¬∃ a, qL Ro h j CW CD Sc nb wr 23 (2 * h) n3 a = flagC Ro h j CW CD Sc nb wr 23 (2 * h) n3 := by
    rintro ⟨a, ha⟩
    rcases a with a | a <;> simp [qL, cwC, cdC, nodC, flagC] at ha
  have hgq : ¬∃ a, qL Ro h j CW CD Sc nb wr 23 (2 * h) n3 a = gC Ro h j CW CD Sc nb wr 23 (2 * h) n3 := by
    rintro ⟨a, ha⟩
    rcases a with a | a <;> simp [qL, cwC, cdC, nodC, gC] at ha
  refine offQ_condX2 hfq hgq ?_ ?_
  · exact readsOff_ctl (fun s _ k b => fEn (σOf s) k b)
  · intro z v
    have := readsOff_ctl (CD := CD) (CW := CW) (nb := nb) (wr := wr) (Ro := Ro) (h := h) (j := j) (Sc := Sc)
      (n3 := n3) (fun s _ k b => qEn (σOf s) k b) z v
    simp only at this
    show (qEn _ _ _ && colY t _) = (qEn _ _ _ && colY t _)
    rw [yOf_extend_qL, colY_extend]
    exact congrArg (· && colY t (yOf Ro h j CW CD Sc nb wr 23 (2 * h) n3 z)) this

lemma readsOff_θT (df : Bool) (t : Fin h → Bool) :
    ReadsOff (qL Ro h j CW CD Sc nb wr 23 (2 * h) n3) (θT Ro h j CW CD Sc nb wr 23 (2 * h) n3 df t) := by
  intro z v
  have hc := readsOff_ctl (CD := CD) (CW := CW) (nb := nb) (wr := wr) (Ro := Ro) (h := h) (j := j) (Sc := Sc)
    (n3 := n3) (fun s a k b => (σOf s, xor a df, k, b, qEn (σOf s) k b, zEn (σOf s) k b)) z v
  simp only [Prod.mk.injEq] at hc
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hc
  unfold θT dirV zbV qbV sclV
  rw [yOf_extend_qL, h5, h6, h1, h2, h3, h4]
  split_ifs
  · rw [readsOff_θZ]
  · rw [offQ_πQ, readsOff_θZ]

lemma rmV_listFn_L1 (df : Bool) (z : Bits (CWg Ro h j CW CD Sc nb wr 23 (2 * h) n3))
    (hz : ∀ v, z (l1C Ro h j CW CD Sc nb wr 23 (2 * h) n3 v) = false) :
    rmV Ro h j CW CD Sc nb wr 23 (2 * h) n3 (Circ.listFn (L1 Ro h j CW CD Sc nb wr n3 df) z) =
      rmV Ro h j CW CD Sc nb wr 23 (2 * h) n3 z := by
  funext x
  rcases x with i | i
  · simp only [rmV, Sum.elim_inl, labV]
    exact listFn_L1_off df z hz _ (fun v => by simp [labC, l1C])
  · simp only [rmV, Sum.elim_inr]
    exact listFn_L1_off df z hz _ (fun v => by simp [mdC, l1C])

/-- **The middle of one execution is the logical middle**, on inputs with clean computed
registers and clean mode wires. -/
theorem mid_eq (df : Bool) (t : Fin h → Bool)
    {Rc : Type} {Li : ℕ} (ro : Rc ↪ Ro ⊕ Fin 2) (ad : Fin Li ↪ LeafCall.AdG h j)
    (U : Bits (Rc ⊕ Fin Li) → Op (CW ⊕ CD)) {Kc : Type*}
    (Y : Matrix (Bits (CWg Ro h j CW CD Sc nb wr 23 (2 * h) n3)) Kc ℂ)
    (hY : ∀ z k, Y z k ≠ 0 → (∀ v, z (l1C Ro h j CW CD Sc nb wr 23 (2 * h) n3 v) = false) ∧
      (∀ v, z (l2C Ro h j CW CD Sc nb wr 23 (2 * h) n3 v) = false) ∧
      ∀ i, z (muC Ro h j CW CD Sc nb wr 23 (2 * h) n3 i) = false) :
    Circ.listOp (postMid Ro h j CW CD Sc nb wr n3 df t) *
        (blk (qL Ro h j CW CD Sc nb wr 23 (2 * h) n3) (callA Ro h j CW CD Sc nb wr 23 n3 ro ad U) *
          (Circ.listOp (preMid Ro h j CW CD Sc nb wr n3 df t) * Y)) =
      midT Ro h j CW CD Sc nb wr 23 (2 * h) n3 (famG ro ad U) t df * Y := by
  have hq := qL_injective (CD := CD) (CW := CW) (nb := nb) (wr := wr) (Ro := Ro) (h := h) (j := j) (Sc := Sc)
    (n1 := 23) (n2 := 2 * h) (n3 := n3)
  have hL1 := L1_classical (CD := CD) (CW := CW) (nb := nb) (wr := wr) (Ro := Ro) (h := h) (j := j) (Sc := Sc)
    (n3 := n3) df
  have hL1r : ∀ g ∈ (L1 Ro h j CW CD Sc nb wr n3 df).reverse, Circ.Classical g :=
    fun g hg => hL1 g (List.mem_reverse.1 hg)
  -- the inputs of the enabled child are clean on its registers
  have hX : ∀ z k, (Circ.listOp (czA Ro h j CW CD Sc nb wr n3) *
      (Circ.listOp (L1 Ro h j CW CD Sc nb wr n3 df) * Y)) z k ≠ 0 →
      (∀ v, z (l2C Ro h j CW CD Sc nb wr 23 (2 * h) n3 v) = false) ∧
        ∀ i, z (muC Ro h j CW CD Sc nb wr 23 (2 * h) n3 i) = false := by
    intro z k hz
    rw [Circ.listOp_eq_mono _ czA_noH] at hz
    obtain ⟨b, rfl, hb⟩ := support_mono_mul hz
    rw [Circ.listOp_classical _ hL1] at hb
    obtain ⟨c, rfl, hc⟩ := support_mono_mul hb
    obtain ⟨-, h2, h3⟩ := hY c k hc
    refine ⟨fun v => ?_, fun i => ?_⟩
    · rw [Circ.listFn_apply_of_frame (L1_frame_inp df) c _ (by
        rintro ⟨u, hu⟩
        rcases u with u | u
        · simp only [Sum.elim_inl, inpB, Function.comp_apply] at hu
          generalize eIB.symm u = x at hu
          rcases x with x | (x | x) <;> simp [mdC, coinC, selC, nodC, l2C] at hu
        · simp [l1W, l1C, l2C] at hu), h2]
    · rw [Circ.listFn_apply_of_frame (L1_frame_inp df) c _ (by
        rintro ⟨u, hu⟩
        rcases u with u | u
        · simp only [Sum.elim_inl, inpB, Function.comp_apply] at hu
          generalize eIB.symm u = x at hu
          rcases x with x | (x | x) <;> simp [mdC, coinC, selC, nodC, muC] at hu
        · simp [l1W, l1C, muC] at hu), h3]
  rw [postMid, preMid, Circ.listOp_append, Circ.listOp_append, Circ.listOp_append,
    Circ.listOp_append]
  simp only [Matrix.mul_assoc]
  rw [child_nf t ro ad U _ hX, Circ.listOp_eq_mono _ czA_noH, Circ.listOp_eq_mono _ tailG_noH,
    Circ.listOp_classical _ hL1, Circ.listOp_classical _ hL1r,
    chain_nf hq _ Y (offQ_listFn _ (L1_frame_qL df)) (offQ_listFn _ czA_frame_qL)
      (readsOff_const _) (readsOff_listPh _ czA_frame_qL),
    midT_nf, Matrix.mul_assoc]
  refine nf_mul_eq hq ?_ (offQ_πT t) ?_ (readsOff_θT df t) Y _ hY ?_
  · exact (offQ_listFn _ (L1_frame_qL df).reverse).comp ((offQ_listFn _ tailG_frame_qL).comp
      ((offQ_togC t).comp ((offQ_listFn _ czA_frame_qL).comp (offQ_listFn _ (L1_frame_qL df)))))
  · have o0 := offQ_listFn _ (L1_frame_qL (CD := CD) (CW := CW) (nb := nb) (wr := wr) (Ro := Ro) (h := h)
      (j := j) (Sc := Sc) (n3 := n3) df)
    have o1 := offQ_listFn _ (czA_frame_qL (CD := CD) (CW := CW) (nb := nb) (wr := wr) (Ro := Ro) (h := h)
      (j := j) (Sc := Sc) (n3 := n3))
    have o2 := offQ_togC (CD := CD) (CW := CW) (nb := nb) (wr := wr) (Ro := Ro) (h := h) (j := j) (Sc := Sc)
      (n3 := n3) t
    have r1 := readsOff_listPh _ (czA_frame_qL (CD := CD) (CW := CW) (nb := nb) (wr := wr) (Ro := Ro) (h := h)
      (j := j) (Sc := Sc) (n3 := n3))
    have r3 := readsOff_listPh _ (tailG_frame_qL (CD := CD) (CW := CW) (nb := nb) (wr := wr) (Ro := Ro)
      (h := h) (j := j) (Sc := Sc) (n3 := n3))
    intro z v
    simp only [Function.comp_apply]
    rw [o0 z v, o1 _ v, o2 _ v, r3, r1]
  rintro z ⟨hl1, hl2, hmu⟩
  have hout := listFn_L1_out df z hl1
  have hoff := listFn_L1_off df z hl1
  have hy : yOf Ro h j CW CD Sc nb wr 23 (2 * h) n3 (Circ.listFn (L1 Ro h j CW CD Sc nb wr n3 df) z) =
      yOf Ro h j CW CD Sc nb wr 23 (2 * h) n3 z :=
    funext fun w => hoff _ (by intro v; simp [l1C, nodC])
  have hqe : Circ.listFn (L1 Ro h j CW CD Sc nb wr n3 df) z (qeC Ro h j CW CD Sc nb wr 23 n3) =
      qbV Ro h j CW CD Sc nb wr 23 (2 * h) n3 z := hout 0
  have hfe : Circ.listFn (L1 Ro h j CW CD Sc nb wr n3 df) z (outC Ro h j CW CD Sc nb wr n3 3) =
      fbV Ro h j CW CD Sc nb wr 23 (2 * h) n3 z := hout 3
  refine ⟨?_, ?_, ?_⟩
  · -- the permutation
    simp only [Function.comp_apply]
    rw [listFn_czA]
    unfold togC
    rw [hqe, hy, listFn_tailG, condX_apply_ne _ (outC_ne_gC 3), hfe,
      listFn_condX_comm (L1_frame_inp df).reverse (flagC_not_L1 df),
      listFn_condX_comm (L1_frame_inp df).reverse (gC_not_L1 df), Circ.listFn_reverse_apply]
    rfl
  · -- the phase
    have hg : Circ.listFn (L1 Ro h j CW CD Sc nb wr n3 df) z (gC Ro h j CW CD Sc nb wr 23 (2 * h) n3) =
        z (gC Ro h j CW CD Sc nb wr 23 (2 * h) n3) :=
      hoff (gC Ro h j CW CD Sc nb wr 23 (2 * h) n3) (fun v => by simp [gC, l1C, nodC])
    simp only [Function.comp_apply]
    exact tail_phase df t _ z hqe hy (hout 1) (hout 2) (hout 4) (hout 5) hg
  · -- the child operator
    show achild Ro h j CW CD Sc nb wr 23 n3 t ro ad U (Circ.listFn (czA Ro h j CW CD Sc nb wr n3)
      (Circ.listFn (L1 Ro h j CW CD Sc nb wr n3 df) z)) = _
    rw [listFn_czA]
    unfold achild AT
    rw [rmV_listFn_L1 df z hl1, hqe, hy]

end CWg

end Level

end Graded
