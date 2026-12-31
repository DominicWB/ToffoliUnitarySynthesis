import GradedSynthesis.Level.PExec

/-!
# The reflections and the sign of a colour operation with an abstract call

Between the three executions of a colour operation the clean reflection of the piece is applied
when the operation is enabled (`if k then cleanRefl (Jw WN DQ) else 1`), and the enabled sign is
applied at the end (Section 4.2, Eq. (58)). On the wires `CWg`:

* `reflL`: an `AND` chain (`Colour.andQ`) loads `k ∧ (signal wires clean)` into a fresh wire, `Z`
  acts on it, and the chain is uncomputed; on inputs with a clean register it is the lifted
  controlled clean reflection (`refl_eq`).
* `signL`: `Z` on the enable wire (`sign_eq`).
-/

open Matrix

set_option linter.unusedSectionVars false
set_option synthInstance.maxSize 16384

namespace Graded

namespace Level

open Prog Node Logical Colour

/-- The number of signal wires of a node with child work `CW`. -/
abbrev nWg (h j : ℕ) (CW : Type) [Fintype CW] : ℕ := Fintype.card (WN h j CW)

/-- The signal wires, enumerated by their explicit ranking. -/
def eWNg {h j : ℕ} {CW : Type} [Fintype CW] [DecidableEq CW] [Rk CW] :
    Fin (nWg h j CW) ≃ WN h j CW :=
  (Rk.eqvOfCard Rk.card_eq_fintypeCard).symm

namespace CWg

section ReflC

variable {Ro : Type} [Fintype Ro] [DecidableEq Ro] {h j : ℕ} {CW CD Sc : Type} [Fintype CW] [DecidableEq CW]
  [Rk CW] [Fintype CD] [DecidableEq CD] [Fintype Sc] [DecidableEq Sc] {nb wr : ℕ}

section Defs

variable (Ro h j CW CD Sc nb wr)

/-- The inputs of the reflection test: the enable and the signal wires. -/
noncomputable def inpR : Fin (1 + nWg h j CW) → CWg Ro h j CW CD Sc nb wr 23 (2 * h) (nWg h j CW) :=
  (Sum.elim (fun _ => mdC Ro h j CW CD Sc nb wr 23 (2 * h) (nWg h j CW) 1)
    (fun i => nodC Ro h j CW CD Sc nb wr 23 (2 * h) (nWg h j CW) (.inl (eWNg i)))) ∘
    (eIA (nWg h j CW)).symm

/-- The output and work wires of the reflection test. -/
def l3W : Fin 1 ⊕ Fin (andGates (nWg h j CW)).length → CWg Ro h j CW CD Sc nb wr 23 (2 * h) (nWg h j CW) :=
  fun v => l3C Ro h j CW CD Sc nb wr 23 (2 * h) (nWg h j CW)
    (Sum.map id (finCongr (length_andGates (nWg h j CW))) v)

/-- The reflection test, loaded into its register. -/
noncomputable def L3 : List (Gate (CWg Ro h j CW CD Sc nb wr 23 (2 * h) (nWg h j CW))) :=
  ploadC (inpR Ro h j CW CD Sc nb wr) (l3W Ro h j CW CD Sc nb wr) (andQ (nWg h j CW))

/-- **The controlled clean reflection**: load `k ∧ (signal wires clean)`, `Z`, unload. -/
noncomputable def reflL : List (Gate (CWg Ro h j CW CD Sc nb wr 23 (2 * h) (nWg h j CW))) :=
  L3 Ro h j CW CD Sc nb wr ++ [Gate.z (l3C Ro h j CW CD Sc nb wr 23 (2 * h) (nWg h j CW) (.inl 0))] ++
    (L3 Ro h j CW CD Sc nb wr).reverse

/-- **The enabled sign**: `Z` on the enable wire. -/
def signL : List (Gate (CWg Ro h j CW CD Sc nb wr 23 (2 * h) (nWg h j CW))) :=
  [Gate.z (mdC Ro h j CW CD Sc nb wr 23 (2 * h) (nWg h j CW) 1)]

/-- The controlled clean reflection, logically, on the colour wires. -/
noncomputable def reflT : Op (CWg Ro h j CW CD Sc nb wr 23 (2 * h) (nWg h j CW)) :=
  liftOp Sum.inl (selOpG fun c : Bits (Ro ⊕ (Fin 4 ⊕ Fin 2)) =>
    if c (.inr (.inr 1)) then cleanRefl (Jw (WN h j CW) (DQ h j CD)) else 1)

/-- The enabled sign, logically, on the colour wires. -/
noncomputable def signT : Op (CWg Ro h j CW CD Sc nb wr 23 (2 * h) (nWg h j CW)) :=
  liftOp Sum.inl (selOpG fun c : Bits (Ro ⊕ (Fin 4 ⊕ Fin 2)) =>
    (if c (.inr (.inr 1)) then -1 else 1 : ℂ) • (1 : Op (WN h j CW ⊕ DQ h j CD)))

end Defs

lemma inpR_l3_injective :
    Function.Injective (Sum.elim (inpR Ro h j CW CD Sc nb wr) (l3W Ro h j CW CD Sc nb wr)) := by
  have hin : Function.Injective (inpR Ro h j CW CD Sc nb wr) := by
    unfold inpR
    refine Function.Injective.comp ?_ (eIA (nWg h j CW)).symm.injective
    rintro (u | u) (v | v) hab
    · exact congrArg Sum.inl (Subsingleton.elim _ _)
    · simp [mdC, nodC] at hab
    · simp [mdC, nodC] at hab
    · simp only [Sum.elim_inr, nodC, Sum.inl.injEq, Sum.inr.injEq] at hab
      exact congrArg Sum.inr (eWNg.injective hab)
  rintro (a | a) (b | b) hab
  · rw [hin hab]
  · exfalso
    simp only [Sum.elim_inl, Sum.elim_inr, inpR, Function.comp_apply] at hab
    generalize (eIA (nWg h j CW)).symm a = u at hab
    rcases u with u | u <;> rcases b with b | b <;> simp [mdC, nodC, l3W, l3C] at hab
  · exfalso
    simp only [Sum.elim_inl, Sum.elim_inr, inpR, Function.comp_apply] at hab
    generalize (eIA (nWg h j CW)).symm b = u at hab
    rcases u with u | u <;> rcases a with a | a <;> simp [mdC, nodC, l3W, l3C] at hab
  · simp only [Sum.elim_inr] at hab
    rcases a with a | a <;> rcases b with b | b <;> simp_all [l3W, l3C]

/-- The value of the reflection test on a clean register. -/
lemma listFn_L3_out (z : Bits (CWg Ro h j CW CD Sc nb wr 23 (2 * h) (nWg h j CW)))
    (hz : ∀ v, z (l3C Ro h j CW CD Sc nb wr 23 (2 * h) (nWg h j CW) v) = false) :
    Circ.listFn (L3 Ro h j CW CD Sc nb wr) z (l3C Ro h j CW CD Sc nb wr 23 (2 * h) (nWg h j CW) (.inl 0)) =
      (z (mdC Ro h j CW CD Sc nb wr 23 (2 * h) (nWg h j CW) 1) &&
        decide (∀ w, z (nodC Ro h j CW CD Sc nb wr 23 (2 * h) (nWg h j CW) (.inl w)) = false)) := by
  have e := ploadC_apply_out inpR_l3_injective (andQ (nWg h j CW)) z (fun v => hz _) 0
  have e2 : z ∘ inpR Ro h j CW CD Sc nb wr =
      (z ∘ Sum.elim (fun _ => mdC Ro h j CW CD Sc nb wr 23 (2 * h) (nWg h j CW) 1)
        (fun i => nodC Ro h j CW CD Sc nb wr 23 (2 * h) (nWg h j CW) (.inl (eWNg i)))) ∘
        (eIA (nWg h j CW)).symm := rfl
  have e3 : l3W Ro h j CW CD Sc nb wr (.inl 0) = l3C Ro h j CW CD Sc nb wr 23 (2 * h) (nWg h j CW) (.inl 0) :=
    rfl
  rw [e2, andQ_eval_inp, e3] at e
  have hdec : decide (∀ i, (z ∘ Sum.elim (fun _ : Fin 1 => mdC Ro h j CW CD Sc nb wr 23 (2 * h) (nWg h j CW) 1)
        (fun i => nodC Ro h j CW CD Sc nb wr 23 (2 * h) (nWg h j CW) (.inl (eWNg i)))) (.inr i) = false) =
      decide (∀ w, z (nodC Ro h j CW CD Sc nb wr 23 (2 * h) (nWg h j CW) (.inl w)) = false) := by
    apply decide_eq_decide.2
    constructor
    · intro hh w
      have := hh (eWNg.symm w)
      simp only [Function.comp_apply, Sum.elim_inr, Equiv.apply_symm_apply] at this
      exact this
    · intro hh i
      exact hh _
  rw [hdec] at e
  unfold L3
  exact e

lemma listOp_z (w : CWg Ro h j CW CD Sc nb wr 23 (2 * h) (nWg h j CW)) :
    Circ.listOp [Gate.z w] = mono id (phaseOn w (-1)) := by
  rw [Circ.listOp_eq_mono _ (fun g hg => by simp at hg; subst hg; rfl)]
  congr 1
  funext z; simp [Circ.listPh, Gate.ph]

lemma reflT_mono : reflT Ro h j CW CD Sc nb wr = mono id fun z =>
    if z (mdC Ro h j CW CD Sc nb wr 23 (2 * h) (nWg h j CW) 1) &&
      decide (∀ w, z (nodC Ro h j CW CD Sc nb wr 23 (2 * h) (nWg h j CW) (.inl w)) = false)
    then -1 else 1 := by
  unfold reflT
  rw [AmpRefl.cleanRefl_Jw]
  have e1 : (fun c : Bits (Ro ⊕ (Fin 4 ⊕ Fin 2)) => if c (.inr (.inr 1)) then
      (mono id fun y : Bits (WN h j CW ⊕ DQ h j CD) =>
        if y ∘ Sum.inl = zb then (-1 : ℂ) else 1) else 1) =
      fun c => mono id fun y => if c (.inr (.inr 1)) then
        (if y ∘ Sum.inl = zb then (-1 : ℂ) else 1) else 1 := by
    funext c
    split_ifs
    · rfl
    · exact mono_id_one.symm
  rw [e1, selOpG_mono, liftOp_mono Sum.inl_injective]
  congr 1
  · funext z; exact extend_comp_self Sum.inl_injective z
  · funext z
    simp only [Function.comp_apply]
    by_cases hk : z (mdC Ro h j CW CD Sc nb wr 23 (2 * h) (nWg h j CW) 1)
    · have hk' : z (Sum.inl (Sum.inl (Sum.inr (Sum.inr 1)))) = true := hk
      rw [if_pos hk', hk]
      simp only [Bool.true_and]
      by_cases hw : ∀ w, z (nodC Ro h j CW CD Sc nb wr 23 (2 * h) (nWg h j CW) (.inl w)) = false
      · rw [if_pos (show ((z ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inl = zb from funext fun w => hw w),
          if_pos (decide_eq_true hw)]
      · rw [if_neg (show ¬ ((z ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inl = zb from
          fun h => hw fun w => congrFun h w), if_neg (by simpa using hw)]
    · rw [if_neg (show ¬ z (Sum.inl (Sum.inl (Sum.inr (Sum.inr 1)))) = true from hk)]
      rw [if_neg (show ¬ (z (mdC Ro h j CW CD Sc nb wr 23 (2 * h) (nWg h j CW) 1) &&
        decide (∀ w, z (nodC Ro h j CW CD Sc nb wr 23 (2 * h) (nWg h j CW) (.inl w)) = false)) = true
        by rw [Bool.and_eq_true]; exact fun h => hk h.1)]

/-- **The controlled clean reflection on the colour wires**, on inputs with a clean register. -/
theorem refl_eq {Kc : Type*} (X : Matrix (Bits (CWg Ro h j CW CD Sc nb wr 23 (2 * h) (nWg h j CW))) Kc ℂ)
    (hX : ∀ z k, X z k ≠ 0 → ∀ v, z (l3C Ro h j CW CD Sc nb wr 23 (2 * h) (nWg h j CW) v) = false) :
    Circ.listOp (reflL Ro h j CW CD Sc nb wr) * X = reflT Ro h j CW CD Sc nb wr * X := by
  have hcl : ∀ g ∈ L3 Ro h j CW CD Sc nb wr, Circ.Classical g := ploadC_classical _ _ _
  rw [reflL, Circ.listOp_append, Circ.listOp_append, listOp_z, ← Matrix.mul_assoc,
    Parity.listOp_conj_mono_id hcl]
  rw [reflT_mono]
  refine Circ.mono_id_mul_congr X fun z k hz => ?_
  show (if Circ.listFn (L3 Ro h j CW CD Sc nb wr) z
    (l3C Ro h j CW CD Sc nb wr 23 (2 * h) (nWg h j CW) (.inl 0)) then (-1 : ℂ) else 1) = _
  rw [listFn_L3_out z (hX z k hz)]

/-- **The enabled sign on the colour wires.** -/
theorem sign_eq : Circ.listOp (signL Ro h j CW CD Sc nb wr) = signT Ro h j CW CD Sc nb wr := by
  rw [signL, listOp_z]
  unfold signT
  have e1 : (fun c : Bits (Ro ⊕ (Fin 4 ⊕ Fin 2)) =>
      (if c (.inr (.inr 1)) then -1 else 1 : ℂ) • (1 : Op (WN h j CW ⊕ DQ h j CD))) =
      fun c => mono id fun _ => (if c (.inr (.inr 1)) then -1 else 1 : ℂ) := by
    funext c
    rw [← mono_id_one]
    ext a b
    simp only [Matrix.smul_apply, mono_apply, id, smul_eq_mul]
    split_ifs <;> simp
  rw [e1, selOpG_mono, liftOp_mono Sum.inl_injective]
  congr 1
  funext z; exact (extend_comp_self Sum.inl_injective z).symm

end ReflC

end CWg

end Level

end Graded
