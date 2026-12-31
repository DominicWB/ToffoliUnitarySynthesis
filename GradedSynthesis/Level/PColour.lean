import GradedSynthesis.Level.PRefl

/-!
# One complete colour operation with an abstract call

`colTG Uf t`: the four-scale colour operation `execOp (pieceW4 U t σ) a k` of Section 4.4,
Eqs. (65) and (72), selected over the read-only region, the four selector wires (the scale
`σOf s`) and the two mode wires (direction `a`, enable `k`), on the wires `CWg`; the child family
`Uf x` may depend on the read-only value and on the modes, `x = rmS c`.

* `CWg.colT_eq`: for unitary children it is the enabled sign, three executions of the average in
  the directions `(a, ¬a, a)` and the controlled clean reflections before the second and third
  (`Node.execOp_pieceW4_impl`), each lifted to the colour wires.
* `CWg.colour_eq`: **the three circuits of the colour**, each with the operator of its placed
  call, applied in turn, act as `colTG` of the family `famG ro ad U` selected through the call, on
  inputs with clean computed registers and clean mode wires.
-/

open Matrix

set_option linter.unusedSectionVars false
set_option synthInstance.maxSize 16384

namespace Graded

namespace Level

open Prog Node Logical Colour

section Defs

variable (Ro : Type) [Fintype Ro] [DecidableEq Ro] (h j : ℕ) (CW CD Sc : Type) [Fintype CW]
  [DecidableEq CW] [Rk CW] [Fintype CD] [DecidableEq CD] [Fintype Sc] [DecidableEq Sc] (nb wr : ℕ)

/-- **One colour operation, logically, on the colour wires**: the piece of colour `t` of the
family `Uf x` (`x` the read-only value and the modes) in the mode of the direction and the
enable, at the scale of the selector, selected coherently over the read-only value, the selector
and the two mode wires. -/
noncomputable def colTG (Uf : Bits (Ro ⊕ Fin 2) → Bits (FW h j) → Bits (FW h j) → Op (CW ⊕ CD))
    (t : Fin h → Bool) : Op (CWg Ro h j CW CD Sc nb wr 23 (2 * h) (nWg h j CW)) :=
  liftOp Sum.inl (selOpG fun c : Bits (Ro ⊕ (Fin 4 ⊕ Fin 2)) =>
    execOp (pieceW4 (Uf (rmS c)) t (σOf (c ∘ Sum.inr ∘ Sum.inl))) (c (.inr (.inr 0)))
      (c (.inr (.inr 1))))

end Defs

namespace CWg

variable {Ro : Type} [Fintype Ro] [DecidableEq Ro] {h j : ℕ} {CW CD Sc : Type} [Fintype CW]
  [DecidableEq CW] [Rk CW] [Fintype CD] [DecidableEq CD] [Fintype Sc] [DecidableEq Sc] {nb wr : ℕ}

/-- **The colour operation as executions, reflections and the sign.** -/
theorem colT_eq (Uf : Bits (Ro ⊕ Fin 2) → Bits (FW h j) → Bits (FW h j) → Op (CW ⊕ CD))
    (hU : ∀ lb p r, Uf lb p r ∈ Matrix.unitaryGroup (Bits (CW ⊕ CD)) ℂ)
    (t : Fin h → Bool) :
    colTG Ro h j CW CD Sc nb wr Uf t =
      signT Ro h j CW CD Sc nb wr * (exT Ro h j CW CD Sc nb wr 23 (2 * h) (nWg h j CW) Uf t false *
        (reflT Ro h j CW CD Sc nb wr * (exT Ro h j CW CD Sc nb wr 23 (2 * h) (nWg h j CW) Uf t true *
          (reflT Ro h j CW CD Sc nb wr * exT Ro h j CW CD Sc nb wr 23 (2 * h) (nWg h j CW) Uf t false)))) := by
  have hc : ∀ c : Bits (Ro ⊕ (Fin 4 ⊕ Fin 2)),
      execOp (pieceW4 (Uf (rmS c)) t (σOf (c ∘ Sum.inr ∘ Sum.inl))) (c (.inr (.inr 0)))
        (c (.inr (.inr 1))) = _ :=
    fun c => execOp_pieceW4_impl (hU (rmS c)) t _ _ _
  unfold colTG signT reflT exT
  simp only [hc, Matrix.one_mul, Matrix.mul_one, mjG, ← selOpG_mul, liftOp_mul Sum.inl_injective]
  simp only [show (2 : Fin 3) = 1 ↔ False by decide, show (0 : Fin 3) = 1 ↔ False by decide,
    if_false, if_true, Bool.xor_false, Bool.xor_true, Matrix.mul_assoc]

/-! ### The three circuits of a colour -/

section Calls

variable (Ro h j CW CD Sc nb wr)

/-- **The gates of call `d` before its placed call**: the execution `d` (the middle one in the
opposite direction), preceded by the controlled clean reflection for `d = 1, 2`. -/
noncomputable def preC (t : Fin h → Bool) : Fin 3 → List (Gate (CWg Ro h j CW CD Sc nb wr 23 (2 * h) (nWg h j CW)))
  | 0 => execPre Ro h j CW CD Sc nb wr (nWg h j CW) false t
  | 1 => reflL Ro h j CW CD Sc nb wr ++ execPre Ro h j CW CD Sc nb wr (nWg h j CW) true t
  | 2 => reflL Ro h j CW CD Sc nb wr ++ execPre Ro h j CW CD Sc nb wr (nWg h j CW) false t

/-- **The gates of call `d` after its placed call**; the last call ends with the sign. -/
noncomputable def postC (t : Fin h → Bool) : Fin 3 → List (Gate (CWg Ro h j CW CD Sc nb wr 23 (2 * h) (nWg h j CW)))
  | 0 => execPost Ro h j CW CD Sc nb wr (nWg h j CW) false t
  | 1 => execPost Ro h j CW CD Sc nb wr (nWg h j CW) true t
  | 2 => execPost Ro h j CW CD Sc nb wr (nWg h j CW) false t ++ signL Ro h j CW CD Sc nb wr

/-- The operator of call `d`: its gates around the operator `callA ro ad U` of the placed call. -/
noncomputable def sOp (t : Fin h → Bool)
    {Rc : Type} {Li : ℕ} (ro : Rc ↪ Ro ⊕ Fin 2) (ad : Fin Li ↪ LeafCall.AdG h j)
    (U : Bits (Rc ⊕ Fin Li) → Op (CW ⊕ CD)) (d : Fin 3) :
    Op (CWg Ro h j CW CD Sc nb wr 23 (2 * h) (nWg h j CW)) :=
  Circ.listOp (postC Ro h j CW CD Sc nb wr t d) *
    blk (qL Ro h j CW CD Sc nb wr 23 (2 * h) (nWg h j CW)) (callA Ro h j CW CD Sc nb wr 23 (nWg h j CW) ro ad U) *
      Circ.listOp (preC Ro h j CW CD Sc nb wr t d)

end Calls

/-- The clean computed registers and mode wires. -/
def CleanA (z : Bits (CWg Ro h j CW CD Sc nb wr 23 (2 * h) (nWg h j CW))) : Prop :=
  (∀ v, z (l1C Ro h j CW CD Sc nb wr 23 (2 * h) (nWg h j CW) v) = false) ∧
  (∀ v, z (l2C Ro h j CW CD Sc nb wr 23 (2 * h) (nWg h j CW) v) = false) ∧
  (∀ v, z (l3C Ro h j CW CD Sc nb wr 23 (2 * h) (nWg h j CW) v) = false) ∧
  ∀ i, z (muC Ro h j CW CD Sc nb wr 23 (2 * h) (nWg h j CW) i) = false

lemma cleanA_liftOp_inl {Kc : Type*} (M : Op (PPg Ro h j CW CD))
    {Y : Matrix (Bits (CWg Ro h j CW CD Sc nb wr 23 (2 * h) (nWg h j CW))) Kc ℂ}
    (hY : ∀ z k, Y z k ≠ 0 → CleanA z) :
    ∀ z k, (liftOp (Sum.inl : PPg Ro h j CW CD → CWg Ro h j CW CD Sc nb wr 23 (2 * h) (nWg h j CW)) M * Y)
      z k ≠ 0 → CleanA z := by
  intro z k hz
  obtain ⟨y, hzy, hy⟩ := support_liftOp_mul Sum.inl_injective M hz
  have e : ∀ a, z (Sum.inr a) = y (Sum.inr a) := fun a => hzy _ (by rintro ⟨b, hb⟩; cases hb)
  obtain ⟨h1, h2, h3, h4⟩ := hY y k hy
  exact ⟨fun v => (e _).trans (h1 v), fun v => (e _).trans (h2 v), fun v => (e _).trans (h3 v),
    fun i => (e _).trans (h4 i)⟩

lemma cleanA_mono_id {Kc : Type*} (θ : Bits (CWg Ro h j CW CD Sc nb wr 23 (2 * h) (nWg h j CW)) → ℂ)
    {Y : Matrix (Bits (CWg Ro h j CW CD Sc nb wr 23 (2 * h) (nWg h j CW))) Kc ℂ}
    (hY : ∀ z k, Y z k ≠ 0 → CleanA z) :
    ∀ z k, (mono id θ * Y) z k ≠ 0 → CleanA z := by
  intro z k hz
  obtain ⟨y, hzy, hy⟩ := support_mono_mul hz
  rw [hzy]
  exact hY y k hy

lemma reflT_eq_mono : ∃ θ, reflT Ro h j CW CD Sc nb wr = mono id θ := ⟨_, reflT_mono⟩

/-- **The three circuits of a colour act as the colour operation**: on inputs with clean
computed registers and clean mode wires, the circuits of calls `0, 1, 2`, each with the operator
of its placed call, applied in turn, are `colTG` of the family `famG ro ad U` selected through the
call. -/
theorem colour_eq (t : Fin h → Bool)
    {Rc : Type} {Li : ℕ} (ro : Rc ↪ Ro ⊕ Fin 2) (ad : Fin Li ↪ LeafCall.AdG h j)
    (U : Bits (Rc ⊕ Fin Li) → Op (CW ⊕ CD))
    (hU : ∀ x, U x ∈ Matrix.unitaryGroup (Bits (CW ⊕ CD)) ℂ) {Kc : Type*}
    (X : Matrix (Bits (CWg Ro h j CW CD Sc nb wr 23 (2 * h) (nWg h j CW))) Kc ℂ)
    (hX : ∀ z k, X z k ≠ 0 → CleanA z) :
    sOp Ro h j CW CD Sc nb wr t ro ad U 2 * (sOp Ro h j CW CD Sc nb wr t ro ad U 1 * (sOp Ro h j CW CD Sc nb wr t ro ad U 0 * X)) =
      colTG Ro h j CW CD Sc nb wr (famG ro ad U) t * X := by
  have hU' : ∀ lb p r, famG ro ad U lb p r ∈
      Matrix.unitaryGroup (Bits (CW ⊕ CD)) ℂ := fun lb p r => hU _
  have hmid : ∀ (df : Bool) (Y : Matrix (Bits (CWg Ro h j CW CD Sc nb wr 23 (2 * h) (nWg h j CW))) Kc ℂ),
      (∀ z k, Y z k ≠ 0 → CleanA z) →
      Circ.listOp (execPost Ro h j CW CD Sc nb wr (nWg h j CW) df t) *
          (blk (qL Ro h j CW CD Sc nb wr 23 (2 * h) (nWg h j CW))
            (callA Ro h j CW CD Sc nb wr 23 (nWg h j CW) ro ad U) *
            (Circ.listOp (execPre Ro h j CW CD Sc nb wr (nWg h j CW) df t) * Y)) =
        exT Ro h j CW CD Sc nb wr 23 (2 * h) (nWg h j CW) (famG ro ad U) t df * Y := by
    intro df Y hY
    exact exec_eq df t ro ad U Y fun z k hz => ⟨(hY z k hz).1, (hY z k hz).2.1, (hY z k hz).2.2.2⟩
  have hrefl : ∀ (Y : Matrix (Bits (CWg Ro h j CW CD Sc nb wr 23 (2 * h) (nWg h j CW))) Kc ℂ),
      (∀ z k, Y z k ≠ 0 → CleanA z) →
      Circ.listOp (reflL Ro h j CW CD Sc nb wr) * Y = reflT Ro h j CW CD Sc nb wr * Y :=
    fun Y hY => refl_eq Y fun z k hz => (hY z k hz).2.2.1
  obtain ⟨θR, hθR⟩ := reflT_eq_mono (CD := CD) (CW := CW) (nb := nb) (wr := wr) (Ro := Ro) (h := h) (j := j)
    (Sc := Sc)
  have hcE : ∀ (df : Bool) (Y : Matrix (Bits (CWg Ro h j CW CD Sc nb wr 23 (2 * h) (nWg h j CW))) Kc ℂ),
      (∀ z k, Y z k ≠ 0 → CleanA z) → ∀ z k,
      (exT Ro h j CW CD Sc nb wr 23 (2 * h) (nWg h j CW) (famG ro ad U) t df * Y) z k ≠ 0 →
        CleanA z := fun df Y hY => cleanA_liftOp_inl _ hY
  have hcR : ∀ (Y : Matrix (Bits (CWg Ro h j CW CD Sc nb wr 23 (2 * h) (nWg h j CW))) Kc ℂ),
      (∀ z k, Y z k ≠ 0 → CleanA z) → ∀ z k, (reflT Ro h j CW CD Sc nb wr * Y) z k ≠ 0 → CleanA z := by
    intro Y hY
    rw [hθR]
    exact cleanA_mono_id θR hY
  rw [colT_eq _ hU']
  unfold sOp preC postC
  simp only [Circ.listOp_append, Matrix.mul_assoc]
  rw [hmid false X hX, hrefl _ (hcE false X hX), hmid true _ (hcR _ (hcE false X hX)),
    hrefl _ (hcE true _ (hcR _ (hcE false X hX))),
    hmid false _ (hcR _ (hcE true _ (hcR _ (hcE false X hX)))), sign_eq]

end CWg

end Level

end Graded
