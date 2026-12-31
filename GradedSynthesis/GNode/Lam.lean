import GradedSynthesis.GNode.Q

/-!
# One execution of the four-branch average `Λ` in mode `(m, e)` (Section 4.2)

* `QT_hermitian`: `Q_t` is Hermitian (it is unitary and self-inverse), so `Λᴴ` differs from `Λ`
  only by the phase of the branch `iQ` (`execOp_avgOp`).
* `brLevelG`: on `XBG = (enable ⊕ coins) ⊕ (flag ⊕ XQ)`, the enabled branch operators
  `Σ |k,b⟩⟨k,b| ⊗ (k ? branchE Q m b : 1)` from `qLevelG` and a lookup-controlled template
  (`S`/`S†` on the first coin, `X` on the flag).
* `lamLevelG`: with the coin Hadamards, `Σ_k |k⟩⟨k| ⊗ execOp Λ m k` on
  `enable ⊕ (coins ⊕ (flag ⊕ XQ))`.

Since `Q_t` is self-inverse, the three executions of a piece (`Λ, Λᴴ, Λ`) call the children with
the same direction rule (`¬grade`); only the phase of the branch `iQ` changes.
-/

open Matrix

set_option linter.unusedSectionVars false
set_option synthInstance.maxSize 2048

namespace Graded

namespace Node

open Logical Prog

variable {h j : ℕ} {CW CD CP : Type} [Fintype CW] [DecidableEq CW] [Fintype CD] [DecidableEq CD]

/-- **`Q_t` is Hermitian.** -/
theorem QT_hermitian {U : Bits (FW h j) → Bits (FW h j) → Op (CW ⊕ CD)}
    (hU : ∀ p r, U p r ∈ Matrix.unitaryGroup (Bits (CW ⊕ CD)) ℂ) (t : Fin h → Bool) :
    (QT U t)ᴴ = QT U t := by
  have hm := QT_mem_unitaryGroup hU t
  have hs := QT_mul_self hU t
  have h1 : (QT U t)ᴴ * QT U t = 1 := by
    have := (Matrix.mem_unitaryGroup_iff').1 hm; rwa [star_eq_conjTranspose] at this
  calc (QT U t)ᴴ = (QT U t)ᴴ * (QT U t * QT U t) := by rw [hs, Matrix.mul_one]
    _ = QT U t := by rw [← Matrix.mul_assoc, h1, Matrix.one_mul]

/-! ### The branch level -/

/-- **The enabled branch operators on the branch level.** -/
noncomputable def brTG (U : Bits (FW h j) → Bits (FW h j) → Op (CW ⊕ CD)) (c : Fin h → Bool)
    (m : Bool) : Op (XBG h j CW CD) :=
  selOpG fun kb : Bits (Fin 1 ⊕ Fin 2) =>
    if kb (Sum.inl 0) then branchE (QT U c) m (kb ∘ Sum.inr) else 1

/-- The first coin. -/
def cb0G : XBG h j CW CD := .inl (.inr 0)

/-- The flag of `Λ`. -/
def uWG : XBG h j CW CD := .inr (.inl ())

/-- The phase and flag template of the branch level. -/
def pfTmG : List (Gate (XBG h j CW CD) × Fin 3) :=
  [(Gate.s cb0G, 0), (Gate.sdg cb0G, 1), (Gate.x uWG, 2)]

/-- Inputs of the branch template: the adjoint label wire and the control register. -/
def inpBG {Lw : Type} (wa : Lw) : Fin 1 ⊕ (Fin 1 ⊕ Fin 2) → Lw ⊕ XBG h j CW CD :=
  Sum.elim (fun _ => Sum.inl wa) (fun q => Sum.inr (Sum.inl q))

/-- Keys of the branch template. -/
def fsBG (mA : Bool → Bool) (κ : Fin 3) (v : Bits (Fin 1 ⊕ (Fin 1 ⊕ Fin 2))) : Bool :=
  if κ = 0 then v (.inr (.inl 0)) && !v (.inr (.inr 1)) && !mA (v (.inl 0))
  else if κ = 1 then v (.inr (.inl 0)) && !v (.inr (.inr 1)) && mA (v (.inl 0))
  else v (.inr (.inl 0)) && v (.inr (.inr 0)) && v (.inr (.inr 1))

lemma op_x_uWG : (Gate.x (uWG (h := h) (j := j) (CW := CW) (CD := CD))).op =
    liftOp Sum.inr (flagFlip : Op (Unit ⊕ XQ h j CW CD)) := by
  unfold flagFlip
  rw [← Gate.op_map Sum.inr_injective]
  rfl

/-- The branch template as a product of selections. -/
lemma pf_eqG (mA : Bool → Bool) (a : Bool) :
    condOp (fun r : Bits (XBG h j CW CD) => fsBG mA 2 (Sum.elim (fun _ => a) (r ∘ Sum.inl)))
        (Gate.x uWG).op *
      (condOp (fun r : Bits (XBG h j CW CD) => fsBG mA 1 (Sum.elim (fun _ => a) (r ∘ Sum.inl)))
          (Gate.sdg cb0G).op *
        (condOp (fun r : Bits (XBG h j CW CD) => fsBG mA 0 (Sum.elim (fun _ => a) (r ∘ Sum.inl)))
          (Gate.s cb0G).op * 1)) =
      selOpG (fun kb : Bits (Fin 1 ⊕ Fin 2) =>
        if kb (.inl 0) && kb (.inr 0) && kb (.inr 1) then flagFlip else 1) *
      selOpG (fun kb : Bits (Fin 1 ⊕ Fin 2) =>
        (if BqG kb then (if mA a then -Complex.I else Complex.I) else 1) •
          (1 : Op (Unit ⊕ XQ h j CW CD))) := by
  rw [Matrix.mul_one, op_x_uWG, op_sdg', op_s', condOp_mono_id, condOp_mono_id, mono_mul_mono]
  have hA : condOp (fun r : Bits (XBG h j CW CD) =>
      fsBG mA 2 (Sum.elim (fun _ => a) (r ∘ Sum.inl)))
      (liftOp Sum.inr (flagFlip : Op (Unit ⊕ XQ h j CW CD))) =
      selOpG (fun kb : Bits (Fin 1 ⊕ Fin 2) =>
        if kb (.inl 0) && kb (.inr 0) && kb (.inr 1) then flagFlip else 1) :=
    (selOpG_if (fun kb : Bits (Fin 1 ⊕ Fin 2) => kb (.inl 0) && kb (.inr 0) && kb (.inr 1))
      flagFlip).symm
  rw [hA]
  congr 1
  rw [← mono_id_inl_eq_selOpG]
  apply mono_congr
  · intro r
    rcases Bool.eq_false_or_eq_true (r (Sum.inl (Sum.inl 0))) with hk | hk <;>
    rcases Bool.eq_false_or_eq_true (r (Sum.inl (Sum.inr 0))) with h0 | h0 <;>
    rcases Bool.eq_false_or_eq_true (r (Sum.inl (Sum.inr 1))) with h1 | h1 <;>
    rcases Bool.eq_false_or_eq_true (mA a) with hm | hm <;>
    simp [fsBG, phaseOn, BqG, cb0G, hk, h0, h1, hm]
  · intro r _; rfl

lemma pfTmG_nodup :
    ∀ p ∈ (pfTmG (h := h) (j := j) (CW := CW) (CD := CD)), p.1.wires.Nodup := by
  intro p hp
  simp only [pfTmG, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl <;> simp [Gate.wires]

lemma pfTmG_pres {Lw : Type} (wa : Lw) (mA : Bool → Bool) (x : Bits Lw) :
    ∀ p ∈ (pfTmG (h := h) (j := j) (CW := CW) (CD := CD)),
      Pres p.1.op (fun r => fun κ => fsBG mA κ ((Sum.elim x r : Bits (Lw ⊕ XBG h j CW CD)) ∘
        inpBG wa)) := by
  intro p hp
  simp only [pfTmG, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl
  · rw [op_s']; exact Pres.mono_id _ _
  · rw [op_sdg']; exact Pres.mono_id _ _
  · apply Pres.gate
    intro z z' hz
    have e : z ∘ Sum.inl = z' ∘ Sum.inl := by
      funext q; exact hz (.inl q) (by simp [Gate.wires, uWG])
    have e' : ((Sum.elim x z : Bits (Lw ⊕ XBG h j CW CD)) ∘ inpBG wa) =
        ((Sum.elim x z' : Bits (Lw ⊕ XBG h j CW CD)) ∘ inpBG wa) := by
      funext v
      rcases v with v | q
      · rfl
      · exact congrFun e q
    simp only [e']

/-- **The enabled branch operators** from the controlled `Q_t` and a lookup-controlled
template. -/
@[irreducible] noncomputable def brLevelG (csem : CP → Op (CW ⊕ CD)) {Mc : ℕ} (eA : AltG h j ≃ Fin Mc)
    {Evc : Type} [Fintype Evc] [DecidableEq Evc] {wc : Evc → ℕ}
    {coeffc : (Fin Mc → CP) → ∀ e, Matrix (Fin (wc e)) (Fin (wc e)) (ZMod 2)}
    (Lw : Type) [Fintype Lw] [DecidableEq Lw] (wa : Lw) (cA : Bool → Fin h → Bool)
    (mA : Bool → Bool) (kids : Bits Lw → Bits (FW h j) → Bits (FW h j) → CP) {tC wC sC : ℝ}
    (hcall : CallAt csem eA wc coeffc Lw (fun x => altsG (kids x) (cA (x wa))) tC wC sC) :
    LCons Lw (XBG h j CW CD) Evc wc (fun x => coeffc (altsG (kids x) (cA (x wa)) ∘ eA.symm))
      (fun x => brTG (fun p r => csem (kids x p r)) (cA (x wa)) (mA (x wa)))
      (tC + (24 * h + 2 * j + 113))
      (wC + (6 * h + 36))
      (sC + (86 * h + 8 * j + 334)) := by
  have hQ := qLevelG csem eA Lw wa cA kids hcall
  have hP := LFree.condT (Lw := Lw) (X := XBG h j CW CD) (K := Fin 3) (inpBG wa) (fsBG mA)
    pfTmG pfTmG_nodup (fun x => pfTmG_pres wa mA x)
  have hP' := hP.congrM (M' := fun x =>
      selOpG (fun kb : Bits (Fin 1 ⊕ Fin 2) =>
        if kb (.inl 0) && kb (.inr 0) && kb (.inr 1) then flagFlip else 1) *
      selOpG (fun kb : Bits (Fin 1 ⊕ Fin 2) =>
        (if BqG kb then (if mA (x wa) then -Complex.I else Complex.I) else 1) •
          (1 : Op (Unit ⊕ XQ h j CW CD)))) (fun x => by
    rw [gsub_maskT _ pfTmG (pfTmG_pres wa mA x)]
    simp only [pfTmG, List.map_cons, List.map_nil, List.reverse_cons, List.reverse_nil,
      List.nil_append, List.cons_append, List.prod_cons, List.prod_nil]
    exact pf_eqG mA (x wa))
  have h1 := LCons.post hQ hP'
  refine (h1.congrM fun x => ?_).weaken ?_ ?_ ?_
  · have hq : qCtlG (fun p r => csem (kids x p r)) (cA (x wa)) =
        selOpG (fun kb : Bits (Fin 1 ⊕ Fin 2) =>
          if BqG kb then liftOp Sum.inr (QT (fun p r => csem (kids x p r)) (cA (x wa))) else 1) := by
      unfold qCtlG ιQG
      rw [liftOp_comp Sum.inr_injective Sum.inr_injective]
      exact (selOpG_if BqG _).symm
    rw [hq, selOpG_mul, selOpG_mul]
    unfold brTG
    refine congrArg selOpG (funext fun kb => ?_)
    unfold branchE BqG
    simp only [Function.comp_apply]
    rcases Bool.eq_false_or_eq_true (kb (Sum.inl 0)) with hk | hk <;>
    rcases Bool.eq_false_or_eq_true (kb (Sum.inr 0)) with h0 | h0 <;>
    rcases Bool.eq_false_or_eq_true (kb (Sum.inr 1)) with h1 | h1 <;>
    simp [hk, h0, h1]
  · simp only [Fintype.card_sum, Fintype.card_fin, pfTmG, List.length_cons, List.length_nil]
    push_cast; linarith
  · simp only [Fintype.card_sum, Fintype.card_fin]
    push_cast; linarith
  · simp only [Fintype.card_sum, Fintype.card_fin, pfTmG, List.length_cons, List.length_nil]
    push_cast; linarith

/-! ### `Λ` on `enable ⊕ (coins ⊕ (flag ⊕ XQ))` -/

/-- Wires of one execution of `Λ`: enable, coins, flag, selected-child space. -/
abbrev XLG (h j : ℕ) (CW CD : Type) := Fin 1 ⊕ (Fin 2 ⊕ (Unit ⊕ XQ h j CW CD))

/-- **One execution of `Λ` in mode `(m, k)`, enabled by the first wire.** -/
@[irreducible] noncomputable def lamLevelG (csem : CP → Op (CW ⊕ CD))
    (hcs : ∀ q, csem q ∈ Matrix.unitaryGroup (Bits (CW ⊕ CD)) ℂ) {Mc : ℕ}
    (eA : AltG h j ≃ Fin Mc) {Evc : Type} [Fintype Evc] [DecidableEq Evc] {wc : Evc → ℕ}
    {coeffc : (Fin Mc → CP) → ∀ e, Matrix (Fin (wc e)) (Fin (wc e)) (ZMod 2)}
    (Lw : Type) [Fintype Lw] [DecidableEq Lw] (wa : Lw) (cA : Bool → Fin h → Bool)
    (mA : Bool → Bool) (kids : Bits Lw → Bits (FW h j) → Bits (FW h j) → CP) {tC wC sC : ℝ}
    (hcall : CallAt csem eA wc coeffc Lw (fun x => altsG (kids x) (cA (x wa))) tC wC sC) :
    LCons Lw (XLG h j CW CD) Evc wc (fun x => coeffc (altsG (kids x) (cA (x wa)) ∘ eA.symm))
      (fun x => selOpG fun k : Bits (Fin 1) =>
        execOp (avgOp (QT (fun p r => csem (kids x p r)) (cA (x wa)))) (mA (x wa)) (k 0))
      (tC + (24 * h + 2 * j + 113))
      (wC + (6 * h + 36))
      (sC + (86 * h + 8 * j + 338)) := by
  have hB := (brLevelG csem eA Lw wa cA mA kids hcall).mapX
    (Equiv.sumAssoc (Fin 1) (Fin 2) (Unit ⊕ XQ h j CW CD)) (Equiv.injective _)
  have hH := LFree.ofGatesX (Lw := Lw) ((Circ.hLayer (coinW 2 (Unit ⊕ XQ h j CW CD))).map
    (Gate.map (Sum.inr : Fin 2 ⊕ (Unit ⊕ XQ h j CW CD) → XLG h j CW CD)))
  rw [Circ.listOp_map Sum.inr_injective] at hH
  have hc : (((Circ.hLayer (coinW 2 (Unit ⊕ XQ h j CW CD))).map
      (Gate.map (Sum.inr : Fin 2 ⊕ (Unit ⊕ XQ h j CW CD) → XLG h j CW CD))).map
        Gate.cost).sum = 0 := by
    have e : (Gate.cost ∘ Gate.map (Sum.inr : Fin 2 ⊕ (Unit ⊕ XQ h j CW CD) → XLG h j CW CD) ∘
        Gate.h) = fun _ => 0 := by
      funext i; rfl
    simp [Circ.hLayer, e]
  rw [hc] at hH
  have hl : ((((Circ.hLayer (coinW 2 (Unit ⊕ XQ h j CW CD))).map
      (Gate.map (Sum.inr : Fin 2 ⊕ (Unit ⊕ XQ h j CW CD) → XLG h j CW CD))).length : ℕ) : ℝ) = 2 := by
    simp [Circ.hLayer, coinW]
  rw [hl] at hH
  have h1 := LCons.pre hH (LCons.post hB hH)
  refine (h1.congrM fun x => ?_).weaken (by push_cast; linarith) (by push_cast; linarith)
    (by push_cast; linarith)
  have hQ := QT_hermitian (fun p r => hcs (kids x p r)) (cA (x wa))
  unfold brTG
  rw [liftOp_sumAssoc_selOpG, ← selOpG_const, selOpG_mul, selOpG_mul]
  refine congrArg selOpG (funext fun k => ?_)
  rw [execOp_avgOp hQ, selectOp_eq_selOpG]
  rfl

end Node

end Graded
