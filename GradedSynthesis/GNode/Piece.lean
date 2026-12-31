import GradedSynthesis.GNode.Lam

/-!
# One piece in mode `(a, k)`: three executions of `Λ`, two controlled reflections, a sign

`execOp (ampWord Λ J) a k = (k ? -1 : 1) · Λ_{a} R_k Λ_{¬a} R_k Λ_{a}` with `R_k = (k ? R : 1)`
(`execOp_ampWord`). On the piece wires `enable ⊕ (WN ⊕ DQ)` the reflection `R` about the clean
piece signal (branches, flag, second address register and child work all zero) is
`X_k · reflOp (k :: signal) · X_k` (`LFree.ctrlReflG`), the sign is `Z_k`, and the three
executions of `Λ` come from `lamLevelG` (events `Fin 3 × Evc`, one call each). `pieceLevelG`
gives

`Σ_k |k⟩⟨k| ⊗ execOp (pieceW U t) a k`,

with the colour `t` and the adjoint flag `a` read from the same label wire. The reflection tests
every persistent signal wire, including those whose cleanliness is guaranteed only after
compression (the child work), as Section 7.2 (Appendix D) requires.
-/

open Matrix

set_option linter.unusedSectionVars false
set_option synthInstance.maxSize 2048

namespace Graded

namespace Node

open Logical Prog

variable {h j : ℕ} {CW CD CP : Type} [Fintype CW] [DecidableEq CW] [Fintype CD] [DecidableEq CD]

/-- The clean reflection of a piece, relabelled to `signal ⊕ graded data`. -/
lemma liftOp_eP_cleanRefl :
    liftOp (eP (h := h) (j := j) (CW := CW) (CD := CD))
        (cleanRefl (avgEmb (Jw (WQ h j CW) (DQ h j CD)))) =
      cleanRefl (Jw (WN h j CW) (DQ h j CD)) := by
  rw [liftOp_equiv_eq]
  unfold cleanRefl
  rw [← eP_avgEmb, conjTranspose_mul]
  simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, Matrix.mul_smul, Matrix.smul_mul,
    Matrix.mul_assoc]
  rw [bemb_zeroExt_mul_conjTranspose]

/-- Wires of a piece: enable ⊕ (piece signal ⊕ graded data). -/
abbrev XPG (h j : ℕ) (CW CD : Type) := Fin 1 ⊕ (WN h j CW ⊕ DQ h j CD)

/-- The enable wire of a piece. -/
def kPG : XPG h j CW CD := .inl 0

/-- The piece signal wires. -/
noncomputable def wlPG : List (XPG h j CW CD) :=
  (Finset.univ.toList : List (WN h j CW)).map fun w => .inr (.inl w)

lemma wlPG_nodup : ((kPG (h := h) (j := j) (CW := CW) (CD := CD)) :: wlPG).Nodup := by
  refine List.nodup_cons.2 ⟨?_, (Finset.nodup_toList _).map (fun a b h => by simpa using h)⟩
  simp [wlPG, kPG]

lemma length_wlPG : (wlPG (h := h) (j := j) (CW := CW) (CD := CD)).length =
    Fintype.card (WN h j CW) := by
  simp [wlPG]

lemma ctrlReflG_eq :
    (Gate.x (kPG (h := h) (j := j) (CW := CW) (CD := CD))).op *
        ReflGadget.reflOp (kPG :: wlPG) * (Gate.x kPG).op =
      selOpG fun k : Bits (Fin 1) =>
        if k 0 then cleanRefl (Jw (WN h j CW) (DQ h j CD)) else 1 := by
  rw [op_x', AmpRefl.cleanRefl_Jw]
  have e1 : (fun k : Bits (Fin 1) => if k 0 then (mono id fun y : Bits (WN h j CW ⊕
      DQ h j CD) => if y ∘ Sum.inl = zb then (-1 : ℂ) else 1) else 1) =
      fun k => mono id fun y => if k 0 then (if y ∘ Sum.inl = zb then (-1 : ℂ) else 1) else 1 := by
    funext k
    split_ifs
    · rfl
    · exact mono_id_one.symm
  rw [e1, selOpG_mono]
  unfold ReflGadget.reflOp
  rw [mono_mul_mono, mono_mul_mono]
  apply mono_congr
  · intro y
    simp only [Function.comp_apply, id, mul_one, one_mul]
    have htail : wlPG.all (fun w => !(xFun (kPG (h := h) (j := j) (CW := CW) (CD := CD)) y w)) =
        wlPG.all (fun w => !y w) := by
      apply Bool.eq_iff_iff.2
      simp only [List.all_eq_true, Bool.not_eq_true']
      constructor
      · intro hw w hw'
        have := hw w hw'
        simp only [wlPG, List.mem_map] at hw'
        obtain ⟨a, -, rfl⟩ := hw'
        simpa [xFun, kPG] using this
      · intro hw w hw'
        have := hw w hw'
        simp only [wlPG, List.mem_map] at hw'
        obtain ⟨a, -, rfl⟩ := hw'
        simpa [xFun, kPG] using this
    have hzb : (wlPG.all fun w => !y w) = decide (((y ∘ Sum.inr) ∘ Sum.inl) = zb) := by
      apply Bool.eq_iff_iff.2
      simp only [List.all_eq_true, Bool.not_eq_true', decide_eq_true_eq]
      constructor
      · intro hw
        funext w
        exact hw (Sum.inr (Sum.inl w)) (by simp [wlPG])
      · intro hw w hw'
        simp only [wlPG, List.mem_map] at hw'
        obtain ⟨a, -, rfl⟩ := hw'
        exact congrFun hw a
    rw [List.all_cons, xFun_self, Bool.not_not, htail, hzb]
    show _ = (if y (Sum.inl 0) = true then _ else _)
    rcases Bool.eq_false_or_eq_true (y (Sum.inl 0)) with hk | hk
    · rw [show y kPG = y (Sum.inl 0) from rfl, hk]
      by_cases hc : (y ∘ Sum.inr) ∘ Sum.inl = zb <;> simp [hc]
    · rw [show y kPG = y (Sum.inl 0) from rfl, hk]
      simp
  · intro y _
    simp only [Function.comp_apply, id]
    exact xFun_xFun _ _

/-- **The controlled reflection of a piece.** -/
@[irreducible] noncomputable def LFree.ctrlReflG {Lw : Type} [Fintype Lw] [DecidableEq Lw] :
    LFree Lw (XPG h j CW CD)
      (fun _ => selOpG fun k : Bits (Fin 1) =>
        if k 0 then cleanRefl (Jw (WN h j CW) (DQ h j CD)) else 1)
      (4 * Fintype.card (WN h j CW) + 11) (Fintype.card (WN h j CW) + 4)
      (4 * Fintype.card (WN h j CW) + 13) := by
  have hX := LFree.ofGatesX (Lw := Lw) [Gate.x (kPG (h := h) (j := j) (CW := CW) (CD := CD))]
  have hR := LFree.refl (Lw := Lw) (kPG (h := h) (j := j) (CW := CW) (CD := CD) :: wlPG)
    wlPG_nodup
  have h1 := LFree.seq (LFree.seq hX hR) hX
  refine (h1.congrM fun _ => ?_).weaken ?_ ?_ ?_
  · rw [← ctrlReflG_eq, ← Matrix.mul_assoc]
    simp [Circ.listOp]
  · simp only [List.length_cons, length_wlPG, List.map_cons, List.map_nil, List.sum_cons,
      List.sum_nil, Gate.cost]
    push_cast; linarith
  · simp only [List.length_cons, length_wlPG]
    push_cast; linarith
  · simp only [List.length_cons, length_wlPG, List.length_nil]
    push_cast; linarith

/-- The mode of the `j`-th execution of `Λ` in a piece executed in mode `a`. -/
def mjG (i : Fin 3) (a : Bool) : Bool := if i = 1 then !a else a

lemma sign_eqG :
    (Gate.z (kPG (h := h) (j := j) (CW := CW) (CD := CD))).op =
      selOpG fun k : Bits (Fin 1) =>
        (if k 0 then -1 else 1 : ℂ) • (1 : Op (WN h j CW ⊕ DQ h j CD)) := by
  rw [op_z', ← mono_id_inl_eq_selOpG]
  rfl

lemma eP_injective' :
    Function.Injective (Sum.map id (eP (h := h) (j := j) (CW := CW) (CD := CD)) :
      XLG h j CW CD → XPG h j CW CD) :=
  Sum.map_injective.2 ⟨Function.injective_id, Equiv.injective _⟩

/-- The piece in mode `(a, k)` as a product over the three executions. -/
lemma piece_prodG (Λ : Op (Fin 2 ⊕ (Unit ⊕ XQ h j CW CD))) (a k : Bool) :
    liftOp (eP (h := h) (j := j) (CW := CW) (CD := CD))
        (execOp (ampWord Λ (avgEmb (Jw (WQ h j CW) (DQ h j CD)))) a k) =
      ((if k then -1 else 1 : ℂ) • (1 : Op (WN h j CW ⊕ DQ h j CD))) *
        (((1 * (liftOp eP (execOp Λ (mjG 2 a) k) *
            (if k then cleanRefl (Jw (WN h j CW) (DQ h j CD)) else 1))) *
          (liftOp eP (execOp Λ (mjG 1 a) k) *
            (if k then cleanRefl (Jw (WN h j CW) (DQ h j CD)) else 1))) *
          (liftOp eP (execOp Λ (mjG 0 a) k) * 1)) := by
  have hR : liftOp (eP (h := h) (j := j) (CW := CW) (CD := CD))
      (if k then cleanRefl (avgEmb (Jw (WQ h j CW) (DQ h j CD))) else 1) =
      if k then cleanRefl (Jw (WN h j CW) (DQ h j CD)) else 1 := by
    split_ifs
    · exact liftOp_eP_cleanRefl
    · exact liftOp_one (Equiv.injective _)
  have hS : liftOp (eP (h := h) (j := j) (CW := CW) (CD := CD))
      ((if k then -1 else 1 : ℂ) • (1 : Op (Fin 2 ⊕ (Unit ⊕ XQ h j CW CD)))) =
      (if k then -1 else 1 : ℂ) • (1 : Op (WN h j CW ⊕ DQ h j CD)) := by
    rw [liftOp_smul (Equiv.injective _), liftOp_one (Equiv.injective _)]
  have e0 : mjG 0 a = a := rfl
  have e1 : mjG 1 a = !a := rfl
  have e2 : mjG 2 a = a := rfl
  rw [execOp_ampWord, liftOp_mul (Equiv.injective _), liftOp_mul (Equiv.injective _),
    liftOp_mul (Equiv.injective _), liftOp_mul (Equiv.injective _),
    liftOp_mul (Equiv.injective _), hR, hS, e0, e1, e2]
  simp only [Matrix.one_mul, Matrix.mul_one, Matrix.mul_assoc]

/-- Non-Clifford cost of one execution of `Λ` besides the call. -/
noncomputable def tcLam (h j : ℕ) : ℝ := 24 * h + 2 * j + 113

/-- Width of one execution of `Λ` besides the call. -/
noncomputable def wcLam (h : ℕ) : ℝ := 6 * h + 36

/-- Description size of one execution of `Λ` besides the call. -/
noncomputable def scLam (h j : ℕ) : ℝ := 86 * h + 8 * j + 338

/-- **One piece in mode `(a, k)`**, the colour and the adjoint flag read from one label wire. -/
@[irreducible] noncomputable def pieceLevelG (csem : CP → Op (CW ⊕ CD))
    (hcs : ∀ q, csem q ∈ Matrix.unitaryGroup (Bits (CW ⊕ CD)) ℂ) {Mc : ℕ}
    (eA : AltG h j ≃ Fin Mc) {Evc : Type} [Fintype Evc] [DecidableEq Evc] {wc : Evc → ℕ}
    {coeffc : (Fin Mc → CP) → ∀ e, Matrix (Fin (wc e)) (Fin (wc e)) (ZMod 2)}
    (Lw : Type) [Fintype Lw] [DecidableEq Lw] (wa : Lw) (cA : Bool → Fin h → Bool)
    (kids : Bits Lw → Bits (FW h j) → Bits (FW h j) → CP) {tC wC sC : ℝ}
    (hcall : CallAt csem eA wc coeffc Lw (fun x => altsG (kids x) (cA (x wa))) tC wC sC) :
    LCons Lw (XPG h j CW CD) (Fin 3 × Evc) (fun p => wc p.2)
      (fun x p => coeffc (altsG (kids x) (cA (x wa)) ∘ eA.symm) p.2)
      (fun x => selOpG fun k : Bits (Fin 1) =>
        execOp (pieceW (fun p r => csem (kids x p r)) (cA (x wa))) (x wa) (k 0))
      (3 * (tC + tcLam h j + (4 * Fintype.card (WN h j CW) + 11)))
      (3 * (wC + wcLam h + (Fintype.card (WN h j CW) + 4)))
      (3 * (sC + scLam h j + (4 * Fintype.card (WN h j CW) + 13)) + 1) := by
  set Q' : Bits Lw → Op (Fin 2 ⊕ (Unit ⊕ XQ h j CW CD)) := fun x =>
    avgOp (QT (fun p r => csem (kids x p r)) (cA (x wa))) with hQ'
  set Rsel : Op (XPG h j CW CD) := selOpG fun k : Bits (Fin 1) =>
    if k 0 then cleanRefl (Jw (WN h j CW) (DQ h j CD)) else 1 with hRsel
  have hL : ∀ i : Fin 3, LCons Lw (XPG h j CW CD) Evc wc
      (fun x => coeffc (altsG (kids x) (cA (x wa)) ∘ eA.symm))
      (fun x => liftOp (Sum.map id eP) (selOpG fun k : Bits (Fin 1) =>
        execOp (Q' x) (mjG i (x wa)) (k 0)))
      (tC + tcLam h j) (wC + wcLam h) (sC + scLam h j) := fun i =>
    (lamLevelG csem hcs eA Lw wa cA (mjG i) kids hcall).mapX _ eP_injective'
  have hR := LFree.ctrlReflG (h := h) (j := j) (CW := CW) (CD := CD) (Lw := Lw)
  have hsteps : ∀ i : Fin 3, LCons Lw (XPG h j CW CD) Evc wc
      (fun x => coeffc (altsG (kids x) (cA (x wa)) ∘ eA.symm))
      (fun x => liftOp (Sum.map id eP) (selOpG fun k : Bits (Fin 1) =>
        execOp (Q' x) (mjG i (x wa)) (k 0)) * (if i = 0 then 1 else Rsel))
      (tC + tcLam h j + (4 * Fintype.card (WN h j CW) + 11))
      (wC + wcLam h + (Fintype.card (WN h j CW) + 4))
      (sC + scLam h j + (4 * Fintype.card (WN h j CW) + 13)) := by
    intro i
    by_cases hi : i = 0
    · refine ((hL i).congrM fun x => ?_).weaken (by push_cast; linarith) (by push_cast; linarith)
        (by push_cast; linarith)
      rw [if_pos hi, Matrix.mul_one]
    · refine ((LCons.pre hR (hL i)).congrM fun x => ?_).weaken ?_ ?_ ?_
      · rw [if_neg hi]
      · push_cast; linarith
      · push_cast; linarith
      · push_cast; linarith
  have hT := LCons.ofFn 3 (fun _ x => coeffc (altsG (kids x) (cA (x wa)) ∘ eA.symm))
    _ _ _ _ hsteps
  have hZ := LFree.ofGatesX (Lw := Lw) [Gate.z (kPG (h := h) (j := j) (CW := CW) (CD := CD))]
  have h1 := LCons.post hT hZ
  refine (h1.congrM fun x => ?_).weaken ?_ ?_ ?_
  · rw [tprod_succ, tprod_succ, tprod_succ, tprod_zero]
    simp only [Circ.listOp, Matrix.one_mul, Fin.succ_zero_eq_one, Fin.succ_one_eq_two,
      show (1 : Fin 3) ≠ 0 from by decide, show (2 : Fin 3) ≠ 0 from by decide,
      eq_self_iff_true, if_true, if_false, Matrix.mul_one]
    rw [sign_eqG, hRsel]
    simp only [liftOp_sumMap_selOpG (Equiv.injective (eP (h := h) (j := j) (CW := CW)
        (CD := CD))), selOpG_mul]
    refine congrArg selOpG (funext fun k => ?_)
    rw [show pieceW (fun p r => csem (kids x p r)) (cA (x wa)) =
      liftOp eP (ampWord (Q' x) (avgEmb (Jw (WQ h j CW) (DQ h j CD)))) from rfl,
      execOp_liftOp (Equiv.injective _), piece_prodG]
    simp only [Matrix.one_mul, Matrix.mul_one, Matrix.mul_assoc]
  · simp only [Fin.sum_univ_three, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
      Gate.cost]
    push_cast; linarith
  · simp only [Fin.sum_univ_three]
    push_cast; linarith
  · simp only [Fin.sum_univ_three, List.length_cons, List.length_nil]
    push_cast; linarith

end Node

end Graded
