import GradedSynthesis.GNode.FourScale

/-!
# One circuit for the four-scale average, covering all four scales (Sections 4.3 and 4.4, Eq. (64))

The four-scale analogue of `Node.qLevelG`, `Node.brLevelG` and `Node.lamLevelG`, with the scale
read from label wires (`σf (x ∘ sel)`), so that one circuit serves all four scales:

* `Node.qLevelG4`: the single call of `Q_t` under the common enable
  `e ∧ b₀ ∧ (¬b₁ ∨ σ ≠ 0)` (`Node.qCtl4`). It is the branch-controlled `Q_t` of `Node.qLevelG`
  (one child call, the colour test with the reduced address of `Node.altsG`) with its second
  coin replaced by the computed bit `b₁ ∧ [σ = 0]`, loaded from the coin and the scale wires and
  erased after the call.
* `Node.brLevelG4`: the enabled branch operations of the scale-`σ` average (`Node.brTG4`): the
  controlled sector sign before the call in the adjoint direction, the call, and after it the
  controlled sector sign in the forward direction, the controlled phases `±i`, `-1` and the
  controlled flag flip, all loaded from the label and the control register (`LFree.condT`).
* `Node.lamLevelG4`: with the coin Hadamards, one execution of the scale-`σ` average in mode
  `(m, k)`, `execOp (avgOp4 (QT …) ZQ σ) m k`, enabled by the first wire.

Every flag operation, phase, sector sign and control is applied by gates whose conditions are
computed on every branch, and the costs are charged whether or not a branch is selected.
-/

open Matrix

set_option linter.unusedSectionVars false
set_option synthInstance.maxSize 2048

namespace Graded

namespace Node

open Logical Prog

variable {h j : ℕ} {CW CD CP : Type} [Fintype CW] [DecidableEq CW] [Fintype CD] [DecidableEq CD]

/-! ### The call of `Q_t` under the common enable -/

/-- A condition on `K ⊕ R` read on both parts, around an operator lifted to `R`, is a selection
over `K`. -/
lemma condOp_inr_selOpG {K R : Type} [Fintype K] [DecidableEq K] [Fintype R] [DecidableEq R]
    (P : Bits K → Bits R → Bool) (A : Op R) :
    condOp (fun z : Bits (K ⊕ R) => P (z ∘ Sum.inl) (z ∘ Sum.inr)) (liftOp Sum.inr A) =
      selOpG fun k => condOp (P k) A := by
  ext z z'
  rw [condOp_apply, liftOp_apply Sum.inr_injective]
  simp only [selOpG, Matrix.of_apply]
  by_cases hl : z ∘ Sum.inl = z' ∘ Sum.inl
  · rw [if_pos ((agreeOff_inr_iff z z').2 hl), if_pos hl, condOp_apply]
    by_cases hP : P (z ∘ Sum.inl) (z ∘ Sum.inr)
    · rw [if_pos hP, if_pos hP]
    · rw [if_neg hP, if_neg hP]
      by_cases hzz : z = z'
      · subst hzz; simp
      · have hr : z ∘ Sum.inr ≠ z' ∘ Sum.inr := fun hr => hzz (by
          funext v; rcases v with a | b
          · exact congrFun hl a
          · exact congrFun hr b)
        rw [Matrix.one_apply_ne hzz, Matrix.one_apply_ne hr]
  · rw [if_neg (fun h' => hl ((agreeOff_inr_iff z z').1 h')), if_neg hl]
    by_cases hP : P (z ∘ Sum.inl) (z ∘ Sum.inr)
    · rw [if_pos hP]
    · rw [if_neg hP, Matrix.one_apply_ne (fun hzz => hl (by rw [hzz]))]

/-- The relabelling that replaces the second coin by a computed wire. -/
def φq (v : XBG h j CW CD) : Fin 1 ⊕ XBG h j CW CD :=
  if v = .inl (.inr 1) then .inl 0 else .inr v

lemma φq_injective : Function.Injective (φq (h := h) (j := j) (CW := CW) (CD := CD)) := by
  intro v v' hvv
  unfold φq at hvv
  by_cases hv : v = .inl (.inr 1) <;> by_cases hv' : v' = .inl (.inr 1)
  · rw [hv, hv']
  · rw [if_pos hv, if_neg hv'] at hvv; cases hvv
  · rw [if_neg hv, if_pos hv'] at hvv; cases hvv
  · rw [if_neg hv, if_neg hv'] at hvv; exact Sum.inr_injective hvv

lemma φq_ιQG (v : XQ h j CW CD) : φq (ιQG v) = .inr (ιQG v) := by
  unfold φq
  rw [if_neg (by simp [ιQG])]

/-- **The branch-controlled `Q_t` with its second coin read from a computed wire.** -/
lemma liftOp_φq_qCtlG (U : Bits (FW h j) → Bits (FW h j) → Op (CW ⊕ CD)) (t : Fin h → Bool) :
    liftOp φq (qCtlG U t) =
      selOpG fun k : Bits (Fin 1) =>
        condOp (fun r : Bits (XBG h j CW CD) => r (.inl (.inl 0)) && r (.inl (.inr 0)) && !(k 0))
          (liftOp ιQG (QT U t)) := by
  unfold qCtlG
  rw [liftOp_condOp φq_injective, ← liftOp_comp φq_injective ιQG_injective]
  have e : (φq (h := h) (j := j) (CW := CW) (CD := CD)) ∘ ιQG = Sum.inr ∘ ιQG :=
    funext fun v => φq_ιQG v
  rw [e, liftOp_comp Sum.inr_injective ιQG_injective]
  rw [← condOp_inr_selOpG (fun (k : Bits (Fin 1)) (r : Bits (XBG h j CW CD)) =>
    r (.inl (.inl 0)) && r (.inl (.inr 0)) && !(k 0))]
  refine condOp_congr (fun z => ?_) _
  simp only [ctlPG, BqG, Function.comp_apply, φq]
  rfl

/-- The inputs of the computed second coin: the coin and the scale wires. -/
def inpQ4 {Lw Ls : Type} (sel : Ls → Lw) : Fin 1 ⊕ Ls → Lw ⊕ XBG h j CW CD :=
  Sum.elim (fun _ => .inr (.inl (.inr 1))) fun s => .inl (sel s)

/-- The computed second coin `b₁ ∧ [σ = 0]`. -/
def fsQ4 {Ls : Type} (σf : Bits Ls → Fin 4) (_ : Fin 1) (v : Bits (Fin 1 ⊕ Ls)) : Bool :=
  v (.inl 0) && decide (σf (v ∘ Sum.inr) = 0)

lemma qEn_eq (σ : Fin 4) (e b0 b1 : Bool) (b : Bits (Fin 2)) (h0 : b 0 = b0) (h1 : b 1 = b1) :
    qEn σ e b = (e && b0 && !(b1 && decide (σ = 0))) := by
  unfold qEn
  rw [h0, h1]
  by_cases hσ : σ = 0 <;> simp [hσ]

/-- **The single call of `Q_t` under the common enable**, with the colour selected by one label
wire and the scale read from the label wires `sel`. -/
@[irreducible] noncomputable def qLevelG4 (csem : CP → Op (CW ⊕ CD)) {Mc : ℕ}
    (eA : AltG h j ≃ Fin Mc) {Evc : Type} [Fintype Evc] [DecidableEq Evc] {wc : Evc → ℕ}
    {coeffc : (Fin Mc → CP) → ∀ e, Matrix (Fin (wc e)) (Fin (wc e)) (ZMod 2)}
    (Lw : Type) [Fintype Lw] [DecidableEq Lw] (wa : Lw) (cA : Bool → Fin h → Bool)
    (Ls : Type) [Fintype Ls] [DecidableEq Ls] (sel : Ls → Lw) (σf : Bits Ls → Fin 4)
    (kids : Bits Lw → Bits (FW h j) → Bits (FW h j) → CP) {tC wC sC : ℝ}
    (hcall : CallAt csem eA wc coeffc Lw (fun x => altsG (kids x) (cA (x wa))) tC wC sC) :
    LCons Lw (XBG h j CW CD) Evc wc (fun x => coeffc (altsG (kids x) (cA (x wa)) ∘ eA.symm))
      (fun x => qCtl4 (fun p r => csem (kids x p r)) (cA (x wa)) (σf (x ∘ sel)))
      (tC + (24 * h + 2 * j + 40) + 4 * 2 ^ (1 + Fintype.card Ls))
      (wC + (6 * h + 16) + (1 + 2 ^ (1 + Fintype.card Ls)))
      (sC + (86 * h + 8 * j + 77) + 10 * 2 ^ (1 + Fintype.card Ls)) := by
  have hQ := ((qLevelG csem eA Lw wa cA kids hcall).mapX φq φq_injective).congrM
    (M' := fun x => selOpG fun k : Bits (Fin 1) =>
      condOp (fun r : Bits (XBG h j CW CD) => r (.inl (.inl 0)) && r (.inl (.inr 0)) && !(k 0))
        (liftOp ιQG (QT (fun p r => csem (kids x p r)) (cA (x wa)))))
    (fun x => liftOp_φq_qCtlG _ _)
  have hC := LCons.computedR (mloadI (inpQ4 (h := h) (j := j) (CW := CW) (CD := CD) sel)
      (fsQ4 σf))
    (by intro g hg; exact mload_classical _ _ g hg)
    (fun x r => fun k => fsQ4 σf k (Sum.elim x r ∘ inpQ4 sel))
    (fun z v => mload_persistent _ _ z v)
    (fun y => by rw [mloadI_clean]; simp only [Sum.elim_comp_inl_inr]) hQ
    (fun x k r r' hne => by
      funext o
      have hp : Pres (condOp (fun r : Bits (XBG h j CW CD) =>
          r (.inl (.inl 0)) && r (.inl (.inr 0)) && !(k 0))
          (liftOp ιQG (QT (fun p r => csem (kids x p r)) (cA (x wa)))))
          (fun r : Bits (XBG h j CW CD) => r ∘ Sum.inl) :=
        Pres.condOp (pres_liftOp_ιQG _ fun r => r)
      have e := hp r r' hne
      have hlab : ∀ r : Bits (XBG h j CW CD),
          (Sum.elim x r ∘ inpQ4 (h := h) (j := j) (CW := CW) (CD := CD) sel) ∘ Sum.inr =
            x ∘ sel := fun r => rfl
      have hcoin : ∀ r : Bits (XBG h j CW CD),
          (Sum.elim x r ∘ inpQ4 (h := h) (j := j) (CW := CW) (CD := CD) sel) (Sum.inl 0) =
            r (.inl (.inr 1)) := fun r => rfl
      simp only [fsQ4, hlab, hcoin]
      rw [show r (.inl (.inr 1)) = r' (.inl (.inr 1)) from congrFun e (.inr 1)])
  have hcard : Fintype.card (Fin 1 ⊕ Ls) = 1 + Fintype.card Ls := by
    simp [Fintype.card_sum]
  rw [cost_mloadI] at hC
  refine (hC.congrM fun x => ?_).weaken ?_ ?_ ?_
  · ext r r'
    simp only [Matrix.of_apply, qCtl4, fsQ4, Function.comp_apply, inpQ4, Sum.elim_inl,
      Sum.elim_inr]
    rw [condOp_apply, condOp_apply, qEn_eq (σf (x ∘ sel)) _ (r (.inl (.inr 0)))
      (r (.inl (.inr 1))) _ rfl rfl]
    rfl
  · rw [hcard]
    have h1 : ((2 ^ (1 + Fintype.card Ls) - 1 : ℕ) : ℝ) ≤ 2 ^ (1 + Fintype.card Ls) := by
      have := Nat.sub_le (2 ^ (1 + Fintype.card Ls)) 1
      exact_mod_cast this
    push_cast at h1 ⊢
    linarith
  · simp only [Fintype.card_fin, Fintype.card_fun, Fintype.card_bool, hcard]
    push_cast
    linarith
  · have h1 : ((mloadI (inpQ4 (h := h) (j := j) (CW := CW) (CD := CD) sel) (fsQ4 σf)).length : ℝ) ≤
        ((4 + Fintype.card (Fin 1)) * 2 ^ Fintype.card (Fin 1 ⊕ Ls) : ℕ) := by
      exact_mod_cast length_mloadI_le (K := Fin 1)
        (inpQ4 (h := h) (j := j) (CW := CW) (CD := CD) sel) (fsQ4 σf)
    have h2 : ((4 + Fintype.card (Fin 1)) * 2 ^ Fintype.card (Fin 1 ⊕ Ls) : ℕ) =
        5 * 2 ^ (1 + Fintype.card Ls) := by
      rw [hcard, Fintype.card_fin]
    rw [h2] at h1
    push_cast at h1 ⊢
    linarith

/-! ### The phase, flag and sector-sign templates -/

/-- The sector wire on the branch level. -/
def zWG : XBG h j CW CD := ιQG gW

lemma op_z_zWG : (Gate.z (zWG (h := h) (j := j) (CW := CW) (CD := CD))).op = liftOp ιQG ZQ := by
  rw [show (Gate.z (zWG (h := h) (j := j) (CW := CW) (CD := CD))) = (Gate.z gW).map ιQG from rfl,
    Gate.op_map ιQG_injective]
  congr 1
  ext z z'
  rw [op_z', mono_apply]
  simp only [ZQ, Sec2.sgnM, Matrix.diagonal_apply, phaseOn, id]
  by_cases hz : z = z'
  · subst hz; simp
  · rw [if_neg hz, if_neg hz]

/-- The phase `±i` of one branch: the coins `10`, or `11` at the scale `1`. -/
def iEn (σ : Fin 4) (e : Bool) (b : Bits (Fin 2)) : Bool :=
  e && b 0 && (!b 1 || decide (σ = 1))

/-- The phase `-1` of one branch: the coins `11` at the scale `2`. -/
def mEn (σ : Fin 4) (e : Bool) (b : Bits (Fin 2)) : Bool :=
  e && b 0 && b 1 && decide (σ = 2)

/-- Inputs of the templates: the adjoint label wire, the scale wires and the control register
(enable, coins). -/
def inpB4 {Lw Ls : Type} (wa : Lw) (sel : Ls → Lw) :
    (Fin 1 ⊕ Ls) ⊕ (Fin 1 ⊕ Fin 2) → Lw ⊕ XBG h j CW CD :=
  Sum.elim (Sum.elim (fun _ => .inl wa) fun s => .inl (sel s)) fun q => .inr (.inl q)

/-- The condition of the sector sign before the call: adjoint direction and `zEn`. -/
def fsPre4 {Ls : Type} (mA : Bool → Bool) (σf : Bits Ls → Fin 4) (_ : Fin 1)
    (v : Bits ((Fin 1 ⊕ Ls) ⊕ (Fin 1 ⊕ Fin 2))) : Bool :=
  mA (v (.inl (.inl 0))) && zEn (σf (v ∘ Sum.inl ∘ Sum.inr)) (v (.inr (.inl 0)))
    (v ∘ Sum.inr ∘ Sum.inr)

/-- The template before the call: the sector sign. -/
def tmPre4 : List (Gate (XBG h j CW CD) × Fin 1) := [(Gate.z zWG, 0)]

/-- The conditions of the template after the call, in the direction `m`, at the scale `σ`, with
enable `e` and coins `b`: the sector sign (forward direction), the phases `i` (forward) and `-i`
(adjoint), the phase `-1`, and the flag flip. -/
def cond5 (m : Bool) (σ : Fin 4) (e : Bool) (b : Bits (Fin 2)) : Fin 5 → Bool
  | 0 => !m && zEn σ e b
  | 1 => !m && iEn σ e b
  | 2 => m && iEn σ e b
  | 3 => mEn σ e b
  | 4 => fEn σ e b

/-- The conditions of the template after the call, read from the template inputs. -/
def fsPost4 {Ls : Type} (mA : Bool → Bool) (σf : Bits Ls → Fin 4) (κ : Fin 5)
    (v : Bits ((Fin 1 ⊕ Ls) ⊕ (Fin 1 ⊕ Fin 2))) : Bool :=
  cond5 (mA (v (.inl (.inl 0)))) (σf (v ∘ Sum.inl ∘ Sum.inr)) (v (.inr (.inl 0)))
    (v ∘ Sum.inr ∘ Sum.inr) κ

lemma fsPost4_eq {Lw Ls : Type} (wa : Lw) (sel : Ls → Lw) (mA : Bool → Bool)
    (σf : Bits Ls → Fin 4) (x : Bits Lw) (r : Bits (XBG h j CW CD)) (κ : Fin 5) :
    fsPost4 mA σf κ (Sum.elim x r ∘ inpB4 wa sel) =
      cond5 (mA (x wa)) (σf (x ∘ sel)) (r (.inl (.inl 0))) (r ∘ Sum.inl ∘ Sum.inr) κ := rfl

/-- The template after the call. -/
def tmPost4 : List (Gate (XBG h j CW CD) × Fin 5) :=
  [(Gate.z zWG, 0), (Gate.s cb0G, 1), (Gate.sdg cb0G, 2), (Gate.z cb0G, 3), (Gate.x uWG, 4)]

lemma tmPre4_nodup : ∀ p ∈ (tmPre4 (h := h) (j := j) (CW := CW) (CD := CD)), p.1.wires.Nodup := by
  intro p hp
  simp only [tmPre4, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl
  simp [Gate.wires]

lemma tmPost4_nodup :
    ∀ p ∈ (tmPost4 (h := h) (j := j) (CW := CW) (CD := CD)), p.1.wires.Nodup := by
  intro p hp
  simp only [tmPost4, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl <;> simp [Gate.wires]

/-- The template gates do not change the template inputs. -/
lemma pres_inpB4 {Lw Ls : Type} (wa : Lw) (sel : Ls → Lw) {β : Type*}
    (f : Bits ((Fin 1 ⊕ Ls) ⊕ (Fin 1 ⊕ Fin 2)) → β) (x : Bits Lw) :
    Pres (Gate.x (uWG (h := h) (j := j) (CW := CW) (CD := CD))).op
      (fun r => f (Sum.elim x r ∘ inpB4 wa sel)) := by
  apply Pres.gate
  intro z z' hz
  have e : z ∘ Sum.inl = z' ∘ Sum.inl := by
    funext q; exact hz (.inl q) (by simp [Gate.wires, uWG])
  have e' : (Sum.elim x z ∘ inpB4 (h := h) (j := j) (CW := CW) (CD := CD) wa sel) =
      (Sum.elim x z' ∘ inpB4 wa sel) := by
    funext v
    rcases v with (_ | _) | q
    · rfl
    · rfl
    · exact congrFun e q
  rw [e']

lemma tmPre4_pres {Lw Ls : Type} (wa : Lw) (sel : Ls → Lw) (mA : Bool → Bool)
    (σf : Bits Ls → Fin 4) (x : Bits Lw) :
    ∀ p ∈ (tmPre4 (h := h) (j := j) (CW := CW) (CD := CD)),
      Pres p.1.op (fun r => fun κ => fsPre4 mA σf κ (Sum.elim x r ∘ inpB4 wa sel)) := by
  intro p hp
  simp only [tmPre4, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl
  rw [op_z']; exact Pres.mono_id _ _

lemma tmPost4_pres {Lw Ls : Type} (wa : Lw) (sel : Ls → Lw) (mA : Bool → Bool)
    (σf : Bits Ls → Fin 4) (x : Bits Lw) :
    ∀ p ∈ (tmPost4 (h := h) (j := j) (CW := CW) (CD := CD)),
      Pres p.1.op (fun r => fun κ => fsPost4 mA σf κ (Sum.elim x r ∘ inpB4 wa sel)) := by
  intro p hp
  simp only [tmPost4, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl
  · rw [op_z']; exact Pres.mono_id _ _
  · rw [op_s']; exact Pres.mono_id _ _
  · rw [op_sdg']; exact Pres.mono_id _ _
  · rw [op_z']; exact Pres.mono_id _ _
  · exact pres_inpB4 (β := Fin 5 → Bool) wa sel (fun v => fun κ => fsPost4 mA σf κ v) x

/-- **The phases and the flag flip of the template** are the controlled phases and flag flip of
the branch level. -/
lemma pf_eq4 {Lw Ls : Type} (wa : Lw) (sel : Ls → Lw) (mA : Bool → Bool) (σf : Bits Ls → Fin 4)
    (x : Bits Lw) :
    condOp (fun r => fsPost4 mA σf 4 (Sum.elim x r ∘ inpB4 (h := h) (j := j) (CW := CW)
        (CD := CD) wa sel)) (Gate.x uWG).op *
      (condOp (fun r => fsPost4 mA σf 3 (Sum.elim x r ∘ inpB4 wa sel)) (Gate.z cb0G).op *
        (condOp (fun r => fsPost4 mA σf 2 (Sum.elim x r ∘ inpB4 wa sel)) (Gate.sdg cb0G).op *
          condOp (fun r => fsPost4 mA σf 1 (Sum.elim x r ∘ inpB4 wa sel)) (Gate.s cb0G).op)) =
      pfCtl4 (σf (x ∘ sel)) (mA (x wa)) := by
  have hpf : pfCtl4 (h := h) (j := j) (CW := CW) (CD := CD) (σf (x ∘ sel)) (mA (x wa)) =
      selOpG (fun kb : Bits (Fin 1 ⊕ Fin 2) =>
        if fEn (σf (x ∘ sel)) (kb ekG) (kb ∘ Sum.inr) then flagFlip else 1) *
      selOpG (fun kb : Bits (Fin 1 ⊕ Fin 2) =>
        brPh (σf (x ∘ sel)) (mA (x wa)) (kb ekG) (kb ∘ Sum.inr) •
          (1 : Op (Unit ⊕ XQ h j CW CD))) := by
    unfold pfCtl4
    rw [selOpG_mul]
    refine congrArg selOpG (funext fun kb => ?_)
    rw [Matrix.mul_smul, Matrix.mul_one]
  simp only [fsPost4_eq]
  rw [hpf, op_x_uWG, op_z', op_sdg', op_s', condOp_mono_id, condOp_mono_id, condOp_mono_id,
    mono_mul_mono, mono_mul_mono]
  congr 1
  · rw [selOpG_if]
    exact condOp_congr (fun r => rfl) _
  · rw [← mono_id_inl_eq_selOpG]
    apply mono_congr
    · intro r
      generalize σf (x ∘ sel) = σ
      generalize mA (x wa) = m
      simp only [Function.comp_apply, id, cond5, iEn, mEn, brPh, ph4, phaseOn, cb0G, ekG]
      rcases Bool.eq_false_or_eq_true (r (Sum.inl (Sum.inl 0))) with hk | hk <;>
      rcases Bool.eq_false_or_eq_true (r (Sum.inl (Sum.inr 0))) with h0 | h0 <;>
      rcases Bool.eq_false_or_eq_true (r (Sum.inl (Sum.inr 1))) with h1 | h1 <;>
      cases m <;>
      fin_cases σ <;>
      simp [hk, h0, h1]
    · intro r _; rfl

/-- **The enabled branch operations of the scale-`σ` average**, with the colour selected by one
label wire, the direction `mA` of the adjoint label wire and the scale read from the label wires
`sel`: the template before the call (sector sign, adjoint direction), the single call of `Q_t`
under the common enable, and the template after it (sector sign in the forward direction,
phases, flag flip). -/
@[irreducible] noncomputable def brLevelG4 (csem : CP → Op (CW ⊕ CD))
    (hcs : ∀ q, csem q ∈ Matrix.unitaryGroup (Bits (CW ⊕ CD)) ℂ) {Mc : ℕ}
    (eA : AltG h j ≃ Fin Mc) {Evc : Type} [Fintype Evc] [DecidableEq Evc] {wc : Evc → ℕ}
    {coeffc : (Fin Mc → CP) → ∀ e, Matrix (Fin (wc e)) (Fin (wc e)) (ZMod 2)}
    (Lw : Type) [Fintype Lw] [DecidableEq Lw] (wa : Lw) (cA : Bool → Fin h → Bool)
    (mA : Bool → Bool) (Ls : Type) [Fintype Ls] [DecidableEq Ls] (sel : Ls → Lw)
    (σf : Bits Ls → Fin 4) (kids : Bits Lw → Bits (FW h j) → Bits (FW h j) → CP) {tC wC sC : ℝ}
    (hcall : CallAt csem eA wc coeffc Lw (fun x => altsG (kids x) (cA (x wa))) tC wC sC) :
    LCons Lw (XBG h j CW CD) Evc wc (fun x => coeffc (altsG (kids x) (cA (x wa)) ∘ eA.symm))
      (fun x => brTG4 (fun p r => csem (kids x p r)) (cA (x wa)) (σf (x ∘ sel)) (mA (x wa)))
      (tC + (24 * h + 2 * j + 40) + 4 * 2 ^ (1 + Fintype.card Ls) +
        2 * (9 + 4 * 2 ^ (4 + Fintype.card Ls)))
      (wC + (6 * h + 16) + (1 + 2 ^ (1 + Fintype.card Ls)) +
        2 * (6 + 2 ^ (4 + Fintype.card Ls)))
      (sC + (86 * h + 8 * j + 77) + 10 * 2 ^ (1 + Fintype.card Ls) +
        2 * (55 + 18 * 2 ^ (4 + Fintype.card Ls))) := by
  have hQ := qLevelG4 csem eA Lw wa cA Ls sel σf kids hcall
  have hPre := LFree.condT (Lw := Lw) (X := XBG h j CW CD) (K := Fin 1)
    (inpB4 wa sel) (fsPre4 mA σf) tmPre4 tmPre4_nodup (fun x => tmPre4_pres wa sel mA σf x)
  have hPost := LFree.condT (Lw := Lw) (X := XBG h j CW CD) (K := Fin 5)
    (inpB4 wa sel) (fsPost4 mA σf) tmPost4 tmPost4_nodup (fun x => tmPost4_pres wa sel mA σf x)
  have h1 := LCons.pre hPre (LCons.post hQ hPost)
  have hcard : Fintype.card ((Fin 1 ⊕ Ls) ⊕ (Fin 1 ⊕ Fin 2)) = 4 + Fintype.card Ls := by
    simp [Fintype.card_sum]; ring
  refine (h1.congrM fun x => ?_).weaken ?_ ?_ ?_
  · rw [gsub_maskT _ tmPost4 (tmPost4_pres wa sel mA σf x),
      gsub_maskT _ tmPre4 (tmPre4_pres wa sel mA σf x)]
    simp only [tmPost4, tmPre4, List.map_cons, List.map_nil, List.reverse_cons,
      List.reverse_nil, List.nil_append, List.cons_append, List.prod_cons, List.prod_nil,
      Matrix.mul_one]
    rw [brTG4_factor (fun p r => hcs (kids x p r))]
    have hpf := pf_eq4 (h := h) (j := j) (CW := CW) (CD := CD) wa sel mA σf x
    have hz : ∀ (c : Bool), condOp (fun r : Bits (XBG h j CW CD) =>
        c && zEn (σf (x ∘ sel)) (r (Sum.inl (Sum.inl 0))) (r ∘ Sum.inl ∘ Sum.inr))
        (Gate.z (zWG (h := h) (j := j) (CW := CW) (CD := CD))).op =
        if c then zCtl4 (σf (x ∘ sel)) else 1 := by
      intro c
      cases c
      · simp only [Bool.false_and]
        exact condOp_false _
      · simp only [Bool.true_and, if_true]
        rw [op_z_zWG]
        rfl
    have h0 : condOp (fun r => fsPost4 mA σf 0 (Sum.elim x r ∘ inpB4 (h := h) (j := j) (CW := CW)
        (CD := CD) wa sel)) (Gate.z zWG).op = if !mA (x wa) then zCtl4 (σf (x ∘ sel)) else 1 :=
      hz (!mA (x wa))
    have h0' : condOp (fun r => fsPre4 mA σf 0 (Sum.elim x r ∘ inpB4 (h := h) (j := j) (CW := CW)
        (CD := CD) wa sel)) (Gate.z zWG).op = if mA (x wa) then zCtl4 (σf (x ∘ sel)) else 1 :=
      hz (mA (x wa))
    rw [h0, h0', ← hpf]
    cases mA (x wa)
    · simp only [Bool.not_false, if_true, Bool.false_eq_true, if_false, Matrix.mul_one,
        Matrix.mul_assoc]
    · simp only [Bool.not_true, Bool.false_eq_true, if_false, if_true, Matrix.mul_one,
        Matrix.mul_assoc]
  · rw [hcard]
    simp only [tmPost4, tmPre4, List.length_cons, List.length_nil]
    push_cast
    nlinarith [pow_pos (show (0 : ℝ) < 2 by norm_num) (4 + Fintype.card Ls)]
  · rw [hcard]
    simp only [Fintype.card_fin]
    push_cast
    nlinarith [pow_pos (show (0 : ℝ) < 2 by norm_num) (4 + Fintype.card Ls)]
  · rw [hcard]
    simp only [tmPost4, tmPre4, List.length_cons, List.length_nil, Fintype.card_fin]
    push_cast
    nlinarith [pow_pos (show (0 : ℝ) < 2 by norm_num) (4 + Fintype.card Ls)]

/-! ### One execution of the four-scale average -/

/-- The non-Clifford cost of one execution of the four-scale average besides the call. -/
noncomputable def tcLam4 (h j : ℕ) (Ls : Type) [Fintype Ls] : ℝ :=
  (24 * h + 2 * j + 40) + 4 * 2 ^ (1 + Fintype.card Ls) + 2 * (9 + 4 * 2 ^ (4 + Fintype.card Ls))

/-- The width of one execution of the four-scale average besides the call. -/
noncomputable def wcLam4 (h : ℕ) (Ls : Type) [Fintype Ls] : ℝ :=
  (6 * h + 16) + (1 + 2 ^ (1 + Fintype.card Ls)) + 2 * (6 + 2 ^ (4 + Fintype.card Ls))

/-- The description size of one execution of the four-scale average besides the call. -/
noncomputable def scLam4 (h j : ℕ) (Ls : Type) [Fintype Ls] : ℝ :=
  (86 * h + 8 * j + 77) + 10 * 2 ^ (1 + Fintype.card Ls) +
    2 * (55 + 18 * 2 ^ (4 + Fintype.card Ls)) + 4

/-- **One execution of the four-scale average in mode `(m, k)`, enabled by the first wire**, for
the scale read from the label wires `sel`: the coin Hadamards around the enabled branch
operations. -/
@[irreducible] noncomputable def lamLevelG4 (csem : CP → Op (CW ⊕ CD))
    (hcs : ∀ q, csem q ∈ Matrix.unitaryGroup (Bits (CW ⊕ CD)) ℂ) {Mc : ℕ}
    (eA : AltG h j ≃ Fin Mc) {Evc : Type} [Fintype Evc] [DecidableEq Evc] {wc : Evc → ℕ}
    {coeffc : (Fin Mc → CP) → ∀ e, Matrix (Fin (wc e)) (Fin (wc e)) (ZMod 2)}
    (Lw : Type) [Fintype Lw] [DecidableEq Lw] (wa : Lw) (cA : Bool → Fin h → Bool)
    (mA : Bool → Bool) (Ls : Type) [Fintype Ls] [DecidableEq Ls] (sel : Ls → Lw)
    (σf : Bits Ls → Fin 4) (kids : Bits Lw → Bits (FW h j) → Bits (FW h j) → CP) {tC wC sC : ℝ}
    (hcall : CallAt csem eA wc coeffc Lw (fun x => altsG (kids x) (cA (x wa))) tC wC sC) :
    LCons Lw (XLG h j CW CD) Evc wc (fun x => coeffc (altsG (kids x) (cA (x wa)) ∘ eA.symm))
      (fun x => selOpG fun k : Bits (Fin 1) =>
        execOp (avgOp4 (QT (fun p r => csem (kids x p r)) (cA (x wa))) ZQ (σf (x ∘ sel)))
          (mA (x wa)) (k 0))
      (tC + tcLam4 h j Ls) (wC + wcLam4 h Ls) (sC + scLam4 h j Ls) := by
  have hB := (brLevelG4 csem hcs eA Lw wa cA mA Ls sel σf kids hcall).mapX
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
  refine (h1.congrM fun x => ?_).weaken ?_ ?_ ?_
  · unfold brTG4
    rw [liftOp_sumAssoc_selOpG, ← selOpG_const, selOpG_mul, selOpG_mul]
    refine congrArg selOpG (funext fun k => ?_)
    rw [execOp_avgOp4, selectOp_eq_selOpG]
    rfl
  · unfold tcLam4; push_cast; linarith
  · unfold wcLam4; linarith
  · unfold scLam4; linarith

end Node

end Graded
