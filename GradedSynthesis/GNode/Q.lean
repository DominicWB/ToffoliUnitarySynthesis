import GradedSynthesis.GNode.Prep
import GradedSynthesis.GNode.ColTest

/-!
# The branch-controlled direction-selected child `Q_t`

On the branch-level wires `XBG = (enable ⊕ coins) ⊕ (flag ⊕ XQ)` the step

`qCtlG U t = condOp [enable ∧ coins = 10] (Q_t)`,  `Q_t = prepTᴴ · selT U t · prepT`,

is implemented (`qLevelG`) as in Appendix D (in a preparation followed by a controlled action and
its inverse preparation, enable just the action):

1. the neighbour preparation `prepT t` (`LFree.prepTG`: CNOTs, the colour-selected `X` layer,
   Hadamards, the Fredkin swap of the registers on grade one);
2. a computed control bit `k = [enable ∧ coins = 10 ∧ colour(p, r) = t]` (`kQG`, computed by
   the Boolean program `colP` of `GNode/ColTest.lean` with `O(h)` gates);
3. the selection core (`sCoreG`: one child call, direction `¬grade`, enable `k`) and then the
   grade flip `X_g` controlled by `k` (`flipTm`); the grade is preserved during the call and is
   flipped only afterwards, as in Section 4.1;
4. the inverse preparation.

`condOp_kQG` identifies steps 2–3 with `condOp [enable ∧ coins = 10] (selT U t)`: the colour test
turns the unconditional flip into `flipOp t` and the core into `selOpG (Wsel U t)`.
-/

open Matrix

set_option linter.unusedSectionVars false
set_option synthInstance.maxSize 2048

namespace Graded

namespace Node

open Logical Prog

variable {h j : ℕ} {CW CD CP : Type} [Fintype CW] [DecidableEq CW] [Fintype CD] [DecidableEq CD]

/-! ### Wires of the branch level -/

/-- Wires of the branch level: (enable ⊕ coins) ⊕ (flag ⊕ selected-child space). -/
abbrev XBG (h j : ℕ) (CW CD : Type) := (Fin 1 ⊕ Fin 2) ⊕ (Unit ⊕ XQ h j CW CD)

/-- The selected-child space inside the branch level. -/
def ιQG : XQ h j CW CD → XBG h j CW CD := Sum.inr ∘ Sum.inr

lemma ιQG_injective : Function.Injective (ιQG : XQ h j CW CD → XBG h j CW CD) :=
  Sum.inr_injective.comp Sum.inr_injective

/-- The branch condition `enable ∧ coins = 10`. -/
def BqG (kb : Bits (Fin 1 ⊕ Fin 2)) : Bool :=
  kb (Sum.inl 0) && kb (Sum.inr 0) && !kb (Sum.inr 1)

/-- The branch condition read on the branch level. -/
def ctlPG (r : Bits (XBG h j CW CD)) : Bool := BqG (r ∘ Sum.inl)

lemma agree_inl_of_ιQG {z z' : Bits (XBG h j CW CD)} (hz : AgreeOff ιQG z z') :
    z ∘ Sum.inl = z' ∘ Sum.inl := by
  funext q; exact hz (.inl q) (by rintro ⟨a, ha⟩; cases ha)

lemma pres_liftOp_ιQG {β : Type*} (M : Op (XQ h j CW CD)) (f : Bits (Fin 1 ⊕ Fin 2) → β) :
    Pres (liftOp ιQG M) (fun r : Bits (XBG h j CW CD) => f (r ∘ Sum.inl)) :=
  Pres.liftOp ιQG_injective M _ fun z z' hz => by rw [agree_inl_of_ιQG hz]

/-- **The branch-controlled `Q_t`.** -/
noncomputable def qCtlG (U : Bits (FW h j) → Bits (FW h j) → Op (CW ⊕ CD)) (t : Fin h → Bool) :
    Op (XBG h j CW CD) :=
  condOp ctlPG (liftOp ιQG (QT U t))

lemma qCtlG_eq (U : Bits (FW h j) → Bits (FW h j) → Op (CW ⊕ CD)) (t : Fin h → Bool) :
    qCtlG U t =
      liftOp ιQG ((prepT (j := j) (CW := CW) (CD := CD) t)ᴴ) *
        condOp ctlPG (liftOp ιQG (selT U t)) * liftOp ιQG (prepT t) := by
  unfold qCtlG QT
  have hU := liftOp_unitary_iso (ιQG_injective (h := h) (j := j) (CW := CW) (CD := CD))
    (prepT_mem_unitaryGroup (j := j) (CW := CW) (CD := CD) t)
  rw [liftOp_mul ιQG_injective, liftOp_mul ιQG_injective, liftOp_conjTranspose ιQG_injective,
    ← condOp_conj ctlPG (pres_liftOp_ιQG _ BqG) hU
      (by rw [← liftOp_conjTranspose ιQG_injective]; exact pres_liftOp_ιQG _ BqG)]

/-! ### The selection core inside the branch level -/

/-- The selection core inside `control ⊕ branch level`. -/
def ιSG : XSG h j CW CD → Fin 1 ⊕ XBG h j CW CD :=
  Sum.map id ιQG ∘ Sum.map id eQ ∘ Equiv.sumAssoc (Fin 1) (LQ h j) (CW ⊕ CD)

lemma ιSG_injective : Function.Injective (ιSG : XSG h j CW CD → Fin 1 ⊕ XBG h j CW CD) :=
  (Sum.map_injective.2 ⟨Function.injective_id, ιQG_injective⟩).comp
    ((Sum.map_injective.2 ⟨Function.injective_id, eQ.injective⟩).comp (Equiv.injective _))

/-- The enabled slice of the core, on labels ⊕ child wires. -/
noncomputable def coreE (csem : CP → Op (CW ⊕ CD)) (tab : AltG h j → CP) (ℓ : Bits (LQ h j)) :
    Op (CW ⊕ CD) :=
  execOp (csem (tab (altG (lp ℓ) (lr ℓ)))) (!lg ℓ) true

lemma liftOp_ιSG_sCoreG (csem : CP → Op (CW ⊕ CD)) (tab : AltG h j → CP) :
    liftOp ιSG (sCoreG csem tab) =
      selOpG fun k : Bits (Fin 1) =>
        if k 0 then liftOp ιQG (liftOp eQ (selOpG (coreE csem tab))) else 1 := by
  unfold ιSG sCoreG
  rw [liftOp_comp (Sum.map_injective.2 ⟨Function.injective_id, ιQG_injective⟩)
      ((Sum.map_injective.2 ⟨Function.injective_id, eQ.injective⟩).comp (Equiv.injective _)),
    liftOp_comp (Sum.map_injective.2 ⟨Function.injective_id, eQ.injective⟩) (Equiv.injective _),
    liftOp_sumAssoc_selOpG, liftOp_sumMap_selOpG eQ.injective,
    liftOp_sumMap_selOpG ιQG_injective]
  refine congrArg selOpG (funext fun k => ?_)
  by_cases hk : k 0
  · rw [if_pos hk]
    congr 2
    refine congrArg selOpG (funext fun ℓ => ?_)
    show execOp _ _ (Sum.elim k ℓ (Sum.inl 0)) = _
    rw [Sum.elim_inl, hk]
    rfl
  · rw [if_neg hk]
    have : (fun ℓ : Bits (LQ h j) => execOp (csem (tab (altG (lp ((Sum.elim k ℓ) ∘ Sum.inr))
        (lr ((Sum.elim k ℓ) ∘ Sum.inr))))) (!lg ((Sum.elim k ℓ) ∘ Sum.inr))
        ((Sum.elim k ℓ) (Sum.inl 0))) = fun _ => (1 : Op (CW ⊕ CD)) := by
      funext ℓ
      rw [Sum.elim_inl, show k 0 = false by simpa using hk]
      simp [execOp]
    rw [this, selOpG_one, liftOp_one eQ.injective, liftOp_one ιQG_injective]

/-! ### The grade flip -/

/-- The grade flip, keyed by the control. -/
def flipTm : List (Gate (XBG h j CW CD) × Fin 1) := [(Gate.x (ιQG gW), 0)]

lemma flipTm_nodup : ∀ p ∈ (flipTm (h := h) (j := j) (CW := CW) (CD := CD)), p.1.wires.Nodup := by
  intro p hp
  simp only [flipTm, List.mem_cons, List.not_mem_nil, or_false] at hp
  subst hp; simp [Gate.wires]

lemma maskT_flipTm (kv : Bits (Fin 1)) :
    maskT (flipTm (h := h) (j := j) (CW := CW) (CD := CD)) kv =
      if kv 0 then (Gate.x (ιQG gW : XBG h j CW CD)).op else 1 := by
  unfold flipTm
  rw [show [(Gate.x (ιQG gW : XBG h j CW CD), (0 : Fin 1))] =
    [Gate.x (ιQG gW : XBG h j CW CD)].map fun g => (g, (0 : Fin 1)) from rfl, maskT_constKey]
  simp [Circ.listOp]

/-- The unconditional grade flip on labels ⊕ child wires. -/
noncomputable def flipAll : Op (LQ h j ⊕ (CW ⊕ CD)) := (Gate.x (Sum.inl (Sum.inl ()))).op

lemma gateX_ιQG_gW :
    (Gate.x (ιQG gW : XBG h j CW CD)).op = liftOp ιQG (liftOp eQ (flipAll (h := h) (j := j)
      (CW := CW) (CD := CD))) := by
  unfold flipAll
  rw [← Gate.op_map eQ.injective, ← Gate.op_map ιQG_injective]
  rfl

/-! ### The colour test -/

/-- The colour test on labels ⊕ child wires. -/
def colourL (t : Fin h → Bool) (z : Bits (LQ h j ⊕ (CW ⊕ CD))) : Bool :=
  decide (colOf (lp (z ∘ Sum.inl)) (lr (z ∘ Sum.inl)) = t)

lemma colourL_xFun (t : Fin h → Bool) (z : Bits (LQ h j ⊕ (CW ⊕ CD))) :
    colourL t (xFun (Sum.inl (Sum.inl ())) z) = colourL t z := by
  unfold colourL
  congr 3

lemma condOp_colourL_flipAll (t : Fin h → Bool) :
    condOp (colourL (CW := CW) (CD := CD) t) (flipAll (h := h) (j := j)) = flipOp t := by
  unfold flipAll
  rw [op_x', condOp_mono_perm _ _ (colourL_xFun t)]
  unfold flipOp
  congr 1
  funext z
  unfold flipF flipL colourL
  by_cases hc : colOf (lp (z ∘ Sum.inl)) (lr (z ∘ Sum.inl)) = t
  · rw [if_pos (decide_eq_true hc), if_pos hc]
    funext v
    rcases v with (u | (i | i)) | c
    · show xFun (Sum.inl (Sum.inl ())) z (Sum.inl (Sum.inl u)) = !(z (Sum.inl (Sum.inl ())))
      rw [show (Sum.inl (Sum.inl u) : LQ h j ⊕ (CW ⊕ CD)) = Sum.inl (Sum.inl ()) from rfl,
        xFun_self]
    · show xFun (Sum.inl (Sum.inl ())) z _ = z _
      simp [xFun]
    · show xFun (Sum.inl (Sum.inl ())) z _ = z _
      simp [xFun]
    · show xFun (Sum.inl (Sum.inl ())) z _ = z _
      simp [xFun]
  · rw [if_neg (by simpa using hc), if_neg hc]
    funext v; rcases v with v | v <;> rfl

lemma condOp_colourL_sel (t : Fin h → Bool) (E : Bits (LQ h j) → Op (CW ⊕ CD)) :
    condOp (colourL t) (selOpG E) =
      selOpG fun ℓ => if colOf (lp ℓ) (lr ℓ) = t then E ℓ else 1 := by
  ext z z'
  rw [condOp_apply]
  unfold colourL
  by_cases hc : colOf (lp (z ∘ Sum.inl)) (lr (z ∘ Sum.inl)) = t
  · rw [if_pos (decide_eq_true hc)]
    simp only [selOpG, Matrix.of_apply, hc, if_true]
  · rw [if_neg (by simpa using hc), ← selOpG_one]
    simp only [selOpG, Matrix.of_apply, hc, if_false]

lemma pres_flipAll_colourL (t : Fin h → Bool) :
    Pres (flipAll (h := h) (j := j) (CW := CW) (CD := CD)) (colourL t) := by
  unfold flipAll
  rw [op_x']
  exact Pres_mono_perm _ _ (colourL_xFun t)

/-- **The colour test makes the flip and the core the direction selection.** -/
lemma condOp_colourL_selL (kids : Bits (FW h j) → Bits (FW h j) → CP) (csem : CP → Op (CW ⊕ CD))
    (t : Fin h → Bool) :
    condOp (colourL t) (flipAll (h := h) (j := j) * selOpG (coreE csem (altsG kids t))) =
      selL (fun p r => csem (kids p r)) t := by
  rw [condOp_mul _ (pres_flipAll_colourL t), condOp_colourL_flipAll, condOp_colourL_sel]
  unfold selL
  congr 1
  refine congrArg selOpG (funext fun ℓ => ?_)
  by_cases hc : colOf (lp ℓ) (lr ℓ) = t
  · rw [if_pos hc]
    exact execOp_core_eq_Wsel kids csem t ℓ hc
  · rw [if_neg hc]
    unfold Wsel
    rw [if_neg hc]

/-! ### The computed control bit -/

/-- The colour test on the selected-child space. -/
def colourQ (t : Fin h → Bool) (z : Bits (XQ h j CW CD)) : Bool :=
  decide (colOf (z ∘ pW) (z ∘ rW) = t)

lemma colourQ_eQ (t : Fin h → Bool) (z : Bits (XQ h j CW CD)) :
    colourQ t z = colourL t (z ∘ eQ) := rfl

/-- The computed control bit of the core: `[enable ∧ coins = 10 ∧ colour = t]`. -/
def kQG (cA : Bool → Fin h → Bool) (a : Bool) (r : Bits (XBG h j CW CD)) : Bool :=
  ctlPG r && colourQ (cA a) (r ∘ ιQG)

lemma liftOp_eQ_condOp (t : Fin h → Bool) (A : Op (LQ h j ⊕ (CW ⊕ CD))) :
    liftOp eQ (condOp (colourL t) A) = condOp (colourQ t) (liftOp eQ A) := by
  rw [liftOp_condOp eQ.injective]
  rfl

/-- **The masked core from the computed control.** -/
lemma condOp_kQG (kids : Bits (FW h j) → Bits (FW h j) → CP) (csem : CP → Op (CW ⊕ CD))
    (cA : Bool → Fin h → Bool) (a : Bool) :
    condOp (kQG (j := j) (CW := CW) (CD := CD) cA a)
        (liftOp ιQG (liftOp eQ (flipAll * selOpG (coreE csem (altsG kids (cA a)))))) =
      condOp ctlPG (liftOp ιQG (selT (fun p r => csem (kids p r)) (cA a))) := by
  have e1 : kQG (j := j) (CW := CW) (CD := CD) cA a =
      fun r => ctlPG r && colourQ (cA a) (r ∘ ιQG) := rfl
  rw [e1, ← condOp_condOp, ← liftOp_condOp ιQG_injective (colourQ (cA a)),
    ← liftOp_eQ_condOp, condOp_colourL_selL]
  rfl

/-- The core and the flip preserve the computed control. -/
lemma pres_kQG (cA : Bool → Fin h → Bool) (a : Bool) (E : Bits (LQ h j) → Op (CW ⊕ CD)) :
    Pres (liftOp ιQG (liftOp eQ (flipAll * selOpG E))) (kQG (j := j) (CW := CW) (CD := CD) cA a) := by
  have hE : Pres (flipAll * selOpG E : Op (LQ h j ⊕ (CW ⊕ CD)))
      (fun z => (lp (z ∘ Sum.inl), lr (z ∘ Sum.inl))) := by
    refine Pres.mul ?_ ?_
    · unfold flipAll
      rw [op_x']
      refine Pres_mono_perm _ _ fun z => ?_
      simp only [Prod.mk.injEq]
      constructor <;> (funext i; simp [lp, lr, xFun])
    · intro z z' hne
      simp only [selOpG, Matrix.of_apply] at hne
      split_ifs at hne with hl
      · show (lp (z ∘ Sum.inl), lr (z ∘ Sum.inl)) = (lp (z' ∘ Sum.inl), lr (z' ∘ Sum.inl))
        rw [hl]
      · exact absurd rfl hne
  intro r r' hne
  rw [liftOp_apply ιQG_injective] at hne
  split_ifs at hne with hag
  · rw [liftOp_apply eQ.injective] at hne
    split_ifs at hne with hag'
    · have h1 := hE _ _ hne
      simp only [Prod.mk.injEq] at h1
      have e2 : (r ∘ ιQG) ∘ pW = (r' ∘ ιQG) ∘ pW := h1.1
      have e3 : (r ∘ ιQG) ∘ rW = (r' ∘ ιQG) ∘ rW := h1.2
      unfold kQG ctlPG colourQ
      rw [agree_inl_of_ιQG hag, e2, e3]
    · exact absurd rfl hne
  · exact absurd rfl hne

/-- Inputs of the colour test: the label wire, enable and coins, the two group registers. -/
def inpSG {Lw : Type} (wa : Lw) :
    Fin 1 ⊕ ((Fin 1 ⊕ Fin 2) ⊕ (Fin h ⊕ Fin h)) → Lw ⊕ XBG h j CW CD :=
  Sum.elim (fun _ => Sum.inl wa)
    (Sum.elim (fun q => Sum.inr (Sum.inl q))
      (Sum.elim (fun g => Sum.inr (ιQG (pG g))) (fun g => Sum.inr (ιQG (rG g)))))

/-- The colour test as a function of its inputs. -/
def fsSG (cA : Bool → Fin h → Bool) (_ : Fin 1)
    (v : Bits (Fin 1 ⊕ ((Fin 1 ⊕ Fin 2) ⊕ (Fin h ⊕ Fin h)))) : Bool :=
  BqG (v ∘ Sum.inr ∘ Sum.inl) &&
    decide (gx (v ∘ Sum.inr ∘ Sum.inr ∘ Sum.inl) (v ∘ Sum.inr ∘ Sum.inr ∘ Sum.inr) =
      cA (v (Sum.inl 0)))

lemma card_ISG : Fintype.card (Fin 1 ⊕ ((Fin 1 ⊕ Fin 2) ⊕ (Fin h ⊕ Fin h))) = 2 * h + 4 := by
  simp [Fintype.card_sum, Fintype.card_fin]
  ring

lemma fsSG_eq {Lw : Type} (wa : Lw) (cA : Bool → Fin h → Bool) (x : Bits Lw)
    (r : Bits (XBG h j CW CD)) :
    fsSG cA 0 (Sum.elim x r ∘ inpSG wa) = kQG cA (x wa) r := rfl

lemma inpSG_injective {Lw : Type} (wa : Lw) :
    Function.Injective (inpSG (h := h) (j := j) (CW := CW) (CD := CD) wa) := by
  intro u v huv
  rcases u with u | (q | g | g) <;> rcases v with v | (q' | g' | g') <;>
    simp [inpSG, ιQG, pG, rG, pW, rW] at huv ⊢
  · exact Subsingleton.elim u v
  all_goals first | exact huv | (subst huv; rfl) | skip

/-- The colour test as a program on its inputs. -/
lemma colP_fsSG (cA : Bool → Fin h → Bool) (v : Bits (Fin 1 ⊕ ((Fin 1 ⊕ Fin 2) ⊕ (Fin h ⊕ Fin h))))
    (o : Fin 1) : (colP h cA).eval (v ∘ (eIC h).symm) o = fsSG cA o v := by
  rw [colP_eval_inp]
  rfl

/-! ### The branch-controlled `Q_t` as a consumer -/

/-- **The branch-controlled `Q_t`** with the colour selected by one label wire. -/
@[irreducible] noncomputable def qLevelG (csem : CP → Op (CW ⊕ CD)) {Mc : ℕ} (eA : AltG h j ≃ Fin Mc)
    {Evc : Type} [Fintype Evc] [DecidableEq Evc] {wc : Evc → ℕ}
    {coeffc : (Fin Mc → CP) → ∀ e, Matrix (Fin (wc e)) (Fin (wc e)) (ZMod 2)}
    (Lw : Type) [Fintype Lw] [DecidableEq Lw] (wa : Lw) (cA : Bool → Fin h → Bool)
    (kids : Bits Lw → Bits (FW h j) → Bits (FW h j) → CP) {tC wC sC : ℝ}
    (hcall : CallAt csem eA wc coeffc Lw (fun x => altsG (kids x) (cA (x wa))) tC wC sC) :
    LCons Lw (XBG h j CW CD) Evc wc (fun x => coeffc (altsG (kids x) (cA (x wa)) ∘ eA.symm))
      (fun x => qCtlG (fun p r => csem (kids x p r)) (cA (x wa)))
      (tC + (24 * h + 2 * j + 40))
      (wC + (6 * h + 16))
      (sC + (86 * h + 8 * j + 77)) := by
  have hA := (LFree.prepTG (j := j) (CW := CW) (CD := CD) (Lw := Lw) wa cA).mapX ιQG ιQG_injective
  have hD := (LFree.prepTGAdj (j := j) (CW := CW) (CD := CD) (Lw := Lw) wa cA).mapX ιQG
    ιQG_injective
  have hS := (hcall.mapX ιSG ιSG_injective).congrM (fun x => liftOp_ιSG_sCoreG csem _)
  have hF := LFree.maskT (Lw := Lw) (X := XBG h j CW CD) (K := Fin 1) flipTm flipTm_nodup
  have hSF := LCons.post hS hF
  rw [show (fun x => (selOpG fun kv => maskT (flipTm (h := h) (j := j) (CW := CW) (CD := CD)) kv) *
      selOpG fun k : Bits (Fin 1) => if k 0 then liftOp ιQG (liftOp eQ
        (selOpG (coreE csem (altsG (kids x) (cA (x wa)))))) else 1) =
      fun x => selOpG fun k : Bits (Fin 1) =>
        if k 0 then liftOp ιQG (liftOp eQ (flipAll * selOpG (coreE csem (altsG (kids x)
          (cA (x wa)))))) else 1 from funext fun x => by
    rw [selOpG_mul]
    refine congrArg selOpG (funext fun k => ?_)
    rw [maskT_flipTm]
    by_cases hk : k 0
    · rw [if_pos hk, if_pos hk, if_pos hk, gateX_ιQG_gW, ← liftOp_mul ιQG_injective,
        ← liftOp_mul eQ.injective]
    · rw [if_neg hk, if_neg hk, if_neg hk, Matrix.mul_one]] at hSF
  have hinj := (inpSG_injective (j := j) (CW := CW) (CD := CD) wa).comp (eIC h).symm.injective
  have hB := LCons.computedR
    (bloadI (inpSG (j := j) (CW := CW) (CD := CD) wa ∘ (eIC h).symm) (colP h cA))
    (bloadI_classical _ _)
    (fun x r => fun i => fsSG cA i (Sum.elim x r ∘ inpSG (j := j) (CW := CW) (CD := CD) wa))
    (fun z v => bloadI_persistent hinj _ z v)
    (fun y => by
      rw [bloadI_clean hinj]
      simp only [Sum.elim_comp_inl_inr]
      congr 2
      funext i
      exact colP_fsSG cA (y ∘ inpSG wa) i) hSF
    (by
      intro x k r r' hne
      funext i
      show kQG cA (x wa) r = kQG cA (x wa) r'
      by_cases hk : k 0
      · rw [if_pos hk] at hne
        exact pres_kQG cA (x wa) _ r r' hne
      · rw [if_neg hk] at hne
        have : r = r' := by
          by_contra hrr
          exact hne (Matrix.one_apply_ne hrr)
        rw [this])
  have hB' := hB.congrM (M' := fun x => condOp ctlPG (liftOp ιQG
      (selT (fun p r => csem (kids x p r)) (cA (x wa))))) (fun x => by
    show gsub (fun r => fun _ : Fin 1 => kQG cA (x wa) r) (fun k : Bits (Fin 1) =>
      if k 0 then liftOp ιQG (liftOp eQ (flipAll * selOpG (coreE csem (altsG (kids x)
        (cA (x wa)))))) else 1) = _
    rw [gsub_ite]
    exact condOp_kQG (kids x) csem cA (x wa))
  have h1 := LCons.pre hA (LCons.post hB' hD)
  refine (h1.congrM fun x => ?_).weaken ?_ ?_ ?_
  · rw [qCtlG_eq, Matrix.mul_assoc]
  · rw [cost_bloadI]
    have h2 : ((colP h cA).andCount : ℝ) ≤ 3 * h + 2 := by exact_mod_cast colP_andCount h cA
    simp only [flipTm, List.length_cons, List.length_nil]
    push_cast at h2 ⊢
    linarith
  · simp only [Fintype.card_fin, length_colGates]
    push_cast
    linarith
  · have hc : (colP h cA).compile.length ≤ 8 * (3 * h + 2) + 1 :=
      calc (colP h cA).compile.length ≤ 8 * (colGates h cA).length + Fintype.card (Fin 1) :=
            BProg.length_compile_le _
        _ = 8 * (3 * h + 2) + 1 := by rw [length_colGates, Fintype.card_fin]
    have hb : ((bloadI (inpSG (j := j) (CW := CW) (CD := CD) wa ∘ (eIC h).symm)
        (colP h cA)).length : ℝ) ≤ 8 * (3 * h + 2) + 1 := by
      unfold bloadI
      rw [List.length_map]
      exact_mod_cast hc
    simp only [flipTm, List.length_cons, List.length_nil]
    push_cast
    linarith

end Node

end Graded
