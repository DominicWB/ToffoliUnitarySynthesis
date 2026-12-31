import GradedSynthesis.GNode.Level
import GradedSynthesis.Phys.ConsD

/-!
# The graded node level with its consumption circuit as data

The consumption circuit of a graded node level (`nodeConsumeG`, the `consume` field of
`gnodeLevel`) is built from the circuits of its child calls by the steps of Sections 7.2 and 7.5
(`GNode/SCore.lean` to `GNode/Core.lean`). Here the same steps act on **data**
(`Phys/ConsD.lean`): given the child calls of a provider as data (`CallsD`), the node's
consumption circuit is an explicit function of them.

* `LConsD.route`: routing the resources of reversed time slots;
* `CallHD`, `CallAtD`: the child-call interface and one child call at a piece, as data;
* `sCoreG_consD`, `qLevelGD`, `brLevelGD`, `lamLevelGD`, `pieceLevelGD`, `enPieceGD`,
  `stepLevelGD`, `tsLevelGD`, `coreLevelGD`, **`nodeConsumeGD`**: the constructions of the
  corresponding statements, with the same circuits;
* `CallPD`, `CallsD`: one call, and all calls, of a call provider as data; `callH_ofGD`,
  `callAt_relabelD`, `callAtNodeD`;
* `ConsT`, `ConsFam`: the consumption data of a level (one for every split label and target);
  **`gnodeConsD`**: the consumption data of `gnodeLevel` from the provider's call data.

Every resource-free step (`LFree`) is chosen from its statement (`LFree.toD`); such a statement
does not involve a routing graph.
-/

open Matrix

set_option linter.unusedSectionVars false
set_option synthInstance.maxSize 4096

namespace Graded

namespace Node

open Logical Prog
open Graded.Call

/-! ### Routing reversed time slots -/

/-- **Routing the resources of reversed time slots**, controlled by the label wire `wa`. -/
noncomputable def LConsD.route {Lw X : Type} [Fintype Lw] [DecidableEq Lw] [Fintype X] [DecidableEq X]
    {n : ℕ} {E : Type} [Fintype E] [DecidableEq E] {wE : E → ℕ} (wa : Lw)
    (G : Bits Lw → Fin n → ∀ r : E, Matrix (Fin (wE r)) (Fin (wE r)) (ZMod 2))
    {M : Bits Lw → Op X} {tc wc sc : ℝ}
    (h : LConsD Lw X (Fin n × E) (fun p => wE p.2)
      (fun x p => G x (if x wa then p.1.rev else p.1) p.2) M tc wc sc) :
    LConsD Lw X (Fin n × E) (fun p => wE p.2) (fun x p => G x p.1 p.2) M
      (tc + 4 * ∑ p : Fin n × E, (wE p.2 : ℝ)) wc (sc + 12 * ∑ p : Fin n × E, (wE p.2 : ℝ)) := by
  obtain ⟨T, _, _, lay, c, hc, ht, hw, hd⟩ := h
  refine ⟨T, inferInstance, inferInstance, lay, (Circ.ofList (routeG (X := X) lay wa)).seq c,
    ?_, ?_, hw, ((Describes.ofList _).seq hd).mono ?_⟩
  · apply TransfersW.ofList_seq
    rw [resEmb_route]
    exact hc
  · rw [Circ.tcount_seq, Circ.tcount_ofList, routeG, cost_cswapL, List.length_map]
    have hl : (pairsT lay).length = Fintype.card (LowC n E wE) := by
      simp [pairsT]
    rw [hl]
    push_cast
    linarith [card_cells_le (n := n) (E := E) (wE := wE)]
  · rw [routeG, length_cswapL, List.length_map]
    have hl : (pairsT lay).length = Fintype.card (LowC n E wE) := by
      simp [pairsT]
    rw [hl]
    push_cast
    linarith [card_cells_le (n := n) (E := E) (wE := wE)]

/-! ### The child-call interface as data -/

/-- **The child-call interface as data** (`CallH` with its witnesses). -/
def CallHD (CW Lo CP : Type) [Fintype CW] [DecidableEq CW] [Fintype Lo] [DecidableEq Lo]
    (csem : CP → Op (CW ⊕ Lo)) (Mc : ℕ) (Evc : Type) [Fintype Evc] [DecidableEq Evc]
    (wc : Evc → ℕ) (coeffc : (Fin Mc → CP) → ∀ e, Matrix (Fin (wc e)) (Fin (wc e)) (ZMod 2))
    (tcostc wcostc scostc : ℕ → ℕ → ℕ → ℝ) : Type 1 :=
  ∀ (Lz Lx Ly : Type) [Fintype Lz] [DecidableEq Lz] [Fintype Lx] [DecidableEq Lx] [Fintype Ly]
    [DecidableEq Ly]
    (progs : Bits (Lz ⊕ Lx) → Fin Mc → CP) (alt : Bits Ly → Fin Mc) (adj en : Bits Ly → Bool),
    LConsD (Lz ⊕ Lx) (Ly ⊕ (CW ⊕ Lo)) Evc wc (fun x => coeffc (progs x))
      (fun x => selOpG fun y => execOp (csem (progs x (alt y))) (adj y) (en y))
      (tcostc (Fintype.card Lz) (Fintype.card Lx) (Fintype.card Ly))
      (wcostc (Fintype.card Lz) (Fintype.card Lx) (Fintype.card Ly))
      (scostc (Fintype.card Lz) (Fintype.card Lx) (Fintype.card Ly))

/-! ### The node steps as data -/

section Spine

variable {h j : ℕ} {CW CD CP : Type} [Fintype CW] [DecidableEq CW] [Fintype CD] [DecidableEq CD]

/-- **One child call at a piece, as data** (`CallAt` with its witness). -/
def CallAtD (csem : CP → Op (CW ⊕ CD)) {Mc : ℕ} (eA : AltG h j ≃ Fin Mc)
    {Evc : Type} [Fintype Evc] [DecidableEq Evc] (wc : Evc → ℕ)
    (coeffc : (Fin Mc → CP) → ∀ e, Matrix (Fin (wc e)) (Fin (wc e)) (ZMod 2))
    (Lw : Type) [Fintype Lw] [DecidableEq Lw] (tab : Bits Lw → AltG h j → CP) (tC wC sC : ℝ) :
    Type 1 :=
  LConsD Lw (XSG h j CW CD) Evc wc (fun x => coeffc (tab x ∘ eA.symm))
    (fun x => sCoreG csem (tab x)) tC wC sC

/-- **The selection core is one call of the provider** (caller label `Lz ⊕ Lw`, local label the
selection wires). -/
noncomputable def sCoreG_consD (csem : CP → Op (CW ⊕ CD)) {Mc : ℕ} (eA : AltG h j ≃ Fin Mc)
    {Evc : Type} [Fintype Evc] [DecidableEq Evc] {wc : Evc → ℕ}
    {coeffc : (Fin Mc → CP) → ∀ e, Matrix (Fin (wc e)) (Fin (wc e)) (ZMod 2)}
    {tcostc wcostc scostc : ℕ → ℕ → ℕ → ℝ}
    (hcall : CallHD CW CD CP csem Mc Evc wc coeffc tcostc wcostc scostc)
    (Lz Lw : Type) [Fintype Lz] [DecidableEq Lz] [Fintype Lw] [DecidableEq Lw]
    (tab : Bits (Lz ⊕ Lw) → AltG h j → CP) :
    CallAtD csem eA wc coeffc (Lz ⊕ Lw) tab
      (tcostc (Fintype.card Lz) (Fintype.card Lw) (Fintype.card (PSG h j)))
      (wcostc (Fintype.card Lz) (Fintype.card Lw) (Fintype.card (PSG h j)))
      (scostc (Fintype.card Lz) (Fintype.card Lw) (Fintype.card (PSG h j))) := by
  have hC := hcall Lz Lw (PSG h j) (fun x => tab x ∘ eA.symm)
    (fun y => eA (altG (lp (y ∘ Sum.inr)) (lr (y ∘ Sum.inr))))
    (fun y => !lg (y ∘ Sum.inr)) (fun y => y (Sum.inl 0))
  refine hC.congrM fun x => ?_
  unfold sCoreG
  refine congrArg selOpG (funext fun y => ?_)
  simp only [Function.comp_apply, Equiv.symm_apply_apply]

/-- **The branch-controlled `Q_t`** with the colour selected by one label wire. -/
noncomputable def qLevelGD (csem : CP → Op (CW ⊕ CD)) {Mc : ℕ} (eA : AltG h j ≃ Fin Mc)
    {Evc : Type} [Fintype Evc] [DecidableEq Evc] {wc : Evc → ℕ}
    {coeffc : (Fin Mc → CP) → ∀ e, Matrix (Fin (wc e)) (Fin (wc e)) (ZMod 2)}
    (Lw : Type) [Fintype Lw] [DecidableEq Lw] (wa : Lw) (cA : Bool → Fin h → Bool)
    (kids : Bits Lw → Bits (FW h j) → Bits (FW h j) → CP) {tC wC sC : ℝ}
    (hcall : CallAtD csem eA wc coeffc Lw (fun x => altsG (kids x) (cA (x wa))) tC wC sC) :
    LConsD Lw (XBG h j CW CD) Evc wc (fun x => coeffc (altsG (kids x) (cA (x wa)) ∘ eA.symm))
      (fun x => qCtlG (fun p r => csem (kids x p r)) (cA (x wa)))
      (tC + (24 * h + 2 * j + 40))
      (wC + (6 * h + 16))
      (sC + (86 * h + 8 * j + 77)) := by
  have hA := (LFree.prepTG (j := j) (CW := CW) (CD := CD) (Lw := Lw) wa cA).mapX ιQG ιQG_injective
  have hD := (LFree.prepTGAdj (j := j) (CW := CW) (CD := CD) (Lw := Lw) wa cA).mapX ιQG
    ιQG_injective
  have hS := (hcall.mapX ιSG ιSG_injective).congrM (fun x => liftOp_ιSG_sCoreG csem _)
  have hF := LFree.maskT (Lw := Lw) (X := XBG h j CW CD) (K := Fin 1) flipTm flipTm_nodup
  have hSF := LConsD.post hS hF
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
  have hB := LConsD.computedR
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
  have h1 := LConsD.pre hA (LConsD.post hB' hD)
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

/-- **The enabled branch operators** from the controlled `Q_t` and a lookup-controlled
template. -/
noncomputable def brLevelGD (csem : CP → Op (CW ⊕ CD)) {Mc : ℕ} (eA : AltG h j ≃ Fin Mc)
    {Evc : Type} [Fintype Evc] [DecidableEq Evc] {wc : Evc → ℕ}
    {coeffc : (Fin Mc → CP) → ∀ e, Matrix (Fin (wc e)) (Fin (wc e)) (ZMod 2)}
    (Lw : Type) [Fintype Lw] [DecidableEq Lw] (wa : Lw) (cA : Bool → Fin h → Bool)
    (mA : Bool → Bool) (kids : Bits Lw → Bits (FW h j) → Bits (FW h j) → CP) {tC wC sC : ℝ}
    (hcall : CallAtD csem eA wc coeffc Lw (fun x => altsG (kids x) (cA (x wa))) tC wC sC) :
    LConsD Lw (XBG h j CW CD) Evc wc (fun x => coeffc (altsG (kids x) (cA (x wa)) ∘ eA.symm))
      (fun x => brTG (fun p r => csem (kids x p r)) (cA (x wa)) (mA (x wa)))
      (tC + (24 * h + 2 * j + 113))
      (wC + (6 * h + 36))
      (sC + (86 * h + 8 * j + 334)) := by
  have hQ := qLevelGD csem eA Lw wa cA kids hcall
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
  have h1 := LConsD.post hQ hP'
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

/-- **One execution of `Λ` in mode `(m, k)`, enabled by the first wire.** -/
noncomputable def lamLevelGD (csem : CP → Op (CW ⊕ CD))
    (hcs : ∀ q, csem q ∈ Matrix.unitaryGroup (Bits (CW ⊕ CD)) ℂ) {Mc : ℕ}
    (eA : AltG h j ≃ Fin Mc) {Evc : Type} [Fintype Evc] [DecidableEq Evc] {wc : Evc → ℕ}
    {coeffc : (Fin Mc → CP) → ∀ e, Matrix (Fin (wc e)) (Fin (wc e)) (ZMod 2)}
    (Lw : Type) [Fintype Lw] [DecidableEq Lw] (wa : Lw) (cA : Bool → Fin h → Bool)
    (mA : Bool → Bool) (kids : Bits Lw → Bits (FW h j) → Bits (FW h j) → CP) {tC wC sC : ℝ}
    (hcall : CallAtD csem eA wc coeffc Lw (fun x => altsG (kids x) (cA (x wa))) tC wC sC) :
    LConsD Lw (XLG h j CW CD) Evc wc (fun x => coeffc (altsG (kids x) (cA (x wa)) ∘ eA.symm))
      (fun x => selOpG fun k : Bits (Fin 1) =>
        execOp (avgOp (QT (fun p r => csem (kids x p r)) (cA (x wa)))) (mA (x wa)) (k 0))
      (tC + (24 * h + 2 * j + 113))
      (wC + (6 * h + 36))
      (sC + (86 * h + 8 * j + 338)) := by
  have hB := (brLevelGD csem eA Lw wa cA mA kids hcall).mapX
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
  have h1 := LConsD.pre hH (LConsD.post hB hH)
  refine (h1.congrM fun x => ?_).weaken (by push_cast; linarith) (by linarith)
    (by linarith)
  have hQ := QT_hermitian (fun p r => hcs (kids x p r)) (cA (x wa))
  unfold brTG
  rw [liftOp_sumAssoc_selOpG, ← selOpG_const, selOpG_mul, selOpG_mul]
  refine congrArg selOpG (funext fun k => ?_)
  rw [execOp_avgOp hQ, selectOp_eq_selOpG]
  rfl

/-- **One piece in mode `(a, k)`**, the colour and the adjoint flag read from one label wire. -/
noncomputable def pieceLevelGD (csem : CP → Op (CW ⊕ CD))
    (hcs : ∀ q, csem q ∈ Matrix.unitaryGroup (Bits (CW ⊕ CD)) ℂ) {Mc : ℕ}
    (eA : AltG h j ≃ Fin Mc) {Evc : Type} [Fintype Evc] [DecidableEq Evc] {wc : Evc → ℕ}
    {coeffc : (Fin Mc → CP) → ∀ e, Matrix (Fin (wc e)) (Fin (wc e)) (ZMod 2)}
    (Lw : Type) [Fintype Lw] [DecidableEq Lw] (wa : Lw) (cA : Bool → Fin h → Bool)
    (kids : Bits Lw → Bits (FW h j) → Bits (FW h j) → CP) {tC wC sC : ℝ}
    (hcall : CallAtD csem eA wc coeffc Lw (fun x => altsG (kids x) (cA (x wa))) tC wC sC) :
    LConsD Lw (XPG h j CW CD) (Fin 3 × Evc) (fun p => wc p.2)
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
  have hL : ∀ i : Fin 3, LConsD Lw (XPG h j CW CD) Evc wc
      (fun x => coeffc (altsG (kids x) (cA (x wa)) ∘ eA.symm))
      (fun x => liftOp (Sum.map id eP) (selOpG fun k : Bits (Fin 1) =>
        execOp (Q' x) (mjG i (x wa)) (k 0)))
      (tC + tcLam h j) (wC + wcLam h) (sC + scLam h j) := fun i =>
    (lamLevelGD csem hcs eA Lw wa cA (mjG i) kids hcall).mapX _ eP_injective'
  have hR := LFree.ctrlReflG (h := h) (j := j) (CW := CW) (CD := CD) (Lw := Lw)
  have hsteps : ∀ i : Fin 3, LConsD Lw (XPG h j CW CD) Evc wc
      (fun x => coeffc (altsG (kids x) (cA (x wa)) ∘ eA.symm))
      (fun x => liftOp (Sum.map id eP) (selOpG fun k : Bits (Fin 1) =>
        execOp (Q' x) (mjG i (x wa)) (k 0)) * (if i = 0 then 1 else Rsel))
      (tC + tcLam h j + (4 * Fintype.card (WN h j CW) + 11))
      (wC + wcLam h + (Fintype.card (WN h j CW) + 4))
      (sC + scLam h j + (4 * Fintype.card (WN h j CW) + 13)) := by
    intro i
    by_cases hi : i = 0
    · refine ((hL i).congrM fun x => ?_).weaken (by linarith) (by linarith)
        (by linarith)
      rw [if_pos hi, Matrix.mul_one]
    · refine ((LConsD.pre hR (hL i)).congrM fun x => ?_).weaken ?_ ?_ ?_
      · rw [if_neg hi]
      · linarith
      · linarith
      · linarith
  have hT := LConsD.ofFn 3 (fun _ x => coeffc (altsG (kids x) (cA (x wa)) ∘ eA.symm))
    _ _ _ _ hsteps
  have hZ := LFree.ofGatesX (Lw := Lw) [Gate.z (kPG (h := h) (j := j) (CW := CW) (CD := CD))]
  have h1 := LConsD.post hT hZ
  refine (h1.congrM fun x => ?_).weaken ?_ ?_ ?_
  · rw [tprod_succ, tprod_succ, tprod_succ, tprod_zero]
    simp only [Circ.listOp, Matrix.one_mul, Fin.succ_zero_eq_one, Fin.succ_one_eq_two,
      show (1 : Fin 3) ≠ 0 from by decide, show (2 : Fin 3) ≠ 0 from by decide,
      if_true, if_false, Matrix.mul_one]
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
    linarith
  · simp only [Fin.sum_univ_three, List.length_cons, List.length_nil]
    push_cast; linarith

/-- **The piece of a time slot, enabled by the label wire `we`.** -/
noncomputable def enPieceGD (csem : CP → Op (CW ⊕ CD))
    (hcs : ∀ q, csem q ∈ Matrix.unitaryGroup (Bits (CW ⊕ CD)) ℂ) {Mc : ℕ}
    (eA : AltG h j ≃ Fin Mc) {Evc : Type} [Fintype Evc] [DecidableEq Evc] {wc : Evc → ℕ}
    {coeffc : (Fin Mc → CP) → ∀ e, Matrix (Fin (wc e)) (Fin (wc e)) (ZMod 2)}
    (Lw : Type) [Fintype Lw] [DecidableEq Lw] (wa we : Lw) (cA : Bool → Fin h → Bool)
    (kids : Bits Lw → Bits (FW h j) → Bits (FW h j) → CP) {tC wC sC : ℝ}
    (hcall : CallAtD csem eA wc coeffc Lw (fun x => altsG (kids x) (cA (x wa))) tC wC sC) :
    LConsD Lw (ZNG h j CW CD) (Fin 3 × Evc) (fun p => wc p.2)
      (fun x p => coeffc (altsG (kids x) (cA (x wa)) ∘ eA.symm) p.2)
      (fun x => onSys (execOp (pieceW (fun p r => csem (kids x p r)) (cA (x wa))) (x wa) (x we)))
      (3 * (tC + tcLam h j + (4 * Fintype.card (WN h j CW) + 11)) + 4)
      (3 * (wC + wcLam h + (Fintype.card (WN h j CW) + 4)) + 3)
      (3 * (sC + scLam h j + (4 * Fintype.card (WN h j CW) + 13)) + 21) := by
  have hP := (pieceLevelGD csem hcs eA Lw wa cA kids hcall).mapX
    (Sum.map id (Sum.inr : WN h j CW ⊕ DQ h j CD → ZNG h j CW CD))
    (Sum.map_injective.2 ⟨Function.injective_id, Sum.inr_injective⟩)
  have hP' := hP.congrM (fun x => liftOp_sumMap_selOpG Sum.inr_injective _)
  have hB := LConsD.computedR
    (mloadI (fun _ : Fin 1 => (Sum.inl we : Lw ⊕ ZNG h j CW CD)) (fun (_ : Fin 1) v => v 0))
    (fun g hg => mload_classical _ _ g hg)
    (fun x _ => fun _ => x we)
    (fun z v => mload_persistent _ _ z v)
    (fun y => by rw [mloadI_clean]; rfl) hP'
    (fun _ _ _ _ _ => rfl)
  refine (hB.congrM fun x => ?_).weaken ?_ ?_ ?_
  · show (Matrix.of fun r r' => liftOp Sum.inr (execOp (pieceW (fun p r => csem (kids x p r))
      (cA (x wa))) (x wa) ((fun _ : Fin 1 => x we) 0)) r r') = _
    rw [onSys_eq]
    rfl
  · rw [cost_mloadI]
    simp only [Fintype.card_fin, pow_one]
    push_cast
    linarith
  · simp only [Fintype.card_fin, Fintype.card_fun, Fintype.card_bool, pow_one]
    push_cast
    linarith
  · have h1 : (mloadI (fun _ : Fin 1 => (Sum.inl we : Lw ⊕ ZNG h j CW CD))
        (fun (_ : Fin 1) v => v 0)).length ≤ (4 + 1) * 2 :=
      calc _ ≤ (4 + Fintype.card (Fin 1)) * 2 ^ Fintype.card (Fin 1) := length_mloadI_le _ _
        _ = (4 + 1) * 2 := by rw [Fintype.card_fin, pow_one]
    have h2 : ((mloadI (fun _ : Fin 1 => (Sum.inl we : Lw ⊕ ZNG h j CW CD))
        (fun (_ : Fin 1) v => v 0)).length : ℝ) ≤ 10 := by exact_mod_cast h1
    linarith

/-- **Time slot `t` in mode `(a, e)`.** -/
noncomputable def stepLevelGD (csem : CP → Op (CW ⊕ CD))
    (hcs : ∀ q, csem q ∈ Matrix.unitaryGroup (Bits (CW ⊕ CD)) ℂ) {Mc : ℕ}
    (eA : AltG h j ≃ Fin Mc) {Evc : Type} [Fintype Evc] [DecidableEq Evc] {wc : Evc → ℕ}
    {coeffc : (Fin Mc → CP) → ∀ e, Matrix (Fin (wc e)) (Fin (wc e)) (ZMod 2)}
    (Lw : Type) [Fintype Lw] [DecidableEq Lw] (wa we : Lw) (cs : List (Fin h → Bool))
    (t : Fin cs.length) (kids : Bits Lw → Bits (FW h j) → Bits (FW h j) → CP) {tC wC sC : ℝ}
    (hcall : CallAtD csem eA wc coeffc Lw (fun x => altsG (kids x) (colAtG cs t (x wa))) tC wC sC) :
    LConsD Lw (ZNG h j CW CD) (Fin 3 × Evc) (fun p => wc p.2)
      (fun x p => coeffc (altsG (kids x) (colAtG cs t (x wa)) ∘ eA.symm) p.2)
      (fun x => stepEG (kap (colAtG cs t (x wa)))
        (pieceW (fun p r => csem (kids x p r)) (colAtG cs t (x wa))) (x wa) (x we))
      (tcStepG h j CW tC) (wcStepG h j CW wC) (scStepG h j CW sC) := by
  have hC := enPieceGD csem hcs eA Lw wa we (colAtG cs t) kids hcall
  have hPre := LFree.tsSwapG (t := h + 1) (W := WN h j CW) (D := DQ h j CD) wa we
    (fun a e => e && a) (fun b => kap (colAtG cs t b)) (fun b => kap_ne_zb _)
  have hPost := LFree.tsSwapG (t := h + 1) (W := WN h j CW) (D := DQ h j CD) wa we
    (fun a e => e && !a) (fun b => kap (colAtG cs t b)) (fun b => kap_ne_zb _)
  have h1 := LConsD.pre hPre (LConsD.post hC hPost)
  refine (h1.congrM fun x => ?_).weaken ?_ ?_ ?_
  · rfl
  · unfold tcStepG; push_cast; linarith
  · unfold wcStepG; push_cast; linarith
  · unfold scStepG; push_cast; linarith

/-- **The timestamped product of a node in mode `(a, e)`**, one event per piece execution, the
resources routed by the adjoint wire. -/
noncomputable def tsLevelGD (csem : CP → Op (CW ⊕ CD))
    (hcs : ∀ q, csem q ∈ Matrix.unitaryGroup (Bits (CW ⊕ CD)) ℂ) {Mc : ℕ}
    (eA : AltG h j ≃ Fin Mc) {Evc : Type} [Fintype Evc] [DecidableEq Evc] {wc : Evc → ℕ}
    {coeffc : (Fin Mc → CP) → ∀ e, Matrix (Fin (wc e)) (Fin (wc e)) (ZMod 2)}
    (Lw : Type) [Fintype Lw] [DecidableEq Lw] (wa we : Lw) (cs : List (Fin h → Bool))
    (kids : Bits Lw → Bits (FW h j) → Bits (FW h j) → CP) {tC wC sC : ℝ}
    (hcall : ∀ t : Fin cs.length,
      CallAtD csem eA wc coeffc Lw (fun x => altsG (kids x) (colAtG cs t (x wa))) tC wC sC) :
    LConsD Lw (ZNG h j CW CD) (Fin cs.length × (Fin 3 × Evc)) (fun p => wc p.2.2)
      (fun x p => coeffc (altsG (kids x) (cs.get p.1) ∘ eA.symm) p.2.2)
      (fun x => execOp (tsProd (tsListG cs (fun p r => csem (kids x p r)))) (x wa) (x we))
      (cs.length * tcStepG h j CW tC +
        4 * ∑ p : Fin cs.length × (Fin 3 × Evc), (wc p.2.2 : ℝ))
      (cs.length * wcStepG h j CW wC)
      (cs.length * scStepG h j CW sC +
        12 * ∑ p : Fin cs.length × (Fin 3 × Evc), (wc p.2.2 : ℝ)) := by
  have hT := LConsD.ofFn (E := Fin 3 × Evc) (wE := fun r => wc r.2) cs.length
    (fun t x r => coeffc (altsG (kids x) (colAtG cs t (x wa)) ∘ eA.symm) r.2)
    (fun t x => stepEG (kap (colAtG cs t (x wa)))
      (pieceW (fun p r => csem (kids x p r)) (colAtG cs t (x wa))) (x wa) (x we))
    (fun _ => tcStepG h j CW tC)
    (fun _ => wcStepG h j CW wC)
    (fun _ => scStepG h j CW sC)
    (fun t => stepLevelGD csem hcs eA Lw wa we cs t kids (hcall t))
  have hR := LConsD.route (E := Fin 3 × Evc) (wE := fun r => wc r.2) wa
    (fun x t r => coeffc (altsG (kids x) (cs.get t) ∘ eA.symm) r.2) hT
  refine (hR.congrM fun x => ?_).weaken ?_ ?_ ?_
  · rw [execOp_tsListG_eq]
  · simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    rfl
  · simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    rfl
  · simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    rfl

/-- **The node with explicit mode wires**, on an arbitrary label `LC`: mode wires `wa`, `we`
(word inputs `ia`, `ie`), the basis words read from the split word inputs `inpZ`, `inpH`, and the
child calls given as hypotheses (one per time slot). -/
noncomputable def coreLevelGD (cs : List (Fin h → Bool)) (csem : CP → Op (CW ⊕ CD))
    (hcs : ∀ q, csem q ∈ Matrix.unitaryGroup (Bits (CW ⊕ CD)) ℂ) {Mc : ℕ}
    (eA : AltG h j ≃ Fin Mc) {Evc : Type} [Fintype Evc] [DecidableEq Evc] {wc : Evc → ℕ}
    {coeffc : (Fin Mc → CP) → ∀ e, Matrix (Fin (wc e)) (Fin (wc e)) (ZMod 2)} (nb : ℕ)
    (LC : Type) [Fintype LC] [DecidableEq LC] {IZ IH : Type} [Fintype IZ] [DecidableEq IZ]
    [Fintype IH] [DecidableEq IH] (inpZ : IZ → LC) (inpH : IH → LC) (ia ie : IH)
    (kidsF : Bits LC → Bits (FW h j) → Bits (FW h j) → CP)
    (wds : Bits (IZ ⊕ IH) → List (Gate (FW h j ⊕ CD)) × List (Gate (FW h j ⊕ CD)))
    (hwd : ∀ v, (wds v).1.length ≤ nb ∧ (wds v).2.length ≤ nb) {tC wC sC : ℝ}
    (hcall : ∀ t : Fin cs.length, CallAtD csem eA wc coeffc LC
      (fun y => altsG (kidsF y) (colAtG cs t (y (inpH ia)))) tC wC sC) :
    LConsD LC (XNG h j CW CD) (Fin cs.length × (Fin 3 × Evc)) (fun p => wc p.2.2)
      (fun y p => coeffc (altsG (kidsF y) (cs.get p.1) ∘ eA.symm) p.2.2)
      (fun y => execOp (gnodeSem cs csem (gprogOf (kidsF y)
          (wds (Sum.elim (y ∘ inpZ) (y ∘ inpH))) (hwd _))) (y (inpH ia)) (y (inpH ie)))
      (cs.length * tcStepG h j CW tC +
        4 * ∑ p : Fin cs.length × (Fin 3 × Evc), (wc p.2.2 : ℝ) +
        2 * tcWordG (DQ h j CD) (nb + 3) (Fintype.card IZ) (Fintype.card IH))
      (cs.length * wcStepG h j CW wC +
        2 * wcWordG (DQ h j CD) (nb + 3) (Fintype.card IZ) (Fintype.card IH))
      (cs.length * scStepG h j CW sC +
        12 * ∑ p : Fin cs.length × (Fin 3 × Evc), (wc p.2.2 : ℝ) +
        2 * scWordG (DQ h j CD) (nb + 3) (Fintype.card IZ) (Fintype.card IH)) := by
  have hT := (tsLevelGD csem hcs eA LC (inpH ia) (inpH ie) cs kidsF hcall).mapX eNG eNG.injective
  have hPre := (LFree.wordS (Lw := LC) (X := DQ h j CD) inpZ inpH (nb + 3)
    (fun v => preW (wds v).1 (wds v).2 (v (Sum.inr ia)) (v (Sum.inr ie)))
    (fun v => length_preW _ _ (hwd v).1 (hwd v).2 _ _)).mapX (dqX (CW := CW)) dqX_injective
  have hPost := (LFree.wordS (Lw := LC) (X := DQ h j CD) inpZ inpH (nb + 3)
    (fun v => postW (wds v).1 (wds v).2 (v (Sum.inr ia)) (v (Sum.inr ie)))
    (fun v => length_postW _ _ (hwd v).1 (hwd v).2 _ _)).mapX (dqX (CW := CW)) dqX_injective
  have h1 := LConsD.pre hPre (LConsD.post hT hPost)
  refine (h1.congrM fun y => ?_).weaken ?_ ?_ ?_
  · unfold gnodeSem gprogOf
    rw [execOp_liftOp eNG.injective, execOp_nodeOpG, liftOp_mul eNG.injective,
      liftOp_mul eNG.injective]
    simp only [Sum.elim_inr, Function.comp_apply]
    unfold dqX
    rw [← liftOp_comp eNG.injective dqN_injective, ← liftOp_comp eNG.injective dqN_injective]
  · unfold tcWordG
    push_cast
    linarith
  · unfold wcWordG
    push_cast
    linarith
  · unfold scWordG
    push_cast
    linarith

/-- **The consumption circuit of a graded node level** (the `consume` field, in `LConsD` form),
for a split caller label `Lz ⊕ Lw`, given the child calls at the label with the two mode wires. -/
noncomputable def nodeConsumeGD (cs : List (Fin h → Bool)) (csem : CP → Op (CW ⊕ CD))
    (hcs : ∀ q, csem q ∈ Matrix.unitaryGroup (Bits (CW ⊕ CD)) ℂ) {Mc : ℕ}
    (eA : AltG h j ≃ Fin Mc) {Evc : Type} [Fintype Evc] [DecidableEq Evc] {wc : Evc → ℕ}
    {coeffc : (Fin Mc → CP) → ∀ e, Matrix (Fin (wc e)) (Fin (wc e)) (ZMod 2)} (nb : ℕ)
    (Lz Lw : Type) [Fintype Lz] [DecidableEq Lz] [Fintype Lw] [DecidableEq Lw]
    (tgt : Bits (Lz ⊕ Lw) → GProg h j CD CP nb × Bool × Bool) {tC wC sC : ℝ}
    (hcall : ∀ t : Fin cs.length, CallAtD csem eA wc coeffc ((Lz ⊕ Lw) ⊕ Fin 2)
      (fun y => altsG (tgt (y ∘ Sum.inl)).1.kids (colAtG cs t (y (Sum.inr 0)))) tC wC sC) :
    LConsD (Lz ⊕ Lw) (XNG h j CW CD) (Fin cs.length × (Fin 3 × Evc)) (fun p => wc p.2.2)
      (fun x p => coeffc (altsG (tgt x).1.kids (cs.get p.1) ∘ eA.symm) p.2.2)
      (fun x => execOp (gnodeSem cs csem (tgt x).1) (tgt x).2.1 (tgt x).2.2)
      (gnodeTcost h j CW CD cs.length Evc wc tC nb (Fintype.card Lz) (Fintype.card Lw))
      (gnodeWcost h j CW CD cs.length wC nb (Fintype.card Lz) (Fintype.card Lw))
      (gnodeScost h j CW CD cs.length Evc wc sC nb (Fintype.card Lz) (Fintype.card Lw)) := by
  have hcore := coreLevelGD cs csem hcs eA nb ((Lz ⊕ Lw) ⊕ Fin 2) (inpZN Lz Lw) (inpHN Lz Lw)
    (Sum.inr 0) (Sum.inr 1) (fun y => (tgt (y ∘ Sum.inl)).1.kids)
    (fun v => ((tgt (Sum.elim (v ∘ Sum.inl) (v ∘ Sum.inr ∘ Sum.inl))).1.vw,
      (tgt (Sum.elim (v ∘ Sum.inl) (v ∘ Sum.inr ∘ Sum.inl))).1.ww))
    (fun v => ⟨(tgt _).1.vw_le, (tgt _).1.ww_le⟩) hcall
  have h1 := LConsD.computedL (smloadI (fun z : Lz => (Sum.inl (Sum.inl z) :
        (Lz ⊕ Lw) ⊕ XNG h j CW CD)) (fun w : Lw => Sum.inl (Sum.inr w))
      (fun (k : Fin 2) (v : Bits (Lz ⊕ Lw)) => if k = 0 then (tgt v).2.1 else (tgt v).2.2))
    (fun g hg => smload_classical _ _ g hg)
    (fun x k => if k = 0 then (tgt x).2.1 else (tgt x).2.2)
    (fun z v => smload_persistent _ _ z v)
    (fun y => by
      rw [smloadI_clean]
      have e : (Sum.elim (y ∘ fun z : Lz => (Sum.inl (Sum.inl z) :
          (Lz ⊕ Lw) ⊕ XNG h j CW CD)) (y ∘ fun w : Lw => Sum.inl (Sum.inr w)) :
          Bits (Lz ⊕ Lw)) = y ∘ Sum.inl := by
        funext v; rcases v with v | v <;> rfl
      rw [e]) hcore
  have hl := length_smloadI_le (K := Fin 2) (P := (Lz ⊕ Lw) ⊕ XNG h j CW CD)
    (fun z : Lz => (Sum.inl (Sum.inl z) : (Lz ⊕ Lw) ⊕ XNG h j CW CD))
    (fun w : Lw => Sum.inl (Sum.inr w))
    (fun (k : Fin 2) (v : Bits (Lz ⊕ Lw)) => if k = 0 then (tgt v).2.1 else (tgt v).2.2)
  have hl' := (Nat.cast_le (α := ℝ)).2 hl
  simp only [Fintype.card_fin] at hl'
  push_cast at hl'
  refine (h1.weaken ?_ ?_ ?_).congrM fun x => ?_
  · rw [cost_smloadI]
    unfold gnodeTcost
    rw [← sum_wc_tripleG]
    have hn : 2 * ((2 ^ Fintype.card Lw - 1) + (2 ^ Fintype.card Lz - 1)) +
        Fintype.card (Fin 2) * 2 ^ Fintype.card Lz ≤ 2 * (2 ^ Fintype.card Lw +
        2 ^ Fintype.card Lz) + 2 * 2 ^ Fintype.card Lz := by
      rw [Fintype.card_fin]
      exact Nat.add_le_add_right (Nat.mul_le_mul_left 2 (Nat.add_le_add (Nat.sub_le _ 1)
        (Nat.sub_le _ 1))) _
    have hn' : ((2 * ((2 ^ Fintype.card Lw - 1) + (2 ^ Fintype.card Lz - 1)) +
        Fintype.card (Fin 2) * 2 ^ Fintype.card Lz : ℕ) : ℝ) ≤
        2 * (2 ^ Fintype.card Lw + 2 ^ Fintype.card Lz) + 2 * 2 ^ Fintype.card Lz := by
      exact_mod_cast hn
    simp only [Fintype.card_sum, Fintype.card_fin] at hn' ⊢
    push_cast at hn' ⊢
    linarith
  · unfold gnodeWcost
    simp only [Fintype.card_sum, Fintype.card_fin, Fintype.card_fun, Fintype.card_bool,
      Fintype.card_unit]
    push_cast
    linarith
  · unfold gnodeScost
    rw [← sum_wc_tripleG]
    simp only [Fintype.card_sum, Fintype.card_fin]
    linarith
  · set y : Bits ((Lz ⊕ Lw) ⊕ Fin 2) :=
      Sum.elim x (fun k : Fin 2 => if k = 0 then (tgt x).2.1 else (tgt x).2.2) with hy
    have e1 : (Sum.elim ((Sum.elim (y ∘ inpZN Lz Lw) (y ∘ inpHN Lz Lw)) ∘ Sum.inl)
        ((Sum.elim (y ∘ inpZN Lz Lw) (y ∘ inpHN Lz Lw)) ∘ Sum.inr ∘ Sum.inl) :
        Bits (Lz ⊕ Lw)) = x := by
      funext v; rcases v with v | v <;> rfl
    have e2 : y ∘ Sum.inl = x := rfl
    have hp : gprogOf (fun a b => (tgt (y ∘ Sum.inl)).1.kids a b)
        (((tgt (Sum.elim ((Sum.elim (y ∘ inpZN Lz Lw) (y ∘ inpHN Lz Lw)) ∘ Sum.inl)
          ((Sum.elim (y ∘ inpZN Lz Lw) (y ∘ inpHN Lz Lw)) ∘ Sum.inr ∘ Sum.inl))).1.vw,
          (tgt (Sum.elim ((Sum.elim (y ∘ inpZN Lz Lw) (y ∘ inpHN Lz Lw)) ∘ Sum.inl)
          ((Sum.elim (y ∘ inpZN Lz Lw) (y ∘ inpHN Lz Lw)) ∘ Sum.inr ∘ Sum.inl))).1.ww))
        ⟨(tgt _).1.vw_le, (tgt _).1.ww_le⟩ = (tgt x).1 := by
      unfold gprogOf
      rw [e1, e2]
    show execOp (gnodeSem cs csem (gprogOf _ _ _)) (y (inpHN Lz Lw (Sum.inr 0)))
      (y (inpHN Lz Lw (Sum.inr 1))) = _
    rw [hp]
    rfl

end Spine

/-! ### The calls of a provider as data -/

/-- **One call of a call provider as data** (the statement of `CallProvider.call` with its
witness). -/
structure CallPD {CW Lo : Type} [Fintype CW] [DecidableEq CW] [Fintype Lo] [DecidableEq Lo]
    {CP : Type} {csem : CP → Op (CW ⊕ Lo)} {M : ℕ} (Pv : CallProvider CW Lo CP csem M)
    (Lz Lx Ly : Type) [Fintype Lz] [DecidableEq Lz] [Fintype Lx] [DecidableEq Lx] [Fintype Ly]
    [DecidableEq Ly] (progs : Bits (Lz ⊕ Lx) → Fin M → CP) (alt : Bits Ly → Fin M)
    (adj en : Bits Ly → Bool) : Type 1 where
  T : Type
  fT : Fintype T
  dT : DecidableEq T
  lay : ResLayoutG T Pv.Evc Pv.widthc
  c : Circ (((Lz ⊕ (Lx ⊕ Ly)) ⊕ (CW ⊕ Lo)) ⊕ T)
  tr : Transfers c (lay.resEmb (callLabP Lz Lx Ly (CW ⊕ Lo)) fun x => Pv.coeffc (progs x))
    (cleanEmb ((Lz ⊕ (Lx ⊕ Ly)) ⊕ (CW ⊕ Lo)) T)
    (selOpG fun z : Bits (Lz ⊕ (Lx ⊕ Ly)) =>
      execOp (csem (progs (Sum.elim (z ∘ Sum.inl) (z ∘ Sum.inr ∘ Sum.inl))
        (alt (z ∘ Sum.inr ∘ Sum.inr))))
      (adj (z ∘ Sum.inr ∘ Sum.inr)) (en (z ∘ Sum.inr ∘ Sum.inr)))
  ht : (c.tcount : ℝ) ≤ Pv.tcostc (Fintype.card Lz) (Fintype.card Lx) (Fintype.card Ly)
  hw : (Fintype.card T : ℝ) ≤ Pv.wcostc (Fintype.card Lz) (Fintype.card Lx) (Fintype.card Ly) +
    ∑ e, (4 * Pv.widthc e : ℝ)
  hd : Describes c (Pv.scostc (Fintype.card Lz) (Fintype.card Lx) (Fintype.card Ly))

attribute [instance] CallPD.fT CallPD.dT

/-- **All calls of a call provider as data.** -/
def CallsD {CW Lo : Type} [Fintype CW] [DecidableEq CW] [Fintype Lo] [DecidableEq Lo]
    {CP : Type} {csem : CP → Op (CW ⊕ Lo)} {M : ℕ} (Pv : CallProvider CW Lo CP csem M) :
    Type 1 :=
  ∀ (Lz Lx Ly : Type) [Fintype Lz] [DecidableEq Lz] [Fintype Lx] [DecidableEq Lx] [Fintype Ly]
    [DecidableEq Ly] (progs : Bits (Lz ⊕ Lx) → Fin M → CP) (alt : Bits Ly → Fin M)
    (adj en : Bits Ly → Bool), CallPD Pv Lz Lx Ly progs alt adj en

/-- **The child-call interface of a call provider.** -/
noncomputable def callH_ofGD {CW Lo CP : Type} [Fintype CW] [DecidableEq CW] [Fintype Lo] [DecidableEq Lo]
    {csem : CP → Op (CW ⊕ Lo)} {Mc : ℕ} (Pv : CallProvider CW Lo CP csem Mc)
    (cD : CallsD Pv) :
    CallHD CW Lo CP csem Mc Pv.Evc Pv.widthc Pv.coeffc Pv.tcostc Pv.wcostc Pv.scostc := by
  intro Lz Lx Ly _ _ _ _ _ _ progs alt adj en
  obtain ⟨T, _, _, lay, c, hc, ht, hw, hd⟩ := cD Lz Lx Ly progs alt adj en
  have h1 := Transfers.spectator_res (callEqv Lz Lx Ly (CW ⊕ Lo)) (Equiv.injective _)
    (callLabP Lz Lx Ly (CW ⊕ Lo)) lay (fun x => Pv.coeffc (progs x)) hc
  rw [liftOp_callEqv_selOpG] at h1
  have e1 : (callEqv Lz Lx Ly (CW ⊕ Lo) ∘ callLabP Lz Lx Ly (CW ⊕ Lo)) = Sum.inl := by
    funext v; rcases v with v | v <;> rfl
  rw [e1] at h1
  have hV : (selOpG fun a : Bits (Lz ⊕ Lx) => (selOpG fun b : Bits Ly =>
      execOp (csem (progs (Sum.elim ((Sum.elim (a ∘ Sum.inl) (Sum.elim (a ∘ Sum.inr) b)) ∘
          Sum.inl) ((Sum.elim (a ∘ Sum.inl) (Sum.elim (a ∘ Sum.inr) b)) ∘ Sum.inr ∘ Sum.inl))
        (alt ((Sum.elim (a ∘ Sum.inl) (Sum.elim (a ∘ Sum.inr) b)) ∘ Sum.inr ∘ Sum.inr))))
        (adj ((Sum.elim (a ∘ Sum.inl) (Sum.elim (a ∘ Sum.inr) b)) ∘ Sum.inr ∘ Sum.inr))
        (en ((Sum.elim (a ∘ Sum.inl) (Sum.elim (a ∘ Sum.inr) b)) ∘ Sum.inr ∘ Sum.inr)) :
        Op (Ly ⊕ (CW ⊕ Lo)))) =
      selOpG fun a : Bits (Lz ⊕ Lx) => (selOpG fun b : Bits Ly =>
        execOp (csem (progs a (alt b))) (adj b) (en b) : Op (Ly ⊕ (CW ⊕ Lo))) := by
    refine congrArg selOpG (funext fun a => congrArg selOpG (funext fun b => ?_))
    have e2 : (Sum.elim ((Sum.elim (a ∘ Sum.inl) (Sum.elim (a ∘ Sum.inr) b)) ∘ Sum.inl)
        ((Sum.elim (a ∘ Sum.inl) (Sum.elim (a ∘ Sum.inr) b)) ∘ Sum.inr ∘ Sum.inl) :
          Bits (Lz ⊕ Lx)) = a := by
      funext v; rcases v with v | v <;> rfl
    rw [e2]
    rfl
  rw [hV] at h1
  refine ⟨T, inferInstance, inferInstance, lay,
    c.map (Sum.map (callEqv Lz Lx Ly (CW ⊕ Lo)) (id : T → T)), h1, ?_, hw, hd.map _⟩
  rw [Circ.tcount_map]
  exact ht

/-- Transport of a call along an equivalence of label wires. -/
noncomputable def callAt_relabelD {h j : ℕ} {CW CD CP : Type} [Fintype CW] [DecidableEq CW] [Fintype CD]
    [DecidableEq CD] {csem : CP → Op (CW ⊕ CD)} {Mc : ℕ} {eA : AltG h j ≃ Fin Mc}
    {Evc : Type} [Fintype Evc] [DecidableEq Evc] {wc : Evc → ℕ}
    {coeffc : (Fin Mc → CP) → ∀ e, Matrix (Fin (wc e)) (Fin (wc e)) (ZMod 2)}
    {L₁ L₂ : Type} [Fintype L₁] [DecidableEq L₁] [Fintype L₂] [DecidableEq L₂] (e : L₁ ≃ L₂)
    {tab : Bits L₂ → AltG h j → CP} {tC wC sC : ℝ}
    (hc : CallAtD csem eA wc coeffc L₁ (fun y => tab (y ∘ e.symm)) tC wC sC) :
    CallAtD csem eA wc coeffc L₂ tab tC wC sC := by
  have h := LConsD.relabel e hc
  have e1 : ∀ x : Bits L₂, x ∘ e ∘ e.symm = x := fun x => by
    funext v; simp
  refine (h.congrM fun x => ?_).congrF ?_
  · show sCoreG csem (tab ((x ∘ e) ∘ e.symm)) = _
    rw [Function.comp_assoc, e1]
  · funext x
    show coeffc (tab ((x ∘ e) ∘ e.symm) ∘ eA.symm) = _
    rw [Function.comp_assoc, e1]

/-- The child calls of a node over a call provider, at the node's label with its mode wires. -/
noncomputable def callAtNodeD {h j : ℕ} {CW CD CP : Type} [Fintype CW] [DecidableEq CW] [Fintype CD]
    [DecidableEq CD] {csem : CP → Op (CW ⊕ CD)} {Mc : ℕ} (eA : AltG h j ≃ Fin Mc)
    (Pv : CallProvider CW CD CP csem Mc) (cD : CallsD Pv) (cs : List (Fin h → Bool)) {nb : ℕ}
    (Lz Lw : Type) [Fintype Lz] [DecidableEq Lz] [Fintype Lw] [DecidableEq Lw]
    (tgt : Bits (Lz ⊕ Lw) → GProg h j CD CP nb × Bool × Bool) (t : Fin cs.length) :
    CallAtD csem eA Pv.widthc Pv.coeffc ((Lz ⊕ Lw) ⊕ Fin 2)
      (fun y => altsG (tgt (y ∘ Sum.inl)).1.kids (colAtG cs t (y (Sum.inr 0))))
      (Pv.tcostc (Fintype.card Lz) (Fintype.card Lw + 2) (Fintype.card (PSG h j)))
      (Pv.wcostc (Fintype.card Lz) (Fintype.card Lw + 2) (Fintype.card (PSG h j)))
      (Pv.scostc (Fintype.card Lz) (Fintype.card Lw + 2) (Fintype.card (PSG h j))) := by
  have h := sCoreG_consD csem eA (callH_ofGD Pv cD) Lz (Lw ⊕ Fin 2)
    (fun y => altsG (tgt (Sum.elim (y ∘ Sum.inl) (y ∘ Sum.inr ∘ Sum.inl))).1.kids
      (colAtG cs t (y (Sum.inr (Sum.inr 0)))))
  rw [Fintype.card_sum, Fintype.card_fin] at h
  have key : ∀ y : Bits (Lz ⊕ (Lw ⊕ Fin 2)),
      altsG (tgt ((y ∘ ⇑(Equiv.sumAssoc Lz Lw (Fin 2)).symm.symm) ∘ Sum.inl)).1.kids
        (colAtG cs t ((y ∘ ⇑(Equiv.sumAssoc Lz Lw (Fin 2)).symm.symm) (Sum.inr 0))) =
      altsG (tgt (Sum.elim (y ∘ Sum.inl) (y ∘ Sum.inr ∘ Sum.inl))).1.kids
        (colAtG cs t (y (Sum.inr (Sum.inr 0)))) := by
    intro y
    have e : (y ∘ ⇑(Equiv.sumAssoc Lz Lw (Fin 2)).symm.symm) ∘ Sum.inl =
        Sum.elim (y ∘ Sum.inl) (y ∘ Sum.inr ∘ Sum.inl) := by
      funext v; rcases v with v | v <;> rfl
    rw [e]
    rfl
  refine callAt_relabelD (Equiv.sumAssoc Lz Lw (Fin 2)).symm ?_
  refine (h.congrM fun x => ?_).congrF ?_
  · exact (congrArg (sCoreG csem) (key x)).symm
  · funext x
    exact (congrArg (fun tab => Pv.coeffc (tab ∘ eA.symm)) (key x)).symm

/-! ### The consumption data of a level -/

/-- **The consumption datum of a level** for a split label `Lz ⊕ Lw` and a target (the
statement of `LevelImpl.consume` with its witness). -/
abbrev ConsT (I : LevelImpl) (Lz Lw : Type) [Fintype Lz] [DecidableEq Lz] [Fintype Lw]
    [DecidableEq Lw] (tgt : Bits (Lz ⊕ Lw) → I.Prog × Bool × Bool) : Type 1 :=
  LConsD (Lz ⊕ Lw) (I.W ⊕ I.Dw) I.Ev I.width (fun x => I.coeff (tgt x).1)
    (fun x => execOp (I.sem (tgt x).1) (tgt x).2.1 (tgt x).2.2)
    (I.tcost (Fintype.card Lz) (Fintype.card Lw)) (I.wcost (Fintype.card Lz) (Fintype.card Lw))
    (I.scost (Fintype.card Lz) (Fintype.card Lw))

/-- **The consumption data of a level**: one datum for every split label and target. -/
def ConsFam (I : LevelImpl) : Type 1 :=
  ∀ (Lz Lw : Type) [Fintype Lz] [DecidableEq Lz] [Fintype Lw] [DecidableEq Lw]
    (tgt : Bits (Lz ⊕ Lw) → I.Prog × Bool × Bool), ConsT I Lz Lw tgt

/-- **Chosen consumption data** of a level, from its `consume` statements (used for the large
leaf, which has no routing graph). -/
noncomputable def ConsFam.ofLevel (I : LevelImpl) : ConsFam I :=
  fun Lz Lw _ _ _ _ tgt => LCons.toD (I.consume Lz Lw tgt)

/-- **The consumption data of a graded node level** over a call provider, from the provider's
call data: the circuit of `nodeConsumeG` built from the given child-call circuits. -/
noncomputable def gnodeConsD (C : LevelImpl) (h j : ℕ) (cs : List (Fin h → Bool)) {M : ℕ}
    (Pv : CallProvider C.W C.Dw C.Prog C.sem M) (cD : CallsD Pv) (eA : AltG h j ≃ Fin M)
    (nb : ℕ) : ConsFam (gnodeLevel C h j cs Pv eA nb) :=
  fun Lz Lw _ _ _ _ tgt => nodeConsumeGD cs C.sem C.sem_unitary eA nb Lz Lw tgt
    (callAtNodeD eA Pv cD cs Lz Lw tgt)

end Node

end Graded
