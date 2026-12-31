import GradedSynthesis.Level.LfCall
import GradedSynthesis.Level.IRec
import GradedSynthesis.Level.RtFin
import GradedSynthesis.Level.Mode
import GradedSynthesis.Colour.ChainX

/-!
# Regression cases for the calls of the recursion

* **Modes of a call with spectators** (`Level.callOp`, `modeOp`, `execOp`). On the sector of a
  basis state `z` of the call's wires (`secE z`: the persistent wires carry the input, every other
  wire keeps its value in `z`), the call acts as the selected operator of the labels of `z` in the
  mode of `z` (`callOp_mul_secE`): `U` for the mode `(1, 0)` (`callOp_secE_fwd`), `Uᴴ` for
  `(0, 1)` (`callOp_secE_adj`) and the identity for both equal-bit modes (`callOp_secE_off`,
  entrywise `callOp_apply_off`), whatever the read-only region, the inner label, the resources,
  the scratch and the persistent input. The adjoint-mode block is the adjoint of the forward-mode
  block (`callOp_block_reversal`), and the four modes as directions and enables are listed in
  `modeOp_execOp_cases`. For the phase gate `S = diag(1, i)` on one persistent qubit, the diagonal
  entry of the call on the persistent value `1` is `i`, `−i` and `1` in the three kinds of mode
  (`callOp_sPh`).
* **Consumption of one slot while another remains pending.** A consumer whose pending operator is
  followed by a second pending operator that changes only wires its conditions do not read, and
  that commutes with its operator, leaves the second pending operator in place
  (`consume_keeps_pending`); two consumers chained by `Colour.records_chainX`
  (`chain_two`). On ten wires (a one-bit label, its indicators, a load wire, a shared two-qubit
  data register and two resource registers `A, B` holding pending phase states of label-selected
  `2 × 2` matrices): consuming slot `A` leaves the pending state of slot `B` (`slotA_keeps_slotB`),
  and the two consumptions in turn apply both selected phases with the records `teleWeights 2`
  (`slots_AB`).
* **The correction scalar** (Eq. (160)). For `F = (1)` and the outcome `s = (1, 1)`: the scalar
  bit `sᵀ Q s` and the mask `(Q + Qᵀ) s` are all set (`corrBit_s₁₁`, `corrMask_s₁₁`), as is the
  table word of the read (`corrTab_s₁₁`); the record phase times the correction phase is
  `(−1)^{q(y)}` for every data value `y`, the mask alone leaves the opposite sign, and on zero
  data the correction is the scalar `−1` (`corrPhase_s₁₁`). With the loader `Ext.corrLoad`, the
  read writes `1` into the scalar wire and the word correction is a diagonal phase equal to `−1`
  on zero data (`wordCorr_s₁₁`).
* **Arbitrary persistent inputs.** A call on inputs whose rows carry a fixed persistent basis value
  `ψ` (`callOp_mul_fixed`) and on one basis state (`callOp_mul_ket`); the records of every call
  (`callRec_fixed`, `callRec_ket`), of the leaf call in the forward mode (`leafC_ket_fwd`) and of
  the invocation at height `h + 1` (`invC_ket`) on such inputs.
* **Label lengths `L = 0` and `L = 3` at the root.** The split `L_r = L − ⌊L/2⌋`, `L_c = ⌊L/2⌋`
  is `(0, 0)` and `(2, 1)` (`split_zero`, `split_three`); `labRt` selects the single program at
  `L = 0` (`labRt_zero`) and reads the row from the first two bits and the column from the last
  at `L = 3` (`labRt_three`, `rootDesc_three`). The overheads `ovT`, `ovW`, `ovO` are
  `4w`, `2w + 1`, `19w + 7 + 9w²/log₂(2 + w)` at `L = 0` and `12w + 8`, `6w + 1`,
  `42w + 29 + 72w²/log₂(2 + 2w)` at `L = 3` (`ov_zero`, `ov_three`). The root circuit of
  `rootSel_spec` at `L_r = 2`, `L_c = 1` (`rootSel_L3`) and the root selection of
  `select_of_levelOK` (`select_L0`, `select_L3`) hold with these overheads.
-/

open Matrix

set_option linter.unusedSectionVars false
set_option synthInstance.maxSize 4096

namespace Graded

namespace Regression

/-! ### Modes of a call with spectators -/

section CallModes

open Level Colour Precision

variable {Ro : Type} [Fintype Ro] [DecidableEq Ro] {Li : ℕ} {CX : Type} [Fintype CX]
  [DecidableEq CX] {nb w : ℕ} {Sc : Type} [Fintype Sc] [DecidableEq Sc]

/-- The sector of a basis state `z` of the call's wires: the persistent wires carry the input,
every other wire (read-only region, inner label, modes, resources, scratch) keeps its value in
`z`. -/
noncomputable def secE (z : Bits (CallW Ro Li CX nb w Sc)) :
    Matrix (Bits (CallW Ro Li CX nb w Sc)) (Bits CX) ℂ :=
  bemb fun s => Function.extend CallW.per s z

lemma extend_per_inl (z : Bits (CallW Ro Li CX nb w Sc)) (s : Bits CX) :
    Function.extend CallW.per s z ∘ Sum.inl = z ∘ Sum.inl := by
  funext x
  exact Function.extend_apply' _ _ _ (by rintro ⟨a, ha⟩; cases ha)

lemma extend_per_md (z : Bits (CallW Ro Li CX nb w Sc)) (s : Bits CX) :
    Function.extend CallW.per s z ∘ CallW.md = z ∘ CallW.md := by
  funext i
  exact Function.extend_apply' _ _ _ (by rintro ⟨a, ha⟩; cases ha)

/-- **A call on the sector of a basis state**: whatever the values of the other wires, the call
acts on its persistent wires as the selected operator of its labels in the mode of its mode
wires. -/
theorem callOp_mul_secE (U : Bits (Ro ⊕ Fin Li) → Op CX) (z : Bits (CallW Ro Li CX nb w Sc)) :
    (callOp U : Op (CallW Ro Li CX nb w Sc)) * secE z =
      secE z * modeOp (U (z ∘ Sum.inl)) (z ∘ CallW.md) := by
  have hq : Function.Injective (CallW.per : CX → CallW Ro Li CX nb w Sc) := CallW.per_injective
  ext y s
  rw [secE, mul_bemb_apply, callOp, blk_apply, extend_per_inl, extend_per_md,
    Function.extend_comp hq, bemb_mul_apply]
  by_cases hy : AgreeOff CallW.per y z
  · have h1 : AgreeOff CallW.per y (Function.extend CallW.per s z) :=
      fun k hk => (hy k hk).trans (agreeOff_extend s z k hk).symm
    rw [if_pos h1, Finset.sum_eq_single (y ∘ CallW.per)]
    · rw [if_pos ((agreeOff_iff_eq_extend hq y z).1 hy)]
    · intro t _ ht
      rw [if_neg]
      intro h
      exact ht (by rw [h, Function.extend_comp hq])
    · simp
  · have h1 : ¬ AgreeOff CallW.per y (Function.extend CallW.per s z) :=
      fun h => hy fun k hk => (h k hk).trans (agreeOff_extend s z k hk)
    rw [if_neg h1]
    symm
    refine Finset.sum_eq_zero fun t _ => if_neg fun h => hy ?_
    rw [h]
    exact agreeOff_extend t z

/-- The entries of a call: the column of a basis input `z` is supported on the basis states that
agree with `z` off the persistent wires, where it is the column of the selected operator of the
labels of `z` in the mode of `z`. -/
lemma callOp_apply (U : Bits (Ro ⊕ Fin Li) → Op CX) (z' z : Bits (CallW Ro Li CX nb w Sc)) :
    (callOp U : Op (CallW Ro Li CX nb w Sc)) z' z =
      if AgreeOff CallW.per z' z then
        modeOp (U (z ∘ Sum.inl)) (z ∘ CallW.md) (z' ∘ CallW.per) (z ∘ CallW.per)
      else 0 := by
  rw [callOp, blk_apply]

lemma md_fwd {z : Bits (CallW Ro Li CX nb w Sc)} (h0 : z (CallW.md 0) = true)
    (h1 : z (CallW.md 1) = false) : z ∘ CallW.md = fwdMode := by
  funext i; fin_cases i <;> simp [fwdMode, h0, h1]

lemma md_adj {z : Bits (CallW Ro Li CX nb w Sc)} (h0 : z (CallW.md 0) = false)
    (h1 : z (CallW.md 1) = true) : z ∘ CallW.md = adjMode := by
  funext i; fin_cases i <;> simp [adjMode, h0, h1]

/-- Both equal-bit modes disable. -/
lemma modeOp_eq_one_of_eq {R : Type*} [Fintype R] [DecidableEq R] (W : Op R) {μ : Bits (Fin 2)}
    (h : μ 0 = μ 1) : modeOp W μ = 1 := by
  unfold modeOp
  rw [h]
  cases μ 1 <;> simp

/-- **Forward mode `(1, 0)`** on every sector: the selected operator. -/
theorem callOp_secE_fwd (U : Bits (Ro ⊕ Fin Li) → Op CX) (z : Bits (CallW Ro Li CX nb w Sc))
    (h0 : z (CallW.md 0) = true) (h1 : z (CallW.md 1) = false) :
    (callOp U : Op (CallW Ro Li CX nb w Sc)) * secE z = secE z * U (z ∘ Sum.inl) := by
  rw [callOp_mul_secE, md_fwd h0 h1, modeOp_fwd]

/-- **Adjoint mode `(0, 1)`** on every sector: the adjoint of the selected operator. -/
theorem callOp_secE_adj (U : Bits (Ro ⊕ Fin Li) → Op CX) (z : Bits (CallW Ro Li CX nb w Sc))
    (h0 : z (CallW.md 0) = false) (h1 : z (CallW.md 1) = true) :
    (callOp U : Op (CallW Ro Li CX nb w Sc)) * secE z = secE z * (U (z ∘ Sum.inl))ᴴ := by
  rw [callOp_mul_secE, md_adj h0 h1, modeOp_adj]

/-- **Both equal-bit modes `(0, 0)` and `(1, 1)` disable the call** on every sector. -/
theorem callOp_secE_off (U : Bits (Ro ⊕ Fin Li) → Op CX) (z : Bits (CallW Ro Li CX nb w Sc))
    (h : z (CallW.md 0) = z (CallW.md 1)) :
    (callOp U : Op (CallW Ro Li CX nb w Sc)) * secE z = secE z := by
  rw [callOp_mul_secE, modeOp_eq_one_of_eq _ (show (z ∘ CallW.md) 0 = (z ∘ CallW.md) 1 from h),
    Matrix.mul_one]

/-- On basis states: a disabled call is the identity, whatever the labels, the persistent input
and the spectators. -/
theorem callOp_apply_off (U : Bits (Ro ⊕ Fin Li) → Op CX) (z' z : Bits (CallW Ro Li CX nb w Sc))
    (h : z (CallW.md 0) = z (CallW.md 1)) :
    (callOp U : Op (CallW Ro Li CX nb w Sc)) z' z = if z' = z then 1 else 0 := by
  have hq : Function.Injective (CallW.per : CX → CallW Ro Li CX nb w Sc) := CallW.per_injective
  rw [callOp_apply, modeOp_eq_one_of_eq _ (show (z ∘ CallW.md) 0 = (z ∘ CallW.md) 1 from h)]
  by_cases hz : z' = z
  · subst hz
    have hA : AgreeOff CallW.per z' z' := fun _ _ => rfl
    rw [if_pos hA, if_pos rfl, Matrix.one_apply_eq]
  · rw [if_neg hz]
    split_ifs with hA
    · rw [Matrix.one_apply_ne]
      intro he
      apply hz
      rw [(agreeOff_iff_eq_extend hq z' z).1 hA, he, extend_comp_self hq]
    · rfl

lemma secE_isometry (z : Bits (CallW Ro Li CX nb w Sc)) : (secE z)ᴴ * secE z = 1 := by
  have hq : Function.Injective (CallW.per : CX → CallW Ro Li CX nb w Sc) := CallW.per_injective
  refine conjTranspose_bemb_mul_bemb fun s t h => ?_
  have := congrArg (· ∘ CallW.per) h
  simpa only [Function.extend_comp hq] using this

/-- **Coherent reversal.** For two basis states with the same labels, one in the forward and one
in the adjoint mode, the block of the call on the sector of the second is the adjoint of its block
on the sector of the first. -/
theorem callOp_block_reversal (U : Bits (Ro ⊕ Fin Li) → Op CX)
    (zf za : Bits (CallW Ro Li CX nb w Sc)) (hl : zf ∘ Sum.inl = za ∘ Sum.inl)
    (hf0 : zf (CallW.md 0) = true) (hf1 : zf (CallW.md 1) = false)
    (ha0 : za (CallW.md 0) = false) (ha1 : za (CallW.md 1) = true) :
    (secE za)ᴴ * (callOp U : Op (CallW Ro Li CX nb w Sc)) * secE za =
      ((secE zf)ᴴ * (callOp U : Op (CallW Ro Li CX nb w Sc)) * secE zf)ᴴ := by
  rw [Matrix.mul_assoc, Matrix.mul_assoc, callOp_secE_adj U za ha0 ha1,
    callOp_secE_fwd U zf hf0 hf1, ← Matrix.mul_assoc, ← Matrix.mul_assoc, secE_isometry,
    secE_isometry, Matrix.one_mul, Matrix.one_mul, hl]

/-- **The mode as a direction and an enable** (`Level.modeOp_eq_execOp`), in all four modes:
`(1, 0)` runs `W` forward, `(0, 1)` runs it in the adjoint direction, and the two equal-bit modes
disable it in either direction. -/
theorem modeOp_execOp_cases {R : Type*} [Fintype R] [DecidableEq R] (W : Op R) :
    modeOp W fwdMode = execOp W false true ∧ modeOp W adjMode = execOp W true true ∧
      modeOp W offMode = execOp W false false ∧ modeOp W (fun _ => true) = execOp W true false ∧
      execOp W false true = W ∧ execOp W true true = Wᴴ ∧ execOp W false false = 1 ∧
      execOp W true false = 1 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    first
    | (rw [modeOp_eq_execOp]; simp [fwdMode, adjMode, offMode])
    | simp [execOp]

/-- The phase gate `S = diag(1, i)` on one persistent qubit: not Hermitian, so its forward and
adjoint modes differ. -/
noncomputable def sPh : Op (Fin 1) := Matrix.diagonal fun s => if s 0 then Complex.I else 1

/-- **The three kinds of mode of a call of `S`** on the persistent value `1`, for every value of
the labels, the resources, the scratch and the other spectators: `i` forward, `−i` in the adjoint
mode, `1` in both disabled modes. -/
theorem callOp_sPh (z : Bits (CallW Ro Li (Fin 1) nb w Sc)) (hz : z (CallW.per 0) = true) :
    (z (CallW.md 0) = true → z (CallW.md 1) = false →
      (callOp (fun _ => sPh) : Op (CallW Ro Li (Fin 1) nb w Sc)) z z = Complex.I) ∧
    (z (CallW.md 0) = false → z (CallW.md 1) = true →
      (callOp (fun _ => sPh) : Op (CallW Ro Li (Fin 1) nb w Sc)) z z = -Complex.I) ∧
    (z (CallW.md 0) = z (CallW.md 1) →
      (callOp (fun _ => sPh) : Op (CallW Ro Li (Fin 1) nb w Sc)) z z = 1) := by
  have hA : AgreeOff CallW.per z z := fun _ _ => rfl
  have hs : (z ∘ CallW.per) 0 = true := hz
  refine ⟨fun h0 h1 => ?_, fun h0 h1 => ?_, fun h => ?_⟩
  · rw [callOp_apply, if_pos hA, md_fwd h0 h1, modeOp_fwd, sPh, Matrix.diagonal_apply_eq,
      if_pos hs]
  · rw [callOp_apply, if_pos hA, md_adj h0 h1, modeOp_adj, Matrix.conjTranspose_apply, sPh,
      Matrix.diagonal_apply_eq, if_pos hs, Complex.star_def, Complex.conj_I]
  · rw [callOp_apply_off _ _ _ h, if_pos rfl]

end CallModes

/-! ### Consumption of one slot while another remains pending -/

section TwoSlots

open Colour

variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-- **The second pending state survives the first consumer.** Let the first consumer take its
pending operator `S₀` to `O₀` on every input whose rows satisfy `Adm₀`. If a second pending
operator `S₁` changes only wires `U₁` that `Adm₀` does not read and commutes with `O₀`, then on
the product of the two pending operators the first consumer applies `O₀` and leaves `S₁` in
place: its output is the pending input of the second consumer. -/
theorem consume_keeps_pending (c₀ : Circ ι) (S₀ O₀ S₁ : Op ι) (Adm₀ : Bits ι → Prop)
    (U₁ : ι → Prop) (γ : List ℝ) (hS₁ : Supply.Pres S₁ U₁) (hA : Parity.Indep U₁ Adm₀)
    (hOS : Commute O₀ S₁) {Kc : Type*} [Fintype Kc] [DecidableEq Kc]
    (hrec : ∀ E' : Matrix (Bits ι) Kc ℂ, (∀ z k, E' z k ≠ 0 → Adm₀ z) →
      RecordsAre c₀ (S₀ * E') (O₀ * E') 1 γ)
    (E : Matrix (Bits ι) Kc ℂ) (hE : ∀ z k, E z k ≠ 0 → Adm₀ z) :
    RecordsAre c₀ (S₀ * (S₁ * E)) (S₁ * (O₀ * E)) 1 γ := by
  have h1 := hrec (S₁ * E) (Supply.supp_mul_of_pres hS₁ hA hE)
  refine h1.congr_out ?_
  rw [Matrix.mul_one, Matrix.mul_one, ← Matrix.mul_assoc, hOS.eq, Matrix.mul_assoc]

/-- **A chain of two consumers** (`records_chainX` on the list `[0, 1]`): the first member consumes
`S 0` and applies `O 0`, then the second consumes `S 1` and applies `O 1`, with the records
`teleWeights (2a)`. -/
theorem chain_two (c : Fin 2 → Circ ι) (S O : Fin 2 → Op ι) (Adm : Fin 2 → Bits ι → Prop)
    (U V : Fin 2 → ι → Prop) (a : ℕ)
    (hSU : ∀ i, Supply.Pres (S i) (U i)) (hOV : ∀ i, Supply.Pres (O i) (V i))
    (hSA : ∀ i, Parity.Indep (fun v => ∃ i', i' ≠ i ∧ U i' v) (Adm i))
    (hOA : ∀ i, Parity.Indep (fun v => ∃ i', i' ≠ i ∧ V i' v) (Adm i))
    (hOS : ∀ i i', i ≠ i' → Commute (O i) (S i'))
    {Kc : Type*} [Fintype Kc] [DecidableEq Kc]
    (hrec : ∀ i (E : Matrix (Bits ι) Kc ℂ), (∀ z k', E z k' ≠ 0 → Adm i z) →
      RecordsAre (c i) (S i * E) (O i * E) 1 (teleWeights a))
    (E : Matrix (Bits ι) Kc ℂ) (hE : ∀ z k, E z k ≠ 0 → Adm 0 z ∧ Adm 1 z) :
    RecordsAre ((c 0).seq ((c 1).seq Circ.stop)) (S 0 * (S 1 * E)) (O 1 * (O 0 * E)) 1
      (teleWeights (a * 2)) := by
  have h := records_chainX c S O Adm U V a hSU hOV hSA hOA hOS hrec [0, 1] (by decide) E
    (fun z k hz i hi => by
      fin_cases i
      · exact (hE z k hz).1
      · exact (hE z k hz).2)
  simpa [chainX, Matrix.mul_assoc] using h

/-! #### Two phase-state slots on ten wires

A one-bit label on wire `0`, its two indicators on wires `1, 2`, the load wire `3`, a shared data
register `(4, 5)` and the two resource registers `(6, 7)` (slot `A`) and `(8, 9)` (slot `B`),
each holding a pending phase state of a label-selected `2 × 2` matrix (`w = 1`). -/

/-- The label wire. -/
def slotLab : Fin 1 → Fin 10 := fun _ => 0
/-- The indicators of the label. -/
def slotInd : Bits (Fin 1) → Fin 10 := fun x => if x 0 then 2 else 1
/-- The load wire. -/
def slotLd : Fin 10 := 3
/-- The data register. -/
def slotDat : Fin (1 + 1) → Fin 10 := ![4, 5]
/-- The resource register of slot `A`. -/
def slotA : Fin (1 + 1) → Fin 10 := ![6, 7]
/-- The resource register of slot `B`. -/
def slotB : Fin (1 + 1) → Fin 10 := ![8, 9]

/-- The pending phase state of the label-selected matrix `Q` on the resource register `r`. -/
noncomputable def slotPend (r : Fin (1 + 1) → Fin 10)
    (Q : Bits (Fin 1) → Matrix (Fin (1 + 1)) (Fin (1 + 1)) (ZMod 2)) : Op (Fin 10) :=
  selQ slotLab r Q * Circ.listOp (Circ.hReg r)

lemma feedWires_slotA : FeedWires slotA slotDat slotLab := ⟨by decide, by decide, by decide⟩

lemma feedWires_slotB : FeedWires slotB slotDat slotLab := ⟨by decide, by decide, by decide⟩

/-- **Slot `A` is consumed while slot `B` remains pending**: on every input with clean resource
registers and correct indicators, the consumption of slot `A` applies the selected phase of its
matrix to the data and leaves the pending state of slot `B` unchanged, with the records
`teleWeights 1`. -/
theorem slotA_keeps_slotB (QA QB : Bits (Fin 1) → Matrix (Fin (1 + 1)) (Fin (1 + 1)) (ZMod 2))
    {Kc : Type*} [Fintype Kc] [DecidableEq Kc] (E : Matrix (Bits (Fin 10)) Kc ℂ)
    (hE : ∀ z k, E z k ≠ 0 →
      z ∘ slotA = bzero ∧ z ∘ slotB = bzero ∧ GoodInd slotLab slotInd slotLd z) :
    RecordsAre (Circ.feed slotA slotDat slotInd slotLd QA)
      (slotPend slotA QA * (slotPend slotB QB * E))
      (slotPend slotB QB * (selQ slotLab slotDat QA * E)) 1 (teleWeights 1) := by
  have hS : Supply.Pres (slotPend slotB QB) (fun v => ∃ i, slotB i = v) :=
    pres_mul' (pres_mono_id _ _) (pres_of_frame (Parity.frame_hReg slotB))
  have hA : Parity.Indep (fun v => ∃ i, slotB i = v)
      (fun z : Bits (Fin 10) => z ∘ slotA = bzero ∧ GoodInd slotLab slotInd slotLd z) := by
    intro z z' hzz
    have h : ∀ v : Fin 10, v.val < 8 → z v = z' v := fun v hv =>
      hzz v (by rintro ⟨i, rfl⟩; fin_cases i <;> simp [slotB] at hv)
    have e1 : z ∘ slotA = z' ∘ slotA := funext fun i => by
      fin_cases i <;> exact h _ (by decide)
    have e2 : z ∘ slotLab = z' ∘ slotLab := funext fun i => h _ (by simp [slotLab])
    have e3 : ∀ a, z (slotInd a) = z' (slotInd a) := fun a => h _ (by
      unfold slotInd; split_ifs <;> decide)
    have e4 : z slotLd = z' slotLd := h _ (by decide)
    simp only [GoodInd, e1, e2, e3, e4]
  have hC : Commute (selQ slotLab slotDat QA) (slotPend slotB QB) := by
    unfold slotPend
    refine Commute.mul_right (mono_id_mul_comm _ _) ?_
    refine mono_id_comm_hReg feedWires_slotB.hr _ fun z z' h => ?_
    have h' : ∀ v : Fin 10, v.val < 8 → z v = z' v := fun v hv =>
      h v (by rintro ⟨i, rfl⟩; fin_cases i <;> simp [slotB] at hv)
    have e1 : z ∘ slotLab = z' ∘ slotLab := funext fun i => h' _ (by simp [slotLab])
    have e2 : z ∘ slotDat = z' ∘ slotDat := funext fun i => by
      fin_cases i <;> exact h' _ (by decide)
    simp only [e1, e2]
  exact consume_keeps_pending _ _ _ _ _ _ _ hS hA hC
    (fun E' hE' => RecordsAre.feed feedWires_slotA (by decide) (by decide) QA hE') E
    (fun z k hz => ⟨(hE z k hz).1, (hE z k hz).2.2⟩)

/-- **Both slots consumed in turn** (`RecordsAre.feed_two` at this layout): the data receive the
selected phase of slot `A`, then that of slot `B`, sharing the data register, the indicators and
the load wire; every one of the `2^4` records has amplitude `1/4`. -/
theorem slots_AB (QA QB : Bits (Fin 1) → Matrix (Fin (1 + 1)) (Fin (1 + 1)) (ZMod 2))
    {Kc : Type*} [Fintype Kc] [DecidableEq Kc] (E : Matrix (Bits (Fin 10)) Kc ℂ)
    (hE : ∀ z k, E z k ≠ 0 →
      z ∘ slotA = bzero ∧ z ∘ slotB = bzero ∧ GoodInd slotLab slotInd slotLd z) :
    RecordsAre ((Circ.feed slotA slotDat slotInd slotLd QA).seq
        (Circ.feed slotB slotDat slotInd slotLd QB))
      (slotPend slotA QA * (slotPend slotB QB * E))
      (selQ slotLab slotDat QB * (selQ slotLab slotDat QA * E)) 1 (teleWeights 2) :=
  RecordsAre.feed_two feedWires_slotA feedWires_slotB (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) QA QB hE

end TwoSlots

/-! ### The correction scalar -/

section CorrScalar

/-- The `1 × 1` matrix `F = (1)`: its phase state is `|φ_F⟩ = ½ Σ_{a,b} (−1)^{ab} |a, b⟩`. -/
def F₁ : Matrix (Fin 1) (Fin 1) (ZMod 2) := fun _ _ => 1

/-- The outcome `s = (u, v) = (1, 1)`. -/
def s₁₁ : Bits (Fin (1 + 1)) := fun _ => true

/-- **The scalar bit is set**: `sᵀ Q s = uᵀ F v = 1` for every label. -/
theorem corrBit_s₁₁ {L : ℕ} (x : Bits (Fin L)) :
    Circ.corrBit (fun _ => Parity.blockQ F₁) s₁₁ x = true := by
  show decide (zquad (Parity.blockQ F₁) s₁₁ = 1) = true
  decide

/-- The mask `(Q + Qᵀ) s = (F v, Fᵀ u) = (1, 1)`. -/
theorem corrMask_s₁₁ {L : ℕ} (x : Bits (Fin L)) :
    Circ.corrMask (fun _ => Parity.blockQ F₁) s₁₁ x = fun _ => true := by
  show matVecBits (Parity.blockQ F₁ + (Parity.blockQ F₁)ᵀ) s₁₁ = fun _ => true
  decide

/-- **The correction word read from a table** (Eq. (221)): mask and scalar bit all set; the
scalar bit is the last of the `m + 1 = 3` bits. -/
theorem corrTab_s₁₁ {Lr Lc Li : ℕ} (a : Bits (Fin Lr)) (l : Bits (Fin Lc)) (b : Bits (Fin Li)) :
    Ext.corrTab (fun _ _ _ => Parity.blockQ F₁) s₁₁ a l b = fun _ => true := by
  show Fin.append (matVecBits (Parity.blockQ F₁ + (Parity.blockQ F₁)ᵀ) s₁₁)
    (fun _ => decide (zquad (Parity.blockQ F₁) s₁₁ = 1)) = fun _ => true
  decide

/-- The phase identity of the outcome `(1, 1)` over `𝔽₂`, for every data value `y`: the record
phase `q(y ⊕ s)`, the mask phase `⟨(Q + Qᵀ)s, y⟩` and the scalar `sᵀQs = 1` add up to `q(y)`, while
the record and mask phases alone miss it by one. -/
lemma zquad_s₁₁ (y : Bits (Fin (1 + 1))) :
    zquad (Parity.blockQ F₁) (bxor y s₁₁) +
        zdot (matVecBits (Parity.blockQ F₁ + (Parity.blockQ F₁)ᵀ) s₁₁) y + 1 =
      zquad (Parity.blockQ F₁) y ∧
    zquad (Parity.blockQ F₁) (bxor y s₁₁) +
        zdot (matVecBits (Parity.blockQ F₁ + (Parity.blockQ F₁)ᵀ) s₁₁) y =
      zquad (Parity.blockQ F₁) y + 1 := by
  revert y
  decide

variable {ι : Type} [Fintype ι] [DecidableEq ι] {L : ℕ}

/-- **The scalar bit is needed.** On the outcome `(1, 1)`, for every data value: the record phase
`(−1)^{q(y ⊕ s)}` times the full correction phase is `(−1)^{q(y)}`, while the mask alone leaves
the opposite sign. On zero data the whole correction is the scalar `−1`. -/
theorem corrPhase_s₁₁ (lab : Fin L → ι) (o : Fin (1 + 1) → ι) (z : Bits ι) :
    sgn (zquad (Parity.blockQ F₁) (bxor (z ∘ o) s₁₁)) *
        corrPhase lab o (fun _ => Parity.blockQ F₁) s₁₁ z = sgn (zquad (Parity.blockQ F₁) (z ∘ o)) ∧
    sgn (zquad (Parity.blockQ F₁) (bxor (z ∘ o) s₁₁)) *
        sgn (zdot (Circ.corrMask (fun _ => Parity.blockQ F₁) s₁₁ (z ∘ lab)) (z ∘ o)) =
      -sgn (zquad (Parity.blockQ F₁) (z ∘ o)) ∧
    (z ∘ o = bzero → corrPhase lab o (fun _ => Parity.blockQ F₁) s₁₁ z = -1) := by
  obtain ⟨h1, h2⟩ := zquad_s₁₁ (z ∘ o)
  have hb : bv (Circ.corrBit (fun _ => Parity.blockQ F₁) s₁₁ (z ∘ lab)) = 1 := by
    rw [corrBit_s₁₁]; rfl
  have hm : Circ.corrMask (fun _ => Parity.blockQ F₁) s₁₁ (z ∘ lab) =
      matVecBits (Parity.blockQ F₁ + (Parity.blockQ F₁)ᵀ) s₁₁ := rfl
  refine ⟨?_, ?_, fun h0 => ?_⟩
  · rw [corrPhase, hb, hm, ← mul_assoc, ← sgn_add, ← sgn_add, h1]
  · rw [hm, ← sgn_add, h2, sgn_add, sgn_one]
    ring
  · rw [corrPhase, hb, hm, h0]
    have : zdot (matVecBits (Parity.blockQ F₁ + (Parity.blockQ F₁)ᵀ) s₁₁) bzero = 0 := by decide
    rw [this, sgn_zero, sgn_one, one_mul]

/-- **The scalar bit in a word-register correction read under an external label** (Eq. (221),
`Ext.corrLoad`, `Ext.extCorr_valid`), for the matrix `blockQ F₁` at every label and every layout
of the read: on every input satisfying the read conditions with a clean word register, the loader
of the outcome `(1, 1)` writes `1` into the scalar wire `c₀`, and the correction word acts as a
diagonal phase that is `−1` wherever the data are zero. -/
theorem wordCorr_s₁₁ {Lr Lc Li : ℕ} (lab : Fin L → ι) (o : Fin (1 + 1) → ι)
    {yr : Fin Lr → ι} {yc : Fin Lc → ι} {yi : Fin Li → ι} {R : Bits (Fin Lr) → ι}
    {C : Bits (Fin Lc) → ι} {g : Bits (Fin Lr) × Bits (Fin Li) → ι}
    {wd : Bits (Fin Lc) × Fin (1 + 1 + 1) → ι} {aux : ι} {c : Fin (1 + 1) → ι} {c₀ : ι}
    (h : Ext.ReadOK g C wd aux (Fin.append c fun _ => c₀))
    (ho : ∀ k k', o k ≠ Fin.append c (fun _ : Fin 1 => c₀) k') :
    (∀ z, Ext.ReadGood yr yc yi R C g wd aux z → z c₀ = false →
      Circ.listFn (Ext.corrLoad (fun _ _ _ => Parity.blockQ F₁) g C wd aux c c₀ s₁₁) z c₀ =
        true) ∧
    ∃ θ : Bits ι → ℂ,
      Circ.listOp (Circ.wordCorr (Ext.corrLoad (fun _ _ _ => Parity.blockQ F₁) g C wd aux c c₀)
        c c₀ o s₁₁) = mono id θ ∧
      ∀ z, Ext.ReadGood yr yc yi R C g wd aux z → (∀ k, z (c k) = false) → z c₀ = false →
        z ∘ o = bzero → θ z = -1 := by
  refine ⟨fun z hz hc₀ => ?_, ?_⟩
  · have key := Ext.listFn_extRead_tg (T := Ext.corrTab (fun _ _ _ => Parity.blockQ F₁) s₁₁) h z
      hz (Fin.natAdd (1 + 1) 0)
    simp only [Fin.append_right] at key
    rw [Ext.corrLoad, key, hc₀, corrTab_s₁₁]
    rfl
  · obtain ⟨θ, hθ, hG⟩ := Ext.extCorr_valid (lab := lab) (o := o)
      (Qx := fun _ => Parity.blockQ F₁) (fun _ _ _ => Parity.blockQ F₁) (yr := yr) (yc := yc)
      (yi := yi) (R := R) (fun _ => rfl) h ho s₁₁
    refine ⟨θ, hθ, fun z hz hc hc₀ h0 => ?_⟩
    rw [hG z ⟨hz, hc, hc₀⟩]
    exact (corrPhase_s₁₁ lab o z).2.2 h0

end CorrScalar

/-! ### Arbitrary persistent inputs -/

section Persistent

open Level Colour Precision

variable {Ro : Type} [Fintype Ro] [DecidableEq Ro] {Li : ℕ} {CX : Type} [Fintype CX]
  [DecidableEq CX] {nb w : ℕ} {Sc : Type} [Fintype Sc] [DecidableEq Sc]

/-- The basis column of a basis state. -/
noncomputable def ket {α : Type*} [DecidableEq α] (a : α) : Matrix α Unit ℂ := bemb fun _ => a

lemma ket_eq_secE (z : Bits (CallW Ro Li CX nb w Sc)) :
    ket z = secE z * ket (z ∘ CallW.per) := by
  rw [ket, ket, secE, bemb_mul_bemb]
  congr 1
  funext u
  exact (extend_comp_self CallW.per_injective z).symm

/-- **A call on a basis input**: the column of the basis state `z` is the column `ψ = z ∘ per` of
the selected operator in the mode of `z`, placed in the sector of `z`. -/
theorem callOp_mul_ket (U : Bits (Ro ⊕ Fin Li) → Op CX) (z : Bits (CallW Ro Li CX nb w Sc)) :
    (callOp U : Op (CallW Ro Li CX nb w Sc)) * ket z =
      secE z * (modeOp (U (z ∘ Sum.inl)) (z ∘ CallW.md) * ket (z ∘ CallW.per)) := by
  rw [ket_eq_secE z, ← Matrix.mul_assoc, callOp_mul_secE, Matrix.mul_assoc]

/-- **A call on inputs with a fixed persistent value.** If every row of `E` carries the persistent
basis value `ψ` (labels, modes, resources, scratch and spectators arbitrary, in superposition),
then the output at a basis state `y` is the entry `(y_per, ψ)` of the selected operator of the
labels of `y` in the mode of `y`, times the input amplitude at `y` with its persistent value
replaced by `ψ`. -/
theorem callOp_mul_fixed (U : Bits (Ro ⊕ Fin Li) → Op CX) (ψ : Bits CX) {Kc : Type*}
    (E : Matrix (Bits (CallW Ro Li CX nb w Sc)) Kc ℂ)
    (hE : ∀ z k, E z k ≠ 0 → z ∘ CallW.per = ψ) :
    (callOp U : Op (CallW Ro Li CX nb w Sc)) * E = Matrix.of fun y k =>
      modeOp (U (y ∘ Sum.inl)) (y ∘ CallW.md) (y ∘ CallW.per) ψ *
        E (Function.extend CallW.per ψ y) k := by
  have hq : Function.Injective (CallW.per : CX → CallW Ro Li CX nb w Sc) := CallW.per_injective
  ext y k
  rw [Matrix.mul_apply, Matrix.of_apply, Finset.sum_eq_single (Function.extend CallW.per ψ y)]
  · have hA : AgreeOff CallW.per y (Function.extend CallW.per ψ y) :=
      fun v hv => (agreeOff_extend ψ y v hv).symm
    rw [callOp_apply, if_pos hA, extend_per_inl, extend_per_md, Function.extend_comp hq]
  · intro z _ hz
    by_cases hEz : E z k = 0
    · rw [hEz, mul_zero]
    · have hzψ := hE z k hEz
      rw [callOp_apply, if_neg, zero_mul]
      intro hA
      apply hz
      have h1 : AgreeOff CallW.per z y := fun v hv => (hA v hv).symm
      rw [(agreeOff_iff_eq_extend hq z y).1 h1, hzψ]
  · simp

end Persistent

section PersistentPlan

open Level Colour Precision

variable {l : ℕ} (P : Plan l) {F : Round.SeedFamily l} (hl : 4095 ≤ l)

/-- **The records of a call on inputs with a fixed persistent value**: for every input whose rows
satisfy the conditions of a call and carry the persistent basis value `ψ`, every record takes the
pending phase states to `γ_h` times the output of `callOp_mul_fixed`. -/
theorem callRec_fixed {h Lr Lc Li : ℕ} {Sc : Type} [Fintype Sc] [DecidableEq Sc]
    {desc : P.DescF (F := F) h Lr Lc Li} {c : Circ (P.CW h Lr Lc Li Sc)} {γ : List ℝ}
    (hc : P.CallRec hl desc c γ) (ψ : Bits (CXh l h)) {Kc : Type} [Fintype Kc] [DecidableEq Kc]
    (E : Matrix (Bits (P.CW h Lr Lc Li Sc)) Kc ℂ)
    (hE : ∀ z k, E z k ≠ 0 → (RoC.Good (z ∘ CallW.ro) ∧ (∀ b i, z (CallW.res b i) = false) ∧
      ∀ s, z (CallW.sc s) = false) ∧ z ∘ CallW.per = ψ) :
    RecordsAre c (pendAll (CallW.ro ∘ RoC.labO) CallW.res (P.callF hl desc) * E)
      (Matrix.of fun y k => modeOp (P.callUd hl desc (y ∘ Sum.inl)) (y ∘ CallW.md)
        (y ∘ CallW.per) ψ * E (Function.extend CallW.per ψ y) k) 1 γ := by
  have h := hc E fun z k hz => (hE z k hz).1
  rwa [callOp_mul_fixed _ ψ E fun z k hz => (hE z k hz).2] at h

/-- **The records of a call on a basis input with an arbitrary persistent value.** For every call
with the records `CallRec` and every basis state `z` of its wires whose read-only region satisfies
the read conditions, with clean resource registers and scratch, and with arbitrary labels, modes
and persistent value `ψ = z ∘ per`: every record takes the pending phase states on `|z⟩` to `γ_h`
times the column `ψ` of the selected operator in the mode of `z`, all other wires keeping their
values in `z`. -/
theorem callRec_ket {h Lr Lc Li : ℕ} {Sc : Type} [Fintype Sc] [DecidableEq Sc]
    {desc : P.DescF (F := F) h Lr Lc Li} {c : Circ (P.CW h Lr Lc Li Sc)} {γ : List ℝ}
    (hc : P.CallRec hl desc c γ) (z : Bits (P.CW h Lr Lc Li Sc))
    (hG : RoC.Good (z ∘ CallW.ro)) (hres : ∀ b i, z (CallW.res b i) = false)
    (hsc : ∀ s, z (CallW.sc s) = false) :
    RecordsAre c (pendAll (CallW.ro ∘ RoC.labO) CallW.res (P.callF hl desc) * ket z)
      (secE z * (modeOp (P.callUd hl desc (z ∘ Sum.inl)) (z ∘ CallW.md) * ket (z ∘ CallW.per)))
      1 γ := by
  have h := hc (ket z) (fun z' k hz' => by
    have hz : z' = z := by
      by_contra hne
      exact hz' (by simp [ket, hne])
    subst hz
    exact ⟨hG, hres, hsc⟩)
  rwa [callOp_mul_ket] at h

/-- **The leaf call on a basis input with an arbitrary persistent value** (`Plan.callRec_leafC`),
forward mode `(1, 0)`: every record takes the two pending lookup states on `|z⟩` to `γ_h` times
`U |ψ⟩` placed in the sector of `z`, where `U = decU hl 0` of the selected leaf string and
`ψ = z ∘ per` is arbitrary. -/
theorem leafC_ket_fwd {Lr Lc Li : ℕ} (desc : P.DescF (F := F) 0 Lr Lc Li)
    (z : Bits (P.CW 0 Lr Lc Li P.LfSc)) (hG : RoC.Good (z ∘ CallW.ro))
    (hres : ∀ b i, z (CallW.res b i) = false) (hsc : ∀ s, z (CallW.sc s) = false)
    (h0 : z (CallW.md 0) = true) (h1 : z (CallW.md 1) = false) :
    RecordsAre (P.leafC desc)
      (pendAll (CallW.ro ∘ RoC.labO) CallW.res (P.callF hl desc) * ket z)
      (secE z * (P.callUd hl desc (z ∘ Sum.inl) * ket (z ∘ CallW.per))) 1
      (teleWeights (P.A 0)) := by
  have h := callRec_ket P hl (P.callRec_leafC hl desc) z hG hres hsc
  rwa [md_fwd h0 h1, modeOp_fwd] at h

end PersistentPlan

section PersistentInv

open Level Colour Precision

variable {l : ℕ} (P : Plan l) (hl : 4095 ≤ l)

/-- **An invocation at height `h + 1` on a basis input with an arbitrary persistent value**
(`Level.callRec_invC`): every record takes the parent's packed phase state on `|z⟩` to `γ_h`
times the column `z ∘ per` of the selected program of height `h + 1` in the mode of `z`. -/
theorem invC_ket {h Lr Lc Li : ℕ} {Scc : Type} [Fintype Scc] [DecidableEq Scc] [Rk Scc]
    (hh : h ≤ P.top)
    (hhk : h ≤ Depth.kk l) (desc : P.DescF (F := Round.walshFam l) (h + 1) Lr Lc Li)
    (cs : Fin (2 ^ Round.hcL l h) → Circ (P.CW h Lr Lc (Lch P h Li) Scc))
    (hcs : ∀ i, P.CallRec hl (childDesc P hl h Lr Lc Li desc i) (cs i) (teleWeights (P.A h)))
    (z : Bits (IW P h Lr Lc Li Scc)) (hG : RoC.Good (z ∘ CallW.ro))
    (hres : ∀ b i, z (CallW.res b i) = false) (hsc : ∀ s, z (CallW.sc s) = false) :
    RecordsAre (invC P hl h Lr Lc Li Scc hh desc cs hcs
        (wordI P hl h hhk Lr Lc Li Scc desc 0) (wordI P hl h hhk Lr Lc Li Scc desc 1))
      (pendAll (CallW.ro ∘ RoC.labO) CallW.res (P.callF hl desc) * ket z)
      (secE z * (modeOp (P.callUd hl desc (z ∘ Sum.inl)) (z ∘ CallW.md) * ket (z ∘ CallW.per)))
      1 (teleWeights (P.A (h + 1))) :=
  callRec_ket P hl (callRec_invC P hl h Lr Lc Li Scc hh hhk desc cs hcs) z hG hres hsc

end PersistentInv

/-! ### Label lengths `L = 0` and `L = 3` at the root -/

section RootSplit

open Level Level.RtSel Round Depth

/-- The root split at `L = 0`: no row and no column bits. -/
lemma split_zero : 0 - 0 / 2 = 0 ∧ 0 / 2 = 0 := ⟨rfl, rfl⟩

/-- The root split at `L = 3`: two row bits (the first two) and one column bit (the last). -/
lemma split_three : 3 - 3 / 2 = 2 ∧ 3 / 2 = 1 := ⟨rfl, rfl⟩

/-- At `L = 0` there is one program: `labRt` selects it whatever the (empty) root label. -/
lemma labRt_zero {α : Type} (xs : Bits (Fin 0) → α) (y : Bits (Fin (0 - 0 / 2 + 0 / 2)))
    (x : Bits (Fin 0)) : labRt 0 xs y = xs x := by
  unfold labRt
  congr 1
  funext i
  exact i.elim0

/-- At `L = 3` the root label `(row, column)` is the label itself: the row is its first two bits
and the column its last bit. -/
lemma labRt_three {α : Type} (xs : Bits (Fin 3) → α) (y : Bits (Fin 3)) :
    labRt 3 xs (Fin.append (fun k : Fin 2 => y (Fin.castAdd 1 k))
      fun k : Fin 1 => y (Fin.natAdd 2 k)) = xs y := by
  unfold labRt
  congr 1
  funext i
  fin_cases i <;> rfl

/-- **The programs of the root call at `L = 3`**: the root call's outer label is the row (the
first two bits of the label) and the column (its last bit), with an empty internal label. -/
lemma rootDesc_three {l : ℕ} (P : Plan l) {F : SeedFamily l} {h : ℕ}
    (xs : Bits (Fin 3) → FDesc F h) (y : Bits (Fin 3)) (i : Bits (Fin 0))
    (v : Bits (Fin (P.Lin h))) :
    rootDesc P h (3 - 3 / 2) (3 / 2) (labRt 3 xs) (fun k : Fin 2 => y (Fin.castAdd 1 k))
      (fun k : Fin 1 => y (Fin.natAdd 2 k)) i v = xs y :=
  labRt_three xs y

/-- **The root overheads at `L = 0`**: `4w` Toffolis, `2w + 1` wires and
`19w + 7 + 9w²/log₂(2 + w)` operations. -/
lemma ov_zero (w : ℕ) :
    ovT (0 - 0 / 2) (0 / 2) w = 4 * w ∧ ovW (0 - 0 / 2) (0 / 2) w = 2 * w + 1 ∧
      ovO (0 - 0 / 2) (0 / 2) w = 19 * (w : ℝ) + 7 + 9 * ((w : ℝ) * w / Real.logb 2 (2 + w)) := by
  refine ⟨?_, ?_, ?_⟩
  · simp only [ovT]; norm_num; ring
  · simp only [ovW]; norm_num; ring
  · simp only [ovO, ovW]; norm_num; ring

/-- **The root overheads at `L = 3`** (`L_r = 2`, `L_c = 1`): `12w + 8` Toffolis, `6w + 1`
wires and `42w + 29 + 72w²/log₂(2 + 2w)` operations. -/
lemma ov_three (w : ℕ) :
    ovT (3 - 3 / 2) (3 / 2) w = 12 * w + 8 ∧ ovW (3 - 3 / 2) (3 / 2) w = 6 * w + 1 ∧
      ovO (3 - 3 / 2) (3 / 2) w =
        42 * (w : ℝ) + 29 + 72 * ((w : ℝ) * w / Real.logb 2 (2 + 2 * w)) := by
  refine ⟨?_, ?_, ?_⟩
  · simp only [ovT]; norm_num; ring
  · simp only [ovW]; norm_num; ring
  · simp only [ovO, ovW]; norm_num; ring

/-- **The root circuit at `L_r = 2`, `L_c = 1`** (`rootSel_spec`): for a root call at height `h`
with one resource register, the legalised root circuit is elementary, implements the coherent
selection with modes of the programs `xs`, and has at most `12w + 8` Toffolis and exactly
`6w + 1` wires beyond those of the call, for `w = wid h`. -/
theorem rootSel_L3 {l : ℕ} (P : Plan l) {F : SeedFamily l} (hl : 4095 ≤ l) (h : ℕ) (Sc : Type)
    [Fintype Sc] [DecidableEq Sc] (hnb : nbOf h = 1) (xs : Bits (Fin (2 + 1)) → FDesc F h)
    (c : Circ (P.CW h 2 1 0 Sc)) {γ : List ℝ} (hcT : c.NoT) (hγ : Weights γ 1)
    (hc : P.CallRec hl (rootDesc P h 2 1 xs) c γ) :
    (rootSel P hl h 2 1 Sc (rootDesc P h 2 1 xs) c).Elem ∧
      Implements (rootSel P hl h 2 1 Sc (rootDesc P h 2 1 xs) c)
        (cleanEmb (PW l h (2 + 1)) (Fin (Fintype.card (TW P h 2 1 Sc))))
        (modeSelect fun y => decU hl h (xs y)) ∧
      (rootSel P hl h 2 1 Sc (rootDesc P h 2 1 xs) c).tofCount ≤
        c.tofCount + (12 * P.wid h + 8) ∧
      Fintype.card (PW l h (2 + 1) ⊕ Fin (Fintype.card (TW P h 2 1 Sc))) =
        Fintype.card (P.CW h 2 1 0 Sc) + (6 * P.wid h + 1) := by
  obtain ⟨h1, h2, h3, -, h5⟩ := rootSel_spec P hl h 2 1 Sc hnb xs c hcT hγ hc
  refine ⟨h1, h2, ?_, ?_⟩
  · have e : c.tofCount + 2 * ((2 ^ 2 - 1) + (2 ^ 1 - 1)) + 2 * (2 ^ 2 * P.wid h + 2 ^ 1 * P.wid h)
        = c.tofCount + (12 * P.wid h + 8) := by norm_num; ring
    rw [← e]
    exact h3
  · rw [h5]
    norm_num
    ring

variable (F : ∀ l, SeedFamily l) (hS : ∀ l (hl : 4095 ≤ l), AbsSupply (F l) hl)

/-- **The root at `L = 0`** (`select_of_levelOK`): one program, no row or column bits; the
selection with modes of the single program with `4w` Toffolis, `2w + 1` wires and
`19w + 7 + 9w²/log₂(2 + w)` operations beyond those of the root call, for the root width
`w = wid (kk |D| + 1)`. -/
theorem select_L0 (D : Type) [Fintype D] [DecidableEq D] (hl : 4095 ≤ Fintype.card D)
    (P : Plan (Fintype.card D)) (hK : P.LevelOK (F := F (Fintype.card D)) hl
      (kk (Fintype.card D) + 1)) (xs : Bits (Fin 0) → (finCore F hS).Desc D) :
    ∃ (Sc : Type) (_ : Fintype Sc) (_ : DecidableEq Sc)
      (c : Circ (P.CW (kk (Fintype.card D) + 1) 0 0 0 Sc)) (t : ℕ)
      (cs : Circ ((Fin 2 ⊕ (Fin 0 ⊕ (D ⊕ Fin ((finCore F hS).work (Fintype.card D))))) ⊕ Fin t)),
      cs.Elem ∧
      Implements cs
        (cleanEmb (Fin 2 ⊕ (Fin 0 ⊕ (D ⊕ Fin ((finCore F hS).work (Fintype.card D))))) (Fin t))
        (modeSelect fun y => (finCore F hS).unit (xs y)) ∧
      cs.tofCount ≤ c.tofCount + 4 * P.wid (kk (Fintype.card D) + 1) ∧
      Fintype.card ((Fin 2 ⊕ (Fin 0 ⊕ (D ⊕ Fin ((finCore F hS).work (Fintype.card D))))) ⊕
          Fin t) =
        Fintype.card (P.CW (kk (Fintype.card D) + 1) 0 0 0 Sc) +
          (2 * P.wid (kk (Fintype.card D) + 1) + 1) ∧
      ((t + cs.opCount : ℕ) : ℝ) ≤
        3 * (((Fintype.card (P.CW (kk (Fintype.card D) + 1) 0 0 0 Sc) + c.opCount : ℕ) : ℝ) +
          (19 * (P.wid (kk (Fintype.card D) + 1) : ℝ) + 7 +
            9 * ((P.wid (kk (Fintype.card D) + 1) : ℝ) * P.wid (kk (Fintype.card D) + 1) /
              Real.logb 2 (2 + P.wid (kk (Fintype.card D) + 1))))) := by
  obtain ⟨Sc, i1, i2, c, t, cs, hE, himp, hT, hW, hO⟩ := select_of_levelOK F hS D hl P hK 0 xs
  obtain ⟨eT, eW, eO⟩ := ov_zero (P.wid (kk (Fintype.card D) + 1))
  rw [eT] at hT
  rw [eW] at hW
  rw [eO] at hO
  exact ⟨Sc, i1, i2, c, t, cs, hE, himp, hT, hW, hO⟩

/-- **The root at `L = 3`** (`select_of_levelOK`, `L_r = 2`, `L_c = 1`): `12w + 8` Toffolis,
`6w + 1` wires and `42w + 29 + 72w²/log₂(2 + 2w)` operations beyond those of the root call. -/
theorem select_L3 (D : Type) [Fintype D] [DecidableEq D] (hl : 4095 ≤ Fintype.card D)
    (P : Plan (Fintype.card D)) (hK : P.LevelOK (F := F (Fintype.card D)) hl
      (kk (Fintype.card D) + 1)) (xs : Bits (Fin 3) → (finCore F hS).Desc D) :
    ∃ (Sc : Type) (_ : Fintype Sc) (_ : DecidableEq Sc)
      (c : Circ (P.CW (kk (Fintype.card D) + 1) 2 1 0 Sc)) (t : ℕ)
      (cs : Circ ((Fin 2 ⊕ (Fin 3 ⊕ (D ⊕ Fin ((finCore F hS).work (Fintype.card D))))) ⊕ Fin t)),
      cs.Elem ∧
      Implements cs
        (cleanEmb (Fin 2 ⊕ (Fin 3 ⊕ (D ⊕ Fin ((finCore F hS).work (Fintype.card D))))) (Fin t))
        (modeSelect fun y => (finCore F hS).unit (xs y)) ∧
      cs.tofCount ≤ c.tofCount + (12 * P.wid (kk (Fintype.card D) + 1) + 8) ∧
      Fintype.card ((Fin 2 ⊕ (Fin 3 ⊕ (D ⊕ Fin ((finCore F hS).work (Fintype.card D))))) ⊕
          Fin t) =
        Fintype.card (P.CW (kk (Fintype.card D) + 1) 2 1 0 Sc) +
          (6 * P.wid (kk (Fintype.card D) + 1) + 1) ∧
      ((t + cs.opCount : ℕ) : ℝ) ≤
        3 * (((Fintype.card (P.CW (kk (Fintype.card D) + 1) 2 1 0 Sc) + c.opCount : ℕ) : ℝ) +
          (42 * (P.wid (kk (Fintype.card D) + 1) : ℝ) + 29 +
            72 * ((P.wid (kk (Fintype.card D) + 1) : ℝ) * P.wid (kk (Fintype.card D) + 1) /
              Real.logb 2 (2 + 2 * P.wid (kk (Fintype.card D) + 1))))) := by
  obtain ⟨Sc, i1, i2, c, t, cs, hE, himp, hT, hW, hO⟩ := select_of_levelOK F hS D hl P hK 3 xs
  obtain ⟨eT, eW, eO⟩ := ov_three (P.wid (kk (Fintype.card D) + 1))
  rw [eT] at hT
  rw [eW] at hW
  rw [eO] at hO
  exact ⟨Sc, i1, i2, c, t, cs, hE, himp, hT, hW, hO⟩

end RootSplit

end Regression

end Graded
