import GradedSynthesis.Colour.Child

/-!
# The branch controls of one execution and the middle of the execution

The branch controls of one execution of the four-scale average (Section 4.3, Eq. (64)) are
computed by one Boolean program from the direction, the enable, the two coins and the four
selector wires: the common enable of the call of `Q_t`, the enables of the sector sign before
and after the call, the enable of the flag flip, and two phase bits (`i` and `-1`) that give the
branch phase `brPh`. The middle of the execution — the branch controls, the sector sign before
the call, the enabled child, the sector sign after the call, the flag flip, the two phases and
the uncomputation — is the logical middle `midT` on inputs with clean computed registers
(`mid_eq`).
-/

open Matrix

set_option linter.unusedSectionVars false
set_option synthInstance.maxSize 16384

namespace Graded

namespace Colour

open Prog Node Logical SelLeaf Micro.SLP

/-! ### The branch-control program -/

/-- **The branch controls** as a straight-line program on the direction, the enable, the two
coins and the four selector bits: the enable of the call, the sector-sign enables before and
after the call, the flag enable and the two phase bits. -/
def brGates (df : Bool) : List G :=
  [gAnd 1 2,
    gAnd 4 5,
    gAnd 6 7,
    gXor 6 7,
    ⟨6, 7, true, true, true, true⟩,
    gAndN 9 10,
    gAnd 9 12,
    gAnd 9 11,
    gAnd 15 7,
    ⟨13, 13, true, true, false, false⟩,
    gNOr 3 13,
    gAnd 8 18,
    gAnd 8 3,
    gAnd 20 15,
    ⟨0, 0, df, true, false, false⟩,
    gAnd 21 22,
    gAndN 21 22,
    gAnd 20 17,
    gNOr 3 14,
    gAnd 8 26,
    gAnd 27 22,
    gAnd 20 16,
    gXor 28 29]

lemma length_brGates (df : Bool) : (brGates df).length = 23 := rfl

/-- The scale predicates of `σOf` as Boolean functions of the selector. -/
lemma brGates_vals (df : Bool) (e : ℕ → Bool) :
    let V := val 8 (brGates df) e
    V 19 = (e 1 && e 2 && (!e 3 || (e 4 && e 5 && !(e 6 && e 7)))) ∧
    V 23 = (e 1 && e 2 && e 3 && (e 4 && e 5 && xor (e 6) (e 7)) && xor df (e 0)) ∧
    V 24 = (e 1 && e 2 && e 3 && (e 4 && e 5 && xor (e 6) (e 7)) && !xor df (e 0)) ∧
    V 25 = (e 1 && e 2 && e 3 && !(e 4 && e 5 && !(e 6 && e 7))) ∧
    V 27 = (e 1 && e 2 && (!e 3 || (e 4 && e 5 && (!e 6 && !e 7)))) ∧
    V 30 = xor ((e 1 && e 2 && (!e 3 || (e 4 && e 5 && (!e 6 && !e 7)))) && xor df (e 0))
      (e 1 && e 2 && e 3 && ((e 4 && e 5 && xor (e 6) (e 7)) && e 7)) := by
  intro V
  have hc : ConsC V 8 (brGates df) := consC_val 8 (brGates df) e
  have hin : ∀ i < 8, V i = e i := fun i hi => val_of_lt _ _ hi
  unfold brGates at hc
  obtain ⟨h8, hc⟩ := consC_cons.1 hc
  rw [evq_gAnd V (by norm_num) (by norm_num)] at h8
  obtain ⟨h9, hc⟩ := consC_cons.1 hc
  rw [evq_gAnd V (by norm_num) (by norm_num)] at h9
  obtain ⟨h10, hc⟩ := consC_cons.1 hc
  rw [evq_gAnd V (by norm_num) (by norm_num)] at h10
  obtain ⟨h11, hc⟩ := consC_cons.1 hc
  rw [evq_gXor V (by norm_num) (by norm_num)] at h11
  obtain ⟨h12, hc⟩ := consC_cons.1 hc
  rw [evq_two V (by norm_num) (by norm_num)] at h12
  simp only [BGate.eval] at h12
  obtain ⟨h13, hc⟩ := consC_cons.1 hc
  rw [evq_gAndN V (by norm_num) (by norm_num)] at h13
  obtain ⟨h14, hc⟩ := consC_cons.1 hc
  rw [evq_gAnd V (by norm_num) (by norm_num)] at h14
  obtain ⟨h15, hc⟩ := consC_cons.1 hc
  rw [evq_gAnd V (by norm_num) (by norm_num)] at h15
  obtain ⟨h16, hc⟩ := consC_cons.1 hc
  rw [evq_gAnd V (by norm_num) (by norm_num)] at h16
  obtain ⟨h17, hc⟩ := consC_cons.1 hc
  rw [evq_two V (by norm_num) (by norm_num)] at h17
  simp only [BGate.eval] at h17
  obtain ⟨h18, hc⟩ := consC_cons.1 hc
  rw [evq_gNOr V (by norm_num) (by norm_num)] at h18
  obtain ⟨h19, hc⟩ := consC_cons.1 hc
  rw [evq_gAnd V (by norm_num) (by norm_num)] at h19
  obtain ⟨h20, hc⟩ := consC_cons.1 hc
  rw [evq_gAnd V (by norm_num) (by norm_num)] at h20
  obtain ⟨h21, hc⟩ := consC_cons.1 hc
  rw [evq_gAnd V (by norm_num) (by norm_num)] at h21
  obtain ⟨h22, hc⟩ := consC_cons.1 hc
  rw [evq_two V (by norm_num) (by norm_num)] at h22
  simp only [BGate.eval] at h22
  obtain ⟨h23, hc⟩ := consC_cons.1 hc
  rw [evq_gAnd V (by norm_num) (by norm_num)] at h23
  obtain ⟨h24, hc⟩ := consC_cons.1 hc
  rw [evq_gAndN V (by norm_num) (by norm_num)] at h24
  obtain ⟨h25, hc⟩ := consC_cons.1 hc
  rw [evq_gAnd V (by norm_num) (by norm_num)] at h25
  obtain ⟨h26, hc⟩ := consC_cons.1 hc
  rw [evq_gNOr V (by norm_num) (by norm_num)] at h26
  obtain ⟨h27, hc⟩ := consC_cons.1 hc
  rw [evq_gAnd V (by norm_num) (by norm_num)] at h27
  obtain ⟨h28, hc⟩ := consC_cons.1 hc
  rw [evq_gAnd V (by norm_num) (by norm_num)] at h28
  obtain ⟨h29, hc⟩ := consC_cons.1 hc
  rw [evq_gAnd V (by norm_num) (by norm_num)] at h29
  obtain ⟨h30, hc⟩ := consC_cons.1 hc
  rw [evq_gXor V (by norm_num) (by norm_num)] at h30
  simp only [h30, h29, h28, h27, h26, h25, h24, h23, h22, h21, h20, h19, h18, h17, h16,
    h15, h14, h13, h12, h11, h10, h9, h8, hin 0 (by norm_num), hin 1 (by norm_num), hin 2 (by norm_num), hin 3 (by norm_num), hin 4 (by norm_num), hin 5 (by norm_num), hin 6 (by norm_num), hin 7 (by norm_num)]
  generalize e 0 = a0; generalize e 1 = a1; generalize e 2 = a2; generalize e 3 = a3
  generalize e 4 = a4; generalize e 5 = a5; generalize e 6 = a6; generalize e 7 = a7
  cases df <;> cases a0 <;> cases a1 <;> cases a2 <;> cases a3 <;> cases a4 <;> cases a5 <;>
    cases a6 <;> cases a7 <;> decide

/-- The outputs of the branch controls. -/
def brOut : Fin 6 → ℕ := ![19, 23, 24, 25, 27, 30]

/-- **The branch-control program.** -/
def brQ (df : Bool) : BProg (Fin 8) (brGates df).length (Fin 6) :=
  toBProg 8 (brGates df) brOut (fun o => by
    rw [length_brGates]
    fin_cases o <;> simp [brOut])

/-- The inputs of the branch controls in signal order: direction and enable, coins, selector. -/
def eIB : Fin 2 ⊕ (Fin 2 ⊕ Fin 4) ≃ Fin 8 :=
  (Equiv.sumCongr (Equiv.refl _) finSumFinEquiv).trans finSumFinEquiv

lemma extX_eIB (v : Bits (Fin 2 ⊕ (Fin 2 ⊕ Fin 4))) (c : Fin 2 ⊕ (Fin 2 ⊕ Fin 4)) :
    extX (v ∘ eIB.symm) (eIB c).val = v c := by
  unfold extX
  rw [dif_pos (eIB c).isLt]
  simp

/-- The branch controls as Boolean functions of the direction `a`, the enable `k`, the coins `b`
and the selector `s`. -/
def brSpec (df a k : Bool) (b : Bits (Fin 2)) (s : Bits (Fin 4)) : Fin 6 → Bool :=
  ![qEn (σOf s) k b, zEn (σOf s) k b && xor a df, zEn (σOf s) k b && !xor a df, fEn (σOf s) k b,
    k && b 0 && (!b 1 || decide (σOf s = 1)),
    xor ((k && b 0 && (!b 1 || decide (σOf s = 1))) && xor a df)
      (k && b 0 && b 1 && decide (σOf s = 2))]

lemma qEn_spec (s : Bits (Fin 4)) (k : Bool) (b : Bits (Fin 2)) :
    qEn (σOf s) k b = (k && b 0 && (!b 1 || (s 0 && s 1 && !(s 2 && s 3)))) := by
  unfold qEn σOf
  generalize s 0 = s0; generalize s 1 = s1; generalize s 2 = s2; generalize s 3 = s3
  generalize b 0 = b0; generalize b 1 = b1
  cases k <;> cases b0 <;> cases b1 <;> cases s0 <;> cases s1 <;> cases s2 <;> cases s3 <;> rfl

lemma zEn_spec (s : Bits (Fin 4)) (k : Bool) (b : Bits (Fin 2)) :
    zEn (σOf s) k b = (k && b 0 && b 1 && (s 0 && s 1 && xor (s 2) (s 3))) := by
  unfold zEn σOf
  generalize s 0 = s0; generalize s 1 = s1; generalize s 2 = s2; generalize s 3 = s3
  generalize b 0 = b0; generalize b 1 = b1
  cases k <;> cases b0 <;> cases b1 <;> cases s0 <;> cases s1 <;> cases s2 <;> cases s3 <;> rfl

lemma fEn_spec (s : Bits (Fin 4)) (k : Bool) (b : Bits (Fin 2)) :
    fEn (σOf s) k b = (k && b 0 && b 1 && !(s 0 && s 1 && !(s 2 && s 3))) := by
  unfold fEn σOf
  generalize s 0 = s0; generalize s 1 = s1; generalize s 2 = s2; generalize s 3 = s3
  generalize b 0 = b0; generalize b 1 = b1
  cases k <;> cases b0 <;> cases b1 <;> cases s0 <;> cases s1 <;> cases s2 <;> cases s3 <;> rfl

lemma σ1_spec (s : Bits (Fin 4)) :
    decide (σOf s = 1) = (s 0 && s 1 && (!s 2 && !s 3)) := by
  unfold σOf
  generalize s 0 = s0; generalize s 1 = s1; generalize s 2 = s2; generalize s 3 = s3
  cases s0 <;> cases s1 <;> cases s2 <;> cases s3 <;> rfl

lemma σ2_spec (s : Bits (Fin 4)) :
    decide (σOf s = 2) = ((s 0 && s 1 && xor (s 2) (s 3)) && s 3) := by
  unfold σOf
  generalize s 0 = s0; generalize s 1 = s1; generalize s 2 = s2; generalize s 3 = s3
  cases s0 <;> cases s1 <;> cases s2 <;> cases s3 <;> rfl

/-- **The branch controls on their inputs.** -/
theorem brQ_eval_inp (df : Bool) (v : Bits (Fin 2 ⊕ (Fin 2 ⊕ Fin 4))) (o : Fin 6) :
    (brQ df).eval (v ∘ eIB.symm) o =
      brSpec df (v (.inl 0)) (v (.inl 1)) (v ∘ Sum.inr ∘ Sum.inl) (v ∘ Sum.inr ∘ Sum.inr) o := by
  rw [brQ, toBProg_eval]
  obtain ⟨h19, h23, h24, h25, h27, h30⟩ := brGates_vals df (extX (v ∘ eIB.symm))
  have e : ∀ c, extX (v ∘ eIB.symm) (eIB c).val = v c := extX_eIB v
  have e0 : extX (v ∘ eIB.symm) 0 = v (.inl 0) := e (.inl 0)
  have e1 : extX (v ∘ eIB.symm) 1 = v (.inl 1) := e (.inl 1)
  have e2 : extX (v ∘ eIB.symm) 2 = v (.inr (.inl 0)) := e (.inr (.inl 0))
  have e3 : extX (v ∘ eIB.symm) 3 = v (.inr (.inl 1)) := e (.inr (.inl 1))
  have e4 : extX (v ∘ eIB.symm) 4 = v (.inr (.inr 0)) := e (.inr (.inr 0))
  have e5 : extX (v ∘ eIB.symm) 5 = v (.inr (.inr 1)) := e (.inr (.inr 1))
  have e6 : extX (v ∘ eIB.symm) 6 = v (.inr (.inr 2)) := e (.inr (.inr 2))
  have e7 : extX (v ∘ eIB.symm) 7 = v (.inr (.inr 3)) := e (.inr (.inr 3))
  simp only [e0, e1, e2, e3, e4, e5, e6, e7] at h19 h23 h24 h25 h27 h30
  unfold brSpec
  rw [qEn_spec, zEn_spec, fEn_spec, σ1_spec, σ2_spec]
  simp only [Function.comp_apply]
  generalize v (.inl 0) = a at h19 h23 h24 h25 h27 h30 ⊢
  generalize v (.inl 1) = k at h19 h23 h24 h25 h27 h30 ⊢
  generalize v (.inr (.inl 0)) = b0 at h19 h23 h24 h25 h27 h30 ⊢
  generalize v (.inr (.inl 1)) = b1 at h19 h23 h24 h25 h27 h30 ⊢
  generalize v (.inr (.inr 0)) = s0 at h19 h23 h24 h25 h27 h30 ⊢
  generalize v (.inr (.inr 1)) = s1 at h19 h23 h24 h25 h27 h30 ⊢
  generalize v (.inr (.inr 2)) = s2 at h19 h23 h24 h25 h27 h30 ⊢
  generalize v (.inr (.inr 3)) = s3 at h19 h23 h24 h25 h27 h30 ⊢
  fin_cases o
  · show val 8 (brGates df) _ 19 = _
    rw [h19]; rfl
  · show val 8 (brGates df) _ 23 = _
    rw [h23]; cases a <;> cases df <;> simp
  · show val 8 (brGates df) _ 24 = _
    rw [h24]; cases a <;> cases df <;> simp
  · show val 8 (brGates df) _ 25 = _
    rw [h25]; rfl
  · show val 8 (brGates df) _ 27 = _
    rw [h27]; rfl
  · show val 8 (brGates df) _ 30 = _
    rw [h30]; cases a <;> cases df <;> simp

/-- **The branch phase as two phase bits**: `i` on the bit `k ∧ b₀ ∧ (¬b₁ ∨ σ = 1)` and `-1` on
the bit `(that ∧ m) ⊕ (k ∧ b₀ ∧ b₁ ∧ σ = 2)`. -/
lemma brPh_spec (σ : Fin 4) (dm k : Bool) (b : Bits (Fin 2)) :
    brPh σ dm k b =
      (if (k && b 0 && (!b 1 || decide (σ = 1))) then Complex.I else 1) *
        (if xor ((k && b 0 && (!b 1 || decide (σ = 1))) && dm) (k && b 0 && b 1 && decide (σ = 2))
          then -1 else 1) := by
  unfold brPh
  generalize b 0 = b0; generalize b 1 = b1
  fin_cases σ <;> cases dm <;> cases k <;> cases b0 <;> cases b1 <;> simp [ph4]

/-! ### The middle of one execution -/

section Mid

variable {bexp m K L h j : ℕ} {C : Type} [Fintype C] [DecidableEq C] {n3 : ℕ}

section Defs

variable (bexp m K L h j C n3)

/-- The inputs of the branch controls: direction and enable, coins, selector. -/
def inpB : Fin 8 → CWr bexp m K L h j C 23 (2 * h) n3 :=
  (Sum.elim (mdC bexp m K L h j C 23 (2 * h) n3)
    (Sum.elim (coinC bexp m K L h j C 23 (2 * h) n3) (selC bexp m K L h j C 23 (2 * h) n3))) ∘
    eIB.symm

/-- The outputs and work wires of the branch controls. -/
def l1W (df : Bool) : Fin 6 ⊕ Fin (brGates df).length → CWr bexp m K L h j C 23 (2 * h) n3 :=
  fun v => l1C bexp m K L h j C 23 (2 * h) n3 (Sum.map id (finCongr (length_brGates df)) v)

/-- **The branch controls**, loaded into their register. -/
noncomputable def L1 (df : Bool) : List (Gate (CWr bexp m K L h j C 23 (2 * h) n3)) :=
  ploadC (inpB bexp m K L h j C n3) (l1W bexp m K L h j C n3 df) (brQ df)

/-- An output of the branch controls. -/
def outC (o : Fin 6) : CWr bexp m K L h j C 23 (2 * h) n3 := l1C bexp m K L h j C 23 (2 * h) n3 (.inl o)

/-- The sector sign before the call (adjoint direction). -/
def czA : List (Gate (CWr bexp m K L h j C 23 (2 * h) n3)) :=
  [Gate.cz (outC bexp m K L h j C n3 1) (gC bexp m K L h j C 23 (2 * h) n3)]

/-- The sector sign after the call (forward direction), the flag flip and the two phases. -/
def tailG : List (Gate (CWr bexp m K L h j C 23 (2 * h) n3)) :=
  [Gate.cz (outC bexp m K L h j C n3 2) (gC bexp m K L h j C 23 (2 * h) n3),
    Gate.cnot (outC bexp m K L h j C n3 3) (flagC bexp m K L h j C 23 (2 * h) n3),
    Gate.s (outC bexp m K L h j C n3 4), Gate.z (outC bexp m K L h j C n3 5)]

/-- **The gates of the middle before the call.** -/
noncomputable def preMid (df : Bool) (t : Fin h → Bool) :
    List (Gate (CWr bexp m K L h j C 23 (2 * h) n3)) :=
  L1 bexp m K L h j C n3 df ++ czA bexp m K L h j C n3 ++ childPre bexp m K L h j C 23 n3 t

/-- **The gates of the middle after the call.** -/
noncomputable def postMid (df : Bool) (t : Fin h → Bool) :
    List (Gate (CWr bexp m K L h j C 23 (2 * h) n3)) :=
  childPost bexp m K L h j C 23 n3 t ++ tailG bexp m K L h j C n3 ++
    (L1 bexp m K L h j C n3 df).reverse

end Defs

lemma inpB_l1_injective (df : Bool) :
    Function.Injective (Sum.elim (inpB bexp m K L h j C n3) (l1W bexp m K L h j C n3 df)) := by
  have hin : Function.Injective (inpB bexp m K L h j C n3) := by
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

lemma L1_classical (df : Bool) : ∀ g ∈ L1 bexp m K L h j C n3 df, Circ.Classical g :=
  ploadC_classical _ _ _

lemma L1_frame_inp (df : Bool) :
    Circ.Frame (L1 bexp m K L h j C n3 df)
      (fun w => ∃ u, Sum.elim (inpB bexp m K L h j C n3) (l1W bexp m K L h j C n3 df) u = w) :=
  ploadC_frame _ _ _

/-- The values of the branch controls on clean outputs. -/
lemma listFn_L1_out (df : Bool) (z : Bits (CWr bexp m K L h j C 23 (2 * h) n3))
    (hz : ∀ v, z (l1C bexp m K L h j C 23 (2 * h) n3 v) = false) (o : Fin 6) :
    Circ.listFn (L1 bexp m K L h j C n3 df) z (outC bexp m K L h j C n3 o) =
      brSpec df (z (mdC bexp m K L h j C 23 (2 * h) n3 0)) (enV bexp m K L h j C 23 (2 * h) n3 z)
        (coinV bexp m K L h j C 23 (2 * h) n3 z) (selV bexp m K L h j C 23 (2 * h) n3 z) o := by
  have e := ploadC_apply_out (inpB_l1_injective df) (brQ df) z (fun v => hz _) o
  have e2 : z ∘ inpB bexp m K L h j C n3 =
      (z ∘ Sum.elim (mdC bexp m K L h j C 23 (2 * h) n3)
        (Sum.elim (coinC bexp m K L h j C 23 (2 * h) n3) (selC bexp m K L h j C 23 (2 * h) n3))) ∘
        eIB.symm := rfl
  rw [e2, brQ_eval_inp] at e
  exact e

/-- Wires that the branch controls do not write keep their values. -/
lemma listFn_L1_off (df : Bool) (z : Bits (CWr bexp m K L h j C 23 (2 * h) n3))
    (hz : ∀ v, z (l1C bexp m K L h j C 23 (2 * h) n3 v) = false)
    (w : CWr bexp m K L h j C 23 (2 * h) n3) (hw : ∀ v, l1C bexp m K L h j C 23 (2 * h) n3 v ≠ w) :
    Circ.listFn (L1 bexp m K L h j C n3 df) z w = z w :=
  ploadC_apply_of_not_out (inpB_l1_injective df) (brQ df) z (fun _ => hz _) (fun _ => hw _)

end Mid

end Colour

end Graded
