import GradedSynthesis.Supply.SlotsAll

/-!
# The packed parent supplying any number of triples on one layout (Section 6.3)

The layout of `Supply/PackedCalls.lean` with `H` triples instead of two: `PCWA … H` holds the
supply's registers for `H` triples, the call label of `Lx + g + k` wires (the outer label, the
binary group register and the binary entry register), the `M` group indicators, the bank's own
wires, the parent register of `2Rw` qubits and the parent's correction workspace, and the wires
shared by the calls with their correction workspace. Triple `c` carries the lookup matrix of its
own table `tabs c` at the call label (`Supply.pGrpA`).

* `Supply.pSupA`: the decoders of the outer label, the group register and the entry register,
  the packed supply with the indicator-loaded correction, and the decoders reversed.
* `Supply.records_pSupA`: on inputs with clean routing work, stored registers, indicators,
  parent register, parent correction workspace and bank scratch, it takes the parent's pending
  state to the product, along any order of the `3H` slots, of the compact pending states of the
  triples, each read from the call label by its own table, with the records `teleWeights (R w)`
  of the single packed consumption.
-/

open Matrix

set_option linter.unusedSectionVars false
set_option synthInstance.maxSize 2048

namespace Graded

namespace Supply

open Parity Bank

/-! ### The layout -/

section Layout

variable (Lx g k M q bexp m K ah al Rb nA H : ℕ)

/-- **The wires of the packed parent with `H` triples and its calls.** -/
abbrev PCWA : Type :=
  RegNL q H (LeafCall.wd ah al K) ⊕ (Fin (Lx + g + k) ⊕ (Fin M ⊕
    (PkS q H (LeafCall.wd ah al K) Rb nA ⊕
      (Fin (Rb * LeafCall.wd ah al K + Rb * LeafCall.wd ah al K) ⊕
        ((Bits (Fin Lx) ⊕ Unit) ⊕ (ShW bexp m K ah al (CcP Lx g k) ⊕ (Fin 3 × OwnW ah al)))))))

instance : DecidableEq (PCWA Lx g k M q bexp m K ah al Rb nA H) :=
  @instDecidableEqSum _ _ inferInstance
    (@instDecidableEqSum _ _ inferInstance
      (@instDecidableEqSum _ _ inferInstance
        (@instDecidableEqSum _ _ inferInstance
          (@instDecidableEqSum _ _ inferInstance
            (@instDecidableEqSum _ _ inferInstance
              (@instDecidableEqSum _ _ inferInstance inferInstance))))))
instance : Fintype (PCWA Lx g k M q bexp m K ah al Rb nA H) :=
  @instFintypeSum _ _ inferInstance
    (@instFintypeSum _ _ inferInstance
      (@instFintypeSum _ _ inferInstance
        (@instFintypeSum _ _ inferInstance
          (@instFintypeSum _ _ inferInstance
            (@instFintypeSum _ _ inferInstance
              (@instFintypeSum _ _ inferInstance inferInstance))))))

/-- The call label: the outer label, then the binary group register, then the binary entry
register. -/
def cLA (i : Fin (Lx + g + k)) : PCWA Lx g k M q bexp m K ah al Rb nA H := .inr (.inl i)

/-- The binary group register. -/
def gBA (j : Fin g) : PCWA Lx g k M q bexp m K ah al Rb nA H :=
  cLA Lx g k M q bexp m K ah al Rb nA H (Fin.castAdd k (Fin.natAdd Lx j))

/-- The binary entry register. -/
def eBA (j : Fin k) : PCWA Lx g k M q bexp m K ah al Rb nA H :=
  cLA Lx g k M q bexp m K ah al Rb nA H (Fin.natAdd (Lx + g) j)

/-- The group indicators. -/
def gIA (a : Fin M) : PCWA Lx g k M q bexp m K ah al Rb nA H := .inr (.inr (.inl a))

/-- The placement of the supply's registers: the outer label on the first wires of the call
label, the group indicators after it. -/
def qEA : Reg (Lx + M) q H (LeafCall.wd ah al K) → PCWA Lx g k M q bexp m K ah al Rb nA H
  | .inl i => Fin.addCases (motive := fun _ => PCWA Lx g k M q bexp m K ah al Rb nA H)
      (fun j => cLA Lx g k M q bexp m K ah al Rb nA H (Fin.castAdd k (Fin.castAdd g j)))
      (fun a => gIA Lx g k M q bexp m K ah al Rb nA H a) i
  | .inr r => .inl r

lemma qE_castAddA (j : Fin Lx) :
    qEA Lx g k M q bexp m K ah al Rb nA H (.inl (Fin.castAdd M j)) =
      cLA Lx g k M q bexp m K ah al Rb nA H (Fin.castAdd k (Fin.castAdd g j)) := by
  simp [qEA]

lemma qE_natAddA (a : Fin M) :
    qEA Lx g k M q bexp m K ah al Rb nA H (.inl (Fin.natAdd Lx a)) =
      gIA Lx g k M q bexp m K ah al Rb nA H a := by
  simp [qEA]

lemma qE_injectiveA : Function.Injective (qEA Lx g k M q bexp m K ah al Rb nA H) := by
  intro x y h
  rcases x with i | r <;> rcases y with i' | r'
  · induction i using Fin.addCases with
    | left j =>
      induction i' using Fin.addCases with
      | left j' =>
        rw [qE_castAddA, qE_castAddA] at h
        simp only [cLA, Sum.inr.injEq, Sum.inl.injEq] at h
        have := congrArg Fin.val h
        simp only [Fin.val_castAdd] at this
        rw [Fin.ext this]
      | right a' =>
        rw [qE_castAddA, qE_natAddA] at h
        simp [cLA, gIA] at h
    | right a =>
      induction i' using Fin.addCases with
      | left j' =>
        rw [qE_natAddA, qE_castAddA] at h
        simp [cLA, gIA] at h
      | right a' =>
        rw [qE_natAddA, qE_natAddA] at h
        simp only [gIA, Sum.inr.injEq, Sum.inl.injEq] at h
        rw [h]
  · induction i using Fin.addCases with
    | left j => rw [qE_castAddA] at h; simp [cLA, qEA] at h
    | right a => rw [qE_natAddA] at h; simp [gIA, qEA] at h
  · induction i' using Fin.addCases with
    | left j => rw [qE_castAddA] at h; simp [cLA, qEA] at h
    | right a => rw [qE_natAddA] at h; simp [gIA, qEA] at h
  · simpa [qEA] using h

/-- The supply's registers on the layout. -/
def pWA : Wires (PCWA Lx g k M q bexp m K ah al Rb nA H) (Lx + M) q H (LeafCall.wd ah al K) :=
  ⟨qEA Lx g k M q bexp m K ah al Rb nA H, qE_injectiveA Lx g k M q bexp m K ah al Rb nA H⟩

/-- **The placement of the bank**: event ports on the halves of the stored registers, group
indicators on the supply's group indicators, scratch on the bank's own wires. -/
def qFA : PkB M q H (LeafCall.wd ah al K) Rb nA → PCWA Lx g k M q bexp m K ah al Rb nA H
  | .portA e i => (pWA Lx g k M q bexp m K ah al Rb nA H).sW (evE q H e).1 (evE q H e).2
      (Fin.castAdd (LeafCall.wd ah al K) i)
  | .portB e i => (pWA Lx g k M q bexp m K ah al Rb nA H).sW (evE q H e).1 (evE q H e).2
      (Fin.natAdd (LeafCall.wd ah al K) i)
  | .ind a => gIA Lx g k M q bexp m K ah al Rb nA H a
  | .tA t i => .inr (.inr (.inr (.inl (.inl (t, i)))))
  | .tB t i => .inr (.inr (.inr (.inl (.inr (.inl (t, i))))))
  | .iL _ k' => k'.elim0
  | .iR _ k' => k'.elim0
  | .bL r i => .inr (.inr (.inr (.inl (.inr (.inr (.inl (r, i)))))))
  | .bR r i => .inr (.inr (.inr (.inl (.inr (.inr (.inr (.inl (r, i))))))))
  | .anc n => .inr (.inr (.inr (.inl (.inr (.inr (.inr (.inr n)))))))

/-- The parent register. -/
def pRA (i : Fin (Rb * LeafCall.wd ah al K + Rb * LeafCall.wd ah al K)) :
    PCWA Lx g k M q bexp m K ah al Rb nA H := .inr (.inr (.inr (.inr (.inl i))))

/-- The indicators of the outer label (the parent's corrections). -/
def pEA (a : Bits (Fin Lx)) : PCWA Lx g k M q bexp m K ah al Rb nA H :=
  .inr (.inr (.inr (.inr (.inr (.inl (.inl a))))))

/-- The load wire of the parent's corrections. -/
def pTA : PCWA Lx g k M q bexp m K ah al Rb nA H := .inr (.inr (.inr (.inr (.inr (.inl (.inr ()))))))

/-- The indicators of the call label, shared by the three calls. -/
def cEA (a : Bits (Fin (Lx + g + k))) : PCWA Lx g k M q bexp m K ah al Rb nA H :=
  .inr (.inr (.inr (.inr (.inr (.inr (.inl (.inr (.inr (.inr (.inl (.inl a)))))))))))

/-- The load wire of the calls' corrections. -/
def cTA : PCWA Lx g k M q bexp m K ah al Rb nA H :=
  .inr (.inr (.inr (.inr (.inr (.inr (.inl (.inr (.inr (.inr (.inl (.inr ())))))))))))

end Layout
/-! ### Wiring -/

section Wiring

variable {Lx g k M q bexp m K ah al Rb nA H : ℕ}

@[simp] lemma pW_eA : (pWA Lx g k M q bexp m K ah al Rb nA H).e = qEA Lx g k M q bexp m K ah al Rb nA H :=
  rfl

@[simp] lemma qE_inrA (r : RegNL q H (LeafCall.wd ah al K)) :
    qEA Lx g k M q bexp m K ah al Rb nA H (.inr r) = .inl r := rfl

@[simp] lemma pW_labXA (i : Fin Lx) :
    (pWA Lx g k M q bexp m K ah al Rb nA H).labX i =
      cLA Lx g k M q bexp m K ah al Rb nA H (Fin.castAdd k (Fin.castAdd g i)) :=
  qE_castAddA Lx g k M q bexp m K ah al Rb nA H i

@[simp] lemma pW_indGA (a : Fin M) :
    (pWA Lx g k M q bexp m K ah al Rb nA H).indG a = gIA Lx g k M q bexp m K ah al Rb nA H a :=
  qE_natAddA Lx g k M q bexp m K ah al Rb nA H a

lemma qE_casesA (x : Reg (Lx + M) q H (LeafCall.wd ah al K)) :
    (∃ r, qEA Lx g k M q bexp m K ah al Rb nA H x = .inl r) ∨
      (∃ i, qEA Lx g k M q bexp m K ah al Rb nA H x = cLA Lx g k M q bexp m K ah al Rb nA H i) ∨
      (∃ a, qEA Lx g k M q bexp m K ah al Rb nA H x = gIA Lx g k M q bexp m K ah al Rb nA H a) := by
  rcases x with i | r
  · induction i using Fin.addCases with
    | left j => exact Or.inr (Or.inl ⟨_, qE_castAddA Lx g k M q bexp m K ah al Rb nA H j⟩)
    | right a => exact Or.inr (Or.inr ⟨_, qE_natAddA Lx g k M q bexp m K ah al Rb nA H a⟩)
  · exact Or.inl ⟨r, rfl⟩

/-- A wire outside the supply's registers, the call label and the group indicators is not a wire
of the supply. -/
lemma ne_qEA {v : PCWA Lx g k M q bexp m K ah al Rb nA H} (h1 : ∀ r, v ≠ .inl r)
    (h2 : ∀ i, v ≠ cLA Lx g k M q bexp m K ah al Rb nA H i)
    (h3 : ∀ a, v ≠ gIA Lx g k M q bexp m K ah al Rb nA H a)
    (x : Reg (Lx + M) q H (LeafCall.wd ah al K)) : v ≠ qEA Lx g k M q bexp m K ah al Rb nA H x := by
  rcases qE_casesA x with ⟨r, hr⟩ | ⟨i, hi⟩ | ⟨a, ha⟩
  · rw [hr]; exact h1 r
  · rw [hi]; exact h2 i
  · rw [ha]; exact h3 a

lemma qF_injectiveA : Function.Injective (qFA Lx g k M q bexp m K ah al Rb nA H) := by
  intro x y hxy
  have hsW : ∀ {c c' : Fin H} {e e' : Enc q} {β β' : Fin (LeafCall.wd ah al K + LeafCall.wd ah al K)},
      (pWA Lx g k M q bexp m K ah al Rb nA H).sW c e β = (pWA Lx g k M q bexp m K ah al Rb nA H).sW c' e' β' →
        c = c' ∧ e = e' ∧ β = β' := fun h => (pWA Lx g k M q bexp m K ah al Rb nA H).sW_inj h
  cases x with
  | iL _ k' => exact k'.elim0
  | iR _ k' => exact k'.elim0
  | portA e i =>
    cases y with
    | iL _ k' => exact k'.elim0
    | iR _ k' => exact k'.elim0
    | portA e' i' =>
      obtain ⟨h1, h2, h3⟩ := hsW hxy
      obtain rfl := evE_inj h1 h2
      obtain rfl : i = i' := Fin.ext (by simpa using congrArg Fin.val h3)
      rfl
    | portB e' i' => exact absurd (hsW hxy).2.2 (castAdd_ne_natAdd _ _)
    | _ => simp [qFA, Wires.sW, gIA] at hxy
  | portB e i =>
    cases y with
    | iL _ k' => exact k'.elim0
    | iR _ k' => exact k'.elim0
    | portA e' i' => exact absurd (hsW hxy).2.2.symm (castAdd_ne_natAdd _ _)
    | portB e' i' =>
      obtain ⟨h1, h2, h3⟩ := hsW hxy
      obtain rfl := evE_inj h1 h2
      obtain rfl : i = i' := Fin.ext (by simpa using congrArg Fin.val h3)
      rfl
    | _ => simp [qFA, Wires.sW, gIA] at hxy
  | _ =>
    cases y with
    | iL _ k' => exact k'.elim0
    | iR _ k' => exact k'.elim0
    | _ => simp_all [qFA, Wires.sW, gIA]

/-- The bank's scratch avoids the supply's registers. -/
lemma qF_scrA (b : PkB M q H (LeafCall.wd ah al K) Rb nA) (hA : ∀ e i, b ≠ BatchW.portA e i)
    (hB : ∀ e i, b ≠ BatchW.portB e i) (hI : ∀ a, b ≠ BatchW.ind a)
    (x : Reg (Lx + M) q H (LeafCall.wd ah al K)) :
    qFA Lx g k M q bexp m K ah al Rb nA H b ≠ (pWA Lx g k M q bexp m K ah al Rb nA H).e x := by
  rw [pW_eA]
  cases b with
  | portA e i => exact absurd rfl (hA e i)
  | portB e i => exact absurd rfl (hB e i)
  | ind a => exact absurd rfl (hI a)
  | iL _ k' => exact k'.elim0
  | iR _ k' => exact k'.elim0
  | _ => exact ne_qEA (by simp [qFA]) (by simp [qFA, cLA]) (by simp [qFA, gIA]) x

lemma qF_ne_pRA (x : PkB M q H (LeafCall.wd ah al K) Rb nA)
    (i : Fin (Rb * LeafCall.wd ah al K + Rb * LeafCall.wd ah al K)) :
    qFA Lx g k M q bexp m K ah al Rb nA H x ≠ pRA Lx g k M q bexp m K ah al Rb nA H i := by
  cases x with
  | iL _ k' => exact k'.elim0
  | iR _ k' => exact k'.elim0
  | _ => simp [qFA, pRA, Wires.sW, gIA]

lemma qF_ne_pEA (x : PkB M q H (LeafCall.wd ah al K) Rb nA) (a : Bits (Fin Lx)) :
    qFA Lx g k M q bexp m K ah al Rb nA H x ≠ pEA Lx g k M q bexp m K ah al Rb nA H a := by
  cases x with
  | iL _ k' => exact k'.elim0
  | iR _ k' => exact k'.elim0
  | _ => simp [qFA, pEA, Wires.sW, gIA]

lemma qF_ne_pTA (x : PkB M q H (LeafCall.wd ah al K) Rb nA) :
    qFA Lx g k M q bexp m K ah al Rb nA H x ≠ pTA Lx g k M q bexp m K ah al Rb nA H := by
  cases x with
  | iL _ k' => exact k'.elim0
  | iR _ k' => exact k'.elim0
  | _ => simp [qFA, pTA, Wires.sW, gIA]

lemma qF_ne_cLA (x : PkB M q H (LeafCall.wd ah al K) Rb nA) (i : Fin (Lx + g + k)) :
    qFA Lx g k M q bexp m K ah al Rb nA H x ≠ cLA Lx g k M q bexp m K ah al Rb nA H i := by
  cases x with
  | iL _ k' => exact k'.elim0
  | iR _ k' => exact k'.elim0
  | _ => simp [qFA, cLA, Wires.sW, gIA]

lemma pR_outsideA :
    (pWA Lx g k M q bexp m K ah al Rb nA H).Outside (pRA Lx g k M q bexp m K ah al Rb nA H) := by
  intro i a
  simp [pRA]

/-- The wires of the consumption. -/
lemma qFeedWiresA :
    FeedWires (pRA Lx g k M q bexp m K ah al Rb nA H)
      (BatchW.bankReg (qFA Lx g k M q bexp m K ah al Rb nA H))
      (pWA Lx g k M q bexp m K ah al Rb nA H).labX :=
  { hr := fun i j h => by simpa [pRA] using h
    hro := fun i j h => by
      obtain ⟨x, hx⟩ := bankReg_mem (qFA Lx g k M q bexp m K ah al Rb nA H) j
      exact qF_ne_pRA x i (hx.symm.trans h.symm)
    hlr := fun i j => by simp [cLA, pRA] }

/-- The parent's correction condition reads only the outer label and its workspace. -/
lemma indep_goodInd_qFA : Indep (fun v => ∃ x, qFA Lx g k M q bexp m K ah al Rb nA H x = v)
    (GoodInd (pWA Lx g k M q bexp m K ah al Rb nA H).labX (pEA Lx g k M q bexp m K ah al Rb nA H)
      (pTA Lx g k M q bexp m K ah al Rb nA H)) := by
  intro z z' hzz
  have hl : z ∘ (pWA Lx g k M q bexp m K ah al Rb nA H).labX =
      z' ∘ (pWA Lx g k M q bexp m K ah al Rb nA H).labX :=
    funext fun i => hzz _ fun ⟨x, hx⟩ => by rw [pW_labXA] at hx; exact qF_ne_cLA x _ hx
  have he : ∀ a, z (pEA Lx g k M q bexp m K ah al Rb nA H a) =
      z' (pEA Lx g k M q bexp m K ah al Rb nA H a) :=
    fun a => hzz _ fun ⟨x, hx⟩ => qF_ne_pEA x a hx
  have ht : z (pTA Lx g k M q bexp m K ah al Rb nA H) = z' (pTA Lx g k M q bexp m K ah al Rb nA H) :=
    hzz _ fun ⟨x, hx⟩ => qF_ne_pTA x hx
  simp only [GoodInd, hl, he, ht]

lemma indep_goodInd_pOwnA : Indep (pWA Lx g k M q bexp m K ah al Rb nA H).Own
    (GoodInd (pWA Lx g k M q bexp m K ah al Rb nA H).labX (pEA Lx g k M q bexp m K ah al Rb nA H)
      (pTA Lx g k M q bexp m K ah al Rb nA H)) := by
  intro z z' hzz
  have hl : z ∘ (pWA Lx g k M q bexp m K ah al Rb nA H).labX =
      z' ∘ (pWA Lx g k M q bexp m K ah al Rb nA H).labX :=
    funext fun i => hzz _ fun ⟨a, ha⟩ => by simp [cLA] at ha
  have he : ∀ a, z (pEA Lx g k M q bexp m K ah al Rb nA H a) =
      z' (pEA Lx g k M q bexp m K ah al Rb nA H a) :=
    fun a => hzz _ fun ⟨b, hb⟩ => by simp [pEA] at hb
  have ht : z (pTA Lx g k M q bexp m K ah al Rb nA H) = z' (pTA Lx g k M q bexp m K ah al Rb nA H) :=
    hzz _ fun ⟨b, hb⟩ => by simp [pTA] at hb
  simp only [GoodInd, hl, he, ht]

lemma cE_injectiveA : Function.Injective (cEA Lx g k M q bexp m K ah al Rb nA H) := fun a b h => by
  simpa [cEA] using h

lemma pE_injectiveA : Function.Injective (pEA Lx g k M q bexp m K ah al Rb nA H) := fun a b h => by
  simpa [pEA] using h

end Wiring
/-! ### The data, the decoders and the circuit -/

section Circuit

variable {Lx g k M q bexp m K ah al Rb H : ℕ}

/-- **The group data of the `H` triples**: triple `c` carries the lookup matrix of its own table
`tabs c` at the call label. -/
noncomputable def pGrpA (tabs : Fin H → Bits (Fin (Lx + g + k)) → Bits (Fin ah) → Bits (Fin al) → Bits (Fin K))
    (encG : Bits (Fin g) ≃ Fin M) (enc : Bits (Fin k) ≃ Fin q × Fin q) :
    Bits (Fin Lx) → Fin M → Fin q × Fin q → Fin H →
      Matrix (Fin (LeafCall.wd ah al K)) (Fin (LeafCall.wd ah al K)) (ZMod 2) :=
  fun x a p c => pData (tabs c) encG enc x a p

variable (Lx g k M q bexp m K ah al Rb) in
lemma cL_appendA (nA H : ℕ) (z : Bits (PCWA Lx g k M q bexp m K ah al Rb nA H)) :
    z ∘ cLA Lx g k M q bexp m K ah al Rb nA H =
      Fin.append (Fin.append (z ∘ (pWA Lx g k M q bexp m K ah al Rb nA H).labX)
        (z ∘ gBA Lx g k M q bexp m K ah al Rb nA H)) (z ∘ eBA Lx g k M q bexp m K ah al Rb nA H) := by
  funext i
  induction i using Fin.addCases with
  | left j =>
    induction j using Fin.addCases with
    | left j => simp [Fin.append_left]
    | right j => simp [Fin.append_left, Fin.append_right, gBA]
  | right j => simp [Fin.append_right, eBA]

/-- **The label correspondence**: the matrix of the indicated group and entry is the lookup
matrix of the calls' table at the call label, on every input. -/
lemma pData_labelA {nA : ℕ}
    (tab : Bits (Fin (Lx + g + k)) → Bits (Fin ah) → Bits (Fin al) → Bits (Fin K))
    (encG : Bits (Fin g) ≃ Fin M) (enc : Bits (Fin k) ≃ Fin q × Fin q)
    (z : Bits (PCWA Lx g k M q bexp m K ah al Rb nA H)) :
    pData tab encG enc (z ∘ (pWA Lx g k M q bexp m K ah al Rb nA H).labX)
        (encG (z ∘ gBA Lx g k M q bexp m K ah al Rb nA H)) (enc (z ∘ eBA Lx g k M q bexp m K ah al Rb nA H)) =
      XorLk.Wires.lkF tab (z ∘ cLA Lx g k M q bexp m K ah al Rb nA H) := by
  rw [cL_appendA, pData, Equiv.symm_apply_apply, Equiv.symm_apply_apply]

variable (Lx g k M q bexp m K ah al Rb) in
/-- The decoders of the outer label (into the parent's correction indicators), of the binary
group register (into the group indicators) and of the binary entry register (into the entry
indicators). -/
def pDecSA (nA H : ℕ) (encG : Bits (Fin g) ≃ Fin M) (enc : Bits (Fin k) ≃ Fin q × Fin q) :
    List (Gate (PCWA Lx g k M q bexp m K ah al Rb nA H)) :=
  Circ.decoder Lx (pWA Lx g k M q bexp m K ah al Rb nA H).labX (pEA Lx g k M q bexp m K ah al Rb nA H) ++
    (Circ.decoder g (gBA Lx g k M q bexp m K ah al Rb nA H)
        ((pWA Lx g k M q bexp m K ah al Rb nA H).indG ∘ encG) ++
      Circ.decoder k (eBA Lx g k M q bexp m K ah al Rb nA H)
        ((pWA Lx g k M q bexp m K ah al Rb nA H).pI ∘ enc))

/-- The parent's correction, loaded from the indicators of the outer label. -/
noncomputable def pCorrA (tabs : Fin H → Bits (Fin (Lx + g + k)) → Bits (Fin ah) → Bits (Fin al) → Bits (Fin K))
    (encG : Bits (Fin g) ≃ Fin M) (enc : Bits (Fin k) ≃ Fin q × Fin q)
    (m' : Fin M → Fin (nEv q H) → Fin Rb × Fin Rb) (rt : Router Rb (nEv q H)) :
    Bits (Fin (Rb * LeafCall.wd ah al K + Rb * LeafCall.wd ah al K)) →
      List (Gate (PCWA Lx g k M q bexp m K ah al Rb (BatchW.ancN rt.k Rb) H)) :=
  Circ.feedCorr (pEA Lx g k M q bexp m K ah al Rb (BatchW.ancN rt.k Rb) H)
    (pTA Lx g k M q bexp m K ah al Rb (BatchW.ancN rt.k Rb) H)
    (BatchW.bankReg (qFA Lx g k M q bexp m K ah al Rb (BatchW.ancN rt.k Rb) H))
    (packedQ (wd_pos ah al K) (pGrpA tabs encG enc) m')

/-- **The packed supply**: the Hadamards on the `3H` slots and the supply with the packed
consumption of the parent. -/
noncomputable def pCoreA (tabs : Fin H → Bits (Fin (Lx + g + k)) → Bits (Fin ah) → Bits (Fin al) → Bits (Fin K))
    (encG : Bits (Fin g) ≃ Fin M) (enc : Bits (Fin k) ≃ Fin q × Fin q)
    (m' : Fin M → Fin (nEv q H) → Fin Rb × Fin Rb) (rt : Router Rb (nEv q H)) :
    Circ (PCWA Lx g k M q bexp m K ah al Rb (BatchW.ancN rt.k Rb) H) :=
  (Circ.ofList (pWA Lx g k M q bexp m K ah al Rb (BatchW.ancN rt.k Rb) H).hY).seq
    ((pWA Lx g k M q bexp m K ah al Rb (BatchW.ancN rt.k Rb) H).circ
      (packedFeed (oneTile (nEv q H) (LeafCall.wd ah al K) (wd_pos ah al K)) m' rt
        (qFA Lx g k M q bexp m K ah al Rb (BatchW.ancN rt.k Rb) H)
        (pRA Lx g k M q bexp m K ah al Rb (BatchW.ancN rt.k Rb) H) (pCorrA tabs encG enc m' rt)))

/-- **The compact packed supply**: the three decoders, the packed supply and the decoders
reversed. -/
noncomputable def pSupA (tabs : Fin H → Bits (Fin (Lx + g + k)) → Bits (Fin ah) → Bits (Fin al) → Bits (Fin K))
    (encG : Bits (Fin g) ≃ Fin M) (enc : Bits (Fin k) ≃ Fin q × Fin q)
    (m' : Fin M → Fin (nEv q H) → Fin Rb × Fin Rb) (rt : Router Rb (nEv q H)) :
    Circ (PCWA Lx g k M q bexp m K ah al Rb (BatchW.ancN rt.k Rb) H) :=
  (Circ.ofList (pDecSA Lx g k M q bexp m K ah al Rb (BatchW.ancN rt.k Rb) H encG enc)).seq
    ((pCoreA tabs encG enc m' rt).seq
      (Circ.ofList (pDecSA Lx g k M q bexp m K ah al Rb (BatchW.ancN rt.k Rb) H encG enc).reverse))

end Circuit
/-! ### The decoders of the compact supply -/

section DecS

variable {Lx g k M q bexp m K ah al Rb nA H : ℕ}

lemma pDecS_classicalA (encG : Bits (Fin g) ≃ Fin M) (enc : Bits (Fin k) ≃ Fin q × Fin q) :
    ∀ x ∈ pDecSA Lx g k M q bexp m K ah al Rb nA H encG enc, Circ.Classical x := by
  intro x hx
  simp only [pDecSA, List.mem_append] at hx
  rcases hx with hx | hx | hx <;> exact Circ.decoder_classical _ _ _ x hx

lemma pDecS_notA (encG : Bits (Fin g) ≃ Fin M) (enc : Bits (Fin k) ≃ Fin q × Fin q)
    (z : Bits (PCWA Lx g k M q bexp m K ah al Rb nA H)) (v : PCWA Lx g k M q bexp m K ah al Rb nA H)
    (h1 : ∀ a, pEA Lx g k M q bexp m K ah al Rb nA H a ≠ v)
    (h2 : ∀ a, gIA Lx g k M q bexp m K ah al Rb nA H a ≠ v)
    (h3 : ∀ p, (pWA Lx g k M q bexp m K ah al Rb nA H).pI p ≠ v) :
    Circ.listFn (pDecSA Lx g k M q bexp m K ah al Rb nA H encG enc) z v = z v := by
  simp only [pDecSA, Circ.listFn_append, Function.comp_apply]
  rw [listFn_decoder_of_not (e := (pWA Lx g k M q bexp m K ah al Rb nA H).pI ∘ enc) _ _ _
      fun s => h3 (enc s),
    listFn_decoder_of_not (e := (pWA Lx g k M q bexp m K ah al Rb nA H).indG ∘ encG) _ _ _
      fun t => by rw [Function.comp_apply, pW_indGA]; exact h2 _,
    listFn_decoder_of_not _ _ _ _ h1]

lemma pDecS_rev_notA (encG : Bits (Fin g) ≃ Fin M) (enc : Bits (Fin k) ≃ Fin q × Fin q)
    (z : Bits (PCWA Lx g k M q bexp m K ah al Rb nA H)) (v : PCWA Lx g k M q bexp m K ah al Rb nA H)
    (h1 : ∀ a, pEA Lx g k M q bexp m K ah al Rb nA H a ≠ v)
    (h2 : ∀ a, gIA Lx g k M q bexp m K ah al Rb nA H a ≠ v)
    (h3 : ∀ p, (pWA Lx g k M q bexp m K ah al Rb nA H).pI p ≠ v) :
    Circ.listFn (pDecSA Lx g k M q bexp m K ah al Rb nA H encG enc).reverse z v = z v := by
  simp only [pDecSA, List.reverse_append, Circ.listFn_append, Function.comp_apply]
  rw [listFn_decoder_rev_of_not _ _ _ _ h1,
    listFn_decoder_rev_of_not (e := (pWA Lx g k M q bexp m K ah al Rb nA H).indG ∘ encG) _ _ _
      fun t => by rw [Function.comp_apply, pW_indGA]; exact h2 _,
    listFn_decoder_rev_of_not (e := (pWA Lx g k M q bexp m K ah al Rb nA H).pI ∘ enc) _ _ _
      fun s => h3 (enc s)]

lemma pDecS_frameA (encG : Bits (Fin g) ≃ Fin M) (enc : Bits (Fin k) ≃ Fin q × Fin q) :
    Circ.Frame (pDecSA Lx g k M q bexp m K ah al Rb nA H encG enc)
      (fun v => (∃ i, cLA Lx g k M q bexp m K ah al Rb nA H i = v) ∨
        (∃ a, pEA Lx g k M q bexp m K ah al Rb nA H a = v) ∨
        (∃ a, gIA Lx g k M q bexp m K ah al Rb nA H a = v) ∨
        ∃ p, (pWA Lx g k M q bexp m K ah al Rb nA H).pI p = v) := by
  refine Circ.Frame.append ((Circ.decoder_frame _ _ _).mono ?_)
    (Circ.Frame.append ((Circ.decoder_frame _ _ _).mono ?_) ((Circ.decoder_frame _ _ _).mono ?_))
  · rintro v (⟨i, rfl⟩ | ⟨a, rfl⟩)
    · exact Or.inl ⟨_, (pW_labXA i).symm⟩
    · exact Or.inr (Or.inl ⟨a, rfl⟩)
  · rintro v (⟨i, rfl⟩ | ⟨a, rfl⟩)
    · exact Or.inl ⟨_, rfl⟩
    · exact Or.inr (Or.inr (Or.inl ⟨encG a, (pW_indGA _).symm⟩))
  · rintro v (⟨i, rfl⟩ | ⟨a, rfl⟩)
    · exact Or.inl ⟨_, rfl⟩
    · exact Or.inr (Or.inr (Or.inr ⟨enc a, rfl⟩))

/-- **The action of the three decoders** on inputs with clean indicators: the parent's
correction indicators of the outer label, and one-hot group and entry indicators at the encoded
group and entry; no other wire changes. -/
lemma pDecS_effectA (encG : Bits (Fin g) ≃ Fin M) (enc : Bits (Fin k) ≃ Fin q × Fin q)
    (z : Bits (PCWA Lx g k M q bexp m K ah al Rb nA H))
    (hp : ∀ p, z ((pWA Lx g k M q bexp m K ah al Rb nA H).pI p) = false)
    (hg : ∀ a, z (gIA Lx g k M q bexp m K ah al Rb nA H a) = false)
    (he : ∀ a, z (pEA Lx g k M q bexp m K ah al Rb nA H a) = false) :
    (∀ a, Circ.listFn (pDecSA Lx g k M q bexp m K ah al Rb nA H encG enc) z
        (pEA Lx g k M q bexp m K ah al Rb nA H a) =
          decide (z ∘ (pWA Lx g k M q bexp m K ah al Rb nA H).labX = a)) ∧
      (∀ i, Circ.listFn (pDecSA Lx g k M q bexp m K ah al Rb nA H encG enc) z
        (gIA Lx g k M q bexp m K ah al Rb nA H i) =
          decide (i = encG (z ∘ gBA Lx g k M q bexp m K ah al Rb nA H))) ∧
      (∀ p, Circ.listFn (pDecSA Lx g k M q bexp m K ah al Rb nA H encG enc) z
        ((pWA Lx g k M q bexp m K ah al Rb nA H).pI p) =
          decide (p = enc (z ∘ eBA Lx g k M q bexp m K ah al Rb nA H))) := by
  simp only [pDecSA, Circ.listFn_append, Function.comp_apply]
  set dO := Circ.decoder Lx (pWA Lx g k M q bexp m K ah al Rb nA H).labX
    (pEA Lx g k M q bexp m K ah al Rb nA H)
  set dG := Circ.decoder g (gBA Lx g k M q bexp m K ah al Rb nA H)
    ((pWA Lx g k M q bexp m K ah al Rb nA H).indG ∘ encG)
  set dE := Circ.decoder k (eBA Lx g k M q bexp m K ah al Rb nA H)
    ((pWA Lx g k M q bexp m K ah al Rb nA H).pI ∘ enc)
  -- the outer label
  obtain ⟨o1, o2⟩ := Circ.listFn_decoder Lx (pWA Lx g k M q bexp m K ah al Rb nA H).labX
    (pEA Lx g k M q bexp m K ah al Rb nA H) pE_injectiveA
    (fun i a => by rw [pW_labXA]; simp [cLA, pEA]) z he
  set z1 := Circ.listFn dO z
  have hz1g : ∀ t, z1 ((pWA Lx g k M q bexp m K ah al Rb nA H).indG t) = false := fun t => by
    rw [o2 _ fun a => by rw [pW_indGA]; simp [pEA, gIA], pW_indGA]
    exact hg t
  have hz1p : ∀ p, z1 ((pWA Lx g k M q bexp m K ah al Rb nA H).pI p) = false := fun p => by
    rw [o2 _ fun a => by simp [pEA, Wires.pI]]
    exact hp p
  have hz1gB : z1 ∘ gBA Lx g k M q bexp m K ah al Rb nA H = z ∘ gBA Lx g k M q bexp m K ah al Rb nA H :=
    funext fun i => o2 _ fun a => by simp [pEA, gBA, cLA]
  have hz1eB : z1 ∘ eBA Lx g k M q bexp m K ah al Rb nA H = z ∘ eBA Lx g k M q bexp m K ah al Rb nA H :=
    funext fun i => o2 _ fun a => by simp [pEA, eBA, cLA]
  -- the group
  obtain ⟨g1, g2⟩ := decoder_onehot_gen encG (gBA Lx g k M q bexp m K ah al Rb nA H)
    (pWA Lx g k M q bexp m K ah al Rb nA H).indG
    (fun a b h => by simpa [gIA] using h)
    (fun i t => by rw [pW_indGA]; simp [gBA, cLA, gIA]) z1 hz1g
  set z2 := Circ.listFn dG z1
  have hz2p : ∀ p, z2 ((pWA Lx g k M q bexp m K ah al Rb nA H).pI p) = false := fun p => by
    rw [g2 _ fun t => by rw [pW_indGA]; simp [gIA, Wires.pI]]
    exact hz1p p
  have hz2eB : z2 ∘ eBA Lx g k M q bexp m K ah al Rb nA H = z ∘ eBA Lx g k M q bexp m K ah al Rb nA H :=
    by rw [← hz1eB]; exact funext fun i => g2 _ fun t => by rw [pW_indGA]; simp [gIA, eBA, cLA]
  -- the entry
  obtain ⟨e1, e2⟩ := decoder_onehot_gen enc (eBA Lx g k M q bexp m K ah al Rb nA H)
    (pWA Lx g k M q bexp m K ah al Rb nA H).pI
    (fun p p' h => by simpa [Wires.pI] using (pWA Lx g k M q bexp m K ah al Rb nA H).inj h)
    (fun i p => by simp [eBA, cLA, Wires.pI]) z2 hz2p
  refine ⟨fun a => ?_, fun i => ?_, fun p => ?_⟩
  · rw [e2 _ fun p => by simp [pEA, Wires.pI], g2 _ fun t => by rw [pW_indGA]; simp [pEA, gIA]]
    exact o1 a
  · rw [e2 _ fun p => by simp [gIA, Wires.pI], ← pW_indGA, g1 i, hz1gB]
  · rw [e1 p, hz2eB]

end DecS

/-! ### The records of the compact packed supply -/

section RecSup

variable {Lx g k M q bexp m K ah al Rb H : ℕ}

/-- **The compact packed supply for `H` triples.** On inputs with clean routing work, stored
registers, entry and group indicators, parent register, parent correction workspace and bank
scratch, the decoders, the packed supply and the reversed decoders take the parent's pending state
to the product, along any order `l` of the `3H` slots, of the pending states of the indicated
group and entry, triple `c` read from the call label by its own table `tabs c`, with the records
`teleWeights (R w)` of the single packed consumption. -/
theorem records_pSupA
    (tabs : Fin H → Bits (Fin (Lx + g + k)) → Bits (Fin ah) → Bits (Fin al) → Bits (Fin K))
    (encG : Bits (Fin g) ≃ Fin M) (enc : Bits (Fin k) ≃ Fin q × Fin q)
    (m' : Fin M → Fin (nEv q H) → Fin Rb × Fin Rb) (hm : IsBank m') (rt : Router Rb (nEv q H))
    (hrt : BatchW.Tests m' rt) {l : List (Fin H × Fin 3)} (hl : l.Perm (Wires.allSlots H))
    {Kc : Type*} [Fintype Kc] [DecidableEq Kc]
    {E : Matrix (Bits (PCWA Lx g k M q bexp m K ah al Rb (BatchW.ancN rt.k Rb) H)) Kc ℂ}
    (hE : ∀ z k', E z k' ≠ 0 →
      (pWA Lx g k M q bexp m K ah al Rb (BatchW.ancN rt.k Rb) H).Clean z ∧
        (∀ p, z ((pWA Lx g k M q bexp m K ah al Rb (BatchW.ancN rt.k Rb) H).pI p) = false) ∧
        (∀ a, z (gIA Lx g k M q bexp m K ah al Rb (BatchW.ancN rt.k Rb) H a) = false) ∧
        z ∘ pRA Lx g k M q bexp m K ah al Rb (BatchW.ancN rt.k Rb) H = bzero ∧
        (∀ a, z (pEA Lx g k M q bexp m K ah al Rb (BatchW.ancN rt.k Rb) H a) = false) ∧
        z (pTA Lx g k M q bexp m K ah al Rb (BatchW.ancN rt.k Rb) H) = false ∧
        BatchW.Clean (z ∘ qFA Lx g k M q bexp m K ah al Rb (BatchW.ancN rt.k Rb) H)) :
    RecordsAre (pSupA tabs encG enc m' rt)
      (selQ (pWA Lx g k M q bexp m K ah al Rb (BatchW.ancN rt.k Rb) H).labX
          (pRA Lx g k M q bexp m K ah al Rb (BatchW.ancN rt.k Rb) H)
          (packedQ (wd_pos ah al K) (pGrpA tabs encG enc) m') *
        Circ.listOp (Circ.hReg (pRA Lx g k M q bexp m K ah al Rb (BatchW.ancN rt.k Rb) H)) * E)
      ((l.map fun cd => (pWA Lx g k M q bexp m K ah al Rb (BatchW.ancN rt.k Rb) H).pendC
          (XorLk.Wires.lkF (tabs cd.1)) (cLA Lx g k M q bexp m K ah al Rb (BatchW.ancN rt.k Rb) H) cd).prod * E)
      1 (teleWeights (Rb * LeafCall.wd ah al K)) := by
  have hot : ∀ j, BatchW.bankReg (qFA Lx g k M q bexp m K ah al Rb (BatchW.ancN rt.k Rb) H) j ≠
      pTA Lx g k M q bexp m K ah al Rb (BatchW.ancN rt.k Rb) H := fun j => by
    obtain ⟨x, hx⟩ := bankReg_mem (qFA Lx g k M q bexp m K ah al Rb (BatchW.ancN rt.k Rb) H) j
    rw [hx]
    exact qF_ne_pTA x
  have het : ∀ a, pEA Lx g k M q bexp m K ah al Rb (BatchW.ancN rt.k Rb) H a ≠
      pTA Lx g k M q bexp m K ah al Rb (BatchW.ancN rt.k Rb) H := fun a => by simp [pEA, pTA]
  have hb : ∀ i c d β, cLA Lx g k M q bexp m K ah al Rb (BatchW.ancN rt.k Rb) H i ≠
      (pWA Lx g k M q bexp m K ah al Rb (BatchW.ancN rt.k Rb) H).yW c d β := fun i c d β => by
    simp [cLA, Wires.yW]
  -- the packed supply on decoded inputs
  have hcore : ∀ E' : Matrix (Bits (PCWA Lx g k M q bexp m K ah al Rb (BatchW.ancN rt.k Rb) H)) Kc ℂ,
      (∀ z k', E' z k' ≠ 0 →
        ((pWA Lx g k M q bexp m K ah al Rb (BatchW.ancN rt.k Rb) H).Clean z ∧
            ∃ s, ∀ p, z ((pWA Lx g k M q bexp m K ah al Rb (BatchW.ancN rt.k Rb) H).pI p) =
              decide (p = s)) ∧
          z ∘ pRA Lx g k M q bexp m K ah al Rb (BatchW.ancN rt.k Rb) H = bzero ∧
          GoodInd (pWA Lx g k M q bexp m K ah al Rb (BatchW.ancN rt.k Rb) H).labX
            (pEA Lx g k M q bexp m K ah al Rb (BatchW.ancN rt.k Rb) H)
            (pTA Lx g k M q bexp m K ah al Rb (BatchW.ancN rt.k Rb) H) z ∧
          BatchW.Good (z ∘ qFA Lx g k M q bexp m K ah al Rb (BatchW.ancN rt.k Rb) H) ∧
          ∃ (a : Fin M) (s : Fin q × Fin q),
            (∀ i, z ((pWA Lx g k M q bexp m K ah al Rb (BatchW.ancN rt.k Rb) H).indG i) =
              decide (i = a)) ∧
            (∀ p, z ((pWA Lx g k M q bexp m K ah al Rb (BatchW.ancN rt.k Rb) H).pI p) =
              decide (p = s)) ∧
            ∀ c, pData (tabs c) encG enc
              (z ∘ (pWA Lx g k M q bexp m K ah al Rb (BatchW.ancN rt.k Rb) H).labX) a s =
                XorLk.Wires.lkF (tabs c) (z ∘ cLA Lx g k M q bexp m K ah al Rb (BatchW.ancN rt.k Rb) H)) →
      RecordsAre (pCoreA tabs encG enc m' rt)
        (selQ (pWA Lx g k M q bexp m K ah al Rb (BatchW.ancN rt.k Rb) H).labX
            (pRA Lx g k M q bexp m K ah al Rb (BatchW.ancN rt.k Rb) H)
            (packedQ (wd_pos ah al K) (pGrpA tabs encG enc) m') *
          Circ.listOp (Circ.hReg (pRA Lx g k M q bexp m K ah al Rb (BatchW.ancN rt.k Rb) H)) * E')
        ((l.map fun cd => (pWA Lx g k M q bexp m K ah al Rb (BatchW.ancN rt.k Rb) H).pendC
          (XorLk.Wires.lkF (tabs cd.1)) (cLA Lx g k M q bexp m K ah al Rb (BatchW.ancN rt.k Rb) H) cd).prod * E')
        1 (teleWeights (Rb * LeafCall.wd ah al K)) := by
    intro E' hE'
    have h := (pWA Lx g k M q bexp m K ah al Rb (BatchW.ancN rt.k Rb) H).records_states_packed
      (evE q H) (pGrpA tabs encG enc) (oneTile (nEv q H) (LeafCall.wd ah al K) (wd_pos ah al K)) m'
      hm rt hrt (wd_pos ah al K) qF_injectiveA (fun e i => rfl) (fun e i => rfl)
      (fun a => (pW_indGA a).symm) (fun b hA hB hI x => qF_scrA b hA hB hI x) qF_ne_pRA
      pR_outsideA qFeedWiresA (feedCorr_valid hot het) indep_goodInd_qFA indep_goodInd_pOwnA
      (fun z k' hz => ⟨(hE' z k' hz).1, (hE' z k' hz).2.1, (hE' z k' hz).2.2.1,
        (hE' z k' hz).2.2.2.1⟩)
    refine h.congr_out ?_
    rw [Matrix.mul_one, Matrix.mul_one]
    exact (pWA Lx g k M q bexp m K ah al Rb (BatchW.ancN rt.k Rb) H).packed_slots_on
      (fun x a p c => pData (tabs c) encG enc x a p) (fun c => XorLk.Wires.lkF (tabs c))
      (fun _ => cLA Lx g k M q bexp m K ah al Rb (BatchW.ancN rt.k Rb) H)
      (fun _ i c' d β => hb i c' d β) hl E' (fun z k' hz => (hE' z k' hz).2.2.2.2)
  -- the decoders commute with the parent's pending state
  have hcl := pDecS_classicalA (Lx := Lx) (g := g) (k := k) (M := M) (q := q) (bexp := bexp) (m := m)
    (K := K) (ah := ah) (al := al) (Rb := Rb) (nA := BatchW.ancN rt.k Rb) (H := H) encG enc
  have hPin : Circ.listOp (pDecSA Lx g k M q bexp m K ah al Rb (BatchW.ancN rt.k Rb) H encG enc) *
      (selQ (pWA Lx g k M q bexp m K ah al Rb (BatchW.ancN rt.k Rb) H).labX
          (pRA Lx g k M q bexp m K ah al Rb (BatchW.ancN rt.k Rb) H)
          (packedQ (wd_pos ah al K) (pGrpA tabs encG enc) m') *
        Circ.listOp (Circ.hReg (pRA Lx g k M q bexp m K ah al Rb (BatchW.ancN rt.k Rb) H))) =
      (selQ (pWA Lx g k M q bexp m K ah al Rb (BatchW.ancN rt.k Rb) H).labX
          (pRA Lx g k M q bexp m K ah al Rb (BatchW.ancN rt.k Rb) H)
          (packedQ (wd_pos ah al K) (pGrpA tabs encG enc) m') *
        Circ.listOp (Circ.hReg (pRA Lx g k M q bexp m K ah al Rb (BatchW.ancN rt.k Rb) H))) *
      Circ.listOp (pDecSA Lx g k M q bexp m K ah al Rb (BatchW.ancN rt.k Rb) H encG enc) := by
    have h1 : selQ (pWA Lx g k M q bexp m K ah al Rb (BatchW.ancN rt.k Rb) H).labX
        (pRA Lx g k M q bexp m K ah al Rb (BatchW.ancN rt.k Rb) H)
        (packedQ (wd_pos ah al K) (pGrpA tabs encG enc) m') *
        Circ.listOp (pDecSA Lx g k M q bexp m K ah al Rb (BatchW.ancN rt.k Rb) H encG enc) =
        Circ.listOp (pDecSA Lx g k M q bexp m K ah al Rb (BatchW.ancN rt.k Rb) H encG enc) *
          selQ (pWA Lx g k M q bexp m K ah al Rb (BatchW.ancN rt.k Rb) H).labX
            (pRA Lx g k M q bexp m K ah al Rb (BatchW.ancN rt.k Rb) H)
            (packedQ (wd_pos ah al K) (pGrpA tabs encG enc) m') := by
      unfold selQ
      apply comm_mono_id_classical hcl
      intro z
      have e1 : Circ.listFn (pDecSA Lx g k M q bexp m K ah al Rb (BatchW.ancN rt.k Rb) H encG enc) z ∘
          (pWA Lx g k M q bexp m K ah al Rb (BatchW.ancN rt.k Rb) H).labX =
          z ∘ (pWA Lx g k M q bexp m K ah al Rb (BatchW.ancN rt.k Rb) H).labX :=
        funext fun i => pDecS_notA encG enc z _ (fun a => by simp [pEA, cLA])
          (fun a => by simp [gIA, cLA]) (fun p => by simp [cLA, Wires.pI])
      have e2 : Circ.listFn (pDecSA Lx g k M q bexp m K ah al Rb (BatchW.ancN rt.k Rb) H encG enc) z ∘
          pRA Lx g k M q bexp m K ah al Rb (BatchW.ancN rt.k Rb) H =
          z ∘ pRA Lx g k M q bexp m K ah al Rb (BatchW.ancN rt.k Rb) H :=
        funext fun j => pDecS_notA encG enc z _ (fun a => by simp [pEA, pRA])
          (fun a => by simp [gIA, pRA]) (fun p => by simp [pRA, Wires.pI])
      simp only [e1, e2]
    have h2 : Circ.listOp (Circ.hReg (pRA Lx g k M q bexp m K ah al Rb (BatchW.ancN rt.k Rb) H)) *
        Circ.listOp (pDecSA Lx g k M q bexp m K ah al Rb (BatchW.ancN rt.k Rb) H encG enc) =
        Circ.listOp (pDecSA Lx g k M q bexp m K ah al Rb (BatchW.ancN rt.k Rb) H encG enc) *
          Circ.listOp (Circ.hReg (pRA Lx g k M q bexp m K ah al Rb (BatchW.ancN rt.k Rb) H)) :=
      listOp_comm_of_disjoint (frame_hReg _) (pDecS_frameA encG enc) fun v ⟨j, hj⟩ h => by
        subst hj
        rcases h with ⟨i, hi⟩ | ⟨a, ha⟩ | ⟨a, ha⟩ | ⟨p, hp⟩
        · simp [cLA, pRA] at hi
        · simp [pEA, pRA] at ha
        · simp [gIA, pRA] at ha
        · simp [pRA, Wires.pI] at hp
    rw [← Matrix.mul_assoc, ← h1, Matrix.mul_assoc, ← h2, ← Matrix.mul_assoc]
  -- the reversed decoders commute with the six compact pending states
  have hOut : Circ.listOp (pDecSA Lx g k M q bexp m K ah al Rb (BatchW.ancN rt.k Rb) H encG enc).reverse *
      (l.map fun cd => (pWA Lx g k M q bexp m K ah al Rb (BatchW.ancN rt.k Rb) H).pendC
          (XorLk.Wires.lkF (tabs cd.1)) (cLA Lx g k M q bexp m K ah al Rb (BatchW.ancN rt.k Rb) H) cd).prod =
      (l.map fun cd => (pWA Lx g k M q bexp m K ah al Rb (BatchW.ancN rt.k Rb) H).pendC
          (XorLk.Wires.lkF (tabs cd.1)) (cLA Lx g k M q bexp m K ah al Rb (BatchW.ancN rt.k Rb) H) cd).prod *
      Circ.listOp (pDecSA Lx g k M q bexp m K ah al Rb (BatchW.ancN rt.k Rb) H encG enc).reverse := by
    have hC : ∀ (gg : Bits (Fin (Lx + g + k)) →
        Matrix (Fin (LeafCall.wd ah al K)) (Fin (LeafCall.wd ah al K)) (ZMod 2)) (cd : Fin H × Fin 3),
        Commute (Circ.listOp (pDecSA Lx g k M q bexp m K ah al Rb (BatchW.ancN rt.k Rb) H encG enc).reverse)
          ((pWA Lx g k M q bexp m K ah al Rb (BatchW.ancN rt.k Rb) H).pendC gg
            (cLA Lx g k M q bexp m K ah al Rb (BatchW.ancN rt.k Rb) H) cd) := by
      intro gg cd
      unfold Wires.pendC
      refine Commute.mul_right ?_ ?_
      · unfold selQ
        refine (comm_mono_id_classical (Circ.classical_reverse hcl) fun z => ?_).symm
        have e1 : Circ.listFn (pDecSA Lx g k M q bexp m K ah al Rb (BatchW.ancN rt.k Rb) H encG enc).reverse
            z ∘ cLA Lx g k M q bexp m K ah al Rb (BatchW.ancN rt.k Rb) H =
            z ∘ cLA Lx g k M q bexp m K ah al Rb (BatchW.ancN rt.k Rb) H :=
          funext fun i => pDecS_rev_notA encG enc z _ (fun a => by simp [pEA, cLA])
            (fun a => by simp [gIA, cLA]) (fun p => by simp [cLA, Wires.pI])
        have e2 : Circ.listFn (pDecSA Lx g k M q bexp m K ah al Rb (BatchW.ancN rt.k Rb) H encG enc).reverse
            z ∘ (pWA Lx g k M q bexp m K ah al Rb (BatchW.ancN rt.k Rb) H).yW cd.1 cd.2 =
            z ∘ (pWA Lx g k M q bexp m K ah al Rb (BatchW.ancN rt.k Rb) H).yW cd.1 cd.2 :=
          funext fun β => pDecS_rev_notA encG enc z _ (fun a => by simp [pEA, Wires.yW])
            (fun a => by simp [gIA, Wires.yW]) (fun p => by simp [Wires.yW, Wires.pI])
        simp only [e1, e2]
      · exact listOp_comm_of_disjoint (fun x hx => pDecS_frameA encG enc x (List.mem_reverse.1 hx))
          (frame_hReg _) fun v h ⟨β, hβ⟩ => by
            subst hβ
            rcases h with ⟨i, hi⟩ | ⟨a, ha⟩ | ⟨a, ha⟩ | ⟨p, hp⟩
            · simp [cLA, Wires.yW] at hi
            · simp [pEA, Wires.yW] at ha
            · simp [gIA, Wires.yW] at ha
            · simp [Wires.yW, Wires.pI] at hp
    refine (Commute.list_prod_right _ _ fun y hy => ?_).eq
    obtain ⟨cd, -, rfl⟩ := List.mem_map.1 hy
    exact hC _ cd
  refine records_around hcl (pCoreA tabs encG enc m' rt) hPin hOut ?_ hcore hE
  -- the decoded rows
  rintro z ⟨hCl, hp0, hg0, hr0, he0, ht0, hbc⟩
  obtain ⟨d1, d2, d3⟩ := pDecS_effectA (nA := BatchW.ancN rt.k Rb) (H := H) encG enc z hp0 hg0 he0
  have hnot : ∀ v, (∀ a, pEA Lx g k M q bexp m K ah al Rb (BatchW.ancN rt.k Rb) H a ≠ v) →
      (∀ a, gIA Lx g k M q bexp m K ah al Rb (BatchW.ancN rt.k Rb) H a ≠ v) →
      (∀ p, (pWA Lx g k M q bexp m K ah al Rb (BatchW.ancN rt.k Rb) H).pI p ≠ v) →
      Circ.listFn (pDecSA Lx g k M q bexp m K ah al Rb (BatchW.ancN rt.k Rb) H encG enc) z v = z v :=
    fun v h1 h2 h3 => pDecS_notA encG enc z v h1 h2 h3
  have hW : ∀ r, Circ.listFn (pDecSA Lx g k M q bexp m K ah al Rb (BatchW.ancN rt.k Rb) H encG enc) z
      ((pWA Lx g k M q bexp m K ah al Rb (BatchW.ancN rt.k Rb) H).e (.inr (.inr r))) =
      z ((pWA Lx g k M q bexp m K ah al Rb (BatchW.ancN rt.k Rb) H).e (.inr (.inr r))) := fun r =>
    hnot _ (fun a => by simp [pEA]) (fun a => by simp [gIA]) (fun p => by simp [Wires.pI])
  have hlabX : Circ.listFn (pDecSA Lx g k M q bexp m K ah al Rb (BatchW.ancN rt.k Rb) H encG enc) z ∘
      (pWA Lx g k M q bexp m K ah al Rb (BatchW.ancN rt.k Rb) H).labX =
      z ∘ (pWA Lx g k M q bexp m K ah al Rb (BatchW.ancN rt.k Rb) H).labX :=
    funext fun i => hnot _ (fun a => by simp [pEA, cLA]) (fun a => by simp [gIA, cLA])
      (fun p => by simp [cLA, Wires.pI])
  have hgB : Circ.listFn (pDecSA Lx g k M q bexp m K ah al Rb (BatchW.ancN rt.k Rb) H encG enc) z ∘
      gBA Lx g k M q bexp m K ah al Rb (BatchW.ancN rt.k Rb) H =
      z ∘ gBA Lx g k M q bexp m K ah al Rb (BatchW.ancN rt.k Rb) H :=
    funext fun i => hnot _ (fun a => by simp [pEA, gBA, cLA]) (fun a => by simp [gIA, gBA, cLA])
      (fun p => by simp [gBA, cLA, Wires.pI])
  have heB : Circ.listFn (pDecSA Lx g k M q bexp m K ah al Rb (BatchW.ancN rt.k Rb) H encG enc) z ∘
      eBA Lx g k M q bexp m K ah al Rb (BatchW.ancN rt.k Rb) H =
      z ∘ eBA Lx g k M q bexp m K ah al Rb (BatchW.ancN rt.k Rb) H :=
    funext fun i => hnot _ (fun a => by simp [pEA, eBA, cLA]) (fun a => by simp [gIA, eBA, cLA])
      (fun p => by simp [eBA, cLA, Wires.pI])
  have hqF : ∀ b, (∀ a, b ≠ BatchW.ind a) →
      Circ.listFn (pDecSA Lx g k M q bexp m K ah al Rb (BatchW.ancN rt.k Rb) H encG enc) z
        (qFA Lx g k M q bexp m K ah al Rb (BatchW.ancN rt.k Rb) H b) =
      z (qFA Lx g k M q bexp m K ah al Rb (BatchW.ancN rt.k Rb) H b) := by
    intro b hb
    cases b with
    | ind a => exact absurd rfl (hb a)
    | iL _ k' => exact k'.elim0
    | iR _ k' => exact k'.elim0
    | _ =>
      exact hnot _ (fun a => by simp [qFA, pEA, Wires.sW])
        (fun a => by simp [qFA, gIA, Wires.sW]) (fun p => by simp [qFA, Wires.pI, Wires.sW])
  refine ⟨⟨?_, enc (z ∘ eBA Lx g k M q bexp m K ah al Rb (BatchW.ancN rt.k Rb) H), d3⟩, ?_,
    ⟨fun a => ?_, ?_⟩, ⟨?_, encG (z ∘ gBA Lx g k M q bexp m K ah al Rb (BatchW.ancN rt.k Rb) H),
      fun a' => ?_⟩, encG (z ∘ gBA Lx g k M q bexp m K ah al Rb (BatchW.ancN rt.k Rb) H),
    enc (z ∘ eBA Lx g k M q bexp m K ah al Rb (BatchW.ancN rt.k Rb) H), fun i => ?_, d3, ?_⟩
  · obtain ⟨c1, c2, c3, c4, c5⟩ := hCl
    exact ⟨fun a => (hW _).trans (c1 a), fun b => (hW _).trans (c2 b),
      fun p => (hW _).trans (c3 p), fun p => (hW _).trans (c4 p),
      fun c k' β => (hW _).trans (c5 c k' β)⟩
  · funext j
    rw [Function.comp_apply, hnot _ (fun a => by simp [pEA, pRA]) (fun a => by simp [gIA, pRA])
      (fun p => by simp [pRA, Wires.pI])]
    exact congrFun hr0 j
  · rw [d1 a, hlabX]
  · rw [hnot _ (fun a => by simp [pEA, pTA]) (fun a => by simp [gIA, pTA])
      (fun p => by simp [pTA, Wires.pI])]
    exact ht0
  · obtain ⟨b1, b2, b3, b4, b5, b6, b7⟩ := hbc
    refine ⟨fun t i => ?_, fun t i => ?_, fun t k' => k'.elim0, fun t k' => k'.elim0,
      fun r i => ?_, fun r i => ?_, fun n => ?_⟩
    · rw [Function.comp_apply, hqF _ fun a h => by cases h]; exact b1 t i
    · rw [Function.comp_apply, hqF _ fun a h => by cases h]; exact b2 t i
    · rw [Function.comp_apply, hqF _ fun a h => by cases h]; exact b5 r i
    · rw [Function.comp_apply, hqF _ fun a h => by cases h]; exact b6 r i
    · rw [Function.comp_apply, hqF _ fun a h => by cases h]; exact b7 n
  · show Circ.listFn (pDecSA Lx g k M q bexp m K ah al Rb (BatchW.ancN rt.k Rb) H encG enc) z
      (gIA Lx g k M q bexp m K ah al Rb (BatchW.ancN rt.k Rb) H a') = _
    exact d2 a'
  · rw [pW_indGA]
    exact d2 i
  · have hcL : Circ.listFn (pDecSA Lx g k M q bexp m K ah al Rb (BatchW.ancN rt.k Rb) H encG enc) z ∘
        cLA Lx g k M q bexp m K ah al Rb (BatchW.ancN rt.k Rb) H =
        z ∘ cLA Lx g k M q bexp m K ah al Rb (BatchW.ancN rt.k Rb) H :=
      funext fun i => hnot _ (fun a => by simp [pEA, cLA]) (fun a => by simp [gIA, cLA])
        (fun p => by simp [cLA, Wires.pI])
    rw [hlabX, hcL]
    exact fun c => pData_labelA (tabs c) encG enc z

end RecSup

end Supply

end Graded
