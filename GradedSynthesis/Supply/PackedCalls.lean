import GradedSynthesis.Supply.Terminal
import GradedSynthesis.Supply.PackedLayout

/-!
# The packed parent feeding three selected calls on one layout (Section 6.3)

The packed parent of `Supply.packed_endpoint` supplies the joint phase state of the indicated
group and entry; here its output is converted into the six pending states of two identical
triples on a compact label, and these are consumed directly by three selected leaf calls. No
second parent is allocated.

* `Supply.Wires.group_at`, `Supply.Wires.destPh_group_at`: on rows with one-hot group and entry
  indicators the destination phase of the group data is that of the indicated group and entry.
* `Supply.Wires.packed_six_on`: for two identical triples, the output of the packed supply equals
  the six pending states with the compact label, on rows where the indicated group and entry
  agree with the compact label.

The layout `PCW`: the supply's registers other than its label, the call label of `Lx + g + k`
wires (the outer label, the binary group register and the binary entry register), the `M` group
indicators, the bank's own wires, the parent register of `2Rw` qubits and the parent's correction
workspace, the wires shared by the three calls with their correction workspace, and the modes and
addresses of each call. The supply's label is the outer label followed by the group indicators.

* `Supply.records_pSup`: the decoders of the outer label, the group register and the entry
  register, the packed supply with the indicator-loaded correction, and the decoders reversed take
  the parent's pending state to the six compact pending states of the indicated group and entry,
  read from the calls' table at the call label, with the records `teleWeights (R w)`.
* `Supply.records_pFull`: fed straight to three selected calls with indicator-loaded lookup
  corrections, inside the decoder of the call label: the circuit applies `S₂ S₁ S₀` with the
  records `teleWeights (R w + 6w)`; the packed parent is charged once.
* `Supply.counts_pFull_gen`, `Supply.card_PCW`: Toffoli and operation counts and the number of
  wires.
* `Supply.packed_calls_endpoint`: at the layout `l`, one elementary circuit with these records,
  counts and wires, the calls applying the selected modes of `Round.decU hl 0`; the only
  hypotheses on the bank are `IsBank` and the routing tests.
-/

open Matrix

set_option linter.unusedSectionVars false
set_option synthInstance.maxSize 2048

namespace Graded

namespace Supply

open Parity Bank

/-! ### The destination phase on supported rows -/

namespace Wires

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {Lx M q H w : ℕ}

/-- The data of the indicated group, on rows with one-hot group indicators. -/
lemma group_at (W : Wires ι (Lx + M) q H w)
    (G : Bits (Fin Lx) → Fin M → Fin q × Fin q → Fin H → Matrix (Fin w) (Fin w) (ZMod 2))
    (z : Bits ι) (a : Fin M) (ha : ∀ i, z (W.indG i) = decide (i = a))
    (p : Fin q × Fin q) (c : Fin H) :
    grpData G (z ∘ W.lab) p c = G (z ∘ W.labX) a p c := by
  unfold grpData
  change (∑ i, bv (z (W.indG i)) • G (z ∘ W.labX) i p c) = _
  rw [Finset.sum_eq_single a]
  · rw [ha a]
    simp [bv]
  · intro i _ hi
    rw [ha i, decide_eq_false hi]
    simp [bv]
  · simp

/-- **The destination phase on rows with one-hot group and entry indicators**, for every `H`. -/
lemma destPh_group_at (W : Wires ι (Lx + M) q H w)
    (G : Bits (Fin Lx) → Fin M → Fin q × Fin q → Fin H → Matrix (Fin w) (Fin w) (ZMod 2))
    (z : Bits ι) (a : Fin M) (s : Fin q × Fin q)
    (ha : ∀ i, z (W.indG i) = decide (i = a)) (hs : ∀ p, z (W.pI p) = decide (p = s)) :
    W.destPh (grpData G) z =
      ∑ c, ∑ d : Fin 3, zquad (blockQ (G (z ∘ W.labX) a s c)) (z ∘ W.yW c d) := by
  unfold destPh
  refine Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun d _ => ?_
  rw [Finset.sum_eq_single s]
  · rw [hs s, W.group_at G z a ha s c]
    simp [bv, Function.comp_def]
  · intro p _ hp
    rw [hs p, decide_eq_false hp]
    simp [bv]
  · simp

/-- The common matrix of two identical triples, read from the supply's label. -/
def pairTable (F : Bits (Fin Lx) → Fin M → Fin q × Fin q → Matrix (Fin w) (Fin w) (ZMod 2))
    (y : Bits (Fin (Lx + M))) (p : Fin q × Fin q) : Matrix (Fin w) (Fin w) (ZMod 2) :=
  ∑ i, bv (y (Fin.natAdd Lx i)) • F (fun j => y (Fin.castAdd M j)) i p

/-- **The packed supply's output as six compact pending states.** For two identical triples, on
rows where the indicated group and entry agree with the compact label `b` through `g`, the
destination phase after the Hadamards is the nested product of the six compact pending states. -/
theorem packed_six_on (W : Wires ι (Lx + M) q 2 w)
    (F : Bits (Fin Lx) → Fin M → Fin q × Fin q → Matrix (Fin w) (Fin w) (ZMod 2))
    {A : ℕ} (g : Bits (Fin A) → Matrix (Fin w) (Fin w) (ZMod 2)) (b : Fin A → ι)
    (hb : ∀ i c d β, b i ≠ W.yW c d β)
    {K : Type*} (E : Matrix (Bits ι) K ℂ)
    (hE : ∀ z k, E z k ≠ 0 → ∃ (a : Fin M) (s : Fin q × Fin q),
      (∀ i, z (W.indG i) = decide (i = a)) ∧ (∀ p, z (W.pI p) = decide (p = s)) ∧
      F (z ∘ W.labX) a s = g (z ∘ b)) :
    phOp (W.destPh (grpData (fun x a p (_ : Fin 2) => F x a p))) * (Circ.listOp W.hY * E) =
      W.pendC g b (0, 0) * (W.pendC g b (1, 0) * (W.pendC g b (0, 1) *
        (W.pendC g b (1, 1) * (W.pendC g b (0, 2) * (W.pendC g b (1, 2) * E))))) := by
  have hsupp : ∀ z k, E z k ≠ 0 → W.Supp (pairTable F) g b z := by
    intro z k hz
    obtain ⟨a, s, ha, hs, he⟩ := hE z k hz
    refine ⟨s, hs, ?_⟩
    exact (W.group_at (fun x i p _ => F x i p) z a ha s 0).trans he
  change phOp (W.destPh (twin (pairTable F))) * (Circ.listOp W.hY * E) = _
  rw [W.twin_slots (pairTable F) E]
  exact W.six_compact (pairTable F) g b hb E hsupp

end Wires

/-! ### The layout -/

section Layout

variable (Lx g k M q bexp m K ah al Rb nA : ℕ)

/-- The calls' correction workspace: the indicators of the call label and a load wire. -/
abbrev CcP : Type := Bits (Fin (Lx + g + k)) ⊕ Unit

/-- **The wires of the packed parent with its three calls.** -/
abbrev PCW : Type :=
  RegNL q 2 (LeafCall.wd ah al K) ⊕ (Fin (Lx + g + k) ⊕ (Fin M ⊕
    (PkS q 2 (LeafCall.wd ah al K) Rb nA ⊕
      (Fin (Rb * LeafCall.wd ah al K + Rb * LeafCall.wd ah al K) ⊕
        ((Bits (Fin Lx) ⊕ Unit) ⊕ (ShW bexp m K ah al (CcP Lx g k) ⊕ (Fin 3 × OwnW ah al)))))))

instance : DecidableEq (PCW Lx g k M q bexp m K ah al Rb nA) :=
  @instDecidableEqSum _ _ inferInstance
    (@instDecidableEqSum _ _ inferInstance
      (@instDecidableEqSum _ _ inferInstance
        (@instDecidableEqSum _ _ inferInstance
          (@instDecidableEqSum _ _ inferInstance
            (@instDecidableEqSum _ _ inferInstance
              (@instDecidableEqSum _ _ inferInstance inferInstance))))))
instance : Fintype (PCW Lx g k M q bexp m K ah al Rb nA) :=
  @instFintypeSum _ _ inferInstance
    (@instFintypeSum _ _ inferInstance
      (@instFintypeSum _ _ inferInstance
        (@instFintypeSum _ _ inferInstance
          (@instFintypeSum _ _ inferInstance
            (@instFintypeSum _ _ inferInstance
              (@instFintypeSum _ _ inferInstance inferInstance))))))

/-- The call label: the outer label, then the binary group register, then the binary entry
register. -/
def cL (i : Fin (Lx + g + k)) : PCW Lx g k M q bexp m K ah al Rb nA := .inr (.inl i)

/-- The binary group register. -/
def gB (j : Fin g) : PCW Lx g k M q bexp m K ah al Rb nA :=
  cL Lx g k M q bexp m K ah al Rb nA (Fin.castAdd k (Fin.natAdd Lx j))

/-- The binary entry register. -/
def eB (j : Fin k) : PCW Lx g k M q bexp m K ah al Rb nA :=
  cL Lx g k M q bexp m K ah al Rb nA (Fin.natAdd (Lx + g) j)

/-- The group indicators. -/
def gI (a : Fin M) : PCW Lx g k M q bexp m K ah al Rb nA := .inr (.inr (.inl a))

/-- The placement of the supply's registers: the outer label on the first wires of the call
label, the group indicators after it. -/
def qE : Reg (Lx + M) q 2 (LeafCall.wd ah al K) → PCW Lx g k M q bexp m K ah al Rb nA
  | .inl i => Fin.addCases (motive := fun _ => PCW Lx g k M q bexp m K ah al Rb nA)
      (fun j => cL Lx g k M q bexp m K ah al Rb nA (Fin.castAdd k (Fin.castAdd g j)))
      (fun a => gI Lx g k M q bexp m K ah al Rb nA a) i
  | .inr r => .inl r

lemma qE_castAdd (j : Fin Lx) :
    qE Lx g k M q bexp m K ah al Rb nA (.inl (Fin.castAdd M j)) =
      cL Lx g k M q bexp m K ah al Rb nA (Fin.castAdd k (Fin.castAdd g j)) := by
  simp [qE]

lemma qE_natAdd (a : Fin M) :
    qE Lx g k M q bexp m K ah al Rb nA (.inl (Fin.natAdd Lx a)) =
      gI Lx g k M q bexp m K ah al Rb nA a := by
  simp [qE]

lemma qE_injective : Function.Injective (qE Lx g k M q bexp m K ah al Rb nA) := by
  intro x y h
  rcases x with i | r <;> rcases y with i' | r'
  · induction i using Fin.addCases with
    | left j =>
      induction i' using Fin.addCases with
      | left j' =>
        rw [qE_castAdd, qE_castAdd] at h
        simp only [cL, Sum.inr.injEq, Sum.inl.injEq] at h
        have := congrArg Fin.val h
        simp only [Fin.val_castAdd] at this
        rw [Fin.ext this]
      | right a' =>
        rw [qE_castAdd, qE_natAdd] at h
        simp [cL, gI] at h
    | right a =>
      induction i' using Fin.addCases with
      | left j' =>
        rw [qE_natAdd, qE_castAdd] at h
        simp [cL, gI] at h
      | right a' =>
        rw [qE_natAdd, qE_natAdd] at h
        simp only [gI, Sum.inr.injEq, Sum.inl.injEq] at h
        rw [h]
  · induction i using Fin.addCases with
    | left j => rw [qE_castAdd] at h; simp [cL, qE] at h
    | right a => rw [qE_natAdd] at h; simp [gI, qE] at h
  · induction i' using Fin.addCases with
    | left j => rw [qE_castAdd] at h; simp [cL, qE] at h
    | right a => rw [qE_natAdd] at h; simp [gI, qE] at h
  · simpa [qE] using h

/-- The supply's registers on the layout. -/
def pW : Wires (PCW Lx g k M q bexp m K ah al Rb nA) (Lx + M) q 2 (LeafCall.wd ah al K) :=
  ⟨qE Lx g k M q bexp m K ah al Rb nA, qE_injective Lx g k M q bexp m K ah al Rb nA⟩

/-- **The placement of the bank**: event ports on the halves of the stored registers, group
indicators on the supply's group indicators, scratch on the bank's own wires. -/
def qF : PkB M q 2 (LeafCall.wd ah al K) Rb nA → PCW Lx g k M q bexp m K ah al Rb nA
  | .portA e i => (pW Lx g k M q bexp m K ah al Rb nA).sW (evE q 2 e).1 (evE q 2 e).2
      (Fin.castAdd (LeafCall.wd ah al K) i)
  | .portB e i => (pW Lx g k M q bexp m K ah al Rb nA).sW (evE q 2 e).1 (evE q 2 e).2
      (Fin.natAdd (LeafCall.wd ah al K) i)
  | .ind a => gI Lx g k M q bexp m K ah al Rb nA a
  | .tA t i => .inr (.inr (.inr (.inl (.inl (t, i)))))
  | .tB t i => .inr (.inr (.inr (.inl (.inr (.inl (t, i))))))
  | .iL _ k' => k'.elim0
  | .iR _ k' => k'.elim0
  | .bL r i => .inr (.inr (.inr (.inl (.inr (.inr (.inl (r, i)))))))
  | .bR r i => .inr (.inr (.inr (.inl (.inr (.inr (.inr (.inl (r, i))))))))
  | .anc n => .inr (.inr (.inr (.inl (.inr (.inr (.inr (.inr n)))))))

/-- The parent register. -/
def pR (i : Fin (Rb * LeafCall.wd ah al K + Rb * LeafCall.wd ah al K)) :
    PCW Lx g k M q bexp m K ah al Rb nA := .inr (.inr (.inr (.inr (.inl i))))

/-- The indicators of the outer label (the parent's corrections). -/
def pE (a : Bits (Fin Lx)) : PCW Lx g k M q bexp m K ah al Rb nA :=
  .inr (.inr (.inr (.inr (.inr (.inl (.inl a))))))

/-- The load wire of the parent's corrections. -/
def pT : PCW Lx g k M q bexp m K ah al Rb nA := .inr (.inr (.inr (.inr (.inr (.inl (.inr ()))))))

/-- **The placement of call `d`**: its label on the call label, its resources on the slots
`(0, d)` and `(1, d)`, its modes and addresses on its own wires, everything else on the shared
wires. -/
def qP (d : Fin 3) : SelLeaf.SW bexp m K (Lx + g + k) ah al (CcP Lx g k) → PCW Lx g k M q bexp m K ah al Rb nA
  | .inl (.inl (.inl (.inl i))) => .inr (.inr (.inr (.inr (.inr (.inr (.inr (d, .inl i)))))))
  | .inl (.inl (.inl (.inr (.inl k')))) => .inr (.inr (.inr (.inr (.inr (.inr (.inl (.inl k')))))))
  | .inl (.inl (.inl (.inr (.inr x)))) =>
      .inr (.inr (.inr (.inr (.inr (.inr (.inl (.inr (.inl x))))))))
  | .inl (.inl (.inr τ)) => .inr (.inr (.inr (.inr (.inr (.inr (.inl (.inr (.inr (.inl τ)))))))))
  | .inl (.inr c) =>
      .inr (.inr (.inr (.inr (.inr (.inr (.inl (.inr (.inr (.inr (.inl c))))))))))
  | .inr (.inl i) => .inr (.inl i)
  | .inr (.inr (.inl i)) => .inr (.inr (.inr (.inr (.inr (.inr (.inr (d, .inr (.inl i))))))))
  | .inr (.inr (.inr (.inl i))) => .inr (.inr (.inr (.inr (.inr (.inr (.inr (d, .inr (.inr i))))))))
  | .inr (.inr (.inr (.inr (.inl t)))) =>
      .inr (.inr (.inr (.inr (.inr (.inr (.inl (.inr (.inr (.inr (.inr (.inl t)))))))))))
  | .inr (.inr (.inr (.inr (.inr (.inl t))))) =>
      .inr (.inr (.inr (.inr (.inr (.inr (.inl (.inr (.inr (.inr (.inr (.inr (.inl t))))))))))))
  | .inr (.inr (.inr (.inr (.inr (.inr (.inl β)))))) =>
      .inr (.inr (.inr (.inr (.inr (.inr (.inl (.inr (.inr (.inr (.inr (.inr (.inr β))))))))))))
  | .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl k'))))))) =>
      .inl (.inr (.inr (.inr (.inr (.inr (.inl (0, d, k')))))))
  | .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr k'))))))) =>
      .inl (.inr (.inr (.inr (.inr (.inr (.inl (1, d, k')))))))

/-- The indicators of the call label, shared by the three calls. -/
def cE (a : Bits (Fin (Lx + g + k))) : PCW Lx g k M q bexp m K ah al Rb nA :=
  .inr (.inr (.inr (.inr (.inr (.inr (.inl (.inr (.inr (.inr (.inl (.inl a)))))))))))

/-- The load wire of the calls' corrections. -/
def cT : PCW Lx g k M q bexp m K ah al Rb nA :=
  .inr (.inr (.inr (.inr (.inr (.inr (.inl (.inr (.inr (.inr (.inl (.inr ())))))))))))

end Layout

/-! ### Wiring -/

section Wiring

variable {Lx g k M q bexp m K ah al Rb nA : ℕ}

@[simp] lemma pW_e : (pW Lx g k M q bexp m K ah al Rb nA).e = qE Lx g k M q bexp m K ah al Rb nA :=
  rfl

@[simp] lemma qE_inr (r : RegNL q 2 (LeafCall.wd ah al K)) :
    qE Lx g k M q bexp m K ah al Rb nA (.inr r) = .inl r := rfl

@[simp] lemma pW_labX (i : Fin Lx) :
    (pW Lx g k M q bexp m K ah al Rb nA).labX i =
      cL Lx g k M q bexp m K ah al Rb nA (Fin.castAdd k (Fin.castAdd g i)) :=
  qE_castAdd Lx g k M q bexp m K ah al Rb nA i

@[simp] lemma pW_indG (a : Fin M) :
    (pW Lx g k M q bexp m K ah al Rb nA).indG a = gI Lx g k M q bexp m K ah al Rb nA a :=
  qE_natAdd Lx g k M q bexp m K ah al Rb nA a

lemma qE_cases (x : Reg (Lx + M) q 2 (LeafCall.wd ah al K)) :
    (∃ r, qE Lx g k M q bexp m K ah al Rb nA x = .inl r) ∨
      (∃ i, qE Lx g k M q bexp m K ah al Rb nA x = cL Lx g k M q bexp m K ah al Rb nA i) ∨
      (∃ a, qE Lx g k M q bexp m K ah al Rb nA x = gI Lx g k M q bexp m K ah al Rb nA a) := by
  rcases x with i | r
  · induction i using Fin.addCases with
    | left j => exact Or.inr (Or.inl ⟨_, qE_castAdd Lx g k M q bexp m K ah al Rb nA j⟩)
    | right a => exact Or.inr (Or.inr ⟨_, qE_natAdd Lx g k M q bexp m K ah al Rb nA a⟩)
  · exact Or.inl ⟨r, rfl⟩

/-- A wire outside the supply's registers, the call label and the group indicators is not a wire
of the supply. -/
lemma ne_qE {v : PCW Lx g k M q bexp m K ah al Rb nA} (h1 : ∀ r, v ≠ .inl r)
    (h2 : ∀ i, v ≠ cL Lx g k M q bexp m K ah al Rb nA i)
    (h3 : ∀ a, v ≠ gI Lx g k M q bexp m K ah al Rb nA a)
    (x : Reg (Lx + M) q 2 (LeafCall.wd ah al K)) : v ≠ qE Lx g k M q bexp m K ah al Rb nA x := by
  rcases qE_cases x with ⟨r, hr⟩ | ⟨i, hi⟩ | ⟨a, ha⟩
  · rw [hr]; exact h1 r
  · rw [hi]; exact h2 i
  · rw [ha]; exact h3 a

lemma qF_injective : Function.Injective (qF Lx g k M q bexp m K ah al Rb nA) := by
  intro x y hxy
  have hsW : ∀ {c c' : Fin 2} {e e' : Enc q} {β β' : Fin (LeafCall.wd ah al K + LeafCall.wd ah al K)},
      (pW Lx g k M q bexp m K ah al Rb nA).sW c e β = (pW Lx g k M q bexp m K ah al Rb nA).sW c' e' β' →
        c = c' ∧ e = e' ∧ β = β' := fun h => (pW Lx g k M q bexp m K ah al Rb nA).sW_inj h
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
    | _ => simp [qF, Wires.sW, gI] at hxy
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
    | _ => simp [qF, Wires.sW, gI] at hxy
  | _ =>
    cases y with
    | iL _ k' => exact k'.elim0
    | iR _ k' => exact k'.elim0
    | _ => simp_all [qF, Wires.sW, gI]

/-- The bank's scratch avoids the supply's registers. -/
lemma qF_scr (b : PkB M q 2 (LeafCall.wd ah al K) Rb nA) (hA : ∀ e i, b ≠ BatchW.portA e i)
    (hB : ∀ e i, b ≠ BatchW.portB e i) (hI : ∀ a, b ≠ BatchW.ind a)
    (x : Reg (Lx + M) q 2 (LeafCall.wd ah al K)) :
    qF Lx g k M q bexp m K ah al Rb nA b ≠ (pW Lx g k M q bexp m K ah al Rb nA).e x := by
  rw [pW_e]
  cases b with
  | portA e i => exact absurd rfl (hA e i)
  | portB e i => exact absurd rfl (hB e i)
  | ind a => exact absurd rfl (hI a)
  | iL _ k' => exact k'.elim0
  | iR _ k' => exact k'.elim0
  | _ => exact ne_qE (by simp [qF]) (by simp [qF, cL]) (by simp [qF, gI]) x

lemma qF_ne_pR (x : PkB M q 2 (LeafCall.wd ah al K) Rb nA)
    (i : Fin (Rb * LeafCall.wd ah al K + Rb * LeafCall.wd ah al K)) :
    qF Lx g k M q bexp m K ah al Rb nA x ≠ pR Lx g k M q bexp m K ah al Rb nA i := by
  cases x with
  | iL _ k' => exact k'.elim0
  | iR _ k' => exact k'.elim0
  | _ => simp [qF, pR, Wires.sW, gI]

lemma qF_ne_pE (x : PkB M q 2 (LeafCall.wd ah al K) Rb nA) (a : Bits (Fin Lx)) :
    qF Lx g k M q bexp m K ah al Rb nA x ≠ pE Lx g k M q bexp m K ah al Rb nA a := by
  cases x with
  | iL _ k' => exact k'.elim0
  | iR _ k' => exact k'.elim0
  | _ => simp [qF, pE, Wires.sW, gI]

lemma qF_ne_pT (x : PkB M q 2 (LeafCall.wd ah al K) Rb nA) :
    qF Lx g k M q bexp m K ah al Rb nA x ≠ pT Lx g k M q bexp m K ah al Rb nA := by
  cases x with
  | iL _ k' => exact k'.elim0
  | iR _ k' => exact k'.elim0
  | _ => simp [qF, pT, Wires.sW, gI]

lemma qF_ne_cL (x : PkB M q 2 (LeafCall.wd ah al K) Rb nA) (i : Fin (Lx + g + k)) :
    qF Lx g k M q bexp m K ah al Rb nA x ≠ cL Lx g k M q bexp m K ah al Rb nA i := by
  cases x with
  | iL _ k' => exact k'.elim0
  | iR _ k' => exact k'.elim0
  | _ => simp [qF, cL, Wires.sW, gI]

lemma pR_outside :
    (pW Lx g k M q bexp m K ah al Rb nA).Outside (pR Lx g k M q bexp m K ah al Rb nA) := by
  intro i a
  simp [pR]

/-- The wires of the consumption. -/
lemma qFeedWires :
    FeedWires (pR Lx g k M q bexp m K ah al Rb nA)
      (BatchW.bankReg (qF Lx g k M q bexp m K ah al Rb nA))
      (pW Lx g k M q bexp m K ah al Rb nA).labX :=
  { hr := fun i j h => by simpa [pR] using h
    hro := fun i j h => by
      obtain ⟨x, hx⟩ := bankReg_mem (qF Lx g k M q bexp m K ah al Rb nA) j
      exact qF_ne_pR x i (hx.symm.trans h.symm)
    hlr := fun i j => by simp [cL, pR] }

/-- The parent's correction condition reads only the outer label and its workspace. -/
lemma indep_goodInd_qF : Indep (fun v => ∃ x, qF Lx g k M q bexp m K ah al Rb nA x = v)
    (GoodInd (pW Lx g k M q bexp m K ah al Rb nA).labX (pE Lx g k M q bexp m K ah al Rb nA)
      (pT Lx g k M q bexp m K ah al Rb nA)) := by
  intro z z' hzz
  have hl : z ∘ (pW Lx g k M q bexp m K ah al Rb nA).labX =
      z' ∘ (pW Lx g k M q bexp m K ah al Rb nA).labX :=
    funext fun i => hzz _ fun ⟨x, hx⟩ => by rw [pW_labX] at hx; exact qF_ne_cL x _ hx
  have he : ∀ a, z (pE Lx g k M q bexp m K ah al Rb nA a) =
      z' (pE Lx g k M q bexp m K ah al Rb nA a) :=
    fun a => hzz _ fun ⟨x, hx⟩ => qF_ne_pE x a hx
  have ht : z (pT Lx g k M q bexp m K ah al Rb nA) = z' (pT Lx g k M q bexp m K ah al Rb nA) :=
    hzz _ fun ⟨x, hx⟩ => qF_ne_pT x hx
  simp only [GoodInd, hl, he, ht]

lemma indep_goodInd_pOwn : Indep (pW Lx g k M q bexp m K ah al Rb nA).Own
    (GoodInd (pW Lx g k M q bexp m K ah al Rb nA).labX (pE Lx g k M q bexp m K ah al Rb nA)
      (pT Lx g k M q bexp m K ah al Rb nA)) := by
  intro z z' hzz
  have hl : z ∘ (pW Lx g k M q bexp m K ah al Rb nA).labX =
      z' ∘ (pW Lx g k M q bexp m K ah al Rb nA).labX :=
    funext fun i => hzz _ fun ⟨a, ha⟩ => by simp [cL] at ha
  have he : ∀ a, z (pE Lx g k M q bexp m K ah al Rb nA a) =
      z' (pE Lx g k M q bexp m K ah al Rb nA a) :=
    fun a => hzz _ fun ⟨b, hb⟩ => by simp [pE] at hb
  have ht : z (pT Lx g k M q bexp m K ah al Rb nA) = z' (pT Lx g k M q bexp m K ah al Rb nA) :=
    hzz _ fun ⟨b, hb⟩ => by simp [pT] at hb
  simp only [GoodInd, hl, he, ht]

/-! The calls -/

lemma qP_injective (d : Fin 3) : Function.Injective (qP Lx g k M q bexp m K ah al Rb nA d) := by
  intro x y h
  rcases x with ((((i | k | x) | τ) | c) | i | i | i | t | t | β | k | k) <;>
  rcases y with ((((i' | k' | x') | τ') | c') | i' | i' | i' | t' | t' | β' | k' | k') <;>
  simp_all [qP]

lemma qP_lab (d : Fin 3) (i : Fin (Lx + g + k)) :
    qP Lx g k M q bexp m K ah al Rb nA d (SelLeaf.labW i) = cL Lx g k M q bexp m K ah al Rb nA i :=
  rfl

lemma qP_res₀ (d : Fin 3) (β : Fin (LeafCall.wd ah al K + LeafCall.wd ah al K)) :
    qP Lx g k M q bexp m K ah al Rb nA d ((SelLeaf.W false).res β) =
      (pW Lx g k M q bexp m K ah al Rb nA).yW 0 d β := rfl

lemma qP_res₁ (d : Fin 3) (β : Fin (LeafCall.wd ah al K + LeafCall.wd ah al K)) :
    qP Lx g k M q bexp m K ah al Rb nA d ((SelLeaf.W true).res β) =
      (pW Lx g k M q bexp m K ah al Rb nA).yW 1 d β := rfl

lemma qP_slot (d d' : Fin 3) (hdd : d ≠ d')
    (v : SelLeaf.SW bexp m K (Lx + g + k) ah al (CcP Lx g k))
    (c : Fin 2) (β : Fin (LeafCall.wd ah al K + LeafCall.wd ah al K)) :
    qP Lx g k M q bexp m K ah al Rb nA d v ≠ (pW Lx g k M q bexp m K ah al Rb nA).yW c d' β := by
  rcases v with ((((i | k | x) | τ) | c) | i | i | i | t | t | β | k | k) <;>
    simp [qP, Wires.yW, hdd]

lemma qP_data (d d' : Fin 3) (x : Micro.QL bexp m)
    (v : SelLeaf.SW bexp m K (Lx + g + k) ah al (CcP Lx g k)) (hv : ∀ y, SelLeaf.qW y ≠ v) :
    qP Lx g k M q bexp m K ah al Rb nA d' (SelLeaf.qW x) ≠ qP Lx g k M q bexp m K ah al Rb nA d v := by
  rcases v with ((((i | k | y) | τ) | c) | i | i | i | t | t | β | k | k) <;>
    simp [qP, SelLeaf.qW, SelLeaf.gP]
  exact fun h => hv y (by subst h; rfl)

lemma qP_ne_pI (d : Fin 3) (v : SelLeaf.SW bexp m K (Lx + g + k) ah al (CcP Lx g k))
    (p : Fin q × Fin q) :
    qP Lx g k M q bexp m K ah al Rb nA d v ≠ (pW Lx g k M q bexp m K ah al Rb nA).pI p := by
  rcases v with ((((i | k | x) | τ) | c) | i | i | i | t | t | β | k | k) <;>
    simp [qP, Wires.pI]

lemma qP_eInd (d : Fin 3) (a : Bits (Fin (Lx + g + k))) :
    qP Lx g k M q bexp m K ah al Rb nA d (SelLeaf.eInd a) = cE Lx g k M q bexp m K ah al Rb nA a :=
  rfl

lemma qP_tInd (d : Fin 3) :
    qP Lx g k M q bexp m K ah al Rb nA d SelLeaf.tInd = cT Lx g k M q bexp m K ah al Rb nA := rfl

lemma ne_qP_of {v : PCW Lx g k M q bexp m K ah al Rb nA}
    (h : ∀ d (y : SelLeaf.SW bexp m K (Lx + g + k) ah al (CcP Lx g k)),
      qP Lx g k M q bexp m K ah al Rb nA d y ≠ v) (d : Fin 3)
    (y : SelLeaf.SW bexp m K (Lx + g + k) ah al (CcP Lx g k)) :
    v ≠ qP Lx g k M q bexp m K ah al Rb nA d y := fun e => h d y e.symm

lemma qP_ne_qF (d : Fin 3) (y : SelLeaf.SW bexp m K (Lx + g + k) ah al (CcP Lx g k))
    (x : PkB M q 2 (LeafCall.wd ah al K) Rb nA)
    (hx : ∀ e i, x ≠ BatchW.portA e i) (hx' : ∀ e i, x ≠ BatchW.portB e i) :
    qP Lx g k M q bexp m K ah al Rb nA d y ≠ qF Lx g k M q bexp m K ah al Rb nA x := by
  cases x with
  | portA e i => exact absurd rfl (hx e i)
  | portB e i => exact absurd rfl (hx' e i)
  | iL _ k' => exact k'.elim0
  | iR _ k' => exact k'.elim0
  | _ =>
    rcases y with ((((i | k | x) | τ) | c) | i | i | i | t | t | β | k | k) <;>
      simp [qP, qF, gI]

lemma qP_ne_pR (d : Fin 3) (y : SelLeaf.SW bexp m K (Lx + g + k) ah al (CcP Lx g k))
    (j : Fin (Rb * LeafCall.wd ah al K + Rb * LeafCall.wd ah al K)) :
    qP Lx g k M q bexp m K ah al Rb nA d y ≠ pR Lx g k M q bexp m K ah al Rb nA j := by
  rcases y with ((((i | k | x) | τ) | c) | i | i | i | t | t | β | k | k) <;> simp [qP, pR]

lemma qP_ne_pE (d : Fin 3) (y : SelLeaf.SW bexp m K (Lx + g + k) ah al (CcP Lx g k))
    (a : Bits (Fin Lx)) :
    qP Lx g k M q bexp m K ah al Rb nA d y ≠ pE Lx g k M q bexp m K ah al Rb nA a := by
  rcases y with ((((i | k | x) | τ) | c) | i | i | i | t | t | β | k | k) <;> simp [qP, pE]

lemma qP_ne_pT (d : Fin 3) (y : SelLeaf.SW bexp m K (Lx + g + k) ah al (CcP Lx g k)) :
    qP Lx g k M q bexp m K ah al Rb nA d y ≠ pT Lx g k M q bexp m K ah al Rb nA := by
  rcases y with ((((i | k | x) | τ) | c) | i | i | i | t | t | β | k | k) <;> simp [qP, pT]

lemma qP_ne_gI (d : Fin 3) (y : SelLeaf.SW bexp m K (Lx + g + k) ah al (CcP Lx g k)) (a : Fin M) :
    qP Lx g k M q bexp m K ah al Rb nA d y ≠ gI Lx g k M q bexp m K ah al Rb nA a := by
  rcases y with ((((i | k | x) | τ) | c) | i | i | i | t | t | β | k | k) <;> simp [qP, gI]

lemma cE_ne_qP (d : Fin 3) (a : Bits (Fin (Lx + g + k)))
    (v : SelLeaf.SW bexp m K (Lx + g + k) ah al (CcP Lx g k)) (hv : ∀ c, SelLeaf.cW c ≠ v) :
    cE Lx g k M q bexp m K ah al Rb nA a ≠ qP Lx g k M q bexp m K ah al Rb nA d v :=
  fun h => hv _ (qP_injective d ((qP_eInd d a).trans h))

lemma cT_ne_qP (d : Fin 3) (v : SelLeaf.SW bexp m K (Lx + g + k) ah al (CcP Lx g k))
    (hv : ∀ c, SelLeaf.cW c ≠ v) :
    cT Lx g k M q bexp m K ah al Rb nA ≠ qP Lx g k M q bexp m K ah al Rb nA d v :=
  fun h => hv _ (qP_injective d ((qP_tInd d).trans h))

lemma cE_injective : Function.Injective (cE Lx g k M q bexp m K ah al Rb nA) := fun a b h => by
  simpa [cE] using h

lemma pE_injective : Function.Injective (pE Lx g k M q bexp m K ah al Rb nA) := fun a b h => by
  simpa [pE] using h

end Wiring

/-! ### Decoding a binary register into one-hot indicators -/

section DecodeGen

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- **One-hot indicators from a binary register**, for any encoding `enc` of the indicated set. -/
theorem decoder_onehot_gen {n : ℕ} {T : Type*} [DecidableEq T] (enc : Bits (Fin n) ≃ T) (x : Fin n → ι)
    (e : T → ι) (he : Function.Injective e) (hx : ∀ i t, x i ≠ e t)
    (z : Bits ι) (hz : ∀ t, z (e t) = false) :
    (∀ t, Circ.listFn (Circ.decoder n x (e ∘ enc)) z (e t) = decide (t = enc (z ∘ x))) ∧
      ∀ v, (∀ t, e t ≠ v) → Circ.listFn (Circ.decoder n x (e ∘ enc)) z v = z v := by
  obtain ⟨h1, h2⟩ := Circ.listFn_decoder n x (e ∘ enc) (he.comp enc.injective)
    (fun i a => hx i (enc a)) z (fun a => hz (enc a))
  refine ⟨fun t => ?_, fun v hv => h2 v fun a => hv (enc a)⟩
  have := h1 (enc.symm t)
  simp only [Function.comp_apply, Equiv.apply_symm_apply] at this
  rw [this]
  by_cases h : t = enc (z ∘ x)
  · subst h
    simp
  · rw [decide_eq_false h, decide_eq_false]
    intro h'
    apply h
    rw [h']
    simp

end DecodeGen

/-! ### The data, the decoders and the circuit -/

section Circuit

variable {Lx g k M q bexp m K ah al Rb : ℕ}

lemma wd_pos (ah al K : ℕ) : 0 < LeafCall.wd ah al K :=
  lt_of_lt_of_le (Nat.two_pow_pos ah) (le_max_left _ _)

/-- **The supply's data**: the lookup matrix of the calls' table at the call label made of the
outer label, the binary group and the binary entry. -/
noncomputable def pData (tab : Bits (Fin (Lx + g + k)) → Bits (Fin ah) → Bits (Fin al) → Bits (Fin K))
    (encG : Bits (Fin g) ≃ Fin M) (enc : Bits (Fin k) ≃ Fin q × Fin q)
    (x : Bits (Fin Lx)) (a : Fin M) (p : Fin q × Fin q) :
    Matrix (Fin (LeafCall.wd ah al K)) (Fin (LeafCall.wd ah al K)) (ZMod 2) :=
  XorLk.Wires.lkF tab (Fin.append (Fin.append x (encG.symm a)) (enc.symm p))

/-- The group data of the two identical triples. -/
noncomputable def pGrp (tab : Bits (Fin (Lx + g + k)) → Bits (Fin ah) → Bits (Fin al) → Bits (Fin K))
    (encG : Bits (Fin g) ≃ Fin M) (enc : Bits (Fin k) ≃ Fin q × Fin q) :
    Bits (Fin Lx) → Fin M → Fin q × Fin q → Fin 2 →
      Matrix (Fin (LeafCall.wd ah al K)) (Fin (LeafCall.wd ah al K)) (ZMod 2) :=
  fun x a p _ => pData tab encG enc x a p

variable (Lx g k M q bexp m K ah al Rb) in
lemma cL_append (nA : ℕ) (z : Bits (PCW Lx g k M q bexp m K ah al Rb nA)) :
    z ∘ cL Lx g k M q bexp m K ah al Rb nA =
      Fin.append (Fin.append (z ∘ (pW Lx g k M q bexp m K ah al Rb nA).labX)
        (z ∘ gB Lx g k M q bexp m K ah al Rb nA)) (z ∘ eB Lx g k M q bexp m K ah al Rb nA) := by
  funext i
  induction i using Fin.addCases with
  | left j =>
    induction j using Fin.addCases with
    | left j => simp [Fin.append_left]
    | right j => simp [Fin.append_left, Fin.append_right, gB]
  | right j => simp [Fin.append_right, eB]

/-- **The label correspondence**: the matrix of the indicated group and entry is the lookup
matrix of the calls' table at the call label, on every input. -/
lemma pData_label {nA : ℕ}
    (tab : Bits (Fin (Lx + g + k)) → Bits (Fin ah) → Bits (Fin al) → Bits (Fin K))
    (encG : Bits (Fin g) ≃ Fin M) (enc : Bits (Fin k) ≃ Fin q × Fin q)
    (z : Bits (PCW Lx g k M q bexp m K ah al Rb nA)) :
    pData tab encG enc (z ∘ (pW Lx g k M q bexp m K ah al Rb nA).labX)
        (encG (z ∘ gB Lx g k M q bexp m K ah al Rb nA)) (enc (z ∘ eB Lx g k M q bexp m K ah al Rb nA)) =
      XorLk.Wires.lkF tab (z ∘ cL Lx g k M q bexp m K ah al Rb nA) := by
  rw [cL_append, pData, Equiv.symm_apply_apply, Equiv.symm_apply_apply]

variable (Lx g k M q bexp m K ah al Rb) in
/-- The decoders of the outer label (into the parent's correction indicators), of the binary
group register (into the group indicators) and of the binary entry register (into the entry
indicators). -/
def pDecS (nA : ℕ) (encG : Bits (Fin g) ≃ Fin M) (enc : Bits (Fin k) ≃ Fin q × Fin q) :
    List (Gate (PCW Lx g k M q bexp m K ah al Rb nA)) :=
  Circ.decoder Lx (pW Lx g k M q bexp m K ah al Rb nA).labX (pE Lx g k M q bexp m K ah al Rb nA) ++
    (Circ.decoder g (gB Lx g k M q bexp m K ah al Rb nA)
        ((pW Lx g k M q bexp m K ah al Rb nA).indG ∘ encG) ++
      Circ.decoder k (eB Lx g k M q bexp m K ah al Rb nA)
        ((pW Lx g k M q bexp m K ah al Rb nA).pI ∘ enc))

variable (Lx g k M q bexp m K ah al Rb) in
/-- The decoder of the call label into the calls' correction indicators. -/
def pDecC (nA : ℕ) : List (Gate (PCW Lx g k M q bexp m K ah al Rb nA)) :=
  Circ.decoder (Lx + g + k) (cL Lx g k M q bexp m K ah al Rb nA) (cE Lx g k M q bexp m K ah al Rb nA)

/-- The parent's correction, loaded from the indicators of the outer label. -/
noncomputable def pCorr (tab : Bits (Fin (Lx + g + k)) → Bits (Fin ah) → Bits (Fin al) → Bits (Fin K))
    (encG : Bits (Fin g) ≃ Fin M) (enc : Bits (Fin k) ≃ Fin q × Fin q)
    (m' : Fin M → Fin (nEv q 2) → Fin Rb × Fin Rb) (rt : Router Rb (nEv q 2)) :
    Bits (Fin (Rb * LeafCall.wd ah al K + Rb * LeafCall.wd ah al K)) →
      List (Gate (PCW Lx g k M q bexp m K ah al Rb (BatchW.ancN rt.k Rb))) :=
  Circ.feedCorr (pE Lx g k M q bexp m K ah al Rb (BatchW.ancN rt.k Rb))
    (pT Lx g k M q bexp m K ah al Rb (BatchW.ancN rt.k Rb))
    (BatchW.bankReg (qF Lx g k M q bexp m K ah al Rb (BatchW.ancN rt.k Rb)))
    (packedQ (wd_pos ah al K) (pGrp tab encG enc) m')

/-- **The packed supply**: the Hadamards on the six slots and the supply with the packed
consumption of the parent. -/
noncomputable def pCore (tab : Bits (Fin (Lx + g + k)) → Bits (Fin ah) → Bits (Fin al) → Bits (Fin K))
    (encG : Bits (Fin g) ≃ Fin M) (enc : Bits (Fin k) ≃ Fin q × Fin q)
    (m' : Fin M → Fin (nEv q 2) → Fin Rb × Fin Rb) (rt : Router Rb (nEv q 2)) :
    Circ (PCW Lx g k M q bexp m K ah al Rb (BatchW.ancN rt.k Rb)) :=
  (Circ.ofList (pW Lx g k M q bexp m K ah al Rb (BatchW.ancN rt.k Rb)).hY).seq
    ((pW Lx g k M q bexp m K ah al Rb (BatchW.ancN rt.k Rb)).circ
      (packedFeed (oneTile (nEv q 2) (LeafCall.wd ah al K) (wd_pos ah al K)) m' rt
        (qF Lx g k M q bexp m K ah al Rb (BatchW.ancN rt.k Rb))
        (pR Lx g k M q bexp m K ah al Rb (BatchW.ancN rt.k Rb)) (pCorr tab encG enc m' rt)))

/-- **The compact packed supply**: the three decoders, the packed supply and the decoders
reversed. -/
noncomputable def pSup (tab : Bits (Fin (Lx + g + k)) → Bits (Fin ah) → Bits (Fin al) → Bits (Fin K))
    (encG : Bits (Fin g) ≃ Fin M) (enc : Bits (Fin k) ≃ Fin q × Fin q)
    (m' : Fin M → Fin (nEv q 2) → Fin Rb × Fin Rb) (rt : Router Rb (nEv q 2)) :
    Circ (PCW Lx g k M q bexp m K ah al Rb (BatchW.ancN rt.k Rb)) :=
  (Circ.ofList (pDecS Lx g k M q bexp m K ah al Rb (BatchW.ancN rt.k Rb) encG enc)).seq
    ((pCore tab encG enc m' rt).seq
      (Circ.ofList (pDecS Lx g k M q bexp m K ah al Rb (BatchW.ancN rt.k Rb) encG enc).reverse))

end Circuit

/-! ### The decoders of the compact supply -/

section DecS

variable {Lx g k M q bexp m K ah al Rb nA : ℕ}

lemma pDecS_classical (encG : Bits (Fin g) ≃ Fin M) (enc : Bits (Fin k) ≃ Fin q × Fin q) :
    ∀ x ∈ pDecS Lx g k M q bexp m K ah al Rb nA encG enc, Circ.Classical x := by
  intro x hx
  simp only [pDecS, List.mem_append] at hx
  rcases hx with hx | hx | hx <;> exact Circ.decoder_classical _ _ _ x hx

lemma pDecS_not (encG : Bits (Fin g) ≃ Fin M) (enc : Bits (Fin k) ≃ Fin q × Fin q)
    (z : Bits (PCW Lx g k M q bexp m K ah al Rb nA)) (v : PCW Lx g k M q bexp m K ah al Rb nA)
    (h1 : ∀ a, pE Lx g k M q bexp m K ah al Rb nA a ≠ v)
    (h2 : ∀ a, gI Lx g k M q bexp m K ah al Rb nA a ≠ v)
    (h3 : ∀ p, (pW Lx g k M q bexp m K ah al Rb nA).pI p ≠ v) :
    Circ.listFn (pDecS Lx g k M q bexp m K ah al Rb nA encG enc) z v = z v := by
  simp only [pDecS, Circ.listFn_append, Function.comp_apply]
  rw [listFn_decoder_of_not (e := (pW Lx g k M q bexp m K ah al Rb nA).pI ∘ enc) _ _ _
      fun s => h3 (enc s),
    listFn_decoder_of_not (e := (pW Lx g k M q bexp m K ah al Rb nA).indG ∘ encG) _ _ _
      fun t => by rw [Function.comp_apply, pW_indG]; exact h2 _,
    listFn_decoder_of_not _ _ _ _ h1]

lemma pDecS_rev_not (encG : Bits (Fin g) ≃ Fin M) (enc : Bits (Fin k) ≃ Fin q × Fin q)
    (z : Bits (PCW Lx g k M q bexp m K ah al Rb nA)) (v : PCW Lx g k M q bexp m K ah al Rb nA)
    (h1 : ∀ a, pE Lx g k M q bexp m K ah al Rb nA a ≠ v)
    (h2 : ∀ a, gI Lx g k M q bexp m K ah al Rb nA a ≠ v)
    (h3 : ∀ p, (pW Lx g k M q bexp m K ah al Rb nA).pI p ≠ v) :
    Circ.listFn (pDecS Lx g k M q bexp m K ah al Rb nA encG enc).reverse z v = z v := by
  simp only [pDecS, List.reverse_append, Circ.listFn_append, Function.comp_apply]
  rw [listFn_decoder_rev_of_not _ _ _ _ h1,
    listFn_decoder_rev_of_not (e := (pW Lx g k M q bexp m K ah al Rb nA).indG ∘ encG) _ _ _
      fun t => by rw [Function.comp_apply, pW_indG]; exact h2 _,
    listFn_decoder_rev_of_not (e := (pW Lx g k M q bexp m K ah al Rb nA).pI ∘ enc) _ _ _
      fun s => h3 (enc s)]

lemma pDecS_frame (encG : Bits (Fin g) ≃ Fin M) (enc : Bits (Fin k) ≃ Fin q × Fin q) :
    Circ.Frame (pDecS Lx g k M q bexp m K ah al Rb nA encG enc)
      (fun v => (∃ i, cL Lx g k M q bexp m K ah al Rb nA i = v) ∨
        (∃ a, pE Lx g k M q bexp m K ah al Rb nA a = v) ∨
        (∃ a, gI Lx g k M q bexp m K ah al Rb nA a = v) ∨
        ∃ p, (pW Lx g k M q bexp m K ah al Rb nA).pI p = v) := by
  refine Circ.Frame.append ((Circ.decoder_frame _ _ _).mono ?_)
    (Circ.Frame.append ((Circ.decoder_frame _ _ _).mono ?_) ((Circ.decoder_frame _ _ _).mono ?_))
  · rintro v (⟨i, rfl⟩ | ⟨a, rfl⟩)
    · exact Or.inl ⟨_, (pW_labX i).symm⟩
    · exact Or.inr (Or.inl ⟨a, rfl⟩)
  · rintro v (⟨i, rfl⟩ | ⟨a, rfl⟩)
    · exact Or.inl ⟨_, rfl⟩
    · exact Or.inr (Or.inr (Or.inl ⟨encG a, (pW_indG _).symm⟩))
  · rintro v (⟨i, rfl⟩ | ⟨a, rfl⟩)
    · exact Or.inl ⟨_, rfl⟩
    · exact Or.inr (Or.inr (Or.inr ⟨enc a, rfl⟩))

/-- **The action of the three decoders** on inputs with clean indicators: the parent's
correction indicators of the outer label, and one-hot group and entry indicators at the encoded
group and entry; no other wire changes. -/
lemma pDecS_effect (encG : Bits (Fin g) ≃ Fin M) (enc : Bits (Fin k) ≃ Fin q × Fin q)
    (z : Bits (PCW Lx g k M q bexp m K ah al Rb nA))
    (hp : ∀ p, z ((pW Lx g k M q bexp m K ah al Rb nA).pI p) = false)
    (hg : ∀ a, z (gI Lx g k M q bexp m K ah al Rb nA a) = false)
    (he : ∀ a, z (pE Lx g k M q bexp m K ah al Rb nA a) = false) :
    (∀ a, Circ.listFn (pDecS Lx g k M q bexp m K ah al Rb nA encG enc) z
        (pE Lx g k M q bexp m K ah al Rb nA a) =
          decide (z ∘ (pW Lx g k M q bexp m K ah al Rb nA).labX = a)) ∧
      (∀ i, Circ.listFn (pDecS Lx g k M q bexp m K ah al Rb nA encG enc) z
        (gI Lx g k M q bexp m K ah al Rb nA i) =
          decide (i = encG (z ∘ gB Lx g k M q bexp m K ah al Rb nA))) ∧
      (∀ p, Circ.listFn (pDecS Lx g k M q bexp m K ah al Rb nA encG enc) z
        ((pW Lx g k M q bexp m K ah al Rb nA).pI p) =
          decide (p = enc (z ∘ eB Lx g k M q bexp m K ah al Rb nA))) := by
  simp only [pDecS, Circ.listFn_append, Function.comp_apply]
  set dO := Circ.decoder Lx (pW Lx g k M q bexp m K ah al Rb nA).labX
    (pE Lx g k M q bexp m K ah al Rb nA)
  set dG := Circ.decoder g (gB Lx g k M q bexp m K ah al Rb nA)
    ((pW Lx g k M q bexp m K ah al Rb nA).indG ∘ encG)
  set dE := Circ.decoder k (eB Lx g k M q bexp m K ah al Rb nA)
    ((pW Lx g k M q bexp m K ah al Rb nA).pI ∘ enc)
  -- the outer label
  obtain ⟨o1, o2⟩ := Circ.listFn_decoder Lx (pW Lx g k M q bexp m K ah al Rb nA).labX
    (pE Lx g k M q bexp m K ah al Rb nA) pE_injective
    (fun i a => by rw [pW_labX]; simp [cL, pE]) z he
  set z1 := Circ.listFn dO z
  have hz1g : ∀ t, z1 ((pW Lx g k M q bexp m K ah al Rb nA).indG t) = false := fun t => by
    rw [o2 _ fun a => by rw [pW_indG]; simp [pE, gI], pW_indG]
    exact hg t
  have hz1p : ∀ p, z1 ((pW Lx g k M q bexp m K ah al Rb nA).pI p) = false := fun p => by
    rw [o2 _ fun a => by simp [pE, Wires.pI]]
    exact hp p
  have hz1gB : z1 ∘ gB Lx g k M q bexp m K ah al Rb nA = z ∘ gB Lx g k M q bexp m K ah al Rb nA :=
    funext fun i => o2 _ fun a => by simp [pE, gB, cL]
  have hz1eB : z1 ∘ eB Lx g k M q bexp m K ah al Rb nA = z ∘ eB Lx g k M q bexp m K ah al Rb nA :=
    funext fun i => o2 _ fun a => by simp [pE, eB, cL]
  -- the group
  obtain ⟨g1, g2⟩ := decoder_onehot_gen encG (gB Lx g k M q bexp m K ah al Rb nA)
    (pW Lx g k M q bexp m K ah al Rb nA).indG
    (fun a b h => by simpa [gI] using h)
    (fun i t => by rw [pW_indG]; simp [gB, cL, gI]) z1 hz1g
  set z2 := Circ.listFn dG z1
  have hz2p : ∀ p, z2 ((pW Lx g k M q bexp m K ah al Rb nA).pI p) = false := fun p => by
    rw [g2 _ fun t => by rw [pW_indG]; simp [gI, Wires.pI]]
    exact hz1p p
  have hz2eB : z2 ∘ eB Lx g k M q bexp m K ah al Rb nA = z ∘ eB Lx g k M q bexp m K ah al Rb nA :=
    by rw [← hz1eB]; exact funext fun i => g2 _ fun t => by rw [pW_indG]; simp [gI, eB, cL]
  -- the entry
  obtain ⟨e1, e2⟩ := decoder_onehot_gen enc (eB Lx g k M q bexp m K ah al Rb nA)
    (pW Lx g k M q bexp m K ah al Rb nA).pI
    (fun p p' h => by simpa [Wires.pI] using (pW Lx g k M q bexp m K ah al Rb nA).inj h)
    (fun i p => by simp [eB, cL, Wires.pI]) z2 hz2p
  refine ⟨fun a => ?_, fun i => ?_, fun p => ?_⟩
  · rw [e2 _ fun p => by simp [pE, Wires.pI], g2 _ fun t => by rw [pW_indG]; simp [pE, gI]]
    exact o1 a
  · rw [e2 _ fun p => by simp [gI, Wires.pI], ← pW_indG, g1 i, hz1gB]
  · rw [e1 p, hz2eB]

end DecS

/-! ### The records of the compact packed supply -/

/-- The six compact pending states, as one operator. -/
noncomputable def Wires.sixC {ι : Type*} [Fintype ι] [DecidableEq ι] {L q w : ℕ}
    (W : Wires ι L q 2 w) {A : ℕ} (gg : Bits (Fin A) → Matrix (Fin w) (Fin w) (ZMod 2))
    (b : Fin A → ι) : Op ι :=
  W.pendC gg b (0, 0) * (W.pendC gg b (1, 0) * (W.pendC gg b (0, 1) * (W.pendC gg b (1, 1) *
    (W.pendC gg b (0, 2) * W.pendC gg b (1, 2)))))

lemma Wires.sixC_mul {ι : Type*} [Fintype ι] [DecidableEq ι] {L q w : ℕ}
    (W : Wires ι L q 2 w) {A : ℕ} (gg : Bits (Fin A) → Matrix (Fin w) (Fin w) (ZMod 2))
    (b : Fin A → ι) {K : Type*} (E : Matrix (Bits ι) K ℂ) :
    W.sixC gg b * E = W.pendC gg b (0, 0) * (W.pendC gg b (1, 0) * (W.pendC gg b (0, 1) *
      (W.pendC gg b (1, 1) * (W.pendC gg b (0, 2) * (W.pendC gg b (1, 2) * E))))) := by
  simp only [Wires.sixC, Matrix.mul_assoc]

section RecSup

variable {Lx g k M q bexp m K ah al Rb : ℕ}

/-- **The compact packed supply.** On inputs with clean routing work, stored registers, entry
and group indicators, parent register, parent correction workspace and bank scratch, the
decoders, the packed supply and the reversed decoders take the parent's pending state to the six
pending states of the indicated group and entry, read from the call label by the calls' table,
with the records `teleWeights (R w)` of the single packed consumption. -/
theorem records_pSup
    (tab : Bits (Fin (Lx + g + k)) → Bits (Fin ah) → Bits (Fin al) → Bits (Fin K))
    (encG : Bits (Fin g) ≃ Fin M) (enc : Bits (Fin k) ≃ Fin q × Fin q)
    (m' : Fin M → Fin (nEv q 2) → Fin Rb × Fin Rb) (hm : IsBank m') (rt : Router Rb (nEv q 2))
    (hrt : BatchW.Tests m' rt) {Kc : Type*} [Fintype Kc] [DecidableEq Kc]
    {E : Matrix (Bits (PCW Lx g k M q bexp m K ah al Rb (BatchW.ancN rt.k Rb))) Kc ℂ}
    (hE : ∀ z k', E z k' ≠ 0 →
      (pW Lx g k M q bexp m K ah al Rb (BatchW.ancN rt.k Rb)).Clean z ∧
        (∀ p, z ((pW Lx g k M q bexp m K ah al Rb (BatchW.ancN rt.k Rb)).pI p) = false) ∧
        (∀ a, z (gI Lx g k M q bexp m K ah al Rb (BatchW.ancN rt.k Rb) a) = false) ∧
        z ∘ pR Lx g k M q bexp m K ah al Rb (BatchW.ancN rt.k Rb) = bzero ∧
        (∀ a, z (pE Lx g k M q bexp m K ah al Rb (BatchW.ancN rt.k Rb) a) = false) ∧
        z (pT Lx g k M q bexp m K ah al Rb (BatchW.ancN rt.k Rb)) = false ∧
        BatchW.Clean (z ∘ qF Lx g k M q bexp m K ah al Rb (BatchW.ancN rt.k Rb))) :
    RecordsAre (pSup tab encG enc m' rt)
      (selQ (pW Lx g k M q bexp m K ah al Rb (BatchW.ancN rt.k Rb)).labX
          (pR Lx g k M q bexp m K ah al Rb (BatchW.ancN rt.k Rb))
          (packedQ (wd_pos ah al K) (pGrp tab encG enc) m') *
        Circ.listOp (Circ.hReg (pR Lx g k M q bexp m K ah al Rb (BatchW.ancN rt.k Rb))) * E)
      ((pW Lx g k M q bexp m K ah al Rb (BatchW.ancN rt.k Rb)).sixC (XorLk.Wires.lkF tab)
        (cL Lx g k M q bexp m K ah al Rb (BatchW.ancN rt.k Rb)) * E)
      1 (teleWeights (Rb * LeafCall.wd ah al K)) := by
  have hot : ∀ j, BatchW.bankReg (qF Lx g k M q bexp m K ah al Rb (BatchW.ancN rt.k Rb)) j ≠
      pT Lx g k M q bexp m K ah al Rb (BatchW.ancN rt.k Rb) := fun j => by
    obtain ⟨x, hx⟩ := bankReg_mem (qF Lx g k M q bexp m K ah al Rb (BatchW.ancN rt.k Rb)) j
    rw [hx]
    exact qF_ne_pT x
  have het : ∀ a, pE Lx g k M q bexp m K ah al Rb (BatchW.ancN rt.k Rb) a ≠
      pT Lx g k M q bexp m K ah al Rb (BatchW.ancN rt.k Rb) := fun a => by simp [pE, pT]
  have hb : ∀ i c d β, cL Lx g k M q bexp m K ah al Rb (BatchW.ancN rt.k Rb) i ≠
      (pW Lx g k M q bexp m K ah al Rb (BatchW.ancN rt.k Rb)).yW c d β := fun i c d β => by
    simp [cL, Wires.yW]
  -- the packed supply on decoded inputs
  have hcore : ∀ E' : Matrix (Bits (PCW Lx g k M q bexp m K ah al Rb (BatchW.ancN rt.k Rb))) Kc ℂ,
      (∀ z k', E' z k' ≠ 0 →
        ((pW Lx g k M q bexp m K ah al Rb (BatchW.ancN rt.k Rb)).Clean z ∧
            ∃ s, ∀ p, z ((pW Lx g k M q bexp m K ah al Rb (BatchW.ancN rt.k Rb)).pI p) =
              decide (p = s)) ∧
          z ∘ pR Lx g k M q bexp m K ah al Rb (BatchW.ancN rt.k Rb) = bzero ∧
          GoodInd (pW Lx g k M q bexp m K ah al Rb (BatchW.ancN rt.k Rb)).labX
            (pE Lx g k M q bexp m K ah al Rb (BatchW.ancN rt.k Rb))
            (pT Lx g k M q bexp m K ah al Rb (BatchW.ancN rt.k Rb)) z ∧
          BatchW.Good (z ∘ qF Lx g k M q bexp m K ah al Rb (BatchW.ancN rt.k Rb)) ∧
          ∃ (a : Fin M) (s : Fin q × Fin q),
            (∀ i, z ((pW Lx g k M q bexp m K ah al Rb (BatchW.ancN rt.k Rb)).indG i) =
              decide (i = a)) ∧
            (∀ p, z ((pW Lx g k M q bexp m K ah al Rb (BatchW.ancN rt.k Rb)).pI p) =
              decide (p = s)) ∧
            pData tab encG enc (z ∘ (pW Lx g k M q bexp m K ah al Rb (BatchW.ancN rt.k Rb)).labX)
              a s = XorLk.Wires.lkF tab (z ∘ cL Lx g k M q bexp m K ah al Rb (BatchW.ancN rt.k Rb))) →
      RecordsAre (pCore tab encG enc m' rt)
        (selQ (pW Lx g k M q bexp m K ah al Rb (BatchW.ancN rt.k Rb)).labX
            (pR Lx g k M q bexp m K ah al Rb (BatchW.ancN rt.k Rb))
            (packedQ (wd_pos ah al K) (pGrp tab encG enc) m') *
          Circ.listOp (Circ.hReg (pR Lx g k M q bexp m K ah al Rb (BatchW.ancN rt.k Rb))) * E')
        ((pW Lx g k M q bexp m K ah al Rb (BatchW.ancN rt.k Rb)).sixC (XorLk.Wires.lkF tab)
          (cL Lx g k M q bexp m K ah al Rb (BatchW.ancN rt.k Rb)) * E')
        1 (teleWeights (Rb * LeafCall.wd ah al K)) := by
    intro E' hE'
    have h := (pW Lx g k M q bexp m K ah al Rb (BatchW.ancN rt.k Rb)).records_states_packed
      (evE q 2) (pGrp tab encG enc) (oneTile (nEv q 2) (LeafCall.wd ah al K) (wd_pos ah al K)) m'
      hm rt hrt (wd_pos ah al K) qF_injective (fun e i => rfl) (fun e i => rfl)
      (fun a => (pW_indG a).symm) (fun b hA hB hI x => qF_scr b hA hB hI x) qF_ne_pR
      pR_outside qFeedWires (feedCorr_valid hot het) indep_goodInd_qF indep_goodInd_pOwn
      (fun z k' hz => ⟨(hE' z k' hz).1, (hE' z k' hz).2.1, (hE' z k' hz).2.2.1,
        (hE' z k' hz).2.2.2.1⟩)
    refine h.congr_out ?_
    rw [Matrix.mul_one, Matrix.mul_one, Wires.sixC_mul]
    exact (pW Lx g k M q bexp m K ah al Rb (BatchW.ancN rt.k Rb)).packed_six_on
      (pData tab encG enc) (XorLk.Wires.lkF tab) (cL Lx g k M q bexp m K ah al Rb (BatchW.ancN rt.k Rb))
      hb E' (fun z k' hz => (hE' z k' hz).2.2.2.2)
  -- the decoders commute with the parent's pending state
  have hcl := pDecS_classical (Lx := Lx) (g := g) (k := k) (M := M) (q := q) (bexp := bexp) (m := m)
    (K := K) (ah := ah) (al := al) (Rb := Rb) (nA := BatchW.ancN rt.k Rb) encG enc
  have hPin : Circ.listOp (pDecS Lx g k M q bexp m K ah al Rb (BatchW.ancN rt.k Rb) encG enc) *
      (selQ (pW Lx g k M q bexp m K ah al Rb (BatchW.ancN rt.k Rb)).labX
          (pR Lx g k M q bexp m K ah al Rb (BatchW.ancN rt.k Rb))
          (packedQ (wd_pos ah al K) (pGrp tab encG enc) m') *
        Circ.listOp (Circ.hReg (pR Lx g k M q bexp m K ah al Rb (BatchW.ancN rt.k Rb)))) =
      (selQ (pW Lx g k M q bexp m K ah al Rb (BatchW.ancN rt.k Rb)).labX
          (pR Lx g k M q bexp m K ah al Rb (BatchW.ancN rt.k Rb))
          (packedQ (wd_pos ah al K) (pGrp tab encG enc) m') *
        Circ.listOp (Circ.hReg (pR Lx g k M q bexp m K ah al Rb (BatchW.ancN rt.k Rb)))) *
      Circ.listOp (pDecS Lx g k M q bexp m K ah al Rb (BatchW.ancN rt.k Rb) encG enc) := by
    have h1 : selQ (pW Lx g k M q bexp m K ah al Rb (BatchW.ancN rt.k Rb)).labX
        (pR Lx g k M q bexp m K ah al Rb (BatchW.ancN rt.k Rb))
        (packedQ (wd_pos ah al K) (pGrp tab encG enc) m') *
        Circ.listOp (pDecS Lx g k M q bexp m K ah al Rb (BatchW.ancN rt.k Rb) encG enc) =
        Circ.listOp (pDecS Lx g k M q bexp m K ah al Rb (BatchW.ancN rt.k Rb) encG enc) *
          selQ (pW Lx g k M q bexp m K ah al Rb (BatchW.ancN rt.k Rb)).labX
            (pR Lx g k M q bexp m K ah al Rb (BatchW.ancN rt.k Rb))
            (packedQ (wd_pos ah al K) (pGrp tab encG enc) m') := by
      unfold selQ
      apply comm_mono_id_classical hcl
      intro z
      have e1 : Circ.listFn (pDecS Lx g k M q bexp m K ah al Rb (BatchW.ancN rt.k Rb) encG enc) z ∘
          (pW Lx g k M q bexp m K ah al Rb (BatchW.ancN rt.k Rb)).labX =
          z ∘ (pW Lx g k M q bexp m K ah al Rb (BatchW.ancN rt.k Rb)).labX :=
        funext fun i => pDecS_not encG enc z _ (fun a => by simp [pE, cL])
          (fun a => by simp [gI, cL]) (fun p => by simp [cL, Wires.pI])
      have e2 : Circ.listFn (pDecS Lx g k M q bexp m K ah al Rb (BatchW.ancN rt.k Rb) encG enc) z ∘
          pR Lx g k M q bexp m K ah al Rb (BatchW.ancN rt.k Rb) =
          z ∘ pR Lx g k M q bexp m K ah al Rb (BatchW.ancN rt.k Rb) :=
        funext fun j => pDecS_not encG enc z _ (fun a => by simp [pE, pR])
          (fun a => by simp [gI, pR]) (fun p => by simp [pR, Wires.pI])
      simp only [e1, e2]
    have h2 : Circ.listOp (Circ.hReg (pR Lx g k M q bexp m K ah al Rb (BatchW.ancN rt.k Rb))) *
        Circ.listOp (pDecS Lx g k M q bexp m K ah al Rb (BatchW.ancN rt.k Rb) encG enc) =
        Circ.listOp (pDecS Lx g k M q bexp m K ah al Rb (BatchW.ancN rt.k Rb) encG enc) *
          Circ.listOp (Circ.hReg (pR Lx g k M q bexp m K ah al Rb (BatchW.ancN rt.k Rb))) :=
      listOp_comm_of_disjoint (frame_hReg _) (pDecS_frame encG enc) fun v ⟨j, hj⟩ h => by
        subst hj
        rcases h with ⟨i, hi⟩ | ⟨a, ha⟩ | ⟨a, ha⟩ | ⟨p, hp⟩
        · simp [cL, pR] at hi
        · simp [pE, pR] at ha
        · simp [gI, pR] at ha
        · simp [pR, Wires.pI] at hp
    rw [← Matrix.mul_assoc, ← h1, Matrix.mul_assoc, ← h2, ← Matrix.mul_assoc]
  -- the reversed decoders commute with the six compact pending states
  have hOut : Circ.listOp (pDecS Lx g k M q bexp m K ah al Rb (BatchW.ancN rt.k Rb) encG enc).reverse *
      (pW Lx g k M q bexp m K ah al Rb (BatchW.ancN rt.k Rb)).sixC (XorLk.Wires.lkF tab)
        (cL Lx g k M q bexp m K ah al Rb (BatchW.ancN rt.k Rb)) =
      (pW Lx g k M q bexp m K ah al Rb (BatchW.ancN rt.k Rb)).sixC (XorLk.Wires.lkF tab)
        (cL Lx g k M q bexp m K ah al Rb (BatchW.ancN rt.k Rb)) *
      Circ.listOp (pDecS Lx g k M q bexp m K ah al Rb (BatchW.ancN rt.k Rb) encG enc).reverse := by
    have hC : ∀ cd : Fin 2 × Fin 3,
        Commute (Circ.listOp (pDecS Lx g k M q bexp m K ah al Rb (BatchW.ancN rt.k Rb) encG enc).reverse)
          ((pW Lx g k M q bexp m K ah al Rb (BatchW.ancN rt.k Rb)).pendC (XorLk.Wires.lkF tab)
            (cL Lx g k M q bexp m K ah al Rb (BatchW.ancN rt.k Rb)) cd) := by
      intro cd
      unfold Wires.pendC
      refine Commute.mul_right ?_ ?_
      · unfold selQ
        refine (comm_mono_id_classical (Circ.classical_reverse hcl) fun z => ?_).symm
        have e1 : Circ.listFn (pDecS Lx g k M q bexp m K ah al Rb (BatchW.ancN rt.k Rb) encG enc).reverse
            z ∘ cL Lx g k M q bexp m K ah al Rb (BatchW.ancN rt.k Rb) =
            z ∘ cL Lx g k M q bexp m K ah al Rb (BatchW.ancN rt.k Rb) :=
          funext fun i => pDecS_rev_not encG enc z _ (fun a => by simp [pE, cL])
            (fun a => by simp [gI, cL]) (fun p => by simp [cL, Wires.pI])
        have e2 : Circ.listFn (pDecS Lx g k M q bexp m K ah al Rb (BatchW.ancN rt.k Rb) encG enc).reverse
            z ∘ (pW Lx g k M q bexp m K ah al Rb (BatchW.ancN rt.k Rb)).yW cd.1 cd.2 =
            z ∘ (pW Lx g k M q bexp m K ah al Rb (BatchW.ancN rt.k Rb)).yW cd.1 cd.2 :=
          funext fun β => pDecS_rev_not encG enc z _ (fun a => by simp [pE, Wires.yW])
            (fun a => by simp [gI, Wires.yW]) (fun p => by simp [Wires.yW, Wires.pI])
        simp only [e1, e2]
      · exact listOp_comm_of_disjoint (fun x hx => pDecS_frame encG enc x (List.mem_reverse.1 hx))
          (frame_hReg _) fun v h ⟨β, hβ⟩ => by
            subst hβ
            rcases h with ⟨i, hi⟩ | ⟨a, ha⟩ | ⟨a, ha⟩ | ⟨p, hp⟩
            · simp [cL, Wires.yW] at hi
            · simp [pE, Wires.yW] at ha
            · simp [gI, Wires.yW] at ha
            · simp [Wires.yW, Wires.pI] at hp
    exact ((hC _).mul_right ((hC _).mul_right ((hC _).mul_right ((hC _).mul_right
      ((hC _).mul_right (hC _)))))).eq
  refine records_around hcl (pCore tab encG enc m' rt) hPin hOut ?_ hcore hE
  -- the decoded rows
  rintro z ⟨hCl, hp0, hg0, hr0, he0, ht0, hbc⟩
  obtain ⟨d1, d2, d3⟩ := pDecS_effect (nA := BatchW.ancN rt.k Rb) encG enc z hp0 hg0 he0
  have hnot : ∀ v, (∀ a, pE Lx g k M q bexp m K ah al Rb (BatchW.ancN rt.k Rb) a ≠ v) →
      (∀ a, gI Lx g k M q bexp m K ah al Rb (BatchW.ancN rt.k Rb) a ≠ v) →
      (∀ p, (pW Lx g k M q bexp m K ah al Rb (BatchW.ancN rt.k Rb)).pI p ≠ v) →
      Circ.listFn (pDecS Lx g k M q bexp m K ah al Rb (BatchW.ancN rt.k Rb) encG enc) z v = z v :=
    fun v h1 h2 h3 => pDecS_not encG enc z v h1 h2 h3
  have hW : ∀ r, Circ.listFn (pDecS Lx g k M q bexp m K ah al Rb (BatchW.ancN rt.k Rb) encG enc) z
      ((pW Lx g k M q bexp m K ah al Rb (BatchW.ancN rt.k Rb)).e (.inr (.inr r))) =
      z ((pW Lx g k M q bexp m K ah al Rb (BatchW.ancN rt.k Rb)).e (.inr (.inr r))) := fun r =>
    hnot _ (fun a => by simp [pE]) (fun a => by simp [gI]) (fun p => by simp [Wires.pI])
  have hlabX : Circ.listFn (pDecS Lx g k M q bexp m K ah al Rb (BatchW.ancN rt.k Rb) encG enc) z ∘
      (pW Lx g k M q bexp m K ah al Rb (BatchW.ancN rt.k Rb)).labX =
      z ∘ (pW Lx g k M q bexp m K ah al Rb (BatchW.ancN rt.k Rb)).labX :=
    funext fun i => hnot _ (fun a => by simp [pE, cL]) (fun a => by simp [gI, cL])
      (fun p => by simp [cL, Wires.pI])
  have hgB : Circ.listFn (pDecS Lx g k M q bexp m K ah al Rb (BatchW.ancN rt.k Rb) encG enc) z ∘
      gB Lx g k M q bexp m K ah al Rb (BatchW.ancN rt.k Rb) =
      z ∘ gB Lx g k M q bexp m K ah al Rb (BatchW.ancN rt.k Rb) :=
    funext fun i => hnot _ (fun a => by simp [pE, gB, cL]) (fun a => by simp [gI, gB, cL])
      (fun p => by simp [gB, cL, Wires.pI])
  have heB : Circ.listFn (pDecS Lx g k M q bexp m K ah al Rb (BatchW.ancN rt.k Rb) encG enc) z ∘
      eB Lx g k M q bexp m K ah al Rb (BatchW.ancN rt.k Rb) =
      z ∘ eB Lx g k M q bexp m K ah al Rb (BatchW.ancN rt.k Rb) :=
    funext fun i => hnot _ (fun a => by simp [pE, eB, cL]) (fun a => by simp [gI, eB, cL])
      (fun p => by simp [eB, cL, Wires.pI])
  have hqF : ∀ b, (∀ a, b ≠ BatchW.ind a) →
      Circ.listFn (pDecS Lx g k M q bexp m K ah al Rb (BatchW.ancN rt.k Rb) encG enc) z
        (qF Lx g k M q bexp m K ah al Rb (BatchW.ancN rt.k Rb) b) =
      z (qF Lx g k M q bexp m K ah al Rb (BatchW.ancN rt.k Rb) b) := by
    intro b hb
    cases b with
    | ind a => exact absurd rfl (hb a)
    | iL _ k' => exact k'.elim0
    | iR _ k' => exact k'.elim0
    | _ =>
      exact hnot _ (fun a => by simp [qF, pE, Wires.sW])
        (fun a => by simp [qF, gI, Wires.sW]) (fun p => by simp [qF, Wires.pI, Wires.sW])
  refine ⟨⟨?_, enc (z ∘ eB Lx g k M q bexp m K ah al Rb (BatchW.ancN rt.k Rb)), d3⟩, ?_,
    ⟨fun a => ?_, ?_⟩, ⟨?_, encG (z ∘ gB Lx g k M q bexp m K ah al Rb (BatchW.ancN rt.k Rb)),
      fun a' => ?_⟩, encG (z ∘ gB Lx g k M q bexp m K ah al Rb (BatchW.ancN rt.k Rb)),
    enc (z ∘ eB Lx g k M q bexp m K ah al Rb (BatchW.ancN rt.k Rb)), fun i => ?_, d3, ?_⟩
  · obtain ⟨c1, c2, c3, c4, c5⟩ := hCl
    exact ⟨fun a => (hW _).trans (c1 a), fun b => (hW _).trans (c2 b),
      fun p => (hW _).trans (c3 p), fun p => (hW _).trans (c4 p),
      fun c k' β => (hW _).trans (c5 c k' β)⟩
  · funext j
    rw [Function.comp_apply, hnot _ (fun a => by simp [pE, pR]) (fun a => by simp [gI, pR])
      (fun p => by simp [pR, Wires.pI])]
    exact congrFun hr0 j
  · rw [d1 a, hlabX]
  · rw [hnot _ (fun a => by simp [pE, pT]) (fun a => by simp [gI, pT])
      (fun p => by simp [pT, Wires.pI])]
    exact ht0
  · obtain ⟨b1, b2, b3, b4, b5, b6, b7⟩ := hbc
    refine ⟨fun t i => ?_, fun t i => ?_, fun t k' => k'.elim0, fun t k' => k'.elim0,
      fun r i => ?_, fun r i => ?_, fun n => ?_⟩
    · rw [Function.comp_apply, hqF _ fun a h => by cases h]; exact b1 t i
    · rw [Function.comp_apply, hqF _ fun a h => by cases h]; exact b2 t i
    · rw [Function.comp_apply, hqF _ fun a h => by cases h]; exact b5 r i
    · rw [Function.comp_apply, hqF _ fun a h => by cases h]; exact b6 r i
    · rw [Function.comp_apply, hqF _ fun a h => by cases h]; exact b7 n
  · show Circ.listFn (pDecS Lx g k M q bexp m K ah al Rb (BatchW.ancN rt.k Rb) encG enc) z
      (gI Lx g k M q bexp m K ah al Rb (BatchW.ancN rt.k Rb) a') = _
    exact d2 a'
  · rw [pW_indG]
    exact d2 i
  · have hcL : Circ.listFn (pDecS Lx g k M q bexp m K ah al Rb (BatchW.ancN rt.k Rb) encG enc) z ∘
        cL Lx g k M q bexp m K ah al Rb (BatchW.ancN rt.k Rb) =
        z ∘ cL Lx g k M q bexp m K ah al Rb (BatchW.ancN rt.k Rb) :=
      funext fun i => hnot _ (fun a => by simp [pE, cL]) (fun a => by simp [gI, cL])
        (fun p => by simp [cL, Wires.pI])
    rw [hlabX, hcL]
    exact pData_label tab encG enc z

end RecSup

/-! ### Erasing indicators past the three calls -/

section CommGen

variable {κ : Type*} [Fintype κ] [DecidableEq κ] {bexp m K L ah al : ℕ}
  {C : Type} [Fintype C] [DecidableEq C] {Lk : Bits (Fin K) → Bits (Fin m) → Micro.LSt}

/-- **The three placed selected leaf operators commute with a reversed classical list** that
changes only wires `T` outside their kernels and leaf data, as a function of wires `S` outside
their leaf data. -/
lemma comm_leafS_gen (φ : Fin 3 → SelLeaf.SW bexp m K L ah al C → κ)
    (hφ : ∀ d, Function.Injective (φ d)) {gs : List (Gate κ)}
    (hcl : ∀ x ∈ gs, Circ.Classical x) {S T : κ → Prop}
    (hfr : Circ.Frame gs.reverse (fun v => S v ∨ T v))
    (hT : ∀ z v, ¬ T v → Circ.listFn gs.reverse z v = z v)
    (hSU : ∀ d v (o : Micro.QL bexp m), S v → φ d (SelLeaf.qW o) ≠ v)
    (hTU : ∀ d v, T v → ∀ w, (∀ c, SelLeaf.cW c ≠ w) → φ d w ≠ v)
    (tab : Bits (Fin L) → Bits (Fin ah) → Bits (Fin al) → Bits (Fin K)) :
    Circ.listOp gs.reverse * (leafS φ tab Lk 2 * leafS φ tab Lk 1 * leafS φ tab Lk 0) =
      (leafS φ tab Lk 2 * leafS φ tab Lk 1 * leafS φ tab Lk 0) * Circ.listOp gs.reverse := by
  have hinv : ∀ d, ∀ y x, leafS φ tab Lk d (Circ.listFn gs.reverse y)
      (Circ.listFn gs.reverse x) = leafS φ tab Lk d y x := by
    intro d
    refine inv_of_local (U := fun v => ∃ o, φ d (SelLeaf.qW o) = v) hfr hT
      (fun v hv ⟨o, ho⟩ => hSU d v o hv ho)
      (fun v hv ⟨o, ho⟩ => hTU d v hv _ (fun c => by wires2) ho)
      (fun y x => liftOp_selOp_eq (hφ d) tab _ y x) ?_
    intro y x y' x' hy hx
    have hw : ∀ (z z' : Bits κ), (∀ v, ¬ T v → z v = z' v) →
        ∀ w, (∀ c, SelLeaf.cW c ≠ w) → z (φ d w) = z' (φ d w) :=
      fun z z' h w hw => h _ fun hTw => hTU d _ hTw w hw rfl
    unfold selKer
    have e1 : x ∘ φ d ∘ (SelLeaf.W false).lab = x' ∘ φ d ∘ (SelLeaf.W false).lab :=
      funext fun i => hw x x' hx _ fun c => by wires2
    have e2 : x ∘ φ d ∘ (SelLeaf.W false).hi = x' ∘ φ d ∘ (SelLeaf.W false).hi :=
      funext fun i => hw x x' hx _ fun c => by wires2
    have e3 : x ∘ φ d ∘ (SelLeaf.W false).lo = x' ∘ φ d ∘ (SelLeaf.W false).lo :=
      funext fun i => hw x x' hx _ fun c => by wires2
    have e4 : x ∘ φ d ∘ SelLeaf.modeW = x' ∘ φ d ∘ SelLeaf.modeW :=
      funext fun i => hw x x' hx _ fun c => by wires2
    have e5 : y ∘ φ d ∘ SelLeaf.qW = y' ∘ φ d ∘ SelLeaf.qW :=
      funext fun i => hw y y' hy _ fun c => by wires2
    have e6 : x ∘ φ d ∘ SelLeaf.qW = x' ∘ φ d ∘ SelLeaf.qW :=
      funext fun i => hw x x' hx _ fun c => by wires2
    rw [e1, e2, e3, e4, e5, e6]
  exact comm_classical_of_inv (Circ.classical_reverse hcl)
    (inv_mul (inv_mul (hinv 2) (hinv 1)) (hinv 0))

end CommGen

/-! ### The packed parent feeding three selected calls -/

section Full

variable {Lx g k M q bexp m K ah al Rb : ℕ}
variable {P : BProg (Fin (K + m)) (Micro.nD bexp m K) (Micro.DecO bexp)}
  {Lk : Bits (Fin K) → Bits (Fin m) → Micro.LSt}

variable (P) in
/-- **The circuit**: the decoder of the call label, the compact packed supply, three selected
calls with indicator-loaded lookup corrections on the six slots, and the decoder reversed. -/
noncomputable def pFull
    (tab : Bits (Fin (Lx + g + k)) → Bits (Fin ah) → Bits (Fin al) → Bits (Fin K))
    (encG : Bits (Fin g) ≃ Fin M) (enc : Bits (Fin k) ≃ Fin q × Fin q)
    (m' : Fin M → Fin (nEv q 2) → Fin Rb × Fin Rb) (rt : Router Rb (nEv q 2)) :
    Circ (PCW Lx g k M q bexp m K ah al Rb (BatchW.ancN rt.k Rb)) :=
  (Circ.ofList (pDecC Lx g k M q bexp m K ah al Rb (BatchW.ancN rt.k Rb))).seq
    (((((pSup tab encG enc m' rt).seq
      ((SelLeaf.call P (SelLeaf.corrInd tab false) (SelLeaf.corrInd tab true)).map
        (qP Lx g k M q bexp m K ah al Rb (BatchW.ancN rt.k Rb) 0))).seq
      ((SelLeaf.call P (SelLeaf.corrInd tab false) (SelLeaf.corrInd tab true)).map
        (qP Lx g k M q bexp m K ah al Rb (BatchW.ancN rt.k Rb) 1))).seq
      ((SelLeaf.call P (SelLeaf.corrInd tab false) (SelLeaf.corrInd tab true)).map
        (qP Lx g k M q bexp m K ah al Rb (BatchW.ancN rt.k Rb) 2))).seq
      (Circ.ofList (pDecC Lx g k M q bexp m K ah al Rb (BatchW.ancN rt.k Rb)).reverse))

/-- **The records of the packed parent feeding three calls.** On inputs with clean routing work,
stored registers, entry and group indicators, parent register, both correction workspaces and
bank scratch, and good calls (clean program register, temporaries, lookup scratch and the six
slots), and otherwise arbitrary: the circuit takes the parent's pending state to `S₂ S₁ S₀`, the
three calls applied to the indicated entries, with the records `teleWeights (R w + 6w)`: the
packed parent is charged once. -/
theorem records_pFull (hP : ∀ p a, P.eval (Micro.decIn m K p a) = Micro.decOut bexp (Lk p a))
    (tab : Bits (Fin (Lx + g + k)) → Bits (Fin ah) → Bits (Fin al) → Bits (Fin K))
    (encG : Bits (Fin g) ≃ Fin M) (enc : Bits (Fin k) ≃ Fin q × Fin q)
    (m' : Fin M → Fin (nEv q 2) → Fin Rb × Fin Rb) (hm : IsBank m') (rt : Router Rb (nEv q 2))
    (hrt : BatchW.Tests m' rt) {Kc : Type*} [Fintype Kc] [DecidableEq Kc]
    {E₀ : Matrix (Bits (PCW Lx g k M q bexp m K ah al Rb (BatchW.ancN rt.k Rb))) Kc ℂ}
    (hE : ∀ z k', E₀ z k' ≠ 0 →
      ((pW Lx g k M q bexp m K ah al Rb (BatchW.ancN rt.k Rb)).Clean z ∧
        (∀ p, z ((pW Lx g k M q bexp m K ah al Rb (BatchW.ancN rt.k Rb)).pI p) = false) ∧
        (∀ a, z (gI Lx g k M q bexp m K ah al Rb (BatchW.ancN rt.k Rb) a) = false) ∧
        z ∘ pR Lx g k M q bexp m K ah al Rb (BatchW.ancN rt.k Rb) = bzero ∧
        (∀ a, z (pE Lx g k M q bexp m K ah al Rb (BatchW.ancN rt.k Rb) a) = false) ∧
        z (pT Lx g k M q bexp m K ah al Rb (BatchW.ancN rt.k Rb)) = false ∧
        BatchW.Clean (z ∘ qF Lx g k M q bexp m K ah al Rb (BatchW.ancN rt.k Rb))) ∧
      ((∀ a, z (cE Lx g k M q bexp m K ah al Rb (BatchW.ancN rt.k Rb) a) = false) ∧
        z (cT Lx g k M q bexp m K ah al Rb (BatchW.ancN rt.k Rb)) = false) ∧
      ∀ d, SelLeaf.Good (z ∘ qP Lx g k M q bexp m K ah al Rb (BatchW.ancN rt.k Rb) d)) :
    RecordsAre (pFull P tab encG enc m' rt)
      (selQ (pW Lx g k M q bexp m K ah al Rb (BatchW.ancN rt.k Rb)).labX
          (pR Lx g k M q bexp m K ah al Rb (BatchW.ancN rt.k Rb))
          (packedQ (wd_pos ah al K) (pGrp tab encG enc) m') *
        Circ.listOp (Circ.hReg (pR Lx g k M q bexp m K ah al Rb (BatchW.ancN rt.k Rb))) * E₀)
      (leafS (qP Lx g k M q bexp m K ah al Rb (BatchW.ancN rt.k Rb)) tab Lk 2 *
        leafS (qP Lx g k M q bexp m K ah al Rb (BatchW.ancN rt.k Rb)) tab Lk 1 *
          leafS (qP Lx g k M q bexp m K ah al Rb (BatchW.ancN rt.k Rb)) tab Lk 0 * E₀)
      1 (teleWeights (Rb * LeafCall.wd ah al K + (LeafCall.wd ah al K + LeafCall.wd ah al K) +
        (LeafCall.wd ah al K + LeafCall.wd ah al K) +
        (LeafCall.wd ah al K + LeafCall.wd ah al K))) := by
  -- the inner circuit: supply and calls, on inputs with the calls' indicators decoded
  have hinner : ∀ E : Matrix (Bits (PCW Lx g k M q bexp m K ah al Rb (BatchW.ancN rt.k Rb))) Kc ℂ,
      (∀ z k', E z k' ≠ 0 →
        ((pW Lx g k M q bexp m K ah al Rb (BatchW.ancN rt.k Rb)).Clean z ∧
          (∀ p, z ((pW Lx g k M q bexp m K ah al Rb (BatchW.ancN rt.k Rb)).pI p) = false) ∧
          (∀ a, z (gI Lx g k M q bexp m K ah al Rb (BatchW.ancN rt.k Rb) a) = false) ∧
          z ∘ pR Lx g k M q bexp m K ah al Rb (BatchW.ancN rt.k Rb) = bzero ∧
          (∀ a, z (pE Lx g k M q bexp m K ah al Rb (BatchW.ancN rt.k Rb) a) = false) ∧
          z (pT Lx g k M q bexp m K ah al Rb (BatchW.ancN rt.k Rb)) = false ∧
          BatchW.Clean (z ∘ qF Lx g k M q bexp m K ah al Rb (BatchW.ancN rt.k Rb))) ∧
        ∀ d, SelLeaf.Good (z ∘ qP Lx g k M q bexp m K ah al Rb (BatchW.ancN rt.k Rb) d) ∧
          GoodInd SelLeaf.labW SelLeaf.eInd SelLeaf.tInd
            (z ∘ qP Lx g k M q bexp m K ah al Rb (BatchW.ancN rt.k Rb) d)) →
      RecordsAre ((((pSup tab encG enc m' rt).seq
          ((SelLeaf.call P (SelLeaf.corrInd tab false) (SelLeaf.corrInd tab true)).map
            (qP Lx g k M q bexp m K ah al Rb (BatchW.ancN rt.k Rb) 0))).seq
          ((SelLeaf.call P (SelLeaf.corrInd tab false) (SelLeaf.corrInd tab true)).map
            (qP Lx g k M q bexp m K ah al Rb (BatchW.ancN rt.k Rb) 1))).seq
          ((SelLeaf.call P (SelLeaf.corrInd tab false) (SelLeaf.corrInd tab true)).map
            (qP Lx g k M q bexp m K ah al Rb (BatchW.ancN rt.k Rb) 2)))
        (selQ (pW Lx g k M q bexp m K ah al Rb (BatchW.ancN rt.k Rb)).labX
            (pR Lx g k M q bexp m K ah al Rb (BatchW.ancN rt.k Rb))
            (packedQ (wd_pos ah al K) (pGrp tab encG enc) m') *
          Circ.listOp (Circ.hReg (pR Lx g k M q bexp m K ah al Rb (BatchW.ancN rt.k Rb))) * E)
        (leafS (qP Lx g k M q bexp m K ah al Rb (BatchW.ancN rt.k Rb)) tab Lk 2 *
          leafS (qP Lx g k M q bexp m K ah al Rb (BatchW.ancN rt.k Rb)) tab Lk 1 *
            leafS (qP Lx g k M q bexp m K ah al Rb (BatchW.ancN rt.k Rb)) tab Lk 0 * E)
        1 (teleWeights (Rb * LeafCall.wd ah al K + (LeafCall.wd ah al K + LeafCall.wd ah al K) +
          (LeafCall.wd ah al K + LeafCall.wd ah al K) +
          (LeafCall.wd ah al K + LeafCall.wd ah al K))) := by
    intro E hE'
    have hs := records_pSup tab encG enc m' hm rt hrt (E := E) fun z k' hz => (hE' z k' hz).1
    have hs' := hs.congr_out (E₁ := (pW Lx g k M q bexp m K ah al Rb (BatchW.ancN rt.k Rb)).pendC
        (XorLk.Wires.lkF tab) (cL Lx g k M q bexp m K ah al Rb (BatchW.ancN rt.k Rb)) (0, 0) *
      ((pW Lx g k M q bexp m K ah al Rb (BatchW.ancN rt.k Rb)).pendC
        (XorLk.Wires.lkF tab) (cL Lx g k M q bexp m K ah al Rb (BatchW.ancN rt.k Rb)) (1, 0) *
      ((pW Lx g k M q bexp m K ah al Rb (BatchW.ancN rt.k Rb)).pendC
        (XorLk.Wires.lkF tab) (cL Lx g k M q bexp m K ah al Rb (BatchW.ancN rt.k Rb)) (0, 1) *
      ((pW Lx g k M q bexp m K ah al Rb (BatchW.ancN rt.k Rb)).pendC
        (XorLk.Wires.lkF tab) (cL Lx g k M q bexp m K ah al Rb (BatchW.ancN rt.k Rb)) (1, 1) *
      ((pW Lx g k M q bexp m K ah al Rb (BatchW.ancN rt.k Rb)).pendC
        (XorLk.Wires.lkF tab) (cL Lx g k M q bexp m K ah al Rb (BatchW.ancN rt.k Rb)) (0, 2) *
      ((pW Lx g k M q bexp m K ah al Rb (BatchW.ancN rt.k Rb)).pendC
        (XorLk.Wires.lkF tab) (cL Lx g k M q bexp m K ah al Rb (BatchW.ancN rt.k Rb)) (1, 2) *
          E)))))) (V₁ := 1) (by rw [Wires.sixC_mul])
    have h := placed_calls hP (pW Lx g k M q bexp m K ah al Rb (BatchW.ancN rt.k Rb)) tab
      (cL Lx g k M q bexp m K ah al Rb (BatchW.ancN rt.k Rb))
      (qP Lx g k M q bexp m K ah al Rb (BatchW.ancN rt.k Rb)) qP_injective qP_lab qP_res₀ qP_res₁
      qP_slot qP_data (fun _ => SelLeaf.corrInd tab false) (fun _ => SelLeaf.corrInd tab true)
      (fun _ => GoodInd SelLeaf.labW SelLeaf.eInd SelLeaf.tInd)
      (fun _ => feedCorr_valid (SelLeaf.port_ne_tInd false) SelLeaf.eInd_ne_tInd)
      (fun _ => feedCorr_valid (SelLeaf.port_ne_tInd true) SelLeaf.eInd_ne_tInd)
      (fun _ => SelLeaf.readsLC_goodInd) hs' (fun z k' hz => (hE' z k' hz).2)
    rw [teleWeights_seq, teleWeights_seq, teleWeights_seq] at h
    refine h.congr_out ?_
    simp only [Matrix.mul_one, Matrix.mul_assoc]
  -- the decoder of the call label around it
  have hclC : ∀ x ∈ pDecC Lx g k M q bexp m K ah al Rb (BatchW.ancN rt.k Rb), Circ.Classical x :=
    Circ.decoder_classical _ _ _
  have hfrC := Circ.decoder_frame (Lx + g + k) (cL Lx g k M q bexp m K ah al Rb (BatchW.ancN rt.k Rb))
    (cE Lx g k M q bexp m K ah al Rb (BatchW.ancN rt.k Rb))
  have hnotC : ∀ z v, (∀ a, cE Lx g k M q bexp m K ah al Rb (BatchW.ancN rt.k Rb) a ≠ v) →
      Circ.listFn (pDecC Lx g k M q bexp m K ah al Rb (BatchW.ancN rt.k Rb)) z v = z v :=
    fun z v hv => listFn_decoder_of_not _ _ z v hv
  have hnotCr : ∀ z v, (∀ a, cE Lx g k M q bexp m K ah al Rb (BatchW.ancN rt.k Rb) a ≠ v) →
      Circ.listFn (pDecC Lx g k M q bexp m K ah al Rb (BatchW.ancN rt.k Rb)).reverse z v = z v :=
    fun z v hv => listFn_decoder_rev_of_not _ _ z v hv
  have hPinC : Circ.listOp (pDecC Lx g k M q bexp m K ah al Rb (BatchW.ancN rt.k Rb)) *
      (selQ (pW Lx g k M q bexp m K ah al Rb (BatchW.ancN rt.k Rb)).labX
          (pR Lx g k M q bexp m K ah al Rb (BatchW.ancN rt.k Rb))
          (packedQ (wd_pos ah al K) (pGrp tab encG enc) m') *
        Circ.listOp (Circ.hReg (pR Lx g k M q bexp m K ah al Rb (BatchW.ancN rt.k Rb)))) =
      (selQ (pW Lx g k M q bexp m K ah al Rb (BatchW.ancN rt.k Rb)).labX
          (pR Lx g k M q bexp m K ah al Rb (BatchW.ancN rt.k Rb))
          (packedQ (wd_pos ah al K) (pGrp tab encG enc) m') *
        Circ.listOp (Circ.hReg (pR Lx g k M q bexp m K ah al Rb (BatchW.ancN rt.k Rb)))) *
      Circ.listOp (pDecC Lx g k M q bexp m K ah al Rb (BatchW.ancN rt.k Rb)) := by
    have h1 : selQ (pW Lx g k M q bexp m K ah al Rb (BatchW.ancN rt.k Rb)).labX
        (pR Lx g k M q bexp m K ah al Rb (BatchW.ancN rt.k Rb))
        (packedQ (wd_pos ah al K) (pGrp tab encG enc) m') *
        Circ.listOp (pDecC Lx g k M q bexp m K ah al Rb (BatchW.ancN rt.k Rb)) =
        Circ.listOp (pDecC Lx g k M q bexp m K ah al Rb (BatchW.ancN rt.k Rb)) *
          selQ (pW Lx g k M q bexp m K ah al Rb (BatchW.ancN rt.k Rb)).labX
            (pR Lx g k M q bexp m K ah al Rb (BatchW.ancN rt.k Rb))
            (packedQ (wd_pos ah al K) (pGrp tab encG enc) m') := by
      unfold selQ
      apply comm_mono_id_classical hclC
      intro z
      have e1 : Circ.listFn (pDecC Lx g k M q bexp m K ah al Rb (BatchW.ancN rt.k Rb)) z ∘
          (pW Lx g k M q bexp m K ah al Rb (BatchW.ancN rt.k Rb)).labX =
          z ∘ (pW Lx g k M q bexp m K ah al Rb (BatchW.ancN rt.k Rb)).labX :=
        funext fun i => hnotC z _ fun a => by simp [cE, cL]
      have e2 : Circ.listFn (pDecC Lx g k M q bexp m K ah al Rb (BatchW.ancN rt.k Rb)) z ∘
          pR Lx g k M q bexp m K ah al Rb (BatchW.ancN rt.k Rb) =
          z ∘ pR Lx g k M q bexp m K ah al Rb (BatchW.ancN rt.k Rb) :=
        funext fun j => hnotC z _ fun a => by simp [cE, pR]
      simp only [e1, e2]
    have h2 : Circ.listOp (Circ.hReg (pR Lx g k M q bexp m K ah al Rb (BatchW.ancN rt.k Rb))) *
        Circ.listOp (pDecC Lx g k M q bexp m K ah al Rb (BatchW.ancN rt.k Rb)) =
        Circ.listOp (pDecC Lx g k M q bexp m K ah al Rb (BatchW.ancN rt.k Rb)) *
          Circ.listOp (Circ.hReg (pR Lx g k M q bexp m K ah al Rb (BatchW.ancN rt.k Rb))) :=
      listOp_comm_of_disjoint (frame_hReg _) hfrC fun v ⟨j, hj⟩ h => by
        subst hj
        rcases h with ⟨i, hi⟩ | ⟨a, ha⟩
        · simp [cL, pR] at hi
        · simp [cE, pR] at ha
    rw [← Matrix.mul_assoc, ← h1, Matrix.mul_assoc, ← h2, ← Matrix.mul_assoc]
  have hOutC := comm_leafS_gen (Lk := Lk) (qP Lx g k M q bexp m K ah al Rb (BatchW.ancN rt.k Rb))
    qP_injective hclC (S := fun v => ∃ i, cL Lx g k M q bexp m K ah al Rb (BatchW.ancN rt.k Rb) i = v)
    (T := fun v => ∃ a, cE Lx g k M q bexp m K ah al Rb (BatchW.ancN rt.k Rb) a = v)
    (fun x hx => hfrC x (List.mem_reverse.1 hx))
    (fun z v hv => hnotCr z v fun a h => hv ⟨a, h⟩)
    (fun d v o ⟨i, hi⟩ h => by
      rw [← hi, ← qP_lab d i] at h
      exact absurd (qP_injective d h) (by wires2))
    (fun d v ⟨a, ha⟩ w hw h => cE_ne_qP d a w hw (ha.trans h.symm)) tab
  refine records_around hclC _ hPinC hOutC ?_ hinner hE
  rintro z ⟨h0, ⟨hc0, htc⟩, hG⟩
  have hdec := Circ.listFn_decoder (Lx + g + k) (cL Lx g k M q bexp m K ah al Rb (BatchW.ancN rt.k Rb))
    (cE Lx g k M q bexp m K ah al Rb (BatchW.ancN rt.k Rb)) cE_injective
    (fun i a => by simp [cL, cE]) z hc0
  have hd1 : ∀ a, Circ.listFn (pDecC Lx g k M q bexp m K ah al Rb (BatchW.ancN rt.k Rb)) z
      (cE Lx g k M q bexp m K ah al Rb (BatchW.ancN rt.k Rb) a) =
      decide (z ∘ cL Lx g k M q bexp m K ah al Rb (BatchW.ancN rt.k Rb) = a) := hdec.1
  have hcL : Circ.listFn (pDecC Lx g k M q bexp m K ah al Rb (BatchW.ancN rt.k Rb)) z ∘
      cL Lx g k M q bexp m K ah al Rb (BatchW.ancN rt.k Rb) =
      z ∘ cL Lx g k M q bexp m K ah al Rb (BatchW.ancN rt.k Rb) :=
    funext fun i => hnotC z _ fun a => by simp [cE, cL]
  obtain ⟨hCl, hp0, hg0, hr0, he0, ht0, hbc⟩ := h0
  have hW : ∀ r, Circ.listFn (pDecC Lx g k M q bexp m K ah al Rb (BatchW.ancN rt.k Rb)) z
      ((pW Lx g k M q bexp m K ah al Rb (BatchW.ancN rt.k Rb)).e (.inr r)) =
      z ((pW Lx g k M q bexp m K ah al Rb (BatchW.ancN rt.k Rb)).e (.inr r)) := fun r =>
    hnotC z _ fun a => by simp [cE]
  refine ⟨⟨?_, fun p => (hW _).trans (hp0 p), fun a => ?_, ?_, fun a => ?_, ?_, ?_⟩,
    fun d => ⟨?_, fun a => ?_, ?_⟩⟩
  · obtain ⟨c1, c2, c3, c4, c5⟩ := hCl
    exact ⟨fun a => (hW _).trans (c1 a), fun b => (hW _).trans (c2 b),
      fun p => (hW _).trans (c3 p), fun p => (hW _).trans (c4 p),
      fun c k' β => (hW _).trans (c5 c k' β)⟩
  · rw [hnotC z _ fun b => by simp [cE, gI]]
    exact hg0 a
  · funext j
    rw [Function.comp_apply, hnotC z _ fun a => by simp [cE, pR]]
    exact congrFun hr0 j
  · rw [hnotC z _ fun b => by simp [cE, pE]]
    exact he0 a
  · rw [hnotC z _ fun b => by simp [cE, pT]]
    exact ht0
  · obtain ⟨b1, b2, b3, b4, b5, b6, b7⟩ := hbc
    have hq : ∀ x, Circ.listFn (pDecC Lx g k M q bexp m K ah al Rb (BatchW.ancN rt.k Rb)) z
        (qF Lx g k M q bexp m K ah al Rb (BatchW.ancN rt.k Rb) x) =
        z (qF Lx g k M q bexp m K ah al Rb (BatchW.ancN rt.k Rb) x) := by
      intro x
      cases x with
      | iL _ k' => exact k'.elim0
      | iR _ k' => exact k'.elim0
      | _ => exact hnotC z _ fun a => by simp [cE, qF, gI, Wires.sW]
    exact ⟨fun t i => (hq _).trans (b1 t i), fun t i => (hq _).trans (b2 t i),
      fun t k' => k'.elim0, fun t k' => k'.elim0, fun r i => (hq _).trans (b5 r i),
      fun r i => (hq _).trans (b6 r i), fun n => (hq _).trans (b7 n)⟩
  · refine (good_congr_C (y := z ∘ qP Lx g k M q bexp m K ah al Rb (BatchW.ancN rt.k Rb) d)
      fun v hv => ?_).1 (hG d)
    exact (hnotC z _ fun a h => cE_ne_qP d a v hv h).symm
  · show Circ.listFn (pDecC Lx g k M q bexp m K ah al Rb (BatchW.ancN rt.k Rb)) z
      (cE Lx g k M q bexp m K ah al Rb (BatchW.ancN rt.k Rb) a) = _
    rw [hd1 a]
    congr 2
    exact hcL.symm
  · show Circ.listFn (pDecC Lx g k M q bexp m K ah al Rb (BatchW.ancN rt.k Rb)) z
      (cT Lx g k M q bexp m K ah al Rb (BatchW.ancN rt.k Rb)) = false
    rw [hnotC z _ fun a => by simp [cE, cT]]
    exact htc

/-- **Counts of the packed parent feeding three calls**: the decoders of the call label, the
outer label, the group bits and the entry bits with their reversals, the supply with the packed
parent (`counts_states_packed`, `H = 2`, no Toffoli gates in its corrections), and three calls,
each with two lookups and the leaf circuit. -/
theorem counts_pFull_gen (hK : 1 ≤ K)
    (tab : Bits (Fin (Lx + g + k)) → Bits (Fin ah) → Bits (Fin al) → Bits (Fin K))
    (encG : Bits (Fin g) ≃ Fin M) (enc : Bits (Fin k) ≃ Fin q × Fin q)
    (m' : Fin M → Fin (nEv q 2) → Fin Rb × Fin Rb) (rt : Router Rb (nEv q 2)) :
    (pFull P tab encG enc m' rt).tofCount ≤
        2 * (2 ^ (Lx + g + k) - 1) + 2 * ((2 ^ Lx - 1) + ((2 ^ g - 1) + (2 ^ k - 1))) +
          (2 * (2 * (LeafCall.wd ah al K + LeafCall.wd ah al K) * (3 * (q * q) + 2 * q)) +
            2 * (2 * (LeafCall.wd ah al K * (2 * (rt.k * 2 ^ rt.k) + 3 * Rb)))) +
          3 * (2 * (6 * LeafCall.wd ah al K) + (Micro.leafCirc P).tofCount) ∧
      (pFull P tab encG enc m' rt).opCount ≤
        2 * (2 ^ (Lx + g + k + 1) - 1) +
          2 * ((2 ^ (Lx + 1) - 1) + ((2 ^ (g + 1) - 1) + (2 ^ (k + 1) - 1))) +
          (2 * 3 * (LeafCall.wd ah al K + LeafCall.wd ah al K) +
            2 * (6 * (q * q) + 2 * (LeafCall.wd ah al K + LeafCall.wd ah al K) *
              (3 * (q * q) + 2 * q)) +
            (2 * (2 * (nEv q 2 * LeafCall.wd ah al K) + 2 * (LeafCall.wd ah al K *
                (2 * nEv q 2 + 6 * (rt.k * 2 ^ rt.k) + 3 * Rb))) +
              2 * (BatchW.ancN rt.k Rb * M) +
              (3 * (Rb * LeafCall.wd ah al K + Rb * LeafCall.wd ah al K) +
                (Rb * LeafCall.wd ah al K + Rb * LeafCall.wd ah al K + 1) * (2 * 2 ^ Lx + 1)))) +
          3 * (2 * (18 * LeafCall.wd ah al K + (LeafCall.wd ah al K + LeafCall.wd ah al K + 1) *
            (2 * 2 ^ (Lx + g + k) + 1)) + (Micro.leafCirc P).opCount) ∧
      (pFull P tab encG enc m' rt).NoT := by
  have hdCt : ((pDecC Lx g k M q bexp m K ah al Rb (BatchW.ancN rt.k Rb)).map Gate.tof).sum =
      2 ^ (Lx + g + k) - 1 := XorLk.tof_decoder _ _ _
  have hdCl : (pDecC Lx g k M q bexp m K ah al Rb (BatchW.ancN rt.k Rb)).length =
      2 ^ (Lx + g + k + 1) - 1 := Circ.length_decoder _ _ _
  have hdSt : ((pDecS Lx g k M q bexp m K ah al Rb (BatchW.ancN rt.k Rb) encG enc).map
      Gate.tof).sum = (2 ^ Lx - 1) + ((2 ^ g - 1) + (2 ^ k - 1)) := by
    simp only [pDecS, List.map_append, List.sum_append, XorLk.tof_decoder]
  have hdSl : (pDecS Lx g k M q bexp m K ah al Rb (BatchW.ancN rt.k Rb) encG enc).length =
      (2 ^ (Lx + 1) - 1) + ((2 ^ (g + 1) - 1) + (2 ^ (k + 1) - 1)) := by
    simp only [pDecS, List.length_append, Circ.length_decoder]
  have hT0 : ∀ s, ((pCorr (bexp := bexp) (m := m) tab encG enc m' rt s).map Gate.tof).sum ≤ 0 := by
    intro s
    rw [Nat.le_zero]
    apply List.sum_eq_zero
    intro n hn
    obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hn
    exact feedCorr_noT s x hx
  obtain ⟨hpt, hpo, -, -, -⟩ := (pW Lx g k M q bexp m K ah al Rb (BatchW.ancN rt.k Rb)).counts_states_packed
    (oneTile (nEv q 2) (LeafCall.wd ah al K) (wd_pos ah al K)) m' rt
    (qF Lx g k M q bexp m K ah al Rb (BatchW.ancN rt.k Rb))
    (pR Lx g k M q bexp m K ah al Rb (BatchW.ancN rt.k Rb)) (pCorr tab encG enc m' rt)
    (fun s => length_feedCorr_le _ _ s) hT0 (fun s => Wires.feedCorr_noT' _ _ _ _ s)
  have hpt' : (pCore (bexp := bexp) (m := m) tab encG enc m' rt).tofCount ≤
      2 * (2 * (LeafCall.wd ah al K + LeafCall.wd ah al K) * (3 * (q * q) + 2 * q)) +
        (2 * (2 * (LeafCall.wd ah al K * (2 * (rt.k * 2 ^ rt.k) + 3 * Rb))) + 0) := hpt
  have hpo' : (pCore (bexp := bexp) (m := m) tab encG enc m' rt).opCount ≤
      2 * 3 * (LeafCall.wd ah al K + LeafCall.wd ah al K) +
        2 * (6 * (q * q) + 2 * (LeafCall.wd ah al K + LeafCall.wd ah al K) *
          (3 * (q * q) + 2 * q)) +
        (2 * (2 * (nEv q 2 * LeafCall.wd ah al K) + 2 * (LeafCall.wd ah al K *
            (2 * nEv q 2 + 6 * (rt.k * 2 ^ rt.k) + 3 * Rb))) +
          2 * (BatchW.ancN rt.k Rb * M) +
          (3 * (Rb * LeafCall.wd ah al K + Rb * LeafCall.wd ah al K) +
            (Rb * LeafCall.wd ah al K + Rb * LeafCall.wd ah al K + 1) * (2 * 2 ^ Lx + 1))) := hpo
  have hT0c : ∀ b s, ((SelLeaf.corrInd (bexp := bexp) (m := m) (ah := ah) (al := al) (K := K) tab b
      s).map Gate.tof).sum ≤ 0 := by
    intro b s
    rw [Nat.le_zero]
    apply List.sum_eq_zero
    intro n hn
    obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hn
    exact feedCorr_noT s x hx
  have hB : ∀ b s, (SelLeaf.corrInd (bexp := bexp) (m := m) (ah := ah) (al := al) (K := K) tab b
      s).length ≤ (LeafCall.wd ah al K + LeafCall.wd ah al K + 1) * (2 * 2 ^ (Lx + g + k) + 1) :=
    fun b s => length_feedCorr_le (SelLeaf.W b).port (XorLk.Wires.lkQ tab) s
  obtain ⟨c1t, c1o⟩ := (SelLeaf.W (bexp := bexp) (m := m) (C := CcP Lx g k) false).counts_circ_le hK
    (SelLeaf.corrInd tab false) 0 _ (hT0c false) (hB false)
  obtain ⟨c2t, c2o⟩ := (SelLeaf.W (bexp := bexp) (m := m) (C := CcP Lx g k) true).counts_circ_le hK
    (SelLeaf.corrInd tab true) 0 _ (hT0c true) (hB true)
  have hct : (SelLeaf.call P (SelLeaf.corrInd tab false) (SelLeaf.corrInd tab true)).tofCount ≤
      2 * (6 * LeafCall.wd ah al K) + (Micro.leafCirc P).tofCount := by
    simp only [SelLeaf.call, Circ.tofCount_seq, SelLeaf.cI, Circ.tofCount_map]
    omega
  have hco : (SelLeaf.call P (SelLeaf.corrInd tab false) (SelLeaf.corrInd tab true)).opCount ≤
      2 * (18 * LeafCall.wd ah al K + (LeafCall.wd ah al K + LeafCall.wd ah al K + 1) *
        (2 * 2 ^ (Lx + g + k) + 1)) + (Micro.leafCirc P).opCount := by
    simp only [SelLeaf.call, Circ.opCount_seq, SelLeaf.cI, Circ.opCount_map]
    omega
  refine ⟨?_, ?_, ?_⟩
  · simp only [pFull, pSup, Circ.tofCount_seq, Circ.tofCount_ofList, Circ.tofCount_map,
      List.map_reverse, List.sum_reverse]
    omega
  · simp only [pFull, pSup, Circ.opCount_seq, Circ.opCount_ofList, Circ.opCount_map,
      List.length_reverse]
    omega
  · have hdN : ∀ (n : ℕ) (x : Fin n → PCW Lx g k M q bexp m K ah al Rb (BatchW.ancN rt.k Rb))
        (e : Bits (Fin n) → PCW Lx g k M q bexp m K ah al Rb (BatchW.ancN rt.k Rb)),
        (Circ.ofList (Circ.decoder n x e)).NoT ∧ (Circ.ofList (Circ.decoder n x e).reverse).NoT :=
      fun n x e => ⟨Circ.noT_ofList fun y hy => (Circ.decoder_classical n x e y hy).noT,
        Circ.noT_ofList fun y hy => (Circ.decoder_classical n x e y (List.mem_reverse.1 hy)).noT⟩
    have hSN : (Circ.ofList (pDecS Lx g k M q bexp m K ah al Rb (BatchW.ancN rt.k Rb) encG enc)).NoT ∧
        (Circ.ofList (pDecS Lx g k M q bexp m K ah al Rb (BatchW.ancN rt.k Rb) encG enc).reverse).NoT :=
      ⟨Circ.noT_ofList fun y hy => (pDecS_classical encG enc y hy).noT,
        Circ.noT_ofList fun y hy => (pDecS_classical encG enc y (List.mem_reverse.1 hy)).noT⟩
    have hcN : (SelLeaf.call P (SelLeaf.corrInd tab false) (SelLeaf.corrInd tab true)).NoT :=
      ((SelLeaf.W false).noT_circ _ (SelLeaf.noT_corrInd tab false)).seq
        (((Micro.elem_leafCirc P).map SelLeaf.gI_injective).noT.seq
          ((SelLeaf.W true).noT_circ _ (SelLeaf.noT_corrInd tab true)))
    have hpN : (pCore (bexp := bexp) (m := m) tab encG enc m' rt).NoT := by
      refine (Circ.noT_ofList fun y hy => ?_).seq ((Circ.noT_ofList fun y hy =>
        ((pW Lx g k M q bexp m K ah al Rb (BatchW.ancN rt.k Rb)).fwd_elem y hy).noT).seq
          ((Wires.noT_packedFeed _ _ _ _ _ _ fun s => Wires.feedCorr_noT' _ _ _ _ s).seq
            (Circ.noT_ofList fun y hy =>
              ((pW Lx g k M q bexp m K ah al Rb (BatchW.ancN rt.k Rb)).fwd_elem y
                (List.mem_reverse.1 hy)).noT)))
      obtain ⟨v, rfl⟩ := (pW Lx g k M q bexp m K ah al Rb (BatchW.ancN rt.k Rb)).hY_gates y hy
      trivial
    unfold pFull pSup
    exact (hdN _ _ _).1.seq ((((hSN.1.seq (hpN.seq hSN.2)).seq (hcN.map _)).seq
      (hcN.map _)).seq (hcN.map _) |>.seq (hdN _ _ _).2)

/-- **The number of wires of the packed layout**: the supply's registers other than its label
(entry indicators, flags, six destination pairs and the stored registers), the call label (outer
label, group bits, entry bits), the group indicators, the bank's own wires (tile ports, two banks,
routing ancillas), the parent register, the parent's correction workspace (`2^{L_x} + 1` wires),
the shared wires of the calls (program register, leaf data, temporaries, the `2^{L_x+g+k} + 1`
wires of their correction workspace, two ports and the low indicators) and the modes and addresses
of the three calls. -/
theorem card_PCW (Lx g k M q bexp m K ah al Rb nA : ℕ) :
    Fintype.card (PCW Lx g k M q bexp m K ah al Rb nA) =
      (3 * (q * q) + 2 * q + 2 * 3 * (LeafCall.wd ah al K + LeafCall.wd ah al K) +
          2 * (q * q + (q + q)) * (LeafCall.wd ah al K + LeafCall.wd ah al K)) +
        (Lx + g + k) + M +
        (nEv q 2 * LeafCall.wd ah al K + nEv q 2 * LeafCall.wd ah al K +
          Rb * LeafCall.wd ah al K + Rb * LeafCall.wd ah al K + nA) +
        (Rb * LeafCall.wd ah al K + Rb * LeafCall.wd ah al K) + (2 ^ Lx + 1) +
        (K + Fintype.card (Micro.QL bexp m) + Micro.tL bexp m K + (2 ^ (Lx + g + k) + 1) +
          LeafCall.wd ah al K + LeafCall.wd ah al K + 2 ^ al) +
        3 * (2 + ah + al) := by
  simp only [PCW, RegNL, PkS, ShW, OwnW, CcP, Enc, Fintype.card_sum, Fintype.card_prod,
    Fintype.card_fin, Fintype.card_fun, Fintype.card_bool, Fintype.card_unit]
  ring

end Full

/-! ### The packed parent feeding three calls at the layout `l` -/

section Layout_l

open Round

variable {l Lx g k M q ah al Rb : ℕ}

/-- The placed selected leaf operator of call `d` on the packed layout at the layout `l`: the
selected mode of the height-zero decoding `Round.decU hl 0` of the word read from the table at
the call label. -/
noncomputable def leafP (F : SeedFamily l) (hl : 4095 ≤ l)
    (tab : Bits (Fin (Lx + g + k)) → Bits (Fin ah) → Bits (Fin al) → Bits (Fin (KL l)))
    (nA : ℕ) (d : Fin 3) : Op (PCW Lx g k M q (Depth.bexp l) (gridExp l) (KL l) ah al Rb nA) :=
  liftOp (qP Lx g k M q (Depth.bexp l) (gridExp l) (KL l) ah al Rb nA d)
    (SelLeaf.selOp (Lx + g + k) ah al (CcP Lx g k) tab (fun x => decU (F := F) hl 0 x) :
      Op (SelLeaf.SW (Depth.bexp l) (gridExp l) (KL l) (Lx + g + k) ah al (CcP Lx g k)))

/-- The elementary circuit of the packed parent feeding three calls at the layout `l`. -/
noncomputable def packedCallsCirc
    (tab : Bits (Fin (Lx + g + k)) → Bits (Fin ah) → Bits (Fin al) → Bits (Fin (KL l)))
    (encG : Bits (Fin g) ≃ Fin M) (enc : Bits (Fin k) ≃ Fin q × Fin q)
    (m' : Fin M → Fin (nEv q 2) → Fin Rb × Fin Rb) (rt : Router Rb (nEv q 2)) :
    Circ (PCW Lx g k M q (Depth.bexp l) (gridExp l) (KL l) ah al Rb (BatchW.ancN rt.k Rb)) :=
  Circ.legal (pFull (Micro.decP7 (Depth.bexp l) (gridExp l) (KL l)) tab encG enc m' rt)

/-- **The packed parent feeding three calls at the layout `l`, as one elementary circuit.** The
call label is the outer label with a binary group register and a binary entry register; the
indicators of the outer label, the group and the entry are decoded by reversible decoders,
consumed by the packed parent (Lemma 6.2's bank, tested by the router `rt`) and erased; the
six destination slots start at zero, receive the pending states of the indicated group and entry
(read from the calls' table) and are fed straight to three selected calls with indicator-loaded
corrections; the calls' indicators are decoded from the call label and erased. For arbitrary
coherent outer labels, groups, entries, modes (forward, adjoint and disabled), addresses, leaf
data and spectators, the circuit applies the three height-zero decodings of the words read from
the table, with the records `teleWeights (R w + 6w)`: the packed parent is charged once, and the
six slots once each. All scratch is restored. The circuit is elementary, with the stated
worst-record Toffoli count and operation count, on the stated number of wires. -/
theorem packed_calls_endpoint (F : SeedFamily l) (hl : 4095 ≤ l)
    (tab : Bits (Fin (Lx + g + k)) → Bits (Fin ah) → Bits (Fin al) → Bits (Fin (KL l)))
    (encG : Bits (Fin g) ≃ Fin M) (enc : Bits (Fin k) ≃ Fin q × Fin q)
    (m' : Fin M → Fin (nEv q 2) → Fin Rb × Fin Rb) (hm : IsBank m') (rt : Router Rb (nEv q 2))
    (hrt : BatchW.Tests m' rt) {Kc : Type*} [Fintype Kc] [DecidableEq Kc]
    {E₀ : Matrix (Bits (PCW Lx g k M q (Depth.bexp l) (gridExp l) (KL l) ah al Rb
      (BatchW.ancN rt.k Rb))) Kc ℂ}
    (hE : ∀ z k', E₀ z k' ≠ 0 →
      ((pW Lx g k M q (Depth.bexp l) (gridExp l) (KL l) ah al Rb (BatchW.ancN rt.k Rb)).Clean z ∧
        (∀ p, z ((pW Lx g k M q (Depth.bexp l) (gridExp l) (KL l) ah al Rb
          (BatchW.ancN rt.k Rb)).pI p) = false) ∧
        (∀ a, z (gI Lx g k M q (Depth.bexp l) (gridExp l) (KL l) ah al Rb
          (BatchW.ancN rt.k Rb) a) = false) ∧
        z ∘ pR Lx g k M q (Depth.bexp l) (gridExp l) (KL l) ah al Rb (BatchW.ancN rt.k Rb) =
          bzero ∧
        (∀ a, z (pE Lx g k M q (Depth.bexp l) (gridExp l) (KL l) ah al Rb
          (BatchW.ancN rt.k Rb) a) = false) ∧
        z (pT Lx g k M q (Depth.bexp l) (gridExp l) (KL l) ah al Rb (BatchW.ancN rt.k Rb)) =
          false ∧
        BatchW.Clean (z ∘ qF Lx g k M q (Depth.bexp l) (gridExp l) (KL l) ah al Rb
          (BatchW.ancN rt.k Rb))) ∧
      ((∀ a, z (cE Lx g k M q (Depth.bexp l) (gridExp l) (KL l) ah al Rb
          (BatchW.ancN rt.k Rb) a) = false) ∧
        z (cT Lx g k M q (Depth.bexp l) (gridExp l) (KL l) ah al Rb (BatchW.ancN rt.k Rb)) =
          false) ∧
      ∀ d, SelLeaf.Good (z ∘ qP Lx g k M q (Depth.bexp l) (gridExp l) (KL l) ah al Rb
        (BatchW.ancN rt.k Rb) d)) :
    RecordsAre (packedCallsCirc tab encG enc m' rt)
      (selQ (pW Lx g k M q (Depth.bexp l) (gridExp l) (KL l) ah al Rb (BatchW.ancN rt.k Rb)).labX
          (pR Lx g k M q (Depth.bexp l) (gridExp l) (KL l) ah al Rb (BatchW.ancN rt.k Rb))
          (packedQ (wd_pos ah al (KL l)) (pGrp tab encG enc) m') *
        Circ.listOp (Circ.hReg (pR Lx g k M q (Depth.bexp l) (gridExp l) (KL l) ah al Rb
          (BatchW.ancN rt.k Rb))) * E₀)
      (leafP F hl tab (BatchW.ancN rt.k Rb) 2 * leafP F hl tab (BatchW.ancN rt.k Rb) 1 *
        leafP F hl tab (BatchW.ancN rt.k Rb) 0 * E₀)
      1 (teleWeights (Rb * LeafCall.wd ah al (KL l) + 6 * LeafCall.wd ah al (KL l))) ∧
    (packedCallsCirc (l := l) tab encG enc m' rt).Elem ∧
    (packedCallsCirc (l := l) tab encG enc m' rt).tofCount ≤
      2 * (2 ^ (Lx + g + k) - 1) + 2 * ((2 ^ Lx - 1) + ((2 ^ g - 1) + (2 ^ k - 1))) +
        (2 * (2 * (LeafCall.wd ah al (KL l) + LeafCall.wd ah al (KL l)) * (3 * (q * q) + 2 * q)) +
          2 * (2 * (LeafCall.wd ah al (KL l) * (2 * (rt.k * 2 ^ rt.k) + 3 * Rb)))) +
        3 * (2 * (6 * LeafCall.wd ah al (KL l)) + (50 + 2 * gridExp l +
          16 * (2 + (17 + 7 * gridExp l + 8 * Depth.bexp l) * KL l) + 48 * Depth.bexp l)) ∧
    (packedCallsCirc (l := l) tab encG enc m' rt).opCount ≤
      3 * (2 * (2 ^ (Lx + g + k + 1) - 1) +
        2 * ((2 ^ (Lx + 1) - 1) + ((2 ^ (g + 1) - 1) + (2 ^ (k + 1) - 1))) +
        (2 * 3 * (LeafCall.wd ah al (KL l) + LeafCall.wd ah al (KL l)) +
          2 * (6 * (q * q) + 2 * (LeafCall.wd ah al (KL l) + LeafCall.wd ah al (KL l)) *
            (3 * (q * q) + 2 * q)) +
          (2 * (2 * (nEv q 2 * LeafCall.wd ah al (KL l)) + 2 * (LeafCall.wd ah al (KL l) *
              (2 * nEv q 2 + 6 * (rt.k * 2 ^ rt.k) + 3 * Rb))) +
            2 * (BatchW.ancN rt.k Rb * M) +
            (3 * (Rb * LeafCall.wd ah al (KL l) + Rb * LeafCall.wd ah al (KL l)) +
              (Rb * LeafCall.wd ah al (KL l) + Rb * LeafCall.wd ah al (KL l) + 1) *
                (2 * 2 ^ Lx + 1)))) +
        3 * (2 * (18 * LeafCall.wd ah al (KL l) +
          (LeafCall.wd ah al (KL l) + LeafCall.wd ah al (KL l) + 1) *
            (2 * 2 ^ (Lx + g + k) + 1)) +
          3 * (50 + 2 * gridExp l + 16 * (2 + (17 + 7 * gridExp l + 8 * Depth.bexp l) * KL l) +
            48 * Depth.bexp l))) ∧
    Fintype.card (PCW Lx g k M q (Depth.bexp l) (gridExp l) (KL l) ah al Rb
        (BatchW.ancN rt.k Rb)) =
      (3 * (q * q) + 2 * q + 2 * 3 * (LeafCall.wd ah al (KL l) + LeafCall.wd ah al (KL l)) +
          2 * (q * q + (q + q)) * (LeafCall.wd ah al (KL l) + LeafCall.wd ah al (KL l))) +
        (Lx + g + k) + M +
        (nEv q 2 * LeafCall.wd ah al (KL l) + nEv q 2 * LeafCall.wd ah al (KL l) +
          Rb * LeafCall.wd ah al (KL l) + Rb * LeafCall.wd ah al (KL l) + BatchW.ancN rt.k Rb) +
        (Rb * LeafCall.wd ah al (KL l) + Rb * LeafCall.wd ah al (KL l)) + (2 ^ Lx + 1) +
        (KL l + Fintype.card (Micro.QL (Depth.bexp l) (gridExp l)) +
          Micro.tL (Depth.bexp l) (gridExp l) (KL l) + (2 ^ (Lx + g + k) + 1) +
          LeafCall.wd ah al (KL l) + LeafCall.wd ah al (KL l) + 2 ^ al) +
        3 * (2 + ah + al) := by
  obtain ⟨ht, ho, hN⟩ := counts_pFull_gen (P := Micro.decP7 (Depth.bexp l) (gridExp l) (KL l))
    (one_le_KL l) tab encG enc m' rt
  have hL := Micro.counts_leafCircB (Depth.bexp l) (gridExp l) (KL l)
  have hw : Rb * LeafCall.wd ah al (KL l) + 6 * LeafCall.wd ah al (KL l) =
      Rb * LeafCall.wd ah al (KL l) + (LeafCall.wd ah al (KL l) + LeafCall.wd ah al (KL l)) +
        (LeafCall.wd ah al (KL l) + LeafCall.wd ah al (KL l)) +
        (LeafCall.wd ah al (KL l) + LeafCall.wd ah al (KL l)) := by ring
  refine ⟨?_, Circ.elem_legal hN, (Circ.tofCount_legal_le _).trans ?_,
    (Circ.opCount_legal_le _).trans (Nat.mul_le_mul_left 3 ?_), card_PCW _ _ _ _ _ _ _ _ _ _ _ _⟩
  · rw [hw]
    exact RecordsAre.legal_iff.2 (records_pFull (Micro.decPB_eval 7 _ _ _) tab encG enc m' hm rt
      hrt hE)
  · refine ht.trans ?_
    have := hL.1
    unfold Micro.leafCircB at this
    omega
  · refine ho.trans ?_
    have := hL.2.1
    unfold Micro.leafCircB at this
    omega

end Layout_l

end Supply

end Graded
