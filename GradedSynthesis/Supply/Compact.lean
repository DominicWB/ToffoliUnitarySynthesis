import GradedSynthesis.Supply.Slots
import GradedSynthesis.Programs.Grid

/-!
# A compact label for the six pending phase states (Section 6.3)

The pending phase states `Supply.Wires.pendS` select their matrix by the label `labS` of `L + q²`
wires: the outer label and the one-hot entry indicators. On rows whose indicators are one-hot at an
entry `s`, the selected matrix is the matrix of `s` (`zquad_QS`). Any label `b` from which the same
matrix can be read then gives the same phase, so the pending states can be replaced by phase
states on a compact label, for instance the binary entry index with the outer label.

* `selQ_compact_on`: on supported rows, `selQ labS r (QS f) = selQ b r (blockQ ∘ g)` when
  `f (lab) s = g (b)` at the indicated entry `s`.
* `pendS_compact_on`: the same for a pending state (its Hadamards act on its own slot only).
* `six_compact`: **all six pending states of `twin_slots` at once**, on supported inputs, with the
  compact label disjoint from the slots: every pending state, original or compact, preserves the
  support.
* `records_twin_feed_compact`: the supply's records (`records_twin_feed`) with compact pending
  states.
* `decoder_onehot`: for `q = 2^a`, the indicators decoded (`Circ.decoder`) from a binary entry
  index of `2a` bits are one-hot at the encoded entry, from clean indicators, and no other wire
  changes; the reversed decoder restores the clean indicators.
-/

open Matrix

set_option linter.unusedSectionVars false

namespace Graded

namespace Supply

open Parity

namespace Wires

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {L q H w : ℕ}

section Compact

variable (W : Wires ι L q H w)

/-- **Rows supported on the entry `s`** with a compact label: the indicators are one-hot at `s`,
and the matrix of `s` is read from the compact label `b` by `g`. -/
def Supp {A : ℕ} (f : Bits (Fin L) → Fin q × Fin q → Matrix (Fin w) (Fin w) (ZMod 2))
    (g : Bits (Fin A) → Matrix (Fin w) (Fin w) (ZMod 2)) (b : Fin A → ι) (z : Bits ι) : Prop :=
  ∃ s : Fin q × Fin q, (∀ p, z (W.pI p) = decide (p = s)) ∧ f (z ∘ W.lab) s = g (z ∘ b)

/-- **The compact label on supported rows.** No operator equality is claimed on malformed
indicator strings. -/
theorem selQ_compact_on {A : ℕ} {K : Type*}
    (f : Bits (Fin L) → Fin q × Fin q → Matrix (Fin w) (Fin w) (ZMod 2))
    (g : Bits (Fin A) → Matrix (Fin w) (Fin w) (ZMod 2))
    (b : Fin A → ι) (r : Fin (w + w) → ι) (E : Matrix (Bits ι) K ℂ)
    (hE : ∀ z k, E z k ≠ 0 → W.Supp f g b z) :
    selQ W.labS r (QS f) * E = selQ b r (fun a => blockQ (g a)) * E := by
  unfold selQ
  apply Circ.mono_id_mul_congr
  intro z k hz
  obtain ⟨s, hs, he⟩ := hE z k hz
  rw [W.zquad_QS]
  have : ∑ p, bv (z (W.pI p)) * zquad (blockQ (f (z ∘ W.lab) p)) (z ∘ r) =
      zquad (blockQ (f (z ∘ W.lab) s)) (z ∘ r) := by
    rw [Finset.sum_eq_single s]
    · rw [hs s]
      simp [bv]
    · intro p _ hp
      rw [hs p, decide_eq_false hp]
      simp [bv]
    · simp
  rw [this, he]

/-- The support does not read the slot `cd` when the compact label avoids it. -/
lemma indep_supp {A : ℕ} (f : Bits (Fin L) → Fin q × Fin q → Matrix (Fin w) (Fin w) (ZMod 2))
    (g : Bits (Fin A) → Matrix (Fin w) (Fin w) (ZMod 2)) (b : Fin A → ι) (c : Fin H) (d : Fin 3)
    (hb : ∀ i β, b i ≠ W.yW c d β) :
    Indep (fun v => ∃ β, W.yW c d β = v) (W.Supp f g b) := by
  intro z z' hzz
  have hp : ∀ p, z (W.pI p) = z' (W.pI p) := fun p => hzz _ fun ⟨β, hβ⟩ =>
    W.ne_of (by simp) hβ.symm
  have hl : z ∘ W.lab = z' ∘ W.lab := funext fun i => hzz _ fun ⟨β, hβ⟩ =>
    W.ne_of (by simp) hβ.symm
  have hb' : z ∘ b = z' ∘ b := funext fun i => hzz _ fun ⟨β, hβ⟩ => hb i β hβ.symm
  unfold Supp
  simp only [hp, hl, hb']

/-- The compact phase state on the slot `cd`. -/
noncomputable def pendC {A : ℕ} (g : Bits (Fin A) → Matrix (Fin w) (Fin w) (ZMod 2))
    (b : Fin A → ι) (cd : Fin H × Fin 3) : Op ι :=
  selQ b (W.yW cd.1 cd.2) (fun a => blockQ (g a)) * Circ.listOp (Circ.hReg (W.yW cd.1 cd.2))

/-- A pending state with the slot `cd` preserves every support not reading that slot. -/
lemma supp_slot_mul {θ : Bits ι → ℂ} (cd : Fin H × Fin 3) {P : Bits ι → Prop}
    (hP : Indep (fun v => ∃ β, W.yW cd.1 cd.2 β = v) P) {K : Type*} {Y : Matrix (Bits ι) K ℂ}
    (hY : ∀ z k, Y z k ≠ 0 → P z) :
    ∀ z k, (mono id θ * Circ.listOp (Circ.hReg (W.yW cd.1 cd.2)) * Y) z k ≠ 0 → P z := by
  rw [Matrix.mul_assoc]
  exact supp_mono_id_mul (supp_listOp_mul (frame_hReg _) hP hY)

end Compact

section Six

variable (W : Wires ι L q 2 w)
variable (f : Bits (Fin L) → Fin q × Fin q → Matrix (Fin w) (Fin w) (ZMod 2))

/-- **A pending state with a compact label**, on supported inputs. -/
theorem pendS_compact_on {A : ℕ} (g : Bits (Fin A) → Matrix (Fin w) (Fin w) (ZMod 2))
    (b : Fin A → ι) (cd : Fin 2 × Fin 3) (hb : ∀ i β, b i ≠ W.yW cd.1 cd.2 β) {K : Type*}
    (E : Matrix (Bits ι) K ℂ) (hE : ∀ z k, E z k ≠ 0 → W.Supp f g b z) :
    W.pendS f cd * E = W.pendC g b cd * E := by
  unfold pendS pendC slotS slotH
  rw [Matrix.mul_assoc, Matrix.mul_assoc]
  exact W.selQ_compact_on f g b _ _
    (supp_listOp_mul (frame_hReg _) (W.indep_supp f g b cd.1 cd.2 hb) hE)

lemma supp_pendS {A : ℕ} (g : Bits (Fin A) → Matrix (Fin w) (Fin w) (ZMod 2)) (b : Fin A → ι)
    (cd : Fin 2 × Fin 3) (hb : ∀ i β, b i ≠ W.yW cd.1 cd.2 β) {K : Type*}
    {Y : Matrix (Bits ι) K ℂ} (hY : ∀ z k, Y z k ≠ 0 → W.Supp f g b z) :
    ∀ z k, (W.pendS f cd * Y) z k ≠ 0 → W.Supp f g b z := by
  unfold pendS slotS slotH selQ
  exact W.supp_slot_mul cd (W.indep_supp f g b cd.1 cd.2 hb) hY

lemma supp_pendC {A : ℕ} (g : Bits (Fin A) → Matrix (Fin w) (Fin w) (ZMod 2)) (b : Fin A → ι)
    (cd : Fin 2 × Fin 3) (hb : ∀ i β, b i ≠ W.yW cd.1 cd.2 β) {K : Type*}
    {Y : Matrix (Bits ι) K ℂ} (hY : ∀ z k, Y z k ≠ 0 → W.Supp f g b z) :
    ∀ z k, (W.pendC g b cd * Y) z k ≠ 0 → W.Supp f g b z := by
  unfold pendC selQ
  exact W.supp_slot_mul cd (W.indep_supp f g b cd.1 cd.2 hb) hY

/-- **The six pending states with a compact label.** On inputs supported on the indicated entry,
with a compact label disjoint from the six slots, the nested product of the six pending states of
`twin_slots` equals the nested product of the compact pending states. -/
theorem six_compact {A : ℕ} (g : Bits (Fin A) → Matrix (Fin w) (Fin w) (ZMod 2)) (b : Fin A → ι)
    (hb : ∀ i c d β, b i ≠ W.yW c d β) {K : Type*} (E : Matrix (Bits ι) K ℂ)
    (hE : ∀ z k, E z k ≠ 0 → W.Supp f g b z) :
    W.pendS f (0, 0) * (W.pendS f (1, 0) * (W.pendS f (0, 1) * (W.pendS f (1, 1) *
      (W.pendS f (0, 2) * (W.pendS f (1, 2) * E))))) =
    W.pendC g b (0, 0) * (W.pendC g b (1, 0) * (W.pendC g b (0, 1) * (W.pendC g b (1, 1) *
      (W.pendC g b (0, 2) * (W.pendC g b (1, 2) * E))))) := by
  have hb' : ∀ cd : Fin 2 × Fin 3, ∀ i β, b i ≠ W.yW cd.1 cd.2 β := fun cd i β => hb i cd.1 cd.2 β
  have s5 := W.supp_pendC f g b (1, 2) (hb' _) hE
  have s4 := W.supp_pendC f g b (0, 2) (hb' _) s5
  have s3 := W.supp_pendC f g b (1, 1) (hb' _) s4
  have s2 := W.supp_pendC f g b (0, 1) (hb' _) s3
  have s1 := W.supp_pendC f g b (1, 0) (hb' _) s2
  rw [W.pendS_compact_on f g b (1, 2) (hb' _) E hE, W.pendS_compact_on f g b (0, 2) (hb' _) _ s5,
    W.pendS_compact_on f g b (1, 1) (hb' _) _ s4, W.pendS_compact_on f g b (0, 1) (hb' _) _ s3,
    W.pendS_compact_on f g b (1, 0) (hb' _) _ s2, W.pendS_compact_on f g b (0, 0) (hb' _) _ s1]

/-- **The supply's records with compact pending states**, with the joint phase consumed from a
parent (`records_twin_feed`), on inputs supported on the indicated entry. -/
theorem records_twin_feed_compact {r : Fin (nS q 2 w + nS q 2 w) → ι}
    (hW : FeedWires r W.oS W.lab) (hr : W.Outside r)
    {corr : Bits (Fin (nS q 2 w + nS q 2 w)) → List (Gate ι)} {G : Bits ι → Prop}
    (hc : CorrValid corr W.lab W.oS (jointQ (twin f)) G) (hG : Parity.Indep W.Own G)
    {A : ℕ} (g : Bits (Fin A) → Matrix (Fin w) (Fin w) (ZMod 2)) (b : Fin A → ι)
    (hb : ∀ i c d β, b i ≠ W.yW c d β)
    {Kc : Type*} [Fintype Kc] [DecidableEq Kc] {E : Matrix (Bits ι) Kc ℂ}
    (hE : ∀ z k, E z k ≠ 0 →
      (W.Clean z ∧ ∃ s, ∀ p, z (W.pI p) = decide (p = s)) ∧ z ∘ r = bzero ∧ G z)
    (hS : ∀ z k, E z k ≠ 0 → W.Supp f g b z) :
    RecordsAre ((Circ.ofList W.hY).seq (W.circ (Circ.feedWith r W.oS corr)))
      (selQ W.lab r (jointQ (twin f)) * Circ.listOp (Circ.hReg r) * E)
      (W.pendC g b (0, 0) * (W.pendC g b (1, 0) * (W.pendC g b (0, 1) * (W.pendC g b (1, 1) *
        (W.pendC g b (0, 2) * (W.pendC g b (1, 2) * E)))))) 1 (teleWeights (nS q 2 w)) := by
  rw [← W.six_compact f g b hb E hS]
  exact W.records_twin_feed f hW hr hc hG hE

end Six

end Wires

/-! ### Decoding the entry index -/

section Decode

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- **One-hot indicators from a binary entry index.** For an encoding `enc` of the entries by `k`
bits, decoding the index register `x` into the clean indicator wires `pI (enc a)` makes them
one-hot at the encoded entry; no other wire changes. -/
theorem decoder_onehot {k q : ℕ} (enc : Bits (Fin k) ≃ Fin q × Fin q) (x : Fin k → ι)
    (pI : Fin q × Fin q → ι) (hpI : Function.Injective pI) (hx : ∀ i p, x i ≠ pI p)
    (z : Bits ι) (hz : ∀ p, z (pI p) = false) :
    (∀ p, Circ.listFn (Circ.decoder k x (pI ∘ enc)) z (pI p) = decide (p = enc (z ∘ x))) ∧
      ∀ v, (∀ p, pI p ≠ v) → Circ.listFn (Circ.decoder k x (pI ∘ enc)) z v = z v := by
  obtain ⟨h1, h2⟩ := Circ.listFn_decoder k x (pI ∘ enc) (hpI.comp enc.injective)
    (fun i a => hx i (enc a)) z (fun a => hz (enc a))
  refine ⟨fun p => ?_, fun v hv => h2 v fun a => hv (enc a)⟩
  have := h1 (enc.symm p)
  simp only [Function.comp_apply, Equiv.apply_symm_apply] at this
  rw [this]
  by_cases h : p = enc (z ∘ x)
  · subst h
    simp
  · rw [decide_eq_false h, decide_eq_false]
    intro h'
    apply h
    rw [h']
    simp

/-- The reversed decoder erases the indicators it wrote. -/
theorem decoder_erase {k q : ℕ} (enc : Bits (Fin k) ≃ Fin q × Fin q) (x : Fin k → ι)
    (pI : Fin q × Fin q → ι) (z : Bits ι) :
    Circ.listFn (Circ.decoder k x (pI ∘ enc)).reverse
      (Circ.listFn (Circ.decoder k x (pI ∘ enc)) z) = z :=
  Circ.listFn_reverse_apply _ z

end Decode

end Supply

end Graded
