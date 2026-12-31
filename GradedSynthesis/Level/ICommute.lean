import GradedSynthesis.Level.ISlotR

/-!
# Commutation of register-local operators on disjoint registers

Two register-local operators on disjoint registers commute when neither reads the other's
register (`commute_blk_blk`); in particular a register-local operator commutes with a lifted
operator and with a gate list on wires it does not read (`commute_blk_liftOp`,
`commute_blk_listOp`), and with a pending phase state whose label and resource register lie off
its register and whose resource register it does not read (`commute_blk_pendOf`).
-/

open Matrix

set_option linter.unusedSectionVars false

namespace Graded

namespace Level

open Colour

variable {ι : Type} [Fintype ι] [DecidableEq ι]

lemma extend_sumElim {Q R : Type*} {q : Q → ι} {r : R → ι} (hq : Function.Injective q)
    (hr : Function.Injective r) (hqr : ∀ a b, q a ≠ r b) (v : Bits (Q ⊕ R)) (z : Bits ι) :
    Function.extend (Sum.elim q r) v z =
      Function.extend r (v ∘ Sum.inr) (Function.extend q (v ∘ Sum.inl) z) := by
  have hs : Function.Injective (Sum.elim q r) := by
    rintro (a | b) (a' | b') hab
    · exact congrArg _ (hq hab)
    · exact absurd hab (hqr a b')
    · exact absurd hab.symm (hqr a' b)
    · exact congrArg _ (hr hab)
  funext x
  by_cases hx : ∃ a, q a = x
  · obtain ⟨a, rfl⟩ := hx
    have e1 : Function.extend (Sum.elim q r) v z (q a) = v (Sum.inl a) :=
      hs.extend_apply v z (Sum.inl a)
    have e2 : Function.extend r (v ∘ Sum.inr) (Function.extend q (v ∘ Sum.inl) z) (q a) =
        v (Sum.inl a) := by
      rw [Function.extend_apply' _ _ _ (fun ⟨b, hb⟩ => hqr a b hb.symm), hq.extend_apply]
      rfl
    rw [e1, e2]
  · by_cases hy : ∃ b, r b = x
    · obtain ⟨b, rfl⟩ := hy
      have e1 : Function.extend (Sum.elim q r) v z (r b) = v (Sum.inr b) :=
        hs.extend_apply v z (Sum.inr b)
      have e2 : Function.extend r (v ∘ Sum.inr) (Function.extend q (v ∘ Sum.inl) z) (r b) =
          v (Sum.inr b) := by
        rw [hr.extend_apply]
        rfl
      rw [e1, e2]
    · have hz : ¬∃ c, Sum.elim q r c = x := by
        rintro ⟨c | c, hc⟩
        · exact hx ⟨c, hc⟩
        · exact hy ⟨c, hc⟩
      rw [Function.extend_apply' _ _ _ hz, Function.extend_apply' _ _ _ hy,
        Function.extend_apply' _ _ _ hx]

lemma readsOff_sumElim {Q R : Type*} {β : Type*} {q : Q → ι} {r : R → ι}
    (hq : Function.Injective q) (hr : Function.Injective r) (hqr : ∀ a b, q a ≠ r b)
    {A : Bits ι → β} (hAq : ReadsOff q A) (hAr : ReadsOff r A) : ReadsOff (Sum.elim q r) A := by
  intro z v
  rw [extend_sumElim hq hr hqr, hAr, hAq]

/-- **Register-local operators on disjoint registers commute** when neither reads the registers. -/
theorem commute_blk_blk {Q R : Type} [Fintype Q] [DecidableEq Q] [Fintype R] [DecidableEq R]
    {q : Q → ι} {r : R → ι} (hq : Function.Injective q) (hr : Function.Injective r)
    (hqr : ∀ a b, q a ≠ r b) {A : Bits ι → Op Q} {B : Bits ι → Op R} (hAq : ReadsOff q A)
    (hAr : ReadsOff r A) (hBq : ReadsOff q B) (hBr : ReadsOff r B) :
    Commute (blk q A) (blk r B) := by
  have hs : Function.Injective (Sum.elim q r) := by
    rintro (a | b) (a' | b') hab
    · exact congrArg _ (hq hab)
    · exact absurd hab (hqr a b')
    · exact absurd hab.symm (hqr a' b)
    · exact congrArg _ (hr hab)
  have e1 : blk q A = blk (Sum.elim q r) (fun z => liftOp Sum.inl (A z)) :=
    (blk_liftOp hs Sum.inl_injective A).symm
  have e2 : blk r B = blk (Sum.elim q r) (fun z => liftOp Sum.inr (B z)) :=
    (blk_liftOp hs Sum.inr_injective B).symm
  have hA : ReadsOff (Sum.elim q r) (fun z => (liftOp Sum.inl (A z) : Op (Q ⊕ R))) := by
    intro z v
    simp only [readsOff_sumElim hq hr hqr hAq hAr z v]
  have hB : ReadsOff (Sum.elim q r) (fun z => (liftOp Sum.inr (B z) : Op (Q ⊕ R))) := by
    intro z v
    simp only [readsOff_sumElim hq hr hqr hBq hBr z v]
  rw [e1, e2]
  show _ * _ = _ * _
  rw [blk_mul_blk hs hA, blk_mul_blk hs hB]
  congr 1
  funext z
  exact liftOp_comm Sum.inl_injective Sum.inr_injective (fun a b => by simp) _ _

/-- A register-local operator commutes with a lifted operator on a disjoint register it does not
read. -/
theorem commute_blk_liftOp {Q R : Type} [Fintype Q] [DecidableEq Q] [Fintype R] [DecidableEq R]
    {q : Q → ι} {r : R → ι} (hq : Function.Injective q) (hr : Function.Injective r)
    (hqr : ∀ a b, q a ≠ r b) {A : Bits ι → Op Q} (hAq : ReadsOff q A) (hAr : ReadsOff r A)
    (M : Op R) : Commute (blk q A) (liftOp r M) := by
  rw [liftOp_eq_blk hr]
  exact commute_blk_blk hq hr hqr hAq hAr (fun _ _ => rfl) (fun _ _ => rfl)

/-- A register-local operator commutes with a gate list on wires off its register that it does not
read. -/
theorem commute_blk_listOp {Q : Type} [Fintype Q] [DecidableEq Q] {q : Q → ι}
    (hq : Function.Injective q) {A : Bits ι → Op Q} (hAq : ReadsOff q A) {U : ι → Prop}
    [DecidablePred U] {gs : List (Gate ι)} (hw : Circ.Frame gs U) (hqU : ∀ a, ¬U (q a))
    (hAU : Parity.Indep U A) : Commute (blk q A) (Circ.listOp gs) := by
  rw [Parity.listOp_eq_liftOp_of_frame U gs hw]
  refine commute_blk_liftOp hq Subtype.val_injective (fun a b h => hqU a (h ▸ b.2)) hAq ?_ _
  intro z v
  apply hAU
  intro x hx
  exact Function.extend_apply' _ _ _ (fun ⟨b, hb⟩ => hx (hb ▸ b.2))

/-- **A register-local operator commutes with a pending phase state** whose label and resource
register lie off its register, when it does not read the resource register. -/
theorem commute_blk_pendOf {Q : Type} [Fintype Q] [DecidableEq Q] {q : Q → ι}
    (hq : Function.Injective q) {A : Bits ι → Op Q} (hAq : ReadsOff q A) {Lo w : ℕ}
    (lab : Fin Lo → ι) (res : Fin (w + w) → ι)
    (F : Bits (Fin Lo) → Matrix (Fin w) (Fin w) (ZMod 2)) (hlab : ∀ i a, lab i ≠ q a)
    (hres : ∀ i a, res i ≠ q a) (hAres : Parity.Indep (fun v => ∃ i, res i = v) A) :
    Commute (blk q A) (pendOf lab res F) := by
  classical
  unfold pendOf selQ
  refine Commute.mul_right ?_ ?_
  · refine (Supply.comm_mono_id_of_pres (pres_blk q A) ?_).symm
    intro z z' hzz
    have h1 : z ∘ lab = z' ∘ lab := funext fun i => hzz _ fun ⟨a, ha⟩ => hlab i a ha.symm
    have h2 : z ∘ res = z' ∘ res := funext fun i => hzz _ fun ⟨a, ha⟩ => hres i a ha.symm
    simp only [h1, h2]
  · exact commute_blk_listOp hq hAq (Parity.frame_hReg res)
      (fun a ⟨i, hi⟩ => hres i a hi) hAres

end Level

end Graded
