import GradedSynthesis.Phys.CallSteps

/-!
# The coded child call: supports and phase identities

* `PredY` (input of the parent bank event: clean parent resource registers, good joint-label
  indicators, good bank scratch, one-hot group indicators at the selected group) and `PredZ`
  (input of the triple decoder: `Parity.CleanR` and `ycp = y`), both implied by the indicator
  state and preserved by the Bell preparations (`indep_predY`, `indep_predZ`).
* `selPhase_eq_encSum`: the phase imprinted by the bank event is the encoded-module phase of the
  selected group, i.e. the input of the triple decoder.
* `destSum_eq_consPh`: the decoded destination phase is the child's resource phase of the
  selected alternative (`dest_term` handles the reindexing `C.Ev ≃ Fin T × Fin 3`).
-/

open Matrix

namespace Graded

namespace Bank.BatchW

variable {H : ℕ} {w : Fin H → ℕ} {M R q h K ng : ℕ}

/-- `Good` does not read the event ports. -/
lemma good_congr {x x' : Bits (BatchW H w M R q h K ng)}
    (hx : ∀ b, (∀ e i, b ≠ portA e i) → (∀ e i, b ≠ portB e i) → x b = x' b) :
    Good x ↔ Good x' := by
  have e1 : ∀ t i, x (tA t i) = x' (tA t i) := fun t i => hx _ (by simp) (by simp)
  have e2 : ∀ t i, x (tB t i) = x' (tB t i) := fun t i => hx _ (by simp) (by simp)
  have e3 : ∀ t k, x (iL t k) = x' (iL t k) := fun t k => hx _ (by simp) (by simp)
  have e4 : ∀ t k, x (iR t k) = x' (iR t k) := fun t k => hx _ (by simp) (by simp)
  have e5 : ∀ r i, x (bL r i) = x' (bL r i) := fun r i => hx _ (by simp) (by simp)
  have e6 : ∀ r i, x (bR r i) = x' (bR r i) := fun r i => hx _ (by simp) (by simp)
  have e7 : ∀ g, x (anc g) = x' (anc g) := fun g => hx _ (by simp) (by simp)
  have e8 : ∀ a, x (ind a) = x' (ind a) := fun a => hx _ (by simp) (by simp)
  simp only [Good, Clean, OneHot, e1, e2, e3, e4, e5, e6, e7, e8]

end Bank.BatchW

namespace Call

namespace CodedCall

variable {C : LevelImpl} {hT : C.Triple} (G : CodedCall C hT)

lemma labX_fD : Parity.labX G.fD = G.labXY := rfl
lemma labS_fD : Parity.labS G.fD = G.ycpR := rfl
lemma indX_fD : Parity.indX G.fD = G.teR := rfl
lemma indZ_fD : Parity.indZ G.fD = G.tzR := rfl
lemma scW_fD : Parity.scW G.fD = G.scR := rfl
lemma indS_fD : Parity.indS G.fD = G.eyR := rfl

/-! ### Supports -/

/-- Support of the input of the parent bank event. -/
def PredY (z : Bits G.Wire) : Prop :=
  ((z ∘ G.rP = bzero ∧ z ∘ G.oP = bzero) ∧ GoodSp G.labXY G.tzR G.teR G.scR G.ptW z ∧
    Bank.BatchW.Good (z ∘ G.fB)) ∧
  ∀ a, z (G.indR a) = decide (a = grpOf G.hq (G.alt (z ∘ Sum.inl ∘ Sum.inl ∘ Sum.inr ∘ Sum.inr)))

lemma predY_of_indGood {z : Bits G.Wire} (hz : G.IndGood z) : G.PredY z := by
  refine ⟨⟨⟨funext fun i => hz.zero _ (by simp) (by simp) (by simp) (by simp) (by simp) (by simp),
    funext fun i => hz.zero _ (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)⟩,
    ⟨⟨hz.tz, hz.te, hz.zero _ (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)⟩,
      hz.zero _ (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)⟩,
    ⟨⟨fun t i => ?_, fun t i => ?_, fun t k => ?_, fun t k => ?_, fun r i => ?_, fun r i => ?_,
      fun g => ?_⟩, _, fun a' => hz.ind a'⟩⟩, hz.ind⟩
  all_goals
    exact hz.zero _ (by simp [fB, BankTW.cls]) (by simp [fB, BankTW.cls])
      (by simp [fB, BankTW.cls]) (by simp [fB, BankTW.cls]) (by simp [fB, BankTW.cls])
      (by simp [fB, BankTW.cls])

lemma indep_predY :
    Parity.Indep (fun v => G.wcls v = .tc ∨ G.wcls v = .rr ∨ G.wcls v = .ro) G.PredY := by
  intro z z' hzz
  have key : ∀ v, G.wcls v ≠ .tc → G.wcls v ≠ .rr → G.wcls v ≠ .ro → z v = z' v :=
    fun v h1 h2 h3 => hzz v (by rintro (h | h | h) <;> contradiction)
  have e1 : z ∘ G.rP = z' ∘ G.rP := funext fun i => key _ (by simp) (by simp) (by simp)
  have e2 : z ∘ G.oP = z' ∘ G.oP := funext fun i => key _ (by simp) (by simp) (by simp)
  have e3 : z ∘ G.labXY = z' ∘ G.labXY := funext fun i => key _ (by simp) (by simp) (by simp)
  have e4 : ∀ a, z (G.teR a) = z' (G.teR a) := fun a => key _ (by simp) (by simp) (by simp)
  have e4' : ∀ c, z (G.tzR c) = z' (G.tzR c) := fun c => key _ (by simp) (by simp) (by simp)
  have e4'' : z G.scR = z' G.scR := key _ (by simp) (by simp) (by simp)
  have e5 : z G.ptW = z' G.ptW := key _ (by simp) (by simp) (by simp)
  have e6 : ∀ a, z (G.indR a) = z' (G.indR a) := fun a => key _ (by simp) (by simp) (by simp)
  have e7 : z ∘ Sum.inl ∘ Sum.inl ∘ Sum.inr ∘ Sum.inr =
      z' ∘ Sum.inl ∘ Sum.inl ∘ Sum.inr ∘ Sum.inr :=
    funext fun y => key (.inl (.inl (.inr (.inr y)))) (by simp) (by simp) (by simp)
  have e8 : Bank.BatchW.Good (z ∘ G.fB) ↔ Bank.BatchW.Good (z' ∘ G.fB) := by
    apply Bank.BatchW.good_congr
    intro b hA hB
    cases b
    · exact absurd rfl (hA _ _)
    · exact absurd rfl (hB _ _)
    all_goals
      exact key _ (by simp [fB, BankTW.cls]) (by simp [fB, BankTW.cls])
        (by simp [fB, BankTW.cls])
  simp only [PredY, GoodSp, GoodLd, e1, e2, e3, e4, e4', e4'', e5, e6, e7, e8]

/-- Support of the input of the triple decoder. -/
def PredZ (z : Bits G.Wire) : Prop := Parity.CleanR G.fD z ∧ z ∘ G.ycpR = z ∘ G.labY

lemma predZ_of_indGood {z : Bits G.Wire} (hz : G.IndGood z) : G.PredZ z := by
  refine ⟨⟨⟨⟨fun c => hz.tz c, fun a => hz.te a⟩, fun a => hz.ey a⟩, fun x hx => ?_⟩,
    funext hz.ycp⟩
  cases x <;> simp only [Parity.isTmpR] at hx
  all_goals
    exact hz.zero _ (by simp [fD, XW.cls]) (by simp [fD, XW.cls]) (by simp [fD, XW.cls])
      (by simp [fD, XW.cls]) (by simp [fD, XW.cls]) (by simp [fD, XW.cls])

lemma indep_predZ : Parity.Indep (fun v => G.wcls v = .tc) G.PredZ := by
  intro z z' hzz
  have key : ∀ v, G.wcls v ≠ .tc → z v = z' v := fun v h => hzz v h
  have e1 : ∀ a, z (Parity.indX G.fD a) = z' (Parity.indX G.fD a) :=
    fun a => key _ (by simp [indX_fD])
  have e1' : ∀ c, z (Parity.indZ G.fD c) = z' (Parity.indZ G.fD c) :=
    fun c => key _ (by simp [indZ_fD])
  have e2 : z ∘ Parity.labX G.fD = z' ∘ Parity.labX G.fD :=
    funext fun i => key _ (by simp [labX_fD])
  have e3 : ∀ a, z (Parity.indS G.fD a) = z' (Parity.indS G.fD a) :=
    fun a => key _ (by simp [indS_fD])
  have e4 : z ∘ Parity.labS G.fD = z' ∘ Parity.labS G.fD :=
    funext fun i => key _ (by simp [labS_fD])
  have e5 : z ∘ G.ycpR = z' ∘ G.ycpR := funext fun i => key _ (by simp)
  have e6 : z ∘ G.labY = z' ∘ G.labY := funext fun i => key _ (by simp)
  have e7 : ∀ x, Parity.isTmpR x → z (G.fD x) = z' (G.fD x) := by
    intro x hx
    cases x <;> simp only [Parity.isTmpR] at hx <;> exact key _ (by simp [fD, XW.cls])
  have hT' : (∀ x, Parity.isTmpR x → z (G.fD x) = false) ↔
      (∀ x, Parity.isTmpR x → z' (G.fD x) = false) :=
    ⟨fun h x hx => by rw [← e7 x hx]; exact h x hx,
      fun h x hx => by rw [e7 x hx]; exact h x hx⟩
  simp only [PredZ, Parity.CleanR, Parity.GoodLab, e1, e1', e2, e3, e4, e5, e6, hT']

/-! ### The bank phase is the encoded-module phase -/

/-- **Bank phase.** On one-hot group indicators at the selected group, the bank event's phase
is the phase of the encoded modules of the selected group (the decoder's input). -/
lemma selPhase_eq_encSum (z : Bits G.Wire)
    (hz : ∀ a, z (G.indR a) =
      decide (a = grpOf G.hq (G.alt (z ∘ Sum.inl ∘ Sum.inl ∘ Sum.inr ∘ Sum.inr)))) :
    Bank.BatchW.selPhase (G.bankData (z ∘ G.labXY)) (z ∘ G.fB) =
      Parity.encSum G.fD G.decF (Parity.resList G.q hT.T) z := by
  have hOne : Bank.BatchW.OneHot (z ∘ G.fB)
      (grpOf G.hq (G.alt (z ∘ Sum.inl ∘ Sum.inl ∘ Sum.inr ∘ Sum.inr))) := fun a' => hz a'
  rw [Bank.BatchW.selPhase_of_oneHot _ hOne]
  simp only [Parity.encSum, Parity.sum_resList]
  rw [← Fintype.sum_prod_type', ← Equiv.sum_comp (encEv hT G.q)]
  apply Finset.sum_congr rfl
  intro e _
  simp only [bankData, encMats, Parity.encPh, Parity.encQ, Parity.zquad_blockQ, Parity.encF,
    decF, labX_fD, G.decY_labXY]
  rfl

/-! ### The decoded phase is the child's resource phase -/

/-- The child's selected resource phase, read through the transport of its wires. -/
def consPh (z : Bits G.Wire) : ZMod 2 :=
  ∑ e, Circ.zbil (C.coeff (G.tgt (z ∘ Sum.inl ∘ Sum.inl)).1 e)
    ((z ∘ G.cE) ∘ G.lay.portA (P := G.Pers) e) ((z ∘ G.cE) ∘ G.lay.portB (P := G.Pers) e)

/-- Reindexing one destination pair as one child event. -/
lemma dest_term (p : C.Prog) (e : C.Ev) (z : Bits G.Wire) :
    Circ.zbil (hT.coeffT p (hT.equiv e).1)
        (z ∘ Parity.portA (Parity.dOut G.fD (hT.equiv e).1 (hT.equiv e).2))
        (z ∘ Parity.portB (Parity.dOut G.fD (hT.equiv e).1 (hT.equiv e).2)) =
      Circ.zbil (C.coeff p e) ((z ∘ G.cE) ∘ G.lay.portA (P := G.Pers) e)
        ((z ∘ G.cE) ∘ G.lay.portB (P := G.Pers) e) := by
  rw [hT.coeff_eq p e, zbil_submatrix_cast (hT.width_eq e)]
  have he : hT.equiv.symm ((hT.equiv e).1, (hT.equiv e).2) = e := by simp
  congr 1
  · funext i
    show z (Sum.inr (Sum.inl (G.lay.O _ _))) = z (Sum.inr (Sum.inl (G.lay.O _ _)))
    exact congrArg (fun t => z (Sum.inr (Sum.inl t))) (G.lay.O_congr he _ _ (by simp))
  · funext i
    show z (Sum.inr (Sum.inl (G.lay.O _ _))) = z (Sum.inr (Sum.inl (G.lay.O _ _)))
    exact congrArg (fun t => z (Sum.inr (Sum.inl t)))
      (G.lay.O_congr he _ _ (by simp [hT.width_eq e]))

/-- **Decoded phase.** If the selection register holds the slot label, the decoded destination
phase is the child's resource phase of the selected alternative. -/
lemma destSum_eq_consPh (z : Bits G.Wire) (hz : z ∘ G.ycpR = z ∘ G.labY) :
    Parity.destSum G.fD G.decF G.decSel (Parity.resList G.q hT.T) z = G.consPh z := by
  rw [Parity.destSum_resList]
  have hsel : ∀ c, G.decF (z ∘ Parity.labX G.fD) (G.decSel (z ∘ Parity.labS G.fD)) c =
      hT.coeffT (G.tgt (z ∘ Sum.inl ∘ Sum.inl)).1 c := by
    intro c
    have h1 : G.decZX (z ∘ G.labXY) = Sum.elim ((z ∘ Sum.inl ∘ Sum.inl) ∘ Sum.inl)
        ((z ∘ Sum.inl ∘ Sum.inl) ∘ Sum.inr ∘ Sum.inl) := by
      rw [G.decZX_labXY]
      funext x
      rcases x with x | x <;> rfl
    simp only [decF, decSel, labX_fD, labS_fD, hz, G.decS_labY, h1, G.decY_labXY, tgt]
    exact memberMat_sel hT G.hq _ _ c
  simp only [hsel]
  rw [← Fintype.sum_prod_type', ← Equiv.sum_comp hT.equiv]
  unfold consPh
  apply Finset.sum_congr rfl
  intro e _
  exact G.dest_term _ e z

end CodedCall

end Call

end Graded
