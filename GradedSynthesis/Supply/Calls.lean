import GradedSynthesis.Supply.Compact
import GradedSynthesis.Lookup.SelMap

/-!
# Three selected leaf calls on the six slots of the supply (Section 6.3)

`Supply.three_calls` composes a supplier of six pending phase states with three calls, under
explicit hypotheses. Here the calls are the actual selected leaf calls of Section 7.1
(`SelLeaf.call`), each placed on the common wire set by an injective map `φ d`
(`SelLeaf.records_sel_map`), and the supplier is the supply with the joint phase consumed from a
parent (`Supply.Wires.records_twin_feed_compact`).

* `Supply.twin_three_calls`: **the supply followed by the three placed calls.** The placement of
  call `d` puts its label on the compact label `b` and its two resources on the slots `(0, d)` and
  `(1, d)`; the matrix of the supplied entry is the lookup matrix of the calls' table on the compact
  label. If the wires of each call avoid the slots of the other calls, and no call's leaf data is a
  wire of another kind of any call, then on inputs satisfying the supply's conditions and the
  calls' good-input conditions the circuit applies `S₂ S₁ S₀`, where `S_d` is the placed selected
  leaf operator. The parent gives `2^{2n_S}` records of amplitude `2^{-n_S}`. Each double
  call adds `2^{4w}` choices of amplitude `2^{-2w}`, giving `teleWeights (n_S + 6w)`. The internal leaf
  addresses and modes of the calls are arbitrary wires and may differ.

The proof supplies the hypotheses of `Supply.three_calls`: the compact pending states are the
placed lookup phases (`SelLeaf.liftOp_pend`); the placed leaf operator changes only its own leaf
data (`pres_selOp`), so it commutes with the later phases (diagonal on the label and the later
slots) and with the later Hadamards (on wires outside its placement, `liftOp_comm`); and the
good-input conditions of a call read neither the other calls' slots nor any leaf data, so the
pending states and the earlier operators preserve them.
-/

open Matrix

set_option linter.unusedSectionVars false
set_option synthInstance.maxSize 2048

namespace Graded

namespace Supply

open Parity

/-! ### Operators changing only some wires -/

section Pres

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- `X` changes only the wires in `U`: its nonzero entries join states agreeing off `U`. -/
def Pres (X : Op ι) (U : ι → Prop) : Prop :=
  ∀ z z', X z z' ≠ 0 → ∀ v, ¬U v → z v = z' v

lemma supp_mul_of_pres {X : Op ι} {U : ι → Prop} (hX : Pres X U) {P : Bits ι → Prop}
    (hP : Indep U P) {K : Type*} {Y : Matrix (Bits ι) K ℂ} (hY : ∀ z k, Y z k ≠ 0 → P z) :
    ∀ z k, (X * Y) z k ≠ 0 → P z := by
  intro z k hz
  rw [Matrix.mul_apply] at hz
  obtain ⟨y, -, hy⟩ := Finset.exists_ne_zero_of_sum_ne_zero hz
  rw [hP z y (hX z y (left_ne_zero_of_mul hy))]
  exact hY y k (right_ne_zero_of_mul hy)

lemma comm_mono_id_of_pres {X : Op ι} {U : ι → Prop} (hX : Pres X U) {θ : Bits ι → ℂ}
    (hθ : Indep U θ) : Commute (mono id θ) X := by
  show mono id θ * X = X * mono id θ
  ext z z'
  rw [mono_id_eq_diagonal, Matrix.diagonal_mul, Matrix.mul_diagonal]
  by_cases h : X z z' = 0
  · simp [h]
  · rw [hθ z z' (hX z z' h)]
    ring

lemma pres_liftOp {κ : Type*} [Fintype κ] [DecidableEq κ] {f : κ → ι} (hf : Function.Injective f)
    {X : Op κ} {V : κ → Prop} (hX : Pres X V) :
    Pres (liftOp f X) (fun v => ∃ a, V a ∧ f a = v) := by
  intro z z' hz v hv
  rw [liftOp_apply hf] at hz
  split_ifs at hz with h
  · by_cases hr : ∃ a, f a = v
    · obtain ⟨a, rfl⟩ := hr
      exact hX _ _ hz a (fun ha => hv ⟨a, ha, rfl⟩)
    · exact h v hr
  · exact absurd rfl hz

/-- An operator lifted along a map avoiding a register commutes with the Hadamards on it. -/
lemma comm_liftOp_hReg {κ : Type*} [Fintype κ] [DecidableEq κ] {f : κ → ι}
    (hf : Function.Injective f) (X : Op κ) {n : ℕ} (r : Fin n → ι) (hfr : ∀ a i, f a ≠ r i) :
    Commute (liftOp f X) (Circ.listOp (Circ.hReg r)) := by
  classical
  show liftOp f X * Circ.listOp (Circ.hReg r) = Circ.listOp (Circ.hReg r) * liftOp f X
  rw [listOp_eq_liftOp_of_frame (fun v => ∃ i, r i = v) (Circ.hReg r) (frame_hReg r)]
  exact liftOp_comm hf Subtype.val_injective
    (fun a u => by obtain ⟨_, i, hi⟩ := u; exact fun h => hfr a i (h.trans hi.symm)) _ _

end Pres

/-! ### The selected leaf call -/

section Leaf

open SelLeaf

variable {bexp m K L ah al : ℕ} {C : Type} [Fintype C] [DecidableEq C]

/-- **The selected leaf operator changes only the leaf data.** -/
lemma pres_selOp (f : Bits (Fin L) → Bits (Fin ah) → Bits (Fin al) → Bits (Fin K))
    (V : Bits (Fin K) → Op (Micro.QL bexp m)) :
    Pres (selOp L ah al C f V : Op (SW bexp m K L ah al C)) (fun v => ∃ x, qW x = v) := by
  intro z z' hz v hv
  simp only [selOp, Matrix.of_apply] at hz
  split_ifs at hz with h
  · exact h v hv
  · exact absurd rfl hz

/-- The good-input conditions of a call read no leaf data. -/
lemma indep_good {G : Bits (SW bexp m K L ah al C) → Prop} (hG : ReadsLC G) :
    Indep (fun v : SW bexp m K L ah al C => ∃ x, qW x = v) (fun y => Good y ∧ G y) := by
  intro z z' h
  have hq : ∀ v : SW bexp m K L ah al C, (∀ x, qW x ≠ v) → z v = z' v :=
    fun v hv => h v fun ⟨x, hx⟩ => hv x hx
  have h1 : ∀ k, z ((W false).dst k) = z' ((W false).dst k) := fun k => hq _ fun x => by wires2
  have h2 : ∀ τ, z (tmpW τ) = z' (tmpW τ) := fun τ => hq _ fun x => by wires2
  have h3 : ∀ t, z ((W false).pa t) = z' ((W false).pa t) := fun t => hq _ fun x => by wires2
  have h4 : ∀ t, z ((W false).pb t) = z' ((W false).pb t) := fun t => hq _ fun x => by wires2
  have h5 : ∀ β, z ((W false).ind β) = z' ((W false).ind β) := fun β => hq _ fun x => by wires2
  have h6 : z ∘ (W false).res = z' ∘ (W false).res :=
    funext fun k => hq _ fun x => by wires2
  have h7 : z ∘ (W true).res = z' ∘ (W true).res :=
    funext fun k => hq _ fun x => by wires2
  have h8 : G z = G z' := hG z z' (fun i => hq _ fun x => by wires2)
    (fun c => hq _ fun x => by wires2)
  simp only [Good, XorLk.Wires.Clean, h1, h2, h3, h4, h5, h6, h7, h8]

end Leaf

/-! ### Three placed calls after the supply -/

section Three

open SelLeaf

variable {κ : Type*} [Fintype κ] [DecidableEq κ] {Ls q : ℕ}
variable {bexp m K L ah al : ℕ} {C : Type} [Fintype C] [DecidableEq C]
variable {P : BProg (Fin (K + m)) (Micro.nD bexp m K) (Micro.DecO bexp)}
  {Lk : Bits (Fin K) → Bits (Fin m) → Micro.LSt}

/-- The placed selected leaf operator of call `d`. -/
noncomputable def leafS (φ : Fin 3 → SW bexp m K L ah al C → κ)
    (tab : Bits (Fin L) → Bits (Fin ah) → Bits (Fin al) → Bits (Fin K))
    (Lk : Bits (Fin K) → Bits (Fin m) → Micro.LSt) (d : Fin 3) : Op κ :=
  liftOp (φ d) (selOp L ah al C tab (fun p => Micro.csemG Lk p) : Op (SW bexp m K L ah al C))

/-- **Three placed selected leaf calls after any supplier of the six compact pending states.**
The placement of call `d` puts its label on the compact label `b` and its two resources on the
slots `(0, d)` and `(1, d)`; the wires of each call avoid the slots of the other calls, and no
call's leaf data is a wire of another kind of any call. -/
theorem placed_calls (hP : ∀ p a, P.eval (Micro.decIn m K p a) = Micro.decOut bexp (Lk p a))
    (W : Wires κ Ls q 2 (LeafCall.wd ah al K))
    (tab : Bits (Fin L) → Bits (Fin ah) → Bits (Fin al) → Bits (Fin K)) (b : Fin L → κ)
    (φ : Fin 3 → SW bexp m K L ah al C → κ) (hφ : ∀ d, Function.Injective (φ d))
    (hlab : ∀ d i, φ d (labW i) = b i)
    (hres₀ : ∀ d β, φ d ((SelLeaf.W false).res β) = W.yW 0 d β)
    (hres₁ : ∀ d β, φ d ((SelLeaf.W true).res β) = W.yW 1 d β)
    (hslot : ∀ d d', d ≠ d' → ∀ v c β, φ d v ≠ W.yW c d' β)
    (hdata : ∀ d d' x v, (∀ y, qW y ≠ v) → φ d' (qW x) ≠ φ d v)
    (corr₁ corr₂ : Fin 3 → Bits (Fin (LeafCall.wd ah al K + LeafCall.wd ah al K)) →
      List (Gate (SW bexp m K L ah al C)))
    (G : Fin 3 → Bits (SW bexp m K L ah al C) → Prop)
    (hc₁ : ∀ d, CorrValid (corr₁ d) (SelLeaf.W false).lab (SelLeaf.W false).port
      (XorLk.Wires.lkQ tab) (G d))
    (hc₂ : ∀ d, CorrValid (corr₂ d) (SelLeaf.W true).lab (SelLeaf.W true).port
      (XorLk.Wires.lkQ tab) (G d))
    (hG : ∀ d, ReadsLC (G d))
    {Kc K₀ : Type*} [Fintype Kc] [DecidableEq Kc] [Fintype K₀] {sup : Circ κ}
    {E₀ : Matrix (Bits κ) K₀ ℂ} {V : Matrix Kc K₀ ℂ} {γ : List ℝ} {E : Matrix (Bits κ) Kc ℂ}
    (hs : RecordsAre sup E₀
      (W.pendC (XorLk.Wires.lkF tab) b (0, 0) * (W.pendC (XorLk.Wires.lkF tab) b (1, 0) *
        (W.pendC (XorLk.Wires.lkF tab) b (0, 1) * (W.pendC (XorLk.Wires.lkF tab) b (1, 1) *
          (W.pendC (XorLk.Wires.lkF tab) b (0, 2) * (W.pendC (XorLk.Wires.lkF tab) b (1, 2) *
            E)))))) V γ)
    (hA : ∀ z k, E z k ≠ 0 → ∀ d, Good (z ∘ φ d) ∧ G d (z ∘ φ d)) :
    RecordsAre (((sup.seq ((call P (corr₁ 0) (corr₂ 0)).map (φ 0))).seq
        ((call P (corr₁ 1) (corr₂ 1)).map (φ 1))).seq ((call P (corr₁ 2) (corr₂ 2)).map (φ 2)))
      E₀ (leafS φ tab Lk 2 * (leafS φ tab Lk 1 * (leafS φ tab Lk 0 * E)))
      ((1 : Matrix Kc Kc ℂ) * ((1 : Matrix Kc Kc ℂ) * ((1 : Matrix Kc Kc ℂ) * V)))
      (((γ.flatMap fun g => (teleWeights (LeafCall.wd ah al K + LeafCall.wd ah al K)).map
        (· * g)).flatMap fun g => (teleWeights (LeafCall.wd ah al K + LeafCall.wd ah al K)).map
          (· * g)).flatMap fun g => (teleWeights (LeafCall.wd ah al K + LeafCall.wd ah al K)).map
            (· * g)) := by
  -- the pending states of the supply are the placed lookup phases
  have hpend : ∀ (c : Fin 2) (d : Fin 3), W.pendC (XorLk.Wires.lkF tab) b (c, d) =
      liftOp (φ d) (pend tab (decide (c = 1)) : Op (SW bexp m K L ah al C)) := by
    intro c d
    rw [liftOp_pend (hφ d)]
    have el : φ d ∘ (SelLeaf.W (decide (c = 1))).lab = b := funext fun i => hlab d i
    have er : φ d ∘ (SelLeaf.W (decide (c = 1))).res = W.yW c d := by
      funext β
      by_cases hc : c = 0
      · subst hc
        exact hres₀ d β
      · have hc1 : c = 1 := by omega
        subst hc1
        exact hres₁ d β
    rw [el, er]
    rfl
  -- the good-input conditions of call `d` on the common wires
  set Adm : Fin 3 → Bits κ → Prop := fun d z => Good (z ∘ φ d) ∧ G d (z ∘ φ d) with hAdm
  have hAslot : ∀ d c d', d ≠ d' → Indep (fun v => ∃ β, W.yW c d' β = v) (Adm d) := by
    intro d c d' hdd z z' h
    have : z ∘ φ d = z' ∘ φ d := funext fun v => h _ fun ⟨β, hβ⟩ => hslot d d' hdd v c β hβ.symm
    simp only [hAdm, this]
  have hAdata : ∀ d d', Indep (fun v => ∃ a, (∃ x, qW x = a) ∧ φ d' a = v) (Adm d) := by
    intro d d' z z' h
    apply indep_good (hG d)
    intro v hv
    exact h _ fun ⟨a, ⟨x, hx⟩, ha⟩ => hdata d d' x v (fun y hy => hv ⟨y, hy⟩) (hx ▸ ha)
  have hpresS : ∀ d, Pres (leafS φ tab Lk d) (fun v => ∃ a, (∃ x, qW x = a) ∧ φ d a = v) :=
    fun d => pres_liftOp (hφ d) (pres_selOp tab _)
  -- support preservation by a pending state of another call
  have hsuppP : ∀ d c d', d ≠ d' → ∀ {Y : Matrix (Bits κ) Kc ℂ},
      (∀ z k, Y z k ≠ 0 → Adm d z) →
      ∀ z k, (W.pendC (XorLk.Wires.lkF tab) b (c, d') * Y) z k ≠ 0 → Adm d z := by
    intro d c d' hdd Y hY
    unfold Wires.pendC selQ
    exact W.supp_slot_mul (c, d') (hAslot d c d' hdd) hY
  have hsuppS : ∀ d d', ∀ {Y : Matrix (Bits κ) Kc ℂ}, (∀ z k, Y z k ≠ 0 → Adm d z) →
      ∀ z k, (leafS φ tab Lk d' * Y) z k ≠ 0 → Adm d z :=
    fun d d' _ hY => supp_mul_of_pres (hpresS d') (hAdata d d') hY
  have hE' : ∀ d, ∀ z k, E z k ≠ 0 → Adm d z := fun d z k hz => hA z k hz d
  -- commutation of an earlier call's operator with a later pending state
  have hcomm : ∀ d d', d ≠ d' → ∀ c : Fin 2,
      Commute (leafS φ tab Lk d) (W.pendC (XorLk.Wires.lkF tab) b (c, d')) := by
    intro d d' hdd c
    unfold Wires.pendC
    refine Commute.mul_right ?_ ?_
    · unfold selQ
      refine (comm_mono_id_of_pres (hpresS d) ?_).symm
      intro z z' h
      have h1 : z ∘ b = z' ∘ b := funext fun i => h _ fun ⟨a, ⟨x, hx⟩, ha⟩ => by
        rw [← hlab d i, ← hx] at ha
        exact absurd ((hφ d) ha) (by wires2)
      have h2 : z ∘ W.yW c d' = z' ∘ W.yW c d' := funext fun β => h _ fun ⟨a, _, ha⟩ =>
        hslot d d' hdd a c β ha
      simp only [h1, h2]
    · exact comm_liftOp_hReg (hφ d) _ _ fun a β => hslot d d' hdd a c β
  exact three_calls (fun cd => W.pendC (XorLk.Wires.lkF tab) b cd) hs
    (fun d => (call P (corr₁ d) (corr₂ d)).map (φ d)) (leafS φ tab Lk)
    (fun _ => teleWeights (LeafCall.wd ah al K + LeafCall.wd ah al K))
    (fun d X => ∀ z k, X z k ≠ 0 → Adm d z)
    (fun d X hX => by
      have e0 := hpend 0 d
      have e1 := hpend 1 d
      simp only [show decide ((0 : Fin 2) = 1) = false from rfl] at e0
      rw [e0, e1]
      exact records_sel_map hP tab (hc₁ d) (hc₂ d) (hG d) (hφ d) hX)
    (fun c => hcomm 0 1 (by decide) c) (fun c => hcomm 0 2 (by decide) c)
    (fun c => hcomm 1 2 (by decide) c)
    (hsuppP 0 0 1 (by decide) (hsuppP 0 1 1 (by decide) (hsuppP 0 0 2 (by decide)
      (hsuppP 0 1 2 (by decide) (hE' 0)))))
    (hsuppP 1 0 2 (by decide) (hsuppP 1 1 2 (by decide) (hsuppS 1 0 (hE' 1))))
    (hsuppS 2 1 (hsuppS 2 0 (hE' 2)))

/-- The compact label of the placed calls avoids the slots. -/
lemma lab_ne_slot (W : Wires κ Ls q 2 (LeafCall.wd ah al K)) (b : Fin L → κ)
    (φ : Fin 3 → SW bexp m K L ah al C → κ) (hφ : ∀ d, Function.Injective (φ d))
    (hlab : ∀ d i, φ d (labW i) = b i)
    (hres₀ : ∀ d β, φ d ((SelLeaf.W false).res β) = W.yW 0 d β)
    (hres₁ : ∀ d β, φ d ((SelLeaf.W true).res β) = W.yW 1 d β) :
    ∀ i c d β, b i ≠ W.yW c d β := by
  intro i c d β h
  by_cases hc : c = 0
  · subst hc
    rw [← hlab d i, ← hres₀ d β] at h
    exact absurd ((hφ d) h) (by wires2)
  · have hc1 : c = 1 := by omega
    subst hc1
    rw [← hlab d i, ← hres₁ d β] at h
    exact absurd ((hφ d) h) (by wires2)

/-- **The supply followed by the three placed selected leaf calls.** -/
theorem twin_three_calls (hP : ∀ p a, P.eval (Micro.decIn m K p a) = Micro.decOut bexp (Lk p a))
    (W : Wires κ Ls q 2 (LeafCall.wd ah al K))
    (f : Bits (Fin Ls) → Fin q × Fin q →
      Matrix (Fin (LeafCall.wd ah al K)) (Fin (LeafCall.wd ah al K)) (ZMod 2))
    (tab : Bits (Fin L) → Bits (Fin ah) → Bits (Fin al) → Bits (Fin K)) (b : Fin L → κ)
    (φ : Fin 3 → SW bexp m K L ah al C → κ) (hφ : ∀ d, Function.Injective (φ d))
    (hlab : ∀ d i, φ d (labW i) = b i)
    (hres₀ : ∀ d β, φ d ((SelLeaf.W false).res β) = W.yW 0 d β)
    (hres₁ : ∀ d β, φ d ((SelLeaf.W true).res β) = W.yW 1 d β)
    (hslot : ∀ d d', d ≠ d' → ∀ v c β, φ d v ≠ W.yW c d' β)
    (hdata : ∀ d d' x v, (∀ y, qW y ≠ v) → φ d' (qW x) ≠ φ d v)
    {r : Fin (nS q 2 (LeafCall.wd ah al K) + nS q 2 (LeafCall.wd ah al K)) → κ}
    (hW : FeedWires r W.oS W.lab) (hr : W.Outside r)
    {corr : Bits (Fin (nS q 2 (LeafCall.wd ah al K) + nS q 2 (LeafCall.wd ah al K))) →
      List (Gate κ)}
    {Gs : Bits κ → Prop} (hc : CorrValid corr W.lab W.oS (Wires.jointQ (twin f)) Gs)
    (hGs : Indep W.Own Gs)
    (corr₁ corr₂ : Fin 3 → Bits (Fin (LeafCall.wd ah al K + LeafCall.wd ah al K)) →
      List (Gate (SW bexp m K L ah al C)))
    (G : Fin 3 → Bits (SW bexp m K L ah al C) → Prop)
    (hc₁ : ∀ d, CorrValid (corr₁ d) (SelLeaf.W false).lab (SelLeaf.W false).port
      (XorLk.Wires.lkQ tab) (G d))
    (hc₂ : ∀ d, CorrValid (corr₂ d) (SelLeaf.W true).lab (SelLeaf.W true).port
      (XorLk.Wires.lkQ tab) (G d))
    (hG : ∀ d, ReadsLC (G d))
    {Kc : Type*} [Fintype Kc] [DecidableEq Kc] {E : Matrix (Bits κ) Kc ℂ}
    (hE : ∀ z k, E z k ≠ 0 →
      (W.Clean z ∧ ∃ s, ∀ p, z (W.pI p) = decide (p = s)) ∧ z ∘ r = bzero ∧ Gs z)
    (hS : ∀ z k, E z k ≠ 0 → W.Supp f (XorLk.Wires.lkF tab) b z)
    (hA : ∀ z k, E z k ≠ 0 → ∀ d, Good (z ∘ φ d) ∧ G d (z ∘ φ d)) :
    RecordsAre
      (((((Circ.ofList W.hY).seq (W.circ (Circ.feedWith r W.oS corr))).seq
        ((call P (corr₁ 0) (corr₂ 0)).map (φ 0))).seq ((call P (corr₁ 1) (corr₂ 1)).map (φ 1))).seq
        ((call P (corr₁ 2) (corr₂ 2)).map (φ 2)))
      (selQ W.lab r (Wires.jointQ (twin f)) * Circ.listOp (Circ.hReg r) * E)
      (leafS φ tab Lk 2 * (leafS φ tab Lk 1 * (leafS φ tab Lk 0 * E)))
      ((1 : Matrix Kc Kc ℂ) * ((1 : Matrix Kc Kc ℂ) * ((1 : Matrix Kc Kc ℂ) * 1)))
      (teleWeights (nS q 2 (LeafCall.wd ah al K) + (LeafCall.wd ah al K + LeafCall.wd ah al K) +
        (LeafCall.wd ah al K + LeafCall.wd ah al K) +
        (LeafCall.wd ah al K + LeafCall.wd ah al K))) := by
  have hb := lab_ne_slot W b φ hφ hlab hres₀ hres₁
  have h := placed_calls hP W tab b φ hφ hlab hres₀ hres₁ hslot hdata corr₁ corr₂ G hc₁ hc₂ hG
    (W.records_twin_feed_compact f hW hr hc hGs (XorLk.Wires.lkF tab) b hb hE hS) hA
  rwa [teleWeights_seq, teleWeights_seq, teleWeights_seq] at h

end Three

/-! ### A layout of the three calls -/

section Layout

open SelLeaf

/-- Decidable equality of the supply's registers, assembled summand by summand (the nested sum is
too deep for the default instance search). -/
instance instDecidableEqReg (L q H w : ℕ) : DecidableEq (Reg L q H w) :=
  @instDecidableEqSum _ _ inferInstance
    (@instDecidableEqSum _ _ inferInstance
      (@instDecidableEqSum _ _ inferInstance
        (@instDecidableEqSum _ _ inferInstance
          (@instDecidableEqSum _ _ inferInstance
            (@instDecidableEqSum _ _ inferInstance
              (@instDecidableEqSum _ _ inferInstance inferInstance))))))

/-- The supply's registers form a finite type. -/
instance instFintypeReg (L q H w : ℕ) : Fintype (Reg L q H w) :=
  @instFintypeSum _ _ inferInstance
    (@instFintypeSum _ _ inferInstance
      (@instFintypeSum _ _ inferInstance
        (@instFintypeSum _ _ inferInstance
          (@instFintypeSum _ _ inferInstance
            (@instFintypeSum _ _ inferInstance
              (@instFintypeSum _ _ inferInstance inferInstance))))))

variable (Ls q bexp m K L ah al : ℕ) (C : Type) [Fintype C] [DecidableEq C]

/-- The wires shared by the three calls and reused by each: the program register, the leaf
data, the interpreter's temporaries, the correction workspace, the two ports and the low
indicators. -/
abbrev ShW : Type :=
  Fin K ⊕ Micro.QL bexp m ⊕ Fin (Micro.tL bexp m K) ⊕ C ⊕ Fin (LeafCall.wd ah al K) ⊕
    Fin (LeafCall.wd ah al K) ⊕ Bits (Fin al)

/-- The wires of one call: its modes and its two addresses. -/
abbrev OwnW : Type := Fin 2 ⊕ Fin ah ⊕ Fin al

/-- **The common wire set**: the supply's registers, the compact label, the shared wires and the
own wires of the three calls. -/
abbrev CW : Type :=
  Reg Ls q 2 (LeafCall.wd ah al K) ⊕ (Fin L ⊕ (ShW bexp m K ah al C ⊕ (Fin 3 × OwnW ah al)))

instance : DecidableEq (ShW bexp m K ah al C) :=
  @instDecidableEqSum _ _ inferInstance
    (@instDecidableEqSum _ _ inferInstance
      (@instDecidableEqSum _ _ inferInstance
        (@instDecidableEqSum _ _ inferInstance
          (@instDecidableEqSum _ _ inferInstance
            (@instDecidableEqSum _ _ inferInstance inferInstance)))))
instance : Fintype (ShW bexp m K ah al C) :=
  @instFintypeSum _ _ inferInstance
    (@instFintypeSum _ _ inferInstance
      (@instFintypeSum _ _ inferInstance
        (@instFintypeSum _ _ inferInstance
          (@instFintypeSum _ _ inferInstance
            (@instFintypeSum _ _ inferInstance inferInstance)))))
instance : DecidableEq (CW Ls q bexp m K L ah al C) :=
  @instDecidableEqSum _ _ inferInstance
    (@instDecidableEqSum _ _ inferInstance (@instDecidableEqSum _ _ inferInstance inferInstance))
instance : Fintype (CW Ls q bexp m K L ah al C) :=
  @instFintypeSum _ _ inferInstance
    (@instFintypeSum _ _ inferInstance (@instFintypeSum _ _ inferInstance inferInstance))

/-- The supply's registers on the common wires. -/
def supW : Wires (CW Ls q bexp m K L ah al C) Ls q 2 (LeafCall.wd ah al K) :=
  ⟨Sum.inl, Sum.inl_injective⟩

/-- The compact label on the common wires. -/
def labC (i : Fin L) : CW Ls q bexp m K L ah al C := Sum.inr (Sum.inl i)

/-- **The placement of call `d`**: its label on the compact label, its resources on the slots
`(0, d)` and `(1, d)`, its modes and addresses on its own wires, everything else on the shared
wires. -/
def placeC (d : Fin 3) : SW bexp m K L ah al C → CW Ls q bexp m K L ah al C
  | .inl (.inl (.inl (.inl i))) => .inr (.inr (.inr (d, .inl i)))
  | .inl (.inl (.inl (.inr (.inl k)))) => .inr (.inr (.inl (.inl k)))
  | .inl (.inl (.inl (.inr (.inr x)))) => .inr (.inr (.inl (.inr (.inl x))))
  | .inl (.inl (.inr τ)) => .inr (.inr (.inl (.inr (.inr (.inl τ)))))
  | .inl (.inr c) => .inr (.inr (.inl (.inr (.inr (.inr (.inl c))))))
  | .inr (.inl i) => .inr (.inl i)
  | .inr (.inr (.inl i)) => .inr (.inr (.inr (d, .inr (.inl i))))
  | .inr (.inr (.inr (.inl i))) => .inr (.inr (.inr (d, .inr (.inr i))))
  | .inr (.inr (.inr (.inr (.inl t)))) => .inr (.inr (.inl (.inr (.inr (.inr (.inr (.inl t)))))))
  | .inr (.inr (.inr (.inr (.inr (.inl t))))) =>
      .inr (.inr (.inl (.inr (.inr (.inr (.inr (.inr (.inl t))))))))
  | .inr (.inr (.inr (.inr (.inr (.inr (.inl β)))))) =>
      .inr (.inr (.inl (.inr (.inr (.inr (.inr (.inr (.inr β))))))))
  | .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl k))))))) =>
      .inl (.inr (.inr (.inr (.inr (.inr (.inr (.inl (0, d, k))))))))
  | .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr k))))))) =>
      .inl (.inr (.inr (.inr (.inr (.inr (.inr (.inl (1, d, k))))))))

lemma placeC_injective (d : Fin 3) : Function.Injective (placeC Ls q bexp m K L ah al C d) := by
  intro x y h
  rcases x with ((((i | k | x) | τ) | c) | i | i | i | t | t | β | k | k) <;>
  rcases y with ((((i' | k' | x') | τ') | c') | i' | i' | i' | t' | t' | β' | k' | k') <;>
  simp_all [placeC]

lemma placeC_lab (d : Fin 3) (i : Fin L) :
    placeC Ls q bexp m K L ah al C d (labW i) = labC Ls q bexp m K L ah al C i := rfl

lemma placeC_res₀ (d : Fin 3) (β : Fin (LeafCall.wd ah al K + LeafCall.wd ah al K)) :
    placeC Ls q bexp m K L ah al C d ((SelLeaf.W false).res β) =
      (supW Ls q bexp m K L ah al C).yW 0 d β := rfl

lemma placeC_res₁ (d : Fin 3) (β : Fin (LeafCall.wd ah al K + LeafCall.wd ah al K)) :
    placeC Ls q bexp m K L ah al C d ((SelLeaf.W true).res β) =
      (supW Ls q bexp m K L ah al C).yW 1 d β := rfl

lemma placeC_slot (d d' : Fin 3) (hdd : d ≠ d') (v : SW bexp m K L ah al C) (c : Fin 2)
    (β : Fin (LeafCall.wd ah al K + LeafCall.wd ah al K)) :
    placeC Ls q bexp m K L ah al C d v ≠ (supW Ls q bexp m K L ah al C).yW c d' β := by
  rcases v with ((((i | k | x) | τ) | c) | i | i | i | t | t | β | k | k) <;>
    simp [placeC, supW, Wires.yW, hdd]

lemma placeC_data (d d' : Fin 3) (x : Micro.QL bexp m) (v : SW bexp m K L ah al C)
    (hv : ∀ y, qW y ≠ v) :
    placeC Ls q bexp m K L ah al C d' (qW x) ≠ placeC Ls q bexp m K L ah al C d v := by
  rcases v with ((((i | k | y) | τ) | c) | i | i | i | t | t | β | k | k) <;>
    simp [placeC, qW, gP]
  exact fun h => hv y (by subst h; rfl)

end Layout

/-- **The supply and three selected leaf calls on one layout** (`CW`): the calls share the
program register, the leaf data, the temporaries, the correction workspace and the lookup
scratch, read the compact label `labC`, consume the slots `(0, d)` and `(1, d)`, and have their own
modes and addresses. On inputs satisfying the supply's conditions and every call's good-input
conditions, the circuit applies `S₂ S₁ S₀` with the records `teleWeights (n_S + 6w)`. -/
theorem twin_three_calls_layout {Ls q bexp m K L ah al : ℕ} {C : Type} [Fintype C] [DecidableEq C]
    {P : BProg (Fin (K + m)) (Micro.nD bexp m K) (Micro.DecO bexp)}
    {Lk : Bits (Fin K) → Bits (Fin m) → Micro.LSt}
    (hP : ∀ p a, P.eval (Micro.decIn m K p a) = Micro.decOut bexp (Lk p a))
    (f : Bits (Fin Ls) → Fin q × Fin q →
      Matrix (Fin (LeafCall.wd ah al K)) (Fin (LeafCall.wd ah al K)) (ZMod 2))
    (tab : Bits (Fin L) → Bits (Fin ah) → Bits (Fin al) → Bits (Fin K))
    {r : Fin (nS q 2 (LeafCall.wd ah al K) + nS q 2 (LeafCall.wd ah al K)) →
      CW Ls q bexp m K L ah al C}
    (hW : FeedWires r (supW Ls q bexp m K L ah al C).oS (supW Ls q bexp m K L ah al C).lab)
    (hr : (supW Ls q bexp m K L ah al C).Outside r)
    {corr : Bits (Fin (nS q 2 (LeafCall.wd ah al K) + nS q 2 (LeafCall.wd ah al K))) →
      List (Gate (CW Ls q bexp m K L ah al C))}
    {Gs : Bits (CW Ls q bexp m K L ah al C) → Prop}
    (hc : CorrValid corr (supW Ls q bexp m K L ah al C).lab (supW Ls q bexp m K L ah al C).oS
      (Wires.jointQ (twin f)) Gs)
    (hGs : Indep (supW Ls q bexp m K L ah al C).Own Gs)
    (corr₁ corr₂ : Fin 3 → Bits (Fin (LeafCall.wd ah al K + LeafCall.wd ah al K)) →
      List (Gate (SelLeaf.SW bexp m K L ah al C)))
    (G : Fin 3 → Bits (SelLeaf.SW bexp m K L ah al C) → Prop)
    (hc₁ : ∀ d, CorrValid (corr₁ d) (SelLeaf.W false).lab (SelLeaf.W false).port
      (XorLk.Wires.lkQ tab) (G d))
    (hc₂ : ∀ d, CorrValid (corr₂ d) (SelLeaf.W true).lab (SelLeaf.W true).port
      (XorLk.Wires.lkQ tab) (G d))
    (hG : ∀ d, SelLeaf.ReadsLC (G d))
    {Kc : Type*} [Fintype Kc] [DecidableEq Kc] {E : Matrix (Bits (CW Ls q bexp m K L ah al C)) Kc ℂ}
    (hE : ∀ z k, E z k ≠ 0 →
      ((supW Ls q bexp m K L ah al C).Clean z ∧
        ∃ s, ∀ p, z ((supW Ls q bexp m K L ah al C).pI p) = decide (p = s)) ∧
      z ∘ r = bzero ∧ Gs z)
    (hS : ∀ z k, E z k ≠ 0 → (supW Ls q bexp m K L ah al C).Supp f (XorLk.Wires.lkF tab)
      (labC Ls q bexp m K L ah al C) z)
    (hA : ∀ z k, E z k ≠ 0 → ∀ d,
      SelLeaf.Good (z ∘ placeC Ls q bexp m K L ah al C d) ∧
        G d (z ∘ placeC Ls q bexp m K L ah al C d)) :
    RecordsAre
      (((((Circ.ofList (supW Ls q bexp m K L ah al C).hY).seq
        ((supW Ls q bexp m K L ah al C).circ (Circ.feedWith r (supW Ls q bexp m K L ah al C).oS
          corr))).seq
        ((SelLeaf.call P (corr₁ 0) (corr₂ 0)).map (placeC Ls q bexp m K L ah al C 0))).seq
        ((SelLeaf.call P (corr₁ 1) (corr₂ 1)).map (placeC Ls q bexp m K L ah al C 1))).seq
        ((SelLeaf.call P (corr₁ 2) (corr₂ 2)).map (placeC Ls q bexp m K L ah al C 2)))
      (selQ (supW Ls q bexp m K L ah al C).lab r (Wires.jointQ (twin f)) *
        Circ.listOp (Circ.hReg r) * E)
      (leafS (placeC Ls q bexp m K L ah al C) tab Lk 2 *
        (leafS (placeC Ls q bexp m K L ah al C) tab Lk 1 *
          (leafS (placeC Ls q bexp m K L ah al C) tab Lk 0 * E)))
      ((1 : Matrix Kc Kc ℂ) * ((1 : Matrix Kc Kc ℂ) * ((1 : Matrix Kc Kc ℂ) * 1)))
      (teleWeights (nS q 2 (LeafCall.wd ah al K) + (LeafCall.wd ah al K + LeafCall.wd ah al K) +
        (LeafCall.wd ah al K + LeafCall.wd ah al K) +
        (LeafCall.wd ah al K + LeafCall.wd ah al K))) :=
  twin_three_calls hP (supW Ls q bexp m K L ah al C) f tab (labC Ls q bexp m K L ah al C)
    (placeC Ls q bexp m K L ah al C) (placeC_injective Ls q bexp m K L ah al C)
    (placeC_lab Ls q bexp m K L ah al C) (placeC_res₀ Ls q bexp m K L ah al C)
    (placeC_res₁ Ls q bexp m K L ah al C) (placeC_slot Ls q bexp m K L ah al C)
    (placeC_data Ls q bexp m K L ah al C) hW hr hc hGs corr₁ corr₂ G hc₁ hc₂ hG hE hS hA

end Supply

end Graded
