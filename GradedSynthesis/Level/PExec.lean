import GradedSynthesis.Level.PMid

/-!
# One execution of the four-scale average with an abstract call

`exec_eq`: one execution of the scale-`σ` average in direction `a ⊕ df` with enable `k`
(`Logical.avgImpl (QT U t) ZQ σ (a ⊕ df) k`, selected over the read-only region, the selector and
the modes) is the circuit: the coin Hadamards, the preparation of `Q_t`, the middle (`mid_eq`),
the preparation reversed and the coin Hadamards; one placed call in the middle (Section 4.4,
Eq. (65)).
-/

open Matrix

set_option linter.unusedSectionVars false
set_option synthInstance.maxSize 16384

namespace Graded

namespace Level

namespace CWg

open Prog Node Logical Colour

section Exec

variable {Ro : Type} [Fintype Ro] [DecidableEq Ro] {h j : ℕ} {CW CD Sc : Type} [Fintype CW] [DecidableEq CW]
  [Fintype CD] [DecidableEq CD] [Fintype Sc] [DecidableEq Sc] {nb wr : ℕ} {n1 n2 n3 : ℕ}

section Defs

variable (Ro h j CW CD Sc nb wr n1 n2 n3)

/-- The flag ⊕ coins ⊕ selected-child wires on the colour wires. -/
def gN : Fin 2 ⊕ (Unit ⊕ XQ h j CW CD) → CWg Ro h j CW CD Sc nb wr n1 n2 n3 :=
  fun v => nodC Ro h j CW CD Sc nb wr n1 n2 n3 (eP v)

/-- The coin Hadamards. -/
def coinH : List (Gate (CWg Ro h j CW CD Sc nb wr n1 n2 n3)) :=
  (Circ.hLayer (coinW 2 (Unit ⊕ XQ h j CW CD))).map
    (Gate.map (gN Ro h j CW CD Sc nb wr n1 n2 n3))

/-- The preparation of `Q_t`. -/
noncomputable def prepL (t : Fin h → Bool) : List (Gate (CWg Ro h j CW CD Sc nb wr n1 n2 n3)) :=
  (prepGatesQ t ++ cswapG).map (Gate.map (qC (CD := CD) (CW := CW) (nb := nb) (wr := wr) (Ro := Ro) (h := h)
    (j := j) (Sc := Sc) (n1 := n1) (n2 := n2) (n3 := n3)))

/-- **One execution of the scale-`σ` average**, logically, on the colour wires: the implemented
average in direction `a ⊕ df` with enable `k`, for the family of the read-only value and the modes,
selected over the read-only region, the selector and the modes. -/
noncomputable def exT (Uf : Bits (Ro ⊕ Fin 2) → Bits (FW h j) → Bits (FW h j) → Op (CW ⊕ CD))
    (t : Fin h → Bool) (df : Bool) : Op (CWg Ro h j CW CD Sc nb wr n1 n2 n3) :=
  liftOp Sum.inl (selOpG fun c : Bits (Ro ⊕ (Fin 4 ⊕ Fin 2)) =>
    liftOp (eP : Fin 2 ⊕ (Unit ⊕ XQ h j CW CD) ≃ _)
      (avgImpl (QT (Uf (rmS c)) t) ZQ (σOf (c ∘ Sum.inr ∘ Sum.inl))
        (xor (c (.inr (.inr 0))) df) (c (.inr (.inr 1)))))

end Defs

lemma gN_injective : Function.Injective (gN Ro h j CW CD Sc nb wr n1 n2 n3) := by
  intro a b hab
  simp only [gN, nodC, Sum.inl.injEq, Sum.inr.injEq] at hab
  exact eP.injective hab

lemma listOp_coinH :
    Circ.listOp (coinH Ro h j CW CD Sc nb wr n1 n2 n3) =
      liftOp (gN Ro h j CW CD Sc nb wr n1 n2 n3) (HcG 2 (Unit ⊕ XQ h j CW CD)) := by
  rw [coinH, Circ.listOp_map gN_injective]
  rfl

lemma listOp_prepL (t : Fin h → Bool) :
    Circ.listOp (prepL Ro h j CW CD Sc nb wr n1 n2 n3 t) =
      liftOp (qC (CD := CD) (CW := CW) (nb := nb) (wr := wr) (Ro := Ro) (h := h) (j := j) (Sc := Sc) (n1 := n1)
        (n2 := n2) (n3 := n3)) (prepT t) := by
  rw [prepL, Circ.listOp_map qC_injective, Circ.listOp_append, listOp_cswapG]
  rfl

lemma gN_eq : gN Ro h j CW CD Sc nb wr n1 n2 n3 =
    (Sum.inl : PPg Ro h j CW CD → CWg Ro h j CW CD Sc nb wr n1 n2 n3) ∘
      ((Sum.inr : WN h j CW ⊕ DQ h j CD → PPg Ro h j CW CD) ∘
        ((eP : Fin 2 ⊕ (Unit ⊕ XQ h j CW CD) ≃ _) : _ → _)) := rfl

lemma qC_eq : (qC (CD := CD) (CW := CW) (nb := nb) (wr := wr) (Ro := Ro) (h := h) (j := j) (Sc := Sc) (n1 := n1)
    (n2 := n2) (n3 := n3)) = gN Ro h j CW CD Sc nb wr n1 n2 n3 ∘
      ((Sum.inr : Unit ⊕ XQ h j CW CD → _) ∘ Sum.inr) := rfl

/-- **One execution, logically**: the coin Hadamards, the preparation, the logical middle, the
preparation reversed and the coin Hadamards. -/
theorem exT_eq (Uf : Bits (Ro ⊕ Fin 2) → Bits (FW h j) → Bits (FW h j) → Op (CW ⊕ CD))
    (t : Fin h → Bool) (df : Bool) :
    exT Ro h j CW CD Sc nb wr n1 n2 n3 Uf t df =
      Circ.listOp (coinH Ro h j CW CD Sc nb wr n1 n2 n3) *
        (Circ.listOp (prepL Ro h j CW CD Sc nb wr n1 n2 n3 t))ᴴ *
          midT Ro h j CW CD Sc nb wr n1 n2 n3 Uf t df *
            Circ.listOp (prepL Ro h j CW CD Sc nb wr n1 n2 n3 t) *
              Circ.listOp (coinH Ro h j CW CD Sc nb wr n1 n2 n3) := by
  have hi2 : Function.Injective (Sum.inr ∘ Sum.inr :
      XQ h j CW CD → Fin 2 ⊕ (Unit ⊕ XQ h j CW CD)) :=
    Sum.inr_injective.comp Sum.inr_injective
  have hl : Function.Injective ((Sum.inl : PPg Ro h j CW CD → CWg Ro h j CW CD Sc nb wr n1 n2 n3) ∘
      ((Sum.inr : WN h j CW ⊕ DQ h j CD → PPg Ro h j CW CD) ∘
        ((eP : Fin 2 ⊕ (Unit ⊕ XQ h j CW CD) ≃ _) : _ → _))) := by
    rw [← gN_eq]; exact gN_injective
  unfold exT avgImpl midT
  simp only [brImpl_QT, selectOp_eq_selOpG, selOpG_conj]
  rw [listOp_coinH, listOp_prepL, qC_eq, liftOp_comp gN_injective hi2,
    liftOp_comp Sum.inr_injective Sum.inr_injective, gN_eq]
  simp only [liftOp_comp Sum.inl_injective (Sum.inr_injective.comp eP.injective),
    liftOp_comp Sum.inr_injective eP.injective, liftOp_mul eP.injective, ← selOpG_mul,
    selOpG_const, liftOp_mul Sum.inl_injective, ← liftOp_conjTranspose eP.injective,
    ← liftOp_conjTranspose Sum.inr_injective, ← liftOp_conjTranspose Sum.inl_injective,
    Matrix.mul_assoc]

lemma prep_isInvol (t : Fin h → Bool) :
    ∀ g ∈ (prepGatesQ t ++ cswapG : List (Gate (XQ h j CW CD))), g.isInvol = true := by
  intro g hg
  rcases List.mem_append.1 hg with hg | hg
  · simp only [prepGatesQ, List.mem_append] at hg
    rcases hg with (hg | hg) | hg
    · simp only [Circ.cxReg, List.map_map, List.mem_map, List.mem_finRange, true_and] at hg
      obtain ⟨i, rfl⟩ := hg; rfl
    · simp only [Circ.xReg, List.mem_map, List.mem_filter, List.mem_finRange, true_and] at hg
      obtain ⟨i, -, rfl⟩ := hg; rfl
    · simp only [Circ.hReg, Circ.hLayer, List.mem_map, List.mem_ofFn] at hg
      obtain ⟨w, ⟨i, rfl⟩, rfl⟩ := hg; rfl
  · exact Gate.isInvol_of_classical (classical_cswapL _ _ g hg)

lemma listOp_prepL_rev (t : Fin h → Bool) :
    Circ.listOp (prepL Ro h j CW CD Sc nb wr n1 n2 n3 t).reverse =
      (Circ.listOp (prepL Ro h j CW CD Sc nb wr n1 n2 n3 t))ᴴ := by
  refine Amp.listOp_reverse_eq fun g hg => Gate.op_mul_self_of_isInvol g ?_
  simp only [prepL, List.mem_map] at hg
  obtain ⟨g₀, hg₀, rfl⟩ := hg
  rw [Gate.isInvol_map]
  exact prep_isInvol t g₀ hg₀

section Defs2

variable (Ro h j CW CD Sc nb wr n3)

/-- **The gates of one execution before the call**: coin Hadamards, preparation, middle. -/
noncomputable def execPre (df : Bool) (t : Fin h → Bool) :
    List (Gate (CWg Ro h j CW CD Sc nb wr 23 (2 * h) n3)) :=
  coinH Ro h j CW CD Sc nb wr 23 (2 * h) n3 ++ prepL Ro h j CW CD Sc nb wr 23 (2 * h) n3 t ++
    preMid Ro h j CW CD Sc nb wr n3 df t

/-- **The gates of one execution after the call.** -/
noncomputable def execPost (df : Bool) (t : Fin h → Bool) :
    List (Gate (CWg Ro h j CW CD Sc nb wr 23 (2 * h) n3)) :=
  postMid Ro h j CW CD Sc nb wr n3 df t ++ (prepL Ro h j CW CD Sc nb wr 23 (2 * h) n3 t).reverse ++
    coinH Ro h j CW CD Sc nb wr 23 (2 * h) n3

end Defs2

/-- **One execution on the colour wires**: on inputs with clean computed registers and clean
mode wires, the gates before the call, the operator of the placed call and the gates after it act
as the implemented average `exT` of the family `famG ro ad U`. -/
theorem exec_eq (df : Bool) (t : Fin h → Bool)
    {Rc : Type} {Li : ℕ} (ro : Rc ↪ Ro ⊕ Fin 2) (ad : Fin Li ↪ LeafCall.AdG h j)
    (U : Bits (Rc ⊕ Fin Li) → Op (CW ⊕ CD)) {Kc : Type*}
    (X : Matrix (Bits (CWg Ro h j CW CD Sc nb wr 23 (2 * h) n3)) Kc ℂ)
    (hX : ∀ z k, X z k ≠ 0 → (∀ v, z (l1C Ro h j CW CD Sc nb wr 23 (2 * h) n3 v) = false) ∧
      (∀ v, z (l2C Ro h j CW CD Sc nb wr 23 (2 * h) n3 v) = false) ∧
      ∀ i, z (muC Ro h j CW CD Sc nb wr 23 (2 * h) n3 i) = false) :
    Circ.listOp (execPost Ro h j CW CD Sc nb wr n3 df t) *
        (blk (qL Ro h j CW CD Sc nb wr 23 (2 * h) n3) (callA Ro h j CW CD Sc nb wr 23 n3 ro ad U) *
          (Circ.listOp (execPre Ro h j CW CD Sc nb wr n3 df t) * X)) =
      exT Ro h j CW CD Sc nb wr 23 (2 * h) n3 (famG ro ad U) t df * X := by
  have hY : ∀ z k, (Circ.listOp (prepL Ro h j CW CD Sc nb wr 23 (2 * h) n3 t) *
      (Circ.listOp (coinH Ro h j CW CD Sc nb wr 23 (2 * h) n3) * X)) z k ≠ 0 →
      (∀ v, z (l1C Ro h j CW CD Sc nb wr 23 (2 * h) n3 v) = false) ∧
      (∀ v, z (l2C Ro h j CW CD Sc nb wr 23 (2 * h) n3 v) = false) ∧
      ∀ i, z (muC Ro h j CW CD Sc nb wr 23 (2 * h) n3 i) = false := by
    intro z k hz
    rw [listOp_prepL] at hz
    obtain ⟨y, hzy, hy⟩ := support_liftOp_mul qC_injective _ hz
    rw [listOp_coinH] at hy
    obtain ⟨x, hyx, hx⟩ := support_liftOp_mul gN_injective _ hy
    obtain ⟨h1, h2, h3⟩ := hX x k hx
    have hoff : ∀ w, (∀ a, qC (CD := CD) (CW := CW) (nb := nb) (wr := wr) (Ro := Ro) (h := h) (j := j) (Sc := Sc)
        (n1 := 23) (n2 := 2 * h) (n3 := n3) a ≠ w) →
        (∀ a, gN Ro h j CW CD Sc nb wr 23 (2 * h) n3 a ≠ w) → z w = x w :=
      fun w h1' h2' => (hzy w (fun ⟨a, ha⟩ => h1' a ha)).trans (hyx w (fun ⟨a, ha⟩ => h2' a ha))
    refine ⟨fun v => ?_, fun v => ?_, fun i => ?_⟩
    · rw [hoff _ (fun a => by simp [qC, nodC, l1C]) (fun a => by simp [gN, nodC, l1C]), h1]
    · rw [hoff _ (fun a => by simp [qC, nodC, l2C]) (fun a => by simp [gN, nodC, l2C]), h2]
    · rw [hoff _ (fun a => by simp [qC, nodC, muC]) (fun a => by simp [gN, nodC, muC]), h3]
  rw [execPost, execPre, Circ.listOp_append, Circ.listOp_append, Circ.listOp_append,
    Circ.listOp_append]
  simp only [Matrix.mul_assoc]
  rw [mid_eq df t ro ad U _ hY, exT_eq, listOp_prepL_rev]
  simp only [Matrix.mul_assoc]

end Exec

end CWg

end Level

end Graded
