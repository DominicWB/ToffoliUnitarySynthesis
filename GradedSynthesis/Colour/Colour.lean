import GradedSynthesis.Colour.Refl

/-!
# One complete colour operation of the last internal level

`colT Uf t`: the four-scale colour operation `execOp (pieceW4 U t σ) a k` of Section 4.3,
Eq. (65), selected over the label (the child family `Uf λ`), the four selector wires (the scale
`σOf s`) and the two mode wires (direction `a`, enable `k`), on the colour wires.

* `colT_eq`: for unitary children it is the enabled sign, three executions of the average in the
  directions `(a, ¬a, a)` and the controlled clean reflections before the second and third
  (`Node.execOp_pieceW4_impl`), each lifted to the colour wires.
* `colour_eq`: **the three circuits of the colour**, each with its selected leaf call, applied in
  turn, act as `colT` on inputs with clean computed registers and clean mode wires.
-/

open Matrix

set_option linter.unusedSectionVars false
set_option synthInstance.maxSize 16384

namespace Graded

namespace Colour

open Prog Node Logical SelLeaf

variable {bexp m K L h j : ℕ} {C : Type} [Fintype C] [DecidableEq C]

section Defs

variable (bexp m K L h j C)

/-- **One colour operation, logically, on the colour wires.** -/
noncomputable def colT (Uf : Bits (Fin L) → Bits (FW h j) → Bits (FW h j) → Op (LW m ⊕ Fin bexp))
    (t : Fin h → Bool) : Op (CWr bexp m K L h j C 23 (2 * h) (nW h j m)) :=
  liftOp Sum.inl (selOpG fun c : Bits (Fin L ⊕ (Fin 4 ⊕ Fin 2)) =>
    execOp (pieceW4 (Uf (c ∘ Sum.inl)) t (σOf (c ∘ Sum.inr ∘ Sum.inl))) (c (.inr (.inr 0)))
      (c (.inr (.inr 1))))

end Defs

/-- **The colour operation as executions, reflections and the sign.** -/
theorem colT_eq (Uf : Bits (Fin L) → Bits (FW h j) → Bits (FW h j) → Op (LW m ⊕ Fin bexp))
    (hU : ∀ lb p r, Uf lb p r ∈ Matrix.unitaryGroup (Bits (LW m ⊕ Fin bexp)) ℂ)
    (t : Fin h → Bool) :
    colT bexp m K L h j C Uf t =
      signT bexp m K L h j C * (exT bexp m K L h j C 23 (2 * h) (nW h j m) Uf t false *
        (reflT bexp m K L h j C * (exT bexp m K L h j C 23 (2 * h) (nW h j m) Uf t true *
          (reflT bexp m K L h j C * exT bexp m K L h j C 23 (2 * h) (nW h j m) Uf t false)))) := by
  have hc : ∀ c : Bits (Fin L ⊕ (Fin 4 ⊕ Fin 2)),
      execOp (pieceW4 (Uf (c ∘ Sum.inl)) t (σOf (c ∘ Sum.inr ∘ Sum.inl))) (c (.inr (.inr 0)))
        (c (.inr (.inr 1))) = _ :=
    fun c => execOp_pieceW4_impl (hU (c ∘ Sum.inl)) t _ _ _
  unfold colT signT reflT exT
  simp only [hc, Matrix.one_mul, Matrix.mul_one, mjG, ← selOpG_mul, liftOp_mul Sum.inl_injective]
  simp only [show (2 : Fin 3) = 1 ↔ False by decide, show (0 : Fin 3) = 1 ↔ False by decide,
    if_false, if_true, Bool.xor_false, Bool.xor_true, Matrix.mul_assoc]

/-! ### The three circuits of a colour -/

section Calls

variable (bexp m K L h j C)

/-- **The gates of call `d` before its selected leaf call**: the execution `d` (the middle one in
the opposite direction), preceded by the controlled clean reflection for `d = 1, 2`. -/
noncomputable def preC (t : Fin h → Bool) : Fin 3 → List (Gate (CWr bexp m K L h j C 23 (2 * h) (nW h j m)))
  | 0 => execPre bexp m K L h j C (nW h j m) false t
  | 1 => reflL bexp m K L h j C ++ execPre bexp m K L h j C (nW h j m) true t
  | 2 => reflL bexp m K L h j C ++ execPre bexp m K L h j C (nW h j m) false t

/-- **The gates of call `d` after its selected leaf call**; the last call ends with the sign. -/
noncomputable def postC (t : Fin h → Bool) : Fin 3 → List (Gate (CWr bexp m K L h j C 23 (2 * h) (nW h j m)))
  | 0 => execPost bexp m K L h j C (nW h j m) false t
  | 1 => execPost bexp m K L h j C (nW h j m) true t
  | 2 => execPost bexp m K L h j C (nW h j m) false t ++ signL bexp m K L h j C

/-- The operator of call `d` with the selected leaf operator. -/
noncomputable def sOp (t : Fin h → Bool)
    (f : Bits (Fin L) → Bits (Fin (hiA h j bexp)) → Bits (Fin (loA h j bexp)) → Bits (Fin K))
    (V : Bits (Fin K) → Op (Micro.QL bexp m)) (d : Fin 3) :
    Op (CWr bexp m K L h j C 23 (2 * h) (nW h j m)) :=
  Circ.listOp (postC bexp m K L h j C t d) *
    blk (qL bexp m K L h j C 23 (2 * h) (nW h j m)) (leafA bexp m K L h j C 23 (nW h j m) f V) *
      Circ.listOp (preC bexp m K L h j C t d)

end Calls

/-- The clean computed registers and mode wires. -/
def CleanA (z : Bits (CWr bexp m K L h j C 23 (2 * h) (nW h j m))) : Prop :=
  (∀ v, z (l1C bexp m K L h j C 23 (2 * h) (nW h j m) v) = false) ∧
  (∀ v, z (l2C bexp m K L h j C 23 (2 * h) (nW h j m) v) = false) ∧
  (∀ v, z (l3C bexp m K L h j C 23 (2 * h) (nW h j m) v) = false) ∧
  ∀ i, z (muC bexp m K L h j C 23 (2 * h) (nW h j m) i) = false

lemma cleanA_liftOp_inl {Kc : Type*} (M : Op (PP bexp m L h j))
    {Y : Matrix (Bits (CWr bexp m K L h j C 23 (2 * h) (nW h j m))) Kc ℂ}
    (hY : ∀ z k, Y z k ≠ 0 → CleanA z) :
    ∀ z k, (liftOp (Sum.inl : PP bexp m L h j → CWr bexp m K L h j C 23 (2 * h) (nW h j m)) M * Y)
      z k ≠ 0 → CleanA z := by
  intro z k hz
  obtain ⟨y, hzy, hy⟩ := support_liftOp_mul Sum.inl_injective M hz
  have e : ∀ a, z (Sum.inr a) = y (Sum.inr a) := fun a => hzy _ (by rintro ⟨b, hb⟩; cases hb)
  obtain ⟨h1, h2, h3, h4⟩ := hY y k hy
  exact ⟨fun v => (e _).trans (h1 v), fun v => (e _).trans (h2 v), fun v => (e _).trans (h3 v),
    fun i => (e _).trans (h4 i)⟩

lemma cleanA_mono_id {Kc : Type*} (θ : Bits (CWr bexp m K L h j C 23 (2 * h) (nW h j m)) → ℂ)
    {Y : Matrix (Bits (CWr bexp m K L h j C 23 (2 * h) (nW h j m))) Kc ℂ}
    (hY : ∀ z k, Y z k ≠ 0 → CleanA z) :
    ∀ z k, (mono id θ * Y) z k ≠ 0 → CleanA z := by
  intro z k hz
  obtain ⟨y, hzy, hy⟩ := support_mono_mul hz
  rw [hzy]
  exact hY y k hy

lemma reflT_eq_mono : ∃ θ, reflT bexp m K L h j C = mono id θ := ⟨_, reflT_mono⟩

/-- **The three circuits of a colour act as the colour operation**: on inputs with clean
computed registers and clean mode wires, the circuits of calls `0, 1, 2`, each with its selected
leaf operator, applied in turn, are `colT` of the leaf family. -/
theorem colour_eq (t : Fin h → Bool)
    (f : Bits (Fin L) → Bits (Fin (hiA h j bexp)) → Bits (Fin (loA h j bexp)) → Bits (Fin K))
    (V : Bits (Fin K) → Op (Micro.QL bexp m))
    (hV : ∀ w, V w ∈ Matrix.unitaryGroup (Bits (Micro.QL bexp m)) ℂ) {Kc : Type*}
    (X : Matrix (Bits (CWr bexp m K L h j C 23 (2 * h) (nW h j m))) Kc ℂ)
    (hX : ∀ z k, X z k ≠ 0 → CleanA z) :
    sOp bexp m K L h j C t f V 2 * (sOp bexp m K L h j C t f V 1 * (sOp bexp m K L h j C t f V 0 * X)) =
      colT bexp m K L h j C (famU bexp m K L h j f V) t * X := by
  have hU : ∀ lb p r, famU bexp m K L h j f V lb p r ∈
      Matrix.unitaryGroup (Bits (LW m ⊕ Fin bexp)) ℂ := fun lb p r => hV _
  have hmid : ∀ (df : Bool) (Y : Matrix (Bits (CWr bexp m K L h j C 23 (2 * h) (nW h j m))) Kc ℂ),
      (∀ z k, Y z k ≠ 0 → CleanA z) →
      Circ.listOp (execPost bexp m K L h j C (nW h j m) df t) *
          (blk (qL bexp m K L h j C 23 (2 * h) (nW h j m))
            (leafA bexp m K L h j C 23 (nW h j m) f V) *
            (Circ.listOp (execPre bexp m K L h j C (nW h j m) df t) * Y)) =
        exT bexp m K L h j C 23 (2 * h) (nW h j m) (famU bexp m K L h j f V) t df * Y := by
    intro df Y hY
    exact exec_eq df t f V Y fun z k hz => ⟨(hY z k hz).1, (hY z k hz).2.1, (hY z k hz).2.2.2⟩
  have hrefl : ∀ (Y : Matrix (Bits (CWr bexp m K L h j C 23 (2 * h) (nW h j m))) Kc ℂ),
      (∀ z k, Y z k ≠ 0 → CleanA z) →
      Circ.listOp (reflL bexp m K L h j C) * Y = reflT bexp m K L h j C * Y :=
    fun Y hY => refl_eq Y fun z k hz => (hY z k hz).2.2.1
  obtain ⟨θR, hθR⟩ := reflT_eq_mono (bexp := bexp) (m := m) (K := K) (L := L) (h := h) (j := j)
    (C := C)
  have hcE : ∀ (df : Bool) (Y : Matrix (Bits (CWr bexp m K L h j C 23 (2 * h) (nW h j m))) Kc ℂ),
      (∀ z k, Y z k ≠ 0 → CleanA z) → ∀ z k,
      (exT bexp m K L h j C 23 (2 * h) (nW h j m) (famU bexp m K L h j f V) t df * Y) z k ≠ 0 →
        CleanA z := fun df Y hY => cleanA_liftOp_inl _ hY
  have hcR : ∀ (Y : Matrix (Bits (CWr bexp m K L h j C 23 (2 * h) (nW h j m))) Kc ℂ),
      (∀ z k, Y z k ≠ 0 → CleanA z) → ∀ z k, (reflT bexp m K L h j C * Y) z k ≠ 0 → CleanA z := by
    intro Y hY
    rw [hθR]
    exact cleanA_mono_id θR hY
  rw [colT_eq _ hU]
  unfold sOp preC postC
  simp only [Circ.listOp_append, Matrix.mul_assoc]
  rw [hmid false X hX, hrefl _ (hcE false X hX), hmid true _ (hcR _ (hcE false X hX)),
    hrefl _ (hcE true _ (hcR _ (hcE false X hX))),
    hmid false _ (hcR _ (hcE true _ (hcR _ (hcE false X hX)))), sign_eq]

end Colour

end Graded
