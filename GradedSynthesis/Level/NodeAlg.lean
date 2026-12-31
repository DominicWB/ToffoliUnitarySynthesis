import GradedSynthesis.GNode.Node4
import GradedSynthesis.Colour.NF

/-!
# The four-scale node in mode `(a, e)` as register-local operators

The node program `Prog.nodeG4` (Section 4.4, Eq. (68)) in mode `(a, e)` (direction `a`, enable
`e`) is, for **arbitrary** basis words `Vb`, `Wb`:

* `execOp_nodeOpG4_eq`: the scale-`σ` node operator in mode `(a, e)` is the step after the
  timestamped product (`V_bᴴ · PhG` forward, `W_bᴴ · X_G` in the adjoint), the timestamped product
  in mode `(a, e)` and the step before it (`X_G · W_b` forward, `PhGᴴ · V_b` in the adjoint);
  the disabled mode is the identity;
* `execOp_nodeG4_eq`: the four-scale node in mode `(a, e)` is the selector Hadamards around the
  selection of the branches, each the enabled sign and flag flip of its selector value and the
  scale-`σ` node in mode `(a, e)`.
-/

open Matrix

set_option linter.unusedSectionVars false
set_option synthInstance.maxSize 4096

namespace Graded

namespace Level

open Prog Node Logical

variable {h j : ℕ} {CW CD : Type} [Fintype CW] [DecidableEq CW] [Fintype CD] [DecidableEq CD]

/-- The step before the timestamped product in mode `(a, e)`. -/
noncomputable def preN (Vb Wb : Op (FW h j ⊕ CD)) (a e : Bool) : Op (NW h j CW CD) :=
  if e then (if a then PhGᴴ * liftOp dN Vb else XG * liftOp dN Wb) else 1

/-- The step after the timestamped product in mode `(a, e)`. -/
noncomputable def postN (Vb Wb : Op (FW h j ⊕ CD)) (a e : Bool) : Op (NW h j CW CD) :=
  if e then (if a then liftOp dN Wbᴴ * XG else liftOp dN Vbᴴ * PhG) else 1

/-- **The scale-`σ` node operator in mode `(a, e)`**, for arbitrary basis words. -/
theorem execOp_nodeOpG4_eq (cs : List (Fin h → Bool))
    (U : Bits (FW h j) → Bits (FW h j) → Op (CW ⊕ CD)) (σ : Fin 4) (Vb Wb : Op (FW h j ⊕ CD))
    (a e : Bool) :
    execOp (nodeOpG4 cs U σ Vb Wb) a e =
      postN Vb Wb a e * execOp (tsProd (tsListG4 cs U σ)) a e * preN Vb Wb a e := by
  unfold postN preN
  cases e
  · simp [execOp]
  · cases a
    · simp only [execOp_fwd, if_true, Bool.false_eq_true, if_false]
      unfold nodeOpG4
      simp only [Matrix.mul_assoc]
    · simp only [execOp_adj, if_true]
      unfold nodeOpG4
      simp only [conjTranspose_mul, XG_conjTranspose, ← liftOp_conjTranspose dN_injective,
        conjTranspose_conjTranspose, Matrix.mul_assoc]

/-- **The four-scale node in mode `(a, e)`.** -/
theorem execOp_nodeG4_eq (U : Bits (FW h j) → Bits (FW h j) → Op (CW ⊕ CD))
    (Vb Wb : Op (FW h j ⊕ CD)) (a e : Bool) :
    execOp (nodeG4 U Vb Wb) a e =
      HcG 4 (Unit ⊕ NW h j CW CD) *
        selOpG (fun b : Bits (Fin 4) => (if e && negB b then -1 else 1 : ℂ) •
          ((if e && flagB b then flagFlip else 1) *
            liftOp Sum.inr (execOp (nodeOpG4 (Sec2.colList h).reverse U (σOf b) Vb Wb) a e))) *
        HcG 4 (Unit ⊕ NW h j CW CD) := by
  unfold nodeG4
  rw [execOp_sandwich, selectOp_eq_selOpG]
  refine congrArg (fun X => _ * X * _) (congrArg selOpG (funext fun b => ?_))
  rw [execOp_selBr]
  rfl

/-! ### Register-local operators on a layout -/

section Local

open Colour

variable {ι : Type} [Fintype ι] [DecidableEq ι]

lemma readsOff_comp {R Q : Type*} [Fintype R] [DecidableEq R] [Fintype Q] [DecidableEq Q]
    {r : R → ι} {s : Q → R} (hr : Function.Injective r) (hs : Function.Injective s) {β : Type*}
    {f : Bits ι → β} (h : ReadsOff r f) : ReadsOff (r ∘ s) f := by
  intro z v
  rw [extend_comp_eq hr hs]
  exact h z _

lemma readsOff_wire {R : Type*} [Fintype R] [DecidableEq R] {r : R → ι} {w : ι}
    (hw : ∀ x, r x ≠ w) : ReadsOff r (fun z : Bits ι => z w) := by
  intro z v
  exact Function.extend_apply' _ _ _ (fun ⟨x, hx⟩ => hw x hx)

/-- **A register-local selection over part of the register**: the selected wires become
controls. -/
lemma blk_selOpG {α β : Type*} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
    {q : α ⊕ β → ι} (hq : Function.Injective q) (M : Bits ι → Bits α → Op β) :
    blk q (fun z => selOpG (M z)) = blk (q ∘ Sum.inr) (fun z => M z (z ∘ q ∘ Sum.inl)) := by
  ext z' z
  rw [blk_apply, blk_apply]
  have e := agreeOff_comp_iff (g := (Sum.inr : β → α ⊕ β)) hq z' z
  simp only [selOpG, Matrix.of_apply]
  by_cases h1 : AgreeOff q z' z
  · by_cases h2 : (z' ∘ q) ∘ Sum.inl = (z ∘ q) ∘ Sum.inl
    · have h3 : AgreeOff (q ∘ Sum.inr) z' z := e.2 ⟨h1, (agreeOff_inr_iff _ _).2 h2⟩
      rw [if_pos h1, if_pos h2, if_pos h3, h2]
      rfl
    · rw [if_pos h1, if_neg h2, if_neg (fun h3 => h2 ((agreeOff_inr_iff _ _).1 (e.1 h3).2))]
  · rw [if_neg h1, if_neg (fun h3 => h1 (e.1 h3).1)]

/-- **A product of register-local operators** with controls off the register. -/
lemma blk_mul3 {Q : Type*} [Fintype Q] [DecidableEq Q] {q : Q → ι} (hq : Function.Injective q)
    {A B C : Bits ι → Op Q} (hA : ReadsOff q A) (hB : ReadsOff q B) :
    blk q (fun z => A z * B z * C z) = blk q A * (blk q B * blk q C) := by
  rw [blk_mul_blk hq hB, blk_mul_blk hq (B := fun z => B z * C z) hA]
  simp only [Matrix.mul_assoc]

/-- The flip of one wire, if `f`. -/
def flipIf (w : ι) (f : Bits ι → Bool) (z : Bits ι) : Bits ι :=
  if f z then Function.update z w (!z w) else z

/-- **A scaled branch with an optional flag flip on the first wire of a register.** -/
lemma blk_flag {δ : Type*} [Fintype δ] [DecidableEq δ] {r : Unit ⊕ δ → ι}
    (hr : Function.Injective r) (c : Bits ι → ℂ) (f : Bits ι → Bool) (N : Bits ι → Op δ)
    (hc : ReadsOff r c) (hf : ReadsOff r f) :
    blk r (fun z => c z • ((if f z then flagFlip else 1) * liftOp Sum.inr (N z))) =
      mono (flipIf (r (Sum.inl ())) f) c * blk (r ∘ Sum.inr) N := by
  set π : Bits ι → Bits (Unit ⊕ δ) → Bits (Unit ⊕ δ) :=
    fun z => if f z then xFun (Sum.inl ()) else id with hπdef
  have hF : ∀ z, (if f z then (flagFlip : Op (Unit ⊕ δ)) else 1) = mono (π z) (fun _ => 1) := by
    intro z
    rw [hπdef]
    by_cases hz : f z
    · simp only [hz, if_true]; rfl
    · simp only [hz, Bool.false_eq_true, if_false, mono_id_one]
  have hbr : ∀ z, c z • ((if f z then (flagFlip : Op (Unit ⊕ δ)) else 1) *
      liftOp Sum.inr (N z)) =
      mono (π z) (fun _ => c z * 1) * blk Sum.inr (fun _ => N z) := by
    intro z
    rw [hF, liftOp_eq_blk Sum.inr_injective, smul_nf]
  simp_rw [hbr]
  have hπ : ∀ z, OffQ (Sum.inr : δ → Unit ⊕ δ) (π z) := by
    intro z y v
    rw [hπdef]
    by_cases hz : f z
    · simp only [hz, if_true]
      funext x
      rcases x with u | d
      · simp only [xFun, Function.update_self]
        rw [Function.extend_apply' _ _ _ (by rintro ⟨d, hd⟩; cases hd),
          Function.extend_apply' _ _ _ (by rintro ⟨d, hd⟩; cases hd)]
        cases u; simp
      · simp only [xFun]
        rw [Function.update_of_ne (by simp), Sum.inr_injective.extend_apply,
          Sum.inr_injective.extend_apply]
    · simp only [hz, Bool.false_eq_true, if_false, id]
  have hθ : ∀ z, ReadsOff (Sum.inr : δ → Unit ⊕ δ) (fun _ : Bits (Unit ⊕ δ) => c z * 1) :=
    fun z => readsOff_const _
  have hπr : ReadsOff r π := by
    intro z v
    rw [hπdef]
    simp only [hf z v]
  have hθr : ReadsOff r (fun z (_ : Bits (Unit ⊕ δ)) => c z * 1) := by
    intro z v
    simp only [hc z v]
  rw [blk_nf (A := fun z _ => N z) hr Sum.inr_injective hπ hθ hπr hθr]
  congr 1
  refine mono_congr (fun z => mul_one _) fun z _ => ?_
  unfold nestP flipIf
  rw [hπdef]
  by_cases hz : f z
  · simp only [hz, if_true]
    funext x
    by_cases hx : ∃ a, r a = x
    · obtain ⟨a, rfl⟩ := hx
      rw [hr.extend_apply]
      rcases a with u | d
      · cases u; simp [xFun]
      · simp only [xFun, Function.update_apply, Function.comp_apply]
        rw [if_neg (by simp), if_neg (fun h => by cases hr h)]
    · rw [Function.extend_apply' _ _ _ hx, Function.update_of_ne (fun h => hx ⟨_, h.symm⟩)]
  · simp only [hz, Bool.false_eq_true, if_false, id]
    exact extend_comp_self hr z

end Local

/-! ### The node on a layout -/

section Node

open Colour

variable {ι : Type} [Fintype ι] [DecidableEq ι] (q4 : NW4 h j CW CD → ι)

/-- The selector wires of the node on the layout. -/
def selW (i : Fin 4) : ι := q4 (Sum.inl i)
/-- The flag of the zero branch. -/
def flW : ι := q4 (Sum.inr (Sum.inl ()))
/-- The node's wires (timestamp, signal, graded data). -/
def qN (v : NW h j CW CD) : ι := q4 (Sum.inr (Sum.inr v))

/-- The basis map of the sign and flag step: the flag flipped iff enabled with selector `1111`. -/
def sfF (we : ι) : Bits ι → Bits ι :=
  flipIf (flW q4) (fun z => z we && flagB (z ∘ selW q4))

/-- The phase of the sign and flag step: `-1` iff enabled with a negative selector value. -/
noncomputable def sfP (we : ι) (z : Bits ι) : ℂ := if z we && negB (z ∘ selW q4) then -1 else 1

variable {q4}

lemma readsOff_sel_inr (hq : Function.Injective q4) :
    ReadsOff (q4 ∘ Sum.inr) (fun z : Bits ι => z ∘ selW q4) := by
  intro z v
  funext i
  exact Function.extend_apply' _ _ _ (fun ⟨x, hx⟩ => by cases hq hx)

/-- **The four-scale node on a layout, in the mode of its mode wires**: the selector Hadamards,
the sign and flag step, the step after the product, the timestamped product, the step before it
and the selector Hadamards, as register-local operators. -/
theorem blk_nodeG4 (hq : Function.Injective q4) {wa we : ι} (hwa : ∀ x, q4 x ≠ wa)
    (hwe : ∀ x, q4 x ≠ we) (U : Bits ι → Bits (FW h j) → Bits (FW h j) → Op (CW ⊕ CD))
    (Vb Wb : Bits ι → Op (FW h j ⊕ CD)) (hU : ReadsOff q4 U) (hV : ReadsOff q4 Vb)
    (hW : ReadsOff q4 Wb) :
    blk q4 (fun z => execOp (nodeG4 (U z) (Vb z) (Wb z)) (z wa) (z we)) =
      liftOp q4 (HcG 4 (Unit ⊕ NW h j CW CD)) * (mono (sfF q4 we) (sfP q4 we) *
        (blk (qN q4) (fun z => postN (Vb z) (Wb z) (z wa) (z we)) *
          (blk (qN q4) (fun z => execOp (tsProd (tsListG4 (Sec2.colList h).reverse (U z)
              (σOf (z ∘ selW q4)))) (z wa) (z we)) *
            (blk (qN q4) (fun z => preN (Vb z) (Wb z) (z wa) (z we)) *
              liftOp q4 (HcG 4 (Unit ⊕ NW h j CW CD)))))) := by
  have hi : Function.Injective (q4 ∘ (Sum.inr : Unit ⊕ NW h j CW CD → NW4 h j CW CD)) :=
    hq.comp Sum.inr_injective
  have hii : Function.Injective (q4 ∘ (Sum.inr : Unit ⊕ NW h j CW CD → NW4 h j CW CD) ∘
      (Sum.inr : NW h j CW CD → Unit ⊕ NW h j CW CD)) := hi.comp Sum.inr_injective
  have hwa1 := readsOff_wire (r := q4) hwa
  have hwe1 := readsOff_wire (r := q4) hwe
  simp_rw [execOp_nodeG4_eq]
  rw [blk_mul3 hq (readsOff_const _) ?hS, ← liftOp_eq_blk hq]
  case hS =>
    intro z v
    simp only [hU z v, hV z v, hW z v, hwa1 z v, hwe1 z v]
  rw [blk_selOpG hq]
  have hsel := readsOff_sel_inr (q4 := q4) hq
  have hwa2 := readsOff_comp hq Sum.inr_injective hwa1
  have hwe2 := readsOff_comp hq Sum.inr_injective hwe1
  have hU2 := readsOff_comp hq Sum.inr_injective hU
  have hV2 := readsOff_comp hq Sum.inr_injective hV
  have hW2 := readsOff_comp hq Sum.inr_injective hW
  rw [blk_flag hi (fun z => if (z we && negB (z ∘ q4 ∘ Sum.inl)) = true then -1 else 1)
    (fun z => z we && flagB (z ∘ q4 ∘ Sum.inl))
    (fun z => execOp (nodeOpG4 (Sec2.colList h).reverse (U z) (σOf (z ∘ q4 ∘ Sum.inl)) (Vb z)
      (Wb z)) (z wa) (z we)) ?hc ?hf]
  case hc =>
    intro z v
    simp only [hwe2 z v]
    rw [show (Function.extend (q4 ∘ Sum.inr) v z) ∘ q4 ∘ Sum.inl = z ∘ q4 ∘ Sum.inl from hsel z v]
  case hf =>
    intro z v
    simp only [hwe2 z v]
    rw [show (Function.extend (q4 ∘ Sum.inr) v z) ∘ q4 ∘ Sum.inl = z ∘ q4 ∘ Sum.inl from hsel z v]
  have hsel3 : ReadsOff (qN q4) (fun z : Bits ι => z ∘ selW q4) :=
    readsOff_comp hi Sum.inr_injective hsel
  have hwa3 : ReadsOff (qN q4) (fun z : Bits ι => z wa) := readsOff_comp hi Sum.inr_injective hwa2
  have hwe3 : ReadsOff (qN q4) (fun z : Bits ι => z we) := readsOff_comp hi Sum.inr_injective hwe2
  have hU3 : ReadsOff (qN q4) U := readsOff_comp hi Sum.inr_injective hU2
  have hV3 : ReadsOff (qN q4) Vb := readsOff_comp hi Sum.inr_injective hV2
  have hW3 : ReadsOff (qN q4) Wb := readsOff_comp hi Sum.inr_injective hW2
  have hN : (blk ((q4 ∘ Sum.inr) ∘ Sum.inr) fun z => execOp (nodeOpG4 (Sec2.colList h).reverse
      (U z) (σOf (z ∘ q4 ∘ Sum.inl)) (Vb z) (Wb z)) (z wa) (z we)) =
      blk (qN q4) (fun z => postN (Vb z) (Wb z) (z wa) (z we)) *
        (blk (qN q4) (fun z => execOp (tsProd (tsListG4 (Sec2.colList h).reverse (U z)
            (σOf (z ∘ selW q4)))) (z wa) (z we)) *
          blk (qN q4) (fun z => preN (Vb z) (Wb z) (z wa) (z we))) := by
    simp_rw [execOp_nodeOpG4_eq]
    refine blk_mul3 (q := qN q4) hii ?_ ?_
    · intro z v
      have e1 := hwa3 z v
      have e2 := hwe3 z v
      simp only at e1 e2
      simp only [hV3 z v, hW3 z v, e1, e2]
    · intro z v
      have e0 : (Function.extend (qN q4) v z) ∘ q4 ∘ Sum.inl = z ∘ q4 ∘ Sum.inl := hsel3 z v
      have e1 := hwa3 z v
      have e2 := hwe3 z v
      simp only at e1 e2
      show execOp (tsProd (tsListG4 _ (U _) (σOf ((Function.extend (qN q4) v z) ∘ q4 ∘ Sum.inl))))
        _ _ = _
      rw [e0, hU3 z v, e1, e2]
  rw [hN]
  simp only [Matrix.mul_assoc]
  rfl

end Node

end Level

end Graded
