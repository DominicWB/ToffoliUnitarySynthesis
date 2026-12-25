import GradedSynthesis.Prog.Piece
import GradedSynthesis.Semantics.RegGates

/-!
# The direction-selected child `Q_t` (Section 2, "One direction-selected child per cell")

Wires of the selected-child space `XQ = (FW ⊕ CW) ⊕ (Unit ⊕ (FW ⊕ CD))`:
* signal: the second address register `r` (`FW = Fin h ⊕ Fin j`: `h` group bits and `j`
  intra-group bits, so `D = 2^{h+j}` block indices, `s = 2^h` colours and `k = 2^j` neighbours)
  and the child work `CW`;
* graded data: the grade, the first address register `p` (the block index of the data) and the
  child data `CD`.

The group of a block index is its group bits (`grpB`), and the colour of the ordered cell `(p, r)`
is `grpB p ⊕ grpB r` (`colOf`). For a colour `t`:

* `prepT t`, the public neighbour preparation: CNOTs copy the group bits of `p` into those of
  `r`, `X^t` on the group bits of `r`, Hadamards on the intra-group bits of `r`, and then, on grade
  one, the swap of the two address registers. On a clean `r` it maps `|0, i, ψ⟩` to
  `2^{-j/2} ∑_{j' : colour(i,j') = t} |0; i, j'; ψ⟩` and `|1, j', ψ⟩` to
  `2^{-j/2} ∑_{i : colour(i,j') = t} |1; i, j'; ψ⟩` (`prep_Jw`).
* `selT t U`: at an address `(i, j')` of colour `t`, select the direction indicated by the grade
  (`U_{ij'}` on grade one, `U_{ij'}ᴴ` on grade zero) and then flip the grade; this is
  `|0⟩⟨1| ⊗ U_{ij'} + |1⟩⟨0| ⊗ U_{ij'}ᴴ`. At the other addresses it is the identity.
* `QT t U = prepTᴴ · selT t U · prepT`.

Proved: `selT` and `QT` are unitary and self-inverse when every `U_{ij'}` is unitary
(`selT_mul_self`, `QT_mem_unitaryGroup`, `QT_mul_self`), and the clean block of `QT` is
`2 · Ygr t U`, the colour-`t` part of the graded array `[[0, B̂], [B̂ᴴ, 0]]` with
`B̂ = 2^{-(j+1)} [C_{ij'}]` and `C_{ij'}` the clean child blocks (`QT_block`). No unitarity is
needed for the block identity.
-/

open Matrix

namespace Graded

namespace Prog

open Logical

variable {h j : ℕ} {CW CD : Type*} [Fintype CW] [DecidableEq CW] [Fintype CD] [DecidableEq CD]

/-- Block-index wires: group bits, then intra-group bits. -/
abbrev FW (h j : ℕ) := Fin h ⊕ Fin j

/-- Graded data wires: grade, block index, child data. -/
abbrev DQ (h j : ℕ) (CD : Type*) := Unit ⊕ (FW h j ⊕ CD)

/-- Signal wires of the selected-child space: second address register, child work. -/
abbrev WQ (h j : ℕ) (CW : Type*) := FW h j ⊕ CW

/-- Wires of the selected-child space. -/
abbrev XQ (h j : ℕ) (CW CD : Type*) := WQ h j CW ⊕ DQ h j CD

/-- The grade wire. -/
def gW : XQ h j CW CD := .inr (.inl ())
/-- The first address register (the data's block index). -/
def pW (i : FW h j) : XQ h j CW CD := .inr (.inr (.inl i))
/-- The second address register. -/
def rW (i : FW h j) : XQ h j CW CD := .inl (.inl i)
/-- The child work wires. -/
def cwW (w : CW) : XQ h j CW CD := .inl (.inr w)
/-- The child data wires. -/
def cdW (d : CD) : XQ h j CW CD := .inr (.inr (.inr d))

/-- The basis state with grade `g`, first register `a`, second register `b`, child work `w` and
child data `d`. -/
def mkQ (g : Bool) (a b : Bits (FW h j)) (w : Bits CW) (d : Bits CD) : Bits (XQ h j CW CD) :=
  Sum.elim (Sum.elim b w) (Sum.elim (fun _ => g) (Sum.elim a d))

lemma mkQ_eta (z : Bits (XQ h j CW CD)) :
    mkQ (z gW) (z ∘ pW) (z ∘ rW) (z ∘ cwW) (z ∘ cdW) = z := by
  funext v
  rcases v with (i | w) | (u | (i | d)) <;> rfl

@[simp] lemma mkQ_gW (g : Bool) (a b : Bits (FW h j)) (w : Bits CW) (d : Bits CD) :
    mkQ g a b w d gW = g := rfl
@[simp] lemma mkQ_pW (g : Bool) (a b : Bits (FW h j)) (w : Bits CW) (d : Bits CD) :
    mkQ g a b w d ∘ pW = a := rfl
@[simp] lemma mkQ_rW (g : Bool) (a b : Bits (FW h j)) (w : Bits CW) (d : Bits CD) :
    mkQ g a b w d ∘ rW = b := rfl
@[simp] lemma mkQ_cwW (g : Bool) (a b : Bits (FW h j)) (w : Bits CW) (d : Bits CD) :
    mkQ g a b w d ∘ cwW = w := rfl
@[simp] lemma mkQ_cdW (g : Bool) (a b : Bits (FW h j)) (w : Bits CW) (d : Bits CD) :
    mkQ g a b w d ∘ cdW = d := rfl

lemma mkQ_injective {g g' : Bool} {a a' b b' : Bits (FW h j)} {w w' : Bits CW} {d d' : Bits CD}
    (hz : mkQ g a b w d = mkQ g' a' b' w' d') : g = g' ∧ a = a' ∧ b = b' ∧ w = w' ∧ d = d' := by
  refine ⟨congrFun hz gW, ?_, ?_, ?_, ?_⟩
  · funext i; exact congrFun hz (pW i)
  · funext i; exact congrFun hz (rW i)
  · funext i; exact congrFun hz (cwW i)
  · funext i; exact congrFun hz (cdW i)

/-! ### Colours -/

/-- Bitwise exclusive or of group labels. -/
def gx {h : ℕ} (a b : Fin h → Bool) : Fin h → Bool := fun i => xor (a i) (b i)

lemma gx_comm {h : ℕ} (a b : Fin h → Bool) : gx a b = gx b a := by
  funext i; simp only [gx]; cases a i <;> cases b i <;> rfl

/-- The group bits of a block index. -/
def grpB (p : Bits (FW h j)) : Fin h → Bool := p ∘ Sum.inl

/-- The colour of the ordered cell `(p, r)`. -/
def colOf (p r : Bits (FW h j)) : Fin h → Bool := gx (grpB p) (grpB r)

lemma colOf_comm (p r : Bits (FW h j)) : colOf p r = colOf r p := gx_comm _ _

/-- The neighbour with intra-group bits `u` of a block index `p` in colour `t`. -/
def nbr (t : Fin h → Bool) (p : Bits (FW h j)) (u : Bits (Fin j)) : Bits (FW h j) :=
  Sum.elim (gx (grpB p) t) u

lemma colOf_nbr (t : Fin h → Bool) (p : Bits (FW h j)) (u : Bits (Fin j)) :
    colOf p (nbr t p u) = t := by
  funext i
  simp only [colOf, nbr, grpB, gx, Function.comp_apply, Sum.elim_inl]
  cases p (.inl i) <;> cases t i <;> rfl

lemma colOf_nbr' (t : Fin h → Bool) (p : Bits (FW h j)) (u : Bits (Fin j)) :
    colOf (nbr t p u) p = t := by
  rw [colOf_comm]; exact colOf_nbr t p u

/-- `q` is a colour-`t` neighbour of `p` exactly when it is `nbr t p` of its own intra bits. -/
lemma eq_nbr_iff (t : Fin h → Bool) (p q : Bits (FW h j)) (u : Bits (Fin j)) :
    q = nbr t p u ↔ colOf p q = t ∧ q ∘ Sum.inr = u := by
  constructor
  · rintro rfl; exact ⟨colOf_nbr t p u, rfl⟩
  · rintro ⟨hc, hu⟩
    funext v
    rcases v with i | i
    · have := congrFun hc i
      simp only [colOf, gx, grpB, Function.comp_apply] at this
      simp only [nbr, Sum.elim_inl, gx, grpB, Function.comp_apply]
      rw [← this]
      cases p (.inl i) <;> cases q (.inl i) <;> rfl
    · exact congrFun hu i

/-! ### The direction selection -/

/-- Label wires: grade, first register, second register. -/
abbrev LQ (h j : ℕ) := Unit ⊕ (FW h j ⊕ FW h j)

/-- `XQ` as labels ⊕ child wires. -/
def eQ : LQ h j ⊕ (CW ⊕ CD) ≃ XQ h j CW CD where
  toFun := Sum.elim (Sum.elim (fun _ => gW) (Sum.elim pW rW)) (Sum.elim cwW cdW)
  invFun := Sum.elim (Sum.elim (fun i => .inl (.inr (.inr i))) (fun w => .inr (.inl w)))
    (Sum.elim (fun _ => .inl (.inl ()))
      (Sum.elim (fun i => .inl (.inr (.inl i))) (fun d => .inr (.inr d))))
  left_inv := by intro x; rcases x with (u | (i | i)) | (w | d) <;> rfl
  right_inv := by intro x; rcases x with (i | w) | (u | (i | d)) <;> rfl

/-- The grade of a label. -/
def lg (ℓ : Bits (LQ h j)) : Bool := ℓ (.inl ())
/-- The first register of a label. -/
def lp (ℓ : Bits (LQ h j)) : Bits (FW h j) := ℓ ∘ Sum.inr ∘ Sum.inl
/-- The second register of a label. -/
def lr (ℓ : Bits (LQ h j)) : Bits (FW h j) := ℓ ∘ Sum.inr ∘ Sum.inr

/-- The label with grade `g` and registers `a`, `b`. -/
def mkL (g : Bool) (a b : Bits (FW h j)) : Bits (LQ h j) := Sum.elim (fun _ => g) (Sum.elim a b)

@[simp] lemma lg_mkL (g : Bool) (a b : Bits (FW h j)) : lg (mkL g a b) = g := rfl
@[simp] lemma lp_mkL (g : Bool) (a b : Bits (FW h j)) : lp (mkL g a b) = a := rfl
@[simp] lemma lr_mkL (g : Bool) (a b : Bits (FW h j)) : lr (mkL g a b) = b := rfl

lemma mkL_eta (ℓ : Bits (LQ h j)) : mkL (lg ℓ) (lp ℓ) (lr ℓ) = ℓ := by
  funext v; rcases v with u | (i | i) <;> rfl

lemma mkL_inj {g g' : Bool} {a a' b b' : Bits (FW h j)} :
    mkL g a b = mkL g' a' b' ↔ g = g' ∧ a = a' ∧ b = b' := by
  constructor
  · intro hz
    refine ⟨congrFun hz (.inl ()), ?_, ?_⟩
    · funext i; exact congrFun hz (.inr (.inl i))
    · funext i; exact congrFun hz (.inr (.inr i))
  · rintro ⟨rfl, rfl, rfl⟩; rfl

variable (U : Bits (FW h j) → Bits (FW h j) → Op (CW ⊕ CD))

/-- The operator selected at label `ℓ`: `U_{pr}` on grade one, `U_{pr}ᴴ` on grade zero, at the
addresses of colour `t`; the identity elsewhere. -/
noncomputable def Wsel (t : Fin h → Bool) (ℓ : Bits (LQ h j)) : Op (CW ⊕ CD) :=
  if colOf (lp ℓ) (lr ℓ) = t then (if lg ℓ then U (lp ℓ) (lr ℓ) else (U (lp ℓ) (lr ℓ))ᴴ) else 1

/-- The grade flip at the addresses of colour `t`, on labels. -/
def flipL (t : Fin h → Bool) (ℓ : Bits (LQ h j)) : Bits (LQ h j) :=
  if colOf (lp ℓ) (lr ℓ) = t then mkL (!lg ℓ) (lp ℓ) (lr ℓ) else ℓ

lemma flipL_invol (t : Fin h → Bool) (ℓ : Bits (LQ h j)) : flipL t (flipL t ℓ) = ℓ := by
  unfold flipL
  by_cases hc : colOf (lp ℓ) (lr ℓ) = t
  · rw [if_pos hc]
    simp only [lp_mkL, lr_mkL, lg_mkL, hc, if_true, Bool.not_not]
    exact mkL_eta ℓ
  · rw [if_neg hc, if_neg hc]

/-- The grade flip at the addresses of colour `t`, on the full label ⊕ child space. -/
def flipF (t : Fin h → Bool) (z : Bits (LQ h j ⊕ (CW ⊕ CD))) : Bits (LQ h j ⊕ (CW ⊕ CD)) :=
  Sum.elim (flipL t (z ∘ Sum.inl)) (z ∘ Sum.inr)

lemma flipF_invol (t : Fin h → Bool) (z : Bits (LQ h j ⊕ (CW ⊕ CD))) :
    flipF t (flipF t z) = z := by
  have e : flipF t (flipF t z) = Sum.elim (flipL t (flipL t (z ∘ Sum.inl))) (z ∘ Sum.inr) := rfl
  rw [e, flipL_invol]
  funext v; rcases v with v | v <;> rfl

/-- The flip as a permutation matrix. -/
noncomputable def flipOp (t : Fin h → Bool) : Op (LQ h j ⊕ (CW ⊕ CD)) :=
  mono (flipF t) fun _ => 1

/-- Selection then grade flip, on labels ⊕ child wires. -/
noncomputable def selL (t : Fin h → Bool) : Op (LQ h j ⊕ (CW ⊕ CD)) :=
  flipOp (CW := CW) (CD := CD) t * selOpG (Wsel U t)

/-- **The direction selection** `|0⟩⟨1| ⊗ U + |1⟩⟨0| ⊗ Uᴴ` at the colour-`t` addresses. -/
noncomputable def selT (t : Fin h → Bool) : Op (XQ h j CW CD) := liftOp eQ (selL U t)

lemma flipOp_mem_unitaryGroup (t : Fin h → Bool) :
    flipOp (h := h) (j := j) (CW := CW) (CD := CD) t ∈ Matrix.unitaryGroup _ ℂ := by
  have := mono_equiv_mem_unitaryGroup (⟨flipF t, flipF t, flipF_invol t, flipF_invol t⟩ :
    Bits (LQ h j ⊕ (CW ⊕ CD)) ≃ Bits (LQ h j ⊕ (CW ⊕ CD))) (fun _ => 1) (fun _ => by simp)
  unfold flipOp
  simpa using this

/-- Conjugating a label selection by the flip relabels the selection. -/
lemma flipOp_selOpG_flipOp (t : Fin h → Bool) (W : Bits (LQ h j) → Op (CW ⊕ CD)) :
    flipOp (CW := CW) (CD := CD) t * selOpG W * flipOp t = selOpG (W ∘ flipL t) := by
  ext z z'
  rw [flipOp, mul_mono_apply, mono_invol_mul_apply (flipF_invol t)]
  simp only [selOpG, Matrix.of_apply, mul_one, Function.comp_apply]
  have e1 : flipF t z ∘ Sum.inl = flipL t (z ∘ Sum.inl) := rfl
  have e2 : flipF t z' ∘ Sum.inl = flipL t (z' ∘ Sum.inl) := rfl
  have e3 : flipF t z ∘ Sum.inr = z ∘ Sum.inr := rfl
  have e4 : flipF t z' ∘ Sum.inr = z' ∘ Sum.inr := rfl
  rw [e1, e2, e3, e4]
  by_cases hl : z ∘ Sum.inl = z' ∘ Sum.inl
  · rw [if_pos hl, if_pos (by rw [hl])]
  · rw [if_neg hl, if_neg]
    intro h'
    apply hl
    have := congrArg (flipL t) h'
    rwa [flipL_invol, flipL_invol] at this

variable {U}

lemma Wsel_flip (hU : ∀ p r, U p r ∈ Matrix.unitaryGroup (Bits (CW ⊕ CD)) ℂ)
    (t : Fin h → Bool) (ℓ : Bits (LQ h j)) : Wsel U t (flipL t ℓ) * Wsel U t ℓ = 1 := by
  unfold Wsel flipL
  by_cases hc : colOf (lp ℓ) (lr ℓ) = t
  · simp only [hc, if_true, lp_mkL, lr_mkL, lg_mkL]
    have h1 : U (lp ℓ) (lr ℓ) * (U (lp ℓ) (lr ℓ))ᴴ = 1 := by
      have := (Matrix.mem_unitaryGroup_iff).1 (hU (lp ℓ) (lr ℓ))
      rwa [star_eq_conjTranspose] at this
    have h2 : (U (lp ℓ) (lr ℓ))ᴴ * U (lp ℓ) (lr ℓ) = 1 := by
      have := (Matrix.mem_unitaryGroup_iff').1 (hU (lp ℓ) (lr ℓ))
      rwa [star_eq_conjTranspose] at this
    cases lg ℓ
    · simpa using h1
    · simpa using h2
  · simp only [hc, if_false, Matrix.mul_one]

lemma Wsel_mem_unitaryGroup (hU : ∀ p r, U p r ∈ Matrix.unitaryGroup (Bits (CW ⊕ CD)) ℂ)
    (t : Fin h → Bool) (ℓ : Bits (LQ h j)) :
    Wsel U t ℓ ∈ Matrix.unitaryGroup (Bits (CW ⊕ CD)) ℂ := by
  unfold Wsel
  split_ifs
  · exact hU _ _
  · rw [← star_eq_conjTranspose]; exact Unitary.star_mem (hU _ _)
  · exact one_mem _

/-- **The direction selection squares to the identity.** -/
theorem selL_mul_self (hU : ∀ p r, U p r ∈ Matrix.unitaryGroup (Bits (CW ⊕ CD)) ℂ)
    (t : Fin h → Bool) : selL U t * selL U t = 1 := by
  unfold selL
  have e : flipOp (CW := CW) (CD := CD) t * selOpG (Wsel U t) *
      (flipOp t * selOpG (Wsel U t)) =
      (flipOp t * selOpG (Wsel U t) * flipOp t) * selOpG (Wsel U t) := by
    simp only [Matrix.mul_assoc]
  rw [e, flipOp_selOpG_flipOp, selOpG_mul]
  rw [← selOpG_one (Lw := LQ h j) (R := CW ⊕ CD)]
  congr 1
  funext ℓ
  exact Wsel_flip hU t ℓ

lemma selL_mem_unitaryGroup (hU : ∀ p r, U p r ∈ Matrix.unitaryGroup (Bits (CW ⊕ CD)) ℂ)
    (t : Fin h → Bool) : selL U t ∈ Matrix.unitaryGroup _ ℂ :=
  mul_mem (flipOp_mem_unitaryGroup t) (selOpG_mem_unitaryGroup _ (Wsel_mem_unitaryGroup hU t))

theorem selT_mul_self (hU : ∀ p r, U p r ∈ Matrix.unitaryGroup (Bits (CW ⊕ CD)) ℂ)
    (t : Fin h → Bool) : selT U t * selT U t = 1 := by
  unfold selT
  rw [← liftOp_mul eQ.injective, selL_mul_self hU, liftOp_one eQ.injective]

lemma selT_mem_unitaryGroup (hU : ∀ p r, U p r ∈ Matrix.unitaryGroup (Bits (CW ⊕ CD)) ℂ)
    (t : Fin h → Bool) : selT U t ∈ Matrix.unitaryGroup _ ℂ :=
  liftOp_mem_unitaryGroup eQ.injective (selL_mem_unitaryGroup hU t)

/-! ### The neighbour preparation -/

/-- Group-bit wires of the first register. -/
def pG (i : Fin h) : XQ h j CW CD := pW (.inl i)
/-- Group-bit wires of the second register. -/
def rG (i : Fin h) : XQ h j CW CD := rW (.inl i)
/-- Intra-group wires of the second register. -/
def rI (i : Fin j) : XQ h j CW CD := rW (.inr i)

lemma rG_injective : Function.Injective (rG : Fin h → XQ h j CW CD) := by
  intro a b hab; simpa [rG, rW] using hab
lemma rI_injective : Function.Injective (rI : Fin j → XQ h j CW CD) := by
  intro a b hab; simpa [rI, rW] using hab

/-- The gates of the preparation before the grade-controlled swap. -/
def prepGatesQ (t : Fin h → Bool) : List (Gate (XQ h j CW CD)) :=
  Circ.cxReg pG rG ++ Circ.xReg rG t ++ Circ.hReg rI

/-- Swap of the two address registers on grade one. -/
def cswapFn (z : Bits (XQ h j CW CD)) : Bits (XQ h j CW CD) :=
  if z gW then mkQ true (z ∘ rW) (z ∘ pW) (z ∘ cwW) (z ∘ cdW) else z

lemma cswapFn_invol (z : Bits (XQ h j CW CD)) : cswapFn (cswapFn z) = z := by
  unfold cswapFn
  by_cases hg : z gW
  · simp only [hg, if_true, mkQ_gW, mkQ_rW, mkQ_pW, mkQ_cwW, mkQ_cdW]
    conv_rhs => rw [← mkQ_eta z]
    rw [hg]
  · simp only [hg, if_false, Bool.false_eq_true]

/-- The grade-controlled swap as a permutation matrix. -/
noncomputable def cswapOp : Op (XQ h j CW CD) := mono cswapFn fun _ => 1

lemma cswapOp_mem_unitaryGroup : (cswapOp : Op (XQ h j CW CD)) ∈ Matrix.unitaryGroup _ ℂ := by
  have := mono_equiv_mem_unitaryGroup (⟨cswapFn, cswapFn, cswapFn_invol, cswapFn_invol⟩ :
    Bits (XQ h j CW CD) ≃ Bits (XQ h j CW CD)) (fun _ => 1) (fun _ => by simp)
  unfold cswapOp
  simpa using this

/-- **The public neighbour preparation** for colour `t`. -/
noncomputable def prepT (t : Fin h → Bool) : Op (XQ h j CW CD) :=
  cswapOp * Circ.listOp (prepGatesQ t)

lemma prepT_mem_unitaryGroup (t : Fin h → Bool) :
    (prepT t : Op (XQ h j CW CD)) ∈ Matrix.unitaryGroup _ ℂ :=
  mul_mem cswapOp_mem_unitaryGroup (listOp_mem_unitaryGroup' _)

variable (U) in
/-- **`Q_t = Prepᴴ · Sel · Prep`.** -/
noncomputable def QT (t : Fin h → Bool) : Op (XQ h j CW CD) := (prepT t)ᴴ * selT U t * prepT t

lemma QT_mem_unitaryGroup (hU : ∀ p r, U p r ∈ Matrix.unitaryGroup (Bits (CW ⊕ CD)) ℂ)
    (t : Fin h → Bool) : QT U t ∈ Matrix.unitaryGroup _ ℂ := by
  have hP := prepT_mem_unitaryGroup (j := j) (CW := CW) (CD := CD) t
  refine mul_mem (mul_mem ?_ (selT_mem_unitaryGroup hU t)) hP
  rw [← star_eq_conjTranspose]; exact Unitary.star_mem hP

/-- **`Q_t` is self-inverse.** -/
theorem QT_mul_self (hU : ∀ p r, U p r ∈ Matrix.unitaryGroup (Bits (CW ⊕ CD)) ℂ)
    (t : Fin h → Bool) : QT U t * QT U t = 1 := by
  have hP := prepT_mem_unitaryGroup (j := j) (CW := CW) (CD := CD) t
  have h1 : prepT (j := j) (CW := CW) (CD := CD) t * (prepT t)ᴴ = 1 := by
    have := (Matrix.mem_unitaryGroup_iff).1 hP; rwa [star_eq_conjTranspose] at this
  have h2 : (prepT (j := j) (CW := CW) (CD := CD) t)ᴴ * prepT t = 1 := by
    have := (Matrix.mem_unitaryGroup_iff').1 hP; rwa [star_eq_conjTranspose] at this
  unfold QT
  calc (prepT t)ᴴ * selT U t * prepT t * ((prepT t)ᴴ * selT U t * prepT t)
      = (prepT t)ᴴ * selT U t * (prepT t * (prepT t)ᴴ) * selT U t * prepT t := by
        simp only [Matrix.mul_assoc]
    _ = (prepT t)ᴴ * (selT U t * selT U t) * prepT t := by
        rw [h1, Matrix.mul_one]; simp only [Matrix.mul_assoc]
    _ = 1 := by rw [selT_mul_self hU, Matrix.mul_one, h2]

/-! ### The prepared clean states -/

/-- The prepared basis state before the swap: neighbour intra bits `u`. -/
def placeC (t : Fin h → Bool) (u : Bits (Fin j)) (x : Bits (DQ h j CD)) : Bits (XQ h j CW CD) :=
  mkQ (x (.inl ())) (x ∘ Sum.inr ∘ Sum.inl) (nbr t (x ∘ Sum.inr ∘ Sum.inl) u) zb
    (x ∘ Sum.inr ∘ Sum.inr)

/-- The prepared basis state, in the order `(row, column)` of the cell. -/
def placeT (t : Fin h → Bool) (u : Bits (Fin j)) (x : Bits (DQ h j CD)) : Bits (XQ h j CW CD) :=
  if x (.inl ()) then
    mkQ true (nbr t (x ∘ Sum.inr ∘ Sum.inl) u) (x ∘ Sum.inr ∘ Sum.inl) zb (x ∘ Sum.inr ∘ Sum.inr)
  else
    mkQ false (x ∘ Sum.inr ∘ Sum.inl) (nbr t (x ∘ Sum.inr ∘ Sum.inl) u) zb (x ∘ Sum.inr ∘ Sum.inr)

lemma cswapFn_placeC (t : Fin h → Bool) (u : Bits (Fin j)) (x : Bits (DQ h j CD)) :
    cswapFn (placeC (CW := CW) t u x) = placeT t u x := by
  unfold cswapFn placeC placeT
  cases hx : x (.inl ()) <;> simp

/-- The prepared isometry `J_t = 2^{-j/2} ∑_u |placeT u⟩`. -/
noncomputable def Jt (t : Fin h → Bool) :
    Matrix (Bits (XQ h j CW CD)) (Bits (DQ h j CD)) ℂ :=
  (invSqrt2 ^ j) • ∑ u : Bits (Fin j), bemb (placeT t u)

/-- The clean state with graded data `x`. -/
def cleanQ (x : Bits (DQ h j CD)) : Bits (XQ h j CW CD) := Sum.elim zb x

lemma classical_prep (t : Fin h → Bool) (x : Bits (DQ h j CD)) :
    regSet (rG (CW := CW) (CD := CD))
        (bxor ((regSet (rG (CW := CW) (CD := CD))
          (bxor (cleanQ (CW := CW) x ∘ rG) (cleanQ (CW := CW) x ∘ pG)) (cleanQ x)) ∘ rG) t)
        (regSet (rG (CW := CW) (CD := CD))
          (bxor (cleanQ (CW := CW) x ∘ rG) (cleanQ (CW := CW) x ∘ pG)) (cleanQ x)) =
      placeC t zb x := by
  rw [regSet_regSet, regSet_comp rG_injective]
  funext v
  by_cases hv : ∃ i, rG i = v
  · obtain ⟨i, rfl⟩ := hv
    rw [regSet_apply_image rG_injective]
    simp [bxor, placeC, mkQ, rG, rW, pG, pW, nbr, gx, grpB, zb, cleanQ]
  · rw [regSet_apply_of_not_mem _ _ _ hv]
    rcases v with ((i | i) | w) | (u | (i | d))
    · exact absurd ⟨i, rfl⟩ hv
    · rfl
    · rfl
    · rfl
    · rfl
    · rfl

/-- **`Prep_t J = J_t`**: the preparation applied to the clean embedding. -/
theorem prep_Jw (t : Fin h → Bool) :
    prepT t * Jw (WQ h j CW) (DQ h j CD) = Jt t := by
  have hcl : Circ.listOp (Circ.cxReg pG rG ++ Circ.xReg rG t) *
      Jw (WQ h j CW) (DQ h j CD) = bemb fun x => placeC (CW := CW) t zb x := by
    rw [Circ.listOp_append, Circ.listOp_cxReg rG_injective
      (by intro a b; simp [pG, rG, pW, rW]),
      Circ.listOp_xReg rG_injective, Matrix.mul_assoc, Jw, bemb, mono_mul_mono, mono_mul_mono,
      bemb]
    congr 1
    · funext x
      exact classical_prep t x
    · funext x; simp
  have hcore : Circ.listOp (prepGatesQ (CW := CW) (CD := CD) t) * Jw (WQ h j CW) (DQ h j CD) =
      (invSqrt2 ^ j) • ∑ u : Bits (Fin j), bemb (placeC (CW := CW) t u) := by
    unfold prepGatesQ
    rw [Circ.listOp_append, Matrix.mul_assoc, hcl]
    ext z x
    rw [mul_bemb_apply, Circ.listOp_hReg rI_injective]
    rw [Matrix.smul_apply, Matrix.sum_apply]
    simp only [bemb_apply, smul_eq_mul]
    have hzero : (placeC (CW := CW) t zb x) ∘ rI = bzero := by
      funext i; rfl
    rw [hzero]
    have hz : zdot (z ∘ rI) (bzero : Bits (Fin j)) = 0 := by
      simp [zdot, bzero, bv]
    rw [hz, sgn_zero, mul_one]
    by_cases hA : ∀ v, (¬∃ i, rI i = v) → z v = placeC (CW := CW) t zb x v
    · rw [if_pos hA]
      rw [Finset.sum_eq_single (z ∘ rI)]
      · rw [if_pos]
        · ring
        · funext v
          by_cases hv : ∃ i, rI i = v
          · obtain ⟨i, rfl⟩ := hv; rfl
          · rw [hA v hv]
            rcases v with ((i | i) | w) | (u | (i | d))
            · rfl
            · exact absurd ⟨i, rfl⟩ hv
            · rfl
            · rfl
            · rfl
            · rfl
      · intro u _ hu
        rw [if_neg]
        intro hzt
        apply hu
        funext i
        rw [hzt]; rfl
      · simp
    · rw [if_neg hA]
      symm
      rw [mul_eq_zero]
      right
      apply Finset.sum_eq_zero
      intro u _
      rw [if_neg]
      intro hzt
      apply hA
      intro v hv
      rw [hzt]
      rcases v with ((i | i) | w) | (u' | (i | d))
      · rfl
      · exact absurd ⟨i, rfl⟩ hv
      · rfl
      · rfl
      · rfl
      · rfl
  unfold prepT Jt
  rw [Matrix.mul_assoc, hcore, Matrix.mul_smul, Matrix.mul_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro u _
  rw [cswapOp, bemb, mono_mul_mono, bemb]
  congr 1
  · funext x; exact cswapFn_placeC t u x
  · funext x; simp

/-! ### The clean block of `Q_t` -/

lemma liftOp_equiv_apply {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    (e : ι ≃ κ) (M : Op ι) (z z' : Bits κ) : liftOp e M z z' = M (z ∘ e) (z' ∘ e) := by
  rw [liftOp_apply e.injective, if_pos]
  intro w hw
  exact absurd ⟨e.symm w, e.apply_symm_apply w⟩ hw

lemma compress2_apply {m n : Type*} [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]
    (g' g : n → m) (M : Matrix m m ℂ) (a b : n) :
    ((bemb g')ᴴ * M * bemb g) a b = M (g' a) (g b) := by
  rw [mul_bemb_apply, conjTranspose_bemb_mul_apply]

lemma smul_compress {m n : Type*} [Fintype m] [Fintype n] (s : ℂ) (M : Matrix m n ℂ)
    (Q : Matrix m m ℂ) : (s • M)ᴴ * Q * (s • M) = (star s * s) • (Mᴴ * Q * M) := by
  rw [conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul, smul_smul, mul_comm]

lemma sum_bemb_compress_apply {m n ι : Type*} [Fintype m] [DecidableEq m] [Fintype n]
    [DecidableEq n] [Fintype ι] (f : ι → n → m) (S : Matrix m m ℂ) (a b : n) :
    ((∑ i, bemb (f i))ᴴ * S * ∑ i, bemb (f i)) a b = ∑ i', ∑ i, S (f i' a) (f i b) := by
  rw [conjTranspose_sum, Matrix.sum_mul, Matrix.sum_mul]
  simp_rw [Matrix.mul_sum]
  simp only [Matrix.sum_apply]
  apply Finset.sum_congr rfl
  intro i' _
  apply Finset.sum_congr rfl
  intro i _
  exact compress2_apply _ _ _ _ _

lemma invSqrt2_pow_sq (j : ℕ) : star (invSqrt2 ^ j) * invSqrt2 ^ j = (1 / 2 : ℂ) ^ j := by
  rw [star_pow, ← mul_pow]
  congr 1
  rw [star_invSqrt2, invSqrt2_mul_self]

variable (U) in
/-- The clean child blocks `C_{pr} = J₀ᴴ U_{pr} J₀`. -/
noncomputable def Cb (p r : Bits (FW h j)) : Matrix (Bits CD) (Bits CD) ℂ :=
  (Jw CW CD)ᴴ * U p r * Jw CW CD

lemma Cb_apply (p r : Bits (FW h j)) (d d' : Bits CD) :
    Cb U p r d d' = U p r (Sum.elim zb d) (Sum.elim zb d') := by
  unfold Cb Jw; exact compress_apply _ _ _ _

variable (U) in
/-- **The colour-`t` part of the graded array** `[[0, B̂], [B̂ᴴ, 0]]`, `B̂ = 2^{-(j+1)} [C_{pr}]`,
on the graded data (grade `0` is the first block). -/
noncomputable def Ygr (t : Fin h → Bool) : Matrix (Bits (DQ h j CD)) (Bits (DQ h j CD)) ℂ :=
  Matrix.of fun x' x =>
    if colOf (x' ∘ Sum.inr ∘ Sum.inl) (x ∘ Sum.inr ∘ Sum.inl) = t then
      if x' (.inl ()) = false ∧ x (.inl ()) = true then
        (1 / 2 : ℂ) ^ (j + 1) * Cb U (x' ∘ Sum.inr ∘ Sum.inl) (x ∘ Sum.inr ∘ Sum.inl)
          (x' ∘ Sum.inr ∘ Sum.inr) (x ∘ Sum.inr ∘ Sum.inr)
      else if x' (.inl ()) = true ∧ x (.inl ()) = false then
        (1 / 2 : ℂ) ^ (j + 1) * star (Cb U (x ∘ Sum.inr ∘ Sum.inl) (x' ∘ Sum.inr ∘ Sum.inl)
          (x ∘ Sum.inr ∘ Sum.inr) (x' ∘ Sum.inr ∘ Sum.inr))
      else 0
    else 0

lemma mkQ_comp_eQ (g : Bool) (a b : Bits (FW h j)) (w : Bits CW) (d : Bits CD) :
    mkQ g a b w d ∘ eQ = Sum.elim (mkL g a b) (Sum.elim w d) := by
  funext v; rcases v with (u | (i | i)) | (w' | d') <;> rfl

lemma selT_mkQ (t : Fin h → Bool) (g' : Bool) (a' b' : Bits (FW h j)) (w' : Bits CW)
    (d' : Bits CD) (g : Bool) (a b : Bits (FW h j)) (w : Bits CW) (d : Bits CD) :
    selT U t (mkQ g' a' b' w' d') (mkQ g a b w d) =
      if flipL t (mkL g' a' b') = mkL g a b then
        Wsel U t (flipL t (mkL g' a' b')) (Sum.elim w' d') (Sum.elim w d) else 0 := by
  unfold selT selL flipOp
  rw [liftOp_equiv_apply, mkQ_comp_eQ, mkQ_comp_eQ, mono_invol_mul_apply (flipF_invol t)]
  rfl

lemma flipL_nbr (t : Fin h → Bool) (g : Bool) (p : Bits (FW h j)) (u : Bits (Fin j)) :
    flipL t (mkL g p (nbr t p u)) = mkL (!g) p (nbr t p u) := by
  unfold flipL; rw [if_pos (by simpa using colOf_nbr t p u)]; rfl

lemma flipL_nbr' (t : Fin h → Bool) (g : Bool) (p : Bits (FW h j)) (u : Bits (Fin j)) :
    flipL t (mkL g (nbr t p u) p) = mkL (!g) (nbr t p u) p := by
  unfold flipL; rw [if_pos (by simpa using colOf_nbr' t p u)]; rfl

lemma Wsel_true (t : Fin h → Bool) (a b : Bits (FW h j)) (hc : colOf a b = t) :
    Wsel U t (mkL true a b) = U a b := by
  unfold Wsel; simp [hc]

lemma Wsel_false (t : Fin h → Bool) (a b : Bits (FW h j)) (hc : colOf a b = t) :
    Wsel U t (mkL false a b) = (U a b)ᴴ := by
  unfold Wsel; simp [hc]

/-- Exactly one pair of neighbour patterns joins `p` and `p'` when their colour is `t`. -/
lemma sum_nbr_ind (t : Fin h → Bool) (p p' : Bits (FW h j)) (f : ℂ) :
    (∑ u' : Bits (Fin j), ∑ u : Bits (Fin j),
      if p' = nbr t p u ∧ p = nbr t p' u' then f else 0) = if colOf p' p = t then f else 0 := by
  by_cases hc : colOf p' p = t
  · rw [if_pos hc, Finset.sum_eq_single (p ∘ Sum.inr)]
    · rw [Finset.sum_eq_single (p' ∘ Sum.inr)]
      · rw [if_pos ⟨(eq_nbr_iff _ _ _ _).2 ⟨by rw [colOf_comm]; exact hc, rfl⟩,
          (eq_nbr_iff _ _ _ _).2 ⟨hc, rfl⟩⟩]
      · intro u _ hu
        rw [if_neg]
        rintro ⟨h1, -⟩
        exact hu ((eq_nbr_iff _ _ _ _).1 h1).2.symm
      · simp
    · intro u' _ hu'
      apply Finset.sum_eq_zero
      intro u _
      rw [if_neg]
      rintro ⟨-, h2⟩
      exact hu' ((eq_nbr_iff _ _ _ _).1 h2).2.symm
    · simp
  · rw [if_neg hc]
    apply Finset.sum_eq_zero
    intro u' _
    apply Finset.sum_eq_zero
    intro u _
    rw [if_neg]
    rintro ⟨-, h2⟩
    exact hc ((eq_nbr_iff _ _ _ _).1 h2).1

lemma sum_selT_placeT (t : Fin h → Bool) (x' x : Bits (DQ h j CD)) :
    (1 / 2 : ℂ) ^ j * ∑ u' : Bits (Fin j), ∑ u : Bits (Fin j),
      selT U t (placeT t u' x') (placeT t u x) = 2 * Ygr U t x' x := by
  set p' := x' ∘ Sum.inr ∘ Sum.inl with hp'
  set p := x ∘ Sum.inr ∘ Sum.inl with hp
  set d' := x' ∘ Sum.inr ∘ Sum.inr with hd'
  set d := x ∘ Sum.inr ∘ Sum.inr with hd
  have hY : 2 * Ygr U t x' x =
      if x' (.inl ()) = false ∧ x (.inl ()) = true then
        (if colOf p' p = t then (1 / 2 : ℂ) ^ j * Cb U p' p d' d else 0)
      else if x' (.inl ()) = true ∧ x (.inl ()) = false then
        (if colOf p' p = t then (1 / 2 : ℂ) ^ j * star (Cb U p p' d d') else 0)
      else 0 := by
    simp only [Ygr, Matrix.of_apply]
    rw [← hp', ← hp, ← hd', ← hd]
    split_ifs <;> ring
  rw [hY]
  unfold placeT
  rw [← hp', ← hp, ← hd', ← hd]
  cases hg' : x' (.inl ()) <;> cases hg : x (.inl ())
  · -- grade 0 → grade 0: no address matches
    have hsum : ∀ u' u : Bits (Fin j),
        selT U t (mkQ false p' (nbr t p' u') zb d') (mkQ false p (nbr t p u) zb d) = 0 := by
      intro u' u
      rw [selT_mkQ, flipL_nbr, if_neg]
      intro hm; exact Bool.noConfusion ((mkL_inj.1 hm).1)
    simp only [Bool.false_eq_true, if_false, and_false, and_true, false_and, if_true]
    simp_rw [hsum]
    simp
  · -- input grade 1, output grade 0
    have hsum : ∀ u' u : Bits (Fin j),
        selT U t (mkQ false p' (nbr t p' u') zb d') (mkQ true (nbr t p u) p zb d) =
          if p' = nbr t p u ∧ p = nbr t p' u' then Cb U p' p d' d else 0 := by
      intro u' u
      rw [selT_mkQ, flipL_nbr]
      simp only [Bool.not_false]
      by_cases hm : p' = nbr t p u ∧ p = nbr t p' u'
      · rw [if_pos (mkL_inj.2 ⟨rfl, hm.1, hm.2.symm⟩), if_pos hm]
        rw [Wsel_true t _ _ (colOf_nbr t p' u'), ← hm.2, Cb_apply]
      · rw [if_neg, if_neg hm]
        intro h'
        obtain ⟨-, h1, h2⟩ := mkL_inj.1 h'
        exact hm ⟨h1, h2.symm⟩
    simp only [Bool.false_eq_true, if_false, and_self, if_true, true_and]
    simp_rw [hsum]
    rw [sum_nbr_ind]
    split_ifs <;> ring
  · -- input grade 0, output grade 1
    have hsum : ∀ u' u : Bits (Fin j),
        selT U t (mkQ true (nbr t p' u') p' zb d') (mkQ false p (nbr t p u) zb d) =
          if p' = nbr t p u ∧ p = nbr t p' u' then star (Cb U p p' d d') else 0 := by
      intro u' u
      rw [selT_mkQ, flipL_nbr']
      simp only [Bool.not_true]
      by_cases hm : p' = nbr t p u ∧ p = nbr t p' u'
      · rw [if_pos (mkL_inj.2 ⟨rfl, hm.2.symm, hm.1⟩), if_pos hm]
        rw [Wsel_false t _ _ (colOf_nbr' t p' u'), ← hm.2, Cb_apply, conjTranspose_apply]
      · rw [if_neg, if_neg hm]
        intro h'
        obtain ⟨-, h1, h2⟩ := mkL_inj.1 h'
        exact hm ⟨h2, h1.symm⟩
    simp only [Bool.false_eq_true, if_false, and_self, if_true, true_and, and_false, false_and]
    simp_rw [hsum]
    rw [sum_nbr_ind]
    split_ifs <;> ring
  · -- grade 1 → grade 1: no address matches
    have hsum : ∀ u' u : Bits (Fin j),
        selT U t (mkQ true (nbr t p' u') p' zb d') (mkQ true (nbr t p u) p zb d) = 0 := by
      intro u' u
      rw [selT_mkQ, flipL_nbr', if_neg]
      intro hm; exact Bool.noConfusion ((mkL_inj.1 hm).1)
    simp only [Bool.true_eq_false, if_false, if_true, and_false, false_and]
    simp_rw [hsum]
    simp

/-- **The clean block of `Q_t`** is `2 · Ygr t U = 2 · H(B̂)_t` with `B̂ = 2^{-(j+1)} [C_{pr}]`. -/
theorem QT_block (t : Fin h → Bool) :
    (Jw (WQ h j CW) (DQ h j CD))ᴴ * QT U t * Jw (WQ h j CW) (DQ h j CD) = (2 : ℂ) • Ygr U t := by
  have e1 : (Jw (WQ h j CW) (DQ h j CD))ᴴ * QT U t * Jw (WQ h j CW) (DQ h j CD) =
      (Jt (CW := CW) t)ᴴ * selT U t * Jt t := by
    rw [← prep_Jw, QT, conjTranspose_mul]; simp only [Matrix.mul_assoc]
  rw [e1, Jt, smul_compress, invSqrt2_pow_sq]
  ext x' x
  rw [Matrix.smul_apply, Matrix.smul_apply, sum_bemb_compress_apply, smul_eq_mul, smul_eq_mul]
  exact sum_selT_placeT t x' x

end Prog

end Graded
