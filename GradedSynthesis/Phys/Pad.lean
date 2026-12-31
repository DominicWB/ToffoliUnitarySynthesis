import GradedSynthesis.Phys.Compose

/-!
# Padding a level's template with zero-width events

The number of outer coefficient events is bounded by an absolute constant (the `O(1)` root
matrices of Section 7.5).
To pad a shorter template to a prescribed length, `LevelImpl.pad I m` adds `m` events of
width zero. The programs, semantics, costs and consumption circuits are unchanged.
The extra events have empty Bell blocks and contribute no selected phase, so the resource
input is also unchanged (`resEmb_pad`). The root family in `Root/FamilyG.lean` can use an
arbitrary finite event type directly.
-/

open Matrix

set_option synthInstance.maxSize 2048

namespace Graded

namespace ResLayoutG

variable {T : Type*} [Fintype T] [DecidableEq T] {Ev : Type*} [Fintype Ev] [DecidableEq Ev]
  {w : Ev → ℕ} {m : ℕ}

/-- Widths of a padded template: `0` on the `m` extra events. -/
def padW (w : Ev → ℕ) (m : ℕ) : Ev ⊕ Fin m → ℕ := Sum.elim w fun _ => 0

@[simp] lemma padW_inl (w : Ev → ℕ) (m : ℕ) (e : Ev) : padW w m (.inl e) = w e := rfl

@[simp] lemma padW_inr (w : Ev → ℕ) (m : ℕ) (j : Fin m) : padW w m (.inr j) = 0 := rfl

/-- An index of a padded event has no elements. -/
lemma padIdx_false {j : Fin m} (i : Fin (padW w m (.inr j) + padW w m (.inr j))) : False := by
  have := i.2
  simp [padW] at this

/-- Registers of a padded layout (no wires on the extra events). -/
def padR (r : ∀ e, Fin (w e + w e) → T) (m : ℕ) :
    ∀ e : Ev ⊕ Fin m, Fin (padW w m e + padW w m e) → T
  | .inl e, i => r e i
  | .inr _, i => (padIdx_false i).elim

private lemma sig_pad {a a' : Ev} {i : Fin (w a + w a)} {i' : Fin (w a' + w a')}
    (h : (⟨a, i⟩ : Σ a, Fin (w a + w a)) = ⟨a', i'⟩) :
    (⟨.inl a, i⟩ : Σ e : Ev ⊕ Fin m, Fin (padW w m e + padW w m e)) = ⟨.inl a', i'⟩ := by
  cases h; rfl

/-- **A layout padded by `m` zero-width events.** -/
def pad (lay : ResLayoutG T Ev w) (m : ℕ) : ResLayoutG T (Ev ⊕ Fin m) (padW w m) where
  R := padR lay.R m
  O := padR lay.O m
  inj := by
    rintro (⟨a | j, i⟩ | ⟨a | j, i⟩) (⟨a' | j', i'⟩ | ⟨a' | j', i'⟩) h <;>
      first
      | exact (padIdx_false i).elim
      | exact (padIdx_false i').elim
      | exact congrArg Sum.inl (sig_pad (lay.R_inj' h))
      | exact congrArg Sum.inr (sig_pad (lay.O_inj' h))
      | exact absurd h (lay.R_ne_O' _ _ _ _)
      | exact absurd h.symm (lay.R_ne_O' _ _ _ _)

/-- Coefficients of a padded template (the empty matrix on the extra events). -/
def padC (f : ∀ e, Matrix (Fin (w e)) (Fin (w e)) (ZMod 2)) (m : ℕ) :
    ∀ e : Ev ⊕ Fin m, Matrix (Fin (padW w m e)) (Fin (padW w m e)) (ZMod 2)
  | .inl e => f e
  | .inr _ => 0

/-- Coefficient families of a padded template. -/
def padF {Lw : Type*} (F : Bits Lw → ∀ e, Matrix (Fin (w e)) (Fin (w e)) (ZMod 2)) (m : ℕ)
    (x : Bits Lw) : ∀ e : Ev ⊕ Fin m, Matrix (Fin (padW w m e)) (Fin (padW w m e)) (ZMod 2) :=
  padC (F x) m

/-- Bilinear forms on a zero-width event vanish. -/
lemma zbil_padW (j : Fin m) (M : Matrix (Fin (padW w m (.inr j))) (Fin (padW w m (.inr j))) (ZMod 2))
    (x y : Bits (Fin (padW w m (.inr j)))) : Circ.zbil M x y = 0 :=
  Finset.sum_eq_zero fun i _ => by
    have := i.2
    simp [padW] at this

variable {Lw : Type*} [Fintype Lw] [DecidableEq Lw]

lemma selTheta_pad (lay : ResLayoutG T Ev w)
    (F : Bits Lw → ∀ e, Matrix (Fin (w e)) (Fin (w e)) (ZMod 2)) (x : Bits Lw) (y : Bits T) :
    (lay.pad m).selTheta (padF F m) x y = lay.selTheta F x y := by
  unfold selTheta
  rw [Fintype.sum_sum_type]
  rw [Finset.sum_eq_zero (s := (Finset.univ : Finset (Fin m))) (fun j _ => zbil_padW j _ _ _),
    add_zero]
  rfl

lemma blockT_pad_inl (lay : ResLayoutG T Ev w) (e : Ev) :
    (lay.pad m).blockT (.inl e) = lay.blockT e := rfl

lemma blockT_pad_inr (lay : ResLayoutG T Ev w) (j : Fin m) :
    (lay.pad m).blockT (.inr j) = [] := by
  unfold blockT Circ.hReg Circ.cxReg
  have h1 : List.ofFn ((lay.pad m).R (.inr j)) = [] :=
    List.eq_nil_of_length_eq_zero (by simp [padW])
  have h2 : List.finRange (padW w m (.inr j) + padW w m (.inr j)) = [] :=
    List.eq_nil_of_length_eq_zero (by simp [padW])
  rw [h1, h2]
  rfl

lemma listOp_bellT_pad (lay : ResLayoutG T Ev w) :
    Circ.listOp (lay.pad m).bellT = Circ.listOp lay.bellT := by
  unfold bellT
  rw [listOp_flatMap_perm _ (fun a b h => (lay.pad m).blockT_comm h) toList_sum_perm,
    List.flatMap_append, Circ.listOp_append, List.flatMap_map, List.flatMap_map]
  have h0 : (Finset.univ.toList : List (Fin m)).flatMap (fun j => (lay.pad m).blockT (.inr j)) =
      [] := by
    rw [List.flatMap_eq_nil_iff]
    intro j _
    exact blockT_pad_inr lay j
  rw [h0]
  show (1 : Op T) * _ = _
  rw [Matrix.one_mul]
  rfl

variable {P : Type*} [Fintype P] [DecidableEq P]

/-- **The resource input of a padded layout is the original one.** -/
theorem resEmb_pad (lay : ResLayoutG T Ev w) (lab : Lw → P)
    (F : Bits Lw → ∀ e, Matrix (Fin (w e)) (Fin (w e)) (ZMod 2)) :
    (lay.pad m).resEmb lab (padF F m) = lay.resEmb lab F := by
  rw [resEmb_eq, resEmb_eq, listOp_bellT_pad]
  congr 3
  funext z
  exact selTheta_pad lay F _ _

end ResLayoutG

open ResLayoutG

/-- **A level padded by `m` zero-width events**: same programs, semantics, costs and circuits. -/
noncomputable def LevelImpl.pad (I : LevelImpl) (m : ℕ) : LevelImpl where
  W := I.W
  Dw := I.Dw
  fW := I.fW
  dW := I.dW
  fD := I.fD
  dD := I.dD
  Prog := I.Prog
  sem := I.sem
  sem_unitary := I.sem_unitary
  Ev := I.Ev ⊕ Fin m
  fE := inferInstance
  dE := inferInstance
  width := padW I.width m
  coeff p := padC (I.coeff p) m
  tcost := I.tcost
  wcost := I.wcost
  scost := I.scost
  consume Lz Lw _ _ _ _ tgt := by
    obtain ⟨T, hT, hTd, lay, c, htr, hc, hw, hd⟩ := I.consume Lz Lw tgt
    refine ⟨T, hT, hTd, lay.pad m, c, ?_, hc, ?_, hd⟩
    · have e : (lay.pad m).resEmb (P := (Lz ⊕ Lw) ⊕ (I.W ⊕ I.Dw)) Sum.inl
          (fun x => padC (I.coeff (tgt x).1) m) =
          (lay.pad m).resEmb (P := (Lz ⊕ Lw) ⊕ (I.W ⊕ I.Dw)) Sum.inl
            (padF (fun x => I.coeff (tgt x).1) m) := rfl
      show Transfers c ((lay.pad m).resEmb (P := (Lz ⊕ Lw) ⊕ (I.W ⊕ I.Dw)) Sum.inl
          (fun x => padC (I.coeff (tgt x).1) m)) _ _
      rw [e, resEmb_pad]
      exact htr
    · rw [Fintype.sum_sum_type]
      simpa using hw

namespace LevelImpl

variable (I : LevelImpl) (m : ℕ)

@[simp] lemma pad_W : (I.pad m).W = I.W := rfl
@[simp] lemma pad_Dw : (I.pad m).Dw = I.Dw := rfl
@[simp] lemma pad_Prog : (I.pad m).Prog = I.Prog := rfl
lemma pad_Ev : (I.pad m).Ev = (I.Ev ⊕ Fin m) := rfl

lemma pad_sem (p : I.Prog) : (I.pad m).sem p = I.sem p := rfl

lemma pad_tcost (lz L : ℕ) : (I.pad m).tcost lz L = I.tcost lz L := rfl

lemma pad_wcost (lz L : ℕ) : (I.pad m).wcost lz L = I.wcost lz L := rfl

lemma pad_scost (lz L : ℕ) : (I.pad m).scost lz L = I.scost lz L := rfl

lemma pad_width_inl (e : I.Ev) : (I.pad m).width (.inl e) = I.width e := rfl

lemma pad_width_inr (j : Fin m) : (I.pad m).width (.inr j) = 0 := rfl

/-- The padded events carry no area. -/
lemma pad_area : (I.pad m).area = I.area := by
  unfold LevelImpl.area
  rw [show (∑ e : (I.pad m).Ev, (((I.pad m).width e : ℕ) : ℝ) ^ 2) =
      ∑ e : I.Ev ⊕ Fin m, ((padW I.width m e : ℕ) : ℝ) ^ 2 from rfl, Fintype.sum_sum_type]
  simp

/-- Zero coefficients stay zero. -/
lemma pad_coeff_zero {p : I.Prog} (hp : ∀ e, I.coeff p e = 0) (e : (I.pad m).Ev) :
    (I.pad m).coeff p e = 0 := by
  rcases e with e | j
  · exact hp e
  · rfl

/-- Events of a padded level, counted. -/
noncomputable def padEvEquiv {h : ℕ} (eq : I.Ev ≃ Fin h) {H : ℕ} (hH : h + m = H) :
    (I.pad m).Ev ≃ Fin H :=
  ((Equiv.sumCongr eq (Equiv.refl (Fin m))).trans finSumFinEquiv).trans (finCongr hH)

end LevelImpl

end Graded
