import GradedSynthesis.Phys.LabelFn

/-!
# Converting resource layouts: event reindexing, width casts, `ResLayout`

The layout `ResLayout T H w` in `Phys/Template.lean` uses events `Fin H`, with
Bell preparation in the order of `List.finRange H`; a `LevelImpl` uses `ResLayoutG T Ev w` on an
arbitrary event type, in the order of `Finset.univ.toList`. This file transports a layout along
an equivalence of events whose widths agree only propositionally (`ResLayoutG.reidx`, with the
coefficient matrices transported by `Fin.cast`), and converts a layout on `Fin H` into a
`ResLayout` (`ResLayoutG.toRL`). The resource inputs are unchanged (`resEmb_reidx`,
`resEmb_toRL`): Bell blocks of different events commute.
-/

open Matrix

namespace Graded

/-! ### Casts of register gates and bilinear forms -/

lemma Circ.hReg_cast {ι : Type*} {m m' : ℕ} (h : m' = m) (r : Fin m → ι) :
    Circ.hReg (r ∘ Fin.cast h) = Circ.hReg r := by
  subst h; rfl

lemma Circ.cxReg_cast {ι : Type*} {m m' : ℕ} (h : m' = m) (c t : Fin m → ι) :
    Circ.cxReg (c ∘ Fin.cast h) (t ∘ Fin.cast h) = Circ.cxReg c t := by
  subst h; rfl

lemma Circ.zbil_cast {n n' : ℕ} (h : n' = n) (M : Matrix (Fin n) (Fin n) (ZMod 2))
    (x y : Bits (Fin n)) :
    Circ.zbil (M.submatrix (Fin.cast h) (Fin.cast h)) (x ∘ Fin.cast h) (y ∘ Fin.cast h) =
      Circ.zbil M x y := by
  subst h; rfl

namespace ResLayoutG

variable {P : Type*} [Fintype P] [DecidableEq P] {T : Type*} [Fintype T] [DecidableEq T]
  {Ev : Type*} [Fintype Ev] [DecidableEq Ev] {w : Ev → ℕ}

/-! ### Bell preparation in any order -/

/-- The Bell block of one event on `P ⊕ T`. -/
def blockP (lay : ResLayoutG T Ev w) (e : Ev) : List (Gate (P ⊕ T)) :=
  Circ.hReg (fun i => Sum.inr (lay.R e i)) ++
    Circ.cxReg (fun i => Sum.inr (lay.R e i)) (fun i => Sum.inr (lay.O e i))

lemma blockP_eq (lay : ResLayoutG T Ev w) (e : Ev) :
    lay.blockP (P := P) e = (lay.blockT e).map (Gate.map Sum.inr) := by
  unfold blockP blockT
  rw [List.map_append, hReg_map, cxReg_map]
  rfl

lemma blockP_comm (lay : ResLayoutG T Ev w) {e e' : Ev} (hee : e ≠ e') :
    Circ.listOp (lay.blockP (P := P) e) * Circ.listOp (lay.blockP (P := P) e') =
      Circ.listOp (lay.blockP (P := P) e') * Circ.listOp (lay.blockP (P := P) e) := by
  rw [blockP_eq, blockP_eq, Circ.listOp_map Sum.inr_injective, Circ.listOp_map Sum.inr_injective,
    ← liftOp_mul Sum.inr_injective, ← liftOp_mul Sum.inr_injective, lay.blockT_comm hee]

lemma bellGates_eq_flatMap (lay : ResLayoutG T Ev w) :
    lay.bellGates (P := P) = (Finset.univ.toList : List Ev).flatMap lay.blockP := rfl

/-- Bell preparation in the order of any permutation of the events. -/
lemma listOp_flatMap_blockP (lay : ResLayoutG T Ev w) {l : List Ev}
    (hl : l.Perm (Finset.univ.toList : List Ev)) :
    Circ.listOp (l.flatMap (lay.blockP (P := P))) = Circ.listOp (lay.bellGates (P := P)) := by
  rw [bellGates_eq_flatMap]
  exact listOp_flatMap_perm _ (fun a b h => lay.blockP_comm h) hl

/-! ### Reindexing events -/

variable {Ev' : Type*} [Fintype Ev'] [DecidableEq Ev'] {w' : Ev' → ℕ}

lemma two_cast {w' : Ev' → ℕ} {e : Ev' ≃ Ev} (hw : ∀ f, w' f = w (e f)) (f : Ev') :
    w' f + w' f = w (e f) + w (e f) := by rw [hw]

/-- Transport of a layout along an equivalence of events whose widths agree. -/
def reidx (lay : ResLayoutG T Ev w) (e : Ev' ≃ Ev) (w' : Ev' → ℕ) (hw : ∀ f, w' f = w (e f)) :
    ResLayoutG T Ev' w' where
  R f i := lay.R (e f) (Fin.cast (two_cast hw f) i)
  O f i := lay.O (e f) (Fin.cast (two_cast hw f) i)
  inj := by
    have key : ∀ (f f' : Ev') (i : Fin (w' f + w' f)) (i' : Fin (w' f' + w' f')),
        (⟨e f, Fin.cast (two_cast hw f) i⟩ : Σ e, Fin (w e + w e)) =
          ⟨e f', Fin.cast (two_cast hw f') i'⟩ →
        (⟨f, i⟩ : Σ f, Fin (w' f + w' f)) = ⟨f', i'⟩ := by
      intro f f' i i' h
      have h1 : f = f' := e.injective (congrArg Sigma.fst h)
      subst h1
      have h2 := eq_of_heq (Sigma.mk.inj_iff.1 h).2
      rw [Fin.cast_inj] at h2
      rw [h2]
    rintro (⟨f, i⟩ | ⟨f, i⟩) (⟨f', i'⟩ | ⟨f', i'⟩) h <;>
      simp only [Sum.elim_inl, Sum.elim_inr] at h
    · exact congrArg Sum.inl (key f f' i i' (lay.R_inj' h))
    · exact absurd h (lay.R_ne_O' _ _ _ _)
    · exact absurd h.symm (lay.R_ne_O' _ _ _ _)
    · exact congrArg Sum.inr (key f f' i i' (lay.O_inj' h))

/-- The transported coefficient family. -/
def castF {Lw : Type*} (e : Ev' ≃ Ev) (hw : ∀ f, w' f = w (e f))
    (F : Bits Lw → ∀ e, Matrix (Fin (w e)) (Fin (w e)) (ZMod 2)) (x : Bits Lw) (f : Ev') :
    Matrix (Fin (w' f)) (Fin (w' f)) (ZMod 2) :=
  (F x (e f)).submatrix (Fin.cast (hw f)) (Fin.cast (hw f))

lemma castAdd_cast {a a' : ℕ} (h : a' = a) (i : Fin a') :
    Fin.cast (by rw [h]) (Fin.castAdd a' i) = Fin.castAdd a (Fin.cast h i) := by
  subst h; rfl

lemma natAdd_cast {a a' : ℕ} (h : a' = a) (i : Fin a') :
    Fin.cast (by rw [h]) (Fin.natAdd a' i) = Fin.natAdd a (Fin.cast h i) := by
  subst h; rfl

lemma blockP_reidx (lay : ResLayoutG T Ev w) (e : Ev' ≃ Ev) (hw : ∀ f, w' f = w (e f))
    (f : Ev') : (lay.reidx e w' hw).blockP (P := P) f = lay.blockP (P := P) (e f) := by
  unfold blockP
  have h1 := Circ.hReg_cast (two_cast hw f) (fun j => (Sum.inr (lay.R (e f) j) : P ⊕ T))
  have h2 := Circ.cxReg_cast (two_cast hw f) (fun j => (Sum.inr (lay.R (e f) j) : P ⊕ T))
    (fun j => Sum.inr (lay.O (e f) j))
  exact congrArg₂ (· ++ ·) h1 h2

lemma perm_map_toList (e : Ev' ≃ Ev) :
    ((Finset.univ.toList : List Ev').map e).Perm (Finset.univ.toList : List Ev) := by
  rw [List.perm_ext_iff_of_nodup ((Finset.nodup_toList _).map e.injective)
    (Finset.nodup_toList _)]
  intro x
  simp only [List.mem_map, Finset.mem_toList, Finset.mem_univ, true_and, iff_true]
  exact ⟨e.symm x, e.apply_symm_apply x⟩

/-- **Reindexing does not change the resource input.** -/
lemma resEmb_reidx {Lw : Type*} (lay : ResLayoutG T Ev w) (e : Ev' ≃ Ev)
    (hw : ∀ f, w' f = w (e f)) (lab : Lw → P)
    (F : Bits Lw → ∀ e, Matrix (Fin (w e)) (Fin (w e)) (ZMod 2)) :
    (lay.reidx e w' hw).resEmb lab (castF e hw F) = lay.resEmb lab F := by
  unfold resEmb
  congr 2
  · -- the selected modules
    unfold selMod
    congr 1
    funext z
    congr 1
    rw [← Equiv.sum_comp e]
    refine Finset.sum_congr rfl fun f _ => ?_
    have hA : (z ∘ (lay.reidx e w' hw).portA (P := P) f) =
        (z ∘ lay.portA (P := P) (e f)) ∘ Fin.cast (hw f) := by
      funext i
      simp only [Function.comp_apply, portA, reidx]
      rw [castAdd_cast (hw f)]
    have hB : (z ∘ (lay.reidx e w' hw).portB (P := P) f) =
        (z ∘ lay.portB (P := P) (e f)) ∘ Fin.cast (hw f) := by
      funext i
      simp only [Function.comp_apply, portB, reidx]
      rw [natAdd_cast (hw f)]
    rw [hA, hB]
    exact Circ.zbil_cast (hw f) _ _ _
  · -- the Bell preparation
    rw [bellGates_eq_flatMap, bellGates_eq_flatMap]
    have : (Finset.univ.toList : List Ev').flatMap ((lay.reidx e w' hw).blockP (P := P)) =
        ((Finset.univ.toList : List Ev').map e).flatMap (lay.blockP (P := P)) := by
      rw [List.flatMap_map]
      congr 1
      funext f
      exact blockP_reidx lay e hw f
    rw [this, listOp_flatMap_blockP lay (perm_map_toList e), bellGates_eq_flatMap]

/-! ### Layouts on `Fin H` as `ResLayout` -/

variable {H : ℕ} {wH : Fin H → ℕ}

/-- A layout on `Fin H` as a `ResLayout`. -/
def toRL (lay : ResLayoutG T (Fin H) wH) : ResLayout T H wH where
  R := lay.R
  O := lay.O
  inj := lay.inj

lemma perm_finRange (H : ℕ) : (List.finRange H).Perm (Finset.univ.toList : List (Fin H)) := by
  rw [List.perm_ext_iff_of_nodup (List.nodup_finRange H) (Finset.nodup_toList _)]
  intro x
  simp

/-- **`ResLayout` and `ResLayoutG` resource inputs agree.** -/
lemma resEmb_toRL {L : ℕ} (lay : ResLayoutG T (Fin H) wH) (lab : Fin L → P)
    (F : Bits (Fin L) → ∀ e, Matrix (Fin (wH e)) (Fin (wH e)) (ZMod 2)) :
    lay.toRL.resEmb lab F = lay.resEmb lab F := by
  unfold ResLayout.resEmb resEmb
  congr 2
  have : lay.toRL.bellGates (P := P) = (List.finRange H).flatMap (lay.blockP (P := P)) := rfl
  rw [this, listOp_flatMap_blockP lay (perm_finRange H)]

end ResLayoutG

end Graded
