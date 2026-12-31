import GradedSynthesis.Phys.Family
import GradedSynthesis.Phys.CallCore

/-!
# The selected family for an arbitrary event type (Proposition 7.6, root part)

The construction of `Phys/Family.lean` for a resource layout `ResLayoutG T Ev w` over an arbitrary
finite event type (the root level of the tower has events `Fin |cs| × (Fin 3 × Ev')`): Bell pairs
and one grid (Eq. (220) of the paper) per root event, acting on the output halves, prepare the
coherently selected root resources (`prep_spec`); the consumption circuit then executes the selected
program (`famCirc_implements`). Cost: `Σ_e 2 (2^{⌈L/2⌉} + 2^{⌊L/2⌋}) (1 + w_e)` for the grids
(`tcount_famCirc`), and their temporaries (`card_GT`).

Section, lemma and equation numbers in this module refer to the paper; the construction with a
cubic amplification step is described in docs/CUBIC_CONSTRUCTION.md.
-/

open Matrix
open scoped Matrix.Norms.L2Operator

namespace Graded

namespace FamilyG

open FamilyBuild

variable {D : Type} [Fintype D] [DecidableEq D] {L wk : ℕ} {T : Type} [Fintype T]
  [DecidableEq T] {Ev : Type} [Fintype Ev] [DecidableEq Ev] {w : Ev → ℕ}

/-- Temporary wires of the root grids. -/
abbrev GT (L : ℕ) (w : Ev → ℕ) := Σ e : Ev, GridW ((L + 1) / 2) (L / 2) (w e)

/-- All wires. -/
abbrev Big (D : Type) (L wk : ℕ) (T : Type) (w : Ev → ℕ) := Pers D L wk ⊕ (T ⊕ GT L w)

lemma O_injective (lay : ResLayoutG T Ev w) (e : Ev) : Function.Injective (lay.O e) := by
  intro i j h
  exact eq_of_heq (lay.O_inj h).2

/-- The wire map of the grid for root event `e`. -/
def gmap (D : Type) (L wk : ℕ) (lay : ResLayoutG T Ev w) (e : Ev) :
    GridW ((L + 1) / 2) (L / 2) (w e) → Big D L wk T w
  | .lr i => Sum.inl (Sum.inl (rowW L i))
  | .lc j => Sum.inl (Sum.inl (colW L j))
  | .pa k => Sum.inr (Sum.inl (lay.O e (Fin.castAdd (w e) k)))
  | .pb k => Sum.inr (Sum.inl (lay.O e (Fin.natAdd (w e) k)))
  | g => Sum.inr (Sum.inr ⟨e, g⟩)

lemma gmap_injective (lay : ResLayoutG T Ev w) (e : Ev) :
    Function.Injective (gmap D L wk lay e) := by
  have hO := O_injective lay e
  have hca : ∀ a b : Fin (w e), (Fin.castAdd (w e) a : Fin (w e + w e)) ≠ Fin.natAdd (w e) b := by
    intro a b h
    have := congrArg Fin.val h
    simp only [Fin.val_castAdd, Fin.val_natAdd] at this
    have := a.isLt
    omega
  intro g g' h
  cases g <;> cases g' <;> simp only [gmap, Sum.inl.injEq, Sum.inr.injEq, reduceCtorEq,
    Sigma.mk.inj_iff, heq_eq_eq, true_and, GridW.lr.injEq, GridW.lc.injEq, GridW.pa.injEq,
    GridW.pb.injEq, GridW.er.injEq, GridW.ec.injEq, GridW.ba.injEq, GridW.bb.injEq] at h ⊢
  all_goals first
    | exact rowW_injective L h
    | exact colW_injective L h
    | exact rowW_ne_colW L _ _ h
    | exact rowW_ne_colW L _ _ h.symm
    | exact Fin.castAdd_injective _ _ (hO h)
    | exact Fin.natAdd_injective _ _ (hO h)
    | exact hca _ _ (hO h)
    | exact hca _ _ (hO h).symm
    | exact h

/-- The embedding of the consumption circuit's wires. -/
def emb (D : Type) (L wk : ℕ) (T : Type) (w : Ev → ℕ) : Pers D L wk ⊕ T → Big D L wk T w :=
  Sum.map id Sum.inl

lemma emb_injective : Function.Injective (emb D L wk T w) :=
  Sum.map_injective.2 ⟨Function.injective_id, Sum.inl_injective⟩

/-- The grids of all root events. -/
noncomputable def gridGates (lay : ResLayoutG T Ev w)
    (F : Bits (Fin L) → ∀ e, Matrix (Fin (w e)) (Fin (w e)) (ZMod 2)) :
    List (Gate (Big D L wk T w)) :=
  (Finset.univ.toList : List Ev).flatMap fun e =>
    (Circ.grid fun r c => F (joinLab r c) e).map (Gate.map (gmap D L wk lay e))

/-- Resource preparation: Bell pairs, then the grids. -/
noncomputable def prep (lay : ResLayoutG T Ev w)
    (F : Bits (Fin L) → ∀ e, Matrix (Fin (w e)) (Fin (w e)) (ZMod 2)) :
    List (Gate (Big D L wk T w)) :=
  (lay.bellGates (P := Pers D L wk)).map (Gate.map (emb D L wk T w)) ++ gridGates lay F

/-- The selected-module phase on the big wires. -/
noncomputable def phaseBig (lay : ResLayoutG T Ev w)
    (F : Bits (Fin L) → ∀ e, Matrix (Fin (w e)) (Fin (w e)) (ZMod 2)) (z : Bits (Big D L wk T w)) :
    ZMod 2 :=
  ∑ e, Circ.zbil (F (z ∘ Sum.inl ∘ Sum.inl) e) (z ∘ emb D L wk T w ∘ lay.portA (P := Pers D L wk) e)
    (z ∘ emb D L wk T w ∘ lay.portB (P := Pers D L wk) e)

/-- Inputs whose grid temporaries are clean. -/
def GClean (z : Bits (Big D L wk T w)) : Prop := ∀ g : GT L w, z (Sum.inr (Sum.inr g)) = false

lemma gclean_gmap (lay : ResLayoutG T Ev w) (e : Ev) (z : Bits (Big D L wk T w))
    (hz : GClean z) : GridW.Clean (z ∘ gmap D L wk lay e) :=
  ⟨fun i => hz _, fun j => hz _, fun i k => hz _, fun j l => hz _⟩

open Classical in
/-- One root grid acts as its selected module on inputs with clean grid temporaries. -/
lemma grid_event (lay : ResLayoutG T Ev w)
    (F : Bits (Fin L) → ∀ e, Matrix (Fin (w e)) (Fin (w e)) (ZMod 2)) (e : Ev) {K : Type*}
    (Y : Matrix (Bits (Big D L wk T w)) K ℂ) (hY : ∀ z k, Y z k ≠ 0 → GClean z) :
    Circ.listOp ((Circ.grid fun r c => F (joinLab r c) e).map (Gate.map (gmap D L wk lay e))) * Y =
      mono id (fun z => sgn (Circ.zbil (F (z ∘ Sum.inl ∘ Sum.inl) e)
        (z ∘ emb D L wk T w ∘ lay.portA (P := Pers D L wk) e)
        (z ∘ emb D L wk T w ∘ lay.portB (P := Pers D L wk) e))) * Y := by
  rw [Circ.listOp_map (gmap_injective lay e)]
  set Fe : Bits (Fin ((L + 1) / 2)) → Bits (Fin (L / 2)) → Matrix (Fin (w e)) (Fin (w e)) (ZMod 2) :=
    fun r c => F (joinLab r c) e with hFe
  have hclean : Circ.listOp (Circ.grid Fe) * mono id (fun u => if GridW.Clean u then 1 else 0) =
      (mono id fun u => sgn (Circ.zbil (Fe (u ∘ GridW.lr) (u ∘ GridW.lc)) (u ∘ GridW.pa)
        (u ∘ GridW.pb))) * mono id (fun u => if GridW.Clean u then 1 else 0) := by
    apply Circ.listOp_grid_mul
    intro u u' hu
    simp only [mono_apply, id] at hu
    by_cases h1 : u = u'
    · subst h1
      by_contra h2
      simp [h2] at hu
    · simp [h1] at hu
  rw [liftOp_mul_of_clean (gmap_injective lay e) GridW.Clean hclean Y
    (fun z k hzk => gclean_gmap lay e z (hY z k hzk)), liftOp_mono_id' (gmap_injective lay e)]
  congr 2
  funext z
  have h1 : (z ∘ gmap D L wk lay e) ∘ GridW.lr = (z ∘ Sum.inl ∘ Sum.inl) ∘ rowW L := rfl
  have h2 : (z ∘ gmap D L wk lay e) ∘ GridW.lc = (z ∘ Sum.inl ∘ Sum.inl) ∘ colW L := rfl
  simp only [hFe]
  rw [h1, h2, joinLab_comp]
  rfl

lemma gclean_of_bemb {K : Type*} (X : Matrix (Bits (Pers D L wk ⊕ T)) K ℂ) :
    ∀ z k, (bemb (zeroExt (emb D L wk T w)) * X) z k ≠ 0 → GClean z := by
  intro z k hz g
  rw [bemb_mul_apply] at hz
  by_contra hg
  apply hz
  apply Finset.sum_eq_zero
  intro y _
  rw [if_neg]
  rintro rfl
  apply hg
  rw [zeroExt_apply_of_not_mem]
  rintro ⟨a, ha⟩
  rcases a with p | t <;> simp [emb] at ha

lemma gclean_mono_id {K : Type*} (θ : Bits (Big D L wk T w) → ℂ)
    (Y : Matrix (Bits (Big D L wk T w)) K ℂ) (hY : ∀ z k, Y z k ≠ 0 → GClean z) :
    ∀ z k, (mono id θ * Y) z k ≠ 0 → GClean z := by
  intro z k hz
  simp only [mono_id_eq_diagonal, Matrix.diagonal_mul] at hz
  exact hY z k (right_ne_zero_of_mul hz)

/-- All root grids together. -/
lemma gridGates_spec (lay : ResLayoutG T Ev w)
    (F : Bits (Fin L) → ∀ e, Matrix (Fin (w e)) (Fin (w e)) (ZMod 2)) {K : Type*}
    (Y : Matrix (Bits (Big D L wk T w)) K ℂ) (hY : ∀ z k, Y z k ≠ 0 → GClean z) :
    Circ.listOp (gridGates (D := D) (wk := wk) lay F) * Y =
      mono id (fun z => sgn (phaseBig lay F z)) * Y := by
  have key : ∀ (l : List Ev) (Y : Matrix (Bits (Big D L wk T w)) K ℂ),
      (∀ z k, Y z k ≠ 0 → GClean z) →
      Circ.listOp (l.flatMap fun e =>
        (Circ.grid fun r c => F (joinLab r c) e).map (Gate.map (gmap D L wk lay e))) * Y =
      mono id (fun z => sgn ((l.map fun e => Circ.zbil (F (z ∘ Sum.inl ∘ Sum.inl) e)
        (z ∘ emb D L wk T w ∘ lay.portA (P := Pers D L wk) e)
        (z ∘ emb D L wk T w ∘ lay.portB (P := Pers D L wk) e)).sum)) * Y := by
    intro l
    induction l with
    | nil =>
      intro Y _
      simp only [List.flatMap_nil, Circ.listOp, List.map_nil, List.sum_nil, sgn_zero]
      rw [mono_id_one]
    | cons e l ih =>
      intro Y hY
      rw [List.flatMap_cons, Circ.listOp_append, Matrix.mul_assoc, grid_event lay F e Y hY,
        ih _ (gclean_mono_id _ Y hY), ← Matrix.mul_assoc, mono_mul_mono]
      congr 1
      apply mono_congr
      · intro z
        simp only [id, List.map_cons, List.sum_cons, sgn_add]
        ring
      · intro _ _; rfl
  rw [gridGates, key _ Y hY]
  congr 2
  funext z
  rw [phaseBig, Finset.sum_map_toList]

/-- The clean embedding of all wires factors through the consumption wires. -/
lemma cleanBig_eq :
    cleanEmb (Pers D L wk) (T ⊕ GT L w) =
      bemb (zeroExt (emb D L wk T w)) * cleanEmb (Pers D L wk) T := by
  rw [cleanEmb_eq, cleanEmb_eq, bemb_mul_bemb]
  congr 1
  funext x
  rw [Function.comp_apply, zeroExt_zeroExt emb_injective Sum.inl_injective]
  rfl

/-- **Resource preparation.** Bell pairs and one grid per root event prepare the coherently
selected root resources. -/
theorem prep_spec (lay : ResLayoutG T Ev w)
    (F : Bits (Fin L) → ∀ e, Matrix (Fin (w e)) (Fin (w e)) (ZMod 2)) :
    Circ.listOp (prep (D := D) (wk := wk) lay F) * cleanEmb (Pers D L wk) (T ⊕ GT L w) =
      bemb (zeroExt (emb D L wk T w)) * lay.resEmb Sum.inl F := by
  rw [prep, Circ.listOp_append, Circ.listOp_map emb_injective, cleanBig_eq, Matrix.mul_assoc,
    ← Matrix.mul_assoc (liftOp _ _), liftOp_mul_bemb_zeroExt emb_injective, Matrix.mul_assoc,
    gridGates_spec lay F _ (gclean_of_bemb _), ← Matrix.mul_assoc, mono_id_mul_bemb,
    Matrix.mul_assoc]
  congr 1
  unfold ResLayoutG.resEmb
  rw [Matrix.mul_assoc]
  congr 1
  unfold ResLayoutG.selMod
  congr 1
  funext y
  simp only [Function.comp_apply, phaseBig]
  congr 1
  apply Finset.sum_congr rfl
  intro e _
  have h1 : zeroExt (emb D L wk T w) y ∘ emb D L wk T w = y := zeroExt_comp emb_injective y
  have h2 : zeroExt (emb D L wk T w) y ∘ Sum.inl ∘ Sum.inl = y ∘ Sum.inl ∘ Sum.inl := by
    funext i
    exact zeroExt_apply_image emb_injective y (Sum.inl (Sum.inl i))
  have h3 : ∀ p : Fin (w e) → Pers D L wk ⊕ T,
      zeroExt (emb D L wk T w) y ∘ emb D L wk T w ∘ p = y ∘ p := by
    intro p; rw [← Function.comp_assoc, h1]
  have h2' : (zeroExt (emb D L wk T w) y ∘ Sum.inl) ∘ Sum.inl = y ∘ Sum.inl ∘ Sum.inl := h2
  rw [h3, h3, h2]

lemma cost_bellGates (lay : ResLayoutG T Ev w) :
    (((lay.bellGates (P := Pers D L wk)).map (Gate.map (emb D L wk T w))).map Gate.cost).sum
      = 0 := by
  apply List.sum_eq_zero
  intro c hc
  simp only [List.map_map, List.mem_map, Function.comp_apply, Gate.cost_map] at hc
  obtain ⟨g, hg, rfl⟩ := hc
  simp only [ResLayoutG.bellGates, List.mem_flatMap, List.mem_append, Circ.hReg, Circ.cxReg,
    List.mem_map] at hg
  obtain ⟨e, -, hg⟩ := hg
  rcases hg with hg | ⟨p, -, rfl⟩
  · unfold Circ.hLayer at hg
    simp only [List.mem_map] at hg
    obtain ⟨_, _, rfl⟩ := hg
    rfl
  · rfl

lemma cost_gridGates (lay : ResLayoutG T Ev w)
    (F : Bits (Fin L) → ∀ e, Matrix (Fin (w e)) (Fin (w e)) (ZMod 2)) :
    ((gridGates (D := D) (wk := wk) lay F).map Gate.cost).sum ≤
      ∑ e, 2 * (2 ^ ((L + 1) / 2) + 2 ^ (L / 2)) * (1 + w e) := by
  unfold gridGates
  rw [Circ.sum_map_flatMap, ← Finset.sum_map_toList]
  apply List.sum_le_sum
  intro e _
  rw [List.map_map]
  have hc : (Gate.cost ∘ Gate.map (gmap D L wk lay e)) = Gate.cost := funext (Gate.cost_map _)
  rw [hc, Circ.cost_grid]
  have h1 : 2 ^ ((L + 1) / 2) - 1 ≤ 2 ^ ((L + 1) / 2) := Nat.sub_le _ 1
  have h2 : 2 ^ (L / 2) - 1 ≤ 2 ^ (L / 2) := Nat.sub_le _ 1
  calc 2 * (2 ^ ((L + 1) / 2) - 1 + (2 ^ (L / 2) - 1) +
        (2 ^ ((L + 1) / 2) * w e + 2 ^ (L / 2) * w e))
      ≤ 2 * (2 ^ ((L + 1) / 2) + 2 ^ (L / 2) +
        (2 ^ ((L + 1) / 2) * w e + 2 ^ (L / 2) * w e)) := by gcongr
    _ = 2 * (2 ^ ((L + 1) / 2) + 2 ^ (L / 2)) * (1 + w e) := by ring

lemma card_GT : Fintype.card (GT L w) ≤
    ∑ e, (L + 2 * w e + (2 ^ ((L + 1) / 2) + 2 ^ (L / 2)) * (1 + w e)) := by
  rw [Fintype.card_sigma]
  apply Finset.sum_le_sum
  intro e _
  rw [GridW.card_eq]
  have := split L
  nlinarith

/-- Relabelling of all temporaries onto `Fin t`. -/
noncomputable def relab (D : Type) (L wk : ℕ) (T : Type) [Fintype T] (w : Ev → ℕ) :
    Big D L wk T w → Pers D L wk ⊕ Fin (Fintype.card (T ⊕ GT L w)) :=
  Sum.map id (Fintype.equivFin (T ⊕ GT L w))

lemma relab_compat :
    WireCompat (relab D L wk T w) Sum.inl Sum.inl id where
  inj_f := Sum.map_injective.2 ⟨Function.injective_id, (Fintype.equivFin _).injective⟩
  inj_i₁ := Sum.inl_injective
  inj_i₂ := Sum.inl_injective
  inj_h := Function.injective_id
  comm := fun _ => rfl
  temp := by
    intro x hx
    rcases x with p | τ
    · exact absurd ⟨p, rfl⟩ hx
    · rintro ⟨q, hq⟩; cases hq

/-- The full family circuit for one mode. -/
noncomputable def famCirc (lay : ResLayoutG T Ev w)
    (F : Bits (Fin L) → ∀ e, Matrix (Fin (w e)) (Fin (w e)) (ZMod 2))
    (c : Circ (Pers D L wk ⊕ T)) : Circ (Pers D L wk ⊕ Fin (Fintype.card (T ⊕ GT L w))) :=
  ((Circ.ofList (prep (D := D) (wk := wk) lay F)).seq (c.map (emb D L wk T w))).map
    (relab D L wk T w)

/-- **The family circuit implements the selected program.** -/
theorem famCirc_implements (lay : ResLayoutG T Ev w)
    (F : Bits (Fin L) → ∀ e, Matrix (Fin (w e)) (Fin (w e)) (ZMod 2))
    {c : Circ (Pers D L wk ⊕ T)} {V : Op (Pers D L wk)}
    (hc : Transfers c (lay.resEmb Sum.inl F) (cleanEmb (Pers D L wk) T) V) :
    Implements (famCirc lay F c) (cleanEmb (Pers D L wk) (Fin (Fintype.card (T ⊕ GT L w)))) V := by
  have hprep : Transfers (Circ.ofList (prep (D := D) (wk := wk) lay F))
      (cleanEmb (Pers D L wk) (T ⊕ GT L w))
      (bemb (zeroExt (emb D L wk T w)) * lay.resEmb Sum.inl F) 1 := by
    apply transfers_ofList
    rw [Matrix.mul_one]; exact prep_spec lay F
  have h2 := Transfers.map (emb_injective (D := D) (L := L) (wk := wk) (T := T) (w := w)) hc
  rw [← cleanBig_eq] at h2
  have h3 := Transfers.seq hprep h2
  rw [Matrix.mul_one, cleanEmb_eq] at h3
  have h4 := Implements.map relab_compat h3
  rw [liftOp_id] at h4
  rw [cleanEmb_eq]
  exact h4

lemma tcount_famCirc (lay : ResLayoutG T Ev w)
    (F : Bits (Fin L) → ∀ e, Matrix (Fin (w e)) (Fin (w e)) (ZMod 2))
    (c : Circ (Pers D L wk ⊕ T)) :
    (famCirc lay F c).tcount ≤
      (∑ e, 2 * (2 ^ ((L + 1) / 2) + 2 ^ (L / 2)) * (1 + w e)) + c.tcount := by
  unfold famCirc
  rw [Circ.tcount_map, Circ.tcount_seq, Circ.tcount_map, Circ.tcount_ofList, prep,
    List.map_append, List.sum_append, cost_bellGates, zero_add]
  have := cost_gridGates (D := D) (wk := wk) lay F
  omega

end FamilyG

end Graded
