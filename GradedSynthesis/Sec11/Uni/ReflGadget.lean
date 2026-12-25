import GradedSynthesis.Sec11.Uni.LabelGadget
import GradedSynthesis.Semantics.Sign

/-!
# Reflection about the clean subspace, and the global sign

`ReflGadget.gadget t₀ rest` acts on the wires `Pp ⊕ Fin |rest|` (persistent wires and ladder
ancillas). It negates the tested wires `t₀ :: rest`, computes their conjunction with a Toffoli
ladder, applies `Z` to the last ancilla, and uncomputes. On inputs with clean ancillas it
multiplies the basis state `y` by `-1` exactly when every tested wire of `y` is `0`, i.e. it
implements `R = 1 - 2Π` for the projector `Π` onto that clean subspace.

`negGadget w` is the gate list `X, Z, X, Z` on one wire, which implements the scalar `-1`.
-/

open Matrix

namespace Graded

open Circ

namespace ReflGadget

variable {Pp : Type} [Fintype Pp] [DecidableEq Pp]

/-- The forward part: negate the tested wires, then run the AND-ladder into the ancillas. -/
def fwd (t₀ : Pp) (rest : List Pp) : List (Gate (Pp ⊕ Fin rest.length)) :=
  ((t₀ :: rest).map Sum.inl).map Gate.x ++
    andChain (Sum.inl t₀) (rest.map Sum.inl) ((List.finRange rest.length).map Sum.inr)

/-- The last ancilla. -/
def lastAnc (rest : List Pp) (hne : rest ≠ []) : Pp ⊕ Fin rest.length :=
  Sum.inr ⟨rest.length - 1, by
    have : 0 < rest.length := List.length_pos_iff.2 hne
    omega⟩

/-- The reflection gadget. -/
def gadget (t₀ : Pp) (rest : List Pp) (hne : rest ≠ []) : List (Gate (Pp ⊕ Fin rest.length)) :=
  fwd t₀ rest ++ [Gate.z (lastAnc rest hne)] ++ (fwd t₀ rest).reverse

/-- The logical reflection: `-1` on basis states whose tested wires are all `0`, `+1` otherwise. -/
noncomputable def reflOp (ts : List Pp) : Op Pp :=
  mono id fun y => if ts.all (fun w => !y w) then -1 else 1

lemma fwd_classical (t₀ : Pp) (rest : List Pp) : ∀ g ∈ fwd t₀ rest, Classical g := by
  intro g hg
  simp only [fwd, List.mem_append, List.mem_map] at hg
  rcases hg with ⟨w, -, rfl⟩ | hg
  · trivial
  · exact andChain_classical _ _ _ g hg

lemma fwd_apply_last (t₀ : Pp) (rest : List Pp) (hne : rest ≠ []) (hnd : (t₀ :: rest).Nodup)
    (y : Bits Pp) :
    listFn (fwd t₀ rest) (zeroExt Sum.inl y) (lastAnc rest hne) =
      (t₀ :: rest).all (fun w => !y w) := by
  set z := zeroExt (Sum.inl : Pp → Pp ⊕ Fin rest.length) y with hz
  have hzl : ∀ p, z (.inl p) = y p := fun p => zeroExt_apply_image Sum.inl_injective y p
  have hzr : ∀ j, z (.inr j) = false := fun j =>
    zeroExt_apply_of_not_mem y _ (by rintro ⟨a, ha⟩; cases ha)
  unfold fwd
  rw [listFn_append, Function.comp_apply]
  set zX := listFn (((t₀ :: rest).map Sum.inl).map Gate.x) z with hzX
  have hndX : ((t₀ :: rest).map (Sum.inl : Pp → Pp ⊕ Fin rest.length)).Nodup :=
    hnd.map Sum.inl_injective
  have hXl : ∀ p ∈ t₀ :: rest, zX (.inl p) = !(y p) := by
    intro p hp
    rw [hzX, LabelGadget.listFn_xList_mem _ hndX _ _ (List.mem_map_of_mem hp), hzl]
  have hXr : ∀ j, zX (.inr j) = false := by
    intro j
    rw [hzX, LabelGadget.listFn_xList_not_mem _ _ _ (by simp), hzr]
  set ws : List (Pp ⊕ Fin rest.length) := rest.map Sum.inl with hws_def
  set as : List (Pp ⊕ Fin rest.length) := (List.finRange rest.length).map Sum.inr with has_def
  have hlen : ws.length = as.length := by simp [hws_def, has_def]
  have hprev : (Sum.inl t₀ : Pp ⊕ Fin rest.length) ∉ as := by simp [has_def]
  have hws : ∀ w ∈ ws, w ∉ as := by
    intro w hw; simp only [hws_def, List.mem_map] at hw; obtain ⟨p, -, rfl⟩ := hw; simp [has_def]
  have has : as.Nodup := (List.nodup_finRange _).map Sum.inr_injective
  have hz0 : ∀ a ∈ as, zX a = false := by
    intro a ha; simp only [has_def, List.mem_map] at ha; obtain ⟨j, -, rfl⟩ := ha; exact hXr j
  have hpos : 0 < rest.length := List.length_pos_iff.2 hne
  have hj : rest.length - 1 < as.length := by simp [has_def]; omega
  have key := andChain_apply_ancilla (Sum.inl t₀) ws as hlen hprev hws has zX hz0
    (rest.length - 1) hj
  have hget : as.get ⟨rest.length - 1, hj⟩ = lastAnc rest hne := by
    simp [has_def, lastAnc]
  rw [hget] at key
  rw [key, hXl t₀ List.mem_cons_self]
  have htake : ws.take (rest.length - 1 + 1) = ws := by
    rw [Nat.sub_add_cancel hpos]; simp [hws_def]
  rw [htake, List.all_cons]
  congr 1
  rw [hws_def, List.all_map]
  apply all_congr_of_mem
  intro p hp
  exact hXl p (List.mem_cons_of_mem _ hp)

lemma gadget_listOp (t₀ : Pp) (rest : List Pp) (hne : rest ≠ []) :
    listOp (gadget t₀ rest hne) =
      mono id fun x => if listFn (fwd t₀ rest) x (lastAnc rest hne) then -1 else 1 := by
  unfold gadget
  have hdiag : Diag [Gate.z (lastAnc rest hne)] := by
    intro g hg; simp only [List.mem_singleton] at hg; subst hg; exact ⟨rfl, rfl⟩
  rw [listOp_compute_phase_uncompute _ _ (fwd_classical t₀ rest) hdiag]
  congr 1
  funext x
  simp [listPh, Gate.ph, phaseOn]

/-- The reflection gadget implements the reflection about the clean subspace of the tested
wires. -/
theorem gadget_implements (t₀ : Pp) (rest : List Pp) (hne : rest ≠ []) (hnd : (t₀ :: rest).Nodup) :
    Implements (ofList (gadget t₀ rest hne))
      (bemb (zeroExt (Sum.inl : Pp → Pp ⊕ Fin rest.length))) (reflOp (t₀ :: rest)) := by
  apply implements_of_recs (recs_ofList _)
  rw [gadget_listOp, reflOp]
  unfold bemb
  rw [mono_mul_mono, mono_mul_mono]
  congr 1
  funext y
  simp only [Function.comp_apply, id, mul_one, one_mul]
  rw [fwd_apply_last t₀ rest hne hnd y]

lemma tcount_gadget (t₀ : Pp) (rest : List Pp) (hne : rest ≠ []) :
    (ofList (gadget t₀ rest hne)).tcount ≤ 2 * (2 * rest.length + 1) + 1 := by
  rw [tcount_ofList]
  have hle : ∀ gs : List (Gate (Pp ⊕ Fin rest.length)), (gs.map Gate.cost).sum ≤ gs.length := by
    intro gs
    have : ∀ g : Gate (Pp ⊕ Fin rest.length), g.cost ≤ 1 := by
      intro g; cases g <;> simp [Gate.cost]
    calc (gs.map Gate.cost).sum ≤ (gs.map fun _ => 1).sum := List.sum_le_sum (fun g _ => this g)
      _ = gs.length := by simp
  refine (hle _).trans ?_
  have hf : (fwd t₀ rest).length = 2 * rest.length + 1 := by
    simp [fwd, length_andChain _ _ _ (by simp : (rest.map (Sum.inl : Pp → Pp ⊕ Fin rest.length)).length
      = ((List.finRange rest.length).map (Sum.inr : Fin rest.length → Pp ⊕ Fin rest.length)).length)]
    ring
  simp only [gadget, List.length_append, List.length_reverse, List.length_singleton, hf]
  omega

/-- The reflection operator is diagonal with entries `±1`, hence a unitary involution. -/
lemma reflOp_conjTranspose (ts : List Pp) : (reflOp ts)ᴴ = reflOp ts := by
  ext x y
  simp only [reflOp, conjTranspose_apply, mono_apply, id]
  by_cases h : x = y
  · subst h; split_ifs <;> simp
  · simp [h, Ne.symm h]

end ReflGadget

end Graded
