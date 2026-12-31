import GradedSynthesis.Precision.BatchTree
import GradedSynthesis.Bank.Route
import GradedSynthesis.Micro.LeafCirc

/-!
# Moving registers by CNOT gates

The circuit of Proposition E.1 applies the selection circuits of Proposition 3.1 to groups of
programs. Here we prepare the wires for one group at a time by moving registers.

* `moveG c t`: the CNOT gates that move the bits on the wires `c j` to the clean wires `t j`;
* `listOp_moveG_mul_bemb`: on states with clean temporaries, `moveG c t` replaces one placement
  of the persistent wires by another;
* `implements_place`: a circuit relabelled along an injective map implements the same operator on
  the image of its persistent wires;
* `implements_conj`: conjugation of an implementation by classical gates that change the
  placement of the persistent wires.
-/

open Matrix

namespace Graded.Paper.HighPrecisionMachine

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The gates that move the bit on each wire `c j` to the clean wire `t j`: copy every bit, then
erase the originals. -/
def moveG {m : ℕ} (c t : Fin m → ι) : List (Gate ι) :=
  (List.finRange m).map (fun j => Gate.cnot (c j) (t j)) ++
    (List.finRange m).map (fun j => Gate.cnot (t j) (c j))

omit [Fintype ι] [DecidableEq ι] in
lemma length_moveG {m : ℕ} (c t : Fin m → ι) : (moveG c t).length = 2 * m := by
  simp [moveG]
  ring

omit [Fintype ι] [DecidableEq ι] in
lemma moveG_classical {m : ℕ} (c t : Fin m → ι) : ∀ g ∈ moveG c t, Circ.Classical g := by
  intro g hg
  simp only [moveG, List.mem_append, List.mem_map] at hg
  rcases hg with ⟨j, _, rfl⟩ | ⟨j, _, rfl⟩ <;> exact trivial

omit [Fintype ι] [DecidableEq ι] in
lemma moveG_tof {m : ℕ} (c t : Fin m → ι) : ∀ g ∈ moveG c t, g.tof = 0 := by
  intro g hg
  simp only [moveG, List.mem_append, List.mem_map] at hg
  rcases hg with ⟨j, _, rfl⟩ | ⟨j, _, rfl⟩ <;> rfl

omit [Fintype ι] [DecidableEq ι] in
lemma moveG_elem {m : ℕ} {c t : Fin m → ι} (h : ∀ i j, c i ≠ t j) :
    ∀ g ∈ moveG c t, g.Elem := by
  intro g hg
  simp only [moveG, List.mem_append, List.mem_map] at hg
  rcases hg with ⟨j, _, rfl⟩ | ⟨j, _, rfl⟩
  · simpa [Gate.Elem] using h j j
  · simpa [Gate.Elem] using (h j j).symm

/-- One layer of CNOT gates from the wires `c j` to the wires `t j`. -/
private lemma listFn_layer {m : ℕ} (c t : Fin m → ι) (hct : ∀ i j, c i ≠ t j) (z : Bits ι)
    (v : ι) :
    Circ.listFn ((List.finRange m).map fun j => Gate.cnot (c j) (t j)) z v =
      xor (z v) (Bank.cnotVal ((List.finRange m).map fun j => (c j, t j)) z v) := by
  have h := Bank.listFn_cnotLayer ((List.finRange m).map fun j => (c j, t j)) (by
    intro g hg g' hg'
    simp only [List.mem_map] at hg hg'
    obtain ⟨i, _, rfl⟩ := hg
    obtain ⟨j, _, rfl⟩ := hg'
    exact hct i j) z v
  rwa [List.map_map] at h

/-- The move gates replace the placement `f` of the persistent wires by the placement `f'`. -/
lemma listFn_moveG {m : ℕ} {c t : Fin m → ι} (hc : Function.Injective c)
    (ht : Function.Injective t) (hct : ∀ i j, c i ≠ t j) {z : Bits ι}
    (hz : ∀ j, z (t j) = false) (v : ι) :
    Circ.listFn (moveG c t) z v =
      if h : ∃ j, t j = v then z (c h.choose) else if ∃ j, c j = v then false else z v := by
  classical
  rw [moveG, Circ.listFn_append, Function.comp_apply, listFn_layer t c fun i j => (hct j i).symm]
  set z₁ := Circ.listFn ((List.finRange m).map fun j => Gate.cnot (c j) (t j)) z with hz₁
  have h₁ : ∀ j, z₁ (t j) = z (c j) := fun j => by
    rw [hz₁, listFn_layer c t hct, hz,
      Bank.cnotVal_map_inj _ (List.nodup_finRange m) c t ht z j (List.mem_finRange j),
      Bool.false_xor]
  have h₂ : ∀ v, (∀ j, t j ≠ v) → z₁ v = z v := fun v hv => by
    rw [hz₁, listFn_layer c t hct, Bank.cnotVal_map_of_not_mem _ c t z v fun j _ => hv j,
      Bool.xor_false]
  by_cases h : ∃ j, t j = v
  · rw [dif_pos h, Bank.cnotVal_map_of_not_mem _ t c z₁ v fun j _ hj =>
      hct j h.choose (hj.trans h.choose_spec.symm), Bool.xor_false, ← h₁, h.choose_spec]
  · rw [dif_neg h]
    by_cases h' : ∃ j, c j = v
    · obtain ⟨j, rfl⟩ := h'
      rw [if_pos ⟨j, rfl⟩, h₂ _ fun i hi => h ⟨i, hi⟩,
        Bank.cnotVal_map_inj _ (List.nodup_finRange m) t c hc z₁ j (List.mem_finRange j), h₁,
        Bool.xor_self]
    · rw [if_neg h', Bank.cnotVal_map_of_not_mem _ t c z₁ v fun j _ hj => h' ⟨j, hj⟩,
        Bool.xor_false, h₂ _ fun i hi => h ⟨i, hi⟩]

variable {P : Type*} [Fintype P] [DecidableEq P]

omit [DecidableEq P] in
/-- **The move gates change the placement of the persistent wires**: they send the wires placed
by `f`, all others clean, to the wires placed by `f'`, all others clean, if `f'` follows `t` where
`f` meets `c` and agrees with `f` elsewhere, and the targets are clean. -/
theorem listOp_moveG_mul_bemb {m : ℕ} {c t : Fin m → ι} (hc : Function.Injective c)
    (ht : Function.Injective t) (hct : ∀ i j, c i ≠ t j) {f f' : P → ι}
    (hf : Function.Injective f) (hf' : Function.Injective f') (hft : ∀ u j, f u ≠ t j)
    (h₁ : ∀ u j, f u = c j → f' u = t j) (h₂ : ∀ u, (∀ j, f u ≠ c j) → f' u = f u) :
    Circ.listOp (moveG c t) * bemb (zeroExt f) = bemb (zeroExt f') := by
  classical
  rw [listOp_classical_mul_bemb_comp (moveG_classical c t)]
  congr 1
  funext x v
  have hz : ∀ j, zeroExt f x (t j) = false := fun j =>
    zeroExt_apply_of_not_mem _ _ fun ⟨u, hu⟩ => hft u j hu
  rw [Function.comp_apply, listFn_moveG hc ht hct hz]
  by_cases h : ∃ j, t j = v
  · rw [dif_pos h]
    by_cases hu : ∃ u, f u = c h.choose
    · obtain ⟨u, hu⟩ := hu
      rw [← hu, zeroExt_apply_image hf, ← h.choose_spec, ← h₁ u _ hu, zeroExt_apply_image hf']
    · rw [zeroExt_apply_of_not_mem _ _ hu, zeroExt_apply_of_not_mem]
      rintro ⟨u, hu'⟩
      have hv := hu'.trans h.choose_spec.symm
      by_cases h3 : ∃ j, f u = c j
      · obtain ⟨j, hj⟩ := h3
        have : j = h.choose := ht ((h₁ u j hj).symm.trans hv)
        exact hu ⟨u, this ▸ hj⟩
      · exact hft u _ ((h₂ u fun j hj => h3 ⟨j, hj⟩).symm.trans hv)
  · rw [dif_neg h]
    by_cases h' : ∃ j, c j = v
    · rw [if_pos h', zeroExt_apply_of_not_mem]
      rintro ⟨u, hu⟩
      obtain ⟨j, rfl⟩ := h'
      by_cases h3 : ∃ i, f u = c i
      · obtain ⟨i, hi⟩ := h3
        exact h ⟨i, (h₁ u i hi).symm.trans hu⟩
      · exact h3 ⟨j, (h₂ u fun i hi => h3 ⟨i, hi⟩).symm.trans hu⟩
    · rw [if_neg h']
      by_cases hu : ∃ u, f u = v
      · obtain ⟨u, rfl⟩ := hu
        rw [zeroExt_apply_image hf, ← h₂ u fun j hj => h' ⟨j, hj.symm⟩, zeroExt_apply_image hf']
      · rw [zeroExt_apply_of_not_mem _ _ hu, zeroExt_apply_of_not_mem]
        rintro ⟨u, hu'⟩
        by_cases h3 : ∃ i, f u = c i
        · obtain ⟨i, hi⟩ := h3
          exact h ⟨i, (h₁ u i hi).symm.trans hu'⟩
        · exact hu ⟨u, (h₂ u fun i hi => h3 ⟨i, hi⟩).symm.trans hu'⟩

/-- Reversing a list of classical gates inverts its action. -/
lemma listOp_reverse_mul {gs : List (Gate ι)} (h : ∀ g ∈ gs, Circ.Classical g) :
    Circ.listOp gs.reverse * Circ.listOp gs = 1 := by
  rw [Circ.listOp_classical _ (Circ.classical_reverse h), Circ.listOp_classical _ h,
    mono_mul_mono, Circ.listFn_reverse_comp]
  simp only [mul_one]
  exact mono_id_one

/-- A circuit relabelled along an injective map implements its operator on the image of its
persistent wires. -/
lemma implements_place {T : Type*} [Fintype T] [DecidableEq T] {c : Circ (P ⊕ T)} {V : Op P}
    (hc : Implements c (cleanEmb P T) V) {f : P ⊕ T → ι} (hf : Function.Injective f) :
    Implements (c.map f) (bemb (zeroExt (f ∘ Sum.inl))) V := by
  rw [cleanEmb_eq] at hc
  have hw : WireCompat f (Sum.inl : P → P ⊕ T) (f ∘ Sum.inl) id :=
    { inj_f := hf
      inj_i₁ := Sum.inl_injective
      inj_i₂ := hf.comp Sum.inl_injective
      inj_h := Function.injective_id
      comm := fun _ => rfl
      temp := fun a ha ⟨q, hq⟩ => ha ⟨q, hf hq⟩ }
  have h := hc.map hw
  rwa [liftOp_id] at h

/-- **Conjugation by classical gates**: if the gates `gs` send the embedding `E` to `E'` and `c`
implements `V` on `E'`, then `gs`, `c` and the reverse of `gs` together implement `V` on `E`. -/
lemma implements_conj {K : Type*} [Fintype K] [DecidableEq K] {gs : List (Gate ι)}
    (hgs : ∀ g ∈ gs, Circ.Classical g) {c : Circ ι} {E E' : Matrix (Bits ι) K ℂ}
    {V : Matrix K K ℂ} (hE : Circ.listOp gs * E = E') (hc : Implements c E' V) :
    Implements ((Circ.ofList gs).seq (c.seq (Circ.ofList gs.reverse))) E V := by
  obtain ⟨γ, hγ0, hγ1, hγ⟩ := hc
  refine ⟨γ, hγ0, hγ1, ?_⟩
  have hE' : Circ.listOp gs.reverse * E' = E := by
    rw [← hE, ← Matrix.mul_assoc, listOp_reverse_mul hgs, Matrix.one_mul]
  have hr : ((Circ.ofList gs).seq (c.seq (Circ.ofList gs.reverse))).recs =
      c.recs.map fun R => Circ.listOp gs.reverse * R * Circ.listOp gs := by
    simp only [Circ.recs_seq, Circ.recs_ofList, List.flatMap_cons, List.flatMap_nil,
      List.append_nil, List.map_cons, List.map_nil, List.map_flatMap]
    rw [← List.map_eq_flatMap]
  rw [hr, List.forall₂_map_left_iff]
  refine hγ.imp ?_
  intro R g hRg
  rw [Matrix.mul_assoc, hE, Matrix.mul_assoc, hRg, Matrix.mul_smul, ← Matrix.mul_assoc, hE']

end Graded.Paper.HighPrecisionMachine
