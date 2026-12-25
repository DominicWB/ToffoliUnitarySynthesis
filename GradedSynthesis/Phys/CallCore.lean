import GradedSynthesis.Phys.LevelImpl
import GradedSynthesis.Bank.Batch
import GradedSynthesis.Parity.TripleDecoder
import GradedSynthesis.Phys.Family

/-!
# Child-call gadgets: generic tools

The coded child-call construction uses the following tools.

* injectivity facts for resource layouts `ResLayoutG`;
* frames of transported gate lists, commutation of diagonal operators with classical gate lists
  that do not change the wires they read;
* the specification of a list of parity loads (one target wire per load);
* reindexing of the binary bilinear form along `Fin.cast`;
* the grouping of `M` alternatives into groups of `q²` (group index `α / q²`, member
  `(α mod q²) = (i, j)` with `i = (α mod q²) / q`, `j = α mod q`).
-/

open Matrix

namespace Graded

/-! ### Resource layouts -/

namespace ResLayoutG

variable {T Ev : Type*} {w : Ev → ℕ} (lay : ResLayoutG T Ev w)

lemma R_inj {e e' : Ev} {i : Fin (w e + w e)} {j : Fin (w e' + w e')}
    (h : lay.R e i = lay.R e' j) : e = e' ∧ HEq i j := by
  have := @lay.inj (Sum.inl ⟨e, i⟩) (Sum.inl ⟨e', j⟩) h
  simpa [Sigma.mk.inj_iff] using this

lemma O_inj {e e' : Ev} {i : Fin (w e + w e)} {j : Fin (w e' + w e')}
    (h : lay.O e i = lay.O e' j) : e = e' ∧ HEq i j := by
  have := @lay.inj (Sum.inr ⟨e, i⟩) (Sum.inr ⟨e', j⟩) h
  simpa [Sigma.mk.inj_iff] using this

lemma R_ne_O (e e' : Ev) (i : Fin (w e + w e)) (j : Fin (w e' + w e')) : lay.R e i ≠ lay.O e' j := by
  intro h
  have := @lay.inj (Sum.inl ⟨e, i⟩) (Sum.inr ⟨e', j⟩) h
  simp at this

lemma R_congr {e e' : Ev} (h : e = e') (i : Fin (w e + w e)) (j : Fin (w e' + w e'))
    (hij : (i : ℕ) = j) : lay.R e i = lay.R e' j := by
  subst h
  rw [Fin.ext hij]

lemma O_congr {e e' : Ev} (h : e = e') (i : Fin (w e + w e)) (j : Fin (w e' + w e'))
    (hij : (i : ℕ) = j) : lay.O e i = lay.O e' j := by
  subst h
  rw [Fin.ext hij]

/-- For a one-event layout the Bell gates are the Bell pairs of the single event. -/
lemma bellGates_unit {P : Type*} [Fintype P] [DecidableEq P] [Fintype T] [DecidableEq T]
    {w : Unit → ℕ} (lay : ResLayoutG T Unit w) :
    lay.bellGates (P := P) = Circ.hReg (fun i => Sum.inr (lay.R () i)) ++
      Circ.cxReg (fun i => Sum.inr (lay.R () i)) (fun i => Sum.inr (lay.O () i)) := by
  unfold bellGates
  rw [Finset.univ_unique, Finset.toList_singleton]
  simp

end ResLayoutG

/-! ### Frames -/

section Frames

variable {ι κ : Type*}

lemma Gate.wires_map (f : ι → κ) (g : Gate ι) : (g.map f).wires = g.wires.map f := by
  cases g <;> rfl

lemma Circ.frame_map {f : ι → κ} {gs : List (Gate ι)} {U : ι → Prop} (h : Circ.Frame gs U) :
    Circ.Frame (gs.map (Gate.map f)) (fun v => ∃ x, U x ∧ f x = v) := by
  intro g hg v hv
  obtain ⟨g', hg', rfl⟩ := List.mem_map.1 hg
  rw [Gate.wires_map, List.mem_map] at hv
  obtain ⟨x, hx, rfl⟩ := hv
  exact ⟨x, h g' hg' x hx, rfl⟩

lemma Circ.frame_map_range (f : ι → κ) (gs : List (Gate ι)) :
    Circ.Frame (gs.map (Gate.map f)) (fun v => ∃ x, f x = v) := by
  intro g hg v hv
  obtain ⟨g', _, rfl⟩ := List.mem_map.1 hg
  rw [Gate.wires_map, List.mem_map] at hv
  obtain ⟨x, _, rfl⟩ := hv
  exact ⟨x, rfl⟩

end Frames

/-! ### Classical gate lists -/

section Classical

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- A diagonal operator commutes with a classical gate list whose basis map does not change
the value of the diagonal. -/
lemma mono_id_comm_classical {gs : List (Gate ι)} (h : ∀ g ∈ gs, Circ.Classical g)
    {θ : Bits ι → ℂ} (hθ : ∀ z, θ (Circ.listFn gs z) = θ z) :
    mono id θ * Circ.listOp gs = Circ.listOp gs * mono id θ := by
  rw [Circ.listOp_classical gs h, mono_mul_mono, mono_mul_mono]
  apply mono_congr
  · intro z
    simp only [hθ, mul_one, one_mul]
  · intro z _
    rfl

/-- A classical gate list applied to a basis embedding. -/
lemma listOp_classical_mul_bemb {α : Type*} {gs : List (Gate ι)}
    (h : ∀ g ∈ gs, Circ.Classical g) (s : α → Bits ι) :
    Circ.listOp gs * bemb s = bemb (fun a => Circ.listFn gs (s a)) := by
  rw [Circ.listOp_classical gs h, bemb, mono_mul_mono, bemb]
  congr 1
  funext a
  simp

omit [Fintype ι] [DecidableEq ι] in
lemma classical_append {gs hs : List (Gate ι)} (h₁ : ∀ g ∈ gs, Circ.Classical g)
    (h₂ : ∀ g ∈ hs, Circ.Classical g) : ∀ g ∈ gs ++ hs, Circ.Classical g := by
  intro g hg
  rcases List.mem_append.1 hg with hg | hg
  · exact h₁ g hg
  · exact h₂ g hg

/-- A classical gate list is undone by its reverse. -/
lemma listOp_reverse_mul_classical {gs : List (Gate ι)} (h : ∀ g ∈ gs, Circ.Classical g) :
    Circ.listOp gs.reverse * Circ.listOp gs = 1 :=
  Circ.listOp_reverse_mul_self gs (fun g hg => Gate.isInvol_of_classical (h g hg))

omit [Fintype ι] [DecidableEq ι] in
lemma classical_flatMap {α : Type*} (l : List α) (blk : α → List (Gate ι))
    (h : ∀ a ∈ l, ∀ g ∈ blk a, Circ.Classical g) : ∀ g ∈ l.flatMap blk, Circ.Classical g := by
  intro g hg
  obtain ⟨a, ha, hg⟩ := List.mem_flatMap.1 hg
  exact h a ha g hg

end Classical

/-! ### Lists of parity loads -/

section Loads

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {L : ℕ}

/-- **Parity loads into distinct targets.** With one-hot indicators `e` of the label `lab`, the
loads XOR `fs a (label)` into the target `tg a` and change nothing else. -/
theorem listFn_loads {α : Type*} (lab : Fin L → ι) (e : Bits (Fin L) → ι) (tg : α → ι)
    (fs : α → Bits (Fin L) → Bool) (htg : Function.Injective tg) (het : ∀ x a, e x ≠ tg a)
    (hlt : ∀ i a, lab i ≠ tg a) :
    ∀ (l : List α), l.Nodup → ∀ z : Bits ι, (∀ x, z (e x) = decide (z ∘ lab = x)) →
      (∀ a ∈ l, Circ.listFn (l.flatMap fun a => Circ.parityLoad e (fs a) (tg a)) z (tg a) =
        xor (z (tg a)) (fs a (z ∘ lab))) ∧
      ∀ v, (∀ a ∈ l, tg a ≠ v) →
        Circ.listFn (l.flatMap fun a => Circ.parityLoad e (fs a) (tg a)) z v = z v
  | [], _, z, _ => by simp
  | b :: l, hnd, z, hz => by
    have hbl : b ∉ l := (List.nodup_cons.1 hnd).1
    rw [List.flatMap_cons, Circ.listFn_append, Function.comp_apply,
      Circ.listFn_parityLoad lab e (fs b) (tg b) (fun x => het x b) z hz]
    set z' := Function.update z (tg b) (xor (z (tg b)) (fs b (z ∘ lab))) with hz'
    have hlab : z' ∘ lab = z ∘ lab := by
      funext i
      exact Function.update_of_ne (hlt i b) _ _
    have hz'e : ∀ x, z' (e x) = decide (z' ∘ lab = x) := by
      intro x
      rw [hz', Function.update_of_ne (het x b), hz x, ← hz', hlab]
    obtain ⟨ih1, ih2⟩ := listFn_loads lab e tg fs htg het hlt l (List.nodup_cons.1 hnd).2 z' hz'e
    refine ⟨fun a ha => ?_, fun v hv => ?_⟩
    · rcases List.mem_cons.1 ha with rfl | ha'
      · have hne : ∀ a' ∈ l, tg a' ≠ tg a := by
          intro a' ha' h
          rw [htg h] at ha'
          exact hbl ha'
        rw [ih2 _ hne, hz', Function.update_self]
      · have hne : tg a ≠ tg b := by
          intro h
          rw [htg h] at ha'
          exact hbl ha'
        rw [ih1 a ha', hlab, hz', Function.update_of_ne hne]
    · rw [ih2 v (fun a ha => hv a (List.mem_cons_of_mem _ ha)), hz',
        Function.update_of_ne (fun h => hv b List.mem_cons_self h.symm)]

omit [Fintype ι] [DecidableEq ι] in
lemma frame_loads {α : Type*} (e : Bits (Fin L) → ι) (tg : α → ι)
    (fs : α → Bits (Fin L) → Bool) (l : List α) :
    Circ.Frame (l.flatMap fun a => Circ.parityLoad e (fs a) (tg a))
      (fun v => (∃ x, e x = v) ∨ ∃ a, tg a = v) := by
  intro g hg w hw
  obtain ⟨a, _, hg⟩ := List.mem_flatMap.1 hg
  rcases Parity.frame_parityLoad e (fs a) (tg a) g hg w hw with h | h
  · exact Or.inl h
  · exact Or.inr ⟨a, h.symm⟩

omit [Fintype ι] [DecidableEq ι] in
lemma targets_loads {α : Type*} (e : Bits (Fin L) → ι) (tg : α → ι)
    (fs : α → Bits (Fin L) → Bool) (l : List α) :
    ∀ g ∈ l.flatMap (fun a => Circ.parityLoad e (fs a) (tg a)), ∀ v ∈ g.targets, ∃ a, tg a = v := by
  intro g hg v hv
  obtain ⟨a, _, hg⟩ := List.mem_flatMap.1 hg
  exact ⟨a, (Parity.targets_parityLoad e (fs a) (tg a) g hg v hv).symm⟩

lemma cost_loads {α : Type*} (e : Bits (Fin L) → ι) (tg : α → ι)
    (fs : α → Bits (Fin L) → Bool) (l : List α) :
    ((l.flatMap fun a => Circ.parityLoad e (fs a) (tg a)).map Gate.cost).sum = 0 := by
  rw [Circ.sum_map_flatMap]
  apply List.sum_eq_zero
  intro x hx
  obtain ⟨a, _, rfl⟩ := List.mem_map.1 hx
  exact Circ.cost_parityLoad _ _ _

end Loads

/-! ### Reindexing the bilinear form -/

lemma zbil_submatrix_cast {n n' : ℕ} (h : n = n') (M : Matrix (Fin n') (Fin n') (ZMod 2))
    (x y : Bits (Fin n)) :
    Circ.zbil (M.submatrix (Fin.cast h) (Fin.cast h)) x y =
      Circ.zbil M (x ∘ Fin.cast h.symm) (y ∘ Fin.cast h.symm) := by
  subst h
  rfl

/-! ### Groups of `q²` alternatives -/

section Groups

/-- Number of groups of `q²` alternatives, `⌈M / q²⌉`. -/
def nGrp (M q : ℕ) : ℕ := Bank.nblk M (q * q)

variable {M q : ℕ}

/-- The group of the alternative `α`. -/
def grpOf (hq : 0 < q) (α : Fin M) : Fin (nGrp M q) :=
  ⟨α / (q * q), by
    have h1 := Bank.le_mul_nblk (w := M) (Nat.mul_pos hq hq)
    have h2 := α.isLt
    rw [Nat.div_lt_iff_lt_mul (Nat.mul_pos hq hq)]
    unfold nGrp
    rw [Nat.mul_comm]
    omega⟩

/-- The member `(i, j)` of the alternative `α` inside its group. -/
def memOf (hq : 0 < q) (α : Fin M) : Fin q × Fin q :=
  (⟨(α % (q * q)) / q, by
      rw [Nat.div_lt_iff_lt_mul hq]
      exact Nat.mod_lt _ (Nat.mul_pos hq hq)⟩,
    ⟨(α % (q * q)) % q, Nat.mod_lt _ hq⟩)

/-- The alternative index of member `p` of group `g` (possibly `≥ M` for the last group). -/
def altIdx (q : ℕ) (g : ℕ) (p : Fin q × Fin q) : ℕ := g * (q * q) + (p.1 * q + p.2)

lemma altIdx_grpOf_memOf (hq : 0 < q) (α : Fin M) :
    altIdx q (grpOf hq α) (memOf hq α) = α := by
  simp only [altIdx, grpOf, memOf]
  have h1 := Nat.div_add_mod (α % (q * q)) q
  have h2 := Nat.div_add_mod (α : ℕ) (q * q)
  rw [Nat.mul_comm ((α % (q * q)) / q) q]
  rw [h1, Nat.mul_comm (α / (q * q)) (q * q), h2]

end Groups

end Graded
