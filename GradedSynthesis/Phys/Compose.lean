import GradedSynthesis.Phys.LevelImpl
import GradedSynthesis.Phys.Family

/-!
# Composition of resource-consuming calls

A level that calls a lower level several times (amplifiers, linear combinations, nodes) gives each
call its own block of resources. This file provides the bookkeeping:

* `ResLayoutG.mapT` (transport of a layout along a map of temporaries) and `ResLayoutG.sum`
  (two layouts on disjoint temporaries, events `EvA ⊕ EvB`);
* the factorisation of the resource input of a sum layout
  (`resEmb_sum`: block `B` is prepared on top of the input of block `A`);
* the **frame lemma** `Transfers.frame_res`: a consumer of block `A` whose logical operator
  preserves the label leaves the label-selected resources of block `B` untouched;
* `consume_seq`: two consumers run one after the other on a sum layout.
-/

open Matrix

namespace Graded

/-! ### Commuting blocks of gates -/

section Perm

variable {α ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The product of pairwise commuting blocks does not depend on their order. -/
lemma listOp_flatMap_perm (f : α → List (Gate ι))
    (hc : ∀ a b, a ≠ b →
      Circ.listOp (f a) * Circ.listOp (f b) = Circ.listOp (f b) * Circ.listOp (f a))
    {l l' : List α} (hp : l.Perm l') :
    Circ.listOp (l.flatMap f) = Circ.listOp (l'.flatMap f) := by
  induction hp with
  | nil => rfl
  | cons x _ ih => simp only [List.flatMap_cons, Circ.listOp_append, ih]
  | swap x y l =>
    simp only [List.flatMap_cons, Circ.listOp_append, Matrix.mul_assoc]
    by_cases hxy : x = y
    · subst hxy; rfl
    · rw [hc x y hxy]
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂

end Perm

/-! ### Label projectors on arbitrary label wires -/

section LabP

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {Lw : Type*} [Fintype Lw] [DecidableEq Lw]

/-- The projector onto the label value `x` read from the wires `lab`. -/
noncomputable def labP (lab : Lw → ι) (x : Bits Lw) : Op ι :=
  mono id fun z => if z ∘ lab = x then 1 else 0

end LabP

namespace ResLayoutG

/-! ### Transport and sums of layouts -/

section Ops

variable {T : Type*} {Ev : Type*} {w : Ev → ℕ}

lemma R_inj' (lay : ResLayoutG T Ev w) {e e' : Ev} {i : Fin (w e + w e)} {i' : Fin (w e' + w e')}
    (h : lay.R e i = lay.R e' i') :
    (⟨e, i⟩ : Σ e, Fin (w e + w e)) = ⟨e', i'⟩ := by
  have := @lay.inj (Sum.inl ⟨e, i⟩) (Sum.inl ⟨e', i'⟩) h
  simpa using this

lemma O_inj' (lay : ResLayoutG T Ev w) {e e' : Ev} {i : Fin (w e + w e)} {i' : Fin (w e' + w e')}
    (h : lay.O e i = lay.O e' i') :
    (⟨e, i⟩ : Σ e, Fin (w e + w e)) = ⟨e', i'⟩ := by
  have := @lay.inj (Sum.inr ⟨e, i⟩) (Sum.inr ⟨e', i'⟩) h
  simpa using this

lemma R_ne_O' (lay : ResLayoutG T Ev w) (e e' : Ev) (i : Fin (w e + w e))
    (i' : Fin (w e' + w e')) : lay.R e i ≠ lay.O e' i' := by
  intro h
  have := @lay.inj (Sum.inl ⟨e, i⟩) (Sum.inr ⟨e', i'⟩) h
  simp at this

/-- Transport of a layout along an injective map of temporaries. -/
def mapT (lay : ResLayoutG T Ev w) {T' : Type*} (g : T → T') (hg : Function.Injective g) :
    ResLayoutG T' Ev w where
  R e i := g (lay.R e i)
  O e i := g (lay.O e i)
  inj := by
    intro p q h
    apply lay.inj
    apply hg
    rcases p with p | p <;> rcases q with q | q <;> exact h

variable {TA TB EvA EvB : Type*} {wA : EvA → ℕ} {wB : EvB → ℕ}

/-- Reference registers of a sum layout. -/
def sumR (layA : ResLayoutG TA EvA wA) (layB : ResLayoutG TB EvB wB) :
    ∀ e : EvA ⊕ EvB, Fin (Sum.elim wA wB e + Sum.elim wA wB e) → TA ⊕ TB
  | .inl a, i => .inl (layA.R a i)
  | .inr b, i => .inr (layB.R b i)

/-- Output registers of a sum layout. -/
def sumO (layA : ResLayoutG TA EvA wA) (layB : ResLayoutG TB EvB wB) :
    ∀ e : EvA ⊕ EvB, Fin (Sum.elim wA wB e + Sum.elim wA wB e) → TA ⊕ TB
  | .inl a, i => .inl (layA.O a i)
  | .inr b, i => .inr (layB.O b i)

private lemma sig_inl {a a' : EvA} {i : Fin (wA a + wA a)} {i' : Fin (wA a' + wA a')}
    (h : (⟨a, i⟩ : Σ a, Fin (wA a + wA a)) = ⟨a', i'⟩) :
    (⟨.inl a, i⟩ : Σ e : EvA ⊕ EvB, Fin (Sum.elim wA wB e + Sum.elim wA wB e)) =
      ⟨.inl a', i'⟩ := by
  cases h; rfl

private lemma sig_inr {b b' : EvB} {i : Fin (wB b + wB b)} {i' : Fin (wB b' + wB b')}
    (h : (⟨b, i⟩ : Σ b, Fin (wB b + wB b)) = ⟨b', i'⟩) :
    (⟨.inr b, i⟩ : Σ e : EvA ⊕ EvB, Fin (Sum.elim wA wB e + Sum.elim wA wB e)) =
      ⟨.inr b', i'⟩ := by
  cases h; rfl

/-- Two layouts on disjoint temporaries. -/
def sum (layA : ResLayoutG TA EvA wA) (layB : ResLayoutG TB EvB wB) :
    ResLayoutG (TA ⊕ TB) (EvA ⊕ EvB) (Sum.elim wA wB) where
  R := sumR layA layB
  O := sumO layA layB
  inj := by
    rintro (⟨a | b, i⟩ | ⟨a | b, i⟩) (⟨a' | b', i'⟩ | ⟨a' | b', i'⟩) h <;>
      simp only [Sum.elim_inl, Sum.elim_inr, sumR, sumO, Sum.inl.injEq, Sum.inr.injEq,
        reduceCtorEq] at h
    · exact congrArg Sum.inl (sig_inl (layA.R_inj' h))
    · exact absurd h (layA.R_ne_O' _ _ _ _)
    · exact congrArg Sum.inl (sig_inr (layB.R_inj' h))
    · exact absurd h (layB.R_ne_O' _ _ _ _)
    · exact absurd h.symm (layA.R_ne_O' _ _ _ _)
    · exact congrArg Sum.inr (sig_inl (layA.O_inj' h))
    · exact absurd h.symm (layB.R_ne_O' _ _ _ _)
    · exact congrArg Sum.inr (sig_inr (layB.O_inj' h))

/-- Coefficient families of a sum layout. -/
def sumF {Lw : Type*} (FA : Bits Lw → ∀ a, Matrix (Fin (wA a)) (Fin (wA a)) (ZMod 2))
    (FB : Bits Lw → ∀ b, Matrix (Fin (wB b)) (Fin (wB b)) (ZMod 2)) (x : Bits Lw) :
    ∀ e : EvA ⊕ EvB, Matrix (Fin (Sum.elim wA wB e)) (Fin (Sum.elim wA wB e)) (ZMod 2)
  | .inl a => FA x a
  | .inr b => FB x b

end Ops

/-! ### Bell preparation on the temporaries -/

section Bell

variable {T : Type*} [Fintype T] [DecidableEq T] {Ev : Type*} [Fintype Ev] [DecidableEq Ev]
  {w : Ev → ℕ}

lemma hReg_map {ι κ : Type*} {m : ℕ} (r : Fin m → ι) (f : ι → κ) :
    (Circ.hReg r).map (Gate.map f) = Circ.hReg (f ∘ r) := by
  simp only [Circ.hReg, Circ.hLayer, List.map_map, List.map_ofFn]
  rfl

lemma cxReg_map {ι κ : Type*} {m : ℕ} (c t : Fin m → ι) (f : ι → κ) :
    (Circ.cxReg c t).map (Gate.map f) = Circ.cxReg (f ∘ c) (f ∘ t) := by
  simp only [Circ.cxReg, List.map_map]
  rfl

/-- The Bell preparation block of one event, on the temporaries. -/
def blockT (lay : ResLayoutG T Ev w) (e : Ev) : List (Gate T) :=
  Circ.hReg (lay.R e) ++ Circ.cxReg (lay.R e) (lay.O e)

/-- All Bell preparation, on the temporaries. -/
noncomputable def bellT (lay : ResLayoutG T Ev w) : List (Gate T) :=
  (Finset.univ.toList : List Ev).flatMap lay.blockT

variable {P : Type*} [Fintype P] [DecidableEq P]

lemma bellGates_eq (lay : ResLayoutG T Ev w) :
    lay.bellGates (P := P) = lay.bellT.map (Gate.map Sum.inr) := by
  unfold bellGates bellT
  rw [List.map_flatMap]
  congr 1
  funext e
  unfold blockT
  rw [List.map_append, hReg_map, cxReg_map]
  rfl

lemma listOp_bellGates (lay : ResLayoutG T Ev w) :
    Circ.listOp (lay.bellGates (P := P)) = liftOp Sum.inr (Circ.listOp lay.bellT) := by
  rw [bellGates_eq, Circ.listOp_map Sum.inr_injective]

lemma bellT_mapT (lay : ResLayoutG T Ev w) {T' : Type*} [Fintype T'] [DecidableEq T']
    (g : T → T') (hg : Function.Injective g) :
    (lay.mapT g hg).bellT = lay.bellT.map (Gate.map g) := by
  unfold bellT
  rw [List.map_flatMap]
  congr 1
  funext e
  unfold blockT
  rw [List.map_append, hReg_map, cxReg_map]
  rfl

/-- The wires of event `e` (reference register, then output register). -/
def evW (lay : ResLayoutG T Ev w) (e : Ev) : Fin (w e + w e) ⊕ Fin (w e + w e) → T :=
  Sum.elim (lay.R e) (lay.O e)

lemma evW_injective (lay : ResLayoutG T Ev w) (e : Ev) : Function.Injective (lay.evW e) := by
  intro p q h
  rcases p with i | i <;> rcases q with j | j <;> simp only [evW, Sum.elim_inl, Sum.elim_inr] at h
  · have := lay.R_inj' h; simp only [Sigma.mk.inj_iff, heq_eq_eq, true_and] at this; rw [this]
  · exact absurd h (lay.R_ne_O' _ _ _ _)
  · exact absurd h.symm (lay.R_ne_O' _ _ _ _)
  · have := lay.O_inj' h; simp only [Sigma.mk.inj_iff, heq_eq_eq, true_and] at this; rw [this]

/-- The generic Bell block on `m` pairs (`m + m` wires on each side). -/
def block0 (m : ℕ) : List (Gate (Fin (m + m) ⊕ Fin (m + m))) :=
  Circ.hReg Sum.inl ++ Circ.cxReg Sum.inl Sum.inr

lemma blockT_eq (lay : ResLayoutG T Ev w) (e : Ev) :
    lay.blockT e = (block0 (w e)).map (Gate.map (lay.evW e)) := by
  unfold blockT block0
  rw [List.map_append, hReg_map, cxReg_map]
  rfl

lemma blockT_comm (lay : ResLayoutG T Ev w) {e e' : Ev} (hee : e ≠ e') :
    Circ.listOp (lay.blockT e) * Circ.listOp (lay.blockT e') =
      Circ.listOp (lay.blockT e') * Circ.listOp (lay.blockT e) := by
  rw [blockT_eq, blockT_eq, Circ.listOp_map (lay.evW_injective e),
    Circ.listOp_map (lay.evW_injective e')]
  apply liftOp_comm (lay.evW_injective e) (lay.evW_injective e')
  intro p q
  rcases p with i | i <;> rcases q with j | j <;> simp only [evW, Sum.elim_inl, Sum.elim_inr]
  · intro h; exact hee (congrArg Sigma.fst (lay.R_inj' h))
  · exact lay.R_ne_O' _ _ _ _
  · exact fun h => lay.R_ne_O' _ _ _ _ h.symm
  · intro h; exact hee (congrArg Sigma.fst (lay.O_inj' h))

end Bell

section SumBell

variable {TA TB EvA EvB : Type*} [Fintype TA] [DecidableEq TA] [Fintype TB] [DecidableEq TB]
  [Fintype EvA] [DecidableEq EvA] [Fintype EvB] [DecidableEq EvB]
  {wA : EvA → ℕ} {wB : EvB → ℕ}

lemma blockT_sum_inl (layA : ResLayoutG TA EvA wA) (layB : ResLayoutG TB EvB wB) (a : EvA) :
    (layA.sum layB).blockT (.inl a) = (layA.blockT a).map (Gate.map Sum.inl) := by
  unfold blockT
  rw [List.map_append, hReg_map, cxReg_map]
  rfl

lemma blockT_sum_inr (layA : ResLayoutG TA EvA wA) (layB : ResLayoutG TB EvB wB) (b : EvB) :
    (layA.sum layB).blockT (.inr b) = (layB.blockT b).map (Gate.map Sum.inr) := by
  unfold blockT
  rw [List.map_append, hReg_map, cxReg_map]
  rfl

lemma toList_sum_perm :
    (Finset.univ.toList : List (EvA ⊕ EvB)).Perm
      ((Finset.univ.toList : List EvA).map Sum.inl ++ (Finset.univ.toList : List EvB).map Sum.inr) := by
  rw [List.perm_ext_iff_of_nodup (Finset.nodup_toList _)]
  · intro e
    rcases e with a | b <;> simp
  · rw [List.nodup_append]
    refine ⟨(Finset.nodup_toList _).map Sum.inl_injective,
      (Finset.nodup_toList _).map Sum.inr_injective, ?_⟩
    intro x hx y hy
    simp only [List.mem_map] at hx hy
    obtain ⟨a, -, rfl⟩ := hx
    obtain ⟨b, -, rfl⟩ := hy
    simp

/-- Bell preparation of a sum layout: block `A`, then block `B` (they commute). -/
lemma listOp_bellT_sum (layA : ResLayoutG TA EvA wA) (layB : ResLayoutG TB EvB wB) :
    Circ.listOp (layA.sum layB).bellT =
      liftOp Sum.inr (Circ.listOp layB.bellT) * liftOp Sum.inl (Circ.listOp layA.bellT) := by
  unfold bellT
  rw [listOp_flatMap_perm _ (fun a b h => (layA.sum layB).blockT_comm h) toList_sum_perm,
    List.flatMap_append, Circ.listOp_append, List.flatMap_map, List.flatMap_map]
  simp only [Function.comp_def, blockT_sum_inl, blockT_sum_inr]
  rw [← List.map_flatMap, ← List.map_flatMap, Circ.listOp_map Sum.inl_injective,
    Circ.listOp_map Sum.inr_injective]

end SumBell

end ResLayoutG

/-! ### Diagonal operators, label projectors and lifted operators -/

section Diag

variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
  {Lw : Type*} [Fintype Lw] [DecidableEq Lw]

lemma mono_id_comm (θ θ' : Bits ι → ℂ) :
    (mono id θ : Op ι) * mono id θ' = mono id θ' * mono id θ := by
  rw [mono_mul_mono, mono_mul_mono]
  congr 1
  funext z
  exact mul_comm _ _

/-- A diagonal operator that only reads wires outside the range of `t` commutes with every
operator lifted along `t`. -/
lemma mono_id_comm_liftOp {t : κ → ι} (ht : Function.Injective t) (θ : Bits ι → ℂ)
    (hθ : ∀ z z', AgreeOff t z z' → θ z = θ z') (M : Op κ) :
    (mono id θ : Op ι) * liftOp t M = liftOp t M * mono id θ := by
  ext z z'
  rw [mono_id_eq_diagonal, diagonal_mul, mul_diagonal, liftOp_apply ht]
  split_ifs with h
  · rw [hθ z z' h, mul_comm]
  · simp

lemma labP_eq_liftOp {f : κ → ι} (hf : Function.Injective f) (lab : Lw → κ) (x : Bits Lw) :
    labP (f ∘ lab) x = liftOp f (labP lab x) := by
  unfold labP
  rw [liftOp_mono_id' hf]
  rfl

lemma labP_comm_mono (lab : Lw → ι) (x : Bits Lw) (θ : Bits ι → ℂ) :
    labP lab x * mono id θ = mono id θ * labP lab x :=
  mono_id_comm _ _

lemma labP_comm_liftOp {t : κ → ι} (ht : Function.Injective t) (lab : Lw → ι)
    (hlt : ∀ l k, lab l ≠ t k) (x : Bits Lw) (M : Op κ) :
    labP lab x * liftOp t M = liftOp t M * labP lab x := by
  apply mono_id_comm_liftOp ht
  intro z z' h
  have : z ∘ lab = z' ∘ lab := by
    funext l
    exact h (lab l) (by rintro ⟨k, hk⟩; exact hlt l k hk.symm)
  simp only [this]

lemma labP_mul_cleanEmb {P T : Type*} [Fintype P] [DecidableEq P] [Fintype T] [DecidableEq T]
    (lab : Lw → P) (x : Bits Lw) :
    labP (Sum.inl ∘ lab) x * cleanEmb P T = cleanEmb P T * labP lab x := by
  rw [labP_eq_liftOp Sum.inl_injective, cleanEmb_eq, liftOp_mul_bemb_zeroExt Sum.inl_injective]

/-- A diagonal operator is the label-sum of its label slices. -/
lemma mono_id_eq_sum_labP (lab : Lw → ι) (θ : Bits Lw → Bits ι → ℂ) :
    (mono id (fun z => θ (z ∘ lab) z) : Op ι) =
      ∑ x, mono id (fun z => θ x z) * labP lab x := by
  ext z z'
  rw [Matrix.sum_apply]
  simp only [labP, mono_mul_mono, mono_apply, Function.comp_apply, id_eq]
  by_cases h : z = z'
  · subst h
    simp only [if_true]
    rw [Finset.sum_eq_single (z ∘ lab)]
    · simp
    · intro x _ hx
      rw [if_neg (Ne.symm hx), mul_zero]
    · simp
  · simp only [if_neg h, Finset.sum_const_zero]

lemma selOpG_labP {R : Type*} [Fintype R] [DecidableEq R] (W : Bits Lw → Op R) (x : Bits Lw) :
    labP Sum.inl x * selOpG W = selOpG W * labP Sum.inl x := by
  ext z z'
  unfold labP
  rw [mono_id_eq_diagonal, diagonal_mul, mul_diagonal]
  simp only [selOpG, Matrix.of_apply]
  by_cases h : z ∘ Sum.inl = z' ∘ Sum.inl
  · rw [if_pos h, h]; ring
  · rw [if_neg h]; ring

end Diag

/-! ### The frame lemma -/

section Frame

lemma forall₂_imp_mem {α β : Type*} {R S : α → β → Prop} {l₁ : List α} {l₂ : List β}
    (h : List.Forall₂ R l₁ l₂) (hRS : ∀ a ∈ l₁, ∀ b, R a b → S a b) : List.Forall₂ S l₁ l₂ := by
  induction h with
  | nil => exact .nil
  | cons hab _ ih =>
    exact .cons (hRS _ (List.mem_cons_self) _ hab)
      (ih fun a ha b h => hRS a (List.mem_cons_of_mem _ ha) b h)

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- **Abstract frame.** An operator `Σ_x D_x Π_x`, whose slices `D_x` commute with the records
and whose projectors `Π_x` are intertwined by the input and output embeddings and the logical
map, passes through a transfer. -/
theorem TransfersW.frame {K K' Λ : Type*} [Fintype K] [Fintype K'] [Fintype Λ]
    {c : Circ ι} {E : Matrix (Bits ι) K ℂ} {E' : Matrix (Bits ι) K' ℂ} {V : Matrix K' K ℂ}
    {wt : ℝ} (h : TransfersW c E E' V wt)
    (Pi : Λ → Op ι) (Pin : Λ → Matrix K K ℂ) (Pout : Λ → Matrix K' K' ℂ) (D : Λ → Op ι)
    (hE : ∀ x, Pi x * E = E * Pin x) (hE' : ∀ x, Pi x * E' = E' * Pout x)
    (hV : ∀ x, Pout x * V = V * Pin x)
    (hD : ∀ x, ∀ R ∈ c.recs, R * D x = D x * R) :
    TransfersW c ((∑ x, D x * Pi x) * E) ((∑ x, D x * Pi x) * E') V wt := by
  obtain ⟨γ, h0, h1, hγ⟩ := h
  refine ⟨γ, h0, h1, forall₂_imp_mem hγ fun R hR g hRg => ?_⟩
  show R * ((∑ x, D x * Pi x) * E) = ((g : ℝ) : ℂ) • ((∑ x, D x * Pi x) * E' * V)
  simp only [Matrix.sum_mul, Matrix.mul_sum, Finset.smul_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  calc R * (D x * Pi x * E) = D x * (R * (Pi x * E)) := by
        simp only [← Matrix.mul_assoc]; rw [hD x R hR]
    _ = D x * (R * E * Pin x) := by rw [hE x, Matrix.mul_assoc]
    _ = D x * (((g : ℝ) : ℂ) • (E' * V) * Pin x) := by rw [hRg]
    _ = ((g : ℝ) : ℂ) • (D x * (E' * (V * Pin x))) := by
        rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_assoc]
    _ = ((g : ℝ) : ℂ) • (D x * Pi x * E' * V) := by
        rw [← hV x, ← Matrix.mul_assoc E', ← hE' x]; simp only [Matrix.mul_assoc]

variable {P : Type*} [Fintype P] [DecidableEq P] {Lw : Type*} [Fintype Lw] [DecidableEq Lw]
  {TB : Type*} [Fintype TB] [DecidableEq TB]

/-- **Selected resources pass through a label-preserving transfer.** Resources on the wires `t`,
prepared by `B` and marked by a diagonal phase that reads the label and the wires `t`, are left
untouched by a circuit that acts away from `t` and whose embeddings and logical map preserve
the label. -/
theorem Transfers.frame_sel (lab : Lw → P) (lab' : Lw → ι) (t : TB → ι)
    (ht : Function.Injective t) (hlt : ∀ l b, lab' l ≠ t b)
    {c : Circ ι} {E E' : Matrix (Bits ι) (Bits P) ℂ} {V : Op P}
    (h : Transfers c E E' V)
    (hE : ∀ x, labP lab' x * E = E * labP lab x) (hE' : ∀ x, labP lab' x * E' = E' * labP lab x)
    (hV : ∀ x, labP lab x * V = V * labP lab x)
    (hc : ∀ R ∈ c.recs, ∀ M : Op TB, R * liftOp t M = liftOp t M * R)
    (θ : Bits Lw → Bits TB → ℂ) (B : Op TB) :
    Transfers c (mono id (fun z => θ (z ∘ lab') (z ∘ t)) * liftOp t B * E)
      (mono id (fun z => θ (z ∘ lab') (z ∘ t)) * liftOp t B * E') V := by
  have hX : (mono id (fun z => θ (z ∘ lab') (z ∘ t)) : Op ι) * liftOp t B =
      ∑ x, liftOp t (mono id (θ x) * B) * labP lab' x := by
    rw [mono_id_eq_sum_labP lab' (fun x z => θ x (z ∘ t)), Matrix.sum_mul]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Matrix.mul_assoc, labP_comm_liftOp ht lab' hlt, ← Matrix.mul_assoc, liftOp_mul ht,
      liftOp_mono_id' ht]
  rw [hX]
  exact TransfersW.frame h (labP lab') (labP lab) (labP lab) _ hE hE' hV
    fun x R hR => hc R hR _

end Frame

/-! ### Resource inputs of transported and summed layouts -/

namespace ResLayoutG

section Res

variable {P : Type*} [Fintype P] [DecidableEq P] {Lw : Type*} [Fintype Lw] [DecidableEq Lw]
  {T : Type*} [Fintype T] [DecidableEq T] {Ev : Type*} [Fintype Ev] [DecidableEq Ev]
  {w : Ev → ℕ}

/-- The selected phase of a layout, as a function of the label and the temporaries. -/
noncomputable def selTheta (lay : ResLayoutG T Ev w)
    (F : Bits Lw → ∀ e, Matrix (Fin (w e)) (Fin (w e)) (ZMod 2)) (x : Bits Lw) (y : Bits T) : ℂ :=
  sgn (∑ e, Circ.zbil (F x e) (fun i => y (lay.O e (Fin.castAdd (w e) i)))
    (fun i => y (lay.O e (Fin.natAdd (w e) i))))

lemma selMod_eq (lay : ResLayoutG T Ev w) (lab : Lw → P)
    (F : Bits Lw → ∀ e, Matrix (Fin (w e)) (Fin (w e)) (ZMod 2)) :
    lay.selMod lab F = mono id (fun z => lay.selTheta F (z ∘ Sum.inl ∘ lab) (z ∘ Sum.inr)) :=
  rfl

lemma resEmb_eq (lay : ResLayoutG T Ev w) (lab : Lw → P)
    (F : Bits Lw → ∀ e, Matrix (Fin (w e)) (Fin (w e)) (ZMod 2)) :
    lay.resEmb lab F = mono id (fun z => lay.selTheta F (z ∘ Sum.inl ∘ lab) (z ∘ Sum.inr)) *
      liftOp Sum.inr (Circ.listOp lay.bellT) * cleanEmb P T := by
  unfold resEmb
  rw [selMod_eq, listOp_bellGates]

/-- The resource input preserves the label. -/
lemma resEmb_labP (lay : ResLayoutG T Ev w) (lab : Lw → P)
    (F : Bits Lw → ∀ e, Matrix (Fin (w e)) (Fin (w e)) (ZMod 2)) (x : Bits Lw) :
    labP (Sum.inl ∘ lab : Lw → P ⊕ T) x * lay.resEmb lab F = lay.resEmb lab F * labP lab x := by
  rw [resEmb_eq]
  simp only [Matrix.mul_assoc]
  rw [← Matrix.mul_assoc (labP _ x) (mono id _), labP_comm_mono,
    Matrix.mul_assoc _ (labP (Sum.inl ∘ lab : Lw → P ⊕ T) x),
    ← Matrix.mul_assoc (labP _ x) (liftOp _ _),
    labP_comm_liftOp Sum.inr_injective (Sum.inl ∘ lab : Lw → P ⊕ T)
      (fun l t => Sum.inl_ne_inr),
    Matrix.mul_assoc _ (labP (Sum.inl ∘ lab : Lw → P ⊕ T) x), labP_mul_cleanEmb]

lemma cleanEmb_map {T' : Type*} [Fintype T'] [DecidableEq T'] (g : T → T')
    (hg : Function.Injective g) :
    bemb (zeroExt (Sum.map id g : P ⊕ T → P ⊕ T')) * cleanEmb P T = cleanEmb P T' := by
  rw [cleanEmb_eq, cleanEmb_eq, bemb_mul_bemb]
  congr 1
  funext x
  rw [Function.comp_apply, zeroExt_zeroExt (Sum.map_injective.2 ⟨Function.injective_id, hg⟩)
    Sum.inl_injective]
  rfl

/-- Transport of the resource input along a map of temporaries. -/
lemma resEmb_mapT (lay : ResLayoutG T Ev w) {T' : Type*} [Fintype T'] [DecidableEq T']
    (g : T → T') (hg : Function.Injective g) (lab : Lw → P)
    (F : Bits Lw → ∀ e, Matrix (Fin (w e)) (Fin (w e)) (ZMod 2)) :
    (lay.mapT g hg).resEmb lab F =
      bemb (zeroExt (Sum.map id g : P ⊕ T → P ⊕ T')) * lay.resEmb lab F := by
  have hfg : Function.Injective (Sum.map id g : P ⊕ T → P ⊕ T') :=
    Sum.map_injective.2 ⟨Function.injective_id, hg⟩
  rw [resEmb_eq, resEmb_eq, bellT_mapT, Circ.listOp_map hg, ← cleanEmb_map g hg]
  have hM : (mono id (fun z => (lay.mapT g hg).selTheta F (z ∘ Sum.inl ∘ lab) (z ∘ Sum.inr)) :
      Op (P ⊕ T')) = liftOp (Sum.map id g)
        (mono id (fun z => lay.selTheta F (z ∘ Sum.inl ∘ lab) (z ∘ Sum.inr))) := by
    rw [liftOp_mono_id' hfg]; rfl
  have hL : liftOp (Sum.inr : T' → P ⊕ T') (liftOp g (Circ.listOp lay.bellT)) =
      liftOp (Sum.map id g) (liftOp Sum.inr (Circ.listOp lay.bellT)) := by
    rw [← liftOp_comp Sum.inr_injective hg, ← liftOp_comp hfg Sum.inr_injective]
    rfl
  rw [hM, hL, ← liftOp_mul hfg, Matrix.mul_assoc, ← Matrix.mul_assoc (liftOp _ _),
    liftOp_mul_bemb_zeroExt hfg]
  simp only [Matrix.mul_assoc]

end Res

section SumRes

variable {P : Type*} [Fintype P] [DecidableEq P] {Lw : Type*} [Fintype Lw] [DecidableEq Lw]
  {TA TB EvA EvB : Type*} [Fintype TA] [DecidableEq TA] [Fintype TB] [DecidableEq TB]
  [Fintype EvA] [DecidableEq EvA] [Fintype EvB] [DecidableEq EvB]
  {wA : EvA → ℕ} {wB : EvB → ℕ}

lemma selTheta_sum (layA : ResLayoutG TA EvA wA) (layB : ResLayoutG TB EvB wB)
    (FA : Bits Lw → ∀ a, Matrix (Fin (wA a)) (Fin (wA a)) (ZMod 2))
    (FB : Bits Lw → ∀ b, Matrix (Fin (wB b)) (Fin (wB b)) (ZMod 2)) (x : Bits Lw)
    (y : Bits (TA ⊕ TB)) :
    (layA.sum layB).selTheta (sumF FA FB) x y =
      layA.selTheta FA x (y ∘ Sum.inl) * layB.selTheta FB x (y ∘ Sum.inr) := by
  unfold selTheta
  rw [Fintype.sum_sum_type, sgn_add]
  rfl

/-- The resource input of block `B` alone, inside the temporaries `TA ⊕ TB`. -/
lemma resEmb_mapT_inr (layB : ResLayoutG TB EvB wB) (lab : Lw → P)
    (FB : Bits Lw → ∀ b, Matrix (Fin (wB b)) (Fin (wB b)) (ZMod 2)) :
    (layB.mapT (Sum.inr : TB → TA ⊕ TB) Sum.inr_injective).resEmb lab FB =
      mono id (fun z => layB.selTheta FB (z ∘ (Sum.inl ∘ lab)) (z ∘ (Sum.inr ∘ Sum.inr))) *
        liftOp (Sum.inr ∘ Sum.inr : TB → P ⊕ (TA ⊕ TB)) (Circ.listOp layB.bellT) *
        cleanEmb P (TA ⊕ TB) := by
  rw [resEmb_eq, bellT_mapT, Circ.listOp_map Sum.inr_injective,
    ← liftOp_comp Sum.inr_injective Sum.inr_injective]
  rfl

/-- **Resource input of a sum layout**: block `B` is prepared on top of the input of block `A`. -/
lemma resEmb_sum (layA : ResLayoutG TA EvA wA) (layB : ResLayoutG TB EvB wB) (lab : Lw → P)
    (FA : Bits Lw → ∀ a, Matrix (Fin (wA a)) (Fin (wA a)) (ZMod 2))
    (FB : Bits Lw → ∀ b, Matrix (Fin (wB b)) (Fin (wB b)) (ZMod 2)) :
    (layA.sum layB).resEmb lab (sumF FA FB) =
      mono id (fun z => layB.selTheta FB (z ∘ (Sum.inl ∘ lab)) (z ∘ (Sum.inr ∘ Sum.inr))) *
        liftOp (Sum.inr ∘ Sum.inr : TB → P ⊕ (TA ⊕ TB)) (Circ.listOp layB.bellT) *
        (bemb (zeroExt (Sum.map id Sum.inl : P ⊕ TA → P ⊕ (TA ⊕ TB))) * layA.resEmb lab FA) := by
  have hfA : Function.Injective (Sum.map id Sum.inl : P ⊕ TA → P ⊕ (TA ⊕ TB)) :=
    Sum.map_injective.2 ⟨Function.injective_id, Sum.inl_injective⟩
  have hrr : Function.Injective (Sum.inr ∘ Sum.inr : TB → P ⊕ (TA ⊕ TB)) :=
    Sum.inr_injective.comp Sum.inr_injective
  rw [resEmb_eq, resEmb_eq layA, listOp_bellT_sum, ← cleanEmb_map Sum.inl Sum.inl_injective]
  -- split the phase
  have hM : (mono id (fun z => (layA.sum layB).selTheta (sumF FA FB) (z ∘ Sum.inl ∘ lab)
      (z ∘ Sum.inr)) : Op (P ⊕ (TA ⊕ TB))) =
      liftOp (Sum.map id Sum.inl)
        (mono id (fun z => layA.selTheta FA (z ∘ Sum.inl ∘ lab) (z ∘ Sum.inr))) *
      mono id (fun z => layB.selTheta FB (z ∘ (Sum.inl ∘ lab)) (z ∘ (Sum.inr ∘ Sum.inr))) := by
    rw [liftOp_mono_id' hfA, mono_mul_mono]
    congr 1
    funext z
    rw [selTheta_sum]
    rfl
  -- split the Bell preparation
  have hL : liftOp (Sum.inr : TA ⊕ TB → P ⊕ (TA ⊕ TB))
      (liftOp Sum.inr (Circ.listOp layB.bellT) * liftOp Sum.inl (Circ.listOp layA.bellT)) =
      liftOp (Sum.inr ∘ Sum.inr : TB → P ⊕ (TA ⊕ TB)) (Circ.listOp layB.bellT) *
        liftOp (Sum.map id Sum.inl) (liftOp Sum.inr (Circ.listOp layA.bellT)) := by
    rw [liftOp_mul Sum.inr_injective, ← liftOp_comp Sum.inr_injective Sum.inr_injective,
      ← liftOp_comp Sum.inr_injective Sum.inl_injective, ← liftOp_comp hfA Sum.inr_injective]
    rfl
  -- the phase of block `A` reads no wire of block `B`
  have hcomm : liftOp (Sum.map id Sum.inl)
      (mono id (fun z => layA.selTheta FA (z ∘ Sum.inl ∘ lab) (z ∘ Sum.inr)) : Op (P ⊕ TA)) *
      liftOp (Sum.inr ∘ Sum.inr : TB → P ⊕ (TA ⊕ TB)) (Circ.listOp layB.bellT) =
      liftOp (Sum.inr ∘ Sum.inr : TB → P ⊕ (TA ⊕ TB)) (Circ.listOp layB.bellT) *
      liftOp (Sum.map id Sum.inl)
        (mono id (fun z => layA.selTheta FA (z ∘ Sum.inl ∘ lab) (z ∘ Sum.inr))) := by
    apply liftOp_comm hfA hrr
    intro a b
    rcases a with p | t <;> simp
  have h1 : liftOp (Sum.map id Sum.inl)
      (mono id (fun z => layA.selTheta FA (z ∘ Sum.inl ∘ lab) (z ∘ Sum.inr)) : Op (P ⊕ TA)) *
      mono id (fun z => layB.selTheta FB (z ∘ (Sum.inl ∘ lab)) (z ∘ (Sum.inr ∘ Sum.inr))) =
      mono id (fun z => layB.selTheta FB (z ∘ (Sum.inl ∘ lab)) (z ∘ (Sum.inr ∘ Sum.inr))) *
      liftOp (Sum.map id Sum.inl)
        (mono id (fun z => layA.selTheta FA (z ∘ Sum.inl ∘ lab) (z ∘ Sum.inr))) := by
    rw [liftOp_mono_id' hfA, mono_id_comm]
  rw [hM, hL]
  simp only [Matrix.mul_assoc]
  rw [← Matrix.mul_assoc (liftOp (Sum.map id Sum.inl) _) (mono id _), h1, Matrix.mul_assoc]
  rw [← Matrix.mul_assoc (liftOp (Sum.map id Sum.inl) _) (liftOp (Sum.inr ∘ Sum.inr) _), hcomm,
    Matrix.mul_assoc]
  rw [← Matrix.mul_assoc (liftOp (Sum.map id Sum.inl) _) (liftOp (Sum.map id Sum.inl) _),
    ← liftOp_mul hfA, ← Matrix.mul_assoc (liftOp (Sum.map id Sum.inl) _) (bemb _),
    liftOp_mul_bemb_zeroExt hfA]
  simp only [Matrix.mul_assoc]

end SumRes

end ResLayoutG

/-! ### Consumers of summed layouts -/

section Consume

open ResLayoutG

variable {P : Type*} [Fintype P] [DecidableEq P] {Lw : Type*} [Fintype Lw] [DecidableEq Lw]
  {TA TB EvA EvB : Type*} [Fintype TA] [DecidableEq TA] [Fintype TB] [DecidableEq TB]
  [Fintype EvA] [DecidableEq EvA] [Fintype EvB] [DecidableEq EvB]
  {wA : EvA → ℕ} {wB : EvB → ℕ}

lemma injective_mapInl :
    Function.Injective (Sum.map id Sum.inl : P ⊕ TA → P ⊕ (TA ⊕ TB)) :=
  Sum.map_injective.2 ⟨Function.injective_id, Sum.inl_injective⟩

lemma injective_mapInr :
    Function.Injective (Sum.map id Sum.inr : P ⊕ TB → P ⊕ (TA ⊕ TB)) :=
  Sum.map_injective.2 ⟨Function.injective_id, Sum.inr_injective⟩

/-- **Frame for block `A`.** A consumer of block `A` whose logical operator preserves the label
leaves the resources of block `B` untouched. -/
theorem Transfers.frame_res (lab : Lw → P) (layA : ResLayoutG TA EvA wA)
    (layB : ResLayoutG TB EvB wB)
    (FA : Bits Lw → ∀ a, Matrix (Fin (wA a)) (Fin (wA a)) (ZMod 2))
    (FB : Bits Lw → ∀ b, Matrix (Fin (wB b)) (Fin (wB b)) (ZMod 2))
    {c : Circ (P ⊕ TA)} {V : Op P}
    (h : Transfers c (layA.resEmb lab FA) (cleanEmb P TA) V)
    (hV : ∀ x, labP lab x * V = V * labP lab x) :
    Transfers (c.map (Sum.map id Sum.inl)) ((layA.sum layB).resEmb lab (sumF FA FB))
      ((layB.mapT (Sum.inr : TB → TA ⊕ TB) Sum.inr_injective).resEmb lab FB) V := by
  have hfA := (injective_mapInl : Function.Injective (Sum.map id Sum.inl : P ⊕ TA → P ⊕ (TA ⊕ TB)))
  have hrr : Function.Injective (Sum.inr ∘ Sum.inr : TB → P ⊕ (TA ⊕ TB)) :=
    Sum.inr_injective.comp Sum.inr_injective
  have h1 := Transfers.map hfA h
  rw [cleanEmb_map Sum.inl Sum.inl_injective] at h1
  rw [resEmb_sum, resEmb_mapT_inr]
  refine Transfers.frame_sel lab (Sum.inl ∘ lab) (Sum.inr ∘ Sum.inr) hrr
    (fun l b => Sum.inl_ne_inr) h1 ?_ ?_ hV ?_ (fun x y => layB.selTheta FB x y)
    (Circ.listOp layB.bellT)
  · intro x
    have e : (labP (Sum.inl ∘ lab : Lw → P ⊕ (TA ⊕ TB)) x) =
        liftOp (Sum.map id Sum.inl) (labP (Sum.inl ∘ lab : Lw → P ⊕ TA) x) := by
      rw [← labP_eq_liftOp hfA]; rfl
    rw [e, ← Matrix.mul_assoc, liftOp_mul_bemb_zeroExt hfA, Matrix.mul_assoc, resEmb_labP,
      Matrix.mul_assoc]
  · intro x
    exact labP_mul_cleanEmb lab x
  · intro R hR M
    rw [Circ.recs_map hfA, List.mem_map] at hR
    obtain ⟨R₀, -, rfl⟩ := hR
    apply liftOp_comm hfA hrr
    intro a b
    rcases a with p | t <;> simp

/-- Transport of a consumer of block `B` into the temporaries `TA ⊕ TB` (block `A` clean). -/
theorem Transfers.mapT_res (lab : Lw → P) (layB : ResLayoutG TB EvB wB)
    (FB : Bits Lw → ∀ b, Matrix (Fin (wB b)) (Fin (wB b)) (ZMod 2))
    {c : Circ (P ⊕ TB)} {V : Op P}
    (h : Transfers c (layB.resEmb lab FB) (cleanEmb P TB) V) :
    Transfers (c.map (Sum.map id (Sum.inr : TB → TA ⊕ TB)))
      ((layB.mapT (Sum.inr : TB → TA ⊕ TB) Sum.inr_injective).resEmb lab FB)
      (cleanEmb P (TA ⊕ TB)) V := by
  have h1 := Transfers.map
    (injective_mapInr : Function.Injective (Sum.map id Sum.inr : P ⊕ TB → P ⊕ (TA ⊕ TB))) h
  rw [cleanEmb_map Sum.inr Sum.inr_injective, ← resEmb_mapT] at h1
  exact h1

/-- **Two consumers in sequence** on a sum layout. -/
theorem Transfers.seq_res (lab : Lw → P) (layA : ResLayoutG TA EvA wA)
    (layB : ResLayoutG TB EvB wB)
    (FA : Bits Lw → ∀ a, Matrix (Fin (wA a)) (Fin (wA a)) (ZMod 2))
    (FB : Bits Lw → ∀ b, Matrix (Fin (wB b)) (Fin (wB b)) (ZMod 2))
    {cA : Circ (P ⊕ TA)} {cB : Circ (P ⊕ TB)} {VA VB : Op P}
    (hA : Transfers cA (layA.resEmb lab FA) (cleanEmb P TA) VA)
    (hB : Transfers cB (layB.resEmb lab FB) (cleanEmb P TB) VB)
    (hVA : ∀ x, labP lab x * VA = VA * labP lab x) :
    Transfers ((cA.map (Sum.map id Sum.inl)).seq (cB.map (Sum.map id Sum.inr)))
      ((layA.sum layB).resEmb lab (sumF FA FB)) (cleanEmb P (TA ⊕ TB)) (VB * VA) :=
  Transfers.seq (Transfers.frame_res lab layA layB FA FB hA hVA) (Transfers.mapT_res lab layB FB hB)

/-- **Frame for a resource-free step** (signal reflections, phases, label gadgets): a circuit on
the persistent wires and clean ancillas `TA` whose logical operator preserves the label leaves
the resources of block `B` untouched. -/
theorem Transfers.frame_clean (lab : Lw → P) (layB : ResLayoutG TB EvB wB)
    (FB : Bits Lw → ∀ b, Matrix (Fin (wB b)) (Fin (wB b)) (ZMod 2))
    {c : Circ (P ⊕ TA)} {V : Op P}
    (h : Transfers c (cleanEmb P TA) (cleanEmb P TA) V)
    (hV : ∀ x, labP lab x * V = V * labP lab x) :
    Transfers (c.map (Sum.map id Sum.inl))
      ((layB.mapT (Sum.inr : TB → TA ⊕ TB) Sum.inr_injective).resEmb lab FB)
      ((layB.mapT (Sum.inr : TB → TA ⊕ TB) Sum.inr_injective).resEmb lab FB) V := by
  have hfA := (injective_mapInl : Function.Injective (Sum.map id Sum.inl : P ⊕ TA → P ⊕ (TA ⊕ TB)))
  have hrr : Function.Injective (Sum.inr ∘ Sum.inr : TB → P ⊕ (TA ⊕ TB)) :=
    Sum.inr_injective.comp Sum.inr_injective
  have h1 := Transfers.map hfA h
  rw [cleanEmb_map Sum.inl Sum.inl_injective] at h1
  rw [resEmb_mapT_inr]
  refine Transfers.frame_sel lab (Sum.inl ∘ lab) (Sum.inr ∘ Sum.inr) hrr
    (fun l b => Sum.inl_ne_inr) h1 (fun x => labP_mul_cleanEmb lab x)
    (fun x => labP_mul_cleanEmb lab x) hV ?_ (fun x y => layB.selTheta FB x y)
    (Circ.listOp layB.bellT)
  intro R hR M
  rw [Circ.recs_map hfA, List.mem_map] at hR
  obtain ⟨R₀, -, rfl⟩ := hR
  apply liftOp_comm hfA hrr
  intro a b
  rcases a with p | t <;> simp

/-- Label preservation of a selection `selOpG` (logical operators of consumers). -/
lemma selOpG_labP' {R : Type*} [Fintype R] [DecidableEq R] (W : Bits Lw → Op R) (x : Bits Lw) :
    labP (Sum.inl : Lw → Lw ⊕ R) x * selOpG W = selOpG W * labP Sum.inl x :=
  selOpG_labP W x

end Consume

/-! ### Spectator persistent wires -/

section Spectator

variable {P P₂ T : Type*} [Fintype P] [DecidableEq P] [Fintype P₂] [DecidableEq P₂]
  [Fintype T] [DecidableEq T]

lemma clean_comp_map (f : P → P₂) (x : Bits P₂) :
    (Sum.elim x (fun _ => false) : Bits (P₂ ⊕ T)) ∘ Sum.map f id =
      Sum.elim (x ∘ f) (fun _ => false) := by
  funext v; rcases v with p | t <;> rfl

lemma agreeOff_map_clean_iff {f : P → P₂} (z : Bits (P₂ ⊕ T)) (x : Bits P₂) :
    AgreeOff (Sum.map f id : P ⊕ T → P₂ ⊕ T) z (Sum.elim x fun _ => false) ↔
      AgreeOff f (z ∘ Sum.inl) x := by
  constructor
  · intro h p hp
    apply h (Sum.inl p)
    rintro ⟨a, ha⟩
    rcases a with a | a
    · exact hp ⟨a, Sum.inl_injective ha⟩
    · cases ha
  · intro h v hv
    rcases v with p | t
    · exact h p fun ⟨a, ha⟩ => hv ⟨Sum.inl a, by simp [ha]⟩
    · exact absurd ⟨Sum.inr t, rfl⟩ hv

/-- An operator that maps clean temporaries to clean temporaries, acting as `Z` on the
persistent wires, keeps doing so in the presence of spectator persistent wires. -/
lemma liftOp_mul_cleanEmb_of (f : P → P₂) (hf : Function.Injective f) {Y : Op (P ⊕ T)}
    {Z : Op P} (h : Y * cleanEmb P T = cleanEmb P T * Z) :
    liftOp (Sum.map f id) Y * cleanEmb P₂ T = cleanEmb P₂ T * liftOp f Z := by
  have hF : Function.Injective (Sum.map f id : P ⊕ T → P₂ ⊕ T) :=
    Sum.map_injective.2 ⟨hf, Function.injective_id⟩
  have hY : ∀ u v, Y u (Sum.elim v fun _ => false) =
      if u ∘ Sum.inr = (fun _ => false) then Z (u ∘ Sum.inl) v else 0 := by
    intro u v
    have := congrFun (congrFun h u) v
    unfold cleanEmb at this
    rw [mul_bemb_apply, bemb_mul_apply] at this
    rw [this]
    by_cases hu : u ∘ Sum.inr = fun _ => false
    · rw [if_pos hu, Finset.sum_eq_single (u ∘ Sum.inl)]
      · rw [if_pos]
        funext w; rcases w with p | t
        · rfl
        · exact congrFun hu t
      · intro b _ hb
        rw [if_neg]
        intro hub; apply hb; rw [hub]; rfl
      · simp
    · rw [if_neg hu]
      apply Finset.sum_eq_zero
      intro b _
      rw [if_neg]
      intro hub; apply hu; rw [hub]; rfl
  ext z x
  unfold cleanEmb
  rw [mul_bemb_apply, bemb_mul_apply, liftOp_apply hF, clean_comp_map, hY]
  have hzr : (z ∘ Sum.map f id) ∘ Sum.inr = z ∘ Sum.inr := rfl
  have hzl : (z ∘ Sum.map f id) ∘ Sum.inl = z ∘ Sum.inl ∘ f := rfl
  rw [hzr, hzl]
  by_cases hz : z ∘ Sum.inr = fun _ => false
  · have hzc : z = Sum.elim (z ∘ Sum.inl) (fun _ => false) := by
      funext w
      rcases w with p | t
      · rfl
      · exact congrFun hz t
    rw [Finset.sum_eq_single (z ∘ Sum.inl)]
    · rw [if_pos hzc, liftOp_apply hf]
      by_cases ha : AgreeOff f (z ∘ Sum.inl) x
      · rw [if_pos ((agreeOff_map_clean_iff z x).2 ha), if_pos hz, if_pos ha]; rfl
      · rw [if_neg (mt (agreeOff_map_clean_iff z x).1 ha), if_neg ha]
    · intro b _ hb
      rw [if_neg]
      intro hzb; apply hb; rw [hzb]; rfl
    · simp
  · rw [Finset.sum_eq_zero]
    · split_ifs <;> rfl
    · intro b _
      rw [if_neg]
      intro hzb; apply hz; rw [hzb]; rfl

/-- **Spectator persistent wires.** A transfer whose input is a square operator applied to the
clean embedding is transported along an injective map of the persistent wires; the new
persistent wires are untouched (logical operator `liftOp f V`). -/
theorem Transfers.spectator (f : P → P₂) (hf : Function.Injective f) {c : Circ (P ⊕ T)}
    {Y : Op (P ⊕ T)} {V : Op P}
    (h : Transfers c (Y * cleanEmb P T) (cleanEmb P T) V) :
    Transfers (c.map (Sum.map f id)) (liftOp (Sum.map f id) Y * cleanEmb P₂ T)
      (cleanEmb P₂ T) (liftOp f V) := by
  have hF : Function.Injective (Sum.map f id : P ⊕ T → P₂ ⊕ T) :=
    Sum.map_injective.2 ⟨hf, Function.injective_id⟩
  obtain ⟨γ, h0, h1, hγ⟩ := h
  refine ⟨γ, h0, h1, ?_⟩
  rw [Circ.recs_map hF, List.forall₂_map_left_iff]
  refine hγ.imp fun R g hRg => ?_
  have hRg' : (R * Y) * cleanEmb P T = cleanEmb P T * (((g : ℝ) : ℂ) • V) := by
    rw [Matrix.mul_assoc, hRg, Matrix.mul_smul]
  have := liftOp_mul_cleanEmb_of f hf hRg'
  rw [← Matrix.mul_assoc, ← liftOp_mul hF, this, liftOp_smul hf, Matrix.mul_smul]

variable {Lw : Type*} [Fintype Lw] [DecidableEq Lw] {Ev : Type*} [Fintype Ev] [DecidableEq Ev]
  {w : Ev → ℕ}

/-- The square part of a resource input transports along spectator wires. -/
lemma liftOp_resPrep (f : P → P₂) (hf : Function.Injective f) (lab : Lw → P)
    (lay : ResLayoutG T Ev w) (Fm : Bits Lw → ∀ e, Matrix (Fin (w e)) (Fin (w e)) (ZMod 2)) :
    liftOp (Sum.map f id) (lay.selMod lab Fm * Circ.listOp (lay.bellGates (P := P))) =
      lay.selMod (f ∘ lab) Fm * Circ.listOp (lay.bellGates (P := P₂)) := by
  have hF : Function.Injective (Sum.map f id : P ⊕ T → P₂ ⊕ T) :=
    Sum.map_injective.2 ⟨hf, Function.injective_id⟩
  rw [liftOp_mul hF, ResLayoutG.selMod_eq, ResLayoutG.selMod_eq, liftOp_mono_id' hF,
    ResLayoutG.listOp_bellGates, ResLayoutG.listOp_bellGates, ← liftOp_comp hF Sum.inr_injective]
  rfl

/-- **Spectator wires for consumers.** -/
theorem Transfers.spectator_res (f : P → P₂) (hf : Function.Injective f) (lab : Lw → P)
    (lay : ResLayoutG T Ev w) (Fm : Bits Lw → ∀ e, Matrix (Fin (w e)) (Fin (w e)) (ZMod 2))
    {c : Circ (P ⊕ T)} {V : Op P}
    (h : Transfers c (lay.resEmb lab Fm) (cleanEmb P T) V) :
    Transfers (c.map (Sum.map f id)) (lay.resEmb (f ∘ lab) Fm) (cleanEmb P₂ T)
      (liftOp f V) := by
  unfold ResLayoutG.resEmb at h ⊢
  have := Transfers.spectator f hf h
  rwa [liftOp_resPrep f hf lab lay Fm] at this

end Spectator

end Graded
