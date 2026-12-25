import GradedSynthesis.Phys.Cons

/-!
# Computed wires

A classical gate list `comp` on `(Lw ⊕ X) ⊕ (K ⊕ S)` that never changes the persistent wires and,
on clean `K ⊕ S`, writes a function `g` of the persistent wires into `K` (leaving `S` clean) turns
a consumer that treats `K` as persistent wires into a consumer on `Lw ⊕ X`:
`comp`, the consumer, `comp` reversed.

* `LCons.computedR`: `K` joins the remaining wires (`Lw ⊕ (K ⊕ X)`); the consumer's operator must
  be a selection over `K` whose slices preserve `g`.
* `LCons.computedL`: `K` joins the label (`(Lw ⊕ K) ⊕ X`); `g` depends on the label only.
-/

open Matrix

set_option linter.unusedSectionVars false

namespace Graded

namespace Node

variable {Lw X : Type} [Fintype Lw] [DecidableEq Lw] [Fintype X] [DecidableEq X]
variable {Ev : Type} [Fintype Ev] [DecidableEq Ev] {w : Ev → ℕ}
variable {K S T : Type} [Fintype K] [DecidableEq K] [Fintype S] [DecidableEq S] [Fintype T]
  [DecidableEq T]

/-! ### The computation step -/

/-- Placement of the computation wires. -/
def psiW : (Lw ⊕ X) ⊕ (K ⊕ S) → (Lw ⊕ X) ⊕ ((K ⊕ S) ⊕ T)
  | .inl p => .inl p
  | .inr q => .inr (.inl q)

omit [Fintype Lw] [DecidableEq Lw] [Fintype X] [DecidableEq X] [Fintype K] [DecidableEq K]
  [Fintype S] [DecidableEq S] [Fintype T] [DecidableEq T] in
lemma psiW_injective : Function.Injective (psiW : (Lw ⊕ X) ⊕ (K ⊕ S) → _ ⊕ ((K ⊕ S) ⊕ T)) := by
  rintro (a | a) (b | b) h <;> simp_all [psiW]

/-- The loaded state: persistent `y`, computed `k`, everything else clean. -/
def loaded (k : Bits K) (y : Bits (Lw ⊕ X)) : Bits ((Lw ⊕ X) ⊕ ((K ⊕ S) ⊕ T)) :=
  Sum.elim y (Sum.elim (Sum.elim k fun _ => false) fun _ => false)

/-- The classical permutation of a computation, lifted. -/
lemma listOp_comp_psi (comp : List (Gate ((Lw ⊕ X) ⊕ (K ⊕ S))))
    (hcl : ∀ g ∈ comp, Circ.Classical g) :
    Circ.listOp (comp.map (Gate.map (psiW (T := T)))) =
      mono (fun z => Function.extend psiW (Circ.listFn comp (z ∘ psiW)) z) fun _ => 1 := by
  rw [Circ.listOp_map psiW_injective, Circ.listOp_classical _ hcl, liftOp_mono psiW_injective]

lemma extend_psi_inl (u : Bits ((Lw ⊕ X) ⊕ (K ⊕ S))) (z : Bits ((Lw ⊕ X) ⊕ ((K ⊕ S) ⊕ T)))
    (p : Lw ⊕ X) : Function.extend psiW u z (.inl p) = u (.inl p) :=
  psiW_injective.extend_apply u z (.inl p)

lemma extend_psi_inr_inl (u : Bits ((Lw ⊕ X) ⊕ (K ⊕ S))) (z : Bits ((Lw ⊕ X) ⊕ ((K ⊕ S) ⊕ T)))
    (q : K ⊕ S) : Function.extend psiW u z (.inr (.inl q)) = u (.inr q) :=
  psiW_injective.extend_apply u z (.inr q)

omit [Fintype Lw] [DecidableEq Lw] [Fintype X] [DecidableEq X] [Fintype K] [DecidableEq K]
  [Fintype S] [DecidableEq S] [DecidableEq T] in
lemma extend_psi_inr_inr (u : Bits ((Lw ⊕ X) ⊕ (K ⊕ S))) (z : Bits ((Lw ⊕ X) ⊕ ((K ⊕ S) ⊕ T)))
    (t : T) : Function.extend psiW u z (.inr (.inr t)) = z (.inr (.inr t)) := by
  apply Function.extend_apply'
  rintro ⟨a, ha⟩
  rcases a with a | a <;> cases ha

/-- On the clean input the computation loads `g`. -/
lemma comp_mul_clean (comp : List (Gate ((Lw ⊕ X) ⊕ (K ⊕ S))))
    (hcl : ∀ g ∈ comp, Circ.Classical g) (g : Bits (Lw ⊕ X) → Bits K)
    (hK : ∀ y : Bits (Lw ⊕ X), Circ.listFn comp (Sum.elim y fun _ => false) =
      Sum.elim y (Sum.elim (g y) fun _ => false)) :
    Circ.listOp (comp.map (Gate.map (psiW (T := T)))) * cleanEmb (Lw ⊕ X) ((K ⊕ S) ⊕ T) =
      bemb fun y => loaded (S := S) (T := T) (g y) y := by
  rw [listOp_comp_psi comp hcl]
  unfold cleanEmb bemb
  rw [mono_mul_mono]
  congr 1
  · funext y
    simp only [Function.comp_apply]
    have hy : ((Sum.elim y fun _ => false : Bits ((Lw ⊕ X) ⊕ ((K ⊕ S) ⊕ T))) ∘ psiW) =
        Sum.elim y fun _ => false := by
      funext v; rcases v with p | q <;> rfl
    rw [hy, hK]
    funext v
    rcases v with p | (q | t)
    · rw [extend_psi_inl]; rfl
    · rw [extend_psi_inr_inl]; rfl
    · rw [extend_psi_inr_inr]; rfl
  · funext y; simp

/-- The uncomputation returns the loaded state to the clean input. -/
lemma uncomp_mul_loaded (comp : List (Gate ((Lw ⊕ X) ⊕ (K ⊕ S))))
    (hcl : ∀ g ∈ comp, Circ.Classical g) (g : Bits (Lw ⊕ X) → Bits K)
    (hK : ∀ y : Bits (Lw ⊕ X), Circ.listFn comp (Sum.elim y fun _ => false) =
      Sum.elim y (Sum.elim (g y) fun _ => false)) :
    Circ.listOp (comp.reverse.map (Gate.map (psiW (T := T)))) *
        (bemb fun y => loaded (S := S) (T := T) (g y) y) =
      cleanEmb (Lw ⊕ X) ((K ⊕ S) ⊕ T) := by
  rw [listOp_comp_psi comp.reverse (Circ.classical_reverse hcl)]
  unfold cleanEmb bemb
  rw [mono_mul_mono]
  congr 1
  · funext y
    simp only [Function.comp_apply]
    have hy : ((loaded (S := S) (T := T) (g y) y) ∘ psiW) =
        Sum.elim y (Sum.elim (g y) fun _ => false) := by
      funext v; rcases v with p | (k | s) <;> rfl
    rw [hy, ← hK, Circ.listFn_reverse_apply]
    funext v
    rcases v with p | (q | t)
    · rw [extend_psi_inl]; rfl
    · rw [extend_psi_inr_inl]; rfl
    · rw [extend_psi_inr_inr]; rfl
  · funext y; simp

/-- A permutation that preserves a diagonal phase commutes with it. -/
lemma mono_perm_comm_mono_id {ι : Type*} [Fintype ι] [DecidableEq ι] (π : Bits ι → Bits ι)
    (θ : Bits ι → ℂ) (h : ∀ z, θ (π z) = θ z) :
    (mono π fun _ => 1 : Op ι) * mono id θ = mono id θ * mono π fun _ => 1 := by
  rw [mono_mul_mono, mono_mul_mono]
  congr 1
  funext z
  simp [h]


/-! ### Generic facts -/

lemma TransfersW.mul_right {ι : Type*} [Fintype ι] [DecidableEq ι] {Kt Kt' Ko : Type*}
    [Fintype Kt'] [Fintype Kt] [Fintype Ko] {c : Circ ι}
    {E : Matrix (Bits ι) Kt ℂ} {E' : Matrix (Bits ι) Kt' ℂ} {V : Matrix Kt' Kt ℂ} {wt : ℝ}
    (h : TransfersW c E E' V wt) {N : Matrix Kt Ko ℂ} {N' : Matrix Kt' Ko ℂ}
    {Y : Matrix Ko Ko ℂ} (hV : V * N = N' * Y) : TransfersW c (E * N) (E' * N') Y wt := by
  obtain ⟨γ, h0, h1, hγ⟩ := h
  refine ⟨γ, h0, h1, hγ.imp fun R g hR => ?_⟩
  rw [← Matrix.mul_assoc, hR, Matrix.smul_mul, Matrix.mul_assoc, hV, Matrix.mul_assoc]

/-- The selected phase only reads the output registers. -/
lemma selTheta_congr {T' Ev' Lw' : Type*} {w' : Ev' → ℕ} [Fintype Ev'] (lay : ResLayoutG T' Ev' w')
    (F' : Bits Lw' → ∀ e, Matrix (Fin (w' e)) (Fin (w' e)) (ZMod 2)) (x : Bits Lw')
    (y y' : Bits T') (h : ∀ e i, y (lay.O e i) = y' (lay.O e i)) :
    lay.selTheta F' x y = lay.selTheta F' x y' := by
  unfold ResLayoutG.selTheta
  simp only [h]

/-- The resource input of a layout transported into `(K ⊕ S) ⊕ T`. -/
lemma resEmb_mapT_inr_eq (lay : ResLayoutG T Ev w)
    (F : Bits Lw → ∀ e, Matrix (Fin (w e)) (Fin (w e)) (ZMod 2)) :
    (lay.mapT (Sum.inr : T → (K ⊕ S) ⊕ T) Sum.inr_injective).resEmb
        (Sum.inl : Lw → Lw ⊕ X) F =
      mono id (fun z => lay.selTheta F (z ∘ Sum.inl ∘ Sum.inl) (z ∘ Sum.inr ∘ Sum.inr)) *
        liftOp (Sum.inr ∘ Sum.inr : T → (Lw ⊕ X) ⊕ ((K ⊕ S) ⊕ T)) (Circ.listOp lay.bellT) *
        cleanEmb (Lw ⊕ X) ((K ⊕ S) ⊕ T) := by
  rw [ResLayoutG.resEmb_eq, ResLayoutG.bellT_mapT, Circ.listOp_map Sum.inr_injective,
    ← liftOp_comp Sum.inr_injective Sum.inr_injective]
  rfl

/-! ### Rest extension -/

/-- Placement of the inner wires (rest extension). -/
def phiR : (Lw ⊕ (K ⊕ X)) ⊕ T → (Lw ⊕ X) ⊕ ((K ⊕ S) ⊕ T)
  | .inl (.inl l) => .inl (.inl l)
  | .inl (.inr (.inl k)) => .inr (.inl (.inl k))
  | .inl (.inr (.inr x)) => .inl (.inr x)
  | .inr t => .inr (.inr t)

omit [Fintype Lw] [DecidableEq Lw] [Fintype X] [DecidableEq X] [Fintype K] [DecidableEq K]
  [Fintype S] [DecidableEq S] [Fintype T] [DecidableEq T] in
lemma phiR_injective :
    Function.Injective (phiR : (Lw ⊕ (K ⊕ X)) ⊕ T → (Lw ⊕ X) ⊕ ((K ⊕ S) ⊕ T)) := by
  rintro ((a | a | a) | a) ((b | b | b) | b) h <;> simp_all [phiR]

/-- The loading map of the rest extension. -/
def loadR (g : Bits Lw → Bits X → Bits K) (y : Bits (Lw ⊕ X)) : Bits (Lw ⊕ (K ⊕ X)) :=
  Sum.elim (y ∘ Sum.inl) (Sum.elim (g (y ∘ Sum.inl) (y ∘ Sum.inr)) (y ∘ Sum.inr))

lemma phiR_clean_load (g : Bits Lw → Bits X → Bits K) :
    bemb (zeroExt (phiR (S := S) (T := T))) * cleanEmb (Lw ⊕ (K ⊕ X)) T * bemb (loadR g) =
      bemb fun y => loaded (S := S) (T := T) (g (y ∘ Sum.inl) (y ∘ Sum.inr)) y := by
  unfold cleanEmb
  rw [bemb_mul_bemb, bemb_mul_bemb]
  congr 1
  funext y
  simp only [Function.comp_apply]
  funext v
  rcases v with (l | x) | ((k | s) | t)
  · exact zeroExt_apply_image phiR_injective _ (.inl (.inl l))
  · exact zeroExt_apply_image phiR_injective _ (.inl (.inr (.inr x)))
  · exact zeroExt_apply_image phiR_injective _ (.inl (.inr (.inl k)))
  · exact zeroExt_apply_of_not_mem _ _ (by
      rintro ⟨a, ha⟩; rcases a with ((a | a | a) | a) <;> cases ha)
  · exact zeroExt_apply_image phiR_injective _ (.inr t)

lemma phiR_resEmb (lay : ResLayoutG T Ev w)
    (F : Bits Lw → ∀ e, Matrix (Fin (w e)) (Fin (w e)) (ZMod 2)) (g : Bits Lw → Bits X → Bits K) :
    bemb (zeroExt (phiR (S := S) (T := T))) * lay.resEmb (Sum.inl : Lw → Lw ⊕ (K ⊕ X)) F *
        bemb (loadR g) =
      mono id (fun z => lay.selTheta F (z ∘ Sum.inl ∘ Sum.inl) (z ∘ Sum.inr ∘ Sum.inr)) *
        liftOp (Sum.inr ∘ Sum.inr : T → (Lw ⊕ X) ⊕ ((K ⊕ S) ⊕ T)) (Circ.listOp lay.bellT) *
        bemb fun y => loaded (S := S) (T := T) (g (y ∘ Sum.inl) (y ∘ Sum.inr)) y := by
  rw [ResLayoutG.resEmb_eq, ← phiR_clean_load g]
  simp only [← Matrix.mul_assoc]
  congr 2
  have e1 := (liftOp_mul_bemb_zeroExt (phiR_injective (Lw := Lw) (X := X) (K := K) (S := S)
    (T := T)) (mono id fun z => lay.selTheta F (z ∘ Sum.inl ∘ Sum.inl) (z ∘ Sum.inr))).symm
  have e2 := (liftOp_mul_bemb_zeroExt (phiR_injective (Lw := Lw) (X := X) (K := K) (S := S)
    (T := T)) (liftOp Sum.inr (Circ.listOp lay.bellT))).symm
  rw [e1, Matrix.mul_assoc, e2, ← Matrix.mul_assoc, liftOp_mono_id' phiR_injective,
    ← liftOp_comp phiR_injective Sum.inr_injective]
  rfl

omit [Fintype Lw] [DecidableEq Lw] [Fintype X] [DecidableEq X] [Fintype K] [DecidableEq K] in
lemma loadR_injective (g : Bits Lw → Bits X → Bits K) : Function.Injective (loadR g) := by
  intro y y' h
  funext v
  rcases v with l | x
  · exact congrFun h (.inl l)
  · exact congrFun h (.inr (.inr x))

/-- Left multiplication by the loading embedding. -/
lemma bemb_loadR_mul_apply {γ : Type*} (g : Bits Lw → Bits X → Bits K)
    (A : Matrix (Bits (Lw ⊕ X)) γ ℂ) (z : Bits (Lw ⊕ (K ⊕ X))) (c : γ) :
    (bemb (loadR g) * A) z c =
      if z ∘ Sum.inr ∘ Sum.inl = g (z ∘ Sum.inl) (z ∘ Sum.inr ∘ Sum.inr) then
        A (Sum.elim (z ∘ Sum.inl) (z ∘ Sum.inr ∘ Sum.inr)) c else 0 := by
  rw [bemb_mul_apply]
  by_cases hz : z ∘ Sum.inr ∘ Sum.inl = g (z ∘ Sum.inl) (z ∘ Sum.inr ∘ Sum.inr)
  · rw [if_pos hz, Finset.sum_eq_single (Sum.elim (z ∘ Sum.inl) (z ∘ Sum.inr ∘ Sum.inr))]
    · rw [if_pos]
      funext v
      rcases v with l | (k | x)
      · rfl
      · exact congrFun hz k
      · rfl
    · intro u _ hu
      rw [if_neg]
      rintro rfl
      apply hu
      funext v
      rcases v with l | x <;> rfl
    · simp
  · rw [if_neg hz]
    apply Finset.sum_eq_zero
    intro u _
    rw [if_neg]
    rintro rfl
    exact hz rfl

/-- Compatibility of a selection over the computed wires with the loading map. -/
lemma compatR (g : Bits Lw → Bits X → Bits K) (W : Bits Lw → Bits K → Op X)
    (hW : ∀ x k r r', W x k r r' ≠ 0 → g x r = g x r') :
    selOpG (fun x => selOpG (W x)) * bemb (loadR g) =
      bemb (loadR g) * selOpG (fun x => Matrix.of fun r r' => W x (g x r) r r') := by
  ext z y
  rw [mul_bemb_apply, bemb_loadR_mul_apply]
  simp only [selOpG, Matrix.of_apply, loadR, Sum.elim_comp_inl, Sum.elim_comp_inr,
    Function.comp_apply]
  by_cases hl : z ∘ Sum.inl = y ∘ Sum.inl
  · simp only [hl, if_true]
    by_cases h1 : z ∘ Sum.inr ∘ Sum.inl = g (y ∘ Sum.inl) (y ∘ Sum.inr)
    · rw [show (z ∘ Sum.inr) ∘ Sum.inl = z ∘ Sum.inr ∘ Sum.inl from rfl, if_pos h1]
      by_cases h2 : z ∘ Sum.inr ∘ Sum.inl = g (y ∘ Sum.inl) (z ∘ Sum.inr ∘ Sum.inr)
      · rw [if_pos h2, ← h2]; rfl
      · rw [if_neg h2]
        by_contra hne
        apply h2
        rw [h1]
        exact (hW _ _ _ _ hne).symm
    · rw [show (z ∘ Sum.inr) ∘ Sum.inl = z ∘ Sum.inr ∘ Sum.inl from rfl, if_neg h1]
      by_cases h2 : z ∘ Sum.inr ∘ Sum.inl = g (y ∘ Sum.inl) (z ∘ Sum.inr ∘ Sum.inr)
      · rw [if_pos h2]
        by_contra hne
        apply h1
        rw [h2]
        exact hW _ _ _ _ (Ne.symm hne)
      · rw [if_neg h2]
  · rw [if_neg hl]
    split_ifs <;> rfl

/-- **Computed wires joining the remaining wires.** -/
@[irreducible] noncomputable def LCons.computedR (comp : List (Gate ((Lw ⊕ X) ⊕ (K ⊕ S))))
    (hcl : ∀ g ∈ comp, Circ.Classical g) (g : Bits Lw → Bits X → Bits K)
    (hP : ∀ (z : Bits ((Lw ⊕ X) ⊕ (K ⊕ S))) (v : Lw ⊕ X), Circ.listFn comp z (.inl v) = z (.inl v))
    (hK : ∀ y : Bits (Lw ⊕ X), Circ.listFn comp (Sum.elim y fun _ => false) =
      Sum.elim y (Sum.elim (g (y ∘ Sum.inl) (y ∘ Sum.inr)) fun _ => false))
    {F : Bits Lw → ∀ e, Matrix (Fin (w e)) (Fin (w e)) (ZMod 2)}
    {W : Bits Lw → Bits K → Op X} {tc wc sc : ℝ}
    (h : LCons Lw (K ⊕ X) Ev w F (fun x => selOpG (W x)) tc wc sc)
    (hW : ∀ x k r r', W x k r r' ≠ 0 → g x r = g x r') :
    LCons Lw X Ev w F (fun x => Matrix.of fun r r' => W x (g x r) r r')
      (tc + 2 * ((comp.map Gate.cost).sum : ℝ)) (wc + Fintype.card K + Fintype.card S)
      (sc + 2 * comp.length) := by
  obtain ⟨T, _, _, lay, c, hc, ht, hwd, hd⟩ := h
  set g' : Bits (Lw ⊕ X) → Bits K := fun y => g (y ∘ Sum.inl) (y ∘ Sum.inr) with hg'
  -- step A: the computation
  have hA : Transfers (Circ.ofList (comp.map (Gate.map (psiW (T := T)))))
      ((lay.mapT (Sum.inr : T → (K ⊕ S) ⊕ T) Sum.inr_injective).resEmb (Sum.inl : Lw → Lw ⊕ X) F)
      (bemb (zeroExt (phiR (S := S) (T := T))) * lay.resEmb (Sum.inl : Lw → Lw ⊕ (K ⊕ X)) F *
        bemb (loadR g)) 1 := by
    apply transfers_ofList
    rw [Matrix.mul_one, resEmb_mapT_inr_eq, phiR_resEmb]
    simp only [← Matrix.mul_assoc]
    rw [listOp_comp_psi comp hcl, mono_perm_comm_mono_id]
    · rw [Matrix.mul_assoc (mono id _), ← listOp_comp_psi comp hcl, Circ.listOp_map psiW_injective,
        liftOp_comm psiW_injective (Sum.inr_injective.comp Sum.inr_injective)
          (by rintro (a | a) b <;> simp [psiW])]
      rw [Matrix.mul_assoc, Matrix.mul_assoc, ← Circ.listOp_map psiW_injective,
        comp_mul_clean comp hcl g' (fun y => hK y), ← Matrix.mul_assoc]
    · intro z
      congr 1
      · funext l
        show Function.extend psiW _ z (Sum.inl (Sum.inl l)) = z (Sum.inl (Sum.inl l))
        rw [extend_psi_inl, hP]
        rfl
      · funext t
        show Function.extend psiW _ z (Sum.inr (Sum.inr t)) = z (Sum.inr (Sum.inr t))
        rw [extend_psi_inr_inr]
  -- step B: the consumer on the loaded wires
  have hB := TransfersW.mul_right (Transfers.map (phiR_injective (S := S)) hc)
    (N := bemb (loadR g)) (N' := bemb (loadR g))
    (Y := selOpG fun x => Matrix.of fun r r' => W x (g x r) r r') (compatR g W hW)
  -- step C: the uncomputation
  have hC : Transfers (Circ.ofList (comp.reverse.map (Gate.map (psiW (T := T)))))
      (bemb (zeroExt (phiR (S := S) (T := T))) * cleanEmb (Lw ⊕ (K ⊕ X)) T * bemb (loadR g))
      (cleanEmb (Lw ⊕ X) ((K ⊕ S) ⊕ T)) 1 := by
    apply transfers_ofList
    rw [Matrix.mul_one, phiR_clean_load g]
    exact uncomp_mul_loaded comp hcl g' (fun y => hK y)
  have hAll := Transfers.seq hA (Transfers.seq hB hC)
  rw [Matrix.one_mul, Matrix.mul_one] at hAll
  refine ⟨(K ⊕ S) ⊕ T, inferInstance, inferInstance,
    lay.mapT (Sum.inr : T → (K ⊕ S) ⊕ T) Sum.inr_injective, _, hAll, ?_, ?_,
    ((Describes.ofList _).seq ((hd.map _).seq (Describes.ofList _))).mono ?_⟩
  · simp only [Circ.tcount_seq, Circ.tcount_map, Circ.tcount_ofList, List.map_map]
    have e1 : (Gate.cost ∘ Gate.map (psiW (Lw := Lw) (X := X) (K := K) (S := S) (T := T))) =
        Gate.cost := by
      funext g; exact Gate.cost_map _ g
    rw [e1, List.map_reverse, List.sum_reverse]
    push_cast
    linarith
  · rw [Fintype.card_sum, Fintype.card_sum]
    push_cast
    linarith
  · simp only [List.length_map, List.length_reverse]
    linarith

/-! ### Label extension -/

/-- Placement of the inner wires (label extension). -/
def phiL : ((Lw ⊕ K) ⊕ X) ⊕ T → (Lw ⊕ X) ⊕ ((K ⊕ S) ⊕ T)
  | .inl (.inl (.inl l)) => .inl (.inl l)
  | .inl (.inl (.inr k)) => .inr (.inl (.inl k))
  | .inl (.inr x) => .inl (.inr x)
  | .inr t => .inr (.inr t)

lemma phiL_injective :
    Function.Injective (phiL : ((Lw ⊕ K) ⊕ X) ⊕ T → (Lw ⊕ X) ⊕ ((K ⊕ S) ⊕ T)) := by
  rintro (((a | a) | a) | a) (((b | b) | b) | b) h <;> simp_all [phiL]

/-- The loading map of the label extension. -/
def loadL (g : Bits Lw → Bits K) (y : Bits (Lw ⊕ X)) : Bits ((Lw ⊕ K) ⊕ X) :=
  Sum.elim (Sum.elim (y ∘ Sum.inl) (g (y ∘ Sum.inl))) (y ∘ Sum.inr)

lemma loadL_injective (g : Bits Lw → Bits K) : Function.Injective (loadL (X := X) g) := by
  intro y y' h
  funext v
  rcases v with l | x
  · exact congrFun h (.inl (.inl l))
  · exact congrFun h (.inr x)

lemma phiL_clean_load (g : Bits Lw → Bits K) :
    bemb (zeroExt (phiL (S := S) (T := T))) * cleanEmb ((Lw ⊕ K) ⊕ X) T * bemb (loadL g) =
      bemb fun y => loaded (S := S) (T := T) (g (y ∘ Sum.inl)) y := by
  unfold cleanEmb
  rw [bemb_mul_bemb, bemb_mul_bemb]
  congr 1
  funext y
  simp only [Function.comp_apply]
  funext v
  rcases v with (l | x) | ((k | s) | t)
  · exact zeroExt_apply_image phiL_injective _ (.inl (.inl (.inl l)))
  · exact zeroExt_apply_image phiL_injective _ (.inl (.inr x))
  · exact zeroExt_apply_image phiL_injective _ (.inl (.inl (.inr k)))
  · exact zeroExt_apply_of_not_mem _ _ (by
      rintro ⟨a, ha⟩; rcases a with (((a | a) | a) | a) <;> cases ha)
  · exact zeroExt_apply_image phiL_injective _ (.inr t)

lemma phiL_resEmb (lay : ResLayoutG T Ev w)
    (F' : Bits (Lw ⊕ K) → ∀ e, Matrix (Fin (w e)) (Fin (w e)) (ZMod 2)) (g : Bits Lw → Bits K) :
    bemb (zeroExt (phiL (S := S) (T := T))) * lay.resEmb (Sum.inl : Lw ⊕ K → (Lw ⊕ K) ⊕ X) F' *
        bemb (loadL g) =
      mono id (fun z => lay.selTheta F'
          (Sum.elim (z ∘ Sum.inl ∘ Sum.inl) (z ∘ Sum.inr ∘ Sum.inl ∘ Sum.inl))
          (z ∘ Sum.inr ∘ Sum.inr)) *
        liftOp (Sum.inr ∘ Sum.inr : T → (Lw ⊕ X) ⊕ ((K ⊕ S) ⊕ T)) (Circ.listOp lay.bellT) *
        bemb fun y => loaded (S := S) (T := T) (g (y ∘ Sum.inl)) y := by
  rw [ResLayoutG.resEmb_eq, ← phiL_clean_load g]
  simp only [← Matrix.mul_assoc]
  congr 2
  have e1 := (liftOp_mul_bemb_zeroExt (phiL_injective (Lw := Lw) (X := X) (K := K) (S := S)
    (T := T)) (mono id fun z => lay.selTheta F' (z ∘ Sum.inl ∘ Sum.inl) (z ∘ Sum.inr))).symm
  have e2 := (liftOp_mul_bemb_zeroExt (phiL_injective (Lw := Lw) (X := X) (K := K) (S := S)
    (T := T)) (liftOp Sum.inr (Circ.listOp lay.bellT))).symm
  rw [e1, Matrix.mul_assoc, e2, ← Matrix.mul_assoc, liftOp_mono_id' phiL_injective,
    ← liftOp_comp phiL_injective Sum.inr_injective]
  congr 2
  congr 1
  funext z
  congr 1
  funext v
  rcases v with l | k <;> rfl

/-- Diagonal phases that agree on the support of `Y` act equally on `Y`. -/
lemma mono_id_mul_congr_supp {ι γ : Type*} [Fintype ι] [DecidableEq ι] (θ θ' : Bits ι → ℂ)
    (Y : Matrix (Bits ι) γ ℂ) (h : ∀ z c, Y z c ≠ 0 → θ z = θ' z) :
    mono id θ * Y = mono id θ' * Y := by
  ext z c
  simp only [mono_id_eq_diagonal, Matrix.diagonal_mul]
  by_cases hY : Y z c = 0
  · simp [hY]
  · rw [h z c hY]

lemma compatL (g : Bits Lw → Bits K) (M' : Bits (Lw ⊕ K) → Op X) :
    selOpG M' * bemb (loadL g) =
      bemb (loadL g) * selOpG (fun x => M' (Sum.elim x (g x))) := by
  ext z y
  rw [mul_bemb_apply, bemb_mul_apply]
  by_cases hz : z ∘ Sum.inl ∘ Sum.inr = g (z ∘ Sum.inl ∘ Sum.inl)
  · rw [Finset.sum_eq_single (Sum.elim (z ∘ Sum.inl ∘ Sum.inl) (z ∘ Sum.inr))]
    · have hz' : z = loadL g (Sum.elim (z ∘ Sum.inl ∘ Sum.inl) (z ∘ Sum.inr)) := by
        funext v
        rcases v with (l | k) | x
        · rfl
        · show z (Sum.inl (Sum.inr k)) = g (z ∘ Sum.inl ∘ Sum.inl) k
          exact congrFun hz k
        · rfl
      rw [if_pos hz']
      simp only [selOpG, Matrix.of_apply, loadL, Sum.elim_comp_inl, Sum.elim_comp_inr]
      by_cases hl : z ∘ Sum.inl ∘ Sum.inl = y ∘ Sum.inl
      · have h2 : z ∘ Sum.inl = Sum.elim (y ∘ Sum.inl) (g (y ∘ Sum.inl)) := by
          funext v
          rcases v with l | k
          · exact congrFun hl l
          · rw [← hl]; exact congrFun hz k
        rw [if_pos h2, if_pos hl, h2, hl]
      · rw [if_neg hl, if_neg]
        intro h2
        apply hl
        funext l
        exact congrFun h2 (.inl l)
    · intro u _ hu
      rw [if_neg]
      rintro rfl
      apply hu
      funext v
      rcases v with l | x <;> rfl
    · simp
  · rw [Finset.sum_eq_zero]
    · simp only [selOpG, Matrix.of_apply]
      rw [if_neg]
      intro h2
      apply hz
      have hl : z ∘ Sum.inl ∘ Sum.inl = y ∘ Sum.inl := funext fun l => congrFun h2 (Sum.inl l)
      funext k
      have h3 := congrFun h2 (Sum.inr k)
      simp only [Function.comp_apply, loadL, Sum.elim_inl, Sum.elim_inr] at h3 ⊢
      rw [h3, ← hl]
    · intro u _
      rw [if_neg]
      rintro rfl
      exact hz rfl

/-- **Computed wires joining the label.** -/
@[irreducible] noncomputable def LCons.computedL (comp : List (Gate ((Lw ⊕ X) ⊕ (K ⊕ S))))
    (hcl : ∀ g ∈ comp, Circ.Classical g) (g : Bits Lw → Bits K)
    (hP : ∀ (z : Bits ((Lw ⊕ X) ⊕ (K ⊕ S))) (v : Lw ⊕ X), Circ.listFn comp z (.inl v) = z (.inl v))
    (hK : ∀ y : Bits (Lw ⊕ X), Circ.listFn comp (Sum.elim y fun _ => false) =
      Sum.elim y (Sum.elim (g (y ∘ Sum.inl)) fun _ => false))
    {F' : Bits (Lw ⊕ K) → ∀ e, Matrix (Fin (w e)) (Fin (w e)) (ZMod 2)}
    {M' : Bits (Lw ⊕ K) → Op X} {tc wc sc : ℝ}
    (h : LCons (Lw ⊕ K) X Ev w F' M' tc wc sc) :
    LCons Lw X Ev w (fun x => F' (Sum.elim x (g x))) (fun x => M' (Sum.elim x (g x)))
      (tc + 2 * ((comp.map Gate.cost).sum : ℝ)) (wc + Fintype.card K + Fintype.card S)
      (sc + 2 * comp.length) := by
  obtain ⟨T, _, _, lay, c, hc, ht, hwd, hd⟩ := h
  set g' : Bits (Lw ⊕ X) → Bits K := fun y => g (y ∘ Sum.inl) with hg'
  -- step A: the computation
  have hA : Transfers (Circ.ofList (comp.map (Gate.map (psiW (T := T)))))
      ((lay.mapT (Sum.inr : T → (K ⊕ S) ⊕ T) Sum.inr_injective).resEmb (Sum.inl : Lw → Lw ⊕ X)
        (fun x => F' (Sum.elim x (g x))))
      (bemb (zeroExt (phiL (S := S) (T := T))) *
        lay.resEmb (Sum.inl : Lw ⊕ K → (Lw ⊕ K) ⊕ X) F' * bemb (loadL g)) 1 := by
    apply transfers_ofList
    rw [Matrix.mul_one, resEmb_mapT_inr_eq, phiL_resEmb]
    simp only [← Matrix.mul_assoc]
    rw [listOp_comp_psi comp hcl, mono_perm_comm_mono_id]
    · rw [Matrix.mul_assoc (mono id _), ← listOp_comp_psi comp hcl, Circ.listOp_map psiW_injective,
        liftOp_comm psiW_injective (Sum.inr_injective.comp Sum.inr_injective)
          (by rintro (a | a) b <;> simp [psiW])]
      rw [Matrix.mul_assoc, Matrix.mul_assoc, ← Circ.listOp_map psiW_injective,
        comp_mul_clean comp hcl g' (fun y => hK y)]
      simp only [Matrix.mul_assoc]
      symm
      apply mono_id_mul_congr_supp
      intro z y hne
      rw [Matrix.mul_apply] at hne
      obtain ⟨u, -, hu⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
      have h1 : liftOp (Sum.inr ∘ Sum.inr : T → (Lw ⊕ X) ⊕ ((K ⊕ S) ⊕ T))
          (Circ.listOp lay.bellT) z u ≠ 0 := left_ne_zero_of_mul hu
      have h2 : (bemb fun y => loaded (S := S) (T := T) (g' y) y) u y ≠ 0 :=
        right_ne_zero_of_mul hu
      rw [bemb_apply] at h2
      have hu' : u = loaded (S := S) (T := T) (g' y) y := by
        by_contra hc'; exact h2 (if_neg hc')
      rw [liftOp_apply (Sum.inr_injective.comp Sum.inr_injective)] at h1
      have hag : AgreeOff (Sum.inr ∘ Sum.inr : T → (Lw ⊕ X) ⊕ ((K ⊕ S) ⊕ T)) z u := by
        by_contra hc'; exact h1 (if_neg hc')
      have hl : ∀ l, z (.inl (.inl l)) = y (.inl l) := by
        intro l
        rw [hag (.inl (.inl l)) (by rintro ⟨t, ht⟩; cases ht), hu']
        rfl
      have hk : ∀ k, z (.inr (.inl (.inl k))) = g (y ∘ Sum.inl) k := by
        intro k
        rw [hag (.inr (.inl (.inl k))) (by rintro ⟨t, ht⟩; cases ht), hu']
        rfl
      have hzl : z ∘ Sum.inl ∘ Sum.inl = y ∘ Sum.inl := funext hl
      congr 1
      funext v
      rcases v with l | k
      · rfl
      · show z (.inr (.inl (.inl k))) = g (z ∘ Sum.inl ∘ Sum.inl) k
        rw [hk, hzl]
    · intro z
      congr 1
      · funext l
        show Function.extend psiW _ z (Sum.inl (Sum.inl l)) = z (Sum.inl (Sum.inl l))
        rw [extend_psi_inl, hP]
        rfl
      · funext t
        show Function.extend psiW _ z (Sum.inr (Sum.inr t)) = z (Sum.inr (Sum.inr t))
        rw [extend_psi_inr_inr]
  -- step B: the consumer on the loaded wires
  have hB := TransfersW.mul_right (Transfers.map (phiL_injective (S := S)) hc)
    (N := bemb (loadL g)) (N' := bemb (loadL g))
    (Y := selOpG fun x => M' (Sum.elim x (g x))) (compatL g M')
  -- step C: the uncomputation
  have hC : Transfers (Circ.ofList (comp.reverse.map (Gate.map (psiW (T := T)))))
      (bemb (zeroExt (phiL (S := S) (T := T))) * cleanEmb ((Lw ⊕ K) ⊕ X) T * bemb (loadL g))
      (cleanEmb (Lw ⊕ X) ((K ⊕ S) ⊕ T)) 1 := by
    apply transfers_ofList
    rw [Matrix.mul_one, phiL_clean_load g]
    exact uncomp_mul_loaded comp hcl g' (fun y => hK y)
  have hAll := Transfers.seq hA (Transfers.seq hB hC)
  rw [Matrix.one_mul, Matrix.mul_one] at hAll
  refine ⟨(K ⊕ S) ⊕ T, inferInstance, inferInstance,
    lay.mapT (Sum.inr : T → (K ⊕ S) ⊕ T) Sum.inr_injective, _, hAll, ?_, ?_,
    ((Describes.ofList _).seq ((hd.map _).seq (Describes.ofList _))).mono ?_⟩
  · simp only [Circ.tcount_seq, Circ.tcount_map, Circ.tcount_ofList, List.map_map]
    have e1 : (Gate.cost ∘ Gate.map (psiW (Lw := Lw) (X := X) (K := K) (S := S) (T := T))) =
        Gate.cost := by
      funext g; exact Gate.cost_map _ g
    rw [e1, List.map_reverse, List.sum_reverse]
    push_cast
    linarith
  · rw [Fintype.card_sum, Fintype.card_sum]
    push_cast
    linarith
  · simp only [List.length_map, List.length_reverse]
    linarith

/-! ### Resource-free steps as consumers without events -/

/-- The empty layout. -/
def emptyLay (T : Type) : ResLayoutG T Empty (fun e => e.elim) where
  R e _ := e.elim
  O e _ := e.elim
  inj := by rintro (⟨e, _⟩ | ⟨e, _⟩) <;> exact e.elim

lemma resEmb_empty {P T : Type} [Fintype P] [DecidableEq P] [Fintype T] [DecidableEq T]
    {Lw' : Type} [Fintype Lw'] [DecidableEq Lw'] (lay : ResLayoutG T Empty (fun e => e.elim))
    (lab : Lw' → P) (F : Bits Lw' → ∀ e : Empty, Matrix (Fin e.elim) (Fin e.elim) (ZMod 2)) :
    lay.resEmb lab F = cleanEmb P T := by
  unfold ResLayoutG.resEmb ResLayoutG.selMod ResLayoutG.bellGates
  have h1 : (Finset.univ.toList : List Empty) = [] := by
    rw [Finset.toList_eq_nil, Finset.univ_eq_empty]
  rw [h1]
  simp only [List.flatMap_nil, Circ.listOp, Matrix.mul_one, Finset.univ_eq_empty,
    Finset.sum_empty, sgn, if_true, mono_id_one, Matrix.one_mul]

@[irreducible] noncomputable def LFree.toCons {M : Bits Lw → Op X} {tc wc sc : ℝ} (h : LFree Lw X M tc wc sc) :
    LCons Lw X Empty (fun e => e.elim) (fun _ e => e.elim) M tc wc sc := by
  obtain ⟨T, _, _, c, hc, ht, hw, hd⟩ := h
  refine ⟨T, inferInstance, inferInstance, emptyLay T, c, ?_, ht, ?_, hd⟩
  · rw [resEmb_empty]; exact hc
  · simp only [Finset.univ_eq_empty, Finset.sum_empty, add_zero]; exact hw

@[irreducible] noncomputable def LCons.toFree {F : Bits Lw → ∀ e : Empty, Matrix (Fin e.elim) (Fin e.elim) (ZMod 2)}
    {M : Bits Lw → Op X} {tc wc sc : ℝ}
    (h : LCons Lw X Empty (fun e => e.elim) F M tc wc sc) :
    LFree Lw X M tc wc sc := by
  obtain ⟨T, _, _, lay, c, hc, ht, hw, hd⟩ := h
  refine ⟨T, inferInstance, inferInstance, c, ?_, ht, ?_, hd⟩
  · rw [resEmb_empty] at hc; exact hc
  · simp only [Finset.univ_eq_empty, Finset.sum_empty, add_zero] at hw; exact hw

/-- **Computed wires for resource-free steps.** -/
@[irreducible] noncomputable def LFree.computedR (comp : List (Gate ((Lw ⊕ X) ⊕ (K ⊕ S))))
    (hcl : ∀ g ∈ comp, Circ.Classical g) (g : Bits Lw → Bits X → Bits K)
    (hP : ∀ (z : Bits ((Lw ⊕ X) ⊕ (K ⊕ S))) (v : Lw ⊕ X), Circ.listFn comp z (.inl v) = z (.inl v))
    (hK : ∀ y : Bits (Lw ⊕ X), Circ.listFn comp (Sum.elim y fun _ => false) =
      Sum.elim y (Sum.elim (g (y ∘ Sum.inl) (y ∘ Sum.inr)) fun _ => false))
    {W : Bits Lw → Bits K → Op X} {tc wc sc : ℝ}
    (h : LFree Lw (K ⊕ X) (fun x => selOpG (W x)) tc wc sc)
    (hW : ∀ x k r r', W x k r r' ≠ 0 → g x r = g x r') :
    LFree Lw X (fun x => Matrix.of fun r r' => W x (g x r) r r')
      (tc + 2 * ((comp.map Gate.cost).sum : ℝ)) (wc + Fintype.card K + Fintype.card S)
      (sc + 2 * comp.length) :=
  (LCons.computedR comp hcl g hP hK h.toCons hW).toFree

end Node

end Graded
