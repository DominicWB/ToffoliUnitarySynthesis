import GradedSynthesis.Phys.Gadgets

/-!
# Slice algebra

Operators of the node circuit are products of operators that are *controlled* by classical
predicates of the basis state, and of selections over computed wires.

* `Pres A f`: the nonzero entries of `A` connect basis states with equal values of `f`;
* `gsub g W`: the operator `W (g r)` on the basis state `r` (the outcome of the computed-wire
  wrappers, `LCons.computedR`); it is multiplicative on preserving families (`gsub_mul`);
* `condOp f A = P_f A + (1 - P_f)`: `A` controlled by the predicate `f`;
* `maskT tm kv`: a template of gates controlled by computed wires, and `embT` its embedding into
  `K ⊕ X` (`ctrlTOp_embT`: a selection over `K`).
-/

open Matrix

set_option linter.unusedSectionVars false

namespace Graded

namespace Node

variable {X : Type} [Fintype X] [DecidableEq X]

/-! ### Preservation -/

/-- The nonzero entries of `A` connect basis states with equal `f`. -/
def Pres {β : Type*} (A : Op X) (f : Bits X → β) : Prop := ∀ r r', A r r' ≠ 0 → f r = f r'

lemma Pres.one {β : Type*} (f : Bits X → β) : Pres (1 : Op X) f := by
  intro r r' h
  by_contra hne
  apply h
  rw [Matrix.one_apply_ne]
  intro hrr; exact hne (hrr ▸ rfl)

lemma Pres.mul {β : Type*} {A B : Op X} {f : Bits X → β} (hA : Pres A f) (hB : Pres B f) :
    Pres (A * B) f := by
  intro r r' h
  rw [Matrix.mul_apply] at h
  obtain ⟨u, -, hu⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  exact (hA r u (left_ne_zero_of_mul hu)).trans (hB u r' (right_ne_zero_of_mul hu))

lemma Pres.smul {β : Type*} {A : Op X} {f : Bits X → β} (hA : Pres A f) (c : ℂ) :
    Pres (c • A) f := by
  intro r r' h
  rw [Matrix.smul_apply, smul_eq_mul] at h
  exact hA r r' (right_ne_zero_of_mul h)

lemma Pres.mono_id {β : Type*} (θ : Bits X → ℂ) (f : Bits X → β) :
    Pres (mono id θ : Op X) f := by
  intro r r' h
  rw [mono_apply] at h
  by_cases hrr : r = r'
  · rw [hrr]
  · exact absurd (if_neg hrr) h

lemma Pres.ite {β : Type*} {A B : Op X} {f : Bits X → β} (hA : Pres A f) (hB : Pres B f)
    (b : Prop) [Decidable b] : Pres (if b then A else B) f := by
  split_ifs
  · exact hA
  · exact hB

/-- Lifted operators preserve functions of the wires outside the image. -/
lemma Pres.liftOp {ι : Type} [Fintype ι] [DecidableEq ι] {φ : ι → X} (hφ : Function.Injective φ)
    (M : Op ι) {β : Type*} (f : Bits X → β)
    (hf : ∀ z z', AgreeOff φ z z' → f z = f z') : Pres (liftOp φ M) f := by
  intro r r' h
  rw [liftOp_apply hφ] at h
  by_cases ha : AgreeOff φ r r'
  · exact hf r r' ha
  · exact absurd (if_neg ha) h

/-- A gate does not touch the wires outside its wire list. -/
lemma gate_op_agree (g : Gate X) (z z' : Bits X) (h : g.op z z' ≠ 0) (v : X)
    (hv : v ∉ g.wires) : z v = z' v := by
  cases g with
  | h i =>
    rw [Gate.op_h, oneQ_apply] at h
    have hi : v ≠ i := fun hvi => hv (by simp [Gate.wires, hvi])
    by_contra hne
    apply h
    rw [if_neg]
    intro hc
    apply hne
    have := congrFun hc v
    rwa [Function.update_of_ne hi] at this
  | _ =>
    rw [Gate.op_eq_mono _ rfl, mono_apply] at h
    split_ifs at h with hz
    · rw [hz]
      exact Circ.gate_fn_apply_of_not_mem _ z' v hv
    · exact absurd rfl h

lemma Pres.gate (g : Gate X) {β : Type*} (f : Bits X → β)
    (hf : ∀ z z', (∀ v, v ∉ g.wires → z v = z' v) → f z = f z') : Pres g.op f := by
  intro r r' h
  exact hf r r' (gate_op_agree g r r' h)

lemma Pres.listOp (gs : List (Gate X)) {β : Type*} (f : Bits X → β)
    (hf : ∀ z z', (∀ v, (∀ g ∈ gs, v ∉ g.wires) → z v = z' v) → f z = f z') :
    Pres (Circ.listOp gs) f := by
  induction gs with
  | nil => exact Pres.one f
  | cons g gs ih =>
    exact Pres.mul (ih fun z z' h => hf z z' fun v hv => h v fun g' hg' =>
        hv g' (List.mem_cons_of_mem _ hg'))
      (Pres.gate g f fun z z' h => hf z z' fun v hv => h v (hv g List.mem_cons_self))

/-! ### Substitution of computed values -/

/-- The operator `W (g r)` on the basis state `r`. -/
def gsub {K : Type*} (g : Bits X → K) (W : K → Op X) : Op X := Matrix.of fun r r' => W (g r) r r'

lemma gsub_const {K : Type*} (g : Bits X → K) (A : Op X) : gsub g (fun _ => A) = A := by
  ext r r'; rfl

lemma gsub_mul {K : Type*} (g : Bits X → K) (A B : K → Op X) (hA : ∀ k, Pres (A k) g) :
    gsub g (fun k => A k * B k) = gsub g A * gsub g B := by
  ext r r'
  simp only [gsub, Matrix.of_apply, Matrix.mul_apply]
  refine Finset.sum_congr rfl fun u _ => ?_
  by_cases hu : A (g r) r u = 0
  · rw [hu, zero_mul, zero_mul]
  · rw [hA (g r) r u hu]

lemma gsub_mul' {K : Type*} (g : Bits X → K) (A B : K → Op X) (hA : ∀ k, Pres (A k) g) :
    gsub g (A * B) = gsub g A * gsub g B := gsub_mul g A B hA

/-! ### Controlled operators -/

/-- The projector onto the basis states satisfying `f`. -/
noncomputable def predP (f : Bits X → Bool) : Op X := mono id fun r => if f r then 1 else 0

/-- `A` controlled by the predicate `f`. -/
noncomputable def condOp (f : Bits X → Bool) (A : Op X) : Op X := predP f * A + (1 - predP f)

lemma predP_mul_apply (f : Bits X → Bool) {γ : Type*} (A : Matrix (Bits X) γ ℂ) (r : Bits X)
    (c : γ) : (predP f * A) r c = if f r then A r c else 0 := by
  unfold predP
  rw [mono_mul_apply, Finset.sum_eq_single r]
  · simp only [id, if_true]
    split_ifs <;> simp
  · intro u _ hu; simp [Ne.symm hu]
  · simp

lemma predP_apply (f : Bits X → Bool) (r r' : Bits X) :
    predP f r r' = if r = r' ∧ f r then 1 else 0 := by
  unfold predP
  rw [mono_apply]
  by_cases h : r = r'
  · subst h; simp
  · simp [h]

lemma condOp_apply (f : Bits X → Bool) (A : Op X) (r r' : Bits X) :
    condOp f A r r' = if f r then A r r' else (1 : Op X) r r' := by
  unfold condOp
  rw [Matrix.add_apply, Matrix.sub_apply, predP_mul_apply, predP_apply]
  by_cases hf : f r
  · by_cases hrr : r = r'
    · subst hrr; simp [hf]
    · simp [hf, hrr, Matrix.one_apply_ne hrr]
  · simp [hf]

lemma gsub_ite {K : Type*} (g : Bits X → K) (p : K → Bool) (A : Op X) :
    gsub g (fun k => if p k then A else 1) = condOp (fun r => p (g r)) A := by
  ext r r'
  rw [condOp_apply]
  simp only [gsub, Matrix.of_apply]
  split_ifs <;> rfl

lemma condOp_true (A : Op X) : condOp (fun _ => true) A = A := by
  ext r r'; rw [condOp_apply]; rfl

lemma condOp_false (A : Op X) : condOp (fun _ => false) A = 1 := by
  ext r r'; rw [condOp_apply]; rfl

lemma condOp_one (f : Bits X → Bool) : condOp f 1 = 1 := by
  ext r r'; rw [condOp_apply]; split_ifs <;> rfl

lemma predP_comm_of_pres {A : Op X} {f : Bits X → Bool} (hA : Pres A f) :
    predP f * A = A * predP f := by
  ext r r'
  unfold predP
  rw [mono_mul_apply, mul_mono_apply, Finset.sum_eq_single r]
  · simp only [id, if_true, mono_apply]
    by_cases h : A r r' = 0
    · simp [h]
    · rw [hA r r' h]; simp
  · intro u _ hu; simp [Ne.symm hu]
  · simp

lemma predP_idem (f : Bits X → Bool) : predP f * predP f = predP f := by
  unfold predP
  rw [mono_mul_mono]
  congr 1
  funext r
  simp only [id]
  split_ifs <;> simp

/-- Controlled operators multiply when the factors preserve the predicate. -/
lemma condOp_mul (f : Bits X → Bool) {A B : Op X} (hA : Pres A f) :
    condOp f (A * B) = condOp f A * condOp f B := by
  ext r r'
  rw [condOp_apply]
  by_cases hf : f r = true
  · rw [if_pos hf, Matrix.mul_apply, Matrix.mul_apply]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [condOp_apply, if_pos hf, condOp_apply]
    by_cases hu : A r u = 0
    · rw [hu, zero_mul, zero_mul]
    · rw [if_pos ((hA r u hu) ▸ hf)]
  · rw [if_neg hf, Matrix.mul_apply, Finset.sum_eq_single r]
    · rw [condOp_apply, if_neg hf, Matrix.one_apply_eq, one_mul, condOp_apply, if_neg hf]
    · intro u _ hu
      rw [condOp_apply, if_neg hf, Matrix.one_apply_ne (Ne.symm hu), zero_mul]
    · simp

lemma Pres.condOp {f : Bits X → Bool} {A : Op X} {β : Type*} {f' : Bits X → β}
    (hA : Pres A f') : Pres (condOp f A) f' := by
  intro r r' h
  rw [condOp_apply] at h
  split_ifs at h
  · exact hA r r' h
  · exact Pres.one f' r r' h

/-- Conjugation of a controlled operator by a preserving unitary. -/
lemma condOp_conj (f : Bits X → Bool) {U : Op X} (hU : Pres U f) (hUU : Uᴴ * U = 1)
    (hU' : Pres Uᴴ f) (A : Op X) : Uᴴ * condOp f A * U = condOp f (Uᴴ * A * U) := by
  have h1 := predP_comm_of_pres hU
  have h2 := predP_comm_of_pres hU'
  have e1 : Uᴴ * (predP f * A) * U = predP f * (Uᴴ * A * U) := by
    rw [← Matrix.mul_assoc, ← h2]; simp only [Matrix.mul_assoc]
  have e2 : Uᴴ * predP f * U = predP f := by
    rw [← h2, Matrix.mul_assoc, hUU, Matrix.mul_one]
  unfold condOp
  rw [Matrix.mul_add, Matrix.add_mul, e1, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, hUU, e2]

lemma condOp_condOp (f g : Bits X → Bool) (A : Op X) :
    condOp f (condOp g A) = condOp (fun r => f r && g r) A := by
  ext r r'
  simp only [condOp_apply]
  cases f r <;> cases g r <;> rfl

lemma condOp_congr {f g : Bits X → Bool} (h : ∀ r, f r = g r) (A : Op X) :
    condOp f A = condOp g A := by
  rw [funext h]

lemma liftOp_predP {ι : Type} [Fintype ι] [DecidableEq ι] {φ : ι → X}
    (hφ : Function.Injective φ) (f : Bits ι → Bool) :
    liftOp φ (predP f) = predP (fun z => f (z ∘ φ)) := by
  unfold predP
  rw [liftOp_mono_id' hφ]

lemma liftOp_condOp {ι : Type} [Fintype ι] [DecidableEq ι] {φ : ι → X}
    (hφ : Function.Injective φ) (f : Bits ι → Bool) (A : Op ι) :
    liftOp φ (condOp f A) = condOp (fun z => f (z ∘ φ)) (liftOp φ A) := by
  unfold condOp
  rw [sub_eq_add_neg, liftOp_add hφ, liftOp_add hφ, liftOp_mul hφ, liftOp_neg hφ, liftOp_one hφ,
    liftOp_predP hφ, sub_eq_add_neg]

/-- A selection of `A` at one label value is a controlled operator. -/
lemma selOpG_ite_eq_condOp {L R : Type} [Fintype L] [DecidableEq L] [Fintype R] [DecidableEq R]
    (b₀ : Bits L) (A : Op R) :
    selOpG (fun b => if b = b₀ then A else 1) =
      condOp (fun z : Bits (L ⊕ R) => decide (z ∘ Sum.inl = b₀)) (liftOp Sum.inr A) := by
  ext z z'
  rw [condOp_apply, liftOp_apply Sum.inr_injective]
  simp only [selOpG, Matrix.of_apply, agreeOff_inr_iff]
  by_cases h : z ∘ Sum.inl = b₀
  · simp only [h, decide_true, if_true]
  · simp only [h, decide_false, Bool.false_eq_true, if_false]
    by_cases hl : z ∘ Sum.inl = z' ∘ Sum.inl
    · rw [if_pos hl, Matrix.one_apply, Matrix.one_apply]
      by_cases hzz : z = z'
      · subst hzz; simp
      · rw [if_neg hzz, if_neg]
        intro hr; apply hzz; funext v; rcases v with a | b
        · exact congrFun hl a
        · exact congrFun hr b
    · rw [if_neg hl, Matrix.one_apply_ne]
      intro hzz; exact hl (hzz ▸ rfl)

/-! ### Templates controlled by computed wires -/

variable {K : Type} [Fintype K] [DecidableEq K]

/-- The masked product of a template whose gates are controlled by computed wires. -/
noncomputable def maskT : List (Gate X × K) → Bits K → Op X
  | [], _ => 1
  | p :: tm, kv => maskT tm kv * (if kv p.2 then p.1.op else 1)

/-- Embedding of such a template into `K ⊕ X`. -/
def embT (tm : List (Gate X × K)) : List (Gate (K ⊕ X) × (K ⊕ X)) :=
  tm.map fun p => (p.1.map Sum.inr, Sum.inl p.2)

lemma proj_apply' {ι : Type*} [Fintype ι] [DecidableEq ι] (i : ι) (b : Bool) (z z' : Bits ι) :
    Circ.proj i b z z' = if z = z' ∧ z i = b then 1 else 0 := by
  unfold Circ.proj
  simp only [mono_apply, id]
  by_cases h : z = z'
  · subst h; simp
  · simp [h]

lemma ctrlOp_inl_liftOp_inr' (c : K) (G : Op X) :
    ctrlOp (Sum.inl c : K ⊕ X) (liftOp Sum.inr G) = selOpG fun b => if b c then G else 1 := by
  ext z z'
  unfold ctrlOp
  rw [Matrix.add_apply, proj_mul_apply', proj_apply', liftOp_apply Sum.inr_injective]
  simp only [agreeOff_inr_iff, selOpG, Matrix.of_apply, Function.comp_apply]
  by_cases hc : z (Sum.inl c) = true
  · have h1 : ¬(z = z' ∧ z (Sum.inl c) = false) := by
      rintro ⟨-, h⟩; rw [hc] at h; exact Bool.noConfusion h
    rw [if_neg h1, if_pos hc, zero_add]
    split_ifs <;> rfl
  · have hc' : z (Sum.inl c) = false := by simpa using hc
    rw [if_neg hc, add_zero]
    by_cases hzz : z = z'
    · subst hzz
      simp [hc', Matrix.one_apply]
    · rw [if_neg (fun h => hzz h.1)]
      by_cases hl : z ∘ Sum.inl = z' ∘ Sum.inl
      · rw [if_pos hl, if_neg (by simpa using hc), Matrix.one_apply, if_neg]
        intro hr
        apply hzz
        funext v
        rcases v with l | r
        · exact congrFun hl l
        · exact congrFun hr r
      · rw [if_neg hl]

lemma ctrlTOp_embT : ∀ tm : List (Gate X × K),
    ctrlTOp (embT tm) = selOpG fun kv => maskT tm kv
  | [] => by simp [embT, ctrlTOp, maskT, selOpG_one]
  | p :: tm => by
    show ctrlTOp (embT tm) * ctrlOp (Sum.inl p.2) (p.1.map Sum.inr).op = _
    rw [ctrlTOp_embT tm, Gate.op_map Sum.inr_injective, ctrlOp_inl_liftOp_inr', selOpG_mul]
    rfl

lemma embT_ok (tm : List (Gate X × K)) (hnd : ∀ p ∈ tm, p.1.wires.Nodup) :
    ∀ p ∈ embT tm, p.2 ∉ p.1.wires ∧ p.1.wires.Nodup := by
  intro p hp
  simp only [embT, List.mem_map] at hp
  obtain ⟨p₀, hp₀, rfl⟩ := hp
  refine ⟨?_, ?_⟩
  · rw [wires_map']
    simp
  · rw [wires_map']
    exact (hnd p₀ hp₀).map Sum.inr_injective

lemma length_embT (tm : List (Gate X × K)) : (embT tm).length = tm.length := by
  simp [embT]

/-- **A computed-wire controlled template** as a resource-free step. -/
@[irreducible] noncomputable def LFree.maskT {Lw : Type} [Fintype Lw] [DecidableEq Lw] (tm : List (Gate X × K))
    (hnd : ∀ p ∈ tm, p.1.wires.Nodup) :
    LFree Lw (K ⊕ X) (fun _ => selOpG fun kv => maskT tm kv) (3 * tm.length) 1
      (11 * tm.length) := by
  have h := LFree.ctrlT (Lw := Lw) (embT tm) (embT_ok tm hnd)
  rw [ctrlTOp_embT, length_embT] at h
  exact h

lemma Pres.maskT (tm : List (Gate X × K)) {β : Type*} (f : Bits X → β)
    (hf : ∀ z z', (∀ v, (∀ p ∈ tm, v ∉ p.1.wires) → z v = z' v) → f z = f z') (kv : Bits K) :
    Pres (maskT tm kv) f := by
  induction tm with
  | nil => exact Pres.one f
  | cons p tm ih =>
    refine Pres.mul (ih fun z z' h => hf z z' fun v hv => h v fun p' hp' =>
        hv p' (List.mem_cons_of_mem _ hp')) ?_
    exact Pres.ite (Pres.gate p.1 f fun z z' h => hf z z' fun v hv =>
      h v (hv p List.mem_cons_self)) (Pres.one f) _

lemma Pres.maskT' {β : Type*} (f : Bits X → β) :
    ∀ (tm : List (Gate X × K)), (∀ p ∈ tm, Pres p.1.op f) → ∀ kv, Pres (Node.maskT tm kv) f
  | [], _, _ => Pres.one f
  | p :: tm, h, kv => Pres.mul (Pres.maskT' f tm (fun p' hp' => h p' (List.mem_cons_of_mem _ hp')) kv)
      (Pres.ite (h p List.mem_cons_self) (Pres.one f) _)

lemma gsub_maskT (g : Bits X → Bits K) : ∀ (tm : List (Gate X × K)),
    (∀ p ∈ tm, Pres p.1.op g) →
    gsub g (fun kv => Node.maskT tm kv) =
      (tm.map fun p => condOp (fun r => g r p.2) p.1.op).reverse.prod
  | [], _ => by
    ext r r'; simp [gsub, Node.maskT]
  | p :: tm, h => by
    have h' : ∀ p' ∈ tm, Pres p'.1.op g := fun p' hp' => h p' (List.mem_cons_of_mem _ hp')
    show gsub g (fun kv => Node.maskT tm kv * (if kv p.2 then p.1.op else 1)) = _
    rw [gsub_mul g _ _ (Pres.maskT' g tm h'), gsub_maskT g tm h', gsub_ite]
    simp [List.reverse_cons, List.prod_append]

/-! ### Templates controlled by computed functions -/

section CondT

variable {Lw : Type} [Fintype Lw] [DecidableEq Lw]

/-- The multi-load with inputs indexed by a finite type. -/
noncomputable def mloadI {P I : Type} [Fintype P] [DecidableEq P] [Fintype I] [DecidableEq I]
    (inp : I → P) (fs : K → Bits I → Bool) :
    List (Gate (P ⊕ (K ⊕ Bits (Fin (Fintype.card I))))) :=
  mload (inp ∘ (Fintype.equivFin I).symm) (fun k b => fs k (b ∘ Fintype.equivFin I))

lemma mloadI_clean {P I : Type} [Fintype P] [DecidableEq P] [Fintype I] [DecidableEq I]
    (inp : I → P) (fs : K → Bits I → Bool) (y : Bits P) :
    Circ.listFn (mloadI inp fs) (Sum.elim y fun _ => false) =
      Sum.elim y (Sum.elim (fun k => fs k (y ∘ inp)) fun _ => false) := by
  unfold mloadI
  rw [mload_clean]
  congr 3
  funext k
  congr 1
  funext i
  simp

lemma cost_mloadI {P I : Type} [Fintype P] [DecidableEq P] [Fintype I] [DecidableEq I]
    (inp : I → P) (fs : K → Bits I → Bool) :
    ((mloadI inp fs).map Gate.cost).sum = 2 * (2 ^ Fintype.card I - 1) := cost_mload _ _

lemma length_mloadI_le {P I : Type} [Fintype P] [DecidableEq P] [Fintype I] [DecidableEq I]
    (inp : I → P) (fs : K → Bits I → Bool) :
    (mloadI inp fs).length ≤ (4 + Fintype.card K) * 2 ^ Fintype.card I := length_mload_le _ _

/-- **A template controlled by computed functions** of persistent wires `inp` (label or
remaining wires). The gates must not change the computed values. -/
@[irreducible] noncomputable def LFree.condT {I : Type} [Fintype I] [DecidableEq I] (inp : I → Lw ⊕ X)
    (fs : K → Bits I → Bool) (tm : List (Gate X × K)) (hnd : ∀ p ∈ tm, p.1.wires.Nodup)
    (hpres : ∀ x, ∀ p ∈ tm, Pres p.1.op (fun r => fun k => fs k (Sum.elim x r ∘ inp))) :
    LFree Lw X (fun x => gsub (fun r => fun k => fs k (Sum.elim x r ∘ inp))
        (fun kv => Node.maskT tm kv))
      (3 * tm.length + 4 * 2 ^ Fintype.card I)
      (1 + Fintype.card K + 2 ^ Fintype.card I)
      (11 * tm.length + 2 * ((4 + Fintype.card K) * 2 ^ Fintype.card I)) := by
  have h := LFree.computedR (mloadI inp fs) (by
      intro g hg; exact mload_classical _ _ g hg)
    (fun x r => fun k => fs k (Sum.elim x r ∘ inp))
    (fun z v => mload_persistent _ _ z v)
    (fun y => by rw [mloadI_clean]; simp only [Sum.elim_comp_inl_inr])
    (LFree.maskT (Lw := Lw) tm hnd)
    (fun x k r r' hne => Pres.maskT' _ tm (hpres x) k r r' hne)
  rw [cost_mloadI] at h
  refine h.weaken ?_ ?_ ?_
  · have h1 : ((2 ^ Fintype.card I - 1 : ℕ) : ℝ) ≤ 2 ^ Fintype.card I := by
      have := Nat.sub_le (2 ^ Fintype.card I) 1
      exact_mod_cast this
    push_cast at h1 ⊢
    linarith
  · simp [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
  · have h1 : ((mloadI inp fs).length : ℝ) ≤ ((4 + Fintype.card K) * 2 ^ Fintype.card I : ℕ) := by
      exact_mod_cast length_mloadI_le inp fs
    push_cast at h1 ⊢
    linarith

end CondT

end Node

end Graded
