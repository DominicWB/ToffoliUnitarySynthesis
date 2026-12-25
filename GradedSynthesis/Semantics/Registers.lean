import GradedSynthesis.Semantics.Transfer
import GradedSynthesis.Semantics.Hadamard

/-!
# Registers

A register of width `m` is an injective map `r : Fin m → ι` into the wires. This file provides

* binary arithmetic on bit strings (`bv`, `sgn`, `zdot`, `bxor`);
* reading (`z ∘ r`) and writing (`regSet r y z`) registers;
* gate lists acting on registers: CNOT layers `cxReg`, Pauli layers `xReg`, `zReg`, Hadamard
  layers `hReg`, with exact semantics;
* locality of operators (`ActsOn`) and commutation of operators acting on disjoint wires.
-/

open Matrix

namespace Graded

/-! ### Binary arithmetic -/

/-- A bit as an element of `ZMod 2`. -/
def bv (b : Bool) : ZMod 2 := if b then 1 else 0

@[simp] lemma bv_true : bv true = 1 := rfl
@[simp] lemma bv_false : bv false = 0 := rfl

lemma bv_xor (a b : Bool) : bv (xor a b) = bv a + bv b := by
  cases a <;> cases b <;> decide

lemma bv_and (a b : Bool) : bv (a && b) = bv a * bv b := by
  cases a <;> cases b <;> decide

lemma bv_not (a : Bool) : bv (!a) = bv a + 1 := by
  cases a <;> decide

lemma bv_inj {a b : Bool} (h : bv a = bv b) : a = b := by
  cases a <;> cases b <;> first | rfl | exact absurd h (by decide)

/-- The sign `(-1)^a` of `a ∈ ZMod 2`. -/
def sgn (a : ZMod 2) : ℂ := if a = 0 then 1 else -1

@[simp] lemma sgn_zero : sgn 0 = 1 := rfl
@[simp] lemma sgn_one : sgn 1 = -1 := by simp [sgn]

lemma zmod2_cases (a : ZMod 2) : a = 0 ∨ a = 1 := by
  fin_cases a
  · left; rfl
  · right; rfl

lemma sgn_add (a b : ZMod 2) : sgn (a + b) = sgn a * sgn b := by
  rcases zmod2_cases a with rfl | rfl <;> rcases zmod2_cases b with rfl | rfl <;>
    simp [sgn] <;> decide

lemma sgn_mul_self (a : ZMod 2) : sgn a * sgn a = 1 := by
  rw [← sgn_add, ZModModule.add_self]; rfl

lemma sgn_ne_zero (a : ZMod 2) : sgn a ≠ 0 := by
  unfold sgn; split_ifs <;> norm_num

lemma star_sgn (a : ZMod 2) : star (sgn a) = sgn a := by
  unfold sgn; split_ifs <;> simp

lemma sgn_sum {α : Type*} (s : Finset α) (f : α → ZMod 2) :
    sgn (∑ i ∈ s, f i) = ∏ i ∈ s, sgn (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.prod_insert ha, sgn_add, ih]

variable {m : ℕ}

/-- Binary dot product. -/
def zdot (u v : Bits (Fin m)) : ZMod 2 := ∑ i, bv (u i) * bv (v i)

/-- Bitwise XOR. -/
def bxor (u v : Bits (Fin m)) : Bits (Fin m) := fun i => xor (u i) (v i)

/-- The all-zero string. -/
def bzero : Bits (Fin m) := fun _ => false

lemma zdot_comm (u v : Bits (Fin m)) : zdot u v = zdot v u := by
  unfold zdot; congr 1; funext i; ring

lemma zdot_bxor_right (u v w : Bits (Fin m)) : zdot u (bxor v w) = zdot u v + zdot u w := by
  unfold zdot bxor
  rw [← Finset.sum_add_distrib]
  congr 1; funext i; rw [bv_xor]; ring

lemma zdot_bxor_left (u v w : Bits (Fin m)) : zdot (bxor u v) w = zdot u w + zdot v w := by
  rw [zdot_comm, zdot_bxor_right, zdot_comm w, zdot_comm w]

@[simp] lemma zdot_zero_left (v : Bits (Fin m)) : zdot bzero v = 0 := by
  simp [zdot, bzero]

@[simp] lemma zdot_zero_right (v : Bits (Fin m)) : zdot v bzero = 0 := by
  simp [zdot, bzero]

@[simp] lemma bxor_zero_right (u : Bits (Fin m)) : bxor u bzero = u := by
  funext i; simp [bxor, bzero]

@[simp] lemma bxor_zero_left (u : Bits (Fin m)) : bxor bzero u = u := by
  funext i; simp [bxor, bzero]

@[simp] lemma bxor_self (u : Bits (Fin m)) : bxor u u = bzero := by
  funext i; simp [bxor, bzero]

lemma bxor_comm (u v : Bits (Fin m)) : bxor u v = bxor v u := by
  funext i; simp [bxor, Bool.xor_comm]

lemma bxor_assoc (u v w : Bits (Fin m)) : bxor (bxor u v) w = bxor u (bxor v w) := by
  funext i; simp [bxor, Bool.xor_assoc]

lemma bxor_cancel_left (u v : Bits (Fin m)) : bxor u (bxor u v) = v := by
  rw [← bxor_assoc, bxor_self, bxor_zero_left]

lemma bxor_eq_iff {u v w : Bits (Fin m)} : bxor u v = w ↔ v = bxor u w := by
  constructor
  · rintro rfl; rw [bxor_cancel_left]
  · rintro rfl; rw [bxor_cancel_left]

/-- Sum of `sgn (zdot v x)` over all `x` is `2^m` at `v = 0` and `0` otherwise. -/
lemma sum_sgn_zdot (v : Bits (Fin m)) :
    ∑ x : Bits (Fin m), sgn (zdot v x) = if v = bzero then (2 : ℂ) ^ m else 0 := by
  induction m with
  | zero =>
    have hv : v = bzero := funext fun i => i.elim0
    simp [hv, zdot]
  | succ m ih =>
    -- split off the first coordinate
    rw [← (Fin.consEquiv (fun _ : Fin (m + 1) => Bool)).sum_comp]
    rw [Fintype.sum_prod_type]
    have hsplit : ∀ (b : Bool) (x : Bits (Fin m)),
        zdot v (Fin.consEquiv (fun _ : Fin (m + 1) => Bool) (b, x)) =
          bv (v 0) * bv b + zdot (Fin.tail v) x := by
      intro b x
      simp only [zdot, Fin.sum_univ_succ, Fin.consEquiv_apply, Fin.cons_zero, Fin.cons_succ]
      rfl
    simp only [hsplit, sgn_add, ← Finset.mul_sum, ih]
    rw [Fintype.sum_bool]
    have htail : (v = bzero) ↔ (v 0 = false ∧ Fin.tail v = bzero) := by
      constructor
      · rintro rfl; exact ⟨rfl, rfl⟩
      · rintro ⟨h0, ht⟩
        funext i
        refine Fin.cases ?_ (fun j => ?_) i
        · exact h0
        · exact congrFun ht j
    rcases Bool.eq_false_or_eq_true (v 0) with h0 | h0
    · -- v 0 = true
      have hne : ¬ v = bzero := fun h => by
        have := (htail.1 h).1
        simp [h0] at this
      rw [if_neg hne, h0]
      split_ifs <;> simp
    · rw [h0]
      by_cases ht : Fin.tail v = bzero
      · rw [if_pos (htail.2 ⟨h0, ht⟩), if_pos ht]; simp; ring
      · rw [if_neg (fun h => ht (htail.1 h).2), if_neg ht]; simp

/-! ### Register reads and writes -/

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Write the string `y` into the register `r`, leaving other wires unchanged. -/
noncomputable def regSet (r : Fin m → ι) (y : Bits (Fin m)) (z : Bits ι) : Bits ι :=
  Function.extend r y z

lemma regSet_comp {r : Fin m → ι} (hr : Function.Injective r) (y : Bits (Fin m)) (z : Bits ι) :
    regSet r y z ∘ r = y := Function.extend_comp hr y z

lemma regSet_apply_image {r : Fin m → ι} (hr : Function.Injective r) (y : Bits (Fin m))
    (z : Bits ι) (i : Fin m) : regSet r y z (r i) = y i := hr.extend_apply y z i

lemma regSet_apply_of_not_mem {r : Fin m → ι} (y : Bits (Fin m)) (z : Bits ι) (v : ι)
    (hv : ¬∃ i, r i = v) : regSet r y z v = z v := Function.extend_apply' _ _ _ hv

lemma regSet_self {r : Fin m → ι} (hr : Function.Injective r) (z : Bits ι) :
    regSet r (z ∘ r) z = z := extend_comp_self hr z

lemma regSet_regSet {r : Fin m → ι} (y y' : Bits (Fin m)) (z : Bits ι) :
    regSet r y (regSet r y' z) = regSet r y z := extend_extend_eq y y' z

lemma regSet_comp_of_disjoint {m' : ℕ} {r : Fin m → ι} {s : Fin m' → ι}
    (hrs : ∀ i j, r i ≠ s j) (y : Bits (Fin m)) (z : Bits ι) :
    regSet r y z ∘ s = z ∘ s := by
  funext j
  exact regSet_apply_of_not_mem y z (s j) (by rintro ⟨i, hi⟩; exact hrs i j hi)

lemma regSet_comm {m' : ℕ} {r : Fin m → ι} {s : Fin m' → ι} (hr : Function.Injective r)
    (hs : Function.Injective s) (hrs : ∀ i j, r i ≠ s j)
    (y : Bits (Fin m)) (y' : Bits (Fin m')) (z : Bits ι) :
    regSet r y (regSet s y' z) = regSet s y' (regSet r y z) := by
  funext v
  by_cases hv : ∃ i, r i = v
  · obtain ⟨i, rfl⟩ := hv
    have hns : ¬∃ j, s j = r i := by rintro ⟨j, hj⟩; exact hrs i j hj.symm
    rw [regSet_apply_image hr, regSet_apply_of_not_mem _ _ _ hns, regSet_apply_image hr]
  · by_cases hw : ∃ j, s j = v
    · obtain ⟨j, rfl⟩ := hw
      rw [regSet_apply_of_not_mem _ _ _ hv, regSet_apply_image hs, regSet_apply_image hs]
    · rw [regSet_apply_of_not_mem _ _ _ hv, regSet_apply_of_not_mem _ _ _ hw,
        regSet_apply_of_not_mem _ _ _ hw, regSet_apply_of_not_mem _ _ _ hv]

/-! ### Lifted operators on disjoint wires commute -/

section Lift

variable {α β : Type*} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]

lemma agreeOff_inl_iff (z y : Bits (α ⊕ β)) :
    AgreeOff (Sum.inl : α → α ⊕ β) z y ↔ z ∘ Sum.inr = y ∘ Sum.inr := by
  constructor
  · intro h; funext b; exact h (.inr b) (by rintro ⟨a, ha⟩; cases ha)
  · intro h v hv
    rcases v with a | b
    · exact absurd ⟨a, rfl⟩ hv
    · exact congrFun h b

lemma agreeOff_inr_iff (z y : Bits (α ⊕ β)) :
    AgreeOff (Sum.inr : β → α ⊕ β) z y ↔ z ∘ Sum.inl = y ∘ Sum.inl := by
  constructor
  · intro h; funext a; exact h (.inl a) (by rintro ⟨b, hb⟩; cases hb)
  · intro h v hv
    rcases v with a | b
    · exact congrFun h a
    · exact absurd ⟨b, rfl⟩ hv

lemma liftOp_inl_mul_liftOp_inr_apply (A : Op α) (B : Op β) (z z' : Bits (α ⊕ β)) :
    (liftOp (Sum.inl : α → α ⊕ β) A * liftOp (Sum.inr : β → α ⊕ β) B : Op (α ⊕ β)) z z' =
      A (z ∘ Sum.inl) (z' ∘ Sum.inl) * B (z ∘ Sum.inr) (z' ∘ Sum.inr) := by
  rw [Matrix.mul_apply, Finset.sum_eq_single (Sum.elim (z' ∘ Sum.inl) (z ∘ Sum.inr))]
  · rw [liftOp_apply Sum.inl_injective, liftOp_apply Sum.inr_injective,
      if_pos ((agreeOff_inl_iff _ _).2 (by rfl)), if_pos ((agreeOff_inr_iff _ _).2 (by rfl))]
    rfl
  · intro y _ hy
    rw [liftOp_apply Sum.inl_injective, liftOp_apply Sum.inr_injective]
    by_cases h1 : AgreeOff (Sum.inl : α → α ⊕ β) z y
    · rw [if_pos h1, if_neg, mul_zero]
      intro h2
      apply hy
      rw [agreeOff_inl_iff] at h1
      rw [agreeOff_inr_iff] at h2
      funext v
      rcases v with a | b
      · exact congrFun h2 a
      · exact (congrFun h1 b).symm
    · rw [if_neg h1, zero_mul]
  · simp

lemma liftOp_inr_mul_liftOp_inl_apply (A : Op α) (B : Op β) (z z' : Bits (α ⊕ β)) :
    (liftOp (Sum.inr : β → α ⊕ β) B * liftOp (Sum.inl : α → α ⊕ β) A : Op (α ⊕ β)) z z' =
      A (z ∘ Sum.inl) (z' ∘ Sum.inl) * B (z ∘ Sum.inr) (z' ∘ Sum.inr) := by
  rw [Matrix.mul_apply, Finset.sum_eq_single (Sum.elim (z ∘ Sum.inl) (z' ∘ Sum.inr))]
  · rw [liftOp_apply Sum.inl_injective, liftOp_apply Sum.inr_injective,
      if_pos ((agreeOff_inl_iff _ _).2 (by rfl)), if_pos ((agreeOff_inr_iff _ _).2 (by rfl))]
    rw [mul_comm]; rfl
  · intro y _ hy
    rw [liftOp_apply Sum.inl_injective, liftOp_apply Sum.inr_injective]
    by_cases h1 : AgreeOff (Sum.inr : β → α ⊕ β) z y
    · rw [if_pos h1, if_neg, mul_zero]
      intro h2
      apply hy
      rw [agreeOff_inr_iff] at h1
      rw [agreeOff_inl_iff] at h2
      funext v
      rcases v with a | b
      · exact (congrFun h1 a).symm
      · exact congrFun h2 b
    · rw [if_neg h1, zero_mul]
  · simp

lemma liftOp_inl_comm_inr (A : Op α) (B : Op β) :
    (liftOp (Sum.inl : α → α ⊕ β) A * liftOp (Sum.inr : β → α ⊕ β) B : Op (α ⊕ β)) =
      liftOp (Sum.inr : β → α ⊕ β) B * liftOp (Sum.inl : α → α ⊕ β) A := by
  ext z z'
  rw [liftOp_inl_mul_liftOp_inr_apply, liftOp_inr_mul_liftOp_inl_apply]

/-- Operators lifted along maps with disjoint ranges commute. -/
lemma liftOp_comm {f : α → ι} {g : β → ι} (hf : Function.Injective f)
    (hg : Function.Injective g) (hfg : ∀ a b, f a ≠ g b) (A : Op α) (B : Op β) :
    liftOp f A * liftOp g B = liftOp g B * liftOp f A := by
  have hh : Function.Injective (Sum.elim f g) := by
    intro x y hxy
    rcases x with a | b <;> rcases y with a' | b'
    · simp only [Sum.elim_inl] at hxy; rw [hf hxy]
    · exact absurd hxy (hfg a b')
    · exact absurd hxy.symm (hfg a' b)
    · simp only [Sum.elim_inr] at hxy; rw [hg hxy]
  have e1 : liftOp f A = liftOp (Sum.elim f g) (liftOp Sum.inl A) := by
    rw [← liftOp_comp hh Sum.inl_injective]; rfl
  have e2 : liftOp g B = liftOp (Sum.elim f g) (liftOp Sum.inr B) := by
    rw [← liftOp_comp hh Sum.inr_injective]; rfl
  rw [e1, e2, ← liftOp_mul hh, ← liftOp_mul hh, liftOp_inl_comm_inr]

end Lift

/-- Gate lists transported along injective wire maps act by the lifted operator. -/
lemma Circ.listOp_map {κ : Type*} [Fintype κ] [DecidableEq κ] {f : κ → ι}
    (hf : Function.Injective f) (gs : List (Gate κ)) :
    Circ.listOp (gs.map (Gate.map f)) = liftOp f (Circ.listOp gs) := by
  induction gs with
  | nil => simp [Circ.listOp, liftOp_one hf]
  | cons g gs ih => simp [Circ.listOp, ih, Gate.op_map hf, liftOp_mul hf]

end Graded
