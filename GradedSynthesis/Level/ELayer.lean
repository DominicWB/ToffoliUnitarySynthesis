import GradedSynthesis.Gray.Asymptotic
import GradedSynthesis.Lookup.Xor
import GradedSynthesis.Semantics.Enum

/-!
# Toffoli layers, one-hot inner products and Hadamard layers

Auxiliary facts for the table reads under an external label and the root phase preparation
(Section 7.5).

* `Ext.lxor`: the exclusive-or of a Boolean function over the entries of a list;
  `lxor_single`: on a duplicate-free list only one entry contributes if all others vanish.
* `Ext.tofList l c₁ c₂ t`: the Toffoli gates `c₁ p ∧ c₂ p → t p` for the entries `p` of `l`.
  `listFn_tofList`: if no control is a target, wire `v` receives the exclusive-or of the products
  of the gates targeting it. Classical, elementary for distinct wires, one Toffoli per entry.
* `Ext.univL α`: the elements of a finite type, each once, in the order of its explicit
  enumeration (`Enum`).
* `Ext.elem_decoder`: the one-hot decoder `Circ.decoder` is elementary for injective indicators
  disjoint from the address.
* `Ext.hReg_mul_self`: a layer of Hadamard gates on an injective register is an involution.
* `Ext.dot_onehot`: the binary inner product with a one-hot vector selects one entry.
-/

open Matrix

namespace Graded

namespace Ext

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-! ### Exclusive-or over a list -/

/-- The exclusive-or of `f p` over the entries `p` of a list. -/
def lxor {α : Type*} (l : List α) (f : α → Bool) : Bool :=
  l.foldr (fun p acc => xor (f p) acc) false

section Lxor

variable {α : Type*}

@[simp] lemma lxor_nil (f : α → Bool) : lxor [] f = false := rfl

@[simp] lemma lxor_cons (p : α) (l : List α) (f : α → Bool) :
    lxor (p :: l) f = xor (f p) (lxor l f) := rfl

lemma lxor_congr {l : List α} {f f' : α → Bool} (h : ∀ p ∈ l, f p = f' p) :
    lxor l f = lxor l f' := by
  induction l with
  | nil => rfl
  | cons p l ih =>
    rw [lxor_cons, lxor_cons, h p List.mem_cons_self,
      ih fun q hq => h q (List.mem_cons_of_mem _ hq)]

lemma lxor_eq_false {l : List α} {f : α → Bool} (h : ∀ p ∈ l, f p = false) :
    lxor l f = false := by
  induction l with
  | nil => rfl
  | cons p l ih =>
    rw [lxor_cons, h p List.mem_cons_self, ih fun q hq => h q (List.mem_cons_of_mem _ hq)]
    rfl

/-- If every entry other than `p₀` contributes `false`, the exclusive-or over a duplicate-free
list containing `p₀` is `f p₀`. -/
lemma lxor_single {l : List α} (hl : l.Nodup) {p₀ : α} (hp : p₀ ∈ l) {f : α → Bool}
    (h : ∀ p ∈ l, p ≠ p₀ → f p = false) : lxor l f = f p₀ := by
  induction l with
  | nil => simp at hp
  | cons q l ih =>
    rw [lxor_cons]
    have hq : q ∉ l := (List.nodup_cons.1 hl).1
    rcases List.mem_cons.1 hp with rfl | hp'
    · rw [lxor_eq_false fun p hp => h p (List.mem_cons_of_mem _ hp) fun e => hq (e ▸ hp),
        Bool.xor_false]
    · have hne : q ≠ p₀ := fun e => hq (e ▸ hp')
      rw [h q List.mem_cons_self hne, Bool.false_xor]
      exact ih (List.nodup_cons.1 hl).2 hp' fun p hp hne => h p (List.mem_cons_of_mem _ hp) hne

end Lxor

/-! ### Layers of Toffoli gates -/

/-- The Toffoli gates `c₁ p ∧ c₂ p → t p` for the entries `p` of a list. -/
def tofList {α : Type*} (l : List α) (c₁ c₂ t : α → ι) : List (Gate ι) :=
  l.map fun p => Gate.toffoli (c₁ p) (c₂ p) (t p)

section TofList

variable {α : Type*}

omit [Fintype ι] in
/-- **A layer of Toffoli gates.** If no control is a target, wire `v` receives the exclusive-or
of the products of the controls of the gates targeting it. -/
lemma listFn_tofList (l : List α) (c₁ c₂ t : α → ι)
    (hc : ∀ p ∈ l, ∀ q ∈ l, c₁ p ≠ t q ∧ c₂ p ≠ t q) (z : Bits ι) (v : ι) :
    Circ.listFn (tofList l c₁ c₂ t) z v =
      xor (z v) (lxor l fun p => decide (t p = v) && (z (c₁ p) && z (c₂ p))) := by
  induction l generalizing z with
  | nil => simp [tofList]
  | cons p l ih =>
    have hp := hc p List.mem_cons_self p List.mem_cons_self
    have ih' := ih (fun a ha b hb => hc a (List.mem_cons_of_mem _ ha) b
      (List.mem_cons_of_mem _ hb))
    simp only [tofList, List.map_cons, Circ.listFn_cons, Function.comp_apply] at ih' ⊢
    rw [ih']
    have hfn : (Gate.toffoli (c₁ p) (c₂ p) (t p)).fn z =
        Function.update z (t p) (xor (z (t p)) (z (c₁ p) && z (c₂ p))) := by
      simp [Gate.fn, tofFun, hp.1, hp.2]
    rw [hfn]
    have hrest : (lxor l fun q => decide (t q = v) &&
        (Function.update z (t p) (xor (z (t p)) (z (c₁ p) && z (c₂ p))) (c₁ q) &&
          Function.update z (t p) (xor (z (t p)) (z (c₁ p) && z (c₂ p))) (c₂ q))) =
        lxor l fun q => decide (t q = v) && (z (c₁ q) && z (c₂ q)) := by
      apply lxor_congr
      intro q hq
      have h' := hc q (List.mem_cons_of_mem _ hq) p List.mem_cons_self
      rw [Function.update_of_ne h'.1, Function.update_of_ne h'.2]
    rw [hrest, lxor_cons]
    by_cases hv : t p = v
    · subst hv
      simp only [Function.update_self, decide_true, Bool.true_and, Bool.xor_assoc]
    · rw [Function.update_of_ne (Ne.symm hv)]
      simp [hv]

omit [Fintype ι] in
/-- Wires that no gate of the layer targets keep their values. -/
lemma listFn_tofList_of_not (l : List α) (c₁ c₂ t : α → ι)
    (hc : ∀ p ∈ l, ∀ q ∈ l, c₁ p ≠ t q ∧ c₂ p ≠ t q) (z : Bits ι) (v : ι)
    (hv : ∀ p ∈ l, t p ≠ v) : Circ.listFn (tofList l c₁ c₂ t) z v = z v := by
  rw [listFn_tofList l c₁ c₂ t hc, lxor_eq_false, Bool.xor_false]
  intro p hp
  simp [hv p hp]

omit [Fintype ι] [DecidableEq ι] in
lemma tofList_classical (l : List α) (c₁ c₂ t : α → ι) :
    ∀ g ∈ tofList l c₁ c₂ t, Circ.Classical g := by
  intro g hg
  obtain ⟨p, -, rfl⟩ := List.mem_map.1 hg
  trivial

omit [Fintype ι] [DecidableEq ι] in
lemma elem_tofList (l : List α) (c₁ c₂ t : α → ι)
    (h : ∀ p ∈ l, c₁ p ≠ c₂ p ∧ c₁ p ≠ t p ∧ c₂ p ≠ t p) :
    ∀ g ∈ tofList l c₁ c₂ t, g.Elem := by
  intro g hg
  obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hg
  exact h p hp

omit [Fintype ι] [DecidableEq ι] in
@[simp] lemma length_tofList (l : List α) (c₁ c₂ t : α → ι) :
    (tofList l c₁ c₂ t).length = l.length := List.length_map _

omit [Fintype ι] [DecidableEq ι] in
lemma tof_tofList (l : List α) (c₁ c₂ t : α → ι) :
    ((tofList l c₁ c₂ t).map Gate.tof).sum = l.length := by
  induction l with
  | nil => rfl
  | cons p l ih =>
    simp only [tofList, List.map_cons, List.sum_cons, List.length_cons] at ih ⊢
    rw [ih]
    show 1 + l.length = l.length + 1
    omega

omit [Fintype ι] [DecidableEq ι] in
lemma frame_tofList (l : List α) (c₁ c₂ t : α → ι) (U : ι → Prop)
    (h : ∀ p ∈ l, U (c₁ p) ∧ U (c₂ p) ∧ U (t p)) : Circ.Frame (tofList l c₁ c₂ t) U := by
  intro g hg w hw
  obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hg
  simp only [Gate.wires, List.mem_cons, List.not_mem_nil, or_false] at hw
  rcases hw with rfl | rfl | rfl
  · exact (h p hp).1
  · exact (h p hp).2.1
  · exact (h p hp).2.2

end TofList

/-! ### All elements of a finite type -/

/-- The elements of a finite type, each listed once, in the order of its explicit enumeration. -/
def univL (α : Type*) [Enum α] : List α := Enum.elems

lemma mem_univL {α : Type*} [Enum α] (a : α) : a ∈ univL α := Enum.mem_elems a

lemma nodup_univL (α : Type*) [Enum α] : (univL α).Nodup := Enum.nodup_elems

lemma length_univL (α : Type*) [Enum α] [Fintype α] : (univL α).length = Fintype.card α :=
  Enum.length_elems

/-! ### The decoder is elementary -/

omit [Fintype ι] [DecidableEq ι] in
/-- **The one-hot decoder is elementary** for injective indicator wires disjoint from the
address wires. -/
lemma elem_decoder : ∀ (k : ℕ) (x : Fin k → ι) (e : Bits (Fin k) → ι),
    Function.Injective e → (∀ i a, x i ≠ e a) → ∀ g ∈ Circ.decoder k x e, g.Elem
  | 0, x, e, _, _ => by
    intro g hg
    simp only [Circ.decoder, List.mem_singleton] at hg
    subst hg
    trivial
  | k + 1, x, e, he, hxe => by
    intro g hg
    have hne : ∀ a : Bits (Fin k), e (Fin.cons false a) ≠ e (Fin.cons true a) := fun a h => by
      have := congrFun (he h) 0
      simp at this
    simp only [Circ.decoder, List.mem_append, List.mem_flatMap, List.mem_cons,
      List.not_mem_nil, or_false] at hg
    rcases hg with hg | ⟨a, -, rfl | rfl⟩
    · exact elem_decoder k _ _ (fun a b h => Fin.cons_right_injective _ (he h))
        (fun i a => hxe _ _) g hg
    · show _ ≠ _ ∧ _ ≠ _ ∧ _ ≠ _
      exact ⟨fun h => hxe 0 _ h.symm, hne a, hxe 0 _⟩
    · show _ ≠ _
      exact fun h => hne a h.symm

/-! ### Hadamard layers -/

/-- **A layer of Hadamard gates on an injective register is an involution.** -/
lemma hReg_mul_self {m : ℕ} {r : Fin m → ι} (hr : Function.Injective r) :
    Circ.listOp (Circ.hReg r) * Circ.listOp (Circ.hReg r) = 1 := by
  have h := XorLk.hReg_conj_mask hr (fun _ => bzero) (fun _ _ => rfl)
  simp only [zdot_zero_right, sgn_zero, bxor_zero_right] at h
  rw [mono_id_one, Matrix.mul_one] at h
  rw [h]
  have : (fun z => regSet r (z ∘ r) z) = id := funext fun z => regSet_self hr z
  rw [this, mono_id_one]

/-! ### One-hot inner products -/

/-- **The binary inner product with a one-hot vector** selects one entry. -/
lemma dot_onehot {a : ℕ} (u : Fin a → Bool) (j₀ : Fin a) :
    Gray.dot u (fun j => decide (j = j₀)) = u j₀ := by
  apply bv_inj
  rw [Gray.bv_dot, zdot, Finset.sum_eq_single j₀]
  · simp
  · intro j _ hj
    simp [hj]
  · simp

end Ext

end Graded
