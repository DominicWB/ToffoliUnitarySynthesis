import GradedSynthesis.Colour.Blk

/-!
# The algebra of normal forms `mono π θ * blk q A`

An operator in normal form permutes the basis states off a register `q` by `π`, multiplies by the
phase `θ` and applies `A z` to the register, where `π`, `θ` and `A` read only the wires off `q`
(`OffQ`, `ReadsOff`). Normal forms are closed under products (`nf_mul_nf`) and under register-
local selections (`blk_nf`), which covers lifting (`liftOp`) and selections over control wires.
-/

open Matrix

set_option linter.unusedSectionVars false

namespace Graded

namespace Colour

variable {ι Q : Type*} [Fintype ι] [DecidableEq ι] [Fintype Q] [DecidableEq Q] {q : Q → ι}

lemma blk_apply_sum (hq : Function.Injective q) (A : Bits ι → Op Q) (y z : Bits ι) :
    blk q A y z = ∑ u : Bits Q, if y = Function.extend q u z then A z u (z ∘ q) else 0 := by
  rw [blk_apply, Finset.sum_eq_single (y ∘ q)]
  · by_cases h : AgreeOff q y z
    · rw [if_pos h, if_pos ((agreeOff_iff_eq_extend hq y z).1 h)]
    · rw [if_neg h, if_neg (fun h' => h ((agreeOff_iff_eq_extend hq y z).2 h'))]
  · intro u _ hu
    rw [if_neg]
    intro h
    exact hu ((eq_extend_iff hq u y z).1 h).1
  · simp

/-- **Two register-local operators compose** when the later one reads its controls off the
register. -/
lemma blk_mul_blk (hq : Function.Injective q) {A B : Bits ι → Op Q} (hA : ReadsOff q A) :
    blk q A * blk q B = blk q (fun z => A z * B z) := by
  ext z' z
  rw [Matrix.mul_apply]
  simp_rw [blk_apply_sum hq B _ z, Finset.mul_sum, mul_ite, mul_zero]
  rw [Finset.sum_comm]
  simp only [Finset.sum_ite_eq', Finset.mem_univ, if_true]
  have key : ∀ u : Bits Q, AgreeOff q z' (Function.extend q u z) ↔ AgreeOff q z' z := fun u =>
    ⟨fun h => h.trans (agreeOff_extend u z), fun h => h.trans (agreeOff_extend u z).symm⟩
  simp only [blk_apply, key, Function.extend_comp hq, hA z]
  split_ifs with h
  · rw [Matrix.mul_apply]
  · simp

/-- **Normal forms compose.** -/
lemma nf_mul_nf (hq : Function.Injective q) {π π' : Bits ι → Bits ι} (_hπ : OffQ q π)
    (hπ' : OffQ q π') {θ θ' : Bits ι → ℂ} (_hθ : ReadsOff q θ) (hθ' : ReadsOff q θ')
    {A A' : Bits ι → Op Q} (hA : ReadsOff q A) :
    (mono π θ * blk q A) * (mono π' θ' * blk q A') =
      mono (π ∘ π') (fun z => θ (π' z) * θ' z) * blk q (fun z => A (π' z) * A' z) := by
  rw [Matrix.mul_assoc, ← Matrix.mul_assoc (blk q A), blk_mul_mono hq hπ' hθ',
    Matrix.mul_assoc, blk_mul_blk hq (A := fun z => A (π' z)) (hA.comp hπ'), ← Matrix.mul_assoc,
    mono_mul_mono]

lemma OffQ.nf_comp {π π' : Bits ι → Bits ι} (hπ : OffQ q π) (hπ' : OffQ q π') :
    OffQ q (π ∘ π') := hπ.comp hπ'

lemma ReadsOff.nf_ph {π' : Bits ι → Bits ι} (hπ' : OffQ q π') {θ θ' : Bits ι → ℂ}
    (hθ : ReadsOff q θ) (hθ' : ReadsOff q θ') : ReadsOff q (fun z => θ (π' z) * θ' z) :=
  fun z v => by
    show θ (π' _) * θ' _ = θ (π' _) * θ' _
    rw [hπ', hθ, hθ']

lemma ReadsOff.nf_op {π' : Bits ι → Bits ι} (hπ' : OffQ q π') {A A' : Bits ι → Op Q}
    (hA : ReadsOff q A) (hA' : ReadsOff q A') : ReadsOff q (fun z => A (π' z) * A' z) :=
  fun z v => by
    show A (π' _) * A' _ = A (π' _) * A' _
    rw [hπ', hA, hA']

/-! ### Trivial normal forms -/

lemma one_eq_nf (hq : Function.Injective q) :
    (1 : Op ι) = mono id (fun _ => 1) * blk q (fun _ => 1) := by
  rw [mono_id_one, Matrix.one_mul, ← liftOp_eq_blk hq, liftOp_one hq]

lemma mono_eq_nf (hq : Function.Injective q) (π : Bits ι → Bits ι) (θ : Bits ι → ℂ) :
    mono π θ = mono π θ * blk q (fun _ => 1) := by
  rw [← liftOp_eq_blk hq, liftOp_one hq, Matrix.mul_one]

lemma blk_eq_nf (A : Bits ι → Op Q) : blk q A = mono id (fun _ => 1) * blk q A := by
  rw [mono_id_one, Matrix.one_mul]

lemma smul_nf (c : ℂ) (π : Bits ι → Bits ι) (θ : Bits ι → ℂ) (A : Bits ι → Op Q) :
    c • (mono π θ * blk q A) = mono π (fun z => c * θ z) * blk q A := by
  rw [← Matrix.smul_mul]
  congr 1
  ext a b
  simp only [mono, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul]
  split_ifs <;> ring

lemma ite_nf (b : Prop) [Decidable b] (π π' : Bits ι → Bits ι) (θ θ' : Bits ι → ℂ)
    (A A' : Bits ι → Op Q) :
    (if b then mono π θ * blk q A else mono π' θ' * blk q A') =
      mono (if b then π else π') (if b then θ else θ') * blk q (if b then A else A') := by
  split_ifs <;> rfl

lemma offQ_ite {b : Prop} [Decidable b] {π π' : Bits ι → Bits ι} (h : OffQ q π) (h' : OffQ q π') :
    OffQ q (if b then π else π') := by
  split_ifs; exacts [h, h']

lemma readsOff_ite {β : Type*} {b : Prop} [Decidable b] {θ θ' : Bits ι → β} (h : ReadsOff q θ)
    (h' : ReadsOff q θ') : ReadsOff q (if b then θ else θ') := by
  split_ifs; exacts [h, h']

/-! ### Register-local selections of normal forms -/

section Nested

variable {R : Type*} [Fintype R] [DecidableEq R] {r : R → ι} {s : Q → R}

lemma extend_comp_eq (hr : Function.Injective r) (hs : Function.Injective s) (v : Bits Q)
    (z : Bits ι) :
    Function.extend (r ∘ s) v z = Function.extend r (Function.extend s v (z ∘ r)) z := by
  funext x
  by_cases hx : ∃ a, r a = x
  · obtain ⟨a, rfl⟩ := hx
    rw [hr.extend_apply]
    by_cases ha : ∃ b, s b = a
    · obtain ⟨b, rfl⟩ := ha
      rw [hs.extend_apply, show r (s b) = (r ∘ s) b from rfl, (hr.comp hs).extend_apply]
    · rw [Function.extend_apply' _ _ _ ha, Function.extend_apply']
      · rfl
      · rintro ⟨b, hb⟩
        exact ha ⟨b, hr hb⟩
  · rw [Function.extend_apply' _ _ _ hx, Function.extend_apply']
    rintro ⟨b, hb⟩
    exact hx ⟨s b, hb⟩

lemma agreeOff_comp_extend_iff (hr : Function.Injective r) (z' z : Bits ι) (w : Bits R) :
    AgreeOff (r ∘ s) z' (Function.extend r w z) ↔ AgreeOff r z' z ∧ AgreeOff s (z' ∘ r) w := by
  constructor
  · intro h
    refine ⟨fun k hk => ?_, fun k hk => ?_⟩
    · rw [h k (fun ⟨a, ha⟩ => hk ⟨s a, ha⟩), Function.extend_apply' _ _ _ hk]
    · have := h (r k) (fun ⟨a, ha⟩ => hk ⟨a, hr ha⟩)
      rwa [hr.extend_apply] at this
  · rintro ⟨h1, h2⟩ k hk
    by_cases hx : ∃ a, r a = k
    · obtain ⟨a, rfl⟩ := hx
      rw [hr.extend_apply]
      exact h2 a (fun ⟨b, hb⟩ => hk ⟨b, by simp [hb]⟩)
    · rw [Function.extend_apply' _ _ _ hx]
      exact h1 k hx

variable (r) in
/-- The permutation of a register-local selection of normal forms. -/
noncomputable def nestP (π : Bits ι → Bits R → Bits R) (z : Bits ι) : Bits ι :=
  Function.extend r (π z (z ∘ r)) z

lemma offQ_nestP (hr : Function.Injective r) (hs : Function.Injective s)
    {π : Bits ι → Bits R → Bits R} (hπ : ∀ z, OffQ s (π z)) (hπr : ReadsOff r π) :
    OffQ (r ∘ s) (nestP r π) := by
  intro z v
  unfold nestP
  rw [extend_comp_eq hr hs, hπr, Function.extend_comp hr, hπ z, extend_extend_eq,
    extend_comp_eq hr hs, Function.extend_comp hr, extend_extend_eq]

lemma readsOff_nest {β : Type*} (hr : Function.Injective r) (hs : Function.Injective s)
    {θ : Bits ι → Bits R → β} (hθ : ∀ z, ReadsOff s (θ z)) (hθr : ReadsOff r θ) :
    ReadsOff (r ∘ s) (fun z => θ z (z ∘ r)) := by
  intro z v
  show θ _ (_ ∘ r) = θ z (z ∘ r)
  rw [extend_comp_eq hr hs, hθr, Function.extend_comp hr, hθ z]

/-- **A register-local selection of normal forms is a normal form.** -/
lemma blk_nf (hr : Function.Injective r) (hs : Function.Injective s)
    {π : Bits ι → Bits R → Bits R} {θ : Bits ι → Bits R → ℂ} (A : Bits ι → Bits R → Op Q)
    (hπ : ∀ z, OffQ s (π z)) (hθ : ∀ z, ReadsOff s (θ z)) (hπr : ReadsOff r π)
    (hθr : ReadsOff r θ) :
    blk r (fun z => mono (π z) (θ z) * blk s (A z)) =
      mono (nestP r π) (fun z => θ z (z ∘ r)) * blk (r ∘ s) (fun z => A z (z ∘ r)) := by
  ext z' z
  rw [mono_mul_blk_apply (hr.comp hs) (offQ_nestP hr hs hπ hπr) (readsOff_nest hr hs hθ hθr),
    blk_apply, mono_mul_blk_apply hs (hπ z) (hθ z)]
  unfold nestP
  by_cases h1 : AgreeOff r z' z
  · by_cases h2 : AgreeOff s (z' ∘ r) (π z (z ∘ r))
    · rw [if_pos h1, if_pos h2, if_pos ((agreeOff_comp_extend_iff hr z' z _).2 ⟨h1, h2⟩)]
      rfl
    · rw [if_pos h1, if_neg h2, if_neg (fun h => h2 ((agreeOff_comp_extend_iff hr z' z _).1 h).2)]
  · rw [if_neg h1, if_neg (fun h => h1 ((agreeOff_comp_extend_iff hr z' z _).1 h).1)]

/-- **A lifted normal form is a normal form.** -/
lemma liftOp_nf (hr : Function.Injective r) (hs : Function.Injective s)
    {π : Bits R → Bits R} {θ : Bits R → ℂ} (A : Bits R → Op Q) (hπ : OffQ s π)
    (hθ : ReadsOff s θ) :
    liftOp r (mono π θ * blk s A) =
      mono (nestP r fun _ => π) (fun z => θ (z ∘ r)) * blk (r ∘ s) (fun z => A (z ∘ r)) := by
  rw [liftOp_eq_blk hr]
  exact blk_nf (π := fun _ => π) (θ := fun _ => θ) hr hs (fun _ => A) (fun _ => hπ) (fun _ => hθ)
    (fun _ _ => rfl) (fun _ _ => rfl)

end Nested

/-! ### Selections and lifts along sums and equivalences -/

section SumLift

variable {α β : Type*} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]

lemma selOpG_eq_blk (W : Bits α → Op β) :
    selOpG W = blk (Sum.inr : β → α ⊕ β) (fun z => W (z ∘ Sum.inl)) := by
  ext z z'
  simp only [selOpG, Matrix.of_apply, blk_apply]
  by_cases h : z ∘ Sum.inl = z' ∘ Sum.inl
  · rw [if_pos h, if_pos ((agreeOff_inr_iff z z').2 h), h]
  · rw [if_neg h, if_neg (fun h' => h ((agreeOff_inr_iff z z').1 h'))]

lemma nestP_inr (π : Bits (α ⊕ β) → Bits β → Bits β) (z : Bits (α ⊕ β)) :
    nestP Sum.inr π z = Sum.elim (z ∘ Sum.inl) (π z (z ∘ Sum.inr)) := by
  funext w
  rcases w with a | b
  · rw [nestP, Function.extend_apply' _ _ _ (by rintro ⟨b, hb⟩; cases hb)]; rfl
  · rw [nestP, Sum.inr_injective.extend_apply]; rfl

lemma nestP_inl (π : Bits (α ⊕ β) → Bits α → Bits α) (z : Bits (α ⊕ β)) :
    nestP Sum.inl π z = Sum.elim (π z (z ∘ Sum.inl)) (z ∘ Sum.inr) := by
  funext w
  rcases w with a | b
  · rw [nestP, Sum.inl_injective.extend_apply]; rfl
  · rw [nestP, Function.extend_apply' _ _ _ (by rintro ⟨b, hb⟩; cases hb)]; rfl

lemma nestP_equiv (e : α ≃ β) (π : Bits β → Bits α → Bits α) (z : Bits β) :
    nestP e π z = π z (z ∘ e) ∘ e.symm := by
  funext w
  have := e.injective.extend_apply (π z (z ∘ e)) z (e.symm w)
  rw [Equiv.apply_symm_apply] at this
  rw [nestP, this]
  rfl

end SumLift

/-! ### Conditional bit flips -/

section CondX

/-- A conditional bit flip of the basis state `z`. -/
def condX {κ : Type*} [DecidableEq κ] (c : Bool) (x : κ) (z : Bits κ) : Bits κ :=
  if c then xFun x z else z

lemma condX_apply_self {κ : Type*} [DecidableEq κ] (c : Bool) (x : κ) (z : Bits κ) :
    condX c x z x = xor c (z x) := by
  cases c <;> simp [condX, xFun]

lemma condX_apply_ne {κ : Type*} [DecidableEq κ] (c : Bool) {x w : κ} (h : w ≠ x) (z : Bits κ) :
    condX c x z w = z w := by
  cases c <;> simp [condX, xFun, h]

variable {R : Type*} [Fintype R] [DecidableEq R] {r : R → ι}

lemma extend_xFun (hr : Function.Injective r) (x : R) (v : Bits R) (z : Bits ι) :
    Function.extend r (xFun x v) z = xFun (r x) (Function.extend r v z) := by
  funext w
  by_cases hw : ∃ a, r a = w
  · obtain ⟨a, rfl⟩ := hw
    rw [hr.extend_apply]
    unfold xFun
    by_cases hax : a = x
    · subst hax; simp [hr.extend_apply]
    · rw [Function.update_of_ne hax, Function.update_of_ne (fun h => hax (hr h)),
        hr.extend_apply]
  · rw [Function.extend_apply' _ _ _ hw]
    unfold xFun
    rw [Function.update_of_ne (fun h => hw ⟨x, h.symm⟩), Function.extend_apply' _ _ _ hw]

lemma extend_condX (hr : Function.Injective r) (c : Bool) (x : R) (v : Bits R) (z : Bits ι) :
    Function.extend r (condX c x v) z = condX c (r x) (Function.extend r v z) := by
  cases c
  · rfl
  · exact extend_xFun hr x v z

/-- **Two conditional flips lift**: the conditions are read from the register's part of the
state, the flipped wires are the images of the register's wires. -/
lemma nestP_condX2 (hr : Function.Injective r) (f c : Bits ι → Bits R → Bool) (x₁ x₂ : R)
    (z : Bits ι) :
    nestP r (fun z y => condX (f z y) x₁ (condX (c z y) x₂ y)) z =
      condX (f z (z ∘ r)) (r x₁) (condX (c z (z ∘ r)) (r x₂) z) := by
  unfold nestP
  rw [extend_condX hr, extend_condX hr, extend_comp_self hr]

lemma offQ_condX {x : ι} (hx : ¬∃ a, q a = x) {c : Bits ι → Bool} (hc : ReadsOff q c) :
    OffQ q (fun z => condX (c z) x z) := by
  intro z v
  show condX (c _) x _ = Function.extend q v (condX (c z) x z)
  rw [hc]
  cases c z
  · rfl
  · unfold condX xFun
    simp only [if_true]
    rw [extend_update_comm hx, extend_apply_off hx]

end CondX

lemma extend_inr_comp_inl {α β : Type*} (v : Bits β) (z : Bits (α ⊕ β)) :
    Function.extend Sum.inr v z ∘ Sum.inl = z ∘ Sum.inl :=
  funext fun _ => Function.extend_apply' _ _ _ (by rintro ⟨b, hb⟩; cases hb)

lemma extend_comp_comp {R : Type*} [Fintype R] [DecidableEq R] {r : R → ι} {s : Q → R}
    (hr : Function.Injective r) (hs : Function.Injective s) (v : Bits Q) (z : Bits ι) :
    Function.extend (r ∘ s) v z ∘ r = Function.extend s v (z ∘ r) := by
  rw [extend_comp_eq hr hs, Function.extend_comp hr]

lemma support_mono_mul {Kc : Type*} {π : Bits ι → Bits ι} {θ : Bits ι → ℂ}
    {Y : Matrix (Bits ι) Kc ℂ} {z : Bits ι} {k : Kc} (h : (mono π θ * Y) z k ≠ 0) :
    ∃ b, z = π b ∧ Y b k ≠ 0 := by
  rw [mono_mul_apply] at h
  obtain ⟨b, -, hb⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  by_cases hzb : z = π b
  · rw [if_pos hzb] at hb
    exact ⟨b, hzb, fun h0 => hb (by rw [h0, mul_zero])⟩
  · rw [if_neg hzb] at hb
    exact absurd rfl hb

/-- **Five monomial steps around a local operator**, collected into one normal form. -/
lemma chain_nf (hq : Function.Injective q) {Kc : Type*}
    {p0 p1 p2 p3 p4 : Bits ι → Bits ι} {t0 t1 t2 t3 t4 : Bits ι → ℂ} (A : Bits ι → Op Q)
    (Y : Matrix (Bits ι) Kc ℂ) (h0 : OffQ q p0) (h1 : OffQ q p1) (ht0 : ReadsOff q t0)
    (ht1 : ReadsOff q t1) :
    mono p4 t4 * (mono p3 t3 * (mono p2 t2 * (blk q A * (mono p1 t1 * (mono p0 t0 * Y))))) =
      mono (p4 ∘ p3 ∘ p2 ∘ p1 ∘ p0)
        (fun z => t4 ((p3 ∘ p2 ∘ p1 ∘ p0) z) * (t3 ((p2 ∘ p1 ∘ p0) z) * (t2 ((p1 ∘ p0) z) *
          (t1 (p0 z) * t0 z)))) *
        (blk q (fun z => A (p1 (p0 z))) * Y) := by
  rw [← Matrix.mul_assoc (blk q A) (mono p1 t1), blk_mul_mono hq h1 ht1, Matrix.mul_assoc,
    ← Matrix.mul_assoc (blk q _) (mono p0 t0), blk_mul_mono hq h0 ht0]
  simp only [← Matrix.mul_assoc, mono_mul_mono]

lemma readsOff_chain {p0 p1 p2 p3 : Bits ι → Bits ι} {t0 t1 t2 t3 t4 : Bits ι → ℂ}
    (h0 : OffQ q p0) (h1 : OffQ q p1) (h2 : OffQ q p2) (h3 : OffQ q p3) (ht0 : ReadsOff q t0)
    (ht1 : ReadsOff q t1) (ht2 : ReadsOff q t2) (ht3 : ReadsOff q t3) (ht4 : ReadsOff q t4) :
    ReadsOff q (fun z => t4 ((p3 ∘ p2 ∘ p1 ∘ p0) z) * (t3 ((p2 ∘ p1 ∘ p0) z) *
      (t2 ((p1 ∘ p0) z) * (t1 (p0 z) * t0 z)))) := by
  intro z v
  simp only [Function.comp_apply]
  rw [h0 z v, h1 _ v, h2 _ v, h3 _ v, ht4, ht3, ht2, ht1, ht0]

end Colour

end Graded
