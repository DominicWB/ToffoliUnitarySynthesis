import GradedSynthesis.GNode.Ts

/-!
# Wire-local operators with classical controls

On a wire set `ι` with a register `q : Q → ι`, `blk q A` applies on every basis input `z` the
operator `A z` to the register `q` and leaves all other wires unchanged; `A z` may depend on the
wires outside `q` (classical controls). An `H`-free gate list that does not touch `q` acts by a
monomial matrix `mono π θ` whose basis map `π` commutes with every rewrite of `q` (`OffQ`) and
whose phase ignores `q` (`ReadsOff`). The products used to analyse a circuit that interleaves such
gate lists with one register-local operator have the normal form `mono π θ * blk q A`:

* `mono_mul_blk_apply`: the matrix of the normal form;
* `blk_mul_mono`: a monomial step before the local operator moves out, the local operator now
  reading the controls after the step;
* `nf_mul_eq`: two normal forms agree on every input supported where their basis maps, phases and
  local operators agree;
* `liftOp_eq_blk`, `liftOp_blk`: lifted operators are local operators;
* `offQ_listFn`, `readsOff_listPh`: gate lists off `q`.
-/

open Matrix

set_option linter.unusedSectionVars false

namespace Graded

namespace Colour

variable {ι Q : Type*} [Fintype ι] [DecidableEq ι] [Fintype Q] [DecidableEq Q]

/-- A map of basis states that commutes with every rewrite of the register `q`. -/
def OffQ (q : Q → ι) (π : Bits ι → Bits ι) : Prop :=
  ∀ z v, π (Function.extend q v z) = Function.extend q v (π z)

/-- A function of basis states that ignores the register `q`. -/
def ReadsOff {β : Type*} (q : Q → ι) (θ : Bits ι → β) : Prop :=
  ∀ z v, θ (Function.extend q v z) = θ z

/-- **A register-local operator with classical controls**: on the basis input `z` it applies
`A z` to the register `q`; every other wire is unchanged. -/
noncomputable def blk (q : Q → ι) (A : Bits ι → Op Q) : Op ι :=
  Matrix.of fun z' z => if AgreeOff q z' z then A z (z' ∘ q) (z ∘ q) else 0

lemma blk_apply (q : Q → ι) (A : Bits ι → Op Q) (z' z : Bits ι) :
    blk q A z' z = if AgreeOff q z' z then A z (z' ∘ q) (z ∘ q) else 0 := rfl

variable {q : Q → ι}

lemma OffQ.comp_q (hq : Function.Injective q) {π : Bits ι → Bits ι} (hπ : OffQ q π)
    (z : Bits ι) : π z ∘ q = z ∘ q := by
  have h := hπ z (z ∘ q)
  rw [extend_comp_self hq] at h
  rw [h, Function.extend_comp hq]

lemma OffQ.agree (hq : Function.Injective q) {π : Bits ι → Bits ι} (hπ : OffQ q π)
    {z w : Bits ι} (h : AgreeOff q z w) : AgreeOff q (π z) (π w) := by
  rw [(agreeOff_iff_eq_extend hq z w).1 h, hπ]
  exact agreeOff_extend _ _

lemma OffQ.comp {π π' : Bits ι → Bits ι} (hπ : OffQ q π) (hπ' : OffQ q π') :
    OffQ q (π ∘ π') := fun z v => by
  simp only [Function.comp_apply]
  rw [hπ', hπ]

lemma offQ_id : OffQ q (id : Bits ι → Bits ι) := fun _ _ => rfl

lemma ReadsOff.comp {β : Type*} {θ : Bits ι → β} {π : Bits ι → Bits ι} (hθ : ReadsOff q θ)
    (hπ : OffQ q π) : ReadsOff q (θ ∘ π) := fun z v => by
  simp only [Function.comp_apply]
  rw [hπ, hθ]

lemma readsOff_const {β : Type*} (b : β) : ReadsOff q (fun _ : Bits ι => b) := fun _ _ => rfl

lemma ReadsOff.mul {θ θ' : Bits ι → ℂ} (hθ : ReadsOff q θ) (hθ' : ReadsOff q θ') :
    ReadsOff q (fun z => θ z * θ' z) := fun z v => by
  show θ _ * θ' _ = _
  rw [hθ, hθ']

/-- **The normal form**: the matrix of `mono π θ * blk q A`. -/
lemma mono_mul_blk_apply (hq : Function.Injective q) {π : Bits ι → Bits ι} (hπ : OffQ q π)
    {θ : Bits ι → ℂ} (hθ : ReadsOff q θ) (A : Bits ι → Op Q) (z' z : Bits ι) :
    (mono π θ * blk q A) z' z =
      if AgreeOff q z' (π z) then θ z * A z (z' ∘ q) (z ∘ q) else 0 := by
  rw [Matrix.mul_apply]
  by_cases hz : AgreeOff q z' (π z)
  · rw [if_pos hz, Finset.sum_eq_single (Function.extend q (z' ∘ q) z)]
    · have h1 : z' = π (Function.extend q (z' ∘ q) z) := by
        rw [hπ]; exact (agreeOff_iff_eq_extend hq z' (π z)).1 hz
      rw [mono_apply, if_pos h1, blk_apply, if_pos (agreeOff_extend _ _), hθ,
        Function.extend_comp hq]
    · intro y _ hy
      rw [mono_apply]
      split_ifs with h1
      · rw [blk_apply]
        split_ifs with h2
        · exfalso
          apply hy
          have hyq : y ∘ q = z' ∘ q := by rw [h1, hπ.comp_q hq]
          calc y = Function.extend q (y ∘ q) z := (agreeOff_iff_eq_extend hq y z).1 h2
            _ = Function.extend q (z' ∘ q) z := by rw [hyq]
        · rw [mul_zero]
      · rw [zero_mul]
    · simp
  · rw [if_neg hz]
    apply Finset.sum_eq_zero
    intro y _
    rw [mono_apply]
    split_ifs with h1
    · rw [blk_apply]
      split_ifs with h2
      · exfalso
        apply hz
        rw [h1]
        exact hπ.agree hq h2
      · rw [mul_zero]
    · rw [zero_mul]

/-- The local operator alone is a normal form. -/
lemma blk_eq_mono_mul (A : Bits ι → Op Q) :
    blk q A = mono id (fun _ => 1) * blk q A := by
  rw [mono_id_one, Matrix.one_mul]

/-- **A monomial step before the local operator moves out**; the local operator then reads the
controls after the step. -/
lemma blk_mul_mono (hq : Function.Injective q) {π : Bits ι → Bits ι} (hπ : OffQ q π)
    {θ : Bits ι → ℂ} (hθ : ReadsOff q θ) (A : Bits ι → Op Q) :
    blk q A * mono π θ = mono π θ * blk q (fun z => A (π z)) := by
  ext z' z
  rw [mono_mul_blk_apply hq hπ hθ, mul_mono_apply, blk_apply, hπ.comp_q hq]
  split_ifs <;> ring

/-- **Two normal forms agree on every input supported where their basis maps, phases and local
operators agree.** -/
lemma nf_mul_eq (hq : Function.Injective q) {π π' : Bits ι → Bits ι} (hπ : OffQ q π)
    (hπ' : OffQ q π') {θ θ' : Bits ι → ℂ} (hθ : ReadsOff q θ) (hθ' : ReadsOff q θ')
    {A A' : Bits ι → Op Q} {Kc : Type*} (X : Matrix (Bits ι) Kc ℂ) (S : Bits ι → Prop)
    (hS : ∀ z c, X z c ≠ 0 → S z)
    (h : ∀ z, S z → π z = π' z ∧ θ z = θ' z ∧ A z = A' z) :
    mono π θ * (blk q A * X) = mono π' θ' * (blk q A' * X) := by
  rw [← Matrix.mul_assoc, ← Matrix.mul_assoc]
  ext z' c
  rw [Matrix.mul_apply, Matrix.mul_apply]
  apply Finset.sum_congr rfl
  intro z _
  rw [mono_mul_blk_apply hq hπ hθ, mono_mul_blk_apply hq hπ' hθ']
  by_cases hX : X z c = 0
  · rw [hX, mul_zero, mul_zero]
  · obtain ⟨e1, e2, e3⟩ := h z (hS z c hX)
    rw [e1, e2, e3]

/-! ### Lifted operators -/

lemma liftOp_eq_blk (hq : Function.Injective q) (M : Op Q) :
    liftOp q M = blk q (fun _ => M) := by
  ext z' z
  rw [liftOp_apply hq, blk_apply]

/-- **A lifted local operator is local.** -/
lemma liftOp_blk {κ : Type*} [Fintype κ] [DecidableEq κ] {f : ι → κ} (hf : Function.Injective f)
    (A : Bits ι → Op Q) :
    liftOp f (blk q A) = blk (f ∘ q) (fun z => A (z ∘ f)) := by
  ext z' z
  rw [liftOp_apply hf, blk_apply, blk_apply]
  have e := agreeOff_comp_iff (g := q) hf z' z
  by_cases h1 : AgreeOff f z' z
  · by_cases h2 : AgreeOff q (z' ∘ f) (z ∘ f)
    · rw [if_pos h1, if_pos h2, if_pos (e.2 ⟨h1, h2⟩)]; rfl
    · rw [if_pos h1, if_neg h2, if_neg (fun h => h2 (e.1 h).2)]
  · rw [if_neg h1, if_neg (fun h => h1 (e.1 h).1)]

/-! ### Gate lists off the register -/

lemma extend_update_comm {z : Bits ι} {v : Bits Q} {t : ι} (ht : ¬∃ a, q a = t) (b : Bool) :
    Function.extend q v (Function.update z t b) = Function.update (Function.extend q v z) t b := by
  funext w
  by_cases hw : w = t
  · subst hw
    rw [Function.extend_apply' _ _ _ ht, Function.update_self, Function.update_self]
  · rw [Function.update_of_ne hw]
    by_cases hw' : ∃ a, q a = w
    · obtain ⟨a, rfl⟩ := hw'
      classical
      simp only [Function.extend_def, dif_pos (show ∃ b, q b = q a from ⟨a, rfl⟩)]
    · rw [Function.extend_apply' _ _ _ hw', Function.extend_apply' _ _ _ hw',
        Function.update_of_ne hw]

lemma extend_apply_off {z : Bits ι} {v : Bits Q} {t : ι} (ht : ¬∃ a, q a = t) :
    Function.extend q v z t = z t :=
  Function.extend_apply' _ _ _ ht

lemma offQ_fn (g : Gate ι) (hg : ∀ w ∈ g.wires, ¬∃ a, q a = w) : OffQ q g.fn := by
  intro z v
  cases g with
  | x t =>
    have ht := hg t (by simp [Gate.wires])
    show xFun t _ = Function.extend q v (xFun t z)
    unfold xFun
    rw [extend_apply_off ht, extend_update_comm ht]
  | cnot c t =>
    have hc := hg c (by simp [Gate.wires])
    have ht := hg t (by simp [Gate.wires])
    show cnotFun c t _ = Function.extend q v (cnotFun c t z)
    unfold cnotFun
    split_ifs
    · rfl
    · rw [extend_apply_off ht, extend_apply_off hc, extend_update_comm ht]
  | toffoli c₁ c₂ t =>
    have hc₁ := hg c₁ (by simp [Gate.wires])
    have hc₂ := hg c₂ (by simp [Gate.wires])
    have ht := hg t (by simp [Gate.wires])
    show tofFun c₁ c₂ t _ = Function.extend q v (tofFun c₁ c₂ t z)
    unfold tofFun
    split_ifs
    · rfl
    · rw [extend_apply_off ht, extend_apply_off hc₁, extend_apply_off hc₂,
        extend_update_comm ht]
  | h i => rfl
  | z i => rfl
  | s i => rfl
  | sdg i => rfl
  | cz a b => rfl
  | t i => rfl
  | tdg i => rfl

lemma readsOff_ph (g : Gate ι) (hg : ∀ w ∈ g.wires, ¬∃ a, q a = w) : ReadsOff q g.ph := by
  intro z v
  cases g with
  | z i =>
    have hi := hg i (by simp [Gate.wires])
    show phaseOn i _ _ = phaseOn i _ _
    unfold phaseOn; rw [extend_apply_off hi]
  | s i =>
    have hi := hg i (by simp [Gate.wires])
    show phaseOn i _ _ = phaseOn i _ _
    unfold phaseOn; rw [extend_apply_off hi]
  | sdg i =>
    have hi := hg i (by simp [Gate.wires])
    show phaseOn i _ _ = phaseOn i _ _
    unfold phaseOn; rw [extend_apply_off hi]
  | t i =>
    have hi := hg i (by simp [Gate.wires])
    show phaseOn i _ _ = phaseOn i _ _
    unfold phaseOn; rw [extend_apply_off hi]
  | tdg i =>
    have hi := hg i (by simp [Gate.wires])
    show phaseOn i _ _ = phaseOn i _ _
    unfold phaseOn; rw [extend_apply_off hi]
  | cz a b =>
    have ha := hg a (by simp [Gate.wires])
    have hb := hg b (by simp [Gate.wires])
    show czPhase a b _ = czPhase a b _
    unfold czPhase; rw [extend_apply_off ha, extend_apply_off hb]
  | h i => rfl
  | x i => rfl
  | cnot c t => rfl
  | toffoli c₁ c₂ t => rfl

lemma offQ_listFn : ∀ (gs : List (Gate ι)), Circ.Frame gs (fun w => ¬∃ a, q a = w) →
    OffQ q (Circ.listFn gs)
  | [], _ => offQ_id
  | g :: gs, h => by
    rw [Circ.listFn_cons]
    exact (offQ_listFn gs h.cons).comp (offQ_fn g h.head)

lemma readsOff_listPh : ∀ (gs : List (Gate ι)), Circ.Frame gs (fun w => ¬∃ a, q a = w) →
    ReadsOff q (Circ.listPh gs)
  | [], _ => readsOff_const 1
  | g :: gs, h => by
    intro z v
    simp only [Circ.listPh]
    rw [offQ_fn g h.head z v, readsOff_listPh gs h.cons, readsOff_ph g h.head]

end Colour

end Graded
