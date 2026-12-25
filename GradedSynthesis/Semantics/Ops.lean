import Mathlib.LinearAlgebra.UnitaryGroup
import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# Computational-basis operators on qubit wires

This file fixes the mathematical objects used by the circuit semantics.

* `Bits ι` is the computational basis of the qubits on a finite wire set `ι`.
* `Op ι` is the type of linear operators on those qubits, written as matrices in that basis.
* `mono φ θ` is the monomial matrix sending the basis vector `b` to `θ b • e (φ b)`.
  Classical reversible gates and diagonal phase gates are monomial.
* `bemb g` is the basis embedding `b ↦ e (g b)`.
* `liftOp f M` lifts an operator on the wires `ι` to the wires `κ` along an injective wire map
  `f : ι → κ`, acting as the identity on the remaining wires.
* `oneQ i g` is the single-qubit matrix `g` acting on wire `i`.

All statements are exact matrix identities; nothing here is approximate.
-/

open Matrix

namespace Graded

/-- Computational-basis labels of the qubits on the wire set `ι`. -/
abbrev Bits (ι : Type*) := ι → Bool

/-- Operators on the qubits of the wire set `ι`, as matrices in the computational basis. -/
abbrev Op (ι : Type*) := Matrix (Bits ι) (Bits ι) ℂ

/-! ### Monomial matrices and basis embeddings -/

section Mono

variable {α β γ : Type*}

/-- The monomial matrix sending the basis vector `b` to `θ b • e (φ b)`. -/
def mono [DecidableEq α] (φ : β → α) (θ : β → ℂ) : Matrix α β ℂ :=
  Matrix.of fun a b => if a = φ b then θ b else 0

@[simp] lemma mono_apply [DecidableEq α] (φ : β → α) (θ : β → ℂ) (a : α) (b : β) :
    mono φ θ a b = if a = φ b then θ b else 0 := rfl

/-- The basis embedding `b ↦ e (g b)`. -/
def bemb [DecidableEq α] (g : β → α) : Matrix α β ℂ := mono g fun _ => 1

@[simp] lemma bemb_apply [DecidableEq α] (g : β → α) (a : α) (b : β) :
    bemb g a b = if a = g b then 1 else 0 := rfl

lemma mul_mono_apply [Fintype α] [DecidableEq α] (A : Matrix γ α ℂ) (φ : β → α) (θ : β → ℂ)
    (c : γ) (b : β) : (A * mono φ θ) c b = A c (φ b) * θ b := by
  simp only [Matrix.mul_apply, mono_apply, mul_ite, mul_zero]
  rw [Finset.sum_ite_eq']
  simp

lemma mul_bemb_apply [Fintype α] [DecidableEq α] (A : Matrix γ α ℂ) (g : β → α)
    (c : γ) (b : β) : (A * bemb g) c b = A c (g b) := by
  rw [bemb, mul_mono_apply, mul_one]

lemma mono_mul_apply [Fintype β] [DecidableEq α] (φ : β → α) (θ : β → ℂ)
    (A : Matrix β γ ℂ) (a : α) (c : γ) :
    (mono φ θ * A) a c = ∑ b, if a = φ b then θ b * A b c else 0 := by
  simp only [Matrix.mul_apply, mono_apply, ite_mul, zero_mul]

lemma bemb_mul_apply [Fintype β] [DecidableEq α] (g : β → α) (A : Matrix β γ ℂ) (a : α)
    (c : γ) : (bemb g * A) a c = ∑ b, if a = g b then A b c else 0 := by
  rw [bemb, mono_mul_apply]
  simp

/-- Left multiplication by a monomial matrix whose map is a bijection. -/
lemma equiv_mono_mul_apply [Fintype β] [DecidableEq α] (e : β ≃ α) (θ : β → ℂ)
    (A : Matrix β γ ℂ) (a : α) (c : γ) :
    (mono e θ * A) a c = θ (e.symm a) * A (e.symm a) c := by
  rw [mono_mul_apply, Finset.sum_eq_single (e.symm a)]
  · simp
  · intro b _ hb
    have : a ≠ e b := by
      intro h; apply hb; rw [h]; simp
    simp [this]
  · simp

/-- Left multiplication by a basis embedding with an injective map. -/
lemma bemb_mul_apply_of_injective [Fintype β] [DecidableEq α] {g : β → α}
    (hg : Function.Injective g) (A : Matrix β γ ℂ) (b : β) (c : γ) :
    (bemb g * A) (g b) c = A b c := by
  rw [bemb_mul_apply, Finset.sum_eq_single b]
  · simp
  · intro b' _ hb'
    rw [if_neg]
    intro h; exact hb' (hg h).symm
  · simp

lemma bemb_mul_apply_of_not_mem [Fintype β] [DecidableEq α] {g : β → α}
    (A : Matrix β γ ℂ) (a : α) (ha : ∀ b, a ≠ g b) (c : γ) :
    (bemb g * A) a c = 0 := by
  rw [bemb_mul_apply]
  exact Finset.sum_eq_zero fun b _ => if_neg (ha b)

lemma mono_mul_mono [Fintype α] [DecidableEq α] [DecidableEq γ] (φ₂ : α → γ) (θ₂ : α → ℂ)
    (φ₁ : β → α) (θ₁ : β → ℂ) :
    mono φ₂ θ₂ * mono φ₁ θ₁ = mono (φ₂ ∘ φ₁) (fun b => θ₂ (φ₁ b) * θ₁ b) := by
  ext c b
  rw [mul_mono_apply]
  simp only [mono_apply, Function.comp]
  split_ifs <;> simp

lemma bemb_mul_bemb [Fintype α] [DecidableEq α] [DecidableEq γ] (g₂ : α → γ) (g₁ : β → α) :
    bemb g₂ * bemb g₁ = bemb (g₂ ∘ g₁) := by
  rw [bemb, bemb, mono_mul_mono]
  simp [bemb]

lemma mono_id_one [DecidableEq α] : (mono id (fun _ => 1) : Matrix α α ℂ) = 1 := by
  ext a b
  simp [Matrix.one_apply]

lemma mono_id_eq_diagonal [DecidableEq α] (θ : α → ℂ) :
    (mono id θ : Matrix α α ℂ) = Matrix.diagonal θ := by
  ext a b
  by_cases h : a = b
  · subst h; simp
  · simp [h]

lemma conjTranspose_mono_equiv [DecidableEq α] [DecidableEq β] (e : β ≃ α) (θ : β → ℂ) :
    (mono e θ)ᴴ = mono e.symm (fun a => star (θ (e.symm a))) := by
  ext b a
  simp only [conjTranspose_apply, mono_apply]
  by_cases h : b = e.symm a
  · subst h; simp
  · have h' : a ≠ e b := by
      intro h'; apply h; rw [h']; simp
    simp [h, h']

lemma conjTranspose_bemb_mul_bemb [Fintype α] [DecidableEq α] [DecidableEq β] {g : β → α}
    (hg : Function.Injective g) : (bemb g)ᴴ * bemb g = 1 := by
  ext b b'
  rw [mul_bemb_apply]
  simp only [conjTranspose_apply, bemb_apply, Matrix.one_apply]
  by_cases h : b = b'
  · subst h; simp
  · have : g b' ≠ g b := fun h' => h (hg h').symm
    simp [this, h]

/-- A monomial matrix built from a bijection and unimodular phases is unitary. -/
lemma mono_equiv_mem_unitaryGroup [Fintype α] [DecidableEq α] (e : α ≃ α) (θ : α → ℂ)
    (hθ : ∀ a, star (θ a) * θ a = 1) : mono e θ ∈ Matrix.unitaryGroup α ℂ := by
  rw [Matrix.mem_unitaryGroup_iff']
  change (mono e θ)ᴴ * mono e θ = 1
  rw [conjTranspose_mono_equiv, mono_mul_mono]
  have h1 : (⇑e.symm ∘ ⇑e) = id := by funext a; simp
  rw [h1]
  simp only [Equiv.symm_apply_apply]
  simp_rw [hθ]
  exact mono_id_one

end Mono

/-! ### Agreement off the range of a wire map -/

section Agree

variable {ι κ : Type*}

/-- `z` and `z'` agree on every wire outside the range of `f`. -/
def AgreeOff (f : ι → κ) (z z' : Bits κ) : Prop :=
  ∀ k, (¬∃ a, f a = k) → z k = z' k

instance [Fintype ι] [Fintype κ] [DecidableEq κ] (f : ι → κ) (z z' : Bits κ) :
    Decidable (AgreeOff f z z') := by
  unfold AgreeOff; infer_instance

lemma AgreeOff.refl (f : ι → κ) (z : Bits κ) : AgreeOff f z z := fun _ _ => rfl

lemma AgreeOff.symm {f : ι → κ} {z z' : Bits κ} (h : AgreeOff f z z') : AgreeOff f z' z :=
  fun k hk => (h k hk).symm

lemma AgreeOff.trans {f : ι → κ} {z z' z'' : Bits κ} (h : AgreeOff f z z')
    (h' : AgreeOff f z' z'') : AgreeOff f z z'' := fun k hk => (h k hk).trans (h' k hk)

variable {f : ι → κ}

lemma extend_extend_eq (u v : Bits ι) (z : Bits κ) :
    Function.extend f u (Function.extend f v z) = Function.extend f u z := by
  funext k
  by_cases hk : ∃ a, f a = k
  · classical
    simp only [Function.extend_def, dif_pos hk]
  · rw [Function.extend_apply' _ _ _ hk, Function.extend_apply' _ _ _ hk,
      Function.extend_apply' _ _ _ hk]

lemma extend_comp_self (hf : Function.Injective f) (z : Bits κ) :
    Function.extend f (z ∘ f) z = z := by
  funext k
  by_cases hk : ∃ a, f a = k
  · obtain ⟨a, rfl⟩ := hk
    rw [hf.extend_apply]
    rfl
  · rw [Function.extend_apply' _ _ _ hk]

lemma agreeOff_iff_eq_extend (hf : Function.Injective f) (z z' : Bits κ) :
    AgreeOff f z z' ↔ z = Function.extend f (z ∘ f) z' := by
  constructor
  · intro h
    funext k
    by_cases hk : ∃ a, f a = k
    · obtain ⟨a, rfl⟩ := hk
      rw [hf.extend_apply]
      rfl
    · rw [Function.extend_apply' _ _ _ hk]
      exact h k hk
  · intro h k hk
    rw [h, Function.extend_apply' _ _ _ hk]

lemma agreeOff_extend (u : Bits ι) (z : Bits κ) : AgreeOff f (Function.extend f u z) z := by
  intro k hk
  rw [Function.extend_apply' _ _ _ hk]

lemma eq_extend_iff (hf : Function.Injective f) (u : Bits ι) (z z' : Bits κ) :
    z = Function.extend f u z' ↔ u = z ∘ f ∧ AgreeOff f z z' := by
  constructor
  · rintro rfl
    exact ⟨(Function.extend_comp hf u z').symm, agreeOff_extend u z'⟩
  · rintro ⟨rfl, h⟩
    exact (agreeOff_iff_eq_extend hf z z').1 h

lemma agreeOff_comp_iff {μ : Type*} {g : μ → ι} (hf : Function.Injective f)
    (z z' : Bits κ) :
    AgreeOff (f ∘ g) z z' ↔ AgreeOff f z z' ∧ AgreeOff g (z ∘ f) (z' ∘ f) := by
  constructor
  · intro h
    refine ⟨fun k hk => h k ?_, fun a ha => h (f a) ?_⟩
    · rintro ⟨m, rfl⟩; exact hk ⟨g m, rfl⟩
    · rintro ⟨m, hm⟩; exact ha ⟨m, hf hm⟩
  · rintro ⟨h₁, h₂⟩ k hk
    by_cases hk' : ∃ a, f a = k
    · obtain ⟨a, rfl⟩ := hk'
      refine h₂ a ?_
      rintro ⟨m, rfl⟩; exact hk ⟨m, rfl⟩
    · exact h₁ k hk'

/-- The zero-extension: put `x` on the wires in the range of `f` and `false` elsewhere. -/
noncomputable def zeroExt (f : ι → κ) (x : Bits ι) : Bits κ :=
  Function.extend f x fun _ => false

lemma zeroExt_injective (hf : Function.Injective f) : Function.Injective (zeroExt f) :=
  Function.extend_injective hf _

@[simp] lemma zeroExt_comp (hf : Function.Injective f) (x : Bits ι) : zeroExt f x ∘ f = x :=
  Function.extend_comp hf x _

@[simp] lemma zeroExt_apply_image (hf : Function.Injective f) (x : Bits ι) (a : ι) :
    zeroExt f x (f a) = x a :=
  hf.extend_apply x _ a

lemma zeroExt_apply_of_not_mem (x : Bits ι) (k : κ) (hk : ¬∃ a, f a = k) :
    zeroExt f x k = false :=
  Function.extend_apply' _ _ _ hk

lemma agreeOff_zeroExt_iff (hf : Function.Injective f) (z : Bits κ) (x : Bits ι) :
    AgreeOff f z (zeroExt f x) ↔ z = zeroExt f (z ∘ f) := by
  constructor
  · intro h
    funext k
    by_cases hk : ∃ a, f a = k
    · obtain ⟨a, rfl⟩ := hk
      rw [zeroExt_apply_image hf]
      rfl
    · rw [h k hk, zeroExt_apply_of_not_mem _ _ hk, zeroExt_apply_of_not_mem _ _ hk]
  · intro h k hk
    rw [h, zeroExt_apply_of_not_mem _ _ hk, zeroExt_apply_of_not_mem _ _ hk]

lemma eq_zeroExt_iff (hf : Function.Injective f) (z : Bits κ) (x : Bits ι) :
    z = zeroExt f x ↔ x = z ∘ f ∧ z = zeroExt f (z ∘ f) := by
  constructor
  · rintro rfl
    exact ⟨(zeroExt_comp hf x).symm, by rw [zeroExt_comp hf]⟩
  · rintro ⟨rfl, h⟩
    exact h

end Agree

/-! ### Lifting along injective wire maps -/

section Lift

variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

/-- Lift an operator on the wires `ι` to the wires `κ` along `f`. For injective `f` this is the
operator acting as `M` on the image wires and as the identity on all other wires: the column of
`z'` is `∑ u, M u (z' ∘ f) • e (z' with its `f`-wires replaced by `u`)`. -/
noncomputable def liftOp (f : ι → κ) (M : Op ι) : Op κ :=
  Matrix.of fun z z' => ∑ u : Bits ι, if z = Function.extend f u z' then M u (z' ∘ f) else 0

variable {f : ι → κ}

lemma liftOp_apply_sum (M : Op ι) (z z' : Bits κ) :
    liftOp f M z z' =
      ∑ u : Bits ι, if z = Function.extend f u z' then M u (z' ∘ f) else 0 := rfl

lemma liftOp_apply (hf : Function.Injective f) (M : Op ι) (z z' : Bits κ) :
    liftOp f M z z' = if AgreeOff f z z' then M (z ∘ f) (z' ∘ f) else 0 := by
  rw [liftOp_apply_sum, Finset.sum_eq_single (z ∘ f)]
  · by_cases h : AgreeOff f z z'
    · rw [if_pos ((agreeOff_iff_eq_extend hf z z').1 h), if_pos h]
    · rw [if_neg (fun h' => h ((agreeOff_iff_eq_extend hf z z').2 h')), if_neg h]
  · intro u _ hu
    rw [if_neg]
    intro h
    exact hu ((eq_extend_iff hf u z z').1 h).1
  · simp

lemma liftOp_apply_extend (hf : Function.Injective f) (M : Op ι) (u : Bits ι)
    (z' : Bits κ) : liftOp f M (Function.extend f u z') z' = M u (z' ∘ f) := by
  rw [liftOp_apply hf, if_pos (agreeOff_extend u z'), Function.extend_comp hf]

lemma liftOp_mul (hf : Function.Injective f) (A B : Op ι) :
    liftOp f (A * B) = liftOp f A * liftOp f B := by
  ext z z'
  rw [Matrix.mul_apply]
  simp_rw [liftOp_apply_sum (f := f) B, Finset.mul_sum, mul_ite, mul_zero]
  rw [Finset.sum_comm]
  simp only [Finset.sum_ite_eq', Finset.mem_univ, if_true]
  have key : ∀ v : Bits ι, AgreeOff f z (Function.extend f v z') ↔ AgreeOff f z z' := fun v =>
    ⟨fun h => h.trans (agreeOff_extend v z'), fun h => h.trans (agreeOff_extend v z').symm⟩
  simp only [liftOp_apply hf, Function.extend_comp hf, key]
  split_ifs with h
  · rw [Matrix.mul_apply]
  · simp

lemma liftOp_one (hf : Function.Injective f) : liftOp f (1 : Op ι) = 1 := by
  ext z z'
  rw [liftOp_apply hf, Matrix.one_apply, Matrix.one_apply]
  by_cases h : z = z'
  · subst h; simp [AgreeOff.refl]
  · rw [if_neg h]
    by_cases h1 : AgreeOff f z z'
    · rw [if_pos h1, if_neg]
      intro h2; apply h
      rw [(agreeOff_iff_eq_extend hf z z').1 h1, h2, extend_comp_self hf]
    · rw [if_neg h1]

lemma liftOp_add (hf : Function.Injective f) (A B : Op ι) :
    liftOp f (A + B) = liftOp f A + liftOp f B := by
  ext z z'
  simp only [liftOp_apply hf, Matrix.add_apply]
  split_ifs <;> simp

lemma liftOp_smul (hf : Function.Injective f) (c : ℂ) (A : Op ι) :
    liftOp f (c • A) = c • liftOp f A := by
  ext z z'
  simp only [liftOp_apply hf, Matrix.smul_apply]
  split_ifs <;> simp

lemma liftOp_neg (hf : Function.Injective f) (A : Op ι) :
    liftOp f (-A) = -liftOp f A := by
  ext z z'
  simp only [liftOp_apply hf, Matrix.neg_apply]
  split_ifs <;> simp

lemma liftOp_conjTranspose (hf : Function.Injective f) (A : Op ι) :
    liftOp f Aᴴ = (liftOp f A)ᴴ := by
  ext z z'
  simp only [liftOp_apply hf, conjTranspose_apply]
  by_cases h : AgreeOff f z z'
  · rw [if_pos h, if_pos h.symm]
  · rw [if_neg h, if_neg (fun h' => h h'.symm), star_zero]

lemma liftOp_mono (hf : Function.Injective f) (φ : Bits ι → Bits ι) (θ : Bits ι → ℂ) :
    liftOp f (mono φ θ) =
      mono (fun z' => Function.extend f (φ (z' ∘ f)) z') (fun z' => θ (z' ∘ f)) := by
  ext z z'
  rw [liftOp_apply_sum, Finset.sum_eq_single (φ (z' ∘ f))]
  · simp
  · intro u _ hu
    simp [hu]
  · simp

lemma liftOp_mem_unitaryGroup (hf : Function.Injective f) {M : Op ι}
    (hM : M ∈ Matrix.unitaryGroup (Bits ι) ℂ) :
    liftOp f M ∈ Matrix.unitaryGroup (Bits κ) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff'] at hM ⊢
  change (liftOp f M)ᴴ * liftOp f M = 1
  change Mᴴ * M = 1 at hM
  rw [← liftOp_conjTranspose hf, ← liftOp_mul hf, hM, liftOp_one hf]

lemma liftOp_comp {μ : Type*} [Fintype μ] [DecidableEq μ] {g : μ → ι}
    (hf : Function.Injective f) (hg : Function.Injective g) (M : Op μ) :
    liftOp (f ∘ g) M = liftOp f (liftOp g M) := by
  ext z z'
  rw [liftOp_apply (hf.comp hg), liftOp_apply hf, liftOp_apply hg]
  by_cases h1 : AgreeOff f z z'
  · by_cases h2 : AgreeOff g (z ∘ f) (z' ∘ f)
    · rw [if_pos ((agreeOff_comp_iff hf z z').2 ⟨h1, h2⟩), if_pos h1, if_pos h2]; rfl
    · rw [if_neg (fun h => h2 ((agreeOff_comp_iff hf z z').1 h).2), if_pos h1, if_neg h2]
  · rw [if_neg (fun h => h1 ((agreeOff_comp_iff hf z z').1 h).1), if_neg h1]

lemma liftOp_id (M : Op ι) : liftOp (id : ι → ι) M = M := by
  ext x y
  rw [liftOp_apply Function.injective_id]
  have : AgreeOff (id : ι → ι) x y := fun k hk => absurd ⟨k, rfl⟩ hk
  rw [if_pos this]
  rfl

/-- A lifted operator commutes with the zero-extension embedding of its own wires. -/
lemma liftOp_mul_bemb_zeroExt (hf : Function.Injective f) (M : Op ι) :
    liftOp f M * bemb (zeroExt f) = bemb (zeroExt f) * M := by
  ext z x
  rw [mul_bemb_apply, liftOp_apply hf, zeroExt_comp hf, bemb_mul_apply]
  by_cases h : z = zeroExt f (z ∘ f)
  · rw [if_pos ((agreeOff_zeroExt_iff hf z x).2 h)]
    rw [Finset.sum_eq_single (z ∘ f)]
    · rw [if_pos h]
    · intro y _ hy
      rw [if_neg]
      intro h'; apply hy; rw [h']; exact (zeroExt_comp hf y).symm
    · simp
  · rw [if_neg (fun h' => h ((agreeOff_zeroExt_iff hf z x).1 h'))]
    symm
    apply Finset.sum_eq_zero
    intro y _
    rw [if_neg]
    intro h'; apply h; rw [h', zeroExt_comp hf]

end Lift

/-! ### Single-qubit operators -/

section OneQ

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The single-qubit matrix `g` (indexed by `Bool`, with `false = |0⟩`) acting on wire `i`. -/
def oneQ (i : ι) (g : Matrix Bool Bool ℂ) : Op ι :=
  Matrix.of fun z z' => ∑ b : Bool, if z = Function.update z' i b then g b (z' i) else 0

lemma oneQ_apply_sum (i : ι) (g : Matrix Bool Bool ℂ) (z z' : Bits ι) :
    oneQ i g z z' = ∑ b : Bool, if z = Function.update z' i b then g b (z' i) else 0 := rfl

lemma oneQ_apply (i : ι) (g : Matrix Bool Bool ℂ) (z z' : Bits ι) :
    oneQ i g z z' = if z = Function.update z' i (z i) then g (z i) (z' i) else 0 := by
  rw [oneQ_apply_sum, Finset.sum_eq_single (z i)]
  · intro b _ hb
    rw [if_neg]
    intro h
    apply hb
    rw [h, Function.update_self]
  · simp

lemma update_eq_symm {i : ι} {z z' : Bits ι} :
    z = Function.update z' i (z i) ↔ z' = Function.update z i (z' i) := by
  constructor
  · intro h
    funext k
    by_cases hk : k = i
    · subst hk; simp
    · rw [Function.update_of_ne hk, h, Function.update_of_ne hk]
  · intro h
    funext k
    by_cases hk : k = i
    · subst hk; simp
    · rw [Function.update_of_ne hk, h, Function.update_of_ne hk]

lemma oneQ_mul (i : ι) (g g' : Matrix Bool Bool ℂ) :
    oneQ i g * oneQ i g' = oneQ i (g * g') := by
  ext z z'
  rw [Matrix.mul_apply]
  simp_rw [oneQ_apply_sum i g', Finset.mul_sum, mul_ite, mul_zero]
  rw [Finset.sum_comm]
  simp only [Finset.sum_ite_eq', Finset.mem_univ, if_true]
  simp only [oneQ_apply_sum i g, Function.update_idem, Function.update_self, Finset.sum_mul,
    ite_mul, zero_mul]
  rw [oneQ_apply_sum, Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro b _
  split_ifs with h
  · rw [Matrix.mul_apply]
  · simp

lemma oneQ_one (i : ι) : oneQ i (1 : Matrix Bool Bool ℂ) = 1 := by
  ext z z'
  rw [oneQ_apply, Matrix.one_apply, Matrix.one_apply]
  by_cases h : z = z'
  · subst h; simp
  · rw [if_neg h]
    split_ifs with h1 h2
    · exfalso; apply h; rw [h1, h2]; simp
    · rfl
    · rfl

lemma oneQ_conjTranspose (i : ι) (g : Matrix Bool Bool ℂ) :
    (oneQ i g)ᴴ = oneQ i gᴴ := by
  ext z z'
  rw [conjTranspose_apply, oneQ_apply, oneQ_apply, conjTranspose_apply]
  by_cases h : z = Function.update z' i (z i)
  · rw [if_pos (update_eq_symm.1 h), if_pos h]
  · rw [if_neg (fun h' => h (update_eq_symm.2 h')), if_neg h, star_zero]

lemma oneQ_mem_unitaryGroup (i : ι) {g : Matrix Bool Bool ℂ}
    (hg : g ∈ Matrix.unitaryGroup Bool ℂ) : oneQ i g ∈ Matrix.unitaryGroup (Bits ι) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff'] at hg ⊢
  change (oneQ i g)ᴴ * oneQ i g = 1
  change gᴴ * g = 1 at hg
  rw [oneQ_conjTranspose, oneQ_mul, hg, oneQ_one]

variable {κ : Type*} [Fintype κ] [DecidableEq κ]

lemma extend_update {f : ι → κ} (hf : Function.Injective f) (z' : Bits κ) (i : ι) (b : Bool) :
    Function.extend f (Function.update (z' ∘ f) i b) z' = Function.update z' (f i) b := by
  funext k
  by_cases hk : ∃ a, f a = k
  · obtain ⟨a, rfl⟩ := hk
    rw [hf.extend_apply]
    by_cases ha : a = i
    · subst ha; simp
    · rw [Function.update_of_ne ha, Function.update_of_ne (fun h => ha (hf h))]
      rfl
  · rw [Function.extend_apply' _ _ _ hk, Function.update_of_ne]
    rintro rfl; exact hk ⟨i, rfl⟩

lemma liftOp_oneQ {f : ι → κ} (hf : Function.Injective f) (i : ι) (g : Matrix Bool Bool ℂ) :
    liftOp f (oneQ i g) = oneQ (f i) g := by
  ext z z'
  rw [liftOp_apply hf, oneQ_apply, oneQ_apply]
  have key : z = Function.update z' (f i) (z (f i)) ↔
      AgreeOff f z z' ∧ z ∘ f = Function.update (z' ∘ f) i ((z ∘ f) i) := by
    rw [← extend_update hf z' i (z (f i)), eq_extend_iff hf]
    constructor
    · rintro ⟨h1, h2⟩; exact ⟨h2, h1.symm⟩
    · rintro ⟨h1, h2⟩; exact ⟨h2.symm, h1⟩
  by_cases h : AgreeOff f z z' ∧ z ∘ f = Function.update (z' ∘ f) i ((z ∘ f) i)
  · rw [if_pos h.1, if_pos h.2, if_pos (key.2 h)]
    rfl
  · rw [if_neg (fun h' => h (key.1 h'))]
    by_cases h1 : AgreeOff f z z'
    · rw [if_pos h1, if_neg (fun h2 => h ⟨h1, h2⟩)]
    · rw [if_neg h1]

end OneQ

end Graded
