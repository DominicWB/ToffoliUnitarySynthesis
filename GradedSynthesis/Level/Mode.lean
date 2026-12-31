import GradedSynthesis.Level.Word

/-!
# Mode wires and the enable of an invocation

A call reads its mode on the two mode wires `μ` of `modeOp` (Eq. (41)): `(1, 0)` forward,
`(0, 1)` adjoint, the other two values disabled. An invocation runs in the direction `μ 1` with
the enable `μ 0 ⊕ μ 1` (`modeOp_eq_execOp`), computed into a clean wire by two CNOTs and erased
afterwards.

* `mono_blk_mono`: conjugating a block operator by an involutive basis map that does not touch
  the block's wires composes the block's family with the map.
* `records_modeC`: **from the direction and the enable to the mode.** If a body takes a pending
  input to the block of `execOp (A z) (z (md 1)) (z en)` on every input whose rows carry the
  enable `μ 0 ⊕ μ 1` on the wire `en`, then the two CNOTs, the body and the two CNOTs again take
  it to the block of `modeOp (A z) μ` on every input whose rows have a clean wire `en`.
-/

open Matrix

set_option linter.unusedSectionVars false

namespace Graded

namespace Level

open Colour

variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-- **A mode as a direction and an enable.** -/
lemma modeOp_eq_execOp {R : Type*} [Fintype R] [DecidableEq R] (W : Op R) (μ : Bits (Fin 2)) :
    modeOp W μ = execOp W (μ 1) (xor (μ 0) (μ 1)) := by
  unfold modeOp execOp
  cases h0 : μ 0 <;> cases h1 : μ 1 <;> simp

/-! ### Conjugating a block by an involutive basis map -/

section Conj

variable {Q : Type*} [Fintype Q] [DecidableEq Q] {q : Q → ι}

/-- **Conjugating a block by an involutive basis map** that commutes with every change of the
block's wires composes the block's family with the map. -/
lemma mono_blk_mono (hq : Function.Injective q) {f : Bits ι → Bits ι} (hf : ∀ z, f (f z) = z)
    (hfe : ∀ z u, f (Function.extend q u z) = Function.extend q u (f z)) (B : Bits ι → Op Q) :
    mono f (fun _ => (1 : ℂ)) * blk q B * mono f (fun _ => (1 : ℂ)) = blk q (B ∘ f) := by
  have hfq : ∀ z, f z ∘ q = z ∘ q := by
    intro z
    have e : Function.extend q (z ∘ q) z = z := by
      funext v
      by_cases hv : ∃ x, q x = v
      · obtain ⟨x, rfl⟩ := hv
        exact hq.extend_apply _ _ x
      · exact Function.extend_apply' _ _ _ hv
    have h1 := hfe z (z ∘ q)
    rw [e] at h1
    funext x
    rw [Function.comp_apply, h1, hq.extend_apply]
  have hag : ∀ a b, AgreeOff q a b → AgreeOff q (f a) (f b) := by
    intro a b hab
    have ha : a = Function.extend q (a ∘ q) b := (eq_extend_iff hq _ _ _).2 ⟨rfl, hab⟩
    have h1 : f a = Function.extend q (f a ∘ q) (f b) := by
      rw [hfq a]
      conv_lhs => rw [ha]
      exact hfe b (a ∘ q)
    exact ((eq_extend_iff hq _ _ _).1 h1).2
  have hag' : ∀ a b, AgreeOff q (f a) (f b) → AgreeOff q a b := by
    intro a b hab
    have h := hag _ _ hab
    rwa [hf, hf] at h
  ext a b
  rw [mul_mono_apply, mono_mul_apply]
  have hs : ∀ c, (if a = f c then (1 : ℂ) * blk q B c (f b) else 0) =
      if c = f a then blk q B c (f b) else 0 := by
    intro c
    by_cases hc : c = f a
    · subst hc; simp [hf]
    · have : a ≠ f c := fun h => hc (by rw [h, hf])
      simp [this, hc]
  rw [Finset.sum_congr rfl (fun c _ => hs c), Finset.sum_ite_eq']
  simp only [Finset.mem_univ, if_true, mul_one, blk_apply, Function.comp_apply]
  by_cases hab : AgreeOff q a b
  · rw [if_pos (hag a b hab), if_pos hab, hfq a, hfq b]
  · rw [if_neg (fun h => hab (hag' a b h)), if_neg hab]

end Conj

/-! ### The enable wire -/

section Enable

/-- The two CNOTs computing the enable `μ 0 ⊕ μ 1` into the wire `en`. -/
def enG (md : Fin 2 → ι) (en : ι) : List (Gate ι) := [Gate.cnot (md 0) en, Gate.cnot (md 1) en]

/-- The basis map of the enable computation. -/
def enF (md : Fin 2 → ι) (en : ι) (z : Bits ι) : Bits ι :=
  Function.update z en (xor (z en) (xor (z (md 0)) (z (md 1))))

variable {md : Fin 2 → ι} {en : ι}

lemma classical_enG : ∀ g ∈ enG md en, Circ.Classical g := by
  intro g hg
  simp only [enG, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl <;> trivial

lemma listFn_enG (h0 : md 0 ≠ en) (h1 : md 1 ≠ en) : Circ.listFn (enG md en) = enF md en := by
  funext z
  simp only [enG, Circ.listFn_cons, Circ.listFn_nil, Function.comp_apply, id, Gate.fn, cnotFun,
    if_neg h0, if_neg h1, enF]
  rw [Function.update_of_ne h1, Function.update_idem, Function.update_self]
  congr 1
  cases z en <;> cases z (md 0) <;> cases z (md 1) <;> rfl

lemma enF_enF (h0 : md 0 ≠ en) (h1 : md 1 ≠ en) (z : Bits ι) : enF md en (enF md en z) = z := by
  unfold enF
  rw [Function.update_of_ne h0, Function.update_of_ne h1, Function.update_idem,
    Function.update_self]
  funext v
  by_cases hv : v = en
  · subst hv
    rw [Function.update_self]
    cases z v <;> cases z (md 0) <;> cases z (md 1) <;> rfl
  · rw [Function.update_of_ne hv]

lemma listOp_enG (h0 : md 0 ≠ en) (h1 : md 1 ≠ en) :
    Circ.listOp (enG md en) = mono (enF md en) (fun _ => 1) := by
  rw [Circ.listOp_classical _ classical_enG, listFn_enG h0 h1]

lemma enF_apply_ne {z : Bits ι} {v : ι} (hv : v ≠ en) : enF md en z v = z v := by
  unfold enF; rw [Function.update_of_ne hv]

lemma enF_apply_en (z : Bits ι) : enF md en z en = xor (z en) (xor (z (md 0)) (z (md 1))) := by
  unfold enF; rw [Function.update_self]

/-- The enable computation commutes with every change of wires other than the mode wires and
`en`. -/
lemma enF_extend {Q : Type*} {q : Q → ι} (hq : Function.Injective q) (h0 : ∀ x, q x ≠ md 0)
    (h1 : ∀ x, q x ≠ md 1) (he : ∀ x, q x ≠ en) (z : Bits ι) (u : Bits Q) :
    enF md en (Function.extend q u z) = Function.extend q u (enF md en z) := by
  have hoff : ∀ v, (∀ x, q x ≠ v) → Function.extend q u z v = z v := fun v hv =>
    Function.extend_apply' _ _ _ fun ⟨x, hx⟩ => hv x hx
  funext v
  unfold enF
  by_cases hv : v = en
  · subst hv
    rw [Function.update_self, hoff _ he, hoff _ h0, hoff _ h1, Function.extend_apply' _ _ _
      (fun ⟨x, hx⟩ => he x hx), Function.update_self]
  · rw [Function.update_of_ne hv]
    by_cases hqv : ∃ x, q x = v
    · obtain ⟨x, rfl⟩ := hqv
      rw [hq.extend_apply, hq.extend_apply]
    · rw [Function.extend_apply' _ _ _ hqv, Function.extend_apply' _ _ _ hqv,
        Function.update_of_ne hv]

lemma mono_invol_mul_apply {f : Bits ι → Bits ι} (hf : ∀ z, f (f z) = z) {Kc : Type*}
    (E : Matrix (Bits ι) Kc ℂ) (z : Bits ι) (k : Kc) :
    (mono f (fun _ => (1 : ℂ)) * E) z k = E (f z) k := by
  rw [mono_mul_apply]
  have hs : ∀ b, (if z = f b then (1 : ℂ) * E b k else 0) = if b = f z then E b k else 0 := by
    intro b
    by_cases hb : b = f z
    · subst hb; simp [hf]
    · have : z ≠ f b := fun h => hb (by rw [h, hf])
      simp [this, hb]
  rw [Finset.sum_congr rfl (fun b _ => hs b), Finset.sum_ite_eq']
  simp

/-- **The invocation with its enable**: the two CNOTs, the body and the two CNOTs again. -/
def modeC (md : Fin 2 → ι) (en : ι) (body : Circ ι) : Circ ι :=
  (Circ.ofList (enG md en)).seq (body.seq (Circ.ofList (enG md en)))

/-- **From the direction and the enable to the mode.** Let a body take the pending input `Pin`
to the block of `execOp (A z) (z (md 1)) (z en)` on every input whose rows satisfy `Cond` and
carry the enable `μ 0 ⊕ μ 1` on the wire `en`. If `Pin` commutes with the enable computation,
`Cond` is kept by it and `A` does not read `en`, then the two CNOTs, the body and the two CNOTs
again take `Pin` to the block of `modeOp (A z) μ` on every input whose rows satisfy `Cond` and
have a clean wire `en`, with the same records. -/
theorem records_modeC {Q : Type*} [Fintype Q] [DecidableEq Q] {q : Q → ι}
    (hq : Function.Injective q) (h0 : md 0 ≠ en) (h1 : md 1 ≠ en) (hq0 : ∀ x, q x ≠ md 0)
    (hq1 : ∀ x, q x ≠ md 1) (hqe : ∀ x, q x ≠ en) (A : Bits ι → Op Q)
    (hA : ∀ z, A (enF md en z) = A z) {Kc : Type*} [Fintype Kc] [DecidableEq Kc]
    (body : Circ ι) (Pin : Op ι)
    (hPin : Pin * mono (enF md en) (fun _ => 1) = mono (enF md en) (fun _ => 1) * Pin)
    (Cond : Bits ι → Prop) (hCond : ∀ z, Cond z → Cond (enF md en z)) (γ : List ℝ)
    (hbody : ∀ E' : Matrix (Bits ι) Kc ℂ,
      (∀ z k, E' z k ≠ 0 → Cond z ∧ z en = xor (z (md 0)) (z (md 1))) →
        RecordsAre body (Pin * E') (blk q (fun z => execOp (A z) (z (md 1)) (z en)) * E') 1 γ)
    (E : Matrix (Bits ι) Kc ℂ) (hE : ∀ z k, E z k ≠ 0 → Cond z ∧ z en = false) :
    RecordsAre (modeC md en body) (Pin * E) (blk q (fun z => modeOp (A z) (z ∘ md)) * E) 1 γ := by
  have hinv := enF_enF h0 h1
  have hL := listOp_enG h0 h1
  unfold modeC
  apply RecordsAre.ofList_seq
  rw [hL, ← Matrix.mul_assoc, ← hPin, Matrix.mul_assoc]
  have hE1 : ∀ z k, (mono (enF md en) (fun _ => (1 : ℂ)) * E) z k ≠ 0 →
      Cond z ∧ z en = xor (z (md 0)) (z (md 1)) := by
    intro z k hz
    rw [mono_invol_mul_apply hinv] at hz
    obtain ⟨hc, hen⟩ := hE _ k hz
    refine ⟨by simpa [hinv] using hCond _ hc, ?_⟩
    rw [enF_apply_en] at hen
    revert hen
    cases z en <;> cases z (md 0) <;> cases z (md 1) <;> simp
  have hb := Parity.RecordsAre.seq_ofList (gs := enG md en) (hbody _ hE1)
  have e : mono (enF md en) (fun _ => (1 : ℂ)) *
      (blk q (fun z => execOp (A z) (z (md 1)) (z en)) * (mono (enF md en) (fun _ => (1 : ℂ)) * E)) =
      blk q ((fun z => execOp (A z) (z (md 1)) (z en)) ∘ enF md en) * E := by
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc,
      mono_blk_mono hq hinv (fun z u => enF_extend hq hq0 hq1 hqe z u)]
  have e2 : blk q (fun z => modeOp (A z) (z ∘ md)) * E =
      blk q ((fun z => execOp (A z) (z (md 1)) (z en)) ∘ enF md en) * E := by
    refine blk_mul_congr_rows (q := q) fun z k hz => ?_
    obtain ⟨-, hen⟩ := hE z k hz
    simp only [Function.comp_apply, hA]
    rw [modeOp_eq_execOp, enF_apply_en, enF_apply_ne h1, hen]
    simp
  rw [hL, e] at hb
  rw [e2]
  exact hb

end Enable

end Level

end Graded

namespace Graded

namespace Level

open Colour

/-- **A mode commutes with a placement.** -/
lemma modeOp_liftOp {R S : Type*} [Fintype R] [DecidableEq R] [Fintype S] [DecidableEq S]
    {f : R → S} (hf : Function.Injective f) (W : Op R) (μ : Bits (Fin 2)) :
    modeOp (liftOp f W) μ = liftOp f (modeOp W μ) := by
  unfold modeOp
  split_ifs
  · rfl
  · exact (liftOp_conjTranspose hf W).symm
  · exact (liftOp_one hf).symm

end Level

end Graded
