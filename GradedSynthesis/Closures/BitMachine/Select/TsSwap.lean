import GradedSynthesis.GNode.Step
import GradedSynthesis.GNode.FourScale
import GradedSynthesis.Semantics.Elementary
import GradedSynthesis.Parity.Frame
import GradedSynthesis.Colour.Blk
import GradedSynthesis.Bank.HTranspose

/-!
# Linear-cost CNOT-fanout timestamp transposition and time-slot wrapper

* `legalClass`: local legalization of a classical gate list with no length blowup (`≤ gs.length`),
  preserving `listFn`, `listOp`, `Frame`, `NotTarget`, and bounding `tof`.
* `fanout t ts`: self-inverse CNOT fanout from `ts 0` into `ts i.succ` where `t i = true`,
  mapping `0 ↦ (false, 0)` and `kap t ↦ (true, 0)`, and every other timestamp to a nonzero tail.
* `tsSwapElem`: linear-cost `O(h + |W|)` elementary timestamp transposition using `fanout`
  conjugation and two `Node.zt` zero tests (signal `sig` and `h`-bit tail `ts ∘ Fin.succ`).
* `timeSlotG`: wraps any elementary circuit `cMid` with pre-(`en ∧ adj`) and post-(`en ∧ ¬adj`)
  timestamp transpositions, keeping `adj` and `en` strictly read-only, preserving record weights
  `γ` unchanged, and entering `cMid.tofCount` / `cMid.opCount` with coefficient `1`.
-/

open Matrix

set_option linter.unusedSectionVars false
set_option synthInstance.maxSize 2048

namespace Graded

namespace Prop21

open Logical Prog Node

/-! ### Generic helpers: read-only targets, classical legalization, reverse, and `blk` -/

section Helpers

variable {ι κ : Type*}

/-- Wire `w` is never modified (not a target or single-qubit/CZ wire) by gate `g`.
It may only appear as a control wire of a CNOT or doubly controlled X gate (or not at all). -/
def Gate.NotTarget (w : ι) : Gate ι → Prop
  | .h i => i ≠ w
  | .x i => i ≠ w
  | .z i => i ≠ w
  | .s i => i ≠ w
  | .sdg i => i ≠ w
  | .cnot _ tg => tg ≠ w
  | .cz a b => a ≠ w ∧ b ≠ w
  | .t i => i ≠ w
  | .tdg i => i ≠ w
  | .toffoli _ _ tg => tg ≠ w

lemma notTarget_append {w : ι} {gs hs : List (Gate ι)}
    (h1 : ∀ g ∈ gs, Gate.NotTarget w g) (h2 : ∀ g ∈ hs, Gate.NotTarget w g) :
    ∀ g ∈ gs ++ hs, Gate.NotTarget w g := by
  intro g hg
  rcases List.mem_append.1 hg with hg | hg
  · exact h1 g hg
  · exact h2 g hg

lemma notTarget_reverse {w : ι} {gs : List (Gate ι)}
    (h : ∀ g ∈ gs, Gate.NotTarget w g) :
    ∀ g ∈ gs.reverse, Gate.NotTarget w g :=
  fun g hg => h g (List.mem_reverse.1 hg)

lemma notTarget_map {f : ι → κ} {w : κ} {g : Gate ι}
    (h : ∀ u, f u = w → Gate.NotTarget u g) : Gate.NotTarget w (g.map f) := by
  cases g with
  | cnot c tg => exact fun heq => h tg heq rfl
  | cz a b => exact ⟨fun heq => (h a heq).1 rfl, fun heq => (h b heq).2 rfl⟩
  | toffoli c₁ c₂ tg => exact fun heq => h tg heq rfl
  | h i | x i | z i | s i | sdg i | t i | tdg i => exact fun heq => h i heq rfl

lemma notTarget_of_not_mem_wires {w : ι} {g : Gate ι} (hw : w ∉ g.wires) :
    Gate.NotTarget w g := by
  cases g with
  | cnot c tg =>
    simp only [Gate.wires, List.mem_cons, List.not_mem_nil, or_false, not_or] at hw
    exact Ne.symm hw.2
  | cz a b =>
    simp only [Gate.wires, List.mem_cons, List.not_mem_nil, or_false, not_or] at hw
    exact ⟨Ne.symm hw.1, Ne.symm hw.2⟩
  | toffoli c₁ c₂ tg =>
    simp only [Gate.wires, List.mem_cons, List.not_mem_nil, or_false, not_or] at hw
    exact Ne.symm hw.2.2
  | h i | x i | z i | s i | sdg i | t i | tdg i =>
    simp only [Gate.wires, List.mem_singleton] at hw
    exact Ne.symm hw

lemma notTarget_of_frame {w : ι} {gs : List (Gate ι)} {U : ι → Prop}
    (hF : Circ.Frame gs U) (hw : ¬U w) : ∀ g ∈ gs, Gate.NotTarget w g :=
  fun g hg => notTarget_of_not_mem_wires (fun hmem => hw (hF g hg w hmem))

section DecHelpers

variable [DecidableEq ι]

lemma notTarget_fn {w : ι} {g : Gate ι} (hw : Gate.NotTarget w g) (z : Bits ι) :
    g.fn z w = z w := by
  cases g with
  | x i => exact Function.update_of_ne (Ne.symm hw) _ _
  | cnot c tg =>
    simp only [Gate.fn, cnotFun]
    split_ifs
    · rfl
    · exact Function.update_of_ne (Ne.symm hw) _ _
  | toffoli c₁ c₂ tg =>
    simp only [Gate.fn, tofFun]
    split_ifs
    · rfl
    · exact Function.update_of_ne (Ne.symm hw) _ _
  | _ => rfl

lemma listFn_of_notTarget [Fintype ι] {w : ι} {gs : List (Gate ι)}
    (hw : ∀ g ∈ gs, Gate.NotTarget w g) (z : Bits ι) :
    Circ.listFn gs z w = z w := by
  induction gs generalizing z with
  | nil => rfl
  | cons g gs ih =>
    simp only [Circ.listFn_cons, Function.comp_apply]
    rw [ih (fun g' hg' => hw g' (List.mem_cons_of_mem _ hg')),
      notTarget_fn (hw g List.mem_cons_self)]

lemma op_apply_of_notTarget [Fintype ι] {w : ι} {g : Gate ι} (hw : Gate.NotTarget w g)
    {z z' : Bits ι} (h : g.op z z' ≠ 0) : z w = z' w := by
  cases g with
  | h i =>
    rw [Gate.op_h, oneQ_apply] at h
    split_ifs at h with h1
    · rw [h1, Function.update_of_ne (Ne.symm hw)]
    · exact absurd rfl h
  | x i | z i | s i | sdg i | cnot _ _ | cz _ _ | t i | tdg i | toffoli _ _ _ =>
    rw [Gate.op_eq_mono _ rfl, mono_apply] at h
    split_ifs at h with h1
    · rw [h1, notTarget_fn hw]
    · exact absurd rfl h

lemma listOp_apply_of_notTarget [Fintype ι] {w : ι} {gs : List (Gate ι)}
    (hw : ∀ g ∈ gs, Gate.NotTarget w g) {z z' : Bits ι} (h : Circ.listOp gs z z' ≠ 0) :
    z w = z' w := by
  induction gs generalizing z z' with
  | nil =>
    simp only [Circ.listOp, Matrix.one_apply] at h
    split_ifs at h with h1
    · rw [h1]
    · exact absurd rfl h
  | cons g gs ih =>
    simp only [Circ.listOp, Matrix.mul_apply] at h
    obtain ⟨u, -, hu⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
    have h1 := ih (fun g' hg' => hw g' (List.mem_cons_of_mem _ hg')) (left_ne_zero_of_mul hu)
    have h2 := op_apply_of_notTarget (hw g List.mem_cons_self) (right_ne_zero_of_mul hu)
    exact h1.trans h2

/-- Local legalization of a gate list (for classical gate lists this preserves length `≤ gs.length`
and all classical/frame/target properties while guaranteeing `Gate.Elem`). -/
def legalClass (gs : List (Gate ι)) : List (Gate ι) := gs.flatMap Gate.legal

lemma legal_classical {g : Gate ι} (hg : Circ.Classical g) :
    ∀ g' ∈ g.legal, Circ.Classical g' := by
  cases g with
  | x i => intro g' h; simp [Gate.legal] at h; subst h; trivial
  | cnot c tg =>
    intro g' h; simp only [Gate.legal] at h
    split_ifs at h <;> simp at h
    subst h; trivial
  | toffoli c₁ c₂ tg =>
    intro g' h; simp only [Gate.legal] at h
    split_ifs at h <;> simp at h <;> subst h <;> trivial
  | _ => exact hg.elim

lemma length_legal_classical {g : Gate ι} (hg : Circ.Classical g) : g.legal.length ≤ 1 := by
  cases g with
  | x i => simp [Gate.legal]
  | cnot c tg => simp only [Gate.legal]; split_ifs <;> simp
  | toffoli c₁ c₂ tg => simp only [Gate.legal]; split_ifs <;> simp
  | _ => exact hg.elim

lemma wires_legal_subset {g : Gate ι} (hg : Circ.Classical g) {g' : Gate ι}
    (hg' : g' ∈ g.legal) : ∀ w ∈ g'.wires, w ∈ g.wires := by
  cases g with
  | x i =>
    simp only [Gate.legal, List.mem_singleton] at hg'; subst hg'; exact fun _ h => h
  | cnot c tg =>
    simp only [Gate.legal] at hg'; split_ifs at hg' <;> simp at hg'
    subst hg'; exact fun _ h => h
  | toffoli c₁ c₂ tg =>
    simp only [Gate.legal] at hg'
    split_ifs at hg' with h1 h2
    · simp at hg'
    · simp only [List.mem_singleton] at hg'; subst hg'
      intro w hw; simp only [Gate.wires, List.mem_cons, List.not_mem_nil, or_false] at hw ⊢
      rcases hw with rfl | rfl
      · exact Or.inl rfl
      · exact Or.inr (Or.inr rfl)
    · simp only [List.mem_singleton] at hg'; subst hg'; exact fun _ h => h
  | _ => exact hg.elim

lemma notTarget_legal {g : Gate ι} (hg : Circ.Classical g) {w : ι} (hw : Gate.NotTarget w g) :
    ∀ g' ∈ g.legal, Gate.NotTarget w g' := by
  cases g with
  | x i => intro g' h; simp [Gate.legal] at h; subst h; exact hw
  | cnot c tg =>
    intro g' h; simp only [Gate.legal] at h
    split_ifs at h <;> simp at h; subst h; exact hw
  | toffoli c₁ c₂ tg =>
    intro g' h; simp only [Gate.legal] at h
    split_ifs at h <;> simp at h <;> subst h <;> exact hw
  | _ => exact hg.elim

lemma listFn_legal [Fintype ι] {g : Gate ι} (hg : Circ.Classical g) :
    Circ.listFn g.legal = g.fn := by
  cases g with
  | x i => rfl
  | cnot c tg =>
    simp only [Gate.legal]
    split_ifs with h
    · subst h; funext z; simp [Circ.listFn, Gate.fn, cnotFun]
    · rfl
  | toffoli c₁ c₂ tg =>
    simp only [Gate.legal]
    split_ifs with h1 h2
    · funext z; simp [Circ.listFn, Gate.fn, tofFun, h1]
    · subst h2; funext z
      rw [not_or] at h1
      simp [Circ.listFn, Gate.fn, cnotFun, tofFun, h1.1]
    · rfl
  | _ => exact hg.elim

lemma legalClass_classical {gs : List (Gate ι)} (h : ∀ g ∈ gs, Circ.Classical g) :
    ∀ g ∈ legalClass gs, Circ.Classical g := by
  intro g hg
  obtain ⟨g₀, hg₀, hg'⟩ := List.mem_flatMap.1 hg
  exact legal_classical (h g₀ hg₀) g hg'

lemma legalClass_elem {gs : List (Gate ι)} (h : ∀ g ∈ gs, Circ.Classical g) :
    ∀ g ∈ legalClass gs, g.Elem := by
  intro g hg
  obtain ⟨g₀, hg₀, hg'⟩ := List.mem_flatMap.1 hg
  exact Gate.elem_of_mem_legal (h g₀ hg₀).noT hg'

lemma length_legalClass_le {gs : List (Gate ι)} (h : ∀ g ∈ gs, Circ.Classical g) :
    (legalClass gs).length ≤ gs.length := by
  unfold legalClass
  rw [List.length_flatMap]
  calc (gs.map fun g => g.legal.length).sum
      ≤ (gs.map fun _ => 1).sum :=
        List.sum_le_sum fun g hg => length_legal_classical (h g hg)
    _ = gs.length := by simp

lemma tof_legalClass_le (gs : List (Gate ι)) :
    ((legalClass gs).map Gate.tof).sum ≤ (gs.map Gate.tof).sum := by
  induction gs with
  | nil => simp [legalClass]
  | cons g gs ih =>
    simp only [legalClass, List.flatMap_cons, List.map_append, List.sum_append, List.map_cons,
      List.sum_cons] at ih ⊢
    exact Nat.add_le_add g.tof_legal_le ih

lemma listFn_legalClass [Fintype ι] {gs : List (Gate ι)} (h : ∀ g ∈ gs, Circ.Classical g) :
    Circ.listFn (legalClass gs) = Circ.listFn gs := by
  induction gs with
  | nil => rfl
  | cons g gs ih =>
    simp only [legalClass, List.flatMap_cons, Circ.listFn_append, Circ.listFn_cons] at ih ⊢
    rw [ih (fun g' hg' => h g' (List.mem_cons_of_mem _ hg')),
      listFn_legal (h g List.mem_cons_self)]

lemma listOp_legalClass [Fintype ι] (gs : List (Gate ι)) :
    Circ.listOp (legalClass gs) = Circ.listOp gs := by
  induction gs with
  | nil => rfl
  | cons g gs ih =>
    simp only [legalClass, List.flatMap_cons, Circ.listOp_append, Circ.listOp] at ih ⊢
    rw [ih, Gate.listOp_legal]

lemma frame_legalClass {gs : List (Gate ι)} (h : ∀ g ∈ gs, Circ.Classical g) {U : ι → Prop}
    (hF : Circ.Frame gs U) : Circ.Frame (legalClass gs) U := by
  intro g hg w hw
  obtain ⟨g₀, hg₀, hg'⟩ := List.mem_flatMap.1 hg
  exact hF g₀ hg₀ w (wires_legal_subset (h g₀ hg₀) hg' w hw)

lemma notTarget_legalClass {gs : List (Gate ι)} (h : ∀ g ∈ gs, Circ.Classical g) {w : ι}
    (hw : ∀ g ∈ gs, Gate.NotTarget w g) :
    ∀ g ∈ legalClass gs, Gate.NotTarget w g := by
  intro g hg
  obtain ⟨g₀, hg₀, hg'⟩ := List.mem_flatMap.1 hg
  exact notTarget_legal (h g₀ hg₀) (hw g₀ hg₀) g hg'

/-- A gate list of self-inverse gates, reversed, equals its adjoint. -/
lemma listOp_reverse_eq_conjTranspose [Fintype ι] {gs : List (Gate ι)}
    (h : ∀ g ∈ gs, g.isInvol = true) :
    Circ.listOp gs.reverse = (Circ.listOp gs)ᴴ := by
  induction gs with
  | nil => simp [Circ.listOp]
  | cons g gs ih =>
    have hg : g.opᴴ = g.op := by
      calc g.opᴴ = g.opᴴ * (g.op * g.op) := by
            rw [Gate.op_mul_self_of_isInvol g (h g List.mem_cons_self), Matrix.mul_one]
        _ = (g.opᴴ * g.op) * g.op := by rw [Matrix.mul_assoc]
        _ = g.op := by rw [g.op_conjTranspose_mul_self, Matrix.one_mul]
    rw [List.reverse_cons, Circ.listOp_append,
      ih (fun g' hg' => h g' (List.mem_cons_of_mem _ hg')),
      show Circ.listOp (g :: gs) = Circ.listOp gs * g.op from rfl, conjTranspose_mul, hg]
    simp [Circ.listOp]

/-- Product of two `blk` operators on the same register when the outer operator does not read it. -/
lemma blk_mul_blk [Fintype ι] {Q : Type*} [Fintype Q] [DecidableEq Q]
    {q : Q → ι} (hq : Function.Injective q) {A B : Bits ι → Op Q}
    (hA : Colour.ReadsOff q A) :
    Colour.blk q A * Colour.blk q B = Colour.blk q (fun z => A z * B z) := by
  ext z' z
  rw [Matrix.mul_apply, Colour.blk_apply]
  by_cases hzz : AgreeOff q z' z
  · rw [if_pos hzz, Matrix.mul_apply]
    have hsum : ∀ y : Bits ι, Colour.blk q A z' y * Colour.blk q B y z =
        if AgreeOff q y z then A z (z' ∘ q) (y ∘ q) * B z (y ∘ q) (z ∘ q) else 0 := by
      intro y
      rw [Colour.blk_apply, Colour.blk_apply]
      by_cases hyz : AgreeOff q y z
      · rw [if_pos hyz, if_pos hyz, if_pos (hzz.trans hyz.symm)]
        have hy : y = Function.extend q (y ∘ q) z := (agreeOff_iff_eq_extend hq y z).1 hyz
        have hAy : A y = A z := by rw [hy, hA z (y ∘ q)]
        rw [hAy]
      · rw [if_neg hyz, if_neg hyz, mul_zero]
    simp_rw [hsum]
    rw [← Finset.sum_filter]
    refine Finset.sum_nbij' (fun y => y ∘ q) (fun u => Function.extend q u z)
      (fun _ _ => Finset.mem_coe.2 (Finset.mem_univ _))
      (fun u _ => by
        simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and]
        exact agreeOff_extend u z)
      (fun y hy => by
        simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hy
        exact ((agreeOff_iff_eq_extend hq y z).1 hy).symm)
      (fun u _ => Function.extend_comp hq u z)
      (fun _ _ => rfl)
  · rw [if_neg hzz]
    apply Finset.sum_eq_zero
    intro y _
    rw [Colour.blk_apply, Colour.blk_apply]
    by_cases h1 : AgreeOff q z' y
    · by_cases h2 : AgreeOff q y z
      · exact absurd (h1.trans h2) hzz
      · rw [if_neg h2, mul_zero]
    · rw [if_neg h1, zero_mul]

/-- A `blk` operator on a sub-register `q ∘ f` equals a `blk` of `liftOp f` on `q`. -/
lemma blk_comp_eq_liftOp [Fintype ι] {Q R : Type*} [Fintype Q] [DecidableEq Q]
    [Fintype R] [DecidableEq R] {q : Q → ι} (hq : Function.Injective q)
    {f : R → Q} (hf : Function.Injective f) (M : Bits ι → Op R) :
    Colour.blk (q ∘ f) M = Colour.blk q (fun z => liftOp f (M z)) := by
  ext z' z
  rw [Colour.blk_apply, Colour.blk_apply, liftOp_apply hf]
  have e := agreeOff_comp_iff (g := f) hq z' z
  by_cases h1 : AgreeOff q z' z
  · by_cases h2 : AgreeOff f (z' ∘ q) (z ∘ q)
    · rw [if_pos (e.2 ⟨h1, h2⟩), if_pos h1, if_pos h2]; rfl
    · rw [if_neg (fun h => h2 (e.1 h).2), if_pos h1, if_neg h2]
  · rw [if_neg (fun h => h1 (e.1 h).1), if_neg h1]

/-- Support preservation under left multiplication by `blk q A`. -/
lemma supp_blk_mul [Fintype ι] {Q : Type*} [Fintype Q] [DecidableEq Q]
    {q : Q → ι} {A : Bits ι → Op Q} {P : Bits ι → Prop}
    (hP : ∀ z z', AgreeOff q z z' → P z' → P z) {K : Type*}
    {E : Matrix (Bits ι) K ℂ} (hE : ∀ z k, E z k ≠ 0 → P z) :
    ∀ z k, (Colour.blk q A * E) z k ≠ 0 → P z := by
  intro z k hz
  rw [Matrix.mul_apply] at hz
  obtain ⟨y, -, hy⟩ := Finset.exists_ne_zero_of_sum_ne_zero hz
  have h1 := left_ne_zero_of_mul hy
  rw [Colour.blk_apply] at h1
  split_ifs at h1 with hag
  · exact hP z y hag (hE y k (right_ne_zero_of_mul hy))
  · exact absurd rfl h1

/-- Two monomial permutation matrices that agree on the support of `E` have the same product
with `E`. -/
lemma mono_mul_eq_of_supp [Fintype ι] {φ ψ : Bits ι → Bits ι} {K : Type*}
    (E : Matrix (Bits ι) K ℂ) {P : Bits ι → Prop} (hE : ∀ z k, E z k ≠ 0 → P z)
    (h : ∀ z, P z → φ z = ψ z) :
    mono φ (fun _ => 1) * E = mono ψ (fun _ => 1) * E := by
  ext z' k
  rw [mono_mul_apply, mono_mul_apply]
  apply Finset.sum_congr rfl
  intro z _
  by_cases hzk : E z k = 0
  · simp [hzk]
  · rw [h z (hE z k hzk)]

/-- Conditional single-wire bit flip. -/
def condX (b : Bool) (w : ι) (z : Bits ι) : Bits ι := if b then xFun w z else z

lemma listFn_xFun_comm' [Fintype ι] {gs : List (Gate ι)} {U : ι → Prop}
    (hF : Circ.Frame gs U) {w : ι} (hw : ¬U w) (z : Bits ι) :
    Circ.listFn gs (xFun w z) = xFun w (Circ.listFn gs z) := by
  funext v
  by_cases hv : v = w
  · subst hv
    rw [Circ.listFn_apply_of_frame hF _ v hw, xFun_self, xFun_self,
      Circ.listFn_apply_of_frame hF _ v hw]
  · unfold xFun
    rw [Function.update_of_ne hv]
    by_cases hU : U v
    · exact Circ.listFn_congr_of_frame hF _ _ (fun u hu => by
        rw [Function.update_of_ne (fun h : u = w => hw (h ▸ hu))]) v hU
    · rw [Circ.listFn_apply_of_frame hF _ v hU, Circ.listFn_apply_of_frame hF _ v hU,
        Function.update_of_ne hv]

lemma listFn_condX_comm' [Fintype ι] {gs : List (Gate ι)} {U : ι → Prop}
    (hF : Circ.Frame gs U) {w : ι} (hw : ¬U w) (b : Bool) (z : Bits ι) :
    Circ.listFn gs (condX b w z) = condX b w (Circ.listFn gs z) := by
  cases b
  · rfl
  · exact listFn_xFun_comm' hF hw z

end DecHelpers

end Helpers

/-! ### Elementary property and exact Toffoli count of `Node.zt` -/

section ZtProps

variable {P : Type} [Fintype P] [DecidableEq P]

lemma andChain_elem {ι : Type*} [DecidableEq ι] :
    ∀ (prev : ι) (ws as : List ι),
      prev ∉ ws → prev ∉ as → (∀ w ∈ ws, w ∉ as) → as.Nodup →
      ∀ g ∈ Circ.andChain prev ws as, g.Elem
  | _, [], _, _, _, _, _, g, hg => by cases ‹List ι› <;> simp [Circ.andChain] at hg
  | _, _ :: _, [], _, _, _, _, g, hg => by simp [Circ.andChain] at hg
  | prev, w :: ws, a :: as, hpw, hpa, hwa, has, g, hg => by
    simp only [Circ.andChain, List.mem_cons] at hg
    have has' := List.nodup_cons.1 has
    rcases hg with rfl | hg
    · refine ⟨?_, ?_, ?_⟩
      · intro h; exact hpw (h ▸ List.mem_cons_self)
      · intro h; exact hpa (h ▸ List.mem_cons_self)
      · intro h; exact hwa w List.mem_cons_self (h ▸ List.mem_cons_self)
    · exact andChain_elem a ws as
        (fun h => hwa a (List.mem_cons_of_mem _ h) List.mem_cons_self)
        has'.1
        (fun w' hw' h => hwa w' (List.mem_cons_of_mem _ hw') (List.mem_cons_of_mem _ h))
        has'.2 g hg

lemma tof_andChain {ι : Type*} :
    ∀ (prev : ι) (ws as : List ι), ws.length = as.length →
      ((Circ.andChain prev ws as).map Gate.tof).sum = ws.length
  | _, [], [], _ => rfl
  | _, [], _ :: _, h => by simp at h
  | _, _ :: _, [], h => by simp at h
  | prev, _ :: ws, a :: as, h => by
    simp only [Circ.andChain, List.map_cons, List.sum_cons, Gate.tof, List.length_cons]
    rw [tof_andChain a ws as (by simpa using h)]
    omega

lemma zt_elem (ts : List P) : ∀ g ∈ Node.zt ts, g.Elem := by
  have hfwd : ∀ g ∈ ReflGadget.fwd (Sum.inr 0 : P ⊕ Fin 2) (AmpRefl.rest ts), g.Elem := by
    intro g hg
    simp only [ReflGadget.fwd, List.mem_append, List.mem_map] at hg
    rcases hg with ⟨_, -, rfl⟩ | hg
    · trivial
    · refine andChain_elem _ _ _ ?_ ?_ ?_ ?_ g hg
      · intro h
        rw [List.mem_map] at h
        rcases h with ⟨x, hx, heq⟩
        simp only [AmpRefl.rest, List.mem_cons, List.mem_map] at hx
        rcases hx with rfl | ⟨_, -, rfl⟩
        · exact absurd (Sum.inr_injective (Sum.inl_injective heq)) (by decide)
        · cases Sum.inl_injective heq
      · simp
      · intro w hw; simp only [List.mem_map] at hw; obtain ⟨_, -, rfl⟩ := hw; simp
      · exact (List.nodup_finRange _).map Sum.inr_injective
  intro g hg
  simp only [Node.zt, Node.ztF, List.mem_append, List.mem_reverse, List.mem_map,
    List.mem_singleton] at hg
  rcases hg with (⟨g₀, hg₀, rfl⟩ | rfl) | ⟨g₀, hg₀, rfl⟩
  · exact (hfwd g₀ hg₀).map (Node.ztφ_injective ts)
  · exact Node.ztφ_ne_out ts _
  · exact (hfwd g₀ hg₀).map (Node.ztφ_injective ts)

lemma tof_zt (ts : List P) : ((Node.zt ts).map Gate.tof).sum = 2 * ts.length + 2 := by
  have hx : ∀ (l : List ((P ⊕ Fin 2) ⊕ Fin (AmpRefl.rest ts).length)),
      ((l.map Gate.x).map Gate.tof).sum = 0 := by
    intro l; induction l with
    | nil => rfl
    | cons _ _ ih => simp only [List.map_cons, List.sum_cons, Gate.tof, zero_add, ih]
  have hfwd : ((ReflGadget.fwd (Sum.inr 0 : P ⊕ Fin 2) (AmpRefl.rest ts)).map Gate.tof).sum =
      ts.length + 1 := by
    unfold ReflGadget.fwd
    rw [List.map_append, List.sum_append, hx, zero_add,
      tof_andChain _ _ _ (by simp), List.length_map, AmpRefl.length_rest]
  have hztF : ((Node.ztF ts).map Gate.tof).sum = ts.length + 1 := by
    unfold Node.ztF
    rw [List.map_map]
    have e : Gate.tof ∘ Gate.map (Node.ztφ ts) = Gate.tof := by
      funext g; exact Gate.tof_map _ g
    rw [e, hfwd]
  simp only [Node.zt, List.map_append, List.sum_append, List.map_reverse, List.sum_reverse,
    List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Gate.tof, hztF]
  omega

end ZtProps

/-! ### CNOT-fanout conjugation and linear-cost `tsSwapElem` -/

section TsSwapElem

variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-- CNOT pairs fanning `ts 0` out to `ts i.succ` where `t i = true`. -/
def fanoutPairs {h : ℕ} (t : Fin h → Bool) (ts : Fin (h + 1) → ι) : List (ι × ι) :=
  ((List.finRange h).filter fun i => t i).map fun i => (ts 0, ts i.succ)

/-- **CNOT-fanout layer**: `cnot (ts 0) (ts i.succ)` for every `i : Fin h` with `t i = true`. -/
def fanout {h : ℕ} (t : Fin h → Bool) (ts : Fin (h + 1) → ι) : List (Gate ι) :=
  (fanoutPairs t ts).map Circ.cnotOf

lemma fanout_classical {h : ℕ} (t : Fin h → Bool) (ts : Fin (h + 1) → ι) :
    ∀ g ∈ fanout t ts, Circ.Classical g :=
  Circ.cnotLayer_classical _

lemma fanout_elem {h : ℕ} (t : Fin h → Bool) {ts : Fin (h + 1) → ι}
    (hts : Function.Injective ts) :
    ∀ g ∈ fanout t ts, g.Elem := by
  intro g hg
  simp only [fanout, fanoutPairs, List.mem_map, List.mem_filter, List.mem_finRange, true_and] at hg
  obtain ⟨_, ⟨i, -, rfl⟩, rfl⟩ := hg
  intro heq
  exact Fin.succ_ne_zero i (hts heq).symm

lemma fanout_frame {h : ℕ} (t : Fin h → Bool) (ts : Fin (h + 1) → ι) :
    Circ.Frame (fanout t ts) (fun w => ∃ k : Fin (h + 1), ts k = w) := by
  intro g hg w hw
  simp only [fanout, fanoutPairs, List.mem_map, List.mem_filter, List.mem_finRange, true_and] at hg
  obtain ⟨_, ⟨i, -, rfl⟩, rfl⟩ := hg
  simp only [Circ.cnotOf, Gate.wires, List.mem_cons, List.not_mem_nil, or_false] at hw
  rcases hw with rfl | rfl
  · exact ⟨0, rfl⟩
  · exact ⟨i.succ, rfl⟩

lemma fanout_notTarget_of_ne_succ {h : ℕ} (t : Fin h → Bool) (ts : Fin (h + 1) → ι)
    {w : ι} (hw : ∀ i : Fin h, ts i.succ ≠ w) :
    ∀ g ∈ fanout t ts, Gate.NotTarget w g := by
  intro g hg
  simp only [fanout, fanoutPairs, List.mem_map, List.mem_filter, List.mem_finRange, true_and] at hg
  obtain ⟨_, ⟨i, -, rfl⟩, rfl⟩ := hg
  exact hw i

lemma tof_fanout {h : ℕ} (t : Fin h → Bool) (ts : Fin (h + 1) → ι) :
    ((fanout t ts).map Gate.tof).sum = 0 := by
  apply List.sum_eq_zero
  intro x hx
  simp only [fanout, List.map_map, List.mem_map] at hx
  obtain ⟨_, _, rfl⟩ := hx
  rfl

lemma length_fanout_le {h : ℕ} (t : Fin h → Bool) (ts : Fin (h + 1) → ι) :
    (fanout t ts).length ≤ h := by
  simp only [fanout, fanoutPairs, List.length_map]
  calc ((List.finRange h).filter fun i => t i).length
      ≤ (List.finRange h).length := List.length_filter_le _ _
    _ = h := List.length_finRange

lemma fanoutPairs_hct {h : ℕ} (t : Fin h → Bool) {ts : Fin (h + 1) → ι}
    (hts : Function.Injective ts) :
    ∀ p ∈ fanoutPairs t ts, ∀ q ∈ fanoutPairs t ts, p.1 ≠ q.2 := by
  intro p hp q hq
  simp only [fanoutPairs, List.mem_map, List.mem_filter, List.mem_finRange, true_and] at hp hq
  obtain ⟨_, -, rfl⟩ := hp
  obtain ⟨j, -, rfl⟩ := hq
  intro heq
  exact Fin.succ_ne_zero j (hts heq).symm

lemma fanoutPairs_nodup {h : ℕ} (t : Fin h → Bool) {ts : Fin (h + 1) → ι}
    (hts : Function.Injective ts) :
    ((fanoutPairs t ts).map Prod.snd).Nodup := by
  unfold fanoutPairs
  rw [List.map_map]
  exact ((List.nodup_finRange h).filter _).map (hts.comp (Fin.succ_injective h))

lemma listFn_fanout_succ {h : ℕ} (t : Fin h → Bool) {ts : Fin (h + 1) → ι}
    (hts : Function.Injective ts) (z : Bits ι) (i : Fin h) :
    Circ.listFn (fanout t ts) z (ts i.succ) = xor (z (ts i.succ)) (z (ts 0) && t i) := by
  unfold fanout
  rw [Circ.listFn_cnotLayer _ (fanoutPairs_hct t hts) (fanoutPairs_nodup t hts)]
  by_cases hi : t i
  · have hmem : (ts 0, ts i.succ) ∈ fanoutPairs t ts := by
      simp only [fanoutPairs, List.mem_map, List.mem_filter, List.mem_finRange, true_and]
      exact ⟨i, hi, rfl⟩
    have := Circ.cxApply_of_target _ z (ts 0, ts i.succ) hmem (fanoutPairs_nodup t hts)
    simpa [hi] using this
  · simp only [Bool.not_eq_true] at hi
    rw [Circ.cxApply_of_not_target]
    · simp [hi]
    · intro p hp heq
      simp only [fanoutPairs, List.mem_map, List.mem_filter, List.mem_finRange, true_and] at hp
      obtain ⟨j, hj, rfl⟩ := hp
      have hij : j = i := Fin.succ_injective _ (hts heq)
      subst hij
      simp [hi] at hj

lemma listFn_fanout_other {h : ℕ} (t : Fin h → Bool) {ts : Fin (h + 1) → ι}
    (hts : Function.Injective ts) (z : Bits ι) {v : ι} (hv : ∀ i : Fin h, ts i.succ ≠ v) :
    Circ.listFn (fanout t ts) z v = z v :=
  listFn_of_notTarget (fanout_notTarget_of_ne_succ t ts hv) z

lemma listFn_fanout_zero {h : ℕ} (t : Fin h → Bool) {ts : Fin (h + 1) → ι}
    (hts : Function.Injective ts) (z : Bits ι) :
    Circ.listFn (fanout t ts) z (ts 0) = z (ts 0) :=
  listFn_fanout_other t hts z (fun i heq => Fin.succ_ne_zero i (hts heq))

lemma listFn_fanout_invol {h : ℕ} (t : Fin h → Bool) {ts : Fin (h + 1) → ι}
    (hts : Function.Injective ts) (z : Bits ι) :
    Circ.listFn (fanout t ts) (Circ.listFn (fanout t ts) z) = z := by
  funext v
  by_cases hv : ∃ i : Fin h, ts i.succ = v
  · obtain ⟨i, rfl⟩ := hv
    rw [listFn_fanout_succ t hts, listFn_fanout_succ t hts, listFn_fanout_zero t hts]
    cases z (ts i.succ) <;> cases z (ts 0) && t i <;> rfl
  · push_neg at hv
    rw [listFn_fanout_other t hts _ hv, listFn_fanout_other t hts _ hv]

lemma listFn_fanout_reverse {h : ℕ} (t : Fin h → Bool) {ts : Fin (h + 1) → ι}
    (hts : Function.Injective ts) (z : Bits ι) :
    Circ.listFn (fanout t ts).reverse z = Circ.listFn (fanout t ts) z := by
  calc Circ.listFn (fanout t ts).reverse z
      = Circ.listFn (fanout t ts).reverse
          (Circ.listFn (fanout t ts) (Circ.listFn (fanout t ts) z)) := by
            rw [listFn_fanout_invol t hts]
    _ = Circ.listFn (fanout t ts) z := Circ.listFn_reverse_apply _ _

/-- After `fanout t ts`, the `h`-bit tail is all-zero iff the original timestamp was `0` or
`kap t = Fin.cons true t`. -/
lemma fanout_tail_zero_iff {h : ℕ} (t : Fin h → Bool) {ts : Fin (h + 1) → ι}
    (hts : Function.Injective ts) (z : Bits ι) :
    (∀ i : Fin h, Circ.listFn (fanout t ts) z (ts i.succ) = false) ↔
      (z ∘ ts = Logical.zb ∨ z ∘ ts = Prog.kap t) := by
  simp_rw [listFn_fanout_succ t hts]
  constructor
  · intro H
    cases hz0 : z (ts 0)
    · left
      funext k
      refine Fin.cases ?_ (fun i => ?_) k
      · exact hz0
      · have hi := H i
        rw [hz0, Bool.false_and, Bool.xor_false] at hi
        exact hi
    · right
      funext k
      refine Fin.cases ?_ (fun i => ?_) k
      · simp [Prog.kap, hz0]
      · have hi := H i
        rw [hz0, Bool.true_and] at hi
        simp only [Function.comp_apply, Prog.kap, Fin.cons_succ]
        cases hzi : z (ts i.succ) <;> cases hti : t i <;> simp_all
  · rintro (h0 | hk) i
    · have h0' : z (ts 0) = false := congrFun h0 0
      have hi' : z (ts i.succ) = false := congrFun h0 i.succ
      simp [h0', hi']
    · have hk0 : z (ts 0) = true := by simpa [Prog.kap] using congrFun hk 0
      have hki : z (ts i.succ) = t i := by simpa [Prog.kap] using congrFun hk i.succ
      simp [hk0, hki]

/-- Clean ancilla type of `tsSwapElem`:
* `.inl`: output `nz` and `Node.zt` work ancillas for `sig` (`nW + 4` wires),
* `.inr (.inl _)`: output `zTail` and `Node.zt` work ancillas for `ts ∘ Fin.succ` (`h + 4` wires),
* `.inr (.inr ())`: scalar scratch `aTmp` (`1` wire).
Total width: `h + nW + 9`. -/
abbrev TsAnc (h nW : ℕ) : Type :=
  (Fin 1 ⊕ (Fin 2 ⊕ Fin (nW + 1))) ⊕ (Fin 1 ⊕ (Fin 2 ⊕ Fin (h + 1))) ⊕ Unit

/-- The `[sig ≠ 0]` ancilla wire. -/
def tsNzAnc {h nW : ℕ} : TsAnc h nW := .inl (.inl 0)

/-- The `[tail = 0]` ancilla wire. -/
def tsZTailAnc {h nW : ℕ} : TsAnc h nW := .inr (.inl (.inl 0))

/-- The `e_ts ∧ nz` scratch ancilla wire. -/
def tsTmpAnc {h nW : ℕ} : TsAnc h nW := .inr (.inr ())

lemma card_TsAnc (h nW : ℕ) : Fintype.card (TsAnc h nW) = h + nW + 9 := by
  simp only [TsAnc, Fintype.card_sum, Fintype.card_fin, Fintype.card_unit]
  ring

/-- Injectivity and pairwise disjointness of the wires of `tsSwapElem`. -/
structure TsDisj {ι : Type} {h : ℕ} {W : Type} [Fintype W]
    (e_ts : ι) (ts : Fin (h + 1) → ι) (sig : W → ι)
    (anc : TsAnc h (Fintype.card W) → ι) : Prop where
  inj_ts : Function.Injective ts
  inj_sig : Function.Injective sig
  inj_anc : Function.Injective anc
  e_ne_ts : ∀ k, e_ts ≠ ts k
  e_ne_sig : ∀ w, e_ts ≠ sig w
  e_ne_anc : ∀ a, e_ts ≠ anc a
  ts_ne_sig : ∀ k w, ts k ≠ sig w
  ts_ne_anc : ∀ k a, ts k ≠ anc a
  sig_ne_anc : ∀ w a, sig w ≠ anc a

section TsSwapDef

variable {h : ℕ} {W : Type} [Fintype W] [DecidableEq W]

/-- Canonical list of signal indices. -/
noncomputable def sigList (W : Type) [Fintype W] : List W := Finset.univ.toList

lemma length_rest_sigList :
    (AmpRefl.rest (sigList W)).length = Fintype.card W + 1 := by
  rw [AmpRefl.length_rest, sigList, Finset.length_toList, Finset.card_univ]

lemma length_rest_finRange (h : ℕ) :
    (AmpRefl.rest (List.finRange h)).length = h + 1 := by
  rw [AmpRefl.length_rest, List.length_finRange]

/-- Wire map placing `Node.zt (sigList W)` on `sig` and `anc (.inl _)`. -/
noncomputable def ztSigMap (sig : W → ι) (anc : TsAnc h (Fintype.card W) → ι) :
    W ⊕ (Fin 1 ⊕ Node.ZS (sigList W)) → ι
  | .inl w => sig w
  | .inr (.inl o) => anc (.inl (.inl o))
  | .inr (.inr (.inl j)) => anc (.inl (.inr (.inl j)))
  | .inr (.inr (.inr k)) => anc (.inl (.inr (.inr (finCongr length_rest_sigList k))))

/-- Wire map placing `Node.zt (List.finRange h)` on `ts ∘ Fin.succ` and `anc (.inr (.inl _))`. -/
def ztTailMap (ts : Fin (h + 1) → ι) (anc : TsAnc h (Fintype.card W) → ι) :
    Fin h ⊕ (Fin 1 ⊕ Node.ZS (List.finRange h)) → ι
  | .inl i => ts i.succ
  | .inr (.inl o) => anc (.inr (.inl (.inl o)))
  | .inr (.inr (.inl j)) => anc (.inr (.inl (.inr (.inl j))))
  | .inr (.inr (.inr k)) => anc (.inr (.inl (.inr (.inr (finCongr (length_rest_finRange h) k)))))

lemma ztSigMap_injective {e_ts : ι} {ts : Fin (h + 1) → ι} {sig : W → ι}
    {anc : TsAnc h (Fintype.card W) → ι} (hW : TsDisj e_ts ts sig anc) :
    Function.Injective (ztSigMap sig anc) := by
  rintro (a | (a | (a | a))) (b | (b | (b | b))) hab <;>
    simp only [ztSigMap] at hab
  · rw [hW.inj_sig hab]
  · exact absurd hab (hW.sig_ne_anc _ _)
  · exact absurd hab (hW.sig_ne_anc _ _)
  · exact absurd hab (hW.sig_ne_anc _ _)
  · exact absurd hab.symm (hW.sig_ne_anc _ _)
  · have := hW.inj_anc hab; simp_all
  · have := hW.inj_anc hab; simp at this
  · have := hW.inj_anc hab; simp at this
  · exact absurd hab.symm (hW.sig_ne_anc _ _)
  · have := hW.inj_anc hab; simp at this
  · have := hW.inj_anc hab; simp_all
  · have := hW.inj_anc hab; simp at this
  · exact absurd hab.symm (hW.sig_ne_anc _ _)
  · have := hW.inj_anc hab; simp at this
  · have := hW.inj_anc hab; simp at this
  · have := hW.inj_anc hab; simp only [Sum.inl.injEq, Sum.inr.injEq] at this
    rw [(finCongr length_rest_sigList).injective this]

lemma ztTailMap_injective {e_ts : ι} {ts : Fin (h + 1) → ι} {sig : W → ι}
    {anc : TsAnc h (Fintype.card W) → ι} (hW : TsDisj e_ts ts sig anc) :
    Function.Injective (ztTailMap ts anc) := by
  rintro (a | (a | (a | a))) (b | (b | (b | b))) hab <;>
    simp only [ztTailMap] at hab
  · rw [Fin.succ_injective _ (hW.inj_ts hab)]
  · exact absurd hab (hW.ts_ne_anc _ _)
  · exact absurd hab (hW.ts_ne_anc _ _)
  · exact absurd hab (hW.ts_ne_anc _ _)
  · exact absurd hab.symm (hW.ts_ne_anc _ _)
  · have := hW.inj_anc hab; simp_all
  · have := hW.inj_anc hab; simp at this
  · have := hW.inj_anc hab; simp at this
  · exact absurd hab.symm (hW.ts_ne_anc _ _)
  · have := hW.inj_anc hab; simp at this
  · have := hW.inj_anc hab; simp_all
  · have := hW.inj_anc hab; simp at this
  · exact absurd hab.symm (hW.ts_ne_anc _ _)
  · have := hW.inj_anc hab; simp at this
  · have := hW.inj_anc hab; simp at this
  · have := hW.inj_anc hab; simp only [Sum.inr.injEq, Sum.inl.injEq] at this
    rw [(finCongr (length_rest_finRange h)).injective this]

/-- Placed zero-test on `sig`. -/
noncomputable def ztSig (sig : W → ι) (anc : TsAnc h (Fintype.card W) → ι) : List (Gate ι) :=
  (Node.zt (sigList W)).map (Gate.map (ztSigMap sig anc))

/-- Placed zero-test on `ts ∘ Fin.succ`. -/
def ztTail (ts : Fin (h + 1) → ι) (anc : TsAnc h (Fintype.card W) → ι) : List (Gate ι) :=
  (Node.zt (List.finRange h)).map (Gate.map (ztTailMap ts anc))

/-- The compute layer after `fanout`: compute `nz = [sig ≠ 0]` and `zTail = [tail = 0]`. -/
noncomputable def tsSwapCompute (ts : Fin (h + 1) → ι) (sig : W → ι)
    (anc : TsAnc h (Fintype.card W) → ι) : List (Gate ι) :=
  ztSig sig anc ++ [Gate.x (anc tsNzAnc)] ++ ztTail ts anc

/-- The middle controlled leading-bit flip: `ts 0 ^= e_ts ∧ nz ∧ zTail`. -/
def tsSwapMid (e_ts : ι) (ts : Fin (h + 1) → ι) (anc : TsAnc h (Fintype.card W) → ι) :
    List (Gate ι) :=
  [Gate.toffoli e_ts (anc tsNzAnc) (anc tsTmpAnc),
   Gate.toffoli (anc tsTmpAnc) (anc tsZTailAnc) (ts 0),
   Gate.toffoli e_ts (anc tsNzAnc) (anc tsTmpAnc)]

/-- **Linear-cost elementary timestamp transposition** (`O(h + |W|)` gates and Toffolis):
conjugates a controlled flip of `ts 0` by `fanout t ts`. -/
noncomputable def tsSwapElem (t : Fin h → Bool) (e_ts : ι) (ts : Fin (h + 1) → ι)
    (sig : W → ι) (anc : TsAnc h (Fintype.card W) → ι) : List (Gate ι) :=
  fanout t ts ++ tsSwapCompute ts sig anc ++ tsSwapMid e_ts ts anc ++
    (tsSwapCompute ts sig anc).reverse ++ (fanout t ts).reverse

/-- Unconditional timestamp transposition permutation on `Bits ι` (swaps `0 ↔ kap t` on `ts`
whenever `z ∘ sig ≠ 0`). -/
noncomputable def tsSwapPureFn (t : Fin h → Bool) (ts : Fin (h + 1) → ι) (sig : W → ι)
    (z : Bits ι) : Bits ι :=
  if !decide (z ∘ sig = Logical.zb) then
    if z ∘ ts = Logical.zb then regSet ts (Prog.kap t) z
    else if z ∘ ts = Prog.kap t then regSet ts Logical.zb z
    else z
  else z

/-- Target basis permutation of `tsSwapElem` on ambient wire states `Bits ι`. -/
noncomputable def tsSwapLocalFn (t : Fin h → Bool) (e_ts : ι)
    (ts : Fin (h + 1) → ι) (sig : W → ι) (z : Bits ι) : Bits ι :=
  if z e_ts then tsSwapPureFn t ts sig z else z

lemma tsSwapPureFn_apply_of_not_ts (t : Fin h → Bool) (ts : Fin (h + 1) → ι) (sig : W → ι)
    (z : Bits ι) {v : ι} (hv : ∀ k : Fin (h + 1), ts k ≠ v) :
    tsSwapPureFn t ts sig z v = z v := by
  unfold tsSwapPureFn
  split_ifs <;>
    first
    | exact regSet_apply_of_not_mem _ _ _ (by rintro ⟨k, hk⟩; exact hv k hk)
    | rfl

lemma tsSwapPureFn_update_off (t : Fin h → Bool) {ts : Fin (h + 1) → ι} {sig : W → ι}
    {w : ι} (hw_ts : ∀ k, ts k ≠ w) (hw_sig : ∀ u, sig u ≠ w) (z : Bits ι) (b : Bool) :
    Function.update (tsSwapPureFn t ts sig (Function.update z w b)) w (z w) =
      tsSwapPureFn t ts sig z := by
  have hsig : Function.update z w b ∘ sig = z ∘ sig :=
    funext fun u => Function.update_of_ne (hw_sig u) _ _
  have hts : Function.update z w b ∘ ts = z ∘ ts :=
    funext fun k => Function.update_of_ne (hw_ts k) _ _
  have hupd : ∀ u : Bits (Fin (h + 1)),
      Function.update (regSet ts u (Function.update z w b)) w (z w) = regSet ts u z := by
    intro u
    funext v
    by_cases hv : v = w
    · subst hv
      rw [Function.update_self, regSet_apply_of_not_mem _ _ _ (by rintro ⟨k, hk⟩; exact hw_ts k hk)]
    · rw [Function.update_of_ne hv]
      by_cases htv : ∃ k, ts k = v
      · obtain ⟨k, rfl⟩ := htv
        classical
        simp only [regSet, Function.extend_def, dif_pos (show ∃ j, ts j = ts k from ⟨k, rfl⟩)]
      · rw [regSet_apply_of_not_mem _ _ _ htv, regSet_apply_of_not_mem _ _ _ htv,
          Function.update_of_ne hv]
  unfold tsSwapPureFn
  rw [hsig, hts]
  split_ifs
  · exact hupd _
  · exact hupd _
  · simp
  · simp

lemma ztSig_classical (sig : W → ι) (anc : TsAnc h (Fintype.card W) → ι) :
    ∀ g ∈ ztSig sig anc, Circ.Classical g := by
  intro g hg
  simp only [ztSig, List.mem_map] at hg
  obtain ⟨g₀, hg₀, rfl⟩ := hg
  have := Node.zt_classical _ g₀ hg₀
  cases g₀ <;> first | trivial | exact this.elim

lemma ztTail_classical (ts : Fin (h + 1) → ι) (anc : TsAnc h (Fintype.card W) → ι) :
    ∀ g ∈ ztTail ts anc, Circ.Classical g := by
  intro g hg
  simp only [ztTail, List.mem_map] at hg
  obtain ⟨g₀, hg₀, rfl⟩ := hg
  have := Node.zt_classical _ g₀ hg₀
  cases g₀ <;> first | trivial | exact this.elim

lemma tsSwapCompute_classical (ts : Fin (h + 1) → ι) (sig : W → ι)
    (anc : TsAnc h (Fintype.card W) → ι) :
    ∀ g ∈ tsSwapCompute ts sig anc, Circ.Classical g := by
  intro g hg
  simp only [tsSwapCompute, List.mem_append, List.mem_singleton] at hg
  rcases hg with (hg | rfl) | hg
  · exact ztSig_classical sig anc g hg
  · trivial
  · exact ztTail_classical ts anc g hg

lemma tsSwapMid_classical (e_ts : ι) (ts : Fin (h + 1) → ι)
    (anc : TsAnc h (Fintype.card W) → ι) :
    ∀ g ∈ tsSwapMid e_ts ts anc, Circ.Classical g := by
  intro g hg
  simp only [tsSwapMid, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl <;> trivial

lemma tsSwapElem_classical (t : Fin h → Bool) (e_ts : ι) (ts : Fin (h + 1) → ι)
    (sig : W → ι) (anc : TsAnc h (Fintype.card W) → ι) :
    ∀ g ∈ tsSwapElem t e_ts ts sig anc, Circ.Classical g := by
  intro g hg
  simp only [tsSwapElem, List.mem_append, List.mem_reverse] at hg
  rcases hg with (((hg | hg) | hg) | hg) | hg
  · exact fanout_classical t ts g hg
  · exact tsSwapCompute_classical ts sig anc g hg
  · exact tsSwapMid_classical e_ts ts anc g hg
  · exact tsSwapCompute_classical ts sig anc g hg
  · exact fanout_classical t ts g hg

lemma tsSwapElem_elem {t : Fin h → Bool} {e_ts : ι} {ts : Fin (h + 1) → ι}
    {sig : W → ι} {anc : TsAnc h (Fintype.card W) → ι} (hW : TsDisj e_ts ts sig anc) :
    ∀ g ∈ tsSwapElem t e_ts ts sig anc, g.Elem := by
  have hS : ∀ g ∈ ztSig sig anc, g.Elem := by
    intro g hg; simp only [ztSig, List.mem_map] at hg
    obtain ⟨g₀, hg₀, rfl⟩ := hg
    exact (zt_elem _ g₀ hg₀).map (ztSigMap_injective hW)
  have hT : ∀ g ∈ ztTail ts anc, g.Elem := by
    intro g hg; simp only [ztTail, List.mem_map] at hg
    obtain ⟨g₀, hg₀, rfl⟩ := hg
    exact (zt_elem _ g₀ hg₀).map (ztTailMap_injective hW)
  have hC : ∀ g ∈ tsSwapCompute ts sig anc, g.Elem := by
    intro g hg
    simp only [tsSwapCompute, List.mem_append, List.mem_singleton] at hg
    rcases hg with (hg | rfl) | hg
    · exact hS g hg
    · trivial
    · exact hT g hg
  have hM : ∀ g ∈ tsSwapMid e_ts ts anc, g.Elem := by
    intro g hg
    simp only [tsSwapMid, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl
    · exact ⟨hW.e_ne_anc _, hW.e_ne_anc _,
        fun heq => by have := hW.inj_anc heq; simp [tsNzAnc, tsTmpAnc] at this⟩
    · exact ⟨fun heq => by have := hW.inj_anc heq; simp [tsTmpAnc, tsZTailAnc] at this,
        Ne.symm (hW.ts_ne_anc 0 _), Ne.symm (hW.ts_ne_anc 0 _)⟩
    · exact ⟨hW.e_ne_anc _, hW.e_ne_anc _,
        fun heq => by have := hW.inj_anc heq; simp [tsNzAnc, tsTmpAnc] at this⟩
  intro g hg
  simp only [tsSwapElem, List.mem_append, List.mem_reverse] at hg
  rcases hg with (((hg | hg) | hg) | hg) | hg
  · exact fanout_elem t hW.inj_ts g hg
  · exact hC g hg
  · exact hM g hg
  · exact hC g hg
  · exact fanout_elem t hW.inj_ts g hg

lemma ztSig_frame (sig : W → ι) (anc : TsAnc h (Fintype.card W) → ι) :
    Circ.Frame (ztSig sig anc) (fun w => (∃ u, sig u = w) ∨ ∃ a, anc (.inl a) = w) := by
  intro g hg w hw
  simp only [ztSig, List.mem_map] at hg
  obtain ⟨g₀, -, rfl⟩ := hg
  rw [wires_map', List.mem_map] at hw
  obtain ⟨u, -, rfl⟩ := hw
  rcases u with u | (o | (j | k)) <;> simp [ztSigMap]

lemma ztTail_frame (ts : Fin (h + 1) → ι) (anc : TsAnc h (Fintype.card W) → ι) :
    Circ.Frame (ztTail ts anc)
      (fun w => (∃ i : Fin h, ts i.succ = w) ∨ ∃ a, anc (.inr (.inl a)) = w) := by
  intro g hg w hw
  simp only [ztTail, List.mem_map] at hg
  obtain ⟨g₀, -, rfl⟩ := hg
  rw [wires_map', List.mem_map] at hw
  obtain ⟨u, -, rfl⟩ := hw
  rcases u with i | (o | (j | k)) <;> simp [ztTailMap]

lemma tsSwapCompute_frame_not_zero {e_ts : ι} {ts : Fin (h + 1) → ι} {sig : W → ι}
    {anc : TsAnc h (Fintype.card W) → ι} (hW : TsDisj e_ts ts sig anc) :
    Circ.Frame (tsSwapCompute ts sig anc) (fun w => w ≠ ts 0) := by
  unfold tsSwapCompute
  refine ((ztSig_frame sig anc).mono ?_ |>.append ?_).append ((ztTail_frame ts anc).mono ?_)
  · rintro w (⟨u, rfl⟩ | ⟨a, rfl⟩)
    · exact Ne.symm (hW.ts_ne_sig 0 u)
    · exact Ne.symm (hW.ts_ne_anc 0 (.inl a))
  · intro g hg w hw
    simp only [List.mem_singleton] at hg; subst hg
    simp only [Gate.wires, List.mem_singleton] at hw; subst hw
    exact Ne.symm (hW.ts_ne_anc 0 tsNzAnc)
  · rintro w (⟨i, rfl⟩ | ⟨a, rfl⟩)
    · intro heq; exact Fin.succ_ne_zero i (hW.inj_ts heq)
    · exact Ne.symm (hW.ts_ne_anc 0 (.inr (.inl a)))

/-- `tsSwapElem` touches only `{e_ts} ∪ range ts ∪ range sig ∪ range anc`. -/
lemma tsSwapElem_frame (t : Fin h → Bool) (e_ts : ι) (ts : Fin (h + 1) → ι)
    (sig : W → ι) (anc : TsAnc h (Fintype.card W) → ι) :
    Circ.Frame (tsSwapElem t e_ts ts sig anc)
      (fun w => w = e_ts ∨ (∃ k, ts k = w) ∨ (∃ u, sig u = w) ∨ (∃ a, anc a = w)) := by
  set U : ι → Prop :=
    fun w => w = e_ts ∨ (∃ k, ts k = w) ∨ (∃ u, sig u = w) ∨ (∃ a, anc a = w)
  have hF : Circ.Frame (fanout t ts) U :=
    (fanout_frame t ts).mono (fun _ h => Or.inr (Or.inl h))
  have hC : Circ.Frame (tsSwapCompute ts sig anc) U := by
    unfold tsSwapCompute
    refine (((ztSig_frame sig anc).mono ?_).append ?_).append ((ztTail_frame ts anc).mono ?_)
    · rintro w (⟨u, rfl⟩ | ⟨a, rfl⟩)
      · exact Or.inr (Or.inr (Or.inl ⟨u, rfl⟩))
      · exact Or.inr (Or.inr (Or.inr ⟨.inl a, rfl⟩))
    · intro g hg w hw
      simp only [List.mem_singleton] at hg; subst hg
      simp only [Gate.wires, List.mem_singleton] at hw; subst hw
      exact Or.inr (Or.inr (Or.inr ⟨tsNzAnc, rfl⟩))
    · rintro w (⟨i, rfl⟩ | ⟨a, rfl⟩)
      · exact Or.inr (Or.inl ⟨i.succ, rfl⟩)
      · exact Or.inr (Or.inr (Or.inr ⟨.inr (.inl a), rfl⟩))
  have hM : Circ.Frame (tsSwapMid e_ts ts anc) U := by
    intro g hg w hw
    simp only [tsSwapMid, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl <;>
      simp only [Gate.wires, List.mem_cons, List.not_mem_nil, or_false] at hw
    · rcases hw with rfl | rfl | rfl
      · exact Or.inl rfl
      · exact Or.inr (Or.inr (Or.inr ⟨_, rfl⟩))
      · exact Or.inr (Or.inr (Or.inr ⟨_, rfl⟩))
    · rcases hw with rfl | rfl | rfl
      · exact Or.inr (Or.inr (Or.inr ⟨_, rfl⟩))
      · exact Or.inr (Or.inr (Or.inr ⟨_, rfl⟩))
      · exact Or.inr (Or.inl ⟨0, rfl⟩)
    · rcases hw with rfl | rfl | rfl
      · exact Or.inl rfl
      · exact Or.inr (Or.inr (Or.inr ⟨_, rfl⟩))
      · exact Or.inr (Or.inr (Or.inr ⟨_, rfl⟩))
  unfold tsSwapElem
  exact (((hF.append hC).append hM).append hC.reverse).append hF.reverse

/-- `e_ts` is strictly read-only (never a target of any gate in `tsSwapElem`). -/
lemma tsSwapElem_notTarget_e {t : Fin h → Bool} {e_ts : ι} {ts : Fin (h + 1) → ι}
    {sig : W → ι} {anc : TsAnc h (Fintype.card W) → ι} (hW : TsDisj e_ts ts sig anc) :
    ∀ g ∈ tsSwapElem t e_ts ts sig anc, Gate.NotTarget e_ts g := by
  have hF := notTarget_of_frame (fanout_frame t ts) (by rintro ⟨k, hk⟩; exact hW.e_ne_ts k hk.symm)
  have hC : ∀ g ∈ tsSwapCompute ts sig anc, Gate.NotTarget e_ts g := by
    refine notTarget_of_frame ?_ ?_
      (U := fun w => (∃ k, ts k = w) ∨ (∃ u, sig u = w) ∨ ∃ a, anc a = w)
    · unfold tsSwapCompute
      refine (((ztSig_frame sig anc).mono ?_).append ?_).append ((ztTail_frame ts anc).mono ?_)
      · rintro w (⟨u, rfl⟩ | ⟨a, rfl⟩)
        · exact Or.inr (Or.inl ⟨u, rfl⟩)
        · exact Or.inr (Or.inr ⟨.inl a, rfl⟩)
      · intro g hg w hw
        simp only [List.mem_singleton] at hg; subst hg
        simp only [Gate.wires, List.mem_singleton] at hw; subst hw
        exact Or.inr (Or.inr ⟨tsNzAnc, rfl⟩)
      · rintro w (⟨i, rfl⟩ | ⟨a, rfl⟩)
        · exact Or.inl ⟨i.succ, rfl⟩
        · exact Or.inr (Or.inr ⟨.inr (.inl a), rfl⟩)
    · rintro (⟨k, hk⟩ | ⟨u, hu⟩ | ⟨a, ha⟩)
      · exact hW.e_ne_ts k hk.symm
      · exact hW.e_ne_sig u hu.symm
      · exact hW.e_ne_anc a ha.symm
  have hM : ∀ g ∈ tsSwapMid e_ts ts anc, Gate.NotTarget e_ts g := by
    intro g hg
    simp only [tsSwapMid, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl
    · exact Ne.symm (hW.e_ne_anc tsTmpAnc)
    · exact Ne.symm (hW.e_ne_ts 0)
    · exact Ne.symm (hW.e_ne_anc tsTmpAnc)
  unfold tsSwapElem
  exact notTarget_append (notTarget_append (notTarget_append (notTarget_append hF hC) hM)
    (notTarget_reverse hC)) (notTarget_reverse hF)

lemma listFn_ztSig_clean {e_ts : ι} {ts : Fin (h + 1) → ι} {sig : W → ι}
    {anc : TsAnc h (Fintype.card W) → ι} (hW : TsDisj e_ts ts sig anc)
    (z : Bits ι) (hz : ∀ a, z (anc (.inl a)) = false) :
    Circ.listFn (ztSig sig anc) z =
      Function.update z (anc tsNzAnc) (decide (z ∘ sig = Logical.zb)) := by
  unfold ztSig
  rw [Node.listFn_map (ztSigMap_injective hW)]
  have hcomp : z ∘ ztSigMap sig anc = Sum.elim (z ∘ sig) (fun _ => false) := by
    funext u
    rcases u with w | (o | (j | k))
    · rfl
    · exact hz (.inl o)
    · exact hz (.inr (.inl j))
    · exact hz (.inr (.inr _))
  have hnd : (sigList W).Nodup := Finset.nodup_toList _
  rw [hcomp, Node.zt_clean _ hnd]
  have hall : ((sigList W).all fun w => !(z ∘ sig) w) = decide (z ∘ sig = Logical.zb) := by
    apply Bool.eq_iff_iff.2
    simp only [sigList, List.all_eq_true, Finset.mem_toList, Finset.mem_univ, true_implies,
      Bool.not_eq_true', decide_eq_true_eq]
    constructor
    · intro H; funext w; exact H w
    · intro H w; exact congrFun H w
  funext v
  by_cases hv : ∃ u, ztSigMap sig anc u = v
  · obtain ⟨u, rfl⟩ := hv
    rw [(ztSigMap_injective hW).extend_apply]
    rcases u with w | (o | (j | k))
    · simp only [Sum.elim_inl, Function.comp_apply, ztSigMap]
      rw [Function.update_of_ne (hW.sig_ne_anc w tsNzAnc)]
    · have ho : o = 0 := Subsingleton.elim o 0
      subst ho
      simp only [Sum.elim_inr, Sum.elim_inl, ztSigMap, tsNzAnc, Function.update_self, hall]
    · simp only [Sum.elim_inr, ztSigMap]
      rw [Function.update_of_ne (fun heq => by have := hW.inj_anc heq; simp [tsNzAnc] at this),
        hz (.inr (.inl j))]
    · simp only [Sum.elim_inr, ztSigMap]
      rw [Function.update_of_ne (fun heq => by have := hW.inj_anc heq; simp [tsNzAnc] at this),
        hz (.inr (.inr _))]
  · rw [Function.extend_apply' _ _ _ hv, Function.update_of_ne]
    rintro rfl
    exact hv ⟨.inr (.inl 0), rfl⟩

lemma listFn_ztTail_clean {e_ts : ι} {ts : Fin (h + 1) → ι} {sig : W → ι}
    {anc : TsAnc h (Fintype.card W) → ι} (hW : TsDisj e_ts ts sig anc)
    (z : Bits ι) (hz : ∀ a, z (anc (.inr (.inl a))) = false) :
    Circ.listFn (ztTail ts anc) z =
      Function.update z (anc tsZTailAnc) (decide (∀ i : Fin h, z (ts i.succ) = false)) := by
  unfold ztTail
  rw [Node.listFn_map (ztTailMap_injective hW)]
  have hcomp : z ∘ ztTailMap ts anc =
      Sum.elim (fun i : Fin h => z (ts i.succ)) (fun _ => false) := by
    funext u
    rcases u with i | (o | (j | k))
    · rfl
    · exact hz (.inl o)
    · exact hz (.inr (.inl j))
    · exact hz (.inr (.inr _))
  rw [hcomp, Node.zt_clean _ (List.nodup_finRange h)]
  have hall : ((List.finRange h).all fun i => !z (ts i.succ)) =
      decide (∀ i : Fin h, z (ts i.succ) = false) := by
    apply Bool.eq_iff_iff.2
    simp only [List.all_eq_true, List.mem_finRange, true_implies, Bool.not_eq_true',
      decide_eq_true_eq]
  funext v
  by_cases hv : ∃ u, ztTailMap ts anc u = v
  · obtain ⟨u, rfl⟩ := hv
    rw [(ztTailMap_injective hW).extend_apply]
    rcases u with i | (o | (j | k))
    · simp only [Sum.elim_inl, ztTailMap]
      rw [Function.update_of_ne (hW.ts_ne_anc i.succ tsZTailAnc)]
    · have ho : o = 0 := Subsingleton.elim o 0
      subst ho
      simp only [Sum.elim_inr, Sum.elim_inl, ztTailMap, tsZTailAnc, Function.update_self, hall]
    · simp only [Sum.elim_inr, ztTailMap]
      rw [Function.update_of_ne (fun heq => by have := hW.inj_anc heq; simp [tsZTailAnc] at this),
        hz (.inr (.inl j))]
    · simp only [Sum.elim_inr, ztTailMap]
      rw [Function.update_of_ne (fun heq => by have := hW.inj_anc heq; simp [tsZTailAnc] at this),
        hz (.inr (.inr _))]
  · rw [Function.extend_apply' _ _ _ hv, Function.update_of_ne]
    rintro rfl
    exact hv ⟨.inr (.inl 0), rfl⟩

lemma listFn_tsSwapMid {e_ts : ι} {ts : Fin (h + 1) → ι} {sig : W → ι}
    {anc : TsAnc h (Fintype.card W) → ι} (hW : TsDisj e_ts ts sig anc)
    (z : Bits ι) (htmp : z (anc tsTmpAnc) = false) :
    Circ.listFn (tsSwapMid e_ts ts anc) z =
      condX (z e_ts && z (anc tsNzAnc) && z (anc tsZTailAnc)) (ts 0) z := by
  have he_tmp : e_ts ≠ anc tsTmpAnc := hW.e_ne_anc _
  have hnz_tmp : anc tsNzAnc ≠ anc tsTmpAnc := fun heq => by
    have := hW.inj_anc heq; simp [tsNzAnc, tsTmpAnc] at this
  have htmp_zt : anc tsTmpAnc ≠ anc tsZTailAnc := fun heq => by
    have := hW.inj_anc heq; simp [tsTmpAnc, tsZTailAnc] at this
  have htmp_t0 : anc tsTmpAnc ≠ ts 0 := Ne.symm (hW.ts_ne_anc 0 _)
  have hzt_t0 : anc tsZTailAnc ≠ ts 0 := Ne.symm (hW.ts_ne_anc 0 _)
  have he_t0 : e_ts ≠ ts 0 := hW.e_ne_ts 0
  have hnz_t0 : anc tsNzAnc ≠ ts 0 := Ne.symm (hW.ts_ne_anc 0 _)
  simp only [tsSwapMid, Circ.listFn_cons, Circ.listFn_nil, Function.comp_apply, id, Gate.fn]
  have step1 : tofFun e_ts (anc tsNzAnc) (anc tsTmpAnc) z =
      Function.update z (anc tsTmpAnc) (z e_ts && z (anc tsNzAnc)) := by
    funext w
    rw [Node.tofFun_apply _ _ _ he_tmp hnz_tmp, htmp, Bool.false_xor]
    by_cases hw : w = anc tsTmpAnc
    · subst hw; simp
    · simp [hw, Function.update_of_ne hw]
  rw [step1]
  set z1 := Function.update z (anc tsTmpAnc) (z e_ts && z (anc tsNzAnc)) with hz1
  have step2 : tofFun (anc tsTmpAnc) (anc tsZTailAnc) (ts 0) z1 =
      condX (z e_ts && z (anc tsNzAnc) && z (anc tsZTailAnc)) (ts 0) z1 := by
    funext w
    rw [Node.tofFun_apply _ _ _ htmp_t0 hzt_t0]
    have h1 : z1 (anc tsTmpAnc) = (z e_ts && z (anc tsNzAnc)) := by simp [hz1]
    have h2 : z1 (anc tsZTailAnc) = z (anc tsZTailAnc) := by
      simp [hz1, Function.update_of_ne (Ne.symm htmp_zt)]
    rw [h1, h2]
    by_cases hw : w = ts 0
    · subst hw; cases (z e_ts && z (anc tsNzAnc) && z (anc tsZTailAnc)) <;> simp [condX, xFun]
    · cases (z e_ts && z (anc tsNzAnc) && z (anc tsZTailAnc)) <;>
        simp [hw, condX, xFun, Function.update_of_ne hw]
  rw [step2]
  funext w
  rw [Node.tofFun_apply _ _ _ he_tmp hnz_tmp]
  have hce : condX (z e_ts && z (anc tsNzAnc) && z (anc tsZTailAnc)) (ts 0) z1 e_ts = z e_ts := by
    cases (z e_ts && z (anc tsNzAnc) && z (anc tsZTailAnc)) <;>
      simp [condX, xFun, hz1, Function.update_of_ne he_t0, Function.update_of_ne he_tmp]
  have hcnz : condX (z e_ts && z (anc tsNzAnc) && z (anc tsZTailAnc)) (ts 0) z1 (anc tsNzAnc) =
      z (anc tsNzAnc) := by
    cases (z e_ts && z (anc tsNzAnc) && z (anc tsZTailAnc)) <;>
      simp [condX, xFun, hz1, Function.update_of_ne hnz_t0, Function.update_of_ne hnz_tmp]
  have hctmp : condX (z e_ts && z (anc tsNzAnc) && z (anc tsZTailAnc)) (ts 0) z1 (anc tsTmpAnc) =
      (z e_ts && z (anc tsNzAnc)) := by
    cases (z e_ts && z (anc tsNzAnc) && z (anc tsZTailAnc)) <;>
      simp [condX, xFun, hz1, Function.update_of_ne htmp_t0]
  by_cases hw : w = anc tsTmpAnc
  · subst hw
    rw [if_pos rfl, hce, hcnz, hctmp, Bool.xor_self]
    cases (z e_ts && z (anc tsNzAnc) && z (anc tsZTailAnc)) <;>
      simp [condX, xFun, Function.update_of_ne htmp_t0, htmp]
  · rw [if_neg hw]
    by_cases hw0 : w = ts 0 <;>
      cases (z e_ts && z (anc tsNzAnc) && z (anc tsZTailAnc)) <;>
      simp [condX, xFun, hz1, Function.update_apply, hw, hw0, Ne.symm htmp_t0]

/-- **Exact basis map of `tsSwapElem`** on clean ancillas. -/
theorem listFn_tsSwapElem {t : Fin h → Bool} {e_ts : ι} {ts : Fin (h + 1) → ι}
    {sig : W → ι} {anc : TsAnc h (Fintype.card W) → ι} (hW : TsDisj e_ts ts sig anc)
    (z : Bits ι) (hanc : ∀ a, z (anc a) = false) :
    Circ.listFn (tsSwapElem t e_ts ts sig anc) z = tsSwapLocalFn t e_ts ts sig z := by
  unfold tsSwapElem
  simp only [Circ.listFn_append, Function.comp_apply]
  set z1 := Circ.listFn (fanout t ts) z with hz1
  have hz1_anc : ∀ a, z1 (anc a) = false := fun a => by
    rw [hz1, listFn_fanout_other t hW.inj_ts z (fun i heq => hW.ts_ne_anc i.succ a heq), hanc a]
  have hz1_e : z1 e_ts = z e_ts := by
    rw [hz1]
    exact listFn_fanout_other t hW.inj_ts z (fun i heq => (hW.e_ne_ts i.succ) heq.symm)
  have hz1_sig : z1 ∘ sig = z ∘ sig := by
    funext w
    rw [Function.comp_apply, hz1]
    exact listFn_fanout_other t hW.inj_ts z (fun i heq => hW.ts_ne_sig i.succ w heq)
  set z3 := Circ.listFn (tsSwapCompute ts sig anc) z1 with hz3
  have hz3_eval : z3 = Function.update
      (Function.update z1 (anc tsNzAnc) (!decide (z ∘ sig = Logical.zb)))
      (anc tsZTailAnc) (decide (∀ i : Fin h, z1 (ts i.succ) = false)) := by
    rw [hz3]
    unfold tsSwapCompute
    simp only [Circ.listFn_append, Circ.listFn_cons, Circ.listFn_nil, Function.comp_apply, id]
    rw [listFn_ztSig_clean hW z1 (fun a => hz1_anc (.inl a)), hz1_sig]
    have hx : (Gate.x (anc tsNzAnc)).fn
        (Function.update z1 (anc tsNzAnc) (decide (z ∘ sig = Logical.zb))) =
        Function.update z1 (anc tsNzAnc) (!decide (z ∘ sig = Logical.zb)) := by
      simp [Gate.fn, xFun, Function.update_idem]
    rw [hx, listFn_ztTail_clean hW _ (fun a => by
      rw [Function.update_of_ne (fun heq => by have := hW.inj_anc heq; simp [tsNzAnc] at this)]
      exact hz1_anc (.inr (.inl a)))]
    congr 2
    apply propext
    constructor
    · intro H i; have hi := H i; rwa [Function.update_of_ne (hW.ts_ne_anc i.succ tsNzAnc)] at hi
    · intro H i; rw [Function.update_of_ne (hW.ts_ne_anc i.succ tsNzAnc)]; exact H i
  have htmp : z3 (anc tsTmpAnc) = false := by
    rw [hz3_eval,
      Function.update_of_ne (fun heq => by have := hW.inj_anc heq; simp [tsTmpAnc, tsZTailAnc] at this),
      Function.update_of_ne (fun heq => by have := hW.inj_anc heq; simp [tsTmpAnc, tsNzAnc] at this),
      hz1_anc tsTmpAnc]
  have hfire : (z3 e_ts && z3 (anc tsNzAnc) && z3 (anc tsZTailAnc)) =
      (z e_ts && !decide (z ∘ sig = Logical.zb) &&
        decide (∀ i : Fin h, z1 (ts i.succ) = false)) := by
    rw [hz3_eval,
      Function.update_of_ne (hW.e_ne_anc tsZTailAnc),
      Function.update_of_ne (hW.e_ne_anc tsNzAnc), hz1_e,
      Function.update_of_ne (fun heq => by have := hW.inj_anc heq; simp [tsNzAnc, tsZTailAnc] at this),
      Function.update_self, Function.update_self]
  rw [listFn_tsSwapMid hW z3 htmp, hfire,
    listFn_condX_comm' (tsSwapCompute_frame_not_zero hW).reverse (fun h => h rfl),
    hz3, Circ.listFn_reverse_apply]
  set fire := (z e_ts && !decide (z ∘ sig = Logical.zb) &&
    decide (∀ i : Fin h, z1 (ts i.succ) = false)) with hfire_def
  by_cases hf : fire = true
  · rw [hf]
    have hf' : z e_ts = true ∧ z ∘ sig ≠ Logical.zb ∧ (∀ i : Fin h, z1 (ts i.succ) = false) := by
      simp only [hfire_def, Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not,
        decide_eq_true_eq] at hf
      exact ⟨hf.1.1, hf.1.2, hf.2⟩
    have hts_case := (fanout_tail_zero_iff t hW.inj_ts z).1 hf'.2.2
    rw [condX, if_pos rfl, listFn_fanout_reverse t hW.inj_ts]
    unfold tsSwapLocalFn tsSwapPureFn
    rw [if_pos hf'.1, if_pos (by simp [hf'.2.1])]
    rcases hts_case with h0 | hk
    · rw [if_pos h0]
      funext v
      by_cases hv : ∃ k : Fin (h + 1), ts k = v
      · obtain ⟨k, rfl⟩ := hv
        rw [regSet_apply_image hW.inj_ts]
        refine Fin.cases ?_ (fun i => ?_) k
        · rw [listFn_fanout_zero t hW.inj_ts, xFun_self, hz1, listFn_fanout_zero t hW.inj_ts]
          have : z (ts 0) = false := congrFun h0 0
          simp [this, Prog.kap]
        · rw [listFn_fanout_succ t hW.inj_ts, xFun_self]
          have hne : ts i.succ ≠ ts 0 := fun heq => Fin.succ_ne_zero i (hW.inj_ts heq)
          rw [show xFun (ts 0) z1 (ts i.succ) = z1 (ts i.succ) from Function.update_of_ne hne _ _,
            hf'.2.2 i, hz1, listFn_fanout_zero t hW.inj_ts]
          have : z (ts 0) = false := congrFun h0 0
          simp [this, Prog.kap]
      · push_neg at hv
        rw [regSet_apply_of_not_mem _ _ _ (by rintro ⟨k, hk⟩; exact hv k hk),
          listFn_fanout_other t hW.inj_ts _ (fun i => hv i.succ),
          show xFun (ts 0) z1 v = z1 v from Function.update_of_ne (Ne.symm (hv 0)) _ _,
          hz1, listFn_fanout_other t hW.inj_ts _ (fun i => hv i.succ)]
    · have hne0 : z ∘ ts ≠ Logical.zb := by rw [hk]; exact Prog.kap_ne_zb t
      rw [if_neg hne0, if_pos hk]
      funext v
      by_cases hv : ∃ k : Fin (h + 1), ts k = v
      · obtain ⟨k, rfl⟩ := hv
        rw [regSet_apply_image hW.inj_ts]
        refine Fin.cases ?_ (fun i => ?_) k
        · rw [listFn_fanout_zero t hW.inj_ts, xFun_self, hz1, listFn_fanout_zero t hW.inj_ts]
          have : z (ts 0) = true := by simpa [Prog.kap] using congrFun hk 0
          simp [this, Logical.zb]
        · rw [listFn_fanout_succ t hW.inj_ts, xFun_self]
          have hne : ts i.succ ≠ ts 0 := fun heq => Fin.succ_ne_zero i (hW.inj_ts heq)
          rw [show xFun (ts 0) z1 (ts i.succ) = z1 (ts i.succ) from Function.update_of_ne hne _ _,
            hf'.2.2 i, hz1, listFn_fanout_zero t hW.inj_ts]
          have : z (ts 0) = true := by simpa [Prog.kap] using congrFun hk 0
          simp [this, Logical.zb]
      · push_neg at hv
        rw [regSet_apply_of_not_mem _ _ _ (by rintro ⟨k, hk⟩; exact hv k hk),
          listFn_fanout_other t hW.inj_ts _ (fun i => hv i.succ),
          show xFun (ts 0) z1 v = z1 v from Function.update_of_ne (Ne.symm (hv 0)) _ _,
          hz1, listFn_fanout_other t hW.inj_ts _ (fun i => hv i.succ)]
  · simp only [Bool.not_eq_true] at hf
    rw [hf, condX, if_neg Bool.false_ne_true, hz1, Circ.listFn_reverse_apply]
    unfold tsSwapLocalFn tsSwapPureFn
    by_cases he : z e_ts = true
    · rw [if_pos he]
      by_cases hsig : (!decide (z ∘ sig = Logical.zb)) = true
      · rw [if_pos hsig]
        have hntail : ¬(∀ i : Fin h, z1 (ts i.succ) = false) := by
          intro H
          have : fire = true := by simp [hfire_def, he, hsig, H]
          rw [hf] at this; cases this
        have hneither := mt (fanout_tail_zero_iff t hW.inj_ts z).2 hntail
        push_neg at hneither
        rw [if_neg hneither.1, if_neg hneither.2]
      · rw [if_neg hsig]
    · rw [if_neg he]

/-- **Operator identity of `tsSwapElem`** on any ambient matrix `E` supported on clean ancillas. -/
theorem listOp_tsSwapElem_mul {t : Fin h → Bool} {e_ts : ι} {ts : Fin (h + 1) → ι}
    {sig : W → ι} {anc : TsAnc h (Fintype.card W) → ι} (hW : TsDisj e_ts ts sig anc)
    {K : Type*} (E : Matrix (Bits ι) K ℂ)
    (hE : ∀ z k, E z k ≠ 0 → ∀ a, z (anc a) = false) :
    Circ.listOp (tsSwapElem t e_ts ts sig anc) * E =
      mono (tsSwapLocalFn t e_ts ts sig) (fun _ => 1) * E := by
  rw [Circ.listOp_classical _ (tsSwapElem_classical t e_ts ts sig anc)]
  exact mono_mul_eq_of_supp E hE (fun z hz => listFn_tsSwapElem hW z hz)

/-- For any condition `P : Bits ι → Bool`, conditioning `tsSwapPureFn` on `P` matches
`Logical.tsSwap (Prog.kap t)` placed by `Sum.elim ts (Sum.elim sig dat)` in `Colour.blk` form. -/
lemma mono_cond_tsSwapPureFn_eq_blk {D : Type} [Fintype D] [DecidableEq D]
    (P : Bits ι → Bool) (t : Fin h → Bool) {ts : Fin (h + 1) → ι} {sig : W → ι} {dat : D → ι}
    (hφ : Function.Injective (Sum.elim ts (Sum.elim sig dat) : ZT (h + 1) W D → ι)) :
    (mono (fun z => if P z then tsSwapPureFn t ts sig z else z) (fun _ => 1) : Op ι) =
      Colour.blk (Sum.elim ts (Sum.elim sig dat))
        (fun z => if P z then Logical.tsSwap (Prog.kap t) else 1) := by
  set φ : ZT (h + 1) W D → ι := Sum.elim ts (Sum.elim sig dat) with hφ_def
  have hts : Function.Injective ts := fun a b hab =>
    Sum.inl_injective (hφ (show φ (.inl a) = φ (.inl b) from hab))
  have h1 : ∀ z, Function.extend φ (Logical.tsSwapFn (Prog.kap t) (z ∘ φ)) z =
      tsSwapPureFn t ts sig z := by
    intro z
    unfold Logical.tsSwapFn tsSwapPureFn
    have hsig : (z ∘ φ) ∘ Sum.inr ∘ Sum.inl = z ∘ sig := rfl
    have hts_c : (z ∘ φ) ∘ Sum.inl = z ∘ ts := rfl
    rw [hsig, hts_c]
    by_cases hw : z ∘ sig = Logical.zb
    · simp [hw, extend_comp_self hφ]
    · simp only [hw, if_false, decide_false, Bool.not_false, if_true]
      by_cases h0 : z ∘ ts = Logical.zb
      · rw [if_pos h0, if_pos h0]
        funext v
        by_cases hv : ∃ x, φ x = v
        · obtain ⟨x, rfl⟩ := hv
          rw [hφ.extend_apply]
          rcases x with k | (w | d)
          · simp [φ, regSet_apply_image hts]
          · simp only [Sum.elim_inr, Function.comp_apply, φ]
            rw [regSet_apply_of_not_mem _ _ _
              (by rintro ⟨k, hk⟩; exact absurd (hφ (show φ (.inl k) = φ (.inr (.inl w)) from hk)) (by simp))]
          · simp only [Sum.elim_inr, Function.comp_apply, φ]
            rw [regSet_apply_of_not_mem _ _ _
              (by rintro ⟨k, hk⟩; exact absurd (hφ (show φ (.inl k) = φ (.inr (.inr d)) from hk)) (by simp))]
        · rw [Function.extend_apply' _ _ _ hv,
            regSet_apply_of_not_mem _ _ _ (by rintro ⟨k, hk⟩; exact hv ⟨.inl k, hk⟩)]
      · rw [if_neg h0, if_neg h0]
        by_cases hk : z ∘ ts = Prog.kap t
        · rw [if_pos hk, if_pos hk]
          funext v
          by_cases hv : ∃ x, φ x = v
          · obtain ⟨x, rfl⟩ := hv
            rw [hφ.extend_apply]
            rcases x with k | (w | d)
            · simp [φ, regSet_apply_image hts]
            · simp only [Sum.elim_inr, Function.comp_apply, φ]
              rw [regSet_apply_of_not_mem _ _ _
                (by rintro ⟨k, hk'⟩; exact absurd (hφ (show φ (.inl k) = φ (.inr (.inl w)) from hk')) (by simp))]
            · simp only [Sum.elim_inr, Function.comp_apply, φ]
              rw [regSet_apply_of_not_mem _ _ _
                (by rintro ⟨k, hk'⟩; exact absurd (hφ (show φ (.inl k) = φ (.inr (.inr d)) from hk')) (by simp))]
          · rw [Function.extend_apply' _ _ _ hv,
              regSet_apply_of_not_mem _ _ _ (by rintro ⟨k, hk'⟩; exact hv ⟨.inl k, hk'⟩)]
        · rw [if_neg hk, if_neg hk, extend_comp_self hφ]
  ext z' z
  rw [mono_apply, Colour.blk_apply]
  by_cases hP : P z = true
  · rw [if_pos hP, if_pos hP, ← h1 z, Logical.tsSwap, mono_apply]
    by_cases hag : AgreeOff φ z' z
    · rw [if_pos hag]
      have hiff : z' = Function.extend φ (Logical.tsSwapFn (Prog.kap t) (z ∘ φ)) z ↔
          z' ∘ φ = Logical.tsSwapFn (Prog.kap t) (z ∘ φ) := by
        rw [eq_extend_iff hφ]
        exact ⟨fun h => h.1.symm, fun h => ⟨h.symm, hag⟩⟩
      by_cases h2 : z' = Function.extend φ (Logical.tsSwapFn (Prog.kap t) (z ∘ φ)) z
      · rw [if_pos h2, if_pos (hiff.1 h2)]
      · rw [if_neg h2, if_neg (fun h3 => h2 (hiff.2 h3))]
    · rw [if_neg hag, if_neg]
      intro h2
      exact hag ((eq_extend_iff hφ _ _ _).1 h2).2
  · rw [if_neg hP, if_neg hP, Matrix.one_apply]
    by_cases hag : AgreeOff φ z' z
    · rw [if_pos hag]
      have hiff : z' = z ↔ z' ∘ φ = z ∘ φ :=
        ⟨fun h => by rw [h], fun h => by
          rw [(agreeOff_iff_eq_extend hφ z' z).1 hag, h, extend_comp_self hφ]⟩
      by_cases h2 : z' = z
      · rw [if_pos h2, if_pos (hiff.1 h2)]
      · rw [if_neg h2, if_neg (fun h3 => h2 (hiff.2 h3))]
    · rw [if_neg hag, if_neg]
      intro h2; exact hag (h2 ▸ AgreeOff.refl φ z)

/-- **Operator identity matching `Logical.tsSwap (Prog.kap t)`** on `ZT (h + 1) W D`. -/
theorem listOp_tsSwapElem_mul_tsSwap {D : Type} [Fintype D] [DecidableEq D]
    {t : Fin h → Bool} {e_ts : ι} {ts : Fin (h + 1) → ι} {sig : W → ι} {dat : D → ι}
    {anc : TsAnc h (Fintype.card W) → ι} (hW : TsDisj e_ts ts sig anc)
    (hφ : Function.Injective (Sum.elim ts (Sum.elim sig dat) : ZT (h + 1) W D → ι))
    {K : Type*} (E : Matrix (Bits ι) K ℂ)
    (hE : ∀ z k, E z k ≠ 0 → ∀ a, z (anc a) = false) :
    Circ.listOp (tsSwapElem t e_ts ts sig anc) * E =
      Colour.blk (Sum.elim ts (Sum.elim sig dat))
        (fun z => if z e_ts then Logical.tsSwap (Prog.kap t) else 1) * E := by
  rw [listOp_tsSwapElem_mul hW E hE]
  exact congrArg (· * E) (mono_cond_tsSwapPureFn_eq_blk (fun z => z e_ts) t hφ)

/-- Exact Toffoli count of `tsSwapElem`: `4 * (h + |W|) + 11`. -/
lemma tof_tsSwapElem_eq (t : Fin h → Bool) (e_ts : ι) (ts : Fin (h + 1) → ι)
    (sig : W → ι) (anc : TsAnc h (Fintype.card W) → ι) :
    ((tsSwapElem t e_ts ts sig anc).map Gate.tof).sum = 4 * (h + Fintype.card W) + 11 := by
  have hS : ((ztSig sig anc).map Gate.tof).sum = 2 * Fintype.card W + 2 := by
    unfold ztSig
    rw [List.map_map]
    have e : Gate.tof ∘ Gate.map (ztSigMap sig anc) = Gate.tof := funext fun g => Gate.tof_map _ g
    rw [e, tof_zt, sigList, Finset.length_toList, Finset.card_univ]
  have hT : ((ztTail ts anc).map Gate.tof).sum = 2 * h + 2 := by
    unfold ztTail
    rw [List.map_map]
    have e : Gate.tof ∘ Gate.map (ztTailMap ts anc) = Gate.tof := funext fun g => Gate.tof_map _ g
    rw [e, tof_zt, List.length_finRange]
  have hC : ((tsSwapCompute ts sig anc).map Gate.tof).sum = 2 * (h + Fintype.card W) + 4 := by
    simp only [tsSwapCompute, List.map_append, List.sum_append, List.map_cons, List.map_nil,
      List.sum_cons, List.sum_nil, Gate.tof, hS, hT]
    omega
  have hM : ((tsSwapMid e_ts ts anc).map Gate.tof).sum = 3 := by
    simp [tsSwapMid, Gate.tof]
  simp only [tsSwapElem, List.map_append, List.sum_append, List.map_reverse, List.sum_reverse,
    tof_fanout, hC, hM]
  omega

/-- Linear Toffoli bound of `tsSwapElem`: `≤ 8 * (h + |W|) + 20`. -/
theorem tof_tsSwapElem_le (t : Fin h → Bool) (e_ts : ι) (ts : Fin (h + 1) → ι)
    (sig : W → ι) (anc : TsAnc h (Fintype.card W) → ι) :
    ((tsSwapElem t e_ts ts sig anc).map Gate.tof).sum ≤ 8 * (h + Fintype.card W) + 20 := by
  rw [tof_tsSwapElem_eq]; omega

/-- Tight linear gate-count bound of `tsSwapElem`: `≤ 10 * h + 8 * |W| + 33`. -/
lemma length_tsSwapElem_tight (t : Fin h → Bool) (e_ts : ι) (ts : Fin (h + 1) → ι)
    (sig : W → ι) (anc : TsAnc h (Fintype.card W) → ι) :
    (tsSwapElem t e_ts ts sig anc).length ≤ 10 * h + 8 * Fintype.card W + 33 := by
  have hS : (ztSig sig anc).length ≤ 4 * Fintype.card W + 7 := by
    unfold ztSig
    rw [List.length_map]
    have := Node.length_zt_le (sigList W)
    rwa [sigList, Finset.length_toList, Finset.card_univ] at this
  have hT : (ztTail ts anc).length ≤ 4 * h + 7 := by
    unfold ztTail
    rw [List.length_map]
    have := Node.length_zt_le (List.finRange h)
    rwa [List.length_finRange] at this
  have hF := length_fanout_le t ts
  simp only [tsSwapElem, tsSwapCompute, tsSwapMid, List.length_append, List.length_reverse,
    List.length_cons, List.length_nil]
  omega

/-- Linear gate-count bound of `tsSwapElem`: `≤ 48 * (h + |W|) + 80`. -/
theorem length_tsSwapElem_le (t : Fin h → Bool) (e_ts : ι) (ts : Fin (h + 1) → ι)
    (sig : W → ι) (anc : TsAnc h (Fintype.card W) → ι) :
    (tsSwapElem t e_ts ts sig anc).length ≤ 48 * (h + Fintype.card W) + 80 := by
  have := length_tsSwapElem_tight t e_ts ts sig anc
  omega

end TsSwapDef

end TsSwapElem

/-! ### `timeSlotG`: wrapping an arbitrary elementary circuit `cMid` with pre/post `tsSwapElem` -/

section TimeSlot

variable {ι : Type} [Fintype ι] [DecidableEq ι]
variable {h : ℕ} {W D : Type} [Fintype W] [DecidableEq W] [Fintype D] [DecidableEq D]

/-- Wire disjointness specification for `timeSlotG`. -/
structure TimeSlotDisj (adj en eAnc : ι) (ts : Fin (h + 1) → ι) (sig : W → ι) (dat : D → ι)
    (anc : TsAnc h (Fintype.card W) → ι) : Prop where
  adj_ne_en : adj ≠ en
  adj_ne_eAnc : adj ≠ eAnc
  en_ne_eAnc : en ≠ eAnc
  inj_φ : Function.Injective (Sum.elim ts (Sum.elim sig dat) : ZT (h + 1) W D → ι)
  inj_anc : Function.Injective anc
  adj_ne_φ : ∀ x, adj ≠ Sum.elim ts (Sum.elim sig dat) x
  en_ne_φ : ∀ x, en ≠ Sum.elim ts (Sum.elim sig dat) x
  eAnc_ne_φ : ∀ x, eAnc ≠ Sum.elim ts (Sum.elim sig dat) x
  adj_ne_anc : ∀ a, adj ≠ anc a
  en_ne_anc : ∀ a, en ≠ anc a
  eAnc_ne_anc : ∀ a, eAnc ≠ anc a
  φ_ne_anc : ∀ x a, Sum.elim ts (Sum.elim sig dat) x ≠ anc a

lemma TimeSlotDisj.toTsDisj {adj en eAnc : ι} {ts : Fin (h + 1) → ι} {sig : W → ι}
    {dat : D → ι} {anc : TsAnc h (Fintype.card W) → ι}
    (hT : TimeSlotDisj adj en eAnc ts sig dat anc) :
    TsDisj eAnc ts sig anc where
  inj_ts := fun a b hab => Sum.inl_injective (hT.inj_φ hab)
  inj_sig := fun a b hab => Sum.inl_injective (Sum.inr_injective (hT.inj_φ hab))
  inj_anc := hT.inj_anc
  e_ne_ts := fun k => hT.eAnc_ne_φ (.inl k)
  e_ne_sig := fun w => hT.eAnc_ne_φ (.inr (.inl w))
  e_ne_anc := hT.eAnc_ne_anc
  ts_ne_sig := fun k w heq =>
    absurd (hT.inj_φ (show (Sum.elim ts (Sum.elim sig dat) : ZT (h + 1) W D → ι) (.inl k) =
      Sum.elim ts (Sum.elim sig dat) (.inr (.inl w)) from heq)) (by simp)
  ts_ne_anc := fun k a => hT.φ_ne_anc (.inl k) a
  sig_ne_anc := fun w a => hT.φ_ne_anc (.inr (.inl w)) a

/-- Pre-`cMid` gates: compute `eAnc := en ∧ adj`, run `tsSwapElem tAdj`, uncompute `eAnc`.
Neither `adj` nor `en` is a target of any gate. -/
noncomputable def preTsGates (adj en eAnc : ι) (tAdj : Fin h → Bool)
    (ts : Fin (h + 1) → ι) (sig : W → ι) (anc : TsAnc h (Fintype.card W) → ι) : List (Gate ι) :=
  [Gate.toffoli en adj eAnc] ++ tsSwapElem tAdj eAnc ts sig anc ++ [Gate.toffoli en adj eAnc]

/-- Post-`cMid` gates: compute `eAnc := en ∧ ¬adj = en ⊕ (en ∧ adj)`, run `tsSwapElem tFwd`,
uncompute `eAnc`. Neither `adj` nor `en` is a target of any gate. -/
noncomputable def postTsGates (adj en eAnc : ι) (tFwd : Fin h → Bool)
    (ts : Fin (h + 1) → ι) (sig : W → ι) (anc : TsAnc h (Fintype.card W) → ι) : List (Gate ι) :=
  [Gate.cnot en eAnc, Gate.toffoli en adj eAnc] ++
    tsSwapElem tFwd eAnc ts sig anc ++
    [Gate.toffoli en adj eAnc, Gate.cnot en eAnc]

/-- **Elementary time-slot wrapper**: wraps any `cMid : Circ ι` with pre-(`en ∧ adj`) and
post-(`en ∧ ¬adj`) linear-cost elementary timestamp transpositions. -/
noncomputable def timeSlotG (adj en eAnc : ι) (cA : Bool → Fin h → Bool)
    (ts : Fin (h + 1) → ι) (sig : W → ι) (anc : TsAnc h (Fintype.card W) → ι)
    (cMid : Circ ι) : Circ ι :=
  ((Circ.ofList (preTsGates adj en eAnc (cA true) ts sig anc)).seq cMid).seq
    (Circ.ofList (postTsGates adj en eAnc (cA false) ts sig anc))

/-- Pre-`cMid` logical timestamp transposition operator on `ZT (h + 1) W D`. -/
noncomputable def preTsOp (adj en : ι) (cA : Bool → Fin h → Bool)
    (ts : Fin (h + 1) → ι) (sig : W → ι) (dat : D → ι) : Op ι :=
  Colour.blk (Sum.elim ts (Sum.elim sig dat) : ZT (h + 1) W D → ι)
    (fun z => if z en && z adj then Logical.tsSwap (Prog.kap (cA (z adj))) else 1)

/-- Post-`cMid` logical timestamp transposition operator on `ZT (h + 1) W D`. -/
noncomputable def postTsOp (adj en : ι) (cA : Bool → Fin h → Bool)
    (ts : Fin (h + 1) → ι) (sig : W → ι) (dat : D → ι) : Op ι :=
  Colour.blk (Sum.elim ts (Sum.elim sig dat) : ZT (h + 1) W D → ι)
    (fun z => if z en && !z adj then Logical.tsSwap (Prog.kap (cA (z adj))) else 1)

/-- Middle system operator `onSys (execOp (B z) (z adj) (z en))` lifted onto `ZT (h + 1) W D`. -/
noncomputable def midSysOp (adj en : ι) (B : Bits ι → Op (W ⊕ D))
    (ts : Fin (h + 1) → ι) (sig : W → ι) (dat : D → ι) : Op ι :=
  Colour.blk (Sum.elim ts (Sum.elim sig dat) : ZT (h + 1) W D → ι)
    (fun z => Logical.onSys (execOp (B z) (z adj) (z en)))

/-- Full time-slot operator `Node.stepEG (kap (cA (z adj))) (B z) (z adj) (z en)`. -/
noncomputable def stepOpG (adj en : ι) (cA : Bool → Fin h → Bool) (B : Bits ι → Op (W ⊕ D))
    (ts : Fin (h + 1) → ι) (sig : W → ι) (dat : D → ι) : Op ι :=
  Colour.blk (Sum.elim ts (Sum.elim sig dat) : ZT (h + 1) W D → ι)
    (fun z => Node.stepEG (Prog.kap (cA (z adj))) (B z) (z adj) (z en))

lemma midSysOp_eq_blk_sys {adj en : ι} (B : Bits ι → Op (W ⊕ D))
    {ts : Fin (h + 1) → ι} {sig : W → ι} {dat : D → ι}
    (hφ : Function.Injective (Sum.elim ts (Sum.elim sig dat) : ZT (h + 1) W D → ι)) :
    midSysOp adj en B ts sig dat =
      Colour.blk (Sum.elim sig dat) (fun z => execOp (B z) (z adj) (z en)) := by
  unfold midSysOp
  have e : (Sum.elim sig dat : W ⊕ D → ι) =
      (Sum.elim ts (Sum.elim sig dat) : ZT (h + 1) W D → ι) ∘ Sum.inr := rfl
  conv_rhs => rw [e]
  rw [blk_comp_eq_liftOp hφ Sum.inr_injective]
  simp only [Node.onSys_eq]

lemma preTsOp_eq_mono (adj en : ι) (cA : Bool → Fin h → Bool)
    {ts : Fin (h + 1) → ι} {sig : W → ι} {dat : D → ι}
    (hφ : Function.Injective (Sum.elim ts (Sum.elim sig dat) : ZT (h + 1) W D → ι)) :
    preTsOp adj en cA ts sig dat =
      mono (fun z => if z en && z adj then tsSwapPureFn (cA true) ts sig z else z) (fun _ => 1) := by
  rw [mono_cond_tsSwapPureFn_eq_blk (fun z => z en && z adj) (cA true) hφ]
  unfold preTsOp
  congr 1
  funext z
  by_cases hcond : (z en && z adj) = true
  · have hadj : z adj = true := by simp only [Bool.and_eq_true] at hcond; exact hcond.2
    rw [if_pos hcond, if_pos hcond, hadj]
  · rw [if_neg hcond, if_neg hcond]

lemma postTsOp_eq_mono (adj en : ι) (cA : Bool → Fin h → Bool)
    {ts : Fin (h + 1) → ι} {sig : W → ι} {dat : D → ι}
    (hφ : Function.Injective (Sum.elim ts (Sum.elim sig dat) : ZT (h + 1) W D → ι)) :
    postTsOp adj en cA ts sig dat =
      mono (fun z => if z en && !z adj then tsSwapPureFn (cA false) ts sig z else z)
        (fun _ => 1) := by
  rw [mono_cond_tsSwapPureFn_eq_blk (fun z => z en && !z adj) (cA false) hφ]
  unfold postTsOp
  congr 1
  funext z
  by_cases hcond : (z en && !z adj) = true
  · have hadj : z adj = false := by simp only [Bool.and_eq_true, Bool.not_eq_true'] at hcond; exact hcond.2
    rw [if_pos hcond, if_pos hcond, hadj]
  · rw [if_neg hcond, if_neg hcond]

/-- `preTsOp` modifies only timestamp wires `ts`. -/
lemma preTsOp_pres_off_ts (adj en : ι) (cA : Bool → Fin h → Bool)
    {ts : Fin (h + 1) → ι} {sig : W → ι} {dat : D → ι}
    (hφ : Function.Injective (Sum.elim ts (Sum.elim sig dat) : ZT (h + 1) W D → ι))
    {z' z : Bits ι} (hne : preTsOp adj en cA ts sig dat z' z ≠ 0)
    {v : ι} (hv : ∀ k : Fin (h + 1), ts k ≠ v) : z' v = z v := by
  rw [preTsOp_eq_mono adj en cA hφ, mono_apply] at hne
  by_cases hcond : (z en && z adj) = true
  · rw [if_pos hcond] at hne
    by_cases hz : z' = tsSwapPureFn (cA true) ts sig z
    · rw [hz]; exact tsSwapPureFn_apply_of_not_ts (cA true) ts sig z hv
    · rw [if_neg hz] at hne; exact absurd rfl hne
  · rw [if_neg hcond] at hne
    by_cases hz : z' = z
    · rw [hz]
    · rw [if_neg hz] at hne; exact absurd rfl hne

lemma preTsGates_classical (adj en eAnc : ι) (tAdj : Fin h → Bool)
    (ts : Fin (h + 1) → ι) (sig : W → ι) (anc : TsAnc h (Fintype.card W) → ι) :
    ∀ g ∈ preTsGates adj en eAnc tAdj ts sig anc, Circ.Classical g := by
  intro g hg
  simp only [preTsGates, List.mem_append, List.mem_singleton] at hg
  rcases hg with (rfl | hg) | rfl
  · trivial
  · exact tsSwapElem_classical tAdj eAnc ts sig anc g hg
  · trivial

lemma postTsGates_classical (adj en eAnc : ι) (tFwd : Fin h → Bool)
    (ts : Fin (h + 1) → ι) (sig : W → ι) (anc : TsAnc h (Fintype.card W) → ι) :
    ∀ g ∈ postTsGates adj en eAnc tFwd ts sig anc, Circ.Classical g := by
  intro g hg
  simp only [postTsGates, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with ((rfl | rfl) | hg) | (rfl | rfl)
  · trivial
  · trivial
  · exact tsSwapElem_classical tFwd eAnc ts sig anc g hg
  · trivial
  · trivial

lemma preTsGates_elem {adj en eAnc : ι} {tAdj : Fin h → Bool}
    {ts : Fin (h + 1) → ι} {sig : W → ι} {dat : D → ι}
    {anc : TsAnc h (Fintype.card W) → ι} (hT : TimeSlotDisj adj en eAnc ts sig dat anc) :
    ∀ g ∈ preTsGates adj en eAnc tAdj ts sig anc, g.Elem := by
  intro g hg
  simp only [preTsGates, List.mem_append, List.mem_singleton] at hg
  rcases hg with (rfl | hg) | rfl
  · exact ⟨Ne.symm hT.adj_ne_en, hT.en_ne_eAnc, hT.adj_ne_eAnc⟩
  · exact tsSwapElem_elem hT.toTsDisj g hg
  · exact ⟨Ne.symm hT.adj_ne_en, hT.en_ne_eAnc, hT.adj_ne_eAnc⟩

lemma postTsGates_elem {adj en eAnc : ι} {tFwd : Fin h → Bool}
    {ts : Fin (h + 1) → ι} {sig : W → ι} {dat : D → ι}
    {anc : TsAnc h (Fintype.card W) → ι} (hT : TimeSlotDisj adj en eAnc ts sig dat anc) :
    ∀ g ∈ postTsGates adj en eAnc tFwd ts sig anc, g.Elem := by
  intro g hg
  simp only [postTsGates, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with ((rfl | rfl) | hg) | (rfl | rfl)
  · exact hT.en_ne_eAnc
  · exact ⟨Ne.symm hT.adj_ne_en, hT.en_ne_eAnc, hT.adj_ne_eAnc⟩
  · exact tsSwapElem_elem hT.toTsDisj g hg
  · exact ⟨Ne.symm hT.adj_ne_en, hT.en_ne_eAnc, hT.adj_ne_eAnc⟩
  · exact hT.en_ne_eAnc

lemma preTsGates_notTarget_adj {adj en eAnc : ι} {tAdj : Fin h → Bool}
    {ts : Fin (h + 1) → ι} {sig : W → ι} {dat : D → ι}
    {anc : TsAnc h (Fintype.card W) → ι} (hT : TimeSlotDisj adj en eAnc ts sig dat anc) :
    ∀ g ∈ preTsGates adj en eAnc tAdj ts sig anc, Gate.NotTarget adj g := by
  have hts := notTarget_of_frame (tsSwapElem_frame tAdj eAnc ts sig anc) (by
    rintro (he | ⟨k, hk⟩ | ⟨w, hw⟩ | ⟨a, ha⟩)
    · exact hT.adj_ne_eAnc he
    · exact hT.adj_ne_φ (.inl k) hk.symm
    · exact hT.adj_ne_φ (.inr (.inl w)) hw.symm
    · exact hT.adj_ne_anc a ha.symm)
  intro g hg
  simp only [preTsGates, List.mem_append, List.mem_singleton] at hg
  rcases hg with (rfl | hg) | rfl
  · exact Ne.symm hT.adj_ne_eAnc
  · exact hts g hg
  · exact Ne.symm hT.adj_ne_eAnc

lemma preTsGates_notTarget_en {adj en eAnc : ι} {tAdj : Fin h → Bool}
    {ts : Fin (h + 1) → ι} {sig : W → ι} {dat : D → ι}
    {anc : TsAnc h (Fintype.card W) → ι} (hT : TimeSlotDisj adj en eAnc ts sig dat anc) :
    ∀ g ∈ preTsGates adj en eAnc tAdj ts sig anc, Gate.NotTarget en g := by
  have hts := notTarget_of_frame (tsSwapElem_frame tAdj eAnc ts sig anc) (by
    rintro (he | ⟨k, hk⟩ | ⟨w, hw⟩ | ⟨a, ha⟩)
    · exact hT.en_ne_eAnc he
    · exact hT.en_ne_φ (.inl k) hk.symm
    · exact hT.en_ne_φ (.inr (.inl w)) hw.symm
    · exact hT.en_ne_anc a ha.symm)
  intro g hg
  simp only [preTsGates, List.mem_append, List.mem_singleton] at hg
  rcases hg with (rfl | hg) | rfl
  · exact Ne.symm hT.en_ne_eAnc
  · exact hts g hg
  · exact Ne.symm hT.en_ne_eAnc

lemma postTsGates_notTarget_adj {adj en eAnc : ι} {tFwd : Fin h → Bool}
    {ts : Fin (h + 1) → ι} {sig : W → ι} {dat : D → ι}
    {anc : TsAnc h (Fintype.card W) → ι} (hT : TimeSlotDisj adj en eAnc ts sig dat anc) :
    ∀ g ∈ postTsGates adj en eAnc tFwd ts sig anc, Gate.NotTarget adj g := by
  have hts := notTarget_of_frame (tsSwapElem_frame tFwd eAnc ts sig anc) (by
    rintro (he | ⟨k, hk⟩ | ⟨w, hw⟩ | ⟨a, ha⟩)
    · exact hT.adj_ne_eAnc he
    · exact hT.adj_ne_φ (.inl k) hk.symm
    · exact hT.adj_ne_φ (.inr (.inl w)) hw.symm
    · exact hT.adj_ne_anc a ha.symm)
  intro g hg
  simp only [postTsGates, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with ((rfl | rfl) | hg) | (rfl | rfl)
  · exact Ne.symm hT.adj_ne_eAnc
  · exact Ne.symm hT.adj_ne_eAnc
  · exact hts g hg
  · exact Ne.symm hT.adj_ne_eAnc
  · exact Ne.symm hT.adj_ne_eAnc

lemma postTsGates_notTarget_en {adj en eAnc : ι} {tFwd : Fin h → Bool}
    {ts : Fin (h + 1) → ι} {sig : W → ι} {dat : D → ι}
    {anc : TsAnc h (Fintype.card W) → ι} (hT : TimeSlotDisj adj en eAnc ts sig dat anc) :
    ∀ g ∈ postTsGates adj en eAnc tFwd ts sig anc, Gate.NotTarget en g := by
  have hts := notTarget_of_frame (tsSwapElem_frame tFwd eAnc ts sig anc) (by
    rintro (he | ⟨k, hk⟩ | ⟨w, hw⟩ | ⟨a, ha⟩)
    · exact hT.en_ne_eAnc he
    · exact hT.en_ne_φ (.inl k) hk.symm
    · exact hT.en_ne_φ (.inr (.inl w)) hw.symm
    · exact hT.en_ne_anc a ha.symm)
  intro g hg
  simp only [postTsGates, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with ((rfl | rfl) | hg) | (rfl | rfl)
  · exact Ne.symm hT.en_ne_eAnc
  · exact Ne.symm hT.en_ne_eAnc
  · exact hts g hg
  · exact Ne.symm hT.en_ne_eAnc
  · exact Ne.symm hT.en_ne_eAnc

lemma listFn_preTsGates {adj en eAnc : ι} {tAdj : Fin h → Bool}
    {ts : Fin (h + 1) → ι} {sig : W → ι} {dat : D → ι}
    {anc : TsAnc h (Fintype.card W) → ι} (hT : TimeSlotDisj adj en eAnc ts sig dat anc)
    (z : Bits ι) (he : z eAnc = false) (hanc : ∀ a, z (anc a) = false) :
    Circ.listFn (preTsGates adj en eAnc tAdj ts sig anc) z =
      if z en && z adj then tsSwapPureFn tAdj ts sig z else z := by
  unfold preTsGates
  simp only [Circ.listFn_append, Circ.listFn_cons, Circ.listFn_nil, Function.comp_apply, id, Gate.fn]
  have hstep1 : tofFun en adj eAnc z = Function.update z eAnc (z en && z adj) := by
    funext w
    rw [Node.tofFun_apply _ _ _ hT.en_ne_eAnc hT.adj_ne_eAnc, he, Bool.false_xor]
    by_cases hw : w = eAnc
    · subst hw; simp
    · simp [hw, Function.update_of_ne hw]
  rw [hstep1]
  set z1 := Function.update z eAnc (z en && z adj) with hz1
  have hz1_anc : ∀ a, z1 (anc a) = false := fun a => by
    rw [hz1, Function.update_of_ne (Ne.symm (hT.eAnc_ne_anc a)), hanc a]
  rw [listFn_tsSwapElem hT.toTsDisj z1 hz1_anc]
  set z2 := tsSwapLocalFn tAdj eAnc ts sig z1 with hz2
  have hz2_en : z2 en = z en := by
    rw [hz2]; unfold tsSwapLocalFn
    split_ifs
    · rw [tsSwapPureFn_apply_of_not_ts tAdj ts sig z1 (fun k hk => hT.en_ne_φ (.inl k) hk.symm),
        hz1, Function.update_of_ne hT.en_ne_eAnc]
    · rw [hz1, Function.update_of_ne hT.en_ne_eAnc]
  have hz2_adj : z2 adj = z adj := by
    rw [hz2]; unfold tsSwapLocalFn
    split_ifs
    · rw [tsSwapPureFn_apply_of_not_ts tAdj ts sig z1 (fun k hk => hT.adj_ne_φ (.inl k) hk.symm),
        hz1, Function.update_of_ne hT.adj_ne_eAnc]
    · rw [hz1, Function.update_of_ne hT.adj_ne_eAnc]
  have hz2_eAnc : z2 eAnc = (z en && z adj) := by
    rw [hz2]; unfold tsSwapLocalFn
    split_ifs
    · rw [tsSwapPureFn_apply_of_not_ts tAdj ts sig z1 (fun k hk => hT.eAnc_ne_φ (.inl k) hk.symm),
        hz1, Function.update_self]
    · rw [hz1, Function.update_self]
  have hstep3 : tofFun en adj eAnc z2 = Function.update z2 eAnc (z eAnc) := by
    funext w
    rw [Node.tofFun_apply _ _ _ hT.en_ne_eAnc hT.adj_ne_eAnc, hz2_en, hz2_adj, hz2_eAnc,
      Bool.xor_self, he]
    by_cases hw : w = eAnc
    · subst hw; simp
    · simp [hw, Function.update_of_ne hw]
  rw [hstep3, hz2]
  unfold tsSwapLocalFn
  have hz1e : z1 eAnc = (z en && z adj) := by rw [hz1, Function.update_self]
  rw [hz1e]
  by_cases hcond : (z en && z adj) = true
  · rw [if_pos hcond, if_pos hcond, hz1, hcond]
    exact tsSwapPureFn_update_off tAdj (fun k hk => hT.eAnc_ne_φ (.inl k) hk.symm)
      (fun w hw => hT.eAnc_ne_φ (.inr (.inl w)) hw.symm) z true
  · rw [if_neg hcond, if_neg hcond, hz1, Function.update_idem, Function.update_eq_self]

lemma listFn_postTsGates {adj en eAnc : ι} {tFwd : Fin h → Bool}
    {ts : Fin (h + 1) → ι} {sig : W → ι} {dat : D → ι}
    {anc : TsAnc h (Fintype.card W) → ι} (hT : TimeSlotDisj adj en eAnc ts sig dat anc)
    (z : Bits ι) (he : z eAnc = false) (hanc : ∀ a, z (anc a) = false) :
    Circ.listFn (postTsGates adj en eAnc tFwd ts sig anc) z =
      if z en && !z adj then tsSwapPureFn tFwd ts sig z else z := by
  unfold postTsGates
  simp only [Circ.listFn_append, Circ.listFn_cons, Circ.listFn_nil, Function.comp_apply, id, Gate.fn]
  have hstep1 : tofFun en adj eAnc (cnotFun en eAnc z) =
      Function.update z eAnc (z en && !z adj) := by
    funext w
    rw [Node.tofFun_apply _ _ _ hT.en_ne_eAnc hT.adj_ne_eAnc,
      cnotFun_apply en eAnc hT.en_ne_eAnc, cnotFun_apply en eAnc hT.en_ne_eAnc,
      cnotFun_apply en eAnc hT.en_ne_eAnc, cnotFun_apply en eAnc hT.en_ne_eAnc]
    simp only [if_true, if_neg hT.en_ne_eAnc, if_neg hT.adj_ne_eAnc, he, Bool.false_xor]
    by_cases hw : w = eAnc
    · subst hw
      simp only [if_true, Function.update_self]
      cases z en <;> cases z adj <;> rfl
    · simp [hw, Function.update_of_ne hw]
  rw [hstep1]
  set z1 := Function.update z eAnc (z en && !z adj) with hz1
  have hz1_anc : ∀ a, z1 (anc a) = false := fun a => by
    rw [hz1, Function.update_of_ne (Ne.symm (hT.eAnc_ne_anc a)), hanc a]
  rw [listFn_tsSwapElem hT.toTsDisj z1 hz1_anc]
  set z2 := tsSwapLocalFn tFwd eAnc ts sig z1 with hz2
  have hz2_en : z2 en = z en := by
    rw [hz2]; unfold tsSwapLocalFn
    split_ifs
    · rw [tsSwapPureFn_apply_of_not_ts tFwd ts sig z1 (fun k hk => hT.en_ne_φ (.inl k) hk.symm),
        hz1, Function.update_of_ne hT.en_ne_eAnc]
    · rw [hz1, Function.update_of_ne hT.en_ne_eAnc]
  have hz2_adj : z2 adj = z adj := by
    rw [hz2]; unfold tsSwapLocalFn
    split_ifs
    · rw [tsSwapPureFn_apply_of_not_ts tFwd ts sig z1 (fun k hk => hT.adj_ne_φ (.inl k) hk.symm),
        hz1, Function.update_of_ne hT.adj_ne_eAnc]
    · rw [hz1, Function.update_of_ne hT.adj_ne_eAnc]
  have hz2_eAnc : z2 eAnc = (z en && !z adj) := by
    rw [hz2]; unfold tsSwapLocalFn
    split_ifs
    · rw [tsSwapPureFn_apply_of_not_ts tFwd ts sig z1 (fun k hk => hT.eAnc_ne_φ (.inl k) hk.symm),
        hz1, Function.update_self]
    · rw [hz1, Function.update_self]
  have hstep3 : cnotFun en eAnc (tofFun en adj eAnc z2) = Function.update z2 eAnc (z eAnc) := by
    funext w
    rw [cnotFun_apply en eAnc hT.en_ne_eAnc,
      Node.tofFun_apply _ _ _ hT.en_ne_eAnc hT.adj_ne_eAnc,
      Node.tofFun_apply _ _ _ hT.en_ne_eAnc hT.adj_ne_eAnc,
      Node.tofFun_apply _ _ _ hT.en_ne_eAnc hT.adj_ne_eAnc]
    simp only [if_true, if_neg hT.en_ne_eAnc, hz2_en, hz2_adj, hz2_eAnc, he]
    by_cases hw : w = eAnc
    · subst hw
      simp only [if_true, Function.update_self]
      cases z en <;> cases z adj <;> rfl
    · simp [hw, Function.update_of_ne hw]
  rw [hstep3, hz2]
  unfold tsSwapLocalFn
  have hz1e : z1 eAnc = (z en && !z adj) := by rw [hz1, Function.update_self]
  rw [hz1e]
  by_cases hcond : (z en && !z adj) = true
  · rw [if_pos hcond, if_pos hcond, hz1, hcond]
    exact tsSwapPureFn_update_off tFwd (fun k hk => hT.eAnc_ne_φ (.inl k) hk.symm)
      (fun w hw => hT.eAnc_ne_φ (.inr (.inl w)) hw.symm) z true
  · rw [if_neg hcond, if_neg hcond, hz1, Function.update_idem, Function.update_eq_self]

lemma listOp_preTsGates_mul {adj en eAnc : ι} {cA : Bool → Fin h → Bool}
    {ts : Fin (h + 1) → ι} {sig : W → ι} {dat : D → ι}
    {anc : TsAnc h (Fintype.card W) → ι} (hT : TimeSlotDisj adj en eAnc ts sig dat anc)
    {K : Type*} (E : Matrix (Bits ι) K ℂ)
    (hE : ∀ z k, E z k ≠ 0 → z eAnc = false ∧ ∀ a, z (anc a) = false) :
    Circ.listOp (preTsGates adj en eAnc (cA true) ts sig anc) * E =
      preTsOp adj en cA ts sig dat * E := by
  rw [Circ.listOp_classical _ (preTsGates_classical adj en eAnc (cA true) ts sig anc),
    preTsOp_eq_mono adj en cA hT.inj_φ]
  exact mono_mul_eq_of_supp E hE (fun z hz => listFn_preTsGates hT z hz.1 hz.2)

lemma listOp_postTsGates_mul {adj en eAnc : ι} {cA : Bool → Fin h → Bool}
    {ts : Fin (h + 1) → ι} {sig : W → ι} {dat : D → ι}
    {anc : TsAnc h (Fintype.card W) → ι} (hT : TimeSlotDisj adj en eAnc ts sig dat anc)
    {K : Type*} (E : Matrix (Bits ι) K ℂ)
    (hE : ∀ z k, E z k ≠ 0 → z eAnc = false ∧ ∀ a, z (anc a) = false) :
    Circ.listOp (postTsGates adj en eAnc (cA false) ts sig anc) * E =
      postTsOp adj en cA ts sig dat * E := by
  rw [Circ.listOp_classical _ (postTsGates_classical adj en eAnc (cA false) ts sig anc),
    postTsOp_eq_mono adj en cA hT.inj_φ]
  exact mono_mul_eq_of_supp E hE (fun z hz => listFn_postTsGates hT z hz.1 hz.2)

/-- **`timeSlotG` is directly elementary** whenever `cMid` is elementary. -/
theorem timeSlotG_elem {adj en eAnc : ι} {cA : Bool → Fin h → Bool}
    {ts : Fin (h + 1) → ι} {sig : W → ι} {dat : D → ι}
    {anc : TsAnc h (Fintype.card W) → ι} (hT : TimeSlotDisj adj en eAnc ts sig dat anc)
    {cMid : Circ ι} (hcMid : cMid.Elem) :
    (timeSlotG adj en eAnc cA ts sig anc cMid).Elem :=
  Circ.Elem.seq
    (Circ.Elem.seq (Circ.elem_ofList (preTsGates_elem hT)) hcMid)
    (Circ.elem_ofList (postTsGates_elem hT))

/-- Exact additive Toffoli count of `timeSlotG` with coefficient `1` on `cMid.tofCount`. -/
theorem tofCount_timeSlotG (adj en eAnc : ι) (cA : Bool → Fin h → Bool)
    (ts : Fin (h + 1) → ι) (sig : W → ι) (anc : TsAnc h (Fintype.card W) → ι)
    (cMid : Circ ι) :
    (timeSlotG adj en eAnc cA ts sig anc cMid).tofCount =
      cMid.tofCount + 8 * (h + Fintype.card W) + 26 := by
  have hpre : (Circ.ofList (preTsGates adj en eAnc (cA true) ts sig anc)).tofCount =
      4 * (h + Fintype.card W) + 13 := by
    rw [Circ.tofCount_ofList]
    simp only [preTsGates, List.map_append, List.sum_append, List.map_cons, List.map_nil,
      List.sum_cons, List.sum_nil, Gate.tof, tof_tsSwapElem_eq]
    omega
  have hpost : (Circ.ofList (postTsGates adj en eAnc (cA false) ts sig anc)).tofCount =
      4 * (h + Fintype.card W) + 13 := by
    rw [Circ.tofCount_ofList]
    simp only [postTsGates, List.map_append, List.sum_append, List.map_cons, List.map_nil,
      List.sum_cons, List.sum_nil, Gate.tof, tof_tsSwapElem_eq]
    omega
  simp only [timeSlotG, Circ.tofCount_seq, hpre, hpost]
  omega

/-- Additive operation count bound of `timeSlotG` with coefficient `1` on `cMid.opCount`. -/
theorem opCount_timeSlotG_le (adj en eAnc : ι) (cA : Bool → Fin h → Bool)
    (ts : Fin (h + 1) → ι) (sig : W → ι) (anc : TsAnc h (Fintype.card W) → ι)
    (cMid : Circ ι) :
    (timeSlotG adj en eAnc cA ts sig anc cMid).opCount ≤
      cMid.opCount + 20 * h + 16 * Fintype.card W + 72 := by
  have hpre : (preTsGates adj en eAnc (cA true) ts sig anc).length ≤
      10 * h + 8 * Fintype.card W + 35 := by
    have := length_tsSwapElem_tight (cA true) eAnc ts sig anc
    simp only [preTsGates, List.length_append, List.length_cons, List.length_nil]
    omega
  have hpost : (postTsGates adj en eAnc (cA false) ts sig anc).length ≤
      10 * h + 8 * Fintype.card W + 37 := by
    have := length_tsSwapElem_tight (cA false) eAnc ts sig anc
    simp only [postTsGates, List.length_append, List.length_cons, List.length_nil]
    omega
  simp only [timeSlotG, Circ.opCount_seq, Circ.opCount_ofList]
  omega

/-- **Record theorem for `timeSlotG`**: exact match to `Node.stepEG (kap (cA (z adj))) (B z)
(z adj) (z en)` on arbitrary supported `(E_in, E_out)`, preserving record weights `γ` unchanged. -/
theorem records_timeSlotG
    {adj en eAnc : ι} {cA : Bool → Fin h → Bool}
    {ts : Fin (h + 1) → ι} {sig : W → ι} {dat : D → ι}
    {anc : TsAnc h (Fintype.card W) → ι}
    (hT : TimeSlotDisj adj en eAnc ts sig dat anc)
    (B : Bits ι → Op (W ⊕ D))
    (hB : Colour.ReadsOff (Sum.elim ts (Sum.elim sig dat) : ZT (h + 1) W D → ι) B)
    {cMid : Circ ι} {K : Type*} [Fintype K] [DecidableEq K]
    {E_in E_out : Matrix (Bits ι) K ℂ} {γ : List ℝ}
    (hE_in : ∀ z k, E_in z k ≠ 0 → z eAnc = false ∧ ∀ a, z (anc a) = false)
    (hE_out : ∀ z k, E_out z k ≠ 0 → z eAnc = false ∧ ∀ a, z (anc a) = false)
    (hMid : RecordsAre cMid
      (preTsOp adj en cA ts sig dat * E_in)
      (midSysOp adj en B ts sig dat * (preTsOp adj en cA ts sig dat * E_out))
      (1 : Matrix K K ℂ) γ) :
    RecordsAre (timeSlotG adj en eAnc cA ts sig anc cMid)
      E_in (stepOpG adj en cA B ts sig dat * E_out) (1 : Matrix K K ℂ) γ := by
  set φ : ZT (h + 1) W D → ι := Sum.elim ts (Sum.elim sig dat) with hφ_def
  have hclean_pres : ∀ z z', AgreeOff φ z z' →
      (z' eAnc = false ∧ ∀ a, z' (anc a) = false) →
      (z eAnc = false ∧ ∀ a, z (anc a) = false) := by
    intro z z' hag ⟨he, ha⟩
    refine ⟨?_, fun a => ?_⟩
    · rw [hag eAnc (by rintro ⟨x, hx⟩; exact hT.eAnc_ne_φ x hx.symm), he]
    · rw [hag (anc a) (by rintro ⟨x, hx⟩; exact hT.φ_ne_anc x a hx), ha a]
  have hSupp : ∀ z k, (midSysOp adj en B ts sig dat *
      (preTsOp adj en cA ts sig dat * E_out)) z k ≠ 0 →
      z eAnc = false ∧ ∀ a, z (anc a) = false :=
    supp_blk_mul hclean_pres (supp_blk_mul hclean_pres hE_out)
  have hR_adj : ∀ (z : Bits ι) (v : Bits (ZT (h + 1) W D)),
      Function.extend φ v z adj = z adj := fun z v =>
    Function.extend_apply' _ _ _ (by rintro ⟨x, hx⟩; exact hT.adj_ne_φ x hx.symm)
  have hR_en : ∀ (z : Bits ι) (v : Bits (ZT (h + 1) W D)),
      Function.extend φ v z en = z en := fun z v =>
    Function.extend_apply' _ _ _ (by rintro ⟨x, hx⟩; exact hT.en_ne_φ x hx.symm)
  have hR_post : Colour.ReadsOff φ
      (fun z => if z en && !z adj then (Logical.tsSwap (Prog.kap (cA (z adj))) : Op (ZT (h + 1) W D))
        else (1 : Op (ZT (h + 1) W D))) := by
    intro z v
    show (if (Function.extend φ v z) en && !(Function.extend φ v z) adj then _ else _) = _
    rw [hR_en z v, hR_adj z v]
  unfold timeSlotG
  rw [Circ.seq_assoc]
  apply RecordsAre.ofList_seq
  rw [listOp_preTsGates_mul hT E_in hE_in]
  have h1 := Parity.RecordsAre.seq_ofList
    (gs := postTsGates adj en eAnc (cA false) ts sig anc) hMid
  refine h1.congr_out ?_
  rw [Matrix.mul_one, Matrix.mul_one, listOp_postTsGates_mul hT _ hSupp]
  rw [← Matrix.mul_assoc, ← Matrix.mul_assoc]
  unfold postTsOp midSysOp preTsOp stepOpG
  rw [blk_mul_blk hT.inj_φ hR_post, blk_mul_blk hT.inj_φ (by
    intro z v
    show (if (Function.extend φ v z) en && !(Function.extend φ v z) adj then _ else _) *
      Logical.onSys (execOp (B (Function.extend φ v z))
        ((Function.extend φ v z) adj) ((Function.extend φ v z) en)) = _
    rw [hR_en z v, hR_adj z v, hB z v])]
  rfl

/-- Specialization of `records_timeSlotG` to four-scale colour pieces `Prog.pieceW4`. -/
theorem records_timeSlotG_pieceW4
    {j : ℕ} {CW CD : Type} [Fintype CW] [DecidableEq CW] [Fintype CD] [DecidableEq CD]
    {adj en eAnc : ι} {cA : Bool → Fin h → Bool}
    {ts : Fin (h + 1) → ι} {sig : Prog.WN h j CW → ι} {dat : Prog.DQ h j CD → ι}
    {anc : TsAnc h (Fintype.card (Prog.WN h j CW)) → ι}
    (hT : TimeSlotDisj adj en eAnc ts sig dat anc)
    (U : Bits ι → Bits (Prog.FW h j) → Bits (Prog.FW h j) → Op (CW ⊕ CD))
    (σ : Bits ι → Fin 4)
    (hU : Colour.ReadsOff (Sum.elim ts (Sum.elim sig dat) :
      ZT (h + 1) (Prog.WN h j CW) (Prog.DQ h j CD) → ι) U)
    (hσ : Colour.ReadsOff (Sum.elim ts (Sum.elim sig dat) :
      ZT (h + 1) (Prog.WN h j CW) (Prog.DQ h j CD) → ι) σ)
    {cMid : Circ ι} {K : Type*} [Fintype K] [DecidableEq K]
    {E_in E_out : Matrix (Bits ι) K ℂ} {γ : List ℝ}
    (hE_in : ∀ z k, E_in z k ≠ 0 → z eAnc = false ∧ ∀ a, z (anc a) = false)
    (hE_out : ∀ z k, E_out z k ≠ 0 → z eAnc = false ∧ ∀ a, z (anc a) = false)
    (hMid : RecordsAre cMid
      (preTsOp adj en cA ts sig dat * E_in)
      (Colour.blk (Sum.elim sig dat)
        (fun z => execOp (Prog.pieceW4 (U z) (cA (z adj)) (σ z)) (z adj) (z en)) *
        (preTsOp adj en cA ts sig dat * E_out))
      (1 : Matrix K K ℂ) γ) :
    RecordsAre (timeSlotG adj en eAnc cA ts sig anc cMid)
      E_in
      (stepOpG adj en cA (fun z => Prog.pieceW4 (U z) (cA (z adj)) (σ z)) ts sig dat * E_out)
      (1 : Matrix K K ℂ) γ := by
  have hB : Colour.ReadsOff (Sum.elim ts (Sum.elim sig dat) :
      ZT (h + 1) (Prog.WN h j CW) (Prog.DQ h j CD) → ι)
      (fun z => Prog.pieceW4 (U z) (cA (z adj)) (σ z)) := by
    intro z v
    have hadj : Function.extend (Sum.elim ts (Sum.elim sig dat) :
        ZT (h + 1) (Prog.WN h j CW) (Prog.DQ h j CD) → ι) v z adj = z adj :=
      Function.extend_apply' _ _ _ (by rintro ⟨x, hx⟩; exact hT.adj_ne_φ x hx.symm)
    show Prog.pieceW4 (U (Function.extend _ v z)) (cA (Function.extend _ v z adj))
      (σ (Function.extend _ v z)) = _
    rw [hU z v, hadj, hσ z v]
  rw [← midSysOp_eq_blk_sys _ hT.inj_φ] at hMid
  exact records_timeSlotG hT _ hB hE_in hE_out hMid

end TimeSlot

end Prop21

end Graded
