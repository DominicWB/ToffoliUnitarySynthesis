import GradedSynthesis.Colour.Counts
import GradedSynthesis.GNode.SCore
import GradedSynthesis.Semantics.RecordsLift

/-!
# Generalized elementary four-scale colour three-call composition

Generalizes `Colour/Colour.lean`, `Colour/Records.lean`, and `Colour/Counts.lean` to:
* arbitrary ambient wire type `ι`, arbitrary spectators, and arbitrary supported input matrices `E`
  (`RecordsAre.map_of`-ready),
* arbitrary child wire types `(CW, CD)` and reduced address `Node.AltG h j`,
* coherent colour `cA : Bool → Fin h → Bool` depending on `adj`,
* abstract elementary gate lists `prep`, `colQ`, `chMd` (`PrepSpec`, `ColQSpec`, `ChMdSpec`),
  keeping `adj` (`md 0`), `en` (`md 1`), and `sel` strictly read-only,
* three abstract already-`Elem` child-call circuits `cCall : Fin 3 → Circ ι` (`CallSpec`) whose
  pending states live off the colour's wires,
* direct `Circ.Elem` assembly (locally legalizing only the newly added colour gates, NEVER
  applying `Circ.legal` to `cCall d`), so `(cCall d).opCount` and `(cCall d).tofCount` enter with
  coefficient `1`.
-/

open Matrix

set_option linter.unusedSectionVars false
set_option synthInstance.maxSize 16384

namespace Graded

namespace Prop21

open Prog Node Logical Colour Parity Supply

/-! ### Local gate-list legalization -/

section LegalList

variable {ι : Type*} [DecidableEq ι]

/-- Locally rewrite each gate of a list into the elementary gate set. -/
def colLegalList (gs : List (Gate ι)) : List (Gate ι) :=
  gs.flatMap Gate.legal

lemma elem_colLegalList {gs : List (Gate ι)} (h : ∀ g ∈ gs, g.NoT) :
    ∀ g' ∈ colLegalList gs, g'.Elem := by
  intro g' hg'
  obtain ⟨g, hg, hg'⟩ := List.mem_flatMap.1 hg'
  exact Gate.elem_of_mem_legal (h g hg) hg'

lemma classical_of_mem_legal {g g' : Gate ι} (hg : Circ.Classical g) (h : g' ∈ g.legal) :
    Circ.Classical g' := by
  cases g with
  | x i => simp only [Gate.legal, List.mem_singleton] at h; subst h; trivial
  | cnot c t =>
    simp only [Gate.legal] at h
    split_ifs at h
    · simp at h
    · simp only [List.mem_singleton] at h; subst h; trivial
  | toffoli c₁ c₂ t =>
    simp only [Gate.legal] at h
    split_ifs at h
    · simp at h
    · simp only [List.mem_singleton] at h; subst h; trivial
    · simp only [List.mem_singleton] at h; subst h; trivial
  | _ => exact hg.elim

lemma classical_colLegalList {gs : List (Gate ι)} (h : ∀ g ∈ gs, Circ.Classical g) :
    ∀ g' ∈ colLegalList gs, Circ.Classical g' := by
  intro g' hg'
  obtain ⟨g, hg, hg'⟩ := List.mem_flatMap.1 hg'
  exact classical_of_mem_legal (h g hg) hg'

lemma mem_wires_of_mem_legal {g g' : Gate ι} (h : g' ∈ g.legal) {w : ι} (hw : w ∈ g'.wires) :
    w ∈ g.wires := by
  cases g with
  | cz a b =>
    simp only [Gate.legal] at h
    split_ifs at h with hab
    · subst hab
      simp only [List.mem_singleton] at h; subst h
      simp only [Gate.wires, List.mem_cons, List.not_mem_nil, or_false] at hw ⊢
      exact Or.inl hw
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at h
      rcases h with rfl | rfl | rfl <;>
        simp only [Gate.wires, List.mem_cons, List.not_mem_nil, or_false] at hw ⊢
      · exact Or.inr hw
      · exact hw
      · exact Or.inr hw
  | cnot c t =>
    simp only [Gate.legal] at h
    split_ifs at h
    · simp at h
    · simp only [List.mem_singleton] at h; subst h; exact hw
  | toffoli c₁ c₂ t =>
    simp only [Gate.legal] at h
    split_ifs at h
    · simp at h
    · simp only [List.mem_singleton] at h; subst h
      simp only [Gate.wires, List.mem_cons, List.not_mem_nil, or_false] at hw ⊢
      rcases hw with rfl | rfl
      · exact Or.inl rfl
      · exact Or.inr (Or.inr rfl)
    · simp only [List.mem_singleton] at h; subst h; exact hw
  | _ =>
    simp only [Gate.legal, List.mem_singleton] at h; subst h; exact hw

lemma frame_colLegalList {gs : List (Gate ι)} {U : ι → Prop} (h : Circ.Frame gs U) :
    Circ.Frame (colLegalList gs) U := by
  intro g' hg' w hw
  obtain ⟨g, hg, hg'⟩ := List.mem_flatMap.1 hg'
  exact h g hg w (mem_wires_of_mem_legal hg' hw)

lemma tof_colLegalList_le (gs : List (Gate ι)) :
    ((colLegalList gs).map Gate.tof).sum ≤ (gs.map Gate.tof).sum := by
  induction gs with
  | nil => simp [colLegalList]
  | cons g gs ih =>
    simp only [colLegalList, List.flatMap_cons, List.map_append, List.sum_append,
      List.map_cons, List.sum_cons]
    exact Nat.add_le_add (Gate.tof_legal_le g) ih

lemma length_legal_classical_le {g : Gate ι} (hg : Circ.Classical g) : g.legal.length ≤ 1 := by
  cases g with
  | x i => simp [Gate.legal]
  | cnot c t => simp only [Gate.legal]; split_ifs <;> simp
  | toffoli c₁ c₂ t => simp only [Gate.legal]; split_ifs <;> simp
  | _ => exact hg.elim

lemma length_colLegalList_classical_le {gs : List (Gate ι)} (h : ∀ g ∈ gs, Circ.Classical g) :
    (colLegalList gs).length ≤ gs.length := by
  induction gs with
  | nil => simp [colLegalList]
  | cons g gs ih =>
    simp only [colLegalList, List.flatMap_cons, List.length_append, List.length_cons] at ih ⊢
    have h1 := length_legal_classical_le (h g List.mem_cons_self)
    have h2 := ih fun g' hg' => h g' (List.mem_cons_of_mem _ hg')
    omega

lemma listOp_colLegalList [Fintype ι] (gs : List (Gate ι)) :
    Circ.listOp (colLegalList gs) = Circ.listOp gs := by
  induction gs with
  | nil => rfl
  | cons g gs ih =>
    rw [colLegalList, List.flatMap_cons, Circ.listOp_append, Gate.listOp_legal, ← colLegalList, ih]
    rfl

lemma listFn_colLegalList_classical [Fintype ι] {gs : List (Gate ι)}
    (h : ∀ g ∈ gs, Circ.Classical g) :
    Circ.listFn (colLegalList gs) = Circ.listFn gs := by
  have hop := listOp_colLegalList gs
  rw [Circ.listOp_classical _ (classical_colLegalList h), Circ.listOp_classical _ h] at hop
  funext z
  have h1 := congrFun (congrFun hop (Circ.listFn gs z)) z
  simp only [mono_apply, if_true] at h1
  by_contra hne
  rw [if_neg (Ne.symm hne)] at h1
  exact zero_ne_one h1

lemma listFn_reverse_pres [Fintype ι] {gs : List (Gate ι)} {w : ι}
    (h : ∀ z, Circ.listFn gs z w = z w) (z : Bits ι) :
    Circ.listFn gs.reverse z w = z w := by
  have := h (Circ.listFn gs.reverse z)
  have hrev : Circ.listFn gs (Circ.listFn gs.reverse z) = z := by
    have := Circ.listFn_reverse_apply gs.reverse z
    rwa [List.reverse_reverse] at this
  rw [hrev] at this
  exact this.symm

lemma pres_of_listFn_pres [Fintype ι] {gs : List (Gate ι)} (hNoH : Circ.NoH gs)
    {U : ι → Prop} (h : ∀ z v, ¬U v → Circ.listFn gs z v = z v) :
    Supply.Pres (Circ.listOp gs) U := by
  rw [Circ.listOp_eq_mono gs hNoH]
  intro z' z hz v hv
  rw [mono_apply] at hz
  split_ifs at hz with hEq
  · rw [hEq, h z v hv]
  · exact absurd rfl hz

lemma ploadC_pres_off {ι : Type} [Fintype ι] [DecidableEq ι] {I K' : Type} [Fintype I]
    [DecidableEq I] [Fintype K'] [DecidableEq K'] [Enum K'] {ng : ℕ} {inp : I → ι} {outw : K' ⊕ Fin ng → ι}
    (hg : Function.Injective (Sum.elim inp outw)) (B : BProg I ng K') (z : Bits ι)
    {w : ι} (hw : ∀ v, outw v ≠ w) :
    Circ.listFn (ploadC inp outw B) z w = z w := by
  unfold ploadC
  rw [listFn_map hg]
  by_cases h : ∃ u, Sum.elim inp outw u = w
  · obtain ⟨u, rfl⟩ := h
    rcases u with i | v
    · rw [hg.extend_apply]
      exact bloadI_persistent Function.injective_id B (z ∘ Sum.elim inp outw) i
    · exact absurd rfl (hw v)
  · exact Function.extend_apply' _ _ _ h

lemma tof_ploadC_le {ι : Type} [Fintype ι] [DecidableEq ι] {I K' : Type} [Fintype I]
    [DecidableEq I] [Fintype K'] [DecidableEq K'] [Enum K'] {ng : ℕ} (inp : I → ι) (outw : K' ⊕ Fin ng → ι)
    (B : BProg I ng K') :
    ((ploadC inp outw B).map Gate.tof).sum ≤ 2 * ng := by
  have hcost : ((ploadC inp outw B).map Gate.tof).sum =
      ((ploadC inp outw B).map Gate.cost).sum := by
    congr 1
    exact List.map_congr_left fun g hg =>
      (Gate.cost_eq_tof (noT_ploadC inp outw B g hg)).symm
  rw [hcost]
  unfold ploadC
  rw [List.map_map]
  have e : Gate.cost ∘ Gate.map (Sum.elim inp outw) = Gate.cost := by
    funext g; cases g <;> rfl
  rw [e, cost_bloadI]
  exact Nat.mul_le_mul_left 2 B.andCount_le

lemma elem_append {l₁ l₂ : List (Gate ι)} (h₁ : ∀ g ∈ l₁, g.Elem) (h₂ : ∀ g ∈ l₂, g.Elem) :
    ∀ g ∈ l₁ ++ l₂, g.Elem := by
  intro g hg
  rcases List.mem_append.1 hg with hg | hg
  · exact h₁ g hg
  · exact h₂ g hg

lemma elem_reverse {l : List (Gate ι)} (h : ∀ g ∈ l, g.Elem) : ∀ g ∈ l.reverse, g.Elem :=
  fun g hg => h g (List.mem_reverse.1 hg)

lemma tof_reverse (l : List (Gate ι)) : (l.reverse.map Gate.tof).sum = (l.map Gate.tof).sum := by
  rw [List.map_reverse, List.sum_reverse]

end LegalList

/-! ### General `blk` commutation and locality -/

section BlkLocality

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

lemma blk_conjTranspose {Q : Type*} [Fintype Q] [DecidableEq Q] {q : Q → ι}
    (hq : Function.Injective q) {A : Bits ι → Op Q} (hA : ReadsOff q A) :
    (blk q A)ᴴ = blk q (fun z => (A z)ᴴ) := by
  ext z' z
  rw [conjTranspose_apply, blk_apply, blk_apply]
  by_cases h : AgreeOff q z z'
  · rw [if_pos h, if_pos h.symm]
    have heq : A z' = A z := by
      have hz' : z' = Function.extend q (z' ∘ q) z := (agreeOff_iff_eq_extend hq z' z).1 h.symm
      rw [hz', hA]
    rw [heq, conjTranspose_apply]
  · rw [if_neg h, if_neg (fun h' => h h'.symm), star_zero]

lemma readsOff_sub {Q : Type*} [Fintype Q] [DecidableEq Q] {q : Q → ι} {U : ι → Prop}
    [DecidablePred U] (hq : ∀ a, U (q a)) {β : Type*} {f : Bits ι → β}
    (hf : ReadsOff (Subtype.val : {v // U v} → ι) f) : ReadsOff q f := by
  intro z v
  have hEq : Function.extend q v z =
      Function.extend (Subtype.val : {v // U v} → ι)
        ((Function.extend q v z) ∘ Subtype.val) z := by
    funext k
    by_cases hu : U k
    · exact (Subtype.val_injective.extend_apply ((Function.extend q v z) ∘ Subtype.val) z
        ⟨k, hu⟩).symm
    · have hnu : ¬∃ a : {v // U v}, a.1 = k := fun ⟨a, ha⟩ => hu (ha ▸ a.2)
      have hnq : ¬∃ a : Q, q a = k := fun ⟨a, ha⟩ => hu (ha ▸ hq a)
      rw [Function.extend_apply' _ _ _ hnq, Function.extend_apply' _ _ _ hnu]
  rw [hEq, hf]

private lemma blk_mul_blk_disj_pos {Q₁ Q₂ : Type*} [Fintype Q₁] [DecidableEq Q₁]
    [Fintype Q₂] [DecidableEq Q₂] {q₁ : Q₁ → ι} {q₂ : Q₂ → ι}
    (hq₂ : Function.Injective q₂) (hdisj : ∀ a b, q₁ a ≠ q₂ b)
    {A₁ : Bits ι → Op Q₁} {A₂ : Bits ι → Op Q₂} (h₁ : ReadsOff q₂ A₁)
    {z' z : Bits ι} (hAg : AgreeOff (Sum.elim q₁ q₂) z' z) :
    ∑ y, blk q₁ A₁ z' y * blk q₂ A₂ y z =
      A₁ z (z' ∘ q₁) (z ∘ q₁) * A₂ z (z' ∘ q₂) (z ∘ q₂) := by
  set y₀ := Function.extend q₂ (z' ∘ q₂) z with hy₀
  have hy₀_r₁ : y₀ ∘ q₁ = z ∘ q₁ := funext fun a =>
    Function.extend_apply' _ _ _ (fun ⟨b, hb⟩ => hdisj a b hb.symm)
  have hy₀_r₂ : y₀ ∘ q₂ = z' ∘ q₂ := Function.extend_comp hq₂ _ _
  have hy₀_ag₂ : AgreeOff q₂ y₀ z := agreeOff_extend _ _
  have hy₀_ag₁ : AgreeOff q₁ z' y₀ := by
    intro k hk
    by_cases hk2 : ∃ b, q₂ b = k
    · obtain ⟨b, rfl⟩ := hk2
      rw [hy₀, hq₂.extend_apply]; rfl
    · rw [hy₀, Function.extend_apply' _ _ _ hk2]
      exact hAg k (by rintro ⟨a | b, hab⟩; exact hk ⟨a, hab⟩; exact hk2 ⟨b, hab⟩)
  rw [Finset.sum_eq_single y₀]
  · rw [blk_apply, blk_apply, if_pos hy₀_ag₁, if_pos hy₀_ag₂, hy₀, h₁, ← hy₀, hy₀_r₁, hy₀_r₂]
  · intro y _ hy
    rw [blk_apply, blk_apply]
    split_ifs with h1 h2
    · exfalso; apply hy
      funext k
      by_cases hk2 : ∃ b, q₂ b = k
      · obtain ⟨b, rfl⟩ := hk2
        rw [hy₀, hq₂.extend_apply]
        exact (h1 (q₂ b) (fun ⟨a, ha⟩ => hdisj a b ha)).symm
      · rw [hy₀, Function.extend_apply' _ _ _ hk2]
        exact h2 k hk2
    · simp
    · simp
    · simp
  · simp

private lemma blk_mul_blk_disj_neg {Q₁ Q₂ : Type*} [Fintype Q₁] [DecidableEq Q₁]
    [Fintype Q₂] [DecidableEq Q₂] {q₁ : Q₁ → ι} {q₂ : Q₂ → ι}
    {A₁ : Bits ι → Op Q₁} {A₂ : Bits ι → Op Q₂}
    {z' z : Bits ι} (hNot : ¬AgreeOff (Sum.elim q₁ q₂) z' z) :
    ∑ y, blk q₁ A₁ z' y * blk q₂ A₂ y z = 0 := by
  apply Finset.sum_eq_zero
  intro y _
  rw [blk_apply, blk_apply]
  split_ifs with h1 h2
  · exfalso; apply hNot
    intro k hk
    have h1' := h1 k (fun ⟨a, ha⟩ => hk ⟨.inl a, ha⟩)
    have h2' := h2 k (fun ⟨b, hb⟩ => hk ⟨.inr b, hb⟩)
    exact h1'.trans h2'
  · simp
  · simp
  · simp

private lemma readsOff_mul {Q R : Type*} [Fintype Q] [DecidableEq Q] [Fintype R] [DecidableEq R]
    {q : Q → ι} {A B : Bits ι → Op R} (hA : ReadsOff q A) (hB : ReadsOff q B) :
    ReadsOff q (fun z => A z * B z) := fun z v => by
  show A (Function.extend q v z) * B (Function.extend q v z) = A z * B z
  rw [hA z v, hB z v]

/-- Two `blk` operators on disjoint injective registers whose controls ignore each other's
registers commute. -/
lemma blk_comm_blk {Q₁ Q₂ : Type*} [Fintype Q₁] [DecidableEq Q₁] [Fintype Q₂] [DecidableEq Q₂]
    {q₁ : Q₁ → ι} {q₂ : Q₂ → ι} (hq₁ : Function.Injective q₁) (hq₂ : Function.Injective q₂)
    (hdisj : ∀ a b, q₁ a ≠ q₂ b) {A₁ : Bits ι → Op Q₁} {A₂ : Bits ι → Op Q₂}
    (h₁ : ReadsOff q₂ A₁) (h₂ : ReadsOff q₁ A₂) :
    Commute (blk q₁ A₁) (blk q₂ A₂) := by
  show blk q₁ A₁ * blk q₂ A₂ = blk q₂ A₂ * blk q₁ A₁
  ext z' z
  rw [Matrix.mul_apply, Matrix.mul_apply]
  by_cases h : AgreeOff (Sum.elim q₁ q₂) z' z
  · have hswap : AgreeOff (Sum.elim q₂ q₁) z' z := by
      intro k hk
      exact h k (by rintro ⟨a | b, hab⟩; exact hk ⟨.inr a, hab⟩; exact hk ⟨.inl b, hab⟩)
    rw [blk_mul_blk_disj_pos hq₂ hdisj h₁ h,
      blk_mul_blk_disj_pos hq₁ (fun b a => (hdisj a b).symm) h₂ hswap, mul_comm]
  · have hNotSwap : ¬AgreeOff (Sum.elim q₂ q₁) z' z := fun h' => h fun k hk =>
      h' k (by rintro ⟨b | a, hab⟩; exact hk ⟨.inr b, hab⟩; exact hk ⟨.inl a, hab⟩)
    rw [blk_mul_blk_disj_neg h, blk_mul_blk_disj_neg hNotSwap]

lemma readsOff_of_indep {Q : Type*} [Fintype Q] [DecidableEq Q] {q : Q → ι} {U : ι → Prop}
    (hq : ∀ a, U (q a)) {β : Type*} {f : Bits ι → β} (hf : Indep U f) : ReadsOff q f := by
  intro z v
  apply hf
  intro w hw
  exact Function.extend_apply' _ _ _ (fun ⟨a, ha⟩ => hw (ha ▸ hq a))

lemma op_eq_blk_of_pres {U : ι → Prop} [DecidablePred U] (M : Op ι) (hP : Supply.Pres M U) :
    M = blk (Subtype.val : {v // U v} → ι)
      (fun z => Matrix.of fun u' u =>
        M (Function.extend Subtype.val u' z) (Function.extend Subtype.val u z)) := by
  ext z' z
  rw [blk_apply]
  by_cases h : AgreeOff (Subtype.val : {v // U v} → ι) z' z
  · rw [if_pos h]
    show M z' z = M (Function.extend Subtype.val (z' ∘ Subtype.val) z)
      (Function.extend Subtype.val (z ∘ Subtype.val) z)
    rw [← (agreeOff_iff_eq_extend Subtype.val_injective z' z).1 h,
      extend_comp_self Subtype.val_injective]
  · rw [if_neg h]
    by_contra hne
    apply h
    intro k hk
    exact hP z' z hne k (fun hu => hk ⟨⟨k, hu⟩, rfl⟩)

lemma readsOff_blk_of_frame {T U Res : ι → Prop} [DecidablePred T] [DecidablePred U]
    [DecidablePred Res] {gs : List (Gate ι)} (hfr : Circ.Frame gs T)
    (hUT : ∀ v, U v → T v) (hRT : ∀ v, Res v → ¬T v) :
    ReadsOff (Subtype.val : {v // Res v} → ι)
      (fun z => Matrix.of fun u' u : Bits {v // U v} =>
        Circ.listOp gs (Function.extend Subtype.val u' z) (Function.extend Subtype.val u z)) := by
  intro z w
  ext u' u
  simp only [Matrix.of_apply]
  rw [Parity.listOp_eq_liftOp_of_frame T gs hfr,
    liftOp_apply Subtype.val_injective, liftOp_apply Subtype.val_injective]
  have hAg : ∀ z₀ : Bits ι,
      AgreeOff (Subtype.val : {v // T v} → ι) (Function.extend (Subtype.val : {v // U v} → ι) u' z₀)
        (Function.extend (Subtype.val : {v // U v} → ι) u z₀) := by
    intro z₀ k hk
    have hnu : ¬∃ a : {v // U v}, a.1 = k := fun ⟨a, ha⟩ => hk ⟨⟨k, hUT k (ha ▸ a.2)⟩, rfl⟩
    rw [Function.extend_apply' _ _ _ hnu, Function.extend_apply' _ _ _ hnu]
  rw [if_pos (hAg _), if_pos (hAg _)]
  have hcomp : ∀ v' : Bits {v // U v},
      Function.extend (Subtype.val : {v // U v} → ι) v'
        (Function.extend (Subtype.val : {v // Res v} → ι) w z) ∘
          (Subtype.val : {v // T v} → ι) =
      Function.extend (Subtype.val : {v // U v} → ι) v' z ∘ (Subtype.val : {v // T v} → ι) := by
    intro v'
    funext ⟨k, hk⟩
    simp only [Function.comp_apply]
    by_cases hu : U k
    · have := Subtype.val_injective.extend_apply v'
        (Function.extend (Subtype.val : {v // Res v} → ι) w z) ⟨k, hu⟩
      have h2 := Subtype.val_injective.extend_apply v' z ⟨k, hu⟩
      exact this.trans h2.symm
    · have hnu : ¬∃ a : {v // U v}, a.1 = k := fun ⟨a, ha⟩ => hu (ha ▸ a.2)
      have hnr : ¬∃ a : {v // Res v}, a.1 = k := fun ⟨a, ha⟩ => hRT k (ha ▸ a.2) hk
      rw [Function.extend_apply' _ _ _ hnu, Function.extend_apply' _ _ _ hnu,
        Function.extend_apply' _ _ _ hnr]
  rw [hcomp u', hcomp u]

end BlkLocality

/-! ### Wire placement `ColWires` -/

/-- Persistent wires of one colour operation: selector, `(adj, en)`, node signal ⊕ graded data. -/
abbrev ColPers (h j : ℕ) (CW CD : Type) : Type :=
  (Fin 4 ⊕ Fin 2) ⊕ (WN h j CW ⊕ DQ h j CD)

/-- Local clean ancillas of one colour operation:
  * branch-control outputs (`Fin 6`) and work (`Fin 23`),
  * colour-test output (`Unit`) and scratch (`ColAnc`),
  * child call mode wires (`Fin 2`: `0` = `chAdj`, `1` = `chEn`),
  * reflection output (`Unit`) and `AND`-chain work (`Fin (card (WN h j CW))`). -/
abbrev ColAncDom (h j : ℕ) (CW ColAnc : Type) [Fintype CW] : Type :=
  (Fin 6 ⊕ Fin 23) ⊕
    ((Unit ⊕ ColAnc) ⊕ (Fin 2 ⊕ (Unit ⊕ Fin (Fintype.card (WN h j CW)))))

/-- Domain of all wires owned or directly read by one colour operation. -/
abbrev ColDom (h j : ℕ) (CW CD ColAnc : Type) [Fintype CW] : Type :=
  ColPers h j CW CD ⊕ ColAncDom h j CW ColAnc

/-- Injective placement of one four-scale colour operation's wires inside an arbitrary ambient wire
type `ι`. Arbitrary spectators, outer labels, retained indicators, and pending states live in the
complement of `e`. -/
structure ColWires (ι : Type) (h j : ℕ) (CW CD ColAnc : Type) [Fintype CW] where
  e : ColDom h j CW CD ColAnc → ι
  inj : Function.Injective e

namespace ColWires

variable {ι : Type} {h j : ℕ} {CW CD ColAnc : Type} [Fintype CW]

/-- Transport a wire placement along any injective embedding into a larger wire set. -/
def map {κ : Type} (W : ColWires ι h j CW CD ColAnc) (f : ι → κ) (hf : Function.Injective f) :
    ColWires κ h j CW CD ColAnc :=
  ⟨f ∘ W.e, hf.comp W.inj⟩

variable (W : ColWires ι h j CW CD ColAnc)

lemma ne_of {a b : ColDom h j CW CD ColAnc} (hab : a ≠ b) : W.e a ≠ W.e b :=
  fun h' => hab (W.inj h')

/-- The four selector wires (read-only). -/
def sel (s : Fin 4) : ι := W.e (.inl (.inl (.inl s)))
/-- Direction (`0`) and enable (`1`) wires (strictly read-only). -/
def md (i : Fin 2) : ι := W.e (.inl (.inl (.inr i)))
/-- Direction / adjoint flag wire (strictly read-only). -/
def adj : ι := W.md 0
/-- Enable wire (strictly read-only). -/
def en : ι := W.md 1
/-- Node signal ⊕ graded data wires. -/
def nod (v : WN h j CW ⊕ DQ h j CD) : ι := W.e (.inl (.inr v))
/-- Branch coin wires. -/
def coin (c : Fin 2) : ι := W.nod (.inl (.inl c))
/-- Branch flag wire. -/
def flag : ι := W.nod (.inl (.inr (.inl ())))
/-- Second address register `r`. -/
def r (v : FW h j) : ι := W.nod (.inl (.inr (.inr (.inl v))))
/-- Child work wires. -/
def cw (w : CW) : ι := W.nod (.inl (.inr (.inr (.inr w))))
/-- Node grade wire. -/
def g : ι := W.nod (.inr (.inl ()))
/-- First address register `p`. -/
def p (v : FW h j) : ι := W.nod (.inr (.inr (.inl v)))
/-- Child data wires. -/
def cd (d : CD) : ι := W.nod (.inr (.inr (.inr d)))
/-- Child wires `CW ⊕ CD`. -/
def qCh : CW ⊕ CD → ι := Sum.elim W.cw W.cd
/-- Coin ⊕ flag ⊕ selected-child wires via `eP`. -/
def gN (v : Fin 2 ⊕ (Unit ⊕ XQ h j CW CD)) : ι := W.nod (eP v)
/-- Flag ⊕ selected-child wires. -/
def gY (v : Unit ⊕ XQ h j CW CD) : ι := W.nod (eP (.inr v))
/-- Selected-child wires `XQ`. -/
def qX (v : XQ h j CW CD) : ι := W.nod (eP (.inr (.inr v)))
/-- All local ancillas. -/
def anc (a : ColAncDom h j CW ColAnc) : ι := W.e (.inr a)
/-- Branch-control output wires (`Fin 6`). -/
def brOut (o : Fin 6) : ι := W.anc (.inl (.inl o))
/-- Branch-control work wires (`Fin 23`). -/
def brAnc (a : Fin 23) : ι := W.anc (.inl (.inr a))
/-- Branch-control register (`Fin 6 ⊕ Fin 23`). -/
def brReg (v : Fin 6 ⊕ Fin 23) : ι := W.anc (.inl v)
/-- Colour-test output wire. -/
def colOut : ι := W.anc (.inr (.inl (.inl ())))
/-- Colour-test scratch wires. -/
def colAnc (a : ColAnc) : ι := W.anc (.inr (.inl (.inr a)))
/-- Child mode wires (`0` = `chAdj`, `1` = `chEn`). -/
def chMd (i : Fin 2) : ι := W.anc (.inr (.inr (.inl i)))
/-- Child adjoint mode wire. -/
def chAdj : ι := W.chMd 0
/-- Child enable mode wire. -/
def chEn : ι := W.chMd 1
/-- Reflection output wire. -/
def reflOut : ι := W.anc (.inr (.inr (.inr (.inl ()))))
/-- Reflection `AND`-chain work wires. -/
def reflAnc (a : Fin (Fintype.card (WN h j CW))) : ι := W.anc (.inr (.inr (.inr (.inr a))))
/-- Reflection register (`Fin 1 ⊕ Fin (card WN)`). -/
def reflReg : Fin 1 ⊕ Fin (Fintype.card (WN h j CW)) → ι
  | .inl _ => W.reflOut
  | .inr a => W.reflAnc a

/-- All wires read or written by the colour operation (`sel, adj, en, nod, anc`). -/
def Touch (v : ι) : Prop := ∃ x, W.e x = v

/-- Wires whose computational-basis state may be modified by the colour operation (`nod` and `anc`).
Explicitly EXCLUDES `W.sel`, `W.adj`, `W.en`, and every outer spectator/label wire! -/
def Mut (v : ι) : Prop := (∃ x, W.nod x = v) ∨ (∃ a, W.anc a = v)

/-- Clean local ancillas of the colour operation. -/
def CleanLocal (z : Bits ι) : Prop := ∀ a : ColAncDom h j CW ColAnc, z (W.anc a) = false

instance instDecidablePredTouch [Fintype CD] [Fintype ColAnc] [DecidableEq ι] :
    DecidablePred W.Touch := fun _ => by
  unfold ColWires.Touch; infer_instance

instance instDecidablePredMut [Fintype CD] [Fintype ColAnc] [DecidableEq ι] :
    DecidablePred W.Mut := fun _ => by
  unfold ColWires.Mut; infer_instance

lemma adj_touch : W.Touch W.adj := ⟨.inl (.inl (.inr 0)), rfl⟩

lemma mut_imp_touch {v : ι} (h : W.Mut v) : W.Touch v := by
  rcases h with ⟨x, rfl⟩ | ⟨a, rfl⟩
  · exact ⟨.inl (.inr x), rfl⟩
  · exact ⟨.inr a, rfl⟩

lemma qCh_ne_adj (x : CW ⊕ CD) : W.qCh x ≠ W.adj := by
  rcases x with w | d <;> exact W.ne_of (by simp)

lemma qCh_ne_en (x : CW ⊕ CD) : W.qCh x ≠ W.en := by
  rcases x with w | d <;> exact W.ne_of (by simp)

lemma qCh_ne_sel (x : CW ⊕ CD) (s : Fin 4) : W.qCh x ≠ W.sel s := by
  rcases x with w | d <;> exact W.ne_of (by simp)

lemma qCh_ne_coin (x : CW ⊕ CD) (c : Fin 2) : W.qCh x ≠ W.coin c := by
  rcases x with w | d <;> exact W.ne_of (by simp)

lemma qCh_ne_flag (x : CW ⊕ CD) : W.qCh x ≠ W.flag := by
  rcases x with w | d <;> exact W.ne_of (by simp)

lemma qCh_ne_g (x : CW ⊕ CD) : W.qCh x ≠ W.g := by
  rcases x with w | d <;> exact W.ne_of (by simp)

lemma qCh_ne_brOut (x : CW ⊕ CD) (o : Fin 6) : W.qCh x ≠ W.brOut o := by
  rcases x with w | d <;> exact W.ne_of (by simp)

lemma adj_not_mut : ¬W.Mut W.adj := by
  rintro (⟨x, hx⟩ | ⟨a, ha⟩)
  · exact W.ne_of (by simp) hx
  · exact W.ne_of (by simp) ha

lemma en_not_mut : ¬W.Mut W.en := by
  rintro (⟨x, hx⟩ | ⟨a, ha⟩)
  · exact W.ne_of (by simp) hx
  · exact W.ne_of (by simp) ha

lemma sel_not_mut (s : Fin 4) : ¬W.Mut (W.sel s) := by
  rintro (⟨x, hx⟩ | ⟨a, ha⟩)
  · exact W.ne_of (by simp) hx
  · exact W.ne_of (by simp) ha

lemma nod_injective : Function.Injective W.nod := fun _ _ h => by
  have := W.inj h; simpa using this

lemma qCh_injective : Function.Injective W.qCh := by
  rintro (a | a) (b | b) hab <;>
    have h' := W.inj hab <;> simp_all [qCh, cw, cd, nod]

lemma gN_injective : Function.Injective W.gN := W.nod_injective.comp eP.injective

lemma gY_injective : Function.Injective W.gY := W.gN_injective.comp Sum.inr_injective

lemma qX_injective : Function.Injective W.qX := W.gY_injective.comp Sum.inr_injective

lemma qCh_eq_gY_chY : W.qCh = W.gY ∘ chY := by
  funext v; rcases v with w | d <;> rfl

lemma qCh_eq_nod : W.qCh = W.nod ∘ ((eP : Fin 2 ⊕ (Unit ⊕ XQ h j CW CD) ≃ _) ∘ (Sum.inr ∘ chY)) := by
  funext v; rcases v with w | d <;> rfl

lemma qCh_mut (x : CW ⊕ CD) : W.Mut (W.qCh x) := by
  rcases x with w | d
  · exact Or.inl ⟨_, rfl⟩
  · exact Or.inl ⟨_, rfl⟩

lemma qX_mut (x : XQ h j CW CD) : W.Mut (W.qX x) := Or.inl ⟨_, rfl⟩

lemma nod_mut (x : WN h j CW ⊕ DQ h j CD) : W.Mut (W.nod x) := Or.inl ⟨x, rfl⟩

lemma card_ColAncDom [Fintype ColAnc] :
    Fintype.card (ColAncDom h j CW ColAnc) =
      Fintype.card (WN h j CW) + Fintype.card ColAnc + 33 := by
  simp only [ColAncDom, Fintype.card_sum, Fintype.card_fin, Fintype.card_unit]
  omega

lemma cleanLocal_iff (z : Bits ι) :
    W.CleanLocal z ↔
      (∀ o, z (W.brOut o) = false) ∧ (∀ a, z (W.brAnc a) = false) ∧
      z W.colOut = false ∧ (∀ a, z (W.colAnc a) = false) ∧
      z W.chAdj = false ∧ z W.chEn = false ∧
      z W.reflOut = false ∧ (∀ a, z (W.reflAnc a) = false) := by
  constructor
  · intro hz
    exact ⟨fun o => hz _, fun a => hz _, hz _, fun a => hz _, hz _, hz _, hz _, fun a => hz _⟩
  · rintro ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ a
    rcases a with (o | a) | ((⟨⟩ | a) | (i | (⟨⟩ | a)))
    · exact h1 o
    · exact h2 a
    · exact h3
    · exact h4 a
    · fin_cases i
      · exact h5
      · exact h6
    · exact h7
    · exact h8 a

end ColWires

/-! ### Abstract specifications for `prep`, `colQ`, `chMd`, pending states, and child calls -/

section Specs

variable {ι : Type} [Fintype ι] [DecidableEq ι]
variable {h j : ℕ} {CW CD ColAnc : Type}
  [Fintype CW] [DecidableEq CW] [Fintype CD] [DecidableEq CD]
  [Fintype ColAnc] [DecidableEq ColAnc]

/-- Specification of the coherent neighbour preparation `prep` for `cA : Bool → Fin h → Bool`:
elementary gates implementing `prepT (cA adj)` on `W.qX`, with `W.adj` strictly read-only, and
reversed gate list equal to the adjoint. -/
structure PrepSpec (W : ColWires ι h j CW CD ColAnc) (cA : Bool → Fin h → Bool)
    (prep : List (Gate ι)) : Prop where
  elem : ∀ g ∈ prep, g.Elem
  op_eq : Circ.listOp prep = blk W.qX (fun z => prepT (cA (z W.adj)))
  rev_op : Circ.listOp prep.reverse = (Circ.listOp prep)ᴴ

/-- Helper equating a `selOpG`-over-`adj` lift of `prepT (cA ·)` with the `blk W.qX` form. -/
lemma liftOp_selOpG_prepT_eq_blk (W : ColWires ι h j CW CD ColAnc) (cA : Bool → Fin h → Bool) :
    liftOp (Sum.elim (fun _ : Fin 1 => W.adj) W.qX)
      (selOpG fun a : Bits (Fin 1) => prepT (cA (a 0))) =
    blk W.qX (fun z => prepT (cA (z W.adj))) := by
  have hinj : Function.Injective (Sum.elim (fun _ : Fin 1 => W.adj) W.qX) := by
    rintro (a | x) (b | y) hab
    · exact congrArg Sum.inl (Subsingleton.elim a b)
    · exact absurd hab (W.ne_of (by simp))
    · exact absurd hab (W.ne_of (by simp))
    · exact congrArg Sum.inr (W.qX_injective hab)
  ext z' z
  rw [liftOp_apply hinj, blk_apply]
  simp only [selOpG, Matrix.of_apply]
  have hiff : AgreeOff (Sum.elim (fun _ : Fin 1 => W.adj) W.qX) z' z ∧
      (z' ∘ Sum.elim (fun _ : Fin 1 => W.adj) W.qX) ∘ Sum.inl =
        (z ∘ Sum.elim (fun _ : Fin 1 => W.adj) W.qX) ∘ Sum.inl ↔
      AgreeOff W.qX z' z := by
    constructor
    · rintro ⟨hA, h0⟩ k hk
      by_cases hka : k = W.adj
      · subst hka; exact congrFun h0 0
      · exact hA k (by rintro ⟨a | x, hax⟩; exact hka hax.symm; exact hk ⟨x, hax⟩)
    · intro hA
      refine ⟨fun k hk => hA k (fun ⟨x, hx⟩ => hk ⟨.inr x, hx⟩), funext fun i => ?_⟩
      exact hA W.adj (fun ⟨x, hx⟩ => W.ne_of (by simp) hx)
  by_cases hAg : AgreeOff W.qX z' z
  · obtain ⟨h1, h2⟩ := hiff.2 hAg
    rw [if_pos h1, if_pos h2, if_pos hAg]
    have hza : z' W.adj = z W.adj := congrFun h2 0
    show prepT (cA (z' W.adj)) (z' ∘ W.qX) (z ∘ W.qX) =
      prepT (cA (z W.adj)) (z' ∘ W.qX) (z ∘ W.qX)
    rw [hza]
  · rw [if_neg hAg]
    split_ifs with h1 h2
    · exact absurd (hiff.1 ⟨h1, h2⟩) hAg
    · rfl
    · rfl

lemma PrepSpec.of_selOpG {W : ColWires ι h j CW CD ColAnc} {cA : Bool → Fin h → Bool}
    {prep : List (Gate ι)} (helem : ∀ g ∈ prep, g.Elem)
    (hop : Circ.listOp prep =
      liftOp (Sum.elim (fun _ : Fin 1 => W.adj) W.qX)
        (selOpG fun a : Bits (Fin 1) => prepT (cA (a 0))))
    (hrev : Circ.listOp prep.reverse = (Circ.listOp prep)ᴴ) :
    PrepSpec W cA prep :=
  ⟨helem, hop.trans (liftOp_selOpG_prepT_eq_blk W cA), hrev⟩

lemma PrepSpec.of_selfInv {W : ColWires ι h j CW CD ColAnc} {cA : Bool → Fin h → Bool}
    {prep : List (Gate ι)} (helem : ∀ g ∈ prep, g.Elem)
    (hop : Circ.listOp prep = blk W.qX (fun z => prepT (cA (z W.adj))))
    (hinv : ∀ g ∈ prep, g.op * g.op = 1) :
    PrepSpec W cA prep :=
  ⟨helem, hop, Amp.listOp_reverse_eq hinv⟩

/-- Wires that the coherent colour test `colQ` may touch. -/
def ColQWire (W : ColWires ι h j CW CD ColAnc) (w : ι) : Prop :=
  w = W.adj ∨ w = W.brOut 0 ∨ (∃ i : Fin h, w = W.p (.inl i)) ∨
    (∃ i : Fin h, w = W.r (.inl i)) ∨ w = W.colOut ∨ ∃ a : ColAnc, w = W.colAnc a

/-- Specification of the coherent colour test `colQ`: elementary classical gates touching only
`ColQWire W`, strictly preserving every wire outside `{colOut} ∪ range colAnc` (in particular
`W.adj`, `W.brOut 0`, `W.p`, `W.r` are strictly read-only), and on clean `(colOut, colAnc)` writing
`qEn ∧ (colOf p r = cA adj)` into `colOut` while restoring `colAnc` to `false`. -/
structure ColQSpec (W : ColWires ι h j CW CD ColAnc) (cA : Bool → Fin h → Bool)
    (colQ : List (Gate ι)) : Prop where
  elem : ∀ g ∈ colQ, g.Elem
  classical : ∀ g ∈ colQ, Circ.Classical g
  frame : Circ.Frame colQ (ColQWire W)
  pres_off : ∀ z w, w ≠ W.colOut → (∀ a, w ≠ W.colAnc a) → Circ.listFn colQ z w = z w
  eval_clean : ∀ z, z W.colOut = false → (∀ a, z (W.colAnc a) = false) →
    Circ.listFn colQ z =
      Function.update z W.colOut
        (z (W.brOut 0) && decide (colOf (z ∘ W.p) (z ∘ W.r) = cA (z W.adj)))

/-- Wires that the child-mode setup `chMd` may touch. -/
def ChMdWire (W : ColWires ι h j CW CD ColAnc) (w : ι) : Prop :=
  w = W.colOut ∨ w = W.g ∨ w = W.chAdj ∨ w = W.chEn

/-- Specification of the child-mode setup `chMd`: elementary classical gates touching only
`ChMdWire W`, strictly preserving `{colOut, g}` (and all other wires off `{chAdj, chEn}`), and
on clean `(chAdj, chEn)` writing `chAdj := !g` and `chEn := colOut`. -/
structure ChMdSpec (W : ColWires ι h j CW CD ColAnc) (chMd : List (Gate ι)) : Prop where
  elem : ∀ g ∈ chMd, g.Elem
  classical : ∀ g ∈ chMd, Circ.Classical g
  frame : Circ.Frame chMd (ChMdWire W)
  pres_off : ∀ z w, w ≠ W.chAdj → w ≠ W.chEn → Circ.listFn chMd z w = z w
  eval_clean : ∀ z, z W.chAdj = false → z W.chEn = false →
    Circ.listFn chMd z W.chAdj = !z W.g ∧ Circ.listFn chMd z W.chEn = z W.colOut

/-- Abstract pending-state locality: `P` modifies only wires in `Res` and its controls do not read
`W.Mut` (so `P` may read `W.adj`, `W.en`, `W.sel`, and any outer label/spectator wires). -/
def IsPendingOp (W : ColWires ι h j CW CD ColAnc) (Res : ι → Prop) [DecidablePred Res]
    (P : Op ι) : Prop :=
  ∃ A : Bits ι → Op {v // Res v},
    P = blk (Subtype.val : {v // Res v} → ι) A ∧
    ReadsOff (Subtype.val : {v // W.Mut v} → ι) A

lemma IsPendingOp.pres {W : ColWires ι h j CW CD ColAnc} {Res : ι → Prop} [DecidablePred Res]
    {P : Op ι} (hP : IsPendingOp W Res P) : Supply.Pres P Res := by
  obtain ⟨A, rfl, -⟩ := hP
  exact pres_mono' (pres_blk _ _) fun v ⟨a, ha⟩ => ha ▸ a.2

lemma IsPendingOp.one (W : ColWires ι h j CW CD ColAnc) (Res : ι → Prop) [DecidablePred Res] :
    IsPendingOp W Res 1 :=
  ⟨fun _ => 1, (liftOp_one Subtype.val_injective).symm.trans (liftOp_eq_blk Subtype.val_injective 1),
    readsOff_const _⟩

lemma IsPendingOp.mono_id {W : ColWires ι h j CW CD ColAnc} {Res : ι → Prop} [DecidablePred Res]
    {θ : Bits ι → ℂ} (hθ : Indep W.Mut θ) : IsPendingOp W Res (mono id θ) := by
  classical
  refine ⟨fun z => mono id fun u => θ (Function.extend Subtype.val u z), ?_, ?_⟩
  · ext z' z
    rw [blk_apply, mono_apply]
    dsimp only [id]
    by_cases h : z' = z
    · subst h
      rw [if_pos rfl, if_pos (AgreeOff.refl _ _), mono_apply]
      dsimp only [id]
      rw [if_pos rfl, extend_comp_self Subtype.val_injective]
    · rw [if_neg h]
      by_cases hAg : AgreeOff (Subtype.val : {v // Res v} → ι) z' z
      · rw [if_pos hAg, mono_apply]
        dsimp only [id]
        rw [if_neg]
        intro heq
        apply h
        rw [(agreeOff_iff_eq_extend Subtype.val_injective z' z).1 hAg, heq,
          extend_comp_self Subtype.val_injective]
      · rw [if_neg hAg]
  · intro z v
    show mono id (fun u => θ (Function.extend (Subtype.val : {v // Res v} → ι) u
        (Function.extend (Subtype.val : {v // W.Mut v} → ι) v z))) =
      mono id (fun u => θ (Function.extend (Subtype.val : {v // Res v} → ι) u z))
    congr 1; funext u
    apply hθ
    intro w hw
    by_cases hr : Res w
    · have h1 := Subtype.val_injective.extend_apply u
        (Function.extend (Subtype.val : {v // W.Mut v} → ι) v z) ⟨w, hr⟩
      have h2 := Subtype.val_injective.extend_apply u z ⟨w, hr⟩
      exact h1.trans h2.symm
    · have hnr : ¬∃ a : {v // Res v}, a.1 = w := fun ⟨a, ha⟩ => hr (ha ▸ a.2)
      have hnm : ¬∃ a : {v // W.Mut v}, a.1 = w := fun ⟨a, ha⟩ => hw (ha ▸ a.2)
      rw [Function.extend_apply' _ _ _ hnr, Function.extend_apply' _ _ _ hnr,
        Function.extend_apply' _ _ _ hnm]

lemma IsPendingOp.ofList {W : ColWires ι h j CW CD ColAnc} {Res : ι → Prop} [DecidablePred Res]
    {gs : List (Gate ι)} (hfr : Circ.Frame gs Res) : IsPendingOp W Res (Circ.listOp gs) :=
  ⟨fun _ => _, (Parity.listOp_eq_liftOp_of_frame Res gs hfr).trans
    (liftOp_eq_blk Subtype.val_injective _), readsOff_const _⟩

lemma IsPendingOp.hReg {W : ColWires ι h j CW CD ColAnc} {Res : ι → Prop} [DecidablePred Res]
    {m : ℕ} {r : Fin m → ι} (hr : ∀ i, Res (r i)) :
    IsPendingOp W Res (Circ.listOp (Circ.hReg r)) :=
  IsPendingOp.ofList ((Parity.frame_hReg r).mono fun _ ⟨i, hi⟩ => hi ▸ hr i)

lemma IsPendingOp.selQ {W : ColWires ι h j CW CD ColAnc} {Res : ι → Prop} [DecidablePred Res]
    {L m : ℕ} {lab : Fin L → ι} {r : Fin m → ι}
    (hlab : ∀ i, ¬W.Mut (lab i)) (hr : ∀ i, ¬W.Mut (r i))
    (Q : Bits (Fin L) → Matrix (Fin m) (Fin m) (ZMod 2)) :
    IsPendingOp W Res (selQ lab r Q) := by
  refine IsPendingOp.mono_id fun z z' hzz => ?_
  have hl : z ∘ lab = z' ∘ lab := funext fun i => hzz _ (hlab i)
  have hr' : z ∘ r = z' ∘ r := funext fun i => hzz _ (hr i)
  simp only [hl, hr']

lemma IsPendingOp.mul {W : ColWires ι h j CW CD ColAnc} {Res : ι → Prop} [DecidablePred Res]
    (hdisj : ∀ v, Res v → ¬W.Mut v) {P₁ P₂ : Op ι}
    (h₁ : IsPendingOp W Res P₁) (h₂ : IsPendingOp W Res P₂) :
    IsPendingOp W Res (P₁ * P₂) := by
  obtain ⟨A₁, rfl, hR₁⟩ := h₁
  obtain ⟨A₂, rfl, hR₂⟩ := h₂
  classical
  refine ⟨fun z => Matrix.of fun u' u =>
      ∑ u'', A₁ (Function.extend Subtype.val u'' z) u' u'' * A₂ z u'' u, ?_, ?_⟩
  · ext z' z
    rw [Matrix.mul_apply]
    simp_rw [blk_apply_sum Subtype.val_injective A₂ _ z, Finset.mul_sum, mul_ite, mul_zero]
    rw [Finset.sum_comm]
    simp only [Finset.sum_ite_eq', Finset.mem_univ, if_true]
    have key : ∀ u'' : Bits {v // Res v},
        AgreeOff (Subtype.val : {v // Res v} → ι) z' (Function.extend Subtype.val u'' z) ↔
          AgreeOff (Subtype.val : {v // Res v} → ι) z' z := fun u'' =>
      ⟨fun h => h.trans (agreeOff_extend u'' z), fun h => h.trans (agreeOff_extend u'' z).symm⟩
    simp only [blk_apply, key, Function.extend_comp Subtype.val_injective]
    split_ifs
    · rfl
    · simp
  · intro z v
    ext u' u
    simp only [Matrix.of_apply]
    refine Finset.sum_congr rfl fun u'' _ => ?_
    have hcomm : Function.extend (Subtype.val : {v // Res v} → ι) u''
        (Function.extend (Subtype.val : {v // W.Mut v} → ι) v z) =
      Function.extend (Subtype.val : {v // W.Mut v} → ι) v
        (Function.extend (Subtype.val : {v // Res v} → ι) u'' z) := by
      funext k
      by_cases hr : Res k
      · have hnm : ¬∃ a : {v // W.Mut v}, a.1 = k := fun ⟨a, ha⟩ => hdisj k hr (ha ▸ a.2)
        have h1 := Subtype.val_injective.extend_apply u''
          (Function.extend (Subtype.val : {v // W.Mut v} → ι) v z) ⟨k, hr⟩
        have h2 := Subtype.val_injective.extend_apply u'' z ⟨k, hr⟩
        rw [Function.extend_apply' _ _ _ hnm]
        exact h1.trans h2.symm
      · have hnr : ¬∃ a : {v // Res v}, a.1 = k := fun ⟨a, ha⟩ => hr (ha ▸ a.2)
        by_cases hm : W.Mut k
        · have h1 := Subtype.val_injective.extend_apply v z ⟨k, hm⟩
          have h2 := Subtype.val_injective.extend_apply v
            (Function.extend (Subtype.val : {v // Res v} → ι) u'' z) ⟨k, hm⟩
          rw [Function.extend_apply' _ _ _ hnr]
          exact h1.trans h2.symm
        · have hnm : ¬∃ a : {v // W.Mut v}, a.1 = k := fun ⟨a, ha⟩ => hm (ha ▸ a.2)
          rw [Function.extend_apply' _ _ _ hnr, Function.extend_apply' _ _ _ hnm,
            Function.extend_apply' _ _ _ hnm, Function.extend_apply' _ _ _ hnr]
    rw [hcomm, hR₁, hR₂]

lemma IsPendingOp.pend {W : ColWires ι h j CW CD ColAnc} {Res : ι → Prop} [DecidablePred Res]
    (hdisj : ∀ v, Res v → ¬W.Mut v) {L m : ℕ} {lab : Fin L → ι} {r : Fin m → ι}
    (hlab : ∀ i, ¬W.Mut (lab i)) (hr : ∀ i, Res (r i))
    (Q : Bits (Fin L) → Matrix (Fin m) (Fin m) (ZMod 2)) :
    IsPendingOp W Res (Graded.selQ lab r Q * Circ.listOp (Circ.hReg r)) :=
  (IsPendingOp.selQ hlab (fun i => hdisj _ (hr i)) Q).mul hdisj (IsPendingOp.hReg hr)

lemma IsPendingOp.comm_blk {W : ColWires ι h j CW CD ColAnc} {Res : ι → Prop} [DecidablePred Res]
    (hRes : ∀ v, Res v → ¬W.Touch v) {P : Op ι} (hP : IsPendingOp W Res P)
    {Q : Type*} [Fintype Q] [DecidableEq Q] {q : Q → ι} (hq : Function.Injective q)
    (hqMut : ∀ a, W.Mut (q a)) {A : Bits ι → Op Q}
    (hA : ReadsOff (Subtype.val : {v // Res v} → ι) A) :
    Commute (blk q A) P := by
  obtain ⟨A_P, rfl, hAP⟩ := hP
  exact blk_comm_blk hq Subtype.val_injective
    (fun a b hab => hRes b.1 b.2 (W.mut_imp_touch (hab ▸ hqMut a))) hA (readsOff_sub hqMut hAP)

lemma IsPendingOp.comm_of_frame_pres {W : ColWires ι h j CW CD ColAnc} {Res : ι → Prop}
    [DecidablePred Res] (hRes : ∀ v, Res v → ¬W.Touch v) {P : Op ι} (hP : IsPendingOp W Res P)
    {gs : List (Gate ι)} (hfr : Circ.Frame gs W.Touch) (hpr : Supply.Pres (Circ.listOp gs) W.Mut) :
    Commute (Circ.listOp gs) P := by
  classical
  rw [op_eq_blk_of_pres (Circ.listOp gs) hpr]
  exact hP.comm_blk hRes Subtype.val_injective (fun a => a.2)
    (readsOff_blk_of_frame hfr (fun _ => W.mut_imp_touch) hRes)

/-- **The reduced-address child-call operator** on `W.qCh = CW ⊕ CD`: reads `(p, r ∘ Sum.inr)`
via `Node.altG`, selects `Node.altsG (U z) (cA (z W.adj))`, and executes in mode
`(z W.chAdj, z W.chEn)`. -/
noncomputable def childSelOp (W : ColWires ι h j CW CD ColAnc)
    (U : Bits ι → Bits (FW h j) → Bits (FW h j) → Op (CW ⊕ CD)) (cA : Bool → Fin h → Bool) :
    Op ι :=
  blk W.qCh fun z =>
    execOp (altsG (U z) (cA (z W.adj)) (altG (z ∘ W.p) (z ∘ W.r))) (z W.chAdj) (z W.chEn)

/-- **The four-scale colour operation** on `W.nod = WN ⊕ DQ`: executes `pieceW4 (U z) (cA adj) σ`
in mode `(adj, en)`, preserving all other wires (including `adj`, `en`, `sel`, local ancillas,
and arbitrary spectators). -/
noncomputable def pieceSelOp (W : ColWires ι h j CW CD ColAnc)
    (U : Bits ι → Bits (FW h j) → Bits (FW h j) → Op (CW ⊕ CD)) (cA : Bool → Fin h → Bool) :
    Op ι :=
  blk W.nod fun z =>
    execOp (pieceW4 (U z) (cA (z W.adj)) (σOf (z ∘ W.sel))) (z W.adj) (z W.en)

/-- Abstract specification of one child-call circuit `c` (already `Circ.Elem`): consumes its
pending state `P` on every `Adm`-supported input matrix `X` and applies `childSelOp W U cA`
with record weights `γ` (unconditionally, even when `W.chEn = false`). -/
structure CallSpec (W : ColWires ι h j CW CD ColAnc)
    (U : Bits ι → Bits (FW h j) → Bits (FW h j) → Op (CW ⊕ CD)) (cA : Bool → Fin h → Bool)
    (P : Op ι) (Adm : Bits ι → Prop) (γ : List ℝ) (c : Circ ι)
    (Kc : Type*) [Fintype Kc] [DecidableEq Kc] : Prop where
  elem : c.Elem
  records : ∀ (X : Matrix (Bits ι) Kc ℂ), (∀ z k, X z k ≠ 0 → Adm z) →
    RecordsAre c (P * X) (childSelOp W U cA * X) (1 : Matrix Kc Kc ℂ) γ

end Specs

/-! ### Logical colour operators in normal form -/

section LogicalOps

variable {ι : Type} [Fintype ι] [DecidableEq ι]
variable {h j : ℕ} {CW CD ColAnc : Type}
  [Fintype CW] [DecidableEq CW] [Fintype CD] [DecidableEq CD]
  [Fintype ColAnc] [DecidableEq ColAnc]

/-- One execution of the four-scale average on `W.nod`, direction `adj ⊕ df`. -/
noncomputable def exSelOp (W : ColWires ι h j CW CD ColAnc)
    (U : Bits ι → Bits (FW h j) → Bits (FW h j) → Op (CW ⊕ CD)) (cA : Bool → Fin h → Bool)
    (df : Bool) : Op ι :=
  blk W.nod fun z =>
    liftOp eP (avgImpl (QT (U z) (cA (z W.adj))) ZQ (σOf (z ∘ W.sel))
      (xor (z W.adj) df) (z W.en))

/-- The logical middle of one execution on `W.nod`. -/
noncomputable def midSelOp (W : ColWires ι h j CW CD ColAnc)
    (U : Bits ι → Bits (FW h j) → Bits (FW h j) → Op (CW ⊕ CD)) (cA : Bool → Fin h → Bool)
    (df : Bool) : Op ι :=
  blk W.nod fun z =>
    liftOp eP (selectOp fun b =>
      brImpl (selT (U z) (cA (z W.adj))) ZQ (σOf (z ∘ W.sel)) (xor (z W.adj) df) (z W.en) b)

/-- The controlled clean reflection on `W.nod`. -/
noncomputable def reflSelOp (W : ColWires ι h j CW CD ColAnc) : Op ι :=
  blk W.nod fun z => if z W.en then cleanRefl (Jw (WN h j CW) (DQ h j CD)) else 1

/-- The enabled sign on `W.nod`. -/
noncomputable def signSelOp (W : ColWires ι h j CW CD ColAnc) : Op ι :=
  blk W.nod fun z => (if z W.en then -1 else 1 : ℂ) • (1 : Op (WN h j CW ⊕ DQ h j CD))

/-- Grade flip of the enabled child on `ι`. -/
def togG (W : ColWires ι h j CW CD ColAnc) (cA : Bool → Fin h → Bool) (z : Bits ι) : Bits ι :=
  condX (z (W.brOut 0) && colY (cA (z W.adj)) (z ∘ W.gY)) W.g z

/-- Child operator of the enabled child on `ι`. -/
noncomputable def achildG (W : ColWires ι h j CW CD ColAnc)
    (U : Bits ι → Bits (FW h j) → Bits (FW h j) → Op (CW ⊕ CD)) (cA : Bool → Fin h → Bool)
    (z : Bits ι) : Op (CW ⊕ CD) :=
  AQ (U z) (cA (z W.adj)) (z (W.brOut 0)) (z ∘ W.gY)

/-- Permutation of the logical middle on `ι`. -/
def πG (W : ColWires ι h j CW CD ColAnc) (cA : Bool → Fin h → Bool) (z : Bits ι) : Bits ι :=
  condX (fEn (σOf (z ∘ W.sel)) (z W.en) (z ∘ W.coin)) W.flag
    (condX (qEn (σOf (z ∘ W.sel)) (z W.en) (z ∘ W.coin) && colY (cA (z W.adj)) (z ∘ W.gY)) W.g z)

/-- Phase of the logical middle on `ι`. -/
noncomputable def θG (W : ColWires ι h j CW CD ColAnc) (cA : Bool → Fin h → Bool) (df : Bool)
    (z : Bits ι) : ℂ :=
  θB (cA (z W.adj)) (σOf (z ∘ W.sel)) (xor (z W.adj) df) (z W.en) (z ∘ W.coin) (z ∘ W.gY)

/-- Child operator of the logical middle on `ι`. -/
noncomputable def AG (W : ColWires ι h j CW CD ColAnc)
    (U : Bits ι → Bits (FW h j) → Bits (FW h j) → Op (CW ⊕ CD)) (cA : Bool → Fin h → Bool)
    (z : Bits ι) : Op (CW ⊕ CD) :=
  AQ (U z) (cA (z W.adj)) (qEn (σOf (z ∘ W.sel)) (z W.en) (z ∘ W.coin)) (z ∘ W.gY)

lemma extend_nod_adj (W : ColWires ι h j CW CD ColAnc) (z : Bits ι)
    (v : Bits (WN h j CW ⊕ DQ h j CD)) : Function.extend W.nod v z W.adj = z W.adj :=
  extend_apply_off fun ⟨x, hx⟩ => W.ne_of (by simp) hx

lemma extend_nod_en (W : ColWires ι h j CW CD ColAnc) (z : Bits ι)
    (v : Bits (WN h j CW ⊕ DQ h j CD)) : Function.extend W.nod v z W.en = z W.en :=
  extend_apply_off fun ⟨x, hx⟩ => W.ne_of (by simp) hx

lemma extend_nod_sel (W : ColWires ι h j CW CD ColAnc) (z : Bits ι)
    (v : Bits (WN h j CW ⊕ DQ h j CD)) : Function.extend W.nod v z ∘ W.sel = z ∘ W.sel :=
  funext fun s => extend_apply_off fun ⟨x, hx⟩ => W.ne_of (by simp) hx

lemma extend_qCh_apply_ne (W : ColWires ι h j CW CD ColAnc) (z : Bits ι)
    (v : Bits (CW ⊕ CD)) {w : ι} (hw : ∀ x, W.qCh x ≠ w) :
    Function.extend W.qCh v z w = z w :=
  extend_apply_off fun ⟨x, hx⟩ => hw x hx

lemma gY_extend_qCh (W : ColWires ι h j CW CD ColAnc) (z : Bits ι) (v : Bits (CW ⊕ CD)) :
    Function.extend W.qCh v z ∘ W.gY = Function.extend chY v (z ∘ W.gY) := by
  rw [W.qCh_eq_gY_chY, extend_comp_comp W.gY_injective chY_injective]

/-- **The logical middle in normal form**, directly on arbitrary ambient `ι`. -/
theorem midSelOp_nf (W : ColWires ι h j CW CD ColAnc)
    (U : Bits ι → Bits (FW h j) → Bits (FW h j) → Op (CW ⊕ CD)) (cA : Bool → Fin h → Bool)
    (df : Bool) :
    midSelOp W U cA df = mono (πG W cA) (θG W cA df) * blk W.qCh (AG W U cA) := by
  unfold midSelOp
  simp only [selectOp_eq_selOpG, selOpG_eq_blk, brS_nf', lvl1, lvl2]
  have hinj1 : Function.Injective (Sum.inr ∘ chY : CW ⊕ CD → Fin 2 ⊕ (Unit ⊕ XQ h j CW CD)) :=
    Sum.inr_injective.comp chY_injective
  have hinj2 : Function.Injective (((eP : Fin 2 ⊕ (Unit ⊕ XQ h j CW CD) ≃ _) : _ → _) ∘
      (Sum.inr ∘ chY)) := eP.injective.comp hinj1
  have hE : ∀ (z1 : Bits (WN h j CW ⊕ DQ h j CD)) (v : Bits (CW ⊕ CD)),
      Function.extend (((eP : Fin 2 ⊕ (Unit ⊕ XQ h j CW CD) ≃ _) : _ → _) ∘
        (Sum.inr ∘ chY)) v z1 ∘ eP ∘ Sum.inl = z1 ∘ eP ∘ Sum.inl ∧
      Function.extend (((eP : Fin 2 ⊕ (Unit ⊕ XQ h j CW CD) ≃ _) : _ → _) ∘
        (Sum.inr ∘ chY)) v z1 ∘ eP ∘ Sum.inr = Function.extend chY v (z1 ∘ eP ∘ Sum.inr) := by
    intro z1 v
    have e1 := extend_comp_comp eP.injective hinj1 v z1
    have e2 := extend_comp_comp Sum.inr_injective chY_injective v (z1 ∘ eP)
    constructor
    · rw [← Function.comp_assoc, e1, extend_comp_eq Sum.inr_injective chY_injective,
        extend_inr_comp_inl]; rfl
    · rw [← Function.comp_assoc, e1, e2]; rfl
  have hπf : ∀ z : Bits ι,
      OffQ (((eP : Fin 2 ⊕ (Unit ⊕ XQ h j CW CD) ≃ _) : _ → _) ∘ (Sum.inr ∘ chY))
        (fun z1 => condX (fEn (σOf (z ∘ W.sel)) (z W.en) (z1 ∘ eP ∘ Sum.inl))
            (eP (Sum.inr (Sum.inl ())))
          (condX (qEn (σOf (z ∘ W.sel)) (z W.en) (z1 ∘ eP ∘ Sum.inl) &&
            colY (cA (z W.adj)) (z1 ∘ eP ∘ Sum.inr)) (eP (Sum.inr (Sum.inr gW))) z1)) := by
    intro z
    refine offQ_condX2 ?_ ?_ ?_ ?_
    · rintro ⟨a, ha⟩; cases eP.injective ha
    · rintro ⟨a, ha⟩; exact not_chY_gW ⟨a, Sum.inr_injective (eP.injective ha)⟩
    · intro z1 v; show fEn _ _ _ = fEn _ _ _; rw [(hE z1 v).1]
    · intro z1 v; show (qEn _ _ _ && colY _ _) = (qEn _ _ _ && colY _ _)
      rw [(hE z1 v).1, (hE z1 v).2, readsOff_colY]
  have hθf : ∀ z : Bits ι,
      ReadsOff (((eP : Fin 2 ⊕ (Unit ⊕ XQ h j CW CD) ≃ _) : _ → _) ∘ (Sum.inr ∘ chY))
        (fun z1 => θB (cA (z W.adj)) (σOf (z ∘ W.sel)) (xor (z W.adj) df) (z W.en)
          (z1 ∘ eP ∘ Sum.inl) (z1 ∘ eP ∘ Sum.inr)) := by
    intro z z1 v
    show θB _ _ _ _ _ _ = θB _ _ _ _ _ _
    rw [(hE z1 v).1, (hE z1 v).2, readsOff_θB]
  have hπr : ReadsOff W.nod
      (fun z (z1 : Bits (WN h j CW ⊕ DQ h j CD)) =>
        condX (fEn (σOf (z ∘ W.sel)) (z W.en) (z1 ∘ eP ∘ Sum.inl))
            (eP (Sum.inr (Sum.inl ())))
          (condX (qEn (σOf (z ∘ W.sel)) (z W.en) (z1 ∘ eP ∘ Sum.inl) &&
            colY (cA (z W.adj)) (z1 ∘ eP ∘ Sum.inr)) (eP (Sum.inr (Sum.inr gW))) z1)) := by
    intro z v
    simp only [extend_nod_sel, extend_nod_en, extend_nod_adj]
  have hθr : ReadsOff W.nod
      (fun z (z1 : Bits (WN h j CW ⊕ DQ h j CD)) =>
        θB (cA (z W.adj)) (σOf (z ∘ W.sel)) (xor (z W.adj) df) (z W.en)
          (z1 ∘ eP ∘ Sum.inl) (z1 ∘ eP ∘ Sum.inr)) := by
    intro z v
    simp only [extend_nod_sel, extend_nod_en, extend_nod_adj]
  rw [blk_nf W.nod_injective hinj2 _ hπf hθf hπr hθr, ← W.qCh_eq_nod]
  congr 2
  funext z
  rw [nestP_condX2 W.nod_injective]
  rfl

/-- **The colour operation as three executions, two reflections, and the enabled sign.** -/
theorem pieceSelOp_eq (W : ColWires ι h j CW CD ColAnc)
    (U : Bits ι → Bits (FW h j) → Bits (FW h j) → Op (CW ⊕ CD))
    (hU_mut : Indep W.Mut U)
    (hU_uni : ∀ z p r, U z p r ∈ Matrix.unitaryGroup (Bits (CW ⊕ CD)) ℂ)
    (cA : Bool → Fin h → Bool) :
    pieceSelOp W U cA =
      signSelOp W * (exSelOp W U cA false * (reflSelOp W *
        (exSelOp W U cA true * (reflSelOp W * exSelOp W U cA false)))) := by
  have hRU : ReadsOff W.nod U := readsOff_of_indep W.nod_mut hU_mut
  have hRs : ReadsOff W.nod (fun z => (if z W.en then -1 else 1 : ℂ) •
      (1 : Op (WN h j CW ⊕ DQ h j CD))) := fun z v => by simp [extend_nod_en]
  have hRr : ReadsOff W.nod (fun z => if z W.en then
      cleanRefl (Jw (WN h j CW) (DQ h j CD)) else 1) := fun z v => by simp [extend_nod_en]
  have hRe : ∀ df, ReadsOff W.nod (fun z => liftOp eP (avgImpl (QT (U z) (cA (z W.adj))) ZQ
      (σOf (z ∘ W.sel)) (xor (z W.adj) df) (z W.en))) := fun df z v => by
    simp only [hRU z v, extend_nod_adj, extend_nod_sel, extend_nod_en]
  unfold pieceSelOp signSelOp exSelOp reflSelOp
  rw [blk_mul_blk W.nod_injective hRr, blk_mul_blk W.nod_injective (hRe true),
    blk_mul_blk W.nod_injective hRr, blk_mul_blk W.nod_injective (hRe false),
    blk_mul_blk W.nod_injective hRs]
  congr 1; funext z
  rw [execOp_pieceW4_impl (hU_uni z) (cA (z W.adj)) (σOf (z ∘ W.sel)) (z W.adj) (z W.en)]
  simp only [mjG, show (2 : Fin 3) = 1 ↔ False by decide, show (0 : Fin 3) = 1 ↔ False by decide,
    if_false, if_true, Bool.xor_false, Bool.xor_true, Matrix.one_mul, Matrix.mul_one,
    Matrix.mul_assoc]

end LogicalOps

/-! ### Elementary colour gates and `colourStepG` -/

section Circuit

variable {ι : Type} [Fintype ι] [DecidableEq ι]
variable {h j : ℕ} {CW CD ColAnc : Type}
  [Fintype CW] [DecidableEq CW] [Fintype CD] [DecidableEq CD]
  [Fintype ColAnc] [DecidableEq ColAnc]

section Defs

variable (W : ColWires ι h j CW CD ColAnc)

/-- The two coin Hadamards (`Elem`, 0 Toffolis, length 2). -/
def coinH : List (Gate ι) := [Gate.h (W.coin 0), Gate.h (W.coin 1)]

/-- Inputs of the branch-control Boolean program: `(adj, en)`, coins, selector. -/
def inpB : Fin 8 → ι :=
  (Sum.elim W.md (Sum.elim W.coin W.sel)) ∘ eIB.symm

/-- Output and work wires of the branch-control Boolean program. -/
def l1W (df : Bool) : Fin 6 ⊕ Fin (brGates df).length → ι :=
  fun v => W.brReg (Sum.map id (finCongr (length_brGates df)) v)

/-- Unlegalized branch-control computation. -/
noncomputable def L1Raw (df : Bool) : List (Gate ι) :=
  ploadC (inpB W) (l1W W df) (brQ df)

/-- **Elementary branch-control computation** (locally legalized classical list). -/
noncomputable def L1 (df : Bool) : List (Gate ι) :=
  colLegalList (L1Raw W df)

/-- Unlegalized adjoint-direction sector sign. -/
def czARaw : List (Gate ι) := [Gate.cz (W.brOut 1) W.g]

/-- **Elementary adjoint-direction sector sign** (`H, CNOT, H`, 0 Toffolis, length 3). -/
def czA : List (Gate ι) := colLegalList (czARaw W)

/-- **Elementary grade flip** controlled by `colOut` (1 CNOT, 0 Toffolis). -/
def flipG : List (Gate ι) := [Gate.cnot W.colOut W.g]

/-- Unlegalized forward sector sign, flag flip, and branch phases. -/
def tailGRaw : List (Gate ι) :=
  [Gate.cz (W.brOut 2) W.g, Gate.cnot (W.brOut 3) W.flag, Gate.s (W.brOut 4), Gate.z (W.brOut 5)]

/-- **Elementary tail gates** (0 Toffolis, length 6). -/
def tailG : List (Gate ι) := colLegalList (tailGRaw W)

/-- Enumeration of the signal wires `WN h j CW`. -/
noncomputable def eWN : Fin (Fintype.card (WN h j CW)) ≃ WN h j CW :=
  (Fintype.equivFin (WN h j CW)).symm

/-- Inputs of the reflection `AND`-chain: enable wire `W.en`, then signal wires. -/
noncomputable def inpR : Fin (1 + Fintype.card (WN h j CW)) → ι :=
  (Sum.elim (fun _ => W.en) (fun i => W.nod (.inl (eWN i)))) ∘
    (eIA (Fintype.card (WN h j CW))).symm

/-- Output and work wires of the reflection `AND`-chain. -/
def l3W : Fin 1 ⊕ Fin (andGates (Fintype.card (WN h j CW))).length → ι :=
  fun v => W.reflReg (Sum.map id (finCongr (length_andGates (Fintype.card (WN h j CW)))) v)

/-- Unlegalized reflection test. -/
noncomputable def L3Raw : List (Gate ι) :=
  ploadC (inpR W) (l3W W) (andQ (Fintype.card (WN h j CW)))

/-- **Elementary reflection test** (locally legalized classical list). -/
noncomputable def L3 : List (Gate ι) := colLegalList (L3Raw W)

/-- **Elementary controlled clean reflection**: compute `en ∧ (WN = 0)`, apply `Z`, uncompute. -/
noncomputable def reflL : List (Gate ι) :=
  L3 W ++ [Gate.z W.reflOut] ++ (L3 W).reverse

/-- **Elementary enabled sign**: `Z` on `W.en`. -/
def signL : List (Gate ι) := [Gate.z W.en]

/-- Gates immediately before the child call. -/
def childPre (colQ chMd : List (Gate ι)) : List (Gate ι) := colQ ++ chMd

/-- Gates immediately after the child call. -/
def childPost (colQ chMd : List (Gate ι)) : List (Gate ι) :=
  chMd.reverse ++ flipG W ++ colQ.reverse

/-- Gates of the middle before the child call. -/
noncomputable def preMid (colQ chMd : List (Gate ι)) (df : Bool) : List (Gate ι) :=
  L1 W df ++ czA W ++ childPre colQ chMd

/-- Gates of the middle after the child call. -/
noncomputable def postMid (colQ chMd : List (Gate ι)) (df : Bool) : List (Gate ι) :=
  childPost W colQ chMd ++ tailG W ++ (L1 W df).reverse

/-- Gates of one execution before the child call. -/
noncomputable def execPre (prep colQ chMd : List (Gate ι)) (df : Bool) : List (Gate ι) :=
  coinH W ++ prep ++ preMid W colQ chMd df

/-- Gates of one execution after the child call. -/
noncomputable def execPost (prep colQ chMd : List (Gate ι)) (df : Bool) : List (Gate ι) :=
  postMid W colQ chMd df ++ prep.reverse ++ coinH W

/-- Gates before call `d : Fin 3` (reflection before calls `1` and `2`, opposite direction on `1`). -/
noncomputable def preC (prep colQ chMd : List (Gate ι)) : Fin 3 → List (Gate ι)
  | 0 => execPre W prep colQ chMd false
  | 1 => reflL W ++ execPre W prep colQ chMd true
  | 2 => reflL W ++ execPre W prep colQ chMd false

/-- Gates after call `d : Fin 3` (enabled sign at the end of call `2`). -/
noncomputable def postC (prep colQ chMd : List (Gate ι)) : Fin 3 → List (Gate ι)
  | 0 => execPost W prep colQ chMd false
  | 1 => execPost W prep colQ chMd true
  | 2 => execPost W prep colQ chMd false ++ signL W

/-- One wrapped child-call circuit (`d : Fin 3`), directly `Circ.Elem`. -/
noncomputable def callStep (prep colQ chMd : List (Gate ι)) (cCall : Fin 3 → Circ ι)
    (d : Fin 3) : Circ ι :=
  ((Circ.ofList (preC W prep colQ chMd d)).seq (cCall d)).seq
    (Circ.ofList (postC W prep colQ chMd d))

/-- **The generalized elementary 3-call colour circuit `colourStepG`**: runs the 3 wrapped calls
in sequence, directly `Circ.Elem` with no `Circ.legal` on `cCall`. -/
noncomputable def colourStepG (prep colQ chMd : List (Gate ι)) (cCall : Fin 3 → Circ ι) :
    Circ ι :=
  ((callStep W prep colQ chMd cCall 0).seq (callStep W prep colQ chMd cCall 1)).seq
    (callStep W prep colQ chMd cCall 2)

/-- Effective operator of wrapped call `d`. -/
noncomputable def sOpG (U : Bits ι → Bits (FW h j) → Bits (FW h j) → Op (CW ⊕ CD))
    (cA : Bool → Fin h → Bool) (prep colQ chMd : List (Gate ι)) (d : Fin 3) : Op ι :=
  Circ.listOp (postC W prep colQ chMd d) * childSelOp W U cA *
    Circ.listOp (preC W prep colQ chMd d)

end Defs

/-! ### Injectivity, frames, read-only preservation, and `Elem`/counts of colour gates -/

variable {W : ColWires ι h j CW CD ColAnc}

lemma inpB_l1_injective (df : Bool) :
    Function.Injective (Sum.elim (inpB W) (l1W W df)) := by
  have hin : Function.Injective (inpB W) := by
    unfold inpB
    refine Function.Injective.comp ?_ eIB.symm.injective
    rintro (u | (u | u)) (v | (v | v)) hab
    · have := W.inj hab; simp_all [ColWires.md]
    · exact absurd hab (W.ne_of (by simp))
    · exact absurd hab (W.ne_of (by simp))
    · exact absurd hab (W.ne_of (by simp))
    · have := W.inj hab; simp_all [ColWires.coin, ColWires.nod]
    · exact absurd hab (W.ne_of (by simp))
    · exact absurd hab (W.ne_of (by simp))
    · exact absurd hab (W.ne_of (by simp))
    · have := W.inj hab; simp_all [ColWires.sel]
  rintro (a | a) (b | b) hab
  · rw [hin hab]
  · exfalso
    simp only [Sum.elim_inl, Sum.elim_inr, inpB, Function.comp_apply] at hab
    generalize eIB.symm a = u at hab
    rcases u with u | (u | u) <;> rcases b with b | b <;>
      exact W.ne_of (by simp) hab
  · exfalso
    simp only [Sum.elim_inl, Sum.elim_inr, inpB, Function.comp_apply] at hab
    generalize eIB.symm b = u at hab
    rcases u with u | (u | u) <;> rcases a with a | a <;>
      exact W.ne_of (by simp) hab.symm
  · simp only [Sum.elim_inr] at hab
    have h' := W.inj hab
    rcases a with a | a <;> rcases b with b | b <;> simp_all [l1W, ColWires.brReg, ColWires.anc]

lemma inpR_l3_injective :
    Function.Injective (Sum.elim (inpR W) (l3W W)) := by
  have hin : Function.Injective (inpR W) := by
    unfold inpR
    refine Function.Injective.comp ?_ (eIA (Fintype.card (WN h j CW))).symm.injective
    rintro (u | u) (v | v) hab
    · exact congrArg Sum.inl (Subsingleton.elim u v)
    · exact absurd hab (W.ne_of (by simp))
    · exact absurd hab (W.ne_of (by simp))
    · have h' := W.inj hab
      simp only [ColWires.nod, Sum.inl.injEq, Sum.inr.injEq] at h'
      exact congrArg Sum.inr (eWN.injective h')
  rintro (a | a) (b | b) hab
  · rw [hin hab]
  · exfalso
    simp only [Sum.elim_inl, Sum.elim_inr, inpR, Function.comp_apply] at hab
    generalize (eIA (Fintype.card (WN h j CW))).symm a = u at hab
    rcases u with u | u <;> rcases b with b | b <;>
      exact W.ne_of (by simp) hab
  · exfalso
    simp only [Sum.elim_inl, Sum.elim_inr, inpR, Function.comp_apply] at hab
    generalize (eIA (Fintype.card (WN h j CW))).symm b = u at hab
    rcases u with u | u <;> rcases a with a | a <;>
      exact W.ne_of (by simp) hab.symm
  · simp only [Sum.elim_inr] at hab
    rcases a with a | a <;> rcases b with b | b
    · exact congrArg (Sum.inr ∘ Sum.inl) (Subsingleton.elim a b)
    · exact absurd hab (W.ne_of (by simp))
    · exact absurd hab (W.ne_of (by simp))
    · have h' := W.inj hab
      simp_all [l3W, ColWires.reflReg, ColWires.reflAnc, ColWires.anc]

lemma listOp_coinH :
    Circ.listOp (coinH W) = liftOp W.gN (HcG 2 (Unit ⊕ XQ h j CW CD)) := by
  have e : coinH W = (Circ.hLayer (coinW 2 (Unit ⊕ XQ h j CW CD))).map (Gate.map W.gN) := by
    simp [coinH, Circ.hLayer, coinW, ColWires.gN, ColWires.coin, eP, List.ofFn_succ,
      List.finRange_succ, Gate.map]
  rw [e, Circ.listOp_map W.gN_injective]
  rfl

lemma elem_coinH : ∀ g ∈ coinH W, g.Elem := by
  intro g hg; simp only [coinH, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl <;> trivial

lemma elem_L1 (df : Bool) : ∀ g ∈ L1 W df, g.Elem :=
  elem_colLegalList (noT_ploadC _ _ _)

lemma classical_L1 (df : Bool) : ∀ g ∈ L1 W df, Circ.Classical g :=
  classical_colLegalList (ploadC_classical _ _ _)

lemma elem_czA : ∀ g ∈ czA W, g.Elem :=
  elem_colLegalList fun g hg => by simp [czARaw] at hg; subst hg; trivial

lemma elem_flipG : ∀ g ∈ flipG W, g.Elem := by
  intro g hg; simp only [flipG, List.mem_singleton] at hg; subst hg
  exact W.ne_of (by simp)

lemma classical_flipG : ∀ g ∈ flipG W, Circ.Classical g := by
  intro g hg; simp only [flipG, List.mem_singleton] at hg; subst hg; trivial

lemma elem_tailG : ∀ g ∈ tailG W, g.Elem :=
  elem_colLegalList fun g hg => by
    simp only [tailGRaw, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl <;> trivial

lemma elem_L3 : ∀ g ∈ L3 W, g.Elem :=
  elem_colLegalList (noT_ploadC _ _ _)

lemma classical_L3 : ∀ g ∈ L3 W, Circ.Classical g :=
  classical_colLegalList (ploadC_classical _ _ _)

lemma elem_reflL : ∀ g ∈ reflL W, g.Elem :=
  elem_append (elem_append elem_L3 fun g hg => by simp at hg; subst hg; trivial)
    (elem_reverse elem_L3)

lemma elem_signL : ∀ g ∈ signL W, g.Elem := by
  intro g hg; simp only [signL, List.mem_singleton] at hg; subst hg; trivial

lemma frame_coinH_touch : Circ.Frame (coinH W) W.Touch := by
  intro g hg w hw
  simp only [coinH, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl <;> simp only [Gate.wires, List.mem_singleton] at hw <;>
    subst hw <;> exact ⟨_, rfl⟩

lemma frame_coinH_mut : Circ.Frame (coinH W) W.Mut := by
  intro g hg w hw
  simp only [coinH, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl <;> simp only [Gate.wires, List.mem_singleton] at hw <;>
    subst hw <;> exact Or.inl ⟨_, rfl⟩

lemma frame_L1_inp (df : Bool) :
    Circ.Frame (L1 W df) (fun w => ∃ u, Sum.elim (inpB W) (l1W W df) u = w) :=
  frame_colLegalList (ploadC_frame _ _ _)

lemma frame_L1_touch (df : Bool) : Circ.Frame (L1 W df) W.Touch := by
  refine (frame_L1_inp df).mono ?_
  rintro w ⟨u, rfl⟩
  rcases u with u | u
  · simp only [Sum.elim_inl, inpB, Function.comp_apply]
    rcases eIB.symm u with x | (x | x) <;> exact ⟨_, rfl⟩
  · exact ⟨_, rfl⟩

lemma pres_L1_mut (df : Bool) : Supply.Pres (Circ.listOp (L1 W df)) W.Mut := by
  refine pres_of_listFn_pres (fun g hg => (classical_L1 df g hg).isH) fun z v hv => ?_
  rw [L1, L1Raw, listFn_colLegalList_classical (ploadC_classical _ _ _)]
  exact ploadC_pres_off (inpB_l1_injective df) (brQ df) z fun u hu => hv (Or.inr ⟨_, hu⟩)

lemma pres_L1_rev_mut (df : Bool) : Supply.Pres (Circ.listOp (L1 W df).reverse) W.Mut := by
  refine pres_of_listFn_pres (fun g hg => (Circ.classical_reverse (classical_L1 df) g hg).isH)
    fun z v hv => listFn_reverse_pres (fun y => ?_) z
  rw [L1, L1Raw, listFn_colLegalList_classical (ploadC_classical _ _ _)]
  exact ploadC_pres_off (inpB_l1_injective df) (brQ df) y fun u hu => hv (Or.inr ⟨_, hu⟩)

lemma frame_czA_touch : Circ.Frame (czA W) W.Touch := by
  refine frame_colLegalList ?_
  intro g hg w hw
  simp only [czARaw, List.mem_singleton] at hg; subst hg
  simp only [Gate.wires, List.mem_cons, List.not_mem_nil, or_false] at hw
  rcases hw with rfl | rfl <;> exact ⟨_, rfl⟩

lemma pres_czA_mut : Supply.Pres (Circ.listOp (czA W)) W.Mut := by
  rw [czA, listOp_colLegalList]
  refine pres_of_listFn_pres (fun g hg => by simp [czARaw] at hg; subst hg; rfl)
    fun _ _ _ => rfl

lemma frame_flipG_touch : Circ.Frame (flipG W) W.Touch := by
  intro g hg w hw
  simp only [flipG, List.mem_singleton] at hg; subst hg
  simp only [Gate.wires, List.mem_cons, List.not_mem_nil, or_false] at hw
  rcases hw with rfl | rfl <;> exact ⟨_, rfl⟩

lemma pres_flipG_mut : Supply.Pres (Circ.listOp (flipG W)) W.Mut := by
  refine pres_of_listFn_pres (fun g hg => (classical_flipG g hg).isH) fun z v hv => ?_
  simp only [flipG, Circ.listFn_cons, Circ.listFn_nil, Function.comp_apply, id, Gate.fn, cnotFun]
  split_ifs
  · rfl
  · exact Function.update_of_ne (fun h => hv (by rw [h]; exact Or.inl ⟨_, rfl⟩)) _ _

lemma frame_tailG_touch : Circ.Frame (tailG W) W.Touch := by
  refine frame_colLegalList ?_
  intro g hg w hw
  simp only [tailGRaw, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl <;>
    simp only [Gate.wires, List.mem_cons, List.not_mem_nil, or_false] at hw
  · rcases hw with rfl | rfl <;> exact ⟨_, rfl⟩
  · rcases hw with rfl | rfl <;> exact ⟨_, rfl⟩
  · subst hw; exact ⟨_, rfl⟩
  · subst hw; exact ⟨_, rfl⟩

lemma pres_tailG_mut : Supply.Pres (Circ.listOp (tailG W)) W.Mut := by
  rw [tailG, listOp_colLegalList]
  refine pres_of_listFn_pres (fun g hg => by
    simp only [tailGRaw, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl <;> rfl) fun z v hv => ?_
  simp only [tailGRaw, Circ.listFn_cons, Circ.listFn_nil, Function.comp_apply, id, Gate.fn, cnotFun]
  split_ifs
  · rfl
  · exact Function.update_of_ne (fun h => hv (by rw [h]; exact Or.inl ⟨_, rfl⟩)) _ _

lemma frame_L3_touch : Circ.Frame (L3 W) W.Touch := by
  refine (frame_colLegalList (ploadC_frame _ _ _)).mono ?_
  rintro w ⟨u, rfl⟩
  rcases u with u | u
  · simp only [Sum.elim_inl, inpR, Function.comp_apply]
    rcases (eIA (Fintype.card (WN h j CW))).symm u with x | x <;> exact ⟨_, rfl⟩
  · rcases u with u | u <;> exact ⟨_, rfl⟩

lemma pres_L3_mut : Supply.Pres (Circ.listOp (L3 W)) W.Mut := by
  refine pres_of_listFn_pres (fun g hg => (classical_L3 g hg).isH) fun z v hv => ?_
  rw [L3, L3Raw, listFn_colLegalList_classical (ploadC_classical _ _ _)]
  exact ploadC_pres_off inpR_l3_injective _ z fun u hu => by
    rcases u with u | u <;> exact hv (Or.inr ⟨_, hu⟩)

lemma pres_L3_rev_mut : Supply.Pres (Circ.listOp (L3 W).reverse) W.Mut := by
  refine pres_of_listFn_pres (fun g hg => (Circ.classical_reverse classical_L3 g hg).isH)
    fun z v hv => listFn_reverse_pres (fun y => ?_) z
  rw [L3, L3Raw, listFn_colLegalList_classical (ploadC_classical _ _ _)]
  exact ploadC_pres_off inpR_l3_injective _ y fun u hu => by
    rcases u with u | u <;> exact hv (Or.inr ⟨_, hu⟩)

lemma frame_reflL_touch : Circ.Frame (reflL W) W.Touch :=
  (frame_L3_touch.append fun g hg w hw => by
    simp only [List.mem_singleton] at hg; subst hg
    simp only [Gate.wires, List.mem_singleton] at hw; subst hw; exact ⟨_, rfl⟩).append
    frame_L3_touch.reverse

lemma pres_reflL_mut : Supply.Pres (Circ.listOp (reflL W)) W.Mut := by
  rw [reflL, Circ.listOp_append, Circ.listOp_append]
  refine pres_mul' pres_L3_rev_mut (pres_mul' ?_ pres_L3_mut)
  exact pres_of_listFn_pres (fun g hg => by simp at hg; subst hg; rfl) fun _ _ _ => rfl

lemma frame_signL_touch : Circ.Frame (signL W) W.Touch := by
  intro g hg w hw
  simp only [signL, List.mem_singleton] at hg; subst hg
  simp only [Gate.wires, List.mem_singleton] at hw; subst hw; exact ⟨_, rfl⟩

lemma pres_signL_mut : Supply.Pres (Circ.listOp (signL W)) W.Mut :=
  pres_of_listFn_pres (fun g hg => by simp [signL] at hg; subst hg; rfl) fun _ _ _ => rfl

lemma colQWire_imp_touch {w : ι} (hw : ColQWire W w) : W.Touch w := by
  rcases hw with rfl | rfl | ⟨i, rfl⟩ | ⟨i, rfl⟩ | rfl | ⟨a, rfl⟩ <;> exact ⟨_, rfl⟩

lemma chMdWire_imp_touch {w : ι} (hw : ChMdWire W w) : W.Touch w := by
  rcases hw with rfl | rfl | rfl | rfl <;> exact ⟨_, rfl⟩

lemma pres_colQ_mut {cA : Bool → Fin h → Bool} {colQ : List (Gate ι)}
    (hCol : ColQSpec W cA colQ) : Supply.Pres (Circ.listOp colQ) W.Mut :=
  pres_of_listFn_pres (fun g hg => (hCol.classical g hg).isH) fun z v hv =>
    hCol.pres_off z v (fun h => hv (h ▸ Or.inr ⟨_, rfl⟩)) (fun a h => hv (h ▸ Or.inr ⟨_, rfl⟩))

lemma pres_colQ_rev_mut {cA : Bool → Fin h → Bool} {colQ : List (Gate ι)}
    (hCol : ColQSpec W cA colQ) : Supply.Pres (Circ.listOp colQ.reverse) W.Mut :=
  pres_of_listFn_pres (fun g hg => (Circ.classical_reverse hCol.classical g hg).isH)
    fun z v hv => listFn_reverse_pres (fun y =>
      hCol.pres_off y v (fun h => hv (h ▸ Or.inr ⟨_, rfl⟩)) (fun a h => hv (h ▸ Or.inr ⟨_, rfl⟩))) z

lemma pres_chMd_mut {chMd : List (Gate ι)} (hChMd : ChMdSpec W chMd) :
    Supply.Pres (Circ.listOp chMd) W.Mut :=
  pres_of_listFn_pres (fun g hg => (hChMd.classical g hg).isH) fun z v hv =>
    hChMd.pres_off z v (fun h => hv (h ▸ Or.inr ⟨_, rfl⟩)) (fun h => hv (h ▸ Or.inr ⟨_, rfl⟩))

lemma pres_chMd_rev_mut {chMd : List (Gate ι)} (hChMd : ChMdSpec W chMd) :
    Supply.Pres (Circ.listOp chMd.reverse) W.Mut :=
  pres_of_listFn_pres (fun g hg => (Circ.classical_reverse hChMd.classical g hg).isH)
    fun z v hv => listFn_reverse_pres (fun y =>
      hChMd.pres_off y v (fun h => hv (h ▸ Or.inr ⟨_, rfl⟩)) (fun h => hv (h ▸ Or.inr ⟨_, rfl⟩))) z

lemma pres_prep_mut {cA : Bool → Fin h → Bool} {prep : List (Gate ι)}
    (hPrep : PrepSpec W cA prep) : Supply.Pres (Circ.listOp prep) W.Mut := by
  rw [hPrep.op_eq]
  exact pres_mono' (pres_blk _ _) fun v ⟨x, hx⟩ => hx ▸ W.qX_mut x

lemma pres_prep_rev_mut {cA : Bool → Fin h → Bool} {prep : List (Gate ι)}
    (hPrep : PrepSpec W cA prep) : Supply.Pres (Circ.listOp prep.reverse) W.Mut := by
  rw [hPrep.rev_op, hPrep.op_eq, blk_conjTranspose W.qX_injective
    (fun z v => by
      show prepT (cA (Function.extend W.qX v z W.adj)) = prepT (cA (z W.adj))
      rw [extend_apply_off fun ⟨x, hx⟩ => W.ne_of (by simp) hx])]
  exact pres_mono' (pres_blk _ _) fun v ⟨x, hx⟩ => hx ▸ W.qX_mut x

lemma pres_preMid_mut {cA : Bool → Fin h → Bool} {colQ chMd : List (Gate ι)}
    (hCol : ColQSpec W cA colQ) (hChMd : ChMdSpec W chMd) (df : Bool) :
    Supply.Pres (Circ.listOp (preMid W colQ chMd df)) W.Mut := by
  unfold preMid childPre
  simp only [Circ.listOp_append]
  exact pres_mul' (pres_mul' (pres_chMd_mut hChMd) (pres_colQ_mut hCol))
    (pres_mul' pres_czA_mut (pres_L1_mut df))

lemma pres_postMid_mut {cA : Bool → Fin h → Bool} {colQ chMd : List (Gate ι)}
    (hCol : ColQSpec W cA colQ) (hChMd : ChMdSpec W chMd) (df : Bool) :
    Supply.Pres (Circ.listOp (postMid W colQ chMd df)) W.Mut := by
  unfold postMid childPost
  simp only [Circ.listOp_append]
  exact pres_mul' (pres_L1_rev_mut df)
    (pres_mul' pres_tailG_mut (pres_mul' (pres_colQ_rev_mut hCol)
      (pres_mul' pres_flipG_mut (pres_chMd_rev_mut hChMd))))

lemma pres_execPre_mut {cA : Bool → Fin h → Bool} {prep colQ chMd : List (Gate ι)}
    (hPrep : PrepSpec W cA prep) (hCol : ColQSpec W cA colQ) (hChMd : ChMdSpec W chMd) (df : Bool) :
    Supply.Pres (Circ.listOp (execPre W prep colQ chMd df)) W.Mut := by
  unfold execPre
  simp only [Circ.listOp_append]
  exact pres_mul' (pres_preMid_mut hCol hChMd df)
    (pres_mul' (pres_prep_mut hPrep) (pres_of_frame frame_coinH_mut))

lemma pres_execPost_mut {cA : Bool → Fin h → Bool} {prep colQ chMd : List (Gate ι)}
    (hPrep : PrepSpec W cA prep) (hCol : ColQSpec W cA colQ) (hChMd : ChMdSpec W chMd) (df : Bool) :
    Supply.Pres (Circ.listOp (execPost W prep colQ chMd df)) W.Mut := by
  unfold execPost
  simp only [Circ.listOp_append]
  exact pres_mul' (pres_of_frame frame_coinH_mut)
    (pres_mul' (pres_prep_rev_mut hPrep) (pres_postMid_mut hCol hChMd df))

lemma pres_preC_mut {cA : Bool → Fin h → Bool} {prep colQ chMd : List (Gate ι)}
    (hPrep : PrepSpec W cA prep) (hCol : ColQSpec W cA colQ) (hChMd : ChMdSpec W chMd)
    (d : Fin 3) : Supply.Pres (Circ.listOp (preC W prep colQ chMd d)) W.Mut := by
  fin_cases d
  · exact pres_execPre_mut hPrep hCol hChMd false
  · dsimp only [preC]; rw [Circ.listOp_append]
    exact pres_mul' (pres_execPre_mut hPrep hCol hChMd true) pres_reflL_mut
  · dsimp only [preC]; rw [Circ.listOp_append]
    exact pres_mul' (pres_execPre_mut hPrep hCol hChMd false) pres_reflL_mut

lemma pres_postC_mut {cA : Bool → Fin h → Bool} {prep colQ chMd : List (Gate ι)}
    (hPrep : PrepSpec W cA prep) (hCol : ColQSpec W cA colQ) (hChMd : ChMdSpec W chMd)
    (d : Fin 3) : Supply.Pres (Circ.listOp (postC W prep colQ chMd d)) W.Mut := by
  fin_cases d
  · exact pres_execPost_mut hPrep hCol hChMd false
  · exact pres_execPost_mut hPrep hCol hChMd true
  · dsimp only [postC]; rw [Circ.listOp_append]
    exact pres_mul' pres_signL_mut (pres_execPost_mut hPrep hCol hChMd false)

lemma pres_sOpG_mut {U : Bits ι → Bits (FW h j) → Bits (FW h j) → Op (CW ⊕ CD)}
    {cA : Bool → Fin h → Bool} {prep colQ chMd : List (Gate ι)}
    (hPrep : PrepSpec W cA prep) (hCol : ColQSpec W cA colQ) (hChMd : ChMdSpec W chMd)
    (d : Fin 3) : Supply.Pres (sOpG W U cA prep colQ chMd d) W.Mut := by
  unfold sOpG childSelOp
  exact pres_mul' (pres_mul' (pres_postC_mut hPrep hCol hChMd d)
    (pres_mono' (pres_blk _ _) fun v ⟨x, hx⟩ => hx ▸ W.qCh_mut x))
    (pres_preC_mut hPrep hCol hChMd d)

lemma comm_preC_pending {cA : Bool → Fin h → Bool} {prep colQ chMd : List (Gate ι)}
    (hPrep : PrepSpec W cA prep) (hCol : ColQSpec W cA colQ) (hChMd : ChMdSpec W chMd)
    {Res : ι → Prop} [DecidablePred Res] (hRes : ∀ v, Res v → ¬W.Touch v)
    {P : Op ι} (hP : IsPendingOp W Res P) (d : Fin 3) :
    Commute (Circ.listOp (preC W prep colQ chMd d)) P := by
  have hprep : Commute (Circ.listOp prep) P := by
    rw [hPrep.op_eq]
    refine hP.comm_blk hRes W.qX_injective W.qX_mut fun z w => ?_
    show prepT (cA (Function.extend (Subtype.val : {v // Res v} → ι) w z W.adj)) =
      prepT (cA (z W.adj))
    rw [extend_apply_off fun ⟨a, ha⟩ => hRes a.1 a.2 (ha ▸ W.adj_touch)]
  have hpreMid : ∀ df, Commute (Circ.listOp (preMid W colQ chMd df)) P := fun df =>
    hP.comm_of_frame_pres hRes
      (((frame_L1_touch df).append frame_czA_touch).append
        ((hCol.frame.mono fun _ => colQWire_imp_touch).append
          (hChMd.frame.mono fun _ => chMdWire_imp_touch)))
      (pres_preMid_mut hCol hChMd df)
  have hcoin : Commute (Circ.listOp (coinH W)) P :=
    hP.comm_of_frame_pres hRes frame_coinH_touch (pres_of_frame frame_coinH_mut)
  have hrefl : Commute (Circ.listOp (reflL W)) P :=
    hP.comm_of_frame_pres hRes frame_reflL_touch pres_reflL_mut
  have hexec : ∀ df, Commute (Circ.listOp (execPre W prep colQ chMd df)) P := fun df => by
    unfold execPre; simp only [Circ.listOp_append]
    exact (hpreMid df).mul_left (hprep.mul_left hcoin)
  fin_cases d
  · exact hexec false
  · dsimp only [preC]; rw [Circ.listOp_append]; exact (hexec true).mul_left hrefl
  · dsimp only [preC]; rw [Circ.listOp_append]; exact (hexec false).mul_left hrefl

lemma comm_postC_pending {cA : Bool → Fin h → Bool} {prep colQ chMd : List (Gate ι)}
    (hPrep : PrepSpec W cA prep) (hCol : ColQSpec W cA colQ) (hChMd : ChMdSpec W chMd)
    {Res : ι → Prop} [DecidablePred Res] (hRes : ∀ v, Res v → ¬W.Touch v)
    {P : Op ι} (hP : IsPendingOp W Res P) (d : Fin 3) :
    Commute (Circ.listOp (postC W prep colQ chMd d)) P := by
  have hprepRev : Commute (Circ.listOp prep.reverse) P := by
    rw [hPrep.rev_op, hPrep.op_eq, blk_conjTranspose W.qX_injective
      (fun z v => by
        show prepT (cA (Function.extend W.qX v z W.adj)) = prepT (cA (z W.adj))
        rw [extend_apply_off fun ⟨x, hx⟩ => W.ne_of (by simp) hx])]
    refine hP.comm_blk hRes W.qX_injective W.qX_mut fun z w => ?_
    show (prepT (cA (Function.extend (Subtype.val : {v // Res v} → ι) w z W.adj)))ᴴ =
      (prepT (cA (z W.adj)))ᴴ
    rw [extend_apply_off fun ⟨a, ha⟩ => hRes a.1 a.2 (ha ▸ W.adj_touch)]
  have hpostMid : ∀ df, Commute (Circ.listOp (postMid W colQ chMd df)) P := fun df =>
    hP.comm_of_frame_pres hRes
      (((((hChMd.frame.mono fun _ => chMdWire_imp_touch).reverse.append frame_flipG_touch).append
        (hCol.frame.mono fun _ => colQWire_imp_touch).reverse).append frame_tailG_touch).append
        (frame_L1_touch df).reverse)
      (pres_postMid_mut hCol hChMd df)
  have hcoin : Commute (Circ.listOp (coinH W)) P :=
    hP.comm_of_frame_pres hRes frame_coinH_touch (pres_of_frame frame_coinH_mut)
  have hsign : Commute (Circ.listOp (signL W)) P :=
    hP.comm_of_frame_pres hRes frame_signL_touch pres_signL_mut
  have hexec : ∀ df, Commute (Circ.listOp (execPost W prep colQ chMd df)) P := fun df => by
    unfold execPost; simp only [Circ.listOp_append]
    exact hcoin.mul_left (hprepRev.mul_left (hpostMid df))
  fin_cases d
  · exact hexec false
  · exact hexec true
  · dsimp only [postC]; rw [Circ.listOp_append]; exact hsign.mul_left (hexec false)

lemma comm_childSelOp_pending {U : Bits ι → Bits (FW h j) → Bits (FW h j) → Op (CW ⊕ CD)}
    {cA : Bool → Fin h → Bool} {Res : ι → Prop} [DecidablePred Res]
    (hRes : ∀ v, Res v → ¬W.Touch v) (hU_res : Indep Res U)
    {P : Op ι} (hP : IsPendingOp W Res P) :
    Commute (childSelOp W U cA) P := by
  unfold childSelOp
  refine hP.comm_blk hRes W.qCh_injective W.qCh_mut fun z w => ?_
  have hU : U (Function.extend (Subtype.val : {v // Res v} → ι) w z) = U z :=
    readsOff_of_indep (fun a => a.2) hU_res z w
  have hoff : ∀ x : ColDom h j CW CD ColAnc,
      Function.extend (Subtype.val : {v // Res v} → ι) w z (W.e x) = z (W.e x) := fun x =>
    extend_apply_off fun ⟨a, ha⟩ => hRes a.1 a.2 (ha ▸ ⟨x, rfl⟩)
  have hp : Function.extend (Subtype.val : {v // Res v} → ι) w z ∘ W.p = z ∘ W.p :=
    funext fun v => hoff _
  have hr : Function.extend (Subtype.val : {v // Res v} → ι) w z ∘ W.r = z ∘ W.r :=
    funext fun v => hoff _
  simp only [hU, hp, hr, ColWires.adj, ColWires.md, ColWires.chAdj, ColWires.chEn, ColWires.chMd,
    ColWires.anc, hoff]

lemma comm_sOpG_pending {U : Bits ι → Bits (FW h j) → Bits (FW h j) → Op (CW ⊕ CD)}
    {cA : Bool → Fin h → Bool} {prep colQ chMd : List (Gate ι)}
    (hPrep : PrepSpec W cA prep) (hCol : ColQSpec W cA colQ) (hChMd : ChMdSpec W chMd)
    {Res : ι → Prop} [DecidablePred Res] (hRes : ∀ v, Res v → ¬W.Touch v)
    (hU_res : Indep Res U) {P : Op ι} (hP : IsPendingOp W Res P) (d : Fin 3) :
    Commute (sOpG W U cA prep colQ chMd d) P :=
  ((comm_postC_pending hPrep hCol hChMd hRes hP d).mul_left
    (comm_childSelOp_pending hRes hU_res hP)).mul_left
    (comm_preC_pending hPrep hCol hChMd hRes hP d)

/-! ### Operator correctness: child, middle, execution, reflection, sign, colour -/

/-- **The enabled child in normal form** on arbitrary ambient `ι` and arbitrary `(CW, CD)`,
using the reduced address `Node.altG`/`Node.altsG` and handling `colourQ` failure cleanly. -/
theorem child_nfG {U : Bits ι → Bits (FW h j) → Bits (FW h j) → Op (CW ⊕ CD)}
    (hU_mut : Indep W.Mut U) {cA : Bool → Fin h → Bool} {colQ chMd : List (Gate ι)}
    (hCol : ColQSpec W cA colQ) (hChMd : ChMdSpec W chMd) {Kc : Type*}
    (X : Matrix (Bits ι) Kc ℂ)
    (hX : ∀ z k, X z k ≠ 0 → z W.colOut = false ∧ (∀ a, z (W.colAnc a) = false) ∧
      z W.chAdj = false ∧ z W.chEn = false) :
    Circ.listOp (childPost W colQ chMd) *
        (childSelOp W U cA * (Circ.listOp (childPre colQ chMd) * X)) =
      mono (togG W cA) (fun _ => 1) * (blk W.qCh (achildG W U cA) * X) := by
  have hclPre : ∀ g ∈ childPre colQ chMd, Circ.Classical g := fun g hg => by
    rcases List.mem_append.1 hg with hg | hg
    · exact hCol.classical g hg
    · exact hChMd.classical g hg
  have hclPost : ∀ g ∈ childPost W colQ chMd, Circ.Classical g := fun g hg => by
    rcases List.mem_append.1 hg with hg | hg
    · rcases List.mem_append.1 hg with hg | hg
      · exact hChMd.classical g (List.mem_reverse.1 hg)
      · exact classical_flipG g hg
    · exact hCol.classical g (List.mem_reverse.1 hg)
  have hcol_qCh : Circ.Frame colQ (fun w => ¬∃ a, W.qCh a = w) :=
    hCol.frame.mono fun w hw ⟨a, ha⟩ => by
      rcases hw with rfl | rfl | ⟨i, rfl⟩ | ⟨i, rfl⟩ | rfl | ⟨b, rfl⟩ <;>
        rcases a with x | y <;> exact W.ne_of (by simp) ha
  have hchMd_qCh : Circ.Frame chMd (fun w => ¬∃ a, W.qCh a = w) :=
    hChMd.frame.mono fun w hw ⟨a, ha⟩ => by
      rcases hw with rfl | rfl | rfl | rfl <;>
        rcases a with x | y <;> exact W.ne_of (by simp) ha
  have hflip_qCh : Circ.Frame (flipG W) (fun w => ¬∃ a, W.qCh a = w) := by
    intro g hg w hw ⟨a, ha⟩
    simp only [flipG, List.mem_singleton] at hg; subst hg
    simp only [Gate.wires, List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl <;> rcases a with x | y <;> exact W.ne_of (by simp) ha
  have hfrPre : Circ.Frame (childPre colQ chMd) (fun w => ¬∃ a, W.qCh a = w) :=
    hcol_qCh.append hchMd_qCh
  have hfrPost : Circ.Frame (childPost W colQ chMd) (fun w => ¬∃ a, W.qCh a = w) :=
    (hchMd_qCh.reverse.append hflip_qCh).append hcol_qCh.reverse
  unfold childSelOp
  rw [Circ.listOp_classical _ hclPre, Circ.listOp_classical _ hclPost,
    ← Matrix.mul_assoc (blk _ _), blk_mul_mono W.qCh_injective (offQ_listFn _ hfrPre)
      (readsOff_const _),
    Matrix.mul_assoc, ← Matrix.mul_assoc (mono _ _), mono_mul_mono]
  have hcond : ReadsOff W.qCh (fun z => z (W.brOut 0) && colY (cA (z W.adj)) (z ∘ W.gY)) := by
    intro z v
    show (Function.extend W.qCh v z (W.brOut 0) &&
      colY (cA (Function.extend W.qCh v z W.adj)) (Function.extend W.qCh v z ∘ W.gY)) = _
    rw [extend_qCh_apply_ne W z v (fun x => W.qCh_ne_brOut x 0),
      extend_qCh_apply_ne W z v W.qCh_ne_adj, gY_extend_qCh, colY_extend]
  have hgq : ¬∃ a, W.qCh a = W.g := fun ⟨a, ha⟩ => W.qCh_ne_g a ha
  refine nf_mul_eq W.qCh_injective ((offQ_listFn _ hfrPost).comp (offQ_listFn _ hfrPre))
    (offQ_condX hgq hcond) (fun _ _ => rfl) (readsOff_const _) X _ hX ?_
  rintro z ⟨hco, hca, hcha, hche⟩
  set y1 := Circ.listFn colQ z with hy1
  set y2 := Circ.listFn chMd y1 with hy2
  have hy1_eq : y1 = Function.update z W.colOut
      (z (W.brOut 0) && decide (colOf (z ∘ W.p) (z ∘ W.r) = cA (z W.adj))) :=
    hCol.eval_clean z hco hca
  have hy1_co : y1 W.colOut =
      (z (W.brOut 0) && decide (colOf (z ∘ W.p) (z ∘ W.r) = cA (z W.adj))) := by
    rw [hy1_eq, Function.update_self]
  have hg_not_colQ : ¬ColQWire W W.g := by
    rintro (h | h | ⟨i, h⟩ | ⟨i, h⟩ | h | ⟨a, h⟩) <;> exact W.ne_of (by simp) h
  have hflip_fn : Circ.listFn (flipG W) y1 = condX (y1 W.colOut) W.g y1 := by
    have hcg : W.colOut ≠ W.g := W.ne_of (by simp)
    simp only [flipG, Circ.listFn_cons, Circ.listFn_nil, Function.comp_apply, id, Gate.fn,
      cnotFun, if_neg hcg]
    cases hy : y1 W.colOut <;> simp [condX, xFun]
  have hcolY_eq : colY (cA (z W.adj)) (z ∘ W.gY) =
      decide (colOf (z ∘ W.p) (z ∘ W.r) = cA (z W.adj)) := rfl
  refine ⟨?_, by simp, ?_⟩
  · -- permutation
    show Circ.listFn (childPost W colQ chMd) (Circ.listFn (childPre colQ chMd) z) = togG W cA z
    simp only [childPre, childPost, Circ.listFn_append, Function.comp_apply]
    rw [← hy1, Circ.listFn_reverse_apply, hflip_fn,
      listFn_condX_comm hCol.frame.reverse hg_not_colQ, hy1_co, hy1, Circ.listFn_reverse_apply,
      ← hcolY_eq]
    rfl
  · -- child operator via `Node.altsG_altG`
    show execOp (altsG (U (Circ.listFn (childPre colQ chMd) z))
        (cA (Circ.listFn (childPre colQ chMd) z W.adj))
        (altG (Circ.listFn (childPre colQ chMd) z ∘ W.p)
          (Circ.listFn (childPre colQ chMd) z ∘ W.r)))
        (Circ.listFn (childPre colQ chMd) z W.chAdj)
        (Circ.listFn (childPre colQ chMd) z W.chEn) = achildG W U cA z
    simp only [childPre, Circ.listFn_append, Function.comp_apply, ← hy1, ← hy2]
    have hU2 : U y2 = U z := by
      apply hU_mut
      intro v hv
      rw [hy2, hChMd.pres_off y1 v (fun h => hv (h ▸ Or.inr ⟨_, rfl⟩))
        (fun h => hv (h ▸ Or.inr ⟨_, rfl⟩)),
        hy1, hCol.pres_off z v (fun h => hv (h ▸ Or.inr ⟨_, rfl⟩))
          (fun a h => hv (h ▸ Or.inr ⟨_, rfl⟩))]
    have hadj2 : y2 W.adj = z W.adj := by
      rw [hy2, hChMd.pres_off y1 W.adj (W.ne_of (by simp)) (W.ne_of (by simp)),
        hy1, hCol.pres_off z W.adj (W.ne_of (by simp)) (fun _ => W.ne_of (by simp))]
    have hp2 : y2 ∘ W.p = z ∘ W.p := funext fun i => by
      simp only [Function.comp_apply]
      rw [hy2, hChMd.pres_off y1 (W.p i) (W.ne_of (by simp)) (W.ne_of (by simp)),
        hy1, hCol.pres_off z (W.p i) (W.ne_of (by simp)) (fun _ => W.ne_of (by simp))]
    have hr2 : y2 ∘ W.r = z ∘ W.r := funext fun i => by
      simp only [Function.comp_apply]
      rw [hy2, hChMd.pres_off y1 (W.r i) (W.ne_of (by simp)) (W.ne_of (by simp)),
        hy1, hCol.pres_off z (W.r i) (W.ne_of (by simp)) (fun _ => W.ne_of (by simp))]
    have hy1_cha : y1 W.chAdj = false := by
      rw [hy1, hCol.pres_off z W.chAdj (W.ne_of (by simp)) (fun _ => W.ne_of (by simp)), hcha]
    have hy1_che : y1 W.chEn = false := by
      rw [hy1, hCol.pres_off z W.chEn (W.ne_of (by simp)) (fun _ => W.ne_of (by simp)), hche]
    have hy1_g : y1 W.g = z W.g := by
      rw [hy1, hCol.pres_off z W.g (W.ne_of (by simp)) (fun _ => W.ne_of (by simp))]
    obtain ⟨hmdA, hmdE⟩ := hChMd.eval_clean y1 hy1_cha hy1_che
    rw [hU2, hadj2, hp2, hr2, hy2, hmdA, hmdE, hy1_g, hy1_co]
    unfold achildG AQ selA
    by_cases hq : z (W.brOut 0) = true
    · by_cases hc : colOf (z ∘ W.p) (z ∘ W.r) = cA (z W.adj)
      · have hdec : decide (colOf (z ∘ W.p) (z ∘ W.r) = cA (z W.adj)) = true :=
          decide_eq_true hc
        rw [hq, hdec, Bool.true_and, altsG_altG (U z) hc]
        have hcol' : colourQ (cA (z W.adj)) ((z ∘ W.gY) ∘ Sum.inr) = true := hdec
        have hg' : ((z ∘ W.gY) ∘ Sum.inr) gW = z W.g := rfl
        have hp' : ((z ∘ W.gY) ∘ Sum.inr) ∘ pW = z ∘ W.p := rfl
        have hr' : ((z ∘ W.gY) ∘ Sum.inr) ∘ rW = z ∘ W.r := rfl
        rw [if_pos rfl, hcol', if_pos rfl, hg', hp', hr']
        cases z W.g <;> simp [execOp]
      · have hdec : decide (colOf (z ∘ W.p) (z ∘ W.r) = cA (z W.adj)) = false :=
          decide_eq_false hc
        rw [hq, hdec, Bool.and_false, execOp_disabled]
        have hcol' : colourQ (cA (z W.adj)) ((z ∘ W.gY) ∘ Sum.inr) = false := hdec
        simp [hcol']
    · have hqf : z (W.brOut 0) = false := Bool.eq_false_iff.2 hq
      rw [hqf, Bool.false_and, execOp_disabled]
      simp

lemma listFn_L1_out (df : Bool) (z : Bits ι) (hz : ∀ v, z (W.brReg v) = false) (o : Fin 6) :
    Circ.listFn (L1 W df) z (W.brOut o) =
      brSpec df (z W.adj) (z W.en) (z ∘ W.coin) (z ∘ W.sel) o := by
  rw [L1, L1Raw, listFn_colLegalList_classical (ploadC_classical _ _ _)]
  have e := ploadC_apply_out (inpB_l1_injective (W := W) df) (brQ df) z (fun v => hz _) o
  have e2 : z ∘ inpB W = (z ∘ Sum.elim W.md (Sum.elim W.coin W.sel)) ∘ eIB.symm := rfl
  rw [e2, brQ_eval_inp] at e
  exact e

lemma listFn_L1_off (df : Bool) (z : Bits ι) (w : ι) (hw : ∀ v, W.brReg v ≠ w) :
    Circ.listFn (L1 W df) z w = z w := by
  rw [L1, L1Raw, listFn_colLegalList_classical (ploadC_classical _ _ _)]
  exact ploadC_pres_off (inpB_l1_injective df) (brQ df) z fun v => hw _

private lemma frame_L1_qCh (df : Bool) :
    Circ.Frame (L1 W df) (fun w => ¬∃ a, W.qCh a = w) :=
  (frame_L1_inp df).mono fun w ⟨u, hu⟩ ⟨a, ha⟩ => by
    subst hu
    rcases u with u | u
    · simp only [Sum.elim_inl, inpB, Function.comp_apply] at ha
      generalize eIB.symm u = v at ha
      rcases v with x | (x | x) <;> rcases a with c | d <;> exact W.ne_of (by simp) ha
    · rcases u with u | u <;> rcases a with c | d <;> exact W.ne_of (by simp) ha

private lemma frame_czARaw_qCh : Circ.Frame (czARaw W) (fun w => ¬∃ a, W.qCh a = w) := by
  intro g hg w hw ⟨a, ha⟩
  simp only [czARaw, List.mem_singleton] at hg; subst hg
  simp only [Gate.wires, List.mem_cons, List.not_mem_nil, or_false] at hw
  rcases hw with rfl | rfl <;> rcases a with c | d <;> exact W.ne_of (by simp) ha

private lemma frame_tailGRaw_qCh : Circ.Frame (tailGRaw W) (fun w => ¬∃ a, W.qCh a = w) := by
  intro g hg w hw ⟨a, ha⟩
  simp only [tailGRaw, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl <;>
    simp only [Gate.wires, List.mem_cons, List.not_mem_nil, or_false] at hw <;>
    rcases hw with rfl | rfl <;> rcases a with c | d <;> exact W.ne_of (by simp) ha

private lemma readsOff_ctlG {β : Type} (F : Bits (Fin 4) → Bool → Bool → Bits (Fin 2) → β) :
    ReadsOff W.qCh (fun z => F (z ∘ W.sel) (z W.adj) (z W.en) (z ∘ W.coin)) := by
  intro z v
  have e1 : Function.extend W.qCh v z ∘ W.sel = z ∘ W.sel :=
    funext fun s => extend_qCh_apply_ne W z v (fun x => W.qCh_ne_sel x s)
  have e2 : Function.extend W.qCh v z ∘ W.coin = z ∘ W.coin :=
    funext fun c => extend_qCh_apply_ne W z v (fun x => W.qCh_ne_coin x c)
  show F _ _ _ _ = F _ _ _ _
  rw [e1, e2, extend_qCh_apply_ne W z v W.qCh_ne_adj, extend_qCh_apply_ne W z v W.qCh_ne_en]

private lemma offQ_togG (cA : Bool → Fin h → Bool) : OffQ W.qCh (togG W cA) := by
  refine offQ_condX (fun ⟨a, ha⟩ => W.qCh_ne_g a ha) fun z v => ?_
  show (Function.extend W.qCh v z (W.brOut 0) &&
    colY (cA (Function.extend W.qCh v z W.adj)) (Function.extend W.qCh v z ∘ W.gY)) = _
  rw [extend_qCh_apply_ne W z v (fun x => W.qCh_ne_brOut x 0),
    extend_qCh_apply_ne W z v W.qCh_ne_adj, gY_extend_qCh, colY_extend]

private lemma offQ_πG (cA : Bool → Fin h → Bool) : OffQ W.qCh (πG W cA) := by
  refine offQ_condX2 (fun ⟨a, ha⟩ => W.qCh_ne_flag a ha) (fun ⟨a, ha⟩ => W.qCh_ne_g a ha)
    (readsOff_ctlG fun s _ k b => fEn (σOf s) k b) fun z v => ?_
  have hc := readsOff_ctlG (W := W) (fun s a k b => (qEn (σOf s) k b, a)) z v
  simp only [Prod.mk.injEq] at hc
  show (qEn _ _ _ && colY (cA _) _) = _
  rw [hc.1, hc.2, gY_extend_qCh, colY_extend]

private lemma readsOff_θG (cA : Bool → Fin h → Bool) (df : Bool) :
    ReadsOff W.qCh (θG W cA df) := by
  intro z v
  have hc := readsOff_ctlG (W := W) (fun s a k b => (σOf s, a, k, b)) z v
  simp only [Prod.mk.injEq] at hc
  unfold θG
  rw [hc.1, hc.2.1, hc.2.2.1, hc.2.2.2, gY_extend_qCh, readsOff_θB]

private lemma listFn_tailGRaw (y : Bits ι) :
    Circ.listFn (tailGRaw W) y = condX (y (W.brOut 3)) W.flag y := by
  have h3f : W.brOut 3 ≠ W.flag := W.ne_of (by simp)
  simp only [tailGRaw, Circ.listFn_cons, Circ.listFn_nil, Function.comp_apply, id, Gate.fn,
    cnotFun, if_neg h3f]
  cases hy' : y (W.brOut 3) <;> simp [condX, xFun]

private lemma listPh_czARaw (y : Bits ι) :
    Circ.listPh (czARaw W) y = if y (W.brOut 1) && y W.g then -1 else 1 := by
  simp [czARaw, Circ.listPh, Gate.ph, czPhase]

private lemma listPh_tailGRaw (y : Bits ι) :
    Circ.listPh (tailGRaw W) y =
      (if y (W.brOut 5) then -1 else 1) * (if y (W.brOut 4) then Complex.I else 1) *
        (if y (W.brOut 2) && y W.g then -1 else 1) := by
  have h3f : W.brOut 3 ≠ W.flag := W.ne_of (by simp)
  have h4 : W.brOut 4 ≠ W.flag := W.ne_of (by simp)
  have h5 : W.brOut 5 ≠ W.flag := W.ne_of (by simp)
  simp only [tailGRaw, Circ.listPh, Gate.ph, Gate.fn, id, czPhase, phaseOn, cnotFun, if_neg h3f]
  rw [Function.update_of_ne h4, Function.update_of_ne h5]
  ring

private lemma flag_not_L1 (df : Bool) : ¬∃ u, Sum.elim (inpB W) (l1W W df) u = W.flag := by
  rintro ⟨u, hu⟩
  rcases u with u | u
  · simp only [Sum.elim_inl, inpB, Function.comp_apply] at hu
    generalize eIB.symm u = v at hu
    rcases v with x | (x | x) <;> exact W.ne_of (by simp) hu
  · exact W.ne_of (by simp) hu

private lemma g_not_L1 (df : Bool) : ¬∃ u, Sum.elim (inpB W) (l1W W df) u = W.g := by
  rintro ⟨u, hu⟩
  rcases u with u | u
  · simp only [Sum.elim_inl, inpB, Function.comp_apply] at hu
    generalize eIB.symm u = v at hu
    rcases v with x | (x | x) <;> exact W.ne_of (by simp) hu
  · exact W.ne_of (by simp) hu

private lemma mid_phase_eqG (cA : Bool → Fin h → Bool) (df : Bool) (lz z : Bits ι)
    (hout : ∀ o, lz (W.brOut o) = brSpec df (z W.adj) (z W.en) (z ∘ W.coin) (z ∘ W.sel) o)
    (hy : lz ∘ W.gY = z ∘ W.gY) (hadj : lz W.adj = z W.adj) (hg : lz W.g = z W.g) :
    (1 : ℂ) * (Circ.listPh (tailGRaw W) (togG W cA (Circ.listFn (czARaw W) lz)) *
      (1 * (Circ.listPh (czARaw W) lz * 1))) = θG W cA df z := by
  have h5g : W.brOut 5 ≠ W.g := W.ne_of (by simp)
  have h4g : W.brOut 4 ≠ W.g := W.ne_of (by simp)
  have h2g : W.brOut 2 ≠ W.g := W.ne_of (by simp)
  change (1 : ℂ) * (Circ.listPh (tailGRaw W) (togG W cA lz) *
    (1 * (Circ.listPh (czARaw W) lz * 1))) = θG W cA df z
  rw [listPh_czARaw, listPh_tailGRaw]
  unfold togG
  rw [hout 0, hadj, hy, condX_apply_ne _ h5g, condX_apply_ne _ h4g, condX_apply_ne _ h2g,
    condX_apply_self, hout 1, hout 2, hout 4, hout 5, hg, brSpec_1, brSpec_2, brSpec_4, brSpec_5]
  unfold θG θB θZ
  have hyg : (z ∘ W.gY) (Sum.inr gW) = z W.g := rfl
  simp only [brPh_spec, πQ_apply_gW, hyg]
  exact phase_id _ _ _ _ _ _

/-- **The middle of one execution equals `midSelOp`** on inputs with clean local branch/colour/mode
ancillas. -/
theorem mid_eqG {U : Bits ι → Bits (FW h j) → Bits (FW h j) → Op (CW ⊕ CD)}
    (hU_mut : Indep W.Mut U) {cA : Bool → Fin h → Bool} {colQ chMd : List (Gate ι)}
    (hCol : ColQSpec W cA colQ) (hChMd : ChMdSpec W chMd) (df : Bool) {Kc : Type*}
    (Y : Matrix (Bits ι) Kc ℂ)
    (hY : ∀ z k, Y z k ≠ 0 → (∀ v, z (W.brReg v) = false) ∧ z W.colOut = false ∧
      (∀ a, z (W.colAnc a) = false) ∧ z W.chAdj = false ∧ z W.chEn = false) :
    Circ.listOp (postMid W colQ chMd df) *
        (childSelOp W U cA * (Circ.listOp (preMid W colQ chMd df) * Y)) =
      midSelOp W U cA df * Y := by
  have hcz_noH : Circ.NoH (czARaw W) := fun g hg => by simp [czARaw] at hg; subst hg; rfl
  have hcz_fn : ∀ y : Bits ι, Circ.listFn (czARaw W) y = y := fun _ => rfl
  have htail_noH : Circ.NoH (tailGRaw W) := fun g hg => by
    simp only [tailGRaw, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl <;> rfl
  have hX : ∀ z k, (Circ.listOp (czA W) * (Circ.listOp (L1 W df) * Y)) z k ≠ 0 →
      z W.colOut = false ∧ (∀ a, z (W.colAnc a) = false) ∧
        z W.chAdj = false ∧ z W.chEn = false := by
    intro z k hz
    rw [czA, listOp_colLegalList, Circ.listOp_eq_mono _ hcz_noH] at hz
    obtain ⟨b, rfl, hb⟩ := support_mono_mul hz
    rw [Circ.listOp_classical _ (classical_L1 df)] at hb
    obtain ⟨c, rfl, hc⟩ := support_mono_mul hb
    obtain ⟨-, hco, hca, hcha, hche⟩ := hY c k hc
    refine ⟨?_, fun a => ?_, ?_, ?_⟩
    · rw [listFn_L1_off df c W.colOut (fun v => W.ne_of (by simp)), hco]
    · rw [listFn_L1_off df c (W.colAnc a) (fun v => W.ne_of (by simp)), hca]
    · rw [listFn_L1_off df c W.chAdj (fun v => W.ne_of (by simp)), hcha]
    · rw [listFn_L1_off df c W.chEn (fun v => W.ne_of (by simp)), hche]
  rw [postMid, preMid, Circ.listOp_append, Circ.listOp_append, Circ.listOp_append,
    Circ.listOp_append]
  simp only [Matrix.mul_assoc]
  rw [child_nfG hU_mut hCol hChMd _ hX, czA, listOp_colLegalList, tailG, listOp_colLegalList,
    Circ.listOp_eq_mono _ hcz_noH, Circ.listOp_eq_mono _ htail_noH,
    Circ.listOp_classical _ (classical_L1 df),
    Circ.listOp_classical _ (Circ.classical_reverse (classical_L1 df)),
    chain_nf W.qCh_injective _ Y (offQ_listFn _ (frame_L1_qCh df))
      (offQ_listFn _ frame_czARaw_qCh) (readsOff_const _) (readsOff_listPh _ frame_czARaw_qCh),
    midSelOp_nf, Matrix.mul_assoc]
  refine nf_mul_eq W.qCh_injective ?_ (offQ_πG cA) ?_ (readsOff_θG cA df) Y _ hY ?_
  · exact (offQ_listFn _ (frame_L1_qCh df).reverse).comp ((offQ_listFn _ frame_tailGRaw_qCh).comp
      ((offQ_togG cA).comp ((offQ_listFn _ frame_czARaw_qCh).comp
        (offQ_listFn _ (frame_L1_qCh df)))))
  · have o0 := offQ_listFn _ (frame_L1_qCh (W := W) df)
    have o1 := offQ_listFn _ (frame_czARaw_qCh (W := W))
    have o2 := offQ_togG (W := W) cA
    have r1 := readsOff_listPh _ (frame_czARaw_qCh (W := W))
    have r3 := readsOff_listPh _ (frame_tailGRaw_qCh (W := W))
    intro z v
    simp only [Function.comp_apply]
    rw [o0 z v, o1 _ v, o2 _ v, r3, r1]
  rintro z ⟨hl1, -, -, -, -⟩
  set lz := Circ.listFn (L1 W df) z with hlz
  have hout : ∀ o, lz (W.brOut o) = brSpec df (z W.adj) (z W.en) (z ∘ W.coin) (z ∘ W.sel) o :=
    listFn_L1_out df z hl1
  have hoff : ∀ w, (∀ v, W.brReg v ≠ w) → lz w = z w := listFn_L1_off df z
  have hy : lz ∘ W.gY = z ∘ W.gY := funext fun w => hoff (W.gY w) (fun v => W.ne_of (by simp))
  have hadj : lz W.adj = z W.adj := hoff W.adj (fun v => W.ne_of (by simp))
  have hg : lz W.g = z W.g := hoff W.g (fun v => W.ne_of (by simp))
  refine ⟨?_, ?_, ?_⟩
  · -- permutation
    have h3g : W.brOut 3 ≠ W.g := W.ne_of (by simp)
    simp only [Function.comp_apply, ← hlz, hcz_fn, listFn_tailGRaw]
    unfold togG
    rw [hout 0, hadj, hy, condX_apply_ne _ h3g, hout 3,
      listFn_condX_comm (frame_L1_inp df).reverse (flag_not_L1 df),
      listFn_condX_comm (frame_L1_inp df).reverse (g_not_L1 df), hlz, Circ.listFn_reverse_apply]
    rfl
  · -- phase
    simp only [Function.comp_apply, ← hlz]
    exact mid_phase_eqG cA df lz z hout hy hadj hg
  · -- child operator
    simp only [Function.comp_apply, ← hlz, hcz_fn]
    unfold achildG AG
    have hUlz : U lz = U z := hU_mut lz z fun v hv => hoff v (fun u hu => hv (Or.inr ⟨_, hu⟩))
    rw [hUlz, hadj, hout 0, hy]
    rfl

/-- **One execution logically equals `coinH * prepᴴ * midSelOp * prep * coinH`.** -/
theorem exSelOp_eq (W : ColWires ι h j CW CD ColAnc)
    (U : Bits ι → Bits (FW h j) → Bits (FW h j) → Op (CW ⊕ CD)) (hU_mut : Indep W.Mut U)
    (cA : Bool → Fin h → Bool) {prep : List (Gate ι)} (hPrep : PrepSpec W cA prep) (df : Bool) :
    exSelOp W U cA df =
      Circ.listOp (coinH W) * (Circ.listOp prep)ᴴ * midSelOp W U cA df *
        Circ.listOp prep * Circ.listOp (coinH W) := by
  let i2 : XQ h j CW CD → Fin 2 ⊕ (Unit ⊕ XQ h j CW CD) := Sum.inr ∘ Sum.inr
  have hi2 : Function.Injective i2 := Sum.inr_injective.comp Sum.inr_injective
  have hcoin : Circ.listOp (coinH W) =
      blk W.nod fun _ => liftOp eP (HcG 2 (Unit ⊕ XQ h j CW CD)) := by
    rw [listOp_coinH, show W.gN = W.nod ∘ (eP : Fin 2 ⊕ (Unit ⊕ XQ h j CW CD) ≃ _) from rfl,
      liftOp_comp W.nod_injective eP.injective, liftOp_eq_blk W.nod_injective]
  have hprep_nod : Circ.listOp prep =
      blk W.nod fun z => liftOp eP (liftOp i2 (prepT (cA (z W.adj)))) := by
    rw [hPrep.op_eq]
    ext z' z
    rw [blk_apply, blk_apply, liftOp_apply eP.injective, liftOp_apply hi2]
    have hqX : W.qX = W.nod ∘ ((eP : Fin 2 ⊕ (Unit ⊕ XQ h j CW CD) ≃ _) ∘ i2) := rfl
    simp only [hqX, agreeOff_comp_iff W.nod_injective, agreeOff_comp_iff eP.injective]
    split_ifs <;> first | rfl | simp_all
  have hprep_adj_nod : (Circ.listOp prep)ᴴ =
      blk W.nod fun z => (liftOp eP (liftOp i2 (prepT (cA (z W.adj)))))ᴴ := by
    rw [hprep_nod, blk_conjTranspose W.nod_injective (fun z v => by rw [extend_nod_adj])]
  have hRU : ReadsOff W.nod U := readsOff_of_indep W.nod_mut hU_mut
  have hRm : ReadsOff W.nod (fun z => liftOp eP (selectOp fun b =>
      brImpl (selT (U z) (cA (z W.adj))) ZQ (σOf (z ∘ W.sel)) (xor (z W.adj) df) (z W.en) b)) := by
    intro z v
    show liftOp eP (selectOp fun b =>
        brImpl (selT (U (Function.extend W.nod v z)) (cA (Function.extend W.nod v z W.adj))) ZQ
          (σOf (Function.extend W.nod v z ∘ W.sel)) (xor (Function.extend W.nod v z W.adj) df)
          (Function.extend W.nod v z W.en) b) = _
    rw [hRU z v, extend_nod_adj, extend_nod_sel, extend_nod_en]
  have hRp : ReadsOff W.nod (fun z => liftOp eP (liftOp i2 (prepT (cA (z W.adj))))) :=
    fun z v => by dsimp only; rw [extend_nod_adj]
  have hRpa : ReadsOff W.nod (fun z => (liftOp eP (liftOp i2 (prepT (cA (z W.adj)))))ᴴ) :=
    fun z v => by dsimp only; rw [extend_nod_adj]
  have hRc : ReadsOff W.nod (fun _ : Bits ι => liftOp eP (HcG 2 (Unit ⊕ XQ h j CW CD))) :=
    readsOff_const _
  rw [hcoin, hprep_adj_nod, hprep_nod]
  unfold exSelOp midSelOp avgImpl
  rw [blk_mul_blk W.nod_injective hRc,
    blk_mul_blk W.nod_injective (readsOff_mul hRc hRpa),
    blk_mul_blk W.nod_injective (readsOff_mul (readsOff_mul hRc hRpa) hRm),
    blk_mul_blk W.nod_injective
      (readsOff_mul (readsOff_mul (readsOff_mul hRc hRpa) hRm) hRp)]
  congr 1; funext z
  simp only [i2, brImpl_QT, selectOp_eq_selOpG, selOpG_conj]
  simp only [liftOp_comp Sum.inr_injective Sum.inr_injective,
    liftOp_mul eP.injective, liftOp_conjTranspose eP.injective, Matrix.mul_assoc]

/-- **One execution equals `exSelOp`** on inputs with clean local ancillas. -/
theorem exec_eqG {U : Bits ι → Bits (FW h j) → Bits (FW h j) → Op (CW ⊕ CD)}
    (hU_mut : Indep W.Mut U) {cA : Bool → Fin h → Bool} {prep colQ chMd : List (Gate ι)}
    (hPrep : PrepSpec W cA prep) (hCol : ColQSpec W cA colQ) (hChMd : ChMdSpec W chMd)
    (df : Bool) {Kc : Type*} (X : Matrix (Bits ι) Kc ℂ)
    (hX : ∀ z k, X z k ≠ 0 → (∀ v, z (W.brReg v) = false) ∧ z W.colOut = false ∧
      (∀ a, z (W.colAnc a) = false) ∧ z W.chAdj = false ∧ z W.chEn = false) :
    Circ.listOp (execPost W prep colQ chMd df) *
        (childSelOp W U cA * (Circ.listOp (execPre W prep colQ chMd df) * X)) =
      exSelOp W U cA df * X := by
  have hY : ∀ z k, (Circ.listOp prep * (Circ.listOp (coinH W) * X)) z k ≠ 0 →
      (∀ v, z (W.brReg v) = false) ∧ z W.colOut = false ∧
        (∀ a, z (W.colAnc a) = false) ∧ z W.chAdj = false ∧ z W.chEn = false := by
    have hP : Supply.Pres (Circ.listOp prep * Circ.listOp (coinH W)) (fun v => ∃ x, W.nod x = v) := by
      refine pres_mul' ?_ ?_
      · rw [hPrep.op_eq]
        exact pres_mono' (pres_blk _ _) fun v ⟨x, hx⟩ => ⟨_, hx⟩
      · exact pres_of_frame (by
          intro g hg w hw
          simp only [coinH, List.mem_cons, List.not_mem_nil, or_false] at hg
          rcases hg with rfl | rfl <;> simp only [Gate.wires, List.mem_singleton] at hw <;>
            subst hw <;> exact ⟨_, rfl⟩)
    rw [← Matrix.mul_assoc]
    refine supp_mul_of_pres hP ?_ hX
    intro z z' hzz
    have hanc : ∀ a : ColAncDom h j CW ColAnc, z (W.anc a) = z' (W.anc a) := fun a =>
      hzz _ fun ⟨x, hx⟩ => W.ne_of (by simp) hx
    simp only [ColWires.brReg, ColWires.colOut, ColWires.colAnc, ColWires.chAdj, ColWires.chEn,
      ColWires.chMd, hanc]
  rw [execPost, execPre, Circ.listOp_append, Circ.listOp_append, Circ.listOp_append,
    Circ.listOp_append]
  simp only [Matrix.mul_assoc]
  rw [mid_eqG hU_mut hCol hChMd df _ hY, exSelOp_eq W U hU_mut cA hPrep df, hPrep.rev_op]
  simp only [Matrix.mul_assoc]

lemma reflSelOp_mono :
    reflSelOp W = mono id fun z =>
      if z W.en && decide (∀ w : WN h j CW, z (W.nod (.inl w)) = false) then -1 else 1 := by
  unfold reflSelOp
  rw [AmpRefl.cleanRefl_Jw]
  ext z' z
  rw [blk_apply, mono_apply]
  dsimp only [id]
  by_cases h : z' = z
  · subst h
    rw [if_pos (AgreeOff.refl _ _), if_pos rfl]
    by_cases hk : z' W.en = true
    · rw [if_pos hk, hk, Bool.true_and, mono_apply]
      dsimp only [id]
      rw [if_pos rfl]
      by_cases hw : ∀ w : WN h j CW, z' (W.nod (.inl w)) = false
      · have hzb : (z' ∘ W.nod) ∘ Sum.inl = zb := funext hw
        rw [if_pos hzb, if_pos (decide_eq_true hw)]
      · have hzb : (z' ∘ W.nod) ∘ Sum.inl ≠ zb := fun h' => hw fun w => congrFun h' w
        rw [if_neg hzb, if_neg (by simpa using hw)]
    · have hkf : z' W.en = false := Bool.eq_false_iff.2 hk
      rw [hkf]; simp
  · rw [if_neg h]
    by_cases hAg : AgreeOff W.nod z' z
    · rw [if_pos hAg]
      have hne : z' ∘ W.nod ≠ z ∘ W.nod := fun heq => h <| by
        rw [(agreeOff_iff_eq_extend W.nod_injective z' z).1 hAg, heq,
          extend_comp_self W.nod_injective]
      split_ifs
      · simp [hne]
      · simp [Matrix.one_apply, hne]
    · rw [if_neg hAg]

/-- **The controlled clean reflection equals `reflSelOp`** on inputs with clean reflection
ancillas. -/
theorem refl_eqG {Kc : Type*} (X : Matrix (Bits ι) Kc ℂ)
    (hX : ∀ z k, X z k ≠ 0 → z W.reflOut = false ∧ ∀ a, z (W.reflAnc a) = false) :
    Circ.listOp (reflL W) * X = reflSelOp W * X := by
  have hz_op : Circ.listOp [Gate.z W.reflOut] = mono id (phaseOn W.reflOut (-1)) := by
    rw [Circ.listOp_eq_mono _ (fun g hg => by simp at hg; subst hg; rfl)]
    congr 1; funext z; simp [Circ.listPh, Gate.ph]
  rw [reflL, Circ.listOp_append, Circ.listOp_append, hz_op, ← Matrix.mul_assoc,
    Parity.listOp_conj_mono_id classical_L3, reflSelOp_mono]
  refine Circ.mono_id_mul_congr X fun z k hz => ?_
  obtain ⟨hro, hra⟩ := hX z k hz
  show (if Circ.listFn (L3 W) z W.reflOut then (-1 : ℂ) else 1) = _
  rw [L3, L3Raw, listFn_colLegalList_classical (ploadC_classical _ _ _)]
  have hclean : ∀ v, z (l3W W v) = false := by
    rintro (o | a)
    · exact hro
    · exact hra _
  have e := ploadC_apply_out (inpR_l3_injective (W := W))
    (andQ (Fintype.card (WN h j CW))) z hclean 0
  have e2 : z ∘ inpR W =
      (z ∘ Sum.elim (fun _ => W.en) (fun i => W.nod (.inl (eWN i)))) ∘
        (eIA (Fintype.card (WN h j CW))).symm := rfl
  rw [e2, andQ_eval_inp] at e
  have hdec : decide (∀ i : Fin (Fintype.card (WN h j CW)),
      (z ∘ Sum.elim (fun _ : Fin 1 => W.en) (fun i => W.nod (.inl (eWN i)))) (.inr i) = false) =
      decide (∀ w : WN h j CW, z (W.nod (.inl w)) = false) := by
    apply decide_eq_decide.2
    constructor
    · intro hh w
      have := hh (eWN.symm w)
      simp only [Function.comp_apply, Sum.elim_inr, Equiv.apply_symm_apply] at this
      exact this
    · intro hh i; exact hh _
  rw [hdec] at e
  exact congrArg (fun b => if b then (-1 : ℂ) else 1) e

/-- **The enabled sign equals `signSelOp`.** -/
theorem sign_eqG : Circ.listOp (signL W) = signSelOp W := by
  have hz_op : Circ.listOp (signL W) = mono id (phaseOn W.en (-1)) := by
    rw [Circ.listOp_eq_mono _ (fun g hg => by
      simp only [signL, List.mem_singleton] at hg; subst hg; rfl)]
    congr 1; funext z; simp [signL, Circ.listPh, Gate.ph]
  rw [hz_op]
  unfold signSelOp
  ext z' z
  rw [mono_apply, blk_apply]
  dsimp only [id]
  by_cases h : z' = z
  · subst h
    rw [if_pos rfl, if_pos (AgreeOff.refl _ _), Matrix.smul_apply, Matrix.one_apply_eq,
      smul_eq_mul, mul_one]
    rfl
  · rw [if_neg h]
    by_cases hAg : AgreeOff W.nod z' z
    · rw [if_pos hAg]
      have hne : z' ∘ W.nod ≠ z ∘ W.nod := fun heq => h <| by
        rw [(agreeOff_iff_eq_extend W.nod_injective z' z).1 hAg, heq,
          extend_comp_self W.nod_injective]
      simp [Matrix.one_apply, hne]
    · rw [if_neg hAg]

/-- **The three wrapped calls equal `pieceSelOp`** on inputs with clean local ancillas. -/
theorem colour_eqG {U : Bits ι → Bits (FW h j) → Bits (FW h j) → Op (CW ⊕ CD)}
    (hU_mut : Indep W.Mut U)
    (hU_uni : ∀ z p r, U z p r ∈ Matrix.unitaryGroup (Bits (CW ⊕ CD)) ℂ)
    {cA : Bool → Fin h → Bool} {prep colQ chMd : List (Gate ι)}
    (hPrep : PrepSpec W cA prep) (hCol : ColQSpec W cA colQ) (hChMd : ChMdSpec W chMd)
    {Kc : Type*} (X : Matrix (Bits ι) Kc ℂ)
    (hX : ∀ z k, X z k ≠ 0 → W.CleanLocal z) :
    sOpG W U cA prep colQ chMd 2 *
        (sOpG W U cA prep colQ chMd 1 * (sOpG W U cA prep colQ chMd 0 * X)) =
      pieceSelOp W U cA * X := by
  have hcl_nod : ∀ {M : Op ι} {Y : Matrix (Bits ι) Kc ℂ},
      Supply.Pres M (fun v => ∃ x, W.nod x = v) →
      (∀ z k, Y z k ≠ 0 → W.CleanLocal z) →
      ∀ z k, (M * Y) z k ≠ 0 → W.CleanLocal z := fun hP hY =>
    supp_mul_of_pres hP (fun z z' hzz => by
      apply propext
      simp only [ColWires.CleanLocal]
      refine forall_congr' fun a => ?_
      rw [hzz _ (fun ⟨x, hx⟩ => W.ne_of (by simp) hx)]) hY
  have hex : ∀ df (Y : Matrix (Bits ι) Kc ℂ), (∀ z k, Y z k ≠ 0 → W.CleanLocal z) →
      Circ.listOp (execPost W prep colQ chMd df) *
        (childSelOp W U cA * (Circ.listOp (execPre W prep colQ chMd df) * Y)) =
      exSelOp W U cA df * Y := fun df Y hY =>
    exec_eqG hU_mut hPrep hCol hChMd df Y fun z k hz => by
      have h := hY z k hz
      exact ⟨fun v => h _, h _, fun a => h _, h _, h _⟩
  have href : ∀ (Y : Matrix (Bits ι) Kc ℂ), (∀ z k, Y z k ≠ 0 → W.CleanLocal z) →
      Circ.listOp (reflL W) * Y = reflSelOp W * Y := fun Y hY =>
    refl_eqG Y fun z k hz => ⟨hY z k hz _, fun a => hY z k hz _⟩
  have hpresE : ∀ df, Supply.Pres (exSelOp W U cA df) (fun v => ∃ x, W.nod x = v) :=
    fun df => pres_blk _ _
  have hpresR : Supply.Pres (reflSelOp W) (fun v => ∃ x, W.nod x = v) := pres_blk _ _
  rw [pieceSelOp_eq W U hU_mut hU_uni cA]
  unfold sOpG preC postC
  simp only [Circ.listOp_append, Matrix.mul_assoc]
  rw [hex false X hX, href _ (hcl_nod (hpresE false) hX),
    hex true _ (hcl_nod hpresR (hcl_nod (hpresE false) hX)),
    href _ (hcl_nod (hpresE true) (hcl_nod hpresR (hcl_nod (hpresE false) hX))),
    hex false _ (hcl_nod hpresR (hcl_nod (hpresE true) (hcl_nod hpresR (hcl_nod (hpresE false) hX)))),
    sign_eqG]

/-! ### Main theorems: records and elementary gate counts -/

/-- **Records of wrapped call `d`**: consumes `P d` and applies `sOpG ... d` with weights `γ d`. -/
theorem records_callStep {U : Bits ι → Bits (FW h j) → Bits (FW h j) → Op (CW ⊕ CD)}
    {cA : Bool → Fin h → Bool} {prep colQ chMd : List (Gate ι)}
    (hPrep : PrepSpec W cA prep) (hCol : ColQSpec W cA colQ) (hChMd : ChMdSpec W chMd)
    {Res : ι → Prop} [DecidablePred Res] (hRes : ∀ v, Res v → ¬W.Touch v)
    {P : Op ι} (hP : IsPendingOp W Res P)
    {Adm : Bits ι → Prop} (hAdm_mut : Indep W.Mut Adm)
    {γ : List ℝ} {cCall : Fin 3 → Circ ι} (d : Fin 3)
    {Kc : Type*} [Fintype Kc] [DecidableEq Kc]
    (hCall : CallSpec W U cA P Adm γ (cCall d) Kc)
    (X : Matrix (Bits ι) Kc ℂ) (hX : ∀ z k, X z k ≠ 0 → Adm z) :
    RecordsAre (callStep W prep colQ chMd cCall d) (P * X)
      (sOpG W U cA prep colQ chMd d * X) (1 : Matrix Kc Kc ℂ) γ := by
  have hc := comm_preC_pending hPrep hCol hChMd hRes hP d
  have hY : ∀ z k, (Circ.listOp (preC W prep colQ chMd d) * X) z k ≠ 0 → Adm z :=
    supp_mul_of_pres (pres_preC_mut hPrep hCol hChMd d) hAdm_mut hX
  have h1 := hCall.records (Circ.listOp (preC W prep colQ chMd d) * X) hY
  have h2 := Parity.RecordsAre.seq_ofList (gs := postC W prep colQ chMd d) h1
  unfold callStep
  rw [Circ.seq_assoc]
  refine RecordsAre.ofList_seq ?_
  rw [← Matrix.mul_assoc, hc.eq, Matrix.mul_assoc]
  refine h2.congr_out ?_
  unfold sOpG
  simp only [Matrix.mul_assoc, Matrix.mul_one]

/-- **Main record theorem (`records_colourStepG`)**: over arbitrary ambient `ι`, arbitrary
child wires `(CW, CD)`, arbitrary coherent `cA`, arbitrary spectators, and arbitrary supported
`E : Matrix (Bits ι) Kc ℂ` (`RecordsAre.map_of`-ready), with `adj`, `en`, `sel` strictly
read-only, `colourStepG` consumes `P 0 * (P 1 * (P 2 * E))` and applies `pieceSelOp W U cA`. -/
theorem records_colourStepG {U : Bits ι → Bits (FW h j) → Bits (FW h j) → Op (CW ⊕ CD)}
    (hU_mut : Indep W.Mut U)
    (hU_uni : ∀ z p r, U z p r ∈ Matrix.unitaryGroup (Bits (CW ⊕ CD)) ℂ)
    {cA : Bool → Fin h → Bool} {prep colQ chMd : List (Gate ι)}
    (hPrep : PrepSpec W cA prep) (hCol : ColQSpec W cA colQ) (hChMd : ChMdSpec W chMd)
    {Res : Fin 3 → ι → Prop} [∀ d, DecidablePred (Res d)]
    (hRes_disj : ∀ d v, Res d v → ¬W.Touch v)
    (hU_res : ∀ d : Fin 3, Indep (Res d) U)
    {P : Fin 3 → Op ι} (hP : ∀ d, IsPendingOp W (Res d) (P d))
    {Adm : Fin 3 → Bits ι → Prop}
    (hAdm_mut : ∀ d, Indep W.Mut (Adm d))
    (hAdm_res : ∀ d d' : Fin 3, d < d' → Indep (Res d') (Adm d))
    {γ : Fin 3 → List ℝ} {cCall : Fin 3 → Circ ι}
    {Kc : Type*} [Fintype Kc] [DecidableEq Kc]
    (hCall : ∀ d : Fin 3, CallSpec W U cA (P d) (Adm d) (γ d) (cCall d) Kc)
    (E : Matrix (Bits ι) Kc ℂ)
    (hE : ∀ z k, E z k ≠ 0 → W.CleanLocal z ∧ ∀ d : Fin 3, Adm d z) :
    RecordsAre (colourStepG W prep colQ chMd cCall)
      (P 0 * (P 1 * (P 2 * E)))
      (pieceSelOp W U cA * E)
      (1 : Matrix Kc Kc ℂ)
      (((γ 0).flatMap fun g => (γ 1).map (· * g)).flatMap fun g => (γ 2).map (· * g)) := by
  have hEAdm : ∀ d, ∀ z k, E z k ≠ 0 → Adm d z := fun d z k hz => (hE z k hz).2 d
  have hA0 : ∀ z k, (P 1 * (P 2 * E)) z k ≠ 0 → Adm 0 z :=
    supp_mul_of_pres (hP 1).pres (hAdm_res 0 1 (by decide))
      (supp_mul_of_pres (hP 2).pres (hAdm_res 0 2 (by decide)) (hEAdm 0))
  have hA1 : ∀ z k, (P 2 * (sOpG W U cA prep colQ chMd 0 * E)) z k ≠ 0 → Adm 1 z :=
    supp_mul_of_pres (hP 2).pres (hAdm_res 1 2 (by decide))
      (supp_mul_of_pres (pres_sOpG_mut hPrep hCol hChMd 0) (hAdm_mut 1) (hEAdm 1))
  have hA2 : ∀ z k, (sOpG W U cA prep colQ chMd 1 *
      (sOpG W U cA prep colQ chMd 0 * E)) z k ≠ 0 → Adm 2 z :=
    supp_mul_of_pres (pres_sOpG_mut hPrep hCol hChMd 1) (hAdm_mut 2)
      (supp_mul_of_pres (pres_sOpG_mut hPrep hCol hChMd 0) (hAdm_mut 2) (hEAdm 2))
  have hc01 := comm_sOpG_pending hPrep hCol hChMd (hRes_disj 1) (hU_res 1) (hP 1) 0
  have hc02 := comm_sOpG_pending hPrep hCol hChMd (hRes_disj 2) (hU_res 2) (hP 2) 0
  have hc12 := comm_sOpG_pending hPrep hCol hChMd (hRes_disj 2) (hU_res 2) (hP 2) 1
  have h0 := records_callStep hPrep hCol hChMd (hRes_disj 0) (hP 0) (hAdm_mut 0) 0 (hCall 0)
    (P 1 * (P 2 * E)) hA0
  have h0' : RecordsAre (callStep W prep colQ chMd cCall 0)
      (P 0 * (P 1 * (P 2 * E)))
      (P 1 * (P 2 * (sOpG W U cA prep colQ chMd 0 * E))) (1 : Matrix Kc Kc ℂ) (γ 0) := by
    refine h0.congr_out ?_
    simp only [Matrix.mul_one]
    calc sOpG W U cA prep colQ chMd 0 * (P 1 * (P 2 * E))
        = (sOpG W U cA prep colQ chMd 0 * P 1) * (P 2 * E) := by simp only [Matrix.mul_assoc]
      _ = (P 1 * sOpG W U cA prep colQ chMd 0) * (P 2 * E) := by rw [hc01.eq]
      _ = P 1 * ((sOpG W U cA prep colQ chMd 0 * P 2) * E) := by simp only [Matrix.mul_assoc]
      _ = P 1 * ((P 2 * sOpG W U cA prep colQ chMd 0) * E) := by rw [hc02.eq]
      _ = P 1 * (P 2 * (sOpG W U cA prep colQ chMd 0 * E)) := by simp only [Matrix.mul_assoc]
  have h1 := h0'.seq (records_callStep hPrep hCol hChMd (hRes_disj 1) (hP 1) (hAdm_mut 1) 1
    (hCall 1) (P 2 * (sOpG W U cA prep colQ chMd 0 * E)) hA1)
  have h1' : RecordsAre ((callStep W prep colQ chMd cCall 0).seq
        (callStep W prep colQ chMd cCall 1))
      (P 0 * (P 1 * (P 2 * E)))
      (P 2 * (sOpG W U cA prep colQ chMd 1 * (sOpG W U cA prep colQ chMd 0 * E)))
      (1 : Matrix Kc Kc ℂ) ((γ 0).flatMap fun g => (γ 1).map (· * g)) := by
    refine h1.congr_out ?_
    simp only [Matrix.mul_one]
    calc sOpG W U cA prep colQ chMd 1 * (P 2 * (sOpG W U cA prep colQ chMd 0 * E))
        = (sOpG W U cA prep colQ chMd 1 * P 2) * (sOpG W U cA prep colQ chMd 0 * E) := by
          simp only [Matrix.mul_assoc]
      _ = (P 2 * sOpG W U cA prep colQ chMd 1) * (sOpG W U cA prep colQ chMd 0 * E) := by
          rw [hc12.eq]
      _ = P 2 * (sOpG W U cA prep colQ chMd 1 * (sOpG W U cA prep colQ chMd 0 * E)) := by
          simp only [Matrix.mul_assoc]
  have h2 := h1'.seq (records_callStep hPrep hCol hChMd (hRes_disj 2) (hP 2) (hAdm_mut 2) 2
    (hCall 2) (sOpG W U cA prep colQ chMd 1 * (sOpG W U cA prep colQ chMd 0 * E)) hA2)
  refine h2.congr_out ?_
  rw [Matrix.mul_one, Matrix.mul_one, Matrix.mul_one,
    colour_eqG hU_mut hU_uni hPrep hCol hChMd E fun z k hz => (hE z k hz).1]

/-- **Corollary with `teleWeights`**: collapses the three calls' `teleWeights (m d)` into
`teleWeights (m 0 + m 1 + m 2)`. -/
theorem records_colourStepG_teleWeights {U : Bits ι → Bits (FW h j) → Bits (FW h j) → Op (CW ⊕ CD)}
    (hU_mut : Indep W.Mut U)
    (hU_uni : ∀ z p r, U z p r ∈ Matrix.unitaryGroup (Bits (CW ⊕ CD)) ℂ)
    {cA : Bool → Fin h → Bool} {prep colQ chMd : List (Gate ι)}
    (hPrep : PrepSpec W cA prep) (hCol : ColQSpec W cA colQ) (hChMd : ChMdSpec W chMd)
    {Res : Fin 3 → ι → Prop} [∀ d, DecidablePred (Res d)]
    (hRes_disj : ∀ d v, Res d v → ¬W.Touch v)
    (hU_res : ∀ d : Fin 3, Indep (Res d) U)
    {P : Fin 3 → Op ι} (hP : ∀ d, IsPendingOp W (Res d) (P d))
    {Adm : Fin 3 → Bits ι → Prop}
    (hAdm_mut : ∀ d, Indep W.Mut (Adm d))
    (hAdm_res : ∀ d d' : Fin 3, d < d' → Indep (Res d') (Adm d))
    {m : Fin 3 → ℕ} {cCall : Fin 3 → Circ ι}
    {Kc : Type*} [Fintype Kc] [DecidableEq Kc]
    (hCall : ∀ d : Fin 3, CallSpec W U cA (P d) (Adm d) (teleWeights (m d)) (cCall d) Kc)
    (E : Matrix (Bits ι) Kc ℂ)
    (hE : ∀ z k, E z k ≠ 0 → W.CleanLocal z ∧ ∀ d : Fin 3, Adm d z) :
    RecordsAre (colourStepG W prep colQ chMd cCall)
      (P 0 * (P 1 * (P 2 * E)))
      (pieceSelOp W U cA * E)
      (1 : Matrix Kc Kc ℂ)
      (teleWeights (m 0 + m 1 + m 2)) := by
  have h := records_colourStepG hU_mut hU_uni hPrep hCol hChMd hRes_disj hU_res hP hAdm_mut
    hAdm_res hCall E hE
  rwa [teleWeights_seq, teleWeights_seq] at h

lemma tof_L1_le (df : Bool) : ((L1 W df).map Gate.tof).sum ≤ 46 := by
  refine (tof_colLegalList_le _).trans ?_
  have h1 := tof_ploadC_le (inpB W) (l1W W df) (brQ df)
  have h2 := length_brGates df
  exact h1.trans (by omega)

lemma length_L1_le (df : Bool) : (L1 W df).length ≤ 190 := by
  refine (length_colLegalList_classical_le (ploadC_classical _ _ _)).trans ?_
  have h1 := length_ploadC_le (inpB W) (l1W W df) (brQ df)
  have h2 := length_brGates df
  simp only [Fintype.card_fin] at h1
  exact h1.trans (by omega)

lemma tof_L3_le : ((L3 W).map Gate.tof).sum ≤ 2 * Fintype.card (WN h j CW) := by
  refine (tof_colLegalList_le _).trans ?_
  have h1 := tof_ploadC_le (inpR W) (l3W W) (andQ (Fintype.card (WN h j CW)))
  have h2 := length_andGates (Fintype.card (WN h j CW))
  exact h1.trans (by omega)

lemma length_L3_le : (L3 W).length ≤ 8 * Fintype.card (WN h j CW) + 1 := by
  refine (length_colLegalList_classical_le (ploadC_classical _ _ _)).trans ?_
  have h1 := length_ploadC_le (inpR W) (l3W W) (andQ (Fintype.card (WN h j CW)))
  have h2 := length_andGates (Fintype.card (WN h j CW))
  simp only [Fintype.card_fin] at h1
  exact h1.trans (by omega)

lemma tof_reflL_le : ((reflL W).map Gate.tof).sum ≤ 4 * Fintype.card (WN h j CW) := by
  simp only [reflL, List.map_append, List.sum_append, tof_reverse, List.map_cons, List.map_nil,
    List.sum_cons, List.sum_nil, Gate.tof]
  have := tof_L3_le (W := W); omega

lemma length_reflL_le : (reflL W).length ≤ 16 * Fintype.card (WN h j CW) + 3 := by
  simp only [reflL, List.length_append, List.length_reverse, List.length_cons, List.length_nil]
  have := length_L3_le (W := W); omega

lemma tof_execPre_le (prep colQ chMd : List (Gate ι)) (df : Bool) :
    ((execPre W prep colQ chMd df).map Gate.tof).sum ≤
      (prep.map Gate.tof).sum + (colQ.map Gate.tof).sum + (chMd.map Gate.tof).sum + 46 := by
  have hcoin : ((coinH W).map Gate.tof).sum = 0 := by simp [coinH, Gate.tof]
  have hcz : ((czA W).map Gate.tof).sum = 0 :=
    Nat.eq_zero_of_le_zero ((tof_colLegalList_le _).trans (by simp [czARaw, Gate.tof]))
  simp only [execPre, preMid, childPre, List.map_append, List.sum_append, hcoin, hcz]
  have := tof_L1_le (W := W) df; omega

lemma tof_execPost_le (prep colQ chMd : List (Gate ι)) (df : Bool) :
    ((execPost W prep colQ chMd df).map Gate.tof).sum ≤
      (prep.map Gate.tof).sum + (colQ.map Gate.tof).sum + (chMd.map Gate.tof).sum + 46 := by
  have hcoin : ((coinH W).map Gate.tof).sum = 0 := by simp [coinH, Gate.tof]
  have hflip : ((flipG W).map Gate.tof).sum = 0 := by simp [flipG, Gate.tof]
  have htail : ((tailG W).map Gate.tof).sum = 0 :=
    Nat.eq_zero_of_le_zero ((tof_colLegalList_le _).trans (by simp [tailGRaw, Gate.tof]))
  simp only [execPost, postMid, childPost, List.map_append, List.sum_append, tof_reverse,
    hcoin, hflip, htail]
  have := tof_L1_le (W := W) df; omega

lemma length_execPre_le (prep colQ chMd : List (Gate ι)) (df : Bool) :
    (execPre W prep colQ chMd df).length ≤
      prep.length + colQ.length + chMd.length + 195 := by
  have hcoin : (coinH W).length = 2 := rfl
  have hcz : (czA W).length ≤ 3 := by
    simp only [czA, czARaw, colLegalList, List.flatMap_cons, List.flatMap_nil, List.append_nil]
    exact Gate.length_legal_le _
  simp only [execPre, preMid, childPre, List.length_append, hcoin]
  have := length_L1_le (W := W) df; omega

lemma length_execPost_le (prep colQ chMd : List (Gate ι)) (df : Bool) :
    (execPost W prep colQ chMd df).length ≤
      prep.length + colQ.length + chMd.length + 199 := by
  have hcoin : (coinH W).length = 2 := rfl
  have hflip : (flipG W).length = 1 := rfl
  have htail : (tailG W).length ≤ 6 := by
    simp only [tailG, tailGRaw, colLegalList, List.flatMap_cons, List.flatMap_nil, List.append_nil,
      List.length_append]
    have h1 : (Gate.cz (W.brOut 2) W.g).legal.length ≤ 3 := Gate.length_legal_le _
    have h2 : (Gate.cnot (W.brOut 3) W.flag).legal.length ≤ 1 :=
      length_legal_classical_le (by trivial)
    have h3 : (Gate.s (W.brOut 4)).legal.length = 1 := rfl
    have h4 : (Gate.z (W.brOut 5)).legal.length = 1 := rfl
    omega
  simp only [execPost, postMid, childPost, List.length_append, List.length_reverse, hcoin, hflip]
  have := length_L1_le (W := W) df; omega

private lemma elem_execPre {cA : Bool → Fin h → Bool} {prep colQ chMd : List (Gate ι)}
    (hPrep : PrepSpec W cA prep) (hCol : ColQSpec W cA colQ) (hChMd : ChMdSpec W chMd)
    (df : Bool) : ∀ g ∈ execPre W prep colQ chMd df, g.Elem := by
  rw [execPre, preMid, childPre]
  exact elem_append (elem_append elem_coinH hPrep.elem)
    (elem_append (elem_append (elem_L1 df) elem_czA) (elem_append hCol.elem hChMd.elem))

private lemma elem_execPost {cA : Bool → Fin h → Bool} {prep colQ chMd : List (Gate ι)}
    (hPrep : PrepSpec W cA prep) (hCol : ColQSpec W cA colQ) (hChMd : ChMdSpec W chMd)
    (df : Bool) : ∀ g ∈ execPost W prep colQ chMd df, g.Elem := by
  rw [execPost, postMid, childPost]
  exact elem_append
    (elem_append
      (elem_append
        (elem_append
          (elem_append (elem_append (elem_reverse hChMd.elem) elem_flipG)
            (elem_reverse hCol.elem))
          elem_tailG)
        (elem_reverse (elem_L1 df)))
      (elem_reverse hPrep.elem))
    elem_coinH

private lemma elem_preC {cA : Bool → Fin h → Bool} {prep colQ chMd : List (Gate ι)}
    (hPrep : PrepSpec W cA prep) (hCol : ColQSpec W cA colQ) (hChMd : ChMdSpec W chMd)
    (d : Fin 3) : ∀ g ∈ preC W prep colQ chMd d, g.Elem := by
  fin_cases d
  · exact elem_execPre hPrep hCol hChMd false
  · dsimp only [preC]; exact elem_append elem_reflL (elem_execPre hPrep hCol hChMd true)
  · dsimp only [preC]; exact elem_append elem_reflL (elem_execPre hPrep hCol hChMd false)

private lemma elem_postC {cA : Bool → Fin h → Bool} {prep colQ chMd : List (Gate ι)}
    (hPrep : PrepSpec W cA prep) (hCol : ColQSpec W cA colQ) (hChMd : ChMdSpec W chMd)
    (d : Fin 3) : ∀ g ∈ postC W prep colQ chMd d, g.Elem := by
  fin_cases d
  · exact elem_execPost hPrep hCol hChMd false
  · exact elem_execPost hPrep hCol hChMd true
  · dsimp only [postC]; exact elem_append (elem_execPost hPrep hCol hChMd false) elem_signL

private lemma elem_callStep {cA : Bool → Fin h → Bool} {prep colQ chMd : List (Gate ι)}
    (hPrep : PrepSpec W cA prep) (hCol : ColQSpec W cA colQ) (hChMd : ChMdSpec W chMd)
    {cCall : Fin 3 → Circ ι} (hElem : ∀ d, (cCall d).Elem) (d : Fin 3) :
    (callStep W prep colQ chMd cCall d).Elem := by
  rw [callStep]
  exact Circ.Elem.seq (Circ.Elem.seq (Circ.elem_ofList (elem_preC hPrep hCol hChMd d)) (hElem d))
    (Circ.elem_ofList (elem_postC hPrep hCol hChMd d))

lemma elem_colourStepG {cA : Bool → Fin h → Bool} {prep colQ chMd : List (Gate ι)}
    (hPrep : PrepSpec W cA prep) (hCol : ColQSpec W cA colQ) (hChMd : ChMdSpec W chMd)
    {cCall : Fin 3 → Circ ι} (hElem : ∀ d, (cCall d).Elem) :
    (colourStepG W prep colQ chMd cCall).Elem := by
  have h : ∀ d : Fin 3, (callStep W prep colQ chMd cCall d).Elem :=
    elem_callStep hPrep hCol hChMd hElem
  rw [colourStepG]
  generalize callStep W prep colQ chMd cCall = f at h ⊢
  exact Circ.Elem.seq (Circ.Elem.seq (h 0) (h 1)) (h 2)

lemma tofCount_colourStepG_le (prep colQ chMd : List (Gate ι)) (cCall : Fin 3 → Circ ι) :
    (colourStepG W prep colQ chMd cCall).tofCount ≤
      (∑ d : Fin 3, (cCall d).tofCount) +
        6 * (prep.map Gate.tof).sum + 6 * (colQ.map Gate.tof).sum +
        6 * (chMd.map Gate.tof).sum + 8 * Fintype.card (WN h j CW) + 276 := by
  have hpre0 : preC W prep colQ chMd 0 = execPre W prep colQ chMd false := rfl
  have hpre1 : preC W prep colQ chMd 1 = reflL W ++ execPre W prep colQ chMd true := rfl
  have hpre2 : preC W prep colQ chMd 2 = reflL W ++ execPre W prep colQ chMd false := rfl
  have hpost0 : postC W prep colQ chMd 0 = execPost W prep colQ chMd false := rfl
  have hpost1 : postC W prep colQ chMd 1 = execPost W prep colQ chMd true := rfl
  have hpost2 : postC W prep colQ chMd 2 = execPost W prep colQ chMd false ++ signL W := rfl
  have hsign : ((signL W).map Gate.tof).sum = 0 := by simp [signL, Gate.tof]
  simp only [colourStepG, callStep, Circ.tofCount_seq, Circ.tofCount_ofList, Fin.sum_univ_three,
    hpre0, hpre1, hpre2, hpost0, hpost1, hpost2, List.map_append, List.sum_append, hsign]
  have := tof_execPre_le (W := W) prep colQ chMd false
  have := tof_execPre_le (W := W) prep colQ chMd true
  have := tof_execPost_le (W := W) prep colQ chMd false
  have := tof_execPost_le (W := W) prep colQ chMd true
  have := tof_reflL_le (W := W)
  omega

lemma opCount_colourStepG_le (prep colQ chMd : List (Gate ι)) (cCall : Fin 3 → Circ ι) :
    (colourStepG W prep colQ chMd cCall).opCount ≤
      (∑ d : Fin 3, (cCall d).opCount) +
        6 * prep.length + 6 * colQ.length + 6 * chMd.length +
        32 * Fintype.card (WN h j CW) + 1189 := by
  have hpre0 : preC W prep colQ chMd 0 = execPre W prep colQ chMd false := rfl
  have hpre1 : preC W prep colQ chMd 1 = reflL W ++ execPre W prep colQ chMd true := rfl
  have hpre2 : preC W prep colQ chMd 2 = reflL W ++ execPre W prep colQ chMd false := rfl
  have hpost0 : postC W prep colQ chMd 0 = execPost W prep colQ chMd false := rfl
  have hpost1 : postC W prep colQ chMd 1 = execPost W prep colQ chMd true := rfl
  have hpost2 : postC W prep colQ chMd 2 = execPost W prep colQ chMd false ++ signL W := rfl
  have hsign : (signL W).length = 1 := rfl
  simp only [colourStepG, callStep, Circ.opCount_seq, Circ.opCount_ofList, Fin.sum_univ_three,
    hpre0, hpre1, hpre2, hpost0, hpost1, hpost2, List.length_append, hsign]
  have := length_execPre_le (W := W) prep colQ chMd false
  have := length_execPre_le (W := W) prep colQ chMd true
  have := length_execPost_le (W := W) prep colQ chMd false
  have := length_execPost_le (W := W) prep colQ chMd true
  have := length_reflL_le (W := W)
  omega

/-- **Elementary status and exact linear gate counts of `colourStepG`**:
directly `Circ.Elem` (no `Circ.legal` on `cCall`), with coefficient `1` on each `(cCall d).tofCount`
and `(cCall d).opCount`. -/
theorem counts_colourStepG {cA : Bool → Fin h → Bool} {prep colQ chMd : List (Gate ι)}
    (hPrep : PrepSpec W cA prep) (hCol : ColQSpec W cA colQ) (hChMd : ChMdSpec W chMd)
    {cCall : Fin 3 → Circ ι} (hElem : ∀ d, (cCall d).Elem) :
    (colourStepG W prep colQ chMd cCall).Elem ∧
      (colourStepG W prep colQ chMd cCall).tofCount ≤
        (∑ d : Fin 3, (cCall d).tofCount) +
          6 * (prep.map Gate.tof).sum + 6 * (colQ.map Gate.tof).sum +
          6 * (chMd.map Gate.tof).sum + 8 * Fintype.card (WN h j CW) + 276 ∧
      (colourStepG W prep colQ chMd cCall).opCount ≤
        (∑ d : Fin 3, (cCall d).opCount) +
          6 * prep.length + 6 * colQ.length + 6 * chMd.length +
          32 * Fintype.card (WN h j CW) + 1189 :=
  ⟨elem_colourStepG hPrep hCol hChMd hElem,
    tofCount_colourStepG_le prep colQ chMd cCall,
    opCount_colourStepG_le prep colQ chMd cCall⟩

end Circuit

end Prop21

end Graded
