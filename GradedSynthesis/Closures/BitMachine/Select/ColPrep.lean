import GradedSynthesis.Closures.BitMachine.Select.TsSwap
import GradedSynthesis.GNode.Prep
import GradedSynthesis.GNode.ColTest

/-!
# Coherent colour preparation, colour test, and child-mode gadgets

All three gadgets are directly `Gate.Elem` and keep `adj` (and read-only control/address wires)
strictly read-only (`Gate.NotTarget`):

* `prepLG cA adj g pG rG pI rI`: coherent neighbour preparation implementing `Prog.prepT (cA adj)`
  on any ambient wire set (`listOp_prepLG`, `listOp_prepLG_selOpG`, `listOp_prepLG_rev`), using
  `h + j` Toffolis and `≤ 6 * h + 4 * j` elementary gates, with `adj` strictly read-only.
* `colQG cA adj qEn pG rG out anc`: coherent colour test wrapping `Node.colP h cA` with local
  classical legalization `legalClass`, computing `e_col := qEn ∧ (colOf p r = cA adj)` into `out`
  and restoring all `3 * h + 4` ancillas to `0`, using `≤ 6 * h + 4` Toffolis and `≤ 24 * h + 19`
  elementary gates, with `adj, qEn, pG, rG` strictly read-only.
* `chMdG e_col g chAdj chEn`: 3-gate Clifford child-mode setup (`chEn := e_col`, `chAdj := !g`),
  directly `Gate.Elem` with `e_col` and `g` strictly read-only, cleanly undone by its reverse.
-/

open Matrix

set_option linter.unusedSectionVars false
set_option synthInstance.maxSize 2048

namespace Graded

namespace Prop21

open Logical Prog Node

/-! ### Coherent colour preparation `prepLG` -/

section PrepLG

variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-- Per-bit coherent `X^{cA(adj)_i}` gate list on `rG i`, reading `adj` without modifying it. -/
def xAdjGate {h : ℕ} (cA : Bool → Fin h → Bool) (adj : ι) (rG : Fin h → ι) (i : Fin h) :
    List (Gate ι) :=
  match cA false i, cA true i with
  | false, false => []
  | true,  true  => [Gate.x (rG i)]
  | false, true  => [Gate.cnot adj (rG i)]
  | true,  false => [Gate.x (rG i), Gate.cnot adj (rG i)]

/-- Coherent `X^{cA(adj)}` layer on `rG`, reading `adj` strictly read-only. -/
def xAdjLayer {h : ℕ} (cA : Bool → Fin h → Bool) (adj : ι) (rG : Fin h → ι) : List (Gate ι) :=
  (List.finRange h).flatMap (xAdjGate cA adj rG)

lemma xAdjGate_classical {h : ℕ} (cA : Bool → Fin h → Bool) (adj : ι) (rG : Fin h → ι)
    (i : Fin h) : ∀ g ∈ xAdjGate cA adj rG i, Circ.Classical g := by
  intro g hg
  cases h0 : cA false i <;> cases h1 : cA true i <;> simp [xAdjGate, h0, h1] at hg
  · subst hg; trivial
  · rcases hg with rfl | rfl <;> trivial
  · subst hg; trivial

lemma xAdjLayer_classical {h : ℕ} (cA : Bool → Fin h → Bool) (adj : ι) (rG : Fin h → ι) :
    ∀ g ∈ xAdjLayer cA adj rG, Circ.Classical g := by
  intro g hg
  obtain ⟨i, -, hi⟩ := List.mem_flatMap.1 hg
  exact xAdjGate_classical cA adj rG i g hi

lemma xAdjGate_elem {h : ℕ} (cA : Bool → Fin h → Bool) {adj : ι} {rG : Fin h → ι}
    (hadj : ∀ i, adj ≠ rG i) (i : Fin h) :
    ∀ g ∈ xAdjGate cA adj rG i, g.Elem := by
  intro g hg
  cases h0 : cA false i <;> cases h1 : cA true i <;> simp [xAdjGate, h0, h1] at hg
  · subst hg; exact hadj i
  · rcases hg with rfl | rfl
    · trivial
    · exact hadj i
  · subst hg; trivial

lemma xAdjLayer_elem {h : ℕ} (cA : Bool → Fin h → Bool) {adj : ι} {rG : Fin h → ι}
    (hadj : ∀ i, adj ≠ rG i) : ∀ g ∈ xAdjLayer cA adj rG, g.Elem := by
  intro g hg
  obtain ⟨i, -, hi⟩ := List.mem_flatMap.1 hg
  exact xAdjGate_elem cA hadj i g hi

lemma xAdjLayer_notTarget {h : ℕ} (cA : Bool → Fin h → Bool) (adj : ι) (rG : Fin h → ι)
    {w : ι} (hw : ∀ i, rG i ≠ w) : ∀ g ∈ xAdjLayer cA adj rG, Gate.NotTarget w g := by
  intro g hg
  obtain ⟨i, -, hi⟩ := List.mem_flatMap.1 hg
  cases h0 : cA false i <;> cases h1 : cA true i <;> simp [xAdjGate, h0, h1] at hi
  · subst hi; exact hw i
  · rcases hi with rfl | rfl <;> exact hw i
  · subst hi; exact hw i

lemma xAdjLayer_frame {h : ℕ} (cA : Bool → Fin h → Bool) (adj : ι) (rG : Fin h → ι) :
    Circ.Frame (xAdjLayer cA adj rG) (fun w => w = adj ∨ ∃ i, rG i = w) := by
  intro g hg w hw
  obtain ⟨i, -, hi⟩ := List.mem_flatMap.1 hg
  cases h0 : cA false i <;> cases h1 : cA true i <;> simp [xAdjGate, h0, h1] at hi
  · subst hi
    simp only [Gate.wires, List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr ⟨i, rfl⟩
  · rcases hi with rfl | rfl <;>
      simp only [Gate.wires, List.mem_cons, List.not_mem_nil, or_false] at hw
    · subst hw; exact Or.inr ⟨i, rfl⟩
    · rcases hw with rfl | rfl
      · exact Or.inl rfl
      · exact Or.inr ⟨i, rfl⟩
  · subst hi
    simp only [Gate.wires, List.mem_singleton] at hw
    subst hw; exact Or.inr ⟨i, rfl⟩

lemma tof_xAdjLayer {h : ℕ} (cA : Bool → Fin h → Bool) (adj : ι) (rG : Fin h → ι) :
    ((xAdjLayer cA adj rG).map Gate.tof).sum = 0 := by
  apply List.sum_eq_zero
  intro x hx
  simp only [List.mem_map] at hx
  obtain ⟨g, hg, rfl⟩ := hx
  obtain ⟨i, -, hi⟩ := List.mem_flatMap.1 hg
  cases h0 : cA false i <;> cases h1 : cA true i <;> simp [xAdjGate, h0, h1] at hi
  · subst hi; rfl
  · rcases hi with rfl | rfl <;> rfl
  · subst hi; rfl

lemma length_xAdjLayer_le {h : ℕ} (cA : Bool → Fin h → Bool) (adj : ι) (rG : Fin h → ι) :
    (xAdjLayer cA adj rG).length ≤ 2 * h := by
  unfold xAdjLayer
  rw [List.length_flatMap]
  have h1 : ∀ i : Fin h, (xAdjGate cA adj rG i).length ≤ 2 := by
    intro i; unfold xAdjGate; cases cA false i <;> cases cA true i <;> simp
  calc ((List.finRange h).map fun i => (xAdjGate cA adj rG i).length).sum
      ≤ ((List.finRange h).map fun _ => 2).sum := List.sum_le_sum fun i _ => h1 i
    _ = 2 * h := by simp [Nat.mul_comm]

lemma listFn_xAdjGate {h : ℕ} (cA : Bool → Fin h → Bool) {adj : ι} {rG : Fin h → ι}
    (hadj : ∀ i, adj ≠ rG i) (i : Fin h) (z : Bits ι) :
    Circ.listFn (xAdjGate cA adj rG i) z =
      Function.update z (rG i) (xor (z (rG i)) (cA (z adj) i)) := by
  unfold xAdjGate
  cases hc0 : cA false i <;> cases hc1 : cA true i <;> funext v
  · simp only [Circ.listFn_nil, id]
    by_cases hv : v = rG i
    · subst hv; rw [Function.update_self]; cases hz : z adj <;> simp [hc0, hc1]
    · rw [Function.update_of_ne hv]
  · simp only [Circ.listFn_cons, Circ.listFn_nil, Function.comp_apply, id, Gate.fn]
    rw [cnotFun_apply adj (rG i) (hadj i)]
    by_cases hv : v = rG i
    · subst hv; simp only [if_true, Function.update_self]; cases hz : z adj <;> simp [hc0, hc1]
    · simp [hv, Function.update_of_ne hv]
  · simp only [Circ.listFn_cons, Circ.listFn_nil, Function.comp_apply, id, Gate.fn]
    rw [cnotFun_apply adj (rG i) (hadj i)]
    by_cases hv : v = rG i
    · subst hv
      simp only [if_true, Function.update_self, xFun, Function.update_of_ne (hadj i)]
      cases hz : z adj <;> cases z (rG i) <;> simp [hc0, hc1]
    · simp only [if_neg hv, Function.update_of_ne hv, xFun]
  · simp only [Circ.listFn_cons, Circ.listFn_nil, Function.comp_apply, id, Gate.fn, xFun]
    by_cases hv : v = rG i
    · subst hv; simp only [Function.update_self]; cases hz : z adj <;> simp [hc0, hc1]
    · simp [Function.update_of_ne hv]

lemma listFn_xAdjLayer {h : ℕ} (cA : Bool → Fin h → Bool) {adj : ι} {rG : Fin h → ι}
    (hrG : Function.Injective rG) (hadj : ∀ i, adj ≠ rG i) (z : Bits ι) :
    Circ.listFn (xAdjLayer cA adj rG) z = regSet rG (bxor (z ∘ rG) (cA (z adj))) z := by
  have key : ∀ (L : List (Fin h)), L.Nodup → ∀ y : Bits ι,
      Circ.listFn (L.flatMap (xAdjGate cA adj rG)) y =
        regSet rG (fun i => if i ∈ L then xor (y (rG i)) (cA (y adj) i) else y (rG i)) y := by
    intro L hnd
    induction L with
    | nil =>
      intro y
      simp only [List.flatMap_nil, Circ.listFn_nil, id, List.not_mem_nil, if_false]
      exact (regSet_self hrG y).symm
    | cons i L ih =>
      intro y
      have hnd' := List.nodup_cons.1 hnd
      rw [List.flatMap_cons, Circ.listFn_append, Function.comp_apply,
        listFn_xAdjGate cA hadj i y, ih hnd'.2]
      set y1 := Function.update y (rG i) (xor (y (rG i)) (cA (y adj) i)) with hy1
      have hy1_adj : y1 adj = y adj := by rw [hy1, Function.update_of_ne (hadj i)]
      funext v
      by_cases hv : ∃ k, rG k = v
      · obtain ⟨k, rfl⟩ := hv
        rw [regSet_apply_image hrG, regSet_apply_image hrG, hy1_adj]
        by_cases hki : k = i
        · subst hki
          simp [hnd'.1, hy1]
        · have hrki : rG k ≠ rG i := fun heq => hki (hrG heq)
          simp [hki, hy1, Function.update_of_ne hrki]
      · rw [regSet_apply_of_not_mem _ _ _ hv, regSet_apply_of_not_mem _ _ _ hv, hy1,
          Function.update_of_ne (by rintro rfl; exact hv ⟨i, rfl⟩)]
  rw [xAdjLayer, key _ (List.nodup_finRange h)]
  congr 1
  funext i
  simp [bxor]

/-- Computable list of all `FW h j = Fin h ⊕ Fin j` indices. -/
def cswapRegList (h j : ℕ) : List (Prog.FW h j) :=
  (List.finRange h).map Sum.inl ++ (List.finRange j).map Sum.inr

lemma cswapRegList_nodup (h j : ℕ) : (cswapRegList h j).Nodup := by
  unfold cswapRegList
  rw [List.nodup_append]
  refine ⟨(List.nodup_finRange h).map Sum.inl_injective,
    (List.nodup_finRange j).map Sum.inr_injective, ?_⟩
  intro a ha b hb hab
  simp only [List.mem_map] at ha hb
  obtain ⟨_, -, rfl⟩ := ha
  obtain ⟨_, -, rfl⟩ := hb
  cases hab

lemma mem_cswapRegList {h j : ℕ} (v : Prog.FW h j) : v ∈ cswapRegList h j := by
  unfold cswapRegList
  rcases v with i | k
  · exact List.mem_append_left _ (List.mem_map_of_mem (List.mem_finRange i))
  · exact List.mem_append_right _ (List.mem_map_of_mem (List.mem_finRange k))

lemma length_cswapRegList (h j : ℕ) : (cswapRegList h j).length = h + j := by
  simp [cswapRegList]

/-- Grade-controlled Fredkin swap layer between `(pG, pI)` and `(rG, rI)`. -/
def cswapReg {h j : ℕ} (g : ι) (pG rG : Fin h → ι) (pI rI : Fin j → ι) : List (Gate ι) :=
  Node.cswapL g ((cswapRegList h j).map fun v => (Sum.elim pG pI v, Sum.elim rG rI v))

/-- **Coherent neighbour preparation `prepLG cA`**: CNOTs `pG → rG`, coherent `adj`-controlled
`X^{cA(adj)}` on `rG`, Hadamards on `rI`, and grade-controlled Fredkin swap of `(pG, pI)` and
`(rG, rI)`. All gates are directly `Gate.Elem` and `adj` is strictly read-only. -/
def prepLG {h j : ℕ} (cA : Bool → Fin h → Bool) (adj g : ι)
    (pG rG : Fin h → ι) (pI rI : Fin j → ι) : List (Gate ι) :=
  Circ.cxReg pG rG ++ xAdjLayer cA adj rG ++ Circ.hReg rI ++ cswapReg g pG rG pI rI

/-- Injectivity and pairwise disjointness of the wires of `prepLG`. -/
structure PrepDisj {h j : ℕ} (adj g : ι) (pG rG : Fin h → ι) (pI rI : Fin j → ι) : Prop where
  adj_ne_g : adj ≠ g
  inj_p : Function.Injective (Sum.elim pG pI : Prog.FW h j → ι)
  inj_r : Function.Injective (Sum.elim rG rI : Prog.FW h j → ι)
  adj_ne_p : ∀ v, adj ≠ Sum.elim pG pI v
  adj_ne_r : ∀ v, adj ≠ Sum.elim rG rI v
  g_ne_p : ∀ v, g ≠ Sum.elim pG pI v
  g_ne_r : ∀ v, g ≠ Sum.elim rG rI v
  p_ne_r : ∀ u v, Sum.elim pG pI u ≠ Sum.elim rG rI v

lemma PrepDisj.inj_rG {h j : ℕ} {adj g : ι} {pG rG : Fin h → ι} {pI rI : Fin j → ι}
    (hP : PrepDisj adj g pG rG pI rI) : Function.Injective rG :=
  fun a b hab => Sum.inl_injective (hP.inj_r hab)

lemma prepLG_elem {h j : ℕ} {cA : Bool → Fin h → Bool} {adj g : ι}
    {pG rG : Fin h → ι} {pI rI : Fin j → ι} (hP : PrepDisj adj g pG rG pI rI) :
    ∀ gt ∈ prepLG cA adj g pG rG pI rI, gt.Elem := by
  intro gt hgt
  simp only [prepLG, List.mem_append] at hgt
  rcases hgt with ((hgt | hgt) | hgt) | hgt
  · simp only [Circ.cxReg, List.mem_map, List.mem_finRange, true_and] at hgt
    obtain ⟨_, ⟨i, rfl⟩, rfl⟩ := hgt
    exact hP.p_ne_r (.inl i) (.inl i)
  · exact xAdjLayer_elem cA (fun i => hP.adj_ne_r (.inl i)) gt hgt
  · simp only [Circ.hReg, Circ.hLayer, List.mem_map, List.mem_ofFn] at hgt
    obtain ⟨_, ⟨_, rfl⟩, rfl⟩ := hgt
    trivial
  · simp only [cswapReg, Node.cswapL, Node.cswap, List.mem_flatMap, List.mem_map, List.mem_cons,
      List.not_mem_nil, or_false] at hgt
    obtain ⟨_, ⟨v, -, rfl⟩, hgt⟩ := hgt
    rcases hgt with rfl | rfl | rfl
    · exact Ne.symm (hP.p_ne_r v v)
    · exact ⟨hP.g_ne_p v, hP.g_ne_r v, hP.p_ne_r v v⟩
    · exact Ne.symm (hP.p_ne_r v v)

lemma prepLG_isInvol {h j : ℕ} (cA : Bool → Fin h → Bool) (adj g : ι)
    (pG rG : Fin h → ι) (pI rI : Fin j → ι) :
    ∀ gt ∈ prepLG cA adj g pG rG pI rI, gt.isInvol = true := by
  intro gt hgt
  simp only [prepLG, List.mem_append] at hgt
  rcases hgt with ((hgt | hgt) | hgt) | hgt
  · exact Gate.isInvol_of_classical (Circ.cxReg_classical pG rG gt hgt)
  · exact Gate.isInvol_of_classical (xAdjLayer_classical cA adj rG gt hgt)
  · simp only [Circ.hReg, Circ.hLayer, List.mem_map, List.mem_ofFn] at hgt
    obtain ⟨_, ⟨_, rfl⟩, rfl⟩ := hgt
    rfl
  · exact Gate.isInvol_of_classical (Node.classical_cswapL _ _ gt hgt)

/-- `adj` is strictly read-only (never a target of any gate in `prepLG`). -/
lemma prepLG_adj_notTarget {h j : ℕ} {cA : Bool → Fin h → Bool} {adj g : ι}
    {pG rG : Fin h → ι} {pI rI : Fin j → ι} (hP : PrepDisj adj g pG rG pI rI) :
    ∀ gt ∈ prepLG cA adj g pG rG pI rI, Gate.NotTarget adj gt := by
  intro gt hgt
  simp only [prepLG, List.mem_append] at hgt
  rcases hgt with ((hgt | hgt) | hgt) | hgt
  · simp only [Circ.cxReg, List.mem_map, List.mem_finRange, true_and] at hgt
    obtain ⟨_, ⟨i, rfl⟩, rfl⟩ := hgt
    exact Ne.symm (hP.adj_ne_r (.inl i))
  · exact xAdjLayer_notTarget cA adj rG (fun i => Ne.symm (hP.adj_ne_r (.inl i))) gt hgt
  · simp only [Circ.hReg, Circ.hLayer, List.mem_map, List.mem_ofFn] at hgt
    obtain ⟨_, ⟨k, rfl⟩, rfl⟩ := hgt
    exact Ne.symm (hP.adj_ne_r (.inr k))
  · simp only [cswapReg, Node.cswapL, Node.cswap, List.mem_flatMap, List.mem_map, List.mem_cons,
      List.not_mem_nil, or_false] at hgt
    obtain ⟨_, ⟨v, -, rfl⟩, hgt⟩ := hgt
    rcases hgt with rfl | rfl | rfl
    · exact Ne.symm (hP.adj_ne_p v)
    · exact Ne.symm (hP.adj_ne_r v)
    · exact Ne.symm (hP.adj_ne_p v)

lemma prepLG_adj_unchanged {h j : ℕ} {cA : Bool → Fin h → Bool} {adj g : ι}
    {pG rG : Fin h → ι} {pI rI : Fin j → ι} (hP : PrepDisj adj g pG rG pI rI)
    {z z' : Bits ι} (h : Circ.listOp (prepLG cA adj g pG rG pI rI) z z' ≠ 0) :
    z adj = z' adj :=
  listOp_apply_of_notTarget (prepLG_adj_notTarget hP) h

lemma prepLG_frame {h j : ℕ} (cA : Bool → Fin h → Bool) (adj g : ι)
    (pG rG : Fin h → ι) (pI rI : Fin j → ι) :
    Circ.Frame (prepLG cA adj g pG rG pI rI)
      (fun w => w = adj ∨ w = g ∨ (∃ v, Sum.elim pG pI v = w) ∨ (∃ v, Sum.elim rG rI v = w)) := by
  set U : ι → Prop :=
    fun w => w = adj ∨ w = g ∨ (∃ v, Sum.elim pG pI v = w) ∨ (∃ v, Sum.elim rG rI v = w)
  have h1 : Circ.Frame (Circ.cxReg pG rG) U :=
    (Parity.frame_cxReg pG rG).mono (by
      rintro w (⟨i, rfl⟩ | ⟨i, rfl⟩)
      · exact Or.inr (Or.inr (Or.inl ⟨.inl i, rfl⟩))
      · exact Or.inr (Or.inr (Or.inr ⟨.inl i, rfl⟩)))
  have h2 : Circ.Frame (xAdjLayer cA adj rG) U :=
    (xAdjLayer_frame cA adj rG).mono (by
      rintro w (rfl | ⟨i, rfl⟩)
      · exact Or.inl rfl
      · exact Or.inr (Or.inr (Or.inr ⟨.inl i, rfl⟩)))
  have h3 : Circ.Frame (Circ.hReg rI) U :=
    (Parity.frame_hReg rI).mono (by
      rintro w ⟨k, rfl⟩
      exact Or.inr (Or.inr (Or.inr ⟨.inr k, rfl⟩)))
  have h4 : Circ.Frame (cswapReg g pG rG pI rI) U := by
    intro gt hgt w hw
    simp only [cswapReg, Node.cswapL, Node.cswap, List.mem_flatMap, List.mem_map, List.mem_cons,
      List.not_mem_nil, or_false] at hgt
    obtain ⟨_, ⟨v, -, rfl⟩, hgt⟩ := hgt
    rcases hgt with rfl | rfl | rfl <;>
      simp only [Gate.wires, List.mem_cons, List.not_mem_nil, or_false] at hw
    · rcases hw with rfl | rfl
      · exact Or.inr (Or.inr (Or.inr ⟨v, rfl⟩))
      · exact Or.inr (Or.inr (Or.inl ⟨v, rfl⟩))
    · rcases hw with rfl | rfl | rfl
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr (Or.inl ⟨v, rfl⟩))
      · exact Or.inr (Or.inr (Or.inr ⟨v, rfl⟩))
    · rcases hw with rfl | rfl
      · exact Or.inr (Or.inr (Or.inr ⟨v, rfl⟩))
      · exact Or.inr (Or.inr (Or.inl ⟨v, rfl⟩))
  unfold prepLG
  exact ((h1.append h2).append h3).append h4

lemma tof_prepLG {h j : ℕ} (cA : Bool → Fin h → Bool) (adj g : ι)
    (pG rG : Fin h → ι) (pI rI : Fin j → ι) :
    ((prepLG cA adj g pG rG pI rI).map Gate.tof).sum = h + j := by
  have hcx : ((Circ.cxReg pG rG).map Gate.tof).sum = 0 := by
    apply List.sum_eq_zero; intro x hx
    simp only [Circ.cxReg, List.map_map, List.mem_map] at hx
    obtain ⟨_, _, rfl⟩ := hx; rfl
  have hh : ((Circ.hReg rI).map Gate.tof).sum = 0 := by
    apply List.sum_eq_zero; intro x hx
    simp only [Circ.hReg, Circ.hLayer, List.map_map, List.mem_map] at hx
    obtain ⟨_, _, rfl⟩ := hx; rfl
  have hcs : ((cswapReg g pG rG pI rI).map Gate.tof).sum = h + j := by
    have hnoT : ∀ gt ∈ cswapReg g pG rG pI rI, gt.tof = gt.cost := fun gt hgt =>
      (Gate.cost_eq_tof (Node.classical_cswapL _ _ gt hgt).noT).symm
    have heq : (cswapReg g pG rG pI rI).map Gate.tof = (cswapReg g pG rG pI rI).map Gate.cost :=
      List.map_congr_left hnoT
    rw [heq, cswapReg, Node.cost_cswapL, List.length_map, length_cswapRegList]
  simp only [prepLG, List.map_append, List.sum_append, hcx, tof_xAdjLayer, hh, hcs]
  omega

theorem tof_prepLG_le {h j : ℕ} (cA : Bool → Fin h → Bool) (adj g : ι)
    (pG rG : Fin h → ι) (pI rI : Fin j → ι) :
    ((prepLG cA adj g pG rG pI rI).map Gate.tof).sum ≤ h + j :=
  (tof_prepLG cA adj g pG rG pI rI).le

theorem length_prepLG_le {h j : ℕ} (cA : Bool → Fin h → Bool) (adj g : ι)
    (pG rG : Fin h → ι) (pI rI : Fin j → ι) :
    (prepLG cA adj g pG rG pI rI).length ≤ 6 * h + 4 * j := by
  have hx := length_xAdjLayer_le cA adj rG
  have hcx : (Circ.cxReg pG rG).length = h := by simp [Circ.cxReg]
  have hh : (Circ.hReg rI).length = j := by simp [Circ.hReg, Circ.hLayer]
  have hcs : (cswapReg g pG rG pI rI).length = 3 * (h + j) := by
    rw [cswapReg, Node.length_cswapL, List.length_map, length_cswapRegList]
  simp only [prepLG, List.length_append, hcx, hh, hcs]
  omega

section PrepSemantics

variable {h j : ℕ} {CW CD : Type} [Fintype CW] [DecidableEq CW] [Fintype CD] [DecidableEq CD]

/-- **Exact operator identity of `prepLG`**: on any injective placement `q : XQ h j CW CD → ι`
disjoint from `adj`, `prepLG` applies `Prog.prepT (cA (z adj))` on `q` while leaving `adj` and
all spectator wires unchanged. -/
theorem listOp_prepLG (cA : Bool → Fin h → Bool) {adj : ι}
    {q : Prog.XQ h j CW CD → ι} (hq : Function.Injective q) (hadj : ∀ x, adj ≠ q x) :
    Circ.listOp (prepLG cA adj (q Prog.gW) (q ∘ Prog.pG) (q ∘ Prog.rG)
        (fun k => q (Prog.pW (.inr k))) (q ∘ Prog.rI)) =
      Colour.blk q (fun z => Prog.prepT (cA (z adj))) := by
  set g := q Prog.gW
  set pG : Fin h → ι := q ∘ Prog.pG
  set rG : Fin h → ι := q ∘ Prog.rG
  set pI : Fin j → ι := fun k => q (Prog.pW (.inr k))
  set rI : Fin j → ι := q ∘ Prog.rI
  have hP : PrepDisj adj g pG rG pI rI := by
    have hp : (Sum.elim pG pI : Prog.FW h j → ι) = q ∘ Prog.pW := by
      funext v; rcases v with i | k <;> rfl
    have hr : (Sum.elim rG rI : Prog.FW h j → ι) = q ∘ Prog.rW := by
      funext v; rcases v with i | k <;> rfl
    refine ⟨hadj Prog.gW, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [hp]; exact hq.comp Node.pW_injective
    · rw [hr]; exact hq.comp Node.rW_injective
    · intro v; rw [hp]; exact hadj _
    · intro v; rw [hr]; exact hadj _
    · intro v; rw [hp]; intro heq; have := hq heq; simp [Prog.gW, Prog.pW] at this
    · intro v; rw [hr]; intro heq; have := hq heq; simp [Prog.gW, Prog.rW] at this
    · intro u v; rw [hp, hr]; intro heq; exact Node.pW_ne_rW u v (hq heq)
  -- (1) CNOT layer
  have hcx : Circ.listOp (Circ.cxReg pG rG) =
      Colour.blk q (fun _ => Circ.listOp (Circ.cxReg Prog.pG Prog.rG)) := by
    have emap : Circ.cxReg pG rG = (Circ.cxReg Prog.pG Prog.rG).map (Gate.map q) := by
      simp [Circ.cxReg, Circ.cnotOf, Gate.map, pG, rG, Function.comp_def]
    rw [emap, Circ.listOp_map hq, Colour.liftOp_eq_blk hq]
  -- (2) Coherent X layer
  have hx : Circ.listOp (xAdjLayer cA adj rG) =
      Colour.blk q (fun z => Circ.listOp (Circ.xReg Prog.rG (cA (z adj)))) := by
    rw [Circ.listOp_classical _ (xAdjLayer_classical cA adj rG)]
    ext z' z
    rw [mono_apply, listFn_xAdjLayer cA hP.inj_rG (fun i => hadj (Prog.rG i)),
      Colour.blk_apply, Circ.listOp_xReg Prog.rG_injective, mono_apply]
    have hreg : regSet rG (bxor (z ∘ rG) (cA (z adj))) z =
        Function.extend q (regSet Prog.rG (bxor ((z ∘ q) ∘ Prog.rG) (cA (z adj))) (z ∘ q)) z := by
      funext v
      by_cases hv : ∃ x, q x = v
      · obtain ⟨x, rfl⟩ := hv
        rw [hq.extend_apply]
        by_cases hxr : ∃ i, Prog.rG i = x
        · obtain ⟨i, rfl⟩ := hxr
          show regSet rG _ z (rG i) = _
          rw [regSet_apply_image hP.inj_rG (i := i), regSet_apply_image Prog.rG_injective]
          rfl
        · rw [regSet_apply_of_not_mem _ _ _ (by rintro ⟨i, hi⟩; exact hxr ⟨i, hq hi⟩),
            regSet_apply_of_not_mem _ _ _ hxr]
          rfl
      · rw [Function.extend_apply' _ _ _ hv,
          regSet_apply_of_not_mem _ _ _ (by rintro ⟨i, hi⟩; exact hv ⟨Prog.rG i, hi⟩)]
    rw [hreg]
    by_cases hag : AgreeOff q z' z
    · rw [if_pos hag]
      have hiff : z' = Function.extend q
            (regSet Prog.rG (bxor ((z ∘ q) ∘ Prog.rG) (cA (z adj))) (z ∘ q)) z ↔
          z' ∘ q = regSet Prog.rG (bxor ((z ∘ q) ∘ Prog.rG) (cA (z adj))) (z ∘ q) := by
        rw [eq_extend_iff hq]
        exact ⟨fun h => h.1.symm, fun h => ⟨h.symm, hag⟩⟩
      by_cases h1 : z' = Function.extend q
          (regSet Prog.rG (bxor ((z ∘ q) ∘ Prog.rG) (cA (z adj))) (z ∘ q)) z
      · rw [if_pos h1, if_pos (hiff.1 h1)]
      · rw [if_neg h1, if_neg (fun h2 => h1 (hiff.2 h2))]
    · rw [if_neg hag, if_neg]
      intro h1; exact hag ((eq_extend_iff hq _ _ _).1 h1).2
  -- (3) Hadamard layer
  have hh : Circ.listOp (Circ.hReg rI) =
      Colour.blk q (fun _ => Circ.listOp (Circ.hReg Prog.rI)) := by
    have emap : Circ.hReg rI = (Circ.hReg Prog.rI).map (Gate.map q) := by
      simp [Circ.hReg, Circ.hLayer, List.map_ofFn, Gate.map, rI, Function.comp_def]
    rw [emap, Circ.listOp_map hq, Colour.liftOp_eq_blk hq]
  -- (4) Controlled swap layer
  have hcs : Circ.listOp (cswapReg g pG rG pI rI) = Colour.blk q (fun _ => Prog.cswapOp) := by
    unfold cswapReg
    rw [← Colour.liftOp_eq_blk hq, Prog.cswapOp, liftOp_mono hq,
      Circ.listOp_classical _ (Node.classical_cswapL _ _)]
    congr 1
    funext z
    rw [Node.listFn_cswapL]
    · have hp : (Sum.elim pG pI : Prog.FW h j → ι) = q ∘ Prog.pW := by
        funext v; rcases v with i | k <;> rfl
      have hr : (Sum.elim rG rI : Prog.FW h j → ι) = q ∘ Prog.rW := by
        funext v; rcases v with i | k <;> rfl
      by_cases hg : z g = true
      · rw [if_pos hg]
        obtain ⟨h1, h2, h3⟩ := listFn_swapL hP.inj_p hP.inj_r hP.p_ne_r
          (cswapRegList h j) (cswapRegList_nodup h j) z
        funext w
        by_cases hw : ∃ x, q x = w
        · obtain ⟨x, rfl⟩ := hw
          rw [hq.extend_apply]
          unfold Prog.cswapFn
          have hgz : (z ∘ q) Prog.gW = true := hg
          rw [if_pos hgz]
          rcases x with (v | cw) | (u | (v | cd))
          · change Circ.listFn _ z (q (Prog.rW v)) = z (q (Prog.pW v))
            rw [show q (Prog.rW v) = Sum.elim rG rI v from (congrFun hr v).symm,
              h2 v (mem_cswapRegList v), hp]; rfl
          · rw [h3 _ (fun v _ => ⟨by rw [hp]; intro heq; have := hq heq; simp [Prog.pW] at this,
              by rw [hr]; intro heq; have := hq heq; simp [Prog.rW] at this⟩)]
            rfl
          · rw [h3 _ (fun v _ => ⟨by rw [hp]; intro heq; have := hq heq; simp [Prog.pW] at this,
              by rw [hr]; intro heq; have := hq heq; simp [Prog.rW] at this⟩)]
            cases u; exact hg
          · change Circ.listFn _ z (q (Prog.pW v)) = z (q (Prog.rW v))
            rw [show q (Prog.pW v) = Sum.elim pG pI v from (congrFun hp v).symm,
              h1 v (mem_cswapRegList v), hr]; rfl
          · rw [h3 _ (fun v _ => ⟨by rw [hp]; intro heq; have := hq heq; simp [Prog.pW] at this,
              by rw [hr]; intro heq; have := hq heq; simp [Prog.rW] at this⟩)]
            rfl
        · rw [Function.extend_apply' _ _ _ hw,
            h3 w (fun v _ => ⟨by rw [hp]; intro heq; exact hw ⟨Prog.pW v, heq⟩,
              by rw [hr]; intro heq; exact hw ⟨Prog.rW v, heq⟩⟩)]
      · rw [if_neg hg]
        unfold Prog.cswapFn
        have hgz : (z ∘ q) Prog.gW ≠ true := hg
        rw [if_neg hgz, extend_comp_self hq]
    · intro p hp
      simp only [List.mem_map] at hp
      obtain ⟨v, -, rfl⟩ := hp
      exact ⟨hP.p_ne_r v v, hP.g_ne_p v, hP.g_ne_r v⟩
  -- Combine all four layers
  have hR_adj : ∀ (z : Bits ι) (v : Bits (Prog.XQ h j CW CD)),
      Function.extend q v z adj = z adj := fun z v =>
    Function.extend_apply' _ _ _ (by rintro ⟨x, hx⟩; exact hadj x hx.symm)
  unfold prepLG
  rw [Circ.listOp_append, Circ.listOp_append, Circ.listOp_append, hcs, hh, hx, hcx]
  rw [← Matrix.mul_assoc, ← Matrix.mul_assoc]
  rw [blk_mul_blk hq (Colour.readsOff_const _), blk_mul_blk hq (Colour.readsOff_const _),
    blk_mul_blk hq (by
      intro z v
      show _ * Circ.listOp (Circ.xReg Prog.rG (cA (Function.extend q v z adj))) = _
      rw [hR_adj z v])]
  congr 1
  funext z
  unfold Prog.prepT Prog.prepGatesQ
  rw [Circ.listOp_append, Circ.listOp_append]
  simp only [Matrix.mul_assoc]

/-- `selOpG` form of `listOp_prepLG` over `(adj, q)`. -/
theorem listOp_prepLG_selOpG (cA : Bool → Fin h → Bool) {adj : ι}
    {q : Prog.XQ h j CW CD → ι} (hq : Function.Injective q) (hadj : ∀ x, adj ≠ q x) :
    Circ.listOp (prepLG cA adj (q Prog.gW) (q ∘ Prog.pG) (q ∘ Prog.rG)
        (fun k => q (Prog.pW (.inr k))) (q ∘ Prog.rI)) =
      liftOp (Sum.elim (fun _ : Unit => adj) q)
        (selOpG fun b : Bits Unit => Prog.prepT (cA (b ()))) := by
  rw [listOp_prepLG cA hq hadj]
  set f : Unit ⊕ Prog.XQ h j CW CD → ι := Sum.elim (fun _ => adj) q with hf_def
  have hf : Function.Injective f := by
    rintro (u | x) (v | y) hab
    · cases u; cases v; rfl
    · exact absurd hab (hadj y)
    · exact absurd hab.symm (hadj x)
    · rw [hq hab]
  ext z' z
  rw [Colour.blk_apply, liftOp_apply hf]
  simp only [selOpG, Matrix.of_apply]
  have hag : AgreeOff q z' z ↔ AgreeOff f z' z ∧ z' adj = z adj := by
    constructor
    · intro h
      refine ⟨fun k hk => h k (fun ⟨x, hx⟩ => hk ⟨.inr x, hx⟩),
        h adj (fun ⟨x, hx⟩ => hadj x hx.symm)⟩
    · rintro ⟨h1, h2⟩ k hk
      by_cases hka : k = adj
      · subst hka; exact h2
      · exact h1 k (by rintro ⟨u | x, hx⟩; exact hka hx.symm; exact hk ⟨x, hx⟩)
  have hcomp : (z' ∘ f) ∘ Sum.inl = (z ∘ f) ∘ Sum.inl ↔ z' adj = z adj := by
    constructor
    · intro h; exact congrFun h ()
    · intro h; funext u; cases u; exact h
  by_cases h : AgreeOff q z' z
  · obtain ⟨h1, h2⟩ := hag.1 h
    rw [if_pos h, if_pos h1, if_pos (hcomp.2 h2)]
    show Prog.prepT (cA (z adj)) (z' ∘ q) (z ∘ q) = Prog.prepT (cA (z' adj)) (z' ∘ q) (z ∘ q)
    rw [h2]
  · rw [if_neg h]
    by_cases h1 : AgreeOff f z' z
    · rw [if_pos h1, if_neg (fun hc => h (hag.2 ⟨h1, hcomp.1 hc⟩))]
    · rw [if_neg h1]

/-- Action of `prepLG` on any ambient matrix `E`. -/
theorem listOp_prepLG_mul (cA : Bool → Fin h → Bool) {adj : ι}
    {q : Prog.XQ h j CW CD → ι} (hq : Function.Injective q) (hadj : ∀ x, adj ≠ q x)
    {K : Type*} (E : Matrix (Bits ι) K ℂ) :
    Circ.listOp (prepLG cA adj (q Prog.gW) (q ∘ Prog.pG) (q ∘ Prog.rG)
        (fun k => q (Prog.pW (.inr k))) (q ∘ Prog.rI)) * E =
      liftOp (Sum.elim (fun _ : Unit => adj) q)
        (selOpG fun b : Bits Unit => Prog.prepT (cA (b ()))) * E := by
  rw [listOp_prepLG_selOpG cA hq hadj]

/-- Reverse of `prepLG` equals its adjoint `(listOp (prepLG ...))ᴴ` and applies
`(Prog.prepT (cA (z adj)))ᴴ`. -/
theorem listOp_prepLG_rev (cA : Bool → Fin h → Bool) {adj : ι}
    {q : Prog.XQ h j CW CD → ι} (hq : Function.Injective q) (hadj : ∀ x, adj ≠ q x) :
    Circ.listOp (prepLG cA adj (q Prog.gW) (q ∘ Prog.pG) (q ∘ Prog.rG)
        (fun k => q (Prog.pW (.inr k))) (q ∘ Prog.rI)).reverse =
      Colour.blk q (fun z => (Prog.prepT (cA (z adj)))ᴴ) := by
  rw [listOp_reverse_eq_conjTranspose (prepLG_isInvol cA _ _ _ _ _ _),
    listOp_prepLG cA hq hadj]
  ext z' z
  rw [conjTranspose_apply, Colour.blk_apply, Colour.blk_apply]
  by_cases hag : AgreeOff q z' z
  · rw [if_pos hag.symm, if_pos hag]
    have hadj_eq : z' adj = z adj := hag adj (fun ⟨x, hx⟩ => hadj x hx.symm)
    rw [hadj_eq, conjTranspose_apply]
  · rw [if_neg (fun h => hag h.symm), if_neg hag, star_zero]

end PrepSemantics

end PrepLG

/-! ### Coherent colour test `colQG` wrapping `Node.colP h cA` -/

section ColQG

variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-- Clean ancilla type of `colQG`:
* `.inl 0`: temporary constant-`1` wire (flipped by `X` before and after `Node.colP`),
* `.inl 1`: clean constant-`0` wire,
* `.inr k`: the `3 * h + 2` work ancillas of `Node.colP h cA`.
Total width: `3 * h + 4`. -/
abbrev ColAnc (h : ℕ) : Type := Fin 2 ⊕ Fin (3 * h + 2)

lemma card_ColAnc (h : ℕ) : Fintype.card (ColAnc h) = 3 * h + 4 := by
  simp only [ColAnc, Fintype.card_sum, Fintype.card_fin]
  ring

/-- Injectivity and pairwise disjointness of the wires of `colQG`. -/
structure ColQDisj {h : ℕ} (adj qEn : ι) (pG rG : Fin h → ι) (out : ι)
    (anc : ColAnc h → ι) : Prop where
  adj_ne_qEn : adj ≠ qEn
  adj_ne_out : adj ≠ out
  qEn_ne_out : qEn ≠ out
  inj_pG : Function.Injective pG
  inj_rG : Function.Injective rG
  inj_anc : Function.Injective anc
  adj_ne_pG : ∀ i, adj ≠ pG i
  adj_ne_rG : ∀ i, adj ≠ rG i
  adj_ne_anc : ∀ a, adj ≠ anc a
  qEn_ne_pG : ∀ i, qEn ≠ pG i
  qEn_ne_rG : ∀ i, qEn ≠ rG i
  qEn_ne_anc : ∀ a, qEn ≠ anc a
  out_ne_pG : ∀ i, out ≠ pG i
  out_ne_rG : ∀ i, out ≠ rG i
  out_ne_anc : ∀ a, out ≠ anc a
  pG_ne_rG : ∀ i k, pG i ≠ rG k
  pG_ne_anc : ∀ i a, pG i ≠ anc a
  rG_ne_anc : ∀ i a, rG i ≠ anc a

/-- Input wire map of `Node.colP h cA`: `(adj, qEn, anc1, anc0, pG, rG)`. -/
def colQInp {h : ℕ} (adj qEn : ι) (pG rG : Fin h → ι) (anc : ColAnc h → ι) :
    Fin (Node.nC h) → ι :=
  (Sum.elim (fun _ : Fin 1 => adj)
    (Sum.elim (Sum.elim (fun _ : Fin 1 => qEn) (fun c : Fin 2 => anc (.inl c)))
      (Sum.elim pG rG))) ∘ (Node.eIC h).symm

/-- Output and work-ancilla wire map of `Node.colP h cA`. -/
def colQOutW (h : ℕ) (cA : Bool → Fin h → Bool) (out : ι) (anc : ColAnc h → ι) :
    Fin 1 ⊕ Fin (Node.colGates h cA).length → ι
  | .inl _ => out
  | .inr k => anc (.inr (finCongr (Node.length_colGates h cA) k))

/-- Combined injective wire placement of `Node.colP h cA` onto `ι`. -/
def colQPlace {h : ℕ} (cA : Bool → Fin h → Bool) (adj qEn : ι) (pG rG : Fin h → ι)
    (out : ι) (anc : ColAnc h → ι) :
    BW (Fin (Node.nC h)) (Node.colGates h cA).length (Fin 1) → ι :=
  Sum.elim (colQInp adj qEn pG rG anc) (colQOutW h cA out anc) ∘ Node.φB id

lemma colQPlace_injective {h : ℕ} {cA : Bool → Fin h → Bool} {adj qEn : ι}
    {pG rG : Fin h → ι} {out : ι} {anc : ColAnc h → ι}
    (hC : ColQDisj adj qEn pG rG out anc) :
    Function.Injective (colQPlace cA adj qEn pG rG out anc) := by
  refine Function.Injective.comp ?_ (Node.φB_injective Function.injective_id)
  have hin : Function.Injective (colQInp adj qEn pG rG anc) := by
    unfold colQInp
    refine Function.Injective.comp ?_ (Node.eIC h).symm.injective
    rintro (a | ((a | a) | (a | a))) (b | ((b | b) | (b | b))) hab <;>
      simp only [Sum.elim_inl, Sum.elim_inr] at hab
    · exact congrArg Sum.inl (Subsingleton.elim a b)
    · exact absurd hab hC.adj_ne_qEn
    · exact absurd hab (hC.adj_ne_anc _)
    · exact absurd hab (hC.adj_ne_pG _)
    · exact absurd hab (hC.adj_ne_rG _)
    · exact absurd hab.symm hC.adj_ne_qEn
    · exact congrArg (fun x => Sum.inr (Sum.inl (Sum.inl x))) (Subsingleton.elim a b)
    · exact absurd hab (hC.qEn_ne_anc _)
    · exact absurd hab (hC.qEn_ne_pG _)
    · exact absurd hab (hC.qEn_ne_rG _)
    · exact absurd hab.symm (hC.adj_ne_anc _)
    · exact absurd hab.symm (hC.qEn_ne_anc _)
    · have := hC.inj_anc hab; simp_all
    · exact absurd hab.symm (hC.pG_ne_anc _ _)
    · exact absurd hab.symm (hC.rG_ne_anc _ _)
    · exact absurd hab.symm (hC.adj_ne_pG _)
    · exact absurd hab.symm (hC.qEn_ne_pG _)
    · exact absurd hab (hC.pG_ne_anc _ _)
    · rw [hC.inj_pG hab]
    · exact absurd hab (hC.pG_ne_rG _ _)
    · exact absurd hab.symm (hC.adj_ne_rG _)
    · exact absurd hab.symm (hC.qEn_ne_rG _)
    · exact absurd hab (hC.rG_ne_anc _ _)
    · exact absurd hab.symm (hC.pG_ne_rG _ _)
    · rw [hC.inj_rG hab]
  have hout : Function.Injective (colQOutW h cA out anc) := by
    rintro (a | a) (b | b) hab <;> simp only [colQOutW] at hab
    · exact congrArg Sum.inl (Subsingleton.elim a b)
    · exact absurd hab (hC.out_ne_anc _)
    · exact absurd hab.symm (hC.out_ne_anc _)
    · have := hC.inj_anc hab
      simp only [Sum.inr.injEq] at this
      rw [(finCongr (Node.length_colGates h cA)).injective this]
  have hdisj : ∀ a b, colQInp adj qEn pG rG anc a ≠ colQOutW h cA out anc b := by
    intro a b hab
    simp only [colQInp, Function.comp_apply] at hab
    generalize (Node.eIC h).symm a = u at hab
    rcases u with _ | ((_ | c) | (i | i)) <;> rcases b with _ | k <;>
      simp only [Sum.elim_inl, Sum.elim_inr, colQOutW] at hab
    · exact hC.adj_ne_out hab
    · exact hC.adj_ne_anc _ hab
    · exact hC.qEn_ne_out hab
    · exact hC.qEn_ne_anc _ hab
    · exact hC.out_ne_anc _ hab.symm
    · have := hC.inj_anc hab; simp at this
    · exact hC.out_ne_pG _ hab.symm
    · exact hC.pG_ne_anc _ _ hab
    · exact hC.out_ne_rG _ hab.symm
    · exact hC.rG_ne_anc _ _ hab
  rintro (a | a) (b | b) hab
  · rw [hin hab]
  · exact absurd hab (hdisj a b)
  · exact absurd hab.symm (hdisj b a)
  · rw [hout hab]

/-- Raw (un-legalized) coherent colour-test gate list wrapping `Node.colP h cA`. -/
noncomputable def colQGRaw {h : ℕ} (cA : Bool → Fin h → Bool) (adj qEn : ι)
    (pG rG : Fin h → ι) (out : ι) (anc : ColAnc h → ι) : List (Gate ι) :=
  [Gate.x (anc (.inl 0))] ++
    (Node.colP h cA).compile.map (Gate.map (colQPlace cA adj qEn pG rG out anc)) ++
    [Gate.x (anc (.inl 0))]

/-- **Elementary coherent colour test `colQG cA`**: computes
`out ^= qEn ∧ (gx (z ∘ pG) (z ∘ rG) = cA (z adj))` on clean ancillas `anc`, restoring all
ancillas to `0`, keeping `adj, qEn, pG, rG` strictly read-only. -/
noncomputable def colQG {h : ℕ} (cA : Bool → Fin h → Bool) (adj qEn : ι)
    (pG rG : Fin h → ι) (out : ι) (anc : ColAnc h → ι) : List (Gate ι) :=
  legalClass (colQGRaw cA adj qEn pG rG out anc)

lemma colQGRaw_classical {h : ℕ} (cA : Bool → Fin h → Bool) (adj qEn : ι)
    (pG rG : Fin h → ι) (out : ι) (anc : ColAnc h → ι) :
    ∀ g ∈ colQGRaw cA adj qEn pG rG out anc, Circ.Classical g := by
  intro g hg
  simp only [colQGRaw, List.mem_append, List.mem_singleton, List.mem_map] at hg
  rcases hg with (rfl | ⟨g₀, hg₀, rfl⟩) | rfl
  · trivial
  · have := BProg.classical_compile (Node.colP h cA) g₀ hg₀
    cases g₀ <;> first | trivial | exact this.elim
  · trivial

lemma colQG_classical {h : ℕ} (cA : Bool → Fin h → Bool) (adj qEn : ι)
    (pG rG : Fin h → ι) (out : ι) (anc : ColAnc h → ι) :
    ∀ g ∈ colQG cA adj qEn pG rG out anc, Circ.Classical g :=
  legalClass_classical (colQGRaw_classical cA adj qEn pG rG out anc)

lemma colQG_elem {h : ℕ} (cA : Bool → Fin h → Bool) (adj qEn : ι)
    (pG rG : Fin h → ι) (out : ι) (anc : ColAnc h → ι) :
    ∀ g ∈ colQG cA adj qEn pG rG out anc, g.Elem :=
  legalClass_elem (colQGRaw_classical cA adj qEn pG rG out anc)

lemma bprog_compile_notTarget_inl {I O : Type*} [Fintype I] [DecidableEq I]
    [Fintype O] [DecidableEq O] [Enum O] {ng : ℕ} (P : BProg I ng O) (i : I) :
    ∀ g ∈ P.compile, Gate.NotTarget (Sum.inl i : BW I ng O) g := by
  have hgate : ∀ (j : Fin ng), ∀ g ∈ P.gateGates j, Gate.NotTarget (Sum.inl i : BW I ng O) g := by
    intro j g hg
    unfold BProg.gateGates at hg
    simp only [List.mem_append] at hg
    rcases hg with ((hg | hg) | hg) | hg <;>
      (split_ifs at hg <;> simp at hg <;> subst hg <;> simp [Gate.NotTarget])
  have hfwd : ∀ g ∈ P.fwd, Gate.NotTarget (Sum.inl i : BW I ng O) g := by
    intro g hg; obtain ⟨j, -, hj⟩ := List.mem_flatMap.1 hg; exact hgate j g hj
  intro g hg
  simp only [BProg.compile, List.mem_append, List.mem_reverse] at hg
  rcases hg with (hg | hg) | hg
  · exact hfwd g hg
  · simp only [BProg.copyOut, List.mem_map] at hg
    obtain ⟨o, -, rfl⟩ := hg; simp [Gate.NotTarget]
  · exact hfwd g hg

lemma colQG_notTarget_of_ne_out_anc {h : ℕ} {cA : Bool → Fin h → Bool} {adj qEn : ι}
    {pG rG : Fin h → ι} {out : ι} {anc : ColAnc h → ι}
    {w : ι} (hout : w ≠ out) (hanc : ∀ a, w ≠ anc a) :
    ∀ g ∈ colQG cA adj qEn pG rG out anc, Gate.NotTarget w g := by
  refine notTarget_legalClass (colQGRaw_classical cA adj qEn pG rG out anc) ?_
  intro g hg
  simp only [colQGRaw, List.mem_append, List.mem_singleton, List.mem_map] at hg
  rcases hg with (rfl | ⟨g₀, hg₀, rfl⟩) | rfl
  · exact Ne.symm (hanc (.inl 0))
  · refine notTarget_map fun u hu => ?_
    rcases u with i | j | o
    · exact bprog_compile_notTarget_inl (Node.colP h cA) i g₀ hg₀
    · exact absurd hu.symm (hanc (.inr _))
    · exact absurd hu.symm hout
  · exact Ne.symm (hanc (.inl 0))

/-- `adj` is strictly read-only in `colQG`. -/
lemma colQG_notTarget_adj {h : ℕ} {cA : Bool → Fin h → Bool} {adj qEn : ι}
    {pG rG : Fin h → ι} {out : ι} {anc : ColAnc h → ι}
    (hC : ColQDisj adj qEn pG rG out anc) :
    ∀ g ∈ colQG cA adj qEn pG rG out anc, Gate.NotTarget adj g :=
  colQG_notTarget_of_ne_out_anc hC.adj_ne_out hC.adj_ne_anc

/-- `qEn` is strictly read-only in `colQG`. -/
lemma colQG_notTarget_qEn {h : ℕ} {cA : Bool → Fin h → Bool} {adj qEn : ι}
    {pG rG : Fin h → ι} {out : ι} {anc : ColAnc h → ι}
    (hC : ColQDisj adj qEn pG rG out anc) :
    ∀ g ∈ colQG cA adj qEn pG rG out anc, Gate.NotTarget qEn g :=
  colQG_notTarget_of_ne_out_anc hC.qEn_ne_out hC.qEn_ne_anc

/-- `pG i` is strictly read-only in `colQG`. -/
lemma colQG_notTarget_pG {h : ℕ} {cA : Bool → Fin h → Bool} {adj qEn : ι}
    {pG rG : Fin h → ι} {out : ι} {anc : ColAnc h → ι}
    (hC : ColQDisj adj qEn pG rG out anc) (i : Fin h) :
    ∀ g ∈ colQG cA adj qEn pG rG out anc, Gate.NotTarget (pG i) g :=
  colQG_notTarget_of_ne_out_anc (Ne.symm (hC.out_ne_pG i)) (hC.pG_ne_anc i)

/-- `rG i` is strictly read-only in `colQG`. -/
lemma colQG_notTarget_rG {h : ℕ} {cA : Bool → Fin h → Bool} {adj qEn : ι}
    {pG rG : Fin h → ι} {out : ι} {anc : ColAnc h → ι}
    (hC : ColQDisj adj qEn pG rG out anc) (i : Fin h) :
    ∀ g ∈ colQG cA adj qEn pG rG out anc, Gate.NotTarget (rG i) g :=
  colQG_notTarget_of_ne_out_anc (Ne.symm (hC.out_ne_rG i)) (hC.rG_ne_anc i)

/-- `colQG` touches only `{adj, qEn, out} ∪ range pG ∪ range rG ∪ range anc`. -/
lemma colQG_frame {h : ℕ} (cA : Bool → Fin h → Bool) (adj qEn : ι)
    (pG rG : Fin h → ι) (out : ι) (anc : ColAnc h → ι) :
    Circ.Frame (colQG cA adj qEn pG rG out anc)
      (fun w => w = adj ∨ w = qEn ∨ w = out ∨ (∃ i, pG i = w) ∨ (∃ i, rG i = w) ∨
        (∃ a, anc a = w)) := by
  refine frame_legalClass (colQGRaw_classical cA adj qEn pG rG out anc) ?_
  intro g hg w hw
  simp only [colQGRaw, List.mem_append, List.mem_singleton, List.mem_map] at hg
  rcases hg with (rfl | ⟨g₀, -, rfl⟩) | rfl
  · simp only [Gate.wires, List.mem_singleton] at hw; subst hw
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨.inl 0, rfl⟩))))
  · rw [wires_map', List.mem_map] at hw
    obtain ⟨u, -, rfl⟩ := hw
    rcases u with i | j | o
    · simp only [colQPlace, Function.comp_apply, Node.φB, id_eq, Sum.elim_inl, colQInp]
      generalize (Node.eIC h).symm i = x
      rcases x with _ | ((_ | c) | (k | k))
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨.inl c, rfl⟩))))
      · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨k, rfl⟩)))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨k, rfl⟩))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨.inr _, rfl⟩))))
    · exact Or.inr (Or.inr (Or.inl rfl))
  · simp only [Gate.wires, List.mem_singleton] at hw; subst hw
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨.inl 0, rfl⟩))))

/-- **Exact basis map of `colQG`** on clean ancillas (for arbitrary `z out`):
XORs `z qEn && decide (gx (z ∘ pG) (z ∘ rG) = cA (z adj))` into `out` and leaves all other
wires (including `anc`, `adj`, `qEn`, `pG`, `rG`) unchanged. -/
theorem listFn_colQG {h : ℕ} {cA : Bool → Fin h → Bool} {adj qEn : ι}
    {pG rG : Fin h → ι} {out : ι} {anc : ColAnc h → ι}
    (hC : ColQDisj adj qEn pG rG out anc)
    (z : Bits ι) (hanc : ∀ a, z (anc a) = false) :
    Circ.listFn (colQG cA adj qEn pG rG out anc) z =
      Function.update z out
        (xor (z out) (z qEn && decide (Prog.gx (z ∘ pG) (z ∘ rG) = cA (z adj)))) := by
  rw [colQG, listFn_legalClass (colQGRaw_classical cA adj qEn pG rG out anc)]
  unfold colQGRaw
  simp only [Circ.listFn_append, Circ.listFn_cons, Circ.listFn_nil, Function.comp_apply, id,
    Gate.fn]
  set z1 := xFun (anc (.inl 0)) z with hz1
  have hz1_self : z1 (anc (.inl 0)) = true := by rw [hz1, xFun_self, hanc (.inl 0)]; rfl
  have hz1_ne : ∀ w, w ≠ anc (.inl 0) → z1 w = z w := fun w hw => Function.update_of_ne hw _ _
  have hz1_work : ∀ j : Fin (Node.colGates h cA).length,
      (z1 ∘ colQPlace cA adj qEn pG rG out anc) (.inr (.inl j)) = false := by
    intro j
    show z1 (anc (.inr _)) = false
    rw [hz1_ne _ (fun heq => by have := hC.inj_anc heq; simp at this), hanc]
  rw [Node.listFn_map (colQPlace_injective hC), BProg.listFn_compile' _ _ hz1_work]
  have heval : (Node.colP h cA).eval ((z1 ∘ colQPlace cA adj qEn pG rG out anc) ∘ Sum.inl) 0 =
      (z qEn && decide (Prog.gx (z ∘ pG) (z ∘ rG) = cA (z adj))) := by
    set v : Bits (Fin 1 ⊕ ((Fin 1 ⊕ Fin 2) ⊕ (Fin h ⊕ Fin h))) :=
      z1 ∘ Sum.elim (fun _ : Fin 1 => adj)
        (Sum.elim (Sum.elim (fun _ : Fin 1 => qEn) (fun c : Fin 2 => anc (.inl c)))
          (Sum.elim pG rG)) with hv_def
    have hcomp : ((z1 ∘ colQPlace cA adj qEn pG rG out anc) ∘ Sum.inl) =
        v ∘ (Node.eIC h).symm := rfl
    rw [hcomp, Node.colP_eval_inp]
    have h0 : v (.inl 0) = z adj := hz1_ne _ (hC.adj_ne_anc _)
    have h1 : v (.inr (.inl (.inl 0))) = z qEn := hz1_ne _ (hC.qEn_ne_anc _)
    have h2 : v (.inr (.inl (.inr 0))) = true := hz1_self
    have h3 : v (.inr (.inl (.inr 1))) = false := by
      show z1 (anc (.inl 1)) = false
      rw [hz1_ne _ (fun heq => by have := hC.inj_anc heq; simp at this), hanc]
    have hp : v ∘ Sum.inr ∘ Sum.inr ∘ Sum.inl = z ∘ pG :=
      funext fun i => hz1_ne _ (hC.pG_ne_anc i _)
    have hr : v ∘ Sum.inr ∘ Sum.inr ∘ Sum.inr = z ∘ rG :=
      funext fun i => hz1_ne _ (hC.rG_ne_anc i _)
    rw [h0, h1, h2, h3, hp, hr, Bool.and_true, Bool.not_false, Bool.and_true]
  funext v
  by_cases hv0 : v = anc (.inl 0)
  · subst hv0
    rw [xFun_self, Function.update_of_ne (Ne.symm (hC.out_ne_anc _)), hanc (.inl 0)]
    have hpre : ∃ u, colQPlace cA adj qEn pG rG out anc u = anc (.inl 0) :=
      ⟨.inl (Node.eIC h (.inr (.inl (.inr 0)))), by
        simp [colQPlace, Node.φB, colQInp]⟩
    obtain ⟨u, hu⟩ := hpre
    rw [← hu, (colQPlace_injective hC).extend_apply]
    rcases u with i | j | o
    · simp only [BProg.st, Sum.elim_inl, Function.comp_apply, hu, hz1_self]; rfl
    · simp only [colQPlace, Function.comp_apply, Node.φB, Sum.elim_inr, colQOutW] at hu
      have := hC.inj_anc hu; simp at this
    · simp only [colQPlace, Function.comp_apply, Node.φB, Sum.elim_inr, colQOutW] at hu
      exact absurd hu (hC.out_ne_anc _)
  · have hxv : ∀ f : Bits ι, xFun (anc (.inl 0)) f v = f v := fun f =>
      Function.update_of_ne hv0 _ f
    rw [hxv]
    by_cases hv : ∃ u, colQPlace cA adj qEn pG rG out anc u = v
    · obtain ⟨u, rfl⟩ := hv
      rw [(colQPlace_injective hC).extend_apply]
      rcases u with i | j | o
      · have hne_out : colQPlace cA adj qEn pG rG out anc (.inl i) ≠ out := by
          intro heq
          have := colQPlace_injective hC (heq.trans (show out =
            colQPlace cA adj qEn pG rG out anc (.inr (.inr 0)) from rfl))
          cases this
        rw [Function.update_of_ne hne_out]
        simp only [BProg.st, Sum.elim_inl, Function.comp_apply, hz1_ne _ hv0]
      · have hne_out : colQPlace cA adj qEn pG rG out anc (.inr (.inl j)) ≠ out :=
          Ne.symm (hC.out_ne_anc _)
        rw [Function.update_of_ne hne_out]
        simp only [BProg.st, Sum.elim_inr, Sum.elim_inl, colQPlace, Function.comp_apply,
          Node.φB, colQOutW, hanc]
      · have ho : o = 0 := Subsingleton.elim o 0
        subst ho
        simp only [BProg.st, Sum.elim_inr, heval]
        simp only [colQPlace, Function.comp_apply, Node.φB, Sum.elim_inr, colQOutW,
          Function.update_self, hz1_ne _ (hC.out_ne_anc _)]
    · rw [Function.extend_apply' _ _ _ hv, hz1_ne _ hv0, Function.update_of_ne]
      rintro rfl
      exact hv ⟨.inr (.inr 0), rfl⟩

/-- Clean-output corollary of `listFn_colQG` (in terms of `Prog.colOf`). -/
theorem listFn_colQG_clean {h j : ℕ} {cA : Bool → Fin h → Bool} {adj qEn : ι}
    {p r : Prog.FW h j → ι} {out : ι} {anc : ColAnc h → ι}
    (hC : ColQDisj adj qEn (p ∘ Sum.inl) (r ∘ Sum.inl) out anc)
    (z : Bits ι) (hout : z out = false) (hanc : ∀ a, z (anc a) = false) :
    Circ.listFn (colQG cA adj qEn (p ∘ Sum.inl) (r ∘ Sum.inl) out anc) z =
      Function.update z out
        (z qEn && decide (Prog.colOf (z ∘ p) (z ∘ r) = cA (z adj))) := by
  rw [listFn_colQG hC z hanc, hout, Bool.false_xor]
  rfl

/-- Reverse of `colQG` cleanly uncomputes `out` back to `false` and keeps all ancillas `false`. -/
theorem listFn_colQG_rev {h : ℕ} {cA : Bool → Fin h → Bool} {adj qEn : ι}
    {pG rG : Fin h → ι} {out : ι} {anc : ColAnc h → ι}
    (hC : ColQDisj adj qEn pG rG out anc)
    (z : Bits ι) (hout : z out = (z qEn && decide (Prog.gx (z ∘ pG) (z ∘ rG) = cA (z adj))))
    (hanc : ∀ a, z (anc a) = false) :
    Circ.listFn (colQG cA adj qEn pG rG out anc).reverse z = Function.update z out false := by
  set z0 := Function.update z out false with hz0
  have hz0_anc : ∀ a, z0 (anc a) = false := fun a => by
    rw [hz0, Function.update_of_ne (Ne.symm (hC.out_ne_anc a)), hanc a]
  have hz0_eq : Circ.listFn (colQG cA adj qEn pG rG out anc) z0 = z := by
    rw [listFn_colQG hC z0 hz0_anc]
    have hqEn : z0 qEn = z qEn := by rw [hz0, Function.update_of_ne hC.qEn_ne_out]
    have hadj : z0 adj = z adj := by rw [hz0, Function.update_of_ne hC.adj_ne_out]
    have hpG : z0 ∘ pG = z ∘ pG :=
      funext fun i => by
        rw [Function.comp_apply, hz0, Function.update_of_ne (Ne.symm (hC.out_ne_pG i))]; rfl
    have hrG : z0 ∘ rG = z ∘ rG :=
      funext fun i => by
        rw [Function.comp_apply, hz0, Function.update_of_ne (Ne.symm (hC.out_ne_rG i))]; rfl
    rw [hqEn, hadj, hpG, hrG]
    funext v
    by_cases hv : v = out
    · subst hv; simp [hz0, hout]
    · simp [hz0, Function.update_of_ne hv]
  calc Circ.listFn (colQG cA adj qEn pG rG out anc).reverse z
      = Circ.listFn (colQG cA adj qEn pG rG out anc).reverse
          (Circ.listFn (colQG cA adj qEn pG rG out anc) z0) := by rw [hz0_eq]
    _ = z0 := Circ.listFn_reverse_apply _ _

/-- Tight Toffoli count bound of `colQG`: `≤ 6 * h + 4`. -/
lemma tof_colQG_tight {h : ℕ} (cA : Bool → Fin h → Bool) (adj qEn : ι)
    (pG rG : Fin h → ι) (out : ι) (anc : ColAnc h → ι) :
    ((colQG cA adj qEn pG rG out anc).map Gate.tof).sum ≤ 6 * h + 4 := by
  refine (tof_legalClass_le _).trans ?_
  unfold colQGRaw
  simp only [List.map_append, List.sum_append, List.map_cons, List.map_nil, List.sum_cons,
    List.sum_nil, Gate.tof, zero_add, add_zero, List.map_map]
  have e : Gate.tof ∘ Gate.map (colQPlace cA adj qEn pG rG out anc) = Gate.tof :=
    funext fun g => Gate.tof_map _ g
  rw [e]
  have hcl : ((Node.colP h cA).compile.map Gate.tof).sum =
      ((Node.colP h cA).compile.map Gate.cost).sum := by
    congr 1
    exact List.map_congr_left fun g hg =>
      (Gate.cost_eq_tof (BProg.classical_compile _ g hg).noT).symm
  rw [hcl, BProg.cost_compile]
  have := Node.colP_andCount h cA
  omega

/-- Linear Toffoli count bound of `colQG`: `≤ 6 * h + 8`. -/
theorem tof_colQG_le {h : ℕ} (cA : Bool → Fin h → Bool) (adj qEn : ι)
    (pG rG : Fin h → ι) (out : ι) (anc : ColAnc h → ι) :
    ((colQG cA adj qEn pG rG out anc).map Gate.tof).sum ≤ 6 * h + 8 :=
  (tof_colQG_tight cA adj qEn pG rG out anc).trans (by omega)

/-- Tight gate count bound of `colQG`: `≤ 24 * h + 19`. -/
lemma length_colQG_tight {h : ℕ} (cA : Bool → Fin h → Bool) (adj qEn : ι)
    (pG rG : Fin h → ι) (out : ι) (anc : ColAnc h → ι) :
    (colQG cA adj qEn pG rG out anc).length ≤ 24 * h + 19 := by
  refine (length_legalClass_le (colQGRaw_classical cA adj qEn pG rG out anc)).trans ?_
  unfold colQGRaw
  simp only [List.length_append, List.length_cons, List.length_nil, List.length_map]
  have h1 := BProg.length_compile_le (Node.colP h cA)
  have h2 := Node.length_colGates h cA
  simp only [Fintype.card_fin] at h1
  omega

/-- Linear gate count bound of `colQG`: `≤ 36 * h + 40`. -/
theorem length_colQG_le {h : ℕ} (cA : Bool → Fin h → Bool) (adj qEn : ι)
    (pG rG : Fin h → ι) (out : ι) (anc : ColAnc h → ι) :
    (colQG cA adj qEn pG rG out anc).length ≤ 36 * h + 40 :=
  (length_colQG_tight cA adj qEn pG rG out anc).trans (by omega)

end ColQG

/-! ### Child-mode setup `chMdG` -/

section ChMdG

variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-- Wire disjointness specification for `chMdG`. -/
structure ChMdDisj (e_col g chAdj chEn : ι) : Prop where
  ecol_ne_chEn : e_col ≠ chEn
  g_ne_chAdj : g ≠ chAdj
  chAdj_ne_chEn : chAdj ≠ chEn
  ecol_ne_chAdj : e_col ≠ chAdj
  g_ne_chEn : g ≠ chEn

/-- **Child-mode setup** (3 Clifford gates, 0 Toffolis, directly `Gate.Elem`):
sets `chEn := e_col` and `chAdj := !g` on clean `(chAdj, chEn)`, reading `e_col` and `g`
strictly read-only. -/
def chMdG (e_col g chAdj chEn : ι) : List (Gate ι) :=
  [Gate.cnot e_col chEn, Gate.x chAdj, Gate.cnot g chAdj]

lemma chMdG_classical (e_col g chAdj chEn : ι) :
    ∀ gt ∈ chMdG e_col g chAdj chEn, Circ.Classical gt := by
  intro gt hgt
  simp only [chMdG, List.mem_cons, List.not_mem_nil, or_false] at hgt
  rcases hgt with rfl | rfl | rfl <;> trivial

lemma chMdG_elem {e_col g chAdj chEn : ι} (hM : ChMdDisj e_col g chAdj chEn) :
    ∀ gt ∈ chMdG e_col g chAdj chEn, gt.Elem := by
  intro gt hgt
  simp only [chMdG, List.mem_cons, List.not_mem_nil, or_false] at hgt
  rcases hgt with rfl | rfl | rfl
  · exact hM.ecol_ne_chEn
  · trivial
  · exact hM.g_ne_chAdj

lemma chMdG_frame (e_col g chAdj chEn : ι) :
    Circ.Frame (chMdG e_col g chAdj chEn)
      (fun w => w = e_col ∨ w = g ∨ w = chAdj ∨ w = chEn) := by
  intro gt hgt w hw
  simp only [chMdG, List.mem_cons, List.not_mem_nil, or_false] at hgt
  rcases hgt with rfl | rfl | rfl <;>
    simp only [Gate.wires, List.mem_cons, List.not_mem_nil, or_false] at hw
  · rcases hw with rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr (Or.inr (Or.inr rfl))
  · subst hw; exact Or.inr (Or.inr (Or.inl rfl))
  · rcases hw with rfl | rfl
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr (Or.inl rfl))

lemma chMdG_notTarget_ecol {e_col g chAdj chEn : ι} (hM : ChMdDisj e_col g chAdj chEn) :
    ∀ gt ∈ chMdG e_col g chAdj chEn, Gate.NotTarget e_col gt := by
  intro gt hgt
  simp only [chMdG, List.mem_cons, List.not_mem_nil, or_false] at hgt
  rcases hgt with rfl | rfl | rfl
  · exact Ne.symm hM.ecol_ne_chEn
  · exact Ne.symm hM.ecol_ne_chAdj
  · exact Ne.symm hM.ecol_ne_chAdj

lemma chMdG_notTarget_g {e_col g chAdj chEn : ι} (hM : ChMdDisj e_col g chAdj chEn) :
    ∀ gt ∈ chMdG e_col g chAdj chEn, Gate.NotTarget g gt := by
  intro gt hgt
  simp only [chMdG, List.mem_cons, List.not_mem_nil, or_false] at hgt
  rcases hgt with rfl | rfl | rfl
  · exact Ne.symm hM.g_ne_chEn
  · exact Ne.symm hM.g_ne_chAdj
  · exact Ne.symm hM.g_ne_chAdj

lemma tof_chMdG (e_col g chAdj chEn : ι) :
    ((chMdG e_col g chAdj chEn).map Gate.tof).sum = 0 := rfl

lemma length_chMdG (e_col g chAdj chEn : ι) :
    (chMdG e_col g chAdj chEn).length = 3 := rfl

/-- Exact basis map of `chMdG` on arbitrary `z`. -/
lemma listFn_chMdG_general {e_col g chAdj chEn : ι} (hM : ChMdDisj e_col g chAdj chEn)
    (z : Bits ι) :
    Circ.listFn (chMdG e_col g chAdj chEn) z =
      Function.update (Function.update z chEn (xor (z chEn) (z e_col)))
        chAdj (xor (!z chAdj) (z g)) := by
  simp only [chMdG, Circ.listFn_cons, Circ.listFn_nil, Function.comp_apply, id, Gate.fn]
  funext w
  rw [cnotFun_apply g chAdj hM.g_ne_chAdj]
  by_cases hwA : w = chAdj
  · subst hwA
    simp only [if_true, Function.update_self, xFun,
      Function.update_of_ne hM.g_ne_chAdj,
      cnotFun_apply e_col chEn hM.ecol_ne_chEn,
      if_neg hM.chAdj_ne_chEn, if_neg hM.g_ne_chEn]
  · simp only [if_neg hwA, Function.update_of_ne hwA, xFun,
      cnotFun_apply e_col chEn hM.ecol_ne_chEn]
    by_cases hwE : w = chEn
    · subst hwE; simp
    · simp [hwE, Function.update_of_ne hwE]

/-- **Exact basis map of `chMdG` on clean `(chAdj, chEn)`**: sets `chEn := z e_col` and
`chAdj := !z g`, leaving all other wires unchanged. -/
theorem listFn_chMdG {e_col g chAdj chEn : ι} (hM : ChMdDisj e_col g chAdj chEn)
    (z : Bits ι) (hAdj : z chAdj = false) (hEn : z chEn = false) :
    Circ.listFn (chMdG e_col g chAdj chEn) z =
      Function.update (Function.update z chEn (z e_col)) chAdj (!z g) := by
  rw [listFn_chMdG_general hM z, hAdj, hEn, Bool.false_xor, Bool.not_false, Bool.true_xor]

/-- **Reverse of `chMdG`** cleanly restores `(chAdj, chEn)` from `(!z g, z e_col)` back to
`(false, false)`, leaving all other wires unchanged. -/
theorem listFn_chMdG_rev {e_col g chAdj chEn : ι} (hM : ChMdDisj e_col g chAdj chEn)
    (z : Bits ι) (hAdj : z chAdj = !z g) (hEn : z chEn = z e_col) :
    Circ.listFn (chMdG e_col g chAdj chEn).reverse z =
      Function.update (Function.update z chEn false) chAdj false := by
  set z0 := Function.update (Function.update z chEn false) chAdj false with hz0
  have hz0_adj : z0 chAdj = false := by simp [hz0]
  have hz0_en : z0 chEn = false := by
    rw [hz0, Function.update_of_ne (Ne.symm hM.chAdj_ne_chEn), Function.update_self]
  have hz0_ecol : z0 e_col = z e_col := by
    rw [hz0, Function.update_of_ne hM.ecol_ne_chAdj, Function.update_of_ne hM.ecol_ne_chEn]
  have hz0_g : z0 g = z g := by
    rw [hz0, Function.update_of_ne hM.g_ne_chAdj, Function.update_of_ne hM.g_ne_chEn]
  have hz0_eq : Circ.listFn (chMdG e_col g chAdj chEn) z0 = z := by
    rw [listFn_chMdG hM z0 hz0_adj hz0_en, hz0_ecol, hz0_g]
    funext w
    by_cases hwA : w = chAdj
    · subst hwA; simp [hAdj]
    · rw [Function.update_of_ne hwA]
      by_cases hwE : w = chEn
      · subst hwE; simp [hEn]
      · rw [Function.update_of_ne hwE, hz0, Function.update_of_ne hwA, Function.update_of_ne hwE]
  calc Circ.listFn (chMdG e_col g chAdj chEn).reverse z
      = Circ.listFn (chMdG e_col g chAdj chEn).reverse
          (Circ.listFn (chMdG e_col g chAdj chEn) z0) := by rw [hz0_eq]
    _ = z0 := Circ.listFn_reverse_apply _ _

end ChMdG

end Prop21

end Graded
