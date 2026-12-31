import GradedSynthesis.Gen.BasicReg
import GradedSynthesis.Semantics.Control
import GradedSynthesis.Semantics.PhaseFeed

/-!
# Counted generation of controlled gates, legalisation and word corrections (Theorem 2.2)

Generators on wire numbers (`Gen/Reg.lean`) for

* `ctrlR`, `ctrlListR`: the controlled version `Gate.ctrl c q g` of a gate (control `c`, clean
  ancilla `q`) and of a gate list (`ctrlList`); at most `11` gates per gate;
* `legalR`: the rewriting `Gate.legal` of a gate in the elementary gate set of Section 2.1. It
  compares wires, so the generator compares wire numbers (`eqN`), and its value lemma needs an
  injective numbering;
* `wordApplyR`, `wordCorrR`: the application `Circ.wordApply` of a loaded correction word and the
  word-register correction `Circ.wordCorr` of a consumed phase state (Eq. (160)). The loader is
  any counted loader `ldR` that computes the loader `ld` at the observed outcome.
-/

namespace Graded

namespace Gen

open Exec

section Ctrl

variable {ι : Type*}

/-- **The counted controlled gate** (`Gate.ctrl`) on wire numbers: the case analysis on the gate
is a match on its constructor; every gate of the result is charged. -/
def ctrlR (c q : ℕ) (g : Gate ℕ) : Cnt (List (Gate ℕ)) := litC (g.ctrl c q)

/-- The controlled version commutes with relabelling. -/
lemma map_ctrl {κ : Type*} (f : ι → κ) (c q : ι) (g : Gate ι) :
    (g.ctrl c q).map (Gate.map f) = (g.map f).ctrl (f c) (f q) := by
  cases g <;> rfl

/-- The controlled gate relabelled by `f`. -/
theorem ctrlR_val (f : ι → ℕ) (c q : ι) (g : Gate ι) :
    (ctrlR (f c) (f q) (g.map f)).val = (g.ctrl c q).map (Gate.map f) := by
  rw [ctrlR, litC_val, map_ctrl]

lemma length_ctrl_le (c q : ι) (g : Gate ι) : (g.ctrl c q).length ≤ 11 := by
  cases g <;> simp [Gate.ctrl]

@[simp] lemma ctrlR_cost (c q : ℕ) (g : Gate ℕ) : (ctrlR c q g).cost = (g.ctrl c q).length := by
  rw [ctrlR, litC_cost]

theorem ctrlR_cost_le (c q : ℕ) (g : Gate ℕ) : (ctrlR c q g).cost ≤ 11 := by
  rw [ctrlR_cost]
  exact length_ctrl_le c q g

/-- **The counted controlled gate list** (`ctrlList`). -/
def ctrlListR (c q : ℕ) (gs : List (Gate ℕ)) : Cnt (List (Gate ℕ)) := flatMapC (ctrlR c q) gs

/-- The controlled gate list relabelled by `f`. -/
theorem ctrlListR_val (f : ι → ℕ) (c q : ι) (gs : List (Gate ι)) :
    (ctrlListR (f c) (f q) (gs.map (Gate.map f))).val = (ctrlList c q gs).map (Gate.map f) := by
  rw [ctrlListR, flatMapC_val, ctrlList, List.flatMap_map, List.map_flatMap]
  exact List.flatMap_congr fun g _ => ctrlR_val f c q g

/-- The controlled gate list costs at most `23` operations per gate. -/
theorem ctrlListR_cost_le (c q : ℕ) (gs : List (Gate ℕ)) :
    (ctrlListR c q gs).cost ≤ gs.length * 23 :=
  flatMapC_cost_le _ gs fun g _ => by
    have h1 := ctrlR_cost_le c q g
    have h2 : (ctrlR c q g).val.length ≤ 11 := by
      rw [ctrlR, litC_val]
      exact length_ctrl_le c q g
    omega

lemma length_ctrlListR_le (c q : ℕ) (gs : List (Gate ℕ)) :
    (ctrlListR c q gs).val.length ≤ 11 * gs.length := by
  rw [ctrlListR, length_flatMapC_val]
  have := List.sum_le_card_nsmul (gs.map fun g => (ctrlR c q g).val.length) 11 (fun x hx => by
    obtain ⟨g, -, rfl⟩ := List.mem_map.1 hx
    rw [ctrlR, litC_val]
    exact length_ctrl_le c q g)
  simpa [mul_comm] using this

end Ctrl

/-! ### Legalisation -/

section Legal

variable {ι : Type*}

/-- **The counted legalisation of a gate** (`Gate.legal`): coinciding wire numbers are detected
by counted comparisons. -/
def legalR : Gate ℕ → Cnt (List (Gate ℕ))
  | .cz a b => do
    let e ← eqN a b
    if e then litC [Gate.z a] else litC [Gate.h b, Gate.cnot a b, Gate.h b]
  | .cnot c t => do
    let e ← eqN c t
    if e then pure [] else litC [Gate.cnot c t]
  | .toffoli c₁ c₂ t => do
    let e₁ ← eqN c₁ t
    let e₂ ← eqN c₂ t
    let e₃ ← eqN c₁ c₂
    if e₁ || e₂ then pure []
    else if e₃ then litC [Gate.cnot c₁ t] else litC [Gate.toffoli c₁ c₂ t]
  | .h i => litC [Gate.h i]
  | .x i => litC [Gate.x i]
  | .z i => litC [Gate.z i]
  | .s i => litC [Gate.s i]
  | .sdg i => litC [Gate.sdg i]
  | .t i => litC [Gate.t i]
  | .tdg i => litC [Gate.tdg i]

/-- **The legalised gate relabelled by an injective numbering `f`.** -/
theorem legalR_val [DecidableEq ι] (f : ι → ℕ) (hf : Function.Injective f) (g : Gate ι) :
    (legalR (g.map f)).val = g.legal.map (Gate.map f) := by
  cases g with
  | cz a b =>
    simp only [Gate.map, legalR, val_bind, eqN_val, Gate.legal]
    by_cases h : a = b
    · subst h
      simp [Gate.map]
    · have h' : f a ≠ f b := fun e => h (hf e)
      simp [h, h', Gate.map]
  | cnot c t =>
    simp only [Gate.map, legalR, val_bind, eqN_val, Gate.legal]
    by_cases h : c = t
    · subst h
      simp
    · have h' : f c ≠ f t := fun e => h (hf e)
      simp [h, h', Gate.map]
  | toffoli c₁ c₂ t =>
    simp only [Gate.map, legalR, val_bind, eqN_val, Gate.legal, hf.eq_iff]
    by_cases h₁ : c₁ = t ∨ c₂ = t
    · rw [if_pos h₁]
      rcases h₁ with h₁ | h₁ <;> simp [h₁]
    · rw [if_neg h₁]
      have h₁' : ¬ (c₁ = t) := fun e => h₁ (Or.inl e)
      have h₂' : ¬ (c₂ = t) := fun e => h₁ (Or.inr e)
      by_cases h₃ : c₁ = c₂
      · simp [h₂', h₃, Gate.map]
      · simp [h₁', h₂', h₃, Gate.map]
  | h i => simp [legalR, Gate.legal, Gate.map]
  | x i => simp [legalR, Gate.legal, Gate.map]
  | z i => simp [legalR, Gate.legal, Gate.map]
  | s i => simp [legalR, Gate.legal, Gate.map]
  | sdg i => simp [legalR, Gate.legal, Gate.map]
  | t i => simp [legalR, Gate.legal, Gate.map]
  | tdg i => simp [legalR, Gate.legal, Gate.map]

/-- The legalisation of a gate on wire numbers below `2^Z` costs at most `3 cB Z + 3`. -/
theorem legalR_cost_le {Z : ℕ} (g : Gate ℕ) (hg : ∀ v ∈ g.wires, v < 2 ^ Z) :
    (legalR g).cost ≤ 3 * cB Z + 3 := by
  cases g with
  | cz a b =>
    simp only [Gate.wires, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
      forall_eq] at hg
    have h1 : cN a b ≤ cB Z := cN_le_cB hg.1 hg.2
    simp only [legalR, cost_bind, eqN_cost, eqN_val]
    split_ifs <;> simp <;> omega
  | cnot c t =>
    simp only [Gate.wires, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
      forall_eq] at hg
    have h1 : cN c t ≤ cB Z := cN_le_cB hg.1 hg.2
    simp only [legalR, cost_bind, eqN_cost, eqN_val]
    split_ifs <;> simp <;> omega
  | toffoli c₁ c₂ t =>
    simp only [Gate.wires, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
      forall_eq] at hg
    have h1 : cN c₁ t ≤ cB Z := cN_le_cB hg.1 hg.2.2
    have h2 : cN c₂ t ≤ cB Z := cN_le_cB hg.2.1 hg.2.2
    have h3 : cN c₁ c₂ ≤ cB Z := cN_le_cB hg.1 hg.2.1
    simp only [legalR, cost_bind, eqN_cost, eqN_val]
    split_ifs <;> simp <;> omega
  | h i => simp [legalR]
  | x i => simp [legalR]
  | z i => simp [legalR]
  | s i => simp [legalR]
  | sdg i => simp [legalR]
  | t i => simp [legalR]
  | tdg i => simp [legalR]

lemma length_legalR_le (g : Gate ℕ) : (legalR g).val.length ≤ 3 := by
  cases g <;> simp only [legalR, val_bind, eqN_val] <;> (try split_ifs) <;> simp

end Legal

/-! ### Word corrections -/

section Word

variable {ι : Type*}

/-- **The counted application of a loaded correction word** (`Circ.wordApply`): controlled `Z`
from `cR k` onto `oR k` for `k < m`, then `Z` on `c₀`. -/
def wordApplyR (m : ℕ) (cR : ℕ → Cnt ℕ) (c₀ : ℕ) (oR : ℕ → Cnt ℕ) : Cnt (List (Gate ℕ)) := do
  let l ← forC m fun k => do
    let a ← cR k
    let b ← oR k
    pure (Gate.cz a b)
  let t ← litC [Gate.z c₀]
  appendC l t

/-- The application of a correction word relabelled by `f`. -/
theorem wordApplyR_val (f : ι → ℕ) {m : ℕ} (c : Fin m → ι) (c₀ : ι) (o : Fin m → ι)
    (cR oR : ℕ → Cnt ℕ) (hc : ∀ i : Fin m, (cR i).val = f (c i))
    (ho : ∀ i : Fin m, (oR i).val = f (o i)) :
    (wordApplyR m cR (f c₀) oR).val = (Circ.wordApply c c₀ o).map (Gate.map f) := by
  simp only [wordApplyR, val_bind, forC_val, litC_val, appendC_val, Circ.wordApply,
    List.map_append, List.map_map, List.map_cons, List.map_nil]
  congr 1
  refine List.map_congr_left fun i _ => ?_
  simp [hc i, ho i, Gate.map]

lemma length_wordApplyR (m : ℕ) (cR : ℕ → Cnt ℕ) (c₀ : ℕ) (oR : ℕ → Cnt ℕ) :
    (wordApplyR m cR c₀ oR).val.length = m + 1 := by
  simp only [wordApplyR, val_bind, appendC_val, List.length_append, length_forC_val, litC_val,
    List.length_cons, List.length_nil]

/-- The cost of applying a correction word. -/
theorem wordApplyR_cost_le {Z : ℕ} (m : ℕ) (cR : ℕ → Cnt ℕ) (c₀ : ℕ) (oR : ℕ → Cnt ℕ)
    (cc co : ℕ) (hm : m < 2 ^ Z) (hc : ∀ i, i < m → (cR i).cost ≤ cc)
    (ho : ∀ i, i < m → (oR i).cost ≤ co) :
    (wordApplyR m cR c₀ oR).cost ≤ m * (cB Z + cc + co + 2) + 2 := by
  have h := forC_cost_le (B := cc + co) m (fun k => do
    let a ← cR k
    let b ← oR k
    pure (Gate.cz a b)) hm fun i hi => by
      simp only [cost_bind, cost_pure, add_zero]
      exact Nat.add_le_add (hc i hi) (ho i hi)
  simp only [wordApplyR, cost_bind, litC_cost, appendC_cost, length_forC_val, List.length_cons,
    List.length_nil]
  calc _ ≤ m * (cB Z + (cc + co) + 1) + (1 + (m + 1)) := by omega
    _ = m * (cB Z + cc + co + 2) + 2 := by ring

/-- **The counted word-register correction** (`Circ.wordCorr`) at an observed outcome `s`
(given in any form `σ`): the counted loader `ldR s`, the application of the word, and the
reversed loader. -/
def wordCorrR {σ : Type} (ldR : σ → Cnt (List (Gate ℕ))) (m : ℕ) (cR : ℕ → Cnt ℕ) (c₀ : ℕ)
    (oR : ℕ → Cnt ℕ) (s : σ) : Cnt (List (Gate ℕ)) := do
  let l ← ldR s
  let a ← wordApplyR m cR c₀ oR
  let r ← reverseC l
  let la ← appendC l a
  appendC la r

/-- **The word-register correction relabelled by `f`**, from the relabelled loader. -/
theorem wordCorrR_val (f : ι → ℕ) {m : ℕ} (ld : Bits (Fin m) → List (Gate ι)) (c : Fin m → ι)
    (c₀ : ι) (o : Fin m → ι) (s : Bits (Fin m)) {σ : Type} (ldR : σ → Cnt (List (Gate ℕ)))
    (cR oR : ℕ → Cnt ℕ) (s' : σ) (hld : (ldR s').val = (ld s).map (Gate.map f))
    (hc : ∀ i : Fin m, (cR i).val = f (c i)) (ho : ∀ i : Fin m, (oR i).val = f (o i)) :
    (wordCorrR ldR m cR (f c₀) oR s').val = (Circ.wordCorr ld c c₀ o s).map (Gate.map f) := by
  simp only [wordCorrR, val_bind, appendC_val, reverseC_val, hld,
    wordApplyR_val f c c₀ o cR oR hc ho, Circ.wordCorr, List.map_append, List.map_reverse]

/-- The cost of the word-register correction: the loader (cost at most `cl`, at most `L`
gates), the application, the reversal and the concatenations. -/
theorem wordCorrR_cost_le {Z : ℕ} {σ : Type} (ldR : σ → Cnt (List (Gate ℕ))) (m : ℕ)
    (cR : ℕ → Cnt ℕ) (c₀ : ℕ) (oR : ℕ → Cnt ℕ) (s : σ) (cl L cc co : ℕ) (hm : m < 2 ^ Z)
    (hl : (ldR s).cost ≤ cl) (hL : (ldR s).val.length ≤ L)
    (hc : ∀ i, i < m → (cR i).cost ≤ cc) (ho : ∀ i, i < m → (oR i).cost ≤ co) :
    (wordCorrR ldR m cR c₀ oR s).cost ≤ cl + 3 * L + m * (cB Z + cc + co + 3) + 5 := by
  have hA := wordApplyR_cost_le m cR c₀ oR cc co hm hc ho
  simp only [wordCorrR, cost_bind, reverseC_cost, appendC_cost, appendC_val,
    List.length_append, length_wordApplyR]
  calc _ ≤ cl + (m * (cB Z + cc + co + 2) + 2 + (L + ((L + 1) + (L + (m + 1) + 1)))) := by
        omega
    _ = cl + 3 * L + m * (cB Z + cc + co + 3) + 5 := by ring

end Word

end Gen

end Graded
