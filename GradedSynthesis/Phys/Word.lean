import GradedSynthesis.Phys.Slice
import GradedSynthesis.Phys.Words

/-!
# Label-selected gate words and register swaps

* `LFree.word`: a gate word selected by a few label wires (`W (x ∘ inp)`, length `≤ K₀`) as a
  resource-free step: the word is a masked product of the fixed template `tmplW K₀` (`K₀` copies
  of the library of all gates with distinct wires), the mask bits are looked up from the label,
  and every template gate is executed controlled by its mask bit.
* `swapL`: swapping registers by CNOT triples (`listFn_swapL`).
-/

open Matrix

set_option linter.unusedSectionVars false
set_option synthInstance.maxSize 2048

namespace Graded

namespace Node

/-! ### The gate library of a finite wire type -/

section Lib

variable (ι : Type) [Fintype ι] [DecidableEq ι]

/-- All gates on the wires `ι`. -/
noncomputable def allG : List (Gate ι) :=
  let L := (Finset.univ : Finset ι).toList
  L.map Gate.h ++ L.map Gate.x ++ L.map Gate.z ++ L.map Gate.s ++ L.map Gate.sdg ++
    L.map Gate.t ++ L.map Gate.tdg ++ (L.flatMap fun a => L.map (Gate.cnot a)) ++
    (L.flatMap fun a => L.map (Gate.cz a)) ++
    (L.flatMap fun a => L.flatMap fun b => L.map (Gate.toffoli a b))

lemma mem_allG (g : Gate ι) : g ∈ allG ι := by
  cases g <;> simp [allG]

/-- The library: all gates with distinct wires. -/
noncomputable def libW : List (Gate ι) := (allG ι).filter fun g => decide g.wires.Nodup

lemma mem_libW {g : Gate ι} (hg : g.wires.Nodup) : g ∈ libW ι := by
  simp [libW, mem_allG, hg]

lemma nodup_of_mem_libW {g : Gate ι} (hg : g ∈ libW ι) : g.wires.Nodup := by
  simp only [libW, List.mem_filter, decide_eq_true_eq] at hg
  exact hg.2

/-- The template: `K₀` copies of the library. -/
noncomputable def tmplW (K₀ : ℕ) : List (Gate ι) := (List.replicate K₀ (libW ι)).flatten

lemma tmplW_succ (K₀ : ℕ) : tmplW ι (K₀ + 1) = libW ι ++ tmplW ι K₀ := by
  simp [tmplW, List.replicate_succ]

lemma length_tmplW (K₀ : ℕ) : (tmplW ι K₀).length = K₀ * (libW ι).length := by
  induction K₀ with
  | zero => simp [tmplW]
  | succ K₀ ih => rw [tmplW_succ, List.length_append, ih]; ring

lemma nodup_of_mem_tmplW {K₀ : ℕ} {g : Gate ι} (hg : g ∈ tmplW ι K₀) : g.wires.Nodup := by
  simp only [tmplW, List.mem_flatten, List.mem_replicate] at hg
  obtain ⟨l, ⟨-, rfl⟩, hl⟩ := hg
  exact nodup_of_mem_libW ι hl

/-- **Words as masks** of the template. -/
theorem exists_maskW (K₀ : ℕ) (gs : List (Gate ι)) (hgs : ∀ g ∈ gs, g ∈ libW ι)
    (hlen : gs.length ≤ K₀) :
    ∃ bs : List Bool, bs.length = (tmplW ι K₀).length ∧
      S1.maskR (tmplW ι K₀) bs = Circ.listOp gs := by
  induction K₀ generalizing gs with
  | zero =>
    have : gs = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst this
    exact ⟨[], by simp [tmplW], by simp [Circ.listOp]⟩
  | succ K₀ ih =>
    cases gs with
    | nil =>
      refine ⟨List.replicate (tmplW ι (K₀ + 1)).length false, by simp, ?_⟩
      rw [S1.maskR_replicate_false]; rfl
    | cons g gs =>
      obtain ⟨bs₁, h1, e1⟩ := S1.exists_mask_one (hgs g List.mem_cons_self)
      obtain ⟨bs₂, h2, e2⟩ := ih gs (fun g' hg' => hgs g' (List.mem_cons_of_mem _ hg'))
        (by simp at hlen; omega)
      refine ⟨bs₁ ++ bs₂, ?_, ?_⟩
      · rw [tmplW_succ, List.length_append, List.length_append, h1, h2]
      · rw [tmplW_succ, S1.maskR_append _ _ _ _ h1, e1, e2]
        rfl

/-- Every word of length `≤ K₀` is a masked product of the template. -/
theorem exists_maskW_word (K₀ : ℕ) (gs : List (Gate ι)) (hlen : gs.length ≤ K₀) :
    ∃ bs : List Bool, bs.length = (tmplW ι K₀).length ∧
      S1.maskR (tmplW ι K₀) bs = Circ.listOp gs := by
  obtain ⟨bs, h1, h2⟩ := exists_maskW ι K₀ (S1.normL gs)
    (fun g hg => mem_libW ι (S1.nodup_normL gs g hg)) ((S1.length_normL gs).trans hlen)
  exact ⟨bs, h1, by rw [h2, S1.listOp_normL]⟩

end Lib

/-! ### Templates with indexed keys -/

section Keys

variable {X : Type} [Fintype X] [DecidableEq X]

/-- A template whose `i`-th gate is keyed by `i`. -/
def tmK : (tm : List (Gate X)) → List (Gate X × Fin tm.length)
  | [] => []
  | g :: tm => (g, 0) :: (tmK tm).map fun p => (p.1, p.2.succ)

lemma length_tmK : ∀ tm : List (Gate X), (tmK tm).length = tm.length
  | [] => rfl
  | g :: tm => by simp [tmK, length_tmK tm]

lemma mem_tmK : ∀ (tm : List (Gate X)) (p : Gate X × Fin tm.length), p ∈ tmK tm → p.1 ∈ tm
  | [], p, hp => by simp [tmK] at hp
  | g :: tm, p, hp => by
    simp only [tmK, List.mem_cons, List.mem_map] at hp
    rcases hp with rfl | ⟨q, hq, rfl⟩
    · exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (mem_tmK tm q hq)

lemma maskT_mapKey {K K' : Type} (tm : List (Gate X × K)) (f : K → K') (kv : Bits K') :
    maskT (tm.map fun p => (p.1, f p.2)) kv = maskT tm (kv ∘ f) := by
  induction tm with
  | nil => rfl
  | cons p tm ih =>
    show maskT (tm.map _) kv * _ = maskT tm (kv ∘ f) * _
    rw [ih]
    rfl

lemma maskT_tmK : ∀ (tm : List (Gate X)) (kv : Bits (Fin tm.length)),
    maskT (tmK tm) kv = S1.maskR tm (List.ofFn kv)
  | [], kv => by simp [tmK, maskT]
  | g :: tm, kv => by
    show maskT ((tmK tm).map _) kv * _ = _
    rw [maskT_mapKey, maskT_tmK tm, List.ofFn_succ, S1.maskR_cons]
    rfl

lemma ofFn_getD_eq (bs : List Bool) {n : ℕ} (hn : bs.length = n) :
    List.ofFn (fun i : Fin n => bs.getD i false) = bs := by
  subst hn
  apply List.ext_getElem
  · simp
  · intro i h1 h2
    simp [List.getD_eq_getElem?_getD, h2]

end Keys

/-! ### Label-selected words -/

section Word

variable {Lw X : Type} [Fintype Lw] [DecidableEq Lw] [Fintype X] [DecidableEq X]

lemma gsub_const' {K : Type*} (κ : K) (W : K → Op X) : gsub (fun _ => κ) W = W κ := by
  ext r r'; rfl

/-- **A label-selected word** as a resource-free step. -/
@[irreducible] noncomputable def LFree.word {I : Type} [Fintype I] [DecidableEq I] (inp : I → Lw) (K₀ : ℕ)
    (W : Bits I → List (Gate X)) (hW : ∀ v, (W v).length ≤ K₀) :
    LFree Lw X (fun x => Circ.listOp (W (x ∘ inp)))
      (3 * (K₀ * (libW X).length) + 4 * 2 ^ Fintype.card I)
      (1 + K₀ * (libW X).length + 2 ^ Fintype.card I)
      (11 * (K₀ * (libW X).length) + 2 * ((4 + K₀ * (libW X).length) * 2 ^ Fintype.card I)) := by
  choose bs hbs1 hbs2 using fun v => exists_maskW_word X K₀ (W v) (hW v)
  have hnd : ∀ p ∈ tmK (tmplW X K₀), p.1.wires.Nodup := fun p hp =>
    nodup_of_mem_tmplW X (mem_tmK _ p hp)
  have h := LFree.condT (Lw := Lw) (Sum.inl ∘ inp)
    (fun (i : Fin (tmplW X K₀).length) v => (bs v).getD i false) (tmK (tmplW X K₀)) hnd
    (fun x p _ r r' _ => rfl)
  have hl : ((tmK (tmplW X K₀)).length : ℝ) = K₀ * (libW X).length := by
    rw [length_tmK, length_tmplW]; push_cast; ring
  have hk : (Fintype.card (Fin (tmplW X K₀).length) : ℝ) = K₀ * (libW X).length := by
    rw [Fintype.card_fin, length_tmplW]; push_cast; ring
  refine (h.congrM fun x => ?_).weaken (le_of_eq (by rw [hl])) (le_of_eq (by rw [hk]))
    (le_of_eq (by rw [hl]; push_cast; rw [Fintype.card_fin, length_tmplW]; push_cast; ring))
  show gsub (fun _ => fun (i : Fin (tmplW X K₀).length) => (bs (x ∘ inp)).getD i false)
    (fun kv => Node.maskT (tmK (tmplW X K₀)) kv) = _
  rw [gsub_const', maskT_tmK, ofFn_getD_eq _ (hbs1 _), hbs2]

/-- A word executed in mode `(adj, en)`: `execOp` of a word is a word. -/
def modeWord {ι : Type} (gs : List (Gate ι)) (adj en : Bool) : List (Gate ι) :=
  if en then (if adj then S1.adjL gs else gs) else []

lemma listOp_modeWord {ι : Type} [Fintype ι] [DecidableEq ι] (gs : List (Gate ι))
    (adj en : Bool) : Circ.listOp (modeWord gs adj en) = execOp (Circ.listOp gs) adj en := by
  unfold modeWord execOp
  cases en
  · rfl
  · cases adj
    · rfl
    · exact S1.listOp_adjL gs

lemma length_modeWord {ι : Type} (gs : List (Gate ι)) (adj en : Bool) :
    (modeWord gs adj en).length ≤ gs.length := by
  unfold modeWord
  cases en
  · simp
  · cases adj
    · simp
    · simp [S1.adjL]

end Word

/-! ### Register swaps -/

section Swap

variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-- Swap of two wires by three CNOTs. -/
def swap3 (a b : ι) : List (Gate ι) := [Gate.cnot a b, Gate.cnot b a, Gate.cnot a b]

/-- Swaps of a list of wire pairs. -/
def swapL (l : List (ι × ι)) : List (Gate ι) := l.flatMap fun p => swap3 p.1 p.2

lemma cnotFun_apply (c t : ι) (hct : c ≠ t) (z : Bits ι) (w : ι) :
    cnotFun c t z w = if w = t then xor (z t) (z c) else z w := by
  unfold cnotFun
  rw [if_neg hct]
  by_cases hw : w = t
  · subst hw; rw [if_pos rfl, Function.update_self]
  · rw [if_neg hw, Function.update_of_ne hw]

lemma listFn_swap3 (a b : ι) (hab : a ≠ b) (z : Bits ι) :
    Circ.listFn (swap3 a b) z = z ∘ Equiv.swap a b := by
  funext w
  have e : Circ.listFn (swap3 a b) z = cnotFun a b (cnotFun b a (cnotFun a b z)) := rfl
  rw [e]
  simp only [cnotFun_apply _ _ hab, cnotFun_apply _ _ (Ne.symm hab), Function.comp_apply]
  by_cases hwa : w = a
  · subst hwa
    simp only [if_neg hab, Equiv.swap_apply_left, if_neg (Ne.symm hab)]
    cases z w <;> cases z b <;> rfl
  · by_cases hwb : w = b
    · subst hwb
      simp only [if_neg hab, Equiv.swap_apply_right, if_neg (Ne.symm hab)]
      cases z w <;> cases z a <;> rfl
    · simp only [if_neg hwa, if_neg hwb, Equiv.swap_apply_of_ne_of_ne hwa hwb]

lemma classical_swapL (l : List (ι × ι)) : ∀ g ∈ swapL l, Circ.Classical g := by
  intro g hg
  simp only [swapL, swap3, List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false] at hg
  obtain ⟨p, -, hg⟩ := hg
  rcases hg with rfl | rfl | rfl <;> trivial

lemma cost_swapL (l : List (ι × ι)) : ((swapL l).map Gate.cost).sum = 0 := by
  induction l with
  | nil => rfl
  | cons p l ih =>
    simp only [swapL, List.flatMap_cons, List.map_append, List.sum_append] at ih ⊢
    rw [ih]
    rfl

variable {V : Type} {r c : V → ι}

/-- **Swapping disjoint pairs of registers** (`r v ↔ c v` for `v ∈ L`). -/
lemma listFn_swapL (hr : Function.Injective r) (hc : Function.Injective c)
    (hrc : ∀ v v', r v ≠ c v') :
    ∀ (L : List V), L.Nodup → ∀ z : Bits ι,
      (∀ v ∈ L, Circ.listFn (swapL (L.map fun v => (r v, c v))) z (r v) = z (c v)) ∧
      (∀ v ∈ L, Circ.listFn (swapL (L.map fun v => (r v, c v))) z (c v) = z (r v)) ∧
      (∀ w, (∀ v ∈ L, r v ≠ w ∧ c v ≠ w) →
        Circ.listFn (swapL (L.map fun v => (r v, c v))) z w = z w)
  | [], _, z => by simp [swapL]
  | v₀ :: L, hnd, z => by
    have hnd' := (List.nodup_cons.1 hnd)
    have hS : Circ.listFn (swapL ((v₀ :: L).map fun v => (r v, c v))) z =
        Circ.listFn (swapL (L.map fun v => (r v, c v))) (z ∘ Equiv.swap (r v₀) (c v₀)) := by
      simp only [List.map_cons, swapL, List.flatMap_cons]
      rw [Circ.listFn_append, Function.comp_apply, listFn_swap3 _ _ (hrc v₀ v₀)]
    obtain ⟨ih1, ih2, ih3⟩ := listFn_swapL hr hc hrc L hnd'.2 (z ∘ Equiv.swap (r v₀) (c v₀))
    have hv₀ : ∀ v ∈ L, v ≠ v₀ := fun v hv h => hnd'.1 (h ▸ hv)
    refine ⟨?_, ?_, ?_⟩
    · intro v hv
      rw [hS]
      rcases List.mem_cons.1 hv with rfl | hv
      · rw [ih3 _ (fun v' hv' => ⟨fun h => hv₀ v' hv' (hr h), fun h => hrc _ _ h.symm⟩)]
        simp
      · rw [ih1 v hv]
        simp only [Function.comp_apply]
        rw [Equiv.swap_apply_of_ne_of_ne (fun h => hrc _ _ h.symm)
          (fun h => hv₀ v hv (hc h))]
    · intro v hv
      rw [hS]
      rcases List.mem_cons.1 hv with rfl | hv
      · rw [ih3 _ (fun v' hv' => ⟨fun h => hrc _ _ h, fun h => hv₀ v' hv' (hc h)⟩)]
        simp
      · rw [ih2 v hv]
        simp only [Function.comp_apply]
        rw [Equiv.swap_apply_of_ne_of_ne (fun h => hv₀ v hv (hr h)) (fun h => hrc _ _ h)]
    · intro w hw
      rw [hS, ih3 w (fun v hv => hw v (List.mem_cons_of_mem _ hv))]
      simp only [Function.comp_apply]
      rw [Equiv.swap_apply_of_ne_of_ne (fun h => (hw v₀ List.mem_cons_self).1 h.symm)
        (fun h => (hw v₀ List.mem_cons_self).2 h.symm)]

lemma wires_swapL_nodup (hrc : ∀ v v', r v ≠ c v') (L : List V) :
    ∀ g ∈ swapL (L.map fun v => (r v, c v)), g.wires.Nodup := by
  intro g hg
  simp only [swapL, swap3, List.mem_flatMap, List.mem_map, List.mem_cons, List.not_mem_nil,
    or_false] at hg
  obtain ⟨p, ⟨v, -, rfl⟩, hg⟩ := hg
  rcases hg with rfl | rfl | rfl <;> simp [Gate.wires, hrc v v, Ne.symm (hrc v v)]

end Swap

end Node

end Graded
