import GradedSynthesis.Level.NodeWrap
import GradedSynthesis.Level.Word

/-!
# The basis words of a node as word circuits

The node wrapper (`NodeLay.nodeC`) applies its first basis word in the mode of the node (`W`
forward, `V` in the adjoint) and its second word (`V†` forward, `W†` in the adjoint). For seeded
Walsh words placed on the node's data wires by a relabelling `eW'`, these are the word circuits
of `Level/Word.lean` with the seed chosen by the direction: the first word runs forward on the
seed `if a then s₁ else s₂`, the second in the adjoint on `if a then s₂ else s₁`.

* `blk_word₁_walsh`, `blk_word₂_walsh`: the two words of the node wrapper as blocks of a single
  seeded word in a fixed mode.
* `records_wordNode`: **the records of a word circuit for the node wrapper**: with a valid loader
  of the direction-selected seed, the word circuit gives the hypothesis `hw₁` (`i = 0`) or `hw₂`
  (`i = 1`) of `Level.records_nodeC`.
-/

open Matrix

set_option linter.unusedSectionVars false
set_option synthInstance.maxSize 16384

namespace Graded

namespace Level

open Prog Colour

variable {ι : Type} [Fintype ι] [DecidableEq ι] {h j : ℕ} {CW CD : Type} [Fintype CW]
  [DecidableEq CW] [Fintype CD] [DecidableEq CD]

lemma modeOp_μv0 {R : Type*} [Fintype R] [DecidableEq R] (W : Op R) (e : Bool) :
    modeOp W (WordLay.μv 0 e) = if e then W else 1 := by
  unfold modeOp WordLay.μv
  cases e <;> simp

lemma modeOp_μv1 {R : Type*} [Fintype R] [DecidableEq R] (W : Op R) (e : Bool) :
    modeOp W (WordLay.μv 1 e) = if e then Wᴴ else 1 := by
  unfold modeOp WordLay.μv
  cases e <;> simp

variable {u β t : ℕ} (hq : u + β ≠ 0) (eW' : Fin u ⊕ Fin β ≃ FW h j ⊕ CD)

/-- **The first word of the node wrapper** for seeded Walsh words: the word forward on the seed
selected by the direction. -/
lemma blk_word₁_walsh (L : NodeLay h j CW CD ι) (hL : L.OK)
    (s₁ s₂ : Bits ι → Bits (Fin (Walsh.WG.rW u β t))) :
    blk (qN L.q4) (L.word₁ (fun z => liftOp eW' (Walsh.walshUB u β hq t (s₁ z)))
        (fun z => liftOp eW' (Walsh.walshUB u β hq t (s₂ z)))) =
      blk ((qN L.q4 ∘ dN) ∘ eW') (fun z => modeOp (Walsh.walshUB u β hq t
        (if z L.wa then s₁ z else s₂ z)) (WordLay.μv 0 (z L.we))) := by
  have hqN := hL.qN_inj
  rw [← blk_liftOp (hqN.comp dN_injective) eW'.injective, ← blk_liftOp hqN dN_injective]
  congr 1
  funext z
  unfold NodeLay.word₁
  rw [modeOp_μv0]
  by_cases he : z L.we
  · by_cases ha : z L.wa
    · simp [he, ha]
    · simp [he, ha]
  · simp only [he, if_false, Bool.false_eq_true]
    rw [liftOp_one eW'.injective, liftOp_one dN_injective]

/-- **The second word of the node wrapper** for seeded Walsh words: the word in the adjoint on
the seed selected by the direction. -/
lemma blk_word₂_walsh (L : NodeLay h j CW CD ι) (hL : L.OK)
    (s₁ s₂ : Bits ι → Bits (Fin (Walsh.WG.rW u β t))) :
    blk (qN L.q4) (L.word₂ (fun z => liftOp eW' (Walsh.walshUB u β hq t (s₁ z)))
        (fun z => liftOp eW' (Walsh.walshUB u β hq t (s₂ z)))) =
      blk ((qN L.q4 ∘ dN) ∘ eW') (fun z => modeOp (Walsh.walshUB u β hq t
        (if z L.wa then s₂ z else s₁ z)) (WordLay.μv 1 (z L.we))) := by
  have hqN := hL.qN_inj
  rw [← blk_liftOp (hqN.comp dN_injective) eW'.injective, ← blk_liftOp hqN dN_injective]
  congr 1
  funext z
  unfold NodeLay.word₂
  rw [modeOp_μv1]
  by_cases he : z L.we
  · by_cases ha : z L.wa
    · simp [he, ha, liftOp_conjTranspose eW'.injective]
    · simp [he, ha, liftOp_conjTranspose eW'.injective]
  · simp only [he, if_false, Bool.false_eq_true]
    rw [liftOp_one eW'.injective, liftOp_one dN_injective]

/-- **The records of a word circuit of the node.** Let the word's data be the node's data wires
relabelled by `eW'` and its enable the node's enable. If the loader writes the seed `T` on every
input satisfying `Good`, the word circuit, on inputs whose rows satisfy `Good` with clean word
wires, applies `modeOp` of the word of `T` with mode wire `i` set to the enable, in one record. -/
theorem records_wordNode (Lw : WordLay ι u β t) (hLw : Lw.OK) (i : Fin 2) {ld : List (Gate ι)}
    {T : Bits ι → Bits (Fin (Walsh.WG.rW u β t))} {Good : Bits ι → Prop}
    (hld : Lw.LoadValid ld T Good) {Kc : Type*} [Fintype Kc] [DecidableEq Kc]
    (E : Matrix (Bits ι) Kc ℂ)
    (hE : ∀ z k, E z k ≠ 0 → Good z ∧ (∀ k, z (Lw.μ k) = false) ∧
      (∀ k, z (Lw.sd k) = false) ∧ ∀ x, z (Lw.sc x) = false) :
    RecordsAre (Circ.ofList (Lw.wordG hq i ld)) E
      (blk Lw.dat (fun z => modeOp (Walsh.walshUB u β hq t (T z)) (WordLay.μv i (z Lw.we))) * E)
      1 [1] := by
  rw [RecordsAre.ofList_iff, WordLay.wordG_mul hLw hq i hld E hE]
  simp

end Level

end Graded
