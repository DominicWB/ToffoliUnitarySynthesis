import GradedSynthesis.Colour.FedDirE

/-!
# The coherent reversal of the pending phase states on an abstract layout (Section 7.2)

When the direction is coherent, the order of the array of prepared phase states is reversed
conditionally by swapping opposite pairs (Appendix D). Here the wires form an arbitrary type `ι`
and the slot bits have an arbitrary injective placement `y c d β` (triple `c`, destination pair
`d`, bit `β` of the `2w` bits of the pair), for instance the slot wires `Supply.Wires.yW` of a
supply on `ι`.

* `RRev.τG y ρ`: for an involution `ρ` of the triples, the permutation of the wires exchanging the
  bit `(c, d, β)` with the bit `(ρ c, d, β)` and fixing every other wire.
* `RRev.revG y ρ cw`: the controlled swaps (`Node.cswapL`) of the pairs of bits `(c, d, β)` and
  `(ρ c, d, β)` with `c < ρ c`, controlled by the wire `cw`. `listOp_revG`: it is the monomial
  of the basis map `σG`, the slot permutation when `cw` is set and the identity otherwise.
  `revG_mul_clean`: it fixes rows with clean slots. `revG_mul_self`: it is its own inverse.
  `pres_revG`, `frame_revG`: it changes only the slot wires and acts only on them and the
  control. `counts_revG`: it is elementary, with one Toffoli gate (its only non-Clifford gate) and
  three gates per exchanged pair.
* `RRev.revG_pendY`: for pending states `pendY y (g c) (bl c) (c, d)` of all slots, in any order,
  whose labels `bl c` avoid the slots, agree on partner triples and hold the control at the
  position `kD`, the reversal takes the product of the pending states to the product of the
  pending states of the tables `tabG ρ g kD` (triple `c` reads the matrix of `ρ c` when the label
  bit `kD` is set), followed by the reversal. `revG_pendY_clean`: on rows with clean slots the
  reversal turns the forward pending states into those of the tables `tabG ρ g kD`.
  `revG_pend`, `revG_pend_clean`: the same for the compact pending states `W.pendC` of a supply
  `W` on `ι` (`pendC_eq_pendY`). `liftOp_pendY`: pending states on a part of the wires, placed by
  an injective map, are pending states of the placed slots and labels.
* The bundles: with `H = B s` triples, element `b` of the bundle of colour `i` is the triple
  `B i + b` (`trG`), and `revTG` exchanges the bundles of the colours `i` and `s - 1 - i` element
  by element. `card_lowTr`: `⌊s/2⌋ B` triples lie below their partner, so the reversal of the
  bundles consists of `⌊s/2⌋ · B · 3 · 2w` controlled swaps (`card_lowRev`,
  `length_pairsG_bundle`), with as many Toffoli gates and three times as many gates
  (`counts_revG_bundle`). `revG_pend_bundle`, `revG_pend_bundle_clean` and, for tables of colours,
  `revG_pend_colour` (the tables `tabRG tab kD` read the table of colour `i.rev` when the label
  bit `kD` is set).
-/

open Matrix

set_option linter.unusedSectionVars false

namespace Graded

namespace Level

namespace RRev

open Supply Parity

/-! ### The slot bits and their permutation -/

section Perm

variable {ι : Type} [Fintype ι] [DecidableEq ι] {H w : ℕ}

/-- The index of a slot bit: triple `c`, destination pair `d`, bit `β`. -/
abbrev SBit (H w : ℕ) : Type := Fin H × Fin 3 × Fin (w + w)

/-- The wire of a slot bit under the slot placement `y`. -/
def ySl (y : Fin H → Fin 3 → Fin (w + w) → ι) (x : SBit H w) : ι := y x.1 x.2.1 x.2.2

/-- The partner of a slot bit: the same position in the partner triple `ρ c`. -/
def rvX (ρ : Fin H → Fin H) (x : SBit H w) : SBit H w := (ρ x.1, x.2)

lemma rvX_rvX {ρ : Fin H → Fin H} (hρ : Function.Involutive ρ) (x : SBit H w) :
    rvX ρ (rvX ρ x) = x := by
  simp [rvX, hρ x.1]

variable (y : Fin H → Fin 3 → Fin (w + w) → ι) (ρ : Fin H → Fin H)

/-- **The slot permutation**: the bit `(c, d, β)` to the bit `(ρ c, d, β)`, every other wire
fixed. -/
noncomputable def τG : ι → ι := Function.extend (ySl y) (ySl y ∘ rvX ρ) id

/-- The slot bits of the triples below their partner. -/
abbrev LowG (ρ : Fin H → Fin H) (w : ℕ) : Type := {x : SBit H w // x.1 < ρ x.1}

/-- **The exchanged pairs**: the bits `(c, d, β)` and `(ρ c, d, β)` for every triple `c < ρ c`. -/
noncomputable def pairsG : List (ι × ι) :=
  (Enum.elems : List (LowG ρ w)).map fun x => (ySl y x.1, ySl y (rvX ρ x.1))

/-- **The coherent reversal**: controlled by the wire `cw`, the bit `(c, d, β)` is exchanged with
the bit `(ρ c, d, β)` for every triple `c < ρ c` (controlled swaps). -/
noncomputable def revG (cw : ι) : List (Gate ι) := Node.cswapL cw (pairsG y ρ)

/-- The basis map of the reversal: the slot permutation when the control is set, the identity
otherwise. -/
noncomputable def σG (cw : ι) (z : Bits ι) : Bits ι := if z cw then z ∘ τG y ρ else z

/-- The Hadamard wires of the slots of a list, in the order of the Hadamard layers of the
product of their pending states. -/
def wsL (l : List (Fin H × Fin 3)) : List ι := l.reverse.flatMap fun cd => List.ofFn (y cd.1 cd.2)

variable {y ρ}

lemma τG_ySl (hy : Function.Injective (ySl y)) (x : SBit H w) :
    τG y ρ (ySl y x) = ySl y (rvX ρ x) :=
  hy.extend_apply _ _ x

lemma τG_y (hy : Function.Injective (ySl y)) (c : Fin H) (d : Fin 3) (β : Fin (w + w)) :
    τG y ρ (y c d β) = y (ρ c) d β :=
  τG_ySl hy (c, d, β)

lemma τG_off (v : ι) (hv : ∀ x, ySl y x ≠ v) : τG y ρ v = v :=
  Function.extend_apply' _ _ _ fun ⟨x, hx⟩ => hv x hx

lemma τG_invol (hy : Function.Injective (ySl y)) (hρ : Function.Involutive ρ) :
    Function.Involutive (τG y ρ) := by
  intro v
  by_cases hv : ∃ x, ySl y x = v
  · obtain ⟨x, rfl⟩ := hv
    rw [τG_ySl hy, τG_ySl hy, rvX_rvX hρ]
  · simp only [not_exists] at hv
    rw [τG_off v hv, τG_off v hv]

lemma low_ne_rev (hy : Function.Injective (ySl y)) (hρ : Function.Involutive ρ)
    (x x' : LowG ρ w) : ySl y x.1 ≠ ySl y (rvX ρ x'.1) := by
  intro h
  have e := hy h
  have h1 := x.2
  have h2 := x'.2
  rw [e] at h1
  simp only [rvX, hρ x'.1.1] at h1
  exact lt_asymm h1 h2

/-- **The swaps realise the slot permutation.** -/
lemma listFn_swap_pairsG (hy : Function.Injective (ySl y)) (hρ : Function.Involutive ρ)
    (z : Bits ι) : Circ.listFn (Node.swapL (pairsG y ρ)) z = z ∘ τG y ρ := by
  have hr : Function.Injective fun x : LowG ρ w => ySl y x.1 :=
    fun x x' hxx => Subtype.ext (hy hxx)
  have hc : Function.Injective fun x : LowG ρ w => ySl y (rvX ρ x.1) := fun x x' hxx => by
    have e := hy hxx
    exact Subtype.ext (by rw [← rvX_rvX hρ x.1, e, rvX_rvX hρ])
  obtain ⟨h1, h2, h3⟩ := Node.listFn_swapL hr hc (fun x x' => low_ne_rev hy hρ x x')
    (Enum.elems : List (LowG ρ w)) Enum.nodup_elems z
  funext v
  simp only [Function.comp_apply]
  by_cases hv : ∃ x, ySl y x = v
  · obtain ⟨x, rfl⟩ := hv
    rw [τG_ySl hy]
    rcases lt_trichotomy x.1 (ρ x.1) with hl | he | hg
    · exact h1 ⟨x, hl⟩ (Enum.mem_elems _)
    · have hx : rvX ρ x = x := Prod.ext he.symm rfl
      rw [hx]
      apply h3
      intro x' _
      constructor
      · intro hx'
        have e := hy hx'
        have h' := x'.2
        rw [e] at h'
        exact absurd he (ne_of_lt h')
      · intro hx'
        have e := hy hx'
        have h' := x'.2
        rw [← rvX_rvX hρ x'.1, e] at h'
        simp only [rvX, hρ x.1] at h'
        exact absurd he.symm (ne_of_lt h')
    · have hlow : (rvX ρ x).1 < ρ (rvX ρ x).1 := by
        simp only [rvX, hρ x.1]
        exact hg
      have := h2 ⟨rvX ρ x, hlow⟩ (Enum.mem_elems _)
      simp only [rvX_rvX hρ] at this
      exact this
  · simp only [not_exists] at hv
    rw [τG_off v hv]
    apply h3
    intro x' _
    exact ⟨hv _, hv _⟩

/-! ### The controlled swaps -/

lemma classical_revG (cw : ι) : ∀ g ∈ revG y ρ cw, Circ.Classical g :=
  Node.classical_cswapL _ _

/-- The exchanged pairs consist of two distinct wires, both different from the control. -/
lemma pairsG_ne (hy : Function.Injective (ySl y)) (hρ : Function.Involutive ρ) (cw : ι)
    (hcw : ∀ c d β, y c d β ≠ cw) : ∀ p ∈ pairsG y ρ, p.1 ≠ p.2 ∧ cw ≠ p.1 ∧ cw ≠ p.2 := by
  intro p hp
  simp only [pairsG, List.mem_map] at hp
  obtain ⟨x, -, rfl⟩ := hp
  exact ⟨low_ne_rev hy hρ x x, fun h' => hcw _ _ _ h'.symm, fun h' => hcw _ _ _ h'.symm⟩

lemma listFn_revG (hy : Function.Injective (ySl y)) (hρ : Function.Involutive ρ) (cw : ι)
    (hcw : ∀ c d β, y c d β ≠ cw) (z : Bits ι) :
    Circ.listFn (revG y ρ cw) z = σG y ρ cw z := by
  unfold revG σG
  rw [Node.listFn_cswapL _ _ (pairsG_ne hy hρ cw hcw)]
  split_ifs
  · exact listFn_swap_pairsG hy hρ z
  · rfl

/-- **The reversal acts on the basis by `σG`**: the slot permutation when the control is set,
the identity otherwise. -/
theorem listOp_revG (hy : Function.Injective (ySl y)) (hρ : Function.Involutive ρ) (cw : ι)
    (hcw : ∀ c d β, y c d β ≠ cw) :
    Circ.listOp (revG y ρ cw) = mono (σG y ρ cw) (fun _ => 1) := by
  rw [Circ.listOp_classical _ (classical_revG cw)]
  congr 1
  funext z
  exact listFn_revG hy hρ cw hcw z

lemma τG_cw (cw : ι) (hcw : ∀ c d β, y c d β ≠ cw) : τG y ρ cw = cw :=
  τG_off cw fun x => hcw x.1 x.2.1 x.2.2

lemma σG_invol (hy : Function.Injective (ySl y)) (hρ : Function.Involutive ρ) (cw : ι)
    (hcw : ∀ c d β, y c d β ≠ cw) (z : Bits ι) : σG y ρ cw (σG y ρ cw z) = z := by
  unfold σG
  by_cases hz : z cw
  · rw [if_pos hz, if_pos (by rw [Function.comp_apply, τG_cw cw hcw]; exact hz)]
    funext v
    simp only [Function.comp_apply, τG_invol hy hρ v]
  · rw [if_neg hz, if_neg hz]

lemma σG_cw (cw : ι) (hcw : ∀ c d β, y c d β ≠ cw) (z : Bits ι) : σG y ρ cw z cw = z cw := by
  unfold σG
  split_ifs
  · rw [Function.comp_apply, τG_cw cw hcw]
  · rfl

lemma σG_off (cw : ι) (z : Bits ι) (v : ι) (hv : ∀ c d β, y c d β ≠ v) :
    σG y ρ cw z v = z v := by
  unfold σG
  split_ifs
  · rw [Function.comp_apply, τG_off v fun x => hv x.1 x.2.1 x.2.2]
  · rfl

/-- The basis map fixes the rows with clean slots. -/
lemma σG_clean (hy : Function.Injective (ySl y)) (cw : ι) (z : Bits ι)
    (hz : ∀ c d β, z (y c d β) = false) : σG y ρ cw z = z := by
  funext v
  by_cases hv : ∃ x, ySl y x = v
  · obtain ⟨x, rfl⟩ := hv
    unfold σG
    split_ifs
    · rw [Function.comp_apply, τG_ySl hy]
      exact (hz _ _ _).trans (hz _ _ _).symm
    · rfl
  · simp only [not_exists] at hv
    exact σG_off cw z _ fun c d β => hv (c, d, β)

/-- **The reversal fixes rows with clean slots.** -/
theorem revG_mul_clean (hy : Function.Injective (ySl y)) (hρ : Function.Involutive ρ) (cw : ι)
    (hcw : ∀ c d β, y c d β ≠ cw) {Kc : Type*} (E : Matrix (Bits ι) Kc ℂ)
    (hE : ∀ z k', E z k' ≠ 0 → ∀ c d β, z (y c d β) = false) :
    Circ.listOp (revG y ρ cw) * E = E := by
  rw [listOp_revG hy hρ cw hcw]
  ext z k'
  rw [mono_mul_apply, Finset.sum_eq_single (σG y ρ cw z)]
  · rw [σG_invol hy hρ cw hcw, if_pos rfl, one_mul]
    by_cases h0 : E (σG y ρ cw z) k' = 0
    · rw [h0]
      by_contra hz
      rw [σG_clean hy cw z (hE z k' (Ne.symm hz))] at h0
      exact hz h0.symm
    · have := σG_clean (ρ := ρ) hy cw _ (hE _ k' h0)
      rw [σG_invol hy hρ cw hcw] at this
      rw [← this]
  · intro b _ hb
    rw [if_neg]
    intro hzb
    apply hb
    rw [hzb, σG_invol hy hρ cw hcw]
  · simp

/-- **The reversal is its own inverse.** -/
lemma revG_mul_self (hy : Function.Injective (ySl y)) (hρ : Function.Involutive ρ) (cw : ι)
    (hcw : ∀ c d β, y c d β ≠ cw) :
    Circ.listOp (revG y ρ cw) * Circ.listOp (revG y ρ cw) = 1 := by
  rw [listOp_revG hy hρ cw hcw, mono_mul_mono, ← mono_id_one]
  congr 1
  · funext z
    exact σG_invol hy hρ cw hcw z
  · funext z
    rw [one_mul]

/-- **The reversal changes only the slot wires.** -/
lemma pres_revG (hy : Function.Injective (ySl y)) (hρ : Function.Involutive ρ) (cw : ι)
    (hcw : ∀ c d β, y c d β ≠ cw) :
    Supply.Pres (Circ.listOp (revG y ρ cw)) (fun v => ∃ c d β, y c d β = v) := by
  rw [listOp_revG hy hρ cw hcw]
  intro z z' hz v hv
  rw [mono_apply] at hz
  split_ifs at hz with h
  · rw [h]
    exact σG_off cw z' v fun c d β e => hv ⟨c, d, β, e⟩
  · exact absurd rfl hz

/-- **A diagonal phase through the reversal**: `θ` becomes `θ'` when `θ z = θ' (σG z)`. -/
lemma revG_mono_id (hy : Function.Injective (ySl y)) (hρ : Function.Involutive ρ) (cw : ι)
    (hcw : ∀ c d β, y c d β ≠ cw) (θ θ' : Bits ι → ℂ) (h : ∀ z, θ z = θ' (σG y ρ cw z)) :
    Circ.listOp (revG y ρ cw) * mono id θ = mono id θ' * Circ.listOp (revG y ρ cw) := by
  rw [listOp_revG hy hρ cw hcw]
  exact Colour.mono_comm_mono_id θ θ' h

/-- **The wires of the reversal**: the control and the slot bits. -/
lemma frame_revG (cw : ι) :
    Circ.Frame (revG y ρ cw) (fun v => v = cw ∨ ∃ c d β, y c d β = v) := by
  intro g hg v hv
  simp only [revG, Node.cswapL, pairsG, List.mem_flatMap, List.mem_map] at hg
  obtain ⟨p, ⟨x, -, rfl⟩, hg⟩ := hg
  simp only [Node.cswap, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl <;>
    simp only [Gate.wires, List.mem_cons, List.not_mem_nil, or_false] at hv <;>
    rcases hv with rfl | rfl | rfl <;>
    first
      | exact Or.inl rfl
      | exact Or.inr ⟨_, _, _, rfl⟩

/-! ### Resources of the reversal -/

/-- **One exchanged pair per slot bit of the triples below their partner.** -/
lemma length_pairsG : (pairsG y ρ).length = Fintype.card (LowG ρ w) := by
  rw [pairsG, List.length_map, Enum.length_elems]

/-- **Three gates per exchanged pair.** -/
lemma length_revG (cw : ι) : (revG y ρ cw).length = 3 * Fintype.card (LowG ρ w) := by
  rw [revG, Node.length_cswapL, length_pairsG]

/-- **One Toffoli gate per exchanged pair.** -/
lemma tof_revG (cw : ι) : ((revG y ρ cw).map Gate.tof).sum = Fintype.card (LowG ρ w) := by
  rw [revG, Colour.tof_cswapL, length_pairsG]

/-- **One non-Clifford gate per exchanged pair.** -/
lemma cost_revG (cw : ι) : ((revG y ρ cw).map Gate.cost).sum = Fintype.card (LowG ρ w) := by
  rw [revG, Node.cost_cswapL, length_pairsG]

/-- **The reversal is elementary** when the control is not a slot wire. -/
lemma elem_revG (hy : Function.Injective (ySl y)) (hρ : Function.Involutive ρ) (cw : ι)
    (hcw : ∀ c d β, y c d β ≠ cw) : ∀ g ∈ revG y ρ cw, g.Elem :=
  Colour.elem_cswapL cw _ (pairsG_ne hy hρ cw hcw)

/-- **Resources of the reversal**: elementary, with one Toffoli gate (the only non-Clifford gate)
and three gates per exchanged pair. -/
theorem counts_revG (hy : Function.Injective (ySl y)) (hρ : Function.Involutive ρ) (cw : ι)
    (hcw : ∀ c d β, y c d β ≠ cw) :
    (Circ.ofList (revG y ρ cw)).Elem ∧
      (Circ.ofList (revG y ρ cw)).tofCount = Fintype.card (LowG ρ w) ∧
      (Circ.ofList (revG y ρ cw)).tcount = Fintype.card (LowG ρ w) ∧
      (Circ.ofList (revG y ρ cw)).opCount = 3 * Fintype.card (LowG ρ w) :=
  ⟨Circ.elem_ofList (elem_revG hy hρ cw hcw), by rw [Circ.tofCount_ofList, tof_revG],
    by rw [Circ.tcount_ofList, cost_revG], by rw [Circ.opCount_ofList, length_revG]⟩

/-! ### The Hadamard layer of all slots -/

lemma wsL_nodup (hy : Function.Injective (ySl y)) {l : List (Fin H × Fin 3)} (hl : l.Nodup) :
    (wsL y l).Nodup := by
  unfold wsL
  refine List.nodup_flatMap.2 ⟨fun cd _ => List.nodup_ofFn.2 fun β β' hβ => ?_, ?_⟩
  · have := @hy (cd.1, cd.2, β) (cd.1, cd.2, β') hβ
    simpa using this
  · refine (List.nodup_reverse.2 hl).pairwise_of_forall_ne fun cd _ cd' _ hne => ?_
    intro v h1 h2
    simp only [List.mem_ofFn] at h1 h2
    obtain ⟨β, rfl⟩ := h1
    obtain ⟨β', hβ'⟩ := h2
    have := @hy (cd'.1, cd'.2, β') (cd.1, cd.2, β) hβ'
    simp only [Prod.mk.injEq] at this
    exact hne (Prod.ext this.1.symm this.2.1.symm)

lemma mem_wsL {l : List (Fin H × Fin 3)} (hl : ∀ cd, cd ∈ l) (v : ι) :
    v ∈ wsL y l ↔ ∃ x, ySl y x = v := by
  simp only [wsL, List.mem_flatMap, List.mem_reverse, List.mem_ofFn]
  constructor
  · rintro ⟨cd, -, β, rfl⟩
    exact ⟨(cd.1, cd.2, β), rfl⟩
  · rintro ⟨⟨c, d, β⟩, rfl⟩
    exact ⟨(c, d), hl _, β, rfl⟩

lemma wsL_map_perm (hy : Function.Injective (ySl y)) (hρ : Function.Involutive ρ)
    {l : List (Fin H × Fin 3)} (hnd : l.Nodup) (hl : ∀ cd, cd ∈ l) :
    ((wsL y l).map (τG y ρ)).Perm (wsL y l) := by
  rw [List.perm_ext_iff_of_nodup ((wsL_nodup hy hnd).map (τG_invol hy hρ).injective)
    (wsL_nodup hy hnd)]
  intro v
  simp only [List.mem_map]
  constructor
  · rintro ⟨u, hu, rfl⟩
    obtain ⟨x, rfl⟩ := (mem_wsL hl u).1 hu
    rw [τG_ySl hy]
    exact (mem_wsL hl _).2 ⟨_, rfl⟩
  · intro hv
    obtain ⟨x, rfl⟩ := (mem_wsL hl v).1 hv
    exact ⟨ySl y (rvX ρ x), (mem_wsL hl _).2 ⟨_, rfl⟩, by rw [τG_ySl hy, rvX_rvX hρ]⟩

/-- The Hadamards of the slots of a list as one layer. -/
lemma listOp_wsL (l : List (Fin H × Fin 3)) :
    Circ.listOp (l.reverse.flatMap fun cd => Circ.hReg (y cd.1 cd.2)) =
      Circ.listOp (Circ.hLayer (wsL y l)) := by
  unfold wsL Circ.hLayer
  rw [List.map_flatMap]
  rfl

/-- **The reversal commutes with the Hadamard layer of all slots.** -/
lemma comm_revG_hLayer (hy : Function.Injective (ySl y)) (hρ : Function.Involutive ρ) (cw : ι)
    (hcw : ∀ c d β, y c d β ≠ cw) {l : List (Fin H × Fin 3)}
    (hl : l.Perm (Wires.allSlots H)) :
    Commute (Circ.listOp (revG y ρ cw)) (Circ.listOp (Circ.hLayer (wsL y l))) := by
  have hnd : l.Nodup := hl.nodup_iff.2 (Wires.allSlots_nodup H)
  have hmem : ∀ cd, cd ∈ l := fun cd => hl.mem_iff.2 (Wires.mem_allSlots cd)
  rw [listOp_revG hy hρ cw hcw]
  exact Colour.comm_cperm_hLayer (τG_invol hy hρ) cw (τG_cw cw hcw) (wsL y l) (wsL_nodup hy hnd)
    (fun hm => by
      obtain ⟨x, hx⟩ := (mem_wsL hmem cw).1 hm
      exact hcw x.1 x.2.1 x.2.2 hx)
    (fun v hv => τG_off v fun x hx => hv ((mem_wsL hmem v).2 ⟨x, hx⟩))
    (wsL_map_perm hy hρ hnd hmem)

end Perm

/-! ### The pending states of all slots under the reversal -/

section Pend

variable {ι : Type} [Fintype ι] [DecidableEq ι] {H w : ℕ}

/-- **The pending state on a slot of the placement `y`**: the phase of the matrix `g` selected by
the label wires `b` on the slot `cd`, preceded by the Hadamards of the slot. For the slot wires of
a supply it is the compact pending state `Supply.Wires.pendC` (`pendC_eq_pendY`). -/
noncomputable def pendY (y : Fin H → Fin 3 → Fin (w + w) → ι) {A : ℕ}
    (g : Bits (Fin A) → Matrix (Fin w) (Fin w) (ZMod 2)) (b : Fin A → ι) (cd : Fin H × Fin 3) :
    Op ι :=
  selQ b (y cd.1 cd.2) (fun a => blockQ (g a)) * Circ.listOp (Circ.hReg (y cd.1 cd.2))

/-- **The tables of the time slots**: triple `c` reads the matrix of its partner `ρ c` when the
label bit `kD` is set, and its own matrix otherwise. -/
def tabG {A : ℕ} {T : Type*} (ρ : Fin H → Fin H) (g : Fin H → Bits (Fin A) → T) (kD : Fin A)
    (c : Fin H) (lb : Bits (Fin A)) : T :=
  if lb kD then g (ρ c) lb else g c lb

lemma tabG_pos {A : ℕ} {T : Type*} (ρ : Fin H → Fin H) (g : Fin H → Bits (Fin A) → T)
    (kD : Fin A) (c : Fin H) {lb : Bits (Fin A)} (h : lb kD = true) : tabG ρ g kD c lb = g (ρ c) lb :=
  if_pos h

lemma tabG_neg {A : ℕ} {T : Type*} (ρ : Fin H → Fin H) (g : Fin H → Bits (Fin A) → T)
    (kD : Fin A) (c : Fin H) {lb : Bits (Fin A)} (h : lb kD = false) : tabG ρ g kD c lb = g c lb :=
  if_neg (by rw [h]; decide)

/-- The phase of the pending state of the matrix family `g` read at the label wires `b` on the
slot `cd`. -/
noncomputable def θP (y : Fin H → Fin 3 → Fin (w + w) → ι) {A : ℕ}
    (g : Bits (Fin A) → Matrix (Fin w) (Fin w) (ZMod 2)) (b : Fin A → ι) (cd : Fin H × Fin 3)
    (z : Bits ι) : ℂ :=
  sgn (zquad (blockQ (g (z ∘ b))) (z ∘ y cd.1 cd.2))

/-- **The pending states of a list of distinct slots** as one diagonal phase followed by one
Hadamard layer, when no label reads a slot. -/
lemma prod_pendY {y : Fin H → Fin 3 → Fin (w + w) → ι} (hy : Function.Injective (ySl y)) {A : ℕ}
    (g : Fin H → Bits (Fin A) → Matrix (Fin w) (Fin w) (ZMod 2)) (bl : Fin H → Fin A → ι)
    (hblY : ∀ c i c' d β, bl c i ≠ y c' d β) (l : List (Fin H × Fin 3)) (hl : l.Nodup) :
    (l.map fun cd => pendY y (g cd.1) (bl cd.1) cd).prod =
      mono id (fun z => (l.map fun cd => θP y (g cd.1) (bl cd.1) cd z).prod) *
        Circ.listOp (Circ.hLayer (wsL y l)) := by
  rw [← listOp_wsL]
  refine Colour.prod_mono_hReg l hl (fun cd => θP y (g cd.1) (bl cd.1) cd)
    (fun cd => y cd.1 cd.2) ?_
  intro a _ b _ hab z z' hzz
  have hlab : z ∘ bl b.1 = z' ∘ bl b.1 :=
    funext fun i => hzz _ fun ⟨β, hβ⟩ => hblY b.1 i a.1 a.2 β hβ.symm
  have hsl : z ∘ y b.1 b.2 = z' ∘ y b.1 b.2 :=
    funext fun β => hzz _ fun ⟨β', hβ'⟩ => hab (by
      have := @hy (a.1, a.2, β') (b.1, b.2, β) hβ'
      simp only [Prod.mk.injEq] at this
      exact Prod.ext this.1 this.2.1)
  unfold θP
  rw [hlab, hsl]

/-- **The coherent reversal of the pending states.** Let `ρ` be an involution of the triples and
let the pending state of the slot `(c, d)` select the matrix `g c` by the label wires `bl c`,
which avoid the slots, agree on partner triples and hold the control `cw` at the position `kD`.
Controlled by `cw`, the reversal takes the product of the pending states of all slots, in any
order, to the product of the pending states of the tables `tabG ρ g kD` (triple `c` reads the
matrix of `ρ c` when the label bit `kD` is set), followed by the reversal. -/
theorem revG_pendY {y : Fin H → Fin 3 → Fin (w + w) → ι} (hy : Function.Injective (ySl y))
    {ρ : Fin H → Fin H} (hρ : Function.Involutive ρ)
    {A : ℕ} (g : Fin H → Bits (Fin A) → Matrix (Fin w) (Fin w) (ZMod 2))
    (bl : Fin H → Fin A → ι) (kD : Fin A) (cw : ι) (hkD : ∀ c, bl c kD = cw)
    (hbl : ∀ c, bl (ρ c) = bl c) (hblY : ∀ c i c' d β, bl c i ≠ y c' d β)
    {l : List (Fin H × Fin 3)} (hl : l.Perm (Wires.allSlots H)) :
    Circ.listOp (revG y ρ cw) * (l.map fun cd => pendY y (g cd.1) (bl cd.1) cd).prod =
      (l.map fun cd => pendY y (tabG ρ g kD cd.1) (bl cd.1) cd).prod *
        Circ.listOp (revG y ρ cw) := by
  have hcw : ∀ c d β, y c d β ≠ cw := fun c d β h =>
    hblY c kD c d β ((hkD c).trans h.symm)
  have hnd : l.Nodup := hl.nodup_iff.2 (Wires.allSlots_nodup H)
  have hmem : ∀ cd, cd ∈ l := fun cd => hl.mem_iff.2 (Wires.mem_allSlots cd)
  -- the phases through the reversal
  have hph : Circ.listOp (revG y ρ cw) *
      mono id (fun z => (l.map fun cd => θP y (g cd.1) (bl cd.1) cd z).prod) =
      mono id (fun z => (l.map fun cd => θP y (tabG ρ g kD cd.1) (bl cd.1) cd z).prod) *
        Circ.listOp (revG y ρ cw) := by
    refine revG_mono_id hy hρ cw hcw _ _ fun z => ?_
    unfold σG
    by_cases hz : z cw
    · rw [if_pos hz]
      have hterm : ∀ cd : Fin H × Fin 3,
          θP y (tabG ρ g kD cd.1) (bl cd.1) cd (z ∘ τG y ρ) =
            θP y (g (ρ cd.1)) (bl (ρ cd.1)) (ρ cd.1, cd.2) z := by
        intro cd
        have hlab : (z ∘ τG y ρ) ∘ bl cd.1 = z ∘ bl cd.1 :=
          funext fun i => by
            simp only [Function.comp_apply]
            rw [τG_off _ fun x hx => hblY cd.1 i x.1 x.2.1 x.2.2 hx.symm]
        have hsl : (z ∘ τG y ρ) ∘ y cd.1 cd.2 = z ∘ y (ρ cd.1) cd.2 :=
          funext fun β => by simp only [Function.comp_apply, τG_y hy]
        have hk : (z ∘ bl cd.1) kD = true := by
          simp only [Function.comp_apply, hkD, hz]
        unfold θP tabG
        rw [hlab, hsl, if_pos hk, hbl]
      simp only [hterm]
      have hinj : Function.Injective fun cd : Fin H × Fin 3 => (ρ cd.1, cd.2) := fun a b hab => by
        simp only [Prod.mk.injEq] at hab
        exact Prod.ext (hρ.injective hab.1) hab.2
      have hperm : (l.map fun cd : Fin H × Fin 3 => (ρ cd.1, cd.2)).Perm l := by
        rw [List.perm_ext_iff_of_nodup (hnd.map hinj) hnd]
        intro cd
        simp only [List.mem_map, iff_true_intro (hmem cd), iff_true]
        exact ⟨(ρ cd.1, cd.2), hmem _, by simp [hρ cd.1]⟩
      have e : (l.map fun cd => θP y (g (ρ cd.1)) (bl (ρ cd.1)) (ρ cd.1, cd.2) z) =
          (l.map fun cd : Fin H × Fin 3 => (ρ cd.1, cd.2)).map
            (fun cd => θP y (g cd.1) (bl cd.1) cd z) := by
        rw [List.map_map]
        rfl
      rw [e]
      exact (hperm.map _).prod_eq.symm
    · rw [if_neg hz]
      refine congrArg List.prod (List.map_congr_left fun cd _ => ?_)
      have hk : (z ∘ bl cd.1) kD = false := by
        simpa [Function.comp_apply, hkD] using hz
      unfold θP tabG
      rw [if_neg (by rw [hk]; decide)]
  rw [prod_pendY hy g bl hblY l hnd, prod_pendY hy (tabG ρ g kD) bl hblY l hnd,
    ← Matrix.mul_assoc, hph, Matrix.mul_assoc, (comm_revG_hLayer hy hρ cw hcw hl).eq,
    Matrix.mul_assoc]

/-- **The coherent reversal on rows with clean slots.** Under the conditions of `revG_pendY`, on
every input whose rows have clean slots, the reversal turns the product of the forward pending
states of all slots into the product of the pending states of the tables `tabG ρ g kD`. -/
theorem revG_pendY_clean {y : Fin H → Fin 3 → Fin (w + w) → ι} (hy : Function.Injective (ySl y))
    {ρ : Fin H → Fin H} (hρ : Function.Involutive ρ)
    {A : ℕ} (g : Fin H → Bits (Fin A) → Matrix (Fin w) (Fin w) (ZMod 2))
    (bl : Fin H → Fin A → ι) (kD : Fin A) (cw : ι) (hkD : ∀ c, bl c kD = cw)
    (hbl : ∀ c, bl (ρ c) = bl c) (hblY : ∀ c i c' d β, bl c i ≠ y c' d β)
    {l : List (Fin H × Fin 3)} (hl : l.Perm (Wires.allSlots H)) {Kc : Type*}
    (E : Matrix (Bits ι) Kc ℂ) (hE : ∀ z k', E z k' ≠ 0 → ∀ c d β, z (y c d β) = false) :
    Circ.listOp (revG y ρ cw) * ((l.map fun cd => pendY y (g cd.1) (bl cd.1) cd).prod * E) =
      (l.map fun cd => pendY y (tabG ρ g kD cd.1) (bl cd.1) cd).prod * E := by
  have hcw : ∀ c d β, y c d β ≠ cw := fun c d β h =>
    hblY c kD c d β ((hkD c).trans h.symm)
  rw [← Matrix.mul_assoc, revG_pendY hy hρ g bl kD cw hkD hbl hblY hl, Matrix.mul_assoc,
    revG_mul_clean hy hρ cw hcw E hE]

/-- **A pending state placed by an injective map of the wires** is the pending state of the placed
slot wires and labels. -/
lemma liftOp_pendY {κ : Type} [Fintype κ] [DecidableEq κ] {f : ι → κ} (hf : Function.Injective f)
    (y : Fin H → Fin 3 → Fin (w + w) → ι) {A : ℕ}
    (g : Bits (Fin A) → Matrix (Fin w) (Fin w) (ZMod 2)) (b : Fin A → ι) (cd : Fin H × Fin 3) :
    liftOp f (pendY y g b cd) = pendY (fun c d β => f (y c d β)) g (f ∘ b) cd := by
  unfold pendY
  rw [liftOp_mul hf, liftOp_selQ hf, liftOp_hReg hf]
  rfl

/-! ### The pending states of a supply -/

variable {Lw q : ℕ}

/-- The slot wires of a supply are an injective placement of the slot bits. -/
lemma ySl_yW_injective (W : Wires ι Lw q H w) : Function.Injective (ySl W.yW) := by
  rintro ⟨c, d, β⟩ ⟨c', d', β'⟩ h
  have := W.inj h
  simp only [Sum.inr.injEq, Sum.inl.injEq, Prod.mk.injEq] at this
  obtain ⟨rfl, rfl, rfl⟩ := this
  rfl

lemma pendC_eq_pendY (W : Wires ι Lw q H w) {A : ℕ}
    (g : Bits (Fin A) → Matrix (Fin w) (Fin w) (ZMod 2)) (b : Fin A → ι) (cd : Fin H × Fin 3) :
    W.pendC g b cd = pendY W.yW g b cd := rfl

/-- **The coherent reversal of the pending states of a supply** (`revG_pendY` for the slot wires
of a supply on `ι`). -/
theorem revG_pend (W : Wires ι Lw q H w) {ρ : Fin H → Fin H} (hρ : Function.Involutive ρ)
    {A : ℕ} (g : Fin H → Bits (Fin A) → Matrix (Fin w) (Fin w) (ZMod 2))
    (bl : Fin H → Fin A → ι) (kD : Fin A) (cw : ι) (hkD : ∀ c, bl c kD = cw)
    (hbl : ∀ c, bl (ρ c) = bl c) (hblY : ∀ c i c' d β, bl c i ≠ W.yW c' d β)
    {l : List (Fin H × Fin 3)} (hl : l.Perm (Wires.allSlots H)) :
    Circ.listOp (revG W.yW ρ cw) * (l.map fun cd => W.pendC (g cd.1) (bl cd.1) cd).prod =
      (l.map fun cd => W.pendC (tabG ρ g kD cd.1) (bl cd.1) cd).prod *
        Circ.listOp (revG W.yW ρ cw) :=
  revG_pendY (ySl_yW_injective W) hρ g bl kD cw hkD hbl hblY hl

/-- **The coherent reversal of the pending states of a supply on rows with clean slots**
(`revG_pendY_clean` for the slot wires of a supply on `ι`). -/
theorem revG_pend_clean (W : Wires ι Lw q H w) {ρ : Fin H → Fin H} (hρ : Function.Involutive ρ)
    {A : ℕ} (g : Fin H → Bits (Fin A) → Matrix (Fin w) (Fin w) (ZMod 2))
    (bl : Fin H → Fin A → ι) (kD : Fin A) (cw : ι) (hkD : ∀ c, bl c kD = cw)
    (hbl : ∀ c, bl (ρ c) = bl c) (hblY : ∀ c i c' d β, bl c i ≠ W.yW c' d β)
    {l : List (Fin H × Fin 3)} (hl : l.Perm (Wires.allSlots H)) {Kc : Type*}
    (E : Matrix (Bits ι) Kc ℂ) (hE : ∀ z k', E z k' ≠ 0 → ∀ c d β, z (W.yW c d β) = false) :
    Circ.listOp (revG W.yW ρ cw) * ((l.map fun cd => W.pendC (g cd.1) (bl cd.1) cd).prod * E) =
      (l.map fun cd => W.pendC (tabG ρ g kD cd.1) (bl cd.1) cd).prod * E :=
  revG_pendY_clean (ySl_yW_injective W) hρ g bl kD cw hkD hbl hblY hl E hE

end Pend

/-! ### The bundles of the colours -/

section Bundle

variable {H B s : ℕ}

lemma bundle_lt {i b : ℕ} (hi : i < s) (hb : b < B) : B * i + b < B * s := by
  have h1 : B * (i + 1) ≤ B * s := Nat.mul_le_mul_left B hi
  rw [Nat.mul_add, Nat.mul_one] at h1
  omega

lemma bundle_pos (hH : H = B * s) (c : Fin H) : 0 < B :=
  Nat.pos_of_ne_zero fun hB => by
    have h : c.val < B * s := c.2.trans_eq hH
    rw [hB, Nat.zero_mul] at h
    exact Nat.not_lt_zero _ h

/-- **The triple of element `b` of the bundle of colour `i`**: `B i + b`. -/
def trG (hH : H = B * s) (i : Fin s) (b : Fin B) : Fin H :=
  ⟨B * i + b, (bundle_lt i.2 b.2).trans_eq hH.symm⟩

/-- The colour of a triple: `⌊c / B⌋`. -/
def colG (hH : H = B * s) (c : Fin H) : Fin s :=
  ⟨c / B, Nat.div_lt_of_lt_mul (c.2.trans_eq hH)⟩

/-- The element of a triple within its bundle: `c mod B`. -/
def eltG (hH : H = B * s) (c : Fin H) : Fin B :=
  ⟨c % B, Nat.mod_lt _ (bundle_pos hH c)⟩

/-- **The reversal of the bundles**: element `b` of the bundle of colour `i` to element `b` of the
bundle of colour `s - 1 - i`. -/
def revTG (hH : H = B * s) (c : Fin H) : Fin H := trG hH (colG hH c).rev (eltG hH c)

lemma trG_colG (hH : H = B * s) (c : Fin H) : trG hH (colG hH c) (eltG hH c) = c :=
  Fin.ext (Nat.div_add_mod c.val B)

lemma colG_trG (hH : H = B * s) (i : Fin s) (b : Fin B) : colG hH (trG hH i b) = i := by
  apply Fin.ext
  show (B * (i : ℕ) + b) / B = i
  rw [Nat.mul_add_div b.pos, Nat.div_eq_of_lt b.2, Nat.add_zero]

lemma eltG_trG (hH : H = B * s) (i : Fin s) (b : Fin B) : eltG hH (trG hH i b) = b := by
  apply Fin.ext
  show (B * (i : ℕ) + b) % B = b
  rw [Nat.mul_add_mod, Nat.mod_eq_of_lt b.2]

lemma trG_inj (hH : H = B * s) {i i' : Fin s} {b b' : Fin B} (h : trG hH i b = trG hH i' b') :
    i = i' ∧ b = b' := by
  constructor
  · rw [← colG_trG hH i b, h, colG_trG]
  · rw [← eltG_trG hH i b, h, eltG_trG]

lemma revTG_trG (hH : H = B * s) (i : Fin s) (b : Fin B) :
    revTG hH (trG hH i b) = trG hH i.rev b := by
  rw [revTG, colG_trG, eltG_trG]

lemma colG_revTG (hH : H = B * s) (c : Fin H) : colG hH (revTG hH c) = (colG hH c).rev :=
  colG_trG hH _ _

lemma eltG_revTG (hH : H = B * s) (c : Fin H) : eltG hH (revTG hH c) = eltG hH c :=
  eltG_trG hH _ _

/-- The reversal of the bundles is an involution. -/
lemma revTG_invol (hH : H = B * s) : Function.Involutive (revTG hH) := by
  intro c
  show revTG hH (trG hH (colG hH c).rev (eltG hH c)) = c
  rw [revTG_trG, Fin.rev_rev, trG_colG]

lemma trG_lt_iff (hH : H = B * s) (i i' : Fin s) (b : Fin B) :
    trG hH i b < trG hH i' b ↔ i < i' := by
  rw [Fin.lt_def, Fin.lt_def]
  show B * (i : ℕ) + b < B * i' + b ↔ (i : ℕ) < i'
  rw [Nat.add_lt_add_iff_right, Nat.mul_lt_mul_left b.pos]

/-- A triple lies below its partner exactly when its colour lies in the first half. -/
lemma lt_revTG_iff (hH : H = B * s) (c : Fin H) :
    c < revTG hH c ↔ colG hH c < (colG hH c).rev := by
  have h := trG_lt_iff hH (colG hH c) (colG hH c).rev (eltG hH c)
  rwa [trG_colG] at h

/-- **The colours of the first half**: `⌊s/2⌋` of them. -/
lemma card_lowCol (s : ℕ) : Fintype.card {i : Fin s // i < i.rev} = s / 2 := by
  rw [← Fintype.card_fin (s / 2)]
  refine Fintype.card_congr
    { toFun := fun i => ⟨i.1.val, ?_⟩
      invFun := fun j => ⟨⟨j.val, ?_⟩, ?_⟩
      left_inv := fun i => rfl
      right_inv := fun j => rfl }
  · have h1 := i.2
    rw [Fin.lt_def, Fin.val_rev] at h1
    omega
  · have h1 := j.isLt
    omega
  · rw [Fin.lt_def, Fin.val_rev]
    have h1 := j.isLt
    show j.val < s - (j.val + 1)
    omega

/-- **The triples below their partner**: the `B` elements of the bundles of the `⌊s/2⌋` colours
of the first half. -/
lemma card_lowTr (hH : H = B * s) : Fintype.card {c : Fin H // c < revTG hH c} = s / 2 * B := by
  have e : {c : Fin H // c < revTG hH c} ≃ {i : Fin s // i < i.rev} × Fin B :=
    { toFun := fun c => (⟨colG hH c.1, (lt_revTG_iff hH c.1).1 c.2⟩, eltG hH c.1)
      invFun := fun p => ⟨trG hH p.1.1 p.2, by
        rw [lt_revTG_iff, colG_trG]
        exact p.1.2⟩
      left_inv := fun c => Subtype.ext (trG_colG hH c.1)
      right_inv := fun p => Prod.ext (Subtype.ext (colG_trG hH _ _)) (eltG_trG hH _ _) }
  rw [Fintype.card_congr e, Fintype.card_prod, card_lowCol, Fintype.card_fin]

/-- **The number of exchanged pairs of the reversal of the bundles**: `⌊s/2⌋ · B · 3 · 2w`. -/
theorem card_lowRev (hH : H = B * s) (w : ℕ) :
    Fintype.card (LowG (revTG hH) w) = s / 2 * B * (3 * (w + w)) := by
  have e1 : Fintype.card (LowG (revTG hH) w) =
      Fintype.card ({c : Fin H // c < revTG hH c} × (Fin 3 × Fin (w + w))) :=
    Fintype.card_congr (Equiv.prodSubtypeFstEquivSubtypeProd (p := fun c : Fin H => c < revTG hH c))
  rw [e1, Fintype.card_prod, card_lowTr, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]

variable {ι : Type} [Fintype ι] [DecidableEq ι] {w : ℕ}

/-- **The reversal of the bundles exchanges `⌊s/2⌋ · B · 3 · 2w` pairs of bits**, one controlled
swap each. -/
lemma length_pairsG_bundle (hH : H = B * s) (y : Fin H → Fin 3 → Fin (w + w) → ι) :
    (pairsG y (revTG hH)).length = s / 2 * B * (3 * (w + w)) := by
  rw [length_pairsG, card_lowRev]

/-- **Resources of the reversal of the bundles**: elementary, with `⌊s/2⌋ · B · 3 · 2w` Toffoli
gates (the only non-Clifford gates) and three times as many gates. -/
theorem counts_revG_bundle (hH : H = B * s) {y : Fin H → Fin 3 → Fin (w + w) → ι}
    (hy : Function.Injective (ySl y)) (cw : ι) (hcw : ∀ c d β, y c d β ≠ cw) :
    (Circ.ofList (revG y (revTG hH) cw)).Elem ∧
      (Circ.ofList (revG y (revTG hH) cw)).tofCount = s / 2 * B * (3 * (w + w)) ∧
      (Circ.ofList (revG y (revTG hH) cw)).tcount = s / 2 * B * (3 * (w + w)) ∧
      (Circ.ofList (revG y (revTG hH) cw)).opCount = 3 * (s / 2 * B * (3 * (w + w))) := by
  have h := counts_revG hy (revTG_invol hH) cw hcw
  rw [card_lowRev hH w] at h
  exact h

/-- The reversal of the bundles exchanges element `b` of the bundle of colour `i` with element `b`
of the bundle of colour `i.rev`, bit by bit. -/
lemma τG_trG (hH : H = B * s) {y : Fin H → Fin 3 → Fin (w + w) → ι}
    (hy : Function.Injective (ySl y)) (i : Fin s) (b : Fin B) (d : Fin 3) (β : Fin (w + w)) :
    τG y (revTG hH) (y (trG hH i b) d β) = y (trG hH i.rev b) d β := by
  rw [τG_y hy, revTG_trG]

/-- The table of the time slot of element `b` of the bundle of colour `i`: the matrix of element
`b` of the bundle of colour `i.rev` when the label bit `kD` is set. -/
lemma tabG_trG (hH : H = B * s) {A : ℕ} {T : Type*} (g : Fin H → Bits (Fin A) → T) (kD : Fin A)
    (i : Fin s) (b : Fin B) (lb : Bits (Fin A)) :
    tabG (revTG hH) g kD (trG hH i b) lb =
      if lb kD then g (trG hH i.rev b) lb else g (trG hH i b) lb := by
  rw [tabG, revTG_trG]

variable {Lw q : ℕ}

/-- **The coherent reversal of the bundles of pending states** (Appendix D). With `H = B s`
triples in bundles of `B`, let the pending state of the slot `(c, d)` select the matrix `g c` by
the label wires `bl c`, which avoid the slots, agree on the triples of opposite bundles and hold
the control `cw` at the position `kD`. Controlled by `cw`, the reversal of the bundles takes the
product of the pending states of all slots, in any order, to the product of the pending states of
the tables `tabG (revTG hH) g kD` (triple `c` reads the matrix of the triple of the same element
in the bundle of the reversed colour when the label bit `kD` is set), followed by the
reversal. -/
theorem revG_pend_bundle (W : Wires ι Lw q H w) (hH : H = B * s) {A : ℕ}
    (g : Fin H → Bits (Fin A) → Matrix (Fin w) (Fin w) (ZMod 2)) (bl : Fin H → Fin A → ι)
    (kD : Fin A) (cw : ι) (hkD : ∀ c, bl c kD = cw) (hbl : ∀ c, bl (revTG hH c) = bl c)
    (hblY : ∀ c i c' d β, bl c i ≠ W.yW c' d β)
    {l : List (Fin H × Fin 3)} (hl : l.Perm (Wires.allSlots H)) :
    Circ.listOp (revG W.yW (revTG hH) cw) *
        (l.map fun cd => W.pendC (g cd.1) (bl cd.1) cd).prod =
      (l.map fun cd => W.pendC (tabG (revTG hH) g kD cd.1) (bl cd.1) cd).prod *
        Circ.listOp (revG W.yW (revTG hH) cw) :=
  revG_pend W (revTG_invol hH) g bl kD cw hkD hbl hblY hl

/-- **The tables of the time slots for tables of colours**: colour `i` reads the table of colour
`i.rev` when the label bit `kD` is set. -/
def tabRG {A : ℕ} {T : Type*} (tab : Fin s → Bits (Fin A) → T) (kD : Fin A) (i : Fin s)
    (lb : Bits (Fin A)) : T :=
  if lb kD then tab i.rev lb else tab i lb

lemma tabG_colour (hH : H = B * s) {A : ℕ} {T : Type*} (tab : Fin s → Bits (Fin A) → T)
    (kD : Fin A) (c : Fin H) :
    tabG (revTG hH) (fun c => tab (colG hH c)) kD c = tabRG tab kD (colG hH c) := by
  funext lb
  simp only [tabG, tabRG, colG_revTG]

/-- **The coherent reversal of the bundles for tables of colours**: every triple of the bundle of
colour `i` holding the pending state of the table `tab i`, the reversal takes the product of the
pending states of all slots, in any order, to the product of the pending states of the tables
`tabRG tab kD` (the table of colour `i.rev` when the label bit `kD` is set), followed by the
reversal. -/
theorem revG_pend_colour (W : Wires ι Lw q H w) (hH : H = B * s) {A : ℕ}
    (tab : Fin s → Bits (Fin A) → Matrix (Fin w) (Fin w) (ZMod 2)) (bl : Fin H → Fin A → ι)
    (kD : Fin A) (cw : ι) (hkD : ∀ c, bl c kD = cw) (hbl : ∀ c, bl (revTG hH c) = bl c)
    (hblY : ∀ c i c' d β, bl c i ≠ W.yW c' d β)
    {l : List (Fin H × Fin 3)} (hl : l.Perm (Wires.allSlots H)) :
    Circ.listOp (revG W.yW (revTG hH) cw) *
        (l.map fun cd => W.pendC (tab (colG hH cd.1)) (bl cd.1) cd).prod =
      (l.map fun cd => W.pendC (tabRG tab kD (colG hH cd.1)) (bl cd.1) cd).prod *
        Circ.listOp (revG W.yW (revTG hH) cw) := by
  have h := revG_pend_bundle W hH (fun c => tab (colG hH c)) bl kD cw hkD hbl hblY hl
  simp only [tabG_colour] at h
  exact h

/-- **The coherent reversal of the bundles on rows with clean slots.** Under the conditions of
`revG_pend_bundle`, on every input whose rows have clean slots, the reversal of the bundles turns
the product of the forward pending states of all slots into the product of the pending states of
the tables `tabG (revTG hH) g kD`. -/
theorem revG_pend_bundle_clean (W : Wires ι Lw q H w) (hH : H = B * s) {A : ℕ}
    (g : Fin H → Bits (Fin A) → Matrix (Fin w) (Fin w) (ZMod 2)) (bl : Fin H → Fin A → ι)
    (kD : Fin A) (cw : ι) (hkD : ∀ c, bl c kD = cw) (hbl : ∀ c, bl (revTG hH c) = bl c)
    (hblY : ∀ c i c' d β, bl c i ≠ W.yW c' d β)
    {l : List (Fin H × Fin 3)} (hl : l.Perm (Wires.allSlots H)) {Kc : Type*}
    (E : Matrix (Bits ι) Kc ℂ) (hE : ∀ z k', E z k' ≠ 0 → ∀ c d β, z (W.yW c d β) = false) :
    Circ.listOp (revG W.yW (revTG hH) cw) *
        ((l.map fun cd => W.pendC (g cd.1) (bl cd.1) cd).prod * E) =
      (l.map fun cd => W.pendC (tabG (revTG hH) g kD cd.1) (bl cd.1) cd).prod * E :=
  revG_pend_clean W (revTG_invol hH) g bl kD cw hkD hbl hblY hl E hE

end Bundle

end RRev

end Level

end Graded
